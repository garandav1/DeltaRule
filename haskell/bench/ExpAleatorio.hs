-- ExpAleatorio.hs
-- Repetición del experimento de [SCI 796, 2019] con varias semillas.
-- Uso: expaleatorio DENSIDAD_INDICE(1..9) SEMILLA LIMITE_SEGUNDOS [TAM]
-- Para el contexto aleatorio (TAM x TAM, densidad i/10) generado como en
-- Experimentos.hs, elimina los atributos en orden aleatorio con V1, V2 y
-- Opt (V1 y V2 con LIMITE segundos de CPU en total) y, en cada paso,
-- recalcula con NextClosure la base de Stem del contexto restringido.
-- Escribe una línea STEP por paso y una línea SUM por contexto (CSV).
module Main (main) where

import Control.Exception (evaluate)
import Data.List (intercalate)
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.Timeout (timeout)
import Test.QuickCheck (shuffle)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen)

import FCA
import Implicaciones

forzar :: [Imp] -> [Imp]
forzar h = length (concatMap mostrarImp h) `seq` h

cronometrar :: IO a -> IO (a, Double)
cronometrar acc = do
    t0 <- getCPUTime
    x <- acc
    t1 <- getCPUTime
    return (x, fromIntegral (t1 - t0) / 1e9)

-- Pasos con (ms, base resultante); se corta al agotar el límite.
ejecutar :: Maybe Double -> Version -> [Atributo] -> [Imp] -> IO [(Double, [Imp])]
ejecutar limite v xs0 g0 = go xs0 g0 0
  where
    go [] _ _ = return []
    go (x : r) g usado
        | maybe False (usado >) limite = return []
        | otherwise = do
            let acc = evaluate (forzar (eliminarAtributo v x g))
            (res, ms) <- cronometrar (case limite of
                           Nothing -> Just <$> acc
                           Just l  -> timeout (round ((l - usado) * 1e6)) acc)
            case res of
              Nothing -> return []
              Just g' -> ((ms, g') :) <$> go r g' (usado + ms / 1000)

tamano :: [Imp] -> Int
tamano = length . filter (not . esTrivial)

equivalentes :: [Imp] -> [Imp] -> Bool
equivalentes a b = all (consecuenciaImp a) b && all (consecuenciaImp b) a

main :: IO ()
main = do
    [si, ss, sl] <- take 3 <$> getArgs
    args <- getArgs
    let i = read si :: Int; semilla = read ss :: Int; limite = read sl :: Double
        tam = case drop 3 args of (t : _) -> read t; _ -> 16
        d = fromIntegral i / 10 :: Double
        k = contextoAleatorio (semilla * 100 + i) tam tam d
        xs = unGen (shuffle (atributosC k)) (mkQCGen (semilla * 100 + i)) 10
    (g, tStem) <- cronometrar (evaluate (forzar (baseStem k)))
    [r1, r2] <- mapM (\v -> ejecutar (Just limite) v xs g) [V1, V2]
    ro <- ejecutar Nothing Opt xs g
    rec <- mapM (\j -> cronometrar (evaluate (forzar (baseStem (restringir (drop (j + 1) xs) k)))))
                [0 .. length xs - 1]
    let pre = [show d, show semilla]
        oks = [equivalentes h s | ((_, h), (s, _)) <- zip ro rec]
    mapM_ (\(j, (to, ho), (s, tr)) -> putStrLn (intercalate "," (["STEP"] ++ pre ++
              [show j, show to, show (tamano ho), show tr, show (tamano s),
               show (equivalentes ho s)])))
          (zip3 [0 :: Int ..] ro rec)
    let resumen r = [show (length r), show (sum (map fst r)), show (maximum (0 : map (tamano . snd) r))]
        maxStem = maximum (0 : [tamano s | (s, _) <- rec])
        ratios = [fromIntegral (tamano h) / fromIntegral (tamano s) :: Double
                 | ((_, h), (s, _)) <- zip ro rec, tamano s > 0]
    putStrLn (intercalate "," (["SUM"] ++ pre ++ [show (tamano g), show tStem]
              ++ resumen r1 ++ resumen r2 ++ resumen ro
              ++ [show maxStem, show (maximum (1 : ratios)), show (sum (map snd rec)), show (and oks)]))
