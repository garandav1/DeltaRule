-- Experimentos.hs
-- Traducción de app/ExperimentalRunner.scala (github.com/Truji92/Logic):
-- para cada densidad se genera un contexto aleatorio, se calcula su base de
-- Stem y se eliminan los atributos uno a uno, midiendo tiempo y tamaño.
-- Se añade la versión optimizada (Opt) y, como referencia, el tamaño de la
-- base de Stem del contexto restringido (la base mínima equivalente).
--
-- Uso: experimentos [TAMAÑO [SEMILLA [LIMITE_SEGUNDOS]]]
--      (por defecto 16 objetos x 16 atributos, semilla 1, 60 s por versión)
-- Escribe también experimentos.csv.
-- ---------------------------------------------------------------------

module Main (main) where

import Control.Exception (evaluate)
import Data.List (intercalate)
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.IO (hSetEncoding, stdout, utf8, hFlush)
import System.Timeout (timeout)
import Test.QuickCheck (shuffle)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen)
import Text.Printf (printf)

import FCA
import Implicaciones

-- Resultado de un paso: tiempo en ms y tamaño, o Nothing si se agotó el límite.
type Paso = Maybe (Double, Int)

forzar :: [Imp] -> [Imp]
forzar h = length (concatMap mostrarImp h) `seq` h

ejecutarVersion :: Double -> Version -> [Atributo] -> [Imp] -> IO [Paso]
ejecutarVersion limite v xs g0 = go xs g0 0
  where
    go [] _ _ = return []
    go (x : r) g usado
        | usado > limite = return (map (const Nothing) (x : r))
        | otherwise = do
            t0 <- getCPUTime
            res <- timeout (round ((limite - usado) * 1e6)) (evaluate (forzar (eliminarAtributo v x g)))
            t1 <- getCPUTime
            let ms = fromIntegral (t1 - t0) / 1e9
            case res of
              Nothing -> return (map (const Nothing) (x : r))
              Just g' -> (Just (ms, length (filter (not . esTrivial) g')) :) <$> go r g' (usado + ms / 1000)

main :: IO ()
main = do
    hSetEncoding stdout utf8
    args <- getArgs
    let tam    = case args of (n : _) -> read n; _ -> 16
        semilla = case args of (_ : s : _) -> read s; _ -> 1
        limite = case args of (_ : _ : l : _) -> read l; _ -> 60
        densidades = [fromIntegral d / 10 | d <- [1 .. 9 :: Int]] :: [Double]
        versiones = [V1, V2, Opt]
    filasCsv <- fmap concat $ mapM (\(i, d) -> do
        let k  = contextoAleatorio (semilla * 100 + i) tam tam d
            g  = baseStem k
            xs = unGen (shuffle (atributosC k)) (mkQCGen (semilla * 100 + i)) 10
            restantes j = drop (j + 1) xs
            minima = [length (baseStem (restringir (restantes j) k)) | j <- [0 .. length xs - 1]]
        printf "\n===========================\nDensidad %.1f: base de Stem de %d implicaciones\n" d (length g)
        hFlush stdout
        rs <- mapM (\v -> ejecutarVersion limite v xs g) versiones
        putStrLn "Paso | Atributo | TiempoV1 | TiempoV2 | TiempoOpt | TamañoV1 | TamañoV2 | TamañoOpt | Stem(K|L')"
        let celdaT = maybe "    -" (\(t, _) -> printf "%8.1f" t)
            celdaN = maybe "    -" (\(_, n) -> printf "%6d" n)
            pasos = zip3 [0 :: Int ..] xs (zip minima (foldr (zipWith (:)) (repeat []) rs))
        mapM_ (\(j, x, (mn, ps)) -> putStrLn (intercalate " | "
                  ([printf "%4d" j, printf "%-8s" x] ++ map celdaT ps ++ map celdaN ps ++ [printf "%6d" mn])))
              pasos
        hFlush stdout
        return [ intercalate "," ([show d, show j, x, show (length g)]
                   ++ map (maybe "" (show . fst)) ps ++ map (maybe "" (show . snd)) ps ++ [show mn])
               | (j, x, (mn, ps)) <- pasos ])
      (zip [1 ..] densidades)
    writeFile "experimentos.csv" (unlines (cabeceraCsv : filasCsv))
    putStrLn "\nResultados en experimentos.csv"
  where
    cabeceraCsv = "densidad,paso,atributo,tam_base,ms_V1,ms_V2,ms_Opt,tam_V1,tam_V2,tam_Opt,tam_stem_restringido"
