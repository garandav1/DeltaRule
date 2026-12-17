-- ExpReales.hs
-- Retracción de la base de Stem de un contexto real frente a recalcular la
-- base del contexto restringido con NextClosure.
-- Uso: expreales FICHERO.ctx N_SUBCONJUNTOS SEMILLA
-- Formato: primera línea, atributos separados por tabuladores; después, una
-- línea por objeto: nombre TAB atributos separados por comas.
-- Para N subconjuntos aleatorios L' con la mitad de los atributos mide:
-- tiempo de retraccionImp (Opt, orden de menor coste) desde Stem(K), tiempo
-- de baseStem (K|L'), tamaños, y si ambos resultados son equivalentes.
module Main (main) where

import Control.Exception (evaluate)
import Data.List (intercalate)
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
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

tamano :: [Imp] -> Int
tamano = length . filter (not . esTrivial)

trozos :: Char -> String -> [String]
trozos c s = case break (== c) s of
    (a, [])    -> [a]
    (a, _ : r) -> a : trozos c r

leerContexto :: String -> Contexto
leerContexto txt = contexto as os
  where
    (cab : filas) = filter (not . null) (lines txt)
    as = trozos '\t' cab
    os = [ (o, filter (not . null) (trozos ',' xs)) | f <- filas, let [o, xs] = take 2 (trozos '\t' f ++ [""]) ]

main :: IO ()
main = do
    [fich, sn, ss] <- getArgs
    k <- leerContexto <$> readFile fich
    let n = read sn :: Int; semilla = read ss :: Int
        m = atributosC k
    (g, tStem) <- cronometrar (evaluate (forzar (baseStem k)))
    putStrLn (intercalate "," ["CTX", fich, show (length (objetos k)), show (length m), show (tamano g), show tStem])
    mapM_ (\r -> do
        let l = take (length m `div` 2) (unGen (shuffle m) (mkQCGen (semilla * 1000 + r)) 10)
        (h, tRet) <- cronometrar (evaluate (forzar (retraccionImp g l)))
        (s, tRec) <- cronometrar (evaluate (forzar (baseStem (restringir l k))))
        let ok = all (consecuenciaImp h) s && all (consecuenciaImp s) h
        putStrLn (intercalate "," ["SUB", fich, show r, show (length l), show tRet, show (tamano h),
                                   show tRec, show (tamano s), show ok]))
      [1 .. n]
