-- ExpCanonica.hs
-- Retracción de Stem(K) a L' seguida de la construcción de la base canónica
-- (Canonica.canonica), frente a NextClosure sobre K|L'.
-- Uso: expcanonica real FICHERO.ctx N SEMILLA
--      expcanonica aleatorio NOBJ NATR DENSIDAD SEMILLA N
-- Salida CSV: CTX,... y una línea RUN por subconjunto L' (mitad de los
-- atributos): tRet, |ret|, tCan, |can|, tNC, |Stem(K|L')|, igual, equivalente.
module Main (main) where

import Control.Exception (evaluate)
import Data.List (intercalate)
import qualified Data.Set as S
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import Test.QuickCheck (shuffle)
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen)

import Canonica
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

correr :: String -> Contexto -> Int -> Int -> IO ()
correr nombre k n semilla = do
    let m = atributosC k
    (g, tStem) <- cronometrar (evaluate (forzar (baseStem k)))
    putStrLn (intercalate "," ["CTX", nombre, show (length (objetos k)), show (length m), show (tamano g), show tStem])
    mapM_ (\r -> do
        let l = take (length m `div` 2) (unGen (shuffle m) (mkQCGen (semilla * 1000 + r)) 10)
        (h, tRet) <- cronometrar (evaluate (forzar (retraccionImp g l)))
        (c, tCan) <- cronometrar (evaluate (forzar (canonica h)))
        (s, tNC)  <- cronometrar (evaluate (forzar (baseStem (restringir l k))))
        let igual = S.fromList c == S.fromList (filter (not . esTrivial) s)
            equiv = all (consecuenciaImp h) s && all (consecuenciaImp s) h
        putStrLn (intercalate "," ["RUN", nombre, show r, show (length l), show tRet, show (tamano h),
                                   show tCan, show (tamano c), show tNC, show (tamano s), show igual, show equiv])
        ) [1 .. n]

main :: IO ()
main = do
    args <- getArgs
    case args of
        ["real", fich, sn, ss] -> do
            k <- leerContexto <$> readFile fich
            correr fich k (read sn) (read ss)
        ["aleatorio", so, sa, sd, ss, sn] -> do
            let k = contextoAleatorio (read ss) (read so) (read sa) (read sd)
            correr (intercalate "x" [so, sa, sd, ss]) k (read sn) (read ss)
        ["replicado", so, sa, sd, ss, sn] -> do
            -- NOBJ objetos, copias (con nombre distinto) de las filas de un
            -- contexto aleatorio de 32 objetos y NATR atributos: el mismo
            -- sistema de cierre con muchos más objetos.
            let b  = contextoAleatorio (read ss) 32 (read sa) (read sd)
                os = objetos b
                k  = contexto (atributosC b)
                       [ ("o" ++ show i, S.toList (intension b (os !! (i `mod` length os))))
                       | i <- [0 .. read so - 1 :: Int] ]
            correr (intercalate "x" ["rep", so, sa, sd, ss]) k (read sn) (read ss)
        _ -> putStrLn "uso: expcanonica real F N S | aleatorio NOBJ NATR D S N"
