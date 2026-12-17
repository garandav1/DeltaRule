-- Rendimiento.hs
-- Compara deltaRefutable (v1.5, saturación de [Calc09]) con refutable
-- (v2.1, optimizado) sobre 3-CNF aleatorias, y mide la retracción.
--
-- Uso:  cabal bench --benchmark-options="20"   (límite en segundos por instancia)
-- ---------------------------------------------------------------------

module Main (main) where

import Control.Exception (SomeException, evaluate, try)
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.IO
import System.Timeout (timeout)
import Text.Printf (printf)
import Logica
import Polinomios
import Retraccion

-- Generador pseudoaleatorio determinista.
siguiente :: Int -> Int
siguiente s = (s * 1103515245 + 12345) `mod` 2147483648

-- (cnf n m semilla): m cláusulas de 3 literales sobre n variables.
cnf :: Int -> Int -> Int -> [FProp]
cnf n m semilla = take m (clausulas (drop 1 (iterate siguiente semilla)))
  where
    clausulas (a:b:c:d:e:f:rs) = foldr1 Disj [lit a b, lit c d, lit e f] : clausulas rs
    clausulas _ = []
    lit v s = let at = Atom ("x" ++ show ((v `div` 7) `mod` n))
              in if (s `div` 11) `mod` 2 == 0 then at else Neg at

-- Tiempo de CPU (s) y resultado, o Nothing si supera el límite o falla.
medir :: Int -> Bool -> IO (Maybe (Double, Bool))
medir limite b = do
  t0 <- getCPUTime
  r <- timeout (limite * 1000000) (try (evaluate b))
  t1 <- getCPUTime
  return $ case (r :: Maybe (Either SomeException Bool)) of
    Just (Right x) -> Just (fromIntegral (t1 - t0) / 1e12, x)
    _              -> Nothing

bateria :: Int -> String -> [[FProp]] -> IO ()
bateria limite titulo insts = do
  printf "\n%s (%d instancias, límite %d s)\n" titulo (length insts) limite
  let fila nombre f = do
        rs <- mapM (medir limite . f) insts
        let t  = sum [x | Just (x, _) <- rs]
            to = length [() | Nothing <- rs]
            si = length [() | Just (_, True) <- rs]
        printf "  %-28s %9.3f s   sin terminar: %2d   inconsistentes: %d\n" nombre t to si
  fila "deltaRefutable (v1.5)" deltaRefutable
  fila "refutable (v2.1)" refutable

main :: IO ()
main = do
  hSetEncoding stdout utf8
  hSetBuffering stdout LineBuffering
  args <- getArgs
  let limite = case args of (k:_) -> read k; _ -> 10
  bateria limite "3-CNF n=5, m=21"  [cnf 5 21 s  | s <- [1..20]]
  bateria limite "3-CNF n=8, m=34"  [cnf 8 34 s  | s <- [1..10]]
  bateria limite "3-CNF n=12, m=51" [cnf 12 51 s | s <- [1..10]]
  -- Retracción: eliminar la mitad de las variables de una 3-CNF con 16 variables
  printf "\nRetracción de 3-CNF n=16, m=40 a las variables x0..x7 (5 instancias)\n"
  mapM_ (\s -> do
           let t = cnf 16 40 s
           t0 <- getCPUTime
           r <- timeout (limite * 1000000) (evaluate (length (show (retraccion t (map (('x':) . show) [0..7 :: Int])))))
           t1 <- getCPUTime
           case r of
             Just n  -> printf "  semilla %d: %.3f s (%d caracteres)\n" s (fromIntegral (t1 - t0) / 1e12 :: Double) n
             Nothing -> printf "  semilla %d: sin terminar\n" s)
        [1..5 :: Int]
