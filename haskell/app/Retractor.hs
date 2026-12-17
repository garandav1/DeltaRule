-- Retractor.hs
-- Programa de línea de órdenes: traducción de app/App.scala
-- ("Implication Retractor", github.com/Truji92/Logic).
--
-- Uso:
--   retractor FICHERO -v A,B,...   [-t] [-o] [-T] [--version1 | --original | --opt]
--   retractor FICHERO -l A,B,...   [-o] [-T]
--
--   FICHERO   una implicación por línea, "a,b=>c" (como en Scala)
--   -v        atributos que se eliminan, en ese orden
--   -l        retracción al sublenguaje dado (orden elegido por heurística)
--   -t        traza: muestra el resultado de cada paso
--   -o        muestra también el resultado en formato Otter
--   -T        muestra el tiempo de ejecución
--   --version1  algoritmo básico (V1 de Scala)
--   --original  V2 de Scala sin la corrección de los hechos (para comparar)
--   --opt       versión optimizada
--   Por defecto se usa V2 con la corrección de los hechos.
-- ---------------------------------------------------------------------

module Main (main) where

import Control.Exception (evaluate)
import Control.Monad (forM_, when)
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hSetEncoding, stdout, utf8)
import Text.Printf (printf)

import Implicaciones

data Config = Config
    { fichero  :: Maybe FilePath
    , quitarV  :: Maybe [Atributo]
    , lenguajeL :: Maybe [Atributo]
    , otter    :: Bool
    , traza    :: Bool
    , tiempo   :: Bool
    , version  :: Version }

configInicial :: Config
configInicial = Config Nothing Nothing Nothing False False False V2

leerArgs :: [String] -> Config -> Either String Config
leerArgs [] c = Right c
leerArgs ("-v" : xs : r) c = leerArgs r c { quitarV = Just (separar xs) }
leerArgs ("-l" : xs : r) c = leerArgs r c { lenguajeL = Just (separar xs) }
leerArgs ("-o" : r) c = leerArgs r c { otter = True }
leerArgs ("-t" : r) c = leerArgs r c { traza = True }
leerArgs ("-T" : r) c = leerArgs r c { tiempo = True }
leerArgs ("--version1" : r) c = leerArgs r c { version = V1 }
leerArgs ("--original" : r) c = leerArgs r c { version = V2SinCorregir }
leerArgs ("--opt" : r) c = leerArgs r c { version = Opt }
leerArgs (x : r) c
    | take 1 x /= "-", fichero c == Nothing = leerArgs r c { fichero = Just x }
    | otherwise = Left ("Opción desconocida: " ++ x)

separar :: String -> [String]
separar s = case break (== ',') s of
              (a, ',' : r) -> a : separar r
              (a, _)       -> [a | not (null a)]

uso :: String
uso = unlines
    [ "Uso: retractor FICHERO -v A,B,... [-t] [-o] [-T] [--version1 | --original | --opt]"
    , "     retractor FICHERO -l A,B,... [-o] [-T]" ]

linea :: IO ()
linea = putStrLn "\n===================================="

mostrar :: Bool -> [Imp] -> IO ()
mostrar conOtter g = do
    putStrLn ("Tamaño " ++ show (length g) ++ "\n")
    forM_ (zip [0 :: Int ..] g) $ \(i, c) -> putStrLn (show i ++ ". " ++ mostrarImp c)
    when conOtter $ do
        putStrLn "\nOtter\n"
        mapM_ (putStrLn . aOtter) g

main :: IO ()
main = do
    hSetEncoding stdout utf8
    args <- getArgs
    case leerArgs args configInicial of
      Left e -> putStrLn (e ++ "\n" ++ uso) >> exitFailure
      Right cfg -> case (fichero cfg, quitarV cfg, lenguajeL cfg) of
        (Just f, qs, ls) | qs /= Nothing || ls /= Nothing -> do
          texto <- readFile f
          case leerImps texto of
            Left es -> putStrLn ("\nError al leer el fichero:\n" ++ unlines es) >> exitFailure
            Right g -> ejecutar cfg g
        _ -> putStr uso >> exitFailure

ejecutar :: Config -> [Imp] -> IO ()
ejecutar cfg g = do
    when (traza cfg) $ do
        putStrLn "Inicial:"
        mostrar (otter cfg) g
        linea
    t0 <- getCPUTime
    r <- case (quitarV cfg, lenguajeL cfg) of
      (_, Just l) -> evaluate (forzar (retraccionImp g l))
      (Just qs, _) -> pasos qs g
      _ -> return g
    t1 <- getCPUTime
    linea
    putStrLn "RESULTADO"
    putStrLn "===================================="
    putStrLn ""
    mostrar (otter cfg) r
    when (tiempo cfg) $
        printf "\n Tiempo de ejecución (ms): \n %.1f \n" (fromIntegral (t1 - t0) / 1e9 :: Double)
    linea
  where
    pasos [] h = return h
    pasos (x : xs) h = do
        h' <- evaluate (forzar (eliminarAtributo (version cfg) x h))
        when (traza cfg) $ do
            putStrLn ("Eliminando " ++ x)
            mostrar (otter cfg) h'
            linea
        pasos xs h'
    forzar h = length (concatMap mostrarImp h) `seq` h
