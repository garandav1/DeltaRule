-- FCA.hs
-- Contextos formales, operador de cierre, NextClosure y base de Stem
-- (Duquenne-Guigues). Sustituye a conexp.jar y Aleatorio.jar, que usaba la
-- versión Scala para generar las bases de los experimentos.
-- Gonzalo A. Aranda-Corral
--
-- Resultado que motiva [Cap19]: si K es un contexto y L' un subconjunto
-- de atributos, la retracción conservativa de la base de Stem de K a L'
-- tiene como modelos exactamente las intensiones del contexto K|L'
-- (prop_retraccion_contexto).
-- ---------------------------------------------------------------------

module FCA
    ( -- * Contextos
      Contexto
    , contexto
    , objetos
    , atributosC
    , intension
    , restringir
      -- * Cierre
    , extension
    , cierreC
    , esIntension
    , intensiones
      -- * Base de Stem
    , siguienteCierre
    , baseStem
    , pseudoIntensiones
      -- * Contextos aleatorios (como Aleatorio.jar)
    , contextoAleatorio
    , genContexto
      -- * Propiedades
    , prop_stem_valida
    , prop_stem_completa
    , prop_stem_pseudointensiones
    , prop_retraccion_contexto
    , prop_retraccion_contexto_V1
    ) where

import Data.List (foldl')
import qualified Data.Set as S
import Test.QuickCheck
import Test.QuickCheck.Gen (unGen)
import Test.QuickCheck.Random (mkQCGen)

import Implicaciones

-- ---------------------------------------------------------------------
-- Contextos
-- ---------------------------------------------------------------------

-- Contexto formal: atributos (en orden) y, para cada objeto, su intensión.
data Contexto = Contexto { atributosC :: [Atributo]
                         , filas      :: [(String, S.Set Atributo)] }

instance Show Contexto where
    show k = unlines (cabecera : map fila (filas k))
      where cabecera = unwords ("" : atributosC k)
            fila (o, xs) = unwords (o : [if a `S.member` xs then "x" else "." | a <- atributosC k])

contexto :: [Atributo] -> [(String, [Atributo])] -> Contexto
contexto as os = Contexto as [(o, S.fromList (filter (`elem` as) xs)) | (o, xs) <- os]

objetos :: Contexto -> [String]
objetos = map fst . filas

-- Intensión de un objeto.
intension :: Contexto -> String -> S.Set Atributo
intension k o = maybe S.empty id (lookup o (filas k))

-- K|L': los mismos objetos con solo los atributos de L'.
restringir :: [Atributo] -> Contexto -> Contexto
restringir l k = Contexto (filter (`elem` l) (atributosC k))
                          [(o, S.filter (`elem` l) xs) | (o, xs) <- filas k]

-- ---------------------------------------------------------------------
-- Cierre
-- ---------------------------------------------------------------------

-- Objetos que tienen todos los atributos de x (x').
extension :: Contexto -> S.Set Atributo -> [String]
extension k x = [o | (o, ys) <- filas k, x `S.isSubsetOf` ys]

-- x'' : atributos comunes a los objetos que tienen x.
cierreC :: Contexto -> S.Set Atributo -> S.Set Atributo
cierreC k x = foldl' S.intersection (S.fromList (atributosC k))
                     [ys | (_, ys) <- filas k, x `S.isSubsetOf` ys]

esIntension :: Contexto -> S.Set Atributo -> Bool
esIntension k x = cierreC k x == x

-- Todas las intensiones, en orden léctico.
intensiones :: Contexto -> [S.Set Atributo]
intensiones k = enumerar (atributosC k) (cierreC k) (cierreC k S.empty)

-- ---------------------------------------------------------------------
-- NextClosure y base de Stem
-- ---------------------------------------------------------------------

-- (siguienteCierre m cl a): el siguiente conjunto cerrado para cl después de
-- a en el orden léctico definido por la lista de atributos m (Ganter).
siguienteCierre :: [Atributo] -> (S.Set Atributo -> S.Set Atributo) -> S.Set Atributo
                -> Maybe (S.Set Atributo)
siguienteCierre m cl a = go (reverse (zip [0 :: Int ..] m))
  where
    menores i = S.fromList (take i m)
    go [] = Nothing
    go ((i, x) : resto)
        | x `S.member` a = go resto
        | otherwise =
            let base = (a `S.intersection` menores i) `S.union` S.singleton x
                b    = cl base
            in if (b `S.difference` a) `S.intersection` menores i == S.empty
                  then Just b
                  else go resto

enumerar :: [Atributo] -> (S.Set Atributo -> S.Set Atributo) -> S.Set Atributo -> [S.Set Atributo]
enumerar m cl a = a : maybe [] (enumerar m cl) (siguienteCierre m cl a)

-- Base de Stem (Duquenne-Guigues) con el algoritmo de Ganter: se recorren en
-- orden léctico los conjuntos cerrados para las implicaciones ya halladas;
-- los que no son intensiones son las pseudo-intensiones P, y dan P -> P''.
baseStem :: Contexto -> [Imp]
baseStem k = go [] S.empty
  where
    m = atributosC k
    todos = S.fromList m
    go l a =
        let l' = if cierreC k a /= a then l ++ [implicacion a (cierreC k a)] else l
        in if a == todos then l'
           else case siguienteCierre m (cierre l') a of
                  Just b  -> go l' b
                  Nothing -> l'

pseudoIntensiones :: Contexto -> [S.Set Atributo]
pseudoIntensiones = map antecedente . baseStem

-- ---------------------------------------------------------------------
-- Contextos aleatorios
-- ---------------------------------------------------------------------

-- (contextoAleatorio semilla nObj nAtr densidad): cada objeto tiene cada
-- atributo con probabilidad densidad. Atributos A0, A1, ... como en Scala.
contextoAleatorio :: Int -> Int -> Int -> Double -> Contexto
contextoAleatorio semilla nObj nAtr d = unGen (genContexto nObj nAtr d) (mkQCGen semilla) 30

genContexto :: Int -> Int -> Double -> Gen Contexto
genContexto nObj nAtr d = do
    let as = ["A" ++ show i | i <- [0 .. nAtr - 1]]
    os <- mapM (\i -> do xs <- filterM' as
                         return ("O" ++ show i, xs)) [0 .. nObj - 1]
    return (contexto as os)
  where
    filterM' as = fmap concat (mapM (\x -> do r <- choose (0, 1 :: Double)
                                              return [x | r < d]) as)

-- ---------------------------------------------------------------------
-- Propiedades
-- ---------------------------------------------------------------------

genContextoPeq :: Gen Contexto
genContextoPeq = do
    nO <- choose (0, 7)
    nA <- choose (1, 6)
    d  <- elements [0.2, 0.4, 0.6, 0.8]
    genContexto nO nA d

subconjuntos :: [a] -> [[a]]
subconjuntos []       = [[]]
subconjuntos (x : xs) = let r = subconjuntos xs in r ++ map (x :) r

-- Cada implicación de la base es válida en el contexto.
prop_stem_valida :: Property
prop_stem_valida = forAll genContextoPeq $ \k ->
    and [satisface (intension k o) c | c <- baseStem k, o <- objetos k]

-- La base es completa: su cierre es el del contexto en todo conjunto.
prop_stem_completa :: Property
prop_stem_completa = forAll genContextoPeq $ \k ->
    let b = baseStem k
    in and [cierre b x == cierreC k x | xs <- subconjuntos (atributosC k), let x = S.fromList xs]

-- Los antecedentes son exactamente las pseudo-intensiones (definición
-- directa: P no es intensión y contiene el cierre de toda pseudo-intensión
-- contenida estrictamente en P).
prop_stem_pseudointensiones :: Property
prop_stem_pseudointensiones = forAll genContextoPeq $ \k ->
    let todos = map S.fromList (subconjuntos (atributosC k))
        pseudo = foldl' (\ps p -> if esPseudo ps p then p : ps else ps) []
                        (sortOnSize todos)
        esPseudo ps p = not (esIntension k p)
                        && and [cierreC k q `S.isSubsetOf` p | q <- ps, q `S.isProperSubsetOf` p]
    in S.fromList (pseudoIntensiones k) == S.fromList pseudo
  where sortOnSize = map snd . S.toList . S.fromList . map (\x -> (S.size x, x))

-- La retracción de la base de Stem de K a L' tiene por modelos las
-- intensiones de K|L' (mismo operador de cierre).
prop_retraccion_contexto :: Property
prop_retraccion_contexto = forAll genContextoPeq $ \k ->
    forAll (sublistOf (atributosC k)) $ \l ->
    let r  = retraccionImp (baseStem k) l
        kl = restringir l k
    in all ((`elem` l)) (S.toList (atributosImps r))
       && and [cierre r x == cierreC kl x | xs <- subconjuntos l, let x = S.fromList xs]

-- Lo mismo con la versión V1 (la de Scala sin optimizar).
prop_retraccion_contexto_V1 :: Property
prop_retraccion_contexto_V1 = forAll genContextoPeq $ \k ->
    forAll (sublistOf (atributosC k)) $ \l ->
    let qs = filter (`notElem` l) (atributosC k)
        r  = filter (not . esTrivial) (eliminarAtributos V1 qs (baseStem k))
        kl = restringir l k
    in and [cierre r x == cierreC kl x | xs <- subconjuntos l, let x = S.fromList xs]
