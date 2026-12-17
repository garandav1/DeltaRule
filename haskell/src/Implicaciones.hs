-- Implicaciones.hs
-- Retracción conservativa de conjuntos de implicaciones (bases de Stem)
-- mediante la regla de independencia sobre implicaciones (regla dc).
-- Gonzalo A. Aranda-Corral
--
-- Traducción a Haskell de polynomial/ImplicationRetractor.scala
-- (github.com/Truji92/Logic, commit a27aa24), con dos cambios:
--   * la versión V2 conserva los hechos (0 -> Y), que el original pierde;
--   * se añade una versión optimizada (Opt), ver abajo.
--
-- Referencias:
--   [CLA08] G. A. Aranda-Corral, J. Borrego-Díaz, M. M. Fernández-Lebrón.
--           Extending Attribute Exploration by Means of Boolean
--           Derivatives. CLA 2008.
--   [Cap19] G. A. Aranda-Corral, J. Borrego-Díaz, J. Galán-Páez.
--           On Experimental Efficiency for Retraction Operator to Stem
--           Basis. SCI 796, pp. 73-79 (2019). Lema 1.
--
-- Una implicación Y1 -> Y2 se interpreta como la fórmula /\Y1 --> /\Y2.
-- Se guarda normalizada: el consecuente no repite atributos del
-- antecedente. Un modelo es el conjunto de atributos verdaderos.
--
-- La regla dc del Lema 1 de [Cap19] NO es correcta tal como está
-- enunciada cuando los consecuentes tienen varios atributos (ver
-- deltaArticulo y los contraejemplos de las propiedades). deltaC es la
-- versión corregida: dc_p(C1, C2) equivale a "existe p (C1 /\ C2)".
-- El código Scala sí era correcto a nivel de conjunto (deltaScala): trata
-- aparte el par (C, C) y su resolvente devuelve las dos implicaciones.
-- ---------------------------------------------------------------------

module Implicaciones
    ( -- * Implicaciones
      Atributo
    , Imp
    , antecedente
    , consecuente
    , implicacion
    , (|->)
    , atributosImp
    , atributosImps
    , contiene
    , esTrivial
    , esHecho
      -- * Semántica
    , satisface
    , esModeloImps
    , cierre
    , consecuenciaImp
    , modelosSobre
    , equivalentesSobre
    , proyeccion
    , aFormula
    , aFormulas
      -- * Regla de independencia sobre implicaciones
    , deltaC
    , deltaArticulo
    , deltaScala
    , selfDelta
      -- * Eliminación de atributos (retracción)
    , Version (..)
    , eliminarAtributo
    , eliminarAtributos
    , retraccionImp
      -- * Formato de ficheros (como la versión Scala)
    , leerImp
    , leerImps
    , mostrarImp
    , aOtter
      -- * Generadores y propiedades
    , universo
    , genImp
    , genImpHorn
    , genImps
    , prop_deltaC_exacta
    , prop_deltaScala_conjunto
    , prop_deltaArticulo_horn
    , prop_eliminar_exacta
    , prop_eliminar_igual_polinomios
    , prop_versiones_equivalentes
    ) where

import Data.Char (isAlphaNum, isSpace)
import Data.List (foldl', intercalate, minimumBy, sortOn, subsequences)
import Data.Ord (comparing)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Test.QuickCheck

import Logica (FProp (..), (-->), (/\), equivalentes)
import Retraccion (eliminar)

-- ---------------------------------------------------------------------
-- Implicaciones
-- ---------------------------------------------------------------------

type Atributo = String

-- Implicación normalizada: consecuente y antecedente disjuntos.
data Imp = Imp { antecedente :: S.Set Atributo
               , consecuente :: S.Set Atributo }
           deriving (Eq, Ord)

instance Show Imp where
    show c = "(" ++ mostrarImp c ++ ")"

-- (implicacion a b) es la implicación a -> b normalizada.
implicacion :: S.Set Atributo -> S.Set Atributo -> Imp
implicacion a b = Imp a (b `S.difference` a)

-- Notación cómoda:  ["a","b"] |-> ["c"]
(|->) :: [Atributo] -> [Atributo] -> Imp
xs |-> ys = implicacion (S.fromList xs) (S.fromList ys)
infix 4 |->

atributosImp :: Imp -> S.Set Atributo
atributosImp (Imp a b) = a `S.union` b

atributosImps :: [Imp] -> S.Set Atributo
atributosImps = S.unions . map atributosImp

contiene :: Atributo -> Imp -> Bool
contiene x c = x `S.member` atributosImp c

-- Una implicación con consecuente vacío es la fórmula T.
esTrivial :: Imp -> Bool
esTrivial = S.null . consecuente

-- Un hecho es una implicación con antecedente vacío: 0 -> Y.
esHecho :: Imp -> Bool
esHecho = S.null . antecedente

-- ---------------------------------------------------------------------
-- Semántica
-- ---------------------------------------------------------------------

satisface :: S.Set Atributo -> Imp -> Bool
satisface m (Imp a b) = not (a `S.isSubsetOf` m) || b `S.isSubsetOf` m

esModeloImps :: S.Set Atributo -> [Imp] -> Bool
esModeloImps m = all (satisface m)

-- (cierre g x) es el menor superconjunto de x cerrado para g.
cierre :: [Imp] -> S.Set Atributo -> S.Set Atributo
cierre g x
    | x' == x   = x
    | otherwise = cierre g x'
  where x' = foldl' (\m (Imp a b) -> if a `S.isSubsetOf` m then m `S.union` b else m) x g

-- g |= c
consecuenciaImp :: [Imp] -> Imp -> Bool
consecuenciaImp g (Imp a b) = b `S.isSubsetOf` cierre g a

-- Modelos de g entre los subconjuntos de u (exponencial; para pruebas).
modelosSobre :: [Atributo] -> [Imp] -> [S.Set Atributo]
modelosSobre u g = [m | xs <- subsequences u, let m = S.fromList xs, esModeloImps m g]

equivalentesSobre :: [Atributo] -> [Imp] -> [Imp] -> Bool
equivalentesSobre u g h = S.fromList (modelosSobre u g) == S.fromList (modelosSobre u h)

-- Modelos de "existe qs (/\ g)" sobre u \ qs: proyección de los modelos de g.
proyeccion :: [Atributo] -> [Atributo] -> [Imp] -> S.Set (S.Set Atributo)
proyeccion u qs g = S.fromList [m `S.difference` S.fromList qs | m <- modelosSobre u g]

aFormula :: Imp -> FProp
aFormula (Imp a b) = conjA a --> conjA b
  where conjA s | S.null s  = T
                | otherwise = foldr1 (/\) (map Atom (S.toList s))

aFormulas :: [Imp] -> [FProp]
aFormulas = map aFormula

conjF :: [FProp] -> FProp
conjF [] = T
conjF fs = foldr1 (/\) fs

-- ---------------------------------------------------------------------
-- Regla de independencia sobre implicaciones
-- ---------------------------------------------------------------------

quitar :: Atributo -> Imp -> Imp
quitar x (Imp a b) = Imp (S.delete x a) (S.delete x b)

-- Resolvente de C1 = Y1 -> Y2 (x en Y2) y C2 = Z1 -> Z2 (x en Z1):
-- Y1 U (Z1 \ {x}) -> Z2.
resolvente :: Atributo -> Imp -> Imp -> Imp
resolvente x (Imp a1 _) (Imp a2 b2) = implicacion (a1 `S.union` S.delete x a2) b2

enA, enB :: Atributo -> Imp -> Bool
enA x c = x `S.member` antecedente c
enB x c = x `S.member` consecuente c

-- Lema 1 de [Cap19] corregido. dc_x(C1, C2) equivale a existe x (C1 /\ C2).
-- La lista vacía representa T.
deltaC :: Atributo -> Imp -> Imp -> [Imp]
deltaC x c1 c2
    | not (contiene x c1) && not (contiene x c2) = [c1, c2]
    | enA x c1 && not (contiene x c2)            = [c2]
    | enA x c2 && not (contiene x c1)            = [c1]
    | enB x c1 && not (contiene x c2)            = [quitar x c1, c2]
    | enB x c2 && not (contiene x c1)            = [quitar x c2, c1]
    | enA x c1 && enA x c2                       = []
    | enB x c1 && enB x c2                       = [quitar x c1, quitar x c2]
    | enA x c1                                   = [resolvente x c2 c1, quitar x c2]
    | otherwise                                  = [resolvente x c1 c2, quitar x c1]

-- Lema 1 tal como está enunciado en [Cap19] (y [CLA08]). Es correcto si
-- los consecuentes tienen un solo atributo (Horn), pero no en general.
deltaArticulo :: Atributo -> Imp -> Imp -> [Imp]
deltaArticulo x c1 c2
    | not (contiene x c1) && not (contiene x c2) = [c1, c2]
    | enA x c1 && not (contiene x c2)            = [c2]
    | enA x c2 && not (contiene x c1)            = [c1]
    | enB x c1 && not (contiene x c2)            = [quitar x c1, c2]
    | enB x c2 && not (contiene x c1)            = [quitar x c2, c1]
    | enA x c1 && enA x c2                       = []
    | enB x c1 && enB x c2                       = []
    | enA x c1                                   = [resolvente x c2 c1]
    | otherwise                                  = [resolvente x c1 c2]

-- Regla de ImplicationRetractor.scala (delta y selfDelta). Par a par no
-- es exacta (da T si x está en los dos consecuentes), pero lo es a nivel de
-- conjunto porque también se emparejan (C1, C1) y (C2, C2).
deltaScala :: Atributo -> Imp -> Imp -> [Imp]
deltaScala x c1 c2
    | c1 == c2                                   = selfDelta x c1
    | not (contiene x c2) = if not (contiene x c1) then [c1, c2]
                            else if enA x c1 then [c2]
                            else [quitar x c1, c2]
    | not (contiene x c1) = if enA x c2 then [c1] else [quitar x c2, c1]
    | (enA x c1 && enA x c2) || (enB x c1 && enB x c2) = []
    | enA x c2 && enB x c1                       = [quitar x c1, resolvente x c1 c2]
    | otherwise                                  = [quitar x c2, resolvente x c2 c1]

selfDelta :: Atributo -> Imp -> [Imp]
selfDelta x c
    | not (contiene x c) = [c]
    | enA x c            = []
    | otherwise          = [quitar x c]

-- ---------------------------------------------------------------------
-- Eliminación de atributos
-- ---------------------------------------------------------------------

-- V1             : removeVarV1 de Scala (todos los pares, regla deltaScala).
-- V2             : removeVar de Scala con la corrección de los hechos.
-- V2SinCorregir  : removeVar de Scala tal cual (pierde los hechos).
-- Opt            : versión optimizada (ver eliminarOpt).
data Version = V1 | V2 | V2SinCorregir | Opt
               deriving (Eq, Show, Read, Enum, Bounded)

eliminarAtributo :: Version -> Atributo -> [Imp] -> [Imp]
eliminarAtributo V1            x g = S.toList (eliminarV1 x (S.fromList g))
eliminarAtributo V2            x g = S.toList (eliminarV2 True  x (S.fromList g))
eliminarAtributo V2SinCorregir x g = S.toList (eliminarV2 False x (S.fromList g))
eliminarAtributo Opt           x g = eliminarOpt x g

-- Elimina los atributos en el orden dado (como ImplicationRetractor.run).
eliminarAtributos :: Version -> [Atributo] -> [Imp] -> [Imp]
eliminarAtributos v xs g = foldl' (flip (eliminarAtributo v)) g xs

-- Pares (C_i, C_j) con i <= j.
paresDiag :: [a] -> [(a, a)]
paresDiag []       = []
paresDiag (c : cs) = (c, c) : [(c, d) | d <- cs] ++ paresDiag cs

eliminarV1 :: Atributo -> S.Set Imp -> S.Set Imp
eliminarV1 x g = S.fromList (concat [deltaScala x c d | (c, d) <- paresDiag (S.toList g)])

-- removeVar de Scala. En cada paso se quitan las implicaciones triviales y
-- los hechos 0 -> Y, cuyos atributos se borran al final de todas las
-- demás. El original descarta el hecho; con corregir = True se conserva.
eliminarV2 :: Bool -> Atributo -> S.Set Imp -> S.Set Imp
eliminarV2 corregir x g = S.fromList hechos `S.union` resto
  where
    nuevas    = concat [deltaScala x c d | (c, d) <- paresDiag (S.toList g)]
    ignorables = S.unions [consecuente c | c <- nuevas, esHecho c]
    optimizadas = [c | c <- nuevas, not (esHecho c), not (esTrivial c)]
    resto = S.fromList [c' | c <- optimizadas
                           , let c' = implicacion (antecedente c `S.difference` ignorables)
                                                  (consecuente c `S.difference` ignorables)
                           , not (esTrivial c')]
    hechos = [Imp S.empty ignorables | corregir, not (S.null ignorables)]

-- Versión optimizada. Por la regla corregida, eliminar x de g es:
--   * las implicaciones sin x, sin cambios (Prop. 3.2 de [Calc09]);
--   * Y1 -> Y2 \ {x} para cada implicación con x en el consecuente;
--   * los resolventes de cada C1 con x en el consecuente y cada C2 con x en
--     el antecedente (es la eliminación de Davis-Putnam para implicaciones).
-- Después se simplifica sin cambiar la teoría (simplificar).
eliminarOpt :: Atributo -> [Imp] -> [Imp]
eliminarOpt x g = simplificar (sinX ++ map (quitar x) pos ++ [resolvente x c d | c <- pos, d <- neg])
  where
    sinX = filter (not . contiene x) g
    pos  = filter (enB x) g
    neg  = filter (enA x) g

-- Simplificación (todas las transformaciones conservan los modelos):
--   1. Se propagan los hechos: si 0 -> Y, los atributos de Y se borran de
--      las demás implicaciones; se guarda un único hecho 0 -> Y.
--   2. Se quitan las implicaciones triviales y las repetidas.
--   3. Se juntan las implicaciones con el mismo antecedente.
--   4. Se quitan las implicaciones que se deducen de otra sola:
--      A -> B se deduce de A' -> B' si A' esta contenido en A y B en A U B'.
simplificar :: [Imp] -> [Imp]
simplificar g0 = hechos ++ subsumir juntas
  where
    (y, g1) = propagar S.empty g0
    hechos  = [Imp S.empty y | not (S.null y)]
    juntas  = [Imp a b | (a, b) <- M.toList (M.fromListWith S.union
                                    [(antecedente c, consecuente c) | c <- g1]), not (S.null b)]
    propagar ys g
        | S.null nuevos = (ys, filter (not . esTrivial) g)
        | otherwise     = propagar ys' [ implicacion (antecedente c `S.difference` ys')
                                                      (consecuente c `S.difference` ys')
                                       | c <- g, not (esHecho c) ]
      where nuevos = S.unions [consecuente c | c <- g, esHecho c] `S.difference` ys
            ys'    = ys `S.union` S.unions [consecuente c | c <- g, esHecho c]

subsumir :: [Imp] -> [Imp]
subsumir g = [c | (i, c) <- ig, not (any (\(j, d) -> j /= i && implica d c && (not (implica c d) || j < i)) ig)]
  where
    ig = zip [0 :: Int ..] (sortOn (S.size . antecedente) g)
    implica (Imp a' b') (Imp a b) = a' `S.isSubsetOf` a && b `S.isSubsetOf` (a `S.union` b')

-- (retraccionImp g l) es la retracción conservativa [g, l]: un conjunto
-- de implicaciones en el lenguaje l con las mismas consecuencias en l que
-- g. Elimina primero el atributo que produce menos resolventes.
retraccionImp :: [Imp] -> [Atributo] -> [Imp]
retraccionImp g l = go (S.toList (atributosImps g `S.difference` S.fromList l)) (simplificar g)
  where
    go [] h = h
    go xs h = go (filter (/= x) xs) (eliminarOpt x h)
      where x = minimumBy (comparing coste) xs
            coste z = length (filter (enB z) h) * length (filter (enA z) h)

-- ---------------------------------------------------------------------
-- Formato de ficheros (App.scala): una implicación por línea, "a,b=>c".
-- Los espacios se ignoran; cualquiera de los lados puede estar vacío.
-- ---------------------------------------------------------------------

leerImp :: String -> Either String Imp
leerImp linea = case partir (filter (not . isSpace) linea) of
    Just (izq, der) -> do a <- atributosDe izq
                          b <- atributosDe der
                          return (implicacion (S.fromList a) (S.fromList b))
    Nothing -> Left ("Error al leer " ++ linea)
  where
    partir s = case breakOn s of
                 (i, '=' : '>' : d) -> Just (i, d)
                 _                  -> Nothing
    breakOn s = go "" s
      where go acc r@('=' : '>' : _) = (reverse acc, r)
            go acc (ch : r)          = go (ch : acc) r
            go acc []                = (reverse acc, [])
    atributosDe "" = Right []
    atributosDe s
        | all valido xs && not (any null xs) = Right xs
        | otherwise                          = Left ("Error al leer " ++ linea)
      where xs = separar s
    valido = all (\ch -> isAlphaNum ch || ch == '_')
    separar s = case break (== ',') s of
                  (a, ',' : r) -> a : separar r
                  (a, _)       -> [a]

-- Lee un fichero completo; devuelve los errores si los hay.
leerImps :: String -> Either [String] [Imp]
leerImps texto = case [e | Left e <- rs] of
                   [] -> Right (S.toList (S.fromList [c | Right c <- rs]))
                   es -> Left es
  where rs = map leerImp (filter (not . all isSpace) (lines texto))

mostrarImp :: Imp -> String
mostrarImp (Imp a b) = intercalate ", " (S.toList a) ++ " => " ++ intercalate ", " (S.toList b)

-- Formato de Otter (toOtter de Scala).
aOtter :: Imp -> String
aOtter (Imp a b) = "((" ++ lado a ++ ") -> (" ++ lado b ++ "))."
  where lado s | S.null s  = " $T "
               | otherwise = intercalate " & " (S.toList s)

-- ---------------------------------------------------------------------
-- Generadores y propiedades
-- ---------------------------------------------------------------------

universo :: [Atributo]
universo = ["p", "q", "r", "s", "t"]

genImp :: Gen Imp
genImp = do
    a <- sublistOf universo
    b <- sublistOf (filter (`notElem` a) universo)
    return (a |-> b)

-- Implicaciones de Horn: consecuente con un atributo como máximo.
genImpHorn :: Gen Imp
genImpHorn = do
    a <- sublistOf universo
    let resto = filter (`notElem` a) universo
    b <- if null resto then return [] else oneof [return [], (: []) <$> elements resto]
    return (a |-> b)

genImps :: Gen Imp -> Gen [Imp]
genImps gen = do
    n <- choose (1, 6)
    vectorOf n gen

-- Conjunción de una lista de implicaciones dada por la regla, a nivel de
-- conjunto: todos los pares (C_i, C_j) con i <= j.
porPares :: (Atributo -> Imp -> Imp -> [Imp]) -> Atributo -> [Imp] -> [Imp]
porPares regla x g = concat [regla x c d | (c, d) <- paresDiag g]

-- dc_p(C1, C2) es exactamente "existe p (C1 /\ C2)".
prop_deltaC_exacta :: Property
prop_deltaC_exacta = forAll genImp $ \c1 -> forAll genImp $ \c2 ->
    S.fromList (modelosSobre u (deltaC "p" c1 c2)) == proyeccion universo ["p"] [c1, c2]
  where u = filter (/= "p") universo

-- La regla de Scala es exacta a nivel de conjunto.
prop_deltaScala_conjunto :: Property
prop_deltaScala_conjunto = forAll (genImps genImp) $ \g ->
    let g' = S.toList (S.fromList g)
    in S.fromList (modelosSobre u (porPares deltaScala "p" g')) == proyeccion universo ["p"] g'
  where u = filter (/= "p") universo

-- La regla del artículo es exacta para implicaciones de Horn.
prop_deltaArticulo_horn :: Property
prop_deltaArticulo_horn = forAll (genImps genImpHorn) $ \g ->
    S.fromList (modelosSobre u (porPares deltaArticulo "p" g)) == proyeccion universo ["p"] g
  where u = filter (/= "p") universo

-- Cada versión de la eliminación calcula "existe qs (/\ g)".
prop_eliminar_exacta :: Version -> Property
prop_eliminar_exacta v = forAll (genImps genImp) $ \g -> forAll (sublistOf universo) $ \qs ->
    let u = filter (`notElem` qs) universo
        r = eliminarAtributos v qs g
    in not (any (\c -> any (`contiene` c) qs) r)
       && S.fromList (modelosSobre u r) == proyeccion universo qs g

-- La retracción por implicaciones coincide con la de polinomios (v2.1).
prop_eliminar_igual_polinomios :: Property
prop_eliminar_igual_polinomios = forAll (genImps genImp) $ \g -> forAll (sublistOf universo) $ \qs ->
    equivalentes (conjF (aFormulas (eliminarAtributos Opt qs g))) (conjF (eliminar qs (aFormulas g)))

-- V1, V2 y Opt dan teorías equivalentes; retraccionImp también.
prop_versiones_equivalentes :: Property
prop_versiones_equivalentes = forAll (genImps genImp) $ \g -> forAll (sublistOf universo) $ \qs ->
    let u = filter (`notElem` qs) universo
        r1 = eliminarAtributos V1 qs g
        resto = [eliminarAtributos v qs g | v <- [V2, Opt]] ++ [retraccionImp g u]
    in all (equivalentesSobre u r1) resto
