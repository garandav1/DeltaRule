-- Retraccion.hs
-- Retracción conservativa de teorías proposicionales mediante la regla de
-- independencia, y procedimiento de decisión optimizado.
-- Gonzalo A. Aranda-Corral
--
-- Referencia: G. A. Aranda-Corral, J. Borrego-Díaz, M. M. Fernández-Lebrón.
-- "Conservative Retractions of Propositional Logic Theories by Means of
-- Boolean Derivatives: Theoretical Foundations". Calculemus 2009,
-- LNAI 5625, pp. 45-58.  [Calc09]
--
-- Optimizaciones respecto a deltaRefutable (todas justificadas en [Calc09]):
--   1. Se trabaja con polinomios: pi . theta es la identidad.
--   2. Los polinomios se guardan en un conjunto: como F == G sii
--      pi(F) = pi(G), se identifican las fórmulas equivalentes, no solo
--      las iguales. Se descartan los 1 y se para en cuanto aparece el 0.
--   3. Al eliminar x solo se emparejan los polinomios que contienen x; el
--      resto pasa sin cambios (Prop. 3.2 y 3.3).
--   4. Se elimina primero la variable que aparece en menos polinomios
--      (las d_p conmutan, Sec. 6).
--   5. Se usa deltap' (3 productos) y la aritmética lineal de Polinomios.
-- ---------------------------------------------------------------------

module Retraccion
    ( -- * Retracción conservativa
      retraccion
    , eliminar
    , retraccionP
    , eliminarP
    , lenguaje
      -- * Decisión
    , refutable
    , demostrable
    , teorema
    , demostrableLocal
      -- * Fusión de teorías (Sec. 7)
    , fusionables
    , fusionJerarquica
      -- * Utilidades
    , existe
      -- * Propiedades
    , prop_retraccion_lenguaje
    , prop_retraccion_correcta
    , prop_retraccion_exacta
    , prop_eliminar_igual_saturacion
    , prop_refutable
    , prop_refutable_deltaRefutable
    , prop_demostrable
    , prop_teorema
    , prop_localizacion
    , prop_fusionables
    , prop_fusionJerarquica_T1
    , prop_fusionJerarquica_T2
    ) where

import Data.List (nub, sort, (\\), intersect)
import qualified Data.Map.Strict as Mp
import qualified Data.Set as S
import Test.QuickCheck
import Logica
import Polinomios
import Simplificacion (simplificaPF)

-- ---------------------------------------------------------------------
-- Eliminación de variables sobre polinomios
-- ---------------------------------------------------------------------

-- Conjunto de polinomios sin el 1.
normaliza :: [Polinomio] -> S.Set Polinomio
normaliza = S.delete uno . S.fromList

contiene :: Variable -> Polinomio -> Bool
contiene x (P ms) = any (\(M vs) -> x `elem` vs) ms

-- (pasoP x ps) es d_x[ps], usando la Prop. 3.2/3.3.
pasoP :: Variable -> S.Set Polinomio -> S.Set Polinomio
pasoP x ps = sinX `S.union` normaliza [deltap' a b x | (a,b) <- pares (S.toList conX)]
  where (conX, sinX) = S.partition (contiene x) ps

-- (eliminarP qs ps) es d_Q[ps]: elimina de ps las variables de qs.
-- El resultado no contiene ninguna variable de qs. Si es [cero], la teoría
-- es inconsistente; si es [], es válida (equivale a T).
eliminarP :: [Variable] -> [Polinomio] -> [Polinomio]
eliminarP qs ps0 = S.toList (bucle (S.fromList qs) (normaliza ps0))
  where
    bucle q ps
      | cero `S.member` ps = S.singleton cero
      | Mp.null cuenta     = ps
      | otherwise          = bucle (S.delete x q) (pasoP x ps)
      where
        cuenta = Mp.fromListWith (+)
                   [ (v, 1 :: Int) | P ms <- S.toList ps
                                   , v <- S.toList (S.fromList [w | M vs <- ms, w <- vs])
                                   , v `S.member` q ]
        x = snd (minimum [ (n, v) | (v, n) <- Mp.toList cuenta ])

-- (retraccionP ps l) es la retracción conservativa [ps, l].
retraccionP :: [Polinomio] -> [Variable] -> [Polinomio]
retraccionP ps l = eliminarP (variablesPs ps \\ l) ps

variablesPs :: [Polinomio] -> [Variable]
variablesPs ps = S.toList (S.fromList [v | P ms <- ps, M vs <- ms, v <- vs])

-- ---------------------------------------------------------------------
-- Retracción conservativa sobre fórmulas
-- ---------------------------------------------------------------------

-- (lenguaje fs) es la lista ordenada de variables de las fórmulas fs.
lenguaje :: [FProp] -> [Variable]
lenguaje fs = sort (nub (concatMap variablesProp fs))

-- (eliminar qs fs) es d_Q[fs]: una teoría equivalente a "existe Q (/\ fs)",
-- sin las variables de qs. Las fórmulas se devuelven simplificadas.
--    *Retraccion> eliminar ["b"] [c --> a \/ b, d --> a /\ b]
--    [((a /\ d) <--> d)]
eliminar :: [Variable] -> [FProp] -> [FProp]
eliminar qs fs = map (simplificaPF . theta) (eliminarP qs (map tr fs))

-- (retraccion fs l) es la retracción conservativa [fs, l] de la teoría fs
-- al sublenguaje l: sus consecuencias en el lenguaje l son exactamente las
-- de fs (Cor. 2 de [Calc09]).  Ejemplo de la introducción de [Calc09]:
--    *Retraccion> let [vi,an,me,ma,pl] = map Atom ["Virus","Animal","MobileEntity","Mammals","Plant"]
--    *Retraccion> retraccion [vi --> an \/ me, ma --> an /\ me, an --> no pl] ["Virus","Animal","Mammals","Plant"]
--    (equivalente a {Animal --> no Plant, Mammals --> Animal})
retraccion :: [FProp] -> [Variable] -> [FProp]
retraccion fs l = eliminar (lenguaje fs \\ l) fs

-- ---------------------------------------------------------------------
-- Decisión
-- ---------------------------------------------------------------------

-- (refutable fs) se verifica si fs es inconsistente. Mismo resultado que
-- deltaRefutable, mucho más rápido.
refutable :: [FProp] -> Bool
refutable fs = eliminarP (variablesPs ps) ps == [cero]
  where ps = map tr fs

demostrable :: [FProp] -> FProp -> Bool
demostrable fs g = refutable (no g : fs)

teorema :: FProp -> Bool
teorema f = refutable [no f]

-- Principio de localización (Cor. 2 de [Calc09]): para decidir fs |= g
-- basta retraer fs al lenguaje de g y decidir allí (con tablas de verdad
-- solo sobre las variables de g).
demostrableLocal :: [FProp] -> FProp -> Bool
demostrableLocal fs g = esConsecuencia (retraccion fs (variablesProp g)) g

-- ---------------------------------------------------------------------
-- Fusión de teorías (Sec. 7 de [Calc09])
-- ---------------------------------------------------------------------

-- Teorema 3: si t1 y t2 son consistentes, t1 U t2 es consistente sii lo
-- son sus retracciones al lenguaje común.
fusionables :: [FProp] -> [FProp] -> Bool
fusionables t1 t2 = not (refutable (retraccion t1 comun ++ retraccion t2 comun))
  where comun = lenguaje t1 `intersect` lenguaje t2

-- Teorema 4: t1 U d_{L1 n L2}(t2) es la fusión jerárquica de t1 y t2:
-- extiende conservativamente t1 y conserva las consecuencias de t2 en
-- L2 \ L1.
fusionJerarquica :: [FProp] -> [FProp] -> [FProp]
fusionJerarquica t1 t2 = t1 ++ eliminar (lenguaje t1 `intersect` lenguaje t2) t2

-- ---------------------------------------------------------------------
-- Utilidades
-- ---------------------------------------------------------------------

-- (existe qs f) es la fórmula "existe qs f", por expansión de Shannon
-- (exponencial; solo para pruebas).
existe :: [Variable] -> FProp -> FProp
existe []     f = f
existe (x:xs) f = existe xs (sustituir f x T \/ sustituir f x F)

conj :: [FProp] -> FProp
conj [] = T
conj fs = foldr1 (/\) fs

-- ---------------------------------------------------------------------
-- Propiedades
-- ---------------------------------------------------------------------

-- Teorías y sublenguajes pequeños para las pruebas.
teorias :: Gen [FProp]
teorias = resize 6 (listOf1 arbitrary)

sublenguajes :: Gen [Variable]
sublenguajes = sublistOf ["p","q","r","s"]

-- Teorías muy pequeñas, para comparar con los procedimientos de v1.5,
-- cuyo coste crece como |T|^(2^n).
teoriasPeq :: Gen [FProp]
teoriasPeq = resize 3 (listOf1 arbitrary)

-- (formulaSobre vs) genera fórmulas cuyas variables están en vs.
formulaSobre :: [Variable] -> Gen FProp
formulaSobre [] = elements [T, F]
formulaSobre vs = sized g
  where
    g 0 = oneof [Atom <$> elements vs, elements [T, F]]
    g n = oneof [ g 0
                , Neg  <$> g (n `div` 2)
                , Conj <$> g (n `div` 2) <*> g (n `div` 2)
                , Disj <$> g (n `div` 2) <*> g (n `div` 2)
                , Impl <$> g (n `div` 2) <*> g (n `div` 2)
                , Equi <$> g (n `div` 4) <*> g (n `div` 4) ]

prop_retraccion_lenguaje :: Property
prop_retraccion_lenguaje = forAll teorias $ \fs -> forAll sublenguajes $ \l ->
    all (`elem` l) (lenguaje (retraccion fs l))

-- Cada fórmula de la retracción es consecuencia de la teoría.
prop_retraccion_correcta :: Property
prop_retraccion_correcta = forAll teorias $ \fs -> forAll sublenguajes $ \l ->
    all (esConsecuencia fs) (retraccion fs l)

-- La retracción es exactamente "existe (L \ l) (/\ fs)" (Cor. 1 y 2).
prop_retraccion_exacta :: Property
prop_retraccion_exacta = forAll teorias $ \fs -> forAll sublenguajes $ \l ->
    equivalentes (conj (retraccion fs l)) (existe (lenguaje fs \\ l) (conj fs))

-- La versión optimizada equivale a la saturación de [Calc09] variable a
-- variable (derivadas de v1.5).
prop_eliminar_igual_saturacion :: Property
prop_eliminar_igual_saturacion = forAll teoriasPeq $ \fs -> forAll (sublistOf ["p","q","r"]) $ \qs ->
    equivalentes (conj (eliminar qs fs)) (conj (foldl derivadas fs qs))

prop_refutable :: Property
prop_refutable = forAll (resize 8 (listOf1 arbitrary)) $ \fs ->
    refutable fs == esInconsistente fs

prop_refutable_deltaRefutable :: Property
prop_refutable_deltaRefutable = forAll teoriasPeq $ \fs ->
    refutable fs == deltaRefutable fs

prop_demostrable :: Property
prop_demostrable = forAll teorias $ \fs g ->
    demostrable fs g == esConsecuencia fs g

prop_teorema :: FProp -> Bool
prop_teorema f = teorema f == esValida f

prop_localizacion :: Property
prop_localizacion = forAll teorias $ \fs g ->
    demostrableLocal fs g == esConsecuencia fs g

-- Teorema 3.
prop_fusionables :: Property
prop_fusionables = forAll teorias $ \t1 -> forAll teorias $ \t2 ->
    (not (esInconsistente t1) && not (esInconsistente t2)) ==>
        fusionables t1 t2 == not (esInconsistente (t1 ++ t2))

-- Definición 3 (1): la fusión jerárquica extiende conservativamente t1.
prop_fusionJerarquica_T1 :: Property
prop_fusionJerarquica_T1 = forAll teorias $ \t1 -> forAll teorias $ \t2 ->
  forAll (formulaSobre (lenguaje t1)) $ \f ->
    (not (esInconsistente t1) && not (esInconsistente t2)) ==>
        esConsecuencia (fusionJerarquica t1 t2) f == esConsecuencia t1 f

-- Definición 3 (2): en el lenguaje L2 \ L1 conserva las consecuencias de t2.
prop_fusionJerarquica_T2 :: Property
prop_fusionJerarquica_T2 = forAll teorias $ \t1 -> forAll teorias $ \t2 ->
  forAll (formulaSobre (lenguaje t2 \\ lenguaje t1)) $ \f ->
    (not (esInconsistente t1) && not (esInconsistente t2)) ==>
        esConsecuencia (fusionJerarquica t1 t2) f == esConsecuencia t2 f
