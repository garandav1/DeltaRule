-- Simplificacion.hs
-- Simplificación de fórmulas proposicionales y regla delta simplificada.
-- Gonzalo A. Aranda-Corral
--
-- Adaptación de simplificaPF (PolyF2.hs, v1.2, julio 2009) al tipo FProp
-- de Logica.hs (v1.5).  Cambios respecto al original:
--   * Las constantes son T y F, en vez de Atom "True" y Atom "False".
--   * Cubre todos los constructores (el original no trataba Impl ni Equi,
--     y theta genera equivalencias).
--   * Añade doble negación, idempotencia y complementarios
--     (x /\ no x, x \/ no x, x <--> no x).
--   * Se aplica hasta alcanzar un punto fijo.
-- ---------------------------------------------------------------------

module Simplificacion
    ( simplificaPF
    , deltaS
    , derivadasS
    , tamano
    , prop_simplifica_equivalente
    , prop_simplifica_no_crece
    , prop_simplifica_idempotente
    , prop_simplifica_sin_constantes
    , prop_deltaS_equivalente
    , prop_deltaS_sin_variable
    ) where

import Data.List (delete, nub)
import Logica
import Polinomios

-- ---------------------------------------------------------------------
-- Simplificación
-- ---------------------------------------------------------------------

-- (simplificaPF f) es una fórmula equivalente a f, sin constantes T/F
-- internas y sin redundancias triviales. Por ejemplo,
--    simplificaPF (no (T <--> no ((a /\ d) <--> d)))  ==>  ((a /\ d) <--> d)
-- La simplificación es sintáctica: no busca la forma mínima (aquí
-- ((a /\ d) <--> d) equivale a (d --> a)).
simplificaPF :: FProp -> FProp
simplificaPF f
    | f' == f   = f
    | otherwise = simplificaPF f'
    where f' = paso f

-- Un paso: simplifica los hijos y después aplica las reglas locales.
paso :: FProp -> FProp
paso (Neg a)    = sNeg  (paso a)
paso (Conj a b) = sConj (paso a) (paso b)
paso (Disj a b) = sDisj (paso a) (paso b)
paso (Impl a b) = sImpl (paso a) (paso b)
paso (Equi a b) = sEqui (paso a) (paso b)
paso f          = f

-- (complementarias a b) se verifica si una es la negación de la otra.
complementarias :: FProp -> FProp -> Bool
complementarias a b = a == Neg b || b == Neg a

sNeg :: FProp -> FProp
sNeg T       = F
sNeg F       = T
sNeg (Neg a) = a
sNeg a       = Neg a

sConj :: FProp -> FProp -> FProp
sConj T b = b
sConj a T = a
sConj F _ = F
sConj _ F = F
sConj a b
    | a == b              = a
    | complementarias a b = F
    | otherwise           = Conj a b

sDisj :: FProp -> FProp -> FProp
sDisj T _ = T
sDisj _ T = T
sDisj F b = b
sDisj a F = a
sDisj a b
    | a == b              = a
    | complementarias a b = T
    | otherwise           = Disj a b

sImpl :: FProp -> FProp -> FProp
sImpl T b = b
sImpl F _ = T
sImpl _ T = T
sImpl a F = sNeg a
sImpl a b
    | a == b              = T
    | complementarias a b = b          -- (no b --> b) = b ; (b --> no b) = no b
    | otherwise           = Impl a b

sEqui :: FProp -> FProp -> FProp
sEqui T b = b
sEqui a T = a
sEqui F b = sNeg b
sEqui a F = sNeg a
sEqui a b
    | a == b              = T
    | complementarias a b = F
    | otherwise           = Equi a b

-- (tamano f) es el número de conectivas y átomos de f.
tamano :: FProp -> Int
tamano (Neg a)    = 1 + tamano a
tamano (Conj a b) = 1 + tamano a + tamano b
tamano (Disj a b) = 1 + tamano a + tamano b
tamano (Impl a b) = 1 + tamano a + tamano b
tamano (Equi a b) = 1 + tamano a + tamano b
tamano _          = 1

-- ---------------------------------------------------------------------
-- Regla delta simplificada
-- ---------------------------------------------------------------------

-- (deltaS f1 f2 v) es la regla delta con el resultado simplificado.
-- Por ejemplo,
--    *Simplificacion> deltaS (c --> a \/ b) (d --> a /\ b) "b"
--    ((a /\ d) <--> d)
--    *Simplificacion> delta (c --> a \/ b) (d --> a /\ b) "b"
--    no (T <--> no ((a /\ d) <--> d))
deltaS :: FProp -> FProp -> Variable -> FProp
deltaS f1 f2 v = simplificaPF (delta f1 f2 v)

-- (derivadasS fs x) es como derivadas, pero con fórmulas simplificadas.
derivadasS :: [FProp] -> Variable -> [FProp]
derivadasS fs x = delete T (nub [deltaS f1 f2 x | (f1,f2) <- pares fs])

-- ---------------------------------------------------------------------
-- Propiedades
-- ---------------------------------------------------------------------

prop_simplifica_equivalente :: FProp -> Bool
prop_simplifica_equivalente f = equivalentes (simplificaPF f) f

prop_simplifica_no_crece :: FProp -> Bool
prop_simplifica_no_crece f = tamano (simplificaPF f) <= tamano f

prop_simplifica_idempotente :: FProp -> Bool
prop_simplifica_idempotente f = simplificaPF (simplificaPF f) == simplificaPF f

-- El resultado es T, F o una fórmula sin constantes.
prop_simplifica_sin_constantes :: FProp -> Bool
prop_simplifica_sin_constantes f = g `elem` [T,F] || sinConstantes g
    where g = simplificaPF f
          sinConstantes T          = False
          sinConstantes F          = False
          sinConstantes (Atom _)   = True
          sinConstantes (Neg a)    = sinConstantes a
          sinConstantes (Conj a b) = sinConstantes a && sinConstantes b
          sinConstantes (Disj a b) = sinConstantes a && sinConstantes b
          sinConstantes (Impl a b) = sinConstantes a && sinConstantes b
          sinConstantes (Equi a b) = sinConstantes a && sinConstantes b

prop_deltaS_equivalente :: FProp -> FProp -> Bool
prop_deltaS_equivalente f1 f2 =
    and [equivalentes (deltaS f1 f2 x) (delta f1 f2 x) | x <- variablesProp (f1 /\ f2)]

prop_deltaS_sin_variable :: FProp -> FProp -> Bool
prop_deltaS_sin_variable f1 f2 =
    and [Atom x `notElem` simbolosPropForm (deltaS f1 f2 x) | x <- variablesProp (f1 /\ f2)]
