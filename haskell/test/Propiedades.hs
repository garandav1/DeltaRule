-- Propiedades.hs
-- Ejecuta todas las propiedades QuickCheck de Logica, Polinomios y
-- Simplificacion, y algunos ejemplos fijos.  Termina con código de error
-- si alguna falla.
--
-- Uso:  cabal test --test-show-details=direct
--       (con más casos: cabal test --test-options=1000)
-- ---------------------------------------------------------------------

module Main (main) where

import Control.Monad (unless, forM)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hSetEncoding, stdout, utf8)
import Test.QuickCheck
import Logica
import Polinomios
import Simplificacion
import Retraccion
import Implicaciones
import FCA

data Caso = Caso String Int Property   -- nombre, tamaño máximo, propiedad

casos :: [Caso]
casos =
  [ -- Álgebra de polinomios
    Caso "MonomiosGeneraMonomios"         30 (property prop_MonomiosGeneraMonomios)
  , Caso "PolinomiosGeneraPolinomios"     30 (property prop_PolinomiosGeneraPolinomios)
  , Caso "suma_bien_definida"             30 (property prop_suma_bien_definida)
  , Caso "suma_conmutativa"               30 (property prop_suma_conmutativa)
  , Caso "suma_asociativa"                30 (property prop_suma_asociativa)
  , Caso "suma_neutro"                    30 (property prop_suma_neutro)
  , Caso "suma_simetrico"                 30 (property prop_suma_simetrico)
  , Caso "distributiva"                   30 (property prop_distributiva)
  , Caso "prod_bien_definido"             30 (property prop_prod_bien_definido)
  , Caso "prod_conmutativa"               30 (property prop_prod_conmutativa)
  , Caso "prod_asociativo (CLAI)"         30 (property prop_prod_asociativo)
  , Caso "prod_neutro (CLAI)"             30 (property prop_prod_neutro)
  , Caso "prod_idempotente (CLAI)"        30 (property prop_prod_idempotente)
  , Caso "suma == suma de v1.5"           30 (property prop_suma_v15)
  , Caso "producto == producto de v1.5"   30 (property prop_producto_v15)
    -- Derivada
  , Caso "deriv_bien_definida"            30 (property prop_deriv_bien_definida)
  , Caso "deriv_deriv"                    30 (property prop_deriv_deriv)
  , Caso "deriv_suma"                     30 (property prop_deriv_suma)
  , Caso "deriv_prod"                     30 (property prop_deriv_prod)
    -- Traducciones fórmula <-> polinomio
  , Caso "tr_bien_definida"               30 (property pro_tr_bien_definida)
  , Caso "theta_tr"                       30 (property prop_theta_tr)
  , Caso "tr_theta"                       30 (property prop_tr_theta)
  , Caso "derivP_sustituir"               30 (property prop_derivP_sustituir)
    -- Regla delta
  , Caso "equiv_deltap_deltap'"           30 (property prop_equiv_deltap_deltap')
  , Caso "adecuacion_delta"               30 (property prop_adecuacion_delta)
  , Caso "delta_1"                        30 (property prop_delta_1)
  , Caso "adecuacion_completitud_delta"    8 (property prop_adecuacion_completitud_delta)
  , Caso "adecuacion_completitud_delta_2"  8 (property prop_adecuacion_completitud_delta_2)
  , Caso "adecuacion_completitud_delta_3" 30 (property prop_adecuacion_completitud_delta_3)
    -- Lógica
  , Caso "conmutativa_Conj"               30 (property prop_conmutativa_Conj)
    -- Simplificación (nuevo en v2.0)
  , Caso "simplifica_equivalente"         30 (property prop_simplifica_equivalente)
  , Caso "simplifica_no_crece"            30 (property prop_simplifica_no_crece)
  , Caso "simplifica_idempotente"         30 (property prop_simplifica_idempotente)
  , Caso "simplifica_sin_constantes"      30 (property prop_simplifica_sin_constantes)
  , Caso "deltaS_equivalente"             30 (property prop_deltaS_equivalente)
  , Caso "deltaS_sin_variable"            30 (property prop_deltaS_sin_variable)
    -- Retracción conservativa y decisión optimizada (nuevo en v2.1)
  , Caso "retraccion_lenguaje"            12 prop_retraccion_lenguaje
  , Caso "retraccion_correcta"            12 prop_retraccion_correcta
  , Caso "retraccion_exacta"              12 prop_retraccion_exacta
  , Caso "eliminar == saturacion v1.5"    12 prop_eliminar_igual_saturacion
  , Caso "refutable == esInconsistente"   12 prop_refutable
  , Caso "refutable == deltaRefutable"    12 prop_refutable_deltaRefutable
  , Caso "demostrable"                    12 prop_demostrable
  , Caso "teorema"                        30 (property prop_teorema)
  , Caso "localizacion (Cor. 2)"          12 prop_localizacion
  , Caso "fusionables (Teo. 3)"           12 prop_fusionables
  , Caso "fusionJerarquica T1 (Def. 3)"   12 prop_fusionJerarquica_T1
  , Caso "fusionJerarquica T2 (Def. 3)"   12 prop_fusionJerarquica_T2
    -- Implicaciones y bases de Stem (v2.2)
  , Caso "deltaC == existe p (C1 /\\ C2)"       30 prop_deltaC_exacta
  , Caso "deltaScala exacta por conjuntos"    30 prop_deltaScala_conjunto
  , Caso "Lema 1 del artículo, Horn"          30 prop_deltaArticulo_horn
  , Caso "eliminar exacta V1"                 30 (prop_eliminar_exacta V1)
  , Caso "eliminar exacta V2 (corregida)"     30 (prop_eliminar_exacta V2)
  , Caso "eliminar exacta Opt"                30 (prop_eliminar_exacta Opt)
  , Caso "implicaciones == polinomios"        30 prop_eliminar_igual_polinomios
  , Caso "V1 == V2 == Opt == retraccionImp"   30 prop_versiones_equivalentes
  , Caso "base de Stem valida"                30 prop_stem_valida
  , Caso "base de Stem completa"              30 prop_stem_completa
  , Caso "pseudo-intensiones"                 30 prop_stem_pseudointensiones
  , Caso "retraccion de Stem == K|L'"         30 prop_retraccion_contexto
  , Caso "retraccion de Stem == K|L' (V1)"    30 prop_retraccion_contexto_V1
  ]

-- Ejemplos fijos: (nombre, resultado obtenido)
ejemplos :: [(String, Bool)]
ejemplos =
  [ ("delta del artículo (p. 6) equivale a d --> a",
       equivalentes (delta (c --> a \/ b) (d --> a /\ b) "b") (d --> a))
  , ("deltaS del artículo no contiene b",
       Atom "b" `notElem` simbolosPropForm (deltaS (c --> a \/ b) (d --> a /\ b) "b"))
  , ("deltaDemostrable [p-->q, q-->r] (p-->r)",
       deltaDemostrable [p --> q, q --> r] (p --> r))
  , ("no deltaDemostrable [p] (p /\\ q)",
       not (deltaDemostrable [p] (p /\ q)))
  , ("deltaTeorema (p \\/ no p)",
       deltaTeorema (p \/ no p))
  , ("deltaRefutable [p, no p]",
       deltaRefutable [p, no p])
  , ("la regla de Leibniz de v1.5 no vale (p = q = x)",
       prop_leibniz_falla)
    -- Retracción (v2.1)
  , ("Calc09 intro: d_MobileEntity(Sigma) == {Animal --> no Plant, Mammals --> Animal}",
       equivalentes (conjuncion (eliminar ["MobileEntity"] sigma)) ((an --> no pl) /\ (ma --> an)))
  , ("Calc09 p.51: retraccion a {a,c,d} == d --> a",
       equivalentes (conjuncion (retraccion [c --> a \/ b, d --> a /\ b] ["a","c","d"])) (d --> a))
  , ("Calc09 p.52: {p-->q, q \\/ r --> s, no (p-->s)} refutable",
       refutable [p --> q, q \/ r --> s, no (p --> s)])
  , ("CLA08 sec. 6: d_La{A --> no La, Le /\\ Mo --> La} == no (A /\\ Le /\\ Mo)",
       equivalentes (conjuncion (eliminar ["La"] [aq --> no la, le /\ mo --> la])) (no (aq /\ le /\ mo)))
  , ("retraccion a [] de teoria consistente == []",
       null (retraccion [p --> q, q --> r] []))
  , ("retraccion de teoria inconsistente == [F]",
       retraccion [p, no p, q] ["q"] == [F])
    -- Implicaciones (v2.2)
  , ("Lema 1 del artículo: {q -> p,r} da T (incorrecto)",
       null (deltaArticulo "p" g1 g1))
  , ("Lema 1 corregido: {q -> p,r} da q -> r",
       deltaC "p" g1 g1 == [["q"] |-> ["r"], ["q"] |-> ["r"]])
  , ("Lema 1 del artículo pierde s -> t en {p,q -> r, s -> p,t}",
       not (equivalentesSobre ["q","r","s","t"] (deltaArticulo "p" g2a g2b) [["q","s"] |-> ["r"], ["s"] |-> ["t"]]))
  , ("Lema 1 corregido en {p,q -> r, s -> p,t} da {q,s -> r, s -> t}",
       equivalentesSobre ["q","r","s","t"] (deltaC "p" g2a g2b) [["q","s"] |-> ["r"], ["s"] |-> ["t"]])
  , ("V2 original de Scala pierde el hecho -> q",
       eliminarAtributos V2SinCorregir ["p"] g3 == [["s"] |-> ["r"]])
  , ("V2 corregida conserva -> q",
       eliminarAtributos V2 ["p"] g3 == [[] |-> ["q"], ["s"] |-> ["r"]])
  , ("lectura del formato de Scala",
       leerImps "a, b => c\n=>d\nc=>" == Right [[] |-> ["d"], ["a","b"] |-> ["c"], ["c"] |-> []])
  , ("base de Stem del ejemplo de los seres vivos (Ganter-Wille)",
       length (baseStem seresVivos) == 10)
  ]
  where
    [vi, an, me, ma, pl] = map Atom ["Virus","Animal","MobileEntity","Mammals","Plant"]
    sigma = [vi --> an \/ me, ma --> an /\ me, an --> no pl]
    [aq, la, le, mo] = map Atom ["A","La","Le","Mo"]
    conjuncion [] = T
    conjuncion fs = foldr1 (/\) fs
    g1 = ["q"] |-> ["p","r"]
    g2a = ["p","q"] |-> ["r"]
    g2b = ["s"] |-> ["p","t"]
    g3 = [[] |-> ["q"], ["q","s"] |-> ["p"], ["p"] |-> ["r"]]
    seresVivos = contexto ["a","b","c","d","e","f","g","h","i"]
      [ ("Sanguijuela", ["a","b","g"]), ("Besugo", ["a","b","g","h"])
      , ("Rana", ["a","b","c","g","h"]), ("Perro", ["a","c","g","h","i"])
      , ("Alga", ["a","b","d","f"]), ("Junco", ["a","b","c","d","f"])
      , ("Judia", ["a","c","d","e"]), ("Maiz", ["a","c","d","f"]) ]

main :: IO ()
main = do
  hSetEncoding stdout utf8
  args <- getArgs
  let n = case args of (k:_) -> read k; _ -> 200
  putStrLn ("Ejemplos fijos:")
  oksE <- forM ejemplos $ \(nombre, ok) -> do
            putStrLn ((if ok then "  OK     " else "  FALLO  ") ++ nombre)
            return ok
  putStrLn ("Propiedades QuickCheck (" ++ show n ++ " casos cada una):")
  oksP <- forM casos $ \(Caso nombre tam prop) -> do
            putStr ("  " ++ nombre ++ ": ")
            r <- quickCheckWithResult stdArgs { maxSuccess = n, maxSize = tam, chatty = False } prop
            let ok = isSuccess r
            putStrLn (if ok then "OK" else "FALLO\n" ++ output r)
            return ok
  let fallos = length (filter not (oksE ++ oksP))
  putStrLn (if fallos == 0 then "Todo correcto." else show fallos ++ " fallo(s).")
  unless (fallos == 0) exitFailure
