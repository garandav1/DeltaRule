-- Canonica.hs
-- Base canónica (Duquenne-Guigues, Stem) a partir de una base implicacional
-- cualquiera, sin consultar el contexto. Algoritmo clásico en dos pasadas
-- (Day 1992; Wild 1994; Ganter y Obiedkov 2016, cap. 3):
--   1. saturar por la derecha: A -> B se sustituye por A -> L'(A u B), donde
--      L' son las demás implicaciones; se borra si queda trivial;
--   2. saturar por la izquierda: A -> C se sustituye por L'(A) -> C; se borra
--      si L'(A) = C (es redundante).
-- El resultado es la base canónica del sistema de cierre de L.
module Canonica (canonica, saturarDerecha, saturarIzquierda) where

import qualified Data.Set as S
import Implicaciones

-- Recorre la lista cambiando cada implicación según las demás (las ya
-- procesadas y las pendientes), como en el algoritmo secuencial.
recorrer :: ([Imp] -> Imp -> Maybe Imp) -> [Imp] -> [Imp]
recorrer f = go []
  where
    go hechas [] = reverse hechas
    go hechas (c : resto) =
        case f (reverse hechas ++ resto) c of
            Nothing -> go hechas resto
            Just c' -> go (c' : hechas) resto

completo :: Imp -> S.Set Atributo
completo c = antecedente c `S.union` consecuente c

saturarDerecha :: [Imp] -> [Imp]
saturarDerecha = recorrer f
  where
    f otras c =
        let a = antecedente c
            b = cierre otras (completo c)
        in if b == a then Nothing else Just (implicacion a b)

saturarIzquierda :: [Imp] -> [Imp]
saturarIzquierda = recorrer f
  where
    f otras c =
        let a    = antecedente c
            full = completo c
            a'   = cierre otras a
        in if full `S.isSubsetOf` a' then Nothing else Just (implicacion a' full)

canonica :: [Imp] -> [Imp]
canonica = saturarIzquierda . saturarDerecha . filter (not . esTrivial)
