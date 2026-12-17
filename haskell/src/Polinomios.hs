-- Polinomios.hs
-- Polinomios de Zhegalkin.
-- José A. Alonso (<jalonso@us.es>) y Gonzalo A. Aranda
-- Sevilla, 23 de Agosto de 2009
-- ---------------------------------------------------------------------

module Polinomios where

-- ---------------------------------------------------------------------
-- Bibliotecas importadas                                             --
-- ---------------------------------------------------------------------

import Logica
import Data.List
import Data.Char
import Control.Monad (liftM,liftM2)
import Test.QuickCheck

-- ---------------------------------------------------------------------
-- Variables                                                          --
-- ---------------------------------------------------------------------

-- caracteres es un generador de caracteres de letras minúsculas. Por ejemplo,
--    *Main> sample caracteres
--    'x'
--    'n'
--    'r'
caracteres :: Gen Char
caracteres = chr `fmap` choose (97,122)

-- Las variables se representan por cadenas.
type Variable = String

-- variables es un generador de variables de longitud 1 ó 2. Por ejemplo,
--    *Main> sample variables
--    "h"
--    "yi"
--    "m"
variables :: Gen String
variables = do k <- choose (1,2)
               vectorOf k caracteres

-- variables' es un generador de variables de longitud aleatoria, pero
-- no cero. Por ejemplo, 
--    *Main> sample variables'
--    "o"
--    "rte"
--    "tmzeu"
variables' :: Gen String
variables' = listOf1 caracteres

-- ---------------------------------------------------------------------
-- Monomios                                                           --
-- ---------------------------------------------------------------------

-- Los monomios son productos de variables distintas y se representan por
-- listas ordenadas de variables distintas. 
data Monomio = M [Variable] 
               deriving (Eq, Ord)

-- El monomio correspondiente a la lista vacía es el 1 (elemento neutro
-- del producto).
mUno :: Monomio
mUno = M []

-- La condición de que las variables sean distintas y ordenadas no se
-- recoge en la definición del tipo de dato. Por ello se define el
-- siguiente reconocedor de monomios.
esMonomio :: Monomio -> Bool
esMonomio (M vs) = vs == sort (nub vs)

-- Los monomios se escribe incercalando el * entre sus variables. Por
-- ejemplo,
--    *Main> M ["xy","z","u"] 
--    xy*z*u
instance Show Monomio where
    show (M [])     = "1"
    show (M [v])    = v
    show (M (v:vs)) = concat [v, "*", show (M vs)]

-- (monomiosN n) es un generador de monomios con el número de variables
-- entre 0 y n. Por ejemplo,
--    *Main> sample (monomiosN 3)
--    1
--    s
--    e*t
--    hx*w*xn
--    *Main> sample (monomiosN 10)
--    at*b*dy*fq*gv*mx*y*z
--    a*cm*d*f*h*wf*z
--    b*dw*wx*x*y*z
monomiosN :: Int -> Gen Monomio
monomiosN n = do k <- choose (0,n)
                 vs <- vectorOf k variables
                 return (M (sort (nub vs)))

-- monomios es un generador de monomios con el número de variables
-- entre 0 y 3. Por ejemplo,
--    *Main> sample monomios
--    nd*q
--    e
--    1
monomios :: Gen Monomio
monomios = monomiosN 3

-- monomios' es un generador de monomios con un número aleatorio de
-- variables. Por ejemplo, 
--    *Main> sample monomios'
--    1
--    kl*o*u
--    bm*d*k*mk
monomios' :: Gen Monomio
monomios' = do xs <- listOf variables
               return (M (sort (nub xs)))

-- Nota. En lo que sigue usa el generador monomio.

-- Comprobación que el generador de monomios genera monomios.
prop_MonomiosGeneraMonomios :: Monomio -> Bool
prop_MonomiosGeneraMonomios m = esMonomio m

-- Los monomios son arbitrarios.
instance Arbitrary Monomio where
    arbitrary = monomios

-- ---------------------------------------------------------------------
-- Polinomios                                                         --
-- ---------------------------------------------------------------------

-- Los polinomios son sumas de monomios distintos y ordenados y se
-- representan por listas ordenadas de monomios distintos, 
data Polinomio = P [Monomio]
                 deriving (Eq, Ord)

-- El polinomio correspondiente a la lista vacía es el 0 (elemento
-- neutro de la suma).
cero :: Polinomio
cero = P []

-- El polinomio 1 es el polinomio cuyo único elemento es el monomio uno.
uno  :: Polinomio
uno = P [mUno]

-- La condición de que los monomios sean distintos y ordenados no se
-- recoge en la definición del tipo de dato. Por ello se define el
-- siguiente reconocedor de polinomios.
esPolinomio :: Polinomio -> Bool
esPolinomio (P ms) = ms == sort (nub ms)

-- Los polinomios se escribe incercalando el + entre sus monomios. Por
-- ejemplo,
--    *Main> P [M ["xy","z","u"], M ["p","q"]] 
--    xy*z*u+p*q
instance Show Polinomio where
    show (P [])     = "0"
    show (P [m])    = show m
    show (P (m:ms)) = concat [show m, "+", show (P ms)]

-- (polinomiosN n) es un generador de polinomios con el número de monomios
-- entre 0 y n. Por ejemplo,
--    *Main> sample (polinomiosN 3)
--    0
--    pp*sa
--    gn*nf*zg
--    *Main> sample (polinomiosN 10)
--    1+b*j+gw*w*zm+j*ox+l*q*qz+ly*p*r+m+q*zy
--    iz
--    1+d+dy+jd*l+lr+w
polinomiosN :: Int -> Gen Polinomio
polinomiosN n = do k <- choose (0,n)
                   ms <- vectorOf k monomios
                   return (P (sort (nub ms)))

-- polinomios es un generador de polinomios con el número de monomios
-- entre 0 y 3. Por ejemplo,
--    *Main> sample monomios
--    nd*q
--    e
--    1
polinomios :: Gen Polinomio
polinomios = polinomiosN 3

-- polinomios' es un generador de polinomios con un número aleatorio de
-- monomios. Por ejemplo, 
--    *Main> sample polinomios'
--    0
--    1
--    f*m*on*tr*ue*x
--    ct*d*ds*gy*ps*s*y
polinomios' :: Gen Polinomio
polinomios' = do xs <- listOf1 monomios
                 return (P (sort (nub xs)))

-- Comprobación que el generador de polinomios genera polinomios.
prop_PolinomiosGeneraPolinomios :: Polinomio -> Bool
prop_PolinomiosGeneraPolinomios p = esPolinomio p

-- Los polinomios son arbitrarios.
instance Arbitrary Polinomio where
    arbitrary = polinomios

-- Nota. Para facilitar la escritura, se hace Polinomio una instancia de
-- la clase Num. Las funciones suma y producto se definen a continuación.
instance Num Polinomio where
    (+) = suma 
    (*) = producto
    (-) = suma
    abs = undefined
    signum = undefined
    fromInteger = undefined

-- ---------------------------------------------------------------------
-- Suma de polinomios                                                 --
-- ---------------------------------------------------------------------

-- (suma p q) es la suma de los polinomios p y q. Como las listas de
-- monomios están ordenadas y sin repetidos, la suma en F2 es su
-- diferencia simétrica, que se calcula por mezcla en tiempo lineal.
-- (v2.1; la versión de v1.5 se conserva como sumaV15.)
suma :: Polinomio -> Polinomio -> Polinomio
suma (P p) (P q) = P (difSim p q)

-- (difSim xs ys) es la diferencia simétrica de dos listas ordenadas sin
-- repetidos.
difSim :: Ord a => [a] -> [a] -> [a]
difSim [] ys = ys
difSim xs [] = xs
difSim xa@(x:xs) ya@(y:ys)
    | x < y     = x : difSim xs ya
    | x > y     = y : difSim xa ys
    | otherwise = difSim xs ys

-- Suma de v1.5 (cuadrática), como referencia para las pruebas.
sumaV15 :: Polinomio -> Polinomio -> Polinomio
sumaV15 (P []) (P q) = (P q)
sumaV15 (P p)  (P q) = P (sumaAux p q)

sumaAux :: [Monomio] -> [Monomio] -> [Monomio]
sumaAux [] y      = y
sumaAux (c:r) y
    | (elem c y) = sumaAux r (delete c y)
    | otherwise  = insert c (sumaAux r y)

prop_suma_v15 :: Polinomio -> Polinomio -> Bool
prop_suma_v15 p q = suma p q == sumaV15 p q

prop_suma_bien_definida :: Polinomio -> Polinomio -> Bool
prop_suma_bien_definida p q = esPolinomio (p+q)

prop_suma_conmutativa :: Polinomio -> Polinomio -> Bool
prop_suma_conmutativa p q = p+q == q+p

prop_suma_asociativa :: Polinomio -> Polinomio -> Polinomio -> Bool
prop_suma_asociativa p q r = p+(q+r) == (p+q)+r

prop_suma_neutro :: Polinomio -> Bool
prop_suma_neutro p = p + cero == p

prop_suma_simetrico :: Polinomio -> Bool
prop_suma_simetrico p = p+p == cero

prop_distributiva :: Polinomio -> Polinomio -> Polinomio -> Bool
prop_distributiva p q r = p*(q+r) == (p*q)+(p*r)

-- ---------------------------------------------------------------------
-- Productos de polinomios                                            --
-- ---------------------------------------------------------------------

-- El producto de monomios es la unión de sus variables (x*x = x: esto
-- es la aplicación Phi de los artículos). Unión de listas ordenadas por
-- mezcla.
productoMM :: Monomio -> Monomio -> Monomio
productoMM (M x) (M y) = M (unionOrd x y)

unionOrd :: Ord a => [a] -> [a] -> [a]
unionOrd [] ys = ys
unionOrd xs [] = xs
unionOrd xa@(x:xs) ya@(y:ys)
    | x < y     = x : unionOrd xs ya
    | x > y     = y : unionOrd xa ys
    | otherwise = x : unionOrd xs ys

productoMP :: Monomio -> Polinomio -> Polinomio
productoMP m1 (P [])     = P []
productoMP m1 (P (m:ms)) = (P [productoMM m1 m]) + (productoMP m1 (P ms))

-- (producto p q): se forman todos los productos de monomios, se ordenan
-- y se quedan los que aparecen un número impar de veces (en F2, m+m = 0).
-- (v2.1; la versión de v1.5 se conserva como productoV15.)
producto :: Polinomio -> Polinomio -> Polinomio
producto (P a) (P b) =
    P [ m | (m:ms) <- group (sort [ productoMM x y | x <- a, y <- b ])
          , even (length ms) ]

-- Producto de v1.5, como referencia para las pruebas.
productoV15 :: Polinomio -> Polinomio -> Polinomio
productoV15 (P []) _     = P []
productoV15 (P (m:ms)) q = (productoMP m q) + (productoV15 (P ms) q)

prop_producto_v15 :: Polinomio -> Polinomio -> Bool
prop_producto_v15 p q = producto p q == productoV15 p q

-- Propiedades del producto de [CLAI 2009] que no estaban en v1.5.
prop_prod_asociativo :: Polinomio -> Polinomio -> Polinomio -> Bool
prop_prod_asociativo p q r = p*(q*r) == (p*q)*r

prop_prod_neutro :: Polinomio -> Bool
prop_prod_neutro p = p * uno == p

prop_prod_idempotente :: Polinomio -> Bool
prop_prod_idempotente p = p * p == p

prop_prod_bien_definido :: Polinomio -> Polinomio -> Bool
prop_prod_bien_definido p q = esPolinomio (p*q)

prop_prod_conmutativa :: Polinomio -> Polinomio -> Bool
prop_prod_conmutativa p q = p*q == q*p

-- ---------------------------------------------------------------------
-- Derivada de polinomios                                             --
-- ---------------------------------------------------------------------

-- (deriv p x) es la derivada del polinomio p respecto de la variable
-- x; es decir, la lista de monomios de p que contienen la variable x,
-- eliminándola. Por ejemplo,
--    *Main> deriv (P [M ["u"],M ["x"],M ["x","y"],M ["x","z"]]) "x"
--    1+y+z
deriv :: Polinomio -> Variable -> Polinomio
deriv (P ms) x = P (sort [M (delete x m) | (M m) <- ms, elem x m])
-- (v2.2) Se ordena el resultado: al quitar x, los monomios pueden quedar
-- desordenados (p.ej. [gr*q, gr*op*p] da [gr, gr*op*p] pero [gr*op*p] < [gr*q]
-- no se conserva) y el polinomio deja de ser canónico. No hace falta nub:
-- monomios distintos que contienen x siguen siendo distintos sin x.

prop_deriv_bien_definida :: Polinomio -> Variable -> Bool
prop_deriv_bien_definida p x = and [esPolinomio (deriv p y) | y <- x : variablesPol p]

prop_deriv_deriv :: Polinomio -> Variable -> Bool
prop_deriv_deriv p x = deriv (deriv p x) x == cero

prop_deriv_suma :: Polinomio -> Polinomio -> Variable -> Bool
prop_deriv_suma p q x = deriv (p+q) x == (deriv p x) + (deriv q x) 

-- (v2.2) Regla del producto de la derivada booleana. En v1.5 se comprobaba
-- la regla de Leibniz, deriv (p*q) == (deriv p)*q + p*(deriv q), que es
-- falsa con x*x = x: para p = q = x da 1 == 0. Falta el término
-- (deriv p)*(deriv q). El fallo solo aparecía cuando p y q contienen la
-- variable, que con variables aleatorias es raro; ahora se prueban todas
-- las variables de p y q.
prop_deriv_prod :: Polinomio -> Polinomio -> Variable -> Bool
prop_deriv_prod p q x =
    and [deriv (p*q) y == (deriv p y)*q + p*(deriv q y) + (deriv p y)*(deriv q y)
        | y <- x : variablesPol (p+q)]

-- La regla de Leibniz de v1.5 no vale: contraejemplo p = q = x.
prop_leibniz_falla :: Bool
prop_leibniz_falla = deriv (x*x) "x" /= (deriv x "x")*x + x*(deriv x "x")
  where x = P [M ["x"]]

-- ---------------------------------------------------------------------
-- Transformación de proposiciones en polinomios                      --
-- ---------------------------------------------------------------------

-- (tr f) es el polinomio correspondiente a la fórmula f.
tr :: FProp -> Polinomio
tr T          = uno
tr F          = cero
tr (Atom p)   = P [M [p]]
tr (Neg p)    = uno + (tr p)
tr (Conj a b) = (tr a) * (tr b)
tr (Disj a b) = (tr a) + (tr b) + ((tr a) * (tr b))
tr (Impl a b) = uno + ((tr a) + ((tr a) * (tr b)))
tr (Equi a b) = uno + ((tr a) + (tr b))

pro_tr_bien_definida :: FProp -> Bool
pro_tr_bien_definida f = esPolinomio (tr f)

-- ---------------------------------------------------------------------
-- Transformación de polinomios en proposiciones                      --
-- ---------------------------------------------------------------------

-- (theta2 m) es la fórmula correspondiente al polinomio p según las
-- siguientes reglas:
--    theta 0     = F
--    theta (a+b) = no ((theta a) <--> (theta b))
theta :: Polinomio -> FProp
theta (P ms) = thetaAux ms

thetaAux :: [Monomio] -> FProp
thetaAux []     = F
thetaAux [m]    = theta2 m
thetaAux (m:ms) = no ((theta2 m) <--> (theta (P ms)))

-- (theta2 m) es la fórmula correspondiente al monomio m según las
-- siguientes reglas:
--    theta2 1     = T
--    theta2 (x_i) = p_i
--    theta2 (a*b) = (theta2 a) /\ (theta2 b)
theta2 :: Monomio -> FProp
theta2 (M vs) = theta2Aux vs

theta2Aux :: [Variable] -> FProp
theta2Aux []     = T
theta2Aux [v]    = Atom v
theta2Aux (v:vs) = Conj (Atom v) (theta2Aux vs)

prop_theta_tr :: FProp -> Bool
prop_theta_tr p = equivalentes (theta (tr p)) p

prop_tr_theta :: Polinomio -> Bool
prop_tr_theta p = tr (theta p) == p

-- ---------------------------------------------------------------------
-- Derivación de fórmulas proposicionales                             --
-- ---------------------------------------------------------------------

-- (derivP f v) es la derivada de la fórmula proposicional f respecto de
-- la variable v. Por ejemplo,
--    *Polinomios> derivP (p /\ q --> r) "p"
--    no (q <--> (q /\ r))
--    *Polinomios> derivP (p /\ q --> r) "q"
--    no (p <--> (p /\ r))
--    *Polinomios> derivP (p /\ q --> r) "r"
--    (p /\ q)
--    *Polinomios> derivP (p /\ q --> p \/ q) "p"
--    F
derivP :: FProp -> Variable -> FProp
derivP f v = theta (deriv (tr f) v)

-- (sustituir f v g) es la fórmula obtenida sustituyendo en la fórmula f
-- la variable v por la fórmula g.
sustituir :: FProp -> Variable -> FProp -> FProp
sustituir T  _ _           = T
sustituir F  _ _           = F
sustituir (Atom x) v g 
    | x == v               = g
    | otherwise            = (Atom x)
sustituir (Neg f) v g      = Neg (sustituir f v g)
sustituir (Disj f1 f2) v g = Disj (sustituir f1 v g) (sustituir f2 v g)
sustituir (Conj f1 f2) v g = Conj (sustituir f1 v g) (sustituir f2 v g)
sustituir (Impl f1 f2) v g = Impl (sustituir f1 v g) (sustituir f2 v g)
sustituir (Equi f1 f2) v g = Equi (sustituir f1 v g) (sustituir f2 v g)

-- Proposición 1 (p.6) del artículo de Calculemus.
prop_derivP_sustituir :: FProp -> Bool
prop_derivP_sustituir f = 
    and [equivalentes (derivP f x) 
                      (no (sustituir f x (no (Atom x))) <--> f) |
         x <- variablesProp f]

variablesProp f = [v | (Atom v) <- simbolosPropForm f]

-- ---------------------------------------------------------------------
-- La regla de independencia (regla delta)                            --
-- ---------------------------------------------------------------------

-- (indep p x) es el polinomio formado por los monomios de que no
-- contienen la variable x. Por ejemplo,
--    *Polinomios> indep (P[M["x","y"],M["y","u"],M ["z"]]) "x"
--    y*u+z
indep :: Polinomio -> Variable -> Polinomio
indep (P ms) x = P [M m | (M m) <- ms, notElem x m]

deltap :: Polinomio -> Polinomio -> Variable -> Polinomio
deltap a1 a2 v = uno + ((uno+a1*a2)*(uno+a1*c2+a2*c1+c1*c2))
    where
      c1 = deriv a1 v
      c2 = deriv a2 v

-- deltap' es la forma de la regla en términos de coeficientes
-- (a_i = b_i + x*c_i). Necesita 3 productos frente a los 5 de deltap,
-- por lo que es la que usa delta desde v2.1. Lógicamente es
--    d_x(a1,a2) = (a1 a2)[x:=0]  \/  (a1 a2)[x:=1].
deltap' :: Polinomio -> Polinomio -> Variable -> Polinomio
deltap' a1 a2 v = uno + (uno+b1*b2)*(uno+(b1+c1)*(b2+c2))
    where
      c1 = deriv a1 v
      c2 = deriv a2 v
      b1 = indep a1 v
      b2 = indep a2 v

prop_equiv_deltap_deltap' :: Polinomio -> Polinomio -> Bool
prop_equiv_deltap_deltap' a1 a2 =
    and [deltap a1 a2 v == deltap' a1 a2 v | v <- variablesPol (a1+a2)]

variablesMon :: Monomio -> [Variable]
variablesMon (M vs) = vs

variablesPol :: Polinomio -> [Variable]
variablesPol (P [])     = []
variablesPol (P (m:ms)) = (variablesMon m) `union` (variablesPol (P ms))

-- (v2.1) Se usa deltap', que da el mismo polinomio que deltap
-- (prop_equiv_deltap_deltap') con menos productos.
delta :: FProp -> FProp -> Variable -> FProp
delta f1 f2 v = theta (deltap' (tr f1) (tr f2) v)

-- Nota. El ejemplo de la p. 6 no se verifica, ya que
--    *Polinomios> delta (r --> p \/ q) (s --> p /\ q) "q"
--    no (T <--> no ((p /\ s) <--> s))
-- que no es equivalente a (no r \/ (p \/ no s))

-- ---------------------------------------------------------------------
-- Adecuación y completitud de la regla de independencia              --
-- ---------------------------------------------------------------------

prop_adecuacion_delta :: FProp -> FProp -> Bool
prop_adecuacion_delta f1 f2 = 
    and [esConsecuencia [f1, f2] (delta f1 f2 x) |
         x <- variablesProp (f1 /\ f2)]

-- (pares xs) es la lista de los pares de elementos xs xon el primero
-- menor o igual que el segundo. Por ejemplo,
--    *Polinomios> pares [1..4]
--    [(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]
pares :: [a] -> [(a,a)]
pares []  = []
pares [x] = [(x,x)]
pares (x:xs) = [(x,y) | y <- (x:xs)] ++ (pares xs)

-- (derivadas fs x) es la lista de las proposiciones obtenidas aplicando
-- la regla delta a dos fórmulas de fs respecto de la variable x.
derivadas :: [FProp] -> Variable -> [FProp]
derivadas fs x = delete T (nub [delta f1 f2 x | (f1,f2) <- pares fs])

-- (deltaRefutable fs) se verifica si fs es refutable mediante la regla
-- delta. 
deltaRefutable :: [FProp] -> Bool
deltaRefutable [] = False
deltaRefutable fs =
    (elem F fs) || (deltaRefutable (derivadas fs (eligeVariable fs)))
    where eligeVariable fs = head (concat [variablesProp f | f <- fs])

prop_adecuacion_completitud_delta :: [FProp] -> Bool
prop_adecuacion_completitud_delta fs = 
    esInconsistente fs == deltaRefutable fs

-- (deltaDemostrable fs g) se verifica si g es demostrable a partir de
-- fs usando la regla delta. Por ejemplo,
--    *Polinomios> deltaDemostrable [p --> q, q --> r] (p --> r)
--    True
deltaDemostrable :: [FProp] -> FProp -> Bool
deltaDemostrable fs g = deltaRefutable ((no g):fs)

prop_adecuacion_completitud_delta_2 :: [FProp] -> FProp -> Bool
prop_adecuacion_completitud_delta_2 fs g =
    esConsecuencia fs g == deltaDemostrable fs g

deltaTeorema :: FProp -> Bool
deltaTeorema f = deltaRefutable [no f]

prop_adecuacion_completitud_delta_3 :: FProp -> Bool
prop_adecuacion_completitud_delta_3 f =
    esValida f == deltaTeorema f

-- ---------------------------------------------------------------------
-- Propiedades de la regla de independencia                           --
-- ---------------------------------------------------------------------

-- Prop. 3.1 de [Calculemus 2009]: d_x(x,F) == F{x/T}.
-- (v2.1: en v1.5 la comprensión no usaba la variable y solo se
-- comprobaba "p".)
prop_delta_1 :: FProp -> Bool
prop_delta_1 f = 
    and [equivalentes (delta (Atom x) f x) (sustituir f x T) |
         x <- variablesProp f]

-- ---------------------------------------------------------------------
-- Bibliografía                                                       --
-- ---------------------------------------------------------------------

-- 1. "Zhegalkin polynomial" en Wikipedia.
-- 2. "Conservative retractions of propositional logic theories by means of
--    boolean derivatives. Theoretical foundations"
-- 3. POLYBORI-A_Grobner_basis_framework_for_Boolean_polynomials.pdf
-- 4. M. Clegg, J. Edmonds y R. Impagliazzo (1996). Using the Groebner
--    basis algorithm to find proofs of unsatisfiability. pp. 174–183.

-- ---------------------------------------------------------------------
-- Pendientes                                                         --
-- ---------------------------------------------------------------------

-- * Escribir la regla delta con las simplificaciones de la sección 5.
