import DeltaLean
open Delta

/-! Ejecución de los procedimientos certificados (`lake env lean Demo.lean`). -/

-- [Calc09] p. 52: {p → q, q ∨ r → s, ¬(p → s)} es refutable.   p=0 q=1 r=2 s=3
def p := Form.var 0
def q := Form.var 1
def r := Form.var 2
def s := Form.var 3
#eval refutableN [.impl p q, .impl (.disj q r) s, .neg (.impl p s)]   -- true
#eval refutableN [.impl p q, .impl (.disj q r) s, .neg (.impl p r)]   -- false: no se sigue p → r

-- [Calc09] p. 46: Σ = {Virus → Animal ∨ ME, Mammals → Animal ∧ ME, Animal → ¬Plant}
-- Virus=10 Animal=11 ME=12 Mammals=13 Plant=14
def vi := Form.var 10
def an := Form.var 11
def me := Form.var 12
def ma := Form.var 13
def pl := Form.var 14
def sigma : List Form := [.impl vi (.disj an me), .impl ma (.conj an me), .impl an (.neg pl)]
def sigmaR := retraccionN sigma [10, 11, 13, 14]       -- elimina MobileEntity
#eval (sigmaR.map Form.vars).flatten.eraseDups           -- solo variables de L
#eval refutableN (.neg (.impl ma an) :: sigmaR)        -- true:  [Σ, L] ⊨ Mammals → Animal
#eval refutableN (.neg (.impl an (.neg pl)) :: sigmaR) -- true:  [Σ, L] ⊨ Animal → ¬Plant
#eval refutableN (.neg (.impl vi an) :: sigmaR)        -- false: [Σ, L] ⊭ Virus → Animal
#eval sigmaR.length
-- [CLA08] §6: ∂_La(A → ¬La, Le ∧ Mo → La)   A=20 La=21 Le=22 Mo=23
def A := Form.var 20
def La := Form.var 21
def Le := Form.var 22
def Mo := Form.var 23
def delta6 := retraccionN [.impl A (.neg La), .impl (.conj Le Mo) La] [20, 22, 23]
#eval refutableN (.neg (.neg (.conj A (.conj Le Mo))) :: delta6)   -- true:  ⊨ ¬(A ∧ Le ∧ Mo)
#eval refutableN (.neg (.impl A (.conj Le Mo)) :: delta6)          -- false: el resultado del artículo no se sigue
