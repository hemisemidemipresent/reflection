import ReflectionOCF.Single.Upper.Tactics

/-!
# A well-ordering proof for terms of `C` inside `KP + Π_N`-reflection: relations and facts

`T`: a set of codes in a model `(M, E)`; `Ob`: the legal terms and expressions, ordered by `lt`; `Tm`: those below the point `T` (values); `V`: the values `C(α, β)`, `α ≠ 0`.
For `v = C(α, β)`: `dg v α`; `dl v ξ`: `ξ` is the last exponent of `α`; `st v a`: `a` is the largest coefficient of `α`. `Co ξ c`: `c` is a hereditary coefficient of `ξ`; `Lx ξ η`: `η` is the last exponent.
`Cr θ c d`: `d < θ` is one of the values `c` is built from, where values `≥ θ` are decomposed; `Sb θ c d`: `d ≥ θ` is one of the decomposed ones; `Hs θ c`: the
decomposed ones have coefficients `< c`, i.e. `c ∈ H_c(θ)`. `K t = Cr t t`; `Ks t`: its closure. `Rt c r`: `c = r + n`.
`Bt t s`: `s < t < s⁺`; `Bl s t`: `s < t`, and the last exponent of `s` is smaller.
`Sn y e z`: `z = y + e`, where `e` is the last monomial of `z`; `Mo a b e`: `e = T^a·b`. `Bd k ξ`: `ξ` is below a tower of height `k`.

Indices of reflection properties: `Id j k ξ b`: `k` codes the level `j`, the expression `ξ` and the bound `b`. `Ci j i ζ b`: `i` codes `(j + m, lx^m ζ, b)`. `Lw ν k`: `ν` codes a request
for `k`: a target `Tg ν ζ`, `ζ < ξ`, a list of indices of lower level, and a list of terms `Cf ν`; `Ky ν i`: the indices that have to hold after the reflection.

`Cc U t y`: `y` is built from `U`, below `t`, over some base point. `X` is *distinguished* (`Ds`) if it is well-founded, contains `t` iff `Gg X t` and `Vd X t`, for `t` below some element of `X`, and all its elements
have these two properties. `Vd X t`: the largest coefficient of `t` is in the accessible part of `{y | Cc X t y}`.
-/
namespace ROCF.Sw
export Lb (un_ex coll_dq)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

structure Rl (M : Type) where
  (Ob V Tm : M → Prop)
  (lt Bt Bl Ks dg dl Co Rt st Sm Hs Lx Ky Cf Lw ll Tg : M → M → Prop)
  (Cr Sb Sn Mo : M → M → M → Prop)
  (Bd Lv : ℕ → M → Prop)
  (Id Ci : ℕ → M → M → M → Prop)
  (z0 : M)
def Rl.K {M : Type} (R : Rl M) (t d : M) : Prop := R.Cr t t d
def leR {M : Type} (R : Rl M) (x y : M) : Prop := x = y ∨ R.lt x y

section
variable {M : Type} (E : M → M → Prop) (T : M) (R : Rl M)
/-- Definability of the relations. -/
structure DR : Prop where
  Ob : Dq E true fun q : Unit × M => R.Ob q.2
  V : Dq E true fun q : Unit × M => R.V q.2
  Tm : Dq E true fun q : Unit × M => R.Tm q.2
  lt : Dq E true fun q : (Unit × M) × M => R.lt q.1.2 q.2
  Bt : Dq E true fun q : (Unit × M) × M => R.Bt q.1.2 q.2
  Bl : Dq E true fun q : (Unit × M) × M => R.Bl q.1.2 q.2
  Ks : Dq E true fun q : (Unit × M) × M => R.Ks q.1.2 q.2
  dg : Dq E true fun q : (Unit × M) × M => R.dg q.1.2 q.2
  dl : Dq E true fun q : (Unit × M) × M => R.dl q.1.2 q.2
  Co : Dq E true fun q : (Unit × M) × M => R.Co q.1.2 q.2
  Rt : Dq E true fun q : (Unit × M) × M => R.Rt q.1.2 q.2
  st : Dq E true fun q : (Unit × M) × M => R.st q.1.2 q.2
  Hs : Dq E true fun q : (Unit × M) × M => R.Hs q.1.2 q.2
  Lx : Dq E true fun q : (Unit × M) × M => R.Lx q.1.2 q.2
  Ky : Dq E true fun q : (Unit × M) × M => R.Ky q.1.2 q.2
  Cf : Dq E true fun q : (Unit × M) × M => R.Cf q.1.2 q.2
  Lw : Dq E true fun q : (Unit × M) × M => R.Lw q.1.2 q.2
  ll : Dq E true fun q : (Unit × M) × M => R.ll q.1.2 q.2
  Tg : Dq E true fun q : (Unit × M) × M => R.Tg q.1.2 q.2
  Cr : Dq E true fun q : ((Unit × M) × M) × M => R.Cr q.1.1.2 q.1.2 q.2
  Sb : Dq E true fun q : ((Unit × M) × M) × M => R.Sb q.1.1.2 q.1.2 q.2
  Sn : Dq E true fun q : ((Unit × M) × M) × M => R.Sn q.1.1.2 q.1.2 q.2
  Mo : Dq E true fun q : ((Unit × M) × M) × M => R.Mo q.1.1.2 q.1.2 q.2
  Bd : ∀ k, Dq E true fun q : Unit × M => R.Bd k q.2
  Lv : ∀ k, Dq E true fun q : Unit × M => R.Lv k q.2
  Id : ∀ k, Dq E true fun q : ((Unit × M) × M) × M => R.Id k q.1.1.2 q.1.2 q.2
  Ci : ∀ k, Dq E true fun q : ((Unit × M) × M) × M => R.Ci k q.1.1.2 q.1.2 q.2

def KS (U : M → Prop) (t : M) : Prop := ∀ d, E d T → R.K t d → U d
/-- `t ∈ 𝒢(U)`, without the condition `V t`. -/
def Gg (U : M → Prop) (t : M) : Prop := KS E T R U t ∧ ∀ s, E s T → R.Bt t s → KS E T R U s → U s
/-- `g` is a set of pairs `(y, u)`, `y ∈ S`, such that for `z < y` in `S` there is a pair `(z, w)` with `w ∈ u`. -/
def Cg (S g : M) : Prop := ∀ p, E p g → ∀ s, E s p → ∀ y, E y s → ∀ u, E u s → Pr E p y u →
  E y S ∧ ∀ z, E z S → R.lt z y → ∃ w, E w u ∧ ∃ q, E q g ∧ Pr E q z w
/-- `g` witnesses that `<` on `S` is well-founded below `t`. -/
def Wr (S g t : M) : Prop := Cg E R S g ∧ ∃ p, E p g ∧ ∃ s, E s p ∧ ∃ u, E u s ∧ Pr E p t u
/-- `y` is built from `U`, below `t`. -/
def Cc (U : M → Prop) (t y : M) : Prop := ∃ θ, E θ T ∧ R.Hs θ y ∧ ∀ d, E d T → R.Cr θ y d → U d ∧ R.lt d t
/-- `S = {y | Cc U t y}` and `A` is its accessible part, with witnesses in `a`. -/
def IsA (U : M → Prop) (a t S A : M) : Prop := (∀ y, E y T → (E y S ↔ Cc E T R U t y)) ∧ (∀ y, E y S → E y T) ∧
  (∀ y, E y A → E y S ∧ ∃ g, E g a ∧ Wr E R S g y) ∧ ∀ y, E y S → (∀ z, E z S → R.lt z y → E z A) → E y A
/-- `a` has the accessible parts for all `t`. -/
def Dat (U : M → Prop) (a : M) : Prop := ∀ t, E t T → ∃ S, E S a ∧ ∃ A, E A a ∧ IsA E T R U a t S A
/-- The stage of `t` is accessible, according to `a`. -/
def VdA (U : M → Prop) (a t : M) : Prop := ∃ b, E b T ∧ R.st t b ∧ ∃ S, E S a ∧ ∃ A, E A a ∧ IsA E T R U a t S A ∧ E b A
def Vd (U : M → Prop) (t : M) : Prop := ∃ b, R.st t b ∧ ∃ S g, (∀ y, E y S ↔ E y T ∧ Cc E T R U t y) ∧ Wr E R S g b
/-- `X` is distinguished, with data in `h`. -/
def Ds (X h : M) : Prop := (∀ t, E t X → R.V t ∧ (∃ g, E g h ∧ Wr E R X g t) ∧ Gg E T R (fun x => E x X) t ∧ VdA E T R (fun x => E x X) h t) ∧
  (∀ t, E t T → R.V t → (∃ x, E x X ∧ R.lt t x) → Gg E T R (fun x => E x X) t → VdA E T R (fun x => E x X) h t → E t X) ∧ Dat E T R (fun x => E x X) h
/-- The same without the data. -/
def Dt (X : M) : Prop := (∀ t, E t X → R.V t ∧ (∃ g, Wr E R X g t) ∧ Gg E T R (fun x => E x X) t ∧ Vd E T R (fun x => E x X) t) ∧
  ∀ t, R.V t → (∃ x, E x X ∧ R.lt t x) → Gg E T R (fun x => E x X) t → Vd E T R (fun x => E x X) t → E t X
end

end ROCF.Sw
