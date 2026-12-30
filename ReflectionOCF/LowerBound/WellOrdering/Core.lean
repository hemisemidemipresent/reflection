import ReflectionOCF.LowerBound.Definability.ModelTools

/-!
# Well-ordering proofs inside `KP + Π_N`-reflection, `N ≥ 3`: sets of terms

Relations on a set `T` of terms in a model `(M, E)`, with the facts that the proof uses (`Fc`). All are first-order statements about terms.

`V t`: `t` is a collapse, `Ω`, or `μ⁺`; `Nx t`: `t = μ⁺` (or `Ω`). For `t = ψ_π^d(a)`: `ix t π`, `dg t d`, `st t a`. `Bl t η`: `η` is reached from `t` by taking first indices.
`Cr θ c d`: `d < θ` is one of the collapses `c` is built from, where collapses `≥ θ` are decomposed; `Sb θ c d`: `d ≥ θ` is one of the decomposed ones; `Hs θ c`: the
decomposed ones have stages `< c`, i.e. `c ∈ H_c(θ)`. `K t = Cr t t`. `Cm c d`: `d` is a maximal collapse in `c`; `ar t d`: in an argument of `t`.
`Bt t s`: `s < t < π` for the first index `π` of `s`.

Degrees are coded by terms: `Ky d k`: `k` is a component of `d` (a level with a tree); `Lv j k`, `ll i k`: levels; `Cf d c`: `c` is a coefficient in `d`; `Lw d k`: the components of `d` from
the level of `k` on are together smaller than `k`; `Up m c k`: `k = m_j + Λ^{m_{j+1}}·c`, where `j+1` is the top level of `m`; `Tp c k`: `k = Λ^0·c` at level `N-1`.

`X` is *distinguished* (`Ds`) if it is well-founded, contains `t` iff `G X t` and `Vd X t`, for `t` below some element of `X`, and all its elements have these two properties.
`Vd X t`: the stage of `t` is in the accessible part of `{y | Hs t y, Cr t y ⊆ X}`.
-/
namespace ROCF.Ln
export Lb (un_ex coll_dq)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

structure Rl (M : Type) where
  (V Nx : M → Prop)
  (lt Bt Bl dg Cm ar Sc st LE Sm ix Hs Ky Cf Lw ll Tp : M → M → Prop)
  (Cr Sn Sb Up : M → M → M → Prop)
  (Bd Lv : ℕ → M → Prop)
  (kk z0 : M)
def Rl.K {M : Type} (R : Rl M) (t d : M) : Prop := R.Cr t t d
def leR {M : Type} (R : Rl M) (x y : M) : Prop := x = y ∨ R.lt x y

section
variable {M : Type} (E : M → M → Prop) (T : M) (R : Rl M)
/-- Definability of the relations. -/
structure DR : Prop where
  V : Dq E true fun q : Unit × M => R.V q.2
  Nx : Dq E true fun q : Unit × M => R.Nx q.2
  lt : Dq E true fun q : (Unit × M) × M => R.lt q.1.2 q.2
  Bt : Dq E true fun q : (Unit × M) × M => R.Bt q.1.2 q.2
  Bl : Dq E true fun q : (Unit × M) × M => R.Bl q.1.2 q.2
  dg : Dq E true fun q : (Unit × M) × M => R.dg q.1.2 q.2
  Cm : Dq E true fun q : (Unit × M) × M => R.Cm q.1.2 q.2
  ar : Dq E true fun q : (Unit × M) × M => R.ar q.1.2 q.2
  Sc : Dq E true fun q : (Unit × M) × M => R.Sc q.1.2 q.2
  st : Dq E true fun q : (Unit × M) × M => R.st q.1.2 q.2
  LE : Dq E true fun q : (Unit × M) × M => R.LE q.1.2 q.2
  ix : Dq E true fun q : (Unit × M) × M => R.ix q.1.2 q.2
  Hs : Dq E true fun q : (Unit × M) × M => R.Hs q.1.2 q.2
  Ky : Dq E true fun q : (Unit × M) × M => R.Ky q.1.2 q.2
  Cf : Dq E true fun q : (Unit × M) × M => R.Cf q.1.2 q.2
  Lw : Dq E true fun q : (Unit × M) × M => R.Lw q.1.2 q.2
  ll : Dq E true fun q : (Unit × M) × M => R.ll q.1.2 q.2
  Tp : Dq E true fun q : (Unit × M) × M => R.Tp q.1.2 q.2
  Cr : Dq E true fun q : ((Unit × M) × M) × M => R.Cr q.1.1.2 q.1.2 q.2
  Sn : Dq E true fun q : ((Unit × M) × M) × M => R.Sn q.1.1.2 q.1.2 q.2
  Sb : Dq E true fun q : ((Unit × M) × M) × M => R.Sb q.1.1.2 q.1.2 q.2
  Up : Dq E true fun q : ((Unit × M) × M) × M => R.Up q.1.1.2 q.1.2 q.2
  Bd : ∀ k, Dq E true fun q : Unit × M => R.Bd k q.2
  Lv : ∀ k, Dq E true fun q : Unit × M => R.Lv k q.2

/-- Facts about terms; `T` has the terms of level `n`; there are `L` levels of degrees. -/
structure Fc (L n : ℕ) : Prop where
  ltT : ∀ {x y}, R.lt x y → E x T ∧ E y T
  tr : ∀ {x y z}, R.lt x y → R.lt y z → R.lt x z
  irr : ∀ {x}, ¬ R.lt x x
  tot : ∀ {x y}, E x T → E y T → R.lt x y ∨ x = y ∨ R.lt y x
  VT : ∀ {x}, R.V x → E x T
  KV : ∀ {t d}, R.K t d → R.V t ∧ R.V d ∧ R.lt d t ∧ R.Sm d t
  crM : ∀ {θ c d0}, R.Cr θ c d0 → ∃ m, R.Cr θ c m ∧ ∀ d, R.Cr θ c d → leR R d m
  Bt1 : ∀ {t s}, R.Bt t s → R.V t ∧ R.V s ∧ R.lt s t
  BtT : ∀ {t s u}, R.Bt t s → R.lt s u → leR R u t → R.V u → R.Bt u s
  climb : ∀ {t η}, R.V t → R.V η → R.lt t η → R.Bl t η ∨ ∃ τ, leR R t τ ∧ R.Bt η τ ∧ ∀ d, R.K τ d → R.K t d
  crV : ∀ {θ c d}, R.Cr θ c d → R.V d ∧ R.lt d θ ∧ E c T
  cr9 : ∀ {η t e}, R.V t → leR R η t → R.Cr η t e → ∃ d, R.K t d ∧ ((d = e ∧ R.lt e η) ∨ (leR R η d ∧ R.Cr η d e))
  dgE : ∀ {γ}, R.V γ → ∃ ζ, E ζ T ∧ R.dg γ ζ
  dg1 : ∀ {γ ζ ζ'}, R.dg γ ζ → R.dg γ ζ' → ζ = ζ'
  dgB : ∀ {γ ζ}, R.dg γ ζ → E ζ T ∧ R.Bd n ζ ∧ ∀ c, R.Cm ζ c → R.ar γ c
  CmV : ∀ {x d}, R.Cm x d → E x T ∧ R.V d
  CmS : ∀ {d c}, R.V d → R.Cm d c → c = d
  Cmax : ∀ {x d0}, R.Cm x d0 → ∃ m, R.Cm x m ∧ ∀ d, R.Cm x d → leR R d m
  CmLe : ∀ {x y d}, R.lt x R.kk → leR R y x → R.Cm y d → ∃ m, R.Cm x m ∧ leR R d m
  Vk : ∀ {x}, R.V x → R.lt x R.kk
  arV : ∀ {v c}, R.ar v c → R.V v ∧ R.V c ∧ R.Sm c v
  Kar : ∀ {v d}, R.K v d → ∃ c, R.ar v c ∧ (c = d ∨ (leR R v c ∧ R.Cr v c d))
  stE : ∀ {v}, R.V v → R.Nx v ∨ ∃ a, R.st v a
  stB : ∀ {v a}, R.st v a → R.V v ∧ E a T ∧ R.Bd n a ∧ ∀ c, R.Cm a c → R.ar v c
  st1 : ∀ {v a a'}, R.st v a → R.st v a' → a = a'
  NxV : ∀ {v}, R.Nx v → R.V v
  stN : ∀ {v a}, R.Nx v → ¬ R.st v a
  NxK : ∀ {v c}, R.Nx v → R.ar v c → R.K v c
  NxB : ∀ {v s}, R.Nx v → R.Bt v s → ∃ δ, R.K v δ ∧ leR R s δ
  tri : ∀ {v s a b}, R.Bt v s → R.st v a → R.st s b → R.lt b a ∨ (b = a ∧ ∃ ξ ν, R.dg s ξ ∧ R.dg v ν ∧ R.lt ξ ν) ∨ ∃ δ, R.K v δ ∧ leR R s δ
  sc1 : ∀ {s c}, R.ar s c → R.K s c ∨ R.Sc s c
  sc2 : ∀ {s c c'}, R.Sc s c → R.ar c c' → R.K s c' ∨ R.Sc s c'
  sc3 : ∀ {s c}, R.Sc s c → R.V c ∧ ∀ b e, R.st s b → R.st c e → R.lt e b
  scN : ∀ {s c}, R.Nx s → ¬ R.Sc s c
  z0T : E R.z0 T
  z0l : ∀ {x}, ¬ R.lt x R.z0
  SnT : ∀ {y e z}, R.Sn y e z → E y T ∧ E e T ∧ E z T ∧ R.lt y z ∧ R.Sm y z ∧ ∀ d, R.Cm y d ∨ R.Cm e d → R.Cm z d
  dec : ∀ {x}, E x T → x ≠ R.z0 → ∃ y e, R.Sn y e x
  mid : ∀ {y e z x}, R.Sn y e z → R.lt y x → R.lt x z → ∃ x' e', R.Sn x' e' x ∧ R.lt e' e ∧ leR R y x'
  LEs : ∀ {y e' x e}, R.Sn y e' x → R.LE x e → leR R e' e ∧ R.LE y e
  lead : ∀ {x}, E x T → x ≠ R.z0 → ∃ e, E e T ∧ R.LE x e ∧ leR R e x ∧ (∀ d, R.Cm e d → R.Cm x d) ∧ (R.V e ∧ R.Cm x e ∨ e = R.kk ∨ R.Sm e x)
  Bd0 : ∀ {x}, R.Bd 0 x → leR R x R.kk
  BdS : ∀ {k x}, R.Bd (k + 1) x → x = R.z0 ∨ ∃ e, E e T ∧ R.LE x e ∧ R.Bd k e ∧ ∀ d, R.Cm e d → R.Cm x d
  BdD : ∀ {k x y}, R.Bd k x → R.lt y x → R.Bd k y
  -- decomposition with a base point
  sbV : ∀ {θ c d}, R.Sb θ c d → R.V d ∧ leR R θ d ∧ E c T
  sbA : ∀ {θ c d e}, R.Sb θ c d → R.ar d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)
  sbC : ∀ {θ c d}, R.V θ → R.Cm c d → (R.lt d θ → R.Cr θ c d) ∧ (leR R θ d → R.Sb θ c d)
  sbK : ∀ {θ c d e}, R.Sb θ c d → R.K d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)
  sbI : ∀ {θ c d π}, R.Sb θ c d → R.ix d π → R.V π → R.Sb θ c π
  sbH : ∀ {θ c d e}, R.Hs θ c → R.Sb θ c d → R.st d e → R.lt e c
  sbR : ∀ {θ δ c}, R.V θ → R.V δ → E c T → (∀ d, R.Sb θ c d → leR R δ d) → (∀ e, R.Cr θ c e → R.lt e δ) →
    (∀ e, R.Cr δ c e → R.Cr θ c e) ∧ (R.Hs θ c → R.Hs δ c)
  hsT : ∀ {θ c}, R.Hs θ c → E c T
  -- indices
  ixV : ∀ {t π}, R.ix t π → R.V t ∧ R.lt t π ∧ (∃ a, R.st t a) ∧ (π = R.kk ∨ R.V π ∧ R.Sm π t)
  ixS : ∀ {d δ e a}, R.ix d δ → R.st d e → R.st δ a → R.lt a e
  ixB : ∀ {t s}, R.V t → R.V s → R.lt s t → R.Bt t s ∨ ∃ π, R.ix s π ∧ leR R π t
  BlI : ∀ {t η}, R.Bl t η → R.V t ∧ R.V η ∧ R.lt t η ∧ ∃ π, R.ix t π ∧ (π = η ∨ R.Bl π η)
  BlC : ∀ {δ γ π}, δ = γ ∨ R.Bl δ γ → R.ix γ π → R.V π → R.Bl δ π
  top : ∀ {δ}, R.V δ → ∃ τ, (δ = τ ∨ R.Bl δ τ) ∧ (R.Nx τ ∨ R.ix τ R.kk)
  -- coefficients and stages over the point itself
  coA : ∀ {δ a}, R.st δ a → R.Hs δ a ∧ ∀ e, R.Cr δ a e → R.K δ e
  coS : ∀ {δ γ b a}, δ = γ ∨ R.Bl δ γ → R.st γ b → R.st δ a → leR R b a ∧ R.Hs δ b ∧ ∀ e, R.Cr δ b e → R.K δ e
  coC : ∀ {δ γ ν c}, δ = γ ∨ R.Bl δ γ → R.dg γ ν → R.Cf ν c → R.Hs δ c ∧ ∀ e, R.Cr δ c e → R.K δ e
  -- degrees
  kyT : ∀ {ν k}, R.Ky ν k → E ν T ∧ E k T
  lwT : ∀ {ν k}, R.Lw ν k → E ν T ∧ E k T
  cfT : ∀ {ν c}, R.Cf ν c → E c T
  upT : ∀ {m c k}, R.Up m c k → E k T ∧ E c T
  tpT : ∀ {c k}, R.Tp c k → E k T ∧ E c T
  ru : ∀ {γ π ν m a}, R.ix γ π → R.V π → R.dg γ ν → R.dg π m → R.st γ a →
    ∃ k, R.Ky m k ∧ R.Lw ν k ∧ ∀ i, R.Ky ν i → R.ll i k → R.Ky m i ∨ R.Up m a i
  ruK : ∀ {γ ν a}, R.ix γ R.kk → R.dg γ ν → R.st γ a → ∀ i, R.Ky ν i → R.Tp a i
  ruN : ∀ {τ m k ν}, R.Nx τ → R.dg τ m → R.Ky m k → R.Lw ν k → ∀ i, ¬ R.Ky ν i
  up : ∀ {m c k ν}, R.Up m c k → R.Lw ν k → (∃ k0, R.Ky m k0 ∧ R.Lw ν k0 ∧ ∀ i, R.ll i k0 → R.ll i k) ∨
    ∃ k1, R.Ky m k1 ∧ R.Lw ν k1 ∧ ∀ i, R.Ky ν i → R.ll i k1 → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Up m c' i
  tp : ∀ {c k ν}, R.Tp c k → R.Lw ν k → ∀ i, R.Ky ν i → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Tp c' i
  lv1 : ∀ {i k}, R.ll i k → ∃ j, j < L ∧ R.Lv j k
  lv2 : ∀ {j i k}, j < L → R.Lv j k → R.ll i k → ∃ j', j' < j ∧ R.Lv j' i
  lv3 : ∀ {j j' k}, j < L → j' < L → R.Lv j k → R.Lv j' k → j = j'
  lvK : ∀ {ν k}, R.Ky ν k → ∃ j, j < L ∧ R.Lv j k
  ind : ∀ P : M → Prop, Dq E false (fun q : Unit × M => P q.2) → (∀ x, E x T → (∀ y, E y T → R.Sm y x → P y) → P x) → ∀ x, E x T → P x

def KS (U : M → Prop) (t : M) : Prop := ∀ d, E d T → R.K t d → U d
/-- `t ∈ 𝒢(U)`, without the condition `V t`. -/
def Gg (U : M → Prop) (t : M) : Prop := KS E T R U t ∧ ∀ s, E s T → R.Bt t s → KS E T R U s → U s
/-- `g` is a set of pairs `(y, u)`, `y ∈ S`, such that for `z < y` in `S` there is a pair `(z, w)` with `w ∈ u`. -/
def Cg (S g : M) : Prop := ∀ p, E p g → ∀ s, E s p → ∀ y, E y s → ∀ u, E u s → Pr E p y u →
  E y S ∧ ∀ z, E z S → R.lt z y → ∃ w, E w u ∧ ∃ q, E q g ∧ Pr E q z w
/-- `g` witnesses that `<` on `S` is well-founded below `t`. -/
def Wr (S g t : M) : Prop := Cg E R S g ∧ ∃ p, E p g ∧ ∃ s, E s p ∧ ∃ u, E u s ∧ Pr E p t u
/-- `y` is built from `U` over `t`, with stages `< y`. -/
def Cc (U : M → Prop) (t y : M) : Prop := R.Hs t y ∧ ∀ d, E d T → R.Cr t y d → U d
/-- `S = {y | Cc U t y}` and `A` is its accessible part, with witnesses in `a`. -/
def IsA (U : M → Prop) (a t S A : M) : Prop := (∀ y, E y T → (E y S ↔ Cc E T R U t y)) ∧ (∀ y, E y S → E y T) ∧
  (∀ y, E y A → E y S ∧ ∃ g, E g a ∧ Wr E R S g y) ∧ ∀ y, E y S → (∀ z, E z S → R.lt z y → E z A) → E y A
/-- `a` has the accessible parts for all `t`. -/
def Dat (U : M → Prop) (a : M) : Prop := ∀ t, E t T → ∃ S, E S a ∧ ∃ A, E A a ∧ IsA E T R U a t S A
/-- The stage of `t` is accessible, according to `a`. -/
def VdA (U : M → Prop) (a t : M) : Prop := R.Nx t ∨ ∃ b, E b T ∧ R.st t b ∧ ∃ S, E S a ∧ ∃ A, E A a ∧ IsA E T R U a t S A ∧ E b A
def Vd (U : M → Prop) (t : M) : Prop := R.Nx t ∨ ∃ b, R.st t b ∧ ∃ S g, (∀ y, E y S ↔ E y T ∧ Cc E T R U t y) ∧ Wr E R S g b
/-- `X` is distinguished, with data in `h`. -/
def Ds (X h : M) : Prop := (∀ t, E t X → R.V t ∧ (∃ g, E g h ∧ Wr E R X g t) ∧ Gg E T R (fun x => E x X) t ∧ VdA E T R (fun x => E x X) h t) ∧
  (∀ t, E t T → R.V t → (∃ x, E x X ∧ R.lt t x) → Gg E T R (fun x => E x X) t → VdA E T R (fun x => E x X) h t → E t X) ∧ Dat E T R (fun x => E x X) h
/-- The same without the data. -/
def Dt (X : M) : Prop := (∀ t, E t X → R.V t ∧ (∃ g, Wr E R X g t) ∧ Gg E T R (fun x => E x X) t ∧ Vd E T R (fun x => E x X) t) ∧
  ∀ t, R.V t → (∃ x, E x X ∧ R.lt t x) → Gg E T R (fun x => E x X) t → Vd E T R (fun x => E x X) t → E t X
end

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} (D : DR E R) [Nonempty M]
include D
section
variable {Γ : Type} [Ctx M Γ] {f g l : Γ → M}
theorem DR.eV (hf : Vr f) : Dq E true fun γ => R.V (f γ) := Dq.a1 D.V hf
theorem DR.eNx (hf : Vr f) : Dq E true fun γ => R.Nx (f γ) := Dq.a1 D.Nx hf
theorem DR.eBd (k : ℕ) (hf : Vr f) : Dq E true fun γ => R.Bd k (f γ) := Dq.a1 (D.Bd k) hf
theorem DR.eLv (k : ℕ) (hf : Vr f) : Dq E true fun γ => R.Lv k (f γ) := Dq.a1 (D.Lv k) hf
theorem DR.elt (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.lt (f γ) (g γ) := Dq.a2 D.lt hf hg
theorem DR.ele (hf : Vr f) (hg : Vr g) : Dq E true fun γ => leR R (f γ) (g γ) := (Dq.eq hf hg).or (D.elt hf hg)
theorem DR.eBt (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Bt (f γ) (g γ) := Dq.a2 D.Bt hf hg
theorem DR.eBl (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Bl (f γ) (g γ) := Dq.a2 D.Bl hf hg
theorem DR.edg (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.dg (f γ) (g γ) := Dq.a2 D.dg hf hg
theorem DR.eCm (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Cm (f γ) (g γ) := Dq.a2 D.Cm hf hg
theorem DR.ear (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.ar (f γ) (g γ) := Dq.a2 D.ar hf hg
theorem DR.eSc (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Sc (f γ) (g γ) := Dq.a2 D.Sc hf hg
theorem DR.est (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.st (f γ) (g γ) := Dq.a2 D.st hf hg
theorem DR.eLE (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.LE (f γ) (g γ) := Dq.a2 D.LE hf hg
theorem DR.eix (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.ix (f γ) (g γ) := Dq.a2 D.ix hf hg
theorem DR.eHs (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Hs (f γ) (g γ) := Dq.a2 D.Hs hf hg
theorem DR.eKy (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Ky (f γ) (g γ) := Dq.a2 D.Ky hf hg
theorem DR.eCf (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Cf (f γ) (g γ) := Dq.a2 D.Cf hf hg
theorem DR.eLw (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Lw (f γ) (g γ) := Dq.a2 D.Lw hf hg
theorem DR.ell (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.ll (f γ) (g γ) := Dq.a2 D.ll hf hg
theorem DR.eTp (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Tp (f γ) (g γ) := Dq.a2 D.Tp hf hg
theorem DR.eCr (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Cr (f γ) (g γ) (l γ) := Dq.a3 D.Cr hf hg hl
theorem DR.eK (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.K (f γ) (g γ) := Dq.a3 D.Cr hf hf hg
theorem DR.eSn (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Sn (f γ) (g γ) (l γ) := Dq.a3 D.Sn hf hg hl
theorem DR.eSb (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Sb (f γ) (g γ) (l γ) := Dq.a3 D.Sb hf hg hl
theorem DR.eUp (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Up (f γ) (g γ) (l γ) := Dq.a3 D.Up hf hg hl
end
theorem DR.dCg {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Cg E R (f γ) (g γ) := by
  refine Dq.a2 (R := Cg E R) ?_ hf hg; unfold Cg; dx [d_pr, D.elt]
theorem DR.dWr {Γ : Type} [Ctx M Γ] {f g l : Γ → M} (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => Wr E R (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Wr E R) ?_ hf hg hl; unfold Wr; dx [D.dCg, d_pr]
/-! `U` is given with a parameter `x`: `U x d`. -/
section
variable {U : M → M → Prop} (hU : Dq E true fun q : (Unit × M) × M => U q.1.2 q.2)
  {Γ : Type} [Ctx M Γ] {x f g l k : Γ → M}
include hU
theorem DR.dKS (hx : Vr x) (hf : Vr f) : Dq E true fun γ => KS E T R (U (x γ)) (f γ) := by
  have h : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => U (f γ) (g γ) := fun hf hg => Dq.a2 hU hf hg
  refine Dq.a2 (R := fun x t => KS E T R (U x) t) ?_ hx hf; unfold KS; dx [D.eK, h]
theorem DR.dGg (hx : Vr x) (hf : Vr f) : Dq E true fun γ => Gg E T R (U (x γ)) (f γ) := by
  have h : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => U (f γ) (g γ) := fun hf hg => Dq.a2 hU hf hg
  have h1 : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => KS E T R (U (f γ)) (g γ) := fun hf hg => D.dKS hU hf hg
  refine Dq.a2 (R := fun x t => Gg E T R (U x) t) ?_ hx hf; unfold Gg; dx [D.eBt, h, h1]
theorem DR.dCc (hx : Vr x) (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Cc E T R (U (x γ)) (f γ) (g γ) := by
  have h : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => U (f γ) (g γ) := fun hf hg => Dq.a2 hU hf hg
  refine Dq.a3 (R := fun x t y => Cc E T R (U x) t y) ?_ hx hf hg; unfold Cc; dx [D.eHs, D.eCr, h]
theorem DR.dIsA {σ : Γ → ((((Unit × M) × M) × M) × M) × M} (hσ : ROCF.Sb M σ) :
    Dq E true fun γ => IsA E T R (U (σ γ).1.1.1.1.2) (σ γ).1.1.1.2 (σ γ).1.1.2 (σ γ).1.2 (σ γ).2 := by
  have h1 : ∀ {Γ : Type} [Ctx M Γ] {f g l : Γ → M}, Vr f → Vr g → Vr l → Dq E true fun γ => Cc E T R (U (f γ)) (g γ) (l γ) := fun hf hg hl => D.dCc hU hf hg hl
  refine Dq.sb (Δ := ((((Unit × M) × M) × M) × M) × M) (R := fun q => IsA E T R (U q.1.1.1.1.2) q.1.1.1.2 q.1.1.2 q.1.2 q.2) ?_ hσ
  unfold IsA; dx [D.elt, h1, D.dWr]
theorem DR.dDat (hx : Vr x) (hf : Vr f) : Dq E true fun γ => Dat E T R (U (x γ)) (f γ) := by
  refine Dq.a2 (R := fun x a => Dat E T R (U x) a) ?_ hx hf; unfold Dat
  refine Dq.ball (by vr) ?_
  refine Dq.bex (by vr) ?_
  refine Dq.bex (by vr) ?_
  exact D.dIsA hU (σ := fun q : ((((Unit × M) × M) × M) × M) × M => (((((() , q.1.1.1.1.2), q.1.1.1.2), q.1.1.2), q.1.2), q.2))
    (((((ROCF.Sb.u.p (by vr)).p (by vr)).p (by vr)).p (by vr)).p (by vr))
theorem DR.dVdA (hx : Vr x) (hf : Vr f) (hg : Vr g) : Dq E true fun γ => VdA E T R (U (x γ)) (f γ) (g γ) := by
  refine Dq.a3 (R := fun x a t => VdA E T R (U x) a t) ?_ hx hf hg; unfold VdA
  refine Dq.or (D.eNx (by vr)) ?_
  refine Dq.bex (by vr) ?_
  refine Dq.and (D.est (by vr) (by vr)) ?_
  refine Dq.bex (by vr) ?_
  refine Dq.bex (by vr) ?_
  refine Dq.and ?_ (Dq.mem (by vr) (by vr))
  exact D.dIsA hU (σ := fun q : (((((Unit × M) × M) × M) × M) × M) × M => (((((() , q.1.1.1.1.1.2), q.1.1.1.1.2), q.1.1.1.2), q.1.2), q.2))
    (((((ROCF.Sb.u.p (by vr)).p (by vr)).p (by vr)).p (by vr)).p (by vr))
end
theorem DR.dDs {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Ds E T R (f γ) (g γ) := by
  have hU : Dq E true fun q : (Unit × M) × M => E q.2 q.1.2 := by dx []
  have h1 : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => Gg E T R (fun x => E x (f γ)) (g γ) := fun hf hg => D.dGg (U := fun x d => E d x) hU hf hg
  have h2 : ∀ {Γ : Type} [Ctx M Γ] {f g l : Γ → M}, Vr f → Vr g → Vr l → Dq E true fun γ => VdA E T R (fun x => E x (f γ)) (g γ) (l γ) := fun hf hg hl => D.dVdA (U := fun x d => E d x) hU hf hg hl
  have h3 : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => Dat E T R (fun x => E x (f γ)) (g γ) := fun hf hg => D.dDat (U := fun x d => E d x) hU hf hg
  refine Dq.a2 (R := Ds E T R) ?_ hf hg; unfold Ds; dx [D.eV, D.dWr, h1, h2, h3, D.elt]
end
end ROCF.Ln
