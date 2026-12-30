import ReflectionOCF.LowerBound.WellOrdering.Facts

/-!
# The facts inside models

`Fl T R L n`: the facts `Fc` in a form where every quantifier is bounded by a relation. `Fl.im`: preserved by injections. `un_fl`: one first-order statement.
`least_F`: if relations given by formulas satisfy the facts in a version `a` of `V_ω` inside a model of `KP + Π_{L+2}`-reflection, then every nonempty set
of terms of level `n` has a least element.
-/
namespace ROCF.Ln
open Lb (im1 im2 im3 I1 I2 I3 I2l I2r In Un un_lst)
set_option linter.unusedVariables false

structure Fl {M : Type} (T : M → Prop) (R : Rl M) (L n : ℕ) : Prop where
  ltT : ∀ x y, R.lt x y → T x ∧ T y
  tr : ∀ x y, R.lt x y → ∀ z, R.lt y z → R.lt x z
  irr : ∀ x y, R.lt x y → ¬ x = y
  tot : ∀ x, T x → ∀ y, T y → R.lt x y ∨ x = y ∨ R.lt y x
  VT : ∀ x, R.V x → T x
  KV : ∀ t d, R.K t d → R.V t ∧ R.V d ∧ R.lt d t ∧ R.Sm d t
  crM : ∀ θ c d0, R.Cr θ c d0 → ∃ m, R.Cr θ c m ∧ ∀ d, R.Cr θ c d → leR R d m
  Bt1 : ∀ t s, R.Bt t s → R.V t ∧ R.V s ∧ R.lt s t
  BtT : ∀ t s, R.Bt t s → ∀ u, R.V u → R.lt s u → leR R u t → R.Bt u s
  climb : ∀ t, R.V t → ∀ η, R.V η → R.lt t η → R.Bl t η ∨ ∃ τ, leR R t τ ∧ R.Bt η τ ∧ ∀ d, R.K τ d → R.K t d
  crV : ∀ θ c d, R.Cr θ c d → R.V d ∧ R.lt d θ ∧ T c
  cr9 : ∀ η t e, R.Cr η t e → R.V t → leR R η t → ∃ d, R.K t d ∧ ((d = e ∧ R.lt e η) ∨ (leR R η d ∧ R.Cr η d e))
  dgE : ∀ γ, R.V γ → ∃ ζ, T ζ ∧ R.dg γ ζ
  dg1 : ∀ γ ζ, R.dg γ ζ → ∀ ζ', R.dg γ ζ' → ζ = ζ'
  dgB : ∀ γ ζ, R.dg γ ζ → T ζ ∧ R.Bd n ζ ∧ ∀ c, R.Cm ζ c → R.ar γ c
  CmV : ∀ x d, R.Cm x d → T x ∧ R.V d
  CmS : ∀ d, R.V d → ∀ c, R.Cm d c → c = d
  Cmax : ∀ x d0, R.Cm x d0 → ∃ m, R.Cm x m ∧ ∀ d, R.Cm x d → leR R d m
  CmLe : ∀ y d, R.Cm y d → ∀ x, leR R y x → R.lt x R.kk → ∃ m, R.Cm x m ∧ leR R d m
  Vk : ∀ x, R.V x → R.lt x R.kk
  arV : ∀ v c, R.ar v c → R.V v ∧ R.V c ∧ R.Sm c v
  Kar : ∀ v d, R.K v d → ∃ c, R.ar v c ∧ (c = d ∨ (leR R v c ∧ R.Cr v c d))
  stE : ∀ v, R.V v → R.Nx v ∨ ∃ a, R.st v a
  stB : ∀ v a, R.st v a → R.V v ∧ T a ∧ R.Bd n a ∧ ∀ c, R.Cm a c → R.ar v c
  st1 : ∀ v a, R.st v a → ∀ a', R.st v a' → a = a'
  NxV : ∀ v, R.Nx v → R.V v
  stN : ∀ v a, R.st v a → ¬ R.Nx v
  NxK : ∀ v c, R.ar v c → R.Nx v → R.K v c
  NxB : ∀ v s, R.Bt v s → R.Nx v → ∃ δ, R.K v δ ∧ leR R s δ
  tri : ∀ v s, R.Bt v s → ∀ a, R.st v a → ∀ b, R.st s b → R.lt b a ∨ (b = a ∧ ∃ ξ ν, R.dg s ξ ∧ R.dg v ν ∧ R.lt ξ ν) ∨ ∃ δ, R.K v δ ∧ leR R s δ
  sc1 : ∀ s c, R.ar s c → R.K s c ∨ R.Sc s c
  sc2 : ∀ s c, R.Sc s c → ∀ c', R.ar c c' → R.K s c' ∨ R.Sc s c'
  sc3 : ∀ s c, R.Sc s c → R.V c ∧ ∀ b e, R.st s b → R.st c e → R.lt e b
  scN : ∀ s c, R.Sc s c → ¬ R.Nx s
  z0T : T R.z0
  z0l : ∀ x y, R.lt x y → ¬ y = R.z0
  SnT : ∀ y e z, R.Sn y e z → T y ∧ T e ∧ T z ∧ R.lt y z ∧ R.Sm y z ∧ ∀ d, R.Cm y d ∨ R.Cm e d → R.Cm z d
  dec : ∀ x, T x → ¬ x = R.z0 → ∃ y e, R.Sn y e x
  mid : ∀ y e z, R.Sn y e z → ∀ x, R.lt y x → R.lt x z → ∃ x' e', R.Sn x' e' x ∧ R.lt e' e ∧ leR R y x'
  LEs : ∀ y e' x, R.Sn y e' x → ∀ e, R.LE x e → leR R e' e ∧ R.LE y e
  lead : ∀ x, T x → ¬ x = R.z0 → ∃ e, T e ∧ R.LE x e ∧ leR R e x ∧ (∀ d, R.Cm e d → R.Cm x d) ∧ (R.V e ∧ R.Cm x e ∨ e = R.kk ∨ R.Sm e x)
  Bd0 : ∀ x, R.Bd 0 x → leR R x R.kk
  BdS : ∀ k ∈ List.range n, ∀ x, R.Bd (k + 1) x → x = R.z0 ∨ ∃ e, T e ∧ R.LE x e ∧ R.Bd k e ∧ ∀ d, R.Cm e d → R.Cm x d
  BdD : ∀ k ∈ List.range (n + 1), ∀ x, R.Bd k x → ∀ y, R.lt y x → R.Bd k y
  sbV : ∀ θ c d, R.Sb θ c d → R.V d ∧ leR R θ d ∧ T c
  sbA : ∀ θ c d, R.Sb θ c d → ∀ e, R.ar d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)
  sbC : ∀ θ, R.V θ → ∀ c d, R.Cm c d → (R.lt d θ → R.Cr θ c d) ∧ (leR R θ d → R.Sb θ c d)
  sbK : ∀ θ c d, R.Sb θ c d → ∀ e, R.K d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)
  sbI : ∀ θ c d, R.Sb θ c d → ∀ π, R.ix d π → R.V π → R.Sb θ c π
  sbH : ∀ θ c d, R.Sb θ c d → ∀ e, R.st d e → R.Hs θ c → R.lt e c
  sbR : ∀ θ, R.V θ → ∀ δ, R.V δ → ∀ c, T c → (∀ d, R.Sb θ c d → leR R δ d) → (∀ e, R.Cr θ c e → R.lt e δ) → (∀ e, R.Cr δ c e → R.Cr θ c e) ∧ (R.Hs θ c → R.Hs δ c)
  hsT : ∀ θ c, R.Hs θ c → T c
  ixV : ∀ t π, R.ix t π → R.V t ∧ R.lt t π ∧ (∃ a, R.st t a) ∧ (π = R.kk ∨ R.V π ∧ R.Sm π t)
  ixS : ∀ d δ, R.ix d δ → ∀ e, R.st d e → ∀ a, R.st δ a → R.lt a e
  ixB : ∀ t, R.V t → ∀ s, R.V s → R.lt s t → R.Bt t s ∨ ∃ π, R.ix s π ∧ leR R π t
  BlI : ∀ t η, R.Bl t η → R.V t ∧ R.V η ∧ R.lt t η ∧ ∃ π, R.ix t π ∧ (π = η ∨ R.Bl π η)
  BlC : ∀ γ π, R.ix γ π → R.V π → ∀ δ, (δ = γ ∨ R.Bl δ γ) → R.Bl δ π
  top : ∀ δ, R.V δ → ∃ τ, (δ = τ ∨ R.Bl δ τ) ∧ (R.Nx τ ∨ R.ix τ R.kk)
  coA : ∀ δ a, R.st δ a → R.Hs δ a ∧ ∀ e, R.Cr δ a e → R.K δ e
  coS : ∀ γ b, R.st γ b → ∀ δ a, R.st δ a → (δ = γ ∨ R.Bl δ γ) → leR R b a ∧ R.Hs δ b ∧ ∀ e, R.Cr δ b e → R.K δ e
  coC : ∀ γ ν, R.dg γ ν → ∀ c, R.Cf ν c → ∀ δ, (δ = γ ∨ R.Bl δ γ) → R.Hs δ c ∧ ∀ e, R.Cr δ c e → R.K δ e
  kyT : ∀ ν k, R.Ky ν k → T ν ∧ T k
  lwT : ∀ ν k, R.Lw ν k → T ν ∧ T k
  cfT : ∀ ν c, R.Cf ν c → T c
  upT : ∀ m c k, R.Up m c k → T k ∧ T c
  tpT : ∀ c k, R.Tp c k → T k ∧ T c
  ru : ∀ γ π, R.ix γ π → R.V π → ∀ ν, R.dg γ ν → ∀ m, R.dg π m → ∀ a, R.st γ a → ∃ k, R.Ky m k ∧ R.Lw ν k ∧ ∀ i, R.Ky ν i → R.ll i k → R.Ky m i ∨ R.Up m a i
  ruK : ∀ γ π, R.ix γ π → π = R.kk → ∀ ν, R.dg γ ν → ∀ a, R.st γ a → ∀ i, R.Ky ν i → R.Tp a i
  ruN : ∀ τ m, R.dg τ m → R.Nx τ → ∀ k, R.Ky m k → ∀ ν, R.Lw ν k → ∀ i, ¬ R.Ky ν i
  up : ∀ m c k, R.Up m c k → ∀ ν, R.Lw ν k → (∃ k0, R.Ky m k0 ∧ R.Lw ν k0 ∧ ∀ i, R.ll i k0 → R.ll i k) ∨ ∃ k1, R.Ky m k1 ∧ R.Lw ν k1 ∧ ∀ i, R.Ky ν i → R.ll i k1 → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Up m c' i
  tp : ∀ c k, R.Tp c k → ∀ ν, R.Lw ν k → ∀ i, R.Ky ν i → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Tp c' i
  lv1 : ∀ i k, R.ll i k → ∃ j, j < L ∧ R.Lv j k
  lv2 : ∀ j ∈ List.range L, ∀ k, R.Lv j k → ∀ i, R.ll i k → ∃ j', j' < j ∧ R.Lv j' i
  lv3 : ∀ j ∈ List.range L, ∀ j' ∈ List.range L, ∀ k, R.Lv j k → R.Lv j' k → j = j'
  lvK : ∀ ν k, R.Ky ν k → ∃ j, j < L ∧ R.Lv j k
theorem fl_iff {M : Type} {T : M → Prop} {R : Rl M} {L n : ℕ} : Fl T R L n ↔
    (∀ x y, R.lt x y → T x ∧ T y) ∧
    (∀ x y, R.lt x y → ∀ z, R.lt y z → R.lt x z) ∧
    (∀ x y, R.lt x y → ¬ x = y) ∧
    (∀ x, T x → ∀ y, T y → R.lt x y ∨ x = y ∨ R.lt y x) ∧
    (∀ x, R.V x → T x) ∧
    (∀ t d, R.K t d → R.V t ∧ R.V d ∧ R.lt d t ∧ R.Sm d t) ∧
    (∀ θ c d0, R.Cr θ c d0 → ∃ m, R.Cr θ c m ∧ ∀ d, R.Cr θ c d → leR R d m) ∧
    (∀ t s, R.Bt t s → R.V t ∧ R.V s ∧ R.lt s t) ∧
    (∀ t s, R.Bt t s → ∀ u, R.V u → R.lt s u → leR R u t → R.Bt u s) ∧
    (∀ t, R.V t → ∀ η, R.V η → R.lt t η → R.Bl t η ∨ ∃ τ, leR R t τ ∧ R.Bt η τ ∧ ∀ d, R.K τ d → R.K t d) ∧
    (∀ θ c d, R.Cr θ c d → R.V d ∧ R.lt d θ ∧ T c) ∧
    (∀ η t e, R.Cr η t e → R.V t → leR R η t → ∃ d, R.K t d ∧ ((d = e ∧ R.lt e η) ∨ (leR R η d ∧ R.Cr η d e))) ∧
    (∀ γ, R.V γ → ∃ ζ, T ζ ∧ R.dg γ ζ) ∧
    (∀ γ ζ, R.dg γ ζ → ∀ ζ', R.dg γ ζ' → ζ = ζ') ∧
    (∀ γ ζ, R.dg γ ζ → T ζ ∧ R.Bd n ζ ∧ ∀ c, R.Cm ζ c → R.ar γ c) ∧
    (∀ x d, R.Cm x d → T x ∧ R.V d) ∧
    (∀ d, R.V d → ∀ c, R.Cm d c → c = d) ∧
    (∀ x d0, R.Cm x d0 → ∃ m, R.Cm x m ∧ ∀ d, R.Cm x d → leR R d m) ∧
    (∀ y d, R.Cm y d → ∀ x, leR R y x → R.lt x R.kk → ∃ m, R.Cm x m ∧ leR R d m) ∧
    (∀ x, R.V x → R.lt x R.kk) ∧
    (∀ v c, R.ar v c → R.V v ∧ R.V c ∧ R.Sm c v) ∧
    (∀ v d, R.K v d → ∃ c, R.ar v c ∧ (c = d ∨ (leR R v c ∧ R.Cr v c d))) ∧
    (∀ v, R.V v → R.Nx v ∨ ∃ a, R.st v a) ∧
    (∀ v a, R.st v a → R.V v ∧ T a ∧ R.Bd n a ∧ ∀ c, R.Cm a c → R.ar v c) ∧
    (∀ v a, R.st v a → ∀ a', R.st v a' → a = a') ∧
    (∀ v, R.Nx v → R.V v) ∧
    (∀ v a, R.st v a → ¬ R.Nx v) ∧
    (∀ v c, R.ar v c → R.Nx v → R.K v c) ∧
    (∀ v s, R.Bt v s → R.Nx v → ∃ δ, R.K v δ ∧ leR R s δ) ∧
    (∀ v s, R.Bt v s → ∀ a, R.st v a → ∀ b, R.st s b → R.lt b a ∨ (b = a ∧ ∃ ξ ν, R.dg s ξ ∧ R.dg v ν ∧ R.lt ξ ν) ∨ ∃ δ, R.K v δ ∧ leR R s δ) ∧
    (∀ s c, R.ar s c → R.K s c ∨ R.Sc s c) ∧
    (∀ s c, R.Sc s c → ∀ c', R.ar c c' → R.K s c' ∨ R.Sc s c') ∧
    (∀ s c, R.Sc s c → R.V c ∧ ∀ b e, R.st s b → R.st c e → R.lt e b) ∧
    (∀ s c, R.Sc s c → ¬ R.Nx s) ∧
    (T R.z0) ∧
    (∀ x y, R.lt x y → ¬ y = R.z0) ∧
    (∀ y e z, R.Sn y e z → T y ∧ T e ∧ T z ∧ R.lt y z ∧ R.Sm y z ∧ ∀ d, R.Cm y d ∨ R.Cm e d → R.Cm z d) ∧
    (∀ x, T x → ¬ x = R.z0 → ∃ y e, R.Sn y e x) ∧
    (∀ y e z, R.Sn y e z → ∀ x, R.lt y x → R.lt x z → ∃ x' e', R.Sn x' e' x ∧ R.lt e' e ∧ leR R y x') ∧
    (∀ y e' x, R.Sn y e' x → ∀ e, R.LE x e → leR R e' e ∧ R.LE y e) ∧
    (∀ x, T x → ¬ x = R.z0 → ∃ e, T e ∧ R.LE x e ∧ leR R e x ∧ (∀ d, R.Cm e d → R.Cm x d) ∧ (R.V e ∧ R.Cm x e ∨ e = R.kk ∨ R.Sm e x)) ∧
    (∀ x, R.Bd 0 x → leR R x R.kk) ∧
    (∀ k ∈ List.range n, ∀ x, R.Bd (k + 1) x → x = R.z0 ∨ ∃ e, T e ∧ R.LE x e ∧ R.Bd k e ∧ ∀ d, R.Cm e d → R.Cm x d) ∧
    (∀ k ∈ List.range (n + 1), ∀ x, R.Bd k x → ∀ y, R.lt y x → R.Bd k y) ∧
    (∀ θ c d, R.Sb θ c d → R.V d ∧ leR R θ d ∧ T c) ∧
    (∀ θ c d, R.Sb θ c d → ∀ e, R.ar d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)) ∧
    (∀ θ, R.V θ → ∀ c d, R.Cm c d → (R.lt d θ → R.Cr θ c d) ∧ (leR R θ d → R.Sb θ c d)) ∧
    (∀ θ c d, R.Sb θ c d → ∀ e, R.K d e → (R.lt e θ → R.Cr θ c e) ∧ (leR R θ e → R.Sb θ c e)) ∧
    (∀ θ c d, R.Sb θ c d → ∀ π, R.ix d π → R.V π → R.Sb θ c π) ∧
    (∀ θ c d, R.Sb θ c d → ∀ e, R.st d e → R.Hs θ c → R.lt e c) ∧
    (∀ θ, R.V θ → ∀ δ, R.V δ → ∀ c, T c → (∀ d, R.Sb θ c d → leR R δ d) → (∀ e, R.Cr θ c e → R.lt e δ) → (∀ e, R.Cr δ c e → R.Cr θ c e) ∧ (R.Hs θ c → R.Hs δ c)) ∧
    (∀ θ c, R.Hs θ c → T c) ∧
    (∀ t π, R.ix t π → R.V t ∧ R.lt t π ∧ (∃ a, R.st t a) ∧ (π = R.kk ∨ R.V π ∧ R.Sm π t)) ∧
    (∀ d δ, R.ix d δ → ∀ e, R.st d e → ∀ a, R.st δ a → R.lt a e) ∧
    (∀ t, R.V t → ∀ s, R.V s → R.lt s t → R.Bt t s ∨ ∃ π, R.ix s π ∧ leR R π t) ∧
    (∀ t η, R.Bl t η → R.V t ∧ R.V η ∧ R.lt t η ∧ ∃ π, R.ix t π ∧ (π = η ∨ R.Bl π η)) ∧
    (∀ γ π, R.ix γ π → R.V π → ∀ δ, (δ = γ ∨ R.Bl δ γ) → R.Bl δ π) ∧
    (∀ δ, R.V δ → ∃ τ, (δ = τ ∨ R.Bl δ τ) ∧ (R.Nx τ ∨ R.ix τ R.kk)) ∧
    (∀ δ a, R.st δ a → R.Hs δ a ∧ ∀ e, R.Cr δ a e → R.K δ e) ∧
    (∀ γ b, R.st γ b → ∀ δ a, R.st δ a → (δ = γ ∨ R.Bl δ γ) → leR R b a ∧ R.Hs δ b ∧ ∀ e, R.Cr δ b e → R.K δ e) ∧
    (∀ γ ν, R.dg γ ν → ∀ c, R.Cf ν c → ∀ δ, (δ = γ ∨ R.Bl δ γ) → R.Hs δ c ∧ ∀ e, R.Cr δ c e → R.K δ e) ∧
    (∀ ν k, R.Ky ν k → T ν ∧ T k) ∧
    (∀ ν k, R.Lw ν k → T ν ∧ T k) ∧
    (∀ ν c, R.Cf ν c → T c) ∧
    (∀ m c k, R.Up m c k → T k ∧ T c) ∧
    (∀ c k, R.Tp c k → T k ∧ T c) ∧
    (∀ γ π, R.ix γ π → R.V π → ∀ ν, R.dg γ ν → ∀ m, R.dg π m → ∀ a, R.st γ a → ∃ k, R.Ky m k ∧ R.Lw ν k ∧ ∀ i, R.Ky ν i → R.ll i k → R.Ky m i ∨ R.Up m a i) ∧
    (∀ γ π, R.ix γ π → π = R.kk → ∀ ν, R.dg γ ν → ∀ a, R.st γ a → ∀ i, R.Ky ν i → R.Tp a i) ∧
    (∀ τ m, R.dg τ m → R.Nx τ → ∀ k, R.Ky m k → ∀ ν, R.Lw ν k → ∀ i, ¬ R.Ky ν i) ∧
    (∀ m c k, R.Up m c k → ∀ ν, R.Lw ν k → (∃ k0, R.Ky m k0 ∧ R.Lw ν k0 ∧ ∀ i, R.ll i k0 → R.ll i k) ∨ ∃ k1, R.Ky m k1 ∧ R.Lw ν k1 ∧ ∀ i, R.Ky ν i → R.ll i k1 → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Up m c' i) ∧
    (∀ c k, R.Tp c k → ∀ ν, R.Lw ν k → ∀ i, R.Ky ν i → R.ll i k ∨ ∃ c', R.lt c' c ∧ R.Cf ν c' ∧ R.Tp c' i) ∧
    (∀ i k, R.ll i k → ∃ j, j < L ∧ R.Lv j k) ∧
    (∀ j ∈ List.range L, ∀ k, R.Lv j k → ∀ i, R.ll i k → ∃ j', j' < j ∧ R.Lv j' i) ∧
    (∀ j ∈ List.range L, ∀ j' ∈ List.range L, ∀ k, R.Lv j k → R.Lv j' k → j = j') ∧
    (∀ ν k, R.Ky ν k → ∃ j, j < L ∧ R.Lv j k) :=
  ⟨fun F => ⟨F.ltT, F.tr, F.irr, F.tot, F.VT, F.KV, F.crM, F.Bt1, F.BtT, F.climb, F.crV, F.cr9, F.dgE, F.dg1, F.dgB, F.CmV, F.CmS, F.Cmax, F.CmLe, F.Vk, F.arV, F.Kar, F.stE, F.stB, F.st1, F.NxV, F.stN, F.NxK, F.NxB, F.tri, F.sc1, F.sc2, F.sc3, F.scN, F.z0T, F.z0l, F.SnT, F.dec, F.mid, F.LEs, F.lead, F.Bd0, F.BdS, F.BdD, F.sbV, F.sbA, F.sbC, F.sbK, F.sbI, F.sbH, F.sbR, F.hsT, F.ixV, F.ixS, F.ixB, F.BlI, F.BlC, F.top, F.coA, F.coS, F.coC, F.kyT, F.lwT, F.cfT, F.upT, F.tpT, F.ru, F.ruK, F.ruN, F.up, F.tp, F.lv1, F.lv2, F.lv3, F.lvK⟩,
    fun ⟨h_ltT, h_tr, h_irr, h_tot, h_VT, h_KV, h_crM, h_Bt1, h_BtT, h_climb, h_crV, h_cr9, h_dgE, h_dg1, h_dgB, h_CmV, h_CmS, h_Cmax, h_CmLe, h_Vk, h_arV, h_Kar, h_stE, h_stB, h_st1, h_NxV, h_stN, h_NxK, h_NxB, h_tri, h_sc1, h_sc2, h_sc3, h_scN, h_z0T, h_z0l, h_SnT, h_dec, h_mid, h_LEs, h_lead, h_Bd0, h_BdS, h_BdD, h_sbV, h_sbA, h_sbC, h_sbK, h_sbI, h_sbH, h_sbR, h_hsT, h_ixV, h_ixS, h_ixB, h_BlI, h_BlC, h_top, h_coA, h_coS, h_coC, h_kyT, h_lwT, h_cfT, h_upT, h_tpT, h_ru, h_ruK, h_ruN, h_up, h_tp, h_lv1, h_lv2, h_lv3, h_lvK⟩ => ⟨h_ltT, h_tr, h_irr, h_tot, h_VT, h_KV, h_crM, h_Bt1, h_BtT, h_climb, h_crV, h_cr9, h_dgE, h_dg1, h_dgB, h_CmV, h_CmS, h_Cmax, h_CmLe, h_Vk, h_arV, h_Kar, h_stE, h_stB, h_st1, h_NxV, h_stN, h_NxK, h_NxB, h_tri, h_sc1, h_sc2, h_sc3, h_scN, h_z0T, h_z0l, h_SnT, h_dec, h_mid, h_LEs, h_lead, h_Bd0, h_BdS, h_BdD, h_sbV, h_sbA, h_sbC, h_sbK, h_sbI, h_sbH, h_sbR, h_hsT, h_ixV, h_ixS, h_ixB, h_BlI, h_BlC, h_top, h_coA, h_coS, h_coC, h_kyT, h_lwT, h_cfT, h_upT, h_tpT, h_ru, h_ruK, h_ruN, h_up, h_tp, h_lv1, h_lv2, h_lv3, h_lvK⟩⟩

/-! ## Images -/
def imR {A B : Type} (i : A → B) (R : Rl A) : Rl B where
  V := im1 i R.V
  Nx := im1 i R.Nx
  lt := im2 i R.lt
  Bt := im2 i R.Bt
  Bl := im2 i R.Bl
  dg := im2 i R.dg
  Cm := im2 i R.Cm
  ar := im2 i R.ar
  Sc := im2 i R.Sc
  st := im2 i R.st
  LE := im2 i R.LE
  Sm := im2 i R.Sm
  ix := im2 i R.ix
  Hs := im2 i R.Hs
  Ky := im2 i R.Ky
  Cf := im2 i R.Cf
  Lw := im2 i R.Lw
  ll := im2 i R.ll
  Tp := im2 i R.Tp
  Cr := im3 i R.Cr
  Sn := im3 i R.Sn
  Sb := im3 i R.Sb
  Up := im3 i R.Up
  Bd := fun k => im1 i (R.Bd k)
  Lv := fun k => im1 i (R.Lv k)
  kk := i R.kk
  z0 := i R.z0
section
variable {A B : Type} {i : A → B} (hi : Function.Injective i) {R : Rl A} {T : A → Prop}
theorem im1_def {R : Rl A} : (imR i R).V = im1 i R.V := rfl
section
variable {P Q : A → Prop} {P2 Q2 : A → A → Prop} {P3 : A → A → A → Prop} {X : B → Prop} {X2 : B → B → Prop} {X3 : B → B → B → Prop} {a b c : A}
omit hi in
theorem A1 : (∀ x, im1 i P x → X x) ↔ ∀ a, P a → X (i a) := ⟨fun h a ha => h _ ⟨a, rfl, ha⟩, by rintro h _ ⟨a, rfl, ha⟩; exact h a ha⟩
omit hi in
theorem A2 : (∀ x y, im2 i P2 x y → X2 x y) ↔ ∀ a b, P2 a b → X2 (i a) (i b) := ⟨fun h a b ha => h _ _ ⟨a, b, rfl, rfl, ha⟩, by rintro h _ _ ⟨a, b, rfl, rfl, ha⟩; exact h a b ha⟩
omit hi in
theorem A3 : (∀ x y z, im3 i P3 x y z → X3 x y z) ↔ ∀ a b c, P3 a b c → X3 (i a) (i b) (i c) :=
  ⟨fun h a b c ha => h _ _ _ ⟨a, b, c, rfl, rfl, rfl, ha⟩, by rintro h _ _ _ ⟨a, b, c, rfl, rfl, rfl, ha⟩; exact h a b c ha⟩
include hi
theorem A2l : (∀ y, im2 i P2 (i a) y → X y) ↔ ∀ b, P2 a b → X (i b) :=
  ⟨fun h b hb => h _ ⟨a, b, rfl, rfl, hb⟩, fun h y hy => by obtain ⟨b, rfl, hb⟩ := I2l hi hy; exact h b hb⟩
theorem A2r : (∀ y, im2 i P2 y (i a) → X y) ↔ ∀ b, P2 b a → X (i b) :=
  ⟨fun h b hb => h _ ⟨b, a, rfl, rfl, hb⟩, fun h y hy => by obtain ⟨b, rfl, hb⟩ := I2r hi hy; exact h b hb⟩
theorem A2n : (∀ y, ¬ im2 i P2 (i a) y) ↔ ∀ b, ¬ P2 a b := A2l hi (X := fun _ => False)
theorem A3l : (∀ z, im3 i P3 (i a) (i b) z → X z) ↔ ∀ c, P3 a b c → X (i c) :=
  ⟨fun h c hc => h _ ⟨a, b, c, rfl, rfl, rfl, hc⟩, fun h z hz => by obtain ⟨a', b', c, h1, h2, rfl, hc⟩ := hz; rw [← hi h1, ← hi h2] at hc; exact h c hc⟩
theorem A22 : (∀ x y, im2 i P2 (i a) x → im2 i Q2 (i b) y → X2 x y) ↔ ∀ c d, P2 a c → Q2 b d → X2 (i c) (i d) :=
  ⟨fun h c d hc hd => h _ _ ⟨_, _, rfl, rfl, hc⟩ ⟨_, _, rfl, rfl, hd⟩, fun h x y hx hy => by obtain ⟨c, rfl, hc⟩ := I2l hi hx; obtain ⟨d, rfl, hd⟩ := I2l hi hy; exact h c d hc hd⟩
omit hi in
theorem X1 : (∃ x, im1 i P x ∧ X x) ↔ ∃ a, P a ∧ X (i a) := ⟨by rintro ⟨_, ⟨a, rfl, h⟩, h1⟩; exact ⟨a, h, h1⟩, by rintro ⟨a, h, h1⟩; exact ⟨_, ⟨a, rfl, h⟩, h1⟩⟩
theorem X2l : (∃ y, im2 i P2 (i a) y ∧ X y) ↔ ∃ b, P2 a b ∧ X (i b) :=
  ⟨by rintro ⟨_, h, h1⟩; obtain ⟨b, rfl, h2⟩ := I2l hi h; exact ⟨b, h2, h1⟩, by rintro ⟨b, h, h1⟩; exact ⟨_, ⟨a, b, rfl, rfl, h⟩, h1⟩⟩
theorem X2r : (∃ y, im2 i P2 y (i a) ∧ X y) ↔ ∃ b, P2 b a ∧ X (i b) :=
  ⟨by rintro ⟨_, h, h1⟩; obtain ⟨b, rfl, h2⟩ := I2r hi h; exact ⟨b, h2, h1⟩, by rintro ⟨b, h, h1⟩; exact ⟨_, ⟨b, a, rfl, rfl, h⟩, h1⟩⟩
theorem X2e : (∃ y, im2 i P2 (i a) y) ↔ ∃ b, P2 a b :=
  ⟨by rintro ⟨_, h⟩; obtain ⟨b, rfl, h2⟩ := I2l hi h; exact ⟨b, h2⟩, by rintro ⟨b, h⟩; exact ⟨_, a, b, rfl, rfl, h⟩⟩
theorem X22 : (∃ x y, im2 i P2 (i a) x ∧ im2 i Q2 (i b) y ∧ X2 x y) ↔ ∃ c d, P2 a c ∧ Q2 b d ∧ X2 (i c) (i d) :=
  ⟨by rintro ⟨_, _, h, h1, h2⟩; obtain ⟨c, rfl, h3⟩ := I2l hi h; obtain ⟨d, rfl, h4⟩ := I2l hi h1; exact ⟨c, d, h3, h4, h2⟩,
    by rintro ⟨c, d, h, h1, h2⟩; exact ⟨_, _, ⟨_, _, rfl, rfl, h⟩, ⟨_, _, rfl, rfl, h1⟩, h2⟩⟩
theorem X3l : (∃ z, im3 i P3 (i a) (i b) z ∧ X z) ↔ ∃ c, P3 a b c ∧ X (i c) :=
  ⟨by rintro ⟨_, ⟨a', b', c, h1, h2, rfl, hc⟩, h⟩; rw [← hi h1, ← hi h2] at hc; exact ⟨c, hc, h⟩, by rintro ⟨c, h, h1⟩; exact ⟨_, ⟨_, _, _, rfl, rfl, rfl, h⟩, h1⟩⟩
theorem X3r : (∃ x y, im3 i P3 x y (i c) ∧ X2 x y) ↔ ∃ a b, P3 a b c ∧ X2 (i a) (i b) :=
  ⟨by rintro ⟨_, _, ⟨a', b', c', rfl, rfl, h2, hc⟩, h⟩; rw [← hi h2] at hc; exact ⟨_, _, hc, h⟩, by rintro ⟨a, b, h, h1⟩; exact ⟨_, _, ⟨_, _, _, rfl, rfl, rfl, h⟩, h1⟩⟩
theorem X3e : (∃ x y, im3 i P3 x y (i c)) ↔ ∃ a b, P3 a b c :=
  ⟨by rintro ⟨_, _, ⟨a', b', c', rfl, rfl, h2, hc⟩⟩; rw [← hi h2] at hc; exact ⟨_, _, hc⟩, by rintro ⟨a, b, h⟩; exact ⟨_, _, ⟨_, _, _, rfl, rfl, rfl, h⟩⟩⟩
omit hi in
/-- `≤` on images. -/
theorem le_im : ∀ x y, leR (imR i R) x y ↔ x = y ∨ im2 i R.lt x y := fun x y => Iff.rfl
theorem K_im : Rl.K (imR i R) = im2 i (Rl.K R) := by
  funext t d; refine propext ⟨?_, ?_⟩
  · rintro ⟨a, b, c, rfl, h1, rfl, h⟩; obtain rfl := hi h1; exact ⟨a, c, rfl, rfl, h⟩
  · rintro ⟨a, c, rfl, rfl, h⟩; exact ⟨a, a, c, rfl, rfl, rfl, h⟩
end
include hi
set_option maxHeartbeats 4000000 in
theorem Fl.im {L n : ℕ} (F : Fl T R L n) : Fl (im1 i T) (imR i R) L n := by
  rw [fl_iff] at F ⊢
  simp only [K_im hi]
  simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, A22 hi, X1, X2l hi, X2r hi, X2e hi, X22 hi, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F ⊢
  exact F
end
end ROCF.Ln
