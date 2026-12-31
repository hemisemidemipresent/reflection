import ReflectionOCF.Single.Upper.Facts
import ReflectionOCF.LowerBound.WellOrdering.FactsInModels1

/-!
# The facts inside models

`Fl T R n`: the facts `Fc` in a form where every quantifier is bounded by a relation. `Fl.im`: preserved by injections. (This file is generated from a table of the facts.)
-/
namespace ROCF.Sw
open Lb (im1 im2 im3 I1 I2 I3 I2l I2r)
open Ln (A1 A2 A3 A2l A2r A2n A3l X1 X2l X2r X2e X22 X3l X3r X3e)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

structure Fl {M : Type} (T : M → Prop) (R : Rl M) (n : ℕ) : Prop where
  ltT : ∀ x y, R.lt x y → T x ∧ T y ∧ R.Ob x ∧ R.Ob y
  tr : ∀ x y, R.lt x y → ∀ z, R.lt y z → R.lt x z
  irr : ∀ x y, R.lt x y → ¬ x = y
  tot : ∀ x, R.Ob x → ∀ y, R.Ob y → R.lt x y ∨ x = y ∨ R.lt y x
  ObT : ∀ x, R.Ob x → T x
  VO : ∀ x, R.V x → R.Ob x
  z0T : R.Ob R.z0
  z0l : ∀ x y, R.lt x y → ¬ y = R.z0
  KV : ∀ t d, R.K t d → R.V t ∧ R.V d ∧ R.lt d t ∧ R.Sm d t
  crM : ∀ θ c d0, R.Cr θ c d0 → ∃ m, R.Cr θ c m ∧ ∀ d, R.Cr θ c d → leR R d m
  crV : ∀ θ c d, R.Cr θ c d → R.V d ∧ R.lt d θ
  Bt1 : ∀ t s, R.Bt t s → R.V t ∧ R.V s ∧ R.lt s t
  BtT : ∀ t s, R.Bt t s → ∀ u, R.V u → R.lt s u → leR R u t → R.Bt u s
  climb : ∀ t, R.V t → ∀ η, R.V η → R.lt t η → R.Bl t η ∨ (∃ δ, R.K η δ ∧ leR R t δ) ∨ ∃ τ, R.Bt η τ ∧ leR R t τ ∧ ∀ d, R.K τ d → R.K η d ∨ R.Ks t d
  ksI : ∀ t d, R.Ks t d → R.K t d ∨ ∃ e, R.K t e ∧ R.Ks e d
  tri : ∀ v s, R.Bt v s → ∀ a, R.st v a → ∀ b, R.st s b → R.lt b a ∨ (b = a ∧ ∃ ξ ν, R.dg s ξ ∧ R.dg v ν ∧ R.lt ξ ν) ∨ ∃ δ, R.K v δ ∧ leR R s δ
  stE : ∀ v, R.V v → ∃ a, R.st v a
  stB : ∀ v a, R.st v a → R.V v ∧ R.Tm a ∧ ∀ r, R.Rt a r → R.Sm r v
  st1 : ∀ v a, R.st v a → ∀ a', R.st v a' → a = a'
  coA : ∀ v a, R.st v a → R.Hs v a ∧ ∀ d, R.Cr v a d → R.K v d
  dgE : ∀ v, R.V v → ∃ α, R.dg v α
  dg1 : ∀ v α, R.dg v α → ∀ α', R.dg v α' → α = α'
  dgB : ∀ v α, R.dg v α → R.V v ∧ R.Ob α ∧ R.Bd n α
  coD : ∀ v α, R.dg v α → ∀ c, R.Co α c → ∀ a, R.st v a → leR R c a ∧ R.Hs v c ∧ ∀ d, R.Cr v c d → R.K v d
  dlE : ∀ v α, R.dg v α → ∃ ξ, R.dl v ξ ∧ R.lt ξ α ∧ ∀ c, R.Co ξ c → R.Co α c
  dl1 : ∀ v α, R.dl v α → ∀ α', R.dl v α' → α = α'
  BlI : ∀ s v, R.Bl s v → R.V s ∧ R.V v ∧ R.lt s v ∧ ∃ ξ' ξ, R.dl s ξ' ∧ R.dl v ξ ∧ R.lt ξ' ξ
  hsT : ∀ θ c, R.Hs θ c → R.Ob θ ∧ R.Tm c
  sbV : ∀ θ c d, R.Sb θ c d → R.V d
  sbK : ∀ θ c d, R.Sb θ c d → ∀ e, R.K d e → R.Cr θ c e ∨ R.Sb θ c e
  sbH : ∀ θ c d, R.Sb θ c d → ∀ e, R.st d e → R.Hs θ c → R.lt e c
  sbR : ∀ θ c d, R.Sb θ c d → ∀ e, R.st d e → ∀ r, R.Rt e r → R.Cr θ c r ∨ R.Sb θ c r
  rtN : ∀ θ c, R.Hs θ c → ∀ r, R.Rt c r → R.Cr θ c r ∨ R.Sb θ c r
  tmO : ∀ a, R.Tm a → R.Ob a
  tmV : ∀ a, R.V a → R.Tm a ∧ R.Rt a a
  tmD : ∀ c a, R.lt c a → R.Tm a → R.Tm c
  tmC : ∀ a, R.Tm a → a = R.z0 ∨ R.V a ∨ ∃ a', R.Tm a' ∧ R.Sm a' a ∧ R.lt a' a ∧ (∀ r, R.Rt a' r → R.Rt a r) ∧ ∀ c, R.lt c a → leR R c a'
  rtV : ∀ a r, R.Rt a r → R.V r
  coT : ∀ ξ c, R.Co ξ c → R.Ob ξ ∧ R.Tm c
  SnT : ∀ y e z, R.Sn y e z → R.Ob y ∧ R.Ob e ∧ R.Ob z ∧ R.lt y z ∧ R.Sm y z ∧ ∀ d, R.Co y d ∨ R.Co e d → R.Co z d
  dec : ∀ x, R.Ob x → ¬ x = R.z0 → ∃ y e, R.Sn y e x
  mid : ∀ y e z, R.Sn y e z → ∀ x, R.lt y x → R.lt x z → ∃ x' e', R.Sn x' e' x ∧ R.lt e' e ∧ leR R y x'
  moE : ∀ y e z, R.Sn y e z → ∃ a b, R.Mo a b e
  moT : ∀ a b e, R.Mo a b e → R.Ob a ∧ R.Co e b ∧ ∀ c, R.Co a c → R.Co e c
  moL : ∀ a b e, R.Mo a b e → ∀ a' b' e', R.Mo a' b' e' → R.lt e' e → R.lt a' a ∨ (a' = a ∧ R.lt b' b)
  Bd0 : ∀ x, R.Bd 0 x → x = R.z0
  BdM : ∀ k ∈ List.range n, ∀ y e z, R.Sn y e z → R.Bd (k + 1) z → ∀ a b e', R.Mo a b e' → e' = e → R.Bd k a
  BdD : ∀ k ∈ List.range (n + 1), ∀ x, R.Bd k x → ∀ y, R.lt y x → R.Bd k y
  BdU : ∀ k ∈ List.range n, ∀ x, R.Bd k x → R.Bd (k + 1) x
  lxE : ∀ ξ, R.Ob ξ → ∃ η, R.Lx ξ η
  lx1 : ∀ ξ η, R.Lx ξ η → ∀ η', R.Lx ξ η' → η = η'
  lxT : ∀ ξ η, R.Lx ξ η → R.Ob η ∧ (¬ ξ = R.z0 → R.Sm η ξ) ∧ ∀ c, R.Co η c → R.Co ξ c
  lxB : ∀ k ∈ List.range n, ∀ ξ η, R.Lx ξ η → R.Bd (k + 1) ξ → R.Bd k η
  dfi : ∀ ζ ξ, R.lt ζ ξ → (∀ c, R.Co ζ c → ∃ c', R.Co ξ c' ∧ leR R c c') ∨ (∃ η η', R.Lx ζ η ∧ R.Lx ξ η' ∧ R.lt η η') ∨ ∃ σ, R.lt ζ σ ∧ R.lt σ ξ ∧ ∀ c, R.Co σ c → (∃ c', R.Co ξ c' ∧ leR R c c') ∧ ∃ c', (c' = R.z0 ∨ R.Co ζ c') ∧ (∀ θ, R.Hs θ c' → R.Hs θ c) ∧ ∀ θ c'' d, R.Cr θ c'' d → c'' = c → R.Cr θ c' d
  hsZ : ∃ θ, R.Hs θ R.z0
  crZ : ∀ θ c d, R.Cr θ c d → ¬ c = R.z0
  idT : ∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → T k ∧ R.Ob ξ ∧ R.Tm b ∧ R.Bd (n + 1 - j) ξ ∧ R.Lv j k
  idI : ∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ k' ξ' b', R.Id j k' ξ' b' → k' = k → ξ = ξ' ∧ b = b'
  idU : ∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ k' ξ' b', R.Id j k' ξ' b' → ξ' = ξ → b' = b → k = k'
  idE : ∀ j ∈ List.range (n + 1), ∀ ξ, R.Ob ξ → ∀ b, R.Tm b → R.Bd (n + 1 - j) ξ → ∃ k ξ' b', R.Id j k ξ' b' ∧ ξ' = ξ ∧ b' = b
  llL : ∀ j ∈ List.range (n + 1), ∀ j' ∈ List.range (n + 1), ∀ i, R.Lv j i → ∀ k, R.Lv j' k → (R.ll i k ↔ j < j')
  lv1 : ∀ i k, R.ll i k → ∃ j, j < n + 1 ∧ R.Lv j k
  lv2 : ∀ j ∈ List.range (n + 1), ∀ k, R.Lv j k → ∀ i, R.ll i k → ∃ j', j' < j ∧ R.Lv j' i
  lv3 : ∀ j ∈ List.range (n + 1), ∀ j' ∈ List.range (n + 1), ∀ k, R.Lv j k → R.Lv j' k → j = j'
  lvK : ∀ ν k, R.Ky ν k → ∃ j, j < n + 1 ∧ R.Lv j k
  kyT : ∀ ν k, R.Ky ν k → T k
  cfT : ∀ ν c, R.Cf ν c → T c
  k0 : ∀ ν i, R.Ky ν i → ¬ ν = R.z0
  c0 : ∀ ν c, R.Cf ν c → ¬ ν = R.z0
  ciE : ∀ j ∈ List.range (n + 1), ∀ i ζ b, R.Ci j i ζ b → ¬ ζ = R.z0 ∧ (R.Id j i ζ b ∨ (j < n ∧ ∃ η, R.Lx ζ η ∧ R.Ci (j + 1) i η b))
  ciI : ∀ j ∈ List.range (n + 1), ∀ i ζ b, R.Id j i ζ b → ¬ ζ = R.z0 → R.Ci j i ζ b
  ciS : ∀ j ∈ List.range n, ∀ ζ η, R.Lx ζ η → ¬ ζ = R.z0 → ∀ i ζ' b, R.Ci (j + 1) i ζ' b → ζ' = η → R.Ci j i ζ b
  ciT : ∀ j ∈ List.range (n + 1), ∀ i ζ b, R.Ci j i ζ b → ∃ j', j' < n + 1 ∧ j ≤ j' ∧ ∃ i' ξ' b', R.Id j' i' ξ' b' ∧ i' = i ∧ b' = b ∧ leR R ξ' ζ ∧ ∀ c, R.Co ξ' c → R.Co ζ c
  lwD : ∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ ν, R.Lw ν k → ∃ ζ, R.Tg ν ζ ∧ R.lt ζ ξ ∧ (∀ c, R.Co ζ c → leR R c b ∧ R.Cf ν c) ∧ ∀ i, R.Ky ν i → R.ll i k ∨ R.Ci j i ζ b
  tg1 : ∀ ν ζ, R.Tg ν ζ → ∀ ζ', R.Tg ν ζ' → ζ = ζ'
  lwM : ∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ ν, R.Lw ν k → ∀ k' ξ' b', R.Id j k' ξ' b' → b' = b → ∀ ζ, R.Tg ν ζ → R.lt ζ ξ' → R.Lw ν k'
  rq : ∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ ζ, R.lt ζ ξ → (∀ c, R.Co ζ c → leR R c b) → ∀ ν, T ν → ∀ c0, R.Ob c0 → ∃ ν', T ν' ∧ R.Lw ν' k ∧ (∀ i, R.Ky ν' i → R.Ci j i ζ b ∨ (R.Ky ν i ∧ R.ll i k)) ∧ (∀ i ζ' b', R.Ci j i ζ' b' → ζ' = ζ → b' = b → R.Ky ν' i) ∧ (∀ i, R.Ky ν i → R.ll i k → R.Ky ν' i) ∧ (∀ c, R.Cf ν' c → R.Cf ν c ∨ R.Co ζ c ∨ c = c0) ∧ (∀ c, R.Cf ν c → R.Cf ν' c) ∧ (∀ c, R.Co ζ c → R.Cf ν' c) ∧ R.Cf ν' c0
theorem fl_iff {M : Type} {T : M → Prop} {R : Rl M} {n : ℕ} : Fl T R n ↔
    (∀ x y, R.lt x y → T x ∧ T y ∧ R.Ob x ∧ R.Ob y) ∧
    (∀ x y, R.lt x y → ∀ z, R.lt y z → R.lt x z) ∧
    (∀ x y, R.lt x y → ¬ x = y) ∧
    (∀ x, R.Ob x → ∀ y, R.Ob y → R.lt x y ∨ x = y ∨ R.lt y x) ∧
    (∀ x, R.Ob x → T x) ∧
    (∀ x, R.V x → R.Ob x) ∧
    (R.Ob R.z0) ∧
    (∀ x y, R.lt x y → ¬ y = R.z0) ∧
    (∀ t d, R.K t d → R.V t ∧ R.V d ∧ R.lt d t ∧ R.Sm d t) ∧
    (∀ θ c d0, R.Cr θ c d0 → ∃ m, R.Cr θ c m ∧ ∀ d, R.Cr θ c d → leR R d m) ∧
    (∀ θ c d, R.Cr θ c d → R.V d ∧ R.lt d θ) ∧
    (∀ t s, R.Bt t s → R.V t ∧ R.V s ∧ R.lt s t) ∧
    (∀ t s, R.Bt t s → ∀ u, R.V u → R.lt s u → leR R u t → R.Bt u s) ∧
    (∀ t, R.V t → ∀ η, R.V η → R.lt t η → R.Bl t η ∨ (∃ δ, R.K η δ ∧ leR R t δ) ∨ ∃ τ, R.Bt η τ ∧ leR R t τ ∧ ∀ d, R.K τ d → R.K η d ∨ R.Ks t d) ∧
    (∀ t d, R.Ks t d → R.K t d ∨ ∃ e, R.K t e ∧ R.Ks e d) ∧
    (∀ v s, R.Bt v s → ∀ a, R.st v a → ∀ b, R.st s b → R.lt b a ∨ (b = a ∧ ∃ ξ ν, R.dg s ξ ∧ R.dg v ν ∧ R.lt ξ ν) ∨ ∃ δ, R.K v δ ∧ leR R s δ) ∧
    (∀ v, R.V v → ∃ a, R.st v a) ∧
    (∀ v a, R.st v a → R.V v ∧ R.Tm a ∧ ∀ r, R.Rt a r → R.Sm r v) ∧
    (∀ v a, R.st v a → ∀ a', R.st v a' → a = a') ∧
    (∀ v a, R.st v a → R.Hs v a ∧ ∀ d, R.Cr v a d → R.K v d) ∧
    (∀ v, R.V v → ∃ α, R.dg v α) ∧
    (∀ v α, R.dg v α → ∀ α', R.dg v α' → α = α') ∧
    (∀ v α, R.dg v α → R.V v ∧ R.Ob α ∧ R.Bd n α) ∧
    (∀ v α, R.dg v α → ∀ c, R.Co α c → ∀ a, R.st v a → leR R c a ∧ R.Hs v c ∧ ∀ d, R.Cr v c d → R.K v d) ∧
    (∀ v α, R.dg v α → ∃ ξ, R.dl v ξ ∧ R.lt ξ α ∧ ∀ c, R.Co ξ c → R.Co α c) ∧
    (∀ v α, R.dl v α → ∀ α', R.dl v α' → α = α') ∧
    (∀ s v, R.Bl s v → R.V s ∧ R.V v ∧ R.lt s v ∧ ∃ ξ' ξ, R.dl s ξ' ∧ R.dl v ξ ∧ R.lt ξ' ξ) ∧
    (∀ θ c, R.Hs θ c → R.Ob θ ∧ R.Tm c) ∧
    (∀ θ c d, R.Sb θ c d → R.V d) ∧
    (∀ θ c d, R.Sb θ c d → ∀ e, R.K d e → R.Cr θ c e ∨ R.Sb θ c e) ∧
    (∀ θ c d, R.Sb θ c d → ∀ e, R.st d e → R.Hs θ c → R.lt e c) ∧
    (∀ θ c d, R.Sb θ c d → ∀ e, R.st d e → ∀ r, R.Rt e r → R.Cr θ c r ∨ R.Sb θ c r) ∧
    (∀ θ c, R.Hs θ c → ∀ r, R.Rt c r → R.Cr θ c r ∨ R.Sb θ c r) ∧
    (∀ a, R.Tm a → R.Ob a) ∧
    (∀ a, R.V a → R.Tm a ∧ R.Rt a a) ∧
    (∀ c a, R.lt c a → R.Tm a → R.Tm c) ∧
    (∀ a, R.Tm a → a = R.z0 ∨ R.V a ∨ ∃ a', R.Tm a' ∧ R.Sm a' a ∧ R.lt a' a ∧ (∀ r, R.Rt a' r → R.Rt a r) ∧ ∀ c, R.lt c a → leR R c a') ∧
    (∀ a r, R.Rt a r → R.V r) ∧
    (∀ ξ c, R.Co ξ c → R.Ob ξ ∧ R.Tm c) ∧
    (∀ y e z, R.Sn y e z → R.Ob y ∧ R.Ob e ∧ R.Ob z ∧ R.lt y z ∧ R.Sm y z ∧ ∀ d, R.Co y d ∨ R.Co e d → R.Co z d) ∧
    (∀ x, R.Ob x → ¬ x = R.z0 → ∃ y e, R.Sn y e x) ∧
    (∀ y e z, R.Sn y e z → ∀ x, R.lt y x → R.lt x z → ∃ x' e', R.Sn x' e' x ∧ R.lt e' e ∧ leR R y x') ∧
    (∀ y e z, R.Sn y e z → ∃ a b, R.Mo a b e) ∧
    (∀ a b e, R.Mo a b e → R.Ob a ∧ R.Co e b ∧ ∀ c, R.Co a c → R.Co e c) ∧
    (∀ a b e, R.Mo a b e → ∀ a' b' e', R.Mo a' b' e' → R.lt e' e → R.lt a' a ∨ (a' = a ∧ R.lt b' b)) ∧
    (∀ x, R.Bd 0 x → x = R.z0) ∧
    (∀ k ∈ List.range n, ∀ y e z, R.Sn y e z → R.Bd (k + 1) z → ∀ a b e', R.Mo a b e' → e' = e → R.Bd k a) ∧
    (∀ k ∈ List.range (n + 1), ∀ x, R.Bd k x → ∀ y, R.lt y x → R.Bd k y) ∧
    (∀ k ∈ List.range n, ∀ x, R.Bd k x → R.Bd (k + 1) x) ∧
    (∀ ξ, R.Ob ξ → ∃ η, R.Lx ξ η) ∧
    (∀ ξ η, R.Lx ξ η → ∀ η', R.Lx ξ η' → η = η') ∧
    (∀ ξ η, R.Lx ξ η → R.Ob η ∧ (¬ ξ = R.z0 → R.Sm η ξ) ∧ ∀ c, R.Co η c → R.Co ξ c) ∧
    (∀ k ∈ List.range n, ∀ ξ η, R.Lx ξ η → R.Bd (k + 1) ξ → R.Bd k η) ∧
    (∀ ζ ξ, R.lt ζ ξ → (∀ c, R.Co ζ c → ∃ c', R.Co ξ c' ∧ leR R c c') ∨ (∃ η η', R.Lx ζ η ∧ R.Lx ξ η' ∧ R.lt η η') ∨ ∃ σ, R.lt ζ σ ∧ R.lt σ ξ ∧ ∀ c, R.Co σ c → (∃ c', R.Co ξ c' ∧ leR R c c') ∧ ∃ c', (c' = R.z0 ∨ R.Co ζ c') ∧ (∀ θ, R.Hs θ c' → R.Hs θ c) ∧ ∀ θ c'' d, R.Cr θ c'' d → c'' = c → R.Cr θ c' d) ∧
    (∃ θ, R.Hs θ R.z0) ∧
    (∀ θ c d, R.Cr θ c d → ¬ c = R.z0) ∧
    (∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → T k ∧ R.Ob ξ ∧ R.Tm b ∧ R.Bd (n + 1 - j) ξ ∧ R.Lv j k) ∧
    (∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ k' ξ' b', R.Id j k' ξ' b' → k' = k → ξ = ξ' ∧ b = b') ∧
    (∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ k' ξ' b', R.Id j k' ξ' b' → ξ' = ξ → b' = b → k = k') ∧
    (∀ j ∈ List.range (n + 1), ∀ ξ, R.Ob ξ → ∀ b, R.Tm b → R.Bd (n + 1 - j) ξ → ∃ k ξ' b', R.Id j k ξ' b' ∧ ξ' = ξ ∧ b' = b) ∧
    (∀ j ∈ List.range (n + 1), ∀ j' ∈ List.range (n + 1), ∀ i, R.Lv j i → ∀ k, R.Lv j' k → (R.ll i k ↔ j < j')) ∧
    (∀ i k, R.ll i k → ∃ j, j < n + 1 ∧ R.Lv j k) ∧
    (∀ j ∈ List.range (n + 1), ∀ k, R.Lv j k → ∀ i, R.ll i k → ∃ j', j' < j ∧ R.Lv j' i) ∧
    (∀ j ∈ List.range (n + 1), ∀ j' ∈ List.range (n + 1), ∀ k, R.Lv j k → R.Lv j' k → j = j') ∧
    (∀ ν k, R.Ky ν k → ∃ j, j < n + 1 ∧ R.Lv j k) ∧
    (∀ ν k, R.Ky ν k → T k) ∧
    (∀ ν c, R.Cf ν c → T c) ∧
    (∀ ν i, R.Ky ν i → ¬ ν = R.z0) ∧
    (∀ ν c, R.Cf ν c → ¬ ν = R.z0) ∧
    (∀ j ∈ List.range (n + 1), ∀ i ζ b, R.Ci j i ζ b → ¬ ζ = R.z0 ∧ (R.Id j i ζ b ∨ (j < n ∧ ∃ η, R.Lx ζ η ∧ R.Ci (j + 1) i η b))) ∧
    (∀ j ∈ List.range (n + 1), ∀ i ζ b, R.Id j i ζ b → ¬ ζ = R.z0 → R.Ci j i ζ b) ∧
    (∀ j ∈ List.range n, ∀ ζ η, R.Lx ζ η → ¬ ζ = R.z0 → ∀ i ζ' b, R.Ci (j + 1) i ζ' b → ζ' = η → R.Ci j i ζ b) ∧
    (∀ j ∈ List.range (n + 1), ∀ i ζ b, R.Ci j i ζ b → ∃ j', j' < n + 1 ∧ j ≤ j' ∧ ∃ i' ξ' b', R.Id j' i' ξ' b' ∧ i' = i ∧ b' = b ∧ leR R ξ' ζ ∧ ∀ c, R.Co ξ' c → R.Co ζ c) ∧
    (∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ ν, R.Lw ν k → ∃ ζ, R.Tg ν ζ ∧ R.lt ζ ξ ∧ (∀ c, R.Co ζ c → leR R c b ∧ R.Cf ν c) ∧ ∀ i, R.Ky ν i → R.ll i k ∨ R.Ci j i ζ b) ∧
    (∀ ν ζ, R.Tg ν ζ → ∀ ζ', R.Tg ν ζ' → ζ = ζ') ∧
    (∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ ν, R.Lw ν k → ∀ k' ξ' b', R.Id j k' ξ' b' → b' = b → ∀ ζ, R.Tg ν ζ → R.lt ζ ξ' → R.Lw ν k') ∧
    (∀ j ∈ List.range (n + 1), ∀ k ξ b, R.Id j k ξ b → ∀ ζ, R.lt ζ ξ → (∀ c, R.Co ζ c → leR R c b) → ∀ ν, T ν → ∀ c0, R.Ob c0 → ∃ ν', T ν' ∧ R.Lw ν' k ∧ (∀ i, R.Ky ν' i → R.Ci j i ζ b ∨ (R.Ky ν i ∧ R.ll i k)) ∧ (∀ i ζ' b', R.Ci j i ζ' b' → ζ' = ζ → b' = b → R.Ky ν' i) ∧ (∀ i, R.Ky ν i → R.ll i k → R.Ky ν' i) ∧ (∀ c, R.Cf ν' c → R.Cf ν c ∨ R.Co ζ c ∨ c = c0) ∧ (∀ c, R.Cf ν c → R.Cf ν' c) ∧ (∀ c, R.Co ζ c → R.Cf ν' c) ∧ R.Cf ν' c0) :=
  ⟨fun h => ⟨h.ltT, h.tr, h.irr, h.tot, h.ObT, h.VO, h.z0T, h.z0l, h.KV, h.crM, h.crV, h.Bt1, h.BtT, h.climb, h.ksI, h.tri, h.stE, h.stB, h.st1, h.coA, h.dgE, h.dg1, h.dgB, h.coD, h.dlE, h.dl1, h.BlI, h.hsT, h.sbV, h.sbK, h.sbH, h.sbR, h.rtN, h.tmO, h.tmV, h.tmD, h.tmC, h.rtV, h.coT, h.SnT, h.dec, h.mid, h.moE, h.moT, h.moL, h.Bd0, h.BdM, h.BdD, h.BdU, h.lxE, h.lx1, h.lxT, h.lxB, h.dfi, h.hsZ, h.crZ, h.idT, h.idI, h.idU, h.idE, h.llL, h.lv1, h.lv2, h.lv3, h.lvK, h.kyT, h.cfT, h.k0, h.c0, h.ciE, h.ciI, h.ciS, h.ciT, h.lwD, h.tg1, h.lwM, h.rq⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76⟩ => ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76⟩⟩
/-! ## Images -/
def imR {A B : Type} (f : A → B) (R : Rl A) : Rl B where
  Ob := im1 f R.Ob
  V := im1 f R.V
  Tm := im1 f R.Tm
  lt := im2 f R.lt
  Bt := im2 f R.Bt
  Bl := im2 f R.Bl
  Ks := im2 f R.Ks
  dg := im2 f R.dg
  dl := im2 f R.dl
  Co := im2 f R.Co
  Rt := im2 f R.Rt
  st := im2 f R.st
  Sm := im2 f R.Sm
  Hs := im2 f R.Hs
  Lx := im2 f R.Lx
  Ky := im2 f R.Ky
  Cf := im2 f R.Cf
  Lw := im2 f R.Lw
  ll := im2 f R.ll
  Tg := im2 f R.Tg
  Cr := im3 f R.Cr
  Sb := im3 f R.Sb
  Sn := im3 f R.Sn
  Mo := im3 f R.Mo
  Bd := fun k => im1 f (R.Bd k)
  Lv := fun k => im1 f (R.Lv k)
  Id := fun k => im3 f (R.Id k)
  Ci := fun k => im3 f (R.Ci k)
  z0 := f R.z0
section
variable {A B : Type} {f : A → B} (hi : Function.Injective f) {R : Rl A} {T : A → Prop}
omit hi in
theorem X3a {P3 : A → A → A → Prop} {X : B → B → B → Prop} : (∃ x y z, im3 f P3 x y z ∧ X x y z) ↔ ∃ a b c, P3 a b c ∧ X (f a) (f b) (f c) :=
  ⟨by rintro ⟨_, _, _, ⟨a, b, c, rfl, rfl, rfl, h⟩, h1⟩; exact ⟨a, b, c, h, h1⟩, by rintro ⟨a, b, c, h, h1⟩; exact ⟨_, _, _, ⟨a, b, c, rfl, rfl, rfl, h⟩, h1⟩⟩
include hi
theorem X2p {P2 : A → A → Prop} {a : A} : (∃ y, im2 f P2 y (f a)) ↔ ∃ b, P2 b a :=
  ⟨by rintro ⟨_, h⟩; obtain ⟨b, rfl, h2⟩ := I2r hi h; exact ⟨b, h2⟩, by rintro ⟨b, h⟩; exact ⟨_, b, a, rfl, rfl, h⟩⟩
theorem K_im : Rl.K (imR f R) = im2 f (Rl.K R) := by
  funext t d; refine propext ⟨?_, ?_⟩
  · rintro ⟨a, b, c, rfl, h1, rfl, h⟩; obtain rfl := hi h1; exact ⟨a, c, rfl, rfl, h⟩
  · rintro ⟨a, c, rfl, rfl, h⟩; exact ⟨a, a, c, rfl, rfl, rfl, h⟩
set_option maxHeartbeats 4000000 in
theorem fl_im_ltT {n : ℕ} (F : Fl T R n) : ∀ x y, (imR f R).lt x y → im1 f T x ∧ im1 f T y ∧ (imR f R).Ob x ∧ (imR f R).Ob y := by
  have F' := F.ltT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tr {n : ℕ} (F : Fl T R n) : ∀ x y, (imR f R).lt x y → ∀ z, (imR f R).lt y z → (imR f R).lt x z := by
  have F' := F.tr
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_irr {n : ℕ} (F : Fl T R n) : ∀ x y, (imR f R).lt x y → ¬ x = y := by
  have F' := F.irr
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tot {n : ℕ} (F : Fl T R n) : ∀ x, (imR f R).Ob x → ∀ y, (imR f R).Ob y → (imR f R).lt x y ∨ x = y ∨ (imR f R).lt y x := by
  have F' := F.tot
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_ObT {n : ℕ} (F : Fl T R n) : ∀ x, (imR f R).Ob x → im1 f T x := by
  have F' := F.ObT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_VO {n : ℕ} (F : Fl T R n) : ∀ x, (imR f R).V x → (imR f R).Ob x := by
  have F' := F.VO
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_z0T {n : ℕ} (F : Fl T R n) : (imR f R).Ob (imR f R).z0 := by
  have F' := F.z0T
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_z0l {n : ℕ} (F : Fl T R n) : ∀ x y, (imR f R).lt x y → ¬ y = (imR f R).z0 := by
  have F' := F.z0l
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_KV {n : ℕ} (F : Fl T R n) : ∀ t d, (imR f R).K t d → (imR f R).V t ∧ (imR f R).V d ∧ (imR f R).lt d t ∧ (imR f R).Sm d t := by
  have F' := F.KV
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_crM {n : ℕ} (F : Fl T R n) : ∀ θ c d0, (imR f R).Cr θ c d0 → ∃ m, (imR f R).Cr θ c m ∧ ∀ d, (imR f R).Cr θ c d → leR (imR f R) d m := by
  have F' := F.crM
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_crV {n : ℕ} (F : Fl T R n) : ∀ θ c d, (imR f R).Cr θ c d → (imR f R).V d ∧ (imR f R).lt d θ := by
  have F' := F.crV
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_Bt1 {n : ℕ} (F : Fl T R n) : ∀ t s, (imR f R).Bt t s → (imR f R).V t ∧ (imR f R).V s ∧ (imR f R).lt s t := by
  have F' := F.Bt1
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_BtT {n : ℕ} (F : Fl T R n) : ∀ t s, (imR f R).Bt t s → ∀ u, (imR f R).V u → (imR f R).lt s u → leR (imR f R) u t → (imR f R).Bt u s := by
  have F' := F.BtT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_climb {n : ℕ} (F : Fl T R n) : ∀ t, (imR f R).V t → ∀ η, (imR f R).V η → (imR f R).lt t η → (imR f R).Bl t η ∨ (∃ δ, (imR f R).K η δ ∧ leR (imR f R) t δ) ∨ ∃ τ, (imR f R).Bt η τ ∧ leR (imR f R) t τ ∧ ∀ d, (imR f R).K τ d → (imR f R).K η d ∨ (imR f R).Ks t d := by
  have F' := F.climb
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_ksI {n : ℕ} (F : Fl T R n) : ∀ t d, (imR f R).Ks t d → (imR f R).K t d ∨ ∃ e, (imR f R).K t e ∧ (imR f R).Ks e d := by
  have F' := F.ksI
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tri {n : ℕ} (F : Fl T R n) : ∀ v s, (imR f R).Bt v s → ∀ a, (imR f R).st v a → ∀ b, (imR f R).st s b → (imR f R).lt b a ∨ (b = a ∧ ∃ ξ ν, (imR f R).dg s ξ ∧ (imR f R).dg v ν ∧ (imR f R).lt ξ ν) ∨ ∃ δ, (imR f R).K v δ ∧ leR (imR f R) s δ := by
  have F' := F.tri
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_stE {n : ℕ} (F : Fl T R n) : ∀ v, (imR f R).V v → ∃ a, (imR f R).st v a := by
  have F' := F.stE
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_stB {n : ℕ} (F : Fl T R n) : ∀ v a, (imR f R).st v a → (imR f R).V v ∧ (imR f R).Tm a ∧ ∀ r, (imR f R).Rt a r → (imR f R).Sm r v := by
  have F' := F.stB
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_st1 {n : ℕ} (F : Fl T R n) : ∀ v a, (imR f R).st v a → ∀ a', (imR f R).st v a' → a = a' := by
  have F' := F.st1
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_coA {n : ℕ} (F : Fl T R n) : ∀ v a, (imR f R).st v a → (imR f R).Hs v a ∧ ∀ d, (imR f R).Cr v a d → (imR f R).K v d := by
  have F' := F.coA
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_dgE {n : ℕ} (F : Fl T R n) : ∀ v, (imR f R).V v → ∃ α, (imR f R).dg v α := by
  have F' := F.dgE
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_dg1 {n : ℕ} (F : Fl T R n) : ∀ v α, (imR f R).dg v α → ∀ α', (imR f R).dg v α' → α = α' := by
  have F' := F.dg1
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_dgB {n : ℕ} (F : Fl T R n) : ∀ v α, (imR f R).dg v α → (imR f R).V v ∧ (imR f R).Ob α ∧ (imR f R).Bd n α := by
  have F' := F.dgB
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_coD {n : ℕ} (F : Fl T R n) : ∀ v α, (imR f R).dg v α → ∀ c, (imR f R).Co α c → ∀ a, (imR f R).st v a → leR (imR f R) c a ∧ (imR f R).Hs v c ∧ ∀ d, (imR f R).Cr v c d → (imR f R).K v d := by
  have F' := F.coD
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_dlE {n : ℕ} (F : Fl T R n) : ∀ v α, (imR f R).dg v α → ∃ ξ, (imR f R).dl v ξ ∧ (imR f R).lt ξ α ∧ ∀ c, (imR f R).Co ξ c → (imR f R).Co α c := by
  have F' := F.dlE
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_dl1 {n : ℕ} (F : Fl T R n) : ∀ v α, (imR f R).dl v α → ∀ α', (imR f R).dl v α' → α = α' := by
  have F' := F.dl1
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_BlI {n : ℕ} (F : Fl T R n) : ∀ s v, (imR f R).Bl s v → (imR f R).V s ∧ (imR f R).V v ∧ (imR f R).lt s v ∧ ∃ ξ' ξ, (imR f R).dl s ξ' ∧ (imR f R).dl v ξ ∧ (imR f R).lt ξ' ξ := by
  have F' := F.BlI
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_hsT {n : ℕ} (F : Fl T R n) : ∀ θ c, (imR f R).Hs θ c → (imR f R).Ob θ ∧ (imR f R).Tm c := by
  have F' := F.hsT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_sbV {n : ℕ} (F : Fl T R n) : ∀ θ c d, (imR f R).Sb θ c d → (imR f R).V d := by
  have F' := F.sbV
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_sbK {n : ℕ} (F : Fl T R n) : ∀ θ c d, (imR f R).Sb θ c d → ∀ e, (imR f R).K d e → (imR f R).Cr θ c e ∨ (imR f R).Sb θ c e := by
  have F' := F.sbK
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_sbH {n : ℕ} (F : Fl T R n) : ∀ θ c d, (imR f R).Sb θ c d → ∀ e, (imR f R).st d e → (imR f R).Hs θ c → (imR f R).lt e c := by
  have F' := F.sbH
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_sbR {n : ℕ} (F : Fl T R n) : ∀ θ c d, (imR f R).Sb θ c d → ∀ e, (imR f R).st d e → ∀ r, (imR f R).Rt e r → (imR f R).Cr θ c r ∨ (imR f R).Sb θ c r := by
  have F' := F.sbR
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_rtN {n : ℕ} (F : Fl T R n) : ∀ θ c, (imR f R).Hs θ c → ∀ r, (imR f R).Rt c r → (imR f R).Cr θ c r ∨ (imR f R).Sb θ c r := by
  have F' := F.rtN
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tmO {n : ℕ} (F : Fl T R n) : ∀ a, (imR f R).Tm a → (imR f R).Ob a := by
  have F' := F.tmO
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tmV {n : ℕ} (F : Fl T R n) : ∀ a, (imR f R).V a → (imR f R).Tm a ∧ (imR f R).Rt a a := by
  have F' := F.tmV
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tmD {n : ℕ} (F : Fl T R n) : ∀ c a, (imR f R).lt c a → (imR f R).Tm a → (imR f R).Tm c := by
  have F' := F.tmD
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tmC {n : ℕ} (F : Fl T R n) : ∀ a, (imR f R).Tm a → a = (imR f R).z0 ∨ (imR f R).V a ∨ ∃ a', (imR f R).Tm a' ∧ (imR f R).Sm a' a ∧ (imR f R).lt a' a ∧ (∀ r, (imR f R).Rt a' r → (imR f R).Rt a r) ∧ ∀ c, (imR f R).lt c a → leR (imR f R) c a' := by
  have F' := F.tmC
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_rtV {n : ℕ} (F : Fl T R n) : ∀ a r, (imR f R).Rt a r → (imR f R).V r := by
  have F' := F.rtV
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_coT {n : ℕ} (F : Fl T R n) : ∀ ξ c, (imR f R).Co ξ c → (imR f R).Ob ξ ∧ (imR f R).Tm c := by
  have F' := F.coT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_SnT {n : ℕ} (F : Fl T R n) : ∀ y e z, (imR f R).Sn y e z → (imR f R).Ob y ∧ (imR f R).Ob e ∧ (imR f R).Ob z ∧ (imR f R).lt y z ∧ (imR f R).Sm y z ∧ ∀ d, (imR f R).Co y d ∨ (imR f R).Co e d → (imR f R).Co z d := by
  have F' := F.SnT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_dec {n : ℕ} (F : Fl T R n) : ∀ x, (imR f R).Ob x → ¬ x = (imR f R).z0 → ∃ y e, (imR f R).Sn y e x := by
  have F' := F.dec
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_mid {n : ℕ} (F : Fl T R n) : ∀ y e z, (imR f R).Sn y e z → ∀ x, (imR f R).lt y x → (imR f R).lt x z → ∃ x' e', (imR f R).Sn x' e' x ∧ (imR f R).lt e' e ∧ leR (imR f R) y x' := by
  have F' := F.mid
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_moE {n : ℕ} (F : Fl T R n) : ∀ y e z, (imR f R).Sn y e z → ∃ a b, (imR f R).Mo a b e := by
  have F' := F.moE
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_moT {n : ℕ} (F : Fl T R n) : ∀ a b e, (imR f R).Mo a b e → (imR f R).Ob a ∧ (imR f R).Co e b ∧ ∀ c, (imR f R).Co a c → (imR f R).Co e c := by
  have F' := F.moT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_moL {n : ℕ} (F : Fl T R n) : ∀ a b e, (imR f R).Mo a b e → ∀ a' b' e', (imR f R).Mo a' b' e' → (imR f R).lt e' e → (imR f R).lt a' a ∨ (a' = a ∧ (imR f R).lt b' b) := by
  have F' := F.moL
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_Bd0 {n : ℕ} (F : Fl T R n) : ∀ x, (imR f R).Bd 0 x → x = (imR f R).z0 := by
  have F' := F.Bd0
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_BdM {n : ℕ} (F : Fl T R n) : ∀ k ∈ List.range n, ∀ y e z, (imR f R).Sn y e z → (imR f R).Bd (k + 1) z → ∀ a b e', (imR f R).Mo a b e' → e' = e → (imR f R).Bd k a := by
  have F' := F.BdM
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_BdD {n : ℕ} (F : Fl T R n) : ∀ k ∈ List.range (n + 1), ∀ x, (imR f R).Bd k x → ∀ y, (imR f R).lt y x → (imR f R).Bd k y := by
  have F' := F.BdD
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_BdU {n : ℕ} (F : Fl T R n) : ∀ k ∈ List.range n, ∀ x, (imR f R).Bd k x → (imR f R).Bd (k + 1) x := by
  have F' := F.BdU
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lxE {n : ℕ} (F : Fl T R n) : ∀ ξ, (imR f R).Ob ξ → ∃ η, (imR f R).Lx ξ η := by
  have F' := F.lxE
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lx1 {n : ℕ} (F : Fl T R n) : ∀ ξ η, (imR f R).Lx ξ η → ∀ η', (imR f R).Lx ξ η' → η = η' := by
  have F' := F.lx1
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lxT {n : ℕ} (F : Fl T R n) : ∀ ξ η, (imR f R).Lx ξ η → (imR f R).Ob η ∧ (¬ ξ = (imR f R).z0 → (imR f R).Sm η ξ) ∧ ∀ c, (imR f R).Co η c → (imR f R).Co ξ c := by
  have F' := F.lxT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lxB {n : ℕ} (F : Fl T R n) : ∀ k ∈ List.range n, ∀ ξ η, (imR f R).Lx ξ η → (imR f R).Bd (k + 1) ξ → (imR f R).Bd k η := by
  have F' := F.lxB
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_dfi {n : ℕ} (F : Fl T R n) : ∀ ζ ξ, (imR f R).lt ζ ξ → (∀ c, (imR f R).Co ζ c → ∃ c', (imR f R).Co ξ c' ∧ leR (imR f R) c c') ∨ (∃ η η', (imR f R).Lx ζ η ∧ (imR f R).Lx ξ η' ∧ (imR f R).lt η η') ∨ ∃ σ, (imR f R).lt ζ σ ∧ (imR f R).lt σ ξ ∧ ∀ c, (imR f R).Co σ c → (∃ c', (imR f R).Co ξ c' ∧ leR (imR f R) c c') ∧ ∃ c', (c' = (imR f R).z0 ∨ (imR f R).Co ζ c') ∧ (∀ θ, (imR f R).Hs θ c' → (imR f R).Hs θ c) ∧ ∀ θ c'' d, (imR f R).Cr θ c'' d → c'' = c → (imR f R).Cr θ c' d := by
  have F' := F.dfi
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_hsZ {n : ℕ} (F : Fl T R n) : ∃ θ, (imR f R).Hs θ (imR f R).z0 := by
  have F' := F.hsZ
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_crZ {n : ℕ} (F : Fl T R n) : ∀ θ c d, (imR f R).Cr θ c d → ¬ c = (imR f R).z0 := by
  have F' := F.crZ
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_idT {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ k ξ b, (imR f R).Id j k ξ b → im1 f T k ∧ (imR f R).Ob ξ ∧ (imR f R).Tm b ∧ (imR f R).Bd (n + 1 - j) ξ ∧ (imR f R).Lv j k := by
  have F' := F.idT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_idI {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ k ξ b, (imR f R).Id j k ξ b → ∀ k' ξ' b', (imR f R).Id j k' ξ' b' → k' = k → ξ = ξ' ∧ b = b' := by
  have F' := F.idI
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_idU {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ k ξ b, (imR f R).Id j k ξ b → ∀ k' ξ' b', (imR f R).Id j k' ξ' b' → ξ' = ξ → b' = b → k = k' := by
  have F' := F.idU
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_idE {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ ξ, (imR f R).Ob ξ → ∀ b, (imR f R).Tm b → (imR f R).Bd (n + 1 - j) ξ → ∃ k ξ' b', (imR f R).Id j k ξ' b' ∧ ξ' = ξ ∧ b' = b := by
  have F' := F.idE
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_llL {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ j' ∈ List.range (n + 1), ∀ i, (imR f R).Lv j i → ∀ k, (imR f R).Lv j' k → ((imR f R).ll i k ↔ j < j') := by
  have F' := F.llL
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lv1 {n : ℕ} (F : Fl T R n) : ∀ i k, (imR f R).ll i k → ∃ j, j < n + 1 ∧ (imR f R).Lv j k := by
  have F' := F.lv1
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lv2 {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ k, (imR f R).Lv j k → ∀ i, (imR f R).ll i k → ∃ j', j' < j ∧ (imR f R).Lv j' i := by
  have F' := F.lv2
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lv3 {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ j' ∈ List.range (n + 1), ∀ k, (imR f R).Lv j k → (imR f R).Lv j' k → j = j' := by
  have F' := F.lv3
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lvK {n : ℕ} (F : Fl T R n) : ∀ ν k, (imR f R).Ky ν k → ∃ j, j < n + 1 ∧ (imR f R).Lv j k := by
  have F' := F.lvK
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_kyT {n : ℕ} (F : Fl T R n) : ∀ ν k, (imR f R).Ky ν k → im1 f T k := by
  have F' := F.kyT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_cfT {n : ℕ} (F : Fl T R n) : ∀ ν c, (imR f R).Cf ν c → im1 f T c := by
  have F' := F.cfT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_k0 {n : ℕ} (F : Fl T R n) : ∀ ν i, (imR f R).Ky ν i → ¬ ν = (imR f R).z0 := by
  have F' := F.k0
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_c0 {n : ℕ} (F : Fl T R n) : ∀ ν c, (imR f R).Cf ν c → ¬ ν = (imR f R).z0 := by
  have F' := F.c0
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_ciE {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ i ζ b, (imR f R).Ci j i ζ b → ¬ ζ = (imR f R).z0 ∧ ((imR f R).Id j i ζ b ∨ (j < n ∧ ∃ η, (imR f R).Lx ζ η ∧ (imR f R).Ci (j + 1) i η b)) := by
  have F' := F.ciE
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_ciI {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ i ζ b, (imR f R).Id j i ζ b → ¬ ζ = (imR f R).z0 → (imR f R).Ci j i ζ b := by
  have F' := F.ciI
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_ciS {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range n, ∀ ζ η, (imR f R).Lx ζ η → ¬ ζ = (imR f R).z0 → ∀ i ζ' b, (imR f R).Ci (j + 1) i ζ' b → ζ' = η → (imR f R).Ci j i ζ b := by
  have F' := F.ciS
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_ciT {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ i ζ b, (imR f R).Ci j i ζ b → ∃ j', j' < n + 1 ∧ j ≤ j' ∧ ∃ i' ξ' b', (imR f R).Id j' i' ξ' b' ∧ i' = i ∧ b' = b ∧ leR (imR f R) ξ' ζ ∧ ∀ c, (imR f R).Co ξ' c → (imR f R).Co ζ c := by
  have F' := F.ciT
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lwD {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ k ξ b, (imR f R).Id j k ξ b → ∀ ν, (imR f R).Lw ν k → ∃ ζ, (imR f R).Tg ν ζ ∧ (imR f R).lt ζ ξ ∧ (∀ c, (imR f R).Co ζ c → leR (imR f R) c b ∧ (imR f R).Cf ν c) ∧ ∀ i, (imR f R).Ky ν i → (imR f R).ll i k ∨ (imR f R).Ci j i ζ b := by
  have F' := F.lwD
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_tg1 {n : ℕ} (F : Fl T R n) : ∀ ν ζ, (imR f R).Tg ν ζ → ∀ ζ', (imR f R).Tg ν ζ' → ζ = ζ' := by
  have F' := F.tg1
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_lwM {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ k ξ b, (imR f R).Id j k ξ b → ∀ ν, (imR f R).Lw ν k → ∀ k' ξ' b', (imR f R).Id j k' ξ' b' → b' = b → ∀ ζ, (imR f R).Tg ν ζ → (imR f R).lt ζ ξ' → (imR f R).Lw ν k' := by
  have F' := F.lwM
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
set_option maxHeartbeats 4000000 in
theorem fl_im_rq {n : ℕ} (F : Fl T R n) : ∀ j ∈ List.range (n + 1), ∀ k ξ b, (imR f R).Id j k ξ b → ∀ ζ, (imR f R).lt ζ ξ → (∀ c, (imR f R).Co ζ c → leR (imR f R) c b) → ∀ ν, im1 f T ν → ∀ c0, (imR f R).Ob c0 → ∃ ν', im1 f T ν' ∧ (imR f R).Lw ν' k ∧ (∀ i, (imR f R).Ky ν' i → (imR f R).Ci j i ζ b ∨ ((imR f R).Ky ν i ∧ (imR f R).ll i k)) ∧ (∀ i ζ' b', (imR f R).Ci j i ζ' b' → ζ' = ζ → b' = b → (imR f R).Ky ν' i) ∧ (∀ i, (imR f R).Ky ν i → (imR f R).ll i k → (imR f R).Ky ν' i) ∧ (∀ c, (imR f R).Cf ν' c → (imR f R).Cf ν c ∨ (imR f R).Co ζ c ∨ c = c0) ∧ (∀ c, (imR f R).Cf ν c → (imR f R).Cf ν' c) ∧ (∀ c, (imR f R).Co ζ c → (imR f R).Cf ν' c) ∧ (imR f R).Cf ν' c0 := by
  have F' := F.rq
  try simp only [K_im hi]
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff] at F'
  try simp only [leR, imR, or_imp, forall_and, or_and_right, exists_or, forall_eq, forall_eq', exists_eq_left, exists_eq_left', A1, A2, A3, A2l hi, A2r hi, A2n hi, A3l hi, X1, X2l hi, X2r hi, X2e hi, X2p hi, X22 hi, X3a, X3l hi, X3r hi, X3e hi,
    I1 hi, I2 hi, I3 hi, hi.eq_iff]
  exact F'
theorem Fl.im {n : ℕ} (F : Fl T R n) : Fl (im1 f T) (imR f R) n where
  ltT := fl_im_ltT hi F
  tr := fl_im_tr hi F
  irr := fl_im_irr hi F
  tot := fl_im_tot hi F
  ObT := fl_im_ObT hi F
  VO := fl_im_VO hi F
  z0T := fl_im_z0T hi F
  z0l := fl_im_z0l hi F
  KV := fl_im_KV hi F
  crM := fl_im_crM hi F
  crV := fl_im_crV hi F
  Bt1 := fl_im_Bt1 hi F
  BtT := fl_im_BtT hi F
  climb := fl_im_climb hi F
  ksI := fl_im_ksI hi F
  tri := fl_im_tri hi F
  stE := fl_im_stE hi F
  stB := fl_im_stB hi F
  st1 := fl_im_st1 hi F
  coA := fl_im_coA hi F
  dgE := fl_im_dgE hi F
  dg1 := fl_im_dg1 hi F
  dgB := fl_im_dgB hi F
  coD := fl_im_coD hi F
  dlE := fl_im_dlE hi F
  dl1 := fl_im_dl1 hi F
  BlI := fl_im_BlI hi F
  hsT := fl_im_hsT hi F
  sbV := fl_im_sbV hi F
  sbK := fl_im_sbK hi F
  sbH := fl_im_sbH hi F
  sbR := fl_im_sbR hi F
  rtN := fl_im_rtN hi F
  tmO := fl_im_tmO hi F
  tmV := fl_im_tmV hi F
  tmD := fl_im_tmD hi F
  tmC := fl_im_tmC hi F
  rtV := fl_im_rtV hi F
  coT := fl_im_coT hi F
  SnT := fl_im_SnT hi F
  dec := fl_im_dec hi F
  mid := fl_im_mid hi F
  moE := fl_im_moE hi F
  moT := fl_im_moT hi F
  moL := fl_im_moL hi F
  Bd0 := fl_im_Bd0 hi F
  BdM := fl_im_BdM hi F
  BdD := fl_im_BdD hi F
  BdU := fl_im_BdU hi F
  lxE := fl_im_lxE hi F
  lx1 := fl_im_lx1 hi F
  lxT := fl_im_lxT hi F
  lxB := fl_im_lxB hi F
  dfi := fl_im_dfi hi F
  hsZ := fl_im_hsZ hi F
  crZ := fl_im_crZ hi F
  idT := fl_im_idT hi F
  idI := fl_im_idI hi F
  idU := fl_im_idU hi F
  idE := fl_im_idE hi F
  llL := fl_im_llL hi F
  lv1 := fl_im_lv1 hi F
  lv2 := fl_im_lv2 hi F
  lv3 := fl_im_lv3 hi F
  lvK := fl_im_lvK hi F
  kyT := fl_im_kyT hi F
  cfT := fl_im_cfT hi F
  k0 := fl_im_k0 hi F
  c0 := fl_im_c0 hi F
  ciE := fl_im_ciE hi F
  ciI := fl_im_ciI hi F
  ciS := fl_im_ciS hi F
  ciT := fl_im_ciT hi F
  lwD := fl_im_lwD hi F
  tg1 := fl_im_tg1 hi F
  lwM := fl_im_lwM hi F
  rq := fl_im_rq hi F
end
end ROCF.Sw
