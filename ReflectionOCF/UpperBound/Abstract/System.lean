import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Basic
import ReflectionOCF.UpperBound.Abstract.Calculus

/-!
# What section 5 uses about formulas and about the ordinal notation, for every `N ≥ 3`

`RLang`: sentences with classes `Σ_n(π)`, `Π_n(π)` and relativization `A ↦ A^{(κ,π)}`.
`Sys`: the hulls `H_γ`, the functions `ψ_π^{ν⃗}(a)`, the degrees `m_i(π)`, and ordinal arithmetic.

These are *assumptions* of the lemmas in `UpperBound.Abstract.Lowering` and `UpperBound.Abstract.Collapsing`; that a concrete language and a
concrete notation system satisfy them is a separate statement.
-/

namespace ROCF.Upper
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Set

/-- Sentences with their complexity relative to an ordinal. `Cls true n π` is `Π_n(π)`, `Cls false n π`
is `Σ_n(π)`; `rel κ π A` is `A^{(κ,π)}`; `Cd` are the ordinals `π` with `L_π` as a possible bound. -/
structure RLang (T : Type) [LinearOrder T] (Cd : T → Prop) extends Lang T where
  Cls : Bool → ℕ → T → F → Prop
  rel : T → T → F → F
  cls_neg : ∀ {b n π A}, Cls b n π A → Cls (!b) n π (neg A)
  cls_lo : ∀ {b n π A}, rk A < π → Cls b n π A
  cls_up : ∀ {b b' n m π A}, n < m → Cls b n π A → Cls b' m π A
  cls_zero : ∀ {b π A}, Cls b 0 π A → rk A < π
  cls_cp : ∀ {b n π A i}, Cls b n π A → J A i → Cls b n π (cp A i)
  cls_cj : ∀ {n π A i}, Cls true (n + 1) π A → ¬ dj A → J A i → Cls false n π (cp A i)
  cls_or : ∀ {n π A}, Cls true (n + 1) π A → dj A → Cls false n π A
  cls_rk : ∀ {b n σ μ A}, Cd μ → σ < μ → Cls b n σ A → rk A < μ
  J_hi : ∀ {b n π A}, Cls b n π A → π ≤ rk A → ∀ i, J A i ↔ lv i < π
  J_lv : ∀ {A i}, J A i → lv i < rk A
  kI_lv : ∀ {i x}, x ∈ kI i → x ≤ lv i
  /-- the index of a quantifier bounded by a term `a`, `|a| ∈ k(A)`, has level `< |a|` -/
  J_k : ∀ {A i π}, Cd π → rk A < π → J A i → kI i = ∅ ∨ ∃ x ∈ k A, ∀ y ∈ kI i, y < x
  rk_k : ∀ {A x}, x ∈ k A → x ≤ rk A
  k_rk : ∀ {A κ}, Cd κ → k A ⊆ Iio κ → rk A < κ
  rel_lo : ∀ {κ π A}, rk A < π → rel κ π A = A
  rel_neg : ∀ κ π A, rel κ π (neg A) = neg (rel κ π A)
  rel_dj : ∀ {κ π A}, dj (rel κ π A) ↔ dj A
  rel_J : ∀ {b n κ π A}, Cls b n π A → π ≤ rk A → ∀ i, J (rel κ π A) i ↔ lv i < κ
  rel_cp : ∀ {b n κ π A i}, Cls b n π A → π ≤ rk A → lv i < κ → κ < π →
    cp (rel κ π A) i = rel κ π (cp A i)
  rel_cls : ∀ {b n κ π A}, κ < π → Cd κ → Cls b n π A → k A ∩ Iio π ⊆ Iio κ → Cls b n κ (rel κ π A)
  rel_k : ∀ {b n κ π A}, Cls b n π A → k (rel κ π A) ⊆ insert κ (k A ∩ Iio π)
  rel_rk : ∀ {b n ρ μ π A}, Cd μ → ρ < μ → ρ < π → Cls b n π A → k A ∩ Iio π ⊆ Iio μ →
    rk (rel ρ π A) < μ
  rel_rel : ∀ {b n ρ κ π A}, Cd κ → ρ < κ → κ < π → Cls b n π A → k A ∩ Iio π ⊆ Iio κ →
    rel ρ κ (rel κ π A) = rel ρ π A

/-- `k + 1` is the largest index with `m_{k+1}(π) ≠ 0`; for `π = K` it is `N`. -/
abbrev IsTop {T E : Type} [LinearOrder T] (N : ℕ) (K : T) (z : E) (m : T → ℕ → E) (π : T) (k : ℕ) : Prop :=
  (π = K ∧ k + 1 = N) ∨ (π < K ∧ k + 1 < N ∧ m π (k + 1) ≠ z ∧ ∀ i, k + 1 < i → m π i = z)

/-- Ordinals, hulls and collapsing functions. `E` is the type of the exponents `ξ, ν`. -/
structure Sys (T : Type) [LinearOrder T] (N : ℕ) where
  /-- cardinals `Ω_β` -/
  Cd : T → Prop
  Reg : T → Prop
  /-- `K` and the terms `ψ_π^{ν⃗}(a)` with `ν⃗ ≠ 0⃗` -/
  Mah : T → Prop
  K : T
  Om : T
  one : T
  /-- natural sum -/
  ns : T → T → T
  /-- `w μ a = ω^{μ + a + 1}` -/
  w : T → T → T
  A : Arith T
  H : T → Op T
  /-- the largest cardinal `≤ x` and the least regular ordinal `> x` -/
  crd : T → T
  nx : T → T
  E : Type
  E_ord : Preorder E
  z : E
  /-- `lo x y a = x + Λ^y · a` -/
  lo : E → E → T → E
  Kc : E → Set T
  /-- `coh X ν`: `K(ν) ⊆ H_{max K(ν)}(X)` -/
  coh : Set T → E → Prop
  /-- `Lt ν k ξ`: `(ν_k, …, ν_{N-1}) < ξ` (Definition 2.1.5) -/
  Lt : (ℕ → E) → ℕ → E → Prop
  m : T → ℕ → E
  psi : T → (ℕ → E) → T → T
  /-- `ψ_π^{ν⃗}(a)` is a proper value (a term of the system) -/
  Ok : T → (ℕ → E) → T → Prop
  -- arithmetic
  ns_comm : ∀ a b, ns a b = ns b a
  ns_assoc : ∀ a b c, ns (ns a b) c = ns a (ns b c)
  ns_lt : ∀ {a b c}, b < c → ns a b < ns a c
  le_ns : ∀ a b, a ≤ ns a b
  lt_one : ∀ a, a < ns a one
  one_le : ∀ {a b}, a < b → ns a one ≤ b
  w_ns : ∀ {μ a x y}, x < w μ a → y < w μ a → ns x y < w μ a
  w_lt : ∀ {μ a b}, a < b → w μ a < w μ b
  w_base : ∀ μ a, μ < w μ a
  w_arg : ∀ μ a, a < w μ a
  w_one : ∀ μ a, one < w μ a
  w_small : ∀ {μ a ρ δ}, Cd μ → ρ < μ → δ < μ → w ρ δ < w μ a
  -- cardinals
  reg_cd : ∀ {π}, Reg π → Cd π
  mah_reg : ∀ {π}, Mah π → Reg π
  mah_K : Mah K
  reg_le_K : ∀ {π}, Reg π → π ≤ K
  reg_om : Reg Om
  om_le : ∀ {π}, Reg π → Om ≤ π
  om_not_mah : ¬ Mah Om
  reg_ns : ∀ {π x y}, Reg π → x < π → y < π → ns x y < π
  reg_one : ∀ {π}, Reg π → one < π
  nx_reg : ∀ {x}, x < K → Reg (nx x)
  lt_nx : ∀ {x}, x < K → x < nx x
  crd_le : ∀ x, crd x ≤ x
  crd_cd : ∀ {x}, Om ≤ x → Cd (crd x)
  le_crd : ∀ {x π}, Reg π → π < nx x → π ≤ crd x
  crd_eq : ∀ {x}, Cd x → crd x = x
  nx_le : ∀ {x μ}, Cd μ → x < μ → nx x ≤ μ
  reg_phi : ∀ {π a b}, Reg π → a < π → b < π → A.phi a b < π
  reg_up : ∀ {π a b}, Reg π → a < π → b < π → A.up a b < π
  le_up : ∀ c a, a ≤ A.up c a
  A_K : A.κ = K
  -- hulls
  H_mono : ∀ {γ δ}, γ ≤ δ → H γ ≤ H δ
  H_bd : ∀ γ, (H γ).bd = γ
  good_H : ∀ γ, A.good (H γ)
  one_mem : ∀ γ X, one ∈ (H γ).cl X
  om_mem : ∀ γ X, Om ∈ (H γ).cl X
  ns_mem : ∀ {γ X a b}, ns a b ∈ (H γ).cl X ↔ a ∈ (H γ).cl X ∧ b ∈ (H γ).cl X
  w_mem : ∀ {γ X μ a}, μ ∈ (H γ).cl X → a ∈ (H γ).cl X → w μ a ∈ (H γ).cl X
  up_mem : ∀ {γ X a b}, a ∈ (H γ).cl X → b ∈ (H γ).cl X → A.up a b ∈ (H γ).cl X
  crd_mem : ∀ {γ Θ lam x}, Reg lam → Θ ⊆ Iio lam → lam ≤ x → x ∈ (H γ).cl Θ →
    crd x ∈ (H γ).cl Θ ∧ nx x ∈ (H γ).cl Θ
  -- exponents
  z_le : ∀ x : E, E_ord.le z x
  lo_mono : ∀ {x y a b}, a ≤ b → E_ord.le (lo x y a) (lo x y b)
  le_lo : ∀ x y a, E_ord.le x (lo x y a)
  lo_ne : ∀ x y a, lo x y (ns a one) ≠ z
  K_z : Kc z = ∅
  /-- only for degrees of a Mahlo term: there `Λ^{m_{k+1}(π)}` is below all terms of `m_k(π)`, so that
  no coefficients are added up -/
  K_lo : ∀ {π k} a, Mah π → 2 ≤ k → IsTop N K z m π k → Kc (lo (m π k) (m π (k + 1)) a) ⊆ Kc (m π k) ∪ Kc (m π (k + 1)) ∪ {a}
  coh_mono : ∀ {X Y ν}, X ⊆ Y → coh X ν → coh Y ν
  coh_z : ∀ X, coh X z
  /-- if both degrees are coherent over `X` and `a ∈ H_a(X)` bounds their coefficients -/
  coh_lo : ∀ {X π k a}, Mah π → 2 ≤ k → IsTop N K z m π k → coh X (m π k) → coh X (m π (k + 1)) → a ∈ (H a).cl X →
    (∀ c ∈ Kc (m π k) ∪ Kc (m π (k + 1)), c ≤ a) → coh X (lo (m π k) (m π (k + 1)) a)
  Lt_z : ∀ ν k, ¬ Lt ν k z
  Lt_mono : ∀ {ν k x y}, Lt ν k x → E_ord.le x y → Lt ν k y
  Lt_congr : ∀ {ν μ k x}, (∀ i, k ≤ i → ν i = μ i) → Lt ν k x → Lt μ k x
  Lt_lo : ∀ {ν k x y a b}, a < b → ν k = lo x y a → (Lt ν (k + 1) y ∨ ∀ i, k < i → i < N → ν i = z) →
    Lt ν k (lo x y b)
  -- collapsing
  m_K : ∀ i, m K i = z
  m_out : ∀ π i, N ≤ i → m π i = z
  m_ne : ∀ {π}, Mah π → π ≠ K → ∃ i, 2 ≤ i ∧ i < N ∧ m π i ≠ z
  ok_lt : ∀ {π ν a}, Ok π ν a → psi π ν a < π
  ok_mah : ∀ {π ν a}, Ok π ν a → (∃ i, 2 ≤ i ∧ i < N ∧ ν i ≠ z) → Mah (psi π ν a)
  ok_m : ∀ {π ν a i}, Ok π ν a → 2 ≤ i → i < N → m (psi π ν a) i = ν i
  ok_cl : ∀ {π ν a}, Ok π ν a → (H a).cl (Iio (psi π ν a)) ∩ Iio π ⊆ Iio (psi π ν a)
  ok_in : ∀ {π ν a}, Ok π ν a → π ∈ (H a).cl (Iio (psi π ν a)) ∧ a ∈ (H a).cl (Iio (psi π ν a))
  ok_ge : ∀ {π ν a}, Ok π ν a → psi π (fun _ => z) a ≤ psi π ν a
  ok_mem : ∀ {π ν a γ X}, Ok π ν a → a < γ → π ∈ (H γ).cl X → a ∈ (H γ).cl X →
    (∀ i, 2 ≤ i → i < N → Kc (ν i) ⊆ (H γ).cl X) → psi π ν a ∈ (H γ).cl X
  /-- `ψ_π(a)` -/
  ok_zero : ∀ {π a}, Reg π → π ∈ (H a).cl (Iio π) → a ∈ (H a).cl (Iio π) → Ok π (fun _ => z) a
  /-- Definition 3.1.11 (for `π = K`: 3.1.10) -/
  ok_low : ∀ {π k a}, Mah π → 2 ≤ k →
    IsTop N K z m π k →
    π ∈ (H (ns a one)).cl (Iio π) → ns a one ∈ (H (ns a one)).cl (Iio π) →
    (∀ i, Kc (m π i) ⊆ (H (ns a one)).cl (Iio π) ∧ ∀ c ∈ Kc (m π i), c ≤ ns a one) →
    Ok π (fun i => if i < k then m π i else if i = k then lo (m π k) (m π (k + 1)) (ns a one) else z)
      (ns a one)
  /-- Definition 3.1.12 -/
  ok_below : ∀ {π ν a Y}, Mah π → π < K → (∀ i, 2 < i → m π i = z) →
    (∃ i, 2 ≤ i ∧ i < N ∧ ν i ≠ z) → Lt ν 2 (m π 2) →
    π ∈ (H a).cl (Iio π) → a ∈ (H a).cl (Iio π) →
    Y ⊆ Iio (psi π (fun _ => z) a) →
    (∀ i, 2 ≤ i → i < N → Kc (ν i) ⊆ (H a).cl (Iio π) ∧ (∀ c ∈ Kc (ν i), c ≤ a) ∧ coh Y (ν i)) →
    Ok π ν a
  /-- a Mahlo term generated from smaller parameters has its degrees in the hull -/
  mah_par : ∀ {π k γ Θ}, Mah π → 2 ≤ k → IsTop N K z m π k → Θ ⊆ Iio π → π ∈ (H γ).cl Θ → ∀ i, Kc (m π i) ⊆ (H γ).cl Θ ∧
    (∀ c ∈ Kc (m π i), c ≤ γ) ∧ coh ((H γ).cl Θ ∩ Iio π) (m π i)

attribute [instance] Sys.E_ord

/-- The index type of the rules: `(Ω ∈ M₂)` with the sentence `C`, and `rfl(π, k, ν⃗)` with `Δ`. -/
inductive RI (T F E : Type)
  | om (C : F)
  | refl (π : T) (k : ℕ) (ν : ℕ → E) (Δ : Set F)

section
variable {T : Type} [LinearOrder T] {N : ℕ} (S : Sys T N) (L : RLang T S.Cd)

/-- Side conditions of `rfl(π, k, ν⃗)` with the set `Δ`; see `rules`. -/
def OkR (H : Op T) (π : T) (k : ℕ) (ν : ℕ → S.E) (Δ : Set L.F) : Prop :=
  S.Mah π ∧ π ∈ H.base ∧ Δ.Finite ∧ (∀ δ ∈ Δ, L.Cls false k π δ ∧ L.k δ ⊆ H.base) ∧
    ((π = S.K ∧ k = N ∧ ∀ i, ν i = S.z) ∨ (π < S.K ∧ 2 ≤ k ∧ k < N ∧
      (∃ i, 2 ≤ i ∧ i < N ∧ ν i ≠ S.z) ∧
      (∀ i, 2 ≤ i → i < k → ν i ≤ S.m π i) ∧ S.Lt ν k (S.m π k))) ∧
    ∀ i, 2 ≤ i → i < N → S.Kc (ν i) ⊆ H.base ∧ (∀ c ∈ S.Kc (ν i), c ≤ H.bd) ∧
      S.coh (H.base ∩ Iio π) (ν i)

/-- The resolvent class of `rfl(π, k, ν⃗)`. -/
def ActR (H : Op T) (π : T) (ν : ℕ → S.E) (ρ : T) : Prop :=
  S.Mah ρ ∧ ρ < π ∧ H.cl (Iio ρ) ∩ Iio π ⊆ Iio ρ ∧ ∀ i, 2 ≤ i → i < N → ν i ≤ S.m ρ i

variable {S L} in
theorem OkR.mono {H H' : Op T} {π : T} {k : ℕ} {ν : ℕ → S.E} {Δ : Set L.F} (hH : H ≤ H')
    (h : OkR S L H π k ν Δ) : OkR S L H' π k ν Δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hb := Op.base_mono hH
  exact ⟨h1, hb h2, h3, fun δ hδ => ⟨(h4 δ hδ).1, (h4 δ hδ).2.trans hb⟩, h5, fun i h7 h8 =>
    ⟨(h6 i h7 h8).1.trans hb, fun c hc => ((h6 i h7 h8).2.1 c hc).trans hH.2,
      S.coh_mono (inter_subset_inter_left _ hb) (h6 i h7 h8).2.2⟩⟩
variable {S} in
theorem ActR.anti {H H' : Op T} {π : T} {ν : ℕ → S.E} {ρ : T} (hH : H ≤ H')
    (h : ActR S H' π ν ρ) : ActR S H π ν ρ :=
  ⟨h.1, h.2.1, (inter_subset_inter_left _ (hH.1 _)).trans h.2.2.1, h.2.2.2⟩

/-- The premises `¬C^{(α,Ω)}` of `(Ω ∈ M₂)`: `1 < α < Ω`, and `α` exceeds the parameters `< Ω` of `C`. -/
def ActO (C : L.F) (α : T) : Prop := α < S.Om ∧ S.one < α ∧ ∀ x ∈ L.k C, x < S.Om → x < α

/-- The rules of Definition 4.5 other than `(⋁)`, `(⋀)`, `(cut)`.

`rfl(π, k, ν⃗)`: from `Γ, ¬δ` for `δ ∈ Δ ⊆ Σ_k(π)` and `Γ, Δ^{(ρ,π)}` for all `ρ` in the resolvent class
infer `Γ`. The differences from the paper:

* the class asks `H_γ[Θ](ρ) ∩ π ⊆ ρ` instead of `H_γ(ρ) ∩ π ⊆ ρ` and `Θ ∩ π ⊆ ρ`;
* `ν_i ≤ m_i(π)` for `i < k` and `(ν_k, …) < m_k(π)`, instead of a further sequence `ξ⃗ ≤_sp m⃗(π)` with
  `ν_i = ξ_i` and `(ν_k, …) <_sd ξ_k`; in the class `ν_i ≤ m_i(ρ)`;
* `ν⃗ ≠ 0⃗` if `π < K`;
* coefficients of `ν⃗` are `≤ γ`, and coherent over `H_γ[Θ] ∩ π`.

`(Ω ∈ M₂)`: from `Γ, C` and `Γ, ¬C^{(α,Ω)}` infer `Γ`. The paper asks for the second premise for all `α < Ω`. For
`α = 0` it is `Γ, ¬C^{(0,Ω)}` with `C^{(0,Ω)}` trivially true, so `Γ` follows without the rule, and the rule does not
express that `Ω` is admissible. Here `α` exceeds `1` and the parameters `< Ω` of `C` (`ActO`). -/
def rules : Rules L.toLang where
  R := RI T L.F S.E
  P r := match r with
    | .om _ => Option T
    | .refl _ _ _ Δ => Δ ⊕ T
  fm r := match r with
    | .om C => fun p => match p with
      | none => {C}
      | some α => {L.neg (L.rel α S.Om C)}
    | .refl π _ _ Δ => fun p => match p with
      | .inl δ => {L.neg δ.1}
      | .inr ρ => L.rel ρ π '' Δ
  pk r := match r with
    | .om _ => fun p => match p with
      | none => ∅
      | some α => {α}
    | .refl _ _ _ _ => fun p => match p with
      | .inl _ => ∅
      | .inr ρ => {ρ}
  pos r := match r with
    | .om _ => S.Om
    | .refl π _ _ _ => π
  ok r H := match r with
    | .om C => L.Cls true 2 S.Om C
    | .refl π k ν Δ => OkR S L H π k ν Δ
  act r H p := match r, p with
    | .om _, none => True
    | .om C, some α => ActO S L C α
    | .refl _ _ _ _, .inl _ => True
    | .refl π _ ν _, .inr ρ => ActR S H π ν ρ
  gap r := match r with
    | .om _ => False
    | .refl _ _ _ _ => True
  ok_mono := by
    rintro (C | ⟨π, k, ν, Δ⟩) H H' hH h
    · exact h
    · exact OkR.mono hH h
  act_anti := by
    rintro (C | ⟨π, k, ν, Δ⟩) H H' p hH h
    · cases p with
      | none => trivial
      | some α => exact h
    · cases p with
      | inl _ => trivial
      | inr ρ => exact ActR.anti hH h

variable {S L}

/-- The rule `(Ω ∈ M₂)`. -/
theorem ruleOm {H : Op T} {a b a0 : T} {Γ : Set L.F} {C : L.F} (hk : ∀ B ∈ Γ, L.k B ⊆ H.base)
    (ha : a ∈ H.base) (hC : L.Cls true 2 S.Om C) (hb : S.Om ≤ b) (h0 : a0 < a)
    (hl : D (rules S L) H a0 b (Γ ∪ {C}))
    (hr : ∀ α, ActO S L C α → ∃ e < a, D (rules S L) (H.ext {α}) e b (Γ ∪ {L.neg (L.rel α S.Om C)})) :
    D (rules S L) H a b Γ := by
  classical
  choose! e he hd using hr
  refine .rule (𝓡 := rules S L) (RI.om C) (fun p => match p with
    | none => a0
    | some α => e α) hk ha hC hb ?_ (fun h => absurd h id) ?_
  · rintro (_ | α) h
    · exact h0
    · exact he α h
  · rintro (_ | α) h
    · exact hl.op (H.le_ext ∅)
    · exact hd α h

/-- The rule `rfl(π, k, ν⃗)`. -/
theorem ruleRefl {H : Op T} {a b a0 π : T} {k : ℕ} {ν : ℕ → S.E} {Γ Δ : Set L.F}
    (hk : ∀ B ∈ Γ, L.k B ⊆ H.base) (ha : a ∈ H.base) (ho : OkR S L H π k ν Δ) (hb : π ≤ b)
    (h0m : a0 ∈ H.base) (h0 : a0 < a) (hl : ∀ δ ∈ Δ, D (rules S L) H a0 b (Γ ∪ {L.neg δ}))
    (hr : ∀ ρ, ActR S H π ν ρ → ∃ e ≤ a0, D (rules S L) (H.ext {ρ}) e b (Γ ∪ L.rel ρ π '' Δ)) :
    D (rules S L) H a b Γ := by
  classical
  choose! e he hd using hr
  refine .rule (𝓡 := rules S L) (RI.refl π k ν Δ) (fun p => match p with
    | .inl _ => a0
    | .inr ρ => e ρ) hk ha ho hb ?_ (fun _ => ⟨a0, h0m, h0, ?_⟩) ?_
  · rintro (δ | ρ) h
    · exact h0
    · exact (he ρ h).trans_lt h0
  · rintro (δ | ρ) h
    · exact le_rfl
    · exact he ρ h
  · rintro (δ | ρ) h
    · exact (hl δ.1 δ.2).op (H.le_ext ∅)
    · exact hd ρ h

/-- Case distinction on the last inference, with the reflection rules in the form above. -/
theorem lastInf {H : Op T} {a b : T} {Γ : Set L.F} (h : D (rules S L) H a b Γ) :
    (∃ A i a1, A ∈ Γ ∧ L.dj A ∧ L.J A i ∧ L.kI i ⊆ H.base ∧ L.lv i < a ∧ a1 < a ∧
      D (rules S L) H a1 b (insert (L.cp A i) Γ)) ∨
    (∃ A, A ∈ Γ ∧ ¬ L.dj A ∧ ∀ i, L.J A i → ∃ a1 < a, D (rules S L) (H.ext (L.kI i)) a1 b
      (insert (L.cp A i) Γ)) ∨
    (∃ C a1, L.rk C < b ∧ a1 < a ∧ D (rules S L) H a1 b (insert (L.neg C) Γ) ∧
      D (rules S L) H a1 b (insert C Γ)) ∨
    (∃ C a1, L.Cls true 2 S.Om C ∧ S.Om ≤ b ∧ a1 < a ∧ D (rules S L) H a1 b (Γ ∪ {C}) ∧
      ∀ α, ActO S L C α → ∃ e < a, D (rules S L) (H.ext {α}) e b (Γ ∪ {L.neg (L.rel α S.Om C)})) ∨
    ∃ π k ν Δ a0, OkR S L H π k ν Δ ∧ π ≤ b ∧ a0 ∈ H.base ∧ a0 < a ∧
      (∀ δ ∈ Δ, D (rules S L) H a0 b (Γ ∪ {L.neg δ})) ∧
      ∀ ρ, ActR S H π ν ρ → ∃ e ≤ a0, D (rules S L) (H.ext {ρ}) e b (Γ ∪ L.rel ρ π '' Δ) := by
  cases h with
  | dj A i a1 hk ha hA hd hi hki hl h' h => exact Or.inl ⟨A, i, a1, hA, hd, hi, hki, hl, h', h⟩
  | cj A f hk ha hA hd h' h =>
    exact Or.inr (Or.inl ⟨A, hA, hd, fun i hi => ⟨f i, h' i hi, h i hi⟩⟩)
  | cut C a1 hk ha hr h' h1 h2 => exact Or.inr (Or.inr (Or.inl ⟨C, a1, hr, h', h1, h2⟩))
  | rule r f hk ha ho hp h' hg h =>
    rcases r with C | ⟨π, k, ν, Δ⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨C, f none, ho, hp, h' none trivial, ?_, fun α hα => ?_⟩)))
      · exact (h none trivial).drop (Set.empty_subset _)
      · exact ⟨f (some α), h' (some α) hα, h (some α) hα⟩
    · obtain ⟨a0, h1, h2, h3⟩ := hg trivial
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨π, k, ν, Δ, a0, ho, hp, h1, h2, fun δ hδ => ?_,
        fun ρ hρ => ⟨f (.inr ρ), h3 (.inr ρ) hρ, h (.inr ρ) hρ⟩⟩)))
      exact ((h (.inl ⟨δ, hδ⟩) trivial).drop (Set.empty_subset _)).weaken H.le_refl'
        (h3 (.inl ⟨δ, hδ⟩) trivial) h1 le_rfl subset_rfl
        ((h (.inl ⟨δ, hδ⟩) trivial).drop (Set.empty_subset _)).k

variable (S L) in
/-- `(H_γ, Θ) ⊢^a_b Γ`. -/
abbrev Der (γ : T) (Θ : Set T) (a b : T) (Γ : Set L.F) : Prop := D (rules S L) ((S.H γ).ext Θ) a b Γ
end

/-! ## Finitely many inversions, conjunctions and cuts -/

section Multi
variable {T : Type} [LinearOrder T] {L : Lang T} {𝓡 : Rules L}

/-- Inversion for all formulas in `s`. -/
theorem multiInv (s : Finset L.F) (d : L.F → L.I) (hs : ∀ A ∈ s, ¬ L.dj A ∧ L.J A (d A))
    {H : Op T} {a b : T} {Γ : Set L.F} (h : D 𝓡 H a b Γ) (hk : ∀ A ∈ s, L.k A ⊆ H.base) :
    D 𝓡 (H.ext (⋃ A ∈ s, L.kI (d A))) a b ((Γ \ s) ∪ (fun A => L.cp A (d A)) '' s) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h.op (H.le_ext ∅)
  | @insert A s hA ih =>
    have h1 := ih (fun B hB => hs B (Finset.mem_insert_of_mem hB))
      (fun B hB => hk B (Finset.mem_insert_of_mem hB))
    set X := ⋃ B ∈ s, L.kI (d B)
    set Δ' := (Γ \ s) ∪ (fun A => L.cp A (d A)) '' (s : Set L.F)
    have hAk : L.k A ⊆ (H.ext X).base :=
      (hk A (Finset.mem_insert_self _ _)).trans (Op.base_mono (H.le_ext X))
    have hA' := hs A (Finset.mem_insert_self _ _)
    have h2 := h1.inversion hA'.1 hA'.2 (Γ' := Δ' \ {A}) (by
      intro B hB
      by_cases hBA : B = A
      · exact Or.inl hBA
      · exact Or.inr ⟨hB, hBA⟩) (D.k_insert (fun B hB => h1.k B hB.1) hAk)
    have hop : ((H.ext X).ext (L.kI (d A))) ≤ H.ext (⋃ B ∈ insert A s, L.kI (d B)) := by
      refine Op.le_trans' (H.ext_ext_le _ _) (H.ext_sub ?_)
      rw [Finset.set_biUnion_insert, union_comm]
    refine h2.weaken hop le_rfl (Op.base_mono hop h2.ht) le_rfl ?_ ?_
    · rintro B (rfl | ⟨hB | ⟨C, hC, rfl⟩, hBA⟩)
      · exact Or.inr ⟨A, by simp, rfl⟩
      · refine Or.inl ⟨hB.1, ?_⟩
        simp only [Finset.coe_insert, mem_insert_iff, not_or]
        exact ⟨hBA, hB.2⟩
      · exact Or.inr ⟨C, by simp [Finset.mem_coe.1 hC], rfl⟩
    · rintro B (hB | ⟨C, hC, rfl⟩)
      · exact (h.k B hB.1).trans (Op.base_mono (H.le_ext _))
      · have hC' := Finset.mem_coe.1 hC
        refine D.k_comp (hs C hC').2 ((hk C hC').trans (Op.base_mono (H.le_ext _))) ?_
        exact (subset_biUnion_of_mem (u := fun B => L.kI (d B)) hC').trans (H.sub_ext _)

variable (sc : T → T)

/-- `(⋀)` for all formulas in `s`. -/
theorem multiAll (s : Finset L.F) {b h0 : T} (hsc : ∀ x, x < sc x) (hs : ∀ A ∈ s, ¬ L.dj A) :
    ∀ {H : Op T} {Γ : Set L.F}, (∀ X x, x ∈ H.cl X → sc x ∈ H.cl X) → h0 ∈ H.base →
      (∀ B ∈ Γ, L.k B ⊆ H.base) → (s : Set L.F) ⊆ Γ →
      (∀ d : L.F → L.I, (∀ A ∈ s, L.J A (d A)) →
        D 𝓡 (H.ext (⋃ A ∈ s, L.kI (d A))) h0 b (Γ ∪ (fun A => L.cp A (d A)) '' s)) →
      D 𝓡 H (sc^[s.card] h0) b Γ := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro H Γ hscm h0m hk _ h
    have h1 := h (fun _ => L.i0) (by simp)
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.coe_empty, image_empty,
      union_empty] at h1
    simpa using h1.drop (Set.empty_subset _)
  | @insert A s hA ih =>
    intro H Γ hscm h0m hk hsub h
    have it : ∀ n : ℕ, sc^[n] h0 ∈ H.base := by
      intro n
      induction n with
      | zero => exact h0m
      | succ n ih => rw [Function.iterate_succ_apply']; exact hscm _ _ ih
    have hAΓ : A ∈ Γ := hsub (by simp)
    rw [Finset.card_insert_of_notMem hA, Function.iterate_succ_apply']
    refine .cj A (fun _ => sc^[s.card] h0) hk (hscm _ _ (it _)) hAΓ
      (hs A (Finset.mem_insert_self _ _)) (fun i _ => hsc _) fun i hi => ?_
    have hle := H.le_ext (L.kI i)
    have hk' : ∀ B ∈ insert (L.cp A i) Γ, L.k B ⊆ (H.ext (L.kI i)).base :=
      D.k_insert (fun B hB => (hk B hB).trans (Op.base_mono hle))
        (D.k_comp hi ((hk A hAΓ).trans (Op.base_mono hle)) (H.sub_ext _))
    refine ih (fun B hB => hs B (Finset.mem_insert_of_mem hB)) (fun X x hx => hscm _ x hx)
      (Op.base_mono hle h0m) hk' (fun B hB => Or.inr (hsub (by simp [Finset.mem_coe.1 hB]))) ?_
    intro d hd
    have h1 := h (Function.update d A i) (by
      intro B hB
      rcases Finset.mem_insert.1 hB with rfl | hB'
      · simpa using hi
      · rw [Function.update_of_ne (fun e : B = A => hA (e ▸ hB'))]; exact hd B hB')
    have hop : H.ext (⋃ B ∈ insert A s, L.kI (Function.update d A i B)) ≤
        (H.ext (L.kI i)).ext (⋃ B ∈ s, L.kI (d B)) := by
      refine Op.le_trans' (H.ext_sub ?_) (H.ext_ext_ge _ _)
      refine iUnion₂_subset fun B hB => ?_
      rcases Finset.mem_insert.1 hB with rfl | hB'
      · simp
      · rw [Function.update_of_ne (fun e : B = A => hA (e ▸ hB'))]
        exact (subset_biUnion_of_mem (u := fun B => L.kI (d B)) hB').trans subset_union_right
    refine h1.weaken hop le_rfl (Op.base_mono hop h1.ht) le_rfl ?_ ?_
    · rintro B (hB | ⟨C, hC, rfl⟩)
      · exact Or.inl (Or.inr hB)
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hC) with rfl | hC'
        · exact Or.inl (Or.inl (by simp))
        · refine Or.inr ⟨C, hC', ?_⟩
          simp only
          rw [Function.update_of_ne (fun e : C = A => hA (e ▸ hC'))]
    · rintro B (hB | ⟨C, hC, rfl⟩)
      · exact (hk' B hB).trans (Op.base_mono (Op.le_ext _ _))
      · have hC' := Finset.mem_coe.1 hC
        refine D.k_comp (hd C hC') ?_ ?_
        · exact ((hk C (hsub (by simp [hC']))).trans (Op.base_mono hle)).trans
            (Op.base_mono (Op.le_ext _ _))
        · exact (subset_biUnion_of_mem (u := fun B => L.kI (d B)) hC').trans (Op.sub_ext _ _)

/-- Cuts with all formulas `g δ`, `δ ∈ s`. -/
theorem multiCut (s : Finset L.F) (g : L.F → L.F) {b : T} {H : Op T} {Λ : Set L.F}
    (hsc : ∀ x, x < sc x) (hscm : ∀ x, x ∈ H.base → sc x ∈ H.base) (hr : ∀ δ ∈ s, L.rk (g δ) < b) :
    ∀ {h : T}, (∀ δ ∈ s, D 𝓡 H h b (insert (L.neg (g δ)) Λ)) → D 𝓡 H h b (Λ ∪ g '' s) →
      D 𝓡 H (sc^[s.card] h) b Λ := by
  classical
  induction s using Finset.induction with
  | empty => intro h _ h1; simpa using h1
  | @insert A s hA ih =>
    intro h h0 h1
    rw [Finset.card_insert_of_notMem hA, Function.iterate_succ_apply]
    have hkΛ : ∀ B ∈ Λ, L.k B ⊆ H.base := fun B hB => h1.k B (Or.inl hB)
    have h2 := h0 A (Finset.mem_insert_self _ _)
    have hks : ∀ B ∈ Λ ∪ g '' (s : Set L.F), L.k B ⊆ H.base := by
      rintro B (hB | ⟨C, hC, rfl⟩)
      · exact hkΛ B hB
      · exact h1.k _ (Or.inr ⟨C, by simp [Finset.mem_coe.1 hC], rfl⟩)
    refine ih (fun δ hδ => hr δ (Finset.mem_insert_of_mem hδ))
      (fun δ hδ => (h0 δ (Finset.mem_insert_of_mem hδ)).up (hsc _).le (hscm _ h1.ht) le_rfl) ?_
    refine .cut (g A) h hks (hscm _ h1.ht) (hr A (Finset.mem_insert_self _ _)) (hsc _) ?_ ?_
    · exact h2.sub (insert_subset_insert subset_union_left) (D.k_insert hks (h2.k _ (Or.inl rfl)))
    · refine h1.sub ?_ (D.k_insert hks (h1.k _ (Or.inr ⟨A, by simp, rfl⟩)))
      rintro B (hB | ⟨C, hC, rfl⟩)
      · exact Or.inr (Or.inl hB)
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hC) with rfl | hC
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨C, hC, rfl⟩)
end Multi

/-- Heights of tautologies, and hulls against parameters. -/
structure Link {T : Type} [LinearOrder T] {N : ℕ} (S : Sys T N) (L : RLang T S.Cd) where
  /-- the height of `¬A, A` (in the paper `2 rk(A)`) -/
  tt : L.F → T
  tt_cp : ∀ {A i}, L.J A i → S.ns (tt (L.cp A i)) S.one < tt A
  tt_lv : ∀ {A i}, L.J A i → S.ns (L.lv i) S.one < tt A
  tt_neg : ∀ A, tt (L.neg A) = tt A
  tt_mem : ∀ {γ X A}, L.k A ⊆ (S.H γ).cl X → tt A ∈ (S.H γ).cl X
  tt_reg : ∀ {π A}, S.Reg π → L.rk A < π → tt A < π
  rk_mem : ∀ {γ X A}, L.k A ⊆ (S.H γ).cl X → L.rk A ∈ (S.H γ).cl X
  /-- the same for the operators occurring in derivations -/
  rk_op : ∀ {H : Op T} {C : L.F}, S.A.good H → L.k C ⊆ H.base → L.rk C ∈ H.base
  lv_mem : ∀ {γ X i}, L.kI i ⊆ (S.H γ).cl X → L.lv i ∈ (S.H γ).cl X

section Basic
variable {T : Type} [LinearOrder T] {N : ℕ} {S : Sys T N} {L : RLang T S.Cd} (Q : Link S L)

/-- **Tautology lemma.** -/
theorem taut [WellFoundedLT T] {γ : T} : ∀ (r : T) {Θ : Set T} {b : T} {Γ : Set L.F} (A : L.F),
    L.rk A = r → A ∈ Γ → L.neg A ∈ Γ → (∀ B ∈ Γ, L.k B ⊆ ((S.H γ).ext Θ).base) →
    Der S L γ Θ (Q.tt A) b Γ := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro Θ b Γ A hr hA hnA hk
    -- it suffices to treat `A ≃ ⋁`
    have key : ∀ A : L.F, L.rk A = r → A ∈ Γ → L.neg A ∈ Γ → L.dj A →
        Der S L γ Θ (Q.tt A) b Γ := by
      intro A hr hA hnA hd
      refine .cj (L.neg A) (fun i => max (S.ns (Q.tt (L.cp A i)) S.one) (S.ns (L.lv i) S.one)) hk
        (Q.tt_mem (hk A hA)) hnA (fun h => (L.dj_neg A).1 h hd) (fun i hi => ?_) fun i hi => ?_
      · have hi' := (L.J_neg A i).1 hi
        exact max_lt (Q.tt_cp hi') (Q.tt_lv hi')
      · have hi' := (L.J_neg A i).1 hi
        have hle := Op.le_ext ((S.H γ).ext Θ) (L.kI i)
        have hkA := (hk A hA).trans (Op.base_mono hle)
        have hkI := Op.sub_ext ((S.H γ).ext Θ) (L.kI i)
        have hkc := D.k_comp hi' hkA hkI
        rw [L.cp_neg A i hi']
        have hk' : ∀ B ∈ insert (L.neg (L.cp A i)) Γ, L.k B ⊆ (((S.H γ).ext Θ).ext (L.kI i)).base :=
          D.k_insert (fun B hB => (hk B hB).trans (Op.base_mono hle)) (by rwa [L.k_neg])
        have hm : max (S.ns (Q.tt (L.cp A i)) S.one) (S.ns (L.lv i) S.one) ∈
            (((S.H γ).ext Θ).ext (L.kI i)).base := by
          rcases max_choice (S.ns (Q.tt (L.cp A i)) S.one) (S.ns (L.lv i) S.one) with h | h
          · rw [h]; exact S.ns_mem.2 ⟨Q.tt_mem hkc, S.one_mem _ _⟩
          · rw [h]; exact S.ns_mem.2 ⟨Q.lv_mem hkI, S.one_mem _ _⟩
        refine .dj A i (Q.tt (L.cp A i)) hk' hm (Or.inr hA) hd hi' hkI
          ((S.lt_one _).trans_le (le_max_right _ _)) ((S.lt_one _).trans_le (le_max_left _ _)) ?_
        have hop := Op.ext_ext_le (S.H γ) Θ (L.kI i)
        have hop' := Op.ext_ext_ge (S.H γ) Θ (L.kI i)
        have hk2 := D.k_insert hk' hkc
        exact (ih _ (hr ▸ L.rk_cp A i hi') (Θ := Θ ∪ L.kI i) (L.cp A i) rfl (Or.inl rfl)
          (Or.inr (Or.inl rfl)) fun B hB => (hk2 B hB).trans (Op.base_mono hop)).op hop'
    by_cases hd : L.dj A
    · exact key A hr hA hnA hd
    · rw [← Q.tt_neg]
      exact key (L.neg A) (by rw [L.rk_neg, hr]) hnA (by rwa [L.neg_neg]) ((L.dj_neg A).2 hd)

/-- **Boundedness.** -/
theorem boundedness {H : Op T} {a c β lam : T} {Δ : Set L.F} {C : L.F} (hC : L.Cls false 1 lam C)
    (hβ : β < lam) (h : D (rules S L) H a c Δ) :
    ∀ Γ : Set L.F, a ≤ β → β ∈ H.base → Δ ⊆ insert C Γ → (∀ B ∈ insert C Γ, L.k B ⊆ H.base) →
      D (rules S L) H a c (insert (L.rel β lam C) Γ) := by
  by_cases hlo : L.rk C < lam
  · intro Γ _ _ h1 h2
    rw [L.rel_lo hlo]; exact h.sub h1 h2
  have hhi := not_lt.1 hlo
  have swap : ∀ {Γ Γ' : Set L.F} {X : L.F}, Γ ⊆ insert C Γ' → insert X Γ ⊆ insert C (insert X Γ') := by
    rintro Γ Γ' X h B (rfl | hB)
    · exact Or.inr (Or.inl rfl)
    · exact (h hB).imp id Or.inr
  have kc : ∀ {H : Op T} {Γ : Set L.F}, β ∈ H.base → (∀ B ∈ insert C Γ, L.k B ⊆ H.base) →
      ∀ B ∈ insert (L.rel β lam C) Γ, L.k B ⊆ H.base := fun h1 h2 =>
    D.k_insert (fun B hB => h2 B (Or.inr hB)) ((L.rel_k hC).trans
      (insert_subset_iff.2 ⟨h1, inter_subset_left.trans (h2 C (Or.inl rfl))⟩))
  have k2 : ∀ {H : Op T} {Γ : Set L.F} {X : L.F}, (∀ B ∈ insert C Γ, L.k B ⊆ H.base) → L.k X ⊆ H.base →
      ∀ B ∈ insert C (insert X Γ), L.k B ⊆ H.base := fun h1 h2 =>
    D.k_insert (D.k_insert (fun B hB => h1 B (Or.inr hB)) h2) (h1 C (Or.inl rfl))
  induction h with
  | dj A i a1 hk ha hA hd hi hki hl h' h ih =>
    intro Γ haβ hβm hΓ hk'
    have h1 := ih _ (h'.le.trans haβ) hβm (swap hΓ) (k2 hk' (h.k _ (Or.inl rfl)))
    rw [Set.insert_comm] at h1
    by_cases hAC : A = C
    · subst hAC
      have hlv := hl.trans_le haβ
      refine .dj (L.rel β lam A) i a1 (kc hβm hk') ha (Or.inl rfl) (L.rel_dj.2 hd)
        ((L.rel_J hC hhi i).2 hlv) hki hl h' ?_
      have hcl : L.rk (L.cp A i) < lam := by
        have h2 := L.cls_cj (L.cls_neg hC) (fun h => (L.dj_neg A).1 h hd) ((L.J_neg A i).2 hi)
        have := L.cls_zero h2
        rwa [L.cp_neg A i hi, L.rk_neg] at this
      rw [L.rel_cp hC hhi hlv hβ, L.rel_lo hcl]
      exact h1
    · exact .dj A i a1 (kc hβm hk') ha (Or.inr ((hΓ hA).resolve_left hAC)) hd hi hki hl h' h1
  | cj A f hk ha hA hd h' h ih =>
    intro Γ haβ hβm hΓ hk'
    have hA' : A ≠ C := by
      rintro rfl
      -- a `Σ₁` conjunction has low rank
      have h2 := L.cls_or (L.cls_neg hC) ((L.dj_neg A).2 hd)
      have := L.cls_zero h2
      rw [L.rk_neg] at this; exact hlo this
    refine .cj A f (kc hβm hk') ha (Or.inr ((hΓ hA).resolve_left hA')) hd h' fun i hi => ?_
    rename_i H1 _ _ _
    have hle := Op.base_mono (Op.le_ext H1 (L.kI i))
    rw [Set.insert_comm]
    exact ih i hi _ ((h' i hi).le.trans haβ) (hle hβm) (swap hΓ)
      (k2 (fun B hB => (hk' B hB).trans hle) ((h i hi).k _ (Or.inl rfl)))
  | cut A a1 hk ha hr h' h1 h2 ih1 ih2 =>
    intro Γ haβ hβm hΓ hk'
    refine .cut A a1 (kc hβm hk') ha hr h' ?_ ?_
    · rw [Set.insert_comm]
      exact ih1 _ (h'.le.trans haβ) hβm (swap hΓ) (k2 hk' (h1.k _ (Or.inl rfl)))
    · rw [Set.insert_comm]
      exact ih2 _ (h'.le.trans haβ) hβm (swap hΓ) (k2 hk' (h2.k _ (Or.inl rfl)))
  | rule r f hk ha ho hp h' hg h ih =>
    intro Γ haβ hβm hΓ hk'
    refine .rule r f (kc hβm hk') ha ho hp h' hg fun p hq => ?_
    rename_i H1 _ _ _
    have hle := Op.base_mono (Op.le_ext H1 ((rules S L).pk r p))
    rw [Set.insert_union]
    refine ih p hq _ ((h' p hq).le.trans haβ) (hle hβm) ?_ ?_
    · rintro B (hB | hB)
      · exact (hΓ hB).imp id Or.inl
      · exact Or.inr (Or.inr hB)
    · rintro B (rfl | hB | hB)
      · exact (hk' _ (Or.inl rfl)).trans hle
      · exact (hk' _ (Or.inr hB)).trans hle
      · exact (h p hq).k _ (Or.inr hB)

/-- **Persistency**, for a set of `Σ₁(λ)` sentences at once. -/
theorem persistency {H : Op T} {a c κ lam : T} {Δ Γ₀ : Set L.F} (hC : ∀ C ∈ Γ₀, L.Cls false 1 lam C)
    (hκ : κ < lam) (h : D (rules S L) H a c Δ) :
    ∀ Γ : Set L.F, Γ₀ ⊆ Γ → Δ ⊆ Γ ∪ L.rel κ lam '' Γ₀ → (∀ B ∈ Γ, L.k B ⊆ H.base) →
      D (rules S L) H a c Γ := by
  have swap : ∀ {Δ Γ : Set L.F} {X : L.F}, Δ ⊆ Γ ∪ L.rel κ lam '' Γ₀ →
      insert X Δ ⊆ insert X Γ ∪ L.rel κ lam '' Γ₀ := by
    rintro Δ Γ X h B (rfl | hB)
    · exact Or.inl (Or.inl rfl)
    · exact (h hB).imp Or.inr id
  induction h with
  | dj A i a1 hk ha hA hd hi hki hl h' h ih =>
    intro Γ h0 hΓ hk'
    have h1 := ih _ (h0.trans (subset_insert (L.cp A i) _)) (swap hΓ)
      (D.k_insert hk' (h.k _ (Or.inl rfl)))
    by_cases hAΓ : A ∈ Γ
    · exact .dj A i a1 hk' ha hAΓ hd hi hki hl h' h1
    · obtain ⟨C, hC0, rfl⟩ := (hΓ hA).resolve_left hAΓ
      have hC1 := hC C hC0
      by_cases hlo : L.rk C < lam
      · exact absurd (by rw [L.rel_lo hlo]; exact h0 hC0) hAΓ
      have hhi := not_lt.1 hlo
      have hd' := L.rel_dj.1 hd
      have hlv := (L.rel_J hC1 hhi i).1 hi
      have hi' := (L.J_hi hC1 hhi i).2 (hlv.trans hκ)
      have hcl : L.rk (L.cp C i) < lam := by
        have h2 := L.cls_cj (L.cls_neg hC1) (fun h => (L.dj_neg C).1 h hd') ((L.J_neg C i).2 hi')
        have := L.cls_zero h2
        rwa [L.cp_neg C i hi', L.rk_neg] at this
      refine .dj C i a1 hk' ha (h0 hC0) hd' hi' hki hl h' ?_
      rwa [L.rel_cp hC1 hhi hlv hκ, L.rel_lo hcl] at h1
  | cj A f hk ha hA hd h' h ih =>
    intro Γ h0 hΓ hk'
    have hAΓ : A ∈ Γ := by
      rcases hΓ hA with h1 | ⟨C, hC0, rfl⟩
      · exact h1
      · have hC1 := hC C hC0
        have h2 := L.cls_or (L.cls_neg hC1) ((L.dj_neg C).2 fun h => hd (L.rel_dj.2 h))
        have := L.cls_zero h2
        rw [L.rk_neg] at this
        rw [L.rel_lo this]; exact h0 hC0
    refine .cj A f hk' ha hAΓ hd h' fun i hi => ?_
    rename_i H1 _ _ _
    have hle := Op.base_mono (Op.le_ext H1 (L.kI i))
    exact ih i hi _ (h0.trans (subset_insert _ _)) (swap hΓ)
      (D.k_insert (fun B hB => (hk' B hB).trans hle) ((h i hi).k _ (Or.inl rfl)))
  | cut A a1 hk ha hr h' h1 h2 ih1 ih2 =>
    intro Γ h0 hΓ hk'
    exact .cut A a1 hk' ha hr h'
      (ih1 _ (h0.trans (subset_insert _ _)) (swap hΓ) (D.k_insert hk' (h1.k _ (Or.inl rfl))))
      (ih2 _ (h0.trans (subset_insert _ _)) (swap hΓ) (D.k_insert hk' (h2.k _ (Or.inl rfl))))
  | rule r f hk ha ho hp h' hg h ih =>
    intro Γ h0 hΓ hk'
    refine .rule r f hk' ha ho hp h' hg fun p hq => ?_
    rename_i H1 _ _ _
    have hle := Op.base_mono (Op.le_ext H1 ((rules S L).pk r p))
    refine ih p hq _ (h0.trans subset_union_left) ?_ ?_
    · rintro B (hB | hB)
      · exact (hΓ hB).imp Or.inl id
      · exact Or.inl (Or.inr hB)
    · rintro B (hB | hB)
      · exact (hk' _ hB).trans hle
      · exact (h p hq).k _ (Or.inr hB)
end Basic
end ROCF.Upper
