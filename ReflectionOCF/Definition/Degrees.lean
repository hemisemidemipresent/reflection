import ReflectionOCF.Definition.Reflection

/-!
# Reflection degrees as hereditary base-`Λ` expressions

`Dg C`: formal sums `Λ^{y₁}c₁ + ⋯ + Λ^{y_m}c_m` with `y_j : Dg C`, `c_j : C`. `sn x y c` is `x + Λ^y·c`.

A degree `ξ` at level `k` says what a `Π_k`-reflecting ordinal reflects on. `Rd ξ p y c`: `p + Λ^y·c` arises from a beginning `p + Λ^y·c'` of
`ξ` by lowering the last coefficient. `Lt N ν k ξ`, "`(ν_k, …, ν_{N-1}) < ξ`": `ν_k = p + Λ^y·c` with `Rd ξ p y c`, and
`(ν_{k+1}, …) < y` or `ν_{k+1} = … = 0`. `ξ ≼ ζ`: everything below `ξ` is below `ζ`.

No normal forms and no comparison of degrees are needed. With values `x + Λ^y·c` in the ordinals, `val_lt` says that `ν_k` is smaller than `ξ`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Own
set_option linter.unusedVariables false

inductive Dg (C : Type*) : Type _
  | nil
  | sn (x y : Dg C) (c : C)
namespace Dg
variable {C D : Type*}
def map (f : C → D) : Dg C → Dg D
  | nil => nil
  | sn x y c => sn (x.map f) (y.map f) (f c)
/-- Coefficients. -/
def cf : Dg C → Set C
  | nil => ∅
  | sn x y c => x.cf ∪ y.cf ∪ {c}
theorem cf_map (f : C → D) : ∀ x : Dg C, (x.map f).cf = f '' x.cf
  | nil => (image_empty f).symm
  | sn x y c => by simp only [map, cf, cf_map f x, cf_map f y, image_union, image_singleton]
theorem cf_fin : ∀ x : Dg C, x.cf.Finite
  | nil => finite_empty
  | sn x y c => (cf_fin x |>.union (cf_fin y)).union (finite_singleton c)
theorem map_inj {f : C → D} (hf : Function.Injective f) : Function.Injective (map f) := by
  intro x
  induction x with
  | nil => intro y h; cases y with | nil => rfl | sn _ _ _ => cases h
  | sn x y c h1 h2 =>
    intro z h
    cases z with
    | nil => cases h
    | sn x' y' c' => injection h with a b c; rw [h1 a, h2 b, hf c]
/-- `x + Λ^y·c`, as an ordinal. -/
def val (Λ : Ordinal.{0}) : Dg Ordinal.{0} → Ordinal.{0}
  | nil => 0
  | sn x y c => x.val Λ + Λ ^ y.val Λ * c

variable [LinearOrder C] [LinearOrder D]
def Rd : Dg C → Dg C → Dg C → C → Prop
  | nil, _, _, _ => False
  | sn x y c, p, y', c' => x.Rd p y' c' ∨ (p = x ∧ y' = y ∧ c' < c)
theorem Rd.map {f : C → D} (hf : StrictMono f) : ∀ {x p y : Dg C} {c : C}, Rd x p y c → Rd (x.map f) (p.map f) (y.map f) (f c)
  | nil, _, _, _, h => h
  | sn x y c, _, _, _, h => by
    rcases h with h | ⟨rfl, rfl, h⟩
    exacts [Or.inl (Rd.map hf h), Or.inr ⟨rfl, rfl, hf h⟩]
/-- Coefficients of `p + Λ^y·c` are bounded by those of `ξ`. -/
theorem Rd.cf : ∀ {x p y : Dg C} {c : C}, Rd x p y c → p.cf ⊆ x.cf ∧ y.cf ⊆ x.cf ∧ ∃ d ∈ x.cf, c < d
  | nil, _, _, _, h => absurd h id
  | sn x y c, _, _, _, h => by
    rcases h with h | ⟨rfl, rfl, h⟩
    · obtain ⟨h1, h2, d, h3, h4⟩ := Rd.cf h
      exact ⟨fun z hz => Or.inl (Or.inl (h1 hz)), fun z hz => Or.inl (Or.inl (h2 hz)), d, Or.inl (Or.inl h3), h4⟩
    · exact ⟨fun z hz => Or.inl (Or.inl hz), fun z hz => Or.inl (Or.inr hz), c, Or.inr rfl, h⟩
def Le (x y : Dg C) : Prop := ∀ p z c, x.Rd p z c → y.Rd p z c
instance : Preorder (Dg C) where
  le := Le
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ h1 := h' _ _ _ (h _ _ _ h1)
theorem nil_le (x : Dg C) : nil ≤ x := fun _ _ _ h => absurd h id
theorem le_sn (x y : Dg C) (c : C) : x ≤ sn x y c := fun _ _ _ h => Or.inl h
theorem sn_mono (x y : Dg C) {c d : C} (h : c ≤ d) : sn x y c ≤ sn x y d := fun _ _ _ h' =>
  h'.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.trans_le h⟩

/-- `(ν_k, …, ν_{N-1}) < ξ`. -/
inductive Lt (N : ℕ) (ν : ℕ → Dg C) : ℕ → Dg C → Prop
  | mk {k ξ p y c} : ξ.Rd p y c → ν k = sn p y c → Lt N ν (k + 1) y → Lt N ν k ξ
  | fin {k ξ p y c} : ξ.Rd p y c → ν k = sn p y c → (∀ i, k < i → i < N → ν i = nil) → Lt N ν k ξ
variable {N : ℕ} {ν μ : ℕ → Dg C} {k : ℕ} {x y ξ : Dg C} {a b : C}
theorem Lt.mono (h : Lt N ν k x) (hx : x ≤ y) : Lt N ν k y := by
  cases h with
  | mk h1 h2 h3 => exact .mk (hx _ _ _ h1) h2 h3
  | fin h1 h2 h3 => exact .fin (hx _ _ _ h1) h2 h3
theorem Lt.ne (h : Lt N ν k nil) : False := by cases h <;> assumption
theorem Lt.congr (h : Lt N ν k x) (hν : ∀ i, k ≤ i → i < N → ν i = μ i) (hk : k < N) : Lt N μ k x := by
  induction h with
  | @mk k ξ p y c h1 h2 h3 ih =>
    rcases Nat.lt_or_ge (k + 1) N with h | h
    · exact .mk h1 ((hν k le_rfl hk).symm.trans h2) (ih (fun i hi => hν i (by omega)) h)
    · exact .fin h1 ((hν k le_rfl hk).symm.trans h2) fun i hi hi' => by omega
  | fin h1 h2 h3 => exact .fin h1 ((hν _ le_rfl hk).symm.trans h2) fun i hi hi' => (hν i hi.le hi').symm.trans (h3 i hi hi')
theorem Lt.congr' (h : Lt N ν k x) (hν : ∀ i, k ≤ i → ν i = μ i) : Lt N μ k x := by
  induction h with
  | mk h1 h2 h3 ih => exact .mk h1 ((hν _ le_rfl).symm.trans h2) (ih fun i hi => hν i (by omega))
  | fin h1 h2 h3 => exact .fin h1 ((hν _ le_rfl).symm.trans h2) fun i hi hi' => (hν i hi.le).symm.trans (h3 i hi hi')
theorem Lt.sn (hab : a < b) (h : ν k = sn x y a) (h1 : Lt N ν (k + 1) y ∨ ∀ i, k < i → i < N → ν i = nil) : Lt N ν k (sn x y b) :=
  h1.elim (.mk (Or.inr ⟨rfl, rfl, hab⟩) h) (.fin (Or.inr ⟨rfl, rfl, hab⟩) h)
theorem Lt.map {f : C → D} (hf : StrictMono f) (h : Lt N ν k x) : Lt N (fun i => (ν i).map f) k (x.map f) := by
  induction h with
  | mk h1 h2 _ ih => exact .mk (h1.map hf) (by rw [h2]; rfl) ih
  | fin h1 h2 h3 => exact .fin (h1.map hf) (by rw [h2]; rfl) fun i hi hi' => by rw [h3 i hi hi']; rfl
/-- Coefficients of `ν` are bounded by coefficients of `ξ`. -/
theorem Lt.cf (h : Lt N ν k x) : ∀ i, k ≤ i → i < N → ∀ c ∈ (ν i).cf, ∃ d ∈ x.cf, c ≤ d := by
  have key : ∀ {k : ℕ} {ξ p y : Dg C} {c : C}, ξ.Rd p y c → ν k = Dg.sn p y c → ∀ d ∈ (ν k).cf, ∃ e ∈ ξ.cf, d ≤ e := by
    intro k ξ p y c h1 h2 d hd
    obtain ⟨h3, h4, e, h5, h6⟩ := h1.cf
    rw [h2] at hd
    rcases hd with (hd | hd) | rfl
    exacts [⟨d, h3 hd, le_rfl⟩, ⟨d, h4 hd, le_rfl⟩, ⟨e, h5, h6.le⟩]
  induction h with
  | @mk k ξ p y c h1 h2 h3 ih =>
    intro i hi hi' d hd
    rcases hi.eq_or_lt with rfl | hi
    · exact key h1 h2 d hd
    · obtain ⟨e, h4, h5⟩ := ih i hi hi' d hd
      exact ⟨e, h1.cf.2.1 h4, h5⟩
  | fin h1 h2 h3 =>
    intro i hi hi' d hd
    rcases hi.eq_or_lt with rfl | hi
    · exact key h1 h2 d hd
    · rw [h3 i hi hi'] at hd; exact absurd hd id
end Dg

/-- **Smaller degrees have smaller values** in `Ord`, for the reading `x + Λ^y·c` of `sn x y c`. -/
theorem Dg.Rd.val {Λ : Ordinal.{0}} (hΛ : 0 < Λ) : ∀ {x p y : Dg Ordinal.{0}} {c : Ordinal.{0}}, x.Rd p y c → (sn p y c).val Λ < x.val Λ
  | nil, _, _, _, h => absurd h id
  | sn x y c, _, _, _, h => by
    rcases h with h | ⟨rfl, rfl, h⟩
    · exact (Dg.Rd.val hΛ h).trans_le (le_add_right _ _)
    · exact (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_left (opow_pos _ hΛ)).2 h)
theorem Dg.val_lt {Λ : Ordinal.{0}} (hΛ : 0 < Λ) {N k : ℕ} {ν : ℕ → Dg Ordinal.{0}} {ξ : Dg Ordinal.{0}} (h : Lt N ν k ξ) :
    (ν k).val Λ < ξ.val Λ := by
  cases h with
  | mk h1 h2 _ => rw [h2]; exact h1.val hΛ
  | fin h1 h2 _ => rw [h2]; exact h1.val hΛ

/-! ## Codes, used only to order the sequences `ν` -/

/-- An injective pairing. -/
def pr (a b : Ordinal.{0}) : Ordinal.{0} := (a + b) * (a + b) + a
theorem pr_inj {a b c d : Ordinal.{0}} (h : pr a b = pr c d) : a = c ∧ b = d := by
  have key : ∀ {a b c d : Ordinal.{0}}, a + b < c + d → pr a b < pr c d := by
    intro a b c d h
    have h1 := Order.succ_le_of_lt h
    set s := a + b
    calc pr a b = s * s + a := rfl
      _ ≤ s * s + s := (add_le_add_iff_left _).2 (le_add_right a b)
      _ < s * s + Order.succ s := (add_lt_add_iff_left _).2 (Order.lt_succ s)
      _ ≤ Order.succ s * s + Order.succ s := add_le_add_right (mul_le_mul_right' (Order.le_succ s) s) _
      _ = Order.succ s * Order.succ s := (mul_succ _ _).symm
      _ ≤ (c + d) * (c + d) := mul_le_mul' h1 h1
      _ ≤ pr c d := le_add_right _ _
  rcases lt_trichotomy (a + b) (c + d) with h1 | h1 | h1
  · exact absurd h (key h1).ne
  · unfold pr at h; rw [h1] at h
    have := (add_right_inj _).1 h
    subst this; exact ⟨rfl, (add_right_inj _).1 h1⟩
  · exact absurd h (key h1).ne'
/-- Code of a degree and of `(ν_2, …, ν_{n+1})`. -/
def cd : Dg Ordinal.{0} → Ordinal.{0}
  | .nil => 0
  | .sn x y c => pr (pr (cd x) (cd y)) c + 1
theorem cd_inj : ∀ {x y : Dg Ordinal.{0}}, cd x = cd y → x = y := by
  intro x
  induction x with
  | nil => intro y h; cases y with | nil => rfl | sn _ _ _ => exact absurd h.symm (Ordinal.succ_ne_zero _)
  | sn x y c h1 h2 =>
    intro z h
    cases z with
    | nil => exact absurd h (Ordinal.succ_ne_zero _)
    | sn x' y' c' =>
      obtain ⟨h3, h4⟩ := pr_inj (Order.succ_injective (show Order.succ _ = Order.succ _ from h))
      obtain ⟨h5, h6⟩ := pr_inj h3
      rw [h1 h5, h2 h6, h4]
def sq : ℕ → (ℕ → Dg Ordinal.{0}) → Ordinal.{0}
  | 0, _ => 0
  | n + 1, ν => pr (sq n ν) (cd (ν (n + 2)))
theorem sq_inj {ν μ : ℕ → Dg Ordinal.{0}} : ∀ {n : ℕ}, sq n ν = sq n μ → ∀ i, 2 ≤ i → i < n + 2 → ν i = μ i
  | 0, _, i, h, h' => by omega
  | n + 1, h, i, h1, h2 => by
    obtain ⟨h3, h4⟩ := pr_inj h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h5 | rfl
    exacts [sq_inj h3 i h1 h5, cd_inj h4]
theorem sq_congr {ν μ : ℕ → Dg Ordinal.{0}} : ∀ {n : ℕ}, (∀ i, 2 ≤ i → i < n + 2 → ν i = μ i) → sq n ν = sq n μ
  | 0, _ => rfl
  | n + 1, h => by rw [sq, sq, sq_congr fun i h1 h2 => h i h1 (by omega), h (n + 2) (by omega) (by omega)]
theorem sq_nil : ∀ n : ℕ, sq n (fun _ => Dg.nil) = 0
  | 0 => rfl
  | n + 1 => by rw [sq, sq_nil n]; simp [cd, pr]
end ROCF.Own
