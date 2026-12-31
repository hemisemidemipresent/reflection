import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Ordinals below `ε_{T+1}` in base `T`

`G T X α`: all coefficients in the hereditary base-`T` normal form of `α` are in `X` (the closure `G(X)` of the paper). `lx T α`: the last exponent.
`dec`: if `α' < α`, then `α' = ρ + q` with `q < T^γ` and `ρ + T^γ ≤ α`, where `ρ + T^γ` is built from the coefficients of `α'` only (and their successors).
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive G (T : Ordinal.{0}) (X : Set Ordinal.{0}) : Ordinal.{0} → Prop
  | zero : G T X 0
  | step {a b c : Ordinal.{0}} : G T X a → b ∈ X → 0 < b → b < T → G T X c → c < T ^ a → G T X (T ^ a * b + c)
/-- The last exponent in base `T`. -/
def lx (T α : Ordinal.{0}) : Ordinal.{0} := sInf {γ | ¬ T ^ Order.succ γ ∣ α}

variable {T : Ordinal.{0}} {X Y : Set Ordinal.{0}} {a b c a' b' c' α α' : Ordinal.{0}}
theorem G.mono (h : G T X α) (hX : ∀ x ∈ X, x < T → x ∈ Y) : G T Y α := by
  induction h with
  | zero => exact .zero
  | step _ h1 h2 h3 _ h4 i1 i2 => exact .step i1 (hX _ h1 h3) h2 h3 i2 h4

section
variable (hT : 1 < T)
include hT
theorem Tpos (a : Ordinal.{0}) : 0 < T ^ a := opow_pos a (zero_lt_one.trans hT)
theorem lt_succ_pow (hb : b < T) (hc : c < T ^ a) : T ^ a * b + c < T ^ Order.succ a := by
  rw [opow_succ]
  calc T ^ a * b + c < T ^ a * b + T ^ a := (add_lt_add_iff_left _).2 hc
    _ = T ^ a * Order.succ b := (mul_succ _ _).symm
    _ ≤ T ^ a * T := mul_le_mul_left' (Order.succ_le_of_lt hb) _
theorem log_step (h0 : 0 < b) (hb : b < T) (hc : c < T ^ a) : log T (T ^ a * b + c) = a := by
  rw [log_opow_mul_add hT h0.ne' hc, log_eq_zero hb, add_zero]
theorem le_step (h0 : 0 < b) : T ^ a ≤ T ^ a * b + c := (le_mul_left _ h0).trans (le_add_right _ _)
theorem step_inj (h0 : 0 < b) (hb : b < T) (hc : c < T ^ a) (h0' : 0 < b') (hb' : b' < T) (hc' : c' < T ^ a') (h : T ^ a * b + c = T ^ a' * b' + c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have e1 : a = a' := by rw [← log_step hT h0 hb hc, h, log_step hT h0' hb' hc']
  subst e1
  have hp := (Tpos hT a).ne'
  have e2 : b = b' := by
    have := congrArg (· / T ^ a) h
    simpa only [mul_add_div _ hp, div_eq_zero_of_lt hc, div_eq_zero_of_lt hc', add_zero] using this
  subst e2
  exact ⟨rfl, rfl, (add_right_inj _).1 h⟩
theorem G.inv (h : G T X α) (h0 : 0 < b) (hb : b < T) (hc : c < T ^ a) (e : α = T ^ a * b + c) : G T X a ∧ b ∈ X ∧ G T X c := by
  cases h with
  | zero => exact absurd e ((Tpos hT a).trans_le (le_step hT h0)).ne
  | step g1 g2 g3 g4 g5 g6 =>
    obtain ⟨rfl, rfl, rfl⟩ := step_inj hT g3 g4 g6 h0 hb hc e
    exact ⟨g1, g2, g5⟩
theorem G.inter (h : G T X α) (h' : G T Y α) : G T (X ∩ Y) α := by
  induction h with
  | zero => exact .zero
  | step _ h1 h2 h3 _ h4 i1 i2 =>
    obtain ⟨g1, g2, g3⟩ := h'.inv hT h2 h3 h4 rfl
    exact .step (i1 g1) ⟨h1, g2⟩ h2 h3 (i2 g3) h4
/-- There are no fixed points of `T^x` below `ε_{T+1}`. -/
theorem G.lt_pow (h : G T X α) : α < T ^ α := by
  induction h with
  | zero => rw [opow_zero]; exact zero_lt_one
  | step _ h1 h2 h3 _ h4 i1 i2 =>
    refine (lt_succ_pow hT h3 h4).trans_le (opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt ?_))
    exact i1.trans_le (le_step hT h2)
/-! ### Comparison -/
theorem step_lt_exp (hb : b < T) (hc : c < T ^ a) (h0' : 0 < b') (h : a < a') : T ^ a * b + c < T ^ a' * b' + c' :=
  (lt_succ_pow hT hb hc).trans_le ((opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt h)).trans (le_step hT h0'))
omit hT in
theorem step_lt_cf (hc : c < T ^ a) (h : b < b') : T ^ a * b + c < T ^ a * b' + c' := by
  calc T ^ a * b + c < T ^ a * b + T ^ a := (add_lt_add_iff_left _).2 hc
    _ = T ^ a * Order.succ b := (mul_succ _ _).symm
    _ ≤ T ^ a * b' := mul_le_mul_left' (Order.succ_le_of_lt h) _
    _ ≤ _ := le_add_right _ _
/-- The three ways to be smaller. -/
theorem step_lt (h0 : 0 < b) (hb : b < T) (hc : c < T ^ a) (h0' : 0 < b') (hb' : b' < T) (hc' : c' < T ^ a') :
    T ^ a * b + c < T ^ a' * b' + c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c < c') := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · exact Or.inl h1
    · rcases lt_trichotomy b b' with h2 | rfl | h2
      · exact Or.inr ⟨rfl, Or.inl h2⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, (add_lt_add_iff_left _).1 h⟩⟩
      · exact absurd h (step_lt_cf hc' h2).not_lt
    · exact absurd h (step_lt_exp hT hb' hc' h0 h1).not_lt
  · rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    exacts [step_lt_exp hT hb hc h0' h, step_lt_cf hc h, (add_lt_add_iff_left _).2 h]

/-! ### The last exponent -/
theorem not_dvd_log (h : α ≠ 0) : ¬ T ^ Order.succ (log T α) ∣ α := fun h1 =>
  absurd (le_of_dvd h h1) (not_le.2 (lt_opow_succ_log_self hT α))
theorem lx_le_log (h : α ≠ 0) : lx T α ≤ log T α := csInf_le' (not_dvd_log hT h)
theorem lx_lt (h : c ≠ 0) (hc : c < T ^ a) : lx T c < a :=
  (lx_le_log hT h).trans_lt ((lt_opow_iff_log_lt hT h).1 hc)
theorem lx_spec (h : α ≠ 0) : ¬ T ^ Order.succ (lx T α) ∣ α := csInf_mem (s := {γ | ¬ T ^ Order.succ γ ∣ α}) ⟨_, not_dvd_log hT h⟩
omit hT in
theorem dvd_of_lt_lx {γ : Ordinal.{0}} (h : γ < lx T α) : T ^ Order.succ γ ∣ α := not_not.1 (notMem_of_lt_csInf' (s := {γ | ¬ T ^ Order.succ γ ∣ α}) h)
theorem lx_mul (h0 : 0 < b) (hb : b < T) : lx T (T ^ a * b) = a := by
  have hn : T ^ a * b ≠ 0 := (mul_pos (Tpos hT a) h0).ne'
  refine le_antisymm ?_ (not_lt.1 fun h => lx_spec hT hn (Dvd.dvd.mul_right (opow_dvd_opow T (Order.succ_le_of_lt h)) _))
  have := log_step hT (c := 0) h0 hb (Tpos hT a)
  rw [add_zero] at this
  exact (lx_le_log hT hn).trans this.le
theorem lx_pow : lx T (T ^ a) = a := by have := lx_mul hT (a := a) zero_lt_one hT; rwa [mul_one] at this
omit hT in
theorem lx_zero : lx T 0 = 0 := by
  simp only [lx, dvd_zero, not_true_eq_false, setOf_false, Ordinal.sInf_empty]
theorem lx_add (h : c ≠ 0) (hc : c < T ^ a) : lx T (T ^ a * b + c) = lx T c := by
  have hl := lx_lt hT h hc
  have key : ∀ {γ}, γ < a → (T ^ Order.succ γ ∣ T ^ a * b + c ↔ T ^ Order.succ γ ∣ c) := fun {γ} hγ =>
    dvd_add_iff (Dvd.dvd.mul_right (opow_dvd_opow T (Order.succ_le_of_lt hγ)) _)
  refine le_antisymm (csInf_le' (s := {γ | ¬ T ^ Order.succ γ ∣ T ^ a * b + c}) fun h1 => lx_spec hT h ((key hl).1 h1)) (not_lt.1 fun h1 => ?_)
  exact lx_spec hT (α := T ^ a * b + c) (fun e => h (add_eq_zero_iff.1 e).2) ((key (h1.trans hl)).2 (dvd_of_lt_lx h1))
theorem G.lx (h : G T X α) : G T X (lx T α) := by
  induction h with
  | zero => rw [lx_zero]; exact .zero
  | @step a b c h h1 h2 h3 _ h4 i1 i2 =>
    rcases eq_or_ne c 0 with rfl | h5
    · rw [add_zero, lx_mul hT h2 h3]; exact h
    · rw [lx_add hT h5 h4]; exact i2
theorem G.lx_lt (h : G T X α) (h0 : α ≠ 0) : ROCF.Single.lx T α < α := by
  cases h with
  | zero => exact absurd rfl h0
  | @step a b c h h1 h2 h3 h4 h5 =>
    refine lt_of_le_of_lt ?_ (h.lt_pow hT |>.trans_le (le_step hT h2))
    exact (lx_le_log hT h0).trans (log_step hT h2 h3 h5).le
end

/-- `X` contains `1` and successors. -/
def SuccCl (T : Ordinal.{0}) (X : Set Ordinal.{0}) : Prop := 1 ∈ X ∧ ∀ x ∈ X, x < T → Order.succ x ∈ X
def LowCl (X : Set Ordinal.{0}) : Prop := ∀ x ∈ X, ∀ y ≤ x, 0 < y → y ∈ X
theorem G.one_mem (hX : LowCl X) (h : G T X α) (h0 : α ≠ 0) : 1 ∈ X := by
  cases h with
  | zero => exact absurd rfl h0
  | step h h1 h2 h3 h4 h5 => exact hX _ h1 _ (Order.one_le_iff_pos.2 h2) zero_lt_one
/-- **The first difference.** -/
theorem dec (hT : 1 < T) (hl : IsLimit T) {U U' : Set Ordinal.{0}} (h : G T U α) : ∀ {α'}, G T U' α' → α' < α → ∃ ρ γ q, α' = ρ + q ∧ q < T ^ γ ∧ ρ + T ^ γ ≤ α ∧
    lx T (ρ + T ^ γ) = γ ∧ (q ≠ 0 → lx T α' < γ) ∧ (∀ X, G T X α' → G T X ρ) ∧ (∀ X, SuccCl T X → G T X α' → G T X (ρ + T ^ γ)) ∧
    ∀ X, LowCl X → G T X α → G T X ρ ∧ G T X (ρ + T ^ γ) := by
  have p1 : ∀ {X : Set Ordinal.{0}} {γ}, 1 ∈ X → G T X γ → G T X (T ^ γ) := fun {X γ} h1 h => by
    have := G.step h h1 zero_lt_one hT .zero (Tpos hT γ); rwa [mul_one, add_zero] at this
  induction h with
  | zero => exact fun _ h => absurd h (Ordinal.not_lt_zero _)
  | @step a b c ga hb h0 hbT gc hc i1 i2 =>
    intro α' h' hlt
    have h00 : T ^ a * b + c ≠ 0 := ((Tpos hT a).trans_le (le_step hT h0)).ne'
    cases h' with
    | zero =>
      refine ⟨0, 0, 0, (add_zero 0).symm, Tpos hT _, ?_, ?_, fun h => absurd rfl h, fun X _ => .zero, fun X hX _ => ?_, fun X hX h => ⟨.zero, ?_⟩⟩
      · rw [zero_add, opow_zero]; exact Ordinal.one_le_iff_ne_zero.2 h00
      · rw [zero_add, lx_pow hT]
      · rw [zero_add]; exact p1 hX.1 .zero
      · rw [zero_add]; exact p1 (h.one_mem hX h00) .zero
    | @step a' b' c' ga' hb' h0' hbT' gc' hc' =>
      rcases (step_lt hT h0' hbT' hc' h0 hbT hc).1 hlt with h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩
      · obtain ⟨ρ1, γ1, q1, e, k1, k2, k3, k4, k5, k6, k7⟩ := i1 ga' h1
        have k8 : a' < ρ1 + T ^ γ1 := by rw [e]; exact (add_lt_add_iff_left _).2 k1
        refine ⟨0, ρ1 + T ^ γ1, _, (zero_add _).symm, ?_, ?_, ?_, fun h => ?_, fun X _ => .zero, fun X hX h => ?_, fun X hX h => ⟨.zero, ?_⟩⟩
        · exact (lt_succ_pow hT hbT' hc').trans_le (opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt k8))
        · rw [zero_add]; exact (opow_le_opow_right (zero_lt_one.trans hT) k2).trans (le_step hT h0)
        · rw [zero_add, lx_pow hT]
        · refine lt_of_le_of_lt ?_ k8
          exact (lx_le_log hT h).trans (log_step hT h0' hbT' hc').le
        · rw [zero_add]; exact p1 hX.1 (k6 X hX (h.inv hT h0' hbT' hc' rfl).1)
        · rw [zero_add]; exact p1 (h.one_mem hX h00) (k7 X hX (h.inv hT h0 hbT hc rfl).1).2
      · have e : T ^ a' * b' + T ^ a' = T ^ a' * Order.succ b' := (mul_succ _ _).symm
        have hs : Order.succ b' < T := hl.succ_lt hbT'
        have g : ∀ {X : Set Ordinal.{0}} {d}, G T X a' → d ∈ X → 0 < d → d < T → G T X (T ^ a' * d) := fun h1 h2 h3 h4 => by
          have := G.step h1 h2 h3 h4 .zero (Tpos hT _); rwa [add_zero] at this
        refine ⟨T ^ a' * b', a', c', rfl, hc', ?_, ?_, fun h => ?_, fun X h => ?_, fun X hX h => ?_, fun X hX h => ?_⟩
        · rw [e]; exact (mul_le_mul_left' (Order.succ_le_of_lt h1) _).trans (le_add_right _ _)
        · rw [e]; exact lx_mul hT (Ordinal.succ_pos _) hs
        · rw [lx_add hT h hc']; exact ROCF.Single.lx_lt hT h hc'
        · obtain ⟨g1, g2, _⟩ := h.inv hT h0' hbT' hc' rfl; exact g g1 g2 h0' hbT'
        · obtain ⟨g1, g2, _⟩ := h.inv hT h0' hbT' hc' rfl; rw [e]; exact g g1 (hX.2 _ g2 hbT') (Ordinal.succ_pos _) hs
        · obtain ⟨g1, g2, _⟩ := h.inv hT h0 hbT hc rfl
          rw [e]; exact ⟨g g1 (hX _ g2 _ h1.le h0') h0' hbT', g g1 (hX _ g2 _ (Order.succ_le_of_lt h1) (Ordinal.succ_pos _)) (Ordinal.succ_pos _) hs⟩
      · obtain ⟨ρ1, γ1, q1, e, k1, k2, k3, k4, k5, k6, k7⟩ := i2 gc' h1
        have l1 := k2.trans_lt hc
        have l2 : ρ1 < T ^ a' := (le_add_right _ _).trans_lt l1
        have n1 : ρ1 + T ^ γ1 ≠ 0 := ((Tpos hT γ1).trans_le (le_add_left _ _)).ne'
        refine ⟨T ^ a' * b' + ρ1, γ1, q1, by rw [add_assoc, ← e], k1, ?_, ?_, fun h => ?_, fun X h => ?_, fun X hX h => ?_, fun X hX h => ?_⟩
        · rw [add_assoc]; exact (add_le_add_iff_left _).2 k2
        · rw [add_assoc, lx_add hT n1 l1, k3]
        · have : c' ≠ 0 := by rintro rfl; exact h (add_eq_zero_iff.1 e.symm).2
          rw [lx_add hT this hc']; exact k4 h
        · obtain ⟨g1, g2, g3⟩ := h.inv hT h0' hbT' hc' rfl; exact .step g1 g2 h0' hbT' (k5 X g3) l2
        · obtain ⟨g1, g2, g3⟩ := h.inv hT h0' hbT' hc' rfl; rw [add_assoc]; exact .step g1 g2 h0' hbT' (k6 X hX g3) l1
        · obtain ⟨g1, g2, g3⟩ := h.inv hT h0 hbT hc rfl
          rw [add_assoc]; exact ⟨.step g1 g2 h0 hbT (k7 X hX g3).1 l2, .step g1 g2 h0 hbT (k7 X hX g3).2 l1⟩
end ROCF.Single
