import ReflectionOCF.Single.Values

/-!
# The next expression with a larger last exponent

For `α = ρ + T^γ·b` with last exponent `γ` and last coefficient `b`, `sg T α = ρ + T^(γ+1)`.
* `G.sg`: `sg T α` is built from the coefficients of `α`, `1` and successors of coefficients.
* `G.of_sg`: if `α ≤ δ < sg T α`, then the coefficients of `α` are bounded by those of `δ`.
* `trunc`: if `sg T α ≤ δ` and `lx δ ≤ lx α`, there is a truncation `μ` of `δ` with `α < μ < δ < sg T μ`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {X : Set Ordinal.{0}} {a b c α δ : Ordinal.{0}}

def sg (T α : Ordinal.{0}) : Ordinal.{0} := T ^ Order.succ (lx T α) * Order.succ (α / T ^ Order.succ (lx T α))

section
variable (hT : 1 < T)
include hT
theorem lt_sg : α < sg T α := lt_mul_succ_div α (Tpos hT _).ne'
theorem sg_mul (h0 : 0 < b) (hb : b < T) : sg T (T ^ a * b) = T ^ Order.succ a := by
  have h1 : T ^ a * b < T ^ Order.succ a := by have := lt_succ_pow hT (a := a) (c := 0) hb (Tpos hT a); rwa [add_zero] at this
  rw [sg, lx_mul hT h0 hb, div_eq_zero_of_lt h1, Ordinal.succ_zero, mul_one]
theorem sg_add (h : c ≠ 0) (hc : c < T ^ a) : sg T (T ^ a * b + c) = T ^ a * b + sg T c := by
  have hl := lx_lt hT h hc
  obtain ⟨m, hm⟩ : T ^ Order.succ (lx T c) ∣ T ^ a * b := Dvd.dvd.mul_right (opow_dvd_opow T (Order.succ_le_of_lt hl)) _
  rw [sg, lx_add hT h hc, hm, mul_add_div _ (Tpos hT _).ne', ← add_succ, mul_add]
  rfl
theorem sg_le_pow (h : c ≠ 0) (hc : c < T ^ a) : sg T c ≤ T ^ a := by
  obtain ⟨m, hm⟩ : T ^ Order.succ (lx T c) ∣ T ^ a := opow_dvd_opow T (Order.succ_le_of_lt (lx_lt hT h hc))
  rw [hm] at hc ⊢
  exact mul_le_mul_left' (Order.succ_le_of_lt ((div_lt (Tpos hT _).ne').2 hc)) _
end
/-- The successor of an expression. -/
theorem G.suE (hT : 1 < T) (hl : IsLimit T) (hX : SuccCl T X) (h : G T X α) : G T X (Order.succ α) := by
  induction h with
  | zero => rw [Ordinal.succ_zero]; exact G.of_lt hT hX.1
  | @step a b c h h1 h2 h3 h' h4 i1 i2 =>
    by_cases ha : a = 0
    · subst ha
      rw [opow_zero, Ordinal.lt_one_iff_zero] at h4
      subst h4
      rw [opow_zero, one_mul, add_zero]
      exact G.of_lt (hl.succ_lt h3) (hX.2 b h1 h3)
    · rw [← add_succ]
      refine .step h h1 h2 h3 i2 ?_
      exact (isLimit_opow_left hl ha).succ_lt h4
theorem G.sg (hT : 1 < T) (hl : IsLimit T) (hX : SuccCl T X) (h : G T X α) (h0 : α ≠ 0) : G T X (sg T α) := by
  induction h with
  | zero => exact absurd rfl h0
  | @step a b c h h1 h2 h3 h' h4 i1 i2 =>
    by_cases hc : c = 0
    · subst hc
      rw [add_zero, sg_mul hT h2 h3]
      exact (h.suE hT hl hX).pow hT hX.1
    · rw [sg_add hT hc h4]
      have g := i2 hc
      rcases (sg_le_pow hT hc h4).lt_or_eq with h5 | h5
      · exact .step h h1 h2 h3 g h5
      · rw [h5, ← mul_succ]
        have := G.step h (hX.2 b h1 h3) (Ordinal.succ_pos b) (hl.succ_lt h3) .zero (Tpos hT a)
        rwa [add_zero] at this
/-- Between `α` and `sg T α` the coefficients of `α` are bounded. -/
theorem G.of_sg (hT : 1 < T) (hX : LowCl X) (hα : G T univ α) (h0 : α ≠ 0) : ∀ {δ}, G T X δ → α ≤ δ → δ < ROCF.Single.sg T α → G T X α := by
  induction hα with
  | zero => exact absurd rfl h0
  | @step a b c h h1 h2 h3 h' h4 i1 i2 =>
    intro δ hδ hle hlt
    cases hδ with
    | zero => exact absurd hle (not_le.2 ((Tpos hT a).trans_le (le_step hT h2)))
    | @step a' b' c' g g1 g2 g3 g' g4 =>
      have ha : ¬ a' < a := fun h => absurd (step_lt_exp hT (c' := c) g3 g4 h2 h) hle.not_lt
      by_cases hc : c = 0
      · subst hc
        rw [add_zero, sg_mul hT h2 h3] at hlt
        have ha' : a' ≤ a := by
          have := (opow_lt_opow_iff_right hT).1 ((le_step hT (a := a') (b := b') (c := c') g2).trans_lt hlt)
          exact Order.lt_succ_iff.1 this
        obtain rfl := le_antisymm ha' (not_lt.1 ha)
        have hb : b ≤ b' := not_lt.1 fun hb => absurd (step_lt_cf (c' := 0) g4 hb) hle.not_lt
        exact .step g (hX b' g1 b hb h2) h2 h3 .zero h4
      · have hsg := sg_add hT (b := b) hc h4
        rw [hsg] at hlt
        have hsl := sg_le_pow hT hc h4
        have ha' : a' ≤ a := by
          have h5 : T ^ a * b + ROCF.Single.sg T c ≤ T ^ Order.succ a := by
            calc T ^ a * b + ROCF.Single.sg T c ≤ T ^ a * b + T ^ a := (add_le_add_iff_left _).2 hsl
              _ = T ^ a * Order.succ b := (mul_succ _ _).symm
              _ ≤ T ^ a * T := mul_le_mul_left' (Order.succ_le_of_lt h3) _
              _ = _ := (opow_succ _ _).symm
          exact Order.lt_succ_iff.1 ((opow_lt_opow_iff_right hT).1 ((le_step hT (a := a') (b := b') (c := c') g2).trans_lt (hlt.trans_le h5)))
        obtain rfl := le_antisymm ha' (not_lt.1 ha)
        have hb : b ≤ b' := not_lt.1 fun hb => absurd (step_lt_cf (c' := c) g4 hb) hle.not_lt
        have hb' : b' ≤ b := by
          by_contra hb'
          have : T ^ a' * b + ROCF.Single.sg T c ≤ T ^ a' * b' + c' := by
            calc T ^ a' * b + ROCF.Single.sg T c ≤ T ^ a' * b + T ^ a' := (add_le_add_iff_left _).2 hsl
              _ = T ^ a' * Order.succ b := (mul_succ _ _).symm
              _ ≤ T ^ a' * b' := mul_le_mul_left' (Order.succ_le_of_lt (not_le.1 hb')) _
              _ ≤ _ := le_add_right _ _
          exact absurd hlt this.not_lt
        obtain rfl := le_antisymm hb hb'
        exact .step g g1 h2 h3 (i2 hc g' ((add_le_add_iff_left _).1 hle) ((add_lt_add_iff_left _).1 hlt)) h4
/-- **Truncation.** -/
theorem trunc (hT : 1 < T) (hα : G T univ α) (h0 : α ≠ 0) : ∀ {δ}, G T univ δ → sg T α ≤ δ → lx T δ ≤ lx T α →
    ∃ μ, α < μ ∧ μ < δ ∧ δ < sg T μ ∧ ∀ X, G T X δ → G T X μ := by
  induction hα with
  | zero => exact absurd rfl h0
  | @step a b c h h1 h2 h3 h' h4 i1 i2 =>
    intro δ hδ hle hlx
    have hlt := (lt_sg hT).trans_le hle
    cases hδ with
    | zero => exact absurd hlt (Ordinal.not_lt_zero _)
    | @step a' b' c' g g1 g2 g3 g' g4 =>
      have hla : lx T (T ^ a * b + c) ≤ a := by
        by_cases hc : c = 0
        · subst hc; rw [add_zero, lx_mul hT h2 h3]
        · rw [lx_add hT hc h4]; exact (lx_lt hT hc h4).le
      by_cases hc' : c' = 0
      · -- one summand
        exfalso
        subst hc'
        rw [add_zero, lx_mul hT g2 g3] at hlx
        have ha : a = a' := by
          refine le_antisymm (not_lt.1 fun ha => ?_) (hlx.trans hla)
          exact absurd hlt (step_lt_exp hT g3 g4 h2 ha).not_lt
        subst ha
        have hc : c = 0 := by
          by_contra hc
          rw [lx_add hT hc h4] at hlx
          exact absurd (lx_lt hT hc h4) hlx.not_lt
        subst hc
        rw [add_zero, add_zero, sg_mul hT h2 h3] at hle
        have := lt_succ_pow hT (a := a) (c := 0) g3 (Tpos hT a)
        rw [add_zero] at this
        exact absurd this hle.not_lt
      -- the first summand is larger
      have first : T ^ a * b + c < T ^ a' * b' → ∃ μ, T ^ a * b + c < μ ∧ μ < T ^ a' * b' + c' ∧ T ^ a' * b' + c' < sg T μ ∧ ∀ X, G T X (T ^ a' * b' + c') → G T X μ := by
        intro h5
        refine ⟨T ^ a' * b', h5, ?_, ?_, fun X hX => ?_⟩
        · have := (add_lt_add_iff_left (T ^ a' * b')).2 (Ordinal.pos_iff_ne_zero.2 hc'); rwa [add_zero] at this
        · rw [sg_mul hT g2 g3]; exact lt_succ_pow hT g3 g4
        · obtain ⟨k1, k2, _⟩ := hX.inv hT g2 g3 g4 rfl
          have := G.step k1 k2 g2 g3 .zero (Tpos hT a'); rwa [add_zero] at this
      rcases (step_lt hT h2 h3 h4 g2 g3 g4).1 hlt with h5 | ⟨rfl, h5 | ⟨rfl, h5⟩⟩
      · refine first ?_; have := step_lt_exp hT (c' := 0) h3 h4 g2 h5; rwa [add_zero] at this
      · refine first ?_; have := step_lt_cf (c' := 0) h4 h5; rwa [add_zero] at this
      · by_cases hc : c = 0
        · subst hc
          rw [add_zero, sg_mul hT h2 h3] at hle
          exact absurd (lt_succ_pow hT h3 g4) hle.not_lt
        rw [sg_add hT hc h4] at hle
        rw [lx_add hT hc h4, lx_add hT hc' g4] at hlx
        obtain ⟨μ, k1, k2, k3, k4⟩ := i2 hc g' ((add_le_add_iff_left _).1 hle) hlx
        have k5 := k2.trans g4
        have k6 : μ ≠ 0 := ((Ordinal.zero_le _).trans_lt k1).ne'
        refine ⟨T ^ a * b + μ, (add_lt_add_iff_left _).2 k1, (add_lt_add_iff_left _).2 k2, ?_, fun X hX => ?_⟩
        · rw [sg_add hT k6 k5]; exact (add_lt_add_iff_left _).2 k3
        · obtain ⟨l1, l2, l3⟩ := hX.inv hT h2 h3 g4 rfl
          exact .step l1 l2 h2 h3 (k4 X l3) k5
end ROCF.Single
