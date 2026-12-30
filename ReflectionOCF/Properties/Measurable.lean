import Mathlib.Order.Filter.Ultrafilter.Basic
import ReflectionOCF.UpperBound.Main

/-!
# Measurable cardinals satisfy the hypothesis on `K`

If there is a normal ultrafilter on `K`, then `Pos n K univ` for every `n`. So the hypothesis of `PTO_le_limO` follows from a well-known large cardinal axiom.
(`Π^1_{N-2}`-indescribability suffices as well, see `Properties/Indescribable.lean`.)
-/
noncomputable section
open Ordinal Set
namespace ROCF.Own
set_option linter.unusedVariables false

/-- A normal ultrafilter on `π`. -/
structure NU (π : Ordinal.{0}) (U : Ultrafilter Ordinal.{0}) : Prop where
  gt : ∀ α < π, {x | α < x ∧ x < π} ∈ U
  lt : Iio π ∈ U
  diag : ∀ A : Ordinal.{0} → Set Ordinal.{0}, (∀ i < π, A i ∈ U) → {α | ∀ i < α, α ∈ A i} ∈ U
variable {π : Ordinal.{0}} {U : Ultrafilter Ordinal.{0}}
theorem NU.pos (h : NU π U) : 0 < π := by obtain ⟨x, hx⟩ := U.nonempty_of_mem h.lt; exact (Ordinal.zero_le _).trans_lt hx
theorem NU.limit (h : NU π U) : IsLimit π := isLimit_iff.2 ⟨h.pos.ne', Order.isSuccPrelimit_of_succ_lt fun a ha => by
  obtain ⟨x, h1, h2⟩ := U.nonempty_of_mem (h.gt a ha); exact (Order.succ_le_of_lt h1).trans_lt h2⟩
theorem NU.lims (h : NU π U) : {α | IsLimit α} ∈ U := by
  filter_upwards [h.diag (fun i => {α | Order.succ i < α}) fun i hi => Filter.mem_of_superset (h.gt _ (h.limit.succ_lt hi)) fun x hx => hx.1, h.gt 0 h.pos] with α h1 h2
  exact isLimit_iff.2 ⟨h2.1.ne', Order.isSuccPrelimit_of_succ_lt h1⟩
/-- Positivity in `π` is positivity in almost all `α`. -/
theorem NU.pos_iff (h : NU π U) : ∀ (n : ℕ) (X : Set Ordinal.{0}), Pos n π X ↔ {α | Pos n α X} ∈ U := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X
  cases n with
  | zero =>
    constructor
    · intro h1
      rw [pos0] at h1
      filter_upwards [h.diag (fun i => {α | ∃ κ ∈ X, i < κ ∧ κ < α}) fun i hi => by
        obtain ⟨κ, h2, h3, h4⟩ := h1 i hi
        exact Filter.mem_of_superset (h.gt κ h4) fun x hx => ⟨κ, h2, h3, hx.1⟩] with α h2
      exact pos0.2 h2
    · intro h1
      refine pos0.2 fun a ha => ?_
      obtain ⟨α, h2, h3, h4⟩ := U.nonempty_of_mem (Filter.inter_mem h1 (h.gt a ha))
      obtain ⟨κ, h5, h6, h7⟩ := pos0.1 (show Pos 0 α X from h2) a h3
      exact ⟨κ, h5, h6, h7.trans h4⟩
  | succ n =>
    constructor
    swap
    · intro h1
      refine posS.2 ⟨h.limit, fun l Y hY => ?_⟩
      have h2 := h.diag (fun i => {α | l i ≤ n ∧ Pos (l i) α (Y i)}) fun i hi => by
        have := (ih (l i) (Nat.lt_succ_of_le (hY i hi).1) (Y i)).1 (hY i hi).2
        filter_upwards [this] with α h3; exact ⟨(hY i hi).1, h3⟩
      obtain ⟨α, ⟨h3, h4⟩, h5⟩ := U.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem h1 h2) h.lt)
      obtain ⟨κ, h6, h7, h8, h9⟩ := (posS.1 (show Pos (n + 1) α X from h3)).2 l Y h4
      exact ⟨κ, h6, h7, h8.trans h5, h9⟩
    · intro h1
      by_contra h2
      rw [← Ultrafilter.compl_mem_iff_notMem] at h2
      -- counterexamples at almost all `α`
      have h3 : ∀ α, IsLimit α ∧ ¬ Pos (n + 1) α X → ∃ (l : Ordinal.{0} → ℕ) (Y : Ordinal.{0} → Set Ordinal.{0}), (∀ i < α, l i ≤ n ∧ Pos (l i) α (Y i)) ∧
          ∀ κ ∈ X, 0 < κ → κ < α → ¬ ∀ i < κ, l i ≤ n ∧ Pos (l i) κ (Y i) := by
        rintro α ⟨g1, g2⟩
        rw [posS] at g2
        by_contra g3
        exact g2 ⟨g1, fun l Y hY => by
          by_contra g4; push_neg at g4
          exact g3 ⟨l, Y, hY, fun κ k1 k2 k3 k4 => by obtain ⟨i, k5, k6⟩ := g4 κ k1 k2 k3; exact k6 (k4 i k5).1 (k4 i k5).2⟩⟩
      choose! l Y hY hX using h3
      have hG := Filter.inter_mem h.lims h2
      -- the limits of `l` and `Y`
      have hl : ∀ i < π, ∃ m ≤ n, {α | l α i = m} ∈ U := by
        intro i hi
        have g1 : (⋃ m ∈ Set.Iic n, {α | l α i = m}) ∈ U := by
          filter_upwards [hG, h.gt i hi] with α g1 g2
          exact mem_biUnion (hY α g1 i g2.1).1 rfl
        obtain ⟨m, g2, g3⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_le_nat n)).1 g1
        exact ⟨m, g2, g3⟩
      choose! L hL hLU using hl
      let Z : Ordinal.{0} → Set Ordinal.{0} := fun i => {β | {α | β ∈ Y α i} ∈ U}
      have hZ : ∀ i, {α | ∀ β < α, (β ∈ Y α i ↔ β ∈ Z i)} ∈ U := fun i => by
        refine h.diag (fun β => {α | β ∈ Y α i ↔ β ∈ Z i}) fun β _ => ?_
        by_cases hb : β ∈ Z i
        · filter_upwards [show {α | β ∈ Y α i} ∈ U from hb] with α g; exact ⟨fun _ => hb, fun _ => g⟩
        · have g1 : {α | β ∈ Y α i}ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.2 hb
          filter_upwards [g1] with α g; exact ⟨fun g2 => absurd g2 g, fun g2 => absurd g2 hb⟩
      have h4 : ∀ i < π, L i ≤ n ∧ Pos (L i) π (Z i) := fun i hi => by
        refine ⟨hL i hi, (ih _ (Nat.lt_succ_of_le (hL i hi)) _).2 ?_⟩
        filter_upwards [hG, hLU i hi, hZ i, h.gt i hi] with α g1 g2 g3 g4
        have := (hY α g1 i g4.1).2
        rw [show l α i = L i from g2] at this
        exact this.mono fun κ k1 k2 => (g3 κ k2).1 k1
      obtain ⟨κ, k1, k2, k3, k4⟩ := (posS.1 h1).2 L Z h4
      have h5 := h.diag (fun i => {α | l α i = L i ∧ ∀ β < α, (β ∈ Y α i ↔ β ∈ Z i)}) fun i hi => Filter.inter_mem (hLU i hi) (hZ i)
      obtain ⟨α, ⟨g1, g2⟩, g3⟩ := U.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hG h5) (h.gt κ k3))
      refine hX α g1 κ k1 k2 g3.1 fun i hi => ?_
      obtain ⟨g4, g5⟩ := g2 i (hi.trans g3.1)
      have := k4 i hi
      rw [g4]; exact ⟨this.1, this.2.mono fun x hx hx' => (g5 x (hx'.trans g3.1)).2 hx⟩
/-- **A cardinal with a normal ultrafilter is `n`-positive for all `n`.** -/
theorem NU.posn (h : NU π U) : ∀ n, Pos n π univ
  | 0 => pos0.2 fun a ha => ⟨Order.succ a, trivial, Order.lt_succ a, h.limit.succ_lt ha⟩
  | n + 1 => posS.2 ⟨h.limit, fun l Y hY => by
      have h2 := h.diag (fun i => {α | l i ≤ n ∧ Pos (l i) α (Y i)}) fun i hi => by
        filter_upwards [(h.pos_iff (l i) (Y i)).1 (hY i hi).2] with α h3; exact ⟨(hY i hi).1, h3⟩
      obtain ⟨α, h3, h4, h5⟩ := U.nonempty_of_mem (Filter.inter_mem h2 (h.gt 0 h.pos))
      exact ⟨α, trivial, h4, h5, h3⟩⟩
/-- One measurable `K` serves for all `N`. -/
def NU.big (h : NU π U) {N : ℕ} (hN : 3 ≤ N) : Big N := ⟨π, hN, h.posn _⟩
theorem PTO_le_measurable (h : NU π U) {N : ℕ} (hN : 3 ≤ N) : PTO N ≤ limO (h.big hN) := PTO_le_limO _
end ROCF.Own
