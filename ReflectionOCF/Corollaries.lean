import ReflectionOCF.MainTheorem
import ReflectionOCF.Properties.Indescribable
import ReflectionOCF.Properties.Measurable

/-!
# Consequences of `exact_own`
-/
noncomputable section
open Ordinal Set
namespace ROCF.Nt
open Own
/-- The value does not depend on `K`. -/
theorem limO_indep {N : ℕ} (B B' : Big N) : limO B = limO B' := (exact_own B).symm.trans (exact_own B')
/-- The ordinal is the supremum of the order types of the countable terms with bounded stages. -/
theorem exact_type {N : ℕ} (B : Big N) : PTO N = ⨆ n, Ordinal.type (rn B (n + 1)) :=
  le_antisymm ((exact_own B).le.trans (by rw [limO_eq]; exact Ordinal.iSup_le fun n => (pOm_le_type n).trans (Ordinal.le_iSup _ n))) (Ordinal.iSup_le level)
/-- A `Π¹_{N-2}`-indescribable `K` satisfies the hypothesis. -/
def _root_.ROCF.Indescribable.big {N : ℕ} {K : Ordinal.{0}} (hN : 3 ≤ N) (h : Indescribable (N - 2) K) : Big N :=
  ⟨K, hN, by rw [show N - 1 = N - 2 + 1 by omega]; exact h.pos⟩
/-- **The main theorem for a `Π¹_{N-2}`-indescribable `K`**, the hypothesis used in the literature. -/
theorem exact_indescribable {N : ℕ} {K : Ordinal.{0}} (hN : 3 ≤ N) (h : Indescribable (N - 2) K) : PTO N = limO (h.big hN) := exact_own _
/-- With one measurable cardinal, for all `N`. -/
theorem exact_measurable {π : Ordinal.{0}} {U : Ultrafilter Ordinal.{0}} (h : NU π U) {N : ℕ} (hN : 3 ≤ N) : PTO N = limO (h.big hN) := exact_own _
/-- `KP + Π_ω`-reflection: the supremum over all `N`. -/
theorem exact_omega {π : Ordinal.{0}} {U : Ultrafilter Ordinal.{0}} (h : NU π U) : PTOω = ⨆ N, limO (h.big (Nat.le_add_left 3 N)) := by
  rw [PTOω_eq]
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (Ordinal.iSup_le fun n => ?_)
  · refine le_trans ?_ (Ordinal.le_iSup (fun N => limO (h.big (Nat.le_add_left 3 N))) n)
    rw [← exact_own]; exact PTO_mono (Nat.le_add_right n 3)
  · rw [← exact_own]; exact Ordinal.le_iSup PTO (n + 3)
end ROCF.Nt
end
