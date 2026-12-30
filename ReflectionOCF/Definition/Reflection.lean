import Mathlib.SetTheory.Ordinal.Principal
import ReflectionOCF.Foundations.Stationary

/-!
# Iterated reflection of stationarity

`Pos n π X`, "`X` is `n`-positive in `π`". `Pos 0`: unbounded in `π`. `Pos (n+1)`: for every family `Y_i (i < π)` of sets which are positive in `π`
of levels `≤ n` there is `κ ∈ X ∩ π` such that `Y_i` is positive in `κ`, of the same level, for all `i < κ`.

`Pos 1 π univ` says that `π` is regular uncountable (`Pos.rg`, `Rg.pos1`), and `Pos n π univ` is a combinatorial counterpart of
`Π^1_{n-1}`-indescribability, which implies it (`Indescribable.pos` in `Properties/Indescribable.lean`; the converse is not claimed): it speaks about sets of ordinals only, no formulas. It replaces the classes `M_k` of the literature: "`π ∈ M_k(X)`" is `Pos (k-1) π X`.
-/
noncomputable section
open Ordinal Cardinal Set
namespace ROCF.Own
set_option linter.unusedVariables false

def Pos : ℕ → Ordinal.{0} → Set Ordinal.{0} → Prop
  | 0, π, X => ∀ α < π, ∃ κ ∈ X, α < κ ∧ κ < π
  | n + 1, π, X => IsLimit π ∧ ∀ (l : Ordinal.{0} → ℕ) (Y : Ordinal.{0} → Set Ordinal.{0}), (∀ i < π, ∃ _ : l i ≤ n, Pos (l i) π (Y i)) →
      ∃ κ ∈ X, 0 < κ ∧ κ < π ∧ ∀ i < κ, ∃ _ : l i ≤ n, Pos (l i) κ (Y i)
termination_by n => n

variable {n m : ℕ} {π κ : Ordinal.{0}} {X Y : Set Ordinal.{0}}
theorem pos0 : Pos 0 π X ↔ ∀ α < π, ∃ κ ∈ X, α < κ ∧ κ < π := by rw [Pos]
theorem posS : Pos (n + 1) π X ↔ IsLimit π ∧ ∀ (l : Ordinal.{0} → ℕ) (Y : Ordinal.{0} → Set Ordinal.{0}), (∀ i < π, l i ≤ n ∧ Pos (l i) π (Y i)) →
    ∃ κ ∈ X, 0 < κ ∧ κ < π ∧ ∀ i < κ, l i ≤ n ∧ Pos (l i) κ (Y i) := by rw [Pos]; simp only [exists_prop]
theorem Pos.mono (h : Pos n π X) (hX : ∀ κ ∈ X, κ < π → κ ∈ Y) : Pos n π Y := by
  cases n with
  | zero => rw [pos0] at h ⊢; exact fun α hα => let ⟨κ, h1, h2, h3⟩ := h α hα; ⟨κ, hX κ h1 h3, h2, h3⟩
  | succ n => rw [posS] at h ⊢; exact ⟨h.1, fun l Y hY => let ⟨κ, h1, h2, h3, h4⟩ := h.2 l Y hY; ⟨κ, hX κ h1 h3, h2, h3, h4⟩⟩
theorem Pos.univ (h : Pos n π X) : Pos n π univ := h.mono fun _ _ _ => trivial
theorem Pos.limit (h : Pos n π X) (h0 : 0 < π) : IsLimit π := by
  cases n with
  | zero =>
    rw [pos0] at h
    exact isLimit_iff.2 ⟨h0.ne', Order.isSuccPrelimit_of_succ_lt fun a ha => by obtain ⟨κ, _, h1, h2⟩ := h a ha; exact (Order.succ_le_of_lt h1).trans_lt h2⟩
  | succ n => exact (posS.1 h).1
theorem pos_gt (h : IsLimit π) {α : Ordinal.{0}} (hα : α < π) : Pos 0 π {x | α < x} := pos0.2 fun β hβ =>
  ⟨Order.succ (max α β), show α < _ from Order.lt_succ_of_le (le_max_left _ _), Order.lt_succ_of_le (le_max_right _ _), h.succ_lt (max_lt hα hβ)⟩
theorem Pos.pred (h : Pos (n + 1) π X) : Pos n π X := by
  obtain ⟨h1, h2⟩ := posS.1 h
  cases n with
  | zero =>
    refine pos0.2 fun α hα => ?_
    obtain ⟨κ, h3, h4, h5, h6⟩ := h2 (fun _ => 0) (fun _ => {x | α < x}) fun i _ => ⟨le_rfl, pos_gt h1 hα⟩
    obtain ⟨x, h7, _, h8⟩ := pos0.1 (h6 0 h4).2 0 h4
    exact ⟨κ, h3, lt_trans (show α < x from h7) h8, h5⟩
  | succ n =>
    refine posS.2 ⟨h1, fun l Y hY => ?_⟩
    obtain ⟨κ, h3, h4, h5, h6⟩ := h2 l Y fun i hi => ⟨(hY i hi).1.trans (Nat.le_succ n), (hY i hi).2⟩
    exact ⟨κ, h3, h4, h5, fun i hi => ⟨(hY i (hi.trans h5)).1, (h6 i hi).2⟩⟩
theorem Pos.le (h : Pos n π X) (hm : m ≤ n) : Pos m π X := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.pred

theorem two_mul_lt (h : IsLimit κ) {q : Ordinal.{0}} (hq : q < κ) : 2 * q < κ ∧ 2 * q + 1 < κ := by
  have h2 : (2 : Ordinal.{0}) * κ = κ := by
    obtain ⟨c, rfl⟩ := (isLimit_iff_omega0_dvd.1 h).2
    rw [← mul_assoc, show (2 : Ordinal.{0}) * ω = ω from mul_omega0 two_pos (nat_lt_omega0 2)]
  have h3 : 2 * q < κ := by
    have := (mul_lt_mul_iff_left (a := (2 : Ordinal.{0})) two_pos).2 hq
    rwa [h2] at this
  exact ⟨h3, h.succ_lt h3⟩

/-- **Closure.** A positive set can be shrunk to the points at which `π` many smaller positivity statements still hold (diagonally). -/
theorem Pos.inter (h : Pos (n + 1) π X) {l : Ordinal.{0} → ℕ} {Y : Ordinal.{0} → Set Ordinal.{0}} (hY : ∀ i < π, l i ≤ n ∧ Pos (l i) π (Y i)) :
    Pos (n + 1) π {κ | κ ∈ X ∧ 0 < κ ∧ ∀ i < κ, l i ≤ n ∧ Pos (l i) κ (Y i)} := by
  classical
  obtain ⟨h1, h2⟩ := posS.1 h
  refine posS.2 ⟨h1, fun l' Y' hY' => ?_⟩
  have hd : ∀ i : Ordinal.{0}, i / 2 ≤ i := fun i =>
    (Ordinal.div_le two_ne_zero).2 ((Order.lt_succ i).trans_le (le_mul_right _ two_pos))
  obtain ⟨κ, h3, h4, h5, h6⟩ := h2 (fun i => if i % 2 = 0 then l (i / 2) else l' (i / 2)) (fun i => if i % 2 = 0 then Y (i / 2) else Y' (i / 2)) (by
    intro i hi
    have := (hd i).trans_lt hi
    dsimp only; split_ifs
    exacts [hY _ this, hY' _ this])
  have hκ : IsLimit κ := (h6 0 h4).2.limit h4
  have e0 : ∀ q : Ordinal.{0}, (2 * q) / 2 = q ∧ (2 * q) % 2 = 0 := fun q => ⟨mul_div_cancel q two_ne_zero, mul_mod _ _⟩
  have e1 : ∀ q : Ordinal.{0}, (2 * q + 1) / 2 = q ∧ (2 * q + 1) % 2 = 1 := fun q => by
    have h12 : (1 : Ordinal.{0}) < 2 := one_lt_two
    exact ⟨by rw [mul_add_div _ two_ne_zero, div_eq_zero_of_lt h12, add_zero], by rw [mul_add_mod_self, mod_eq_of_lt h12]⟩
  refine ⟨κ, ⟨h3, h4, fun i hi => ?_⟩, h4, h5, fun i hi => ?_⟩
  · have := h6 _ (two_mul_lt hκ hi).1
    simpa only [(e0 i).1, (e0 i).2, if_true] using this
  · have := h6 _ (two_mul_lt hκ hi).2
    simpa only [(e1 i).1, (e1 i).2, one_ne_zero, if_false] using this
/-- One smaller positive set. -/
theorem Pos.inter1 (h : Pos (n + 1) π X) (hm : m ≤ n) (hY : Pos m π Y) : Pos (n + 1) π {κ | κ ∈ X ∧ Pos m κ Y} :=
  (h.inter (l := fun _ => m) (Y := fun _ => Y) fun _ _ => ⟨hm, hY⟩).mono fun κ hκ _ => ⟨hκ.1, (hκ.2.2 0 hκ.2.1).2⟩
/-- Closure points of a function are positive. -/
theorem Pos.cl (h : Pos (n + 1) π X) {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ x < π, f x < π) :
    Pos (n + 1) π {κ | κ ∈ X ∧ IsLimit κ ∧ ∀ x < κ, f x < κ} := by
  have h1 := (posS.1 h).1
  refine (h.inter (l := fun _ => 0) (Y := fun i => {x | f i < x}) fun i hi => ⟨Nat.zero_le _, pos_gt h1 (hf i hi)⟩).mono ?_
  rintro κ ⟨h2, h3, h4⟩ _
  refine ⟨h2, (h4 0 h3).2.limit h3, fun x hx => ?_⟩
  obtain ⟨y, h5, _, h6⟩ := pos0.1 (h4 x hx).2 0 h3
  exact lt_trans (show f x < y from h5) h6
theorem Pos.ex (h : Pos (n + 1) π X) {α : Ordinal.{0}} (hα : α < π) : ∃ κ ∈ X, α < κ ∧ κ < π := pos0.1 (h.le (Nat.zero_le _)) α hα
end ROCF.Own
