import ReflectionOCF.Single.Existence
import ReflectionOCF.Corollaries

/-!
# Values

* `C_low`: `C(α, β) = β + ω^α` for `α ≤ β < T`.
* `Lv_pow`: `κ` is in all levels of `T^γ` from `n` iff it is in all levels of `γ` from `n + 1`.
* `C_tower`: `C(T↑↑n, β)` is the least `κ > β` with `Pos n κ univ`: the least regular uncountable `κ > β` for `n = 1` (`C_T`), and one more level of reflection for every further exponent.
* `C_sq`: `C(T^2, β)` is the least `κ > β` in which the regular uncountable cardinals are `1`-positive (Mahlo).
* `C_Om`: `C(C(T, 0), 0)` is the least `ε > 0` closed under `ω^x`, i.e. `ε_0`.
-/
noncomputable section
open Ordinal Cardinal Set
namespace ROCF.Single
open Own (Pos pos0 posS pos_gt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}}

theorem G.of_lt {X : Set Ordinal.{0}} {a : Ordinal.{0}} (ha : a < T) (h : a ∈ X) : G T X a := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact .zero
  · have := G.step (T := T) (X := X) .zero h (Ordinal.pos_iff_ne_zero.2 h0) ha .zero (by rw [opow_zero]; exact zero_lt_one)
    rwa [opow_zero, one_mul, add_zero] at this
theorem G.digit (hT : 1 < T) {X : Set Ordinal.{0}} {a : Ordinal.{0}} (ha : a < T) (h0 : a ≠ 0) (h : G T X a) : a ∈ X :=
  (h.inv hT (a := 0) (b := a) (c := 0) (Ordinal.pos_iff_ne_zero.2 h0) ha (by rw [opow_zero]; exact zero_lt_one) (by rw [opow_zero, one_mul, add_zero])).2.1
theorem G.pow (hT : 1 < T) {X : Set Ordinal.{0}} {γ : Ordinal.{0}} (h : G T X γ) (h1 : 1 ∈ X) : G T X (T ^ γ) := by
  have := G.step h h1 zero_lt_one hT .zero (Tpos hT γ); rwa [mul_one, add_zero] at this
theorem lx_dig (hT : 1 < T) {a : Ordinal.{0}} (ha : a < T) : lx T a = 0 := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact lx_zero
  · have := lx_mul hT (a := 0) (Ordinal.pos_iff_ne_zero.2 h0) ha; rwa [opow_zero, one_mul] at this

section
variable (hL : Large T)
include hL
/-! ## Below `T` -/
/-- For digits only the first level matters. -/
theorem Lv.dig {F : Fam} {b κ a : Ordinal.{0}} (ha : a < T) : Lv T F b κ 0 a ↔ A T F b κ 0 a := by
  rw [Lv.iff, lx_dig hL.one ha]; exact and_iff_left Lv.zero
/-- **`C(α, β) = β + ω^α` for `α ≤ β`.** -/
theorem C_low : ∀ {α β : Ordinal.{0}}, α ≤ β → β < T → C T α β = β + ω ^ α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro β hαβ hβ
  have hα := hαβ.trans_lt hβ
  have hE : Ex T α := G.of_lt hα trivial
  obtain ⟨h1, h2, h3⟩ := C_mem hL hE hβ
  have hw : β < β + ω ^ α := lt_add_of_pos_right β (opow_pos _ omega0_pos)
  apply le_antisymm
  · refine C_le hw (G.of_lt hα (Q_lt hL.one (hαβ.trans_lt hw))) ((Lv.dig hL hα).2 (A.iff.2 ⟨fun h0 => pos0.2 fun a ha => ?_, fun α' h h' => pos0.2 fun a ha => ?_⟩))
    · have hl : IsLimit (β + ω ^ α) := isLimit_add _ (isLimit_opow_left isLimit_omega0 h0)
      exact ⟨_, trivial, Order.lt_succ a, hl.succ_lt ha⟩
    · -- `max a β + ω^α' < β + ω^α`
      have hm : max a β < β + ω ^ α := max_lt ha hw
      have hlt : max a β + ω ^ α' < β + ω ^ α := by
        obtain ⟨d, hd⟩ : ∃ d, max a β = β + d := ⟨max a β - β, (Ordinal.add_sub_cancel_of_le (le_max_right _ _)).symm⟩
        rw [hd] at hm ⊢; rw [add_assoc]
        exact (add_lt_add_iff_left _).2 (principal_add_omega0_opow α ((add_lt_add_iff_left _).1 hm) ((opow_lt_opow_iff_right one_lt_omega0).2 h))
      have hT' : β + ω ^ α ≤ T := by
        have h5 := (hL 0).rg
        exact (Own.Rg.add h5 hβ (h5.wpow hα)).le
      have h6 := hm.trans_le hT'
      have e := ih α' h (h.le.trans (hαβ.trans (le_max_right a β))) h6
      have hE' : Ex T α' := G.of_lt (h.trans hα) trivial
      obtain ⟨g1, g2, g3⟩ := C_mem hL hE' h6
      refine ⟨C T α' (max a β), ?_, (le_max_left _ _).trans_lt g1, e.trans_lt hlt⟩
      exact Lv.up hL.one hL.limit _ _ 0 ((Ordinal.zero_le _).trans_lt g1) (g2.inter hL.one hE'.mc) g3
  · -- closure of the value
    rcases eq_or_ne α 0 with rfl | h0
    · rw [opow_zero]; exact Order.succ_le_of_lt h1
    have hl := ((A.iff.1 (Lv.iff.1 h3).1).1 h0).limit ((Ordinal.zero_le _).trans_lt h1)
    have cl : ∀ e < α, ∀ γ, β ≤ γ → γ < C T α β → γ + ω ^ e < C T α β := fun e he γ g1 g2 => by
      have := C_closed hL hE hβ he (G.of_lt (he.trans hα) (Q_lt hL.one ((he.trans_le hαβ).trans h1))) g2
      rwa [ih e he (he.le.trans (hαβ.trans g1)) (g2.trans (C_lt hL hE hβ))] at this
    refine (add_le_iff (opow_pos α omega0_pos).ne').2 fun x hx => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [add_zero]; exact h1
    have h4 : log ω x < α := (lt_opow_iff_log_lt one_lt_omega0 hx0).1 hx
    have it : ∀ k : ℕ, β + ω ^ log ω x * k < C T α β := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, mul_zero, add_zero]; exact h1
      | succ k ihk => rw [Nat.cast_succ, mul_add_one, ← add_assoc]; exact cl _ h4 _ (le_add_right _ _) ihk
    have h5 := lt_opow_succ_log_self one_lt_omega0 x
    rw [opow_succ] at h5
    obtain ⟨c, hc, h6⟩ := (lt_mul_of_limit isLimit_omega0).1 h5
    obtain ⟨k, rfl⟩ := lt_omega0.1 hc
    exact ((add_lt_add_iff_left _).2 h6).trans (it k)

/-! ## Powers of `T` -/
/-- **Exponentials raise the level.** -/
theorem Lv_pow {b κ γ : Ordinal.{0}} {n : ℕ} (hκ : 0 < κ) (h0 : γ ≠ 0) : Lv T (H T) b κ n (T ^ γ) ↔ Lv T (H T) b κ (n + 1) γ := by
  have hT := hL.one
  rw [Lv.iff, lx_pow hT]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hp := (A.iff.1 (Lv.iff.1 h).1).1 h0
  refine A.iff.2 ⟨fun _ => hp.pred, fun α' => ?_⟩
  induction α' using WellFoundedLT.induction with
  | ind α' ih =>
  intro hlt hc
  rcases eq_or_ne α' 0 with rfl | h1
  · exact hp.pred.mono fun κ' _ _ => Lv.zero
  have h2 := (A.iff.1 (Lv.iff.1 h).1).2 (lx T α') (lx_lt hT h1 hlt) (hc.lx hT)
  have h3 : A T (H T) b κ n α' := A.iff.2 ⟨fun _ => hp.pred, fun δ hδ hδ' => ih δ hδ (hδ.trans hlt) hδ'⟩
  exact (h3.refl hT le_rfl h2).pred.mono fun κ' h4 _ => Lv.iff.2 ⟨h4.2, h4.1⟩
/-- `Pos n` at the exponent `1`. -/
theorem Lv_one {b κ : Ordinal.{0}} {n : ℕ} : Lv T (H T) b κ n 1 ↔ Pos n κ univ := by
  rw [Lv.iff, lx_dig hL.one hL.one, and_iff_left Lv.zero, A.iff]
  refine ⟨fun h => h.1 one_ne_zero, fun h => ⟨fun _ => h, fun α' h' _ => ?_⟩⟩
  rw [Ordinal.lt_one_iff_zero] at h'; subst h'
  exact h.mono fun _ _ _ => Lv.zero
/-- `1, T, T^T, …` -/
def twr (T : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => 1
  | n + 1 => T ^ twr T n
theorem twr_ne (n : ℕ) : twr T n ≠ 0 := by
  cases n with
  | zero => exact one_ne_zero
  | succ n => exact (Tpos hL.one _).ne'
theorem twr_G {X : Set Ordinal.{0}} (h : 1 ∈ X) : ∀ n, G T X (twr T n)
  | 0 => G.of_lt hL.one h
  | n + 1 => (twr_G h n).pow hL.one h
theorem Lv_twr {b κ : Ordinal.{0}} (hκ : 0 < κ) : ∀ n m, Lv T (H T) b κ m (twr T n) ↔ Pos (m + n) κ univ
  | 0, m => Lv_one hL
  | n + 1, m => by rw [twr, Lv_pow hL hκ (twr_ne hL n), Lv_twr hκ n (m + 1), show m + 1 + n = m + (n + 1) by omega]
/-- **`C(T↑↑n, β)` is the least `κ > β` which is positive at level `n`.** -/
theorem C_tower (n : ℕ) (β : Ordinal.{0}) : C T (twr T n) β = sInf {κ | β < κ ∧ Pos n κ univ} := by
  show sInf _ = _
  congr 1; ext κ
  refine and_congr_right fun h => ?_
  have hκ := (Ordinal.zero_le _).trans_lt h
  have e := Lv_twr hL (b := mc T (twr T n)) hκ n 0
  rw [Nat.zero_add] at e
  refine ⟨fun h1 => e.1 h1.2, fun h1 => ⟨twr_G hL ?_ n, e.2 h1⟩⟩
  exact Q_lt hL.one (h1.limit hκ).one_lt
omit hL in
theorem twr_one : twr T 1 = T := opow_one T
theorem Rg.iff_pos {κ : Ordinal.{0}} : Pos 1 κ univ ↔ Rg κ := ⟨fun h => h.rg, fun h => h.pos1⟩
/-- **`C(T, β)` is the least regular uncountable `κ > β`.** -/
theorem C_T (β : Ordinal.{0}) : C T T β = sInf {κ | β < κ ∧ Rg κ} := by
  have := C_tower hL 1 β; rw [twr_one] at this; rw [this]; simp only [Rg.iff_pos hL]
/-- **`C(T^2, β)`: Mahlo.** -/
theorem C_sq (β : Ordinal.{0}) : C T (T ^ (2 : Ordinal.{0})) β = sInf {κ | β < κ ∧ Pos 1 κ {κ' | Rg κ'}} := by
  show sInf _ = _
  have h2 : (2 : Ordinal.{0}) < T := by have := hL.limit.succ_lt hL.one; rwa [show Order.succ (1 : Ordinal.{0}) = 2 from one_add_one_eq_two] at this
  congr 1; ext κ
  refine and_congr_right fun h => ?_
  have hκ := (Ordinal.zero_le _).trans_lt h
  have hm : (1 : Ordinal.{0}) < mc T (T ^ (2 : Ordinal.{0})) := by
    have g : Ex T (T ^ (2 : Ordinal.{0})) := (G.of_lt (X := univ) h2 trivial).pow hL.one trivial
    exact (g.mc.inv hL.one (a := 2) (b := 1) (c := 0) zero_lt_one hL.one (Tpos hL.one _) (by rw [mul_one, add_zero])).2.1
  rw [Lv_pow hL hκ two_ne_zero, Lv.iff, lx_dig hL.one h2, and_iff_left Lv.zero, A.iff]
  constructor
  · rintro ⟨_, h3, h4⟩
    have hl := (h3 two_ne_zero).limit hκ
    refine (h4 1 one_lt_two (G.of_lt hL.one ⟨Q_lt hL.one hl.one_lt, hm⟩)).mono fun κ' h5 _ => (Rg.iff_pos hL).1 ((Lv_one hL).1 h5)
  · intro h3
    have hl := h3.limit hκ
    have q1 : 1 ∈ Q (H T) κ := Q_lt hL.one hl.one_lt
    have q2 : 2 ∈ Q (H T) κ := Q_lt hL.one (by have := hl.succ_lt hl.one_lt; rwa [show Order.succ (1 : Ordinal.{0}) = 2 from one_add_one_eq_two] at this)
    refine ⟨(G.of_lt h2 q2).pow hL.one q1, fun _ => h3.univ, fun α' h4 _ => ?_⟩
    have h5 : α' = 0 ∨ α' = 1 := by
      have : α' ≤ 1 := Order.lt_succ_iff.1 (by rwa [show Order.succ (1 : Ordinal.{0}) = 2 from one_add_one_eq_two])
      rcases this.lt_or_eq with h | h
      exacts [Or.inl (Ordinal.lt_one_iff_zero.1 h), Or.inr h]
    rcases h5 with rfl | rfl
    · exact h3.univ.mono fun _ _ _ => Lv.zero
    · exact h3.mono fun κ' h _ => (Lv_one hL).2 ((Rg.iff_pos hL).2 h)

/-! ## `ε_0` -/
theorem H_lt {s : Ordinal.{0}} {X : Set Ordinal.{0}} (hX : X ⊆ Iio T) {x : Ordinal.{0}} (h : x ∈ H T s X) : x < T :=
  H_ind hL.one (P := fun x => x < T) h (fun x hx => hX hx) hL.limit.pos fun η γ h1 _ h2 => C_lt hL h1.ex h2
theorem C_T_rg {β : Ordinal.{0}} (hβ : β < T) : β < C T T β ∧ Rg (C T T β) := by
  have hE : Ex T T := by have := twr_G hL (X := univ) trivial 1; rwa [twr_one] at this
  have h := C_mem hL hE hβ
  have h0 := (Ordinal.zero_le _).trans_lt h.1
  have := (Lv_twr hL h0 1 0).1 (by rw [twr_one]; exact h.2.2)
  exact ⟨h.1, (Rg.iff_pos hL).1 this⟩
/-- `ε_0` -/
def eps : Ordinal.{0} := sInf {κ | 0 < κ ∧ ∀ x < κ, ω ^ x < κ}
/-- **`C(C(T, 0), 0) = ε_0`.** -/
theorem C_Om : C T (C T T 0) 0 = eps := by
  have hT := hL.one
  obtain ⟨_, hΩ⟩ := C_T_rg hL hL.limit.pos
  have ET : Ex T T := by have := twr_G hL (X := univ) trivial 1; rwa [twr_one] at this
  have hΩT : C T T 0 < T := C_lt hL ET hL.limit.pos
  have e1 : eps ≤ C T T 0 := csInf_le' ⟨hΩ.limit.pos, fun x hx => hΩ.wpow hx⟩
  obtain ⟨e0, e2⟩ : 0 < eps ∧ ∀ x < eps, ω ^ x < eps := csInf_mem (s := {κ | 0 < κ ∧ ∀ x < κ, ω ^ x < κ}) ⟨_, hΩ.limit.pos, fun x hx => hΩ.wpow hx⟩
  have hεT := e1.trans_lt hΩT
  have e3 : ∀ x < eps, x < ω ^ x := fun x hx => by
    refine lt_of_le_of_ne (right_le_opow _ one_lt_omega0) fun h => ?_
    have h0 : 0 < x := by rw [h]; exact opow_pos _ omega0_pos
    exact absurd hx (not_lt.2 (csInf_le' ⟨h0, fun y hy => by
      calc ω ^ y < ω ^ x := (opow_lt_opow_iff_right one_lt_omega0).2 hy
        _ = x := h.symm⟩))
  have el : IsLimit eps := isLimit_iff.2 ⟨e0.ne', Order.isSuccPrelimit_of_succ_lt fun a ha => (Order.succ_le_of_lt (e3 a ha)).trans_lt (e2 a ha)⟩
  have ea : ∀ a < eps, ∀ x < eps, a + ω ^ x < eps := fun a ha x hx => by
    have hm := el.succ_lt (max_lt ha hx)
    have h1 : ∀ y ≤ max a x, ω ^ y < ω ^ Order.succ (max a x) := fun y hy => (opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_succ_of_le hy)
    exact (principal_add_omega0_opow _ ((right_le_opow _ one_lt_omega0).trans_lt (h1 a (le_max_left _ _))) (h1 x (le_max_right _ _))).trans (e2 _ hm)
  -- countable elements of hulls
  have hull : ∀ s ≤ C T T 0, ∀ x ∈ H T s (Iio eps), x < C T T 0 → x < eps := by
    intro s hs x hx
    refine H_ind hT (P := fun x => x < C T T 0 → x < eps) hx (fun x hx _ => hx) (fun _ => e0) fun η γ h1 h2 h3 h4 => ?_
    have hγT := H_lt hL (fun x hx => hx.trans hεT) h2
    have hE := h1.ex
    have c := C_mem hL hE hγT
    have hγ := h3 (c.1.trans h4)
    have hη : η < T := by
      by_contra h5
      have h6 : C T T 0 ≤ C T T γ := C_mono hL ET hγT (Ordinal.zero_le _)
      rcases (not_lt.1 h5).lt_or_eq with h7 | h7
      · have hl := ((A.iff.1 (Lv.iff.1 c.2.2).1).1 ((Ordinal.zero_le _).trans_lt h7).ne').limit ((Ordinal.zero_le _).trans_lt c.1)
        have hc : Co T (C T η γ) T := by have := twr_G hL (Q_lt hT (show (1 : Ordinal.{0}) < C T η γ from hl.one_lt)) 1; rwa [twr_one] at this
        exact absurd (h6.trans_lt (C_closed hL hE hγT h7 hc c.1)) h4.not_lt
      · rw [← h7] at h4; exact absurd h6 (not_le.2 h4)
    have hηe : η < eps := by
      rcases eq_or_ne η 0 with rfl | h0
      · exact e0
      · have h5 := h1.digit hT hη h0
        exact h5.1.2 (lt_of_lt_of_le h5.2 hs)
    refine (C_mono hL hE ((max_lt hηe hγ).trans hεT) (le_max_right η γ)).trans_lt ?_
    rw [C_low hL (le_max_left _ _) ((max_lt hηe hγ).trans hεT)]
    exact ea _ (max_lt hηe hγ) _ hηe
  have EΩ : Ex T (C T T 0) := G.of_lt hΩT trivial
  have le : C T (C T T 0) 0 ≤ eps := by
    refine C_le e0 (G.of_lt hΩT ?_) ((Lv.dig hL hΩT).2 (A.iff.2 ⟨fun _ => pos0.2 fun a ha => ⟨_, trivial, Order.lt_succ a, el.succ_lt ha⟩, fun α' h h' => pos0.2 fun a ha => ?_⟩))
    · have := twr_G hL (T := T) (X := H T (C T T 0) (Iio eps) ∩ Iio (C T T 0)) ⟨H_sub hT el.one_lt, hΩ.limit.one_lt⟩ 1
      rw [twr_one] at this
      exact h_C hT this (h_zero hT)
    · have hα' : α' < eps := by
        rcases eq_or_ne α' 0 with rfl | h0
        · exact e0
        · exact hull α' h.le α' (h'.digit hT (h.trans hΩT) h0).1 h
      have hm := max_lt ha hα'
      have hE' : Ex T α' := G.of_lt (hα'.trans hεT) trivial
      obtain ⟨g1, g2, g3⟩ := C_mem hL hE' (hm.trans hεT)
      refine ⟨C T α' (max a α'), Lv.up hT hL.limit _ _ 0 ((Ordinal.zero_le _).trans_lt g1) (g2.inter hT hE'.mc) g3, (le_max_left _ _).trans_lt g1, ?_⟩
      rw [C_low hL (le_max_right _ _) (hm.trans hεT)]; exact ea _ hm _ hα'
  refine le_antisymm le (csInf_le' ⟨(C_mem hL EΩ hL.limit.pos).1, fun x hx => ?_⟩)
  have hxe := hx.trans_le le
  have := C_closed hL EΩ hL.limit.pos (hxe.trans_le e1) (G.of_lt (hxe.trans hεT) (Q_lt hT hx)) hx
  rw [C_low hL le_rfl (hxe.trans hεT)] at this
  exact (le_add_left _ _).trans_lt this

/-! ## The values `C(T↑↑n, 0)` and the ordinals of `KP + Π_N`-reflection -/
theorem C_tower_pos (n : ℕ) {β : Ordinal.{0}} (hβ : β < T) : Pos n (C T (twr T n) β) univ := by
  have h := C_mem hL (twr_G hL (X := univ) trivial n) hβ
  have := (Lv_twr hL ((Ordinal.zero_le _).trans_lt h.1) n 0).1 h.2.2
  rwa [Nat.zero_add] at this
/-- `K = C(T↑↑(N-1), 0)` satisfies the hypothesis of the main theorem for `N`. -/
def bigC {N : ℕ} (hN : 3 ≤ N) : Own.Big N := ⟨C T (twr T (N - 1)) 0, hN, C_tower_pos hL _ hL.limit.pos⟩
/-- `|KP + Π_N-reflection| = ψ_Ω(ε_{K+1})` for `K = C(T↑↑(N-1), 0)`. This is a statement about `ψ`, with `K` a value of `C`; the limit of the function `C` is not determined here. -/
theorem PTO_bigC {N : ℕ} (hN : 3 ≤ N) : PTO N = Own.limO (bigC hL hN) := Nt.exact_own _
end
/-- One measurable cardinal is enough. -/
theorem Large.of_measurable {U : Ultrafilter Ordinal.{0}} (h : Own.NU T U) : Large T := fun n => h.posn (n + 1)
end ROCF.Single
