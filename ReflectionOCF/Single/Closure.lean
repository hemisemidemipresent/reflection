import ReflectionOCF.Single.Arguments

/-!
# Hulls at a collapse

`H_close`: elements of `H_u(κ)` below `C(ρ + T^γ, β)` are below `κ`, for a collapse `κ` of stage `u`. `Cp_mem`: hulls are closed under Cantor exponents.
`SU a d`: limit codes of stages.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {X : Set Ordinal.{0}}

/-! ## Cantor exponents -/
/-- `y` is an exponent in the Cantor normal form of `x`. -/
def Cp (x y : Ordinal.{0}) : Prop := ∃ q, x / ω ^ y = Order.succ q
theorem wpos (y : Ordinal.{0}) : 0 < (ω : Ordinal.{0}) ^ y := opow_pos y omega0_pos
theorem Cp.le {x y : Ordinal.{0}} (h : Cp x y) : ω ^ y ≤ x := by
  by_contra h1
  obtain ⟨q, h⟩ := h
  rw [div_eq_zero_of_lt (not_le.1 h1)] at h; exact (Ordinal.succ_ne_zero q) h.symm
theorem Cp.zero {y : Ordinal.{0}} (h : Cp 0 y) : False := absurd h.le (not_le.2 (wpos y))
theorem Cp.pow {γ η y : Ordinal.{0}} (h : Cp (γ + ω ^ η) y) : y = η ∨ Cp γ y := by
  have e := div_add_mod γ (ω ^ y)
  have hr := mod_lt γ (wpos y).ne'
  set r := γ % ω ^ y
  set q := γ / ω ^ y with hq
  rcases lt_trichotomy y η with h1 | h1 | h1
  · exfalso
    obtain ⟨p, hp⟩ := h
    have e1 : r + ω ^ η = ω ^ η := add_omega0_opow (hr.trans_le (opow_le_opow_right omega0_pos h1.le))
    have e2 : ω ^ η = ω ^ y * ω ^ (η - y) := by rw [← opow_add, Ordinal.add_sub_cancel_of_le h1.le]
    have h2 : η - y ≠ 0 := fun h => absurd (Ordinal.sub_eq_zero_iff_le.1 h) (not_le.2 h1)
    rw [← e, add_assoc, e1, mul_add_div _ (wpos y).ne', e2, mul_div_cancel _ (wpos y).ne'] at hp
    have h3 : IsLimit (q + ω ^ (η - y)) := isLimit_add q (isLimit_opow_left isLimit_omega0 h2)
    rw [hp] at h3; exact not_succ_isLimit p h3
  · exact Or.inl h1
  · right
    obtain ⟨p, hp⟩ := h
    have h2 : r + ω ^ η < ω ^ y := principal_add_omega0_opow y hr ((opow_lt_opow_iff_right one_lt_omega0).2 h1)
    rw [← e, add_assoc, mul_add_div _ (wpos y).ne', div_eq_zero_of_lt h2, add_zero] at hp
    exact ⟨p, hp⟩
theorem Cp.self {y b : Ordinal.{0}} (hb : b < ω ^ Order.succ y) : Cp (ω ^ y + b) y := by
  have h1 : b / ω ^ y < ω := (div_lt (wpos y).ne').2 (by rwa [← opow_succ])
  obtain ⟨n, hn⟩ := lt_omega0.1 h1
  refine ⟨n, ?_⟩
  have := mul_add_div (1 : Ordinal.{0}) (wpos y).ne' b
  rw [mul_one] at this; rw [this, hn]
  norm_cast; rw [Nat.add_comm]; rfl
theorem Cp.right {y y' b : Ordinal.{0}} (h : Cp b y') (hy : y' ≤ y) : Cp (ω ^ y + b) y' := by
  obtain ⟨p, hp⟩ := h
  have e2 : ω ^ y = ω ^ y' * ω ^ (y - y') := by rw [← opow_add, Ordinal.add_sub_cancel_of_le hy]
  exact ⟨ω ^ (y - y') + p, by rw [e2, mul_add_div _ (wpos y').ne', hp, add_succ]⟩
theorem eps_eq {v : Ordinal.{0}} (h : IsLimit v ∧ ∀ x < v, ω ^ x < v) : ω ^ v = v :=
  le_antisymm ((opow_le_of_limit omega0_ne_zero h.1).2 fun b hb => (h.2 b hb).le) (right_le_opow v one_lt_omega0)
theorem Cp.eps {v y : Ordinal.{0}} (hv : ω ^ v = v) (h : Cp v y) : y = v := by
  have h1 : Cp (0 + ω ^ v) y := by rwa [zero_add, hv]
  exact h1.pow.resolve_right fun h => h.zero

section
variable (hL : Large T)
include hL
theorem Cp_mem {S κ x y : Ordinal.{0}} (hκ : κ ≤ T) (hx : x ∈ H T S (Iio κ)) (h : Cp x y) : y ∈ H T S (Iio κ) := by
  have hT := hL.one
  revert y
  refine H_ind hT (P := fun x => ∀ {y}, Cp x y → y ∈ H T S (Iio κ)) hx (fun x hx y h => ?_) (fun h => h.zero.elim) fun η γ h1 hγ ih y h => ?_
  · exact H_sub hT (((right_le_opow y one_lt_omega0).trans h.le).trans_lt hx)
  have hγT : γ < T := H_lt hL (fun y (hy : y < κ) => lt_of_lt_of_le hy hκ) hγ
  have hv : C T η γ ∈ H T S (Iio κ) := h_C hT (h1.mono fun c hc _ => ⟨hc.1.1, hc.2⟩) hγ
  have ev : (∀ x < C T η γ, x < η) → y ∈ H T S (Iio κ) := fun h2 => by
    have h0 : 0 < η := (Ordinal.zero_le γ).trans_lt (h2 γ (C_mem hL h1.ex hγT).1)
    rw [Cp.eps (eps_eq (C_eps hL h1.ex h0 hγT h2)) h]; exact hv
  rcases lt_or_ge η T with hη | hη
  · rcases le_or_gt (C T η γ) η with h2 | h2
    · exact ev fun x hx => hx.trans_le h2
    rcases le_or_gt η γ with h3 | h3
    · have ηm : η ∈ H T S (Iio κ) := by
        rcases eq_or_ne η 0 with h0 | h0
        · rw [h0]; exact h_zero hT
        · exact (h1.digit hT hη h0).1.1
      rw [C_low hL h3 hγT] at h
      rcases h.pow with rfl | h
      exacts [ηm, ih h]
    · have h4 := (h1.digit hT hη h3.ne_bot).1
      rw [C_const hL h1.ex hη h3.le h2, C_low hL le_rfl hη] at h
      rcases h.pow with rfl | h
      exacts [h4.1, h4.2 h]
  · exact ev fun x hx => (hx.trans (C_lt hL h1.ex hγT)).trans_le hη
/-- The first argument of a value in a hull. -/
theorem C_inv {S κ η γ : Ordinal.{0}} (hκ : κ ≤ T) (hη : Ex T η) (hγ : γ < T) (h1 : κ ≤ C T η γ) (h : C T η γ ∈ H T S (Iio κ)) : G T (H T S (Iio κ) ∩ Iio S) η := by
  obtain ⟨g1, g2⟩ := Lst.nb hL hη hγ
  rw [← g2] at h h1
  exact ((H_normal hL hκ hη ((nb_mem hL hη hγ).2.trans_lt hγ) g1 h1).1 h).1
theorem G.T_inv {a : Ordinal.{0}} (ha : a < T) (h : G T X (T + a)) : a = 0 ∨ a ∈ X := by
  have h1 := (h.inv hL.one (a := 1) (b := 1) (c := a) zero_lt_one hL.one (by rwa [opow_one]) (by rw [opow_one, mul_one])).2.2
  exact or_iff_not_imp_left.2 fun h0 => h1.digit hL.one ha h0

/-- **Hulls at a collapse.** -/
theorem H_close {ρ γ γ' u β β' κ : Ordinal.{0}} (hA : Ar T ρ γ) (h0 : γ ≠ 0) (hu : u < T) (hA' : Ar T (nr T ρ γ u) γ') (hβ : β < T) (hβ' : β' < T)
    (hκ : κ = C T (nr T ρ γ u + T ^ γ') β') (h1 : β < κ) (h2 : Co T κ (ρ + T ^ γ)) : ∀ x, x ∈ H T u (Iio κ) → x < C T (ρ + T ^ γ) β → x < κ := by
  have hT := hL.one; have hl := hL.limit
  have hκT : κ < T := hκ ▸ C_lt hL (hA'.ex hT hl) hβ'
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  intro hx hlt
  by_contra h3
  have h3 := not_lt.1 h3
  have nf := H_NF hL hκT.le hx
  generalize hv : x = v at nf
  cases nf with
  | base h => exact absurd (hv ▸ h) h3.not_lt
  | zero => exact absurd ((Ordinal.zero_le β).trans_lt h1) (not_lt.2 (hv ▸ h3))
  | @col η b U hU hη hb hl' =>
    subst hv
    have bH := hb.mem hT
    have bT : b < T := H_lt hL (fun y (hy : y < κ) => hy.trans hκT) bH
    have xT := C_lt hL hη.ex bT
    obtain ⟨x1, x2, _⟩ := C_mem hL hη.ex bT
    have bκ := ih b x1 bH (x1.trans hlt)
    have hc : Co T κ η := (hη.inter hT x2).mono fun c hc _ => by
      by_contra h4
      rcases ((hU c hc.1.1).main hL hκT.le fun t _ z hz x hx => H_NF hL hz hx).2.2 c hc.1.2 _ xT.le h3 κ hc.2 with h5 | ⟨y, ⟨y1, _⟩, k1, k2, _⟩
      · exact h4 h5
      · exact absurd (ih y k2 (y1.mem hT) (k2.trans hlt)) k1.not_lt
    exact absurd (close hL hA h0 hu hA' hβ hβ' hκ h1 h2 (hη.mono fun c hc _ => (show c < u from hc.2).le) hc bκ hlt) h3.not_lt

/-! ## Limit codes of stages -/
def SU (T Λ a d : Ordinal.{0}) : Ordinal.{0} := Us T Λ a (Order.succ d)
variable {Λ a a' d d' : Ordinal.{0}} (hΛ : Λ < T) (hΛl : IsLimit Λ)
include hΛ hΛl
theorem SU_lim (ha : a < Λ) (hd : d < Λ) : IsLimit (SU T Λ a d) := by
  unfold SU; rw [Us_eq hL hΛ ha (hΛl.succ_lt hd)]
  exact isLimit_add _ (isLimit_opow_left isLimit_omega0 (Ordinal.succ_ne_zero d))
theorem Rs_lt_SU (ha : a < Λ) (hd : d < Λ) : Rs T Λ a < SU T Λ a d := Rs_lt_Us hL hΛ ha (hΛl.succ_lt hd)
theorem gt_SU (ha : a < Λ) (hd : d < Λ) : Λ < SU T Λ a d := (Rs_gt hL hΛ ha).1.trans (Rs_lt_SU hL hΛ hΛl ha hd)
theorem SU_T (ha : a < Λ) (hd : d < Λ) : SU T Λ a d < T := Us_T hL hΛ ha (hΛl.succ_lt hd)
theorem SU_lt (h : a < a' ∨ a = a' ∧ d < d') (ha' : a' < Λ) (hd : d < Λ) (hd' : d' < Λ) : SU T Λ a d < SU T Λ a' d' :=
  (lt_add_of_pos_right _ omega0_pos).trans_le (Us_lt hL hΛ (h.imp id fun h => ⟨h.1, Order.succ_lt_succ h.2⟩) ha' (hΛl.succ_lt hd) (hΛl.succ_lt hd'))
theorem SU_lt_Rs (h : a < a') (ha' : a' < Λ) (hd : d < Λ) : SU T Λ a d < Rs T Λ a' := Us_lt_Rs hL hΛ h ha' (hΛl.succ_lt hd)
theorem Rs_mem {S κ : Ordinal.{0}} (hS : Λ < S) (hm : Λ ∈ H T S (Iio κ)) (ha : a < Λ) (h : a ∈ H T S (Iio κ)) : Rs T Λ a ∈ H T S (Iio κ) :=
  h_C hL.one (G.T_add hL (ha.trans hΛ) ⟨one_mem hL, hΛl.one_lt.trans hS⟩ ⟨h, ha.trans hS⟩) hm
theorem SU_mem {S κ : Ordinal.{0}} (hS : Λ < S) (hm : Λ ∈ H T S (Iio κ)) (ha : a < Λ) (h : a ∈ H T S (Iio κ)) (hd : d < Λ) (h' : d ∈ H T S (Iio κ)) : SU T Λ a d ∈ H T S (Iio κ) :=
  h_C hL.one (G.of_lt ((hΛl.succ_lt hd).trans hΛ) ⟨succ_mem hL h', (hΛl.succ_lt hd).trans hS⟩) (Rs_mem hL hΛ hΛl hS hm ha h)
theorem SU_inv {S κ : Ordinal.{0}} (hκ : κ ≤ Λ) (ha : a < Λ) (hd : d < Λ) (h : SU T Λ a d ∈ H T S (Iio κ)) : a ∈ H T S (Iio κ) ∧ d ∈ H T S (Iio κ) := by
  have hκT := hκ.trans hΛ.le
  have hd' := hΛl.succ_lt hd
  obtain ⟨r1, r2, r3⟩ := Rs_gt hL hΛ ha
  have hE : Ex T (T + a) := G.T_add hL (ha.trans hΛ) trivial trivial
  unfold SU at h; rw [Us_eq hL hΛ ha hd'] at h
  have e := eps_eq r3
  have hlt : ω ^ Order.succ d < ω ^ Rs T Λ a := (opow_lt_opow_iff_right one_lt_omega0).2 (hd'.trans r1)
  have h1 : Rs T Λ a ∈ H T S (Iio κ) := by
    refine Cp_mem hL hκT h ?_
    have := Cp.self (y := Rs T Λ a) (hlt.trans ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_succ _)))
    rwa [e] at this
  have h2 : Order.succ d ∈ H T S (Iio κ) := by
    refine Cp_mem hL hκT h ?_
    have := Cp.right (y := Rs T Λ a) (Cp.self (y := Order.succ d) (b := 0) (wpos _)) (hd'.trans r1).le
    rwa [e, add_zero] at this
  refine ⟨?_, pred_mem hL hκT (hd.trans hΛ) h2⟩
  rcases G.T_inv hL (ha.trans hΛ) (C_inv hL hκT hE hΛ (hκ.trans r1.le) h1) with h3 | h3
  · rw [h3]; exact h_zero hL.one
  · exact h3.1
end
end ROCF.Single
