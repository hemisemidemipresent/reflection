import ReflectionOCF.Properties.Existence
import ReflectionOCF.Definition.NaturalSum

/-! # Ordinal arithmetic for the hulls: ordinary sums and summands, the Veblen function, cardinals -/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false

/-! ## Ordinary sums `c + ω^a` -/
theorem mul_succ' {e q : Ordinal.{0}} : ω ^ e * (q + 1) = (ω ^ e * q) ♯ ω ^ e := by
  have hw : 0 < ω ^ e := opow_pos _ omega0_pos
  obtain ⟨p, r, hr, rfl⟩ := div_dec (x := q) omega0_pos
  obtain ⟨k, rfl⟩ := lt_omega0.1 hr
  have e1 : ∀ x : Ordinal.{0}, ω ^ e * (ω * p + x) = ω ^ Order.succ e * p + ω ^ e * x := fun x => by rw [mul_add, ← mul_assoc, ← opow_succ]
  have lt : ∀ k : ℕ, ω ^ e * k < ω ^ Order.succ e := fun k => by rw [opow_succ]; exact (mul_lt_mul_iff_left hw).2 (nat_lt_omega0 k)
  rw [add_assoc, e1, e1, nadd_low (np_pow _) p _ (lt k) _ (by simpa using lt 1)]
  congr 1
  apply le_antisymm
  · rw [mul_add, mul_one]; exact add_le_nadd _ _
  · have := nadd_mul (np_pow e) hw k 1 0 hw 0 hw
    simp only [add_zero, nadd_zero, Nat.cast_one, mul_one] at this
    exact_mod_cast this
/-- Summands of `c + ω^a`. -/
theorem pc_up {c a p : Ordinal.{0}} (h : Pc (c + ω ^ a) p) : p = ω ^ a ∨ Pc c p := by
  have hw : 0 < ω ^ a := opow_pos _ omega0_pos
  obtain ⟨q, r, hr, rfl⟩ := div_dec (x := c) hw
  have e : ω ^ a * q + r + ω ^ a = (ω ^ a * q) ♯ ω ^ a := by
    rw [← mul_succ', mul_add, mul_one, add_assoc]; congr 1
    exact ((add_le_iff (opow_pos _ omega0_pos).ne').2 fun x hx => (add_le_nadd r x).trans_lt (np_pow a _ hr _ hx)).antisymm (le_add_left _ _)
  rw [e] at h
  rcases pc_add.1 h with h | h
  · rw [nadd_dec (np_pow a) hr]; exact Or.inr (pc_add.2 (Or.inl h))
  · exact Or.inl (pc_pow h)
/-- `r < c + ω^a` gives `r ≤ c` or `r ≤ c + ω^e·n < c + ω^a` with a summand `ω^e` of `r`. -/
theorem up_cases {c a r : Ordinal.{0}} (h : r < c + ω ^ a) : r ≤ c ∨ ∃ e < a, ∃ n : ℕ, r ≤ c + ω ^ e * n ∧ Pc r (ω ^ e) := by
  rcases le_or_lt r c with h1 | h1
  · exact Or.inl h1
  right
  obtain ⟨d, rfl⟩ : ∃ d, r = c + d := ⟨r - c, (Ordinal.add_sub_cancel_of_le h1.le).symm⟩
  have hd : d < ω ^ a := (add_lt_add_iff_left _).1 h
  have hd0 : d ≠ 0 := by rintro rfl; rw [add_zero] at h1; exact lt_irrefl _ h1
  have hw : 0 < ω ^ log ω d := opow_pos _ omega0_pos
  have h2 := opow_log_le_self ω hd0
  have h3 := lt_opow_succ_log_self one_lt_omega0 d
  obtain ⟨q, s, hs, h4⟩ := div_dec (x := d) hw
  obtain ⟨q0, r0, hr0, h5⟩ := div_dec (x := c) hw
  generalize log ω d = e at *
  rw [opow_succ] at h3
  obtain ⟨j, rfl⟩ := lt_omega0.1 ((mul_lt_mul_iff_left hw).1 (((le_add_right _ s).trans h4.ge).trans_lt h3))
  have hj : j ≠ 0 := by rintro rfl; rw [Nat.cast_zero, mul_zero, zero_add] at h4; exact absurd h2 (not_le.2 (h4 ▸ hs))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  refine ⟨e, (opow_lt_opow_iff_right one_lt_omega0).1 (h2.trans_lt hd), j + 2, ?_, ?_⟩
  · refine (add_le_add_iff_left _).2 ?_
    rw [h4, show ((j + 2 : ℕ) : Ordinal.{0}) = ((j.succ : ℕ) : Ordinal.{0}) + 1 from Nat.cast_succ (j + 1), mul_add, mul_one]
    exact (add_le_add_iff_left _).2 hs.le
  · have ab : r0 + ω ^ e = ω ^ e :=
      ((add_le_iff (opow_pos _ omega0_pos).ne').2 fun x hx => (add_le_nadd r0 x).trans_lt (np_pow e _ hr0 _ hx)).antisymm (le_add_left _ _)
    have e2 : c + d = ω ^ e * (q0 + j + 1) + s := by
      rw [h4, h5, show ((j.succ : ℕ) : Ordinal.{0}) = 1 + (j : Ordinal.{0}) by rw [Nat.succ_eq_add_one, Nat.add_comm]; push_cast; rfl]
      have : (1 : Ordinal.{0}) + j = j + 1 := by exact_mod_cast Nat.add_comm 1 j
      rw [add_assoc q0, ← this, mul_add, mul_add, mul_one, ← add_assoc, ← add_assoc, add_assoc _ r0, ab]
      simp only [add_assoc]; rw [mul_add, mul_one, add_assoc]
    rw [e2, nadd_dec (np_pow e) hs, mul_succ']
    exact pc_add.2 (Or.inl (pc_add.2 (Or.inr (pc_self e))))
theorem up_iter {c e : Ordinal.{0}} : ∀ n : ℕ, (fun x => x + ω ^ e)^[n] c = c + ω ^ e * n
  | 0 => by simp
  | n + 1 => by rw [Function.iterate_succ_apply', up_iter n, add_assoc]; push_cast; rw [mul_add, mul_one]

/-! ## The Veblen function -/
theorem _root_.ROCF.Rg.veb {π : Ordinal.{0}} (h : Rg π) : ∀ a < π, ∀ b < π, veblen a b < π := by
  have hc : ∃ c : Cardinal.{0}, c.IsRegular ∧ ℵ₀ < c ∧ π = c.ord := by obtain ⟨c, h1, h2, h3⟩ := h; exact ⟨c, h1, h2, h3⟩
  obtain ⟨c, h1, h2, rfl⟩ := hc
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  intro ha b hb
  rcases eq_or_ne a 0 with rfl | h0
  · rw [veblen_zero_apply]
    exact principal_opow_ord h1.aleph0_le (h.omega_lt) hb
  have e : veblen a = derivFamily fun x : a.toType => veblen (tp x) := by
    rw [veblen_of_ne_zero h0, derivFamily_eq_enumOrd fun _ => isNormal_veblen _, derivFamily_eq_enumOrd fun _ => isNormal_veblen _]
    refine congrArg enumOrd (Set.ext fun z => ?_)
    rw [mem_iInter, mem_iInter]
    refine ⟨fun h x => h ⟨tp x, tp_lt x⟩, fun h x => ?_⟩
    obtain ⟨y, hy⟩ := tp_surj x.2; rw [← hy]; exact h y
  rw [e]
  refine derivFamily_lt_ord h1 ?_ h2.ne' (fun x y hy => ih _ (tp_lt x) ((tp_lt x).trans ha) y hy) hb
  rw [mk_toType]; exact Cardinal.lt_ord.1 ha
theorem _root_.ROCF.Rg.nadd {π : Ordinal.{0}} (h : Rg π) {a b : Ordinal.{0}} (ha : a < π) (hb : b < π) : a ♯ b < π := by
  obtain ⟨c, h1, h2, rfl⟩ := id h
  have e : ω ^ c.ord = c.ord := by
    refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    exact ((isNormal_opow one_lt_omega0).2 _ h.limit _).2 fun x hx => (principal_opow_ord h1.aleph0_le h.omega_lt hx).le
  exact e ▸ np_pow c.ord a (e.symm ▸ ha) b (e.symm ▸ hb)
theorem _root_.ROCF.Rg.wpow {π : Ordinal.{0}} (h : Rg π) {a : Ordinal.{0}} (ha : a < π) : ω ^ a < π := by
  have := h.veb 0 h.limit.pos a ha; rwa [veblen_zero_apply] at this

/-! ## Closed ordinals -/
/-- Closed under `♯` and the Veblen function. -/
structure SC (p : Ordinal.{0}) : Prop where
  pos : 0 < p
  add : NP p
  veb : ∀ a < p, ∀ b < p, veblen a b < p
theorem _root_.ROCF.Rg.sc {π : Ordinal.{0}} (h : Rg π) : SC π := ⟨h.limit.pos, fun _ ha _ hb => h.nadd ha hb, h.veb⟩
theorem SC.pow {p : Ordinal.{0}} (h : SC p) {a : Ordinal.{0}} (ha : a < p) : ω ^ a < p := by
  have := h.veb 0 h.pos a ha; rwa [veblen_zero_apply] at this
theorem SC.eq {p : Ordinal.{0}} (h : SC p) : ω ^ p = p := by
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  by_contra h1
  rw [not_le] at h1
  rcases eq_or_ne p 0 with rfl | h0
  · exact lt_irrefl _ h.pos
  obtain ⟨e, y, h2, h3⟩ := pc_ex h0
  have h4 : p = ω ^ e := by
    refine (h2 ▸ le_self_nadd).lt_or_eq.elim (fun h4 => absurd h2 (h.add _ h4 _ h3).ne') Eq.symm
  have h5 : e < p := by
    refine lt_of_le_of_ne (h4 ▸ right_le_opow _ one_lt_omega0) ?_
    rintro rfl; rw [← h4] at h1; exact lt_irrefl _ h1
  exact absurd h4 (h.pow h5).ne'
theorem SC.one_lt {p : Ordinal.{0}} (h : SC p) : 1 < p := by simpa using h.pow h.pos
theorem SC.of_add {p x y : Ordinal.{0}} (h : SC p) (e : x ♯ y = p) : x = p ∨ y = p := by
  by_contra h1
  rw [not_or] at h1
  exact absurd e (h.add _ (lt_of_le_of_ne (e ▸ le_self_nadd) h1.1) _ (lt_of_le_of_ne (e ▸ le_nadd_self) h1.2)).ne
theorem SC.of_pow {p x : Ordinal.{0}} (h : SC p) (e : ω ^ x = p) : x = p := by
  by_contra h1
  exact absurd e (h.pow (lt_of_le_of_ne (e ▸ right_le_opow _ one_lt_omega0) h1)).ne
theorem SC.of_veb {p x y : Ordinal.{0}} (h : SC p) (e : veblen x y = p) : x = p ∨ y = p := by
  by_contra h1
  rw [not_or] at h1
  exact absurd e (h.veb _ (lt_of_le_of_ne (e ▸ left_le_veblen _ _) h1.1) _ (lt_of_le_of_ne (e ▸ right_le_veblen _ _) h1.2)).ne
theorem veb_pow (x y : Ordinal.{0}) : ∃ e : Ordinal.{0}, veblen x y = ω ^ e := by
  rcases eq_or_ne x 0 with rfl | h
  · exact ⟨y, veblen_zero_apply y⟩
  · exact ⟨veblen x y, by rw [← veblen_zero_apply, veblen_veblen_of_lt (Ordinal.pos_iff_ne_zero.2 h)]⟩

theorem add_pow {x y e : Ordinal.{0}} (h : x ♯ y = ω ^ e) : x = ω ^ e ∨ y = ω ^ e := by
  by_contra h1
  rw [not_or] at h1
  exact absurd h (np_pow e _ (lt_of_le_of_ne (h ▸ le_self_nadd) h1.1) _ (lt_of_le_of_ne (h ▸ le_nadd_self) h1.2)).ne

/-! ## Cardinals -/
theorem rg_nxt (x : Ordinal.{0}) : Rg (nxt x) :=
  ⟨_, isRegular_succ (le_max_left _ _), (Order.lt_succ_of_le (le_max_left _ _)), rfl⟩
theorem lt_nxt (x : Ordinal.{0}) : x < nxt x := Cardinal.lt_ord.2 (Order.lt_succ_of_le (le_max_right _ _))
theorem nxt_le {x π : Ordinal.{0}} (h : Rg π) (hx : x < π) : nxt x ≤ π := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  exact Cardinal.ord_le_ord.2 (Order.succ_le_of_lt (max_lt h2 (Cardinal.lt_ord.1 hx)))
/-- `|x|` as an ordinal. -/
def crd (x : Ordinal.{0}) : Ordinal.{0} := x.card.ord
theorem crd_le (x : Ordinal.{0}) : crd x ≤ x := ord_card_le x
theorem crd_crd (x : Ordinal.{0}) : crd (crd x) = crd x := by unfold crd; rw [Cardinal.card_ord]
theorem crd_mono {x y : Ordinal.{0}} (h : x ≤ y) : crd x ≤ crd y := Cardinal.ord_le_ord.2 (Ordinal.card_le_card h)
theorem _root_.ROCF.Rg.crd {π : Ordinal.{0}} (h : Rg π) : crd π = π := by obtain ⟨c, h1, h2, rfl⟩ := h; unfold ROCF.Own.crd; rw [Cardinal.card_ord]
theorem _root_.ROCF.Rg.le_crd {π x : Ordinal.{0}} (h : Rg π) (hx : π ≤ x) : π ≤ ROCF.Own.crd x := h.crd ▸ crd_mono hx
theorem nxt_crd (x : Ordinal.{0}) : nxt (crd x) = nxt x := by unfold nxt crd; rw [Cardinal.card_ord]
theorem crd_nxt (x : Ordinal.{0}) : crd (nxt x) = nxt x := (rg_nxt x).crd
/-- Above some regular uncountable cardinal, `nxt` determines the cardinality. -/
theorem nxt_inj {π x y : Ordinal.{0}} (hπ : Rg π) (hx : π ≤ x) (h : nxt x = nxt y) : crd x = crd y := by
  have h1 : max ℵ₀ x.card = max ℵ₀ y.card := Order.succ_injective (Cardinal.ord_injective h)
  obtain ⟨c, h2, h3, rfl⟩ := hπ
  have h4 : ℵ₀ < x.card := h3.trans_le (Cardinal.ord_le.1 hx)
  rw [max_eq_right h4.le] at h1
  rcases max_choice ℵ₀ y.card with h5 | h5
  · rw [h5] at h1; exact absurd h1 h4.ne'
  · rw [h5] at h1; unfold crd; rw [h1]
/-- `f` with values of size at most that of the arguments: from closure under `f` of the regular cardinals. -/
theorem crd_bd {π z m : Ordinal.{0}} (hπ : Rg π) (hz : π ≤ z) (hm : m ≤ z) (h : ∀ ρ, Rg ρ → m < ρ → z < ρ) : crd z = crd m := by
  have h1 : z < nxt m := h _ (rg_nxt m) (lt_nxt m)
  have h2 : π ≤ m := by
    by_contra h2; exact absurd (h1.trans_le (nxt_le hπ (not_le.1 h2))) (not_lt.2 hz)
  refine le_antisymm ?_ (crd_mono hm)
  refine Cardinal.ord_le_ord.2 ?_
  obtain ⟨c, h3, h4, rfl⟩ := hπ
  have h5 : ℵ₀ ≤ m.card := h4.le.trans (Cardinal.ord_le.1 h2)
  have := Cardinal.lt_ord.1 h1
  rw [max_eq_right h5] at this; exact Order.lt_succ_iff.1 this
theorem max_eq' (x y : Ordinal.{0}) : max x y = x ∨ max x y = y := max_choice x y
theorem crd_add {π x y : Ordinal.{0}} (hπ : Rg π) (h : π ≤ x ♯ y) : crd (x ♯ y) = crd (max x y) :=
  crd_bd hπ h (max_le le_self_nadd le_nadd_self) fun ρ hρ h1 => hρ.nadd ((le_max_left _ _).trans_lt h1) ((le_max_right _ _).trans_lt h1)
theorem crd_veb {π x y : Ordinal.{0}} (hπ : Rg π) (h : π ≤ veblen x y) : crd (veblen x y) = crd (max x y) :=
  crd_bd hπ h (max_le (left_le_veblen _ _) (right_le_veblen _ _)) fun ρ hρ h1 => hρ.veb _ ((le_max_left _ _).trans_lt h1) _ ((le_max_right _ _).trans_lt h1)
theorem crd_pow {π x : Ordinal.{0}} (hπ : Rg π) (h : π ≤ ω ^ x) : crd (ω ^ x) = crd x :=
  crd_bd hπ h (right_le_opow _ one_lt_omega0) fun ρ hρ h1 => hρ.wpow h1
end ROCF.Own
