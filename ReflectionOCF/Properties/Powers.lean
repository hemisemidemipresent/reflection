import ReflectionOCF.Properties.Hulls

/-!
# Powers of `ω` below `K`

The hulls are closed under `ω^x` by definition only for `x > K`. For `x < K` the powers are values of `ψ_π(b)`, `π = Ω` or `π = μ⁺`, `b < π`:
`val`: `ψ_Ω(b) = ω^{b}` and `ψ_{μ⁺}(b) = ω^{μ+1+b}`, except that the exponent is one larger if it has the form `ε + n` with an epsilon number `ε`.

* `h_powK`: `x ∈ H_s(X)`, `x < K` implies `ω^x ∈ H_s(X)`, if `s` is above the stages `b ≤ x`.
* `H_exp`: `ω^a ∈ H_s(CM X)` implies `a ∈ H_s(CM X)`.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Uncountable cardinals -/
def Om1 : Ordinal.{0} := nxt 0
def IsCd (x : Ordinal.{0}) : Prop := crd x = x ∧ Om1 ≤ x
theorem _root_.ROCF.Rg.om_le {π : Ordinal.{0}} (h : Rg π) : Om1 ≤ π := nxt_le h h.limit.pos
theorem _root_.ROCF.Rg.cd {π : Ordinal.{0}} (h : Rg π) : IsCd π := ⟨h.crd, h.om_le⟩
theorem IsCd.np {x : Ordinal.{0}} (h : IsCd x) : ω ^ x = x ∧ NP x := by
  have h1 : ω < x := (rg_nxt 0).omega_lt.trans_le h.2
  have h2 : ω ^ x = x := by
    refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    have hx : ℵ₀ ≤ x.card := by rw [← Ordinal.card_omega0]; exact Ordinal.card_le_card h1.le
    have hl : IsLimit x := h.1 ▸ Cardinal.isLimit_ord hx
    refine ((isNormal_opow one_lt_omega0).2 _ hl _).2 fun y hy => ?_
    have e : x.card.ord = x := h.1
    have := principal_opow_ord hx (e.symm ▸ h1 : ω < x.card.ord) (e.symm ▸ hy : y < x.card.ord)
    exact (e ▸ this : ω ^ y < x).le
  exact ⟨h2, h2 ▸ np_pow x⟩
theorem IsCd.nxt_le {x y : Ordinal.{0}} (h : IsCd y) (hx : x < y) : nxt x ≤ y := by
  have e : y.card.ord = y := h.1
  rw [← e]
  refine Cardinal.ord_le_ord.2 (Order.succ_le_of_lt (max_lt ?_ ?_))
  · have := Ordinal.card_le_card h.2
    refine lt_of_lt_of_le ?_ this
    unfold Om1 nxt
    rw [Cardinal.card_ord]; exact Order.lt_succ_of_le (le_max_left _ _)
  · rw [← Cardinal.lt_ord, e]; exact hx

/-! ## Summands of ordinary sums -/
theorem add_split (a : Ordinal.{0}) {y : Ordinal.{0}} (hy : y ≠ 0) : ∃ a', a + y = a' ♯ y ∧ ∀ p, Pc a' p → Pc a p := by
  have hw : 0 < ω ^ log ω y := opow_pos _ omega0_pos
  have h2 := opow_log_le_self ω hy
  have h3 := lt_opow_succ_log_self one_lt_omega0 y
  obtain ⟨q, s, hs, h4⟩ := div_dec (x := y) hw
  obtain ⟨q0, r0, hr0, h5⟩ := div_dec (x := a) hw
  generalize log ω y = e at *
  rw [opow_succ] at h3
  obtain ⟨j, rfl⟩ := lt_omega0.1 ((mul_lt_mul_iff_left hw).1 (((le_add_right _ s).trans h4.ge).trans_lt h3))
  have hj : j ≠ 0 := by rintro rfl; rw [Nat.cast_zero, mul_zero, zero_add] at h4; exact absurd h2 (not_le.2 (h4 ▸ hs))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have ab : r0 + ω ^ e = ω ^ e :=
    ((add_le_iff (opow_pos _ omega0_pos).ne').2 fun x hx => (add_le_nadd r0 x).trans_lt (np_pow e _ hr0 _ hx)).antisymm (le_add_left _ _)
  have e1 : (1 : Ordinal.{0}) + j = j + 1 := by exact_mod_cast Nat.add_comm 1 j
  have ej : ((j.succ : ℕ) : Ordinal.{0}) = 1 + j := by rw [e1]; exact Nat.cast_succ j
  have it : ∀ k : ℕ, ω ^ e * (q0 + k) = (ω ^ e * q0) ♯ (ω ^ e * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, mul_succ', ih, mul_succ', nadd_assoc]
  refine ⟨ω ^ e * q0, ?_, fun p hp => ?_⟩
  · have e2 : a + y = ω ^ e * (q0 + (j.succ : ℕ)) + s := by
      rw [h4, h5, ej, mul_add _ q0, mul_add, mul_one]
      simp only [add_assoc]; rw [← add_assoc r0, ab]
    have e3 : y = (ω ^ e * (j.succ : ℕ)) ♯ s := h4.trans (nadd_dec (np_pow e) hs)
    rw [e2, nadd_dec (np_pow e) hs, it, nadd_assoc, ← e3]
  · rw [h5, nadd_dec (np_pow e) hr0]; exact pc_add.2 (Or.inl hp)
theorem pc_tail {a y p : Ordinal.{0}} (h : Pc y p) : Pc (a + y) p := by
  by_cases hy : y = 0
  · subst hy; exact (pc_zero h).elim
  · obtain ⟨a', h1, _⟩ := add_split a hy; rw [h1]; exact pc_add.2 (Or.inr h)
theorem pc_sum {a y p : Ordinal.{0}} (h : Pc (a + y) p) : Pc a p ∨ Pc y p := by
  by_cases hy : y = 0
  · subst hy; rw [add_zero] at h; exact Or.inl h
  · obtain ⟨a', h1, h2⟩ := add_split a hy; rw [h1] at h; exact (pc_add.1 h).imp (h2 p) id

/-! ## The regular ordinals `Ω` and `μ⁺` -/
variable {N : ℕ} {K : Ordinal.{0}}
/-- `ψ_π(b)` -/
def nl : ℕ → Deg := fun _ => .nil
theorem code_nl : code N K nl = 0 := code_nil
theorem cfs_nl : cfs N nl = ∅ := by ext c; exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => absurd h id⟩
def Loc (K π e0 : Ordinal.{0}) : Prop := (π = Om1 ∧ e0 = 0) ∨ ∃ μ, IsCd μ ∧ μ < K ∧ π = nxt μ ∧ e0 = μ + 1
section
variable (hK : Rg K) (hK' : ∀ x < K, nxt x < K) {π e0 : Ordinal.{0}} (hL : Loc K π e0)
include hK hK' hL
theorem Loc.reg : RegK K π := by
  rcases hL with ⟨rfl, _⟩ | ⟨μ, _, h, rfl, _⟩
  exacts [⟨rg_nxt 0, (hK' 0 hK.limit.pos).le⟩, ⟨rg_nxt μ, (hK' μ h).le⟩]
theorem Loc.e0_lt : e0 < π := by
  have h := (Loc.reg hK hK' hL).1.limit
  rcases hL with ⟨_, rfl⟩ | ⟨μ, _, _, rfl, rfl⟩
  exacts [h.pos, by rw [add_one_eq_succ]; exact h.succ_lt (lt_nxt μ)]
theorem Loc.mem {e : Ordinal.{0}} {s : Stg} (h : e0 ≤ e) : π ∈ H N K s (Iio (ω ^ e)) := by
  rcases hL with ⟨rfl, _⟩ | ⟨μ, h1, h2, rfl, rfl⟩
  · exact h_nxt h_zero hK.limit.pos
  · refine h_nxt (H_sub _ _ ?_) h2
    show μ < ω ^ e
    exact (Order.lt_succ μ).trans_le ((add_one_eq_succ μ ▸ h).trans (right_le_opow _ one_lt_omega0))
theorem Loc.conv {e : Ordinal.{0}} {s : Stg} (h : π ∈ H N K s (Iio (ω ^ e))) (hcl : ∀ x ∈ H N K s (Iio (ω ^ e)), x < π → x < ω ^ e) : e0 ≤ e := by
  rcases hL with ⟨_, rfl⟩ | ⟨μ, h1, h2, rfl, rfl⟩
  · exact Ordinal.zero_le _
  suffices h3 : μ < ω ^ e by
    rw [add_one_eq_succ]; refine Order.succ_le_of_lt ?_
    rw [← h1.np.1] at h3; exact (opow_lt_opow_iff_right one_lt_omega0).1 h3
  have key : ∀ x ∈ H N K s (Iio (ω ^ e)), x = nxt μ → μ < ω ^ e := by
    intro x hx
    refine H_ind2 (P := fun x => x = nxt μ → μ < ω ^ e) hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro x hx rfl; exact (lt_nxt μ).trans hx
    · exact fun h => absurd (h ▸ lt_nxt μ : μ < 0) (Ordinal.not_lt_zero _)
    · exact fun h => absurd h (hK' μ h2).ne'
    · exact fun x y _ _ i1 i2 e => ((rg_nxt μ).sc.of_add e).elim i1 i2
    · exact fun x _ _ hx e => absurd e ((hK' μ h2).trans (lt_pow hx)).ne'
    · intro y hy _ _ e
      have h4 : μ ≤ y := by by_contra h5; exact absurd (h1.nxt_le (not_le.1 h5)) (not_le.2 (e ▸ lt_nxt μ))
      exact h4.trans_lt (hcl y hy (e ▸ lt_nxt y))
    · intro π' b ν h1 h2 h3 i1 _ h4 _ h5 h6 e
      rcases (psi_le (N := N) (K := K) π' ν b).lt_or_eq with h7 | h7
      · exact absurd e.symm (psi_nxt h4 h7 (e ▸ lt_nxt μ))
      · exact i1 (h7.symm.trans e)
  exact key _ h rfl
/-- Hulls at small stages below `π`. -/
theorem Loc.region {e b y : Ordinal.{0}} (h : e0 ≤ e) (hg : ∀ c < b, psi N K π nl c < ω ^ e) (hy : y ∈ H N K (st b 0) (Iio (ω ^ e))) : y < π → y < ω ^ e := by
  have hr := Loc.reg hK hK' hL
  refine H_ind2 (P := fun y => y < π → y < ω ^ e) hy ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x hx _ => hx
  · exact fun _ => opow_pos _ omega0_pos
  · exact fun h => absurd h (not_lt.2 hr.2)
  · exact fun x y _ _ i1 i2 h => np_pow e _ (i1 (le_self_nadd.trans_lt h)) _ (i2 (le_nadd_self.trans_lt h))
  · exact fun x _ _ hx h => absurd (h.trans_le hr.2) (not_lt.2 (lt_pow hx).le)
  · intro x _ _ hx h1
    rcases hL with ⟨rfl, _⟩ | ⟨μ, m1, m2, rfl, rfl⟩
    · exact absurd h1 (not_lt.2 ((rg_nxt x).om_le))
    · have h2 : x < μ := by
        by_contra h2
        have := nxt_le (rg_nxt x) ((not_lt.1 h2).trans_lt (lt_nxt x))
        exact absurd h1 (not_lt.2 this)
      refine (m1.nxt_le h2).trans_lt ?_
      rw [← m1.np.1]; exact (opow_lt_opow_iff_right one_lt_omega0).2 ((Order.lt_succ μ).trans_le (add_one_eq_succ μ ▸ h))
  · intro π' c ν _ _ _ i1 _ h4 _ h5 h6 hlt
    have hcb : c < b := by
      rcases st_lt.1 h6 with h | ⟨_, h⟩
      exacts [h, absurd h (Ordinal.not_lt_zero _)]
    rcases (psi_le (N := N) (K := K) π' ν c).lt_or_eq with h7 | h7
    swap; · rw [h7] at hlt ⊢; exact i1 hlt
    by_contra h8
    rw [not_lt] at h8
    have cd := psi_cand h7
    have hπ' : π' = π := by
      rcases hL with ⟨rfl, _⟩ | ⟨μ, m1, m2, rfl, rfl⟩
      · refine le_antisymm (not_lt.1 fun h9 => ?_) h4.1.om_le
        exact absurd (cd.cl _ (h_nxt h_zero hK.limit.pos) h9) (not_lt.2 hlt.le)
      · have hμ : μ < psi N K π' ν c := by
          refine lt_of_lt_of_le ?_ h8
          rw [← m1.np.1]; exact (opow_lt_opow_iff_right one_lt_omega0).2 ((Order.lt_succ μ).trans_le (add_one_eq_succ μ ▸ h))
        refine le_antisymm (not_lt.1 fun h9 => ?_) (nxt_le h4.1 (hμ.trans h7))
        exact absurd (cd.cl _ (h_nxt (H_sub _ _ hμ) m2) h9) (not_lt.2 hlt.le)
    subst hπ'
    have hν : ∀ i, 2 ≤ i → i < N → ν i = nl i := by
      intro i h9 h10
      by_contra h11
      have := (Mh.iff.1 (cd.mh i h9 h10)).1 h11
      obtain ⟨n, hn⟩ : ∃ n, i - 1 = n + 1 := ⟨i - 2, by omega⟩
      rw [hn] at this
      have hy := this.rg
      rcases hL with ⟨rfl, _⟩ | ⟨μ, m1, m2, rfl, rfl⟩
      · exact absurd hlt (not_lt.2 hy.om_le)
      · refine absurd hlt (not_lt.2 (nxt_le hy (lt_of_lt_of_le ?_ h8)))
        rw [← m1.np.1]; exact (opow_lt_opow_iff_right one_lt_omega0).2 ((Order.lt_succ μ).trans_le (add_one_eq_succ μ ▸ h))
    rw [psi_ext hν] at h8
    exact absurd (hg c hcb) (not_lt.2 h8)

/-! ## The values -/
omit hK hK' hL in
/-- `z = ε + n` with an epsilon number `ε ≥ e₀`. -/
def Tl (e0 z : Ordinal.{0}) : Prop := ∃ (ε : Ordinal.{0}) (n : ℕ), e0 ≤ ε ∧ ω ^ ε = ε ∧ z = ε + n
open Classical in
omit hK hK' hL in
def Ex (e0 z : Ordinal.{0}) : Ordinal.{0} := if Tl e0 z then z + 1 else z
omit hK hK' hL in
theorem Ex_le (e0 z : Ordinal.{0}) : z ≤ Ex e0 z ∧ Ex e0 z ≤ z + 1 := by
  unfold Ex; split_ifs
  exacts [⟨Ordinal.le_add_right _ _, le_rfl⟩, ⟨le_rfl, Ordinal.le_add_right _ _⟩]
omit hK hK' hL in
theorem Tl.succ {e0 z : Ordinal.{0}} (h : Tl e0 z) : Tl e0 (z + 1) := by
  obtain ⟨ε, n, h1, h2, rfl⟩ := h; exact ⟨ε, n + 1, h1, h2, by push_cast; rw [add_assoc]⟩
omit hK hK' hL in
theorem Ex_lt {e0 z z' : Ordinal.{0}} (h : z < z') : Ex e0 z < Ex e0 z' := by
  have h1 : z + 1 ≤ z' := by rw [add_one_eq_succ]; exact Order.succ_le_of_lt h
  by_cases hz : Tl e0 z
  · rcases h1.lt_or_eq with h2 | h2
    · exact ((Ex_le _ _).2.trans_lt h2).trans_le (Ex_le _ _).1
    · have h3 : Tl e0 z' := h2 ▸ hz.succ
      have e1 : Ex e0 z = z' := by unfold Ex; rw [if_pos hz]; exact h2
      have e2 : Ex e0 z' = z' + 1 := by unfold Ex; rw [if_pos h3]
      rw [e1, e2, add_one_eq_succ]; exact Order.lt_succ _
  · have e1 : Ex e0 z = z := by unfold Ex; rw [if_neg hz]
    rw [e1]; exact h.trans_le (Ex_le _ _).1
omit hK' in
theorem Loc.no_fix {ε b : Ordinal.{0}} (h : e0 ≤ ε) (he : ω ^ ε = ε) (hb : b < ε) : e0 + b < ε := by
  have h1 : e0 < ε := by
    rcases hL with ⟨_, rfl⟩ | ⟨μ, m1, _, _, rfl⟩
    · refine Ordinal.pos_iff_ne_zero.2 ?_; rintro rfl; rw [opow_zero] at he; exact one_ne_zero he
    · refine lt_of_le_of_ne h fun h2 => ?_
      have h3 : (μ : Ordinal.{0}) < ε := lt_of_lt_of_le (by rw [add_one_eq_succ]; exact Order.lt_succ _) h
      have h4 : (1 : Ordinal.{0}) < ε := (rg_nxt 0).sc.one_lt.trans_le (m1.2.trans h3.le)
      have := np_pow ε μ (he.symm ▸ h3) 1 (he.symm ▸ h4)
      rw [he, nadd_one, ← add_one_eq_succ, h2] at this; exact lt_irrefl _ this
  have := np_pow ε e0 (he.symm ▸ h1) b (he.symm ▸ hb)
  rw [he] at this; exact (add_le_nadd _ _).trans_lt this
/-- **The values of `ψ_π(b)`, `b < π`.** -/
theorem Loc.val : ∀ b < π, psi N K π nl b = ω ^ Ex e0 (e0 + b) ∧ ω ^ Ex e0 (e0 + b) < π := by
  have hr := Loc.reg hK hK' hL
  have h0 := Loc.e0_lt hK hK' hL
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
  intro hb
  have hE : ω ^ Ex e0 (e0 + b) < π := hr.1.wpow ((Ex_le _ _).2.trans_lt (by rw [add_one_eq_succ]; exact hr.1.limit.succ_lt (Rg.add hr.1 h0 hb)))
  refine ⟨le_antisymm ?_ ?_, hE⟩
  · -- the ordinal is a candidate
    have hge : e0 ≤ Ex e0 (e0 + b) := (Ordinal.le_add_right _ _).trans (Ex_le _ _).1
    have hbl : b < ω ^ Ex e0 (e0 + b) := by
      have h1 : b ≤ e0 + b := Ordinal.le_add_left _ _
      rcases (right_le_opow (e0 + b) one_lt_omega0).lt_or_eq with h2 | h2
      · exact (h1.trans_lt h2).trans_le (opow_le_opow_right omega0_pos (Ex_le _ _).1)
      · have : Ex e0 (e0 + b) = e0 + b + 1 := by
          unfold Ex; rw [if_pos ⟨e0 + b, 0, Ordinal.le_add_right _ _, h2.symm, by simp⟩]
        rw [this]
        refine h1.trans_lt ?_
        conv_lhs => rw [h2]
        exact (opow_lt_opow_iff_right one_lt_omega0).2 (by rw [add_one_eq_succ]; exact Order.lt_succ _)
    have hg : ∀ c < b, psi N K π nl c < ω ^ Ex e0 (e0 + b) := fun c hc => by
      rw [(ih c hc (hc.trans hb)).1]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 (Ex_lt ((add_lt_add_iff_left _).2 hc))
    refine psi_le_cand ⟨hE, fun _ _ _ => Mh.nil, fun _ _ _ _ h => absurd h id, fun _ _ _ _ h => absurd h id, fun x hx => ?_, Loc.mem hK hK' hL hge, H_sub _ _ hbl⟩
    rw [code_nl] at hx
    exact Loc.region hK hK' hL hge hg hx
  · -- no candidate is smaller
    rcases (psi_le (N := N) (K := K) π nl b).lt_or_eq with h7 | h7
    swap; · rw [h7]; exact hE.le
    have cd := psi_cand h7
    obtain ⟨e, he⟩ := psi_ap (N := N) (K := K) (a := b) (ν := nl) hr
    have hcl := cd.cl
    have hpi := cd.pi
    have harg := cd.arg
    rw [code_nl] at hcl
    unfold Hc at hpi harg
    rw [he] at h7 hcl hpi harg ⊢
    have h1 := Loc.conv hK hK' hL hpi hcl
    have h2 : b < ω ^ e := hcl b harg hb
    have h3 : ∀ c < b, Ex e0 (e0 + c) < e := fun c hc => by
      have h4 := hcl _ (h_psi (N := N) (ν := nl) hpi (H_sub _ _ (hc.trans h2)) hr (by rw [cfs_nl]; exact fun c h => absurd h id) adm_nil
        (by rw [code_nl]; exact st_lt.2 (Or.inl hc))) (by rw [(ih c hc (hc.trans hb)).1]; exact (ih c hc (hc.trans hb)).2)
      rw [(ih c hc (hc.trans hb)).1] at h4; exact (opow_lt_opow_iff_right one_lt_omega0).1 h4
    refine opow_le_opow_right omega0_pos ?_
    have h4 : e0 + b ≤ e := by
      by_contra h5
      rw [not_le] at h5
      have h6 : e - e0 < b := by rw [← Ordinal.add_sub_cancel_of_le h1] at h5; exact (add_lt_add_iff_left _).1 h5
      have := h3 _ h6
      rw [Ordinal.add_sub_cancel_of_le h1] at this
      exact absurd this (not_lt.2 (Ex_le _ _).1)
    by_cases ht : Tl e0 (e0 + b)
    swap; · unfold Ex; rw [if_neg ht]; exact h4
    have e1 : Ex e0 (e0 + b) = e0 + b + 1 := by unfold Ex; rw [if_pos ht]
    rw [e1, add_one_eq_succ]
    refine Order.succ_le_of_lt (lt_of_le_of_ne h4 fun h5 => ?_)
    obtain ⟨ε, n, g1, g2, g3⟩ := ht
    cases n with
    | zero =>
      rw [Nat.cast_zero, add_zero] at g3
      rw [← h5, g3, g2] at h2
      exact absurd (Loc.no_fix hK hL g1 g2 h2) (by rw [g3]; exact lt_irrefl _)
    | succ n =>
      have g4 : e0 ≤ ε + n := g1.trans (Ordinal.le_add_right _ _)
      have g5 : ε + n < e0 + b := by rw [g3]; exact (add_lt_add_iff_left _).2 (by exact_mod_cast Nat.lt_succ_self n)
      have g6 : ε + n - e0 < b := by rw [← Ordinal.add_sub_cancel_of_le g4] at g5; exact (add_lt_add_iff_left _).1 g5
      have := h3 _ g6
      rw [Ordinal.add_sub_cancel_of_le g4] at this
      unfold Ex at this
      rw [if_pos ⟨ε, n, g1, g2, rfl⟩, ← h5, g3] at this
      refine absurd this (not_lt.2 (le_of_eq ?_))
      push_cast; rw [add_assoc]
omit hK hK' hL in
/-- The argument that gives `ω^x`. -/
theorem Ex_inv {x : Ordinal.{0}} (h : e0 ≤ x) (hx : ω ^ x ≠ x) : ∃ b ≤ x, Ex e0 (e0 + b) = x ∧ ∀ p, Pc b p → Pc x p := by
  by_cases ht : Tl e0 x
  · obtain ⟨ε, n, g1, g2, g3⟩ := ht
    cases n with
    | zero => rw [Nat.cast_zero, add_zero] at g3; rw [g3] at hx; exact absurd g2 hx
    | succ n =>
      have g4 : e0 ≤ ε + n := g1.trans (Ordinal.le_add_right _ _)
      have e2 := Ordinal.add_sub_cancel_of_le g4
      have e3 : x = ε + n + 1 := by rw [g3]; push_cast; rw [add_assoc]
      refine ⟨ε + n - e0, ?_, ?_, fun p hp => ?_⟩
      · refine (Ordinal.sub_le_self _ _).trans ?_; rw [e3]; exact Ordinal.le_add_right _ _
      · rw [e2]; unfold Ex; rw [if_pos ⟨ε, n, g1, g2, rfl⟩, e3]
      · have h1 : Pc (ε + n) p := by rw [← e2]; exact pc_tail hp
        rw [e3, add_one_eq_succ, ← nadd_one]; exact pc_add.2 (Or.inl h1)
  · have e2 := Ordinal.add_sub_cancel_of_le h
    refine ⟨x - e0, Ordinal.sub_le_self _ _, ?_, fun p hp => ?_⟩
    · rw [e2]; unfold Ex; rw [if_neg ht]
    · have : Pc (e0 + (x - e0)) p := pc_tail hp
      rwa [e2] at this
end

/-! ## Closure under powers -/
section
variable (hK : Rg K) (hK' : ∀ x < K, nxt x < K) {s : Stg} {X : Set Ordinal.{0}} {x : Ordinal.{0}}
include hK hK'
/-- **Hulls are closed under `ω^x`, `x < K`**, if their stage is above the stages `b ≤ x`. -/
theorem h_powK (hX : Comp X ⊆ X) (hs : ∀ b ≤ x, st b 0 < s) (hx : x ∈ H N K s X) (hxK : x < K) : ω ^ x ∈ H N K s X := by
  by_cases he : ω ^ x = x
  · rwa [he]
  obtain ⟨π, e0, hL, hπ, h1, h2⟩ : ∃ π e0, Loc K π e0 ∧ π ∈ H N K s X ∧ e0 ≤ x ∧ x < π := by
    rcases lt_or_ge x Om1 with h | h
    · exact ⟨Om1, 0, Or.inl ⟨rfl, rfl⟩, h_nxt h_zero hK.limit.pos, Ordinal.zero_le _, h⟩
    · have hc : IsCd (crd x) := ⟨crd_crd _, (rg_nxt 0).le_crd h⟩
      refine ⟨nxt x, crd x + 1, Or.inr ⟨crd x, hc, (crd_le x).trans_lt hxK, (nxt_crd x).symm, rfl⟩, h_nxt hx hxK, ?_, lt_nxt x⟩
      rw [add_one_eq_succ]
      refine Order.succ_le_of_lt (lt_of_le_of_ne (crd_le x) fun h1 => he ?_)
      have := hc.np.1; rwa [h1] at this
  obtain ⟨b, hb, h3, h4⟩ := Ex_inv h1 he
  have hbm : b ∈ H N K s X := H_of_comp fun p hp => H_comp hK.sc hX hx p (h4 p hp)
  have := h_psi (N := N) (ν := nl) hπ hbm (Loc.reg hK hK' hL) (by rw [cfs_nl]; exact fun c h => absurd h id) adm_nil
    (by rw [code_nl]; exact hs b hb)
  rwa [(Loc.val hK hK' hL b (hb.trans_lt h2)).1, h3] at this
theorem h_one (hX : Comp X ⊆ X) (hs : st 0 0 < s) : (1 : Ordinal.{0}) ∈ H N K s X := by
  have := h_powK (N := N) hK hK' hX (fun b hb => by rwa [Ordinal.le_zero.1 hb]) h_zero hK.limit.pos
  rwa [opow_zero] at this
/-- All powers, at stages `≥ K`. -/
theorem h_powA (hX : Comp X ⊆ X) (hs : st K 0 ≤ s) (hx : x ∈ H N K s X) : ω ^ x ∈ H N K s X := by
  rcases lt_trichotomy x K with h | rfl | h
  · exact h_powK hK hK' hX (fun b hb => (st_lt.2 (Or.inl (hb.trans_lt h))).trans_le hs) hx h
  · rwa [hK.sc.eq]
  · exact h_pow hx h
end

/-! ## Sets closed under summands, exponents and cardinalities -/
/-- Closure of a set of ordinals under summands of elements and of exponents, `|x|` and `μ⁺ ↦ μ`. -/
inductive Cm (X : Set Ordinal.{0}) : Ordinal.{0} → Prop
  | base {x p} : x ∈ X → Pc x p → Cm X p
  | exp {a p} : Cm X (ω ^ a) → Pc a p → Cm X p
  | crd {p} : Cm X p → Om1 ≤ p → Cm X (crd p)
  | prd {μ} : Cm X (nxt μ) → IsCd μ → Cm X μ
def CM (X : Set Ordinal.{0}) : Set Ordinal.{0} := {p | Cm X p}
theorem is_crd {x : Ordinal.{0}} (h : Om1 ≤ x) : IsCd (crd x) := ⟨crd_crd _, (rg_nxt 0).le_crd h⟩
theorem cm_pc {X : Set Ordinal.{0}} {p : Ordinal.{0}} (h : Cm X p) : ∃ e : Ordinal.{0}, p = ω ^ e := by
  cases h with
  | base _ h => obtain ⟨e, h, _⟩ := h; exact ⟨e, h⟩
  | exp _ h => obtain ⟨e, h, _⟩ := h; exact ⟨e, h⟩
  | crd _ h => exact ⟨_, (is_crd h).np.1.symm⟩
  | prd _ h => exact ⟨_, h.np.1.symm⟩
theorem cm_comp (X : Set Ordinal.{0}) : Comp (CM X) ⊆ CM X := by
  rintro q ⟨p, hp, h⟩
  obtain ⟨e, rfl⟩ := cm_pc hp
  rw [pc_pow h]; exact hp
theorem cm_mono {X Y : Set Ordinal.{0}} (h : X ⊆ Y) : CM X ⊆ CM Y := by
  intro p hp
  induction hp with
  | base h1 h2 => exact .base (h h1) h2
  | exp _ h2 ih => exact .exp ih h2
  | crd _ h ih => exact .crd ih h
  | prd _ h ih => exact .prd ih h
theorem cm_empty : CM ∅ = ∅ := by
  ext p; refine ⟨fun hp => ?_, fun h => absurd h id⟩
  induction hp with
  | base h _ => exact h
  | exp _ _ ih => exact ih
  | crd _ _ ih => exact ih
  | prd _ _ ih => exact ih
theorem cm_Iio {X : Set Ordinal.{0}} {η : Ordinal.{0}} (h : X ⊆ Iio η) : CM X ⊆ Iio η := by
  intro p hp
  induction hp with
  | base h1 h2 => exact (pc_le h2).trans_lt (h h1)
  | exp _ h2 ih => exact ((pc_le h2).trans (right_le_opow _ one_lt_omega0)).trans_lt ih
  | crd _ _ ih => exact (crd_le _).trans_lt ih
  | prd _ _ ih => exact (lt_nxt _).trans ih
section
variable (hK : Rg K) (hK' : ∀ x < K, nxt x < K) {s t : Stg} {X Y : Set Ordinal.{0}} {x a : Ordinal.{0}}
include hK hK'
/-- Cardinalities in the hulls. -/
theorem H_cd (hx : x ∈ H N K s (CM X)) : (Om1 ≤ x → crd x ∈ H N K s (CM X)) ∧ ∀ μ, IsCd μ → x = nxt μ → μ ∈ H N K s (CM X) := by
  have hπ := rg_nxt 0
  have mx : ∀ {x y : Ordinal.{0}}, (Om1 ≤ x → crd x ∈ H N K s (CM X)) → (Om1 ≤ y → crd y ∈ H N K s (CM X)) → Om1 ≤ max x y → crd (max x y) ∈ H N K s (CM X) := by
    intro x y h1 h2 h3
    rcases max_choice x y with h | h
    · rw [h] at h3 ⊢; exact h1 h3
    · rw [h] at h3 ⊢; exact h2 h3
  have up : ∀ {z m : Ordinal.{0}}, Om1 ≤ z → crd z = crd m → Om1 ≤ m := fun h e => (hπ.le_crd h).trans (e ▸ crd_le _)
  refine H_ind2 (P := fun x => (Om1 ≤ x → crd x ∈ H N K s (CM X)) ∧ ∀ μ, IsCd μ → x = nxt μ → μ ∈ H N K s (CM X)) hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x hx => ⟨fun h => H_sub _ _ (.crd hx h), fun μ h e => H_sub _ _ (.prd (e ▸ hx) h)⟩
  · exact ⟨fun h => absurd hπ.limit.pos (not_lt.2 h), fun μ _ e => absurd (e ▸ lt_nxt μ : μ < 0) (Ordinal.not_lt_zero _)⟩
  · exact ⟨fun _ => by rw [hK.crd]; exact h_K, fun μ _ e => absurd e (hK' μ (e ▸ lt_nxt μ)).ne'⟩
  · intro x y _ _ i1 i2
    refine ⟨fun h => ?_, fun μ h1 e => ((rg_nxt μ).sc.of_add e).elim (i1.2 μ h1) (i2.2 μ h1)⟩
    have e := crd_add hπ h
    rw [e]; exact mx i1.1 i2.1 (up h e)
  · intro x _ i _
    refine ⟨fun h => ?_, fun μ h1 e => i.2 μ h1 ((rg_nxt μ).sc.of_pow e)⟩
    have e := crd_pow hπ h
    rw [e]; exact i.1 (up h e)
  · intro x hx i h
    refine ⟨fun _ => by rw [crd_nxt]; exact h_nxt hx h, fun μ h1 e => ?_⟩
    have e1 := nxt_inj hπ h1.2 e.symm
    rw [h1.1] at e1
    rw [e1]; exact i.1 (up h1.2 (h1.1.trans e1))
  · intro π' b ν h1 h2 h3 i1 _ h4 _ h5 h6
    rcases (psi_le (N := N) (K := K) π' ν b).lt_or_eq with h7 | h7
    · refine ⟨fun h => ?_, fun μ h8 e => absurd e.symm (psi_nxt h4 h7 (e ▸ lt_nxt μ))⟩
      rcases psi_crd h4 h7 with h8 | h8
      · rw [h8]; exact h_psi h1 h2 h4 h3 h5 h6
      · exact i1.2 _ (is_crd h) (h8.trans (nxt_crd _).symm)
    · rw [h7]; exact i1
/-- `ω^a ∈ H` implies `a ∈ H`. -/
theorem H_exp (hs : st 0 0 < s) (h : x ∈ H N K s (CM X)) : ∀ a, x = ω ^ a → a ∈ H N K s (CM X) := by
  have sc : ∀ {p a : Ordinal.{0}}, SC p → p ∈ H N K s (CM X) → p = ω ^ a → a ∈ H N K s (CM X) := fun h h1 e => by rwa [h.of_pow e.symm]
  have h1 : (1 : Ordinal.{0}) ∈ H N K s (CM X) := h_one hK hK' (cm_comp X) hs
  refine H_ind2 (P := fun x => ∀ a, x = ω ^ a → a ∈ H N K s (CM X)) h ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro x hx a rfl; exact H_of_comp fun p hp => H_sub _ _ (.exp hx hp)
  · exact fun a e => absurd e (opow_pos _ omega0_pos).ne
  · exact fun a e => sc hK.sc h_K e
  · exact fun x y _ _ i1 i2 a e => (add_pow e).elim (fun h => i1 a h) fun h => i2 a h
  · exact fun x hx _ _ a e => (opow_right_inj one_lt_omega0).1 e ▸ hx
  · exact fun x hx _ h1 a e => sc (rg_nxt x).sc (h_nxt hx h1) e
  · intro π c ν g1 g2 g3 i1 _ g4 _ g5 g6 a e
    rcases (psi_le (N := N) (K := K) π ν c).lt_or_eq with h7 | h7
    swap; · rw [h7] at e; exact i1 a e
    have hm := h_psi g1 g2 g4 g3 g5 g6
    have cd := psi_cand h7
    by_cases he : ω ^ a = a
    · rw [he] at e; rwa [← e]
    have hal : a < psi N K π ν c := by rw [e]; exact lt_of_le_of_ne (right_le_opow _ one_lt_omega0) (Ne.symm he)
    have noeps : ω ^ psi N K π ν c ≠ psi N K π ν c := fun h => he (by
      have h9 : ω ^ psi N K π ν c = ω ^ a := h.trans e
      rw [← e]; exact ((opow_right_inj one_lt_omega0).1 h9))
    have hν : ∀ i, 2 ≤ i → i < N → ν i = nl i := by
      intro i h9 h10
      by_contra h11
      have := (Mh.iff.1 (cd.mh i h9 h10)).1 h11
      obtain ⟨n, hn⟩ : ∃ n, i - 1 = n + 1 := ⟨i - 2, by omega⟩
      rw [hn] at this; exact noeps this.rg.sc.eq
    obtain ⟨e0, hL, hm0⟩ : ∃ e0, Loc K π e0 ∧ e0 ∈ H N K s (CM X) := by
      rcases lt_or_ge (psi N K π ν c) Om1 with h8 | h8
      · refine ⟨0, Or.inl ⟨le_antisymm (not_lt.1 fun h9 => ?_) g4.1.om_le, rfl⟩, h_zero⟩
        exact absurd (cd.cl _ (h_nxt h_zero hK.limit.pos) h9) (not_lt.2 h8.le)
      · rcases psi_crd g4 h7 with h9 | h9
        · exact absurd (IsCd.np ⟨h9, h8⟩).1 noeps
        · refine ⟨crd (psi N K π ν c) + 1, Or.inr ⟨_, is_crd h8, (crd_le _).trans_lt (h7.trans_le g4.2), h9.trans (nxt_crd _).symm, rfl⟩, ?_⟩
          rw [add_one_eq_succ, ← nadd_one]; exact h_add ((H_cd hK hK' hm).1 h8) h1
    have hc : c < π := by
      by_contra h8
      rw [not_lt] at h8
      have h9 : ω ^ a ∈ H N K (st c (code N K ν)) (Iio (psi N K π ν c)) :=
        h_powK hK hK' (comp_Iio _) (fun b hb => st_lt.2 (Or.inl (hb.trans_lt ((hal.trans h7).trans_le h8)))) (H_sub _ _ hal) ((hal.trans h7).trans_le g4.2)
      rw [← e] at h9
      exact absurd (cd.cl _ h9 h7) (lt_irrefl _)
    have h8 := (Loc.val (N := N) hK hK' hL c hc).1
    rw [← psi_ext hν, e] at h8
    rw [(opow_right_inj one_lt_omega0).1 h8]
    have h9 : e0 + c ∈ H N K s (CM X) := H_of_comp fun p hp => (pc_sum hp).elim (H_comp hK.sc (cm_comp X) hm0 p) (H_comp hK.sc (cm_comp X) g2 p)
    unfold Ex; split_ifs
    · rw [add_one_eq_succ, ← nadd_one]; exact h_add h9 h1
    · exact h9
theorem sub_cm (s : Stg) (X : Set Ordinal.{0}) : X ⊆ H N K s (CM X) := fun x hx => H_of_comp fun p hp => H_sub _ _ (.base hx hp)
theorem cm_hull (hs : st 0 0 < s) (hY : Y ⊆ H N K s (CM X)) : CM Y ⊆ H N K s (CM X) := by
  intro p hp
  induction hp with
  | base h1 h2 => exact H_comp hK.sc (cm_comp X) (hY h1) _ h2
  | exp _ h2 ih => exact H_comp hK.sc (cm_comp X) (H_exp hK hK' hs ih _ rfl) _ h2
  | crd _ h ih => exact (H_cd hK hK' ih).1 h
  | prd _ h ih => exact (H_cd hK hK' ih).2 _ h rfl
/-- `H_s` of a set and of its closure. -/
theorem H_cm_Iio (η : Ordinal.{0}) : H N K s (CM (Iio η)) = H N K s (Iio η) :=
  Subset.antisymm (H_mono le_rfl (cm_Iio subset_rfl)) (H_hull le_rfl (sub_cm hK hK' s _))
end
end ROCF.Own
