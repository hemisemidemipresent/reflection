import ReflectionOCF.LowerBound.Terms.Terms

/-!
# Every element of a hull is the value of a legal term, and the values of countable terms have no gaps

`Val β x`: `x` is the value of a legal term with stages `< β`. `den_hull`; `nogap`: the countable values form an initial segment of the ordinals, for each `β`.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt
variable {N : ℕ} (B : Big N)
def Val (β x : Ordinal.{0}) : Prop := ∃ t : Tt, t.isO ∧ Lg B β t ∧ ev B t = x
section
variable {B} {β : Ordinal.{0}} {x y : Ordinal.{0}}
theorem ins_ex {p : Tt} (hp : p.isP) (h : Lg B β p) : ∀ y : Tt, y.isO → Lg B β y → ∃ z : Tt, z.isO ∧ Lg B β z ∧ ev B z = ev B p ♯ ev B y ∧ ∀ q, Mem q z → q = p ∨ Mem q y := by
  intro y
  induction y with
  | oo => exact fun _ _ => ⟨cons p oo, trivial, lg_one hp h, rfl, fun q hq => hq⟩
  | cons q s _ ih =>
    intro _ hy
    by_cases h1 : ev B q ≤ ev B p
    · refine ⟨cons p (cons q s), trivial, ⟨hp, h, trivial, hy, fun a ha => ?_⟩, rfl, fun a ha => ha⟩
      rcases ha with rfl | ha
      exacts [h1, (hy.2.2.2.2 a ha).trans h1]
    · obtain ⟨z, h2, h3, h4, h5⟩ := ih hy.2.2.1 hy.2.2.2.1
      refine ⟨cons q z, trivial, ⟨hy.1, hy.2.1, h2, h3, fun a ha => ?_⟩, ?_, fun a ha => ?_⟩
      · rcases h5 a ha with rfl | h6
        exacts [(not_le.1 h1).le, hy.2.2.2.2 a h6]
      · rw [ev, h4, ev, nadd_left_comm]
      · rcases ha with rfl | ha
        · exact Or.inr (Or.inl rfl)
        · exact (h5 a ha).imp id Or.inr
  | _ => intro h; exact absurd h id
theorem val_add (hx : Val B β x) (hy : Val B β y) : Val B β (x ♯ y) := by
  obtain ⟨t, h1, h2, rfl⟩ := hx
  obtain ⟨u, h3, h4, rfl⟩ := hy
  induction t with
  | oo => exact ⟨u, h3, h4, by rw [ev, zero_nadd]⟩
  | cons p r _ ih =>
    obtain ⟨z, h5, h6, h7⟩ := ih h2.2.2.1 h2.2.2.2.1
    obtain ⟨z', h8, h9, h10, _⟩ := ins_ex h2.1 h2.2.1 z h5 h6
    exact ⟨z', h8, h9, by rw [h10, h7, ev, nadd_assoc]⟩
  | _ => exact absurd h1 id
theorem val_P {p : Tt} (hp : p.isP) (h : Lg B β p) : Val B β (ev B p) := ⟨cons p oo, trivial, lg_one hp h, ev_one p⟩
theorem val_zero : Val B β 0 := ⟨oo, trivial, trivial, rfl⟩
theorem val_K : Val B β B.K := val_P (p := kk) trivial trivial
theorem val_pow (h : Val B β x) (hx : B.K < x) : Val B β (ω ^ x) := by
  obtain ⟨t, h1, h2, rfl⟩ := h; exact val_P (p := w t) trivial ⟨h1, h2, hx⟩
/-- Cardinalities of collapses. -/
theorem crd_C {q : Tt} (hq : q.isC) (h : Lg B β q) (h1 : Om1 ≤ ev B q) : ∃ q' : Tt, q'.isC ∧ Lg B β q' ∧ ev B q' = crd (ev B q) ∧ IsCd (ev B q') := by
  cases q with
  | nx m => exact ⟨nx m, trivial, h, (crd_nxt _).symm, (rg_nxt _).cd⟩
  | ps π d s =>
    have h2 := lg_ps.1 h
    rcases psi_crd h2.rg h2.lt with h3 | h3
    · exact ⟨ps π d s, trivial, h, h3.symm, h3, h1⟩
    · replace h3 : ev B π = nxt (ev B (ps π d s)) := h3
      have h4 : ev B (ps π d s) < ev B π := h2.lt
      cases π with
      | nx m =>
        replace h3 : nxt (ev B m) = _ := h3
        have hm := h2.pL
        rcases hm.2.2.2 with h5 | ⟨q, h5, h6, h7⟩
        · subst h5; exact absurd h1 (not_le.2 (lt_of_lt_of_eq (lt_nxt _) h3.symm))
        · subst h5
          have h8 := nxt_inj (rg_nxt 0) h1 h3.symm
          rw [ev_one] at h8
          exact ⟨q, h6, hm.2.1.2.1, by rw [h8, h7.1], h7⟩
      | ps π' d' s' =>
        have h5 := lg_ps.1 h2.pL
        exact absurd h3.symm (psi_nxt h5.rg h5.lt h4)
      | kk => exact absurd h3 (B.nx h4).ne'
      | w x => exact absurd h2.rg.2 (not_le.2 (ev_wK h2.pL))
      | _ => exact absurd h2.pP id
  | _ => exact absurd hq id
theorem isC_of {p : Tt} (hp : p.isP) (h : Lg B β p) (h1 : ev B p < B.K) : p.isC := by
  cases p with
  | nx m => trivial
  | ps π d s => trivial
  | kk => exact absurd h1 (lt_irrefl _)
  | w x => exact absurd h1 (ev_wK h).not_lt
  | _ => exact absurd hp id
theorem val_nxt (h : Val B β x) (hx : x < B.K) : Val B β (nxt x) := by
  rcases lt_or_ge x Om1 with h1 | h1
  · have e : nxt x = nxt 0 := le_antisymm (nxt_le (rg_nxt 0) h1) (rg_nxt x).om_le
    rw [e]; exact val_P (p := nx oo) trivial ⟨trivial, trivial, B.rg.limit.pos, Or.inl rfl⟩
  · obtain ⟨t, h2, h3, rfl⟩ := h
    cases t with
    | oo => exact absurd h1 (not_le.2 (rg_nxt 0).limit.pos)
    | cons p r =>
      have h4 : ev B p ≤ ev B (cons p r) := le_self_nadd
      have hc := isC_of h3.1 h3.2.1 (h4.trans_lt hx)
      have up : ∀ ρ, Rg ρ → ev B p < ρ → ev B (cons p r) < ρ := fun ρ hρ h5 => ev_lt_np hρ.sc.add hρ.limit.pos trivial h3 fun q hq => by
        rcases hq with rfl | hq
        exacts [h5, (h3.2.2.2.2 q hq).trans_lt h5]
      have h5 : Om1 ≤ ev B p := by by_contra h6; exact absurd h1 (not_le.2 (up _ (rg_nxt 0) (not_le.1 h6)))
      obtain ⟨q, h6, h7, h8, h9⟩ := crd_C hc h3.2.1 h5
      have e : nxt (ev B (cons p r)) = nxt (ev B q) := by rw [h8, nxt_crd, ← nxt_crd (ev B (cons p r)), crd_bd (rg_nxt 0) h1 h4 up, nxt_crd]
      rw [e]
      have := val_P (p := nx (cons q oo)) trivial (B := B) (β := β) ⟨trivial, lg_one h6.isP h7, by rw [ev_one]; exact ev_C h6 h7, Or.inr ⟨q, rfl, h6, h9⟩⟩
      rwa [ev, ev_one] at this
    | _ => exact absurd h2 id
theorem val_rp : ∀ j, Val B β (rp B.K j)
  | 0 => val_zero
  | j + 1 => val_add (val_rp j) val_K
theorem val_Zz : Val B β (Zz B.K) := val_pow (val_add val_K val_K) B.K_KK
theorem val_lab {j : ℕ} (h : Val B β x) (hx : B.K < x) : Val B β (lab B.K j x) := val_pow (val_add (val_pow h hx) (val_rp j)) (exp_gt hx j)
theorem val_labY {j : ℕ} (h : Val B β x) (hx : B.K < x) : Val B β (labY B.K j x) :=
  val_pow (val_add (val_add (val_pow h hx) val_Zz) (val_rp j)) ((lt_opow_of hx).trans_le (le_self_nadd.trans le_self_nadd))
theorem val_tc : ∀ {ξ : Deg}, (∀ c ∈ ξ.cf, Zz B.K ≤ c ∧ Val B β c) → Val B β (tc B.K ξ)
  | .nil, _ => val_add val_K val_K
  | .sn x y c, h => by
    have hc := h c (Or.inr rfl)
    exact val_add (val_add (val_tc fun d hd => h d (Or.inl (Or.inl hd))) (val_labY (val_tc fun d hd => h d (Or.inl (Or.inr hd))) (tc_gt (Kpos B) y)))
      (val_lab hc.2 ((K_Zz (Kpos B)).trans_le hc.1))
open Classical in
theorem val_code {ν : ℕ → Deg} (h : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz B.K ≤ c ∧ Val B β c) : Val B β (Own.code N B.K ν) := by
  have key : ∀ n, n + 2 ≤ N ∨ n = 0 → Val B β (sqv B.K ν n) := by
    intro n
    induction n with
    | zero => exact fun _ => val_zero
    | succ n ih =>
      intro hn
      rw [sqv]
      refine val_add (ih (by omega)) ?_
      split_ifs
      exacts [val_zero, val_lab (val_tc (h (n + 2) (by omega) (by omega))) (tc_gt (Kpos B) _)]
  exact key _ (by omega)
/-- Terms with a principal value. -/
theorem one_of {t : Tt} (h1 : t.isO) (h : Lg B β t) (hn : NP (ev B t)) (h0 : 0 < ev B t) : ∃ p, t = cons p oo := by
  cases t with
  | oo => exact absurd h0 (lt_irrefl _)
  | cons p r =>
    refine ⟨p, ?_⟩
    cases r with
    | oo => rfl
    | cons q s =>
      have h2 : 0 < ev B (cons q s) := lt_of_lt_of_le (ev_pos h.2.2.2.1.1 h.2.2.2.1.2.1) le_self_nadd
      have h3 : 0 < ev B p := ev_pos h.1 h.2.1
      refine absurd (hn (ev B p) ?_ (ev B (cons q s)) ?_) (lt_irrefl _)
      · have := nadd_lt_nadd_left h2 (ev B p); rwa [nadd_zero] at this
      · have := nadd_lt_nadd_right h3 (ev B (cons q s)); rwa [zero_nadd] at this
    | _ => exact absurd h.2.2.1 id
  | _ => exact absurd h1 id
open Classical in
/-- **Elements of hulls are values.** -/
theorem den_hull {s0 : Own.Stg} {X : Set Ordinal.{0}} (hX : ∀ x ∈ X, Val B β x) (hs : ∀ b e, Own.st b e < s0 → b < β) (h : x ∈ H N B.K s0 X) : Val B β x := by
  refine H_ind (P := Val B β) h hX val_zero val_K (fun _ _ => val_add) (fun _ => val_pow) (fun _ => val_nxt) fun π b ν _ _ _ h1 h2 h3 h4 h5 h6 => ?_
  rcases (psi_le (N := N) (K := B.K) π ν b).lt_or_eq with h7 | h7
  swap; · rw [h7]; exact h1
  let μ : ℕ → Deg := fun i => if 2 ≤ i ∧ i < N then ν i else .nil
  have e : ∀ i, 2 ≤ i → i < N → ν i = μ i := fun i hi hi' => (if_pos ⟨hi, hi'⟩).symm
  have hμ : Vc B μ := ⟨fun i hi hi' c hc => (h5.cf i hi hi' c (by rw [e i hi hi']; exact hc)).1, fun i hi => if_neg hi⟩
  rw [psi_ext e]; rw [psi_ext e] at h7
  obtain ⟨tπ, k1, k2, k3⟩ := h1
  obtain ⟨p, rfl⟩ := one_of k1 k2 (by rw [k3]; exact h3.1.sc.add) (by rw [k3]; exact h3.1.limit.pos)
  rw [ev_one] at k3
  obtain ⟨tb, k4, k5, rfl⟩ := h2
  obtain ⟨td, k6, k7, k8⟩ := val_code (B := B) (β := β) (ν := μ) fun i hi hi' c hc => ⟨hμ.1 i hi hi' c hc, h4 c ⟨i, hi, hi', by rw [e i hi hi']; exact hc⟩⟩
  subst k3
  have h8 : dc B (ev B td) = μ := by rw [k8]; exact dc_code B hμ
  have := val_P (p := ps p td tb) trivial (B := B) (β := β) (lg_ps.2 ⟨k2.1, k2.2.1, k6, k7, k4, k5, h3, ⟨μ, hμ, k8.symm⟩, by rw [h8]; exact h5.congr e, by rw [h8]; exact h7, hs _ _ h6⟩)
  rwa [ev, h8] at this

/-! ## No gaps -/
/-- Countable collapses are values of `ψ_Ω`, with `ν = 0`. -/
theorem ps_Om {π d s : Tt} (h : PsL B β π d s) (h1 : ev B (ps π d s) < Om1) : ev B π = Om1 ∧ (∀ i, 2 ≤ i → i < N → dc B (ev B d) i = .nil) := by
  have e : ev B π = Om1 := by
    refine le_antisymm (not_lt.1 fun h2 => ?_) h.rg.1.om_le
    exact absurd (h.cand.cl _ (h_nxt h_zero B.rg.limit.pos) h2) (not_lt.2 h1.le)
  refine ⟨e, ?_⟩
  have h2 := h.ad
  generalize hπ : ev B π = π' at h2
  cases h2 with
  | nil _ h3 => exact h3
  | top _ _ => exact absurd (hπ.symm.trans e) (B.nx B.rg.limit.pos).ne'
  | step h3 h4 h5 h6 h7 h8 h9 => 
    rw [e] at hπ; subst hπ
    exact absurd h7.symm (psi_nxt h5 (h7.trans_lt h8) (psi_np h5).1)
theorem sb_sub {κ ψ : Ordinal.{0}} (hκ : κ ≤ ψ) (h : ∀ q : Tt, q.isC → Lg B β q → ev B q < ψ → ev B q < κ) : ∀ {x : Tt}, Lg B β x → ∀ e ∈ sbL B κ x, e ∈ sbL B ψ x := by
  intro x
  induction x with
  | oo => exact fun _ e h => h
  | kk => exact fun _ e h => h
  | cons p r i1 i2 =>
    intro hx e he
    simp only [sbL, List.mem_append] at he ⊢
    exact he.imp (i1 hx.2.1 e) (i2 hx.2.2.2.1 e)
  | w x ih => intro hx e he; exact ih hx.2.1 e he
  | nx m ih =>
    intro hx e he
    simp only [sbL] at he ⊢
    split_ifs at he with h1
    · simp at he
    · rw [if_neg fun h2 => h1 (h (nx m) trivial hx h2)]
      simp only [List.mem_cons] at he ⊢; exact he.imp id (ih hx.2.1 e)
  | ps π d s i1 i2 i3 =>
    intro hx e he
    have hx' := lg_ps.1 hx
    simp only [sbL] at he ⊢
    split_ifs at he with h1
    · simp at he
    · rw [if_neg fun h2 => h1 (h (ps π d s) trivial hx h2)]
      simp only [List.mem_cons, List.mem_append] at he ⊢
      exact he.imp id (Or.imp (Or.imp (i1 hx'.pL e) (i2 hx'.dL e)) (i3 hx'.sL e))
/-- **No gaps.** -/
theorem nogap : ∀ x, Val B β x → x < Om1 → ∀ y < x, Val B β y := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x IH =>
  intro hx hxO y hy
  by_contra hne
  obtain ⟨κ, hκ, hmin⟩ : ∃ κ, ¬ Val B β κ ∧ ∀ z < κ, Val B β z :=
    ⟨sInf {κ | ¬ Val B β κ}, csInf_mem (s := {κ | ¬ Val B β κ}) ⟨y, hne⟩, fun z hz => not_not.1 (notMem_of_lt_csInf' hz)⟩
  have hκy : κ ≤ y := not_lt.1 fun h => hne (hmin y h)
  have hκx := hκy.trans_lt hy
  have low : ∀ z, Val B β z → z < x → z < κ := fun z hz hzx => by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | rfl
    · exact hκ (IH z hzx hz (hzx.trans hxO) κ h)
    · exact hκ hz
  have h0 : 0 < κ := Ordinal.pos_iff_ne_zero.2 fun h => hκ (h ▸ val_zero)
  have hnp : NP κ := by
    obtain ⟨e, z, h1, h2⟩ := pc_ex h0.ne'
    rcases eq_or_ne z 0 with rfl | hz
    · rw [nadd_zero] at h1; rw [h1]; exact np_pow e
    · refine absurd (h1 ▸ val_add (hmin (ω ^ e) ?_) (hmin z h2)) hκ
      have := nadd_lt_nadd_left (Ordinal.pos_iff_ne_zero.2 hz) (ω ^ e)
      rwa [nadd_zero, ← h1] at this
  obtain ⟨t, h1, h2, rfl⟩ := hx
  cases t with
  | oo => exact absurd hy (Ordinal.not_lt_zero _)
  | cons p r =>
    cases r with
    | cons q s =>
      have h3 : 0 < ev B (cons q s) := lt_of_lt_of_le (ev_pos h2.2.2.2.1.1 h2.2.2.2.1.2.1) le_self_nadd
      have h4 : 0 < ev B p := ev_pos h2.1 h2.2.1
      refine absurd (hnp (ev B p) (low _ (val_P h2.1 h2.2.1) ?_) (ev B (cons q s)) (low _ ⟨cons q s, trivial, h2.2.2.2.1, rfl⟩ ?_)) hκx.not_lt
      · have := nadd_lt_nadd_left h3 (ev B p); rwa [nadd_zero] at this
      · have := nadd_lt_nadd_right h4 (ev B (cons q s)); rwa [zero_nadd] at this
    | oo =>
      have hOK : Om1 < B.K := B.nx B.rg.limit.pos
      rw [ev_one] at hy hxO hκx low
      have hp := h2.1; have hL := h2.2.1
      cases p with
      | nx m => exact absurd hxO (not_lt.2 (rg_nxt _).om_le)
      | kk => exact absurd hxO hOK.not_lt
      | w x => exact absurd hxO (hOK.trans (ev_wK hL)).not_lt
      | ps π d s =>
        have h := lg_ps.1 hL
        obtain ⟨e1, e2⟩ := ps_Om h hxO
        have c := h.cand
        have e3 : ev B d = 0 := by
          rw [← (dc_spec B h.vq).2, code_congr (μ := fun _ => Dg.nil) e2, code_nil]
        have e4 : ev B (ps π d s) = psi N B.K Om1 (fun _ => .nil) (ev B s) := by rw [ev, e1]; exact psi_ext e2
        have hcl := c.cl
        have harg := c.arg
        rw [e3] at hcl
        refine absurd hκx (not_lt.2 ?_)
        rw [e4]
        refine psi_le_cand ⟨hκx.trans hxO, fun _ _ _ => Mh.nil, fun _ _ _ _ h => absurd h id, fun _ _ _ _ h => absurd h id, fun z hz hzO => ?_, h_nxt h_zero B.rg.limit.pos, ?_⟩
        · rw [code_nil] at hz
          have h3 := hcl z (H_mono le_rfl (Iio_subset_Iio hκx.le) hz) (by rw [e1]; exact hzO)
          refine low z (den_hull (fun x hx => hmin x hx) (fun b e hb => ?_) hz) h3
          rcases Own.st_lt.1 hb with h4 | ⟨_, h4⟩
          exacts [h4.trans h.sb, absurd h4 (Ordinal.not_lt_zero _)]
        · refine (hu h.sL).2 fun π' d' s' h3 => (hu h.sL).1 harg π' d' s' (sb_sub hκx.le (fun q hq hqL hlt => low _ (val_P hq.isP hqL) hlt) h.sL _ h3)
      | _ => exact absurd hp id
    | _ => exact absurd h2.2.2.1 id
  | _ => exact absurd h1 id
end
theorem tow_lt' : ∀ n, tow B n < tow B (n + 1)
  | 0 => by
    have h : B.K < tow B 1 := tow_K B 1
    exact np_pow (tow B 0) _ h _ (B.rg.sc.one_lt.trans h)
  | n + 1 => (opow_lt_opow_iff_right one_lt_omega0).2 (tow_lt' n)
/-- `ψ_Ω(ω_n(K+1))` is a value. -/
theorem val_pOm (n : ℕ) : Val B (tow B (n + 1)) (pOm B n) := by
  refine den_hull (s0 := Own.st (tow B (n + 1)) 0) (X := Iio 0) (fun x hx => absurd hx (Ordinal.not_lt_zero _)) (fun b e h => ?_)
    (h_psi (h_nxt h_zero B.rg.limit.pos) (tow_mem B (tow_pos B) n) (om_reg B) (fun c ⟨_, _, _, h⟩ => absurd h id) adm_nil (Own.st_lt.2 (Or.inl (tow_lt' B n))))
  rcases Own.st_lt.1 h with h | ⟨_, h⟩
  exacts [h, absurd h (Ordinal.not_lt_zero _)]
end ROCF.Nt
end
