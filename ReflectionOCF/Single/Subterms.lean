import ReflectionOCF.LowerBound.Terms.Comparison

/-!
# Subterms: sizes of coefficients, chains of indices, roots
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}} {t u : Ordinal.{0}}

/-! ## Coefficients are smaller terms -/
theorem exp_sz {y : Tt} {v : Ordinal.{0}} (hO : y.isO) (hy : Lg B β y) (h : Pc (ev B y) (ω ^ v)) (hv : B.K < v) :
    ∃ x, x.isO ∧ Lg B β x ∧ ev B x = v ∧ x.sz < y.sz := by
  obtain ⟨x, h1, h2, h3, _, h5⟩ := exp_sub hO hy h hv
  exact ⟨x, h1, h2, h3, by have := Nt.Mem.sz h5; simp only [Tt.sz] at this; omega⟩
theorem lab_sz {y : Tt} {j : ℕ} {v : Ordinal.{0}} (hO : y.isO) (hy : Lg B β y) (hv : B.K < v) (h : Pc (ev B y) (lab B.K j v) ∨ Pc (ev B y) (labY B.K j v)) :
    ∃ x, x.isO ∧ Lg B β x ∧ ev B x = v ∧ x.sz < y.sz := by
  have : ∃ a, B.K < ω ^ v ♯ a ∧ Pc (ev B y) (ω ^ (ω ^ v ♯ a)) := by
    rcases h with h | h
    · exact ⟨_, exp_gt hv j, h⟩
    · refine ⟨Zz B.K ♯ rp B.K j, (lt_opow_of hv).trans_le le_self_nadd, ?_⟩
      rw [← nadd_assoc]; exact h
  obtain ⟨a, ha, h⟩ := this
  obtain ⟨z, h1, h2, h3, h4⟩ := exp_sz hO hy h ha
  obtain ⟨x, h5, h6, h7, h8⟩ := exp_sz h1 h2 (h3 ▸ pc_add.2 (Or.inl (pc_self v))) hv
  exact ⟨x, h5, h6, h7, h8.trans h4⟩
theorem tc_sz : ∀ n, ∀ {ξ : Deg} {z : Tt}, sizeOf ξ ≤ n → z.isO → Lg B β z → Gd B ξ → ev B z = tc B.K ξ → ∀ c ∈ ξ.cf, ∃ x, x.isO ∧ Lg B β x ∧ ev B x = c ∧ x.sz < z.sz := by
  intro n
  induction n with
  | zero => intro ξ z h; exact absurd h (by cases ξ <;> simp)
  | succ n ih =>
    intro ξ z hn hO hz hG e c hc
    obtain ⟨i, y, c', hi, h1⟩ : ∃ i y c', It ξ i y c' ∧ (c = c' ∨ c ∈ y.cf) := by
      clear ih hn e hG
      induction ξ with
      | nil => exact absurd hc id
      | sn x y c0 i1 _ =>
        rcases hc with (hc | hc) | rfl
        · obtain ⟨i, y', c', h1, h2⟩ := i1 hc; exact ⟨i, y', c', Or.inl h1, h2⟩
        · exact ⟨len x, y, c0, Or.inr ⟨rfl, rfl, rfl⟩, Or.inr hc⟩
        · exact ⟨len x, y, c, Or.inr ⟨rfl, rfl, rfl⟩, Or.inl rfl⟩
    rcases h1 with rfl | h1
    · exact lab_sz hO hz ((K_Zz (Kpos B)).trans_le (hG c hi.cf.1)) (Or.inl (e ▸ pc_tc.2 (Or.inr ⟨i, y, c, hi, Or.inr rfl⟩)))
    · obtain ⟨x, h2, h3, h4, h5⟩ := lab_sz hO hz (tc_gt (Kpos B) y) (Or.inr (e ▸ pc_tc.2 (Or.inr ⟨i, y, c', hi, Or.inl rfl⟩)))
      obtain ⟨x', h6, h7, h8, h9⟩ := ih (by have := hi.sz; omega) h2 h3 (fun d hd => hG d (hi.cf.2 hd)) h4 c h1
      exact ⟨x', h6, h7, h8, h9.trans h5⟩
/-- Coefficients of the sequence coded by `d` are values of smaller terms that occur in `d`. -/
theorem cf_sz {d : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) {c : Ordinal.{0}} (hc : c ∈ cfs N (nu B d)) :
    ∃ x, x.isO ∧ Lg B β x ∧ ev B x = c ∧ x.sz < d.sz ∧ Sub x d := by
  obtain ⟨h1, h2⟩ := dc_spec B hv
  have hc' := hc
  obtain ⟨i, hi, hi', hc⟩ := hc
  have hne : dc B (ev B d) i ≠ .nil := fun h => by unfold nu at hc; rw [h] at hc; exact hc
  have hp : Pc (Own.code N B.K (dc B (ev B d))) (lab B.K i (tc B.K (dc B (ev B d) i))) := pc_code.2 ⟨i, hi, hi', hne, rfl⟩
  rw [h2] at hp
  obtain ⟨z, h3, h4, h5, h6⟩ := lab_sz (j := i) hO hd (tc_gt (Kpos B) (dc B (ev B d) i)) (Or.inl hp)
  obtain ⟨x, h7, h8, h9, h10⟩ := tc_sz _ le_rfl h3 h4 (h1.1 i hi hi') h5 c hc
  exact ⟨x, h7, h8, h9, h10.trans h6, cf_sub' hO hd hv h7 h8 (by rw [h9]; exact hc')⟩

/-! ## Decomposition at two bounds -/
theorem sb_anti (h : t ≤ u) : ∀ {z e : Tt}, e ∈ sbL B u z → e ∈ sbL B t z := by
  intro z
  induction z with
  | cons p r i1 i2 => intro e he; simp only [sbL, List.mem_append] at he ⊢; exact he.imp i1 i2
  | w x ih => intro e he; exact ih he
  | nx m ih =>
    intro e he; rw [sbL] at he ⊢
    split_ifs at he with h1
    · simp at he
    · rw [if_neg fun h2 => h1 (h2.trans_le h)]; simp only [List.mem_cons] at he ⊢; exact he.imp id ih
  | ps π d s i1 i2 i3 =>
    intro e he; rw [sbL] at he ⊢
    split_ifs at he with h1
    · simp at he
    · rw [if_neg fun h2 => h1 (h2.trans_le h)]; simp only [List.mem_cons, List.mem_append] at he ⊢
      exact he.imp id (Or.imp (Or.imp i1 i2) i3)
  | _ => intro e he; simp [sbL] at he
theorem sb_between (h : t ≤ u) : ∀ {z e : Tt}, e ∈ sbL B t z → e ∈ sbL B u z ∨ ∃ e' ∈ crL B u z, t ≤ ev B e' := by
  intro z
  induction z with
  | cons p r i1 i2 =>
    intro e he; simp only [sbL, crL, List.mem_append] at he ⊢
    rcases he with he | he
    · exact (i1 he).imp Or.inl fun ⟨x, h1, h2⟩ => ⟨x, Or.inl h1, h2⟩
    · exact (i2 he).imp Or.inr fun ⟨x, h1, h2⟩ => ⟨x, Or.inr h1, h2⟩
  | w x ih => intro e he; exact ih he
  | nx m ih =>
    intro e he; rw [sbL] at he
    split_ifs at he with h1
    · simp at he
    · by_cases h2 : ev B (nx m) < u
      · exact Or.inr ⟨nx m, by rw [crL, if_pos h2]; simp, not_lt.1 h1⟩
      · rw [sbL, crL, if_neg h2, if_neg h2]; simp only [List.mem_cons] at he ⊢
        rcases he with he | he
        exacts [Or.inl (Or.inl he), (ih he).imp Or.inr id]
  | ps π d s i1 i2 i3 =>
    intro e he; rw [sbL] at he
    split_ifs at he with h1
    · simp at he
    · by_cases h2 : ev B (ps π d s) < u
      · exact Or.inr ⟨ps π d s, by rw [crL, if_pos h2]; simp, not_lt.1 h1⟩
      · rw [sbL, crL, if_neg h2, if_neg h2]; simp only [List.mem_cons, List.mem_append] at he ⊢
        rcases he with he | (he | he) | he
        · exact Or.inl (Or.inl he)
        · exact (i1 he).imp (fun h => Or.inr (Or.inl (Or.inl h))) fun ⟨x, h1, h2⟩ => ⟨x, Or.inl (Or.inl h1), h2⟩
        · exact (i2 he).imp (fun h => Or.inr (Or.inl (Or.inr h))) fun ⟨x, h1, h2⟩ => ⟨x, Or.inl (Or.inr h1), h2⟩
        · exact (i3 he).imp (fun h => Or.inr (Or.inr h)) fun ⟨x, h1, h2⟩ => ⟨x, Or.inr h1, h2⟩
  | _ => intro e he; simp [sbL] at he

/-! ## Chains -/
/-- Coherence along chains, at any larger bound. -/
theorem chain_s {x π d s : Tt} (hx : x.isC) (hL : Lg B β x) (hγ : ps π d s = x ∨ ps π d s ∈ anL x) (ht : ev B x ≤ t) {z : Tt} (hz : z = d ∨ z = s) {π' d' s' : Tt}
    (h : ps π' d' s' ∈ sbL B t z) : ev B s' < ev B s := by
  have hp : Lg B β (ps π d s) := by rcases hγ with h | h; exacts [h ▸ hL, (anL_L hL h).2.1]
  have h0 := lg_ps.1 hp
  have h1 := sb_anti ht h
  have key := fun {c : Tt} (hc : c.isO) (hcL : Lg B β c) (hA : Att B oo (ps π d s) c) => (chain (ds := oo) rfl trivial trivial hx hL hγ hc hcL hA).1
  rcases hz with rfl | rfl
  · have h2 : ev B z ∈ H N B.K (Own.st (ev B s) 0) (Iio (ev B x)) := by
      have := (code_mem (B := B) (s := Own.st (ev B s) 0) (η := ev B x) (dc_spec B h0.vq).1.1).2 fun c hc => by
        obtain ⟨c', k1, k2, k3, _, _⟩ := cf_sz h0.dO h0.dL h0.vq hc
        obtain ⟨i, j1, j2, j3⟩ := hc
        subst k3
        exact (hu k2).2 fun π1 d1 s1 h3 => Own.st_lt.2 (Or.inl ((key k1 k2 (Or.inr ⟨h0.vq, i, j1, j2, j3⟩) _ _ _ h3).trans_le (h0.ad.cf i j1 j2 _ j3).2))
      rwa [(dc_spec B h0.vq).2] at this
    rcases Own.st_lt.1 ((hu h0.dL).1 h2 _ _ _ h1) with h3 | ⟨_, h3⟩
    exacts [h3, absurd h3 (Ordinal.not_lt_zero _)]
  · exact key h0.sO h0.sL (Or.inl rfl) _ _ _ h1
theorem chain_c {x π d s : Tt} (hx : x.isC) (hL : Lg B β x) (hγ : ps π d s = x ∨ ps π d s ∈ anL x) (ht : ev B x ≤ t) {c : Tt} (hcO : c.isO) (hcL : Lg B β c) (hc : ev B c ∈ cfs N (nu B d))
    {π' d' s' : Tt} (h : ps π' d' s' ∈ sbL B t c) : ev B s' < ev B c := by
  have hp : Lg B β (ps π d s) := by rcases hγ with h | h; exacts [h ▸ hL, (anL_L hL h).2.1]
  exact (chain (ds := oo) rfl trivial trivial hx hL hγ hcO hcL (Or.inr ⟨(lg_ps.1 hp).vq, hc⟩)).1 _ _ _ (sb_anti ht h)

/-! ## Roots -/
/-- The argument `m` of the `nx m` at the end of the chain. -/
def rt : Tt → Tt
  | nx m => m
  | ps π _ _ => rt π
  | _ => oo
theorem rt_L : ∀ {p : Tt}, Lg B β p → rt p = oo ∨ ∃ q, rt p = cons q oo ∧ q.isC ∧ Lg B β q ∧ q.sz < p.sz := by
  intro p
  induction p with
  | nx m _ =>
    intro h
    rcases h.2.2.2 with h1 | ⟨q, h1, h2, _⟩
    · exact Or.inl h1
    · refine Or.inr ⟨q, h1, h2, ?_, ?_⟩
      · have := h.2.1; rw [h1] at this; exact this.2.1
      · rw [h1]; simp only [Tt.sz]; omega
  | ps π d s ih _ _ =>
    intro h
    rcases ih (lg_ps.1 h).pL with h1 | ⟨q, h1, h2, h3, h4⟩
    exacts [Or.inl h1, Or.inr ⟨q, h1, h2, h3, by simp only [Tt.sz]; omega⟩]
  | _ => intro _; exact Or.inl rfl
theorem rt_sb : ∀ {p : Tt}, Lg B β p → t ≤ ev B p → ∀ e ∈ sbL B t (rt p), e ∈ sbL B t p := by
  intro p
  induction p with
  | nx m _ => intro h h1 e he; rw [sbL, if_neg (not_lt.2 h1)]; exact List.mem_cons_of_mem _ he
  | ps π d s ih _ _ =>
    intro h h1 e he
    have h0 := lg_ps.1 h
    rw [sbL, if_neg (not_lt.2 h1)]; simp only [List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (Or.inl (ih h0.pL (h1.trans h0.lt.le) e he)))
  | _ => intro _ _ e he; simp [rt, sbL] at he
theorem rt_lt : ∀ {p : Tt}, p.isC ∨ p = kk → Lg B β p → ev B (rt p) < ev B p := by
  intro p
  induction p with
  | nx m _ => intro _ _; exact lt_nxt _
  | kk => intro _ _; exact Kpos B
  | ps π d s ih _ _ =>
    intro _ h
    have h0 := lg_ps.1 h
    have hO : Lg B β (rt π) := by
      rcases rt_L h0.pL with h1 | ⟨q, h1, h2, h3, _⟩
      · rw [h1]; trivial
      · rw [h1]; exact lg_one h2.isP h3
    refine h0.cand.cl _ ((hu hO).2 fun π' d' s' h1 => ?_) (ih h0.idx h0.pL)
    exact Own.st_lt.2 (Or.inl (h0.stg (Or.inl rfl) (rt_sb h0.pL h0.lt.le _ h1)))
  | _ => intro h _; exact absurd h (by simp [isC])
end ROCF.Nt
end
