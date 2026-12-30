import ReflectionOCF.LowerBound.Terms.Relations

/-!
# Facts on terms, I: order, decomposition, chains of indices
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}} {t u : Ordinal.{0}}

/-! ## More on decompositions -/
theorem sb_trans : ∀ n : ℕ, ∀ {x q e : Tt}, x.sz ≤ n → Lg B β x → q ∈ sbL B t x → (e ∈ sbL B t q → e ∈ sbL B t x) ∧ (e ∈ crL B t q → e ∈ crL B t x) := by
  intro n
  induction n with
  | zero => intro x q e h; have := x.sz_pos; omega
  | succ n ih =>
    intro x q e hn hx hq
    obtain ⟨p, hp, hqp⟩ := sb_cm.1 hq
    obtain ⟨pC, pL, psz⟩ := cmL_L hx hp
    have hpt : ¬ ev B p < t := fun h => by rw [sb_lt pC h] at hqp; simp at hqp
    rcases (sb_ar pC hpt).1 hqp with rfl | ⟨b, hb, hqb⟩
    · exact ⟨fun h => sb_cm.2 ⟨q, hp, h⟩, fun h => cr_cm.2 ⟨q, hp, h⟩⟩
    · obtain ⟨bC, bL, bs⟩ := arL_L pC pL hb
      obtain ⟨h1, h2⟩ := ih (x := b) (e := e) (by omega) bL hqb
      exact ⟨fun h => sb_cm.2 ⟨p, hp, (sb_ar pC hpt).2 (Or.inr ⟨b, hb, h1 h⟩)⟩, fun h => cr_cm.2 ⟨p, hp, (cr_ar pC hpt).2 ⟨b, hb, h2 h⟩⟩⟩
theorem cr_sg {p e : Tt} : e ∈ crL B t (sg p) ↔ e ∈ crL B t p := by simp [sg, crL]
theorem sb_sg {p e : Tt} : e ∈ sbL B t (sg p) ↔ e ∈ sbL B t p := by simp [sg, sbL]
theorem cm_sg {p e : Tt} : e ∈ cmL (sg p) ↔ e ∈ cmL p := by simp [sg, cmL]
theorem sz_sg (p : Tt) : (sg p).sz = p.sz + 2 := by simp [sg, Tt.sz]
/-- `K p` -/
theorem K_iff {p e : Tt} (h : p.isC) : e ∈ crL B (ev B p) p ↔ ∃ a ∈ arL p, e ∈ crL B (ev B p) a := cr_ar h (lt_irrefl _)
section
variable {π d s : Tt} (h : PsL B β π d s)
include h
theorem PsL.lg : Lg B β (ps π d s) := lg_ps.2 h
theorem PsL.hd : ev B d ∈ H N B.K (Own.st (ev B s) 0) (Iio (ev B (ps π d s))) := by
  have := (code_mem (B := B) (s := Own.st (ev B s) 0) (η := ev B (ps π d s)) (dc_spec B h.vq).1.1).2 fun c ⟨i, h1, h2, h3⟩ => h.cand.cf i h1 h2 c h3
  rwa [(dc_spec B h.vq).2] at this
/-- Stages in the arguments. -/
theorem PsL.stg {x : Tt} (hx : x = π ∨ x = d ∨ x = s) {π' d' s' : Tt} (h1 : ps π' d' s' ∈ sbL B (ev B (ps π d s)) x) : ev B s' < ev B s := by
  have h2 : ev B x ∈ H N B.K (Own.st (ev B s) 0) (Iio (ev B (ps π d s))) := by
    rcases hx with rfl | rfl | rfl
    exacts [h.cand.pi, h.hd, h.cand.arg]
  have hL : Lg B β x := by rcases hx with rfl | rfl | rfl; exacts [h.pL, h.dL, h.sL]
  rcases Own.st_lt.1 ((hu hL).1 h2 _ _ _ h1) with h3 | ⟨_, h3⟩
  exacts [h3, absurd h3 (Ordinal.not_lt_zero _)]
/-- Parts of the arguments below `π` are below the collapse. -/
theorem PsL.part {x e : Tt} (hx : x = π ∨ x = d ∨ x = s) {u : Ordinal.{0}} (hu' : ev B (ps π d s) ≤ u) (h1 : e ∈ crL B u x) (h2 : ev B e < ev B π) :
    ev B e < ev B (ps π d s) ∧ e ∈ crL B (ev B (ps π d s)) x := by
  have hL : Lg B β x := by rcases hx with rfl | rfl | rfl; exacts [h.pL, h.dL, h.sL]
  obtain ⟨g1, g2⟩ := cr_down hu' _ le_rfl hL h1
  have h3 : ev B e < ev B (ps π d s) := by
    by_contra h4
    have h5 := g2 (not_lt.1 h4)
    obtain ⟨_, eL, _⟩ := crL_L hL h1
    refine h4 (h.cand.cl _ ?_ h2)
    refine (hu eL).2 fun π' d' s' h6 => Own.st_lt.2 (Or.inl (h.stg hx ((sb_trans _ le_rfl hL h5).1 h6)))
  exact ⟨h3, g1 h3⟩
theorem PsL.mem_ar {x a : Tt} (hx : x = π ∨ x = d ∨ x = s) (h1 : a ∈ cmL x) : a ∈ arL (ps π d s) := by
  simp only [arL, List.mem_append]; rcases hx with rfl | rfl | rfl
  exacts [Or.inl (Or.inl h1), Or.inl (Or.inr h1), Or.inr h1]
theorem PsL.K_arg {x e : Tt} (hx : x = π ∨ x = d ∨ x = s) (h1 : e ∈ crL B (ev B (ps π d s)) x) : e ∈ crL B (ev B (ps π d s)) (ps π d s) := by
  obtain ⟨q, h2, h3⟩ := cr_cm.1 h1
  exact (K_iff (p := ps π d s) trivial).2 ⟨q, h.mem_ar hx h2, h3⟩
theorem PsL.Kπ {e : Tt} (h1 : e ∈ crL B (ev B π) π) : ev B e < ev B (ps π d s) ∧ e ∈ crL B (ev B (ps π d s)) (ps π d s) := by
  obtain ⟨_, _, h2, _⟩ := crL_L h.pL h1
  obtain ⟨h3, h4⟩ := h.part (Or.inl rfl) h.lt.le h1 h2
  exact ⟨h3, h.K_arg (Or.inl rfl) h4⟩
theorem PsL.idx : π.isC ∨ π = kk := by
  have h1 := h.pP
  cases π with
  | kk => exact Or.inr rfl
  | w x => exact absurd h.rg.2 (not_le.2 (ev_wK h.pL))
  | nx m => exact Or.inl trivial
  | ps _ _ _ => exact Or.inl trivial
  | _ => exact absurd h1 id
end

/-! ## Chains -/
theorem an_ps {π d s : Tt} (h : π.isC) : anL (ps π d s) = π :: anL π := by simp [anL, h]
theorem an_no {π d s : Tt} (h : ¬ π.isC) : anL (ps π d s) = [] := by simp [anL, h]
theorem anL_L : ∀ {p q : Tt}, Lg B β p → q ∈ anL p → q.isC ∧ Lg B β q ∧ ev B p < ev B q ∧ ∀ e, e ∈ anL q → e ∈ anL p := by
  intro p
  induction p with
  | ps π d s ih _ _ =>
    intro q hp hq
    have h := lg_ps.1 hp
    by_cases hc : π.isC
    · rw [an_ps hc] at hq ⊢
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hc, h.pL, h.lt, fun e he => List.mem_cons_of_mem _ he⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih h.pL hq
        exact ⟨h1, h2, h.lt.trans h3, fun e he => List.mem_cons_of_mem _ (h4 e he)⟩
    · rw [an_no hc] at hq; simp at hq
  | _ => intro q _ hq; simp [anL] at hq
/-- What is attached to `γ`: its stage and the coefficients of its degree. -/
def Att (B : Big N) (ds γ c : Tt) : Prop := match γ with
  | ps _ d s => c = s ∨ (Vq B (ev B d) ∧ ev B c ∈ cfs N (nu B d))
  | _ => Vq B (ev B ds) ∧ ev B c ∈ cfs N (nu B ds)

/-! ## Coefficients are subterms -/
theorem w_of {q : Tt} (hq : q.isP) (hL : Lg B β q) (h : B.K < ev B q) : ∃ x, q = w x := by
  cases q with
  | w x => exact ⟨x, rfl⟩
  | kk => exact absurd h (lt_irrefl _)
  | nx m => exact absurd h (ev_C (p := nx m) trivial hL).not_lt
  | ps π d s => exact absurd h (ev_C (p := ps π d s) trivial hL).not_lt
  | _ => exact absurd hq id
/-- `x` occurs in `y`, outside of collapses. -/
def Sub (x y : Tt) : Prop := ∀ e, e ∈ cmL x → e ∈ cmL y
theorem Sub.sb {x y e : Tt} (h : Sub x y) (he : e ∈ sbL B t x) : e ∈ sbL B t y := by obtain ⟨q, h1, h2⟩ := sb_cm.1 he; exact sb_cm.2 ⟨q, h q h1, h2⟩
theorem Sub.cr {x y e : Tt} (h : Sub x y) (he : e ∈ crL B t x) : e ∈ crL B t y := by obtain ⟨q, h1, h2⟩ := cr_cm.1 he; exact cr_cm.2 ⟨q, h q h1, h2⟩
theorem mem_sub {q : Tt} : ∀ {y : Tt}, Mem q y → Sub q y
  | cons p r, h => by
    intro e he; simp only [cmL, List.mem_append]
    rcases h with rfl | h
    exacts [Or.inl he, Or.inr (mem_sub h e he)]
/-- An exponent of a term. -/
theorem exp_sub {y : Tt} {v : Ordinal.{0}} (hO : y.isO) (hy : Lg B β y) (h : Pc (ev B y) (ω ^ v)) (hv : B.K < v) :
    ∃ x, x.isO ∧ Lg B β x ∧ ev B x = v ∧ Sub x y ∧ Mem (w x) y := by
  obtain ⟨q, h1, h2⟩ := (pc_ev hO hy).1 h
  obtain ⟨q1, q2⟩ := Mem.lg hy h1
  obtain ⟨x, rfl⟩ := w_of q1 q2 (by rw [← h2]; exact lt_pow hv)
  exact ⟨x, q2.1, q2.2.1, ((opow_right_inj one_lt_omega0).1 h2).symm, fun e he => mem_sub h1 e he, h1⟩
theorem lab_sub {y : Tt} {j : ℕ} {v : Ordinal.{0}} (hO : y.isO) (hy : Lg B β y) (hv : B.K < v) (h : Pc (ev B y) (lab B.K j v) ∨ Pc (ev B y) (labY B.K j v)) :
    ∃ x, x.isO ∧ Lg B β x ∧ ev B x = v ∧ Sub x y := by
  have : ∃ a, B.K < ω ^ v ♯ a ∧ Pc (ev B y) (ω ^ (ω ^ v ♯ a)) := by
    rcases h with h | h
    · exact ⟨_, exp_gt hv j, h⟩
    · refine ⟨Zz B.K ♯ rp B.K j, (lt_opow_of hv).trans_le le_self_nadd, ?_⟩
      rw [← nadd_assoc]; exact h
  obtain ⟨a, ha, h⟩ := this
  obtain ⟨z, h1, h2, h3, h4, _⟩ := exp_sub hO hy h ha
  obtain ⟨x, h5, h6, h7, h8, _⟩ := exp_sub h1 h2 (h3 ▸ pc_add.2 (Or.inl (pc_self v))) hv
  exact ⟨x, h5, h6, h7, fun e he => h4 e (h8 e he)⟩
theorem tc_sub : ∀ {ξ : Deg} {z : Tt}, z.isO → Lg B β z → Gd B ξ → ev B z = tc B.K ξ → ∀ c ∈ ξ.cf, ∃ x, x.isO ∧ Lg B β x ∧ ev B x = c ∧ Sub x z := by
  intro ξ
  suffices h : ∀ n, ∀ {ξ : Deg} {z : Tt}, sizeOf ξ ≤ n → z.isO → Lg B β z → Gd B ξ → ev B z = tc B.K ξ → ∀ c ∈ ξ.cf, ∃ x, x.isO ∧ Lg B β x ∧ ev B x = c ∧ Sub x z from
    fun {z} => h _ le_rfl
  clear ξ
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
    · exact lab_sub hO hz ((K_Zz (Kpos B)).trans_le (hG c hi.cf.1)) (Or.inl (e ▸ pc_tc.2 (Or.inr ⟨i, y, c, hi, Or.inr rfl⟩)))
    · obtain ⟨x, h2, h3, h4, h5⟩ := lab_sub hO hz (tc_gt (Kpos B) y) (Or.inr (e ▸ pc_tc.2 (Or.inr ⟨i, y, c', hi, Or.inl rfl⟩)))
      obtain ⟨x', h6, h7, h8, h9⟩ := ih (by have := hi.sz; omega) h2 h3 (fun d hd => hG d (hi.cf.2 hd)) h4 c h1
      exact ⟨x', h6, h7, h8, fun e he => h5 e (h9 e he)⟩
/-- Coefficients of the sequence coded by `d` are values of terms that occur in `d`. -/
theorem cf_sub {d : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) {c : Ordinal.{0}} (hc : c ∈ cfs N (nu B d)) : ∃ x, x.isO ∧ Lg B β x ∧ ev B x = c ∧ Sub x d := by
  obtain ⟨h1, h2⟩ := dc_spec B hv
  obtain ⟨i, hi, hi', hc⟩ := hc
  have hne : dc B (ev B d) i ≠ .nil := fun h => by unfold nu at hc; rw [h] at hc; exact hc
  have hp : Pc (Own.code N B.K (dc B (ev B d))) (lab B.K i (tc B.K (dc B (ev B d) i))) := pc_code.2 ⟨i, hi, hi', hne, rfl⟩
  rw [h2] at hp
  obtain ⟨z, h3, h4, h5, h6⟩ := lab_sub (j := i) hO hd (tc_gt (Kpos B) (dc B (ev B d) i)) (Or.inl hp)
  obtain ⟨x, h7, h8, h9, h10⟩ := tc_sub h3 h4 (h1.1 i hi hi') h5 c hc
  exact ⟨x, h7, h8, h9, fun e he => h6 e (h10 e he)⟩
theorem cf_sub' {d c : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) (hcO : c.isO) (hcL : Lg B β c) (hc : ev B c ∈ cfs N (nu B d)) : Sub c d := by
  obtain ⟨x, h1, h2, h3, h4⟩ := cf_sub hO hd hv hc
  rwa [ev_inj h2 hcL h1 hcO h3] at h4
/-- **Coherence along chains of indices.** -/
theorem chain {ds : Tt} (hds : cmL ds = []) (hdO : ds.isO) (hdL : Lg B β ds) : ∀ {p γ c : Tt}, p.isC → Lg B β p → (γ = p ∨ γ ∈ anL p) → c.isO → Lg B β c → Att B ds γ c →
    (∀ π d a, ps π d a ∈ sbL B (ev B p) c → ev B a < ev B c) ∧ ∀ e ∈ crL B (ev B p) c, e ∈ crL B (ev B p) p := by
  intro p
  have dsN : ∀ {t : Ordinal.{0}} {c : Tt}, c.isO → Lg B β c → Vq B (ev B ds) → ev B c ∈ cfs N (nu B ds) → sbL B t c = [] ∧ crL B t c = [] := by
    intro t c hcO hcL hv hc
    have h1 := cf_sub' hdO hdL hv hcO hcL hc
    have h2 : cmL c = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by have := h1 e he; rw [hds] at this; simp at this
    constructor <;> refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
    · obtain ⟨q, hq, _⟩ := sb_cm.1 he; rw [h2] at hq; simp at hq
    · obtain ⟨q, hq, _⟩ := cr_cm.1 he; rw [h2] at hq; simp at hq
  induction p with
  | nx m _ =>
    intro γ c _ hp hγ hcO hcL hA
    obtain rfl : γ = nx m := by rcases hγ with h | h; exacts [h, by simp [anL] at h]
    obtain ⟨h1, h2⟩ := dsN (t := ev B (nx m)) hcO hcL hA.1 hA.2
    rw [h1, h2]; exact ⟨fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩
  | ps π d s ih _ _ =>
    intro γ c _ hp hγ hcO hcL hA
    have h := lg_ps.1 hp
    by_cases hγp : γ = ps π d s
    · subst hγp
      rcases hA with rfl | ⟨hv, hc⟩
      · exact ⟨fun π' d' a h1 => h.stg (Or.inr (Or.inr rfl)) h1, fun e he => h.K_arg (Or.inr (Or.inr rfl)) he⟩
      · have h1 := cf_sub' h.dO h.dL hv hcO hcL hc
        refine ⟨fun π' d' a h2 => ?_, fun e he => h.K_arg (Or.inr (Or.inl rfl)) (h1.cr he)⟩
        obtain ⟨i, hi, hi', hci⟩ := hc
        rcases Own.st_lt.1 ((hu hcL).1 (h.cand.coh i hi hi' _ hci) _ _ _ h2) with h3 | ⟨_, h3⟩
        exacts [h3, absurd h3 (Ordinal.not_lt_zero _)]
    · have hγ' := hγ.resolve_left hγp
      by_cases hc : π.isC
      · rw [an_ps hc] at hγ'
        obtain ⟨h1, h2⟩ := ih hc h.pL (List.mem_cons.1 hγ') hcO hcL hA
        have h3 : ∀ e ∈ crL B (ev B π) c, ev B e < ev B (ps π d s) ∧ e ∈ crL B (ev B (ps π d s)) (ps π d s) := fun e he => h.Kπ (h2 e he)
        obtain ⟨h4, h5⟩ := rebase (t := ev B π) (u := ev B (ps π d s)) _ le_rfl hcL (fun q hq => h.lt.le.trans (sbL_L hcL hq).2.2.1) fun e he => (h3 e he).1
        exact ⟨fun π' d' a h6 => h1 π' d' a ((h5 _).1 h6), fun e he => (h3 e ((h4 e).1 he)).2⟩
      · rw [an_no hc] at hγ'; simp at hγ'
  | _ => intro γ c h; exact absurd h id
/-- Stages increase down the chain. -/
theorem chain_st : ∀ {p π d a : Tt}, Lg B β p → ps π d a ∈ anL p → ∃ π' d' a', p = ps π' d' a' ∧ ev B a < ev B a' := by
  intro p
  induction p with
  | ps π' d' s' ih _ _ =>
    intro π d a hp hq
    have h := lg_ps.1 hp
    by_cases hc : π'.isC
    · rw [an_ps hc] at hq
      refine ⟨_, _, _, rfl, ?_⟩
      have key : ∀ {π1 d1 a1 : Tt}, π' = ps π1 d1 a1 → ev B a1 < ev B s' := by
        rintro π1 d1 a1 rfl
        exact h.stg (Or.inl rfl) ((sb_ar (q := ps π1 d1 a1) trivial h.lt.not_lt).2 (Or.inl rfl))
      rcases List.mem_cons.1 hq with h1 | h1
      · exact key h1.symm
      · obtain ⟨π1, d1, a1, h2, h3⟩ := ih h.pL h1; exact h3.trans (key h2)
    · rw [an_no hc] at hq; simp at hq
  | _ => intro π d a _ hq; simp [anL] at hq

/-! ## Sums -/
theorem ex_lt {p q : Tt} (hp : p.isP) (hpL : Lg B β p) (hq : q.isP) (hqL : Lg B β q) (h : ev B p < ev B q) : ev B (ex p) < ev B (ex q) := by
  have key : ∀ {p : Tt}, p.isP → Lg B β p → (∃ x, p = w x) ∨ (ex p = sg p ∧ ev B p ≤ B.K) := by
    intro p hp hL
    cases p with
    | w x => exact Or.inl ⟨x, rfl⟩
    | kk => exact Or.inr ⟨rfl, le_rfl⟩
    | nx m => exact Or.inr ⟨rfl, (ev_C (p := nx m) trivial hL).le⟩
    | ps π d s => exact Or.inr ⟨rfl, (ev_C (p := ps π d s) trivial hL).le⟩
    | _ => exact absurd hp id
  rcases key hp hpL with ⟨x, rfl⟩ | ⟨h1, h2⟩ <;> rcases key hq hqL with ⟨y, rfl⟩ | ⟨h3, h4⟩
  · exact (opow_lt_opow_iff_right one_lt_omega0).1 h
  · exact absurd (h.trans_le h4) (ev_wK hpL).not_lt
  · rw [h1, ev_sg]; exact h2.trans_lt hqL.2.2
  · rw [h1, h3, ev_sg, ev_sg]; exact h
theorem ex_le {p q : Tt} (hp : p.isP) (hpL : Lg B β p) (hq : q.isP) (hqL : Lg B β q) (h : ev B p ≤ ev B q) : ev B (ex p) ≤ ev B (ex q) := by
  rcases h.lt_or_eq with h | h
  · exact (ex_lt hp hpL hq hqL h).le
  · rw [evP_inj hpL hqL hp hq h]
theorem ex_L {p : Tt} (hp : p.isP) (hL : Lg B β p) : (ex p).isO ∧ Lg B β (ex p) := by
  cases p with
  | w x => exact ⟨hL.1, hL.2.1⟩
  | kk => exact sg_L hp hL
  | nx m => exact sg_L hp hL
  | ps π d s => exact sg_L hp hL
  | _ => exact absurd hp id
theorem ex_self {p : Tt} (hp : p.isP) (hL : Lg B β p) : ev B (ex p) ≤ ev B p := by
  cases p with
  | w x => exact right_le_opow _ one_lt_omega0
  | kk => exact (ev_sg _).le
  | nx m => exact (ev_sg _).le
  | ps π d s => exact (ev_sg _).le
  | _ => exact absurd hp id
theorem ex_cm {p e : Tt} (hp : p.isP) : e ∈ cmL (ex p) ↔ e ∈ cmL p := by
  cases p with
  | w x => exact Iff.rfl
  | kk => exact cm_sg
  | nx m => exact cm_sg
  | ps π d s => exact cm_sg
  | _ => exact absurd hp id
theorem snoc_ev {q : Tt} {y : Tt} : y.isO → Lg B β y → ev B (snoc y q) = ev B y ♯ ev B q := by
  induction y with
  | oo => intro _ _; show ev B (sg q) = _; rw [ev_sg, ev, zero_nadd]
  | cons p r _ ih => intro _ h; rw [snoc, ev, ih h.2.2.1 h.2.2.2.1, ev, nadd_assoc]
  | _ => intro h; exact absurd h id
theorem snoc_cm {q e : Tt} {y : Tt} : y.isO → Lg B β y → (e ∈ cmL (snoc y q) ↔ e ∈ cmL y ∨ e ∈ cmL q) := by
  induction y with
  | oo => intro _ _; show e ∈ cmL (sg q) ↔ _; rw [cm_sg]; simp [cmL]
  | cons p r _ ih => intro _ h; rw [snoc, cmL, List.mem_append, ih h.2.2.1 h.2.2.2.1, cmL, List.mem_append, or_assoc]
  | _ => intro h; exact absurd h id
theorem snoc_mem {q e : Tt} {y : Tt} : y.isO → Lg B β y → (Mem e (snoc y q) ↔ Mem e y ∨ e = q) := by
  induction y with
  | oo => intro _ _; exact ⟨fun h => h.elim Or.inr fun h => absurd h id, fun h => h.elim (fun h => absurd h id) Or.inl⟩
  | cons p r _ ih => intro _ h; exact (or_congr Iff.rfl (ih h.2.2.1 h.2.2.2.1)).trans or_assoc.symm
  | _ => intro h; exact absurd h id
theorem snoc_sz {q : Tt} {y : Tt} : y.isO → Lg B β y → (snoc y q).sz = y.sz + q.sz + 1 := by
  induction y with
  | oo => intro _ _; show (sg q).sz = _; rw [sz_sg]; simp only [Tt.sz]; omega
  | cons p r _ ih => intro _ h; simp only [snoc, Tt.sz]; rw [ih h.2.2.1 h.2.2.2.1]; omega
  | _ => intro h; exact absurd h id
/-- Every nonzero term is a sum with a last summand. -/
theorem snoc_ex {x : Tt} : x.isO → Lg B β x → x ≠ oo → ∃ y q, x = snoc y q ∧ y.isO ∧ Lg B β y ∧ q.isP ∧ Lg B β q := by
  induction x with
  | oo => intro _ _ h; exact absurd rfl h
  | cons p r _ ih =>
    intro _ h _
    by_cases hr : r = oo
    · subst hr; exact ⟨oo, p, rfl, trivial, trivial, h.1, h.2.1⟩
    · obtain ⟨y, q, h1, h2, h3, h4, h5⟩ := ih h.2.2.1 h.2.2.2.1 hr
      subst h1
      exact ⟨cons p y, q, rfl, trivial, ⟨h.1, h.2.1, h2, h3, fun a ha => h.2.2.2.2 a ((snoc_mem h2 h3).2 (Or.inl ha))⟩, h4, h5⟩
  | _ => intro h; exact absurd h id
/-- Terms between `y` and `y + q`. -/
theorem snoc_mid {q : Tt} (hq : q.isP) (hqL : Lg B β q) : ∀ {y x : Tt}, y.isO → Lg B β y → x.isO → Lg B β x → Lg B β (snoc y q) → ev B y < ev B x → ev B x < ev B (snoc y q) →
    ∃ x' q', x = snoc x' q' ∧ x'.isO ∧ Lg B β x' ∧ q'.isP ∧ Lg B β q' ∧ ev B q' < ev B q ∧ ev B y ≤ ev B x' := by
  intro y
  induction y with
  | oo =>
    intro x _ _ hO hx _ h1 h2
    have hx0 : x ≠ oo := fun h => by subst h; exact lt_irrefl _ h1
    obtain ⟨x', q', h3, h4, h5, h6, h7⟩ := snoc_ex hO hx hx0
    refine ⟨x', q', h3, h4, h5, h6, h7, ?_, Ordinal.zero_le _⟩
    refine lt_of_le_of_lt (Mem.le hx ?_) (h2.trans_eq (ev_sg q))
    rw [h3]; exact (snoc_mem h4 h5).2 (Or.inr rfl)
  | cons p r _ ih =>
    intro x _ hy hO hx hz h1 h2
    cases x with
    | oo => exact absurd h1 (not_lt.2 (Ordinal.zero_le _))
    | cons p' r' =>
      have g1 := (lt_cons hy hx).1 h1
      have g2 := (lt_cons hx hz).1 h2
      have e : ev B p' = ev B p := by
        rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
        exacts [absurd g2 g1.not_lt, absurd g2.1 g1.ne', absurd g1.1 g2.ne', g2.1]
      obtain rfl := evP_inj hx.2.1 hy.2.1 hx.1 hy.1 e
      have g1' := (g1.resolve_left (lt_irrefl _)).2
      have g2' := (g2.resolve_left (lt_irrefl _)).2
      obtain ⟨x', q', h3, h4, h5, h6, h7, h8, h9⟩ := ih hy.2.2.1 hy.2.2.2.1 hx.2.2.1 hx.2.2.2.1 hz.2.2.2.1 g1' g2'
      refine ⟨cons p' x', q', by rw [h3]; rfl, trivial, ⟨hx.1, hx.2.1, h4, h5, fun a ha => hx.2.2.2.2 a ?_⟩, h6, h7, h8, nadd_le_nadd_left h9 _⟩
      rw [h3]; exact (snoc_mem h4 h5).2 (Or.inl ha)
    | _ => exact absurd hO id
  | _ => intro x h; exact absurd h id
end ROCF.Nt
end
