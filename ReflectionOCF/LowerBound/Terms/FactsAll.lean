import ReflectionOCF.LowerBound.Terms.Facts3

/-!
# Terms satisfy `Ln.Fg`
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

theorem ex_tow {p : Tt} (hp : p.isP) (hL : Lg B β p) {k : ℕ} (h : ev B p < tow B (k + 1)) : ev B (ex p) < tow B k := by
  cases p with
  | w x => exact (opow_lt_opow_iff_right one_lt_omega0).1 h
  | kk => show ev B (sg kk) < _; rw [ev_sg]; exact tow_K B k
  | nx m => show ev B (sg (nx m)) < _; rw [ev_sg]; exact (ev_C (p := nx m) trivial hL).trans (tow_K B k)
  | ps π d s => show ev B (sg (ps π d s)) < _; rw [ev_sg]; exact (ev_C (p := ps π d s) trivial hL).trans (tow_K B k)
  | _ => exact absurd hp id
theorem snoc_ne {y q : Tt} (h : y.isO) : snoc y q ≠ oo ∧ (snoc y q).isO := by cases y <;> first | exact absurd h id | exact ⟨fun h => (by cases h), trivial⟩
/-- Legal decomposition. -/
theorem sn_L {y z e : TT B β} {q : Tt} (h : z.1 = snoc y.1 q) : q.isP ∧ Lg B β q := by
  have hz := z.2.2; rw [h] at hz
  exact Mem.lg hz ((snoc_mem y.2.1 y.2.2).2 (Or.inr rfl))
theorem sn_L' {y z : TT B β} {q : Tt} (h : z.1 = snoc y.1 q) : q.isP ∧ Lg B β q := sn_L (e := y) h
theorem ev0 {x : TT B β} : x.1 ≠ oo → 0 < ev B x.1 := fun h => by
  rcases x with ⟨x, hO, hL⟩
  cases x with
  | oo => exact absurd rfl h
  | cons p r => exact (ev_pos hL.1 hL.2.1).trans_le le_self_nadd
  | _ => exact absurd hO id
theorem ix_mem {β : Ordinal.{0}} {p : Tt} {t : Ordinal.{0}} (hp : p.isC) (h : t ≤ ev B p) : p ∈ sbL B t p := (sb_ar hp h.not_lt).2 (Or.inl rfl)

variable {n0 n : ℕ}
theorem fg (hn : n0 + 2 * N + 4 ≤ n) {ds : TT B (tow B n0)} (hds : DS B n ds) : Ln.Fg (RT n ds) (N - 2) n where
  tr := fun h1 h2 => lt_trans (α := Ordinal) h1 h2
  irr := fun h => lt_irrefl (α := Ordinal) _ h
  tot := fun {x y} => (lt_trichotomy (ev B x.1) (ev B y.1)).imp_right (Or.imp_left T_eq)
  KV := by
    rintro t d ⟨hV, q, hq, e⟩
    obtain ⟨p, e1, pC, pL, ep⟩ := vx hV
    rw [ep, e1, cr_sg] at hq
    obtain ⟨a, ha, hq⟩ := (K_iff pC).1 hq
    obtain ⟨_, aL, as⟩ := arL_L pC pL ha
    obtain ⟨qC, qL, h1, h2⟩ := crL_L aL hq
    refine ⟨hV, ⟨q, e, qC⟩, ?_, ?_⟩
    · show ev B d.1 < ev B t.1; rw [ep, e, ev_sg]; exact h1
    · show d.1.sz < t.1.sz; rw [e, e1, sz_sg, sz_sg]; omega
  crM := by
    rintro θ c d0 ⟨hV, q, hq, e⟩
    obtain ⟨m, h1, h2⟩ := lmax (B := B) hq
    obtain ⟨mC, mL, _⟩ := crL_L c.2.2 h1
    refine ⟨mkT m mC.isP mL, ⟨hV, m, h1, rfl⟩, ?_⟩
    rintro d ⟨_, b, hb, e'⟩
    have h3 := h2 b hb
    rcases h3.lt_or_eq with h4 | h4
    · right; show ev B d.1 < ev B (sg m); rw [e', ev_sg, ev_sg]; exact h4
    · left; refine T_eq ?_; show ev B d.1 = ev B (sg m); rw [e', ev_sg, ev_sg, h4]
  Bt1 := fun h => ⟨h.1.1, h.1.2, h.2.1⟩
  BtT := by
    rintro t s u h1 h2 h3 h4
    refine ⟨⟨h4, h1.1.2⟩, h2, fun π d a e => ?_⟩
    have := h1.2.2 π d a e
    rcases h3 with rfl | h3
    exacts [this, lt_trans (α := Ordinal) h3 this]
  climb := f_climb
  crV := by
    rintro θ c d ⟨hV, q, hq, e⟩
    obtain ⟨qC, qL, h1, _⟩ := crL_L c.2.2 hq
    exact ⟨⟨q, e, qC⟩, by show ev B d.1 < ev B θ.1; rw [e, ev_sg]; exact h1⟩
  cr9 := by
    rintro η t e hV h1 ⟨hη, q, hq, e1⟩
    have hle : ev B η.1 ≤ ev B t.1 := by rcases h1 with rfl | h1; exacts [le_rfl, le_of_lt (α := Ordinal) h1]
    obtain ⟨d, h2, h3⟩ := cr_up hle _ le_rfl t.2.2 hq
    obtain ⟨dC, dL, _⟩ := crL_L t.2.2 h2
    refine ⟨mkT d dC.isP dL, ⟨hV, d, h2, rfl⟩, ?_⟩
    rcases h3 with ⟨rfl, h3⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨Subtype.ext e1.symm, by show ev B e.1 < _; rw [e1, ev_sg]; exact h3⟩
    · right; refine ⟨?_, hη, q, cr_sg.2 h4, e1⟩
      rcases h3.lt_or_eq with h5 | h5
      · right; show ev B η.1 < ev B (sg d); rw [ev_sg]; exact h5
      · left; refine T_eq ?_; show ev B η.1 = ev B (sg d); rw [ev_sg]; exact h5
  dgE := by
    rintro γ ⟨q, e, qC⟩
    have hL := tT e
    cases q with
    | nx m => exact ⟨ds, Or.inr ⟨⟨m, e⟩, rfl⟩⟩
    | ps π d a => have h := lg_ps.1 hL; exact ⟨⟨d, h.dO, h.dL⟩, Or.inl ⟨π, a, e⟩⟩
    | _ => exact absurd qC id
  dg1 := by
    rintro γ ζ ζ' (⟨π, a, e⟩ | ⟨⟨m, e⟩, h⟩) (⟨π', a', e'⟩ | ⟨⟨m', e'⟩, h'⟩)
    · have := sg_inj (e.symm.trans e'); injection this with _ h _; exact Subtype.ext h
    · have := sg_inj (e.symm.trans e'); cases this
    · have := sg_inj (e.symm.trans e'); cases this
    · rw [h, h']
  dgB := by
    rintro γ ζ (⟨π, a, e⟩ | ⟨⟨m, e⟩, rfl⟩)
    · have h := lg_ps.1 (tT e)
      refine ⟨⟨le_rfl, (h.d_tow h.sb).trans_le (tow_le' hn)⟩, ?_⟩
      rintro c ⟨q, hq, e'⟩
      exact ⟨_, e, q, h.mem_ar (Or.inr (Or.inl rfl)) hq, e'⟩
    · refine ⟨⟨le_rfl, hds.tow⟩, ?_⟩
      rintro c ⟨q, hq, e'⟩; rw [hds.cm] at hq; simp at hq
  CmV := by rintro x d ⟨q, hq, e⟩; exact ⟨q, e, (cmL_L x.2.2 hq).1⟩
  CmS := by
    rintro d c ⟨p, e, pC⟩ ⟨q, hq, e'⟩
    rw [e, cm_sg, cmL_C pC, List.mem_singleton] at hq
    subst hq; exact Subtype.ext (e'.trans e.symm)
  Cmax := by
    rintro x d0 ⟨q, hq, e⟩
    obtain ⟨m, h1, h2⟩ := lmax (B := B) hq
    obtain ⟨mC, mL, _⟩ := cmL_L x.2.2 h1
    refine ⟨mkT m mC.isP mL, ⟨m, h1, rfl⟩, ?_⟩
    rintro d ⟨b, hb, e'⟩
    rcases (h2 b hb).lt_or_eq with h4 | h4
    · right; show ev B d.1 < ev B (sg m); rw [e', ev_sg, ev_sg]; exact h4
    · left; refine T_eq ?_; show ev B d.1 = ev B (sg m); rw [e', ev_sg, ev_sg, h4]
  CmLe := by
    rintro x y d hx hy ⟨q, hq, e⟩
    have hx' : ev B x.1 < B.K := (hx : ev B x.1 < ev B (sg kk)).trans_eq (ev_sg kk)
    have hle : ev B y.1 ≤ ev B x.1 := by rcases hy with rfl | h1; exacts [le_rfl, le_of_lt (α := Ordinal) h1]
    have hqy := (cmK y.2.1 y.2.2 (hle.trans_lt hx')).1 hq
    have h1 := Mem.le y.2.2 hqy
    obtain ⟨qP, qL⟩ := Mem.lg y.2.2 hqy
    rcases hy with rfl | hy
    · exact ⟨d, ⟨q, hq, e⟩, Or.inl rfl⟩
    · by_contra hc
      push_neg at hc
      have h2 : ev B x.1 < ev B q := by
        refine ev_lt_np (ev_np qP qL) (ev_pos qP qL) x.2.1 x.2.2 fun a ha => ?_
        obtain ⟨aP, aL⟩ := Mem.lg x.2.2 ha
        by_contra h3
        refine hc (mkT a aP aL) ⟨a, (cmK x.2.1 x.2.2 hx').2 ha, rfl⟩ ?_
        rcases (not_lt.1 h3).lt_or_eq with h4 | h4
        · right; show ev B d.1 < ev B (sg a); rw [e, ev_sg, ev_sg]; exact h4
        · left; refine T_eq ?_; show ev B d.1 = ev B (sg a); rw [e, ev_sg, ev_sg, h4]
      exact absurd (h1.trans hle) (not_le.2 h2)
  Vk := by
    rintro x hx; obtain ⟨p, _, pC, pL, ep⟩ := vx hx
    show ev B x.1 < ev B (sg kk); rw [ep, ev_sg]; exact ev_C pC pL
  arV := by
    rintro v c ⟨p, e, q, hq, e'⟩
    have pC : p.isC := by
      have hL := tP e
      cases p with
      | nx m => trivial
      | ps π d a => trivial
      | _ => simp [arL] at hq
    obtain ⟨h1, h2, h3⟩ := arL_L pC (tT e) hq
    exact ⟨⟨p, e, pC⟩, ⟨q, e', h1⟩, by show c.1.sz < v.1.sz; rw [e, e', sz_sg, sz_sg]; omega⟩
  Kar := by
    rintro v d ⟨hV, q, hq, e⟩
    obtain ⟨p, e1, pC, pL, ep⟩ := vx hV
    have hq' := hq
    rw [ep, e1, cr_sg] at hq
    obtain ⟨a, ha, hq⟩ := (K_iff pC).1 hq
    obtain ⟨aC, aL, as⟩ := arL_L pC pL ha
    refine ⟨mkT a aC.isP aL, ⟨p, e1, a, ha, rfl⟩, ?_⟩
    by_cases h : ev B a < ev B p
    · rw [cr_lt aC h, List.mem_singleton] at hq; subst hq; exact Or.inl (Subtype.ext e.symm)
    · right; refine ⟨?_, hV, q, by rw [ep]; exact cr_sg.2 hq, e⟩
      rcases (not_lt.1 h).lt_or_eq with h5 | h5
      · right; show ev B v.1 < ev B (sg a); rw [ev_sg, ep]; exact h5
      · left; refine T_eq ?_; show ev B v.1 = ev B (sg a); rw [ev_sg, ep]; exact h5
  stE := by
    rintro v ⟨q, e, qC⟩
    have hL := tT e
    cases q with
    | nx m => exact Or.inl ⟨m, e⟩
    | ps π d a => have h := lg_ps.1 hL; exact Or.inr ⟨⟨a, h.sO, h.sL⟩, π, d, e⟩
    | _ => exact absurd qC id
  stB := by
    rintro v a ⟨π, d, e⟩
    have h := lg_ps.1 (tT e)
    refine ⟨⟨_, e, trivial⟩, ⟨le_rfl, h.sb.trans_le (tow_le' (by omega))⟩, ?_⟩
    rintro c ⟨q, hq, e'⟩; exact ⟨_, e, q, h.mem_ar (Or.inr (Or.inr rfl)) hq, e'⟩
  st1 := by
    rintro v a a' ⟨π, d, e⟩ ⟨π', d', e'⟩
    have := sg_inj (e.symm.trans e'); injection this with _ _ h; exact Subtype.ext h
  NxV := by rintro v ⟨m, e⟩; exact ⟨_, e, trivial⟩
  stN := by rintro v a ⟨m, e⟩ ⟨π, d, e'⟩; have := sg_inj (e.symm.trans e'); cases this
  NxK := by
    rintro v c ⟨m, e⟩ ⟨p, e1, q, hq, e2⟩
    obtain rfl := sg_inj (e.symm.trans e1)
    have hL := tT e
    refine ⟨⟨_, e, trivial⟩, q, ?_, e2⟩
    rw [tE e, e, cr_sg]
    refine (K_iff (p := nx m) trivial).2 ⟨q, hq, ?_⟩
    obtain ⟨qC, qL, _⟩ := cmL_L hL.2.1 hq
    rcases hL.2.2.2 with rfl | ⟨q', rfl, qC', _⟩
    · simp [arL, cmL] at hq
    · have : q = q' := by simpa [arL, cmL, cmL_C qC'] using hq
      subst this
      have h2 : ev B q < ev B (nx (cons q oo)) := by show ev B q < nxt (ev B (cons q oo)); rw [ev_one]; exact lt_nxt _
      rw [cr_lt qC h2]; exact List.mem_singleton_self _
  NxB := f_NxB
  tri := f_tri
  sc1 := by
    rintro s c ⟨p, e, q, hq, e'⟩
    have hL := tT e
    cases p with
    | nx m =>
      left
      refine ⟨⟨_, e, trivial⟩, q, ?_, e'⟩
      rw [tE e, e, cr_sg]
      refine (K_iff (p := nx m) trivial).2 ⟨q, hq, ?_⟩
      obtain ⟨qC, qL, _⟩ := cmL_L hL.2.1 hq
      rcases hL.2.2.2 with rfl | ⟨q', rfl, qC', _⟩
      · simp [arL, cmL] at hq
      · have : q = q' := by simpa [arL, cmL, cmL_C qC'] using hq
        subst this
        have h2 : ev B q < ev B (nx (cons q oo)) := by show ev B q < nxt (ev B (cons q oo)); rw [ev_one]; exact lt_nxt _
        rw [cr_lt qC h2]; exact List.mem_singleton_self _
    | ps π d a =>
      have h := lg_ps.1 hL
      obtain ⟨qC, qL, _⟩ := arL_L (p := ps π d a) trivial hL hq
      by_cases h1 : ev B q < ev B (ps π d a)
      · left; refine ⟨⟨_, e, trivial⟩, q, ?_, e'⟩
        rw [tE e, e, cr_sg]
        exact (K_iff (p := ps π d a) trivial).2 ⟨q, hq, by rw [cr_lt qC h1]; exact List.mem_singleton_self _⟩
      · right; refine ⟨π, d, a, e, q, ?_, e'⟩
        rw [tE e]
        have h2 : q ∈ sbL B (ev B (ps π d a)) q := (sb_ar qC h1).2 (Or.inl rfl)
        simp only [arL, List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        exacts [Or.inl (sb_cm.2 ⟨q, hq, h2⟩), Or.inr (Or.inl (sb_cm.2 ⟨q, hq, h2⟩)), Or.inr (Or.inr (sb_cm.2 ⟨q, hq, h2⟩))]
    | _ => simp [arL] at hq
  sc2 := by
    rintro s c c' ⟨π, d, a, e, q, hq, e'⟩ ⟨p, e1, q', hq', e2⟩
    obtain rfl := sg_inj (e'.symm.trans e1)
    have h := lg_ps.1 (tT e)
    rw [tE e] at hq
    obtain ⟨x, hx, hqx⟩ : ∃ x, (x = π ∨ x = d ∨ x = a) ∧ q ∈ sbL B (ev B (ps π d a)) x := by
      rcases hq with hq | hq | hq
      exacts [⟨π, Or.inl rfl, hq⟩, ⟨d, Or.inr (Or.inl rfl), hq⟩, ⟨a, Or.inr (Or.inr rfl), hq⟩]
    obtain ⟨g1, g2⟩ := sb_step _ le_rfl (Lx h hx) hqx hq'
    by_cases h1 : ev B q' < ev B (ps π d a)
    · left; exact ⟨⟨_, e, trivial⟩, q', by rw [tE e, e, cr_sg]; exact h.K_arg hx (g1 h1), e2⟩
    · right; refine ⟨π, d, a, e, q', ?_, e2⟩
      rw [tE e]
      have := g2 (not_lt.1 h1)
      rcases hx with rfl | rfl | rfl
      exacts [Or.inl this, Or.inr (Or.inl this), Or.inr (Or.inr this)]
  sc3 := by
    rintro s c ⟨π, d, a, e, q, hq, e'⟩
    have h := lg_ps.1 (tT e)
    rw [tE e] at hq
    obtain ⟨x, hx, hqx⟩ : ∃ x, (x = π ∨ x = d ∨ x = a) ∧ q ∈ sbL B (ev B (ps π d a)) x := by
      rcases hq with hq | hq | hq
      exacts [⟨π, Or.inl rfl, hq⟩, ⟨d, Or.inr (Or.inl rfl), hq⟩, ⟨a, Or.inr (Or.inr rfl), hq⟩]
    refine ⟨⟨q, e', (sbL_L (Lx h hx) hqx).1⟩, ?_⟩
    rintro b g ⟨π1, d1, e1⟩ ⟨π2, d2, e2⟩
    have := sg_inj (e.symm.trans e1); injection this with _ _ h3; subst h3
    obtain rfl := sg_inj (e'.symm.trans e2)
    exact h.stg hx hqx
  scN := by rintro s c ⟨m, e⟩ ⟨π, d, a, e', _⟩; have := sg_inj (e.symm.trans e'); cases this
  z0l := fun {x} h => Ordinal.not_lt_zero _ (h : ev B x.1 < 0)
  SnT := by
    rintro y e z ⟨q, h1, h2⟩
    obtain ⟨qP, qL⟩ := sn_L' h1
    refine ⟨?_, ?_, ?_⟩
    · show ev B y.1 < ev B z.1
      rw [h1, snoc_ev y.2.1 y.2.2]
      have := nadd_lt_nadd_left (ev_pos qP qL) (ev B y.1); rwa [nadd_zero] at this
    · show y.1.sz < z.1.sz; rw [h1, snoc_sz y.2.1 y.2.2]; have := q.sz_pos; omega
    · rintro d (⟨p, hp, e'⟩ | ⟨p, hp, e'⟩)
      · exact ⟨p, by rw [h1]; exact (snoc_cm y.2.1 y.2.2).2 (Or.inl hp), e'⟩
      · rw [h2] at hp; exact ⟨p, by rw [h1]; exact (snoc_cm y.2.1 y.2.2).2 (Or.inr ((ex_cm qP).1 hp)), e'⟩
  dec := by
    rintro x hx
    obtain ⟨y, q, h1, h2, h3, h4, h5⟩ := snoc_ex x.2.1 x.2.2 fun h => hx (Subtype.ext h)
    exact ⟨⟨y, h2, h3⟩, ⟨ex q, ex_L h4 h5⟩, q, h1, rfl⟩
  mid := by
    rintro y e z x ⟨q, h1, h2⟩ h3 h4
    obtain ⟨qP, qL⟩ := sn_L' h1
    have hz := z.2.2; rw [h1] at hz
    obtain ⟨x', q', g1, g2, g3, g4, g5, g6, g7⟩ := snoc_mid qP qL y.2.1 y.2.2 x.2.1 x.2.2 hz h3 (by have : ev B x.1 < ev B z.1 := h4; rwa [h1] at this)
    refine ⟨⟨x', g2, g3⟩, ⟨ex q', ex_L g4 g5⟩, ⟨q', g1, rfl⟩, ?_, ?_⟩
    · show ev B (ex q') < ev B e.1; rw [h2]; exact ex_lt g4 g5 qP qL g6
    · rcases g7.lt_or_eq with h | h
      exacts [Or.inr h, Or.inl (T_eq h)]
  LEs := by
    rintro y e' x e ⟨q, h1, h2⟩ h3
    constructor
    · have := h3 q (by rw [h1]; exact (snoc_mem y.2.1 y.2.2).2 (Or.inr rfl))
      rw [← h2] at this
      rcases this.lt_or_eq with h | h
      exacts [Or.inr h, Or.inl (T_eq h)]
    · exact fun p hp => h3 p (by rw [h1]; exact (snoc_mem y.2.1 y.2.2).2 (Or.inl hp))
  lead := by
    rintro ⟨x, xO, xL⟩ hx
    cases x with
    | oo => exact absurd rfl hx
    | cons p r =>
      have hP := xL.1; have hL := xL.2.1
      refine ⟨⟨ex p, ex_L hP hL⟩, ?_, ?_, ?_, ?_⟩
      · rintro q (rfl | hq)
        · exact le_rfl
        · obtain ⟨h1, h2⟩ := Mem.lg xL.2.2.2.1 hq
          exact ex_le h1 h2 hP hL (xL.2.2.2.2 q hq)
      · have : ev B (ex p) ≤ ev B (cons p r) := (ex_self hP hL).trans le_self_nadd
        rcases this.lt_or_eq with h | h
        exacts [Or.inr h, Or.inl (T_eq h)]
      · rintro d ⟨q, hq, e⟩
        exact ⟨q, List.mem_append.2 (Or.inl ((ex_cm hP).1 hq)), e⟩
      · cases p with
        | kk => exact Or.inr (Or.inl rfl)
        | w y => right; right; show y.sz < (cons (w y) r).sz; simp only [Tt.sz]; omega
        | nx m => exact Or.inl ⟨⟨_, rfl, trivial⟩, _, List.mem_append.2 (Or.inl (List.mem_singleton_self _)), rfl⟩
        | ps π d s => exact Or.inl ⟨⟨_, rfl, trivial⟩, _, List.mem_append.2 (Or.inl (List.mem_singleton_self _)), rfl⟩
        | _ => exact absurd hP id
    | _ => exact absurd xO id
  Bd0 := by
    rintro x ⟨_, h⟩
    have h1 : ev B x.1 < Order.succ B.K := by rw [← nadd_one]; exact h
    have h2 : ev B x.1 ≤ ev B (sg kk) := by rw [ev_sg]; exact Order.lt_succ_iff.1 h1
    rcases h2.lt_or_eq with h | h
    exacts [Or.inr h, Or.inl (T_eq h)]
  BdS := by
    rintro k ⟨x, xO, xL⟩ hk ⟨_, h⟩
    cases x with
    | oo => exact Or.inl rfl
    | cons p r =>
      right
      have hP := xL.1; have hL := xL.2.1
      refine ⟨⟨ex p, ex_L hP hL⟩, ?_, ⟨by omega, ex_tow hP hL (lt_of_le_of_lt le_self_nadd h)⟩, ?_⟩
      · rintro q (rfl | hq)
        · exact le_rfl
        · obtain ⟨h1, h2⟩ := Mem.lg xL.2.2.2.1 hq
          exact ex_le h1 h2 hP hL (xL.2.2.2.2 q hq)
      · rintro d ⟨q, hq, e⟩
        exact ⟨q, List.mem_append.2 (Or.inl ((ex_cm hP).1 hq)), e⟩
    | _ => exact absurd xO id
  BdD := fun hk h h1 => ⟨hk, lt_trans (α := Ordinal) h1 h.2⟩
  sbV := by
    rintro θ c d ⟨hV, q, hq, e⟩
    obtain ⟨qC, qL, h1, _⟩ := sbL_L c.2.2 hq
    refine ⟨⟨q, e, qC⟩, ?_⟩
    rcases h1.lt_or_eq with h | h
    · right; show ev B θ.1 < ev B d.1; rw [e, ev_sg]; exact h
    · left; refine T_eq ?_; rw [e, ev_sg]; exact h
  sbA := by
    rintro θ c d e ⟨hV, q, hq, e1⟩ ⟨p, e2, a, ha, e3⟩
    obtain rfl := sg_inj (e1.symm.trans e2)
    obtain ⟨g1, g2⟩ := sb_step _ le_rfl c.2.2 hq ha
    have ea : ev B e.1 = ev B a := by rw [e3, ev_sg]
    refine ⟨fun h => ⟨hV, a, g1 (by rw [← ea]; exact h), e3⟩, fun h => ⟨hV, a, g2 (by rw [← ea]; rcases h with rfl | h; exacts [le_rfl, le_of_lt (α := Ordinal) h]), e3⟩⟩
  sbC := by
    rintro θ c d hV ⟨q, hq, e⟩
    obtain ⟨qC, qL, _⟩ := cmL_L c.2.2 hq
    have ea : ev B d.1 = ev B q := by rw [e, ev_sg]
    refine ⟨fun h => ⟨hV, q, cr_cm.2 ⟨q, hq, by rw [cr_lt qC (by rw [← ea]; exact h)]; exact List.mem_singleton_self _⟩, e⟩,
      fun h => ⟨hV, q, sb_cm.2 ⟨q, hq, ix_mem (β := B.K) qC (by rw [← ea]; rcases h with rfl | h; exacts [le_rfl, le_of_lt (α := Ordinal) h])⟩, e⟩⟩
  sbK := by
    rintro θ c d e ⟨hV, q, hq, e1⟩ ⟨_, a, ha, e2⟩
    obtain ⟨qC, qL, h1, _⟩ := sbL_L c.2.2 hq
    rw [tE e1, e1, cr_sg] at ha
    have ea : ev B e.1 = ev B a := by rw [e2, ev_sg]
    obtain ⟨g1, g2⟩ := cr_down h1 _ le_rfl qL ha
    refine ⟨fun h => ⟨hV, a, (sb_trans _ le_rfl c.2.2 hq).2 (g1 (by rw [← ea]; exact h)), e2⟩,
      fun h => ⟨hV, a, (sb_trans _ le_rfl c.2.2 hq).1 (g2 (by rw [← ea]; rcases h with rfl | h; exacts [le_rfl, le_of_lt (α := Ordinal) h])), e2⟩⟩
  sbI := by
    rintro θ c d π ⟨hV, q, hq, e1⟩ ⟨p, m, a, e2, e3⟩ ⟨p', e4, pC⟩
    obtain rfl := sg_inj (e1.symm.trans e2)
    obtain rfl := sg_inj (e3.symm.trans e4)
    obtain ⟨_, qL, h1, _⟩ := sbL_L c.2.2 hq
    have h := lg_ps.1 qL
    exact ⟨hV, p, (sb_step _ le_rfl c.2.2 hq (h.mem_ar (Or.inl rfl) (by rw [cmL_C pC]; exact List.mem_singleton_self _))).2 (h1.trans h.lt.le), e3⟩
  sbH := by
    rintro θ c d e h ⟨hV, q, hq, e1⟩ ⟨π, m, e2⟩
    obtain rfl := sg_inj (e1.symm.trans e2)
    exact h.2 _ _ _ hq
  sbR := by
    rintro θ δ c hθ hδ h1 h2
    obtain ⟨g1, g2⟩ := rebase (t := ev B θ.1) (u := ev B δ.1) _ le_rfl c.2.2
      (fun d hd => by
        obtain ⟨dC, dL, _⟩ := sbL_L c.2.2 hd
        have := h1 (mkT d dC.isP dL) ⟨hθ, d, hd, rfl⟩
        have h3 : ev B δ.1 ≤ ev B (sg d) := by rcases this with h | h; exacts [h ▸ le_rfl, le_of_lt (α := Ordinal) h]
        rwa [ev_sg] at h3)
      (fun d hd => by
        obtain ⟨dC, dL, _⟩ := crL_L c.2.2 hd
        have : ev B (sg d) < ev B δ.1 := h2 (mkT d dC.isP dL) ⟨hθ, d, hd, rfl⟩
        rwa [ev_sg] at this)
    exact ⟨fun e ⟨_, q, hq, e1⟩ => ⟨hθ, q, (g1 q).1 hq, e1⟩, fun h => ⟨hδ, fun π d a h3 => h.2 π d a ((g2 _).1 h3)⟩⟩
  ixV := by
    rintro t π ⟨p, d, a, e, e'⟩
    have h := lg_ps.1 (tT e)
    refine ⟨⟨_, e, trivial⟩, ?_, ⟨⟨a, h.sO, h.sL⟩, p, d, e⟩, ?_⟩
    · show ev B t.1 < ev B π.1; rw [tE e, e', ev_sg]; exact h.lt
    · rcases h.idx with h1 | rfl
      · right; exact ⟨⟨p, e', h1⟩, by show π.1.sz < t.1.sz; rw [e, e', sz_sg, sz_sg]; simp only [Tt.sz]; omega⟩
      · left; exact Subtype.ext e'
  ixS := by
    rintro d δ e a ⟨p, m, s, e1, e2⟩ ⟨π, m', e3⟩ ⟨π', m1, e4⟩
    have := sg_inj (e1.symm.trans e3); injection this with _ _ h3; subst h3
    obtain rfl := sg_inj (e2.symm.trans e4)
    have h := lg_ps.1 (tT e1)
    exact h.stg (Or.inl rfl) (ix_mem (β := B.K) trivial h.lt.le)
  ixB := by
    rintro t s ht hs h1
    by_cases h : ∀ π d a, s.1 = sg (ps π d a) → ev B t.1 < ev B π
    · exact Or.inl ⟨⟨ht, hs⟩, h1, h⟩
    · push_neg at h
      obtain ⟨π, d, a, e, h2⟩ := h
      have h' := lg_ps.1 (tT e)
      refine Or.inr ⟨mkT π h'.pP h'.pL, ⟨π, d, a, e, rfl⟩, ?_⟩
      rcases h2.lt_or_eq with h3 | h3
      · right; show ev B (sg π) < ev B t.1; rw [ev_sg]; exact h3
      · left; refine T_eq ?_; show ev B (sg π) = ev B t.1; rw [ev_sg]; exact h3
  BlI := by
    rintro t η ⟨p, q, e1, e2, hq⟩
    obtain ⟨qC, qL, h1, _⟩ := anL_L (tT e1) hq
    cases p with
    | ps π d s =>
      have h := lg_ps.1 (tT e1)
      by_cases hc : π.isC
      · rw [an_ps hc] at hq
        refine ⟨⟨_, e1, trivial⟩, ⟨q, e2, qC⟩, ?_, mkT π h.pP h.pL, ⟨π, d, s, e1, rfl⟩, ?_⟩
        · show ev B t.1 < ev B η.1; rw [tE e1, tE e2]; exact h1
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact Or.inl (Subtype.ext e2.symm)
          · exact Or.inr ⟨π, q, rfl, e2, hq⟩
      · rw [an_no hc] at hq; simp at hq
    | _ => simp [anL] at hq
  BlC := by
    rintro δ γ π h1 ⟨p, d, a, e1, e2⟩ ⟨p', e3, pC⟩
    obtain rfl := sg_inj (e2.symm.trans e3)
    have hm : p ∈ anL (ps p d a) := by rw [an_ps pC]; exact List.mem_cons_self
    rcases h1 with rfl | ⟨q, q', e4, e5, h⟩
    · exact ⟨_, p, e1, e2, hm⟩
    · obtain rfl := sg_inj (e5.symm.trans e1)
      exact ⟨q, p, e4, e2, (anL_L (tT e4) h).2.2.2 p hm⟩
  top := by
    rintro δ ⟨p, e, pC⟩
    have key : ∀ m : ℕ, ∀ p : Tt, p.sz ≤ m → p.isC → Lg B (tow B n0) p → ∃ q, Lg B (tow B n0) q ∧ (q = p ∨ q ∈ anL p) ∧ ((∃ m, q = nx m) ∨ ∃ d a, q = ps kk d a) := by
      intro m
      induction m with
      | zero => intro p h; have := p.sz_pos; omega
      | succ m ih =>
        intro p hm pC pL
        cases p with
        | nx m => exact ⟨_, pL, Or.inl rfl, Or.inl ⟨m, rfl⟩⟩
        | ps π d a =>
          have h := lg_ps.1 pL
          rcases h.idx with h1 | rfl
          · obtain ⟨q, h2, h3, h4⟩ := ih π (by simp only [Tt.sz] at hm; omega) h1 h.pL
            refine ⟨q, h2, Or.inr ?_, h4⟩
            rw [an_ps h1]; rcases h3 with rfl | h3
            exacts [List.mem_cons_self, List.mem_cons_of_mem _ h3]
          · exact ⟨_, pL, Or.inl rfl, Or.inr ⟨d, a, rfl⟩⟩
        | _ => exact absurd pC id
    obtain ⟨q, h1, h2, h3⟩ := key _ p le_rfl pC (tT e)
    have qP : q.isP := by rcases h3 with ⟨m, rfl⟩ | ⟨d, a, rfl⟩ <;> trivial
    refine ⟨mkT q qP h1, ?_, ?_⟩
    · rcases h2 with rfl | h2
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr ⟨p, q, e, rfl, h2⟩
    · rcases h3 with ⟨m, rfl⟩ | ⟨d, a, rfl⟩
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨kk, d, a, rfl, rfl⟩
  coA := by
    rintro δ a ⟨π, d, e⟩
    refine f_chain hds ⟨_, e, trivial⟩ (Or.inl rfl) fun g hg => ?_
    obtain rfl := sg_inj (e.symm.trans hg); exact Or.inl rfl
  coS := by
    rintro δ γ b a h ⟨π, d, e⟩ ⟨π', d', e'⟩
    refine ⟨?_, f_chain hds ⟨_, e', trivial⟩ h fun g hg => ?_⟩
    · rcases h with rfl | ⟨p, q, e1, e2, h⟩
      · have := sg_inj (e.symm.trans e'); injection this with _ _ h; exact Or.inl (Subtype.ext h)
      · obtain rfl := sg_inj (e'.symm.trans e1); obtain rfl := sg_inj (e.symm.trans e2)
        obtain ⟨π1, d1, a1, h1, h2⟩ := chain_st (tT e1) h
        injection h1 with _ _ h1; subst h1; exact Or.inr h2
    · obtain rfl := sg_inj (e.symm.trans hg); exact Or.inl rfl
  coC := by
    rintro δ γ ν c h h1 ⟨hv, hc⟩
    have hδ : (RT n ds).V δ := by
      rcases h with rfl | ⟨p, q, e1, _, h⟩
      · rcases h1 with ⟨π, a, e⟩ | ⟨⟨m, e⟩, _⟩ <;> exact ⟨_, e, trivial⟩
      · refine ⟨p, e1, ?_⟩; cases p <;> first | trivial | simp [anL] at h
    refine f_chain hds hδ h fun g hg => ?_
    rcases h1 with ⟨π, a, e⟩ | ⟨⟨m, e⟩, rfl⟩
    · obtain rfl := sg_inj (e.symm.trans hg); exact Or.inr ⟨hv, hc⟩
    · obtain rfl := sg_inj (e.symm.trans hg); exact ⟨hv, hc⟩
  ru := f_ru hds
  ruK := f_ruK
  ruN := f_ruN hds
  up := f_up
  tp := f_tp
  lv1 := by rintro i k ⟨j, j', _, _, h⟩; have := h.1; exact ⟨j', by omega, h⟩
  lv2 := by
    rintro j i k _ h1 ⟨a, b, h2, h3, h4⟩
    obtain rfl := lv_of h1 h4; exact ⟨a, h2, h3⟩
  lv3 := fun _ _ h1 h2 => lv_of h1 h2
  lvK := by
    rintro ν k h
    obtain ⟨i, h1, h2⟩ := mem_key h
    obtain ⟨h3, h4⟩ := rng_nu h.1 h1
    exact ⟨i - 2, by omega, (lvR_iff h2 h1).2 ⟨by omega, h4⟩⟩
end ROCF.Nt
end
