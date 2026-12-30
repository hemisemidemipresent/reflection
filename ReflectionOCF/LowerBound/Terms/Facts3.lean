import ReflectionOCF.LowerBound.Terms.Facts2

/-!
# The facts used by the well-ordering proof hold for terms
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

def mkT (q : Tt) (h : q.isP) (hL : Lg B β q) : TT B β := ⟨sg q, sg_L h hL⟩
theorem vx {t : TT B β} (h : ∃ q, t.1 = sg q ∧ q.isC) : ∃ p, t.1 = sg p ∧ p.isC ∧ Lg B β p ∧ ev B t.1 = ev B p := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1, h2, (L_sg (h1 ▸ t.2.2)).2, by rw [h1, ev_sg]⟩
/-- The code attached to successor cardinals. -/
structure DS (B : Big N) (n : ℕ) (ds : TT B β) : Prop where
  cm : cmL ds.1 = []
  vq : Vq B (ev B ds.1)
  nu2 : nu B ds.1 2 = .sn .nil .nil (Zz B.K)
  nui : ∀ i, i ≠ 2 → nu B ds.1 i = .nil
  tow : ev B ds.1 < tow B n
theorem cmK {x q : Tt} (hO : x.isO) (hx : Lg B β x) (h : ev B x < B.K) : q ∈ cmL x ↔ Mem q x := by
  induction x with
  | oo => simp [cmL, Mem]
  | cons p r _ ih =>
    have h1 : p.isC := isC_of hx.1 hx.2.1 (lt_of_le_of_lt le_self_nadd h)
    rw [cmL, List.mem_append, ih hx.2.2.1 hx.2.2.2.1 (lt_of_le_of_lt le_nadd_self h), cmL_C h1, List.mem_singleton]; rfl
  | _ => exact absurd hO id
theorem anL_an {γ e : Tt} {δ : Tt} (hδ : Lg B β δ) (h : γ = δ ∨ γ ∈ anL δ) (he : e ∈ anL γ) : e ∈ anL δ := by
  rcases h with rfl | h
  exacts [he, (anL_L hδ h).2.2.2 e he]
theorem mem_ar_ps {π d s a : Tt} (h : a ∈ arL (ps π d s)) : ∃ x, (x = π ∨ x = d ∨ x = s) ∧ a ∈ cmL x := by
  simp only [arL, List.mem_append] at h
  rcases h with (h | h) | h
  exacts [⟨π, Or.inl rfl, h⟩, ⟨d, Or.inr (Or.inl rfl), h⟩, ⟨s, Or.inr (Or.inr rfl), h⟩]
theorem Lx {π d s x : Tt} (h : PsL B β π d s) (hx : x = π ∨ x = d ∨ x = s) : Lg B β x := by rcases hx with rfl | rfl | rfl; exacts [h.pL, h.dL, h.sL]
theorem tT {x : TT B β} {p : Tt} (h : x.1 = sg p) : Lg B β p := (L_sg (h ▸ x.2.2)).2
theorem tP {x : TT B β} {p : Tt} (h : x.1 = sg p) : p.isP := (L_sg (h ▸ x.2.2)).1
theorem tE {x : TT B β} {p : Tt} (h : x.1 = sg p) : ev B x.1 = ev B p := by rw [h, ev_sg]

section
variable {n0 n : ℕ} (hn : n0 + 2 * N + 4 ≤ n) {ds : TT B (tow B n0)} (hds : DS B n ds)
/-- `s < t < η` -/
theorem f_climb : ∀ {t η : TT B (tow B n0)}, (RT n ds).V t → (RT n ds).V η → (RT n ds).lt t η → (RT n ds).Bl t η ∨ ∃ τ, Ln.leR (RT n ds) t τ ∧ (RT n ds).Bt η τ ∧ ∀ d, (RT n ds).K τ d → (RT n ds).K t d := by
  intro t η ht hη hlt
  obtain ⟨p, e1, pC, pL, ep⟩ := vx ht
  obtain ⟨q, e2, qC, qL, eq⟩ := vx hη
  have key : ∀ (m : ℕ) (p : Tt), p.sz ≤ m → p.isC → Lg B (tow B n0) p → ev B p < ev B q → q ∈ anL p ∨ ∃ τ, τ.isC ∧ Lg B (tow B n0) τ ∧ (p = τ ∨ ev B p < ev B τ) ∧ ev B τ < ev B q ∧
      (∀ π d a, τ = ps π d a → ev B q < ev B π) ∧ ∀ e ∈ crL B (ev B τ) τ, e ∈ crL B (ev B p) p := by
    intro m
    induction m with
    | zero => intro p h; have := p.sz_pos; omega
    | succ m ih =>
      intro p hm pC pL hlt
      by_cases hc : ∀ π d a, p = ps π d a → ev B q < ev B π
      · exact Or.inr ⟨p, pC, pL, Or.inl rfl, hlt, hc, fun e he => he⟩
      push_neg at hc
      obtain ⟨π, d, a, rfl, hle⟩ := hc
      have h := lg_ps.1 pL
      have hπ : π.isC := isC_of h.pP h.pL (hle.trans_lt (ev_C qC qL))
      rw [an_ps hπ]
      rcases hle.lt_or_eq with h1 | h1
      · rcases ih π (by simp only [Tt.sz] at hm; omega) hπ h.pL h1 with h2 | ⟨τ, g1, g2, g3, g4, g5, g6⟩
        · exact Or.inl (List.mem_cons_of_mem _ h2)
        · exact Or.inr ⟨τ, g1, g2, Or.inr (g3.elim (fun e => e ▸ h.lt) fun h' => h.lt.trans h'), g4, g5, fun e he => (h.Kπ (g6 e he)).2⟩
      · left; rw [evP_inj qL h.pL qC.isP hπ.isP h1.symm]; exact List.mem_cons_self
  rcases key _ p le_rfl pC pL (by have := hlt; change ev B t.1 < ev B η.1 at this; rwa [ep, eq] at this) with h | ⟨τ, g1, g2, g3, g4, g5, g6⟩
  · exact Or.inl ⟨p, q, e1, e2, h⟩
  · have eτ : ev B (sg τ) = ev B τ := ev_sg τ
    refine Or.inr ⟨mkT τ g1.isP g2, ?_, ⟨⟨hη, τ, rfl, g1⟩, ?_, fun π d a h => ?_⟩, fun d hd => ?_⟩
    · rcases g3 with rfl | g3
      · exact Or.inl (Subtype.ext e1)
      · right; show ev B t.1 < ev B (sg τ); rw [ep, eτ]; exact g3
    · show ev B (sg τ) < ev B η.1; rw [eτ, eq]; exact g4
    · rw [eq]; exact g5 π d a (sg_inj h)
    · obtain ⟨_, e, he, e3⟩ := hd
      refine ⟨ht, e, ?_, e3⟩
      change e ∈ crL B (ev B (sg τ)) (sg τ) at he
      rw [eτ, cr_sg] at he
      rw [ep, e1, cr_sg]; exact g6 e he
/-- Same stages and indices: the cases for `s < v < π`. -/
theorem f_tri : ∀ {v s a b : TT B (tow B n0)}, (RT n ds).Bt v s → (RT n ds).st v a → (RT n ds).st s b →
    (RT n ds).lt b a ∨ (b = a ∧ ∃ ξ ν, (RT n ds).dg s ξ ∧ (RT n ds).dg v ν ∧ (RT n ds).lt ξ ν) ∨ ∃ δ, (RT n ds).K v δ ∧ Ln.leR (RT n ds) s δ := by
  rintro v s a b ⟨⟨hv, hs⟩, hlt, hi⟩ ⟨σ, d, e1⟩ ⟨π, e, e2⟩
  have h := lg_ps.1 (tT e1); have h' := lg_ps.1 (tT e2)
  have ev1 := tE e1; have ev2 := tE e2
  have hvπ := hi π e b.1 e2
  rw [ev1, ev2] at hlt; rw [ev1] at hvπ
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  -- all critical parts of `v` are below `s`
  have hK : ∀ x, (x = σ ∨ x = d ∨ x = a.1) → ∀ q ∈ crL B (ev B (ps σ d a.1)) x, ev B q < ev B (ps π e b.1) := by
    intro x hx q hq
    obtain ⟨qC, qL, h3, _⟩ := crL_L (Lx h hx) hq
    by_contra h4
    refine c3 (mkT q qC.isP qL) ⟨hv, q, ?_, rfl⟩ ?_
    · rw [ev1, e1, cr_sg]; exact h.K_arg hx hq
    · rcases (not_lt.1 h4).lt_or_eq with h5 | h5
      · right; show ev B s.1 < ev B (sg q); rw [ev2, ev_sg]; exact h5
      · left; refine T_eq ?_; show ev B s.1 = ev B (sg q); rw [ev2, ev_sg, h5]
  have hst : ev B a.1 ≤ ev B b.1 := not_lt.1 c1
  have hmem : ∀ x, (x = σ ∨ x = d ∨ x = a.1) → ev B x ∈ H N B.K (Own.st (ev B a.1) 0) (Iio (ev B (ps π e b.1))) := by
    intro x hx
    obtain ⟨_, h5⟩ := rebase (t := ev B (ps σ d a.1)) (u := ev B (ps π e b.1)) _ le_rfl (Lx h hx) (fun q hq => hlt.le.trans (sbL_L (Lx h hx) hq).2.2.1) (hK x hx)
    exact (hu (Lx h hx)).2 fun π' d' s' h6 => Own.st_lt.2 (Or.inl (h.stg hx ((h5 _).1 h6)))
  have hc := h'.cand
  rcases hst.lt_or_eq with h1 | h1
  · -- a smaller stage
    have up : ∀ x, (x = σ ∨ x = d ∨ x = a.1) → ev B x ∈ H N B.K (Own.st (ev B b.1) (ev B e)) (Iio (ev B (ps π e b.1))) := fun x hx =>
      H_mono (Own.st_lt.2 (Or.inl h1)).le subset_rfl (hmem x hx)
    have h2 := hc.cl _ (h_psi (up σ (Or.inl rfl)) (up a.1 (Or.inr (Or.inr rfl))) h.rg ((code_mem (dc_spec B h.vq).1.1).1 (by rw [(dc_spec B h.vq).2]; exact up d (Or.inr (Or.inl rfl)))) h.ad
      (Own.st_lt.2 (Or.inl h1))) hvπ
    exact absurd h2 hlt.not_lt
  · have eab : a = b := T_eq h1
    subst eab
    have c2' : ¬ ev B e < ev B d := fun h3 => c2 rfl ⟨e, h'.dO, h'.dL⟩ ⟨d, h.dO, h.dL⟩ (Or.inl ⟨π, a.1, e2⟩) (Or.inl ⟨σ, a.1, e1⟩) h3
    rcases (not_lt.1 c2').lt_or_eq with h3 | h3
    · have up : ∀ x, (x = σ ∨ x = d ∨ x = a.1) → ev B x ∈ H N B.K (Own.st (ev B a.1) (ev B e)) (Iio (ev B (ps π e a.1))) := fun x hx =>
        H_mono (st0_le le_rfl) subset_rfl (hmem x hx)
      have h2 := hc.cl _ (h_psi (up σ (Or.inl rfl)) (up a.1 (Or.inr (Or.inr rfl))) h.rg ((code_mem (dc_spec B h.vq).1.1).1 (by rw [(dc_spec B h.vq).2]; exact up d (Or.inr (Or.inl rfl)))) h.ad
        (Own.st_lt.2 (Or.inr ⟨rfl, by rw [(dc_spec B h.vq).2]; exact h3⟩))) hvπ
      exact absurd h2 hlt.not_lt
    · obtain rfl := ev_inj h.dL h'.dL h.dO h'.dO h3
      rcases lt_trichotomy (ev B σ) (ev B π) with h4 | h4 | h4
      · have h5 := hc.cl _ (H_mono (st0_le le_rfl) subset_rfl (hmem σ (Or.inl rfl))) h4
        exact absurd (h5.trans hlt) h.lt.not_lt
      · obtain rfl := evP_inj h.pL h'.pL h.pP h'.pP h4; exact lt_irrefl _ hlt
      · have h5 := h.cand.cl _ (H_mono (st0_le le_rfl) (Iio_subset_Iio hlt.le) h'.cand.pi) h4
        exact absurd h5 hvπ.not_lt
theorem f_NxB : ∀ {v s : TT B (tow B n0)}, (RT n ds).Nx v → (RT n ds).Bt v s → ∃ δ, (RT n ds).K v δ ∧ Ln.leR (RT n ds) s δ := by
  rintro v s ⟨m, e1⟩ ⟨⟨hv, hs⟩, hlt, hi⟩
  obtain ⟨q, e2, qC, qL, eq⟩ := vx hs
  have hvL := tT e1
  rw [tE e1, eq] at hlt
  have hi' : ∀ π d a, q = ps π d a → ev B (nx m) < ev B π := fun π d a h => by have := hi π d a (by rw [e2, h]); rwa [tE e1] at this
  -- `s ≤ m`
  have hsm : ev B q ≤ ev B m := by
    by_contra h1; rw [not_le] at h1
    cases q with
    | nx m' =>
      have h2 : ev B m < nxt (ev B m') := h1
      have h3 : nxt (ev B m') < nxt (ev B m) := hlt
      exact absurd (nxt_le (rg_nxt _) h2) (not_le.2 h3)
    | ps π d a =>
      have h := lg_ps.1 qL
      exact absurd (h.cand.cl _ (h_nxt (H_sub _ _ h1) hvL.2.2.1) (hi' π d a rfl)) hlt.not_lt
    | _ => exact absurd qC id
  rcases hvL.2.2.2 with rfl | ⟨q', rfl, qC', _⟩
  · exact absurd hsm (not_le.2 (ev_pos qC.isP qL))
  · have qL' := (L_sg hvL.2.1).2
    have h2 : ev B q' < ev B (nx (cons q' oo)) := by show ev B q' < nxt (ev B (cons q' oo)); rw [ev_one]; exact lt_nxt _
    refine ⟨mkT q' qC'.isP qL', ⟨hv, q', ?_, rfl⟩, ?_⟩
    · rw [tE e1, e1, cr_sg]
      refine (K_iff (p := nx (cons q' oo)) trivial).2 ⟨q', ?_, by rw [cr_lt qC' h2]; exact List.mem_singleton_self _⟩
      show q' ∈ cmL (cons q' oo); exact cm_sg.2 (by rw [cmL_C qC']; exact List.mem_singleton_self _)
    · rw [ev_one] at hsm
      rcases hsm.lt_or_eq with h3 | h3
      · right; show ev B s.1 < ev B (sg q'); rw [eq, ev_sg]; exact h3
      · left; refine T_eq ?_; show ev B s.1 = ev B (sg q'); rw [eq, ev_sg, h3]
include hds in
theorem f_chain {δ γ : TT B (tow B n0)} (hδ : (RT n ds).V δ) (h : δ = γ ∨ (RT n ds).Bl δ γ) {c : TT B (tow B n0)} (hA : ∀ g, γ.1 = sg g → Att B ds.1 g c.1) :
    (RT n ds).Hs δ c ∧ ∀ e, (RT n ds).Cr δ c e → (RT n ds).K δ e := by
  obtain ⟨p, e1, pC, pL, ep⟩ := vx hδ
  obtain ⟨g, e2, hg⟩ : ∃ g, γ.1 = sg g ∧ (g = p ∨ g ∈ anL p) := by
    rcases h with rfl | ⟨p', q, e1', e3, h⟩
    · exact ⟨p, e1, Or.inl rfl⟩
    · obtain rfl := sg_inj (e1.symm.trans e1'); exact ⟨q, e3, Or.inr h⟩
  obtain ⟨h1, h2⟩ := chain hds.cm ds.2.1 ds.2.2 pC pL hg c.2.1 c.2.2 (hA g e2)
  refine ⟨⟨hδ, fun π d a h3 => h1 π d a (by rwa [ep] at h3)⟩, ?_⟩
  rintro e ⟨_, q, hq, e3⟩
  refine ⟨hδ, q, ?_, e3⟩
  rw [ep] at hq
  rw [ep, e1, cr_sg]; exact h2 q hq

/-! ## Degrees -/
theorem mem_key {d : TT B (tow B n0)} {k : TT B (tow B n0)} (h : (RT n ds).Ky d k) : ∃ i, nu B d.1 i ≠ .nil ∧ Kt B i k.1 (nu B d.1 i) := by
  obtain ⟨hv, q, hq, e⟩ := h
  rw [e]; exact key_iff d.2.1 d.2.2 hv hq
theorem key_mk {d : TT B (tow B n0)} (hv : Vq B (ev B d.1)) {i : ℕ} (h : nu B d.1 i ≠ .nil) : ∃ k, (RT n ds).Ky d k ∧ Kt B i k.1 (nu B d.1 i) := by
  obtain ⟨q, hq, h1⟩ := key_ex d.2.1 d.2.2 hv h
  obtain ⟨g1, g2⟩ := Mem.lg d.2.2 hq
  exact ⟨mkT q g1 g2, ⟨hv, q, hq, rfl⟩, h1⟩
theorem kt_eq {k k' : TT B (tow B n0)} {i : ℕ} {ξ : Deg} (h : Kt B i k.1 ξ) (h' : Kt B i k'.1 ξ) : k = k' := T_eq (h.2.trans h'.2.symm)
theorem key_of {d k : TT B (tow B n0)} (hv : Vq B (ev B d.1)) {i : ℕ} (h : nu B d.1 i ≠ .nil) (h1 : Kt B i k.1 (nu B d.1 i)) : (RT n ds).Ky d k := by
  obtain ⟨k', h2, h3⟩ := key_mk (ds := ds) (n := n) hv h
  rwa [kt_eq h1 h3]
theorem ll_iff {i k : TT B (tow B n0)} {a b : ℕ} {ξ ξ' : Deg} (h1 : Kt B a i.1 ξ) (h2 : ξ ≠ .nil) (h3 : Kt B b k.1 ξ') (h4 : ξ' ≠ .nil) (ha : 2 ≤ a) (hbN : b < N) : (RT n ds).ll i k ↔ a < b := by
  constructor
  · rintro ⟨j, j', h5, h6, h7⟩
    obtain ⟨rfl, _⟩ := (lvR_iff h1 h2).1 h6; obtain ⟨rfl, _⟩ := (lvR_iff h3 h4).1 h7; omega
  · intro h5
    exact ⟨a - 2, b - 2, by omega, (lvR_iff h1 h2).2 ⟨by omega, by omega⟩, (lvR_iff h3 h4).2 ⟨by omega, hbN⟩⟩
theorem no_ky {d : TT B (tow B n0)} (h : ∀ i, 2 ≤ i → i < N → nu B d.1 i = .nil) : ∀ i, ¬ (RT n ds).Ky d i := fun i ⟨hv, q, hq, _⟩ => no_key d.2.1 d.2.2 hv h hq
include hds in
theorem f_ru : ∀ {γ π ν m a : TT B (tow B n0)}, (RT n ds).ix γ π → (RT n ds).V π → (RT n ds).dg γ ν → (RT n ds).dg π m → (RT n ds).st γ a →
    ∃ k, (RT n ds).Ky m k ∧ (RT n ds).Lw ν k ∧ ∀ i, (RT n ds).Ky ν i → (RT n ds).ll i k → (RT n ds).Ky m i ∨ (RT n ds).Up m a i := by
  rintro γ π ν m a ⟨p, d, s, e1, e2⟩ hV h1 h2 ⟨p', d', e3⟩
  obtain ⟨rfl, rfl, rfl⟩ : p = p' ∧ d = d' ∧ s = a.1 := by have := sg_inj (e1.symm.trans e3); injection this with a b c; exact ⟨a, b, c⟩
  obtain rfl : ν.1 = d := by
    rcases h1 with ⟨π', a', e4⟩ | ⟨⟨m', e4⟩, _⟩
    · have := sg_inj (e1.symm.trans e4); injection this with _ b _; exact b.symm
    · have := sg_inj (e1.symm.trans e4); cases this
  have h := lg_ps.1 (tT e1)
  have hB := B.h3
  -- `ν = 0`
  have zero : Own.Nil N (nu B ν.1) → (∃ i, nu B m.1 i ≠ .nil) → Vq B (ev B m.1) → ∃ k, (RT n ds).Ky m k ∧ (RT n ds).Lw ν k ∧ ∀ i, (RT n ds).Ky ν i → (RT n ds).ll i k → (RT n ds).Ky m i ∨ (RT n ds).Up m a i := by
    rintro h3 ⟨i, hi⟩ hv
    obtain ⟨k, h4, h5⟩ := key_mk (ds := ds) (n := n) hv hi
    obtain ⟨h6, h7⟩ := rng_nu hv hi
    exact ⟨k, h4, ⟨h.vq, i, _, h6, h7, hi, h5, Or.inr fun j hj hj' => h3 j (by omega) hj'⟩, fun i' hi' => absurd hi' (no_ky h3 i')⟩
  obtain ⟨q, e5, qC, qL, eq⟩ := vx hV
  obtain rfl := sg_inj (e2.symm.trans e5)
  cases p with
  | nx m0 =>
    have hm : m = ds := by
      rcases h2 with ⟨π', a', e4⟩ | ⟨_, h2⟩
      · have := sg_inj (e2.symm.trans e4); cases this
      · exact h2
    subst hm
    exact zero (rul_nx h) ⟨2, by rw [hds.nu2]; simp⟩ hds.vq
  | ps σ m1 b =>
    obtain rfl : m1 = m.1 := by
      rcases h2 with ⟨π', a', e4⟩ | ⟨⟨m', e4⟩, _⟩
      · have := sg_inj (e2.symm.trans e4); injection this
      · have := sg_inj (e2.symm.trans e4); cases this
    have h' := lg_ps.1 h.pL
    have hv := h'.vq
    rcases rul_of h with h3 | h3
    · exact zero h3 (deg_ne h' h.rg.1) hv
    · rcases h3 with ⟨k, g1, g2, g3, g4, g5⟩ | ⟨g1, g2⟩
      · obtain ⟨k1, h4, h5⟩ := key_mk (ds := ds) (n := n) hv g3
        refine ⟨k1, h4, ⟨h.vq, k + 1, _, by omega, g2, g3, h5, Or.inr fun i hi hi' => by rw [g5 i (by omega) hi', if_neg (by omega), if_neg (by omega)]⟩, fun i hi hl => ?_⟩
        obtain ⟨l, h6, h7⟩ := mem_key hi
        obtain ⟨h8, h9⟩ := rng_nu h.vq h6
        have h10 := (ll_iff h7 h6 h5 g3 h8 g2).1 hl
        rw [g5 l h8 h9] at h6 h7
        by_cases h11 : l < k
        · rw [if_pos h11] at h6 h7; exact Or.inl (key_of hv h6 h7)
        · obtain rfl : l = k := by omega
          rw [if_neg h11, if_pos rfl] at h7
          exact Or.inr ⟨hv, h7.1 _ (Or.inr rfl), l, g1, g2, g3, g4, h7⟩
      · have h3 : nu B m.1 2 ≠ .nil := fun h4 => by rw [h4] at g2; exact g2.ne
        obtain ⟨k1, h4, h5⟩ := key_mk (ds := ds) (n := n) hv h3
        refine ⟨k1, h4, ⟨h.vq, 2, _, le_rfl, g1, h3, h5, Or.inl g2⟩, fun i hi hl => ?_⟩
        obtain ⟨l, h6, h7⟩ := mem_key hi
        obtain ⟨h8, h9⟩ := rng_nu h.vq h6
        have := (ll_iff h7 h6 h5 h3 h8 g1).1 hl; omega
  | _ => exact absurd qC id
theorem f_ruK : ∀ {γ ν a : TT B (tow B n0)}, (RT n ds).ix γ (RT n ds).kk → (RT n ds).dg γ ν → (RT n ds).st γ a → ∀ i, (RT n ds).Ky ν i → (RT n ds).Tp a i := by
  rintro γ ν a ⟨p, d, s, e1, e2⟩ h1 ⟨p', d', e3⟩ i hi
  obtain rfl : p = kk := (sg_inj e2).symm
  obtain ⟨rfl, rfl⟩ : d = d' ∧ s = a.1 := by have := sg_inj (e1.symm.trans e3); injection this with _ b c; exact ⟨b, c⟩
  obtain rfl : ν.1 = d := by
    rcases h1 with ⟨π', a', e4⟩ | ⟨⟨m', e4⟩, _⟩
    · have := sg_inj (e1.symm.trans e4); injection this with _ b _; exact b.symm
    · have := sg_inj (e1.symm.trans e4); cases this
  have h := lg_ps.1 (tT e1)
  rcases rul_K h with h3 | h3
  · exact absurd hi (no_ky h3 i)
  · obtain ⟨l, h6, h7⟩ := mem_key hi
    obtain ⟨h8, h9⟩ := rng_nu h.vq h6
    rw [h3 l h8 h9] at h6 h7
    split_ifs at h6 h7 with h10
    · subst h10; exact ⟨h7.1 _ (Or.inr rfl), h7⟩
    · exact absurd rfl h6
include hds in
theorem f_ruN : ∀ {τ m k ν : TT B (tow B n0)}, (RT n ds).Nx τ → (RT n ds).dg τ m → (RT n ds).Ky m k → (RT n ds).Lw ν k → ∀ i, ¬ (RT n ds).Ky ν i := by
  rintro τ m k ν ⟨m0, e1⟩ h1 h2 ⟨hv, j, ξ, g1, g2, g3, g4, g5⟩
  have hm : m = ds := by
    rcases h1 with ⟨π', a', e4⟩ | ⟨_, h1⟩
    · have := sg_inj (e1.symm.trans e4); cases this
    · exact h1
  subst hm
  obtain ⟨l, h6, h7⟩ := mem_key h2
  obtain rfl : l = 2 := by by_contra h8; exact h6 (hds.nui l h8)
  obtain ⟨rfl, rfl⟩ := kt_uniq h7 g4
  refine no_ky fun i hi hi' => ?_
  rcases g5 with g5 | g5
  · exfalso
    rw [hds.nu2] at g5
    have key : ∀ {p y : Deg} {c : Ordinal.{0}}, (Dg.sn .nil .nil (Zz B.K) : Deg).Rd p y c → nu B ν.1 2 = .sn p y c → False := by
      rintro p y c (h8 | ⟨_, _, h8⟩) h9
      · exact h8
      · exact absurd (gd_nu hv (i := 2) c (by rw [h9]; exact Or.inr rfl)) (not_le.2 h8)
    cases g5 with
    | mk h8 h9 _ => exact key h8 h9
    | fin h8 h9 _ => exact key h8 h9
  · exact g5 i hi hi'
/-- Coefficients of `ν`, as terms. -/
theorem cf_mk {ν : TT B (tow B n0)} (hv : Vq B (ev B ν.1)) {j : ℕ} {c : Ordinal.{0}} (h : c ∈ (nu B ν.1 j).cf) : ∃ x : TT B (tow B n0), (RT n ds).Cf ν x ∧ ev B x.1 = c := by
  have h1 : nu B ν.1 j ≠ .nil := fun h1 => by rw [h1] at h; exact h
  obtain ⟨h2, h3⟩ := rng_nu hv h1
  obtain ⟨x, g1, g2, g3, _⟩ := cf_sub ν.2.1 ν.2.2 hv (c := c) ⟨j, h2, h3, h⟩
  exact ⟨⟨x, g1, g2⟩, ⟨hv, by show ev B x ∈ _; rw [g3]; exact ⟨j, h2, h3, h⟩⟩, g3⟩
theorem f_up : ∀ {m c k ν : TT B (tow B n0)}, (RT n ds).Up m c k → (RT n ds).Lw ν k → (∃ k0, (RT n ds).Ky m k0 ∧ (RT n ds).Lw ν k0 ∧ ∀ i, (RT n ds).ll i k0 → (RT n ds).ll i k) ∨
    ∃ k1, (RT n ds).Ky m k1 ∧ (RT n ds).Lw ν k1 ∧ ∀ i, (RT n ds).Ky ν i → (RT n ds).ll i k1 → (RT n ds).ll i k ∨ ∃ c', (RT n ds).lt c' c ∧ (RT n ds).Cf ν c' ∧ (RT n ds).Up m c' i := by
  rintro m c k ν ⟨hvm, hZ, j, g1, g2, g3, g4, g5⟩ ⟨hv, j', ξ, h1, h2, h3, h4, h5⟩
  obtain ⟨rfl, rfl⟩ := kt_uniq g5 h4
  obtain ⟨k1, k1K, k1t⟩ := key_mk (ds := ds) (n := n) hvm g3
  -- lowering a term of `m_j`
  have low : (nu B m.1 j).cf ⊆ (nu B m.1 j).cf → Dg.Lt N (nu B ν.1) j (nu B m.1 j) → ∃ k0, (RT n ds).Ky m k0 ∧ (RT n ds).Lw ν k0 ∧ ∀ i, (RT n ds).ll i k0 → (RT n ds).ll i k := by
    intro _ h6
    have h7 : nu B m.1 j ≠ .nil := fun h7 => by rw [h7] at h6; exact h6.ne
    obtain ⟨k0, h8, h9⟩ := key_mk (ds := ds) (n := n) hvm h7
    refine ⟨k0, h8, ⟨hv, j, _, g1, h2, h7, h9, Or.inl h6⟩, ?_⟩
    rintro i ⟨a, b, h10, h11, h12⟩
    exact ⟨a, b, h10, h11, (lvR_iff g5 h3).2 ((lvR_iff h9 h7).1 h12)⟩
  -- lowering `c`
  have key : ∀ c0, c0 < ev B c.1 → nu B ν.1 j = .sn (nu B m.1 j) (nu B m.1 (j + 1)) c0 → (Dg.Lt N (nu B ν.1) (j + 1) (nu B m.1 (j + 1)) ∨ ∀ i, j + 1 ≤ i → i < N → nu B ν.1 i = .nil) →
      ∃ k1, (RT n ds).Ky m k1 ∧ (RT n ds).Lw ν k1 ∧ ∀ i, (RT n ds).Ky ν i → (RT n ds).ll i k1 → (RT n ds).ll i k ∨ ∃ c', (RT n ds).lt c' c ∧ (RT n ds).Cf ν c' ∧ (RT n ds).Up m c' i := by
    intro c0 hc0 h6 h7
    refine ⟨k1, k1K, ⟨hv, j + 1, _, by omega, g2, g3, k1t, h7⟩, fun i hi hl => ?_⟩
    obtain ⟨l, h8, h9⟩ := mem_key hi
    obtain ⟨h10, h11⟩ := rng_nu hv h8
    have h12 := (ll_iff h9 h8 k1t g3 h10 g2).1 hl
    by_cases h13 : l < j
    · exact Or.inl ((ll_iff h9 h8 g5 h3 h10 h2).2 h13)
    · obtain rfl : l = j := by omega
      rw [h6] at h9
      obtain ⟨x, h14, h15⟩ := cf_mk (ds := ds) (n := n) hv (j := l) (c := c0) (by rw [h6]; exact Or.inr rfl)
      refine Or.inr ⟨x, by show ev B x.1 < _; rw [h15]; exact hc0, h14, hvm, by rw [h15]; exact h9.1 _ (Or.inr rfl), l, g1, g2, g3, g4, by rw [h15]; exact h9⟩
  rcases h5 with h5 | h5
  · cases h5 with
    | mk h6 h7 h8 =>
      rcases h6 with h6 | ⟨rfl, rfl, h6⟩
      · exact Or.inl (low subset_rfl (.mk h6 h7 h8))
      · exact Or.inr (key _ h6 h7 (Or.inl h8))
    | fin h6 h7 h8 =>
      rcases h6 with h6 | ⟨rfl, rfl, h6⟩
      · exact Or.inl (low subset_rfl (.fin h6 h7 h8))
      · exact Or.inr (key _ h6 h7 (Or.inr fun i hi hi' => h8 i (by omega) hi'))
  · refine Or.inr ⟨k1, k1K, ⟨hv, j + 1, _, by omega, g2, g3, k1t, Or.inr fun i hi hi' => h5 i (by omega) hi'⟩, fun i hi hl => ?_⟩
    obtain ⟨l, h8, h9⟩ := mem_key hi
    obtain ⟨h10, h11⟩ := rng_nu hv h8
    have h12 := (ll_iff h9 h8 k1t g3 h10 g2).1 hl
    left; refine (ll_iff h9 h8 g5 h3 h10 h2).2 ?_
    by_contra h13; exact h8 (h5 l (by omega) h11)
theorem f_tp : ∀ {c k ν : TT B (tow B n0)}, (RT n ds).Tp c k → (RT n ds).Lw ν k → ∀ i, (RT n ds).Ky ν i → (RT n ds).ll i k ∨ ∃ c', (RT n ds).lt c' c ∧ (RT n ds).Cf ν c' ∧ (RT n ds).Tp c' i := by
  rintro c k ν ⟨hZ, g5⟩ ⟨hv, j', ξ, h1, h2, h3, h4, h5⟩ i hi
  obtain ⟨rfl, rfl⟩ := kt_uniq g5 h4
  have hB := B.h3
  obtain ⟨l, h8, h9⟩ := mem_key hi
  obtain ⟨h10, h11⟩ := rng_nu hv h8
  by_cases h13 : l < N - 1
  · exact Or.inl ((ll_iff h9 h8 g5 h3 h10 h2).2 h13)
  · obtain rfl : l = N - 1 := by omega
    have key : ∀ {p y : Deg} {c0 : Ordinal.{0}}, (Dg.sn .nil .nil (ev B c.1) : Deg).Rd p y c0 → nu B ν.1 (N - 1) = .sn p y c0 → ∃ c', (RT n ds).lt c' c ∧ (RT n ds).Cf ν c' ∧ (RT n ds).Tp c' i := by
      rintro p y c0 (h6 | ⟨rfl, rfl, h6⟩) h7
      · exact absurd h6 id
      · rw [h7] at h9
        obtain ⟨x, h14, h15⟩ := cf_mk (ds := ds) (n := n) hv (j := N - 1) (c := c0) (by rw [h7]; exact Or.inr rfl)
        exact ⟨x, by show ev B x.1 < _; rw [h15]; exact h6, h14, by rw [h15]; exact h9.1 _ (Or.inr rfl), by rw [h15]; exact h9⟩
    rcases h5 with h5 | h5
    · cases h5 with
      | mk h6 h7 _ => exact Or.inr (key h6 h7)
      | fin h6 h7 _ => exact Or.inr (key h6 h7)
    · exact absurd (h5 (N - 1) le_rfl h11) h8
theorem lv_of {i : ℕ} {k : Tt} : lvR B i k → ∀ {j}, lvR B j k → i = j := by
  rintro ⟨_, ξ, hξ, h⟩ j ⟨_, ξ', _, h'⟩; have := (kt_uniq h h').1; omega
end
end ROCF.Nt
end
