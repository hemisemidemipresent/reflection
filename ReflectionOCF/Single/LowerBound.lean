import ReflectionOCF.Single.Embedding

/-!
# `sup_N |KP + Π_N-reflection| ≤ lim T`

`mon`: the map `dat` is strictly increasing on legal terms. `V_lim`: countable terms go below `lim T`. `PTOω_le_lim`: the theorem.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
open Nt (Tt Lg ev nu Vq PsL lg_ps crL sbL cmL arL anL rt Sub Hcl)
open Nt.Tt
open Own (Big Deg cfs)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {N : ℕ} (hL : Large T) {B : Big N} {β : Ordinal.{0}}
local notation "Λ" => Lam T N
local notation:max "V[" x "]" => Dt.v (dat T B β x)
local notation:max "R[" x "]" => Dt.r (dat T B β x)
local notation:max "E[" x "]" => Dt.g (dat T B β x)
local notation:max "W[" x "]" => Dt.b (dat T B β x)
local notation:max "U[" s ", " d "]" => SU T (Lam T N) (Dt.v (dat T B β s)) (Dt.v (dat T B β d))
variable {n : ℕ}
theorem W_rt : ∀ {p : Tt}, Ix p → Lg B β p → W[p] = V[rt p] := by
  intro p
  induction p with
  | kk => intro _ _; rw [dat_kk, show rt kk = oo from rfl, dat_oo]; rfl
  | nx m _ => intro _ _; rw [dat_nx]; rfl
  | ps π d s ih _ _ => intro _ hp; have h := lg_ps.1 hp; rw [dat_ps h]; exact ih h.idx h.pL
  | _ => intro h; exact absurd h (by simp [Ix, isC])
include hL
theorem V_kk : V[kk] = Kh T N := by rw [dat_kk]; show C T (0 + T ^ twr T (N - 2)) 0 = _; rw [zero_add, twr_two hL B.h3]; rfl
theorem V_pos {k : ℕ} (hI : IV T B β k) {q : Tt} (hq : q.isP) (hk : q.sz ≤ k) (h : Lg B β q) : 0 < V[q] := by
  obtain ⟨y, h1, _⟩ := exq hL hI hq hk h; rw [h1]; exact wpos y
theorem gK {k : ℕ} (hI : IV T B β k) : ∀ {x : Tt}, x.sz ≤ k → Lg B β x → x.isO ∨ x.isP → B.K < ev B x → Kh T N < V[x] := by
  intro x
  induction x with
  | oo => intro _ _ _ h; exact absurd h (Ordinal.not_lt_zero _)
  | kk => intro _ _ _ h; exact absurd h (lt_irrefl _)
  | w x ih =>
    intro hk h _ _
    simp only [Tt.sz] at hk
    rw [dat_w]; exact (ih (by omega) h.2.1 (Or.inl h.1) h.2.2).trans_le (right_le_opow _ one_lt_omega0)
  | nx m _ => intro _ h _ h1; exact absurd h1 (Nt.ev_C (p := nx m) trivial h).not_lt
  | ps π d s _ _ _ => intro _ h _ h1; exact absurd h1 (Nt.ev_C (p := ps π d s) trivial h).not_lt
  | cons p r i1 _ =>
    intro hk h _ h1
    simp only [Tt.sz] at hk
    rw [dat_cons]
    rcases lt_trichotomy (ev B p) B.K with h2 | h2 | h2
    · refine absurd (Nt.ev_lt_np (Nt.ev_np (p := kk) trivial (β := β) trivial) (Nt.Kpos B) (x := cons p r) trivial h fun q hq => ?_) h1.not_lt
      rcases hq with rfl | hq
      exacts [h2, (h.2.2.2.2 q hq).trans_lt h2]
    · have e : p = kk := Nt.evP_inj h.2.1 (y := kk) trivial h.1 trivial h2
      subst e
      rw [V_kk hL]
      cases r with
      | oo => rw [Nt.ev_one] at h1; exact absurd h1 (lt_irrefl _)
      | cons q r =>
        have h3 := h.2.2.2.1
        simp only [Tt.sz] at hk
        rw [dat_cons]
        exact lt_add_of_pos_right _ ((V_pos hL hI h3.1 (by omega) h3.2.1).trans_le (le_add_right _ _))
      | _ => exact absurd h.2.2.1 id
    · exact (i1 (by omega) h.2.1 (Or.inr h.1) h2).trans_le (le_add_right _ _)
/-- **The step for monotonicity.** -/
theorem mon_step (hM : Mon T B β n) : Mon T B β (n + 1) := by
  have hT := hL.one; have hl := hL.limit; have hN := B.h3
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL hN
  have hI := iv_all hL hM n (by omega)
  have hI' := iv_all hL hM (n + 1) le_rfl
  suffices main : ∀ m, ∀ x y : Tt, x.sz + y.sz ≤ m → x.sz ≤ n + 1 → y.sz ≤ n + 1 → Lg B β x → Lg B β y → (x.isO ∧ y.isO ∨ x.isP ∧ y.isP) → ev B x < ev B y → V[x] < V[y] from
    fun x y h1 h2 => main _ x y le_rfl h1 h2
  intro m
  induction m with
  | zero => intro x y h; have := x.sz_pos; omega
  | succ m ih =>
    have le : ∀ x y : Tt, x.sz + y.sz ≤ m → x.sz ≤ n + 1 → y.sz ≤ n + 1 → Lg B β x → Lg B β y → (x.isO ∧ y.isO ∨ x.isP ∧ y.isP) → ev B x ≤ ev B y → V[x] ≤ V[y] :=
      fun x y h1 h2 h3 hx hy hO h => h.lt_or_eq.elim (fun h => (ih x y h1 h2 h3 hx hy hO h).le) fun h => by rw [Nt.ev_inj' hx hy hO h]
    intro x y hm hxn hyn hx hy hO hlt
    rcases hO with ⟨hxO, hyO⟩ | ⟨hxP, hyP⟩
    · cases x with
      | oo =>
        cases y with
        | oo => exact absurd hlt (lt_irrefl _)
        | cons q s =>
          simp only [Tt.sz] at hyn
          rw [dat_oo, dat_cons]; exact (V_pos hL hI' hy.1 (by omega) hy.2.1).trans_le (le_add_right _ _)
        | _ => exact absurd hyO id
      | cons p r =>
        cases y with
        | oo => exact absurd hlt (Ordinal.not_lt_zero _)
        | cons q s =>
          have hxn' := hxn
          simp only [Tt.sz] at hm hxn hyn
          have := p.sz_pos; have := r.sz_pos; have := q.sz_pos; have := s.sz_pos
          rcases (Nt.lt_cons hx hy).1 hlt with h1 | ⟨h1, h2⟩
          · obtain ⟨e, e1, _⟩ := exq hL hI' hy.1 (by omega) hy.2.1
            have h3 := ih p q (by omega) (by omega) (by omega) hx.2.1 hy.2.1 (Or.inr ⟨hx.1, hy.1⟩) h1
            rw [dat_cons q s]
            refine lt_of_lt_of_le ?_ (le_add_right _ _)
            rw [e1] at h3 ⊢
            refine sum_lt hL hI' hxn' trivial hx fun a ha => lt_of_le_of_lt ?_ h3
            rcases ha with rfl | ha
            · exact le_rfl
            · obtain ⟨a1, a2⟩ := Nt.Mem.lg hx.2.2.2.1 ha
              have := mem_szP ha
              exact hM.le (by omega) (by omega) a2 hx.2.1 (Or.inr ⟨a1, hx.1⟩) (hx.2.2.2.2 a ha)
          · have e := Nt.evP_inj hx.2.1 hy.2.1 hx.1 hy.1 h1
            subst e
            rw [dat_cons, dat_cons]
            exact (add_lt_add_iff_left _).2 (ih r s (by omega) (by omega) (by omega) hx.2.2.2.1 hy.2.2.2.1 (Or.inl ⟨hx.2.2.1, hy.2.2.1⟩) h2)
        | _ => exact absurd hyO id
      | _ => exact absurd hxO id
    · -- a collapse is below `K` and below the powers
      have big : ∀ z, Lg B β (w z) → (w z).sz ≤ n + 1 → Kh T N < V[w z] := fun z hz hs => gK hL hI' hs hz (Or.inr trivial) (Nt.ev_wK hz)
      have cK : ∀ z : Tt, z.isC → Lg B β z → z.sz ≤ n + 1 → V[z] < Kh T N := fun z hc hz hs => ((hI' z hs hz).2 (Or.inl hc)).ltK hc
      cases x with
      | kk =>
        cases y with
        | kk => exact absurd hlt (lt_irrefl _)
        | w z => rw [V_kk hL]; exact big z hy hyn
        | nx m0 => exact absurd hlt (Nt.ev_C (p := nx m0) trivial hy).not_lt
        | ps π d s => exact absurd hlt (Nt.ev_C (p := ps π d s) trivial hy).not_lt
        | _ => exact absurd hyP id
      | w z =>
        have h1 := Nt.ev_wK hx
        cases y with
        | kk => exact absurd hlt h1.not_lt
        | w z' =>
          simp only [Tt.sz] at hm hxn hyn
          rw [dat_w, dat_w]
          exact (opow_lt_opow_iff_right one_lt_omega0).2 (ih z z' (by omega) (by omega) (by omega) hx.2.1 hy.2.1 (Or.inl ⟨hx.1, hy.1⟩) ((opow_lt_opow_iff_right one_lt_omega0).1 hlt))
        | nx m0 => exact absurd hlt ((Nt.ev_C (p := nx m0) trivial hy).trans h1).not_lt
        | ps π d s => exact absurd hlt ((Nt.ev_C (p := ps π d s) trivial hy).trans h1).not_lt
        | _ => exact absurd hyP id
      | nx m0 =>
        cases y with
        | kk => rw [V_kk hL]; exact cK (nx m0) trivial hx hxn
        | w z => exact (cK (nx m0) trivial hx hxn).trans (big z hy hyn)
        | nx m1 =>
          have h1 : ev B m0 < ev B m1 := (Nt.nxt_lt_iff (Nt.cd_of hx) (Nt.cd_of hy)).1 hlt
          have A := (hI' (nx m1) hyn hy).2 (Or.inl trivial)
          have h2 := (A.co hL).1
          rw [show W[nx m1] = V[m1] by rw [dat_nx]; rfl] at h2
          rcases hy.2.2.2 with rfl | ⟨q, rfl, hq, hqc⟩
          · exact absurd h1 (Ordinal.not_lt_zero _)
          · refine lt_of_le_of_lt ?_ h2
            rw [dat_cons, dat_oo, add_zero]
            rw [Nt.ev_one] at h1
            simp only [Tt.sz] at hm hyn
            exact le (nx m0) q (by simp only [Tt.sz]; omega) hxn (by omega) hx hy.2.1.2.1 (Or.inr ⟨trivial, hq.isP⟩) (hqc.nxt_le h1)
        | ps π d s =>
          have h := lg_ps.1 hy
          obtain ⟨h1, h2⟩ := (Nt.nx_ps hx h).1 hlt
          have A' := (hI' _ hyn hy).2 (Or.inl trivial)
          have hsz := hyn
          simp only [Tt.sz] at hm hyn
          have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
          have v1 : V[nx m0] < V[π] := ih (nx m0) π (by simp only [Tt.sz]; omega) hxn (by omega) hx h.pL (Or.inr ⟨trivial, h.pP⟩) h2
          have v2 : V[m0] < V[ps π d s] := by
            rcases hx.2.2.2 with rfl | ⟨q, rfl, hq, _⟩
            · rw [dat_oo]; exact V_pos hL hI' (q := ps π d s) trivial hsz hy
            · rw [dat_cons, dat_oo, add_zero]
              rw [Nt.ev_one] at h1
              simp only [Tt.sz] at hm hxn
              exact ih q (ps π d s) (by simp only [Tt.sz]; omega) (by omega) hsz hx.2.1.2.1 hy (Or.inr ⟨hq.isP, trivial⟩) h1
          have es := (hI s (by omega) h.sL).1; have ed := (hI d (by omega) h.dL).1
          have mΛ := v2.trans (hI' _ hsz hy).1
          have hd : T ^ (1 : Ordinal.{0}) ∣ T * V[m0] := by rw [opow_one]; exact dvd_mul_right _ _
          have g : ∀ {X : Set Ordinal.{0}}, Cls T X → V[m0] ∈ X → G T X (T * V[m0] + T ^ (1 : Ordinal.{0})) := fun hX hv =>
            (G.addp hT hl hX (G_Tm hL trivial (mΛ.trans k2) trivial) hd).2 ⟨G_Tm hL hX.s.1 (mΛ.trans k2) hv, G.of_lt hT hX.s.1⟩
          have e : V[nx m0] = C T (T * V[m0] + T ^ (1 : Ordinal.{0})) V[m0] := by rw [dat_nx]; rfl
          rw [e] at v1 ⊢
          refine cl_C hL hM hI h hsz ((g (.Iio (SU_lim hL k2 k3 es ed)) (mΛ.trans (gt_SU hL k2 k3 es ed))).mono fun c hc _ => (show c < _ from hc).le) ?_ v2 v1
          exact g (Q_cls hL (A'.lim hL).1 (A'.vT hL).le) (Q_lt hT v2)
        | _ => exact absurd hyP id
      | ps π d s =>
        have h := lg_ps.1 hx
        have hsz := hxn
        have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
        have xπ := (iv_ps hL hM hI h hxn).2
        cases y with
        | kk => rw [V_kk hL]; exact cK (ps π d s) trivial hx hxn
        | w z => exact (cK (ps π d s) trivial hx hxn).trans (big z hy hyn)
        | nx m0 =>
          simp only [Tt.sz] at hm hxn hyn
          have h1 : ev B (ps π d s) ≤ ev B m0 ∨ ev B π ≤ ev B (nx m0) := by
            refine Classical.byContradiction fun h1 => ?_; push_neg at h1
            exact absurd ((Nt.nx_ps hy h).2 h1) hlt.not_lt
          rcases h1 with h1 | h1
          · have A := (hI' (nx m0) (by simp only [Tt.sz]; omega) hy).2 (Or.inl trivial)
            have h2 := (A.co hL).1
            rw [show W[nx m0] = V[m0] by rw [dat_nx]; rfl] at h2
            refine lt_of_le_of_lt ?_ h2
            rcases hy.2.2.2 with rfl | ⟨q, rfl, hq, _⟩
            · exact absurd ((Nt.ev_pos (p := ps π d s) trivial hx).trans_le h1) (lt_irrefl _)
            · rw [dat_cons, dat_oo, add_zero]
              rw [Nt.ev_one] at h1
              simp only [Tt.sz] at hm hyn
              exact le (ps π d s) q (by simp only [Tt.sz]; omega) hsz (by omega) hx hy.2.1.2.1 (Or.inr ⟨trivial, hq.isP⟩) h1
          · exact xπ.trans_le (le π (nx m0) (by simp only [Tt.sz]; omega) (by omega) (by simp only [Tt.sz]; omega) h.pL hy (Or.inr ⟨h.pP, trivial⟩) h1)
        | ps π' d' s' =>
          have h' := lg_ps.1 hy
          have hszy := hyn
          have p1' := π'.sz_pos; have p2' := d'.sz_pos; have p3' := s'.sz_pos
          simp only [Tt.sz] at hm hxn hyn
          have Ax := (hI' _ hsz hx).2 (Or.inl trivial)
          have Ay := (hI' _ hszy hy).2 (Or.inl trivial)
          have es := (hI s (by omega) h.sL).1; have ed := (hI d (by omega) h.dL).1
          have es' := (hI s' (by omega) h'.sL).1; have ed' := (hI d' (by omega) h'.dL).1
          have tπ : ∀ {z : Tt}, z.isP → z.sz ≤ n → Lg B β z → z = π → ev B z ≤ ev B (ps π' d' s') → V[ps π d s] < V[ps π' d' s'] := fun h1 h2 h3 h4 h5 => by
            subst h4; exact xπ.trans_le (le _ (ps π' d' s') (by simp only [Tt.sz]; omega) (by omega) hszy h3 hy (Or.inr ⟨h1, trivial⟩) h5)
          rcases lt_trichotomy (Own.st (ev B s) (ev B d)) (Own.st (ev B s') (ev B d')) with g | g | g
          · -- smaller stage
            have hU : U[s, d] < U[s', d'] := by
              refine SU_lt hL k2 k3 ?_ es' ed ed'
              rcases Own.st_lt.1 g with g | ⟨g1, g2⟩
              · exact Or.inl (hM s s' (by omega) (by omega) h.sL h'.sL (Or.inl ⟨h.sO, h'.sO⟩) g)
              · exact Or.inr ⟨by rw [Nt.ev_inj h.sL h'.sL h.sO h'.sO g1], hM d d' (by omega) (by omega) h.dL h'.dL (Or.inl ⟨h.dO, h'.dO⟩) g2⟩
            have uL := SU_lim hL k2 k3 es' ed'
            obtain ⟨c1, c2⟩ := Ax.cS _ uL (gt_SU hL k2 k3 es' ed') fun π1 d1 s1 e => by injection e with e1 e2 e3; subst e1 e2 e3; exact hU
            have v1 : V[ps π d s] < V[π'] := ih (ps π d s) π' (by simp only [Tt.sz]; omega) hsz (by omega) hx h'.pL (Or.inr ⟨trivial, h'.pP⟩) (hlt.trans h'.lt)
            obtain ⟨r1, r2⟩ := coh hL hM hI (x := ps π d s) trivial hx hsz hlt.le (Ay.lim hL).1 (Ay.vT hL).le fun e e1 e2 e3 e4 =>
              ih e (ps π' d' s') (by simp only [Tt.sz] at e3 ⊢; omega) (by omega) hszy e2 hy (Or.inr ⟨e1.isP, trivial⟩) e4
            obtain ⟨c3, c4⟩ := r2 _ (Or.inl (Or.inl rfl)) hx le_rfl (Or.inl rfl)
            rw [Ax.val] at v1 ⊢
            refine cl_C hL hM hI h' hszy (((G.addp hT hl (.Iio uL) Ax.ar.r Ax.ar.d).2 ⟨c1, c2⟩).mono fun c hc _ => (show c < _ from hc).le) ?_ ?_ v1
            · exact (G.addp hT hl (Q_cls hL (Ay.lim hL).1 (Ay.vT hL).le) Ax.ar.r Ax.ar.d).2 ⟨c3, c4⟩
            · rw [W_rt (p := ps π d s) (Or.inl trivial) hx]; exact r1
          · -- the same stage
            have g' : ev B s = ev B s' ∧ ev B d = ev B d' := by
              have := congrArg ofLex g; exact Prod.ext_iff.1 this
            obtain rfl := Nt.ev_inj h.sL h'.sL h.sO h'.sO g'.1
            obtain rfl := Nt.ev_inj h.dL h'.dL h.dO h'.dO g'.2
            rcases lt_trichotomy (ev B π) (ev B π') with g1 | g1 | g1
            · exact tπ h.pP (by omega) h.pL rfl ((Nt.lt_idx h h' g1).1 hlt).le
            · obtain rfl := Nt.evP_inj h.pL h'.pL h.pP h'.pP g1; exact absurd hlt (lt_irrefl _)
            · have h1 : ev B (ps π d s) ≤ ev B π' := not_lt.1 fun h1 => absurd ((Nt.lt_idx h' h g1).2 h1) hlt.not_lt
              have v1 := le (ps π d s) π' (by simp only [Tt.sz]; omega) hsz (by omega) hx h'.pL (Or.inr ⟨trivial, h'.pP⟩) h1
              refine Classical.byContradiction fun h2 => ?_
              have h2 := not_lt.1 h2
              have hm' := (tr hL hM hI hI (by omega) (gt_SU hL k2 k3 es ed) (SU_lim hL k2 k3 es ed) (Ay.vT hL).le _ π' le_rfl (by omega) h'.pL (fun _ => by omega)
                (fun e he => cl_K hL hM hI h' hszy (Or.inl rfl) he) fun π1 d1 s1 he => by
                  obtain ⟨_, e2, _, e4⟩ := Nt.sbL_L h'.pL he
                  have e2 := lg_ps.1 e2
                  simp only [Tt.sz] at e4
                  exact SU_lt hL k2 k3 (Or.inl (hM s1 s (by omega) (by omega) e2.sL h.sL (Or.inl ⟨e2.sO, h.sO⟩) (h'.stg (Or.inl rfl) he))) es (hI d1 (by omega) e2.dL).1 ed).1
              obtain ⟨A, A', hE, uT, a1, a2, a3, a4, a5, a6, a7, a8⟩ := cl_dat hL hM hI h hsz
              have h3 := H_close hL A.ar hE uT a1 a2 a2 a3 a4 a8 _ (H_mono hT le_rfl (Iio_subset_Iio h2) hm') (by
                rw [← A.val]; exact hM π' π (by omega) (by omega) h'.pL h.pL (Or.inr ⟨h'.pP, h.pP⟩) g1)
              exact absurd h3 v1.not_lt
          · -- larger stage
            rcases le_or_gt (ev B π) (ev B (ps π' d' s')) with h1 | h1
            · exact tπ h.pP (by omega) h.pL rfl h1
            obtain ⟨z, hz, hzn⟩ : ∃ z, (z = π' ∨ z = d' ∨ z = s') ∧ ev B z ∉ Hcl B (ps π d s) d s := by
              refine Classical.byContradiction fun h2 => ?_; push_neg at h2
              exact absurd ((Nt.lt_stg h' h g).2 ⟨h1, h2 _ (Or.inl rfl), h2 _ (Or.inr (Or.inl rfl)), h2 _ (Or.inr (Or.inr rfl))⟩) hlt.not_lt
            have hzL : Lg B β z := Nt.Lx h' hz
            have hzs : z.sz ≤ n ∧ z.sz < π'.sz + d'.sz + s'.sz + 1 := by rcases hz with rfl | rfl | rfl <;> omega
            rw [Nt.hu hzL] at hzn; push_neg at hzn
            obtain ⟨π1, d1, s1, h2, h3⟩ := hzn
            rcases Nt.sb_between hlt.le h2 with h4 | ⟨e, h4, h5⟩
            · have h5 := h'.stg hz h4
              have h6 : ev B s' ≤ ev B s := by rcases Own.st_lt.1 g with g | g; exacts [g.le, g.1.le]
              exact absurd (Own.st_lt.2 (Or.inl (h5.trans_le h6))) h3.not_lt
            · obtain ⟨e1, e2, e3, e4⟩ := Nt.crL_L hzL h4
              exact (le (ps π d s) e (by simp only [Tt.sz]; omega) hsz (by omega) hx e2 (Or.inr ⟨trivial, e1.isP⟩) h5).trans_lt (cl_K hL hM hI h' hszy hz h4)
        | _ => exact absurd hyP id
      | _ => exact absurd hxP id
/-- **The map is strictly increasing.** -/
theorem mon : ∀ n, Mon T B β n
  | 0 => fun x _ h => by have := x.sz_pos; omega
  | n + 1 => mon_step hL (mon n)
/-- Countable terms go below the limit. -/
theorem V_lim {x : Tt} (hO : x.isO) (hx : Lg B β x) (h : ev B x < Own.Om1) : V[x] < lim T := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL B.h3
  have hM := mon hL (B := B) (β := β) x.sz
  have hI := iv_all hL hM x.sz (by omega)
  have lT : lim T ≤ T := ((lim_lt hL).trans (C_lt hL (by have := twr_G hL (X := univ) trivial 1; rwa [twr_one] at this) hL.limit.pos)).le
  refine lim_closed (tr hL hM hI hI (by omega) (t := 0) k2 hL.limit lT _ x le_rfl le_rfl hx (fun _ => le_rfl) (fun e he => ?_) fun π d s he => ?_).1 ?_
  · exact absurd (Nt.crL_L hx he).2.2.1 (Ordinal.not_lt_zero _)
  · obtain ⟨_, e2, _, e4⟩ := Nt.sbL_L hx he
    have e2 := lg_ps.1 e2
    simp only [Tt.sz] at e4
    exact SU_T hL k2 k3 (hI s (by omega) e2.sL).1 (hI d (by omega) e2.dL).1
  · obtain ⟨o1, o2, o3⟩ := Nt.omT_ok (B := B) (β := β)
    have := mon hL (B := B) (β := β) (x.sz + Nt.omT.sz) x Nt.omT (by omega) (by omega) hx o2 (Or.inl ⟨hO, o1⟩) (by rw [o3]; exact h)
    unfold Nt.omT at this
    rw [dat_cons, dat_oo, add_zero, dat_nx, dat_oo] at this
    simp only [mk3, mul_zero, zero_add, opow_one] at this
    exact this
omit β in
theorem PTO_le_lim (B : Big N) : PTO N ≤ lim T := by
  rw [Nt.exact_type B]
  refine Ordinal.iSup_le fun n0 => ?_
  let f : Nt.Xn B (n0 + 1) → (lim T).toType := fun x => (lim T).enumIsoToType ⟨(dat T B (Own.tow B (n0 + 1)) x.1.1).v, V_lim hL x.1.2.1 x.1.2.2 x.2⟩
  have hf : ∀ x y, Nt.rn B (n0 + 1) x y → f x < f y := fun x y h =>
    (lim T).enumIsoToType.lt_iff_lt.2 (mon hL (x.1.1.sz + y.1.1.sz) x.1.1 y.1.1 (by omega) (by omega) x.1.2.2 y.1.2.2 (Or.inl ⟨x.1.2.1, y.1.2.1⟩) h)
  have := RelEmbedding.ordinal_type_le (RelEmbedding.ofMonotone (r := Nt.rn B (n0 + 1)) (s := (· < ·)) f hf)
  rwa [type_toType] at this
/-- **`sup_N |KP + Π_N-reflection| ≤ lim T`**. -/
theorem PTOω_le_lim : PTOω ≤ lim T := by
  rw [PTOω_eq]
  exact Ordinal.iSup_le fun n => (PTO_mono (Nat.le_add_right n 3)).trans (PTO_le_lim hL (bigC hL (Nat.le_add_left 3 n)))
end ROCF.Single
