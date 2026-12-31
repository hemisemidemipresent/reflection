import ReflectionOCF.Single.Map
import ReflectionOCF.Single.Limit
import ReflectionOCF.Corollaries

/-!
# `sup_N |KP + Π_N-reflection| ≤ lim T`

The map `dat` is strictly increasing on terms (`mon`), and sends countable terms below `lim T`. Hence `PTO N ≤ lim T` for all `N`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
open Nt (Tt Lg ev nu Vq PsL lg_ps crL sbL cmL arL anL rt Sub)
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
include hL

/-! ## Invariants of all terms -/
/-- The exponent of a collapse is below the one of the index. -/
theorem expo (hM : Mon T B β n) (hI : IV T B β n) {π d s : Tt} (h : PsL B β π d s) (hsz : (ps π d s).sz ≤ n + 1) :
    (Os T (Fc T B β) N (nu B d) 2 = 0 ∨ Os T (Fc T B β) N (nu B d) 2 < E[π]) ∧ ∀ i, 2 ≤ i → i < N → Jj T (Fc T B β) N (nu B d) i := by
  have hT := hL.one; have hl := hL.limit; have hN := B.h3
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL hN
  simp only [Tt.sz] at hsz
  have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
  have es := (hI s (by omega) h.sL).1
  have fs : Fc T B β (ev B s) < T := by rw [Fc_eq h.sO h.sL]; exact (Rs_gt hL k2 es).2.1
  have nil : Own.Nil N (nu B d) → _ := fun h1 => (⟨Or.inl (Os_zero hT hl (by omega) h1), fun i hi hi' => ⟨by rw [h1 i hi hi']; trivial, fun p y c e => by rw [h1 i hi hi'] at e; cases e⟩⟩ :
    (Os T (Fc T B β) N (nu B d) 2 = 0 ∨ Os T (Fc T B β) N (nu B d) 2 < E[π]) ∧ ∀ i, 2 ≤ i → i < N → Jj T (Fc T B β) N (nu B d) i)
  rcases h.idx with hc | rfl
  · cases π with
    | nx m => exact nil (Nt.rul_nx h)
    | ps π0 m b =>
      rcases Nt.rul_of h with h1 | h1
      · exact nil h1
      · have h' := lg_ps.1 h.pL
        simp only [Tt.sz] at hsz
        have q1 := π0.sz_pos; have q2 := m.sz_pos; have q3 := b.sz_pos
        have hiv := (hI (ps π0 m b) (by simp only [Tt.sz]; omega) h.pL).2 (Or.inl trivial)
        have hx : ∀ c ∈ (⋃ i ∈ Ico 2 N, (nu B d i).cf) ∪ ⋃ i ∈ Ico 2 N, (nu B m i).cf, ∃ x : Tt, x.isO ∧ Lg B β x ∧ ev B x = c ∧ x.sz ≤ n := by
          rintro c (hc | hc) <;> obtain ⟨i, hi, hc⟩ := mem_iUnion₂.1 hc
          · obtain ⟨x, x1, x2, x3, x4, _⟩ := cf_ex (T := T) h hi.1 hi.2 hc; exact ⟨x, x1, x2, x3, by omega⟩
          · obtain ⟨x, x1, x2, x3, x4, _⟩ := cf_ex (T := T) h' hi.1 hi.2 hc; exact ⟨x, x1, x2, x3, by omega⟩
        obtain ⟨g1, g2⟩ := Os_rul hT hl h1 (hiv.jj π0 m b rfl) ⟨fun c hc => by
          obtain ⟨x, x1, x2, rfl, x4⟩ := hx c hc
          rw [Fc_eq x1 x2]; exact (Rs_gt hL k2 (hI x x4 x2).1).2.1, fun c hc c' hc' hcc => by
          obtain ⟨x, x1, x2, rfl, x4⟩ := hx c hc
          obtain ⟨y, y1, y2, rfl, y4⟩ := hx c' hc'
          rw [Fc_eq x1 x2, Fc_eq y1 y2]
          have hy := (hI y y4 y2).1
          have l := (Rs_gt hL k2 hy).2.2.1
          exact (l.succ_lt (l.succ_lt (Rs_lt hL k2 (hM x y x4 y4 x2 y2 (Or.inl ⟨x1, y1⟩) hcc) hy))).trans (Order.lt_succ _)⟩
        exact ⟨Or.inr (by rw [dat_ps h']; exact g1), g2⟩
    | _ => exact absurd hc id
  · rcases Nt.rul_K h with h1 | h1
    · exact nil h1
    · obtain ⟨g1, g2⟩ := Os_top hT hl hN h1 fs fun j => isLimit_opow_left hl (twr_ne hL j)
      exact ⟨Or.inr (by rw [dat_kk]; exact g1), g2⟩
theorem iv_ps (hM : Mon T B β n) (hI : IV T B β n) {π d s : Tt} (h : PsL B β π d s) (hsz : (ps π d s).sz ≤ n + 1) : Iv T B β (ps π d s) ∧ V[ps π d s] < V[π] := by
  have hT := hL.one; have hl := hL.limit; have hN := B.h3
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL hN
  obtain ⟨g1, g2⟩ := expo hL hM hI h hsz
  have hsz' := hsz
  simp only [Tt.sz] at hsz
  have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
  have es := (hI s (by omega) h.sL).1
  have ed := (hI d (by omega) h.dL).1
  have A := (hI π (by omega) h.pL).2 h.idx
  have hE := A.ne h.rg.1
  have uT := SU_T hL k2 k3 es ed
  have uG := gt_SU hL k2 k3 es ed
  have uL := SU_lim hL k2 k3 es ed
  have bd := bd_spec hT hl A.ar.g hE uT
  have fT : ∀ i, 2 ≤ i → i < N → Jj T (Fc T B β) N (nu B d) i ∧ ∀ c ∈ (nu B d i).cf, Fc T B β c < T := fun i hi hi' => ⟨g2 i hi hi', fun c hc => by
    obtain ⟨x, x1, x2, x3, x4, x5, x6, x7⟩ := cf_ex (T := T) h hi hi' hc
    rw [x7]; exact (Rs_gt hL k2 (hI x (by omega) x2).1).2.1⟩
  have fu : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (nu B d i).cf, Fc T B β c < U[s, d] := fun i hi hi' c hc => by
    obtain ⟨x, x1, x2, x3, x4, x5, x6, x7⟩ := cf_ex (T := T) h hi hi' hc
    rw [x7]
    exact (Rs_le hL k2 (hM.le (by omega) (by omega) x2 h.sL (Or.inl ⟨x1, h.sO⟩) (by rw [x3]; exact x6)) es).trans_lt (Rs_lt_SU hL k2 k3 es ed)
  obtain ⟨o1, o2⟩ := Os_su hT hl _ 2 le_rfl (by omega) fT
  have hle : Os T (Fc T B β) N (nu B d) 2 ≤ ROCF.Single.bd T E[π] U[s, d] := by
    rcases g1 with g1 | g1
    · rw [g1]; exact Ordinal.zero_le _
    · exact bd.bd _ g1 ((o2 _ (Cls.Iio uL) fu).mono fun c hc _ => (show c < U[s, d] from hc).le)
  have A' := A.ar.next hT hl hE uT o1 hle
  have E' := A'.ex hT hl
  have hW : W[π] < V[π] := (A.co hL).1
  have hlt : C T (nr T R[π] E[π] U[s, d] + T ^ Os T (Fc T B β) N (nu B d) 2) W[π] < V[π] := by
    obtain ⟨q1, q2⟩ := step_co hL hM hI (x := ps π d s) trivial h.lg hsz' (Or.inl rfl) le_rfl (t := ev B π) (t' := V[π]) h.lt.le (A.vT hL).le fun e e1 e2 e3 e4 =>
      hM e π (by simp only [Tt.sz] at e3; omega) (by omega) e2 h.pL (Or.inr ⟨e1.isP, h.pP⟩) e4
    have hQ := Q_cls hL (A.lim hL).1 (A.vT hL).le
    obtain ⟨c1, c2⟩ := A.co2 hL
    have h3 : Co T V[π] (nr T R[π] E[π] U[s, d] + T ^ Os T (Fc T B β) N (nu B d) 2) :=
      (G.addp hT hl hQ A'.r A'.d).2 ⟨A.ar.nr_mem hT hl hE uT hQ c1 c2 q1, o2 _ hQ q2⟩
    have h4 := A.ar.lt hT hl hE uT hle
    rw [A.val] at h3 hW ⊢
    exact C_closed hL (A.ar.ex hT hl) A.wT h4 h3 hW
  have hv : V[ps π d s] < V[π] := by rw [dat_ps h]; exact hlt
  refine ⟨⟨?_, ?_, ?_, (hv.trans_le A.lt).le, fun _ => hv.trans_le A.lt, ?_, ?_, fun hr => ?_, fun u hu h1 h2 => ?_⟩, hv⟩
  · rw [dat_ps h]; exact A'
  · rw [dat_ps h]; rfl
  · rw [dat_ps h]; exact A.wT
  · rw [dat_ps h]; exact (uG.trans (nr_gt hT)).le.trans (le_add_right _ _)
  · rintro π1 d1 s1 e; injection e with e1 e2 e3; subst e1 e2 e3; exact g2
  · rw [dat_ps h]
    obtain ⟨i, hi⟩ := Nt.deg_ne h hr
    obtain ⟨i1, i2⟩ := Nt.rng_nu h.vq hi
    exact Os_pos hT hl (by omega) ⟨i, i1, i2, hi⟩
  · have hu' := h2 π d s rfl
    have hX : Cls T (Iio u) := .Iio hu
    obtain ⟨c1, c2⟩ := A.cS u hu h1 fun π1 d1 s1 e => by
      subst e
      have h' := lg_ps.1 h.pL
      simp only [Tt.sz] at hsz
      have := h.stg (Or.inl rfl) (π' := π1) (d' := d1) (s' := s1) ((Nt.sb_ar (q := ps π1 d1 s1) trivial h.lt.not_lt).2 (Or.inl rfl))
      exact (SU_lt hL k2 k3 (Or.inl (hM s1 s (by omega) (by omega) h'.sL h.sL (Or.inl ⟨h'.sO, h.sO⟩) this)) es (hI d1 (by omega) h'.dL).1 ed).trans hu'
    rw [dat_ps h]
    exact ⟨A.ar.nr_mem hT hl hE uT hX c1 c2 hu', o2 _ hX fun i hi hi' c hc => (fu i hi hi' c hc).trans hu'⟩
theorem iv_all (hM : Mon T B β n) : ∀ k, k ≤ n + 1 → IV T B β k := by
  have hN := B.h3
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL hN
  intro k
  induction k with
  | zero => intro _ x hx; have := x.sz_pos; omega
  | succ k ih =>
    intro hk x hx hLx
    have hI := ih (by omega)
    have nI : ¬ Ix x → Ix x → Iv T B β x := fun h h' => absurd h' h
    have ix : Iv T B β x → V[x] < Λ ∧ (Ix x → Iv T B β x) := fun h => ⟨h.lt.trans_lt k1, fun _ => h⟩
    cases x with
    | oo => exact ⟨by rw [dat_oo]; exact k3.pos, nI (by simp [Ix, isC])⟩
    | cons p r =>
      simp only [Tt.sz] at hx
      refine ⟨?_, nI (by simp [Ix, isC])⟩
      rw [dat_cons]; exact Lam_add hL hN (hI p (by omega) hLx.2.1).1 (hI r (by omega) hLx.2.2.2.1).1
    | kk => exact ix (iv_kk hL)
    | w y =>
      simp only [Tt.sz] at hx
      refine ⟨?_, nI (by simp [Ix, isC])⟩
      rw [dat_w]; exact k4 _ (hI y (by omega) hLx.2.1).1
    | nx m =>
      simp only [Tt.sz] at hx
      refine ix (iv_nx hL ?_)
      rcases hLx.2.2.2 with rfl | ⟨q, rfl, hq, _⟩
      · rw [dat_oo]; exact k5
      · simp only [Tt.sz] at hx
        rw [dat_cons, dat_oo, add_zero]
        exact ((hI q (by omega) hLx.2.1.2.1).2 (Or.inl hq)).ltK hq
    | ps π d s =>
      have hM' : Mon T B β k := fun x y h1 h2 => hM x y (by omega) (by omega)
      exact ix (iv_ps hL hM' hI (lg_ps.1 hLx) hx).1

/-! ## From `C` to `ψ` -/
theorem sum_lt (hI : IV T B β n) {e : Ordinal.{0}} : ∀ {x : Tt}, x.sz ≤ n → x.isO → Lg B β x → (∀ q, Mem q x → V[q] < ω ^ e) → V[x] < ω ^ e := by
  intro x
  induction x with
  | oo => intro _ _ _ _; rw [dat_oo]; exact wpos e
  | cons p r _ ih =>
    intro hn _ hx h
    simp only [Tt.sz] at hn
    rw [dat_cons]
    exact principal_add_omega0_opow e (h p (Or.inl rfl)) (ih (by omega) hx.2.2.1 hx.2.2.2.1 fun q hq => h q (Or.inr hq))
  | _ => intro _ h; exact absurd h id
/-- Principal terms of a sum are components of the value. -/
theorem mem_Cp (hM : Mon T B β n) (hI : IV T B β n) : ∀ {x : Tt}, x.sz ≤ n → Lg B β x → ∀ q, Mem q x → ∀ y, V[q] = ω ^ y → Cp V[x] y := by
  intro x
  induction x with
  | cons p r _ ih =>
    intro hn hx q hq y hy
    simp only [Tt.sz] at hn
    obtain ⟨yp, h1, _, _⟩ := exq hL hI hx.1 (by omega) hx.2.1
    have hle : ∀ q, Mem q r → V[q] ≤ V[p] := fun q hq => by
      obtain ⟨q1, q2⟩ := Nt.Mem.lg hx.2.2.2.1 hq
      exact hM.le (by have := mem_szP hq; omega) (by omega) q2 hx.2.1 (Or.inr ⟨q1, hx.1⟩) (hx.2.2.2.2 q hq)
    rw [dat_cons, h1]
    rcases hq with rfl | hq
    · obtain rfl : yp = y := (opow_right_inj one_lt_omega0).1 (h1.symm.trans hy)
      refine Cp.self (sum_lt hL hI (by omega) hx.2.2.1 hx.2.2.2.1 fun q hq => (hle q hq).trans_lt ?_)
      rw [h1]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_succ _)
    · refine Cp.right (ih (by omega) hx.2.2.2.1 q hq y hy) ?_
      have := hle q hq; rw [h1, hy] at this
      exact (opow_le_opow_iff_right one_lt_omega0).1 this
  | _ => intro _ _ q hq; exact absurd hq id
omit hL in
theorem cr_mem {t : Ordinal.{0}} : ∀ {x e : Tt}, x.isO → Lg B β x → e ∈ crL B t x → ∃ q, Mem q x ∧ e ∈ crL B t q := by
  intro x
  induction x with
  | oo => intro e _ _ h; simp [crL] at h
  | cons p r _ ih =>
    intro e _ hx h
    simp only [crL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨p, Or.inl rfl, h⟩
    · obtain ⟨q, h1, h2⟩ := ih hx.2.2.1 hx.2.2.2.1 h; exact ⟨q, Or.inr h1, h2⟩
  | _ => intro e h; exact absurd h id
theorem rtr (hM : Mon T B β n) (hI : IV T B β n) {t κ S : Ordinal.{0}} (hSl : IsLimit S) (hκ : κ ≤ Λ) : ∀ m, ∀ z : Tt, z.sz ≤ m → z.sz ≤ n → Lg B β z →
    (V[z] ∈ H T S (Iio κ) → ∀ e ∈ crL B t z, V[e] ∈ H T S (Iio κ)) ∧
    (Ix z → t ≤ ev B z → G T (H T S (Iio κ) ∩ Iio S) R[z] → G T (H T S (Iio κ) ∩ Iio S) E[z] → ∀ e ∈ crL B t z, V[e] ∈ H T S (Iio κ)) := by
  have hT := hL.one; have hl := hL.limit
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL B.h3
  have hκT := hκ.trans k2.le
  have hX := H_cls hL (S := S) (κ := κ) hSl hκT
  intro m
  induction m with
  | zero => intro z hz; have := z.sz_pos; omega
  | succ m ih =>
    intro z hm hz hLz
    -- the first claim follows from the second one
    have red : z.isC → (Ix z → t ≤ ev B z → G T (H T S (Iio κ) ∩ Iio S) R[z] → G T (H T S (Iio κ) ∩ Iio S) E[z] → ∀ e ∈ crL B t z, V[e] ∈ H T S (Iio κ)) →
        V[z] ∈ H T S (Iio κ) → ∀ e ∈ crL B t z, V[e] ∈ H T S (Iio κ) := by
      intro hc h2 h1 e he
      have A := (hI z hz hLz).2 (Or.inl hc)
      by_cases h3 : ev B z < t
      · have : crL B t z = [z] := by cases z with
          | nx m => rw [crL, if_pos h3]
          | ps π d s => rw [crL, if_pos h3]
          | _ => exact absurd hc id
        rw [this, List.mem_singleton] at he; rw [he]; exact h1
      rcases lt_or_ge V[z] κ with h4 | h4
      · obtain ⟨e1, e2, e3, e4⟩ := Nt.crL_L hLz he
        exact H_sub hT ((hM e z (by omega) hz e2 hLz (Or.inr ⟨e1.isP, hc.isP⟩) (e3.trans_le (not_lt.1 h3))).trans h4)
      · have E := A.ar.ex hT hl
        have h5 := C_inv hL hκT E A.wT (by rw [← A.val]; exact h4) (by rw [← A.val]; exact h1)
        obtain ⟨h6, h7⟩ := (G.addp hT hl hX A.ar.r A.ar.d).1 h5
        exact h2 (Or.inl hc) (not_lt.1 h3) h6 h7 e he
    cases z with
    | oo => exact ⟨fun _ e he => by simp [crL] at he, fun _ _ _ _ e he => by simp [crL] at he⟩
    | kk => exact ⟨fun _ e he => by simp [crL] at he, fun _ _ _ _ e he => by simp [crL] at he⟩
    | w x =>
      simp only [Tt.sz] at hm hz
      refine ⟨fun h e he => (ih x (by omega) (by omega) hLz.2.1).1 ?_ e he, fun h => absurd h (by simp [Ix, isC])⟩
      rw [dat_w] at h
      refine Cp_mem hL hκT h ?_
      have := Cp.self (y := V[x]) (b := 0) (wpos _); rwa [add_zero] at this
    | cons p r =>
      refine ⟨fun h e he => ?_, fun h => absurd h (by simp [Ix, isC])⟩
      obtain ⟨q, hq, he⟩ := cr_mem (x := cons p r) trivial hLz he
      have q1 := mem_szP hq
      obtain ⟨q2, q3⟩ := Nt.Mem.lg hLz hq
      obtain ⟨y, y1, y2, y3⟩ := exq hL hI q2 (by omega) q3
      have hy := Cp_mem hL hκT h (mem_Cp hL hM hI hz hLz q hq y y1)
      rcases y3 with rfl | ⟨v, rfl, rfl⟩
      · exact (ih q (by omega) (by omega) q3).1 hy e he
      · have q4 : v.sz < (w v).sz := by simp only [Tt.sz]; omega
        exact (ih v (by omega) (by omega) q3.2.1).1 hy e he
    | nx m0 =>
      have h2 : Ix (nx m0) → t ≤ ev B (nx m0) → G T (H T S (Iio κ) ∩ Iio S) R[nx m0] → G T (H T S (Iio κ) ∩ Iio S) E[nx m0] → ∀ e ∈ crL B t (nx m0), V[e] ∈ H T S (Iio κ) := by
        intro _ h1 h3 _ e he
        rw [crL, if_neg h1.not_lt] at he
        simp only [Tt.sz] at hm hz
        rw [dat_nx] at h3
        have hx := (hI m0 (by omega) hLz.2.1).1
        refine (ih m0 (by omega) (by omega) hLz.2.1).1 ?_ e he
        rcases G_Tm_inv hL (hx.trans k2) h3 with h4 | h4
        · rw [h4]; exact h_zero hT
        · exact h4.1
      exact ⟨red trivial h2, h2⟩
    | ps π d s =>
      have h2 : Ix (ps π d s) → t ≤ ev B (ps π d s) → G T (H T S (Iio κ) ∩ Iio S) R[ps π d s] → G T (H T S (Iio κ) ∩ Iio S) E[ps π d s] →
          ∀ e ∈ crL B t (ps π d s), V[e] ∈ H T S (Iio κ) := by
        intro _ h1 h3 _ e he
        have h := lg_ps.1 hLz
        rw [crL, if_neg h1.not_lt] at he
        simp only [Tt.sz] at hm hz
        have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
        rw [dat_ps h] at h3
        have A := (hI π (by omega) h.pL).2 h.idx
        have es := (hI s (by omega) h.sL).1; have ed := (hI d (by omega) h.dL).1
        obtain ⟨c1, c2, c3⟩ := A.ar.nr_back hT hl (A.ne h.rg.1) (SU_T hL k2 k3 es ed) hX h3
        obtain ⟨c4, c5⟩ := SU_inv hL k2 k3 hκ es ed c3.1
        simp only [List.mem_append] at he
        rcases he with (he | he) | he
        · exact (ih π (by omega) (by omega) h.pL).2 h.idx (h1.trans h.lt.le) c1 c2 e he
        · exact (ih d (by omega) (by omega) h.dL).1 c5 e he
        · exact (ih s (by omega) (by omega) h.sL).1 c4 e he
      exact ⟨red trivial h2, h2⟩

/-! ## Closure at a collapse -/
section
variable {π d s : Tt}
/-- The data for `close`. -/
theorem cl_dat (hM : Mon T B β n) (hI : IV T B β n) (h : PsL B β π d s) (hsz : (ps π d s).sz ≤ n + 1) :
    Iv T B β π ∧ Iv T B β (ps π d s) ∧ E[π] ≠ 0 ∧ U[s, d] < T ∧ Ar T (nr T R[π] E[π] U[s, d]) (Os T (Fc T B β) N (nu B d) 2) ∧ W[π] < T ∧
    V[ps π d s] = C T (nr T R[π] E[π] U[s, d] + T ^ Os T (Fc T B β) N (nu B d) 2) W[π] ∧ W[π] < V[ps π d s] ∧ G T (Q (H T) V[ps π d s]) R[π] ∧ G T (Q (H T) V[ps π d s]) E[π] ∧
    U[s, d] ∈ Q (H T) V[ps π d s] ∧ Co T V[ps π d s] (R[π] + T ^ E[π]) := by
  have hT := hL.one; have hl := hL.limit
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL B.h3
  have A' := (iv_ps hL hM hI h hsz).1
  simp only [Tt.sz] at hsz
  have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
  have A := (hI π (by omega) h.pL).2 h.idx
  have uT := SU_T hL k2 k3 (hI s (by omega) h.sL).1 (hI d (by omega) h.dL).1
  have hQ := Q_cls hL (A'.lim hL).1 (A'.vT hL).le
  have a1 := A'.ar; have a2 := A'.val; have a3 := (A'.co hL).1; have a4 := (A'.co2 hL).1
  have hE := A.ne h.rg.1
  rw [show R[ps π d s] = nr T R[π] E[π] U[s, d] by rw [dat_ps h]; rfl] at a1 a2 a4
  rw [show E[ps π d s] = Os T (Fc T B β) N (nu B d) 2 by rw [dat_ps h]; rfl] at a1 a2
  rw [show W[ps π d s] = W[π] by rw [dat_ps h]; rfl] at a2 a3
  obtain ⟨c1, c2, c3⟩ := A.ar.nr_back hT hl hE uT hQ a4
  exact ⟨A, A', hE, uT, a1, A.wT, a2, a3, c1, c2, c3, (G.addp hT hl hQ A.ar.r A.ar.d).2 ⟨c1, c2⟩⟩
theorem cl_C (hM : Mon T B β n) (hI : IV T B β n) (h : PsL B β π d s) (hsz : (ps π d s).sz ≤ n + 1) {α δ : Ordinal.{0}} (hα : G T (Iic U[s, d]) α)
    (h3 : Co T V[ps π d s] α) (h4 : δ < V[ps π d s]) (h5 : C T α δ < V[π]) : C T α δ < V[ps π d s] := by
  obtain ⟨A, A', hE, uT, a1, a2, a3, a4, a5, a6, a7, a8⟩ := cl_dat hL hM hI h hsz
  exact close hL A.ar hE uT a1 a2 a2 a3 a4 a8 hα h3 h4 (by rw [← A.val]; exact h5)
/-- Parts of the arguments that are below the collapse. -/
theorem cl_K (hM : Mon T B β n) (hI : IV T B β n) (h : PsL B β π d s) (hsz : (ps π d s).sz ≤ n + 1) {z e : Tt} (hz : z = π ∨ z = d ∨ z = s)
    (he : e ∈ crL B (ev B (ps π d s)) z) : V[e] < V[ps π d s] := by
  have hT := hL.one
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL B.h3
  obtain ⟨A, A', hE, uT, a1, a2, a3, a4, a5, a6, a7, a8⟩ := cl_dat hL hM hI h hsz
  have hsz' := hsz
  simp only [Tt.sz] at hsz
  have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
  have es := (hI s (by omega) h.sL).1; have ed := (hI d (by omega) h.dL).1
  have uL := SU_lim hL k2 k3 es ed
  have uG := gt_SU hL k2 k3 es ed
  have hzs : z.sz ≤ n := by rcases hz with rfl | rfl | rfl <;> omega
  have hzL : Lg B β z := Nt.Lx h hz
  obtain ⟨e1, e2, e3, e4⟩ := Nt.crL_L hzL he
  have hκ : V[ps π d s] ≤ Λ := A'.lt.trans k1.le
  have r := rtr hL hM hI (t := ev B (ps π d s)) uL hκ _ z le_rfl hzs hzL
  have hm : V[e] ∈ H T U[s, d] (Iio V[ps π d s]) := by
    obtain ⟨c4, c5⟩ := SU_inv hL k2 k3 hκ es ed a7
    rcases hz with rfl | rfl | rfl
    · obtain ⟨b1, b2⟩ := A.cS _ uL uG fun π1 d1 s1 e => by
        subst e
        have h' := lg_ps.1 h.pL
        simp only [Tt.sz] at hsz
        have := h.stg (Or.inl rfl) (π' := π1) (d' := d1) (s' := s1) ((Nt.sb_ar (q := ps π1 d1 s1) trivial h.lt.not_lt).2 (Or.inl rfl))
        exact SU_lt hL k2 k3 (Or.inl (hM s1 s (by omega) (by omega) h'.sL h.sL (Or.inl ⟨h'.sO, h.sO⟩) this)) es (hI d1 (by omega) h'.dL).1 ed
      have up : ∀ {α}, G T (Q (H T) V[ps z d s]) α → G T (Iio U[s, d]) α → G T (H T U[s, d] (Iio V[ps z d s]) ∩ Iio U[s, d]) α := fun h1 h2 =>
        (h1.inter hT h2).mono fun c hc _ => ⟨H_mono hT (show c < U[s, d] from hc.2).le Subset.rfl hc.1, hc.2⟩
      exact r.2 h.idx h.lt.le (up a5 b1) (up a6 b2) e he
    · exact r.1 c5 e he
    · exact r.1 c4 e he
  refine H_close hL A.ar hE uT a1 a2 a2 a3 a4 a8 _ hm ?_
  rw [← A.val]
  exact hM e π (by omega) (by omega) e2 h.pL (Or.inr ⟨e1.isP, h.pP⟩) (e3.trans h.lt)
/-- Coherence of a collapse at larger ordinals. -/
theorem coh (hM : Mon T B β n) (hI : IV T B β n) {x : Tt} (hx : x.isC) (hLx : Lg B β x) (hxn : x.sz ≤ n + 1) {t t' : Ordinal.{0}} (ht : ev B x ≤ t) (hl' : IsLimit t') (ht' : t' ≤ T)
    (hE : ∀ e : Tt, e.isC → Lg B β e → e.sz < x.sz → ev B e < t → V[e] < t') :
    V[rt x] < t' ∧ ∀ p : Tt, (p = x ∨ p ∈ anL x) ∨ p = kk → Lg B β p → p.sz ≤ x.sz → rt p = rt x ∨ p = kk → G T (Q (H T) t') R[p] ∧ G T (Q (H T) t') E[p] := by
  have hT := hL.one; have hl := hL.limit
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL B.h3
  have hQ := Q_cls hL hl' ht'
  have hr : V[rt x] < t' := by
    have h1 := Nt.rt_lt (Or.inl hx) hLx
    rcases Nt.rt_L hLx with h2 | ⟨q, h2, h3, h4, h5⟩
    · rw [h2, dat_oo]; exact hl'.pos
    · rw [h2, Nt.ev_one] at h1
      rw [h2, dat_cons, dat_oo, add_zero]; exact hE q h3 h4 h5 (h1.trans_le ht)
  have hI' := iv_all hL hM (n + 1) le_rfl
  refine ⟨hr, fun p => ?_⟩
  induction p with
  | kk => intro _ _ _ _; rw [dat_kk]; exact ⟨.zero, twr_G hL hQ.s.1 _⟩
  | nx m _ =>
    intro _ _ _ h1
    have e : m = rt x := by rcases h1 with h1 | h1; exacts [h1, by cases h1]
    rw [dat_nx, e]
    exact ⟨G_Tm hL hQ.s.1 (hr.trans_le ht') (Q_lt hT hr), G.of_lt hT hQ.s.1⟩
  | ps π d s ih _ _ =>
    intro h1 hp hsz h2
    have h := lg_ps.1 hp
    have h1 : ps π d s = x ∨ ps π d s ∈ anL x := by rcases h1 with h1 | h1; exacts [h1, by cases h1]
    have h2 : rt (ps π d s) = rt x := by rcases h2 with h2 | h2; exacts [h2, by cases h2]
    have A' := (hI' (ps π d s) (by omega) hp).2 (Or.inl trivial)
    obtain ⟨q1, q2⟩ := step_co hL hM hI hx hLx hxn h1 hsz ht ht' hE
    simp only [Tt.sz] at hsz
    have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
    have A := (hI π (by omega) h.pL).2 h.idx
    have es := (hI s (by omega) h.sL).1; have ed := (hI d (by omega) h.dL).1
    obtain ⟨c1, c2⟩ := ih (by
      rcases h.idx with hc | hc
      · left; right
        have : π ∈ anL (ps π d s) := by rw [Nt.an_ps hc]; simp
        rcases h1 with h1 | h1
        exacts [h1 ▸ this, (Nt.anL_L hLx h1).2.2.2 _ this]
      · exact Or.inr hc) h.pL (by omega) (Or.inl h2)
    rw [dat_ps h]
    refine ⟨A.ar.nr_mem hT hl (A.ne h.rg.1) (SU_T hL k2 k3 es ed) hQ c1 c2 q1, ?_⟩
    refine (Os_su hT hl _ 2 le_rfl (by have := B.h3; omega) fun i hi hi' => ⟨A'.jj π d s rfl i hi hi', fun c hc => ?_⟩).2 _ hQ q2
    obtain ⟨y, x1, x2, x3, x4, x5, x6, x7⟩ := cf_ex (T := T) h hi hi' hc
    rw [x7]; exact (Rs_gt hL k2 (hI y (by omega) x2).1).2.1
  | _ => intro _ _ _ h; exact ⟨by rw [dat]; exact .zero, by rw [dat]; exact .zero⟩
end
end ROCF.Single
