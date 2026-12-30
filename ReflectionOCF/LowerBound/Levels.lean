import ReflectionOCF.LowerBound.Terms.AllDefinable
import ReflectionOCF.Properties.Values

/-!
# The lower bound for all `N ≥ 3`

`level`: `KP + Π_N`-reflection proves transfinite induction along the countable terms with stages `< ω^…^(K+1)`, for each height. `lower_own`: the limit of the
function is at most `PTO N`. `exact_own`: they are equal.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
open Lb (Hf Ef im1 im2 im3 I1 I2 I3 ef_ext Un In)
open Ln (Fms imR Fl)
open Fml
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

/-! ## The degree attached to successor cardinals -/
theorem ins_cm {p r z e : Tt} (h : InsR p r z) : e ∈ cmL z → e ∈ cmL p ∨ e ∈ cmL r := by
  induction h with
  | oo => intro h; rw [cmL, List.mem_append] at h; exact h
  | le _ => intro h; rw [cmL, List.mem_append] at h; exact h
  | gt _ _ ih =>
    intro h; rw [cmL, List.mem_append] at h
    rw [cmL, List.mem_append]
    rcases h with h | h
    exacts [Or.inr (Or.inl h), (ih h).imp_right Or.inr]
theorem rp_cm {x r : Tt} (h : RpR x r) : cmL r = [] := by
  induction h with
  | oo => rfl
  | sn _ ih => rw [cmL, ih]; rfl
theorem tc_cm {x z e : Tt} (h : TcR x z) : e ∈ cmL z → ∃ c, CfR x c ∧ e ∈ cmL c := by
  induction h with
  | oo => intro h; simp [KKT, cmL] at h
  | @sn x y c zx zy r z1 z h1 h2 h3 h4 h5 i1 i2 =>
    intro h
    have hr := rp_cm h3
    rcases ins_cm h5 h with h | h
    · simp only [labYT, ZT, KKT, cmL, hr, List.append_nil] at h
      obtain ⟨c', g1, g2⟩ := i2 h; exact ⟨c', .r g1, g2⟩
    · rcases ins_cm h4 h with h | h
      · simp only [labT, cmL, hr, List.append_nil] at h; exact ⟨c, .c, h⟩
      · obtain ⟨c', g1, g2⟩ := i1 h; exact ⟨c', .l g1, g2⟩
theorem ds_ex {n : ℕ} (hn : 2 * N + 6 ≤ n) : ∃ ds : TT B β, DS B n ds := by
  have h3 := B.h3
  obtain ⟨z1, z2, z3⟩ := ZT_ok (B := B) (β := β)
  have hD : Dt B β (ps oo oo (sg ZT)) := ⟨trivial, trivial, trivial, lg_one z1 z2, by rw [ev_sg, z3]⟩
  obtain ⟨z, t1, t2, t3, t4⟩ := tcR_ex hD
  obtain ⟨l1, l2, l3⟩ := labT_ok (j := 2) t3 t2 (by rw [t4]; exact tc_gt (Kpos B) _)
  let ν : ℕ → Deg := fun i => if i = 2 then .sn .nil .nil (Zz B.K) else .nil
  have e0 : dgv B (ps oo oo (sg ZT)) = .sn .nil .nil (Zz B.K) := by rw [dgv, ev_sg, z3]; rfl
  have hV : Vc B ν := by
    refine ⟨fun i hi hi' c hc => ?_, fun i hi => if_neg (by omega)⟩
    simp only [ν] at hc; split_ifs at hc
    · rcases hc with (hc | hc) | rfl; exacts [absurd hc id, absurd hc id, le_rfl]
    · exact absurd hc id
  have hc : Own.code N B.K ν = lab B.K 2 (tc B.K (.sn .nil .nil (Zz B.K))) := by
    have key : ∀ k, sqv B.K ν (k + 1) = lab B.K 2 (tc B.K (.sn .nil .nil (Zz B.K))) := by
      intro k
      induction k with
      | zero => rw [sqv, sqv, zero_nadd]; simp [ν]
      | succ k ih => rw [sqv, ih, if_pos (show ν (k + 1 + 2) = .nil from if_neg (by omega)), nadd_zero]
    unfold Own.code; rw [show N - 2 = (N - 3) + 1 by omega]; exact key _
  have e1 : ev B (sg (labT (rpT 2) z)) = Own.code N B.K ν := by rw [ev_sg, l3, t4, e0, hc]
  have e2 : nu B (sg (labT (rpT 2) z)) = ν := by unfold nu; rw [e1]; exact dc_code B hV
  refine ⟨⟨sg (labT (rpT 2) z), trivial, lg_one l1 l2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
    simp only [sg, labT, rpT, cmL, List.append_nil] at he
    obtain ⟨c, h1, h2⟩ := tc_cm t1 he
    rcases cfR_ps.1 h1 with rfl | h1 | h1
    · simp [sg, ZT, KKT, cmL] at h2
    · exact cfR_oo h1
    · exact cfR_oo h1
  · exact ⟨ν, hV, e1.symm⟩
  · rw [e2]; exact if_pos rfl
  · intro i hi; rw [e2]; exact if_neg hi
  · show ev B (sg (labT (rpT 2) z)) < _
    rw [e1]
    refine (code_tow (m := 2) (fun i hi hi' c hc => ?_) fun i hi hi' => ?_).trans_le (tow_le' (by omega))
    · simp only [ν] at hc; split_ifs at hc
      · rcases hc with (hc | hc) | rfl; exacts [absurd hc id, absurd hc id, Zz_tow]
      · exact absurd hc id
    · simp only [ν]; split_ifs
      · simp only [dp]; omega
      · simp only [dp]; omega

/-! ## Formulas -/
def cX (t : TT B β) : Hf := cH t.1
theorem cX_inj : Function.Injective (cX (B := B) (β := β)) := fun a b h => Subtype.ext (cH_inj h)
section
variable (hL : Dc 1 fun v => Lg B β (v 0))
include hL
theorem dcLo {k : ℕ} (i : Fin k) : Dr k fun _ v => (v i).isO ∧ Lg B β (v i) := (dc_isO.s1 i).and (Dc.s1 (R := Lg B β) hL i)
theorem mk1 {r : Tt → Prop} {P : TT B β → Prop} (hr : Dc 1 fun v => r (v 0)) (h : ∀ x : TT B β, P x ↔ r x.1) : ∃ φ : Fml 1, ∀ x, Sat Ef φ ![x] ↔ im1 cX P x := by
  obtain ⟨Q, h1, h2⟩ := (dcLo hL 0).and hr
  obtain ⟨φ, hφ⟩ := (uh_T (0 : Fin 1)).and (h1.sb (Fin.cons 0 fun i => i))
  refine ⟨φ, fun x => (hφ _).trans ?_⟩
  constructor
  · rintro ⟨⟨t, ht⟩, h3⟩
    obtain rfl : x = cH t := ht
    have := (h2 (cH t) ![t]).1 ((iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 h3)
    exact ⟨⟨t, this.1⟩, rfl, (h _).2 this.2⟩
  · rintro ⟨t, rfl, ht⟩
    exact ⟨⟨t.1, rfl⟩, (iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 ((h2 (cH t.1) ![t.1]).2 ⟨t.2, (h _).1 ht⟩)⟩
theorem mk2 {r : Tt → Tt → Prop} {P : TT B β → TT B β → Prop} (hr : Dc 2 fun v => r (v 0) (v 1)) (h : ∀ x y : TT B β, P x y ↔ r x.1 y.1) :
    ∃ φ : Fml 2, ∀ x y, Sat Ef φ ![x, y] ↔ im2 cX P x y := by
  obtain ⟨Q, h1, h2⟩ := ((dcLo hL 0).and (dcLo hL 1)).and hr
  obtain ⟨φ, hφ⟩ := ((uh_T (0 : Fin 2)).and (uh_T 1)).and (h1.sb (Fin.cons 0 fun i => i))
  refine ⟨φ, fun x y => (hφ _).trans ?_⟩
  constructor
  · rintro ⟨⟨⟨t, ht⟩, ⟨u, hu⟩⟩, h3⟩
    obtain rfl : x = cH t := ht
    obtain rfl : y = cH u := hu
    have := (h2 (cH t) ![t, u]).1 ((iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 h3)
    exact ⟨⟨t, this.1.1⟩, ⟨u, this.1.2⟩, rfl, rfl, (h _ _).2 this.2⟩
  · rintro ⟨t, u, rfl, rfl, ht⟩
    exact ⟨⟨⟨t.1, rfl⟩, ⟨u.1, rfl⟩⟩, (iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 ((h2 (cH t.1) ![t.1, u.1]).2 ⟨⟨t.2, u.2⟩, (h _ _).1 ht⟩)⟩
theorem mk3 {r : Tt → Tt → Tt → Prop} {P : TT B β → TT B β → TT B β → Prop} (hr : Dc 3 fun v => r (v 0) (v 1) (v 2)) (h : ∀ x y z : TT B β, P x y z ↔ r x.1 y.1 z.1) :
    ∃ φ : Fml 3, ∀ x y z, Sat Ef φ ![x, y, z] ↔ im3 cX P x y z := by
  obtain ⟨Q, h1, h2⟩ := ((dcLo hL 0).and ((dcLo hL 1).and (dcLo hL 2))).and hr
  obtain ⟨φ, hφ⟩ := ((uh_T (0 : Fin 3)).and ((uh_T 1).and (uh_T 2))).and (h1.sb (Fin.cons 0 fun i => i))
  refine ⟨φ, fun x y z => (hφ _).trans ?_⟩
  constructor
  · rintro ⟨⟨⟨t, ht⟩, ⟨u, hu⟩, ⟨w, hw⟩⟩, h3⟩
    obtain rfl : x = cH t := ht
    obtain rfl : y = cH u := hu
    obtain rfl : z = cH w := hw
    have := (h2 (cH t) ![t, u, w]).1 ((iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 h3)
    exact ⟨⟨t, this.1.1⟩, ⟨u, this.1.2.1⟩, ⟨w, this.1.2.2⟩, rfl, rfl, rfl, (h _ _ _).2 this.2⟩
  · rintro ⟨t, u, w, rfl, rfl, rfl, ht⟩
    exact ⟨⟨⟨t.1, rfl⟩, ⟨u.1, rfl⟩, ⟨w.1, rfl⟩⟩, (iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 ((h2 (cH t.1) ![t.1, u.1, w.1]).2 ⟨⟨t.2, u.2, w.2⟩, (h _ _ _).1 ht⟩)⟩
end
attribute [ext] Ln.Rl
def Gr (x m : Tt) : Prop := (x.isO ∧ Lg B β x) ∧ ∃ k, SzR x m k
theorem tow_ex {n0 : ℕ} (h0 : 1 ≤ n0) (k : ℕ) : Val B (tow B n0) (tow B k) :=
  den_hull (s0 := Own.st (tow B n0) 0) (X := Iio 0) (fun x hx => absurd hx (Ordinal.not_lt_zero _)) (fun b e h => (Own.st_lt.1 h).elim id fun h => absurd h.2 (Ordinal.not_lt_zero _)) (tow_mem B (tow_pos B) k)
/-- **All relations are given by formulas.** -/
theorem fms_ex {n0 n : ℕ} (h0 : 1 ≤ n0) (ds : TT B (tow B n0)) : ∃ F : Fms, (∀ x, F.TT Ef x ↔ im1 cX (fun _ : TT B (tow B n0) => True) x) ∧
    (∀ x m, F.GG Ef x m ↔ ∃ t u, x = cH t ∧ m = cH u ∧ Gr (B := B) (β := tow B n0) t u) ∧ F.RR n Ef (cX (RT n ds).kk) (cX (RT n ds).z0) = imR cX (RT n ds) := by
  -- legality
  have hL : Dc 1 fun v => Lg B (tow B n0) (v 0) := by
    obtain ⟨b, b1, b2, b3⟩ := tow_ex (B := B) h0 n0
    exact dc_Lg b1 b2 b3 le_rfl
  obtain ⟨fT, hT⟩ := mk1 hL (P := fun _ => True) (r := fun _ => True) Dr.tr fun _ => Iff.rfl
  obtain ⟨V, hV⟩ := mk1 hL (P := (RT n ds).V) dc_rV fun _ => i_V
  obtain ⟨Nx, hNx⟩ := mk1 hL (P := (RT n ds).Nx) dc_rNx fun _ => i_Nx
  obtain ⟨flt, hlt⟩ := mk2 hL (P := (RT n ds).lt) dc_lt fun _ _ => i_lt
  obtain ⟨Bt, hBt⟩ := mk2 hL (P := (RT n ds).Bt) dc_rBt fun _ _ => i_Bt
  obtain ⟨Bl, hBl⟩ := mk2 hL (P := (RT n ds).Bl) dc_rBl fun _ _ => i_Bl
  obtain ⟨dg, hdg⟩ := mk2 hL (P := (RT n ds).dg) (dc_rdg ds.1) fun _ _ => i_dg
  obtain ⟨Cm, hCm⟩ := mk2 hL (P := (RT n ds).Cm) dc_rCm fun _ _ => i_Cm
  obtain ⟨ar, har⟩ := mk2 hL (P := (RT n ds).ar) dc_rar fun _ _ => i_ar
  obtain ⟨Sc, hSc⟩ := mk2 hL (P := (RT n ds).Sc) dc_rSc fun _ _ => i_Sc
  obtain ⟨st, hst⟩ := mk2 hL (P := (RT n ds).st) dc_rst fun _ _ => i_st
  obtain ⟨LE, hLE⟩ := mk2 hL (P := (RT n ds).LE) dc_rLE fun _ _ => i_LE
  obtain ⟨Sm, hSm⟩ := mk2 hL (P := (RT n ds).Sm) dc_sm fun _ _ => i_Sm
  obtain ⟨ix, hix⟩ := mk2 hL (P := (RT n ds).ix) dc_rix fun _ _ => i_ix
  obtain ⟨Hs, hHs⟩ := mk2 hL (P := (RT n ds).Hs) dc_rHs fun _ _ => i_Hs
  obtain ⟨Ky, hKy⟩ := mk2 hL (P := (RT n ds).Ky) dc_rKy fun _ _ => i_Ky
  obtain ⟨Cf, hCf⟩ := mk2 hL (P := (RT n ds).Cf) dc_rCf fun _ _ => i_Cf
  obtain ⟨Lw, hLw⟩ := mk2 hL (P := (RT n ds).Lw) dc_rLw fun _ _ => i_Lw
  obtain ⟨ll, hll⟩ := mk2 hL (P := (RT n ds).ll) dc_rll fun _ _ => i_ll
  obtain ⟨Tp, hTp⟩ := mk2 hL (P := (RT n ds).Tp) dc_rTp fun _ _ => i_Tp
  obtain ⟨Cr, hCr⟩ := mk3 hL (P := (RT n ds).Cr) dc_rCr fun _ _ _ => i_Cr
  obtain ⟨Sn, hSn⟩ := mk3 hL (P := (RT n ds).Sn) dc_rSn fun _ _ _ => i_Sn
  obtain ⟨Sb, hSb⟩ := mk3 hL (P := (RT n ds).Sb) dc_rSb fun _ _ _ => i_Sb
  obtain ⟨Up, hUp⟩ := mk3 hL (P := (RT n ds).Up) dc_rUp fun _ _ _ => i_Up
  have h1 : ∀ k, ∃ φ : Fml 1, ∀ x, Sat Ef φ ![x] ↔ im1 cX ((RT n ds).Bd k) x := by
    intro k
    obtain ⟨t, t1, t2, t3⟩ := tow_ex (B := B) h0 k
    have hr : Dc 1 fun v => k ≤ n ∧ ∃ z, Is t z ∧ Lt' (v 0) z := (Dr.ct _).and (Dr.ex ((Dc.s1 (R := Is t) (dc_is t) _).and (Dc.s2 dc_lt _ _)))
    refine mk1 hL (r := fun x => k ≤ n ∧ ∃ z, Is t z ∧ Lt' x z) hr fun x => and_congr_right fun _ => ?_
    simp only [Is, exists_eq_left]
    rw [lt_ok x.2.2 t2 (Or.inl ⟨x.2.1, t1⟩), t3]
  choose Bd hBd using h1
  have h2 : ∀ k, ∃ φ : Fml 1, ∀ x, Sat Ef φ ![x] ↔ im1 cX ((RT n ds).Lv k) x := fun k => mk1 hL (dc_rLv k) fun x => i_lv
  choose Lv hLv using h2
  obtain ⟨G, hG⟩ : ∃ φ : Fml 2, ∀ x m, Sat Ef φ ![x, m] ↔ ∃ t u, x = cH t ∧ m = cH u ∧ Gr (B := B) (β := tow B n0) t u := by
    have hr : Dc 2 fun v => Gr (B := B) (β := tow B n0) (v 0) (v 1) := by
      unfold Gr; exact (dcLo hL 0).and (Dr.ex (Dc.s3 dc_sz _ _ _))
    obtain ⟨Q, q1, q2⟩ := hr
    obtain ⟨φ, hφ⟩ := ((uh_T (0 : Fin 2)).and (uh_T 1)).and (q1.sb (Fin.cons 0 fun i => i))
    refine ⟨φ, fun x y => (hφ _).trans ?_⟩
    constructor
    · rintro ⟨⟨⟨t, ht⟩, ⟨u, hu⟩⟩, h3⟩
      obtain rfl : x = cH t := ht
      obtain rfl : y = cH u := hu
      exact ⟨t, u, rfl, rfl, (q2 (cH t) ![t, u]).1 ((iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 h3)⟩
    · rintro ⟨t, u, rfl, rfl, ht⟩
      exact ⟨⟨⟨t, rfl⟩, ⟨u, rfl⟩⟩, (iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 ((q2 (cH t) ![t, u]).2 ht)⟩
  refine ⟨⟨fT, V, Nx, G, flt, Bt, Bl, dg, Cm, ar, Sc, st, LE, Sm, ix, Hs, Ky, Cf, Lw, ll, Tp, Cr, Sn, Sb, Up, Bd, Lv⟩, hT, hG, ?_⟩
  refine Ln.Rl.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl
  · exact funext fun x => propext (hV x)
  · exact funext fun x => propext (hNx x)
  · exact funext₂ fun x y => propext (hlt x y)
  · exact funext₂ fun x y => propext (hBt x y)
  · exact funext₂ fun x y => propext (hBl x y)
  · exact funext₂ fun x y => propext (hdg x y)
  · exact funext₂ fun x y => propext (hCm x y)
  · exact funext₂ fun x y => propext (har x y)
  · exact funext₂ fun x y => propext (hSc x y)
  · exact funext₂ fun x y => propext (hst x y)
  · exact funext₂ fun x y => propext (hLE x y)
  · exact funext₂ fun x y => propext (hSm x y)
  · exact funext₂ fun x y => propext (hix x y)
  · exact funext₂ fun x y => propext (hHs x y)
  · exact funext₂ fun x y => propext (hKy x y)
  · exact funext₂ fun x y => propext (hCf x y)
  · exact funext₂ fun x y => propext (hLw x y)
  · exact funext₂ fun x y => propext (hll x y)
  · exact funext₂ fun x y => propext (hTp x y)
  · exact funext₃ fun x y z => propext (hCr x y z)
  · exact funext₃ fun x y z => propext (hSn x y z)
  · exact funext₃ fun x y z => propext (hSb x y z)
  · exact funext₃ fun x y z => propext (hUp x y z)
  · refine funext₂ fun k x => propext ((and_congr_right fun _ => hBd k x).trans ⟨fun h => h.2, ?_⟩)
    rintro ⟨t, e, h⟩; exact ⟨h.1, t, e, h⟩
  · exact funext₂ fun k x => propext (hLv k x)
end ROCF.Nt
end
