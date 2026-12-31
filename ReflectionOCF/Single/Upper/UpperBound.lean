import ReflectionOCF.Single.LowerBound
import ReflectionOCF.Single.Upper.Models
import ReflectionOCF.Single.Upper.ConcreteFacts
import ReflectionOCF.Single.Upper.RelationsDefinable
import ReflectionOCF.Single.Upper.Segments
import ReflectionOCF.MainTheorem

/-!
# The upper bound for the limit of `C`

`level`: `KP + Π_{n+3}`-reflection proves transfinite induction along the countable values with terms of height `n`. `lim_le`: `lim T ≤ PTOω`. `limit_claim`: `lim T = PTOω`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt Dr Dc Is dc_is cH cH_inj uh_T dc_sm sm_iff SzR dc_sz sz_iff nxs nxs_add nx_dn)
open Lb (Hf Ef im1 im2 im3 Un)
open ROCF.Sw (Fms Fl imR)
open Fml
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {T : Ordinal.{0}} {n : ℕ}

theorem mk1 {r : Tt → Prop} (hr : Dc 1 fun v => r (v 0)) : ∃ φ : Fml 1, ∀ x, Sat Ef φ ![x] ↔ im1 cH r x := by
  obtain ⟨Q, h1, h2⟩ := hr
  obtain ⟨φ, hφ⟩ := (uh_T (0 : Fin 1)).and (h1.sb (Fin.cons 0 fun i => i))
  refine ⟨φ, fun x => (hφ _).trans ?_⟩
  constructor
  · rintro ⟨⟨t, ht⟩, h3⟩
    obtain rfl : x = cH t := ht
    exact ⟨t, rfl, (h2 (cH t) ![t]).1 ((iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 h3)⟩
  · rintro ⟨t, rfl, ht⟩
    exact ⟨⟨t, rfl⟩, (iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 ((h2 (cH t) ![t]).2 ht)⟩
theorem mk2 {r : Tt → Tt → Prop} (hr : Dc 2 fun v => r (v 0) (v 1)) : ∃ φ : Fml 2, ∀ x y, Sat Ef φ ![x, y] ↔ im2 cH r x y := by
  obtain ⟨Q, h1, h2⟩ := hr
  obtain ⟨φ, hφ⟩ := ((uh_T (0 : Fin 2)).and (uh_T 1)).and (h1.sb (Fin.cons 0 fun i => i))
  refine ⟨φ, fun x y => (hφ _).trans ?_⟩
  constructor
  · rintro ⟨⟨⟨t, ht⟩, ⟨u, hu⟩⟩, h3⟩
    obtain rfl : x = cH t := ht
    obtain rfl : y = cH u := hu
    exact ⟨t, u, rfl, rfl, (h2 (cH t) ![t, u]).1 ((iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 h3)⟩
  · rintro ⟨t, u, rfl, rfl, ht⟩
    exact ⟨⟨⟨t, rfl⟩, ⟨u, rfl⟩⟩, (iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 ((h2 (cH t) ![t, u]).2 ht)⟩
theorem mk3 {r : Tt → Tt → Tt → Prop} (hr : Dc 3 fun v => r (v 0) (v 1) (v 2)) : ∃ φ : Fml 3, ∀ x y z, Sat Ef φ ![x, y, z] ↔ im3 cH r x y z := by
  obtain ⟨Q, h1, h2⟩ := hr
  obtain ⟨φ, hφ⟩ := ((uh_T (0 : Fin 3)).and ((uh_T 1).and (uh_T 2))).and (h1.sb (Fin.cons 0 fun i => i))
  refine ⟨φ, fun x y z => (hφ _).trans ?_⟩
  constructor
  · rintro ⟨⟨⟨t, ht⟩, ⟨u, hu⟩, ⟨w, hw⟩⟩, h3⟩
    obtain rfl : x = cH t := ht
    obtain rfl : y = cH u := hu
    obtain rfl : z = cH w := hw
    exact ⟨t, u, w, rfl, rfl, rfl, (h2 (cH t) ![t, u, w]).1 ((iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 h3)⟩
  · rintro ⟨t, u, w, rfl, rfl, rfl, ht⟩
    exact ⟨⟨⟨t, rfl⟩, ⟨u, rfl⟩, ⟨w, rfl⟩⟩, (iff_of_eq (congrArg Q (by funext i; fin_cases i <;> rfl))).1 ((h2 (cH t) ![t, u, w]).2 ht)⟩
attribute [ext] ROCF.Sw.Rl
def Gr (x m : Tt) : Prop := ∃ k, SzR x m k
/-- **All relations are given by formulas.** -/
theorem fms_ex (hL : Large T) (n : ℕ) : ∃ F : Fms, (∀ x, F.TT Ef x ↔ im1 cH (fun _ => True) x) ∧ (∀ x m, F.GG Ef x m ↔ im2 cH Gr x m) ∧ F.RR Ef (cH oo) = imR cH (RC T n) := by
  obtain ⟨fT, hT⟩ := mk1 (r := fun _ => True) Dr.tr
  obtain ⟨Ob, hOb⟩ := mk1 (dc_Lg hL n)
  obtain ⟨V, hV⟩ := mk1 (dc_V n hL)
  obtain ⟨Tm, hTm⟩ := mk1 (dc_Tm n hL)
  obtain ⟨G, hG⟩ := mk2 (r := Gr) (by unfold Gr; have := dc_sz; dr [this])
  obtain ⟨flt, hlt⟩ := mk2 (dc_rlt hL n)
  obtain ⟨Bt, hBt⟩ := mk2 (dc_Bt n hL)
  obtain ⟨Bl, hBl⟩ := mk2 (dc_Bl n hL)
  obtain ⟨Ks, hKs⟩ := mk2 (dc_Ks n hL)
  obtain ⟨dg, hdg⟩ := mk2 (dc_dg n hL)
  obtain ⟨dl, hdl⟩ := mk2 (dc_dl n hL)
  obtain ⟨Co, hCo⟩ := mk2 (dc_Co n hL)
  obtain ⟨Rt, hRt⟩ := mk2 (dc_Rt n hL)
  obtain ⟨st, hst⟩ := mk2 (dc_st n hL)
  obtain ⟨Sm, hSm⟩ := mk2 (r := fun x y => x.sz < y.sz) (dc_sm.cg fun _ v => sm_iff)
  obtain ⟨Hs, hHs⟩ := mk2 (dc_Hs n hL)
  obtain ⟨Lx, hLx⟩ := mk2 (dc_Lx n hL)
  obtain ⟨Ky, hKy⟩ := mk2 (dc_Ky n hL)
  obtain ⟨Cf, hCf⟩ := mk2 dc_Cf
  obtain ⟨Lw, hLw⟩ := mk2 (dc_Lw n hL)
  obtain ⟨ll, hll⟩ := mk2 (dc_ll n hL)
  obtain ⟨Tg, hTg⟩ := mk2 dc_Tg
  obtain ⟨Cr, hCr⟩ := mk3 (dc_Cr n hL)
  obtain ⟨Sb, hSb⟩ := mk3 (dc_Sb n hL)
  obtain ⟨Sn, hSn⟩ := mk3 (dc_Sn n hL)
  obtain ⟨Mo, hMo⟩ := mk3 (dc_Mo n hL)
  choose Bd hBd using fun k => mk1 (dc_Bd n hL k)
  choose Lv hLv using fun k => mk1 (dc_Lv n hL k)
  choose Id hId using fun k => mk3 (dc_Id n hL k)
  choose Ci hCi using fun k => mk3 (dc_Ci n hL k)
  refine ⟨⟨fT, Ob, V, Tm, G, flt, Bt, Bl, Ks, dg, dl, Co, Rt, st, Sm, Hs, Lx, Ky, Cf, Lw, ll, Tg, Cr, Sb, Sn, Mo, Bd, Lv, Id, Ci⟩, hT, hG, ?_⟩
  ext
  · exact hOb _
  · exact hV _
  · exact hTm _
  · exact hlt _ _
  · exact hBt _ _
  · exact hBl _ _
  · exact hKs _ _
  · exact hdg _ _
  · exact hdl _ _
  · exact hCo _ _
  · exact hRt _ _
  · exact hst _ _
  · exact hSm _ _
  · exact hHs _ _
  · exact hLx _ _
  · exact hKy _ _
  · exact hCf _ _
  · exact hLw _ _
  · exact hll _ _
  · exact hTg _ _
  · exact hCr _ _ _
  · exact hSb _ _ _
  · exact hSn _ _ _
  · exact hMo _ _ _
  · exact hBd _ _
  · exact hLv _ _
  · exact hId _ _ _ _
  · exact hCi _ _ _ _
  · rfl

/-! ## One level -/
/-- `Ω = C(T, 0)`, where `T = T^1·1`. -/
def om : Tt := cons (ps (cons oo oo) (cons oo oo) oo) oo
theorem one_lg (hL : Large T) (n : ℕ) : Lg T n (cons oo oo) := (su_lg hL (b := oo) trivial trivial 1).1
theorem one_val (hL : Large T) : val T (cons oo oo) = 1 := by rw [val_succ hL]; exact Ordinal.succ_zero
theorem T_val (hL : Large T) : val T (ps (cons oo oo) (cons oo oo) oo) = T := by
  show T ^ val T (cons oo oo) * val T (cons oo oo) + 0 = T
  rw [one_val hL, opow_one, mul_one, add_zero]
theorem om_val (hL : Large T) : val T om = C T T 0 := by show C T (val T (ps _ _ oo)) 0 = _; rw [T_val hL]
theorem om_V2 (hL : Large T) (hn : 2 ≤ n) : Vt T n om := by
  have h1 := one_lg hL n
  have h2 : Lg T n (ps (cons oo oo) (cons oo oo) oo) := ⟨h1, h1, trivial, (fun h => by cases h), (fun h => by cases h), trivial, Tpos hL.one _⟩
  have h3 : T < twr T n := by
    refine lt_of_lt_of_le ?_ (twr_mono hL hn)
    show T < T ^ twr T 1
    rw [twr_one]
    exact (opow_one T).symm.trans_lt ((opow_lt_opow_iff_right hL.one).2 hL.one)
  exact ⟨⟨h2, trivial, trivial, by rw [T_val hL]; exact h3, (lst_iff hL (b := oo) h2 trivial trivial).2 (Or.inl rfl)⟩, _, _, rfl, fun h => by cases h⟩
/-- Values `< Ω` of height `n`. -/
abbrev Xn (T : Ordinal.{0}) (n : ℕ) : Type := {x : Tt // rTm T n x ∧ val T x < val T om}
def rn (T : Ordinal.{0}) (n : ℕ) (x y : Xn T n) : Prop := val T x.1 < val T y.1
theorem rn_wo (hL : Large T) (n : ℕ) : IsWellOrder (Xn T n) (rn T n) where
  trichotomous x y := (lt_trichotomy (val T x.1) (val T y.1)).imp_right (Or.imp_left fun h => Subtype.ext (val_inj hL x.2.1.1 y.2.1.1 h))
  trans x y z h h' := lt_trans (α := Ordinal) h h'
  wf := InvImage.wf (fun x : Xn T n => val T x.1) Ordinal.lt_wf
def LO (F : Fms) (N : Type) (E : N → N → Prop) (z : N) (lo : Fml 2) : Prop := ∀ x y, Sat E lo ![x, y] → (F.RR E z).lt x y ∧ (F.RR E z).Tm x ∧ (F.RR E z).Tm y
theorem un_LO (F : Fms) (lo : Fml 2) : Un 1 fun N E v => LO F N E (v 0) lo := by
  simp only [LO, Fms.RR]
  ug
/-- The data for one level. -/
theorem sent (hL : Large T) (hn : 2 ≤ n) : ∃ (A : Fml 0) (lo : Fml 2), SatIn HF A Fin.elim0 ∧ (∀ x y : Hf, Sat Ef lo ![x, y] ↔ ∃ a b : Xn T n, x = cH a.1 ∧ y = cH b.1 ∧ rn T n a b) ∧
    ∀ (M : Type) (E : M → M → Prop), ModelKPRef E (n + 3) → ∀ a, Sat (inner E a) A Fin.elim0 → TIat E a lo := by
  obtain ⟨F, hT, hG, hR⟩ := fms_ex hL n
  have hom : Lg T n om := (om_V2 hL hn).1
  obtain ⟨lo, hlo⟩ := mk2 (r := fun x y => rTm T n x ∧ rTm T n y ∧ rlt T n x y ∧ ∃ z, Is om z ∧ rlt T n y z)
    (by have d1 := dc_Tm n hL; have d2 := dc_rlt hL n; have d3 := dc_is om; dr [d1, d2, d3])
  have hlo' : ∀ x y : Hf, Sat Ef lo ![x, y] ↔ ∃ t u, x = cH t ∧ y = cH u ∧ rTm T n t ∧ rTm T n u ∧ val T t < val T u ∧ val T u < val T om := fun x y => (hlo x y).trans <| by
    refine exists_congr fun t => exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
    exact ⟨fun ⟨h, _, h3, h4⟩ => ⟨h.2.2, by rw [show _ = om from h3] at h4; exact h4.2.2⟩, fun ⟨h, h'⟩ => ⟨⟨h1.1, h2.1, h⟩, om, rfl, h2.1, hom, h'⟩⟩
  obtain ⟨A, hA⟩ := Un.ex (R := fun N' E _ x => Fl (F.TT E) (F.RR E x) n ∧ F.Wu E x ∧ LO F N' E x lo) (k := 0)
    (((ROCF.Sw.un_fl F n).and ((ROCF.Sw.un_wu F).and (un_LO F lo))).cg fun N' E v => Iff.rfl)
  refine ⟨A, lo, ?_, fun x y => ?_, fun M E H a hS s hs hsa => ?_⟩
  · have h1 : Sat Ef A Fin.elim0 := by
      rw [hA]
      refine ⟨cH oo, ?_, ?_, ?_⟩
      · rw [hR, show F.TT Ef = im1 cH (fun _ => True) from funext fun x => propext (hT x)]
        exact (fl_RC hL (by omega)).im fun x y h => cH_inj h
      · constructor
        · intro x hx
          obtain ⟨t, rfl, _⟩ := (hT x).1 hx
          exact ⟨cH (nxs t.sz oo), (hG _ _).2 ⟨t, _, rfl, rfl, oo, sz_iff.2 rfl⟩⟩
        · intro y x h m hm
          rw [hR] at h
          obtain ⟨u, t, rfl, rfl, h⟩ := h
          obtain ⟨t', m', e1, rfl, k, hk⟩ := (hG _ _).1 hm
          obtain rfl := cH_inj e1
          rw [sz_iff] at hk
          have h' : u.sz < t.sz := h
          have : t.sz = (u.sz + (t.sz - 1 - u.sz)) + 1 := by omega
          rw [this, nxs, nxs_add] at hk
          subst hk
          obtain ⟨w, w1, w2⟩ := nx_dn (nxs u.sz (nxs (t.sz - 1 - u.sz) k))
          exact ⟨_, w, w1, w2, (hG _ _).2 ⟨u, _, rfl, rfl, _, sz_iff.2 rfl⟩⟩
      · intro x y h
        obtain ⟨t, u, rfl, rfl, h1, h2, h3, h4⟩ := (hlo' _ _).1 h
        rw [hR]
        exact ⟨⟨t, u, rfl, rfl, h1.1, h2.1, h3⟩, ⟨t, rfl, h1⟩, u, rfl, h2⟩
    rw [Lb.sat_hf] at h1
    rwa [show (fun i => Hf.e ((Fin.elim0 : Fin 0 → Hf) i)) = Fin.elim0 from funext fun i => i.elim0] at h1
  · rw [hlo']
    constructor
    · rintro ⟨t, u, rfl, rfl, h1, h2, h3, h4⟩; exact ⟨⟨t, h1, h3.trans h4⟩, ⟨u, h2, h4⟩, rfl, rfl, h3⟩
    · rintro ⟨t, u, rfl, rfl, h⟩; exact ⟨t.1, u.1, rfl, rfl, t.2.1, u.2.1, h, u.2.2⟩
  · rw [hA] at hS
    obtain ⟨z, F1, W, U⟩ := hS
    exact ROCF.Sw.least_F H (by omega) F F1 W lo U s hs hsa
/-- **Each level**: `KP + Π_{n+3}`-reflection proves transfinite induction for countable values of height `n`. -/
theorem level (hL : Large T) (hn : 2 ≤ n) : haveI := rn_wo hL n; Ordinal.type (rn T n) ≤ PTO (n + 3) := by
  haveI := rn_wo hL n
  obtain ⟨A, lo, h1, h2, h3⟩ := sent hL hn
  have h0m : val T oo < val T om := (om_V2 hL hn).1.pos hL fun h => by cases h
  have hone := (su_lg hL (n := n) (b := oo) trivial trivial 1)
  have hv1 : val T (cons oo oo) = 1 := by rw [val_succ hL]; exact Ordinal.succ_zero
  let z : Xn T n := ⟨oo, ⟨trivial, trivial⟩, h0m⟩
  let o : Xn T n := ⟨cons oo oo, hone, by rw [hv1]; exact ((om_V2 hL hn).limit hL).one_lt⟩
  have hzo : rn T n z o := by show val T oo < val T (cons oo oo); rw [hv1]; exact zero_lt_one
  let c : Xn T n → HF := fun a => Hf.e (cH a.1)
  have c_inj : Function.Injective c := fun a b h => Subtype.ext (cH_inj (Hf.e.injective h))
  have hr : ∀ {x y : HF}, relHF lo x y ↔ ∃ a b, x = c a ∧ y = c b ∧ rn T n a b := by
    intro x y
    have e1 : relHF lo x y ↔ Sat Ef lo ![Hf.e.symm x, Hf.e.symm y] := by
      rw [Lb.sat_hf]
      refine iff_of_eq (congrArg (SatIn HF lo) ?_)
      funext i; fin_cases i
      · exact (Hf.e.apply_symm_apply x).symm
      · exact (Hf.e.apply_symm_apply y).symm
    rw [e1, h2]
    exact exists_congr fun a => exists_congr fun b => and_congr (Hf.e.symm_apply_eq) (and_congr_left' Hf.e.symm_apply_eq)
  have hf : ∀ {x : HF}, x ∈ Fld lo ↔ ∃ a, x = c a := by
    intro x
    constructor
    · rintro ⟨y, h | h⟩ <;> obtain ⟨a, b, h1, h2, _⟩ := hr.1 h
      exacts [⟨a, h1⟩, ⟨b, h2⟩]
    · rintro ⟨a, rfl⟩
      by_cases ha : a = z
      · subst ha; exact ⟨_, Or.inl (hr.2 ⟨_, _, rfl, rfl, hzo⟩)⟩
      · refine ⟨_, Or.inr (hr.2 ⟨z, a, rfl, rfl, ?_⟩)⟩
        exact a.2.1.1.pos hL fun h => ha (Subtype.ext h)
  let iso : rn T n ≃r relF lo := ⟨Equiv.ofBijective (fun a => ⟨c a, hf.2 ⟨a, rfl⟩⟩)
      ⟨fun a b h => c_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by obtain ⟨a, rfl⟩ := hf.1 hx; exact ⟨a, rfl⟩⟩, by
    intro a b
    refine hr.trans ⟨?_, fun h => ⟨a, b, rfl, rfl, h⟩⟩
    rintro ⟨a', b', h1, h2, h3⟩
    obtain rfl : a = a' := c_inj h1
    obtain rfl : b = b' := c_inj h2
    exact h3⟩
  haveI hw : IsWellOrder (Fld lo) (relF lo) := iso.symm.toRelEmbedding.isWellOrder
  exact le_PTO_of A h1 lo hw (fun M E H a _ hS => h3 M E H a hS) (Ordinal.lift_type_eq.{0, 1, 1}.2 ⟨iso⟩ |>.trans (Ordinal.lift_id'.{1, 1} _))
/-- Every value `< Ω` of height `n` is at most the order type of these values. -/
theorem le_type (hL : Large T) {u : Ordinal.{0}} (hu : Va T n u) (hΩ : u < C T T 0) : haveI := rn_wo hL n; u ≤ Ordinal.type (rn T n) := by
  haveI := rn_wo hL n
  haveI : IsWellOrder u.toType (· < ·) := isWellOrder_lt
  have h : ∀ a : u.toType, ∃ x : Xn T n, val T x.1 = typein (· < ·) a := by
    intro a
    have h1 : typein (· < ·) a < u := typein_lt_self a
    obtain ⟨t, h2, h3, h4⟩ := nogap hL hu hΩ h1
    exact ⟨⟨t, ⟨h2, h3⟩, by rw [h4, om_val hL]; exact h1.trans hΩ⟩, h4⟩
  choose f hf using h
  have := RelEmbedding.ordinal_type_le (r := ((· < ·) : u.toType → u.toType → Prop)) (s := rn T n)
    ⟨⟨f, fun a b h => by have := hf a; rw [h, hf b] at this; exact (typein_injective _ this).symm⟩, fun {a b} => by
      show val T (f a).1 < val T (f b).1 ↔ a < b
      rw [hf, hf]; exact typein_lt_typein _⟩
  rwa [type_toType] at this
end ROCF.Single.Ct
namespace ROCF.Single
variable {T : Ordinal.{0}}
/-- **The upper bound**: `lim T ≤ sup_n |KP + Π_n-reflection|`. -/
theorem lim_le_PTOω (hL : Large T) : lim T ≤ PTOω := by
  refine Ct.lim_seg hL fun n u hu hΩ => ?_
  have hu' := hu.mono hL (le_max_left n 2)
  have hΩ' : Order.succ u < C T T 0 := (C_T_rg hL hL.limit.pos).2.limit.succ_lt hΩ
  exact (Order.lt_succ u).trans_le ((Ct.le_type hL (hu'.suc hL) hΩ').trans ((Ct.level hL (le_max_right n 2)).trans (PTO_le_PTOω _)))
/-- **The limit theorem**: `lim T = sup_n |KP + Π_n-reflection|`. -/
theorem limit_claim (hL : Large T) : LimitClaim T := le_antisymm (lim_le_PTOω hL) (PTOω_le_lim hL)
end ROCF.Single
