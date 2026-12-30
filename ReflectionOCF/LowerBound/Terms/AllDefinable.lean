import ReflectionOCF.LowerBound.Terms.RelationsDefinable

/-!
# The structure of terms is given by formulas over `V_ω`
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
open Lb (Hf Ef im1 im2 im3)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

section raw
/-- `x` is a single collapse `p`. -/
def Sg1 (x p : Tt) : Prop := x = cons p oo ∧ p.isC
theorem dc_sg1 : Dc 2 fun v => Sg1 (v 0) (v 1) := by unfold Sg1; repeat' first | exact Dr.sgl _ _ | exact dc_isC.s1 _ | dr1
def rV (x : Tt) : Prop := ∃ p, Sg1 x p
def rNx (x : Tt) : Prop := ∃ q m, x = cons q oo ∧ q = nx m
def rBt (t s : Tt) : Prop := ∃ p q, Sg1 t p ∧ Sg1 s q ∧ Lt' s t ∧ ∀ π d a, q = ps π d a → Lt' p π
def rBl (t η : Tt) : Prop := ∃ p q, t = cons p oo ∧ η = cons q oo ∧ AnR p q
def rdg (ds t d : Tt) : Prop := (∃ q π a, t = cons q oo ∧ q = ps π d a) ∨ (rNx t ∧ Is ds d)
def rCm (x d : Tt) : Prop := ∃ q, CmR x q ∧ d = cons q oo
def rar (t d : Tt) : Prop := ∃ p q, t = cons p oo ∧ ArR p q ∧ d = cons q oo
def rSc (t d : Tt) : Prop := ∃ p π e a q, t = cons p oo ∧ p = ps π e a ∧ (SbR p π q ∨ SbR p e q ∨ SbR p a q) ∧ d = cons q oo
def rst (t a : Tt) : Prop := ∃ q π d, t = cons q oo ∧ q = ps π d a
def rLE (x e : Tt) : Prop := ∀ q, MeR q x → ∀ e', ExR q e' → ¬ Lt' e e'
def rix (t π : Tt) : Prop := ∃ q p d a, t = cons q oo ∧ q = ps p d a ∧ π = cons p oo
def rHs (θ c : Tt) : Prop := ∃ p, Sg1 θ p ∧ ∀ q, SbR p c q → ∀ π d a, q = ps π d a → Lt' a c
def rCr (θ c d : Tt) : Prop := ∃ p, Sg1 θ p ∧ ∃ q, CrR p c q ∧ d = cons q oo
def rSb (θ c d : Tt) : Prop := ∃ p, Sg1 θ p ∧ ∃ q, SbR p c q ∧ d = cons q oo
def rSn (y e z : Tt) : Prop := ∃ q, SnR q y z ∧ ExR q e
theorem dc_rV : Dc 1 fun v => rV (v 0) := by unfold rV; dr [dc_sg1]
theorem dc_rNx : Dc 1 fun v => rNx (v 0) := by unfold rNx; repeat' first | exact Dr.sgl _ _ | dr1
theorem dc_rBt : Dc 2 fun v => rBt (v 0) (v 1) := by unfold rBt; dr [dc_sg1, dc_lt]
theorem dc_rBl : Dc 2 fun v => rBl (v 0) (v 1) := by unfold rBl; repeat' first | exact Dr.sgl _ _ | dt dc_an | dr1
theorem dc_rdg (ds : Tt) : Dc 2 fun v => rdg ds (v 0) (v 1) := by unfold rdg; repeat' first | exact Dr.sgl _ _ | exact Dc.s1 (R := Is ds) (dc_is ds) _ | dt dc_rNx | dr1
theorem dc_rCm : Dc 2 fun v => rCm (v 0) (v 1) := by unfold rCm; repeat' first | exact Dr.sgl _ _ | dt dc_cm | dr1
theorem dc_rar : Dc 2 fun v => rar (v 0) (v 1) := by unfold rar; repeat' first | exact Dr.sgl _ _ | dt dc_ar | dr1
theorem dc_rSc : Dc 2 fun v => rSc (v 0) (v 1) := by unfold rSc; repeat' first | exact Dr.sgl _ _ | dt dc_sbR | dr1
theorem dc_rst : Dc 2 fun v => rst (v 0) (v 1) := by unfold rst; repeat' first | exact Dr.sgl _ _ | dr1
theorem dc_rLE : Dc 2 fun v => rLE (v 0) (v 1) := by unfold rLE; dr [dc_me, dc_ex, dc_lt]
theorem dc_rix : Dc 2 fun v => rix (v 0) (v 1) := by unfold rix; repeat' first | exact Dr.sgl _ _ | dr1
theorem dc_rHs : Dc 2 fun v => rHs (v 0) (v 1) := by unfold rHs; dr [dc_sg1, dc_sbR, dc_lt]
theorem dc_rCr : Dc 3 fun v => rCr (v 0) (v 1) (v 2) := by unfold rCr; repeat' first | exact Dr.sgl _ _ | dt dc_sg1 | dt dc_crR | dr1
theorem dc_rSb : Dc 3 fun v => rSb (v 0) (v 1) (v 2) := by unfold rSb; repeat' first | exact Dr.sgl _ _ | dt dc_sg1 | dt dc_sbR | dr1
theorem dc_rSn : Dc 3 fun v => rSn (v 0) (v 1) (v 2) := by unfold rSn; dr [dc_sn, dc_ex]
end raw
section
variable (N : ℕ)
def rLv (j : ℕ) (k : Tt) : Prop := j + 2 < N ∧ ∃ ξ, ¬ ξ = oo ∧ KtR (j + 2) k ξ
def rll (i k : Tt) : Prop := ∃ j, j < N ∧ ∃ j', j' < N ∧ (j < j' ∧ rLv N j i ∧ rLv N j' k)
def rKy (d k : Tt) : Prop := (∃ ζ, VS N ζ d) ∧ ∃ q, MeR q d ∧ k = cons q oo
def rCf (d c : Tt) : Prop := ∃ ζ, VS N ζ d ∧ CfR ζ c
def Ze (ζ : Tt) (j : ℕ) : Prop := ∃ o, o = oo ∧ o = cp N ζ j
def rLw (d k : Tt) : Prop := ∃ ζ, VS N ζ d ∧ ∃ j, j < N ∧ (2 ≤ j ∧ ∃ ξ, ¬ ξ = oo ∧ KtR j k ξ ∧ (LtR N ζ N j ξ ∨ ∀ i, i < N → (j ≤ i → Ze N ζ i)))
def ZcR (c : Tt) : Prop := ∀ z, z = cons ZT oo → ¬ Lt' c z
def rTp (c k : Tt) : Prop := ZcR c ∧ ∃ o ξ, o = oo ∧ ξ = ps o o c ∧ KtR (N - 1) k ξ
def rUp (m c k : Tt) : Prop := ∃ μ, VS N μ m ∧ ZcR c ∧ ∃ j, j < N ∧ ((2 ≤ j ∧ j + 1 < N) ∧ ¬ Ze N μ (j + 1) ∧ (∀ i, i < N → (j + 1 < i → Ze N μ i)) ∧
  ∃ x y ξ, x = cp N μ j ∧ y = cp N μ (j + 1) ∧ ξ = ps x y c ∧ KtR j k ξ)
variable {N}
theorem dc_rLv (j : ℕ) : Dc 1 fun v => rLv N j (v 0) := by unfold rLv; repeat' first | exact Dc.s2 (R := KtR (j + 2)) (dc_KtR _) _ _ | dr1
theorem dc_rll : Dc 2 fun v => rll N (v 0) (v 1) := by
  unfold rll
  exact Dr.exN N fun j => Dr.exN N fun j' => (Dr.ct _).and ((Dc.s1 (R := rLv N j) (dc_rLv j) _).and (Dc.s1 (R := rLv N j') (dc_rLv j') _))
theorem dc_rKy : Dc 2 fun v => rKy N (v 0) (v 1) := by unfold rKy; repeat' first | exact Dr.sgl _ _ | exact Dc.s2 (R := VS N) dc_VS _ _ | dt dc_me | dr1
theorem dc_rCf : Dc 2 fun v => rCf N (v 0) (v 1) := by unfold rCf; repeat' first | exact Dc.s2 (R := VS N) dc_VS _ _ | dt dc_cf | dr1
theorem dc_Ze (j : ℕ) : Dc 1 fun v => Ze N (v 0) j := by unfold Ze; repeat' first | exact Dr.cp _ _ _ | dr1
theorem dc_ZcR : Dc 1 fun v => ZcR (v 0) := by unfold ZcR; repeat' first | exact Dr.con _ _ | dt dc_lt | dr1
theorem dc_rLw : Dc 2 fun v => rLw N (v 0) (v 1) := by
  unfold rLw
  refine Dr.ex ((Dc.s2 (R := VS N) dc_VS _ _).and (Dr.exN N fun j => (Dr.ct _).and (Dr.ex (Dr.and (Dr.not (Dr.oo _)) ((Dc.s2 (R := KtR j) (dc_KtR _) _ _).and (Dr.or ?_ (Dr.alN N fun i => Dr.imc _ ?_)))))))
  · exact Dc.s2 (R := fun a b => LtR N a N j b) (dc_LtR N j) _ _
  · exact Dc.s1 (R := fun a => Ze N a i) (dc_Ze i) _
theorem dc_rTp : Dc 2 fun v => rTp N (v 0) (v 1) := by unfold rTp; repeat' first | exact Dc.s2 (R := KtR (N - 1)) (dc_KtR _) _ _ | dt dc_ZcR | dr1
theorem dc_rUp : Dc 3 fun v => rUp N (v 0) (v 1) (v 2) := by
  unfold rUp
  refine Dr.ex ((Dc.s2 (R := VS N) dc_VS _ _).and ((Dc.s1 dc_ZcR _).and (Dr.exN N fun j => (Dr.ct _).and (Dr.and (Dr.not ?_) (Dr.and (Dr.alN N fun i => Dr.imc _ ?_) ?_)))))
  · exact Dc.s1 (R := fun a => Ze N a (j + 1)) (dc_Ze _) _
  · exact Dc.s1 (R := fun a => Ze N a i) (dc_Ze i) _
  · repeat' first | exact Dr.cp _ _ _ | exact Dc.s2 (R := KtR j) (dc_KtR _) _ _ | dr1
end

/-! ## Agreement on legal terms -/
section
variable {x y z : TT B β}
theorem i_lt : ev B x.1 < ev B y.1 ↔ Lt' x.1 y.1 := (lt_ok x.2.2 y.2.2 (Or.inl ⟨x.2.1, y.2.1⟩)).symm
theorem sg1_iff {t p : Tt} : Sg1 t p ↔ t = sg p ∧ p.isC := Iff.rfl
theorem i_V : (∃ q, x.1 = sg q ∧ q.isC) ↔ rV x.1 := Iff.rfl
theorem i_Nx : (∃ m, x.1 = sg (nx m)) ↔ rNx x.1 := ⟨fun ⟨m, h⟩ => ⟨_, m, h, rfl⟩, fun ⟨_, m, h, e⟩ => ⟨m, e ▸ h⟩⟩
variable {n : ℕ} {ds : TT B β}
theorem i_Bt : (RT n ds).Bt x y ↔ rBt x.1 y.1 := by
  constructor
  · rintro ⟨⟨⟨p, e1, h1⟩, ⟨q, e2, h2⟩⟩, h3, h4⟩
    refine ⟨p, q, ⟨e1, h1⟩, ⟨e2, h2⟩, i_lt.1 h3, ?_⟩
    rintro π d a rfl
    have h := lg_ps.1 (tT e2)
    refine (lt_ok (tT e1) h.pL (Or.inr ⟨h1.isP, h.pP⟩)).2 ?_
    rw [← tE e1]; exact h4 π d a e2
  · rintro ⟨p, q, ⟨e1, h1⟩, ⟨e2, h2⟩, h3, h4⟩
    refine ⟨⟨⟨p, e1, h1⟩, ⟨q, e2, h2⟩⟩, i_lt.2 h3, fun π d a e => ?_⟩
    obtain rfl := sg_inj (e2.symm.trans e)
    have h := lg_ps.1 (tT e2)
    rw [tE e1]; exact (lt_ok (tT e1) h.pL (Or.inr ⟨h1.isP, h.pP⟩)).1 (h4 _ _ _ rfl)
theorem i_Bl : (RT n ds).Bl x y ↔ rBl x.1 y.1 := exists_congr fun p => exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => an_iff.symm
theorem i_dg : (RT n ds).dg x y ↔ rdg ds.1 x.1 y.1 := by
  refine or_congr ⟨fun ⟨π, a, h⟩ => ⟨_, π, a, h, rfl⟩, fun ⟨_, π, a, h, e⟩ => ⟨π, a, e ▸ h⟩⟩ (and_congr i_Nx ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
theorem i_Cm : (RT n ds).Cm x y ↔ rCm x.1 y.1 := exists_congr fun q => and_congr_left fun _ => cm_iff.symm
theorem i_ar : (RT n ds).ar x y ↔ rar x.1 y.1 := by
  constructor
  · rintro ⟨p, h1, q, h2, h3⟩; exact ⟨p, q, h1, ar_iff.2 h2, h3⟩
  · rintro ⟨p, q, h1, h2, h3⟩; exact ⟨p, h1, q, ar_iff.1 h2, h3⟩
theorem i_Sc : (RT n ds).Sc x y ↔ rSc x.1 y.1 := by
  have key : ∀ {π e a q}, x.1 = sg (ps π e a) → ((q ∈ sbL B (ev B x.1) π ∨ q ∈ sbL B (ev B x.1) e ∨ q ∈ sbL B (ev B x.1) a) ↔ (SbR (ps π e a) π q ∨ SbR (ps π e a) e q ∨ SbR (ps π e a) a q)) := by
    intro π e a q h1
    have hL := tT h1
    have h := lg_ps.1 hL
    rw [sbR_iff (t := ps π e a) trivial hL h.pL, sbR_iff (t := ps π e a) trivial hL h.dL, sbR_iff (t := ps π e a) trivial hL h.sL, tE h1]
  constructor
  · rintro ⟨π, e, a, h1, q, h2, h3⟩; exact ⟨_, π, e, a, q, h1, rfl, (key h1).1 h2, h3⟩
  · rintro ⟨_, π, e, a, q, h1, rfl, h2, h3⟩; exact ⟨π, e, a, h1, q, (key h1).2 h2, h3⟩
theorem i_st : (RT n ds).st x y ↔ rst x.1 y.1 := ⟨fun ⟨π, d, h⟩ => ⟨_, π, d, h, rfl⟩, fun ⟨_, π, d, h, e⟩ => ⟨π, d, e ▸ h⟩⟩
theorem i_LE : (RT n ds).LE x y ↔ rLE x.1 y.1 := by
  have key : ∀ q, Mem q x.1 → (ev B (ex q) ≤ ev B y.1 ↔ ¬ Lt' y.1 (ex q)) := fun q hq => by
    obtain ⟨h1, h2⟩ := Mem.lg x.2.2 hq
    obtain ⟨h3, h4⟩ := ex_L h1 h2
    rw [lt_ok y.2.2 h4 (Or.inl ⟨y.2.1, h3⟩), not_lt]
  constructor
  · intro h q hq e' he
    rw [exR_iff] at he; subst he
    exact (key q (me_iff.1 hq)).1 (h q (me_iff.1 hq))
  · exact fun h q hq => (key q hq).2 (h q (me_iff.2 hq) _ (exR_iff.2 rfl))
theorem i_Sm : (RT n ds).Sm x y ↔ SmR x.1 y.1 := sm_iff.symm
theorem i_ix : (RT n ds).ix x y ↔ rix x.1 y.1 := ⟨fun ⟨p, d, a, h, h1⟩ => ⟨_, p, d, a, h, rfl, h1⟩, fun ⟨_, p, d, a, h, e, h1⟩ => ⟨p, d, a, e ▸ h, h1⟩⟩
theorem i_Hs : (RT n ds).Hs x y ↔ rHs x.1 y.1 := by
  have key : ∀ {p q : Tt}, x.1 = sg p → p.isC → (SbR p y.1 q ↔ q ∈ sbL B (ev B x.1) y.1) := fun {p q} h1 h2 => by rw [sbR_iff h2.isP (tT h1) y.2.2, tE h1]
  constructor
  · rintro ⟨⟨p, h1, h2⟩, h3⟩
    refine ⟨p, ⟨h1, h2⟩, ?_⟩
    rintro _ h4 π d a rfl
    have h5 := (key h1 h2).1 h4
    have h6 := lg_ps.1 (sbL_L y.2.2 h5).2.1
    exact (lt_ok h6.sL y.2.2 (Or.inl ⟨h6.sO, y.2.1⟩)).2 (h3 _ _ _ h5)
  · rintro ⟨p, ⟨h1, h2⟩, h3⟩
    refine ⟨⟨p, h1, h2⟩, fun π d a h5 => ?_⟩
    have h6 := lg_ps.1 (sbL_L y.2.2 h5).2.1
    exact (lt_ok h6.sL y.2.2 (Or.inl ⟨h6.sO, y.2.1⟩)).1 (h3 _ ((key h1 h2).2 h5) _ _ _ rfl)
theorem i_Cr : (RT n ds).Cr x y z ↔ rCr x.1 y.1 z.1 := by
  constructor
  · rintro ⟨⟨p, h1, h2⟩, q, h3, h4⟩; exact ⟨p, ⟨h1, h2⟩, q, (crR_iff h2.isP (tT h1) y.2.2).2 (tE h1 ▸ h3), h4⟩
  · rintro ⟨p, ⟨h1, h2⟩, q, h3, h4⟩; exact ⟨⟨p, h1, h2⟩, q, by rw [tE h1]; exact (crR_iff h2.isP (tT h1) y.2.2).1 h3, h4⟩
theorem i_Sb : (RT n ds).Sb x y z ↔ rSb x.1 y.1 z.1 := by
  constructor
  · rintro ⟨⟨p, h1, h2⟩, q, h3, h4⟩; exact ⟨p, ⟨h1, h2⟩, q, (sbR_iff h2.isP (tT h1) y.2.2).2 (tE h1 ▸ h3), h4⟩
  · rintro ⟨p, ⟨h1, h2⟩, q, h3, h4⟩; exact ⟨⟨p, h1, h2⟩, q, by rw [tE h1]; exact (sbR_iff h2.isP (tT h1) y.2.2).1 h3, h4⟩
theorem i_Sn : (RT n ds).Sn x y z ↔ rSn x.1 y.1 z.1 := exists_congr fun q => and_congr (sn_iff x.2.1 x.2.2).symm exR_iff.symm
theorem i_lv {j : ℕ} {k : TT B β} : lvR B j k.1 ↔ rLv N j k.1 := by
  refine and_congr_right fun hj => ?_
  constructor
  · rintro ⟨ξ', h1, h2⟩
    obtain ⟨ξ, h3, rfl, h4⟩ := ktR_ex k.2.1 k.2.2 h2
    exact ⟨ξ, fun h => h1 ((dgv_nil h3).2 h), h4⟩
  · rintro ⟨ξ, h1, h2⟩
    obtain ⟨h3, h4⟩ := ktR_ok h2 k.2.2
    exact ⟨_, fun h => h1 ((dgv_nil h3).1 h), h4⟩
theorem i_ll : (RT n ds).ll x y ↔ rll N x.1 y.1 := by
  constructor
  · rintro ⟨j, j', h1, h2, h3⟩
    have a := h2.1; have b := h3.1
    exact ⟨j, by omega, j', by omega, h1, i_lv.1 h2, i_lv.1 h3⟩
  · rintro ⟨j, _, j', _, h1, h2, h3⟩; exact ⟨j, j', h1, i_lv.2 h2, i_lv.2 h3⟩
theorem i_vq : Vq B (ev B x.1) ↔ ∃ ζ, VS N ζ x.1 := ⟨vs_ex x.2.1 x.2.2, fun ⟨ζ, h⟩ => (vs_ok h x.2.2).1⟩
theorem i_Ky : (RT n ds).Ky x y ↔ rKy N x.1 y.1 := and_congr i_vq (exists_congr fun q => and_congr_left fun _ => me_iff.symm)
theorem i_Cf : (RT n ds).Cf x y ↔ rCf N x.1 y.1 := by
  constructor
  · rintro ⟨h1, i, hi, hi', h2⟩
    obtain ⟨ζ, hζ⟩ := i_vq.1 h1
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok hζ x.2.2
    rw [v3] at h2
    obtain ⟨e, he, h3⟩ := (cf_dgv (v2 i) _).1 h2
    have h5 := (sq_cf hζ.1).2 ⟨i, he⟩
    obtain ⟨g1, g2, _⟩ := v4 e h5
    obtain rfl := ev_inj g2 y.2.2 g1 y.2.1 h3
    exact ⟨ζ, hζ, h5⟩
  · rintro ⟨ζ, hζ, h⟩
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok hζ x.2.2
    obtain ⟨i, hi⟩ := (sq_cf hζ.1).1 h
    have h3 := B.h3
    have hi2 : 2 ≤ i ∧ i < N := by by_contra h; rw [show sqT (N - 2) ζ i = oo from sqT_out (n := N - 2) (i := i) (by omega)] at hi; exact cfR_oo hi
    exact ⟨v1, i, hi2.1, hi2.2, by rw [v3]; exact (cf_dgv (v2 i) _).2 ⟨_, hi, rfl⟩⟩
theorem i_Lw : (RT n ds).Lw x y ↔ rLw N x.1 y.1 := by
  constructor
  · rintro ⟨h1, j, ξ', h2, h3, h4, h5, h6⟩
    obtain ⟨ζ, hζ⟩ := i_vq.1 h1
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok hζ x.2.2
    obtain ⟨ξ, h7, rfl, h8⟩ := ktR_ex y.2.1 y.2.2 h5
    refine ⟨ζ, hζ, j, h3, h2, ξ, fun h => h4 ((dgv_nil h7).2 h), h8, ?_⟩
    rw [v3] at h6
    exact h6.imp (ltR_iff v2 N j h7 (by omega)).2 fun h i hi hi' => (oo_iff (v2 i)).2 (h i hi' hi)
  · rintro ⟨ζ, hζ, j, h3, h2, ξ, h4, h8, h6⟩
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok hζ x.2.2
    obtain ⟨h7, h9⟩ := ktR_ok h8 y.2.2
    refine ⟨v1, j, _, h2, h3, fun h => h4 ((dgv_nil h7).1 h), h9, ?_⟩
    rw [v3]
    exact h6.imp (ltR_iff v2 N j h7 (by omega)).1 fun h i hi hi' => (oo_iff (v2 i)).1 (h i hi' hi)
theorem i_Z : Zz B.K ≤ ev B x.1 ↔ ZcR x.1 := by
  obtain ⟨z1, z2, z3⟩ := ZT_ok (B := B) (β := β)
  unfold ZcR
  rw [forall_eq, lt_ok x.2.2 (lg_one z1 z2) (Or.inl ⟨x.2.1, trivial⟩), not_lt, ev_one, z3]
theorem i_Tp : (RT n ds).Tp x y ↔ rTp N x.1 y.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨i_Z.1 h1, _, _, rfl, rfl, ?_⟩
    obtain ⟨ξ, h7, h, h8⟩ := ktR_ex y.2.1 y.2.2 h2
    have := (ps_eq (s := x.1) (a := oo) (b := oo) h7 trivial trivial x.2.1 x.2.2).2 h
    rwa [this]
  · rintro ⟨h1, _, _, rfl, rfl, h2⟩; exact ⟨i_Z.2 h1, (ktR_ok h2 y.2.2).2⟩
theorem i_Up : (RT n ds).Up x y z ↔ rUp N x.1 y.1 z.1 := by
  constructor
  · rintro ⟨h1, h2, j, g1, g2, g3, g4, g5⟩
    obtain ⟨μ, hμ⟩ := i_vq.1 h1
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok hμ x.2.2
    rw [v3] at g3 g4 g5
    refine ⟨μ, hμ, i_Z.1 h2, j, by omega, ⟨g1, g2⟩, fun h => g3 ((oo_iff (v2 _)).1 h), fun i hi hi' => (oo_iff (v2 i)).2 (g4 i hi' hi), _, _, _, rfl, rfl, rfl, ?_⟩
    obtain ⟨ξ, h7, h, h8⟩ := ktR_ex z.2.1 z.2.2 g5
    have := (ps_eq (s := y.1) h7 (v2 j) (v2 (j + 1)) y.2.1 y.2.2).2 h
    rwa [this]
  · rintro ⟨μ, hμ, h2, j, _, ⟨g1, g2⟩, g3, g4, _, _, _, rfl, rfl, rfl, g5⟩
    obtain ⟨v1, v2, v3, v4⟩ := vs_ok hμ x.2.2
    refine ⟨v1, i_Z.2 h2, j, g1, g2, ?_, ?_, ?_⟩ <;> rw [v3]
    · exact fun h => g3 ((oo_iff (v2 _)).2 h)
    · exact fun i hi hi' => (oo_iff (v2 i)).1 (g4 i hi' hi)
    · exact (ktR_ok g5 z.2.2).2
end
end ROCF.Nt
end
