import ReflectionOCF.Single.Upper.Relations

/-! # The relations and conditions of the well-ordering proof are `Δ₀` -/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} (D : DR E R) [Nonempty M]
include D
section
variable {Γ : Type} [Ctx M Γ] {f g l : Γ → M}
theorem DR.eOb (hf : Vr f) : Dq E true fun γ => R.Ob (f γ) := Dq.a1 D.Ob hf
theorem DR.eV (hf : Vr f) : Dq E true fun γ => R.V (f γ) := Dq.a1 D.V hf
theorem DR.eTm (hf : Vr f) : Dq E true fun γ => R.Tm (f γ) := Dq.a1 D.Tm hf
theorem DR.ele (hf : Vr f) (hg : Vr g) : Dq E true fun γ => leR R (f γ) (g γ) := (Dq.eq hf hg).or (Dq.a2 D.lt hf hg)
theorem DR.elt (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.lt (f γ) (g γ) := Dq.a2 D.lt hf hg
theorem DR.eBt (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Bt (f γ) (g γ) := Dq.a2 D.Bt hf hg
theorem DR.eBl (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Bl (f γ) (g γ) := Dq.a2 D.Bl hf hg
theorem DR.eKs (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Ks (f γ) (g γ) := Dq.a2 D.Ks hf hg
theorem DR.edg (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.dg (f γ) (g γ) := Dq.a2 D.dg hf hg
theorem DR.edl (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.dl (f γ) (g γ) := Dq.a2 D.dl hf hg
theorem DR.eCo (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Co (f γ) (g γ) := Dq.a2 D.Co hf hg
theorem DR.eRt (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Rt (f γ) (g γ) := Dq.a2 D.Rt hf hg
theorem DR.est (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.st (f γ) (g γ) := Dq.a2 D.st hf hg
theorem DR.eHs (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Hs (f γ) (g γ) := Dq.a2 D.Hs hf hg
theorem DR.eLx (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Lx (f γ) (g γ) := Dq.a2 D.Lx hf hg
theorem DR.eKy (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Ky (f γ) (g γ) := Dq.a2 D.Ky hf hg
theorem DR.eCf (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Cf (f γ) (g γ) := Dq.a2 D.Cf hf hg
theorem DR.eLw (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Lw (f γ) (g γ) := Dq.a2 D.Lw hf hg
theorem DR.ell (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.ll (f γ) (g γ) := Dq.a2 D.ll hf hg
theorem DR.eTg (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.Tg (f γ) (g γ) := Dq.a2 D.Tg hf hg
theorem DR.eCr (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Cr (f γ) (g γ) (l γ) := Dq.a3 D.Cr hf hg hl
theorem DR.eSb (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Sb (f γ) (g γ) (l γ) := Dq.a3 D.Sb hf hg hl
theorem DR.eSn (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Sn (f γ) (g γ) (l γ) := Dq.a3 D.Sn hf hg hl
theorem DR.eMo (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Mo (f γ) (g γ) (l γ) := Dq.a3 D.Mo hf hg hl
theorem DR.eK (hf : Vr f) (hg : Vr g) : Dq E true fun γ => R.K (f γ) (g γ) := Dq.a3 D.Cr hf hf hg
theorem DR.eBd (k : ℕ) (hf : Vr f) : Dq E true fun γ => R.Bd k (f γ) := Dq.a1 (D.Bd k) hf
theorem DR.eLv (k : ℕ) (hf : Vr f) : Dq E true fun γ => R.Lv k (f γ) := Dq.a1 (D.Lv k) hf
theorem DR.eId (k : ℕ) (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Id k (f γ) (g γ) (l γ) := Dq.a3 (D.Id k) hf hg hl
theorem DR.eCi (k : ℕ) (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => R.Ci k (f γ) (g γ) (l γ) := Dq.a3 (D.Ci k) hf hg hl
end
theorem DR.dCg {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Cg E R (f γ) (g γ) := by
  refine Dq.a2 (R := Cg E R) ?_ hf hg; unfold Cg; dz [d_pr, D.elt]
theorem DR.dWr {Γ : Type} [Ctx M Γ] {f g l : Γ → M} (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => Wr E R (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Wr E R) ?_ hf hg hl; unfold Wr; dz [D.dCg, d_pr]
/-! `U` is given with a parameter `x`: `U x d`. -/
section
variable {U : M → M → Prop} (hU : Dq E true fun q : (Unit × M) × M => U q.1.2 q.2)
  {Γ : Type} [Ctx M Γ] {x f g l k : Γ → M}
include hU
theorem DR.dKS (hx : Vr x) (hf : Vr f) : Dq E true fun γ => KS E T R (U (x γ)) (f γ) := by
  have h : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => U (f γ) (g γ) := fun hf hg => Dq.a2 hU hf hg
  refine Dq.a2 (R := fun x t => KS E T R (U x) t) ?_ hx hf; unfold KS; dz [D.eK, h]
theorem DR.dGg (hx : Vr x) (hf : Vr f) : Dq E true fun γ => Gg E T R (U (x γ)) (f γ) := by
  have h : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => U (f γ) (g γ) := fun hf hg => Dq.a2 hU hf hg
  have h1 : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => KS E T R (U (f γ)) (g γ) := fun hf hg => D.dKS hU hf hg
  refine Dq.a2 (R := fun x t => Gg E T R (U x) t) ?_ hx hf; unfold Gg; dz [D.eBt, h, h1]
theorem DR.dCc (hx : Vr x) (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Cc E T R (U (x γ)) (f γ) (g γ) := by
  have h : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => U (f γ) (g γ) := fun hf hg => Dq.a2 hU hf hg
  refine Dq.a3 (R := fun x t y => Cc E T R (U x) t y) ?_ hx hf hg; unfold Cc; dz [D.eHs, D.eCr, D.elt, h]
theorem DR.dIsA {σ : Γ → ((((Unit × M) × M) × M) × M) × M} (hσ : ROCF.Sb M σ) :
    Dq E true fun γ => IsA E T R (U (σ γ).1.1.1.1.2) (σ γ).1.1.1.2 (σ γ).1.1.2 (σ γ).1.2 (σ γ).2 := by
  have h1 : ∀ {Γ : Type} [Ctx M Γ] {f g l : Γ → M}, Vr f → Vr g → Vr l → Dq E true fun γ => Cc E T R (U (f γ)) (g γ) (l γ) := fun hf hg hl => D.dCc hU hf hg hl
  refine Dq.sb (Δ := ((((Unit × M) × M) × M) × M) × M) (R := fun q => IsA E T R (U q.1.1.1.1.2) q.1.1.1.2 q.1.1.2 q.1.2 q.2) ?_ hσ
  unfold IsA; dz [D.elt, h1, D.dWr]
theorem DR.dDat (hx : Vr x) (hf : Vr f) : Dq E true fun γ => Dat E T R (U (x γ)) (f γ) := by
  refine Dq.a2 (R := fun x a => Dat E T R (U x) a) ?_ hx hf; unfold Dat
  refine Dq.ball (by vz) ?_
  refine Dq.bex (by vz) ?_
  refine Dq.bex (by vz) ?_
  exact D.dIsA hU (σ := fun q : ((((Unit × M) × M) × M) × M) × M => (((((() , q.1.1.1.1.2), q.1.1.1.2), q.1.1.2), q.1.2), q.2))
    (((((ROCF.Sb.u.p (by vz)).p (by vz)).p (by vz)).p (by vz)).p (by vz))
theorem DR.dVdA (hx : Vr x) (hf : Vr f) (hg : Vr g) : Dq E true fun γ => VdA E T R (U (x γ)) (f γ) (g γ) := by
  refine Dq.a3 (R := fun x a t => VdA E T R (U x) a t) ?_ hx hf hg; unfold VdA
  refine Dq.bex (by vz) ?_
  refine Dq.and (D.est (by vz) (by vz)) ?_
  refine Dq.bex (by vz) ?_
  refine Dq.bex (by vz) ?_
  refine Dq.and ?_ (Dq.mem (by vz) (by vz))
  exact D.dIsA hU (σ := fun q : (((((Unit × M) × M) × M) × M) × M) × M => (((((() , q.1.1.1.1.1.2), q.1.1.1.1.2), q.1.1.1.2), q.1.2), q.2))
    (((((ROCF.Sb.u.p (by vz)).p (by vz)).p (by vz)).p (by vz)).p (by vz))
end
theorem DR.dDs {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Ds E T R (f γ) (g γ) := by
  have hU : Dq E true fun q : (Unit × M) × M => E q.2 q.1.2 := by dz []
  have h1 : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => Gg E T R (fun x => E x (f γ)) (g γ) := fun hf hg => D.dGg (U := fun x d => E d x) hU hf hg
  have h2 : ∀ {Γ : Type} [Ctx M Γ] {f g l : Γ → M}, Vr f → Vr g → Vr l → Dq E true fun γ => VdA E T R (fun x => E x (f γ)) (g γ) (l γ) := fun hf hg hl => D.dVdA (U := fun x d => E d x) hU hf hg hl
  have h3 : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E true fun γ => Dat E T R (fun x => E x (f γ)) (g γ) := fun hf hg => D.dDat (U := fun x d => E d x) hU hf hg
  refine Dq.a2 (R := Ds E T R) ?_ hf hg; unfold Ds; dz [D.eV, D.dWr, h1, h2, h3, D.elt]
end
end ROCF.Sw
