import ReflectionOCF.Single.Upper.Distinguished

/-!
# The class `W^B` of elements of distinguished sets in `B`, and the conditions that are reflected
-/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} (E : M → M → Prop) (T : M) (R : Rl M)
/-- `t ∈ W^B` -/
def IB (B : M → Prop) (t : M) : Prop := ∃ Y, B Y ∧ ∃ h, B h ∧ Ds E T R Y h ∧ E t Y
/-- `Cr θ c ⊆ W^B`, by one distinguished set. -/
def CB (B : M → Prop) (θ c : M) : Prop := ∃ Y, B Y ∧ ∃ h, B h ∧ Ds E T R Y h ∧ ∀ d, E d T → R.Cr θ c d → E d Y
/-- `t ∈ 𝒢(W^B)` -/
def GG (B : M → Prop) (t : M) : Prop := R.V t ∧ CB E T R B t t ∧ ∀ s, E s T → R.Bt t s → CB E T R B s s → IB E T R B s
/-- `c` is built from `W^B`. -/
def CX (B : M → Prop) (c : M) : Prop := ∃ θ, E θ T ∧ R.Hs θ c ∧ CB E T R B θ c
/-- The terms of the request `ν` are built from `W^B`. -/
def Lg (B : M → Prop) (ν : M) : Prop := ∀ c, E c T → R.Cf ν c → CX E T R B c
/-- There are distinguished sets in `B`. -/
def NE (B : M → Prop) : Prop := ∃ Y, B Y ∧ ∃ h, B h ∧ Ds E T R Y h
/-- The hypotheses of the extension lemma for `W^P` and `η`. -/
def Hyp (P a η : M) : Prop := NE E T R (fun x => E x P) ∧ (∀ x, E x P → ∀ y, E y x → E y P) ∧ Dat E T R (IB E T R fun x => E x P) a ∧ GG E T R (fun x => E x P) η ∧
  VdA E T R (IB E T R fun x => E x P) a η ∧ ∀ γ, E γ T → R.Bl γ η → GG E T R (fun x => E x P) γ → VdA E T R (IB E T R fun x => E x P) a γ → IB E T R (fun x => E x P) γ
def ExB (B : M → Prop) : Prop := ∀ P, B P → ∀ a, B a → ∀ η, E η T → Hyp E T R P a η → IB E T R B η
def DaB (B : M → Prop) : Prop := ∀ P, B P → ∃ a, B a ∧ Dat E T R (IB E T R fun x => E x P) a
/-- The sets used for reflection. -/
def Good (Q : M) : Prop := E T Q ∧ (∀ x, E x Q → ∀ y, E y x → E y Q) ∧ ExB E T R (fun x => E x Q) ∧ DaB E T R fun x => E x Q
end

/-! ## Quantifiers over `T` -/
section
variable {M : Type} {E : M → M → Prop} {b : Bool} {k : ℕ} {Γ : Type} [Ctx M Γ]
theorem LV.cgT (T : M) {R S : (M → Prop) → Γ → Prop} (h : LV E b k R) (e : ∀ B, (∀ x, B x → ∀ y, E y x → B y) → B T → ∀ γ, R B γ ↔ S B γ) : LV E b k S := by
  obtain ⟨n, φ, v, h1, h2, h3, h4⟩ := (by with_unfolding_all exact h : ∃ (n : ℕ) (φ : Fml n) (v : Fin n → Γ → M), Fml.Levy b k φ ∧ (∀ i, Vr (v i)) ∧
    (∀ γ, Fml.Sat E φ (fun i => v i γ) ↔ R (fun _ => True) γ) ∧ ∀ A, (∀ x, E x A → ∀ y, E y x → E y A) → (∃ x, E x A) → ∀ γ (h : ∀ i, E (v i γ) A),
      Fml.Sat (inner E A) φ (fun i => ⟨v i γ, h i⟩) ↔ R (fun x => E x A) γ)
  with_unfolding_all refine ⟨n + 1, φ.ren Fin.succ, Fin.cons (fun _ => T) v, h1.ren _, fun i => Fin.cases (Ctx.c T) h2 i, fun γ => ?_, fun A hA hn γ h => ?_⟩
  · rw [Fml.sat_ren]; exact ((iff_of_eq (congrArg _ (funext fun i => by simp))).trans (h3 γ)).trans (e _ (fun _ _ _ _ => trivial) trivial γ)
  · rw [Fml.sat_ren]
    refine ((iff_of_eq (congrArg _ (funext fun i => Subtype.ext (by simp)))).trans (h4 A hA hn γ fun i => by simpa using h i.succ)).trans (e _ hA (by simpa using h 0) γ)
variable [Nonempty M]
theorem LV.tall {T : M} {R : (M → Prop) → Γ → M → Prop} (h : LV E true (k + 1) fun B (q : Γ × M) => R B q.1 q.2) :
    LV E true (k + 1) fun B γ => ∀ x, E x T → R B γ x :=
  LV.cgT T (LV.all (R := fun B γ x => E x T → R B γ x) (LV.imp (LV.base (R := fun q : Γ × M => E q.2 T) (Dq.mem Ctx.Vr.z (Ctx.c T))) h))
    fun B hB hT γ => ⟨fun h x hx => h x (hB T hT x hx) hx, fun h x _ hx => h x hx⟩
theorem LV.tex {T : M} {R : (M → Prop) → Γ → M → Prop} (h : LV E false (k + 1) fun B (q : Γ × M) => R B q.1 q.2) :
    LV E false (k + 1) fun B γ => ∃ x, E x T ∧ R B γ x :=
  LV.cgT T (LV.ex (R := fun B γ x => E x T ∧ R B γ x) (LV.and (LV.base (R := fun q : Γ × M => E q.2 T) (Dq.mem Ctx.Vr.z (Ctx.c T))) h))
    fun B hB hT γ => ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hB T hT x hx, hx, h⟩⟩
end

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} (D : DR E R) [Nonempty M]
include D
theorem DR.uIB : Dq E true fun q : (Unit × M) × M => IB E T R (fun x => E x q.1.2) q.2 := by unfold IB; beta_reduce; dz [D.dDs]
variable {Γ : Type} [Ctx M Γ] {f g l : Γ → M}
theorem DR.dIB (hf : Vr f) (hg : Vr g) : Dq E true fun γ => IB E T R (fun x => E x (f γ)) (g γ) :=
  Dq.a2 (R := fun a b => IB E T R (fun x => E x a) b) D.uIB hf hg
theorem DR.dCB (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => CB E T R (fun x => E x (f γ)) (g γ) (l γ) := by
  refine Dq.a3 (R := fun a b c => CB E T R (fun x => E x a) b c) ?_ hf hg hl
  unfold CB; beta_reduce; dz [D.dDs, D.eCr]
theorem DR.dGG (hf : Vr f) (hg : Vr g) : Dq E true fun γ => GG E T R (fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun a b => GG E T R (fun x => E x a) b) ?_ hf hg
  unfold GG; beta_reduce; dz [D.dIB, D.dCB, D.eV, D.eBt]
theorem DR.dCX (hf : Vr f) (hg : Vr g) : Dq E true fun γ => CX E T R (fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun a b => CX E T R (fun x => E x a) b) ?_ hf hg
  unfold CX; dz [D.dCB, D.eHs]
theorem DR.dLg (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Lg E T R (fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun a b => Lg E T R (fun x => E x a) b) ?_ hf hg
  unfold Lg; dz [D.dCX, D.eCf]
theorem DR.dVdB (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => VdA E T R (IB E T R fun x => E x (f γ)) (g γ) (l γ) :=
  D.dVdA (U := fun a => IB E T R fun x => E x a) D.uIB hf hg hl
theorem DR.dDaP (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Dat E T R (IB E T R fun x => E x (f γ)) (g γ) :=
  D.dDat (U := fun a => IB E T R fun x => E x a) D.uIB hf hg
theorem DR.dHyp (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => Hyp E T R (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Hyp E T R) ?_ hf hg hl
  refine Dq.and (by unfold NE; beta_reduce; dz [D.dDs]) (Dq.and (by dz []) (Dq.and (D.dDaP (by vz) (by vz)) (Dq.and (D.dGG (by vz) (by vz)) (Dq.and (D.dVdB (by vz) (by vz) (by vz)) ?_))))
  refine Dq.ball (by vz) ?_
  exact Dq.imp (D.eBl (by vz) (by vz)) (Dq.imp (D.dGG (by vz) (by vz)) (Dq.imp (D.dVdB (by vz) (by vz) (by vz)) (D.dIB (by vz) (by vz))))
theorem DR.dGood (hf : Vr f) : Dq E true fun γ => Good E T R (f γ) := by
  refine Dq.a1 (R := Good E T R) ?_ hf
  refine Dq.and (by dz []) (Dq.and (by dz []) (Dq.and ?_ ?_))
  · refine Dq.ball (by vz) ?_
    refine Dq.ball (by vz) ?_
    refine Dq.ball (by vz) ?_
    exact Dq.imp (D.dHyp (by vz) (by vz) (by vz)) (D.dIB (by vz) (by vz))
  · refine Dq.ball (by vz) ?_
    refine Dq.bex (by vz) ?_
    exact D.dDaP (by vz) (by vz)
/-! Complexity over `B`. -/
theorem DR.lIB (hf : Vr f) : LV E false 1 fun B (γ : Γ) => IB E T R B (f γ) := by
  unfold IB
  refine LV.ex (LV.ex (LV.base (R := fun q : (Γ × M) × M => Ds E T R q.1.2 q.2 ∧ E (f q.1.1) q.1.2) ?_))
  exact (D.dDs (by vz) (by vz)).and (Dq.mem hf.s.s (by vz))
theorem DR.lCB (hf : Vr f) (hg : Vr g) : LV E false 1 fun B (γ : Γ) => CB E T R B (f γ) (g γ) := by
  unfold CB
  refine LV.ex (LV.ex (LV.base (R := fun q : (Γ × M) × M => Ds E T R q.1.2 q.2 ∧ ∀ d, E d T → R.Cr (f q.1.1) (g q.1.1) d → E d q.1.2) ?_))
  exact (D.dDs (by vz) (by vz)).and (Dq.ball (by vz) (Dq.imp (D.eCr hf.s.s.s hg.s.s.s (by vz)) (Dq.mem (by vz) (by vz))))
theorem DR.lGG (hf : Vr f) : LV E true 2 fun B (γ : Γ) => GG E T R B (f γ) := by
  unfold GG
  refine LV.and (LV.base (D.eV hf)) (LV.and (LV.step (D.lCB hf hf)) ?_)
  refine LV.tall (R := fun B γ s => R.Bt (f γ) s → CB E T R B s s → IB E T R B s) ?_
  refine LV.imp (LV.base (R := fun q : Γ × M => R.Bt (f q.1) q.2) (D.eBt hf.s (by vz))) ?_
  exact LV.imp (D.lCB (by vz) (by vz)).succ (LV.step (D.lIB (by vz)))
theorem DR.lLg (hf : Vr f) : LV E true 2 fun B (γ : Γ) => Lg E T R B (f γ) := by
  unfold Lg CX
  refine LV.tall (R := fun B γ c => R.Cf (f γ) c → ∃ θ, E θ T ∧ R.Hs θ c ∧ CB E T R B θ c) ?_
  refine LV.imp (LV.base (R := fun q : Γ × M => R.Cf (f q.1) q.2) (D.eCf hf.s (by vz))) (LV.step (LV.tex ?_))
  exact LV.and (LV.base (R := fun q : (Γ × M) × M => R.Hs q.2 q.1.2) (D.eHs (by vz) (by vz))) (D.lCB (by vz) (by vz))
end
end ROCF.Sw
