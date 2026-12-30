import ReflectionOCF.LowerBound.WellOrdering.DistinguishedSets

/-!
# The class `W^B` of elements of distinguished sets in `B`, and the conditions that are reflected
-/
namespace ROCF.Ln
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
/-- `W^B < θ` -/
def BW (B : M → Prop) (θ : M) : Prop := ∀ Y, B Y → ∀ h, B h → Ds E T R Y h → ∀ x, E x Y → R.lt x θ
/-- The coefficients of `ν` are built from `W^B` over `θ`. -/
def Lg1 (B : M → Prop) (θ ν : M) : Prop := R.V θ ∧ BW E T R B θ ∧ ∀ c, E c T → R.Cf ν c → R.Hs θ c ∧ CB E T R B θ c
def Lg (B : M → Prop) (ν : M) : Prop := ∃ θ, E θ T ∧ Lg1 E T R B θ ν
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
theorem DR.uIB : Dq E true fun q : (Unit × M) × M => IB E T R (fun x => E x q.1.2) q.2 := by unfold IB; beta_reduce; dx [D.dDs]
variable {Γ : Type} [Ctx M Γ] {f g l : Γ → M}
theorem DR.dIB (hf : Vr f) (hg : Vr g) : Dq E true fun γ => IB E T R (fun x => E x (f γ)) (g γ) :=
  Dq.a2 (R := fun a b => IB E T R (fun x => E x a) b) D.uIB hf hg
theorem DR.dCB (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => CB E T R (fun x => E x (f γ)) (g γ) (l γ) := by
  refine Dq.a3 (R := fun a b c => CB E T R (fun x => E x a) b c) ?_ hf hg hl
  unfold CB; beta_reduce; dx [D.dDs, D.eCr]
theorem DR.dGG (hf : Vr f) (hg : Vr g) : Dq E true fun γ => GG E T R (fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun a b => GG E T R (fun x => E x a) b) ?_ hf hg
  unfold GG; beta_reduce; dx [D.dIB, D.dCB, D.eV, D.eBt]
theorem DR.dBW (hf : Vr f) (hg : Vr g) : Dq E true fun γ => BW E T R (fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun a b => BW E T R (fun x => E x a) b) ?_ hf hg
  unfold BW; beta_reduce; dx [D.dDs, D.elt]
theorem DR.dLg (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Lg E T R (fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun a b => Lg E T R (fun x => E x a) b) ?_ hf hg
  unfold Lg Lg1; beta_reduce; dx [D.dBW, D.dCB, D.eCf, D.eHs, D.eV]
theorem DR.dVdB (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => VdA E T R (IB E T R fun x => E x (f γ)) (g γ) (l γ) :=
  D.dVdA (U := fun a => IB E T R fun x => E x a) D.uIB hf hg hl
theorem DR.dDaP (hf : Vr f) (hg : Vr g) : Dq E true fun γ => Dat E T R (IB E T R fun x => E x (f γ)) (g γ) :=
  D.dDat (U := fun a => IB E T R fun x => E x a) D.uIB hf hg
theorem DR.dHyp (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => Hyp E T R (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Hyp E T R) ?_ hf hg hl
  refine Dq.and (by unfold NE; beta_reduce; dx [D.dDs]) (Dq.and (by dx []) (Dq.and (D.dDaP (by vr) (by vr)) (Dq.and (D.dGG (by vr) (by vr)) (Dq.and (D.dVdB (by vr) (by vr) (by vr)) ?_))))
  refine Dq.ball (by vr) ?_
  exact Dq.imp (D.eBl (by vr) (by vr)) (Dq.imp (D.dGG (by vr) (by vr)) (Dq.imp (D.dVdB (by vr) (by vr) (by vr)) (D.dIB (by vr) (by vr))))
theorem DR.dGood (hf : Vr f) : Dq E true fun γ => Good E T R (f γ) := by
  refine Dq.a1 (R := Good E T R) ?_ hf
  refine Dq.and (by dx []) (Dq.and (by dx []) (Dq.and ?_ ?_))
  · refine Dq.ball (by vr) ?_
    refine Dq.ball (by vr) ?_
    refine Dq.ball (by vr) ?_
    exact Dq.imp (D.dHyp (by vr) (by vr) (by vr)) (D.dIB (by vr) (by vr))
  · refine Dq.ball (by vr) ?_
    refine Dq.bex (by vr) ?_
    exact D.dDaP (by vr) (by vr)
/-! Complexity over `B`. -/
theorem DR.lIB (hf : Vr f) : LV E false 1 fun B (γ : Γ) => IB E T R B (f γ) := by
  unfold IB
  refine LV.ex (LV.ex (LV.base (R := fun q : (Γ × M) × M => Ds E T R q.1.2 q.2 ∧ E (f q.1.1) q.1.2) ?_))
  exact (D.dDs (by vr) (by vr)).and (Dq.mem hf.s.s (by vr))
theorem DR.lCB (hf : Vr f) (hg : Vr g) : LV E false 1 fun B (γ : Γ) => CB E T R B (f γ) (g γ) := by
  unfold CB
  refine LV.ex (LV.ex (LV.base (R := fun q : (Γ × M) × M => Ds E T R q.1.2 q.2 ∧ ∀ d, E d T → R.Cr (f q.1.1) (g q.1.1) d → E d q.1.2) ?_))
  exact (D.dDs (by vr) (by vr)).and (Dq.ball (by vr) (Dq.imp (D.eCr hf.s.s.s hg.s.s.s (by vr)) (Dq.mem (by vr) (by vr))))
theorem DR.lGG (hf : Vr f) : LV E true 2 fun B (γ : Γ) => GG E T R B (f γ) := by
  unfold GG
  refine LV.and (LV.base (D.eV hf)) (LV.and (LV.step (D.lCB hf hf)) ?_)
  refine LV.tall (R := fun B γ s => R.Bt (f γ) s → CB E T R B s s → IB E T R B s) ?_
  refine LV.imp (LV.base (R := fun q : Γ × M => R.Bt (f q.1) q.2) (D.eBt hf.s (by vr))) ?_
  exact LV.imp (D.lCB (by vr) (by vr)).succ (LV.step (D.lIB (by vr)))
theorem DR.lLg1 (hf : Vr f) (hg : Vr g) : LV E true 2 fun B (γ : Γ) => Lg1 E T R B (f γ) (g γ) := by
  unfold Lg1
  refine LV.and (LV.base (D.eV hf)) (LV.and (LV.succ ?_) ?_)
  · unfold BW
    refine LV.all (LV.all (LV.base (R := fun q : (Γ × M) × M => Ds E T R q.1.2 q.2 → ∀ x, E x q.1.2 → R.lt x (f q.1.1)) ?_))
    exact (D.dDs (by vr) (by vr)).imp (Dq.ball (by vr) (D.elt (by vr) hf.s.s.s))
  · refine LV.tall (R := fun B γ c => R.Cf (g γ) c → R.Hs (f γ) c ∧ CB E T R B (f γ) c) ?_
    refine LV.imp (LV.base (R := fun q : Γ × M => R.Cf (g q.1) q.2) (D.eCf hg.s (by vr))) ?_
    exact LV.and (LV.base (R := fun q : Γ × M => R.Hs (f q.1) q.2) (D.eHs hf.s (by vr))) (LV.step (D.lCB hf.s (by vr)))
theorem DR.lLg (hf : Vr f) : LV E false 3 fun B (γ : Γ) => Lg E T R B (f γ) := by
  unfold Lg
  exact LV.tex (LV.step (D.lLg1 (by vr) hf.s))
end
end ROCF.Ln
