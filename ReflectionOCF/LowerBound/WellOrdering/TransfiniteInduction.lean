import ReflectionOCF.LowerBound.WellOrdering.ReflectionClasses

/-!
# Transfinite induction along terms built from `W`, inside `KP + Π_N`-reflection

`ti_Uc`: for every fixed level `n`, induction for definable classes along the terms of height `n` over `K` whose collapses are in `W`.
Terms below `K` are handled with sets (`acc_K`); above `K`, each level costs one jump (Gentzen).
-/
namespace ROCF.Ln
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {L n : ℕ} (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R L n)

/-- `W`: the elements of distinguished sets. -/
abbrev Wc (E : M → M → Prop) (T : M) (R : Rl M) (t : M) : Prop := IB E T R (fun _ => True) t
/-- Terms of bounded height whose collapses are in `W`. -/
def Uc (E : M → M → Prop) (T : M) (R : Rl M) (n : ℕ) (x : M) : Prop := E x T ∧ R.Bd n x ∧ ∀ d, R.Cm x d → Wc E T R d
theorem dW (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R L n) : Dq E false fun q : Unit × M => Wc E T R q.2 := by
  haveI := H.nonempty
  refine Dq.ex (Dq.cg (R := fun q : (Unit × M) × M => ∃ h, Ds E T R q.2 h ∧ E q.1.2 q.2) (fun q => ?_) (Dq.ex (Dq.any (by dx [D.dDs]))))
  exact ⟨fun ⟨h, h1⟩ => ⟨trivial, h, trivial, h1⟩, fun ⟨_, h, _, h1⟩ => ⟨h, h1⟩⟩
/-- `P` holds up to `x`. -/
def Pl (R : Rl M) (P U : M → Prop) (x : M) : Prop := ∀ y, U y → leR R y x → P y
/-- The jump of `P`. -/
def Jp (R : Rl M) (P U : M → Prop) (e : M) : Prop := ∀ y, U y → ∀ z, U z → R.Sn y e z → Pl R P U y → Pl R P U z
/-- `P` is progressive on `U`. -/
def Pg (R : Rl M) (P U : M → Prop) : Prop := ∀ x, U x → (∀ y, U y → R.lt y x → P y) → P x

section Jump
variable {P U : M → Prop} (hP : Dq E false fun q : Unit × M => P q.2) (hU : Dq E false fun q : Unit × M => U q.2)
  (hT : ∀ x, U x → E x T) (hc : ∀ x y, U x → E y T → (∀ d, R.Cm y d → R.Cm x d) → U y)
include H D hP hU
theorem dPl {Γ : Type} [Ctx M Γ] {f : Γ → M} (hf : Vr f) : Dq E false fun γ => Pl R P U (f γ) := by
  haveI := H.nonempty
  refine Dq.a1 (R := Pl R P U) (Dq.all (R := fun (q : Unit × M) y => U y → leR R y q.2 → P y) ?_) hf
  exact Dq.imp (Dq.a1 hU (by vr)) (Dq.imp (Dq.any (D.ele (by vr) (by vr))) (Dq.a1 hP (by vr)))
theorem dJp {Γ : Type} [Ctx M Γ] {f : Γ → M} (hf : Vr f) : Dq E false fun γ => Jp R P U (f γ) := by
  haveI := H.nonempty
  refine Dq.a1 (R := Jp R P U) (Dq.all (R := fun (q : Unit × M) y => U y → ∀ z, U z → R.Sn y q.2 z → Pl R P U y → Pl R P U z) ?_) hf
  refine Dq.imp (Dq.a1 hU (by vr)) (Dq.all (R := fun (q : (Unit × M) × M) z => U z → R.Sn q.2 q.1.2 z → Pl R P U q.2 → Pl R P U z) ?_)
  exact Dq.imp (Dq.a1 hU (by vr)) (Dq.imp (Dq.any (D.eSn (by vr) (by vr) (by vr))) (Dq.imp (dPl H D hP hU (by vr)) (dPl H D hP hU (by vr))))
include F hT hc
/-- The jump of a progressive class is progressive. -/
theorem jp_prog (hp : Pg R P U) : Pg R (Jp R P U) U := by
  haveI := H.nonempty
  intro e he ih y hy z hz hS hy'
  have key : ∀ x, E x T → U x → R.lt x z → Pl R P U x := by
    refine F.ind (fun x => U x → R.lt x z → Pl R P U x) (Dq.imp hU (Dq.imp (Dq.any (D.elt (by vr) (by vr))) (dPl H D hP hU (by vr)))) fun x xT ihx hx hlt => ?_
    rcases F.tot xT (hT y hy) with h | rfl | h
    · exact fun w hw hle => hy' w hw (Or.inr (hle.elim (fun e => e ▸ h) fun h' => F.tr h' h))
    · exact hy'
    · obtain ⟨x', e', h1, h2, h3⟩ := F.mid hS h hlt
      obtain ⟨t1, t2, _, h4, h5, h6⟩ := F.SnT h1
      have ux' := hc x x' hx t1 fun d hd => h6 d (Or.inl hd)
      exact ih e' (hc x e' hx t2 fun d hd => h6 d (Or.inr hd)) h2 x' ux' x hx h1 (ihx x' t1 h5 ux' (F.tr h4 hlt))
  intro w hw hle
  have hlt : ∀ w, U w → R.lt w z → P w := fun w hw h => key w (hT w hw) hw h w hw (Or.inl rfl)
  rcases hle with rfl | hle
  · exact hp w hw hlt
  · exact hlt w hw hle
/-- If the jump holds up to `e`, then `P` holds for all terms with leading exponent `≤ e`. -/
theorem jp_use (hp : Pg R P U) {e : M} (h : ∀ e', U e' → leR R e' e → Jp R P U e') : ∀ x, E x T → U x → R.LE x e → Pl R P U x := by
  haveI := H.nonempty
  refine F.ind (fun x => U x → R.LE x e → Pl R P U x) (Dq.imp hU (Dq.imp (Dq.any (D.eLE (by vr) (by vr))) (dPl H D hP hU (by vr)))) fun x xT ih hx hL => ?_
  by_cases h0 : x = R.z0
  · subst h0
    intro w hw hle
    rcases hle with rfl | hle
    · exact hp _ hw fun y _ hlt => absurd hlt F.z0l
    · exact absurd hle F.z0l
  · obtain ⟨y, e', h1⟩ := F.dec xT h0
    obtain ⟨t1, t2, _, h4, h5, h6⟩ := F.SnT h1
    obtain ⟨h2, h3⟩ := F.LEs h1 hL
    have uy := hc x y hx t1 fun d hd => h6 d (Or.inl hd)
    exact h e' (hc x e' hx t2 fun d hd => h6 d (Or.inr hd)) h2 y uy x hx h1 (ih y t1 h5 uy h3)
end Jump

/-! ## Terms below `K`, with sets -/
/-- Induction for sets up to `x`. -/
def Ph (E : M → M → Prop) (R : Rl M) (S x : M) : Prop := ∀ p, Pg R (fun y => E y p) (fun y => E y S) → Pl R (fun y => E y p) (fun y => E y S) x
include H D F
theorem ph_step {S e x : M} (hT : ∀ x, E x S → E x T) (hc : ∀ x y, E x S → E y T → (∀ d, R.Cm y d → R.Cm x d) → E y S)
    (h : Ph E R S e) (hx : E x S) (hL : R.LE x e) : Ph E R S x := by
  haveI := H.nonempty
  intro p hp
  have dS : Dq E false fun q : Unit × M => E q.2 S := by dx []
  have dp : Dq E false fun q : Unit × M => E q.2 p := by dx []
  obtain ⟨J, hJ⟩ := sep_dq H (R := fun (_ : Unit) e => Jp R (fun y => E y p) (fun y => E y S) e) (by unfold Jp Pl; beta_reduce; dx [D.eSn, D.ele]) () T
  have h1 : Pl R (fun y => E y J) (fun y => E y S) e := h J fun y hy ih => (hJ y).2 ⟨hT y hy, jp_prog H D F dp dS hT hc hp y hy fun z hz hlt => ((hJ z).1 (ih z hz hlt)).2⟩
  exact jp_use H D F dp dS hT hc hp (fun e' he' hle => ((hJ e').1 (h1 e' he' hle)).2) x (hT x hx) hx hL
/-- For a distinguished `Y`, the terms below `K` with collapses in `Y` are accessible. -/
theorem acc_K {Y h : M} (hY : Ds E T R Y h) {S : M} (hS : ∀ x, E x S ↔ E x T ∧ ∀ d, E d T → R.Cm x d → E d Y) :
    ∀ x, E x S → R.lt x R.kk → ∃ g, Wr E R S g x := by
  haveI := H.nonempty
  have hT : ∀ x, E x S → E x T := fun x hx => ((hS x).1 hx).1
  have hC : ∀ x, E x S → ∀ d, R.Cm x d → E d Y := fun x hx d hd => ((hS x).1 hx).2 d (F.VT (F.CmV hd).2) hd
  have hc : ∀ x y, E x S → E y T → (∀ d, R.Cm y d → R.Cm x d) → E y S := fun x y hx yT h1 => (hS y).2 ⟨yT, fun d _ hd => hC x hx d (h1 d hd)⟩
  have dPh : ∀ {Γ : Type} [Ctx M Γ] {f : Γ → M}, Vr f → Dq E false fun γ => Ph E R S (f γ) := fun hf => by
    refine Dq.a1 (R := Ph E R S) (Dq.all (R := fun (q : Unit × M) p => Pg R (fun y => E y p) (fun y => E y S) → Pl R (fun y => E y p) (fun y => E y S) q.2) (Dq.any ?_)) hf
    unfold Pg Pl; beta_reduce; dx [D.elt, D.ele]
  have h0 : ∀ x, x = R.z0 → Ph E R S x := by
    rintro x rfl p hp w hw hle
    rcases hle with rfl | hle
    · exact hp _ hw fun y _ hlt => absurd hlt F.z0l
    · exact absurd hle F.z0l
  -- terms below `b`, if all collapses in `Y` below `b` are done
  have low : ∀ b, leR R b R.kk → (∀ c, E c Y → R.lt c b → Ph E R S c) → ∀ x, E x T → E x S → R.lt x b → Ph E R S x := by
    intro b hb hY'
    refine F.ind (fun x => E x S → R.lt x b → Ph E R S x) (Dq.imp (Dq.any (by dx [])) (Dq.imp (Dq.any (D.elt (by vr) (by vr))) (dPh (by vr)))) fun x xT ih hx hlt => ?_
    by_cases hx0 : x = R.z0
    · exact h0 x hx0
    obtain ⟨e, eT, hL, hle, hCm, h3⟩ := F.lead xT hx0
    have hlt' : R.lt e b := hle.elim (fun h => h ▸ hlt) fun h => F.tr h hlt
    refine ph_step H D F hT hc ?_ hx hL
    rcases h3 with ⟨_, h3⟩ | rfl | h3
    · exact hY' e (hC x hx e h3) hlt'
    · exact absurd hlt' fun h => hb.elim (fun h' => F.irr (h' ▸ h)) fun h' => F.irr (F.tr h h')
    · exact ih e eT h3 (hc x e hx eT hCm) hlt'
  have ofLow : ∀ b, E b S → (∀ x, E x S → R.lt x b → Ph E R S x) → Ph E R S b := by
    intro b hb h1 p hp w hw hle
    have h2 : ∀ w, E w S → R.lt w b → E w p := fun w hw h => h1 w hw h p hp w hw (Or.inl rfl)
    rcases hle with rfl | hle
    · exact hp w hw h2
    · exact h2 w hw hle
  have hYP : ∀ c, E c Y → Ph E R S c := by
    intro c hcY
    obtain ⟨_, ⟨g, _, hg⟩, _⟩ := hY.1 c hcY
    refine wr_ti H hg.1 (P := fun c => Ph E R S c) (dPh (by vr)) (fun c hcY ih => ?_) hg
    have vc := (hY.1 c hcY).1
    refine ofLow c ((hS c).2 ⟨F.VT vc, fun d _ hd => (F.CmS vc hd) ▸ hcY⟩) fun x hx hlt => ?_
    exact low c (Or.inr (F.Vk vc)) ih x (hT x hx) hx hlt
  obtain ⟨Z, hZ1, hZ2⟩ := acc_set H D S
  intro x hx hlt
  have := low R.kk (Or.inl rfl) (fun c hcY _ => hYP c hcY) x (hT x hx) hx hlt Z hZ2 x hx (Or.inl rfl)
  exact (hZ1 x this).2

/-! ## All levels -/
/-- The class of terms with collapses in `W`. -/
def Uw (E : M → M → Prop) (T : M) (R : Rl M) (x : M) : Prop := E x T ∧ ∀ d, R.Cm x d → Wc E T R d
theorem dUw : Dq E false fun q : Unit × M => Uw E T R q.2 := by
  haveI := H.nonempty
  refine Dq.and (Dq.any (by dx [])) (Dq.all (R := fun (q : Unit × M) d => R.Cm q.2 d → Wc E T R d) (Dq.imp (Dq.any (D.eCm (by vr) (by vr))) (Dq.a1 (dW H D F) (by vr))))
theorem ti0 {P : M → Prop} (hP : Dq E false fun q : Unit × M => P q.2) (hp : Pg R P (Uw E T R)) : ∀ x, Uw E T R x → R.lt x R.kk → P x := by
  haveI := H.nonempty
  intro x hx hlt
  -- one distinguished set for all collapses below `x`
  obtain ⟨Y, h, hY, hYx⟩ : ∃ Y h, Ds E T R Y h ∧ ∀ y, Uw E T R y → leR R y x → ∀ d, R.Cm y d → E d Y := by
    by_cases h1 : ∃ d, R.Cm x d
    · obtain ⟨d0, h1⟩ := h1
      obtain ⟨m, hm, hmax⟩ := F.Cmax h1
      obtain ⟨Y, _, h, _, h2, h3⟩ := hx.2 m hm
      refine ⟨Y, h, h2, fun y hy hle d hd => ?_⟩
      obtain ⟨m', h4, h5⟩ := F.CmLe hlt hle hd
      have h6 : leR R d m := by
        rcases h5 with rfl | h5
        · exact hmax d h4
        · exact Or.inr ((hmax m' h4).elim (fun e => e ▸ h5) fun h => F.tr h5 h)
      rcases h6 with rfl | h6
      · exact h3
      · obtain ⟨Y', _, h', _, h7, h8⟩ := hy.2 d hd
        exact cmp H D F (h7.dt H D F) (h2.dt H D F) h8 h3 (Or.inr h6)
    · obtain ⟨Y, _, h, _, h2⟩ := neV H D (T := T) (R := R)
      exact ⟨Y, h, h2, fun y hy hle d hd => let ⟨m, h4, _⟩ := F.CmLe hlt hle hd; absurd ⟨m, h4⟩ h1⟩
  obtain ⟨S, hS⟩ := sep_dq H (R := fun (_ : Unit) x => ∀ d, E d T → R.Cm x d → E d Y) (by dx [D.eCm]) () T
  have hSU : ∀ y, Uw E T R y → leR R y x → E y S := fun y hy hle => (hS y).2 ⟨hy.1, fun d _ hd => hYx y hy hle d hd⟩
  have hUS : ∀ y, E y S → Uw E T R y := fun y hy => ⟨((hS y).1 hy).1, fun d hd => ⟨Y, trivial, h, trivial, hY, ((hS y).1 hy).2 d (F.VT (F.CmV hd).2) hd⟩⟩
  obtain ⟨g, hg⟩ := acc_K H D F hY hS x (hSU x hx (Or.inl rfl)) hlt
  refine wr_ti H hg.1 (P := fun y => leR R y x → P y) (Dq.imp (Dq.any (D.ele (by vr) (by vr))) hP) (fun y hy ih hle => ?_) hg (Or.inl rfl)
  refine hp y (hUS y hy) fun z hz hlt' => ?_
  have hzx : leR R z x := Or.inr (hle.elim (fun e => e ▸ hlt') fun h => F.tr hlt' h)
  exact ih z (hSU z hz hzx) hlt' hzx
theorem ti_lev : ∀ (k : ℕ) {P : M → Prop}, Dq E false (fun q : Unit × M => P q.2) → Pg R P (Uw E T R) → ∀ x, Uw E T R x → R.Bd k x → P x := by
  have hT : ∀ x, Uw E T R x → E x T := fun x hx => hx.1
  have hc : ∀ x y, Uw E T R x → E y T → (∀ d, R.Cm y d → R.Cm x d) → Uw E T R y := fun x y hx yT h => ⟨yT, fun d hd => hx.2 d (h d hd)⟩
  have dU := dUw H D F
  intro k
  induction k with
  | zero =>
    intro P hP hp x hx hB
    rcases F.Bd0 hB with rfl | h
    · exact hp _ hx fun y hy hlt => ti0 H D F hP hp y hy hlt
    · exact ti0 H D F hP hp x hx h
  | succ k ih =>
    intro P hP hp x hx hB
    rcases F.BdS hB with rfl | ⟨e, eT, hL, he, hC⟩
    · exact hp _ hx fun y _ hlt => absurd hlt F.z0l
    · refine jp_use H D F hP dU hT hc hp (fun e' he' hle => ?_) x hx.1 hx hL x hx (Or.inl rfl)
      refine ih (P := Jp R P (Uw E T R)) (dJp H D hP dU (by vr)) (jp_prog H D F hP dU hT hc hp) e' he' ?_
      rcases hle with rfl | hle
      exacts [he, F.BdD he hle]
/-- **Transfinite induction along `Uc`.** -/
theorem ti_Uc (P : M → Prop) (hP : Dq E false fun q : Unit × M => P q.2) (h : ∀ ξ, Uc E T R n ξ → (∀ ζ, Uc E T R n ζ → R.lt ζ ξ → P ζ) → P ξ) :
    ∀ ξ, Uc E T R n ξ → P ξ := fun ξ hξ => by
  haveI := H.nonempty
  refine ti_lev H D F n (P := fun x => R.Bd n x → P x) (Dq.imp (Dq.any (D.eBd n (by vr))) hP) (fun x hx ih hB => ?_) ξ ⟨hξ.1, hξ.2.2⟩ hξ.2.1 hξ.2.1
  exact h x ⟨hx.1, hB, hx.2⟩ fun ζ hζ hlt => ih ζ ⟨hζ.1, hζ.2.2⟩ hlt hζ.2.1
end
end ROCF.Ln
