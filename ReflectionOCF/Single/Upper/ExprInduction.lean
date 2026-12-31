import ReflectionOCF.Single.Upper.Universe

/-!
# Transfinite induction along expressions

If induction for definable classes holds along a class `A` of values, it holds along the expressions of height `k` with coefficients in `A`, for each fixed `k` (`ti_ex`). Each level is one jump (Gentzen).
-/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {n : ℕ}
/-- `P` holds up to `x`. -/
def Pl (R : Rl M) (P U : M → Prop) (x : M) : Prop := ∀ y, U y → leR R y x → P y
/-- The jump of `P`. -/
def Jp (R : Rl M) (P U : M → Prop) (e : M) : Prop := ∀ y, U y → ∀ z, U z → R.Sn y e z → Pl R P U y → Pl R P U z
/-- `P` is progressive on `U`. -/
def Pg (R : Rl M) (P U : M → Prop) : Prop := ∀ x, U x → (∀ y, U y → R.lt y x → P y) → P x
/-- Induction along `U` for definable classes. -/
def TIs (E : M → M → Prop) (R : Rl M) (U : M → Prop) : Prop := ∀ P : M → Prop, Dq E false (fun q : Unit × M => P q.2) → Pg R P U → ∀ x, U x → P x
/-- Expressions of height `k` with coefficients in `A`. -/
def Ex (R : Rl M) (A : M → Prop) (k : ℕ) (x : M) : Prop := R.Ob x ∧ R.Bd k x ∧ ∀ c, R.Co x c → A c
theorem TIs.sub {U U' : M → Prop} [Nonempty M] (h : TIs E R U) (hU : ∀ x, U' x → U x) (dU : Dq E false fun q : Unit × M => U' q.2) : TIs E R U' := fun P hP hp x hx =>
  h (fun x => U' x → P x) (Dq.imp dU hP) (fun x _ ih hx' => hp x hx' fun y hy hlt => ih y (hU y hy) hlt hy) x (hU x hx) hx
theorem leR.tr (F : Fc E T R n) {x y z : M} (h : leR R x y) (h' : leR R y z) : leR R x z := by
  rcases h with rfl | h
  · exact h'
  · exact Or.inr (h'.elim (fun e => e ▸ h) fun h' => F.tr h h')
theorem leR.lt (F : Fc E T R n) {x y z : M} (h : leR R x y) (h' : R.lt y z) : R.lt x z := h.elim (fun e => e ▸ h') fun h => F.tr h h'
theorem lt_le (F : Fc E T R n) {x y z : M} (h : R.lt x y) (h' : leR R y z) : R.lt x z := h'.elim (fun e => e ▸ h) fun h' => F.tr h h'

variable (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R n)
section Jump
variable {P U : M → Prop} (hP : Dq E false fun q : Unit × M => P q.2) (hU : Dq E false fun q : Unit × M => U q.2)
include H D hP hU
theorem dPl {Γ : Type} [Ctx M Γ] {f : Γ → M} (hf : Vr f) : Dq E false fun γ => Pl R P U (f γ) := by
  haveI := H.nonempty
  refine Dq.a1 (R := Pl R P U) (Dq.all (R := fun (q : Unit × M) y => U y → leR R y q.2 → P y) ?_) hf
  exact Dq.imp (Dq.a1 hU (by vz)) (Dq.imp (Dq.any (D.ele (by vz) (by vz))) (Dq.a1 hP (by vz)))
theorem dJp {Γ : Type} [Ctx M Γ] {f : Γ → M} (hf : Vr f) : Dq E false fun γ => Jp R P U (f γ) := by
  haveI := H.nonempty
  refine Dq.a1 (R := Jp R P U) (Dq.all (R := fun (q : Unit × M) y => U y → ∀ z, U z → R.Sn y q.2 z → Pl R P U y → Pl R P U z) ?_) hf
  refine Dq.imp (Dq.a1 hU (by vz)) (Dq.all (R := fun (q : (Unit × M) × M) z => U z → R.Sn q.2 q.1.2 z → Pl R P U q.2 → Pl R P U z) ?_)
  exact Dq.imp (Dq.a1 hU (by vz)) (Dq.imp (Dq.any (D.eSn (by vz) (by vz) (by vz))) (Dq.imp (dPl H D hP hU (by vz)) (dPl H D hP hU (by vz))))
include F
variable (hO : ∀ x, U x → R.Ob x) (hs : ∀ y e x, U x → R.Sn y e x → U y)
include hO hs
theorem jp_step (hp : Pg R P U) {e : M} (ih : ∀ x y e', U x → R.Sn y e' x → R.lt e' e → Jp R P U e') : Jp R P U e := by
  haveI := H.nonempty
  intro y hy z hz hS hy'
  have key : ∀ x, E x T → U x → R.lt x z → Pl R P U x := by
    refine F.ind (fun x => U x → R.lt x z → Pl R P U x) (Dq.imp hU (Dq.imp (Dq.any (D.elt (by vz) (by vz))) (dPl H D hP hU (by vz)))) fun x xT ihx hx hlt => ?_
    rcases F.tot (hO x hx) (hO y hy) with h | rfl | h
    · exact fun w hw hle => hy' w hw (Or.inr (hle.lt F h))
    · exact hy'
    · obtain ⟨x', e', h1, h2, h3⟩ := F.mid hS h hlt
      obtain ⟨t1, t2, _, h4, h5, h6⟩ := F.SnT h1
      have ux' := hs x' e' x hx h1
      exact ih x x' e' hx h1 h2 x' ux' x hx h1 (ihx x' (F.ObT t1) h5 ux' (F.tr h4 hlt))
  intro w hw hle
  have hlt : ∀ w, U w → R.lt w z → P w := fun w hw h => key w (F.ObT (hO w hw)) hw h w hw (Or.inl rfl)
  rcases hle with rfl | hle
  · exact hp w hw hlt
  · exact hlt w hw hle
theorem jp_all (hp : Pg R P U) (h : ∀ x y e, U x → R.Sn y e x → Jp R P U e) : ∀ x, E x T → U x → Pl R P U x := by
  haveI := H.nonempty
  refine F.ind (fun x => U x → Pl R P U x) (Dq.imp hU (dPl H D hP hU (by vz))) fun x xT ih hx => ?_
  by_cases h0 : x = R.z0
  · subst h0
    intro w hw hle
    rcases hle with rfl | hle
    · exact hp _ hw fun y _ hlt => absurd hlt F.z0l
    · exact absurd hle F.z0l
  · obtain ⟨y, e, h1⟩ := F.dec (hO x hx) h0
    obtain ⟨t1, _, _, _, h5, _⟩ := F.SnT h1
    have uy := hs y e x hx h1
    exact h x y e hx h1 y uy x hx h1 (ih y (F.ObT t1) h5 uy)
end Jump
include H D F
theorem dEx {A : M → Prop} (dA : Dq E false fun q : Unit × M => A q.2) (k : ℕ) : Dq E false fun q : Unit × M => Ex R A k q.2 := by
  haveI := H.nonempty
  refine Dq.and (Dq.any (D.eOb (by vz))) (Dq.and (Dq.any (D.eBd k (by vz))) ?_)
  exact Dq.all (R := fun (q : Unit × M) c => R.Co q.2 c → A c) (Dq.imp (Dq.any (D.eCo (by vz) (by vz))) (Dq.a1 dA (by vz)))
/-- **Induction along expressions.** -/
theorem ti_ex {A : M → Prop} (dA : Dq E false fun q : Unit × M => A q.2) (hA : TIs E R A) : ∀ k, k ≤ n → TIs E R (Ex R A k) := by
  haveI := H.nonempty
  intro k
  induction k with
  | zero =>
    intro _ P hP hp x hx
    refine hp x hx fun y _ hlt => ?_
    rw [F.Bd0 hx.2.1] at hlt
    exact absurd hlt F.z0l
  | succ k ih =>
    intro hk P hP hp x hx
    have dU := dEx H D F dA (k + 1)
    have hO : ∀ x, Ex R A (k + 1) x → R.Ob x := fun x hx => hx.1
    have hs : ∀ y e x, Ex R A (k + 1) x → R.Sn y e x → Ex R A (k + 1) y := fun y e x hx hS =>
      let ⟨t1, _, _, h4, _, h6⟩ := F.SnT hS
      ⟨t1, F.BdD hk hx.2.1 h4, fun c hc => hx.2.2 c (h6 c (Or.inl hc))⟩
    have mo : ∀ {x y e a b}, Ex R A (k + 1) x → R.Sn y e x → R.Mo a b e → Ex R A k a ∧ A b := fun {x y e a b} hx hS hM =>
      let ⟨_, _, _, _, _, h6⟩ := F.SnT hS
      let ⟨m1, m2, m3⟩ := F.moT hM
      ⟨⟨m1, F.BdM (by omega) hx.2.1 hS hM, fun c hc => hx.2.2 c (h6 c (Or.inr (m3 c hc)))⟩, hx.2.2 b (h6 b (Or.inr m2))⟩
    have dJ : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E false fun γ => ∀ e, R.Mo (f γ) (g γ) e → Jp R P (Ex R A (k + 1)) e := fun hf hg =>
      Dq.a2 (R := fun a b => ∀ e, R.Mo a b e → Jp R P (Ex R A (k + 1)) e) (Dq.all (R := fun (q : (Unit × M) × M) e => R.Mo q.1.2 q.2 e → Jp R P (Ex R A (k + 1)) e)
        (Dq.imp (Dq.any (D.eMo (by vz) (by vz) (by vz))) (dJp H D hP dU (by vz)))) hf hg
    have hJ : ∀ a, Ex R A k a → ∀ b, A b → ∀ e, R.Mo a b e → Jp R P (Ex R A (k + 1)) e := by
      refine ih (by omega) (fun a => ∀ b, A b → ∀ e, R.Mo a b e → Jp R P (Ex R A (k + 1)) e) ?_ fun a ha ih1 => ?_
      · exact Dq.all (R := fun (q : Unit × M) b => A b → ∀ e, R.Mo q.2 b e → Jp R P (Ex R A (k + 1)) e) (Dq.imp (Dq.a1 dA (by vz)) (dJ (by vz) (by vz)))
      refine hA (fun b => ∀ e, R.Mo a b e → Jp R P (Ex R A (k + 1)) e) (dJ (f := fun _ => a) (by vz) (by vz)) fun b hb ih2 e he => ?_
      refine jp_step H D F hP dU hO hs hp fun x y e' hx hS hlt => ?_
      obtain ⟨a', b', he'⟩ := F.moE hS
      obtain ⟨h1, h2⟩ := mo hx hS he'
      rcases F.moL he he' hlt with h | ⟨rfl, h⟩
      · exact ih1 a' h1 h b' h2 e' he'
      · exact ih2 b' h2 h e' he'
    refine jp_all H D F hP dU hO hs hp (fun x y e hx hS => ?_) x (F.ObT hx.1) hx x hx (Or.inl rfl)
    obtain ⟨a, b, he⟩ := F.moE hS
    obtain ⟨h1, h2⟩ := mo hx hS he
    exact hJ a h1 b h2 e he
end
end ROCF.Sw
