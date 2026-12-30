import Mathlib.Tactic.FinCases
import ReflectionOCF.LowerBound.Definability.HereditarilyFinite

/-!
# Tools for arguments inside a model of `KP + Π_N`-reflection

The tactic `dq` (a relation is `Δ₀`), unions and `Δ₀`-collection, truth in a set `a`, and images of relations under an injection.
-/
namespace ROCF
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-- One atom from the definability fact `t`. -/
macro "dqa" t:term : tactic => `(tactic| first
  | with_reducible exact $t (by vr) (by vr) | with_reducible exact $t (by vr) (by vr) (by vr) | with_reducible exact $t (by vr))
/-- One step of a proof of definability. -/
macro "dq1" : tactic => `(tactic| first
  | with_reducible exact Dq.mem (by vr) (by vr) | with_reducible exact Dq.eq (by vr) (by vr)
  | with_reducible refine Dq.and ?_ ?_ | with_reducible refine Dq.or ?_ ?_ | with_reducible refine Dq.iff ?_ ?_ | with_reducible refine Dq.bex (by vr) ?_ | with_reducible refine Dq.ball (by vr) ?_
  | with_reducible refine Dq.not ?_ | with_reducible refine Dq.imp ?_ ?_ | with_reducible refine Dq.ex ?_ | with_reducible refine Dq.all ?_)
/-- Definability by the closure lemmas, from a list of facts for the atoms. -/
syntax "dq" "[" term,* "]" : tactic
macro_rules
  | `(tactic| dq []) => `(tactic| repeat' dq1)
  | `(tactic| dq [$a]) => `(tactic| repeat' first | dqa $a | dq1)
  | `(tactic| dq [$a, $b]) => `(tactic| repeat' first | dqa $a | dqa $b | dq1)
  | `(tactic| dq [$a, $b, $c]) => `(tactic| repeat' first | dqa $a | dqa $b | dqa $c | dq1)
  | `(tactic| dq [$a, $b, $c, $d]) => `(tactic| repeat' first | dqa $a | dqa $b | dqa $c | dqa $d | dq1)

section
variable {M : Type} {E : M → M → Prop} [Nonempty M]
theorem d_up {Γ : Type} [Ctx M Γ] {f g l : Γ → M} (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => Up E (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Up E) ?_ hf hg hl
  refine Dq.cg (R := fun q : ((Unit × M) × M) × M => (E q.1.2 q.1.1.2 ∧ E q.2 q.1.1.2) ∧ ∀ u, E u q.1.1.2 → u = q.1.2 ∨ u = q.2) (fun q => ?_) (by dq [])
  exact ⟨fun h u => ⟨h.2 u, by rintro (rfl | rfl); exacts [h.1.1, h.1.2]⟩, fun h => ⟨⟨(h _).2 (Or.inl rfl), (h _).2 (Or.inr rfl)⟩, fun u => (h u).1⟩⟩
theorem d_pr {Γ : Type} [Ctx M Γ] {f g l : Γ → M} (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => Pr E (f γ) (g γ) (l γ) := by
  refine Dq.a3 (R := Pr E) ?_ hf hg hl
  unfold Pr; dq [d_up]
end
end ROCF
namespace ROCF.Lb
open Fml
set_option linter.unusedVariables false
syntax "dx" "[" term,* "]" : tactic
macro_rules
  | `(tactic| dx [$as,*]) => `(tactic| repeat' first $[| dqa $as]* | dq1)
macro "utt" t:term : tactic => `(tactic| first | exact $t _ _ _ _ _ | exact $t _ _ _ _ | exact $t _ _ _ _ _ _ | exact Un.s1 $t _ | exact Un.s2 $t _ _ | exact Un.s3 $t _ _ _)
syntax "uf" "[" term,* "]" : tactic
macro_rules
  | `(tactic| uf [$as,*]) => `(tactic| repeat' first $[| utt $as]* | un1)
section
variable {M : Type} {E : M → M → Prop} (H : ModelKPRef E 3)
include H
theorem un_ex (a : M) : ∃ b, ∀ u, E u b ↔ ∃ x, E x a ∧ E u x := by
  haveI := H.nonempty
  obtain ⟨z, hz⟩ := H.union a
  obtain ⟨b, hb⟩ := sep_dq H (R := fun (_ : Unit) u => ∃ x, E x a ∧ E u x) (by dq []) () z
  exact ⟨b, fun u => (hb u).trans ⟨fun h => h.2, fun h => ⟨let ⟨x, h1, h2⟩ := h; hz x h1 u h2, h⟩⟩⟩
/-- `Δ₀`-collection. -/
theorem coll_dq {R : M → M → Prop} (hR : Dq E true fun q : (Unit × M) × M => R q.1.2 q.2) (a : M) (h : ∀ x, E x a → ∃ y, R x y) :
    ∃ v, ∀ x, E x a → ∃ y, E y v ∧ R x y := by
  haveI := H.nonempty
  obtain ⟨n, φ, v, h1, h2, h3⟩ := (by with_unfolding_all exact hR : ∃ (n : ℕ) (φ : Fml n) (v : Fin n → (Unit × M) × M → M), (true = true → Fml.IsDelta0 φ) ∧
    (∀ i, Ctx.Vr (v i)) ∧ ∀ γ, Fml.Sat E φ (fun i => v i γ) ↔ R γ.1.2 γ.2)
  obtain ⟨ρ, f, hf, hc⟩ := split_v v h2 (Classical.arbitrary M)
  obtain ⟨ρ', f', hf', hc'⟩ := split_v f hf (Classical.arbitrary M)
  let σ : Fin n → Fin (n + 2) := fun i => (Fin.cons 0 (fun j => Fin.succ (ρ' j)) : Fin (n + 1) → Fin (n + 2)) (ρ i)
  have key : ∀ x y, Fml.Sat E (φ.ren σ) (Fin.cons y (Fin.cons x (fun i => f' i ()) : Fin (n + 1) → M) : Fin (n + 2) → M) ↔ R x y := by
    intro x y
    rw [Fml.sat_ren, ← h3 (((), x), y), ← hc ((), x) y]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    simp only [Function.comp, σ]
    refine Fin.cases rfl (fun j => ?_) (ρ i)
    have := congrFun (hc' () x) j
    simpa using this
  obtain ⟨v, hv⟩ := H.delta0_coll n (φ.ren σ) ((h1 rfl).ren _) (fun i => f' i ()) a fun x hx => by
    obtain ⟨y, hy⟩ := h x hx; exact ⟨y, (key x y).2 hy⟩
  exact ⟨v, fun x hx => by obtain ⟨y, h1, h2⟩ := hv x hx; exact ⟨y, h1, (key x y).1 h2⟩⟩
end
section
variable {A B : Type} (i : A → B)
def im1 (P : A → Prop) (x : B) : Prop := ∃ a, x = i a ∧ P a
def im2 (P : A → A → Prop) (x y : B) : Prop := ∃ a b, x = i a ∧ y = i b ∧ P a b
def im3 (P : A → A → A → Prop) (x y z : B) : Prop := ∃ a b c, x = i a ∧ y = i b ∧ z = i c ∧ P a b c
end
section
variable {A B : Type} {i : A → B} (hi : Function.Injective i)
include hi
theorem I1 {P : A → Prop} {a} : im1 i P (i a) ↔ P a := ⟨fun ⟨_, h, h1⟩ => hi h ▸ h1, fun h => ⟨_, rfl, h⟩⟩
theorem I2 {P : A → A → Prop} {a b} : im2 i P (i a) (i b) ↔ P a b := ⟨fun ⟨_, _, h, h', h1⟩ => by rw [hi h, hi h']; exact h1, fun h => ⟨_, _, rfl, rfl, h⟩⟩
theorem I3 {P : A → A → A → Prop} {a b c} : im3 i P (i a) (i b) (i c) ↔ P a b c :=
  ⟨fun ⟨_, _, _, h, h', h'', h1⟩ => by rw [hi h, hi h', hi h'']; exact h1, fun h => ⟨_, _, _, rfl, rfl, rfl, h⟩⟩
theorem I2l {P : A → A → Prop} {a y} (h : im2 i P (i a) y) : ∃ b, y = i b ∧ P a b := by obtain ⟨_, b, h, h', h1⟩ := h; exact ⟨b, h', hi h ▸ h1⟩
theorem I2r {P : A → A → Prop} {x b} (h : im2 i P x (i b)) : ∃ a, x = i a ∧ P a b := by obtain ⟨a, _, h, h', h1⟩ := h; exact ⟨a, h, hi h' ▸ h1⟩
end
section
variable {M : Type} {E : M → M → Prop}
theorem dq_fin {Γ : Type} [Ctx M Γ] {a : M} [Nonempty M] : ∀ {k : ℕ} (f : Fin k → Γ → M), (∀ i, Vr (f i)) → Dq E true fun γ => ∀ i, E (f i γ) a
  | 0, f, _ => (Dq.eq (E := E) (b := true) (f := fun _ : Γ => a) (g := fun _ => a) (Ctx.c a) (Ctx.c a)).cg fun γ => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | k + 1, f, h => ((Dq.mem (h 0) (Ctx.c a)).and (dq_fin (fun i => f i.succ) fun i => h i.succ)).cg fun γ =>
      ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩
/-- Truth in `a` is `Δ₀`. -/
theorem rl [Nonempty M] {a : M} : ∀ {k : ℕ} (φ : Fml k) {Γ : Type} [Ctx M Γ] (f : Fin k → Γ → M), (∀ i, Vr (f i)) →
    Dq E true fun γ => ∃ h : ∀ i, E (f i γ) a, Sat (inner E a) φ fun i => ⟨f i γ, h i⟩ := by
  intro k φ
  induction φ with
  | mem i j => exact fun f h => ((dq_fin f h).and (Dq.mem (h i) (h j))).cg fun γ => ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, h1⟩ => ⟨h, h1⟩⟩
  | eq i j =>
    exact fun f h => ((dq_fin f h).and (Dq.eq (h i) (h j))).cg fun γ => ⟨fun h => ⟨h.1, Subtype.ext h.2⟩, fun ⟨h, h1⟩ => ⟨h, congrArg Subtype.val h1⟩⟩
  | neg φ ih =>
    exact fun f h => ((dq_fin f h).and (ih f h).not).cg fun γ => ⟨fun h => ⟨h.1, fun h1 => h.2 ⟨h.1, h1⟩⟩, fun ⟨h, h1⟩ => ⟨h, fun ⟨_, h2⟩ => h1 h2⟩⟩
  | and φ ψ h1 h2 =>
    exact fun f h => ((h1 f h).and (h2 f h)).cg fun γ => ⟨fun ⟨⟨h, h1⟩, _, h2⟩ => ⟨h, h1, h2⟩, fun ⟨h, h1, h2⟩ => ⟨⟨h, h1⟩, h, h2⟩⟩
  | @all k φ ih =>
    intro Γ _ f h
    have h1 := ih (Γ := Γ × M) (Fin.cons Prod.snd fun i q => f i q.1) (fun i => Fin.cases Ctx.Vr.z (fun i => (h i).s) i)
    refine ((dq_fin (a := a) f h).and (Dq.ball (R := fun γ x => ∃ h : ∀ i, E ((Fin.cons Prod.snd (fun i q => f i q.1) : Fin (k + 1) → Γ × M → M) i (γ, x)) a,
      Sat (inner E a) φ fun i => ⟨(Fin.cons Prod.snd (fun i q => f i q.1) : Fin (k + 1) → Γ × M → M) i (γ, x), h i⟩) (Ctx.c a) h1)).cg fun γ => ?_
    have key : ∀ (h : ∀ i, E (f i γ) a) (x : M) (hx : E x a) (h' : ∀ i, E ((Fin.cons Prod.snd (fun i q => f i q.1) : Fin (k + 1) → Γ × M → M) i (γ, x)) a),
        (fun i => (⟨(Fin.cons Prod.snd (fun i q => f i q.1) : Fin (k + 1) → Γ × M → M) i (γ, x), h' i⟩ : {y // E y a})) = Fin.cons ⟨x, hx⟩ fun i => ⟨f i γ, h i⟩ := by
      intro h x hx h'; funext i; refine Fin.cases rfl (fun i => rfl) i
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun x => ?_⟩
      obtain ⟨h4, h5⟩ := h3 x.1 x.2
      rwa [key h2 x.1 x.2 h4] at h5
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun x hx => ⟨fun i => Fin.cases hx h2 i, ?_⟩⟩
      rw [key h2 x hx]; exact h3 ⟨x, hx⟩

abbrev In (E : M → M → Prop) (a : M) : Type := {y // E y a}
end
end ROCF.Lb
