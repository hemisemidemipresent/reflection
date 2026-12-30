import ReflectionOCF.UpperBound.Models.RankingInUniverse

/-!
# Definability inside models of `KP + Π_n`-reflection

Tools for arguments carried out inside an arbitrary model `(M, E)`. `Dq E true R`: the relation `R` on `M` is `Δ₀` with parameters;
`Dq E false R`: it is first-order definable with parameters. `LV E b k R`: the relation `R B`, where `B` is the range of the unbounded
quantifiers, is `Π_k` (`b = true`) or `Σ_k` with parameters. Closure lemmas replace the manipulation of formulas. `refl_lv` is the
reflection scheme, `sep_dq` separation, `ind_dq` foundation in these terms.

Relations live on contexts `Γ = (…(Unit × M) × …) × M`; `Vr` singles out the variables and constants.
-/
namespace ROCF
open Fml
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Fml
def ren : {n m : ℕ} → (Fin n → Fin m) → Fml n → Fml m
  | _, _, f, mem i j => mem (f i) (f j)
  | _, _, f, eq i j => eq (f i) (f j)
  | _, _, f, neg φ => neg (φ.ren f)
  | _, _, f, and φ ψ => and (φ.ren f) (ψ.ren f)
  | _, _, f, all φ => all (φ.ren (Fin.cons 0 (Fin.succ ∘ f)))
theorem sat_ren {M : Type*} {E : M → M → Prop} : ∀ {n m : ℕ} (f : Fin n → Fin m) (φ : Fml n) (e : Fin m → M),
    Sat E (φ.ren f) e ↔ Sat E φ (e ∘ f)
  | _, _, f, mem i j, e => Iff.rfl
  | _, _, f, eq i j, e => Iff.rfl
  | _, _, f, neg φ, e => not_congr (sat_ren f φ e)
  | _, _, f, and φ ψ, e => and_congr (sat_ren f φ e) (sat_ren f ψ e)
  | _, _, f, all φ, e => forall_congr' fun x => by rw [sat_ren, G.cons_comp]
theorem ren_ball {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) (φ : Fml (n + 1)) :
    (ball i φ).ren f = ball (f i) (φ.ren (Fin.cons 0 (Fin.succ ∘ f))) := by simp [ball, ren]
theorem IsDelta0.ren {n : ℕ} {φ : Fml n} (h : IsDelta0 φ) : ∀ {m : ℕ} (f : Fin n → Fin m), IsDelta0 (φ.ren f) := by
  induction h with
  | mem i j => exact fun f => .mem _ _
  | eq i j => exact fun f => .eq _ _
  | neg _ ih => exact fun f => .neg (ih f)
  | and _ _ h1 h2 => exact fun f => .and (h1 f) (h2 f)
  | ball i _ ih => intro m f; rw [ren_ball]; exact .ball _ (ih _)
theorem Levy.ren {b : Bool} {k n : ℕ} {φ : Fml n} (h : Levy b k φ) : ∀ {m : ℕ} (f : Fin n → Fin m), Levy b k (φ.ren f) := by
  induction h with
  | zero b h => exact fun f => .zero _ (h.ren f)
  | all _ ih => exact fun f => .all (ih _)
  | ex _ ih => exact fun f => .ex (ih _)
  | step _ ih => exact fun f => .step (ih f)
theorem sat_ball' {M : Type*} {E : M → M → Prop} {n : ℕ} {i : Fin n} {φ : Fml (n + 1)} {e : Fin n → M} :
    Sat E (ball i φ) e ↔ ∀ x, E x (e i) → Sat E φ (Fin.cons x e : Fin (n + 1) → M) := by
  simp only [ball, Sat, not_and, not_not, Fin.cons_zero, Fin.cons_succ]
theorem sat_ex' {M : Type*} {E : M → M → Prop} {n : ℕ} {φ : Fml (n + 1)} {e : Fin n → M} :
    Sat E (ex φ) e ↔ ∃ x, Sat E φ (Fin.cons x e : Fin (n + 1) → M) := by
  simp only [ex, Sat, not_forall, not_not]
theorem sat_up {M : Type*} {E : M → M → Prop} {n : ℕ} (ψ : Fml n) (x : M) (e : Fin n → M) :
    Sat E (ψ.ren Fin.succ) (Fin.cons x e : Fin (n + 1) → M) ↔ Sat E ψ e := by rw [sat_ren]; rfl

/-! ## The Lévy classes are closed under negation and conjunction, up to equivalence -/

theorem Levy.not {b : Bool} {k n : ℕ} {φ : Fml n} (h : Levy b k φ) : ∃ χ : Fml n, Levy (!b) k χ ∧
    ∀ (N : Type) (e : N → N → Prop) (v : Fin n → N), Sat e χ v ↔ ¬ Sat e φ v := by
  induction h with
  | zero b h => exact ⟨_, .zero _ h.neg, fun N e v => Iff.rfl⟩
  | all _ ih =>
    obtain ⟨χ, h1, h2⟩ := ih
    refine ⟨Fml.ex χ, .ex h1, fun N e v => ?_⟩
    rw [sat_ex']; simp only [h2, Sat, not_forall]
  | ex _ ih =>
    obtain ⟨χ, h1, h2⟩ := ih
    refine ⟨Fml.all χ, .all h1, fun N e v => ?_⟩
    rw [sat_ex']; simp only [h2, Sat, not_exists]
  | step _ ih => obtain ⟨χ, h1, h2⟩ := ih; exact ⟨χ, .step h1, h2⟩

/-- `ψ` can be joined to `φ`. -/
def Conj (b : Bool) (k : ℕ) {n : ℕ} (φ ψ : Fml n) : Prop := ∃ χ : Fml n, Levy b k χ ∧
  ∀ (N : Type) (e : N → N → Prop), Nonempty N → ∀ v : Fin n → N, Sat e χ v ↔ Sat e φ v ∧ Sat e ψ v
theorem Conj.symm {b : Bool} {k n : ℕ} {φ ψ : Fml n} (h : Conj b k φ ψ) : Conj b k ψ φ := by
  obtain ⟨χ, h1, h2⟩ := h; exact ⟨χ, h1, fun N e hN v => (h2 N e hN v).trans and_comm⟩
theorem Conj.st {b : Bool} {k n : ℕ} {φ ψ : Fml n} (h : Conj (!b) k φ ψ) : Conj b (k + 1) φ ψ := by
  obtain ⟨χ, h1, h2⟩ := h; exact ⟨χ, .step h1, h2⟩
theorem Conj.al {k n : ℕ} {φ : Fml n} {ψ : Fml (n + 1)} (h : Conj true (k + 1) (φ.ren Fin.succ) ψ) : Conj true (k + 1) φ (all ψ) := by
  obtain ⟨χ, h1, h2⟩ := h
  refine ⟨all χ, .all h1, fun N e hN v => ?_⟩
  simp only [Sat, h2 N e hN, sat_up]
  exact ⟨fun h => ⟨(h hN.some).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
theorem Conj.exi {k n : ℕ} {φ : Fml n} {ψ : Fml (n + 1)} (h : Conj false (k + 1) (φ.ren Fin.succ) ψ) : Conj false (k + 1) φ (ex ψ) := by
  obtain ⟨χ, h1, h2⟩ := h
  refine ⟨ex χ, .ex h1, fun N e hN v => ?_⟩
  simp only [sat_ex', h2 N e hN, sat_up]
  exact ⟨fun ⟨x, h⟩ => ⟨h.1, x, h.2⟩, fun ⟨h, x, h'⟩ => ⟨x, h, h'⟩⟩
theorem conj0 {b : Bool} {k n : ℕ} {ψ : Fml n} (h : Levy b k ψ) : ∀ φ : Fml n, IsDelta0 φ → Conj b k φ ψ := by
  induction h with
  | zero b h => exact fun φ hφ => ⟨and φ _, .zero _ (hφ.and h), fun N e _ v => Iff.rfl⟩
  | all _ ih => exact fun φ hφ => (ih _ (hφ.ren _)).al
  | ex _ ih => exact fun φ hφ => (ih _ (hφ.ren _)).exi
  | step _ ih => exact fun φ hφ => (ih φ hφ).st
theorem conj_step {b : Bool} {k : ℕ} (IH : ∀ (b : Bool) {n : ℕ} (φ ψ : Fml n), Levy b k φ → Levy b k ψ → Conj b k φ ψ) {l n : ℕ} {ψ : Fml n}
    (h : Levy b l ψ) : l = k + 1 → ∀ φ : Fml n, Levy (!b) k φ → Conj b l φ ψ := by
  induction h with
  | zero b h => intro h; cases h
  | all _ ih => exact fun hl φ hφ => (ih hl _ (hφ.ren _)).al
  | ex _ ih => exact fun hl φ hφ => (ih hl _ (hφ.ren _)).exi
  | step h _ => intro hl φ hφ; cases hl; exact (IH _ φ _ hφ h).st
theorem conj_all {k : ℕ} (IH : ∀ (b : Bool) {n : ℕ} (φ ψ : Fml n), Levy b k φ → Levy b k ψ → Conj b k φ ψ) {b : Bool} {l n : ℕ} {φ : Fml n}
    (h : Levy b l φ) : l = k + 1 → ∀ ψ : Fml n, Levy b l ψ → Conj b l φ ψ := by
  induction h with
  | zero b h => intro h; cases h
  | all _ ih => exact fun hl ψ hψ => (ih hl _ (hψ.ren _)).symm.al.symm
  | ex _ ih => exact fun hl ψ hψ => (ih hl _ (hψ.ren _)).symm.exi.symm
  | step h _ => intro hl ψ hψ; cases hl; exact conj_step IH hψ rfl _ h
theorem Levy.conj : ∀ (k : ℕ) (b : Bool) {n : ℕ} (φ ψ : Fml n), Levy b k φ → Levy b k ψ → Conj b k φ ψ
  | 0, b, _, φ, ψ, h1, h2 => by cases h1 with | zero _ h1 => exact conj0 h2 _ h1
  | k + 1, b, _, φ, ψ, h1, h2 => conj_all (Levy.conj k) h1 rfl ψ h2
end Fml

/-! ## Contexts -/

/-- `Γ` is a context over `M`; `Vr f`: `f` is a variable or a constant. -/
class Ctx (M : Type) (Γ : Type) where
  Vr : (Γ → M) → Prop
  c : ∀ a, Vr fun _ => a
instance (M : Type) : Ctx M Unit := ⟨fun _ => True, fun _ => trivial⟩
instance (M Γ : Type) [Ctx M Γ] : Ctx M (Γ × M) :=
  ⟨fun v => v = Prod.snd ∨ ∃ f, Ctx.Vr f ∧ v = f ∘ Prod.fst, fun a => Or.inr ⟨fun _ => a, Ctx.c a, rfl⟩⟩
export Ctx (Vr)
section
variable {M Γ Δ : Type} [Ctx M Γ] [Ctx M Δ]
theorem Ctx.Vr.z : Vr (M := M) fun q : Γ × M => q.2 := Or.inl rfl
theorem Ctx.Vr.s {f : Γ → M} (h : Vr f) : Vr (M := M) fun q : Γ × M => f q.1 := Or.inr ⟨f, h, rfl⟩
/-- Substitutions. -/
def Sb (M : Type) {Γ Δ : Type} [Ctx M Γ] [Ctx M Δ] (σ : Γ → Δ) : Prop := ∀ v : Δ → M, Vr v → Vr fun γ => v (σ γ)
theorem Sb.u : Sb M fun _ : Γ => () := fun v _ => Ctx.c (v ())
theorem Sb.p {σ : Γ → Δ} (h : Sb M σ) {f : Γ → M} (hf : Vr f) : Sb M fun γ => (σ γ, f γ) := by
  rintro v (rfl | ⟨g, hg, rfl⟩)
  · exact hf
  · exact h g hg
end

section Dq
variable {M : Type} (E : M → M → Prop)
/-- Definable with parameters; by a `Δ₀` formula if `b = true`. -/
def Dq (b : Bool) {Γ : Type} [Ctx M Γ] (R : Γ → Prop) : Prop :=
  ∃ (n : ℕ) (φ : Fml n) (v : Fin n → Γ → M), (b = true → IsDelta0 φ) ∧ (∀ i, Vr (v i)) ∧ ∀ γ, Sat E φ (fun i => v i γ) ↔ R γ
/-- `Π_k` or `Σ_k` with parameters; `R B` is the relation with unbounded quantifiers restricted to `B`. -/
def LV (b : Bool) (k : ℕ) {Γ : Type} [Ctx M Γ] (R : (M → Prop) → Γ → Prop) : Prop :=
  ∃ (n : ℕ) (φ : Fml n) (v : Fin n → Γ → M), Levy b k φ ∧ (∀ i, Vr (v i)) ∧ (∀ γ, Sat E φ (fun i => v i γ) ↔ R (fun _ => True) γ) ∧
    ∀ A, (∀ x, E x A → ∀ y, E y x → E y A) → (∃ x, E x A) → ∀ γ (h : ∀ i, E (v i γ) A),
      Sat (inner E A) φ (fun i => ⟨v i γ, h i⟩) ↔ R (fun x => E x A) γ
variable {E} {b : Bool} {k : ℕ} {Γ Δ : Type} [Ctx M Γ] [Ctx M Δ]

theorem Dq.cg {R S : Γ → Prop} (h : ∀ γ, R γ ↔ S γ) (hR : Dq E b R) : Dq E b S := by
  rwa [show S = R from funext fun γ => propext (h γ).symm]
theorem LV.cg {R S : (M → Prop) → Γ → Prop} (h : ∀ B γ, R B γ ↔ S B γ) (hR : LV E b k R) : LV E b k S := by
  rwa [show S = R from funext fun B => funext fun γ => propext (h B γ).symm]
theorem Dq.any {R : Γ → Prop} (h : Dq E true R) : Dq E b R := by
  obtain ⟨n, φ, v, h1, h2⟩ := h; exact ⟨n, φ, v, fun _ => h1 rfl, h2⟩
theorem Dq.mem {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E b fun γ => E (f γ) (g γ) :=
  ⟨2, .mem 0 1, ![f, g], fun _ => .mem _ _, fun i => by refine Fin.cases hf (fun i => ?_) i; rw [Subsingleton.elim i 0]; exact hg, fun γ => Iff.rfl⟩
theorem Dq.eq {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E b fun γ => f γ = g γ :=
  ⟨2, .eq 0 1, ![f, g], fun _ => .eq _ _, fun i => by refine Fin.cases hf (fun i => ?_) i; rw [Subsingleton.elim i 0]; exact hg, fun γ => Iff.rfl⟩
theorem Dq.not {R : Γ → Prop} (h : Dq E b R) : Dq E b fun γ => ¬ R γ := by
  obtain ⟨n, φ, v, h1, h2, h3⟩ := h
  exact ⟨n, .neg φ, v, fun h => (h1 h).neg, h2, fun γ => not_congr (h3 γ)⟩
theorem Dq.and {R S : Γ → Prop} (h : Dq E b R) (h' : Dq E b S) : Dq E b fun γ => R γ ∧ S γ := by
  obtain ⟨n, φ, v, h1, h2, h3⟩ := h
  obtain ⟨m, ψ, w, h1', h2', h3'⟩ := h'
  refine ⟨n + m, .and (φ.ren (Fin.castAdd m)) (ψ.ren (Fin.natAdd n)), Fin.addCases v w, fun h => ((h1 h).ren _).and ((h1' h).ren _),
    fun i => Fin.addCases (fun i => by simpa using h2 i) (fun i => by simpa using h2' i) i, fun γ => ?_⟩
  simp only [Sat, Fml.sat_ren]
  refine and_congr ((iff_of_eq (congrArg _ ?_)).trans (h3 γ)) ((iff_of_eq (congrArg _ ?_)).trans (h3' γ)) <;> funext i <;> simp

/-- Splitting off the last variable. -/
theorem split_v {n : ℕ} (v : Fin n → Γ × M → M) (h : ∀ i, Vr (v i)) (a : M) : ∃ (ρ : Fin n → Fin (n + 1)) (f : Fin n → Γ → M), (∀ i, Vr (f i)) ∧
    ∀ γ x, (Fin.cons x (fun i => f i γ) : Fin (n + 1) → M) ∘ ρ = fun i => v i (γ, x) := by
  classical
  have : ∀ i, ∃ (r : Fin (n + 1)) (f : Γ → M), Vr f ∧ ((v i = Prod.snd ∧ r = 0) ∨ (v i = f ∘ Prod.fst ∧ r = i.succ)) := by
    intro i
    rcases h i with h | ⟨f, hf, h⟩
    · exact ⟨0, fun _ => a, Ctx.c a, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨i.succ, f, hf, Or.inr ⟨h, rfl⟩⟩
  choose ρ f hf h1 using this
  refine ⟨ρ, f, hf, fun γ x => funext fun i => ?_⟩
  rcases h1 i with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp [h2, h3]

theorem Dq.all' [Nonempty M] {R : Γ × M → Prop} (h : Dq E false R) : Dq E false fun γ => ∀ x, R (γ, x) := by
  obtain ⟨n, φ, v, _, h2, h3⟩ := h
  obtain ⟨ρ, f, hf, hc⟩ := split_v v h2 (Classical.arbitrary M)
  refine ⟨n, .all (φ.ren ρ), f, fun h => (by cases h), hf, fun γ => forall_congr' fun x => ?_⟩
  rw [Fml.sat_ren, hc, h3]
theorem Dq.ball' [Nonempty M] {R : Γ × M → Prop} {g : Γ → M} (hg : Vr g) (h : Dq E b R) : Dq E b fun γ => ∀ x, E x (g γ) → R (γ, x) := by
  obtain ⟨n, φ, v, h1, h2, h3⟩ := h
  obtain ⟨ρ, f, hf, hc⟩ := split_v v h2 (Classical.arbitrary M)
  refine ⟨n + 1, .ball 0 (φ.ren ((Fin.cons 0 (Fin.succ ∘ Fin.succ) : Fin (n + 1) → Fin (n + 2)) ∘ ρ)), Fin.cons g f, fun h => .ball _ ((h1 h).ren _),
    fun i => Fin.cases hg hf i, fun γ => ?_⟩
  rw [Fml.sat_ball']
  refine forall_congr' fun x => imp_congr Iff.rfl ?_
  rw [Fml.sat_ren, ← h3 (γ, x), ← hc γ x]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  simp only [Function.comp]
  refine Fin.cases rfl (fun j => ?_) (ρ i)
  simp
theorem Dq.sb {R : Δ → Prop} (h : Dq E b R) {σ : Γ → Δ} (hσ : Sb M σ) : Dq E b fun γ => R (σ γ) := by
  obtain ⟨n, φ, v, h1, h2, h3⟩ := h
  exact ⟨n, φ, fun i γ => v i (σ γ), h1, fun i => hσ _ (h2 i), fun γ => h3 _⟩
end Dq

section Dq2
variable {M : Type} {E : M → M → Prop} {b : Bool} {k : ℕ} {Γ : Type} [Ctx M Γ]
theorem Dq.imp {R S : Γ → Prop} (h : Dq E b R) (h' : Dq E b S) : Dq E b fun γ => R γ → S γ :=
  (h.and h'.not).not.cg fun γ => by tauto
theorem Dq.or {R S : Γ → Prop} (h : Dq E b R) (h' : Dq E b S) : Dq E b fun γ => R γ ∨ S γ :=
  (h.not.and h'.not).not.cg fun γ => by tauto
theorem Dq.iff {R S : Γ → Prop} (h : Dq E b R) (h' : Dq E b S) : Dq E b fun γ => R γ ↔ S γ :=
  ((h.imp h').and (h'.imp h)).cg fun γ => by tauto
theorem Dq.all [Nonempty M] {R : Γ → M → Prop} (h : Dq E false fun q : Γ × M => R q.1 q.2) : Dq E false fun γ => ∀ x, R γ x := Dq.all' h
theorem Dq.ball [Nonempty M] {R : Γ → M → Prop} {g : Γ → M} (hg : Vr g) (h : Dq E b fun q : Γ × M => R q.1 q.2) :
    Dq E b fun γ => ∀ x, E x (g γ) → R γ x := Dq.ball' hg h
theorem Dq.ex [Nonempty M] {R : Γ → M → Prop} (h : Dq E false fun q : Γ × M => R q.1 q.2) : Dq E false fun γ => ∃ x, R γ x :=
  (Dq.all (R := fun γ x => ¬ R γ x) h.not).not.cg fun γ => by simp
theorem Dq.bex [Nonempty M] {R : Γ → M → Prop} {g : Γ → M} (hg : Vr g) (h : Dq E b fun q : Γ × M => R q.1 q.2) :
    Dq E b fun γ => ∃ x, E x (g γ) ∧ R γ x := (Dq.ball (R := fun γ x => ¬ R γ x) hg h.not).not.cg fun γ => by simp

/-! ### Lévy classes -/
theorem LV.base {R : Γ → Prop} (h : Dq E true R) : LV E b k fun _ γ => R γ := by
  obtain ⟨n, φ, v, h1, h2, h3⟩ := h
  refine ⟨n, φ, v, (Levy.zero b (h1 rfl)).mono (Nat.zero_le k), h2, h3, fun A hA _ γ h => ?_⟩
  refine Iff.trans ?_ (h3 γ)
  exact d0_abs (E := inner E A) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl) (fun x y hy => ⟨⟨y, hA _ x.2 _ hy⟩, rfl⟩) (h1 rfl) _
theorem LV.dq {R : (M → Prop) → Γ → Prop} (h : LV E b k R) : Dq E false (R fun _ => True) := by
  obtain ⟨n, φ, v, _, h2, h3, _⟩ := h; exact ⟨n, φ, v, fun h => (by cases h), h2, h3⟩
theorem LV.step {R : (M → Prop) → Γ → Prop} (h : LV E (!b) k R) : LV E b (k + 1) R := by
  obtain ⟨n, φ, v, h1, h2⟩ := h; exact ⟨n, φ, v, .step h1, h2⟩
theorem LV.succ {R : (M → Prop) → Γ → Prop} (h : LV E b k R) : LV E b (k + 1) R := by
  obtain ⟨n, φ, v, h1, h2⟩ := h; exact ⟨n, φ, v, h1.succ, h2⟩
theorem LV.not {R : (M → Prop) → Γ → Prop} (h : LV E b k R) : LV E (!b) k fun B γ => ¬ R B γ := by
  obtain ⟨n, φ, v, h1, h2, h3, h4⟩ := h
  obtain ⟨χ, k1, k2⟩ := h1.not
  exact ⟨n, χ, v, k1, h2, fun γ => (k2 _ _ _).trans (not_congr (h3 γ)), fun A hA hn γ h => (k2 _ _ _).trans (not_congr (h4 A hA hn γ h))⟩
theorem LV.and [Nonempty M] {R S : (M → Prop) → Γ → Prop} (h : LV E b k R) (h' : LV E b k S) : LV E b k fun B γ => R B γ ∧ S B γ := by
  obtain ⟨n, φ, v, h1, h2, h3, h4⟩ := h
  obtain ⟨m, ψ, w, h1', h2', h3', h4'⟩ := h'
  obtain ⟨χ, k1, k2⟩ := Levy.conj k b _ _ (h1.ren (Fin.castAdd m)) (h1'.ren (Fin.natAdd n))
  refine ⟨n + m, χ, Fin.addCases v w, k1, fun i => Fin.addCases (fun i => by simpa using h2 i) (fun i => by simpa using h2' i) i,
    fun γ => ?_, fun A hA hn γ h => ?_⟩
  · rw [k2 _ _ inferInstance]
    simp only [Fml.sat_ren]
    refine and_congr ((iff_of_eq (congrArg _ ?_)).trans (h3 γ)) ((iff_of_eq (congrArg _ ?_)).trans (h3' γ)) <;> funext i <;> simp
  · obtain ⟨a, ha⟩ := hn
    rw [k2 _ _ ⟨⟨a, ha⟩⟩]
    simp only [Fml.sat_ren]
    refine and_congr ((iff_of_eq (congrArg _ ?_)).trans (h4 A hA ⟨a, ha⟩ γ fun i => by simpa using h (Fin.castAdd m i)))
      ((iff_of_eq (congrArg _ ?_)).trans (h4' A hA ⟨a, ha⟩ γ fun i => by simpa using h (Fin.natAdd n i))) <;>
      funext i <;> apply Subtype.ext <;> simp
theorem LV.imp [Nonempty M] {R S : (M → Prop) → Γ → Prop} (h : LV E (!b) k R) (h' : LV E b k S) : LV E b k fun B γ => R B γ → S B γ := by
  have h1 := (LV.and h h'.not).not
  rw [Bool.not_not] at h1
  exact h1.cg fun B γ => by tauto
theorem LV.all [Nonempty M] {R : (M → Prop) → Γ → M → Prop} (h : LV E true (k + 1) fun B (q : Γ × M) => R B q.1 q.2) :
    LV E true (k + 1) fun B γ => ∀ x, B x → R B γ x := by
  obtain ⟨n, φ, v, h1, h2, h3, h4⟩ := h
  obtain ⟨ρ, f, hf, hc⟩ := split_v v h2 (Classical.arbitrary M)
  refine ⟨n, .all (φ.ren ρ), f, .all (h1.ren ρ), hf, fun γ => forall_congr' fun x => ?_, fun A hA hn γ h => ?_⟩
  · rw [Fml.sat_ren, hc, h3 (γ, x)]; simp
  · refine ⟨fun h5 x hx => ?_, fun h5 x => ?_⟩
    all_goals
      have key : ∀ (x : M) (hx : E x A), ∃ h' : ∀ i, E (v i (γ, x)) A, (Fin.cons ⟨x, hx⟩ (fun i => ⟨f i γ, h i⟩) : Fin (n + 1) → {y // E y A}) ∘ ρ =
          fun i => ⟨v i (γ, x), h' i⟩ := by
        intro x hx
        have h6 : ∀ j, ((Fin.cons ⟨x, hx⟩ (fun i => ⟨f i γ, h i⟩) : Fin (n + 1) → {y // E y A}) j).1 = (Fin.cons x (fun i => f i γ) : Fin (n + 1) → M) j :=
          fun j => Fin.cases rfl (fun j => rfl) j
        have h7 : ∀ i, ((Fin.cons ⟨x, hx⟩ (fun i => ⟨f i γ, h i⟩) : Fin (n + 1) → {y // E y A}) (ρ i)).1 = v i (γ, x) :=
          fun i => (h6 _).trans (congrFun (hc γ x) i)
        exact ⟨fun i => h7 i ▸ ((Fin.cons ⟨x, hx⟩ (fun i => ⟨f i γ, h i⟩) : Fin (n + 1) → {y // E y A}) (ρ i)).2, funext fun i => Subtype.ext (h7 i)⟩
    · obtain ⟨h', e⟩ := key x hx
      have h8 := h5 ⟨x, hx⟩
      rw [Fml.sat_ren, e] at h8
      exact (h4 A hA hn (γ, x) h').1 h8
    · obtain ⟨h', e⟩ := key x.1 x.2
      rw [Fml.sat_ren, e]
      exact (h4 A hA hn (γ, x.1) h').2 (h5 x.1 x.2)
theorem LV.ex [Nonempty M] {R : (M → Prop) → Γ → M → Prop} (h : LV E false (k + 1) fun B (q : Γ × M) => R B q.1 q.2) :
    LV E false (k + 1) fun B γ => ∃ x, B x ∧ R B γ x :=
  (LV.all (R := fun B γ x => ¬ R B γ x) h.not).not.cg fun B γ => by simp

/-! ### The axioms -/
/-- `Π_m`-reflection. -/
theorem refl_lv {m : ℕ} (H : ModelKPRef E m) {R : (M → Prop) → Γ → Prop} (hR : LV E true m R) {γ : Γ} (h : R (fun _ => True) γ) {j : ℕ} (q : Fin j → M) :
    ∃ A, (∃ y, E y A) ∧ (∀ y, E y A → ∀ z, E z y → E z A) ∧ (∀ i, E (q i) A) ∧ R (fun x => E x A) γ := by
  obtain ⟨n, φ, v, h1, h2, h3, h4⟩ := hR
  obtain ⟨A, hn, hA, h5, h6⟩ := H.refl (n + j) (φ.ren (Fin.castAdd j)) (h1.ren _) (Fin.addCases (fun i => v i γ) q) (by
    rw [Fml.sat_ren, ← h3 γ] at *
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 h
    simp)
  refine ⟨A, hn, hA, fun i => by simpa using h5 (Fin.natAdd n i), ?_⟩
  rw [Fml.sat_ren] at h6
  refine (h4 A hA hn γ fun i => by simpa using h5 (Fin.castAdd j i)).1 ((iff_of_eq (congrArg _ (funext fun i => Subtype.ext ?_))).1 h6)
  simp
/-- `Δ₀`-separation. -/
theorem sep_dq {m : ℕ} (H : ModelKPRef E m) {R : Γ → M → Prop} (hR : Dq E true fun q : Γ × M => R q.1 q.2) (γ : Γ) (w : M) :
    ∃ y, ∀ x, E x y ↔ E x w ∧ R γ x := by
  haveI := H.nonempty
  obtain ⟨n, φ, v, h1, h2, h3⟩ := hR
  obtain ⟨ρ, f, hf, hc⟩ := split_v v h2 (Classical.arbitrary M)
  obtain ⟨y, hy⟩ := H.delta0_sep n (φ.ren ρ) ((h1 rfl).ren _) (fun i => f i γ) w
  refine ⟨y, fun x => (hy x).trans (and_congr Iff.rfl ?_)⟩
  rw [Fml.sat_ren, hc, h3 (γ, x)]
theorem up_ex {m : ℕ} (H : ModelKPRef E m) (x y : M) : ∃ s, Up E s x y := by
  haveI := H.nonempty
  obtain ⟨z, h1, h2⟩ := H.pair x y
  obtain ⟨s, hs⟩ := sep_dq H (R := fun (_ : Unit) u => u = x ∨ u = y) ((Dq.eq Ctx.Vr.z (Ctx.c _)).or (Dq.eq Ctx.Vr.z (Ctx.c _))) () z
  exact ⟨s, fun u => (hs u).trans ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩⟩
theorem adj_ex {m : ℕ} (H : ModelKPRef E m) (a x : M) : ∃ b, ∀ u, E u b ↔ E u a ∨ u = x := by
  haveI := H.nonempty
  obtain ⟨s, hs⟩ := up_ex H x x
  obtain ⟨t, ht⟩ := up_ex H a s
  obtain ⟨z, hz⟩ := H.union t
  obtain ⟨b, hb⟩ := sep_dq H (R := fun (_ : Unit) u => E u a ∨ u = x) ((Dq.mem Ctx.Vr.z (Ctx.c _)).or (Dq.eq Ctx.Vr.z (Ctx.c _))) () z
  refine ⟨b, fun u => (hb u).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
  rcases h with h | rfl
  · exact hz a ((ht a).2 (Or.inl rfl)) u h
  · exact hz s ((ht s).2 (Or.inr rfl)) u ((hs u).2 (Or.inl rfl))
/-- Induction on `∈` for definable classes. -/
theorem ind_dq {m : ℕ} (H : ModelKPRef E m) {P : M → Prop} (hP : Dq E false fun q : Unit × M => P q.2)
    (h : ∀ x, (∀ y, E y x → P y) → P x) (x : M) : P x := by
  haveI := H.nonempty
  obtain ⟨n, φ, v, h1, h2, h3⟩ := hP
  obtain ⟨ρ, f, hf, hc⟩ := split_v v h2 (Classical.arbitrary M)
  have key : ∀ x, Sat E (φ.ren ρ) (Fin.cons x (fun i => f i ()) : Fin (n + 1) → M) ↔ P x := fun x => by rw [Fml.sat_ren, hc, h3 ((), x)]
  refine (key x).1 (H.found n (φ.ren ρ) _ (fun x hx => (key x).2 (h x fun y hy => (key y).1 (hx y hy))) x)
end Dq2

/-! ### Automation -/
/-- Proves that something is a variable or a constant. -/
macro "vr" : tactic => `(tactic| first
  | exact Ctx.Vr.z | exact Ctx.Vr.z.s | exact Ctx.Vr.z.s.s | exact Ctx.Vr.z.s.s.s | exact Ctx.Vr.z.s.s.s.s | exact Ctx.Vr.z.s.s.s.s.s | exact Ctx.Vr.z.s.s.s.s.s.s
  | exact Ctx.Vr.z.s.s.s.s.s.s.s | exact Ctx.Vr.z.s.s.s.s.s.s.s.s | exact Ctx.Vr.z.s.s.s.s.s.s.s.s.s | exact Ctx.Vr.z.s.s.s.s.s.s.s.s.s.s
  | exact Ctx.Vr.z.s.s.s.s.s.s.s.s.s.s.s | exact Ctx.Vr.z.s.s.s.s.s.s.s.s.s.s.s.s | exact Ctx.Vr.z.s.s.s.s.s.s.s.s.s.s.s.s.s | exact Ctx.c _)
section App
variable {M : Type} {E : M → M → Prop} {b : Bool} {Γ : Type} [Ctx M Γ]
theorem Dq.a1 {R : M → Prop} (h : Dq E b fun q : Unit × M => R q.2) {f : Γ → M} (hf : Vr f) : Dq E b fun γ => R (f γ) := h.sb (Sb.u.p hf)
theorem Dq.a2 {R : M → M → Prop} (h : Dq E b fun q : (Unit × M) × M => R q.1.2 q.2) {f g : Γ → M} (hf : Vr f) (hg : Vr g) :
    Dq E b fun γ => R (f γ) (g γ) := h.sb ((Sb.u.p hf).p hg)
theorem Dq.a3 {R : M → M → M → Prop} (h : Dq E b fun q : ((Unit × M) × M) × M => R q.1.1.2 q.1.2 q.2) {f g l : Γ → M} (hf : Vr f) (hg : Vr g)
    (hl : Vr l) : Dq E b fun γ => R (f γ) (g γ) (l γ) := h.sb (((Sb.u.p hf).p hg).p hl)
end App
attribute [irreducible] Dq LV
end ROCF
