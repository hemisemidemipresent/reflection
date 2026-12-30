import ReflectionOCF.LowerBound.Definability.TrueArithmetic

/-!
# Uniform first-order definability

`Un k R`: the relation `R` on `k`-tuples, given for every structure `(N, E)`, is defined by one formula without parameters. Closure lemmas and a
tactic `un`. `Hf`: the hereditarily finite sets as a type in the lowest universe, with the properties used: extensionality, foundation, finite sets.
-/
namespace ROCF.Lb
open Fml
set_option linter.unusedVariables false

def Un (k : ℕ) (R : ∀ N : Type, (N → N → Prop) → (Fin k → N) → Prop) : Prop :=
  ∃ φ : Fml k, ∀ (N : Type) (E : N → N → Prop) (v : Fin k → N), Sat E φ v ↔ R N E v
section
variable {k m : ℕ} {R S : ∀ N : Type, (N → N → Prop) → (Fin k → N) → Prop}
theorem Un.cg (h : ∀ N E v, R N E v ↔ S N E v) (hR : Un k R) : Un k S := by obtain ⟨φ, h1⟩ := hR; exact ⟨φ, fun N E v => (h1 N E v).trans (h N E v)⟩
theorem Un.mem (i j : Fin k) : Un k fun N E v => E (v i) (v j) := ⟨.mem i j, fun _ _ _ => Iff.rfl⟩
theorem Un.eq (i j : Fin k) : Un k fun N E v => v i = v j := ⟨.eq i j, fun _ _ _ => Iff.rfl⟩
theorem Un.not (h : Un k R) : Un k fun N E v => ¬ R N E v := by obtain ⟨φ, h⟩ := h; exact ⟨.neg φ, fun N E v => not_congr (h N E v)⟩
theorem Un.and (h : Un k R) (h' : Un k S) : Un k fun N E v => R N E v ∧ S N E v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'; exact ⟨.and φ ψ, fun N E v => and_congr (h N E v) (h' N E v)⟩
theorem Un.or (h : Un k R) (h' : Un k S) : Un k fun N E v => R N E v ∨ S N E v := (h.not.and h'.not).not.cg fun N E v => by tauto
theorem Un.imp (h : Un k R) (h' : Un k S) : Un k fun N E v => R N E v → S N E v := (h.and h'.not).not.cg fun N E v => by tauto
theorem Un.iff (h : Un k R) (h' : Un k S) : Un k fun N E v => (R N E v ↔ S N E v) := ((h.imp h').and (h'.imp h)).cg fun N E v => by tauto
theorem Un.all {R : ∀ N : Type, (N → N → Prop) → (Fin k → N) → N → Prop} (h : Un (k + 1) fun N E v => R N E (Fin.tail v) (v 0)) :
    Un k fun N E v => ∀ x, R N E v x := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.all φ, fun N E v => forall_congr' fun x => (h N E _).trans (Iff.of_eq (by simp only [Fin.tail_cons, Fin.cons_zero]))⟩
theorem Un.ex {R : ∀ N : Type, (N → N → Prop) → (Fin k → N) → N → Prop} (h : Un (k + 1) fun N E v => R N E (Fin.tail v) (v 0)) :
    Un k fun N E v => ∃ x, R N E v x := (Un.all (R := fun N E v x => ¬ R N E v x) h.not).not.cg fun N E v => by simp
theorem Un.sb (h : Un k R) (f : Fin k → Fin m) : Un m fun N E v => R N E (v ∘ f) := by
  obtain ⟨φ, h⟩ := h; exact ⟨φ.ren f, fun N E v => (Fml.sat_ren f φ v).trans (h N E _)⟩
theorem Un.tr : Un k fun _ _ _ => True := by
  exact ⟨.all (.eq 0 0), fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩⟩
theorem Un.s1 {R : ∀ N : Type, (N → N → Prop) → N → Prop} (h : Un 1 fun N E v => R N E (v 0)) (i : Fin k) : Un k fun N E v => R N E (v i) := h.sb fun _ => i
theorem Un.s2 {R : ∀ N : Type, (N → N → Prop) → N → N → Prop} (h : Un 2 fun N E v => R N E (v 0) (v 1)) (i j : Fin k) :
    Un k fun N E v => R N E (v i) (v j) := h.sb ![i, j]
theorem Un.s3 {R : ∀ N : Type, (N → N → Prop) → N → N → N → Prop} (h : Un 3 fun N E v => R N E (v 0) (v 1) (v 2)) (i j l : Fin k) :
    Un k fun N E v => R N E (v i) (v j) (v l) := h.sb ![i, j, l]
/-- A block of quantifiers. -/
theorem Un.allv : ∀ {j : ℕ} {R : ∀ N : Type, (N → N → Prop) → (Fin k → N) → (Fin j → N) → Prop},
    Un (j + k) (fun N E w => R N E (fun i => w (Fin.natAdd j i)) fun i => w (Fin.castAdd k i)) → Un k fun N E v => ∀ e, R N E v e := by
  intro j R h
  obtain ⟨φ, h⟩ := h
  have key : ∀ (j : ℕ) (φ : Fml (j + k)), ∃ ψ : Fml k, ∀ (N : Type) (E : N → N → Prop) (v : Fin k → N), Sat E ψ v ↔ ∀ e : Fin j → N, Sat E φ (Fin.append e v) := by
    intro j
    induction j with
    | zero =>
      intro φ
      refine ⟨φ.ren (Fin.cast (Nat.zero_add k)), fun N E v => ?_⟩
      rw [Fml.sat_ren]
      have e0 : ∀ e : Fin 0 → N, v ∘ Fin.cast (Nat.zero_add k) = Fin.append e v := fun e => by
        funext i
        refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
        rw [Fin.append_right]; exact congrArg v (Fin.ext (by simp))
      exact ⟨fun h e => e0 e ▸ h, fun h => (e0 Fin.elim0).symm ▸ h Fin.elim0⟩
    | succ j ih =>
      intro φ
      have hj : j + 1 + k = j + k + 1 := by omega
      obtain ⟨ψ, h⟩ := ih (.all (φ.ren (Fin.cast hj)))
      refine ⟨ψ, fun N E v => (h N E v).trans ?_⟩
      have e1 : ∀ (x : N) (e : Fin j → N), (Fin.cons x (Fin.append e v) : Fin (j + k + 1) → N) ∘ Fin.cast hj = Fin.append (Fin.cons x e : Fin (j + 1) → N) v := by
        intro x e; funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]
          refine Fin.cases ?_ (fun i => ?_) i
          · rfl
          · show (Fin.cons x (Fin.append e v) : Fin (j + k + 1) → N) (Fin.succ (Fin.castAdd k i)) = _
            rw [Fin.cons_succ, Fin.cons_succ, Fin.append_left]
        · rw [Fin.append_right]
          have : Fin.cast hj (Fin.natAdd (j + 1) i) = Fin.succ (Fin.natAdd j i) := Fin.ext (by simp; omega)
          rw [Function.comp, this, Fin.cons_succ, Fin.append_right]
      constructor
      · intro h1 e
        have := h1 (Fin.tail e) (e 0)
        rwa [Fml.sat_ren, e1, Fin.cons_self_tail] at this
      · intro h1 e x
        rw [Fml.sat_ren, e1]; exact h1 _
  obtain ⟨ψ, h1⟩ := key j φ
  refine ⟨ψ, fun N E v => (h1 N E v).trans (forall_congr' fun e => (h N E _).trans ?_)⟩
  have a : (fun i => Fin.append e v (Fin.natAdd j i)) = v := funext fun i => Fin.append_right _ _ _
  have b : (fun i => Fin.append e v (Fin.castAdd k i)) = e := funext fun i => Fin.append_left _ _ _
  simp only [a, b]
end

/-- An atom. -/
macro "unt" t:term : tactic => `(tactic| first | exact Un.s3 $t _ _ _ | exact Un.s2 $t _ _ | exact Un.s1 $t _)
/-- One step. -/
macro "un1" : tactic => `(tactic| first
  | exact Un.mem _ _ | exact Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.iff ?_ ?_
  | with_reducible refine Un.not ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_)
/-- Definability by the closure lemmas; the atoms are facts of the form `Un _ (fun N E v => R N E (v 0) (v 1))`. -/
syntax "un" "[" term,* "]" : tactic
macro_rules
  | `(tactic| un [$as,*]) => `(tactic| repeat' first $[| unt $as]* | un1)

theorem un_up : Un 3 fun N E v => Up E (v 0) (v 1) (v 2) := by unfold Up; un []
theorem un_pr : Un 3 fun N E v => Pr E (v 0) (v 1) (v 2) := by unfold Pr; un [un_up]

/-! ## The hereditarily finite sets in `Type` -/
noncomputable section
open Ordinal Set
instance : Small.{0} HF := by haveI := countable_HF.to_subtype; exact Countable.toSmall _
def Hf : Type := Shrink.{0} HF
def Hf.e : Hf ≃ HF := (equivShrink HF).symm
def Ef (x y : Hf) : Prop := (Hf.e x).1 ∈ (Hf.e y).1
theorem ef_ext : Ex Ef := by
  intro x y h
  refine Hf.e.injective (Subtype.ext (ZFSet.ext fun z => ?_))
  have key : ∀ x y : Hf, (∀ z, Ef z x ↔ Ef z y) → z ∈ (Hf.e x).1 → z ∈ (Hf.e y).1 := fun x y h hz => by
    have hz' : z ∈ HF := lt_trans (ZFSet.rank_lt_of_mem hz) (Hf.e x).2
    have := (h (Hf.e.symm ⟨z, hz'⟩)).1 (by unfold Ef; rw [Equiv.apply_symm_apply]; exact hz)
    unfold Ef at this; rwa [Equiv.apply_symm_apply] at this
  exact ⟨key x y h, key y x fun z => (h z).symm⟩
theorem ef_fin {S : Set Hf} (hS : S.Finite) : ∃ x, ∀ y, Ef y x ↔ y ∈ S := by
  have h1 : ∃ x : HF, ∀ y : HF, y.1 ∈ x.1 ↔ Hf.e.symm y ∈ S := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨⟨∅, by show (∅ : ZFSet).rank < ω; rw [ZFSet.rank_empty]; exact omega0_pos⟩, fun y => by simp⟩
    | @insert a S _ _ ih =>
      obtain ⟨x, hx⟩ := ih
      refine ⟨⟨insert (Hf.e a).1 x.1, ?_⟩, fun y => ?_⟩
      · show (insert _ _ : ZFSet).rank < ω
        rw [ZFSet.rank_insert]; exact max_lt (isLimit_omega0.succ_lt (Hf.e a).2) x.2
      · rw [ZFSet.mem_insert_iff, hx, Set.mem_insert_iff]
        refine or_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
        · rw [Equiv.symm_apply_eq]; exact Subtype.ext h
        · rw [← h, Equiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := h1
  exact ⟨Hf.e.symm x, fun y => by unfold Ef; rw [Equiv.apply_symm_apply, hx, Equiv.symm_apply_apply]⟩
theorem fin_el (x : Hf) : {z | Ef z x}.Finite := by
  obtain ⟨n, hn⟩ := lt_omega0.1 (show (Hf.e x).1.rank < ω from (Hf.e x).2)
  refine Set.Finite.of_finite_image (f := fun z => (Hf.e z).1) ((finite_V n).subset ?_) fun a _ b _ h => Hf.e.injective (Subtype.ext h)
  rintro _ ⟨z, hz, rfl⟩
  show (Hf.e z).1.rank < _
  exact hn ▸ ZFSet.rank_lt_of_mem hz
theorem sat_hf {k : ℕ} (φ : Fml k) : ∀ v : Fin k → Hf, Sat Ef φ v ↔ SatIn HF φ fun i => Hf.e (v i) := by
  induction φ with
  | mem i j => exact fun v => Iff.rfl
  | eq i j => exact fun v => Hf.e.injective.eq_iff.symm
  | neg φ ih => exact fun v => not_congr (ih v)
  | and φ ψ h1 h2 => exact fun v => and_congr (h1 v) (h2 v)
  | all φ ih =>
    intro v
    have e1 : ∀ x : Hf, (fun i => Hf.e ((Fin.cons x v : Fin (_ + 1) → Hf) i)) = Fin.cons (Hf.e x) fun i => Hf.e (v i) := fun x => by
      funext i; refine Fin.cases rfl (fun i => ?_) i; simp
    exact ⟨fun h y => by have := (ih _).1 (h (Hf.e.symm y)); rwa [e1, Equiv.apply_symm_apply] at this, fun h x => (ih _).2 (by rw [e1]; exact h _)⟩
end
end ROCF.Lb
