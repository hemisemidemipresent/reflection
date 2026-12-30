import ReflectionOCF.Foundations.Formulas

/-!
# `Π¹_n`-indescribable ordinals

Second-order formulas over the structures `(V_α, ∈)`, the classes `Π¹_n` and `Σ¹_n`, and the usual definition of indescribability:
`K` is `Π¹_n`-indescribable if for every `R ⊆ V_K` and every `Π¹_n` sentence `φ` with `(V_K, ∈, R) ⊨ φ` there is `α < K` with `(V_α, ∈, R ∩ V_α) ⊨ φ`.
-/
noncomputable section
open Ordinal Set
namespace ROCF

/-- First-order formulas in the language `{∈, =}` with `k` unary predicates `X_0, …, X_{k-1}` and free variables `Fin m`
(de Bruijn; the quantifier binds variable `0`). -/
inductive Fm (k : ℕ) : ℕ → Type
  | mem {m : ℕ} (i j : Fin m) : Fm k m
  | eq {m : ℕ} (i j : Fin m) : Fm k m
  | cls {m : ℕ} (i : Fin m) (X : Fin k) : Fm k m
  | neg {m : ℕ} (φ : Fm k m) : Fm k m
  | and {m : ℕ} (φ ψ : Fm k m) : Fm k m
  | all {m : ℕ} (φ : Fm k (m + 1)) : Fm k m

/-- Satisfaction in `(V_α, ∈, E_0, …, E_{k-1})`. -/
def Fm.Sat {k : ℕ} (α : Ordinal.{0}) (E : Fin k → Set ZFSet.{0}) : {m : ℕ} → Fm k m → (Fin m → ZFSet.{0}) → Prop
  | _, mem i j, e => e i ∈ e j
  | _, eq i j, e => e i = e j
  | _, cls i X, e => e i ∈ E X
  | _, neg φ, e => ¬ φ.Sat α E e
  | _, and φ ψ, e => φ.Sat α E e ∧ ψ.Sat α E e
  | _, all φ, e => ∀ x ∈ V α, φ.Sat α E (Fin.cons x e : Fin _ → ZFSet)

/-- Second-order formulas in prenex form, without free first-order variables, with `k` free set variables (the quantifier binds variable `0`).
`SO true n k` is `Π¹_n` and `SO false n k` is `Σ¹_n`: `n` alternating blocks of second-order quantifiers, beginning with `∀` resp. `∃`,
in front of a first-order formula. (Blocks may be empty.) -/
inductive SO : Bool → ℕ → ℕ → Type
  /-- a first-order formula -/
  | fo {b : Bool} {k : ℕ} (φ : Fm k 0) : SO b 0 k
  /-- one more quantifier in the first block: `∀` for `Π¹`, `∃` for `Σ¹` -/
  | quant {b : Bool} {n k : ℕ} (φ : SO b (n + 1) (k + 1)) : SO b (n + 1) k
  /-- the end of a block -/
  | step {b : Bool} {n k : ℕ} (φ : SO (!b) n k) : SO b (n + 1) k

/-- Satisfaction in `V_α`: set variables range over all subsets of `V_α`. -/
def SO.Sat (α : Ordinal.{0}) : {b : Bool} → {n k : ℕ} → SO b n k → (Fin k → Set ZFSet.{0}) → Prop
  | _, _, _, fo φ, E => φ.Sat α E Fin.elim0
  | true, _, _, quant φ, E => ∀ X ⊆ V α, φ.Sat α (Fin.cons X E : Fin _ → Set ZFSet)
  | false, _, _, quant φ, E => ∃ X ⊆ V α, φ.Sat α (Fin.cons X E : Fin _ → Set ZFSet)
  | _, _, _, step φ, E => φ.Sat α E

/-- `K` is `Π¹_n`-indescribable. -/
def Indescribable (n : ℕ) (K : Ordinal.{0}) : Prop :=
  ∀ (φ : SO true n 1) (R : Set ZFSet.{0}), R ⊆ V K → φ.Sat K (fun _ => R) → ∃ α < K, φ.Sat α (fun _ => R ∩ V α)

end ROCF
