import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Enum
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset

/-!
# First-order formulas of set theory, satisfaction, the Lévy hierarchy
-/

noncomputable section
open Ordinal Cardinal Set

namespace ROCF

/-! ## First-order formulas -/

/-- First-order formulas in the language `{∈, =}` with free variables `Fin n` (de Bruijn; the
quantifier binds variable `0`). -/
inductive Fml : ℕ → Type
  | mem {n : ℕ} (i j : Fin n) : Fml n
  | eq {n : ℕ} (i j : Fin n) : Fml n
  | neg {n : ℕ} (φ : Fml n) : Fml n
  | and {n : ℕ} (φ ψ : Fml n) : Fml n
  | all {n : ℕ} (φ : Fml (n + 1)) : Fml n

namespace Fml

/-- `∃`, as an abbreviation. -/
def ex {n : ℕ} (φ : Fml (n + 1)) : Fml n := neg (all (neg φ))

/-- `∀ x ∈ v_i, φ`. -/
def ball {n : ℕ} (i : Fin n) (φ : Fml (n + 1)) : Fml n :=
  all (neg (and (mem 0 i.succ) (neg φ)))

/-- Tarskian satisfaction in a structure `(M, E)`. -/
def Sat {M : Type*} (E : M → M → Prop) : {n : ℕ} → Fml n → (Fin n → M) → Prop
  | _, mem i j, e => E (e i) (e j)
  | _, eq i j, e => e i = e j
  | _, neg φ, e => ¬ Sat E φ e
  | _, and φ ψ, e => Sat E φ e ∧ Sat E ψ e
  | _, all φ, e => ∀ x, Sat E φ (Fin.cons x e : Fin _ → M)

/-- `Δ₀` formulas. -/
inductive IsDelta0 : {n : ℕ} → Fml n → Prop
  | mem {n : ℕ} (i j : Fin n) : IsDelta0 (mem i j)
  | eq {n : ℕ} (i j : Fin n) : IsDelta0 (eq i j)
  | neg {n : ℕ} {φ : Fml n} : IsDelta0 φ → IsDelta0 (neg φ)
  | and {n : ℕ} {φ ψ : Fml n} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (and φ ψ)
  | ball {n : ℕ} (i : Fin n) {φ : Fml (n + 1)} : IsDelta0 φ → IsDelta0 (ball i φ)

/-- The Lévy hierarchy. `Levy true n` is `Π_n`, `Levy false n` is `Σ_n` (cumulatively). -/
inductive Levy : Bool → ℕ → {n : ℕ} → Fml n → Prop
  | zero (b : Bool) {n : ℕ} {φ : Fml n} : IsDelta0 φ → Levy b 0 φ
  | all {k n : ℕ} {φ : Fml (n + 1)} : Levy true (k + 1) φ → Levy true (k + 1) (all φ)
  | ex {k n : ℕ} {φ : Fml (n + 1)} : Levy false (k + 1) φ → Levy false (k + 1) (ex φ)
  | step {b : Bool} {k n : ℕ} {φ : Fml n} : Levy (!b) k φ → Levy b (k + 1) φ

/-- The Lévy classes are increasing in the index. -/
theorem Levy.succ {b : Bool} {k n : ℕ} {φ : Fml n} (h : Levy b k φ) : Levy b (k + 1) φ := by
  induction h with
  | zero b h => exact .step (.zero _ h)
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih
  | step _ ih => exact .step ih

theorem Levy.mono {b : Bool} {k l n : ℕ} {φ : Fml n} (hkl : k ≤ l) (h : Levy b k φ) :
    Levy b l φ := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

end Fml

open Fml

/-- Membership restricted to a class of sets. -/
def memOn (A : Set ZFSet.{0}) : A → A → Prop := fun a b => a.1 ∈ b.1

/-- Satisfaction in `(A, ∈)`. -/
def SatIn (A : Set ZFSet.{0}) {n : ℕ} (φ : Fml n) (e : Fin n → A) : Prop := Sat (memOn A) φ e

/-! ## Countable ordinals -/

/-- `ω₁`. -/
abbrev Om : Ordinal.{0} := ω_ 1

theorem Om_eq : Om = (ℵ_ 1).ord := (ord_aleph 1).symm

theorem lt_Om {α : Ordinal.{0}} : α < Om ↔ α.card ≤ ℵ₀ := by
  rw [Om_eq, lt_ord, ← succ_aleph0, Order.lt_succ_iff]

/-- `V_α` of the cumulative hierarchy, as a class of sets. -/
def V (α : Ordinal.{0}) : Set ZFSet.{0} := {x | x.rank < α}

end ROCF
