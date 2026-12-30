import ReflectionOCF.Foundations.Formulas

/-!
# `KP + Π_n`-reflection and its proof-theoretic ordinal

Provability is expressed through models: a sentence is provable in a first-order theory iff it
holds in all its models (Gödel's completeness theorem; by Löwenheim–Skolem models in `Type`
suffice). Every clause of `ModelKPRef` is a first-order axiom or scheme in the language `{∈, =}`.

The proof-theoretic ordinal is the usual one,
`‖T‖ = sup {otyp(≺) | ≺ primitive recursive well-ordering, T ⊢ TI(≺)}`,
except that all arithmetical well-orderings are allowed: `≺` is defined by any first-order formula over the hereditarily finite sets `V_ω`
and well-orders its field. `TI(≺)` says that every nonempty set `s ⊆ V_ω` has a `≺`-least element. An upper bound for arithmetical orderings is
also one for primitive recursive orderings.

Asking for `Δ₀` formulas that order all of `V_ω` would not work. There are none: a `Δ₀` formula `φ(x, y)` sees `x` and `y` only up to a
fixed depth, so it cannot tell `(x, y)` from `(y, x)` if both are nested singletons over deep sets. With that definition the ordinal would be `0`.
-/

noncomputable section
open Ordinal Cardinal Set

namespace ROCF

open Fml

section Models

variable {M : Type} (E : M → M → Prop)

/-- The substructure of the `E`-elements of `x`; satisfaction in it is relativisation to `x`. -/
def inner (x : M) : {y // E y x} → {y // E y x} → Prop := fun a b => E a.1 b.1

/-- `(M, E)` is a model of `KPω + Π_n-reflection`. -/
structure ModelKPRef (n : ℕ) : Prop where
  nonempty : Nonempty M
  ext : ∀ x y : M, (∀ z, E z x ↔ E z y) → x = y
  found : ∀ (k : ℕ) (φ : Fml (k + 1)) (p : Fin k → M),
    (∀ x, (∀ y, E y x → Sat E φ (Fin.cons y p : Fin (k + 1) → M)) →
      Sat E φ (Fin.cons x p : Fin (k + 1) → M)) →
    ∀ x, Sat E φ (Fin.cons x p : Fin (k + 1) → M)
  pair : ∀ x y : M, ∃ z, E x z ∧ E y z
  union : ∀ x : M, ∃ z, ∀ y, E y x → ∀ u, E u y → E u z
  infinity : ∃ x : M, (∃ y, E y x) ∧ ∀ y, E y x → ∃ z, E z x ∧ E y z
  delta0_sep : ∀ (k : ℕ) (φ : Fml (k + 1)), IsDelta0 φ → ∀ (p : Fin k → M) (w : M),
    ∃ y, ∀ x, E x y ↔ E x w ∧ Sat E φ (Fin.cons x p : Fin (k + 1) → M)
  delta0_coll : ∀ (k : ℕ) (φ : Fml (k + 2)), IsDelta0 φ → ∀ (p : Fin k → M) (w : M),
    (∀ x, E x w → ∃ y, Sat E φ (Fin.cons y (Fin.cons x p : Fin (k + 1) → M) : Fin (k + 2) → M)) →
    ∃ v, ∀ x, E x w → ∃ y, E y v ∧
      Sat E φ (Fin.cons y (Fin.cons x p : Fin (k + 1) → M) : Fin (k + 2) → M)
  /-- `F(p⃗) → ∃ x (x transitive, x ≠ ∅, p⃗ ∈ x, x ⊨ F(p⃗))` for `F ∈ Π_n`. -/
  refl : ∀ (k : ℕ) (φ : Fml k), Levy true n φ → ∀ p : Fin k → M, Sat E φ p →
    ∃ x, (∃ y, E y x) ∧ (∀ y, E y x → ∀ z, E z y → E z x) ∧
      ∃ h : ∀ i, E (p i) x, Sat (inner E x) φ fun i => ⟨p i, h i⟩

theorem ModelKPRef.mono {E : M → M → Prop} {m n : ℕ} (h : m ≤ n) (H : ModelKPRef E n) :
    ModelKPRef E m :=
  { H with refl := fun k φ hφ => H.refl k φ (hφ.mono h) }

/-- `a` contains `∅` and is closed under `(x, y) ↦ x ∪ {y}`. -/
def HFClosed (a : M) : Prop :=
  (∃ z, E z a ∧ ∀ u, ¬ E u z) ∧
    ∀ x y, E x a → E y a → ∃ z, E z a ∧ ∀ u, E u z ↔ E u x ∨ u = y

/-- `(M, E) ⊨ a = V_ω`: `a` is the least set with `HFClosed`. -/
def IsHF (a : M) : Prop := HFClosed E a ∧ ∀ b, HFClosed E b → ∀ x, E x a → E x b

/-- `(M, E) ⊨ TI(≺_φ)`, where `x ≺_φ y` is `V_ω ⊨ φ(x, y)`. -/
def ModelTI (φ : Fml 2) : Prop :=
  ∀ a, IsHF E a → ∀ s, (∃ y, E y s) → (∀ y, E y s → E y a) →
    ∃ m : {y // E y a}, E m.1 s ∧ ∀ y : {y // E y a}, E y.1 s → ¬ Sat (inner E a) φ ![y, m]

end Models

/-- `KP + Π_n-reflection ⊢ TI(≺_φ)`. -/
def ProvesTI (n : ℕ) (φ : Fml 2) : Prop :=
  ∀ (M : Type) (E : M → M → Prop), ModelKPRef E n → ModelTI E φ

/-- The hereditarily finite sets. -/
abbrev HF : Set ZFSet.{0} := V ω

/-- The relation defined by `φ` on `V_ω`. -/
def relHF (φ : Fml 2) : HF → HF → Prop := fun x y => SatIn HF φ ![x, y]

/-- The field of the relation defined by `φ`. -/
def Fld (φ : Fml 2) : Set HF := {x | ∃ y, relHF φ x y ∨ relHF φ y x}
/-- The relation on its field. -/
def relF (φ : Fml 2) : Fld φ → Fld φ → Prop := fun x y => relHF φ x.1 y.1

/-- Order types of arithmetical well-orderings (relations on `V_ω` defined by a first-order formula over `V_ω`, which are well-orderings of
their field) with a property `P` of the defining formula. -/
def OTypes (P : Fml 2 → Prop) : Set Ordinal.{0} :=
  {o | ∃ φ : Fml 2, P φ ∧ ∃ h : IsWellOrder (Fld φ) (relF φ), Ordinal.lift.{1, 0} o = @Ordinal.type (Fld φ) (relF φ) h}

/-- `PTO n = ‖KP + Π_n-reflection‖`. -/
def PTO (n : ℕ) : Ordinal.{0} := sSup (OTypes (ProvesTI n))

/-- `PTOω = ‖KP + Π_ω-reflection‖`, where a proof uses reflection for finitely many formulas and
hence for `Π_n` formulas for some `n`. -/
def PTOω : Ordinal.{0} := sSup (OTypes fun φ => ∃ n, ProvesTI n φ)

/-! ## Unconditional facts -/

theorem finite_V (n : ℕ) : (V n).Finite := by
  induction n with
  | zero =>
    refine Set.finite_empty.subset fun x hx => ?_
    have h : x.rank < ((0 : ℕ) : Ordinal.{0}) := hx
    rw [Nat.cast_zero] at h
    exact absurd h (Ordinal.zero_le _).not_lt
  | succ n ih =>
    refine Set.Finite.of_injOn (f := fun x : ZFSet.{0} => {y | y ∈ x}) (t := 𝒫 (V n)) ?_ ?_
      ih.finite_subsets
    · intro x hx y hy
      have h1 : x.rank < ((n + 1 : ℕ) : Ordinal.{0}) := hx
      rw [Nat.cast_succ, add_one_eq_succ, Order.lt_succ_iff] at h1
      exact (ZFSet.rank_lt_of_mem hy).trans_le h1
    · intro x _ y _ h
      ext z
      exact Set.ext_iff.1 h z

theorem countable_HF : HF.Countable := by
  refine (countable_iUnion fun n : ℕ => (finite_V n).countable).mono fun x hx => ?_
  obtain ⟨n, hn⟩ := lt_omega0.1 (show x.rank < ω from hx)
  refine mem_iUnion.2 ⟨n + 1, ?_⟩
  show x.rank < _
  rw [hn]
  exact_mod_cast Nat.lt_succ_self n

theorem OTypes_lt {P : Fml 2 → Prop} {o : Ordinal.{0}} (h : o ∈ OTypes P) : o < Om := by
  obtain ⟨φ, _, hw, ho⟩ := h
  rw [lt_Om, ← Cardinal.lift_le.{1}, lift_card, ho, card_type, lift_aleph0]
  haveI := countable_HF.to_subtype
  exact Cardinal.le_aleph0_iff_set_countable.2 (Set.to_countable (Fld φ))

theorem OTypes_bdd (P : Fml 2 → Prop) : BddAbove (OTypes P) :=
  ⟨Om, fun _ h => (OTypes_lt h).le⟩

theorem ProvesTI.mono {m n : ℕ} (h : m ≤ n) {φ : Fml 2} (H : ProvesTI m φ) : ProvesTI n φ :=
  fun M E hM => H M E (hM.mono h)

theorem sSup_OTypes_mono {P Q : Fml 2 → Prop} (h : ∀ φ, P φ → Q φ) :
    sSup (OTypes P) ≤ sSup (OTypes Q) := by
  refine csSup_le' fun o ho => le_csSup (OTypes_bdd Q) ?_
  obtain ⟨φ, h2, h3⟩ := ho
  exact ⟨φ, h φ h2, h3⟩

theorem PTO_mono {m n : ℕ} (h : m ≤ n) : PTO m ≤ PTO n :=
  sSup_OTypes_mono fun _ H => H.mono h

theorem PTO_le_PTOω (n : ℕ) : PTO n ≤ PTOω := sSup_OTypes_mono fun _ H => ⟨n, H⟩

/-- `‖KP + Π_ω-refl‖ = sup_n ‖KP + Π_n-refl‖`. -/
theorem PTOω_eq : PTOω = ⨆ n, PTO n := by
  refine le_antisymm (csSup_le' ?_) (Ordinal.iSup_le PTO_le_PTOω)
  rintro o ⟨φ, ⟨n, h2⟩, h3⟩
  exact (le_csSup (OTypes_bdd _) ⟨φ, h2, h3⟩).trans (Ordinal.le_iSup PTO n)

end ROCF
