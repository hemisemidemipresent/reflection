import Mathlib.Data.W.Cardinal
import Mathlib.SetTheory.Cardinal.Regular
import ReflectionOCF.Foundations.Formulas

/-!
# Regular uncountable ordinals and stationary sets

`Rg π`: `π` is regular and uncountable. `Stat A π`: every function on `π` has a closure point in `A`.
-/
noncomputable section
open Ordinal Cardinal Set
namespace ROCF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The ordinal of a point of `γ.toType`. -/
def tp {γ : Ordinal.{0}} (x : γ.toType) : Ordinal.{0} := Ordinal.typein (α := γ.toType) (· < ·) x
theorem tp_lt {γ : Ordinal.{0}} (x : γ.toType) : tp x < γ := Ordinal.typein_lt_self x
theorem tp_surj {γ β : Ordinal.{0}} (h : β < γ) : ∃ x : γ.toType, tp x = β :=
  Ordinal.typein_surj (α := γ.toType) (· < ·) (by rwa [Ordinal.type_toType])

/-! ## Regular ordinals -/

/-- Uncountable regular ordinals. -/
def Rg (π : Ordinal.{0}) : Prop := ∃ c : Cardinal.{0}, c.IsRegular ∧ ℵ₀ < c ∧ π = c.ord
theorem Rg.limit {π : Ordinal.{0}} (h : Rg π) : IsLimit π := by
  obtain ⟨c, h1, h2, rfl⟩ := h; exact Cardinal.isLimit_ord h1.aleph0_le
/-- Families of size `< π` are bounded. -/
theorem Rg.sup {π : Ordinal.{0}} (h : Rg π) {ι : Type} (hι : #ι < π.card) (f : ι → Ordinal.{0}) (hf : ∀ i, f i < π) :
    ∃ b < π, ∀ i, f i < b := by
  have hl := h.limit
  obtain ⟨c, h1, h2, rfl⟩ := h
  rw [Cardinal.card_ord] at hι
  refine ⟨⨆ i, Order.succ (f i), ?_, fun i => (Order.lt_succ _).trans_le (Ordinal.le_iSup _ i)⟩
  refine Ordinal.iSup_lt_ord ?_ fun i => hl.succ_lt (hf i)
  rwa [h1.cof_eq]
theorem Rg.card_lt {π κ : Ordinal.{0}} (h : Rg π) (hκ : κ < π) : max κ.card ℵ₀ < π.card := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  rw [Cardinal.card_ord]; exact max_lt (Cardinal.lt_ord.1 hκ) h2
theorem Rg.omega_lt {π : Ordinal.{0}} (h : Rg π) : ω < π := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.2 h2

/-- `g` maps `π` to `π`; closure points. -/
def Cl (g : Ordinal.{0} → Ordinal.{0}) (β : Ordinal.{0}) : Prop := ∀ x < β, g x < β
/-- Every function on `π` has a closure point in `A ∩ π`. -/
def Stat (A : Set Ordinal.{0}) (π : Ordinal.{0}) : Prop :=
  ∀ g : Ordinal.{0} → Ordinal.{0}, Cl g π → ∃ β ∈ A, 0 < β ∧ β < π ∧ Cl g β
theorem Cl.succ {β : Ordinal.{0}} (h : Cl Order.succ β) (h0 : 0 < β) : IsLimit β :=
  isLimit_iff.2 ⟨h0.ne', Order.isSuccPrelimit_of_succ_lt h⟩

/-- Reflecting one closure function: the pairs `(x, y)` as elements of `L`. -/
theorem Stat.regular {A : Set Ordinal.{0}} {κ : Ordinal.{0}} (h : Stat A κ) (hκ : IsLimit κ) : Rg κ := by
  have hω : ω < κ := by
    obtain ⟨β, _, h0, h1, h2⟩ := h Order.succ fun x hx => hκ.succ_lt hx
    exact (omega0_le_of_isLimit (Cl.succ h2 h0)).trans_lt h1
  have hreg : κ.cof.ord = κ := by
    refine le_antisymm (ord_cof_le κ) (not_lt.1 fun hlt => ?_)
    -- a short cofinal family has no closure point above its length
    obtain ⟨ι, f, hf, hc⟩ := Ordinal.exists_lsub_cof κ
    have hfl : ∀ i, f i < κ := fun i => hf ▸ Ordinal.lt_lsub f i
    obtain ⟨r, wr, hr⟩ := Cardinal.ord_eq ι
    rw [hc] at hr
    let g : Ordinal.{0} → Ordinal.{0} := fun x => max κ.cof.ord (if h : x < Ordinal.type r then f (Ordinal.enum r ⟨x, h⟩) else 0)
    obtain ⟨β, _, h0, h1, h2⟩ := h g fun x hx => by
      refine max_lt hlt ?_
      split_ifs
      · exact hfl _
      · exact hκ.pos
    have hβ : κ.cof.ord < β := (le_max_left _ _).trans_lt (h2 0 h0)
    have : κ ≤ β := by
      rw [← hf]
      refine Ordinal.lsub_le fun i => ?_
      have h3 : Ordinal.typein r i < β := (Ordinal.typein_lt_type r i).trans_eq hr.symm |>.trans hβ
      have h4 := h2 _ h3
      refine lt_of_le_of_lt ?_ h4
      refine le_trans ?_ (le_max_right _ _)
      rw [dif_pos (Ordinal.typein_lt_type r i), Ordinal.enum_typein]
    exact absurd h1 (not_lt.2 this)
  refine ⟨κ.cof, ⟨?_, ?_⟩, ?_, hreg.symm⟩
  · rw [← Cardinal.ord_le_ord, hreg, Cardinal.ord_aleph0]; exact hω.le
  · rw [hreg]
  · rw [← Cardinal.ord_lt_ord, hreg, Cardinal.ord_aleph0]; exact hω

end ROCF
