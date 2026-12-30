import ReflectionOCF.LowerBound.Definability.InModels

/-!
# Lower bounds for `PTO n`: true arithmetic is free

* `le_PTO_of`: to show `o ≤ PTO n` for an arithmetical well-ordering of type `o`, one may assume, inside the models of `KP + Π_n`-reflection, any
  true first-order sentence about `V_ω`. So facts about the notation system that quantify over terms only need not be
  proved in the theory.
-/
namespace ROCF
open Fml Ordinal Set
noncomputable section

/-- `TI(≺_φ)` for one version `a` of `V_ω`. -/
def TIat {M : Type} (E : M → M → Prop) (a : M) (φ : Fml 2) : Prop := ∀ s, (∃ y, E y s) → (∀ y, E y s → E y a) →
  ∃ m : {y // E y a}, E m.1 s ∧ ∀ y : {y // E y a}, E y.1 s → ¬ Sat (inner E a) φ ![y, m]

theorem sat_free {N : Type*} (E : N → N → Prop) (A : Fml 0) (φ : Fml 2) (v : Fin 2 → N) :
    Sat E (and (A.ren Fin.elim0) φ) v ↔ Sat E A Fin.elim0 ∧ Sat E φ v := by
  show Sat E (A.ren Fin.elim0) v ∧ _ ↔ _
  rw [Fml.sat_ren, show v ∘ Fin.elim0 = Fin.elim0 from funext fun i => i.elim0]
/-- **True arithmetic is free.** -/
theorem le_PTO_of {n : ℕ} (A : Fml 0) (hA : SatIn HF A Fin.elim0) (φ : Fml 2) (hw : IsWellOrder (Fld φ) (relF φ))
    (h : ∀ (M : Type) (E : M → M → Prop), ModelKPRef E n → ∀ a, IsHF E a → Sat (inner E a) A Fin.elim0 → TIat E a φ)
    {o : Ordinal.{0}} (ho : Ordinal.lift.{1, 0} o = @Ordinal.type (Fld φ) (relF φ) hw) : o ≤ PTO n := by
  let φ' : Fml 2 := and (A.ren Fin.elim0) φ
  have hr : relHF φ' = relHF φ := by
    funext x y; exact propext ((sat_free _ A φ _).trans (and_iff_right hA))
  refine le_csSup (OTypes_bdd _) ⟨φ', fun M E H a ha s hs hsa => ?_, ?_⟩
  · by_cases hA' : Sat (inner E a) A Fin.elim0
    · obtain ⟨m, h1, h2⟩ := h M E H a ha hA' s hs hsa
      exact ⟨m, h1, fun y hy h3 => h2 y hy ((sat_free _ A φ _).1 h3).2⟩
    · obtain ⟨y, hy⟩ := hs
      exact ⟨⟨y, hsa y hy⟩, hy, fun z _ h3 => hA' ((sat_free _ A φ _).1 h3).1⟩
  · have hF : Fld φ' = Fld φ := by unfold Fld; rw [hr]
    have key : ∀ (S : Set HF) (R : HF → HF → Prop), S = Fld φ → R = relHF φ →
        ∃ h : IsWellOrder S (fun x y : S => R x.1 y.1), Ordinal.lift.{1, 0} o = @Ordinal.type S (fun x y : S => R x.1 y.1) h := by
      rintro _ _ rfl rfl; exact ⟨hw, ho⟩
    exact key _ _ hF hr

end
end ROCF
