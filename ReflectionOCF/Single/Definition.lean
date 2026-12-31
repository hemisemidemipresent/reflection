import ReflectionOCF.Definition.Reflection
import ReflectionOCF.Definition.NaturalSum
import ReflectionOCF.Single.Expressions

/-!
# Degrees of Reflection OCF: the collapsing function `C(α, β)`

`T` is a large ordinal, `α` ranges over the ordinals below `ε_{T+1}`, in hereditary base-`T` normal form, `β` over the ordinals below `T`.

* `H_s(X)`: the least set with `X ∪ {0}`, closed under `η, γ ↦ C(η, γ)`, where the coefficients of `η` are in the set and `< s`.
* `c` is coherent at `κ` if `c ∈ H_c(κ)`.
* `κ ∈ A_n(α)`: for all `α' < α` with coherent coefficients, `{κ' < κ | κ' ∈ A_n(α') ∩ A_{n+1}(lx α') ∩ A_{n+2}(lx lx α') ∩ ⋯}` is `n`-positive in `κ`. (`lx α`: the last exponent of `α`.)
* `C(α, β)`: the least `κ > β` in `A_0(α) ∩ A_1(lx α) ∩ A_2(lx lx α) ∩ ⋯` at which the coefficients of `α` are coherent.

The recursion is on the coefficients: `C(α, β)` needs `H_c` only for `c < mc α`, a strict bound of the coefficients of `α`; for this reason `A` has a bound `b` for the coefficients of `α'`
as a parameter (it is irrelevant, `Lv.up` in `Single.Existence`).
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
open Own (Pos)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

abbrev Fam := Ordinal.{0} → Set Ordinal.{0} → Set Ordinal.{0}
/-- The coherent ordinals at `κ`. -/
def Q (F : Fam) (κ : Ordinal.{0}) : Set Ordinal.{0} := {c | c ∈ F c (Iio κ)}
/-- The least strict bound of the coefficients. -/
def mc (T α : Ordinal.{0}) : Ordinal.{0} := sInf {b | G T (Iio b) α}
def A (T : Ordinal.{0}) (F : Fam) (b κ : Ordinal.{0}) (n : ℕ) (α : Ordinal.{0}) : Prop :=
  (α ≠ 0 → Pos n κ univ) ∧ ∀ α' < α, G T (Q F κ ∩ Iio b) α' → Pos n κ {κ' | ∃ _ : κ' < κ, ∀ i, A T F b κ' (n + i) ((lx T)^[i] α')}
termination_by κ
/-- All levels. -/
def Lv (T : Ordinal.{0}) (F : Fam) (b κ : Ordinal.{0}) (n : ℕ) (α : Ordinal.{0}) : Prop := ∀ i, A T F b κ (n + i) ((lx T)^[i] α)
def CV (T : Ordinal.{0}) (F : Fam) (α β : Ordinal.{0}) : Ordinal.{0} := sInf {κ | β < κ ∧ G T (Q F κ) α ∧ Lv T F (mc T α) κ 0 α}

inductive Hl (T : Ordinal.{0}) (F : Fam) (s : Ordinal.{0}) (X : Set Ordinal.{0}) : Ordinal.{0} → Prop
  | base {x} : x ∈ X → Hl T F s X x
  | zero : Hl T F s X 0
  | col {η γ} (U : Set Ordinal.{0}) : (∀ u ∈ U, Hl T F s X u) → G T (U ∩ Iio s) η → Hl T F s X γ → Hl T F s X (CV T F η γ)
open Classical in
/-- The hulls. -/
def H (T s : Ordinal.{0}) : Set Ordinal.{0} → Set Ordinal.{0} := fun X => {x | Hl T (fun t Y => if _h : t < s then H T t Y else ∅) s X x}
termination_by s
decreasing_by exact _h
/-- **The collapsing function.** -/
def C (T α β : Ordinal.{0}) : Ordinal.{0} := CV T (H T) α β
/-- Coherence of `α` at `κ`. -/
abbrev Co (T κ α : Ordinal.{0}) : Prop := G T (Q (H T) κ) α

variable {T : Ordinal.{0}}
theorem A.iff {F : Fam} {b κ : Ordinal.{0}} {n : ℕ} {α : Ordinal.{0}} :
    A T F b κ n α ↔ (α ≠ 0 → Pos n κ univ) ∧ ∀ α' < α, G T (Q F κ ∩ Iio b) α' → Pos n κ {κ' | Lv T F b κ' n α'} := by
  rw [A]
  exact and_congr Iff.rfl (forall_congr' fun _ => forall₂_congr fun _ _ => ⟨fun h => h.mono fun _ ⟨_, h⟩ _ => h, fun h => h.mono fun _ h h' => ⟨h', h⟩⟩)
theorem A.congr {F F' : Fam} {b : Ordinal.{0}} (h : ∀ c < b, F c = F' c) (κ : Ordinal.{0}) : ∀ (n : ℕ) (α : Ordinal.{0}), A T F b κ n α ↔ A T F' b κ n α := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro n α
    have e : Q F κ ∩ Iio b = Q F' κ ∩ Iio b := by
      ext c; exact and_congr_left fun hc => by show c ∈ F c _ ↔ c ∈ F' c _; rw [h c hc]
    rw [A, A, e]
    refine and_congr Iff.rfl (forall_congr' fun α' => forall₂_congr fun _ _ => ?_)
    have : {κ' | ∃ _ : κ' < κ, ∀ i, A T F b κ' (n + i) ((lx T)^[i] α')} = {κ' | ∃ _ : κ' < κ, ∀ i, A T F' b κ' (n + i) ((lx T)^[i] α')} := by
      ext κ'; exact exists_congr fun h => forall_congr' fun i => ih κ' h _ _
    rw [this]
theorem G.mc {X : Set Ordinal.{0}} {α : Ordinal.{0}} (h : G T X α) : G T (Iio (ROCF.Single.mc T α)) α :=
  csInf_mem (s := {b | G T (Iio b) α}) ⟨T, by
    induction h with
    | zero => exact .zero
    | step _ _ h2 h3 _ h4 i1 i2 => exact G.step i1 h3 h2 h3 i2 h4⟩
theorem mc_le {b α : Ordinal.{0}} (h : G T (Iio b) α) : mc T α ≤ b := csInf_le' h
theorem CV.congr (hT : 1 < T) {F₁ F₂ : Fam} {X : Set Ordinal.{0}} {α β : Ordinal.{0}} (hα : G T X α) (h : ∀ c < mc T α, F₁ c = F₂ c) : CV T F₁ α β = CV T F₂ α β := by
  unfold CV; congr 1; ext κ
  refine and_congr Iff.rfl (and_congr ?_ (forall_congr' fun i => A.congr h κ _ _))
  have key : ∀ (F F' : Fam), (∀ c < mc T α, F c = F' c) → G T (Q F κ) α → G T (Q F' κ) α := fun F F' h g => (g.inter hT hα.mc).mono fun c hc _ => by
    show c ∈ F' c _; rw [← h c hc.2]; exact hc.1
  exact ⟨key _ _ h, key _ _ fun c hc => (h c hc).symm⟩
theorem Hl.congr (hT : 1 < T) {F F' : Fam} {s : Ordinal.{0}} {X : Set Ordinal.{0}} {x : Ordinal.{0}} (hF : ∀ t < s, F t = F' t) (h : Hl T F s X x) : Hl T F' s X x := by
  induction h with
  | base h => exact .base h
  | zero => exact .zero
  | col U _ h2 _ i1 i2 =>
    rw [CV.congr hT h2 fun c hc => hF c (hc.trans_le (mc_le (h2.mono fun x hx _ => hx.2)))]
    exact .col U i1 h2 i2
theorem mem_H (hT : 1 < T) {s x : Ordinal.{0}} {X : Set Ordinal.{0}} : x ∈ H T s X ↔ Hl T (H T) s X x := by
  rw [H]
  constructor <;> refine Hl.congr hT fun t ht => ?_ <;> funext Y <;> simp [ht]

section
variable (hT : 1 < T) {s t x γ η : Ordinal.{0}} {X Y : Set Ordinal.{0}}
include hT
theorem H_sub : X ⊆ H T s X := fun x hx => (mem_H hT).2 (.base hx)
theorem h_zero : (0 : Ordinal.{0}) ∈ H T s X := (mem_H hT).2 .zero
theorem h_C (h1 : G T (H T s X ∩ Iio s) η) (h2 : γ ∈ H T s X) : C T η γ ∈ H T s X :=
  (mem_H hT).2 (.col _ (fun u hu => (mem_H hT).1 hu) h1 ((mem_H hT).1 h2))
/-- Induction on hulls. -/
theorem H_ind {P : Ordinal.{0} → Prop} (hx : x ∈ H T s X) (base : ∀ x ∈ X, P x) (zero : P 0)
    (col : ∀ η γ, G T ({x | x ∈ H T s X ∧ P x} ∩ Iio s) η → γ ∈ H T s X → P γ → P (C T η γ)) : P x := by
  have h := (mem_H hT).1 hx
  clear hx
  induction h with
  | base h => exact base _ h
  | zero => exact zero
  | col U h1 h2 h3 i1 i2 => exact col _ _ (h2.mono fun u hu _ => ⟨⟨(mem_H hT).2 (h1 u hu.1), i1 u hu.1⟩, hu.2⟩) ((mem_H hT).2 h3) i2
theorem H_hull (hs : s ≤ t) (hX : X ⊆ H T t Y) : H T s X ⊆ H T t Y := fun x hx =>
  H_ind hT hx hX (h_zero hT) fun η γ h1 _ h2 => h_C hT (h1.mono fun u hu _ => ⟨hu.1.2, lt_of_lt_of_le hu.2 hs⟩) h2
theorem H_mono (hs : s ≤ t) (hX : X ⊆ Y) : H T s X ⊆ H T t Y := H_hull hT hs (hX.trans (H_sub hT))
theorem Q_mono {κ κ' : Ordinal.{0}} (h : κ ≤ κ') : Q (H T) κ ⊆ Q (H T) κ' := fun c hc => H_mono hT le_rfl (Iio_subset_Iio h) hc
theorem Q_lt {κ : Ordinal.{0}} : Iio κ ⊆ Q (H T) κ := fun c hc => H_sub hT hc
theorem G_two {η κ : Ordinal.{0}} {P : Ordinal.{0} → Set Ordinal.{0}} (hP : ∀ y z, y ≤ z → P y ⊆ P z) (h0 : 0 < κ) (h : G T {c | ∃ y < κ, c ∈ P y} η) : ∃ y < κ, G T (P y) η := by
  induction h with
  | zero => exact ⟨0, h0, .zero⟩
  | step _ h1 h2 h3 _ h4 i1 i2 =>
    obtain ⟨x, hx, g1⟩ := i1; obtain ⟨y, hy, g2⟩ := h1; obtain ⟨z, hz, g3⟩ := i2
    exact ⟨max x (max y z), max_lt hx (max_lt hy hz), .step (g1.mono fun c hc _ => hP _ _ (le_max_left _ _) hc) (hP _ _ ((le_max_left _ _).trans (le_max_right _ _)) g2) h2 h3
      (g3.mono fun c hc _ => hP _ _ ((le_max_right _ _).trans (le_max_right _ _)) hc) h4⟩
/-- Finite support. -/
theorem H_cont {κ : Ordinal.{0}} (hκ : IsLimit κ) (h : x ∈ H T s (Iio κ)) : ∃ y < κ, x ∈ H T s (Iio y) := by
  refine H_ind hT (P := fun x => ∃ y < κ, x ∈ H T s (Iio y)) h (fun x h => ⟨Order.succ x, hκ.succ_lt h, H_sub hT (Order.lt_succ x)⟩) ⟨0, hκ.pos, h_zero hT⟩ ?_
  rintro η γ h1 _ ⟨y, hy, h2⟩
  have m : ∀ y z : Ordinal.{0}, y ≤ z → H T s (Iio y) ⊆ H T s (Iio z) := fun y z h => H_mono hT le_rfl (Iio_subset_Iio h)
  obtain ⟨z, hz, h3⟩ := G_two hT (P := fun y => H T s (Iio y) ∩ Iio s) (fun y z h => inter_subset_inter_left _ (m y z h)) hκ.pos
    (h1.mono fun c hc _ => by obtain ⟨y, hy, h⟩ := hc.1.2; exact ⟨y, hy, h, hc.2⟩)
  exact ⟨max y z, max_lt hy hz, h_C hT (h3.mono fun c hc _ => ⟨m _ _ (le_max_right _ _) hc.1, hc.2⟩) (m _ _ (le_max_left _ _) h2)⟩
theorem Co.cont {κ α : Ordinal.{0}} (hκ : IsLimit κ) (h : Co T κ α) : ∃ y < κ, Co T y α :=
  G_two hT (P := Q (H T)) (fun _ _ => Q_mono hT) hκ.pos (h.mono fun c hc _ => H_cont hT hκ hc)
theorem Co.mono {κ κ' α : Ordinal.{0}} (h : Co T κ α) (hκ : κ ≤ κ') : Co T κ' α := G.mono h fun c hc _ => Q_mono hT hκ hc
end
end ROCF.Single
