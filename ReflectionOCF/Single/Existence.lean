import ReflectionOCF.Properties.Existence
import ReflectionOCF.Single.Definition

/-!
# Existence and closure

* `A.refl`: `π ∈ A_n(α)` is reflected by every set which is positive at a level `> n`.
* `Lv.up`: the bound for coefficients in the definition of `A` is irrelevant.
* `C_lt`: `C(α, β) < T` for all `α < ε_{T+1}`, `β < T`.
* `C_closed`: if `α' < α` is coherent at `κ = C(α, β)`, then `κ` is closed under `C(α', ·)`.
-/
noncomputable section
open Ordinal Cardinal Set
namespace ROCF.Single
open Own (Pos pos0 posS pos_gt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Sizes -/
inductive Tm (X : Type) : Type
  | pt (x : X)
  | ze
  | st (a b c : Tm X)
  | co (a g : Tm X)
def tmw {X : Type} : WType (fun a : X ⊕ Fin 3 => Fin (match a with | .inl _ => 0 | .inr i => ![0, 3, 2] i)) → Tm X :=
  WType.elim _ fun a => match a with
    | ⟨.inl x, _⟩ => .pt x
    | ⟨.inr 0, _⟩ => .ze
    | ⟨.inr 1, f⟩ => .st (f (0 : Fin 3)) (f (1 : Fin 3)) (f (2 : Fin 3))
    | ⟨.inr 2, f⟩ => .co (f (0 : Fin 2)) (f (1 : Fin 2))
theorem tmw_surj {X : Type} : Function.Surjective (tmw (X := X)) := by
  intro t
  induction t with
  | pt x => exact ⟨.mk (.inl x) Fin.elim0, rfl⟩
  | ze => exact ⟨.mk (.inr 0) Fin.elim0, rfl⟩
  | st a b c h1 h2 h3 =>
    obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2; obtain ⟨c, rfl⟩ := h3
    exact ⟨.mk (.inr 1) ![a, b, c], rfl⟩
  | co a g h1 h2 =>
    obtain ⟨a, rfl⟩ := h1; obtain ⟨g, rfl⟩ := h2
    exact ⟨.mk (.inr 2) ![a, g], rfl⟩
theorem mk_Tm (X : Type) : #(Tm X) ≤ max #X ℵ₀ := by
  refine (mk_le_of_surjective tmw_surj).trans (WType.cardinalMk_le_max_aleph0_of_finite'.trans (max_le ?_ (le_max_right _ _)))
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (Cardinal.add_le_max _ _).trans (max_le (max_le (le_max_left _ _) (Cardinal.mk_le_aleph0.trans (le_max_right _ _))) (le_max_right _ _))
def tev (T : Ordinal.{0}) {γ : Ordinal.{0}} : Tm γ.toType → Ordinal.{0}
  | .pt x => tp x
  | .ze => 0
  | .st a b c => T ^ tev T a * tev T b + tev T c
  | .co a g => C T (tev T a) (tev T g)

variable {T : Ordinal.{0}}
theorem tev_G {γ η : Ordinal.{0}} (h : G T {x | ∃ t : Tm γ.toType, tev T t = x} η) : ∃ t : Tm γ.toType, tev T t = η := by
  induction h with
  | zero => exact ⟨.ze, rfl⟩
  | step _ h1 _ _ _ _ i1 i2 =>
    obtain ⟨a, rfl⟩ := i1; obtain ⟨b, rfl⟩ := h1; obtain ⟨c, rfl⟩ := i2; exact ⟨.st a b c, rfl⟩
theorem tev_surj (hT : 1 < T) {s γ x : Ordinal.{0}} (h : x ∈ H T s (Iio γ)) : ∃ t : Tm γ.toType, tev T t = x := by
  refine H_ind hT (P := fun x => ∃ t : Tm γ.toType, tev T t = x) h (fun x h => ?_) ⟨.ze, rfl⟩ ?_
  · obtain ⟨y, rfl⟩ := tp_surj h; exact ⟨.pt y, rfl⟩
  · rintro η γ' h1 _ ⟨g, rfl⟩
    obtain ⟨a, rfl⟩ := tev_G (h1.mono fun c hc _ => hc.1.2)
    exact ⟨.co a g, rfl⟩

/-! ## Reflection of `A` -/
theorem A.zero {F : Fam} {b κ : Ordinal.{0}} {n : ℕ} : A T F b κ n 0 := A.iff.2 ⟨fun h => absurd rfl h, fun _ h => absurd h (Ordinal.not_lt_zero _)⟩
theorem A.anti {F : Fam} {b κ α ρ : Ordinal.{0}} {n : ℕ} (h : A T F b κ n α) (hρ : ρ ≤ α) : A T F b κ n ρ :=
  A.iff.2 ⟨fun h0 => (A.iff.1 h).1 fun e => h0 (le_antisymm (e ▸ hρ) (Ordinal.zero_le _)), fun α' h' => (A.iff.1 h).2 α' (h'.trans_le hρ)⟩
theorem lx_iter0 : ∀ i, (lx T)^[i] 0 = 0
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply, lx_zero, lx_iter0 i]
theorem Lv.zero {F : Fam} {b κ : Ordinal.{0}} {n : ℕ} : Lv T F b κ n 0 := fun i => by rw [lx_iter0]; exact A.zero
theorem Lv.iff {F : Fam} {b κ : Ordinal.{0}} {n : ℕ} {α : Ordinal.{0}} : Lv T F b κ n α ↔ A T F b κ n α ∧ Lv T F b κ (n + 1) (lx T α) := by
  constructor
  · refine fun h => ⟨h 0, fun i => ?_⟩
    have := h (i + 1)
    rwa [Function.iterate_succ_apply, show n + (i + 1) = n + 1 + i by omega] at this
  · rintro ⟨h1, h2⟩ (_ | i)
    · exact h1
    · have := h2 i; rwa [Function.iterate_succ_apply, show n + (i + 1) = n + 1 + i by omega]
theorem A.refl (hT : 1 < T) {b π α : Ordinal.{0}} {n m : ℕ} {X : Set Ordinal.{0}} (h : A T (H T) b π n α) (hn : n ≤ m) (hX : Pos (m + 1) π X) :
    Pos (m + 1) π {κ | κ ∈ X ∧ A T (H T) b κ n α} := by
  have hπ := hX.rg
  by_cases h0 : α = 0
  · subst h0; exact hX.mono fun κ hκ _ => ⟨hκ, A.zero⟩
  obtain ⟨h1, h2⟩ := A.iff.1 h
  have m1 : ∀ y z : Ordinal.{0}, y ≤ z → Q (H T) y ∩ Iio b ⊆ Q (H T) z ∩ Iio b := fun y z h => inter_subset_inter_left _ (Q_mono hT h)
  have h3 := (hX.inter1 hn (h1 h0)).fam hπ (J := Ordinal.{0}) (fun κ => {α' | α' < α ∧ G T (Q (H T) κ ∩ Iio b) α'}) (fun γ hγ => ?_) (fun κ hκ α' hα' => ?_)
    (fun y z hyz α' hα' => ⟨hα'.1, hα'.2.mono fun c hc _ => m1 y z hyz hc⟩) (fun _ => n) (fun α' => {κ' | Lv T (H T) b κ' n α'}) fun α' hα' => ⟨hn, h2 α' hα'.1 hα'.2⟩
  · refine h3.mono ?_
    rintro κ ⟨⟨h4, h5⟩, h6, h7⟩ _
    exact ⟨h4, A.iff.2 ⟨fun _ => h5, fun α' g1 g2 => (h7 α' ⟨g1, g2⟩).2⟩⟩
  · refine ⟨Tm γ.toType, tev T, (mk_Tm _).trans_lt (by rw [mk_toType]; exact hπ.card_lt hγ), fun α' hα' => ?_⟩
    exact tev_G (hα'.2.mono fun c hc _ => tev_surj hT hc.1)
  · obtain ⟨y, hy, h4⟩ := G_two hT (P := fun y => Q (H T) y ∩ Iio b) m1 hκ.pos (hα'.2.mono fun c hc _ => by
      obtain ⟨y, hy, h⟩ := H_cont hT hκ hc.1; exact ⟨y, hy, h, hc.2⟩)
    exact ⟨y, hy, hα'.1, h4⟩

/-! ## Positivity -/
theorem Pos.tail {n : ℕ} {κ y : Ordinal.{0}} {X : Set Ordinal.{0}} (h : Pos n κ X) (hκ : IsLimit κ) (hy : y < κ) : Pos n κ {x | x ∈ X ∧ y < x} := by
  cases n with
  | zero =>
    refine pos0.2 fun a ha => ?_
    obtain ⟨x, h1, h2, h3⟩ := pos0.1 h _ (max_lt ha hy)
    exact ⟨x, ⟨h1, (le_max_right _ _).trans_lt h2⟩, (le_max_left _ _).trans_lt h2, h3⟩
  | succ n =>
    refine (h.inter (l := fun _ => 0) (Y := fun _ => {x | y < x}) fun _ _ => ⟨Nat.zero_le _, pos_gt hκ hy⟩).mono ?_
    rintro x ⟨h1, h2, h3⟩ _
    obtain ⟨z, h4, _, h5⟩ := pos0.1 (h3 0 h2).2 0 h2
    exact ⟨h1, lt_trans (show y < z from h4) h5⟩
theorem Pos.trans {n : ℕ} {κ : Ordinal.{0}} {Y : Set Ordinal.{0}} (h : Pos n κ {κ' | 0 < κ' ∧ Pos n κ' Y}) : Pos n κ Y := by
  cases n with
  | zero =>
    refine pos0.2 fun a ha => ?_
    obtain ⟨x, ⟨h0, h1⟩, h2, h3⟩ := pos0.1 h a ha
    obtain ⟨z, h4, h5, h6⟩ := pos0.1 h1 a h2
    exact ⟨z, h4, h5, h6.trans h3⟩
  | succ n =>
    refine posS.2 ⟨(posS.1 h).1, fun l Z hZ => ?_⟩
    obtain ⟨x, ⟨h0, h1⟩, _, h3, h4⟩ := (posS.1 h).2 l Z hZ
    obtain ⟨z, h5, h6, h7, h8⟩ := (posS.1 h1).2 l Z h4
    exact ⟨z, h5, h6, h7.trans h3, h8⟩

/-! ## `C(0, β)` -/
theorem C_zero (β : Ordinal.{0}) : C T 0 β = Order.succ β := by
  have e : {κ | β < κ ∧ G T (Q (H T) κ) 0 ∧ Lv T (H T) (mc T 0) κ 0 0} = {κ | β < κ} := by
    ext κ; exact ⟨fun h => h.1, fun h => ⟨h, .zero, Lv.zero⟩⟩
  refine le_antisymm (csInf_le' ?_) (Order.succ_le_of_lt ?_)
  · rw [e]; exact Order.lt_succ β
  · have h := csInf_mem (s := {κ | β < κ ∧ G T (Q (H T) κ) 0 ∧ Lv T (H T) (mc T 0) κ 0 0}) (by rw [e]; exact ⟨_, Order.lt_succ β⟩)
    exact h.1
theorem Q_succ (hT : 1 < T) {κ : Ordinal.{0}} (hκ : IsLimit κ) : SuccCl T (Q (H T) κ) := by
  refine ⟨Q_lt hT (show (1 : Ordinal.{0}) < κ from hκ.one_lt), fun c hc _ => ?_⟩
  rw [← C_zero (T := T)]
  exact h_C hT .zero (H_mono hT (by rw [C_zero]; exact Order.le_succ c) subset_rfl hc)

/-! ## The bound is irrelevant -/
section
variable (hT : 1 < T) (hl : IsLimit T)
include hT hl
theorem Lv.up {b b' : Ordinal.{0}} : ∀ (κ α : Ordinal.{0}) (n : ℕ), 0 < κ → G T (Q (H T) κ ∩ Iio b) α → Lv T (H T) b κ n α → Lv T (H T) b' κ n α := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ihκ =>
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
  intro n hκ0 hα h
  rcases eq_or_ne α 0 with rfl | h0
  · exact Lv.zero
  obtain ⟨hA, hL⟩ := Lv.iff.1 h
  have hL' := ihα _ (hα.lx_lt hT h0) (n + 1) hκ0 (hα.lx hT) hL
  have hp := (A.iff.1 hA).1 h0
  have hκ := hp.limit hκ0
  -- smaller bound, and coherent: pass to the larger bound below `κ`
  have low : ∀ {σ}, σ < α → G T (Q (H T) κ ∩ Iio b) σ → Pos n κ {κ' | (0 < κ' ∧ Lv T (H T) b' κ' n σ) } := by
    intro σ hσ hc
    obtain ⟨y, hy, h1⟩ := Co.cont hT hκ (hc.mono fun c hc _ => hc.1 : Co T κ σ)
    refine (Pos.tail ((A.iff.1 hA).2 σ hσ hc) hκ hy).mono fun κ' h2 h3 => ?_
    have h4 : 0 < κ' := (Ordinal.zero_le _).trans_lt h2.2
    exact ⟨h4, ihκ κ' h3 σ n h4 (((h1.mono hT h2.2.le : Co T κ' σ).inter hT hc).mono fun c hc _ => ⟨hc.1, hc.2.2⟩) h2.1⟩
  refine Lv.iff.2 ⟨A.iff.2 ⟨fun _ => hp, fun α' => ?_⟩, hL'⟩
  induction α' using WellFoundedLT.induction with
  | ind α' ihα' =>
  intro hlt hc
  obtain ⟨ρ, γ, q, e, k1, k2, k3, k4, k5, k6, k7⟩ := dec hT hl hα hc hlt
  have hρ' : ρ + q < ρ + T ^ γ := (add_lt_add_iff_left _).2 k1
  have hb := k7 (Iio b) (fun x hx y hy _ => lt_of_le_of_lt hy hx) (hα.mono fun c hc _ => hc.2)
  have gσ : G T (Q (H T) κ ∩ Iio b) (ρ + T ^ γ) := (k6 _ (Q_succ hT hκ) (hc.mono fun c hc _ => hc.1)).inter hT hb.2
  have gρ : G T (Q (H T) κ ∩ Iio b) ρ := (k5 _ (hc.mono fun c hc _ => hc.1)).inter hT hb.1
  rcases k2.lt_or_eq with k2 | k2
  · obtain ⟨y, hy, h1⟩ := Co.cont hT hκ (hc.mono fun c hc _ => hc.1 : Co T κ α')
    refine Pos.trans ((Pos.tail (low k2 gσ) hκ hy).mono fun κ' h2 h3 => ⟨h2.1.1, ?_⟩)
    refine (A.iff.1 (Lv.iff.1 h2.1.2).1).2 α' (by rw [e]; exact hρ') ?_
    exact ((h1.mono hT h2.2.le : Co T κ' α').inter hT hc).mono fun c hc _ => ⟨hc.1, hc.2.2⟩
  · rcases eq_or_ne q 0 with rfl | hq
    · rw [add_zero] at e; subst e
      exact (low hlt gρ).mono fun κ' h _ => h.2
    · have hγ : lx T α = γ := by rw [← k2, k3]
      have h1 := (A.iff.1 (Lv.iff.1 hL').1).2 (lx T α') (by rw [hγ]; exact k4 hq) (hc.lx hT)
      have h2 : A T (H T) b' κ n α' := A.iff.2 ⟨fun _ => hp, fun δ hδ hδ' => ihα' δ hδ (hδ.trans hlt) hδ'⟩
      exact (h2.refl hT le_rfl h1).pred.mono fun κ' h3 _ => Lv.iff.2 ⟨h3.2, h3.1⟩
end

/-! ## Existence -/
/-- `T` is positive at all levels. A measurable cardinal, or an ordinal that is `Π¹_n`-indescribable for all `n`, has this property. -/
def Large (T : Ordinal.{0}) : Prop := ∀ n, Pos (n + 1) T univ
/-- `α < ε_{T+1}`: there is a hereditary normal form. -/
abbrev Ex (T α : Ordinal.{0}) : Prop := G T univ α
theorem G.ex {X : Set Ordinal.{0}} {α : Ordinal.{0}} (h : G T X α) : Ex T α := h.mono fun _ _ _ => trivial
theorem lx_fin (hT : 1 < T) : ∀ {α : Ordinal.{0}}, Ex T α → ∃ k, ∀ i, k ≤ i → (lx T)^[i] α = 0 := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro h
  rcases eq_or_ne α 0 with rfl | h0
  · exact ⟨0, fun i _ => lx_iter0 i⟩
  · obtain ⟨k, hk⟩ := ih _ (h.lx_lt hT h0) (h.lx hT)
    refine ⟨k + 1, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hk j (by omega)
theorem lx_iter_ex (hT : 1 < T) {X : Set Ordinal.{0}} {α : Ordinal.{0}} (h : G T X α) : ∀ i, G T X ((lx T)^[i] α)
  | 0 => h
  | i + 1 => by rw [Function.iterate_succ_apply']; exact (lx_iter_ex hT h i).lx hT
theorem lx_iter_le (hT : 1 < T) {α : Ordinal.{0}} (h : Ex T α) : ∀ i, (lx T)^[i] α ≤ α
  | 0 => le_rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    rcases eq_or_ne ((lx T)^[i] α) 0 with h0 | h0
    · rw [h0, lx_zero]; exact Ordinal.zero_le _
    · exact ((lx_iter_ex hT h i).lx_lt hT h0).le.trans (lx_iter_le hT h i)
section
variable (hL : Large T)
include hL
theorem Large.limit : IsLimit T := (posS.1 (hL 0)).1
theorem Large.one : 1 < T := hL.limit.one_lt
/-- Finitely many levels. -/
theorem Large.lv {b α : Ordinal.{0}} (hα : Ex T α) (h : ∀ n i, A T (H T) b T n ((lx T)^[i] α)) (n m : ℕ) : Pos m T {κ | Lv T (H T) b κ n α} := by
  obtain ⟨k, hk⟩ := lx_fin hL.one hα
  have key : ∀ j, Pos (m + n + k + 1) T {κ | ∀ i < j, i < k → A T (H T) b κ (n + i) ((lx T)^[i] α)} := by
    intro j
    induction j with
    | zero => exact (hL _).mono fun κ _ _ i hi => absurd hi (Nat.not_lt_zero i)
    | succ j ih =>
      by_cases hj : j < k
      · refine ((h (n + j) j).refl hL.one (by omega) ih).mono fun κ hκ _ i hi hi' => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
        exacts [hκ.1 i h1 hi', hκ.2]
      · exact ih.mono fun κ hκ _ i hi hi' => hκ i (by omega) hi'
  refine ((key k).le (by omega)).mono fun κ hκ _ i => ?_
  rcases Nat.lt_or_ge i k with h1 | h1
  · exact hκ i h1 h1
  · rw [hk i h1]; exact A.zero
theorem Large.A {b : Ordinal.{0}} : ∀ {α : Ordinal.{0}}, Ex T α → ∀ n, A T (H T) b T n α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro hα n
  refine A.iff.2 ⟨fun _ => (hL n).pred, fun α' h1 h2 => ?_⟩
  exact hL.lv h2.ex (fun n i => ih _ ((lx_iter_le hL.one h2.ex i).trans_lt h1) (lx_iter_ex hL.one h2.ex i) n) n n
theorem Co.top {α : Ordinal.{0}} (h : Ex T α) : Co T T α := h.mono fun c _ hc => Q_lt hL.one hc
/-- The set in the definition of `C` is `m`-positive in `T`. -/
theorem Large.cand {α β : Ordinal.{0}} (hα : Ex T α) (hβ : β < T) (m : ℕ) : Pos m T {κ | β < κ ∧ Co T κ α ∧ Lv T (H T) (mc T α) κ 0 α} := by
  obtain ⟨y, hy, h1⟩ := Co.cont hL.one hL.limit (Co.top hL hα)
  refine (Pos.tail (hL.lv (b := mc T α) hα (fun n i => hL.A (lx_iter_ex hL.one hα i) n) 0 m) hL.limit (max_lt hβ hy)).mono fun κ h2 _ => ?_
  exact ⟨(le_max_left _ _).trans_lt h2.2, h1.mono hL.one ((le_max_right _ _).trans h2.2.le), h2.1⟩
theorem C_mem {α β : Ordinal.{0}} (hα : Ex T α) (hβ : β < T) : β < C T α β ∧ Co T (C T α β) α ∧ Lv T (H T) (mc T α) (C T α β) 0 α := by
  obtain ⟨κ, h, _⟩ := pos0.1 (hL.cand hα hβ 0) 0 hL.limit.pos
  exact csInf_mem (s := {κ | β < κ ∧ Co T κ α ∧ Lv T (H T) (mc T α) κ 0 α}) ⟨κ, h⟩
/-- **`C(α, β) < T`.** -/
theorem C_lt {α β : Ordinal.{0}} (hα : Ex T α) (hβ : β < T) : C T α β < T := by
  obtain ⟨κ, h, _, h1⟩ := pos0.1 (hL.cand hα hβ 0) 0 hL.limit.pos
  exact (csInf_le' h).trans_lt h1
omit hL in
theorem C_le {α β κ : Ordinal.{0}} (h1 : β < κ) (h2 : Co T κ α) (h3 : Lv T (H T) (mc T α) κ 0 α) : C T α β ≤ κ := csInf_le' ⟨h1, h2, h3⟩
/-- Points of `A_0(α) ∩ A_1(lx α) ∩ ⋯` are closed under `C(α', ·)` for the coherent `α' < α`. -/
theorem Lv.closed {κ α α' γ b : Ordinal.{0}} (hκ : 0 < κ) (hα : Co T κ α) (hb : G T (Iio b) α) (h : Lv T (H T) b κ 0 α) (hlt : α' < α) (hα' : Co T κ α') (hγ : γ < κ) : C T α' γ < κ := by
  have h1 := Lv.up hL.one hL.limit (b' := mc T α') κ α 0 hκ (hα.inter hL.one hb) h
  have h2 := A.iff.1 (Lv.iff.1 h1).1
  have hl := (h2.1 ((Ordinal.zero_le _).trans_lt hlt).ne').limit hκ
  obtain ⟨y, hy, h3⟩ := Co.cont hL.one hl hα'
  obtain ⟨κ', h4, h5, h6⟩ := pos0.1 (h2.2 α' hlt (hα'.inter hL.one hα'.mc)) _ (max_lt hγ hy)
  exact (C_le ((le_max_left _ _).trans_lt h5) (h3.mono hL.one ((le_max_right _ _).trans h5.le)) h4).trans_lt h6
/-- **Closure of values.** -/
theorem C_closed {α α' β γ : Ordinal.{0}} (hα : Ex T α) (hβ : β < T) (hlt : α' < α) (hα' : Co T (C T α β) α') (hγ : γ < C T α β) : C T α' γ < C T α β := by
  obtain ⟨h1, h2, h3⟩ := C_mem hL hα hβ
  exact Lv.closed hL ((Ordinal.zero_le _).trans_lt h1) h2 hα.mc h3 hlt hα' hγ

/-! ## Comparison -/
/-- **Comparison of values**, for `α' < α`. -/
theorem C_lt_iff {α α' β β' : Ordinal.{0}} (hα : Ex T α) (hβ : β < T) (hβ' : β' < T) (h : α' < α) (hα' : Ex T α') :
    C T α' β' < C T α β ↔ β' < C T α β ∧ Co T (C T α β) α' := by
  obtain ⟨b1, b2, _⟩ := C_mem hL hα' hβ'
  exact ⟨fun h1 => ⟨b1.trans h1, b2.mono hL.one h1.le⟩, fun ⟨h1, h2⟩ => C_closed hL hα hβ h h2 h1⟩
/-- **Values determine the first argument.** -/
theorem C_inj {α α' β β' : Ordinal.{0}} (hα : Ex T α) (hα' : Ex T α') (hβ : β < T) (hβ' : β' < T) (h : C T α β = C T α' β') : α = α' := by
  have key : ∀ {α α' β β' : Ordinal.{0}}, Ex T α → Ex T α' → β < T → β' < T → C T α β = C T α' β' → ¬ α' < α := by
    intro α α' β β' hα hα' hβ hβ' h h1
    obtain ⟨b1, b2, _⟩ := C_mem hL hα' hβ'
    exact absurd h (((C_lt_iff hL hα hβ hβ' h1 hα').2 ⟨by rw [h]; exact b1, by rw [h]; exact b2⟩).ne')
  exact le_antisymm (not_lt.1 (key hα hα' hβ hβ' h)) (not_lt.1 (key hα' hα hβ' hβ h.symm))
theorem C_mono {α β β' : Ordinal.{0}} (hα : Ex T α) (hβ' : β' < T) (h : β ≤ β') : C T α β ≤ C T α β' := by
  obtain ⟨b1, b2, b3⟩ := C_mem hL hα hβ'
  exact C_le (h.trans_lt b1) b2 b3
/-- `C(α, ·)` is constant between its values. -/
theorem C_const {α β β' : Ordinal.{0}} (hα : Ex T α) (hβ' : β' < T) (h : β ≤ β') (h1 : β' < C T α β) : C T α β = C T α β' := by
  obtain ⟨_, b2, b3⟩ := C_mem hL hα (h.trans_lt hβ')
  exact le_antisymm (C_mono hL hα hβ' h) (C_le h1 b2 b3)
end
end ROCF.Single
