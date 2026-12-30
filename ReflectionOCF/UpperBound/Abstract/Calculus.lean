import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice
import Mathlib.Order.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Common

/-!
# Operator controlled derivations, abstractly (arXiv:1907.07611, section 4)

Heights and ranks live in a linear order `T` (later: the ordinals below `ε_{K+1}`). `Lang` lists what the calculus
uses about sentences, `Rules` what it uses about the reflection rules: such a rule has the side
formulas `Γ` as conclusion and introduces no principal formula.

**Differences from the paper**, all needed for the lemmas below:

1. a derivation depends on `Θ` only through the operator `X ↦ H_γ(Θ ∪ X)`. In the paper the resolvent
   class asks `H_γ(ρ) ∩ π ⊆ ρ` and `Θ ∩ π ⊆ ρ`; then removing `c ∈ H_γ[Θ]` from `Θ ∪ {c}` (Lemma "Weakening",
   part 2) can enlarge the class if `Θ ⊄ π`, and premises are missing. See `Op` for the version used here.
2. in `(⋁)` the parameters of the index lie in the operator (the paper: "without loss of generality").
-/

namespace ROCF.Upper
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Operators (section 4.2). `bd` is the index `γ` of `H_γ`; it bounds the coefficients of the
sequences in reflection rules. -/
structure Op (T : Type) where
  cl : Set T → Set T
  sub : ∀ X, X ⊆ cl X
  hull : ∀ {X Y}, Y ⊆ cl X → cl Y ⊆ cl X
  bd : T

namespace Op
variable {T : Type} [LinearOrder T]
theorem mono (H : Op T) {X Y : Set T} (h : X ⊆ Y) : H.cl X ⊆ H.cl Y := H.hull (h.trans (H.sub Y))
/-- `a ∈ H`, i.e. `a ∈ H(∅)`. -/
def base (H : Op T) : Set T := H.cl ∅
/-- `H[Θ]`. -/
def ext (H : Op T) (Θ : Set T) : Op T where
  cl X := H.cl (Θ ∪ X)
  sub X := Set.subset_union_right.trans (H.sub _)
  hull {X Y} h := H.hull (Set.union_subset (Set.subset_union_left.trans (H.sub _)) h)
  bd := H.bd
instance : LE (Op T) := ⟨fun H H' => (∀ X, H.cl X ⊆ H'.cl X) ∧ H.bd ≤ H'.bd⟩
theorem le_refl' (H : Op T) : H ≤ H := ⟨fun _ => subset_rfl, le_rfl⟩
theorem le_trans' {H H' H'' : Op T} (h : H ≤ H') (h' : H' ≤ H'') : H ≤ H'' :=
  ⟨fun X => (h.1 X).trans (h'.1 X), h.2.trans h'.2⟩
theorem le_ext (H : Op T) (Θ : Set T) : H ≤ H.ext Θ :=
  ⟨fun _ => H.mono Set.subset_union_right, le_rfl⟩
theorem ext_mono {H H' : Op T} (h : H ≤ H') (Θ : Set T) : H.ext Θ ≤ H'.ext Θ :=
  ⟨fun _ => h.1 _, h.2⟩
theorem base_mono {H H' : Op T} (h : H ≤ H') : H.base ⊆ H'.base := h.1 ∅
theorem ext_le {H : Op T} {Θ : Set T} (h : Θ ⊆ H.base) : H.ext Θ ≤ H := ⟨fun X =>
  H.hull (Set.union_subset (h.trans (H.mono (Set.empty_subset X))) (H.sub X)), le_rfl⟩
theorem sub_ext (H : Op T) (Θ : Set T) : Θ ⊆ (H.ext Θ).base := fun _ hx =>
  H.sub _ (Or.inl hx)
end Op

variable {T : Type} [LinearOrder T]

/-- Sentences with their (infinitary) disjunctive or conjunctive form, parameters and ranks. -/
structure Lang (T : Type) [LinearOrder T] where
  F : Type
  I : Type
  i0 : I
  neg : F → F
  neg_neg : ∀ A, neg (neg A) = A
  /-- `A ≃ ⋁`; otherwise `A ≃ ⋀`. -/
  dj : F → Prop
  dj_neg : ∀ A, dj (neg A) ↔ ¬ dj A
  J : F → I → Prop
  J_neg : ∀ A i, J (neg A) i ↔ J A i
  cp : F → I → F
  cp_neg : ∀ A i, J A i → cp (neg A) i = neg (cp A i)
  k : F → Set T
  k_neg : ∀ A, k (neg A) = k A
  kI : I → Set T
  lv : I → T
  k_cp : ∀ A i, J A i → k (cp A i) ⊆ k A ∪ kI i
  rk : F → T
  rk_neg : ∀ A, rk (neg A) = rk A
  rk_cp : ∀ A i, J A i → rk (cp A i) < rk A

/-- Rules without principal formula: `rfl(π, k, ξ, ν)` and `(Ω ∈ M₂)`. The premises are indexed by `P r`;
premise `p` is present if `act r H p`, has the extra formulas `fm r p` and the extra parameters `pk r p`. -/
structure Rules (L : Lang T) where
  R : Type
  P : R → Type
  fm : ∀ r, P r → Set L.F
  pk : ∀ r, P r → Set T
  /-- the ordinal `π`; the cut rank `b` must satisfy `π ≤ b` -/
  pos : R → T
  ok : R → Op T → Prop
  act : ∀ r, Op T → P r → Prop
  /-- whether the heights of the premises need a common bound in the operator -/
  gap : R → Prop
  ok_mono : ∀ {r} {H H' : Op T}, H ≤ H' → ok r H → ok r H'
  act_anti : ∀ {r} {H H' : Op T} {p}, H ≤ H' → act r H' p → act r H p

variable {L : Lang T} {𝓡 : Rules L}

/-- `H ⊢^a_b Γ`. -/
inductive D (𝓡 : Rules L) : Op T → T → T → Set L.F → Prop
  | dj {H : Op T} {a b : T} {Γ : Set L.F} (A : L.F) (i : L.I) (a' : T)
      (hk : ∀ B ∈ Γ, L.k B ⊆ H.base) (ha : a ∈ H.base) (hA : A ∈ Γ) (hd : L.dj A) (hi : L.J A i)
      (hki : L.kI i ⊆ H.base) (hl : L.lv i < a) (h' : a' < a)
      (h : D 𝓡 H a' b (insert (L.cp A i) Γ)) : D 𝓡 H a b Γ
  | cj {H : Op T} {a b : T} {Γ : Set L.F} (A : L.F) (f : L.I → T)
      (hk : ∀ B ∈ Γ, L.k B ⊆ H.base) (ha : a ∈ H.base) (hA : A ∈ Γ) (hd : ¬ L.dj A)
      (h' : ∀ i, L.J A i → f i < a)
      (h : ∀ i, L.J A i → D 𝓡 (H.ext (L.kI i)) (f i) b (insert (L.cp A i) Γ)) : D 𝓡 H a b Γ
  | cut {H : Op T} {a b : T} {Γ : Set L.F} (C : L.F) (a' : T)
      (hk : ∀ B ∈ Γ, L.k B ⊆ H.base) (ha : a ∈ H.base) (hr : L.rk C < b) (h' : a' < a)
      (h1 : D 𝓡 H a' b (insert (L.neg C) Γ)) (h2 : D 𝓡 H a' b (insert C Γ)) : D 𝓡 H a b Γ
  | rule {H : Op T} {a b : T} {Γ : Set L.F} (r : 𝓡.R) (f : 𝓡.P r → T)
      (hk : ∀ B ∈ Γ, L.k B ⊆ H.base) (ha : a ∈ H.base) (ho : 𝓡.ok r H) (hp : 𝓡.pos r ≤ b)
      (h' : ∀ p, 𝓡.act r H p → f p < a)
      (hg : 𝓡.gap r → ∃ a0 ∈ H.base, a0 < a ∧ ∀ p, 𝓡.act r H p → f p ≤ a0)
      (h : ∀ p, 𝓡.act r H p → D 𝓡 (H.ext (𝓡.pk r p)) (f p) b (Γ ∪ 𝓡.fm r p)) : D 𝓡 H a b Γ

namespace D
variable {H H' : Op T} {a a' b b' c : T} {Γ Γ' : Set L.F}

theorem k (h : D 𝓡 H a b Γ) : ∀ B ∈ Γ, L.k B ⊆ H.base := by cases h <;> assumption
theorem ht (h : D 𝓡 H a b Γ) : a ∈ H.base := by cases h <;> assumption

theorem k_insert {A : L.F} {X : Set T} (h : ∀ B ∈ Γ, L.k B ⊆ X) (hA : L.k A ⊆ X) :
    ∀ B ∈ insert A Γ, L.k B ⊆ X := by
  rintro B (rfl | hB)
  · exact hA
  · exact h B hB
theorem k_comp {A : L.F} {i : L.I} {X : Set T} (hi : L.J A i) (h : L.k A ⊆ X) (h' : L.kI i ⊆ X) :
    L.k (L.cp A i) ⊆ X := (L.k_cp A i hi).trans (Set.union_subset h h')

/-- **Weakening** (part 1). -/
theorem weaken (h : D 𝓡 H a b Γ) : ∀ {H' : Op T} {a' b' : T} {Γ' : Set L.F}, H ≤ H' → a ≤ a' →
    a' ∈ H'.base → b ≤ b' → Γ ⊆ Γ' → (∀ B ∈ Γ', L.k B ⊆ H'.base) → D 𝓡 H' a' b' Γ' := by
  induction h with
  | dj A i a1 hk ha hA hd hi hki hl h' h ih =>
    intro H' a' b' Γ' hH haa ha' hb hΓ hk'
    have hki' := hki.trans (Op.base_mono hH)
    exact .dj A i a1 hk' ha' (hΓ hA) hd hi hki' (hl.trans_le haa) (h'.trans_le haa)
      (ih hH le_rfl (Op.base_mono hH h.ht) hb (Set.insert_subset_insert hΓ)
        (k_insert hk' (k_comp hi (hk' A (hΓ hA)) hki')))
  | cj A f hk ha hA hd h' h ih =>
    intro H' a' b' Γ' hH haa ha' hb hΓ hk'
    refine .cj A f hk' ha' (hΓ hA) hd (fun i hi => (h' i hi).trans_le haa) fun i hi => ?_
    have h1 := Op.ext_mono hH (L.kI i)
    have h2 := Op.base_mono (H'.le_ext (L.kI i))
    exact ih i hi h1 le_rfl (Op.base_mono h1 (h i hi).ht) hb (Set.insert_subset_insert hΓ)
      (k_insert (fun B hB => (hk' B hB).trans h2)
        (k_comp hi ((hk' A (hΓ hA)).trans h2) (H'.sub_ext _)))
  | cut C a1 hk ha hr h' h1 h2 ih1 ih2 =>
    intro H' a' b' Γ' hH haa ha' hb hΓ hk'
    have hC : L.k C ⊆ H'.base := (h2.k C (Set.mem_insert _ _)).trans (Op.base_mono hH)
    exact .cut C a1 hk' ha' (hr.trans_le hb) (h'.trans_le haa)
      (ih1 hH le_rfl (Op.base_mono hH h1.ht) hb (Set.insert_subset_insert hΓ)
        (k_insert hk' (by rwa [L.k_neg])))
      (ih2 hH le_rfl (Op.base_mono hH h1.ht) hb (Set.insert_subset_insert hΓ) (k_insert hk' hC))
  | rule r f hk ha ho hp h' hg h ih =>
    intro H' a' b' Γ' hH haa ha' hb hΓ hk'
    refine .rule r f hk' ha' (𝓡.ok_mono hH ho) (hp.trans hb)
      (fun p hq => (h' p (𝓡.act_anti hH hq)).trans_le haa) (fun hgr => ?_) fun p hq => ?_
    · obtain ⟨a0, h1, h2, h3⟩ := hg hgr
      exact ⟨a0, Op.base_mono hH h1, h2.trans_le haa, fun p hq => h3 p (𝓡.act_anti hH hq)⟩
    · have hq' := 𝓡.act_anti hH hq
      have h1 := Op.ext_mono hH (𝓡.pk r p)
      refine ih p hq' h1 le_rfl (Op.base_mono h1 (h p hq').ht) hb
        (Set.union_subset_union_left _ hΓ) ?_
      rintro B (hB | hB)
      · exact (hk' B hB).trans (Op.base_mono (H'.le_ext _))
      · exact ((h p hq').k B (Or.inr hB)).trans (Op.base_mono h1)

/-- **Weakening** (part 2): parameters that lie in the operator can be dropped. -/
theorem drop {Θ : Set T} (h : D 𝓡 (H.ext Θ) a b Γ) (hΘ : Θ ⊆ H.base) : D 𝓡 H a b Γ :=
  have hle := Op.ext_le hΘ
  h.weaken hle le_rfl (Op.base_mono hle h.ht) le_rfl subset_rfl
    fun B hB => (h.k B hB).trans (Op.base_mono hle)

theorem sub (h : D 𝓡 H a b Γ) (hΓ : Γ ⊆ Γ') (hk : ∀ B ∈ Γ', L.k B ⊆ H.base) : D 𝓡 H a b Γ' :=
  h.weaken H.le_refl' le_rfl h.ht le_rfl hΓ hk

/-- **Inversion**, in the form that removes `A`. -/
theorem inversion {A : L.F} {i : L.I} (hd : ¬ L.dj A) (hi : L.J A i) (h : D 𝓡 H a b Γ) :
    ∀ {Γ' : Set L.F}, Γ ⊆ insert A Γ' → (∀ B ∈ insert A Γ', L.k B ⊆ H.base) →
      D 𝓡 (H.ext (L.kI i)) a b (insert (L.cp A i) Γ') := by
  have swap : ∀ {Γ Γ' : Set L.F} {X : L.F}, Γ ⊆ insert A Γ' → insert X Γ ⊆ insert A (insert X Γ') := by
    rintro Γ Γ' X h B (rfl | hB)
    · exact Or.inr (Or.inl rfl)
    · rcases h hB with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
  have back : ∀ {Γ' : Set L.F} {X Y : L.F}, insert X (insert Y Γ') ⊆ insert Y (insert X Γ') := by
    intro Γ' X Y; rw [Set.insert_comm]
  -- parameters of the conclusion
  have kc : ∀ {H : Op T} {Γ' : Set L.F}, (∀ B ∈ insert A Γ', L.k B ⊆ H.base) →
      ∀ B ∈ insert (L.cp A i) Γ', L.k B ⊆ (H.ext (L.kI i)).base := by
    intro H Γ' hk
    have h2 := Op.base_mono (H.le_ext (L.kI i))
    exact k_insert (fun B hB => (hk B (Or.inr hB)).trans h2)
      (k_comp hi ((hk A (Or.inl rfl)).trans h2) (H.sub_ext _))
  -- exchanging the two extensions
  have ex : ∀ (H : Op T) (X Y : Set T), (H.ext X).ext Y ≤ (H.ext Y).ext X := by
    intro H X Y
    refine ⟨fun Z => ?_, le_rfl⟩
    show H.cl (X ∪ (Y ∪ Z)) ⊆ H.cl (Y ∪ (X ∪ Z))
    rw [Set.union_left_comm]
  induction h with
  | dj B j a1 hk ha hB hdB hj hkj hl h' h ih =>
    intro Γ' hΓ hk'
    have hB' : B ∈ Γ' := (hΓ hB).resolve_left (by rintro rfl; exact hd hdB)
    rename_i H _ _ _
    have hle := Op.base_mono (H.le_ext (L.kI i))
    refine .dj B j a1 (kc hk') (hle ha) (Or.inr hB') hdB hj (hkj.trans hle) hl h' ?_
    have hk2 : ∀ C ∈ insert A (insert (L.cp B j) Γ'), L.k C ⊆ H.base :=
      k_insert (k_insert (fun C hC => hk' C (Or.inr hC)) (h.k _ (Or.inl rfl))) (hk' A (Or.inl rfl))
    rw [Set.insert_comm]
    exact ih (swap hΓ) hk2
  | cj B f hk ha hB hdB h' h ih =>
    intro Γ' hΓ hk'
    rename_i H a _ _
    have hle := Op.base_mono (H.le_ext (L.kI i))
    have hk2 : ∀ j, L.J B j → ∀ C ∈ insert A (insert (L.cp B j) Γ'), L.k C ⊆ (H.ext (L.kI j)).base :=
      fun j hj => k_insert (k_insert (fun C hC => (hk' C (Or.inr hC)).trans (Op.base_mono (H.le_ext _)))
        ((h j hj).k _ (Or.inl rfl))) ((hk' A (Or.inl rfl)).trans (Op.base_mono (H.le_ext _)))
    by_cases hBA : B = A
    · subst hBA
      have h3 := ih i hi (swap hΓ) (hk2 i hi)
      rw [Set.insert_idem] at h3
      have h4 := h3.drop (H.sub_ext _)
      exact h4.weaken (Op.le_refl' _) (h' i hi).le (hle ha) le_rfl subset_rfl (kc hk')
    · have hB' : B ∈ Γ' := (hΓ hB).resolve_left hBA
      refine .cj B f (kc hk') (hle ha) (Or.inr hB') hdB h' fun j hj => ?_
      have h3 := ih j hj (swap hΓ) (hk2 j hj)
      rw [Set.insert_comm]
      exact h3.weaken (ex _ _ _) le_rfl (Op.base_mono (ex _ _ _) h3.ht) le_rfl subset_rfl
        fun C hC => (h3.k C hC).trans (Op.base_mono (ex _ _ _))
  | cut C a1 hk ha hr h' h1 h2 ih1 ih2 =>
    intro Γ' hΓ hk'
    rename_i H _ _ _
    have hle := Op.base_mono (H.le_ext (L.kI i))
    have hk2 : ∀ X, L.k X ⊆ H.base → ∀ Y ∈ insert A (insert X Γ'), L.k Y ⊆ H.base := fun X hX =>
      k_insert (k_insert (fun C hC => hk' C (Or.inr hC)) hX) (hk' A (Or.inl rfl))
    refine .cut C a1 (kc hk') (hle ha) hr h' ?_ ?_
    · rw [Set.insert_comm]; exact ih1 (swap hΓ) (hk2 _ (h1.k _ (Or.inl rfl)))
    · rw [Set.insert_comm]; exact ih2 (swap hΓ) (hk2 _ (h2.k _ (Or.inl rfl)))
  | rule r f hk ha ho hp h' hg h ih =>
    intro Γ' hΓ hk'
    rename_i H _ _ _
    have hH := H.le_ext (L.kI i)
    have hle := Op.base_mono hH
    refine .rule r f (kc hk') (hle ha) (𝓡.ok_mono hH ho) hp (fun p hq => h' p (𝓡.act_anti hH hq))
      (fun hgr => ?_) fun p hq => ?_
    · obtain ⟨a0, h1, h2, h3⟩ := hg hgr
      exact ⟨a0, hle h1, h2, fun p hq => h3 p (𝓡.act_anti hH hq)⟩
    · have hq' := 𝓡.act_anti hH hq
      have h3 := ih p hq' (Γ' := Γ' ∪ 𝓡.fm r p) (by
        rintro B (hB | hB)
        · rcases hΓ hB with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hB)) (by
        rintro B (rfl | hB | hB)
        · exact (hk' _ (Or.inl rfl)).trans (Op.base_mono (H.le_ext _))
        · exact (hk' _ (Or.inr hB)).trans (Op.base_mono (H.le_ext _))
        · exact (h p hq').k _ (Or.inr hB))
      rw [Set.insert_union]
      exact h3.weaken (ex _ _ _) le_rfl (Op.base_mono (ex _ _ _) h3.ht) le_rfl subset_rfl
        fun C hC => (h3.k C hC).trans (Op.base_mono (ex _ _ _))

end D

section
open Set
theorem Op.ext_ext_le (H : Op T) (X Y : Set T) : (H.ext X).ext Y ≤ H.ext (X ∪ Y) :=
  ⟨fun Z => by show H.cl (X ∪ (Y ∪ Z)) ⊆ H.cl (X ∪ Y ∪ Z); rw [union_assoc], le_rfl⟩
theorem Op.ext_ext_ge (H : Op T) (X Y : Set T) : H.ext (X ∪ Y) ≤ (H.ext X).ext Y :=
  ⟨fun Z => by show H.cl (X ∪ Y ∪ Z) ⊆ H.cl (X ∪ (Y ∪ Z)); rw [union_assoc], le_rfl⟩
theorem Op.ext_sub (H : Op T) {X Y : Set T} (h : X ⊆ Y) : H.ext X ≤ H.ext Y :=
  ⟨fun Z => H.mono (union_subset_union_left _ h), le_rfl⟩

theorem D.op {H H' : Op T} {a b : T} {Γ : Set L.F} (h : D 𝓡 H a b Γ) (hH : H ≤ H') : D 𝓡 H' a b Γ :=
  h.weaken hH le_rfl (Op.base_mono hH h.ht) le_rfl subset_rfl
    fun B hB => (h.k B hB).trans (Op.base_mono hH)
theorem D.up {H : Op T} {a a' b b' : T} {Γ : Set L.F} (h : D 𝓡 H a b Γ) (ha : a ≤ a') (hm : a' ∈ H.base)
    (hb : b ≤ b') : D 𝓡 H a' b' Γ := h.weaken H.le_refl' ha hm hb subset_rfl h.k

/-- `H[X] ≤ H'` if `H ≤ H'` and `X ⊆ H'`. -/
theorem Op.ext_to {H H' : Op T} {X : Set T} (h : H ≤ H') (hX : X ⊆ H'.base) : H.ext X ≤ H' :=
  Op.le_trans' (Op.ext_mono h X) (Op.ext_le hX)
end

/-! ## Cut elimination -/

/-- What cut elimination uses about ordinal arithmetic. `κ` bounds the domain of `φ`; `up c a` is
`c + ω^a`; `good H` says that the operator is closed under these functions. -/
structure Arith (T : Type) [LinearOrder T] where
  add : T → T → T
  ex : T → T
  phi : T → T → T
  up : T → T → T
  κ : T
  good : Op T → Prop
  good_ext : ∀ {H : Op T} Θ, good H → good (H.ext Θ)
  add_mem : ∀ {H a b}, good H → a ∈ H.base → b ∈ H.base → add a b ∈ H.base
  ex_mem : ∀ {H a}, good H → a ∈ H.base → ex a ∈ H.base
  phi_mem : ∀ {H a b}, good H → a < κ → b < κ → a ∈ H.base → b ∈ H.base → phi a b ∈ H.base
  add_lt : ∀ {a b b'}, b' < b → add a b' < add a b
  le_add_left : ∀ a b, a ≤ add a b
  le_add_right : ∀ a b, b ≤ add a b
  le_ex : ∀ a, a ≤ ex a
  ex_lt : ∀ {a b}, a < b → ex a < ex b
  ex_two : ∀ {a b}, a < b → add (ex a) (ex a) < ex b
  phi_lt : ∀ {a b b'}, a < κ → b < κ → b' < b → phi a b' < phi a b
  le_phi : ∀ {a b}, a < κ → b < κ → b ≤ phi a b
  phi_dom : ∀ {a b}, a < κ → b < κ → phi a b < κ
  phi_add : ∀ {a b x y}, a < κ → b < κ → x < phi a b → y < phi a b → add x y < phi a b
  phi_phi : ∀ {a a' b x}, a < κ → b < κ → a' < a → x < phi a b → phi a' x < phi a b
  le_up : ∀ c a, c ≤ up c a
  /-- `r < c + ω^a` gives `r ≤ c`, or `r ≤ c + ω^a' · n < c + ω^a` for some `a' < a` -/
  up_cases : ∀ {c a r}, r < up c a → r ≤ c ∨ ∃ a' < a, ∃ n : ℕ, r ≤ (fun x => up x a')^[n] c ∧
    (fun x => up x a')^[n] c ≤ up c a ∧ ∀ H : Op T, good H → r ∈ H.base → a' ∈ H.base

namespace D
variable {H : Op T} {a b c s : T} {Γ : Set L.F} (𝓐 : Arith T)

/-- **Reduction.** A cut with a formula `C ≃ ⋁` of rank `≤ c` is replaced by cuts of rank `< c`. -/
theorem reduction {C : L.F} (hC : L.dj C) (hr : L.rk C ≤ c) (h : D 𝓡 H b c Γ) :
    ∀ {a : T} {Δ : Set L.F}, 𝓐.good H → D 𝓡 H a c (insert (L.neg C) Δ) → Γ ⊆ insert C Δ →
      D 𝓡 H (𝓐.add a b) c Δ := by
  have swap : ∀ {Γ Γ' : Set L.F} {X : L.F}, Γ ⊆ insert C Γ' → insert X Γ ⊆ insert C (insert X Γ') := by
    rintro Γ Γ' X h B (rfl | hB)
    · exact Or.inr (Or.inl rfl)
    · rcases h hB with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
  -- adding a formula to the other premise
  have add1 : ∀ {H : Op T} {a c : T} {Δ : Set L.F} {X : L.F}, D 𝓡 H a c (insert (L.neg C) Δ) →
      L.k X ⊆ H.base → D 𝓡 H a c (insert (L.neg C) (insert X Δ)) := fun h hX =>
    h.sub (Set.insert_subset_insert (Set.subset_insert _ _))
      (k_insert (k_insert (fun B hB => h.k B (Or.inr hB)) hX) (h.k _ (Or.inl rfl)))
  have up1 : ∀ {H H' : Op T} {a c : T} {Δ : Set L.F}, H ≤ H' → D 𝓡 H a c Δ → D 𝓡 H' a c Δ :=
    fun hH h => h.weaken hH le_rfl (Op.base_mono hH h.ht) le_rfl subset_rfl
      fun B hB => (h.k B hB).trans (Op.base_mono hH)
  induction h with
  | dj A i b1 hk hb hA hd hi hki hl h' h ih =>
    intro a Δ hg h0 hΓ
    have hkΔ : ∀ B ∈ Δ, L.k B ⊆ _ := fun B hB => h0.k B (Or.inr hB)
    have hX := h.k _ (Set.mem_insert _ _)
    have h1 := ih hr hg (add1 h0 hX) (swap hΓ)
    have hm := 𝓐.add_mem hg h0.ht hb
    by_cases hAC : A = C
    · subst hAC
      have hn : ¬ L.dj (L.neg A) := fun h => (L.dj_neg A).1 h hC
      have h2 := (h0.inversion hn ((L.J_neg A i).2 hi) subset_rfl h0.k).drop hki
      rw [L.cp_neg A i hi] at h2
      refine .cut (L.cp A i) (𝓐.add a b1) hkΔ hm ((L.rk_cp A i hi).trans_le hr) (𝓐.add_lt h') ?_ h1
      exact h2.weaken (Op.le_refl' _) (𝓐.le_add_left _ _) h1.ht le_rfl subset_rfl h2.k
    · exact .dj A i (𝓐.add a b1) hkΔ hm ((hΓ hA).resolve_left hAC) hd hi hki
        (hl.trans_le (𝓐.le_add_right _ _)) (𝓐.add_lt h') h1
  | cj A f hk hb hA hd h' h ih =>
    intro a Δ hg h0 hΓ
    refine .cj A (fun i => 𝓐.add a (f i)) (fun B hB => h0.k B (Or.inr hB)) (𝓐.add_mem hg h0.ht hb)
      ((hΓ hA).resolve_left (by rintro rfl; exact hd hC)) hd (fun i hi => 𝓐.add_lt (h' i hi))
      fun i hi => ?_
    exact ih i hi hr (𝓐.good_ext _ hg) (add1 (up1 (Op.le_ext _ _) h0) ((h i hi).k _ (Or.inl rfl)))
      (swap hΓ)
  | cut A b1 hk hb hrA h' h1 h2 ih1 ih2 =>
    intro a Δ hg h0 hΓ
    exact .cut A (𝓐.add a b1) (fun B hB => h0.k B (Or.inr hB)) (𝓐.add_mem hg h0.ht hb) hrA
      (𝓐.add_lt h') (ih1 hr hg (add1 h0 (h1.k _ (Or.inl rfl))) (swap hΓ))
      (ih2 hr hg (add1 h0 (h2.k _ (Or.inl rfl))) (swap hΓ))
  | rule r f hk hb ho hp h' hg' h ih =>
    intro a Δ hg h0 hΓ
    refine .rule r (fun p => 𝓐.add a (f p)) (fun B hB => h0.k B (Or.inr hB))
      (𝓐.add_mem hg h0.ht hb) ho hp (fun p hq => 𝓐.add_lt (h' p hq)) (fun hgr => ?_) fun p hq => ?_
    · obtain ⟨b0, h1, h2, h3⟩ := hg' hgr
      refine ⟨𝓐.add a b0, 𝓐.add_mem hg h0.ht h1, 𝓐.add_lt h2, fun p hq => ?_⟩
      rcases (h3 p hq).lt_or_eq with h4 | h4
      · exact (𝓐.add_lt h4).le
      · exact (congrArg (𝓐.add a) h4).le
    · refine ih p hq hr (𝓐.good_ext _ hg) ?_ ?_
      · have h1 := up1 (Op.le_ext _ (𝓡.pk r p)) h0
        refine h1.sub (Set.insert_subset_insert Set.subset_union_left) ?_
        rintro B (rfl | hB | hB)
        · exact h1.k _ (Or.inl rfl)
        · exact h1.k _ (Or.inr hB)
        · exact (h p hq).k _ (Or.inr hB)
      · rintro B (hB | hB)
        · rcases hΓ hB with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hB)

/-- Removing a cut of rank `≤ c` between derivations of cut rank `c`. -/
theorem cutAdm {C : L.F} (hg : 𝓐.good H) (hr : L.rk C ≤ c) (h1 : D 𝓡 H a c (insert (L.neg C) Γ))
    (h2 : D 𝓡 H a c (insert C Γ)) : D 𝓡 H (𝓐.add a a) c Γ := by
  by_cases hC : L.dj C
  · exact reduction 𝓐 hC hr h2 hg h1 subset_rfl
  · refine reduction 𝓐 ((L.dj_neg C).2 hC) (by rwa [L.rk_neg]) h1 hg ?_ subset_rfl
    rwa [L.neg_neg]

/-- **Lowering the cut rank by one step**, with the function `ω^b`; `s` is the successor of `c` among
ranks, and no reflection rule sits at an ordinal in `(c, s]`. -/
theorem elimStep (h : D 𝓡 H b s Γ) (hs : ∀ C : L.F, L.rk C < s → L.rk C ≤ c)
    (hp : ∀ r H', 𝓡.ok r H' → 𝓡.pos r ≤ s → 𝓡.pos r ≤ c) (hg : 𝓐.good H) : D 𝓡 H (𝓐.ex b) c Γ := by
  induction h with
  | dj A i b1 hk hb hA hd hi hki hl h' h ih =>
    exact .dj A i _ hk (𝓐.ex_mem hg hb) hA hd hi hki (hl.trans_le (𝓐.le_ex _)) (𝓐.ex_lt h')
      (ih hs hp hg)
  | cj A f hk hb hA hd h' h ih =>
    exact .cj A (fun i => 𝓐.ex (f i)) hk (𝓐.ex_mem hg hb) hA hd (fun i hi => 𝓐.ex_lt (h' i hi))
      fun i hi => ih i hi hs hp (𝓐.good_ext _ hg)
  | cut A b1 hk hb hrA h' h1 h2 ih1 ih2 =>
    have h3 := cutAdm 𝓐 hg (hs A hrA) (ih1 hs hp hg) (ih2 hs hp hg)
    exact h3.weaken (Op.le_refl' _) (𝓐.ex_two h').le (𝓐.ex_mem hg hb) le_rfl subset_rfl hk
  | rule r f hk hb ho hpr h' hg' h ih =>
    refine .rule r (fun p => 𝓐.ex (f p)) hk (𝓐.ex_mem hg hb) ho (hp r _ ho hpr)
      (fun p hq => 𝓐.ex_lt (h' p hq)) (fun hgr => ?_)
      fun p hq => ih p hq hs hp (𝓐.good_ext _ hg)
    obtain ⟨b0, h1, h2, h3⟩ := hg' hgr
    refine ⟨𝓐.ex b0, 𝓐.ex_mem hg h1, 𝓐.ex_lt h2, fun p hq => ?_⟩
    rcases (h3 p hq).lt_or_eq with h4 | h4
    · exact (𝓐.ex_lt h4).le
    · exact (congrArg 𝓐.ex h4).le

/-- **Predicative cut elimination**: from cut rank `c + ω^a` to `c` with height `φ_a(b)`, if no
reflection rule sits at an ordinal in `(c, c + ω^a]`. -/
theorem predicative [WellFoundedLT T]
    (hrk : ∀ (H : Op T) (C : L.F), 𝓐.good H → L.k C ⊆ H.base → L.rk C ∈ H.base) : ∀ {a : T} {H : Op T} {b c : T} {Γ : Set L.F}, 𝓐.good H →
    a ∈ H.base → a < 𝓐.κ → b < 𝓐.κ → (∀ r H', 𝓡.ok r H' → 𝓡.pos r ≤ 𝓐.up c a → 𝓡.pos r ≤ c) →
    D 𝓡 H b (𝓐.up c a) Γ → D 𝓡 H (𝓐.phi a b) c Γ := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a IH =>
    intro H b c Γ hg ha hak hbk hp h
    generalize hs : 𝓐.up c a = s at h
    induction h with
    | dj A i b1 hk hb hA hd hi hki hl h' h ih =>
      exact .dj A i _ hk (𝓐.phi_mem hg hak hbk ha hb) hA hd hi hki (hl.trans_le (𝓐.le_phi hak hbk))
        (𝓐.phi_lt hak hbk h') (ih hg ha (h'.trans hbk) hs)
    | cj A f hk hb hA hd h' h ih =>
      exact .cj A (fun i => 𝓐.phi a (f i)) hk (𝓐.phi_mem hg hak hbk ha hb) hA hd
        (fun i hi => 𝓐.phi_lt hak hbk (h' i hi)) fun i hi => ih i hi (𝓐.good_ext _ hg)
          (Op.base_mono (Op.le_ext _ _) ha) ((h' i hi).trans hbk) hs
    | rule r f hk hb ho hpr h' hg' h ih =>
      subst hs
      refine .rule r (fun p => 𝓐.phi a (f p)) hk (𝓐.phi_mem hg hak hbk ha hb) ho (hp r _ ho hpr)
        (fun p hq => 𝓐.phi_lt hak hbk (h' p hq)) (fun hgr => ?_)
        fun p hq => ih p hq (𝓐.good_ext _ hg) (Op.base_mono (Op.le_ext _ _) ha)
          ((h' p hq).trans hbk) rfl
      obtain ⟨b0, h1, h2, h3⟩ := hg' hgr
      refine ⟨𝓐.phi a b0, 𝓐.phi_mem hg hak (h2.trans hbk) ha h1, 𝓐.phi_lt hak hbk h2, fun p hq => ?_⟩
      rcases (h3 p hq).lt_or_eq with h4 | h4
      · exact (𝓐.phi_lt hak (h2.trans hbk) h4).le
      · exact (congrArg (𝓐.phi a) h4).le
    | cut A b1 hk hb hrA h' h1 h2 ih1 ih2 =>
      subst hs
      rename_i H b Γ
      have hb1 := h'.trans hbk
      have d1 := ih1 hg ha hb1 rfl
      have d2 := ih2 hg ha hb1 rfl
      have hlt := 𝓐.phi_lt hak hbk h'
      have hmem := 𝓐.phi_mem hg hak hbk ha hb
      have hadd := 𝓐.phi_add hak hbk hlt hlt
      rcases 𝓐.up_cases hrA with hr | ⟨a', ha', n, hr, hle, hm⟩
      · exact (cutAdm 𝓐 hg hr d1 d2).weaken (Op.le_refl' _) hadd.le hmem le_rfl subset_rfl hk
      · -- the rank of `A`, hence `a'`, lies in the operator
        have hin : L.rk A ∈ H.base := hrk H A hg (d2.k _ (Or.inl rfl))
        · have ha'm := hm H hg hin
          have hcle : ∀ m, c ≤ (fun x => 𝓐.up x a')^[m] c := by
            intro m
            induction m with
            | zero => exact le_rfl
            | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (𝓐.le_up _ _)
          have raise : ∀ {Δ : Set L.F}, D 𝓡 H (𝓐.phi a b1) c Δ →
              D 𝓡 H (𝓐.phi a b1) ((fun x => 𝓐.up x a')^[n] c) Δ := fun h =>
            h.weaken (Op.le_refl' _) le_rfl h.ht (hcle n) subset_rfl h.k
          have d3 := cutAdm 𝓐 hg hr (raise d1) (raise d2)
          -- `n` applications of the induction hypothesis for `a'`
          have down : ∀ m x, x < 𝓐.phi a b → (fun x => 𝓐.up x a')^[m] c ≤ 𝓐.up c a →
              D 𝓡 H x ((fun x => 𝓐.up x a')^[m] c) Γ → ∃ y < 𝓐.phi a b, D 𝓡 H y c Γ := by
            intro m
            induction m with
            | zero => exact fun x hx _ h => ⟨x, hx, h⟩
            | succ m ih =>
              intro x hx hle' h
              rw [Function.iterate_succ_apply'] at h hle'
              have hle2 := (𝓐.le_up ((fun x => 𝓐.up x a')^[m] c) a').trans hle'
              refine ih (𝓐.phi a' x) (𝓐.phi_phi hak hbk ha' hx) hle2 ?_
              exact IH a' ha' hg ha'm (ha'.trans hak) (hx.trans (𝓐.phi_dom hak hbk))
                (fun r H' h0 h1 => (hp r H' h0 (h1.trans hle')).trans (hcle m)) h
          obtain ⟨y, hy, d4⟩ := down n _ hadd hle d3
          exact d4.weaken (Op.le_refl' _) hy.le hmem le_rfl subset_rfl hk
end D
end ROCF.Upper
