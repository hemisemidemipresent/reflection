import ReflectionOCF.Single.Limit

/-!
# Normal forms

`C(η, ·)` is constant between its values, so a value does not determine its second argument. `H_normal`: the hulls are closed under passing to the least one.
Hence every element of a hull is built from elements of the same hull with least second arguments (`NF`).

`lim_le_of_embed`: a strictly increasing map from `lim T` into `μ` gives `lim T ≤ μ`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}}

/-- `b` is the least second argument with the value `C(η, b)`. -/
def Lst (T η b : Ordinal.{0}) : Prop := ∀ β < b, C T η β ≠ C T η b
/-- Elements of `H_s(κ)` built with least second arguments only. -/
inductive NF (T s κ : Ordinal.{0}) : Ordinal.{0} → Prop
  | base {x} : x < κ → NF T s κ x
  | zero : NF T s κ 0
  | col {η b} (U : Set Ordinal.{0}) : (∀ u ∈ U, NF T s κ u) → G T (U ∩ Iio s) η → NF T s κ b → Lst T η b → NF T s κ (C T η b)
/-- The least `β` with `x < C(η, β)`. -/
def nb (T η x : Ordinal.{0}) : Ordinal.{0} := sInf {β | x < C T η β}

theorem NF.mem (hT : 1 < T) {s κ x : Ordinal.{0}} (h : NF T s κ x) : x ∈ H T s (Iio κ) := by
  induction h with
  | base h => exact H_sub hT h
  | zero => exact h_zero hT
  | col U _ h2 _ _ i1 i2 => exact h_C hT (h2.mono fun u hu _ => ⟨i1 u hu.1, hu.2⟩) i2

section
variable (hL : Large T)
include hL
theorem C_le_val {η β γ : Ordinal.{0}} (hη : Ex T η) (hγ : γ < T) (h : β < C T η γ) : C T η β ≤ C T η γ :=
  let ⟨_, b2, b3⟩ := C_mem hL hη hγ; C_le h b2 b3
theorem nb_mem {η x : Ordinal.{0}} (hη : Ex T η) (hx : x < T) : x < C T η (nb T η x) ∧ nb T η x ≤ x :=
  ⟨csInf_mem (s := {β | x < C T η β}) ⟨x, (C_mem hL hη hx).1⟩, csInf_le' (C_mem hL hη hx).1⟩
/-- If `C(η, y) > x ≥ y`, then `x` and `y` have the same `nb`. -/
theorem nb_eq {η x y : Ordinal.{0}} (hη : Ex T η) (hx : x < T) (hyx : y ≤ x) (h : x < C T η y) : nb T η x = nb T η y := by
  have hy := hyx.trans_lt hx
  refine le_antisymm (csInf_le' ?_) (csInf_le' (hyx.trans_lt (nb_mem hL hη hx).1))
  obtain ⟨h1, h2⟩ := nb_mem hL hη hy
  show x < C T η (nb T η y)
  rwa [C_const hL hη hy h2 h1]
/-- If `x` is closed under `C(η, ·)` or a value of it, then `nb = x`. -/
theorem nb_self {η x : Ordinal.{0}} (hη : Ex T η) (hx : x < T) (h : ∀ β < x, C T η β ≤ x) : nb T η x = x := by
  obtain ⟨h1, h2⟩ := nb_mem hL hη hx
  exact h2.eq_of_not_lt fun h3 => absurd h1 (h _ h3).not_lt
theorem Lst.nb {η γ : Ordinal.{0}} (hη : Ex T η) (hγ : γ < T) : Lst T η (nb T η γ) ∧ C T η (nb T η γ) = C T η γ := by
  obtain ⟨h1, h2⟩ := nb_mem hL hη hγ
  have e := C_const hL hη hγ h2 h1
  exact ⟨fun β hβ h => notMem_of_lt_csInf' hβ (show γ < C T η β by rw [h]; exact h1), e⟩
theorem Lst.uniq {η b b' : Ordinal.{0}} (h : Lst T η b) (h' : Lst T η b') (e : C T η b = C T η b') : b = b' := by
  rcases lt_trichotomy b b' with h1 | h1 | h1
  exacts [absurd e (h' b h1), h1, absurd e.symm (h b' h1)]

/-- Combining finitely many coefficients: `P` is monotone, and each coefficient is at `u` or at some `y`. -/
theorem G_split {W : Ordinal.{0} → Prop} {P : Ordinal.{0} → Set Ordinal.{0}} (hP : ∀ y z, y ≤ z → P y ⊆ P z) {u z η : Ordinal.{0}} {X : Set Ordinal.{0}} (h : G T X η)
    (hX : ∀ c ∈ X, c ∈ P u ∨ ∃ y, W y ∧ u ≤ y ∧ y < z ∧ c ∈ P (Order.succ y)) :
    G T (P u) η ∨ ∃ y, W y ∧ u ≤ y ∧ y < z ∧ G T (P (Order.succ y)) η := by
  have two : ∀ {p q : Ordinal.{0} → Prop}, (∀ y z, y ≤ z → p y → p z) → (∀ y z, y ≤ z → q y → q z) → (p u ∨ ∃ y, W y ∧ u ≤ y ∧ y < z ∧ p (Order.succ y)) →
      (q u ∨ ∃ y, W y ∧ u ≤ y ∧ y < z ∧ q (Order.succ y)) → (p u ∧ q u) ∨ ∃ y, W y ∧ u ≤ y ∧ y < z ∧ p (Order.succ y) ∧ q (Order.succ y) := by
    rintro p q mp mq (h1 | ⟨y, w, h1, h2, h3⟩) (h4 | ⟨y', w', h4, h5, h6⟩)
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inr ⟨y', w', h4, h5, mp _ _ (h4.trans (Order.le_succ _)) h1, h6⟩
    · exact Or.inr ⟨y, w, h1, h2, h3, mq _ _ (h1.trans (Order.le_succ _)) h4⟩
    · rcases le_total y y' with h | h
      · exact Or.inr ⟨y', w', h4, h5, mp _ _ (Order.succ_le_succ h) h3, h6⟩
      · exact Or.inr ⟨y, w, h1, h2, h3, mq _ _ (Order.succ_le_succ h) h6⟩
  have m : ∀ a, ∀ y z, y ≤ z → G T (P y) a → G T (P z) a := fun a y z h g => g.mono fun c hc _ => hP _ _ h hc
  induction h with
  | zero => exact Or.inl .zero
  | @step a b c _ h1 h2 h3 _ h4 i1 i2 =>
    have := two (p := fun y => G T (P y) a) (q := fun y => b ∈ P y ∧ G T (P y) c) (m a) (fun y z h hq => ⟨hP y z h hq.1, m c y z h hq.2⟩) i1
      (two (p := fun y => b ∈ P y) (q := fun y => G T (P y) c) (fun y z h hb => hP y z h hb) (m c) (hX b h1) i2)
    exact this.imp (fun ⟨g1, g2, g3⟩ => .step g1 g2 h2 h3 g3 h4) fun ⟨y, w, k1, k2, g1, g2, g3⟩ => ⟨y, w, k1, k2, .step g1 g2 h2 h3 g3 h4⟩

/-- The induction hypothesis on normal elements: `nb η x` is normal; and if `x ∈ H_t(z)`, then `x ∈ H_t(u)`, or `x ∈ H_t(y + 1)` for a normal `y` with `u ≤ y < z`. -/
theorem NF.main {s κ : Ordinal.{0}} (hκ : κ ≤ T) (hs : ∀ t < s, ∀ z ≤ T, ∀ x ∈ H T t (Iio z), NF T t z x) {x : Ordinal.{0}} (h : NF T s κ x) :
    x < T ∧ (∀ η, Ex T η → NF T s κ (nb T η x)) ∧ ∀ t < s, ∀ z ≤ T, κ ≤ z → ∀ u, x ∈ H T t (Iio z) →
      x ∈ H T t (Iio u) ∨ ∃ y, (NF T s κ y ∧ y < T ∧ ∀ η, Ex T η → NF T s κ (nb T η y)) ∧ u ≤ y ∧ y < z ∧ x ∈ H T t (Iio (Order.succ y)) := by
  have hT := hL.one
  -- elements below `z`
  have low : ∀ {x}, x < T → NF T s κ x → (∀ η, Ex T η → NF T s κ (nb T η x)) → ∀ {t z u : Ordinal.{0}}, x < z →
      x ∈ H T t (Iio u) ∨ ∃ y, (NF T s κ y ∧ y < T ∧ ∀ η, Ex T η → NF T s κ (nb T η y)) ∧ u ≤ y ∧ y < z ∧ x ∈ H T t (Iio (Order.succ y)) := by
    intro x h0 h1 h2 t z u h3
    rcases lt_or_ge x u with h4 | h4
    · exact Or.inl (H_sub hT h4)
    · exact Or.inr ⟨x, ⟨h1, h0, h2⟩, h4, h3, H_sub hT (Order.lt_succ x)⟩
  induction h with
  | @base x h =>
    have h1 := h.trans_le hκ
    have h2 : ∀ η, Ex T η → NF T s κ (nb T η x) := fun η hη => .base ((nb_mem hL hη h1).2.trans_lt h)
    exact ⟨h1, h2, fun t _ z _ hz u _ => low h1 (.base h) h2 (h.trans_le hz)⟩
  | zero =>
    refine ⟨hL.limit.pos, fun η hη => ?_, fun t _ z _ _ u _ => Or.inl (h_zero hT)⟩
    rw [Ordinal.le_zero.1 (nb_mem hL hη hL.limit.pos).2]; exact .zero
  | @col ζ δ U hU hζ hδ hl iU iδ =>
    have hx : NF T s κ (C T ζ δ) := .col U hU hζ hδ hl
    have eζ := hζ.ex
    obtain ⟨dT, d1, d2⟩ := iδ
    have xT := C_lt hL eζ dT
    obtain ⟨x1, x2, _⟩ := C_mem hL eζ dT
    have P : ∀ η, Ex T η → NF T s κ (nb T η (C T ζ δ)) := by
      intro η hη
      by_cases hxκ : C T ζ δ < κ
      · exact .base ((nb_mem hL hη xT).2.trans_lt hxκ)
      rcases lt_trichotomy (C T ζ δ) (C T η δ) with h1 | h1 | h1
      · rw [nb_eq hL hη xT x1.le h1]; exact d1 η hη
      · rw [nb_self hL hη xT fun β hβ => by rw [h1] at hβ ⊢; exact C_le_val hL hη dT hβ]; exact hx
      · obtain ⟨u1, u2, _⟩ := C_mem hL hη dT
        rcases lt_trichotomy η ζ with h2 | rfl | h2
        · rw [nb_self hL hη xT fun β hβ => (C_closed hL eζ dT h2 (u2.mono hT h1.le) hβ).le]; exact hx
        · exact absurd h1 (lt_irrefl _)
        · -- `ζ` is not coherent at `C(η, δ)`
          have key := G_split hL (W := fun y => NF T s κ y ∧ y < T ∧ ∀ η, Ex T η → NF T s κ (nb T η y)) (P := Q (H T)) (fun _ _ => Q_mono hT) (u := C T η δ) (z := C T ζ δ)
            (hζ.inter hT x2) (fun c hc => (iU c hc.1.1).2.2 c hc.1.2 _ xT.le (not_lt.1 hxκ) _ hc.2)
          rcases key with h3 | ⟨y, ⟨y1, y2, y3⟩, h3, h4, h5⟩
          · exact absurd h1 (C_closed hL hη dT h2 h3 u1).not_lt
          · have e := C_const hL eζ y2 (u1.le.trans h3) h4
            obtain ⟨v1, _, _⟩ := C_mem hL hη y2
            have h6 := C_closed hL hη y2 h2 (Co.mono hT h5 (Order.succ_le_of_lt v1)) v1
            rw [← e] at h6
            rw [nb_eq hL hη xT h4.le h6]; exact y3 η hη
    refine ⟨xT, P, fun t ht z hz hκz u hxt => ?_⟩
    rcases lt_or_ge (C T ζ δ) z with h1 | h1
    · exact low xT hx P h1
    -- `x ≥ z`: compare with the normal form at the stage `t`
    have h2 := hs t ht z hz _ hxt
    obtain ⟨g1, g2⟩ : G T (H T t (Iio z) ∩ Iio t) ζ ∧ δ ∈ H T t (Iio z) := by
      generalize hv : C T ζ δ = v at h2 h1
      cases h2 with
      | base h => exact absurd h h1.not_lt
      | zero => exact absurd (hv ▸ x1) (Ordinal.not_lt_zero _)
      | @col η' b' U' k1 k2 k3 k4 =>
        have bT : b' < T := by
          have h5 := k3.mem hT
          exact (H_lt hL (fun y (hy : y < z) => lt_of_lt_of_le hy hz) h5)
        have e := C_inj hL eζ k2.ex dT bT hv
        subst e
        rw [Lst.uniq hL hl k4 hv]
        exact ⟨k2.mono fun c hc _ => ⟨(k1 c hc.1).mem hT, hc.2⟩, k3.mem hT⟩
    have hm : ∀ y z : Ordinal.{0}, y ≤ z → H T t (Iio y) ⊆ H T t (Iio z) := fun y z h => H_mono hT le_rfl (Iio_subset_Iio h)
    have k1 := G_split hL (W := fun y => NF T s κ y ∧ y < T ∧ ∀ η, Ex T η → NF T s κ (nb T η y)) (P := fun y => H T t (Iio y) ∩ Iio t)
      (fun y z h => inter_subset_inter_left _ (hm y z h)) (u := u) (z := z) (hζ.inter hT g1)
      (fun c hc => ((iU c hc.1.1).2.2 t ht z hz hκz u hc.2.1).imp (fun h => ⟨h, hc.2.2⟩) fun ⟨y, w, a, b, h⟩ => ⟨y, w, a, b, h, hc.2.2⟩)
    rcases k1 with k1 | ⟨y, w, a, b, k1⟩ <;> rcases d2 t ht z hz hκz u g2 with k2 | ⟨y', w', a', b', k2⟩
    · exact Or.inl (h_C hT k1 k2)
    · exact Or.inr ⟨y', w', a', b', h_C hT (k1.mono fun c hc _ => ⟨hm _ _ (a'.trans (Order.le_succ _)) hc.1, hc.2⟩) k2⟩
    · exact Or.inr ⟨y, w, a, b, h_C hT k1 (hm _ _ (a.trans (Order.le_succ _)) k2)⟩
    · rcases le_total y y' with h | h
      · exact Or.inr ⟨y', w', a', b', h_C hT (k1.mono fun c hc _ => ⟨hm _ _ (Order.succ_le_succ h) hc.1, hc.2⟩) k2⟩
      · exact Or.inr ⟨y, w, a, b, h_C hT k1 (hm _ _ (Order.succ_le_succ h) k2)⟩

/-- **Every element of a hull has a normal form in this hull.** -/
theorem H_NF : ∀ {s κ x : Ordinal.{0}}, κ ≤ T → x ∈ H T s (Iio κ) → NF T s κ x := by
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
  intro κ x hκ hx
  refine H_ind hL.one (P := NF T s κ) hx (fun x h => .base h) .zero fun η γ h1 _ h2 => ?_
  obtain ⟨g1, g2, _⟩ := h2.main hL hκ fun t ht z hz x hx => ih t ht hz hx
  obtain ⟨g3, g4⟩ := Lst.nb hL h1.ex g1
  rw [← g4]
  exact .col {x | NF T s κ x} (fun _ h => h) (h1.mono fun c hc _ => ⟨hc.1.2, hc.2⟩) (g2 η h1.ex) g3
/-- **Hulls are closed under components**: if `C(η, b) ≥ κ` is in the hull and `b` is least, then the coefficients of `η` and `b` are in the hull, the former below the stage. -/
theorem H_normal {s κ η b : Ordinal.{0}} (hκ : κ ≤ T) (hη : Ex T η) (hb : b < T) (hl : Lst T η b) (h1 : κ ≤ C T η b) :
    C T η b ∈ H T s (Iio κ) ↔ G T (H T s (Iio κ) ∩ Iio s) η ∧ b ∈ H T s (Iio κ) := by
  have hT := hL.one
  refine ⟨fun h => ?_, fun h => h_C hT h.1 h.2⟩
  have h2 := H_NF hL hκ h
  have h0 := (C_mem hL hη hb).1
  generalize hv : C T η b = v at h2 h1
  cases h2 with
  | base h => exact absurd h h1.not_lt
  | zero => exact absurd (hv ▸ h0) (Ordinal.not_lt_zero _)
  | @col η' b' U' k1 k2 k3 k4 =>
    have bT : b' < T := H_lt hL (fun y (hy : y < κ) => lt_of_lt_of_le hy hκ) (k3.mem hT)
    have e := C_inj hL hη k2.ex hb bT hv
    subst e
    rw [Lst.uniq hL hl k4 hv]
    exact ⟨k2.mono fun c hc _ => ⟨(k1 c hc.1).mem hT, hc.2⟩, k3.mem hT⟩

/-- Values with the same first argument and least second arguments are ordered by the latter. -/
theorem C_lt_same {η b b' : Ordinal.{0}} (hη : Ex T η) (hb : b < T) (hb' : b' < T) (h : Lst T η b) (h' : Lst T η b') : C T η b < C T η b' ↔ b < b' := by
  constructor
  · intro h1; by_contra h2; exact absurd h1 (C_mono hL hη hb (not_lt.1 h2)).not_lt
  · exact fun h1 => (C_mono hL hη hb' h1.le).lt_of_ne (h' b h1)
/-- **The upper bound reduces to an embedding.** -/
theorem lim_le_of_embed {μ : Ordinal.{0}} (f : Ordinal.{0} → Ordinal.{0}) (hf : ∀ x < lim T, f x < μ) (hm : ∀ x < lim T, ∀ y < x, f y < f x) : lim T ≤ μ := by
  have h : ∀ x, x < lim T → x ≤ f x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih => exact fun hx => le_of_forall_lt fun y hy => (ih y hy (hy.trans hx)).trans_lt (hm x hx y hy)
  exact le_of_forall_lt fun x hx => (h x hx).trans_lt (hf x hx)
end
end ROCF.Single
