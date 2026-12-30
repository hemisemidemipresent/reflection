import ReflectionOCF.LowerBound.WellOrdering.Core

/-!
# Distinguished sets inside `KP + Π_N`-reflection

Accessible parts as sets (`dat_ex`), `Vd` depends only on smaller elements (`vd_congr`), distinguished sets are comparable (`cmp`, `Dt.total`), the extension lemma (`ext_set`).
-/
namespace ROCF.Ln
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {L n : ℕ} (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R L n)
include H

/-! ## Well-foundedness with witnesses -/
theorem wr_ti {S g : M} (hg : Cg E R S g) {P : M → Prop} (hP : Dq E false fun q : Unit × M => P q.2)
    (h : ∀ y, E y S → (∀ z, E z S → R.lt z y → P z) → P y) {t : M} (ht : Wr E R S g t) : P t := by
  haveI := H.nonempty
  have key : ∀ u, ∀ y p, E p g → Pr E p y u → P y := by
    refine ind_dq H ?_ fun u ih y p hp hpr => ?_
    · refine Dq.all (R := fun (q : Unit × M) y => ∀ p, E p g → Pr E p y q.2 → P y) (Dq.all (R := fun (q : (Unit × M) × M) p => E p g → Pr E p q.2 q.1.2 → P q.2) ?_)
      exact Dq.imp (Dq.mem (by vr) (by vr)) (Dq.imp (Dq.any (d_pr (by vr) (by vr) (by vr))) (Dq.a1 hP (by vr)))
    obtain ⟨s, h1, h2, h3⟩ := hpr.mem
    obtain ⟨h4, h5⟩ := hg p hp s h1 y h2 u h3 hpr
    refine h y h4 fun z hz hlt => ?_
    obtain ⟨w, hw, q, hq, h6⟩ := h5 z hz hlt
    exact ih w hw z q hq h6
  obtain ⟨_, p, hp, s, _, u, _, hpr⟩ := ht
  exact key u t p hp hpr
include D in
/-- One more element. -/
theorem wr_step {S t : M} (ht : E t S) (h : ∀ s, E s S → R.lt s t → ∃ g, Wr E R S g s) : ∃ g, Wr E R S g t := by
  haveI := H.nonempty
  have hE : Ex E := H.ext
  obtain ⟨S', hS'⟩ := sep_dq H (R := fun (_ : Unit) s => R.lt s t) (by dx [D.elt]) () S
  -- collect the witnesses
  obtain ⟨Z, hZ⟩ : ∃ Z, ∀ s, E s S' → ∃ g, E g Z ∧ Wr E R S g s := by
    have hd := D.dWr (Γ := (Unit × M) × M) (f := fun _ => S) (g := fun q => q.2) (l := fun q => q.1.2) (Ctx.c _) (by vr) (by vr)
    exact coll_dq H hd S' fun s hs => h s ((hS' s).1 hs).1 ((hS' s).1 hs).2
  obtain ⟨Z', hZ'⟩ := sep_dq H (R := fun (_ : Unit) g => Cg E R S g) (D.dCg (Ctx.c _) (by vr)) () Z
  obtain ⟨G, hG⟩ := un_ex H Z'
  have hC : Cg E R S G := by
    intro p hp s hs y hy u hu hpr
    obtain ⟨g, hg, hpg⟩ := (hG p).1 hp
    obtain ⟨h1, h2⟩ := ((hZ' g).1 hg).2 p hpg s hs y hy u hu hpr
    refine ⟨h1, fun z hz hlt => ?_⟩
    obtain ⟨w, hw, q, hq, h3⟩ := h2 z hz hlt
    exact ⟨w, hw, q, (hG q).2 ⟨g, hg, hq⟩, h3⟩
  obtain ⟨u1, hu1⟩ := un_ex H G
  obtain ⟨u, hu⟩ := un_ex H u1
  obtain ⟨p, hp⟩ := pr_ex (up_ex H) t u
  obtain ⟨g, hg⟩ := adj_ex H G p
  have hs : ∀ z, E z S → R.lt z t → ∃ w, E w u ∧ ∃ q, E q g ∧ Pr E q z w := by
    intro z hz hlt
    obtain ⟨g', hg', hw⟩ := hZ z ((hS' z).2 ⟨hz, hlt⟩)
    obtain ⟨hc, q, hq, s, hs, w, hw, hpr⟩ := hw
    have hqG := (hG q).2 ⟨g', (hZ' g').2 ⟨hg', hc⟩, hq⟩
    exact ⟨w, (hu w).2 ⟨s, (hu1 s).2 ⟨q, hqG, hs⟩, hw⟩, q, (hg q).2 (Or.inl hqG), hpr⟩
  obtain ⟨s, h1, _, h2⟩ := hp.mem
  refine ⟨g, fun q hq s hs y hy v hv hpr => ?_, p, (hg p).2 (Or.inr rfl), s, h1, u, h2, hp⟩
  rcases (hg q).1 hq with hq | rfl
  · obtain ⟨h3, h4⟩ := hC q hq s hs y hy v hv hpr
    refine ⟨h3, fun z hz hlt => ?_⟩
    obtain ⟨w, hw, q', hq', h5⟩ := h4 z hz hlt
    exact ⟨w, hw, q', (hg q').2 (Or.inl hq'), h5⟩
  · obtain ⟨rfl, rfl⟩ := hpr.inj hp; exact ⟨ht, hs⟩

include D in
/-- The accessible part of a set `S` of terms. -/
theorem acc_set (S : M) : ∃ Z, (∀ t, E t Z → E t S ∧ ∃ g, Wr E R S g t) ∧ ∀ t, E t S → (∀ s, E s S → R.lt s t → E s Z) → E t Z := by
  haveI := H.nonempty
  let St : (M → Prop) → Unit → Prop := fun B _ => ∀ t, B t → E t S → (∀ s, B s → E s S ∧ R.lt s t → ∃ g, B g ∧ Wr E R S g s) → ∃ g, B g ∧ Wr E R S g t
  have hl : LV E true 3 St := by
    refine LV.all (R := fun B (_ : Unit) t => E t S → (∀ s, B s → E s S ∧ R.lt s t → ∃ g, B g ∧ Wr E R S g s) → ∃ g, B g ∧ Wr E R S g t) ?_
    refine LV.imp (LV.base (R := fun q : Unit × M => E q.2 S) (by dx [])) (LV.step (LV.imp (b := false) ?_ (LV.succ (LV.ex (LV.base (R := fun q : (Unit × M) × M =>
      Wr E R S q.2 q.1.2) (by dx [D.dWr]))))))
    refine LV.all (R := fun B (q : Unit × M) s => E s S ∧ R.lt s q.2 → ∃ g, B g ∧ Wr E R S g s) ?_
    exact LV.imp (LV.base (R := fun q : (Unit × M) × M => E q.2 S ∧ R.lt q.2 q.1.2) (by dx [D.elt])) (LV.step (LV.ex (LV.base (R := fun q : ((Unit × M) × M) × M =>
      Wr E R S q.2 q.1.2) (by dx [D.dWr]))))
  obtain ⟨A, _, htr, hq, h⟩ := refl_lv H hl (γ := ()) (fun t _ ht hs => by
    obtain ⟨g, hg⟩ := wr_step H D ht fun s h1 h2 => let ⟨g, _, h3⟩ := hs s trivial ⟨h1, h2⟩; ⟨g, h3⟩
    exact ⟨g, trivial, hg⟩) ![S]
  have hSA : E S A := hq 0
  obtain ⟨Z, hZ⟩ := sep_dq H (R := fun (_ : Unit) t => ∃ g, E g A ∧ Wr E R S g t) (by dx [D.dWr]) () S
  refine ⟨Z, fun t ht => ⟨((hZ t).1 ht).1, let ⟨g, _, h⟩ := ((hZ t).1 ht).2; ⟨g, h⟩⟩, fun t ht hs => (hZ t).2 ⟨ht, ?_⟩⟩
  exact h t (htr S hSA t ht) ht fun s _ h1 => ((hZ s).1 (hs s h1.1 h1.2)).2

/-! ## Accessible parts -/
include D in
theorem wr_sub {S S' g b : M} (hS : ∀ y, E y S → E y S') (hg : Wr E R S' g b) (hb : E b S) : ∃ g', Wr E R S g' b := by
  haveI := H.nonempty
  refine wr_ti H hg.1 (P := fun b => E b S → ∃ g', Wr E R S g' b) (Dq.imp (Dq.any (by dx [])) (Dq.ex (Dq.any (by dx [D.dWr])))) (fun y hy ih hyS => ?_) hg hb
  exact wr_step H D hyS fun z hz hlt => ih z (hS z hz) hlt hz
omit H in
theorem IsA.mono {U : M → Prop} {a a' t S A : M} (h : IsA E T R U a t S A) (ha : ∀ x, E x a → E x a') : IsA E T R U a' t S A :=
  ⟨h.1, h.2.1, fun y hy => ⟨(h.2.2.1 y hy).1, let ⟨g, h1, h2⟩ := (h.2.2.1 y hy).2; ⟨g, ha g h1, h2⟩⟩, h.2.2.2⟩
include D in
theorem dat_ex {U : M → M → Prop} (hU : Dq E true fun q : (Unit × M) × M => U q.1.2 q.2) (x : M) : ∃ a, Dat E T R (U x) a := by
  haveI := H.nonempty
  have dC : ∀ {Γ : Type} [Ctx M Γ] {f g l : Γ → M}, Vr f → Vr g → Vr l → Dq E true fun γ => Cc E T R (U (f γ)) (g γ) (l γ) := fun hf hg hl => D.dCc hU hf hg hl
  have h1 : ∀ t, E t T → ∃ a, ∃ S, E S a ∧ ∃ A, E A a ∧ IsA E T R (U x) a t S A := by
    intro t _
    obtain ⟨S, hS⟩ := sep_dq H (R := fun (_ : Unit) y => Cc E T R (U x) t y) (dC (Ctx.c x) (Ctx.c t) (by vr)) () T
    obtain ⟨A, h1, h2⟩ := acc_set H D S
    obtain ⟨c, hc⟩ := coll_dq H (R := fun y g => Wr E R S g y) (by dx [D.dWr]) A fun y hy => (h1 y hy).2
    obtain ⟨c1, hc1⟩ := adj_ex H c S
    obtain ⟨c2, hc2⟩ := adj_ex H c1 A
    refine ⟨c2, S, (hc2 S).2 (Or.inl ((hc1 S).2 (Or.inr rfl))), A, (hc2 A).2 (Or.inr rfl), fun y yT => (hS y).trans ⟨fun h => h.2, fun h => ⟨yT, h⟩⟩, fun y hy => ((hS y).1 hy).1, fun y hy => ?_, h2⟩
    obtain ⟨g, hg, hw⟩ := hc y hy
    exact ⟨(h1 y hy).1, g, (hc2 g).2 (Or.inl ((hc1 g).2 (Or.inl hg))), hw⟩
  obtain ⟨v, hv⟩ := coll_dq H (R := fun t a => ∃ S, E S a ∧ ∃ A, E A a ∧ IsA E T R (U x) a t S A) (by
    refine Dq.bex (by vr) ?_
    refine Dq.bex (by vr) ?_
    exact D.dIsA hU (σ := fun q : (((Unit × M) × M) × M) × M => (((((() , x), q.1.1.2), q.1.1.1.2), q.1.2), q.2))
      (((((ROCF.Sb.u.p (Ctx.c x)).p (by vr)).p (by vr)).p (by vr)).p (by vr))) T h1
  obtain ⟨a, ha⟩ := un_ex H v
  refine ⟨a, fun t tT => ?_⟩
  obtain ⟨b, hb, S, hS, A, hA, h⟩ := hv t tT
  have hs : ∀ x, E x b → E x a := fun x hx => (ha x).2 ⟨b, hb, hx⟩
  exact ⟨S, hs S hS, A, hs A hA, h.mono hs⟩
include D F
omit D in
theorem cc_congr {U U' : M → Prop} {t y : M} (h : ∀ d, R.V d → R.lt d t → U d → U' d) (hc : Cc E T R U t y) : Cc E T R U' t y :=
  ⟨hc.1, fun d dT hd => h d (F.crV hd).1 (F.crV hd).2.1 (hc.2 d dT hd)⟩
theorem isA_uniq {U U' : M → Prop} {a a' t S S' A A' : M} (h : ∀ d, R.V d → R.lt d t → (U d ↔ U' d)) (h1 : IsA E T R U a t S A) (h2 : IsA E T R U' a' t S' A') :
    S = S' ∧ ∀ y, E y A → E y A' := by
  haveI := H.nonempty
  have hS : S = S' := H.ext _ _ fun y => by
    constructor
    · intro hy; have yT := h1.2.1 y hy
      exact (h2.1 y yT).2 (cc_congr H F (fun d vd hd => (h d vd hd).1) ((h1.1 y yT).1 hy))
    · intro hy; have yT := h2.2.1 y hy
      exact (h1.1 y yT).2 (cc_congr H F (fun d vd hd => (h d vd hd).2) ((h2.1 y yT).1 hy))
  subst hS
  refine ⟨rfl, fun y hy => ?_⟩
  obtain ⟨_, g, _, hg⟩ := h1.2.2.1 y hy
  exact wr_ti H hg.1 (P := fun y => E y A') (Dq.any (by dx [])) (fun y hy ih => h2.2.2.2 y hy ih) hg
theorem vd_of {U : M → Prop} {a t : M} (h : VdA E T R U a t) : Vd E T R U t := by
  rcases h with h | ⟨b, _, h1, S, _, A, _, h2, h3⟩
  · exact Or.inl h
  · obtain ⟨_, g, _, hg⟩ := h2.2.2.1 b h3
    exact Or.inr ⟨b, h1, S, g, fun y => ⟨fun hy => ⟨h2.2.1 y hy, (h2.1 y (h2.2.1 y hy)).1 hy⟩, fun hy => (h2.1 y hy.1).2 hy.2⟩, hg⟩
theorem vdA_of {U : M → Prop} {a t : M} (hD : Dat E T R U a) (vt : R.V t) (h : Vd E T R U t) : VdA E T R U a t := by
  haveI := H.nonempty
  rcases h with h | ⟨b, h1, S, g, h2, hg⟩
  · exact Or.inl h
  · obtain ⟨S', hS', A, hA, h3⟩ := hD t (F.VT vt)
    have e : S = S' := H.ext _ _ fun y => (h2 y).trans ⟨fun h => (h3.1 y h.1).2 h.2, fun h => ⟨h3.2.1 y h, (h3.1 y (h3.2.1 y h)).1 h⟩⟩
    subst e
    exact Or.inr ⟨b, (F.stB h1).2.1, h1, S, hS', A, hA, h3, wr_ti H hg.1 (P := fun y => E y A) (Dq.any (by dx [])) (fun y hy ih => h3.2.2.2 y hy ih) hg⟩
/-- `Vd` for a smaller set, if the critical parts are in it. -/
theorem vd_sub {U : M → M → Prop} (hU : Dq E true fun q : (Unit × M) × M => U q.1.2 q.2) {x : M} {U' : M → Prop} {t : M}
    (h : ∀ d, R.V d → R.lt d t → U x d → U' d) (hK : KS E T R (U x) t) (hV : Vd E T R U' t) : Vd E T R (U x) t := by
  haveI := H.nonempty
  rcases hV with h1 | ⟨b, h1, S, g, h2, hg⟩
  · exact Or.inl h1
  · obtain ⟨S', hS'⟩ := sep_dq H (R := fun (_ : Unit) y => Cc E T R (U x) t y) (D.dCc hU (Ctx.c x) (Ctx.c t) (by vr)) () T
    obtain ⟨g', hg'⟩ := wr_sub H D (S := S') (fun y hy => (h2 y).2 ⟨((hS' y).1 hy).1, cc_congr H F h ((hS' y).1 hy).2⟩) hg
      ((hS' b).2 ⟨(F.stB h1).2.1, (F.coA h1).1, fun d dT hd => hK d dT ((F.coA h1).2 d hd)⟩)
    exact Or.inr ⟨b, h1, S', g', hS', hg'⟩
omit D in
theorem ks_congr {U U' : M → Prop} {t : M} (h : ∀ d, R.V d → R.lt d t → U d → U' d) (hK : KS E T R U t) : KS E T R U' t :=
  fun d dT hd => h d (F.KV hd).2.1 (F.KV hd).2.2.1 (hK d dT hd)
omit D in
theorem gg_congr {U U' : M → Prop} {t : M} (h : ∀ d, R.V d → R.lt d t → (U d ↔ U' d)) (hG : Gg E T R U t) : Gg E T R U' t := by
  refine ⟨ks_congr H F (fun d vd hd => (h d vd hd).1) hG.1, fun s sT hB hK => ?_⟩
  obtain ⟨_, vs, hlt⟩ := F.Bt1 hB
  exact (h s vs hlt).1 (hG.2 s sT hB (ks_congr H F (fun d vd hd => (h d vd (F.tr hd hlt)).2) hK))
theorem vd_congr {X : M} {U' : M → Prop} {t : M} (h : ∀ d, R.V d → R.lt d t → (E d X ↔ U' d)) (hK : KS E T R U' t) (hV : Vd E T R U' t) : Vd E T R (fun x => E x X) t :=
  haveI := H.nonempty
  vd_sub H D F (U := fun x d => E d x) (by dx []) (x := X) (fun d vd hd => (h d vd hd).1) (ks_congr H F (fun d vd hd => (h d vd hd).2) hK) hV
theorem Ds.dt {X h : M} (hX : Ds E T R X h) : Dt E T R X :=
  ⟨fun t ht => let ⟨h1, ⟨g, _, h2⟩, h3, h4⟩ := hX.1 t ht; ⟨h1, ⟨g, h2⟩, h3, vd_of H D F h4⟩, fun t vt hx hG hV => hX.2.1 t (F.VT vt) vt hx hG (vdA_of H D F hX.2.2 vt hV)⟩
theorem Dt.ds {X : M} (hX : Dt E T R X) : ∃ h, Ds E T R X h := by
  haveI := H.nonempty
  obtain ⟨h1, hh⟩ := coll_dq H (R := fun t g => Wr E R X g t) (by dx [D.dWr]) X fun t ht => (hX.1 t ht).2.1
  obtain ⟨a, ha⟩ := dat_ex H D (T := T) (U := fun x d => E d x) (by dx []) X
  obtain ⟨p, hp⟩ := H.pair h1 a
  obtain ⟨h, hh'⟩ := un_ex H p
  have m1 : ∀ x, E x h1 → E x h := fun x hx => (hh' x).2 ⟨h1, hp.1, hx⟩
  have m2 : ∀ x, E x a → E x h := fun x hx => (hh' x).2 ⟨a, hp.2, hx⟩
  have hD : Dat E T R (fun x => E x X) h := fun t tT => let ⟨S, hS, A, hA, h⟩ := ha t tT; ⟨S, m2 S hS, A, m2 A hA, h.mono m2⟩
  exact ⟨h, fun t ht => ⟨(hX.1 t ht).1, let ⟨g, h3, h4⟩ := hh t ht; ⟨g, m1 g h3, h4⟩, (hX.1 t ht).2.2.1, vdA_of H D F hD (hX.1 t ht).1 (hX.1 t ht).2.2.2⟩,
    fun t tT vt hx hG hV => hX.2 t vt hx hG (vd_of H D F hV), hD⟩

/-! ## Comparison -/
theorem cmp {X Y t y : M} (hX : Dt E T R X) (hY : Dt E T R Y) (ht : E t X) (hy : E y Y) (hN : leR R t y) : E t Y := by
  haveI := H.nonempty
  obtain ⟨_, ⟨g, hg⟩, _⟩ := hX.1 t ht
  refine wr_ti H hg.1 (P := fun t => leR R t y → E t Y) (by refine Dq.any ?_; dx [D.ele]) (fun t ht ih hN => ?_) hg hN
  rcases hN with rfl | hN
  · exact hy
  obtain ⟨vt, _, hG, hV⟩ := hX.1 t ht
  have hXY : ∀ s, E s X → R.lt s t → E s Y := fun s hs hlt => ih s hs hlt (Or.inr (F.tr hlt hN))
  -- `Y ∩ t ⊆ X`
  have hYX : ∀ s, E s Y → R.lt s t → E s X := by
    intro s hs
    obtain ⟨_, ⟨g, hg⟩, _⟩ := hY.1 s hs
    refine wr_ti H hg.1 (P := fun s => R.lt s t → E s X) (by refine Dq.any ?_; dx [D.elt]) (fun s hs ihs hlt => ?_) hg
    obtain ⟨vs, _, hGs, hVs⟩ := hY.1 s hs
    have e : ∀ d, R.V d → R.lt d s → (E d X ↔ E d Y) := fun d _ hd => ⟨fun h => hXY d h (F.tr hd hlt), fun h => ihs d h hd (F.tr hd hlt)⟩
    exact hX.2 s vs ⟨t, ht, hlt⟩ (gg_congr H F (fun d vd hd => (e d vd hd).symm) hGs) (vd_congr H D F e hGs.1 hVs)
  have e : ∀ d, R.V d → R.lt d t → (E d Y ↔ E d X) := fun d _ hd => ⟨fun h => hYX d h hd, fun h => hXY d h hd⟩
  exact hY.2 t vt ⟨y, hy, hN⟩ (gg_congr H F (fun d vd hd => (e d vd hd).symm) hG) (vd_congr H D F e hG.1 hV)
/-- Distinguished sets are comparable. -/
theorem Dt.total {X Y : M} (hX : Dt E T R X) (hY : Dt E T R Y) : (∀ t, E t X → E t Y) ∨ ∀ t, E t Y → E t X := by
  by_cases h1 : ∀ t, E t X → ∃ y, E y Y ∧ leR R t y
  · exact Or.inl fun t ht => let ⟨y, hy, hN⟩ := h1 t ht; cmp H D F hX hY ht hy hN
  · push_neg at h1
    obtain ⟨x, hx, h1⟩ := h1
    refine Or.inr fun y hy => cmp H D F hY hX hy hx ?_
    rcases F.tot (F.VT (hX.1 x hx).1) (F.VT (hY.1 y hy).1) with h2 | h2 | h2
    exacts [absurd (Or.inr h2) (h1 y hy), absurd (Or.inl h2) (h1 y hy), Or.inr h2]

/-- **Extension lemma.** -/
theorem ext_set {X η : M} (hX : Dt E T R X) (vη : R.V η) (hG : Gg E T R (fun x => E x X) η) (hV : Vd E T R (fun x => E x X) η)
    (h8 : ∀ γ, R.V γ → R.Bl γ η → Gg E T R (fun x => E x X) γ → Vd E T R (fun x => E x X) γ → E γ X) : ∃ Y, Dt E T R Y ∧ E η Y := by
  haveI := H.nonempty
  have ηT := F.VT vη
  by_cases hA : ∃ x, E x X ∧ leR R η x
  · obtain ⟨x, hx, rfl | h⟩ := hA
    exacts [⟨X, hX, hx⟩, ⟨X, hX, hX.2 η vη ⟨x, hx, h⟩ hG hV⟩]
  push_neg at hA
  have hXη : ∀ x, E x X → R.lt x η := fun x hx => by
    rcases F.tot (F.VT (hX.1 x hx).1) ηT with h | h | h
    exacts [h, absurd (Or.inl h.symm) (hA x hx), absurd (Or.inr h) (hA x hx)]
  obtain ⟨Y, hY⟩ := adj_ex H X η
  have hXY : ∀ x, E x X → E x Y := fun x hx => (hY x).2 (Or.inl hx)
  have hYX : ∀ x, E x Y → R.lt x η → E x X := fun x hx hlt => ((hY x).1 hx).resolve_right fun h => F.irr (h ▸ hlt)
  have e : ∀ t, leR R t η → ∀ d, R.V d → R.lt d t → (E d X ↔ E d Y) := fun t ht d _ hd =>
    ⟨hXY d, fun h => hYX d h (ht.elim (fun e => e ▸ hd) fun h => F.tr hd h)⟩
  have wX : ∀ t, E t X → ∃ g, Wr E R Y g t := by
    intro t ht
    obtain ⟨_, ⟨g, hg⟩, _⟩ := hX.1 t ht
    refine wr_ti H hg.1 (P := fun t => ∃ g, Wr E R Y g t) (Dq.ex (by refine Dq.any ?_; dx [D.dWr])) (fun y hy ih => ?_) hg
    exact wr_step H D (hXY y hy) fun s hs hlt => ih s (hYX s hs (F.tr hlt (hXη y hy))) hlt
  have fw : ∀ t, leR R t η → Gg E T R (fun x => E x X) t → Vd E T R (fun x => E x X) t → Gg E T R (fun x => E x Y) t ∧ Vd E T R (fun x => E x Y) t := fun t ht h1 h2 =>
    ⟨gg_congr H F (e t ht) h1, vd_congr H D F (fun d vd hd => (e t ht d vd hd).symm) h1.1 h2⟩
  refine ⟨Y, ⟨fun t ht => ?_, fun t vt ⟨y, hy, hlt⟩ h1 h2 => ?_⟩, (hY η).2 (Or.inr rfl)⟩
  · rcases (hY t).1 ht with ht | rfl
    · obtain ⟨h1, _, h2, h3⟩ := hX.1 t ht
      obtain ⟨h4, h5⟩ := fw t (Or.inr (hXη t ht)) h2 h3
      exact ⟨h1, wX t ht, h4, h5⟩
    · obtain ⟨h4, h5⟩ := fw t (Or.inl rfl) hG hV
      exact ⟨vη, wr_step H D ht fun s hs hlt => wX s (hYX s hs hlt), h4, h5⟩
  · have htη : R.lt t η := by
      rcases (hY y).1 hy with hy | rfl
      exacts [F.tr hlt (hXη y hy), hlt]
    have h1' : Gg E T R (fun x => E x X) t := gg_congr H F (fun d vd hd => (e t (Or.inr htη) d vd hd).symm) h1
    have h2' : Vd E T R (fun x => E x X) t := vd_congr H D F (e t (Or.inr htη)) h1.1 h2
    refine hXY t ?_
    rcases F.climb vt vη htη with h5 | ⟨τ, h5, h6, h7⟩
    · exact h8 t vt h5 h1' h2'
    · have hτ := hG.2 τ (F.VT (F.Bt1 h6).2.1) h6 fun d dT hd => h1'.1 d dT (h7 d hd)
      rcases h5 with rfl | h5
      exacts [hτ, hX.2 t vt ⟨τ, hτ, h5⟩ h1' h2']
end
end ROCF.Ln
