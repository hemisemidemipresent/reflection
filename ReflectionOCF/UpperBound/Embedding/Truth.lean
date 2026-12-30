import ReflectionOCF.UpperBound.Embedding.LanguageLinks

/-!
# Truth of ramified sentences, and soundness of the final derivations (all `N ≥ 3`)

`Tr A`: truth of a sentence by recursion on its rank. `val a`: the set denoted by the term `a`; an element of `T3` is read
as the ordinal it is (`od`). `sound`: a derivation with
cut rank below `Ω` proves only sets containing a true sentence.
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]

instance : WellFoundedRelation T3 := ⟨(· < ·), wellFounded_lt⟩

/-- Truth. -/
def Tr (A : lang3.F) : Prop :=
  (lang3.dj A ∧ ∃ i, ∃ _h : lang3.J A i, Tr (lang3.cp A i)) ∨
    (¬ lang3.dj A ∧ ∀ i, ∀ _h : lang3.J A i, Tr (lang3.cp A i))
termination_by lang3.rk A
decreasing_by all_goals exact lang3.rk_cp A _ (by assumption)

theorem Tr_dj {A : lang3.F} (h : lang3.dj A) : Tr A ↔ ∃ i, lang3.J A i ∧ Tr (lang3.cp A i) := by
  rw [Tr]; simp [h]
theorem Tr_cj {A : lang3.F} (h : ¬ lang3.dj A) : Tr A ↔ ∀ i, lang3.J A i → Tr (lang3.cp A i) := by
  rw [Tr]; simp [h]

theorem Tr_neg : ∀ (r : T3) (A : lang3.F), lang3.rk A = r → (Tr (lang3.neg A) ↔ ¬ Tr A) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    rintro A rfl
    have h : ∀ i, lang3.J A i → (Tr (lang3.cp (lang3.neg A) i) ↔ ¬ Tr (lang3.cp A i)) := fun i hi => by
      rw [lang3.cp_neg A i hi]; exact ih _ (lang3.rk_cp A i hi) _ rfl
    by_cases hd : lang3.dj A
    · rw [Tr_cj (fun h1 => (lang3.dj_neg A).1 h1 hd), Tr_dj hd]
      constructor
      · rintro h1 ⟨i, hi, h2⟩
        exact (h i hi).1 (h1 i ((lang3.J_neg A i).2 hi)) h2
      · intro h1 i hi
        have hi := (lang3.J_neg A i).1 hi
        exact (h i hi).2 fun h2 => h1 ⟨i, hi, h2⟩
    · rw [Tr_dj ((lang3.dj_neg A).2 hd), Tr_cj hd]
      constructor
      · rintro ⟨i, hi, h1⟩ h2
        have hi := (lang3.J_neg A i).1 hi
        exact (h i hi).1 h1 (h2 i hi)
      · intro h1
        by_contra h2
        exact h1 fun i hi => by
          by_contra h3
          exact h2 ⟨i, (lang3.J_neg A i).2 hi, (h i hi).2 h3⟩

/-- **Soundness** of derivations with cut rank below `Ω`. -/
theorem sound {H : Upper.Op T3} {a b : T3} {Γ : Set lang3.F} (h : Upper.D (Upper.rules sys3 lang3) H a b Γ)
    (hb : b < sys3.Om) : ∃ A ∈ Γ, Tr A := by
  induction h with
  | dj A i a1 hk ha hA hd hi hki hl h' h ih =>
    obtain ⟨B, rfl | hB, h1⟩ := ih hb
    · exact ⟨A, hA, (Tr_dj hd).2 ⟨i, hi, h1⟩⟩
    · exact ⟨B, hB, h1⟩
  | @cj H a b Γ A f hk ha hA hd h' h ih =>
    by_contra h1
    push_neg at h1
    refine h1 A hA ((Tr_cj hd).2 fun i hi => ?_)
    obtain ⟨B, rfl | hB, h2⟩ := ih i hi hb
    · exact h2
    · exact absurd h2 (h1 B hB)
  | cut C a1 hk ha hr h' h1 h2 ih1 ih2 =>
    obtain ⟨B, rfl | hB, h3⟩ := ih1 hb
    · obtain ⟨B, rfl | hB, h4⟩ := ih2 hb
      · exact absurd h4 ((Tr_neg _ _ rfl).1 h3)
      · exact ⟨B, hB, h4⟩
    · exact ⟨B, hB, h3⟩
  | rule r f hk ha ho hp h' hg h ih =>
    exfalso
    rcases r with C | ⟨π, k, ν, Δ⟩
    · exact absurd hb (not_lt.2 hp)
    · exact absurd hb (not_lt.2 ((sys3.om_le (sys3.mah_reg ho.1)).trans hp))

/-! ## Values of terms -/

/-- Sentences as elements of `lang3.F`. -/
def mk (A : Fo) (h : A.wf ∧ A.cl 0) : lang3.F := ⟨A, h⟩
/-- `Tr` for raw formulas. -/
def TF (A : Fo) : Prop := ∃ h, Tr (mk A h)
theorem TF_mk {A : lang3.F} : TF A.1 ↔ Tr A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, h⟩⟩
theorem TF_neg {A : Fo} (h : A.wf ∧ A.cl 0) : TF A.neg ↔ ¬ TF A := by
  have h1 := Tr_neg _ (mk A h) rfl
  have h2 : TF A.neg ↔ Tr (lang3.neg (mk A h)) := TF_mk (A := lang3.neg (mk A h))
  have h3 : TF A ↔ Tr (mk A h) := TF_mk (A := mk A h)
  rw [h2, h3, h1]
theorem TF_dj {A : Fo} (h : A.wf ∧ A.cl 0) (hd : djF A) : TF A ↔ ∃ i, JF A i ∧ TF (cpF A i) := by
  have h3 : TF A ↔ Tr (mk A h) := TF_mk (A := mk A h)
  rw [h3, Tr_dj (A := mk A h) hd]
  exact exists_congr fun i => and_congr Iff.rfl (TF_mk (A := lang3.cp (mk A h) i)).symm
theorem TF_cj {A : Fo} (h : A.wf ∧ A.cl 0) (hd : ¬ djF A) : TF A ↔ ∀ i, JF A i → TF (cpF A i) := by
  have h3 : TF A ↔ Tr (mk A h) := TF_mk (A := mk A h)
  rw [h3, Tr_cj (A := mk A h) hd]
  exact forall_congr' fun i => imp_congr Iff.rfl (TF_mk (A := lang3.cp (mk A h) i)).symm

theorem TF_and {A B : Fo} (h : (Fo.and A B).wf ∧ (Fo.and A B).cl 0) : TF (.and A B) ↔ TF A ∧ TF B := by
  rw [TF_cj h (fun h => h)]
  constructor
  · intro h1; exact ⟨h1 (.inr true) ⟨_, rfl⟩, h1 (.inr false) ⟨_, rfl⟩⟩
  · rintro ⟨h1, h2⟩ i ⟨b, rfl⟩
    cases b
    · exact h2
    · exact h1
theorem TF_or {A B : Fo} (h : (Fo.or A B).wf ∧ (Fo.or A B).cl 0) : TF (.or A B) ↔ TF A ∨ TF B := by
  rw [TF_dj h trivial]
  constructor
  · rintro ⟨i, ⟨b, rfl⟩, h1⟩
    cases b
    · exact Or.inr h1
    · exact Or.inl h1
  · rintro (h1 | h1)
    · exact ⟨.inr true, ⟨_, rfl⟩, h1⟩
    · exact ⟨.inr false, ⟨_, rfl⟩, h1⟩

/-- `c ε a`. -/
def Ep (c a : RT) : Prop := match a with
  | .L _ => True
  | .sep _ φ => TF (φ.inst c 0)
theorem TF_conjE {b : RT} {c : RT} {X : Fo} (hb : b.wf) (hc : c.wf) (hX : X.wf ∧ X.cl 0) :
    TF (conjE (.tm b) c X) ↔ Ep c b ∧ TF X := by
  cases b with
  | L α => exact (true_and _).symm ▸ Iff.rfl
  | sep α φ => exact TF_and (conj_wf (b := .tm (.sep α φ)) hb hc hX)

/-- The set denoted by a term. -/
def val (a : RT) : ZFSet.{0} :=
  ZFSet.range fun c : {c : RT // c.wf ∧ c.lv < a.lv ∧ Ep c a} => val c.1
termination_by a.lv
decreasing_by exact c.2.2.1

theorem mem_val {a : RT} {x : ZFSet.{0}} : x ∈ val a ↔ ∃ c : RT, c.wf ∧ c.lv < a.lv ∧ Ep c a ∧ val c = x := by
  rw [val, ZFSet.mem_range]
  constructor
  · rintro ⟨c, h⟩; exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, h⟩
  · rintro ⟨c, h1, h2, h3, h⟩; exact ⟨⟨c, h1, h2, h3⟩, h⟩
theorem Ix {a b : RT} (hb : b.wf) {P : RT → Prop} :
    (∃ i : II, i.lv < a.lv ∧ P i.t) ↔ ∃ c : RT, c.wf ∧ c.lv < a.lv ∧ P c := by
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i.t, i.t_wf, h1, h2⟩
  · rintro ⟨c, h1, h2, h3⟩; exact ⟨.inl ⟨c, h1⟩, h2, h3⟩

/-- Truth of `b ∈ a` is truth in the universe of sets, and similarly for equations. -/
theorem TF_atom : ∀ (r : Pa),
    (∀ a b : RT, a.wf → b.wf → (Fo.mem (.tm a) (.tm b)).r ≤ r → (TF (.mem (.tm a) (.tm b)) ↔ val a ∈ val b)) ∧
    (∀ a b : RT, a.wf → b.wf → (eqF a b).r ≤ r → (TF (eqF a b) ↔ val a = val b)) := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    refine ⟨fun a b ha hb hr => ?_, fun a b ha hb hr => ?_⟩
    · have hw : (Fo.mem (.tm a) (.tm b)).wf ∧ (Fo.mem (.tm a) (.tm b)).cl 0 := ⟨⟨ha, hb⟩, trivial, trivial⟩
      rw [TF_dj hw trivial, mem_val]
      constructor
      · rintro ⟨i, hi, h1⟩
        have h2 := (TF_conjE hb i.t_wf (eqF_wf i.t_wf ha)).1 h1
        refine ⟨i.t, i.t_wf, hi, h2.1, ?_⟩
        refine ((ih _ ?_).2 i.t a i.t_wf ha le_rfl).1 h2.2
        refine lt_of_lt_of_le ((lt_sh (Nat.succ_pos 0)).trans (eqF_r (P := (Fo.mem (.tm a) (.tm b)).r) ?_ (le_max_left _ _))) hr
        exact lt_of_lt_of_le (by rw [II.r_l]; exact hi.trans_le (RT.r_l b hb).ge) (le_l (p := sh b.r 1) (le_max_right _ _))
      · rintro ⟨c, hc, h1, h2, h3⟩
        refine ⟨.inl ⟨c, hc⟩, h1, (TF_conjE hb hc (eqF_wf hc ha)).2 ⟨h2, ?_⟩⟩
        refine ((ih _ ?_).2 c a hc ha le_rfl).2 h3
        refine lt_of_lt_of_le ((lt_sh (Nat.succ_pos 0)).trans (eqF_r (P := (Fo.mem (.tm a) (.tm b)).r) ?_ (le_max_left _ _))) hr
        exact lt_of_lt_of_le (by rw [RT.r_l c hc]; exact h1.trans_le (RT.r_l b hb).ge) (le_l (p := sh b.r 1) (le_max_right _ _))
    · have hw := eqF_wf ha hb
      have half : ∀ a b : RT, a.wf → b.wf → (Fo.all (.tm a) (.mem (.var 0) (.tm b))).r < r →
          (TF (.all (.tm a) (.mem (.var 0) (.tm b))) ↔ val a ⊆ val b) := by
        intro a b ha hb hr
        have hw : (Fo.all (.tm a) (.mem (.var 0) (.tm b))).wf ∧ (Fo.all (.tm a) (.mem (.var 0) (.tm b))).cl 0 :=
          ⟨⟨ha, trivial, hb⟩, trivial, Nat.succ_pos 0, trivial⟩
        have key : ∀ i : II, i.lv < a.lv → (TF (cpF (.all (.tm a) (.mem (.var 0) (.tm b))) i) ↔
            (Ep i.t a → val i.t ∈ val b)) := by
          intro i hi
          have hr2 := cp_r (.all (.tm a) (.mem (.var 0) (.tm b))) i hw.1 hi
          have hw2 : (Fo.mem (.tm i.t) (.tm b)).wf ∧ (Fo.mem (.tm i.t) (.tm b)).cl 0 :=
            ⟨⟨i.t_wf, hb⟩, trivial, trivial⟩
          have e : cpF (.all (.tm a) (.mem (.var 0) (.tm b))) i =
              (conjE (.tm a) i.t (Fo.mem (.tm i.t) (.tm b)).neg).neg := by
            rw [← disj_neg, neg_negF]; rfl
          have hr3 : (Fo.mem (.tm i.t) (.tm b)).r ≤ (cpF (.all (.tm a) (.mem (.var 0) (.tm b))) i).r := by
            rw [e, neg_r]
            cases a with
            | L α => exact le_of_eq (neg_r _).symm
            | sep α φ =>
              show _ ≤ sh (max _ _) 1
              rw [neg_r]; exact (le_max_right _ _).trans (le_sh _ _)
          rw [e, TF_neg (conj_wf (b := .tm a) ha i.t_wf ⟨(neg_wf _).2 hw2.1, (neg_cl _ _).2 hw2.2⟩),
            TF_conjE ha i.t_wf ⟨(neg_wf _).2 hw2.1, (neg_cl _ _).2 hw2.2⟩, TF_neg hw2,
            (ih _ (hr3.trans_lt (hr2.trans hr))).1 _ _ i.t_wf hb le_rfl]
          tauto
        rw [TF_cj hw (fun h => h)]
        constructor
        · intro h1 x hx
          obtain ⟨c, hc, h2, h3, rfl⟩ := mem_val.1 hx
          exact (key (.inl ⟨c, hc⟩) h2).1 (h1 (.inl ⟨c, hc⟩) h2) h3
        · intro h1 i hi
          exact (key i hi).2 fun h2 => h1 (mem_val.2 ⟨i.t, i.t_wf, hi, h2, rfl⟩)
      rw [eqF, TF_and hw, half a b ha hb, half b a hb ha]
      · constructor
        · rintro ⟨h1, h2⟩; exact ZFSet.ext fun z => ⟨fun h => h1 h, fun h => h2 h⟩
        · rintro h; rw [h]; exact ⟨fun _ h => h, fun _ h => h⟩
      · exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (lt_sh (Nat.succ_pos 0))) hr
      · exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (lt_sh (Nat.succ_pos 0))) hr
theorem TF_mem {a b : RT} (ha : a.wf) (hb : b.wf) : TF (.mem (.tm a) (.tm b)) ↔ val a ∈ val b :=
  (TF_atom _).1 a b ha hb le_rfl
theorem TF_eq {a b : RT} (ha : a.wf) (hb : b.wf) : TF (eqF a b) ↔ val a = val b :=
  (TF_atom _).2 a b ha hb le_rfl

/-- The ordinal of an element of `T3`. -/
def od (x : T3) : Ordinal.{0} := Ordinal.typein (α := T3) (· < ·) x
theorem od_lt {x y : T3} (h : x < y) : od x < od y := (Ordinal.typein_lt_typein (α := T3) (· < ·)).2 h
/-- The rank of the set denoted by `a` is at most the level of `a`. -/
theorem rank_val : ∀ (x : T3) (a : RT), a.lv = x → (val a).rank ≤ od x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rintro a rfl
    rw [ZFSet.rank_le_iff]
    intro y hy
    obtain ⟨c, hc, h1, _, rfl⟩ := mem_val.1 hy
    exact (ih _ h1 c rfl).trans_lt (od_lt h1)
end
end ROCF.ON
