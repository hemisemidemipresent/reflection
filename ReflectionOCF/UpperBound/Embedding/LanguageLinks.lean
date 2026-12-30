import ReflectionOCF.UpperBound.Embedding.Language

/-! # The language of ramified set theory satisfies the assumptions `RLang` and `Link` (all `N ≥ 3`) -/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]

/-- Sentences. -/
def FF : Type := {A : Fo // A.wf ∧ A.cl 0}
/-- Indices: terms, and `true`, `false` for the two parts of `A ∨ B`, `A ∧ B`. -/
def II : Type := {a : RT // a.wf} ⊕ Bool
/-- An index read as a term. -/
def II.t : II → RT
  | .inl a => a.1
  | .inr _ => .L T3.zero
theorem II.t_wf (i : II) : i.t.wf := by cases i with | inl a => exact a.2 | inr _ => trivial
def II.lv (i : II) : T3 := i.t.lv
def II.k (i : II) : Set T3 := i.t.k
theorem inr_k (b : Bool) : II.k (.inr b) = ∅ := by
  ext x; constructor
  · rintro ⟨rfl, h⟩; exact h rfl
  · exact fun h => absurd h id
theorem II.r_l (i : II) : i.t.r.l = i.lv := RT.r_l _ i.t_wf

def At.lv : At → T3
  | .var _ => T3.zero
  | .tm a => a.lv
theorem At.r_l {a : At} (h : a.wf) : a.r.l = a.lv := by
  cases a with
  | var _ => rfl
  | tm a => exact RT.r_l a h

/-- `c = a`. -/
def eqF (c a : RT) : Fo := .and (.all (.tm c) (.mem (.var 0) (.tm a))) (.all (.tm a) (.mem (.var 0) (.tm c)))
/-- `c ε b ∧ X`. -/
def conjE (b : At) (c : RT) (X : Fo) : Fo :=
  match b with
  | .tm (.sep _ φ) => .and (φ.inst c 0) X
  | _ => X
/-- `¬ c ε b ∨ X`. -/
def disjN (b : At) (c : RT) (X : Fo) : Fo :=
  match b with
  | .tm (.sep _ φ) => .or (φ.inst c 0).neg X
  | _ => X
theorem disj_neg (b : At) (c : RT) (X : Fo) : disjN b c X.neg = (conjE b c X).neg := by
  unfold disjN conjE; split <;> rfl

def djF : Fo → Prop
  | .mem _ _ => True
  | .nmem _ _ => False
  | .and _ _ => False
  | .or _ _ => True
  | .ex _ _ => True
  | .all _ _ => False
def JF : Fo → II → Prop
  | .mem _ b, i => i.lv < b.lv
  | .nmem _ b, i => i.lv < b.lv
  | .and _ _, i => ∃ b, i = .inr b
  | .or _ _, i => ∃ b, i = .inr b
  | .ex a _, i => i.lv < a.lv
  | .all a _, i => i.lv < a.lv
def At.t : At → RT
  | .var _ => .L T3.zero
  | .tm a => a
def pick (i : II) (A B : Fo) : Fo :=
  match i with
  | .inr false => B
  | _ => A
def cpF : Fo → II → Fo
  | .mem a b, i => conjE b i.t (eqF i.t a.t)
  | .nmem a b, i => disjN b i.t (eqF i.t a.t).neg
  | .and A B, i => pick i A B
  | .or A B, i => pick i A B
  | .ex a B, i => conjE a i.t (B.inst i.t 0)
  | .all a B, i => disjN a i.t (B.inst i.t 0)

theorem dj_negF : ∀ A : Fo, djF A.neg ↔ ¬ djF A
  | .mem _ _ => by simp [djF, Fo.neg]
  | .nmem _ _ => by simp [djF, Fo.neg]
  | .and _ _ => by simp [djF, Fo.neg]
  | .or _ _ => by simp [djF, Fo.neg]
  | .ex _ _ => by simp [djF, Fo.neg]
  | .all _ _ => by simp [djF, Fo.neg]
theorem J_negF : ∀ (A : Fo) (i : II), JF A.neg i ↔ JF A i
  | .mem _ _, _ => Iff.rfl
  | .nmem _ _, _ => Iff.rfl
  | .and _ _, _ => Iff.rfl
  | .or _ _, _ => Iff.rfl
  | .ex _ _, _ => Iff.rfl
  | .all _ _, _ => Iff.rfl
theorem pick_neg (i : II) (A B : Fo) : pick i A.neg B.neg = (pick i A B).neg := by
  unfold pick; split <;> rfl
theorem cp_negF : ∀ (A : Fo) (i : II), cpF A.neg i = (cpF A i).neg
  | .mem a b, i => disj_neg _ _ _
  | .nmem a b, i => by
    show conjE b i.t (eqF i.t a.t) = (disjN b i.t (eqF i.t a.t).neg).neg
    rw [disj_neg, neg_negF]
  | .and A B, i => pick_neg i A B
  | .or A B, i => pick_neg i A B
  | .ex a B, i => by
    show disjN a i.t (B.neg.inst i.t 0) = _
    rw [neg_inst, disj_neg]; rfl
  | .all a B, i => by
    show conjE a i.t (B.neg.inst i.t 0) = (disjN a i.t (B.inst i.t 0)).neg
    rw [neg_inst]
    conv_rhs => rw [← neg_negF (B.inst i.t 0), disj_neg, neg_negF]

/-! ### Instances are sentences -/

theorem eqF_wf {c a : RT} (hc : c.wf) (ha : a.wf) : (eqF c a).wf ∧ (eqF c a).cl 0 :=
  ⟨⟨⟨hc, trivial, ha⟩, ha, trivial, hc⟩, ⟨trivial, Nat.lt_succ_self 0, trivial⟩, trivial, Nat.lt_succ_self 0, trivial⟩
theorem conj_wf {b : At} {c : RT} {X : Fo} (hb : b.wf) (hc : c.wf) (hX : X.wf ∧ X.cl 0) :
    (conjE b c X).wf ∧ (conjE b c X).cl 0 := by
  unfold conjE
  split
  · exact ⟨⟨Fo.inst_wf hc _ 0 hb.1, hX.1⟩, Fo.inst_cl c _ 0 hb.2.1, hX.2⟩
  · exact hX
theorem At.t_wf {a : At} (h : a.wf) : a.t.wf := by cases a with | var _ => trivial | tm a => exact h
theorem cp_wf : ∀ (A : Fo) (i : II), A.wf ∧ A.cl 0 → (cpF A i).wf ∧ (cpF A i).cl 0
  | .mem a b, i, h => conj_wf h.1.2 i.t_wf (eqF_wf i.t_wf (At.t_wf h.1.1))
  | .nmem a b, i, h => by
    show (disjN b i.t (eqF i.t a.t).neg).wf ∧ _
    rw [show cpF (.nmem a b) i = disjN b i.t (eqF i.t a.t).neg from rfl, disj_neg, neg_wf, neg_cl]
    exact conj_wf h.1.2 i.t_wf (eqF_wf i.t_wf (At.t_wf h.1.1))
  | .and A B, i, h => by
    show (pick i A B).wf ∧ (pick i A B).cl 0
    unfold pick; split <;> first | exact ⟨h.1.2, h.2.2⟩ | exact ⟨h.1.1, h.2.1⟩
  | .or A B, i, h => by
    show (pick i A B).wf ∧ (pick i A B).cl 0
    unfold pick; split <;> first | exact ⟨h.1.2, h.2.2⟩ | exact ⟨h.1.1, h.2.1⟩
  | .ex a B, i, h => conj_wf h.1.1 i.t_wf ⟨Fo.inst_wf i.t_wf _ 0 h.1.2, Fo.inst_cl _ _ 0 h.2.2⟩
  | .all a B, i, h => by
    have h1 := conj_wf (X := (B.inst i.t 0).neg) h.1.1 i.t_wf
      ⟨(neg_wf _).2 (Fo.inst_wf i.t_wf _ 0 h.1.2), (neg_cl _ _).2 (Fo.inst_cl _ _ 0 h.2.2)⟩
    have e : cpF (.all a B) i = (conjE a i.t (B.inst i.t 0).neg).neg := by
      rw [← disj_neg, neg_negF]; rfl
    rw [e, neg_wf, neg_cl]; exact h1

/-! ### Parameters of instances -/

theorem conj_k (b : At) (c : RT) (X : Fo) : (conjE b c X).k ⊆ b.k ∪ c.k ∪ X.k := by
  unfold conjE
  split
  · rename_i α φ
    rintro x (hx | hx)
    · exact Or.inl ((Fo.inst_k c φ 0 hx).imp (fun h => Or.inr h) id)
    · exact Or.inr hx
  · exact subset_union_right
theorem eqF_k (c a : RT) : (eqF c a).k ⊆ c.k ∪ a.k := by
  rintro x ((hx | (hx | hx)) | (hx | (hx | hx)))
  exacts [Or.inl hx, absurd hx id, Or.inr hx, Or.inr hx, absurd hx id, Or.inl hx]
theorem At.t_k (a : At) : a.t.k = a.k := by
  cases a with
  | tm a => rfl
  | var _ => exact inr_k true
theorem cp_k : ∀ (A : Fo) (i : II), (cpF A i).k ⊆ A.k ∪ i.k := by
  have q : ∀ {b : At} {c : RT} {X : Fo} {Y : Set T3}, X.k ⊆ Y ∪ c.k → b.k ⊆ Y → (conjE b c X).k ⊆ Y ∪ c.k :=
    fun h1 h2 => (conj_k _ _ _).trans (union_subset (union_subset_union_left _ h2) h1)
  have m : ∀ (a b : At) (i : II), (conjE b i.t (eqF i.t a.t)).k ⊆ a.k ∪ b.k ∪ i.k := fun a b i =>
    q ((eqF_k _ _).trans (union_subset subset_union_right (by
      rw [At.t_k]; exact subset_union_left.trans subset_union_left))) subset_union_right
  have r : ∀ (a : At) (B : Fo) (i : II), (B.inst i.t 0).k ⊆ a.k ∪ B.k ∪ i.k := fun a B i =>
    (Fo.inst_k _ B 0).trans (union_subset_union_left _ subset_union_right)
  intro A i
  cases A with
  | mem a b => exact m a b i
  | nmem a b =>
    show (disjN b i.t (eqF i.t a.t).neg).k ⊆ _
    rw [disj_neg, neg_k]; exact m a b i
  | and A B =>
    show (pick i A B).k ⊆ _
    unfold pick; split
    exacts [subset_union_right.trans subset_union_left, subset_union_left.trans subset_union_left]
  | or A B =>
    show (pick i A B).k ⊆ _
    unfold pick; split
    exacts [subset_union_right.trans subset_union_left, subset_union_left.trans subset_union_left]
  | ex a B => exact q (r a B i) subset_union_left
  | all a B =>
    have e : cpF (.all a B) i = (conjE a i.t (B.inst i.t 0).neg).neg := by
      rw [← disj_neg, neg_negF]; rfl
    rw [e, neg_k]
    exact q (by rw [neg_k]; exact r a B i) subset_union_left

/-! ### Ranks of instances -/

theorem conj_r {b : At} {c : RT} {X : Fo} {P : Pa} (hb : b.wf) (hc : c.r.l < b.r.l) (hP : sh b.r 1 ≤ P)
    (hX : sh X.r 1 < P) : (conjE b c X).r < P := by
  unfold conjE
  split
  · rename_i α φ
    show sh (max (φ.inst c 0).r X.r) 1 < P
    rw [sh_max, max_lt_iff]
    refine ⟨?_, hX⟩
    have h1 : φ.r < (At.tm (.sep α φ)).r :=
      lt_of_lt_of_le (lt_sh (by omega)) (le_max_right (pa α 0) (sh φ.r 1))
    have h2 := inst_lt (d := 0) hc h1
    exact ((sh_lt 1).2 h2).trans_le hP
  · exact (lt_sh (by omega)).trans hX
theorem eqF_r {c a : RT} {P : Pa} (hc : c.r.l < P.l) (ha : sh a.r 6 ≤ P) : sh (eqF c a).r 1 < P := by
  have h0 : ∀ e, sh (pa T3.zero 0) e < P := fun e => lvl_lt (lt_of_le_of_lt (zero_le' _) hc) e
  have h1 : ∀ e, sh c.r e < P := fun e => lvl_lt hc e
  have h2 : ∀ e < 6, sh a.r e < P := fun e he => (sh_mono he).trans_le ha
  simp only [eqF, Fo.r, At.r, sh_max, sh_sh, max_lt_iff]
  exact ⟨⟨h1 _, h0 _, h2 _ (by omega)⟩, h2 _ (by omega), h0 _, h1 _⟩
theorem cp_r : ∀ (A : Fo) (i : II), A.wf → JF A i → (cpF A i).r < A.r := by
  have m : ∀ (a b : At) (i : II), a.wf → b.wf → i.lv < b.lv →
      (conjE b i.t (eqF i.t a.t)).r < max (sh a.r 6) (sh b.r 1) := by
    intro a b i ha hb hi
    have h1 : i.t.r.l < b.r.l := by rw [II.r_l, At.r_l hb]; exact hi
    refine conj_r hb h1 (le_max_right _ _) (eqF_r (h1.trans_le (le_l (p := sh b.r 1) (le_max_right _ _))) ?_)
    have : a.t.r = a.r := by cases a <;> rfl
    rw [this]; exact le_max_left _ _
  have q : ∀ (a : At) (B X : Fo) (i : II), a.wf → i.lv < a.lv → X.r = (B.inst i.t 0).r →
      (conjE a i.t X).r < sh (max a.r B.r) 2 := by
    intro a B X i ha hi hX
    have h1 : i.t.r.l < a.r.l := by rw [II.r_l, At.r_l ha]; exact hi
    refine conj_r ha h1 (((sh_le 1).2 (le_max_left _ _)).trans (sh_mono (by omega)).le) ?_
    have h2 : B.r < sh (max a.r B.r) 1 := (le_max_right _ _).trans_lt (lt_sh (by omega))
    have h3 := inst_lt (c := i.t) (d := 0) (by
      rw [sh_l]; exact h1.trans_le (le_l (le_max_left _ _))) h2
    rw [hX]
    have := (sh_lt 1).2 h3
    rwa [sh_sh] at this
  intro A i h hi
  cases A with
  | mem a b => exact m a b i h.1 h.2 hi
  | nmem a b =>
    show (disjN b i.t (eqF i.t a.t).neg).r < _
    rw [disj_neg, neg_r]; exact m a b i h.1 h.2 hi
  | and A B =>
    show (pick i A B).r < sh (max A.r B.r) 1
    unfold pick; split
    exacts [(le_max_right _ _).trans_lt (lt_sh (by omega)), (le_max_left _ _).trans_lt (lt_sh (by omega))]
  | or A B =>
    show (pick i A B).r < sh (max A.r B.r) 1
    unfold pick; split
    exacts [(le_max_right _ _).trans_lt (lt_sh (by omega)), (le_max_left _ _).trans_lt (lt_sh (by omega))]
  | ex a B => exact q a B _ i h.1 hi rfl
  | all a B =>
    have e : cpF (.all a B) i = (conjE a i.t (B.inst i.t 0).neg).neg := by
      rw [← disj_neg, neg_negF]; rfl
    rw [e, neg_r]
    exact q a B _ i h.1 hi (neg_r _)
/-- Indices have smaller level than the sentence, or level `0`. -/
theorem J_lvF : ∀ (A : Fo) (i : II), A.wf → JF A i → i.lv < A.r.l ∨ i.lv = T3.zero
  | .mem a b, i, h, hi => Or.inl (by
    simp only [Fo.r, max_l, sh_l]; exact (hi.trans_le (At.r_l h.2).ge).trans_le (le_max_right _ _))
  | .nmem a b, i, h, hi => Or.inl (by
    simp only [Fo.r, max_l, sh_l]; exact (hi.trans_le (At.r_l h.2).ge).trans_le (le_max_right _ _))
  | .and _ _, _, _, ⟨_, h⟩ => Or.inr (by rw [h]; rfl)
  | .or _ _, _, _, ⟨_, h⟩ => Or.inr (by rw [h]; rfl)
  | .ex a b, i, h, hi => Or.inl (by
    simp only [Fo.r, max_l, sh_l]; exact (hi.trans_le (At.r_l h.1).ge).trans_le (le_max_left _ _))
  | .all a b, i, h, hi => Or.inl (by
    simp only [Fo.r, max_l, sh_l]; exact (hi.trans_le (At.r_l h.1).ge).trans_le (le_max_left _ _))
theorem II.k_lv {i : II} {x : T3} (h : x ∈ i.k) : x ≤ i.lv := by
  rw [← II.r_l]; exact (RT.kl i.t).2 x h
theorem II.lv_k (i : II) : i.lv = T3.zero ∨ i.lv ∈ i.k := by rw [← II.r_l]; exact (RT.kl i.t).1
theorem At.lv_k {a : At} (h : a.wf) : a.lv = T3.zero ∨ a.lv ∈ a.k := by rw [← At.r_l h]; exact (At.kl a).1
theorem J_kF : ∀ (A : Fo) (i : II), A.wf → JF A i → i.k = ∅ ∨ ∃ x ∈ A.k, ∀ y ∈ i.k, y < x := by
  have q : ∀ (a : At) (i : II), a.wf → i.lv < a.lv → ∃ x ∈ a.k, ∀ y ∈ i.k, y < x := fun a i ha hi =>
    ⟨a.lv, (At.lv_k ha).resolve_left (by intro h; rw [h] at hi; exact absurd hi (not_lt.2 (zero_le' _))),
      fun y hy => (II.k_lv hy).trans_lt hi⟩
  intro A i h hi
  cases A with
  | mem a b => obtain ⟨x, h1, h2⟩ := q b i h.2 hi; exact Or.inr ⟨x, Or.inr h1, h2⟩
  | nmem a b => obtain ⟨x, h1, h2⟩ := q b i h.2 hi; exact Or.inr ⟨x, Or.inr h1, h2⟩
  | and _ _ => obtain ⟨b, rfl⟩ := hi; exact Or.inl (inr_k b)
  | or _ _ => obtain ⟨b, rfl⟩ := hi; exact Or.inl (inr_k b)
  | ex a b => obtain ⟨x, h1, h2⟩ := q a i h.1 hi; exact Or.inr ⟨x, Or.inl h1, h2⟩
  | all a b => obtain ⟨x, h1, h2⟩ := q a i h.1 hi; exact Or.inr ⟨x, Or.inl h1, h2⟩

/-! ## The classes `Σ_n(π)`, `Π_n(π)` -/

/-- Quantifier over `L_π`. -/
def Qu (b : Bool) (π : T3) (B : Fo) : Fo := if b then .all (.tm (.L π)) B else .ex (.tm (.L π)) B
def Cl : Bool → ℕ → T3 → Fo → Prop
  | _, 0, π, A => em A.r < π
  | b, n + 1, π, A => Cl true n π A ∨ Cl false n π A ∨ (Cd3 π ∧ ∃ B, A = Qu b π B ∧ Cl (!b) n π B)

theorem Cl_lo {π : T3} {A : Fo} (h : em A.r < π) : ∀ (b : Bool) (n : ℕ), Cl b n π A
  | _, 0 => h
  | _, n + 1 => Or.inl (Cl_lo h true n)
theorem Cl_succ {b b' : Bool} {n : ℕ} {π : T3} {A : Fo} (h : Cl b n π A) : Cl b' (n + 1) π A := by
  cases b
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
theorem Cl_up {b b' : Bool} {n m : ℕ} {π : T3} {A : Fo} (hnm : n < m) (h : Cl b n π A) : Cl b' m π A := by
  induction hnm generalizing b' with
  | refl => exact Cl_succ h
  | step _ ih => exact Cl_succ (ih (b' := true))
theorem Qu_neg (b : Bool) (π : T3) (B : Fo) : (Qu b π B).neg = Qu (!b) π B.neg := by cases b <;> rfl
theorem Cl_neg {π : T3} : ∀ {n : ℕ} {b : Bool} {A : Fo}, Cl b n π A → Cl (!b) n π A.neg
  | 0, _, A, h => by show em A.neg.r < π; rw [neg_r]; exact h
  | n + 1, b, A, h => by
    rcases h with h | h | ⟨hc, B, rfl, h⟩
    · exact Or.inr (Or.inl (Cl_neg h))
    · exact Or.inl (Cl_neg h)
    · exact Or.inr (Or.inr ⟨hc, B.neg, Qu_neg b π B, Cl_neg h⟩)
theorem Qu_r (b : Bool) (π : T3) (B : Fo) : (Qu b π B).r = sh (max (pa π 0) B.r) 2 := by cases b <;> rfl
theorem Qu_k (b : Bool) (π : T3) (B : Fo) : (Qu b π B).k = {x | x = π ∧ x ≠ T3.zero} ∪ B.k := by
  cases b <;> rfl
theorem Qu_hi (b : Bool) (π : T3) (B : Fo) : π ≤ em (Qu b π B).r := by
  refine le_trans ?_ (l_le_em _)
  rw [Qu_r, sh_l, max_l]; exact le_max_left _ _
/-- A sentence of a class either has low rank or is a quantifier over `L_π`. -/
theorem Cl_cases {π : T3} : ∀ {n : ℕ} {b : Bool} {A : Fo}, Cl b n π A →
    em A.r < π ∨ Cd3 π ∧ ∃ (m : ℕ) (b' : Bool) (B : Fo), m < n ∧ A = Qu b' π B ∧ Cl (!b') m π B
  | 0, _, _, h => Or.inl h
  | n + 1, b, A, h => by
    rcases h with h | h | ⟨hc, B, h1, h⟩
    · exact (Cl_cases h).imp id fun ⟨hc, m, b', B, h1, h2⟩ => ⟨hc, m, b', B, by omega, h2⟩
    · exact (Cl_cases h).imp id fun ⟨hc, m, b', B, h1, h2⟩ => ⟨hc, m, b', B, by omega, h2⟩
    · exact Or.inr ⟨hc, n, b, B, by omega, h1, h⟩
theorem Cl_l {π : T3} : ∀ {n : ℕ} {b : Bool} {A : Fo}, Cl b n π A → A.r.l ≤ π
  | 0, _, _, h => ((l_le_em _).trans_lt h).le
  | n + 1, b, A, h => by
    rcases h with h | h | ⟨hc, B, rfl, h⟩
    · exact Cl_l h
    · exact Cl_l h
    · rw [Qu_r, sh_l, max_l]; exact max_le le_rfl (Cl_l h)
theorem Qu_inst (b : Bool) (π : T3) (B : Fo) (c : RT) (d : ℕ) :
    (Qu b π B).inst c d = Qu b π (B.inst c (d + 1)) := by cases b <;> rfl
theorem Cl_inst {π : T3} {c : RT} (hπ : Cd3 π) (hc : c.r.l < π) : ∀ {n : ℕ} {b : Bool} {A : Fo} {d : ℕ},
    Cl b n π A → Cl b n π (A.inst c d)
  | 0, _, A, d, h => by
    show em _ < π
    rw [em_cd hπ]
    have h1 : A.r < pa π 0 := pa_lt.2 (Or.inl ((em_cd hπ _).1 h))
    rcases pa_lt.1 (inst_lt (d := d) (P := pa π 0) hc h1) with h2 | ⟨_, h2⟩
    · exact h2
    · exact absurd h2 (Nat.not_lt_zero _)
  | n + 1, b, A, d, h => by
    rcases h with h | h | ⟨_, B, rfl, h⟩
    · exact Or.inl (Cl_inst hπ hc h)
    · exact Or.inr (Or.inl (Cl_inst hπ hc h))
    · exact Or.inr (Or.inr ⟨hπ, B.inst c (d + 1), Qu_inst b π B c d, Cl_inst hπ hc h⟩)
theorem Qu_J (b : Bool) (π : T3) (B : Fo) (i : II) : JF (Qu b π B) i ↔ i.lv < π := by cases b <;> exact Iff.rfl
theorem Qu_cp (b : Bool) (π : T3) (B : Fo) (i : II) : cpF (Qu b π B) i = B.inst i.t 0 := by cases b <;> rfl
theorem Qu_dj (b : Bool) (π : T3) (B : Fo) : djF (Qu b π B) ↔ b = false := by cases b <;> simp [Qu, djF]

theorem Cl_cp {π : T3} {A : Fo} {i : II} (hw : A.wf) (hi : JF A i) : ∀ {n : ℕ} {b : Bool}, Cl b n π A →
    Cl b n π (cpF A i)
  | 0, _, h => (em_lt (cp_r A i hw hi)).trans h
  | n + 1, b, h => by
    rcases h with h | h | ⟨hc, B, rfl, h⟩
    · exact Or.inl (Cl_cp hw hi h)
    · exact Or.inr (Or.inl (Cl_cp hw hi h))
    · rw [Qu_cp]
      exact Cl_succ (Cl_inst hc (by rw [II.r_l]; exact (Qu_J b π B i).1 hi) h)
theorem Cl_cj {π : T3} {A : Fo} {i : II} (hw : A.wf) (hd : ¬ djF A) (hi : JF A i) : ∀ {n : ℕ},
    Cl true (n + 1) π A → Cl false n π (cpF A i)
  | n, h => by
    rcases h with h | h | ⟨hc, B, rfl, h⟩
    · cases n with
      | zero => exact Cl_cp (n := 0) (b := true) hw hi h
      | succ n => exact Cl_succ (Cl_cj hw hd hi h)
    · exact Cl_cp hw hi h
    · rw [Qu_cp]; exact Cl_inst hc (by rw [II.r_l]; exact (Qu_J _ π B i).1 hi) h
theorem Cl_or {π : T3} {A : Fo} (hd : djF A) : ∀ {n : ℕ}, Cl true (n + 1) π A → Cl false n π A
  | n, h => by
    rcases h with h | h | ⟨hc, B, rfl, h⟩
    · cases n with
      | zero => exact h
      | succ n => exact Cl_succ (Cl_or hd h)
    · exact h
    · exact absurd ((Qu_dj true π B).1 hd) (by simp)

theorem Qu_rel (b : Bool) (κ π : T3) (B : Fo) : (Qu b π B).rel κ π = Qu b κ (B.rel κ π) := by
  cases b
  · show Fo.ex ((At.tm (.L π)).rel κ π) _ = _; rw [At.rel_pos]; rfl
  · show Fo.all ((At.tm (.L π)).rel κ π) _ = _; rw [At.rel_pos]; rfl
theorem lo_l {π : T3} {A : Fo} (h : em A.r < π) : A.r.l < π := (l_le_em _).trans_lt h
theorem k_lo {π : T3} {A : Fo} (h : A.r.l < π) : A.k ⊆ Iio π := fun x hx => ((Fo.kl A).2 x hx).trans_lt h
theorem k_rk3 {κ : T3} (hκ : Cd3 κ) {A : Fo} (h : A.k ⊆ Iio κ) : em A.r < κ := by
  rw [em_cd hκ]
  rcases (Fo.kl A).1 with h1 | h1
  · rw [h1]; exact cd_pos hκ
  · exact h h1

theorem Cl_rel {κ π : T3} (hκπ : κ < π) (hκ : Cd3 κ) : ∀ {n : ℕ} {b : Bool} {A : Fo}, Cl b n π A →
    A.k ∩ Iio π ⊆ Iio κ → Cl b n κ (A.rel κ π)
  | 0, _, A, h, hk => by
    rw [rel_loF A (lo_l h)]
    exact k_rk3 hκ fun x hx => hk ⟨hx, k_lo (lo_l h) hx⟩
  | n + 1, b, A, h, hk => by
    rcases h with h | h | ⟨_, B, rfl, h⟩
    · exact Or.inl (Cl_rel hκπ hκ h hk)
    · exact Or.inr (Or.inl (Cl_rel hκπ hκ h hk))
    · refine Or.inr (Or.inr ⟨hκ, _, Qu_rel b κ π B, Cl_rel hκπ hκ h fun x hx => hk ⟨?_, hx.2⟩⟩)
      rw [Qu_k]; exact Or.inr hx.1
theorem Cl_rel_k {κ π : T3} : ∀ {n : ℕ} {b : Bool} {A : Fo}, Cl b n π A →
    (A.rel κ π).k ⊆ insert κ (A.k ∩ Iio π)
  | 0, _, A, h => by
    rw [rel_loF A (lo_l h)]
    exact fun x hx => Or.inr ⟨hx, k_lo (lo_l h) hx⟩
  | n + 1, b, A, h => by
    rcases h with h | h | ⟨_, B, rfl, h⟩
    · exact Cl_rel_k h
    · exact Cl_rel_k h
    · rw [Qu_rel, Qu_k, Qu_k]
      rintro x (hx | hx)
      · exact Or.inl hx.1
      · exact (Cl_rel_k h hx).imp id fun h => ⟨Or.inr h.1, h.2⟩

/-! ## The structures -/

/-- **Ramified set theory satisfies the assumptions on the language.** -/
def lang3 : Upper.RLang T3 (@sys3 _).Cd where
  F := FF
  I := II
  i0 := .inr true
  neg A := ⟨A.1.neg, (neg_wf _).2 A.2.1, (neg_cl _ _).2 A.2.2⟩
  neg_neg A := Subtype.ext (neg_negF _)
  dj A := djF A.1
  dj_neg A := dj_negF _
  J A i := JF A.1 i
  J_neg A i := J_negF _ _
  cp A i := ⟨cpF A.1 i, cp_wf _ _ A.2⟩
  cp_neg A i _ := Subtype.ext (cp_negF _ _)
  k A := A.1.k
  k_neg A := neg_k _
  kI := II.k
  lv := II.lv
  k_cp A i _ := cp_k _ _
  rk A := em A.1.r
  rk_neg A := by show em _ = em _; rw [neg_r]
  rk_cp A i h := em_lt (cp_r _ _ A.2.1 h)
  Cls b n π A := Cl b n π A.1
  rel κ π A := ⟨A.1.rel κ π, rel_wf _ _ _ A.2.1, rel_cl _ _ _ _ A.2.2⟩
  cls_neg h := Cl_neg h
  cls_lo h := Cl_lo h _ _
  cls_up h h1 := Cl_up h h1
  cls_zero h := h
  cls_cp := by intro b n π A i h hi; exact Cl_cp A.2.1 hi h
  cls_cj := by intro n π A i h hd hi; exact Cl_cj A.2.1 hd hi h
  cls_or := by intro n π A h hd; exact Cl_or hd h
  cls_rk := by
    intro b n σ μ A hμ h h1
    exact (em_cd hμ _).2 ((Cl_l h1).trans_lt h)
  J_hi := by
    intro b n π A h h1 i
    rcases Cl_cases h with h2 | ⟨_, m, b', B, _, h2, _⟩
    · exact absurd h2 (not_lt.2 h1)
    · show JF A.1 i ↔ _
      rw [h2]; exact Qu_J b' π B i
  J_lv := by
    intro A i h
    rcases J_lvF A.1 i A.2.1 h with h1 | h1
    · exact h1.trans_le (l_le_em _)
    · show i.lv < _
      rw [h1]
      refine lt_of_lt_of_le (zero_lt_o (pw3 A.1.r.l)) ?_
      show em (pa A.1.r.l 0) ≤ _
      exact em_le (pa_le.2 (Or.inr ⟨rfl, Nat.zero_le _⟩))
  kI_lv h := II.k_lv h
  J_k := by intro A i π _ _ h; exact J_kF A.1 i A.2.1 h
  rk_k := by intro A x h; exact ((Fo.kl A.1).2 x h).trans (l_le_em _)
  k_rk := by intro A κ hκ h; exact k_rk3 hκ h
  rel_lo := by intro κ π A h; exact Subtype.ext (rel_loF _ (lo_l h))
  rel_neg κ π A := Subtype.ext (rel_negF _ _ _)
  rel_dj := by
    rintro κ π ⟨A, _⟩
    cases A <;> exact Iff.rfl
  rel_J := by
    intro b n κ π A h h1 i
    rcases Cl_cases h with h2 | ⟨_, m, b', B, _, h2, _⟩
    · exact absurd h2 (not_lt.2 h1)
    · show JF (A.1.rel κ π) i ↔ _
      rw [h2, Qu_rel]; exact Qu_J b' κ _ i
  rel_cp := by
    intro b n κ π A i h h1 hi hκ
    rcases Cl_cases h with h2 | ⟨_, m, b', B, _, h2, _⟩
    · exact absurd h2 (not_lt.2 h1)
    · apply Subtype.ext
      show cpF (A.1.rel κ π) i = (cpF A.1 i).rel κ π
      rw [h2, Qu_rel, Qu_cp, Qu_cp]
      refine rel_inst ?_ _ _
      intro h3
      have : i.lv = π := congrArg RT.lv h3
      exact absurd (hi.trans hκ) (by show ¬ i.lv < π; rw [this]; exact lt_irrefl _)
  rel_cls := by intro b n κ π A h1 h2 h3 h4; exact Cl_rel h1 h2 h3 h4
  rel_k := by intro b n κ π A h; exact Cl_rel_k h
  rel_rk := by
    intro b n ρ μ π A hμ h1 h2 h3 h4
    refine k_rk3 hμ ((Cl_rel_k h3).trans ?_)
    exact insert_subset_iff.2 ⟨h1, h4⟩
  rel_rel := by
    intro b n ρ κ π A hκ h1 h2 h3 h4
    refine Subtype.ext (rel_relF (cd_pos hκ).ne' _ fun h => ?_)
    exact lt_irrefl κ (h4 ⟨h, h2⟩)

theorem em_mem' {s : Own.Stg} {Y : Set Ordinal.{0}} {p : Pa} (hY : Own.Comp Y ⊆ Y) (hs : Own.st BB.B.Z 0 ≤ s) (h : Own.v p.l ∈ Own.H BB.N BB.B.K s Y) : Own.v (em p) ∈ Own.H BB.N BB.B.K s Y := by
  unfold em
  generalize p.n = n
  induction n with
  | zero => show Own.v (pw3 p.l).o ∈ _; rw [v_pw3]; exact Own.h_powA BB.B.rg (fun _ => BB.B.nx) hY ((Own.st0_le BB.B.K_Z.le).trans hs) h
  | succ n ih => rw [Function.iterate_succ_apply', v_ns3]; exact Own.h_add ih (by rw [show Own.v one3 = 1 from Own.v_1]; exact Own.h_one BB.B.rg (fun _ => BB.B.nx) hY ((Own.st_lt.2 (Or.inl (BB.B.rg.limit.pos.trans BB.B.K_Z))).trans_le hs))
/-- **Heights of tautologies, and hulls against parameters.** -/
def link3 : Upper.Link sys3 lang3 where
  tt A := em (pa A.1.r.l (2 * A.1.r.n + 1))
  tt_cp := by
    intro A i h
    have h1 := cp_r _ _ A.2.1 h
    have e : ∀ l n, ns3 (em (pa l n)) one3 = em (pa l (n + 1)) := fun l n =>
      (Function.iterate_succ_apply' (fun x => ns3 x one3) n _).symm
    show ns3 (em (pa _ _)) one3 < _
    rw [e]
    refine em_lt (pa_lt.2 ?_)
    rcases pa_lt.1 h1 with h2 | ⟨h2, h3⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h2, by
        have h4 : (cpF A.1 i).r.n < A.1.r.n := h3
        show 2 * (cpF A.1 i).r.n + 1 + 1 < 2 * A.1.r.n + 1; omega⟩
  tt_lv := by
    intro A i h
    have h1 : ns3 i.lv one3 ≤ em (pa A.1.r.l 0) := by
      rcases J_lvF A.1 i A.2.1 h with h1 | h1
      · exact (one_le3 h1).trans (le_pw3 _)
      · rw [h1, zero_ns]; exact o_le.2 (w0_le _)
    exact h1.trans_lt (em_lt (pa_lt.2 (Or.inr ⟨rfl, Nat.succ_pos _⟩)))
  tt_neg A := by show em (pa A.1.neg.r.l (2 * A.1.neg.r.n + 1)) = _; rw [neg_r]
  tt_mem := by
    intro γ X A h
    refine em_mem (p := pa A.1.r.l _) ?_
    rcases (Fo.kl A.1).1 with h1 | h1
    · show A.1.r.l ∈ _; rw [h1]; exact HT_zero
    · exact h h1
  tt_reg := by
    intro π A hπ h
    exact (em_cd (sys3.reg_cd hπ) _).2 (lo_l h)
  rk_mem := by
    intro γ X A h
    refine em_mem ?_
    rcases (Fo.kl A.1).1 with h1 | h1
    · rw [h1]; exact HT_zero
    · exact h h1
  rk_op := by
    rintro H A ⟨γ, Θ, hs, hH⟩ h
    have h' : A.1.k ⊆ H.base := h
    show em A.1.r ∈ H.base
    rw [Upper.Op.base, hH] at h' ⊢
    refine em_mem' (Own.cm_comp _) hs ?_
    rcases (Fo.kl A.1).1 with h1 | h1
    · rw [h1, show Own.v T3.zero = 0 from Own.v_0]; exact Own.h_zero
    · exact h' h1
  lv_mem := by
    intro γ X i h
    rcases II.lv_k i with h1 | h1
    · show i.lv ∈ _; rw [h1]; exact HT_zero
    · exact h h1

/-- **The main theorem of section 5 for `N ≥ 3`, without assumptions.** -/
theorem upper3 {θ : lang3.F} (hθ : lang3.Cls false 1 sys3.Om θ) {m : ℕ} {b : T3}
    (h : Upper.Der sys3 lang3 T3.zero ∅ b (sys3.Kp m) {θ}) :
    let β := sys3.p0 sys3.Om (sys3.hat T3.zero sys3.K (sys3.A.ex^[m] b))
    let δ := sys3.A.phi β β
    β < sys3.Om ∧ δ < sys3.Om ∧ ∀ c < sys3.Om, Upper.Der sys3 lang3
      (sys3.ns (sys3.hat T3.zero sys3.K (sys3.A.ex^[m] b)) sys3.one) ∅ δ c {lang3.rel δ sys3.Om θ} :=
  Upper.upper link3 BB.B.h3 hθ HT_zero (fun _ => HT_K) h
end
end ROCF.ON
