import ReflectionOCF.UpperBound.Embedding.Truth

/-!
# Working with derivations over the ramified language (all `N ≥ 3`)

`W β n m Θ Γ`: the set `Γ` of raw formulas is derivable with height `ω^β # n`, cut rank `K + m` and parameters `Θ`.
Rules, tautologies, and the laws of extensional equality.
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]

/-- The operator `H_0`. -/
abbrev Hu (Θ : Set T3) : Set T3 := HT T3.zero Θ
theorem Hu_sub (Θ : Set T3) : Θ ⊆ Hu Θ := (H3 T3.zero).sub Θ
theorem Hu_hull {Θ Θ' : Set T3} (h : Θ ⊆ Hu Θ') : Hu Θ ⊆ Hu Θ' := (H3 T3.zero).hull h
theorem Hu_mono {Θ Θ' : Set T3} (h : Θ ⊆ Θ') : Hu Θ ⊆ Hu Θ' := (H3 T3.zero).mono h

/-- Closed well-formed formulas with parameters in `H_0(Θ)`. -/
def Nice (Θ : Set T3) (A : Fo) : Prop := (A.wf ∧ A.cl 0) ∧ A.k ⊆ Hu Θ
theorem Nice.mono {Θ Θ' : Set T3} {A : Fo} (h : Nice Θ A) (h' : Θ ⊆ Hu Θ') : Nice Θ' A := ⟨h.1, h.2.trans (Hu_hull h')⟩
theorem Nice.neg {Θ : Set T3} {A : Fo} (h : Nice Θ A) : Nice Θ A.neg :=
  ⟨⟨(neg_wf _).2 h.1.1, (neg_cl _ _).2 h.1.2⟩, by rw [neg_k]; exact h.2⟩
theorem Nice.of_neg {Θ : Set T3} {A : Fo} (h : Nice Θ A.neg) : Nice Θ A := by have := h.neg; rwa [neg_negF] at this
theorem Nice.and_iff {Θ : Set T3} {A B : Fo} : Nice Θ (.and A B) ↔ Nice Θ A ∧ Nice Θ B :=
  ⟨fun h => ⟨⟨⟨h.1.1.1, h.1.2.1⟩, subset_union_left.trans h.2⟩, ⟨h.1.1.2, h.1.2.2⟩, subset_union_right.trans h.2⟩,
    fun h => ⟨⟨⟨h.1.1.1, h.2.1.1⟩, h.1.1.2, h.2.1.2⟩, union_subset h.1.2 h.2.2⟩⟩
theorem Nice.or_iff {Θ : Set T3} {A B : Fo} : Nice Θ (.or A B) ↔ Nice Θ A ∧ Nice Θ B := Nice.and_iff

def ht (β : T3) (n : ℕ) : T3 := em (pa β n)
abbrev Kr (m : ℕ) : T3 := sys3.Kp m
theorem ht_lt {β β' : T3} {n n' : ℕ} (h : β < β' ∨ β = β' ∧ n < n') : ht β n < ht β' n' := em_lt (pa_lt.2 h)
theorem ht_succ (β : T3) {n n' : ℕ} (h : n < n') : ht β n < ht β n' := ht_lt (Or.inr ⟨rfl, h⟩)
theorem Kr_eq (m : ℕ) : Kr m = em (pa K3.o m) := by
  show _ = (fun x => ns3 x one3)^[m] (pw3 K3.o).o
  rw [pw3_ep (p := K3) K_cd]; rfl

def Raw (Γ : Set Fo) : Set lang3.F := {A | A.1 ∈ Γ}
/-- `Γ` is derivable with height `ω^β # n` and cut rank `K + m`. -/
structure W (β : T3) (n m : ℕ) (Θ : Set T3) (Γ : Set Fo) : Prop where
  nice : ∀ A ∈ Γ, Nice Θ A
  der : Upper.Der sys3 lang3 T3.zero Θ (ht β n) (Kr m) (Raw Γ)

variable {β β' : T3} {n n' m m' : ℕ} {Θ Θ' : Set T3} {Γ Γ' : Set Fo} {A B : Fo}

theorem base_eq (Θ : Set T3) : ((sys3.H T3.zero).ext Θ).base = Hu Θ := Upper.base_ext _ _
theorem raw_insert {A : Fo} (h : A.wf ∧ A.cl 0) : Raw (insert A Γ) = insert (ON.mk A h) (Raw Γ) := by
  ext B
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr h1
  · rintro (h1 | h1)
    · exact Or.inl (congrArg Subtype.val h1)
    · exact Or.inr h1
theorem W.b_mem (h : W β n m Θ Γ) : ht β n ∈ Hu Θ := by rw [← base_eq]; exact h.der.ht
theorem W.kk (h : ∀ A ∈ Γ, Nice Θ A) : ∀ B ∈ Raw Γ, lang3.k B ⊆ ((sys3.H T3.zero).ext Θ).base := by
  rw [base_eq]; exact fun B hB => (h _ hB).2
theorem ht_mem (h : β ∈ Hu Θ) (n : ℕ) : ht β n ∈ Hu Θ := em_mem (p := pa β n) h
theorem Kr_mono {m m' : ℕ} (h : m ≤ m') : Kr m ≤ Kr m' := by
  rw [Kr_eq, Kr_eq]; exact em_le (pa_le.2 (Or.inr ⟨rfl, h⟩))

theorem W.weak (h : W β n m Θ Γ) (hΘ : Θ ⊆ Hu Θ') (hb : β < β' ∨ β = β' ∧ n ≤ n') (hβ : β' ∈ Hu Θ') (hm : m ≤ m')
    (hΓ : Γ ⊆ Γ') (hn : ∀ A ∈ Γ', Nice Θ' A) : W β' n' m' Θ' Γ' := by
  refine ⟨hn, h.der.weaken ?_ ?_ ?_ (Kr_mono hm) (fun A hA => hΓ hA) (W.kk hn)⟩
  · refine Upper.Op.ext_to ((sys3.H T3.zero).le_ext Θ') ?_
    rw [base_eq]; exact hΘ
  · exact em_le (pa_le.2 hb)
  · rw [base_eq]; exact ht_mem hβ _
/-- Same parameters and rank. -/
theorem W.sub (h : W β n m Θ Γ) (hn' : n ≤ n') (hβ : β ∈ Hu Θ) (hΓ : Γ ⊆ Γ') (hn : ∀ A ∈ Γ', Nice Θ A) :
    W β n' m Θ Γ' := h.weak (Hu_sub Θ) (Or.inr ⟨rfl, hn'⟩) hβ le_rfl hΓ hn
theorem W.up (h : W β n m Θ Γ) (hn' : n ≤ n') (hβ : β ∈ Hu Θ) : W β n' m Θ Γ := h.sub hn' hβ subset_rfl h.nice
theorem nice_ins (h : Nice Θ A) (h' : ∀ B ∈ Γ, Nice Θ B) : ∀ B ∈ insert A Γ, Nice Θ B := by
  rintro B (rfl | hB); exacts [h, h' B hB]

theorem W.and (hA : Fo.and A B ∈ Γ) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W β n m Θ (insert A Γ)) (h2 : W β n m Θ (insert B Γ)) :
    W β (n + 1) m Θ Γ := by
  have hw := hn _ hA
  have hw' := Nice.and_iff.1 hw
  refine ⟨hn, .cj (ON.mk (.and A B) hw.1) (fun _ => ht β n) (W.kk hn) (by rw [base_eq]; exact ht_mem hβ _) hA (fun h => h)
    (fun _ _ => ht_succ _ (Nat.lt_succ_self n)) ?_⟩
  rintro i ⟨b, rfl⟩
  have hd1 := h1.der; rw [raw_insert hw'.1.1] at hd1
  have hd2 := h2.der; rw [raw_insert hw'.2.1] at hd2
  cases b
  · exact hd2.op (Upper.Op.le_ext _ _)
  · exact hd1.op (Upper.Op.le_ext _ _)
theorem W.or1 (b : Bool) (hA : Fo.or A B ∈ Γ) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A)
    (h1 : W β n m Θ (insert (if b then A else B) Γ)) : W β (n + 1) m Θ Γ := by
  have hw := hn _ hA
  have hw' := Nice.or_iff.1 hw
  refine ⟨hn, .dj (ON.mk (.or A B) hw.1) (.inr b) (ht β n) (W.kk hn) (by rw [base_eq]; exact ht_mem hβ _) hA trivial ⟨b, rfl⟩ ?_ ?_
    (ht_succ _ (Nat.lt_succ_self n)) ?_⟩
  · show II.k _ ⊆ _; rw [inr_k]; exact empty_subset _
  · exact lt_of_le_of_lt (zero_le' (ht β 0)) (ht_succ _ (Nat.succ_pos n))
  · have hd1 := h1.der
    cases b
    · simp only [Bool.false_eq_true, if_false] at hd1; rw [raw_insert hw'.2.1] at hd1; exact hd1
    · simp only [if_true] at hd1; rw [raw_insert hw'.1.1] at hd1; exact hd1
theorem W.or (hA : Fo.or A B ∈ Γ) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W β n m Θ (insert A (insert B Γ))) :
    W β (n + 2) m Θ Γ := by
  have hw' := Nice.or_iff.1 (hn _ hA)
  refine W.or1 false hA hβ hn (W.or1 true (Or.inr hA) hβ (nice_ins hw'.2 hn) h1)

theorem lv_hu {t : RT} (h : t.wf) (hk : t.k ⊆ Hu Θ) : t.lv ∈ Hu Θ := by
  rw [← RT.r_l t h]
  rcases (RT.kl t).1 with h1 | h1
  · rw [h1]; exact HT_zero
  · exact hk h1

theorem inst_nice {a t : RT} {C : Fo} (h : Nice Θ C) (ha : Nice Θ (.all (.tm a) C) ∨ Nice Θ (.ex (.tm a) C)) : a.wf := by
  rcases ha with h | h <;> exact h.1.1.1

/-- `C(t)` guarded by `t ε a`. -/
abbrev DJ (a t : RT) (X : Fo) : Fo := disjN (.tm a) t X
abbrev CJ (a t : RT) (X : Fo) : Fo := conjE (.tm a) t X
theorem CJ_nice {a t : RT} {X : Fo} (ha : a.wf) (hka : a.k ⊆ Hu Θ) (ht : t.wf) (hkt : t.k ⊆ Hu Θ) (hX : Nice Θ X) :
    Nice Θ (CJ a t X) :=
  ⟨conj_wf (b := .tm a) ha ht hX.1, (conj_k _ _ _).trans (union_subset (union_subset hka hkt) hX.2)⟩
theorem DJ_nice {a t : RT} {X : Fo} (ha : a.wf) (hka : a.k ⊆ Hu Θ) (ht : t.wf) (hkt : t.k ⊆ Hu Θ) (hX : Nice Θ X) :
    Nice Θ (DJ a t X) := by
  have := (CJ_nice ha hka ht hkt hX.neg).neg
  rwa [← disj_neg, neg_negF] at this

/-- General rule for conjunctions with term indices. -/
theorem W.cjT {A : Fo} (hA : A ∈ Γ) (hd : ¬ djF A) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A)
    (f : II → T3 × ℕ) (hf : ∀ i, JF A i → (f i).1 < β ∨ (f i).1 = β ∧ (f i).2 < n)
    (h : ∀ i, JF A i → W (f i).1 (f i).2 m (Θ ∪ i.k) (insert (cpF A i) Γ)) : W β n m Θ Γ := by
  refine ⟨hn, .cj (ON.mk A (hn _ hA).1) (fun i => ht (f i).1 (f i).2) (W.kk hn) (by rw [base_eq]; exact ht_mem hβ _) hA hd
    (fun i hi => ht_lt (hf i hi)) fun i hi => ?_⟩
  have h1 := (h i hi).der
  rw [raw_insert (cp_wf A i (hn _ hA).1)] at h1
  exact h1.op (Upper.Op.ext_ext_ge _ _ _)
theorem W.djT {A : Fo} (i : II) (hA : A ∈ Γ) (hd : djF A) (hi : JF A i) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A)
    (hk : i.k ⊆ Hu Θ) (hl : i.lv ≤ β) (h : W β n m Θ (insert (cpF A i) Γ)) : W β (n + 1) m Θ Γ := by
  refine ⟨hn, .dj (ON.mk A (hn _ hA).1) i (ht β n) (W.kk hn) (by rw [base_eq]; exact ht_mem hβ _) hA hd hi (by rw [base_eq]; exact hk)
    ?_ (ht_succ _ (Nat.lt_succ_self n)) ?_⟩
  · exact (hl.trans (l_le_em (pa β 0))).trans_lt (ht_succ _ (Nat.succ_pos n))
  · have h1 := h.der
    rw [raw_insert (cp_wf A i (hn _ hA).1)] at h1
    exact h1

theorem W.all {a : RT} (hA : Fo.all (.tm a) B ∈ Γ) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A)
    (h : ∀ t : RT, t.wf → t.lv < a.lv → W β n m (Θ ∪ t.k) (insert (DJ a t (B.inst t 0)) Γ)) : W β (n + 1) m Θ Γ :=
  W.cjT hA (fun h => h) hβ hn (fun _ => (β, n)) (fun _ _ => Or.inr ⟨rfl, Nat.lt_succ_self n⟩) fun i hi => h i.t i.t_wf hi
theorem W.ex {a : RT} (t : RT) (ht : t.wf) (hl : t.lv < a.lv) (hA : Fo.ex (.tm a) B ∈ Γ) (hβ : β ∈ Hu Θ)
    (hn : ∀ A ∈ Γ, Nice Θ A) (hk : t.k ⊆ Hu Θ) (hl' : t.lv ≤ β)
    (h : W β n m Θ (insert (CJ a t (B.inst t 0)) Γ)) : W β (n + 1) m Θ Γ :=
  W.djT (.inl ⟨t, ht⟩) hA trivial hl hβ hn hk hl' h
/-- From `¬(t ∈ a)`: induction over the elements of `a`, with smaller heights allowed. -/
theorem W.nmem' {a b : RT} (hA : Fo.nmem (.tm a) (.tm b) ∈ Γ) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A)
    (h : ∀ t : RT, t.wf → t.lv < b.lv → W β n m (Θ ∪ t.k) (insert (DJ b t (eqF t a).neg) Γ)) : W β (n + 1) m Θ Γ :=
  W.cjT hA (fun h => h) hβ hn (fun _ => (β, n)) (fun _ _ => Or.inr ⟨rfl, Nat.lt_succ_self n⟩) fun i hi => h i.t i.t_wf hi
theorem W.mem' {a b : RT} (t : RT) (ht : t.wf) (hl : t.lv < b.lv) (hA : Fo.mem (.tm a) (.tm b) ∈ Γ) (hβ : β ∈ Hu Θ)
    (hn : ∀ A ∈ Γ, Nice Θ A) (hk : t.k ⊆ Hu Θ) (hl' : t.lv ≤ β)
    (h : W β n m Θ (insert (CJ b t (eqF t a)) Γ)) : W β (n + 1) m Θ Γ :=
  W.djT (.inl ⟨t, ht⟩) hA trivial hl hβ hn hk hl' h
theorem W.cut (C : Fo) (hC : C.r < pa K3.o m) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W β n m Θ (insert C.neg Γ))
    (h2 : W β n m Θ (insert C Γ)) : W β (n + 1) m Θ Γ := by
  have hw := (h2.nice C (Or.inl rfl)).1
  refine ⟨hn, .cut (ON.mk C hw) (ht β n) (W.kk hn) (by rw [base_eq]; exact ht_mem hβ _) ?_ (ht_succ _ (Nat.lt_succ_self n)) ?_ ?_⟩
  · rw [Kr_eq]; exact em_lt hC
  · have := h1.der; rw [raw_insert (h1.nice _ (Or.inl rfl)).1] at this; exact this
  · have := h2.der; rw [raw_insert hw] at this; exact this
/-- **Tautologies.** -/
theorem W.taut {A : Fo} (hA : A ∈ Γ) (hA' : A.neg ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) (hβ : β ∈ Hu Θ) (hl : A.r.l < β) :
    W β n m Θ Γ := by
  refine ⟨hn, ?_⟩
  have h := Upper.taut link3 (γ := T3.zero) (Θ := Θ) (b := Kr m) (Γ := Raw Γ) _ (ON.mk A (hn _ hA).1) rfl hA hA' (W.kk hn)
  exact h.up (em_le (pa_le.2 (Or.inl hl))) (by rw [base_eq]; exact ht_mem hβ _) le_rfl

/-! ### Matching guards -/

theorem inst_l {φ : Fo} {t : RT} {γ : T3} (hφ : φ.r.l < γ) (ht : t.wf) (h : t.lv < γ) (d : ℕ) : (φ.inst t d).r.l < γ := by
  have h1 : φ.r < pa γ 0 := pa_lt.2 (Or.inl hφ)
  rcases pa_lt.1 (inst_lt (d := d) (P := pa γ 0) (by rw [RT.r_l t ht]; exact h) h1) with h2 | ⟨_, h2⟩
  · exact h2
  · exact absurd h2 (Nat.not_lt_zero _)
theorem sep_l {α : T3} {φ : Fo} (h : (RT.sep α φ).wf) : φ.r.l ≤ α := Fo.r_le φ α h.1 h.2.2

/-- From `X, Y, Γ` infer `t ε a → X, t ε a ∧ Y, Γ`. -/
theorem W.guard {a t : RT} {X Y : Fo} (ha : a.wf) (hka : a.k ⊆ Hu Θ) (ht : t.wf) (hkt : t.k ⊆ Hu Θ) (hal : a.lv < β)
    (htl : t.lv < β) (hβ : β ∈ Hu Θ) (hX : DJ a t X ∈ Γ) (hY : CJ a t Y ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A)
    (hnX : Nice Θ X) (hnY : Nice Θ Y)
    (h : W β n m Θ (insert X (insert Y Γ))) : W β (n + 3) m Θ Γ := by
  cases a with
  | L α =>
    have hX : X ∈ Γ := hX
    have hY : Y ∈ Γ := hY
    rw [insert_eq_of_mem hY, insert_eq_of_mem hX] at h
    exact h.up (by omega) hβ
  | sep α φ =>
    have hX : Fo.or (φ.inst t 0).neg X ∈ Γ := hX
    have hY : Fo.and (φ.inst t 0) Y ∈ Γ := hY
    have h1 := Nice.or_iff.1 (hn _ hX)
    have hn1 := nice_ins h1.1 (nice_ins hnX hn)
    refine W.or hX hβ hn (W.and (Or.inr (Or.inr hY)) hβ hn1 ?_ ?_)
    · exact W.taut (A := φ.inst t 0) (Or.inl rfl) (Or.inr (Or.inl rfl)) (nice_ins h1.1.of_neg hn1) hβ
        (inst_l ((sep_l ha).trans_lt hal) ht htl 0)
    · refine h.sub le_rfl hβ ?_ (nice_ins hnY hn1)
      intro A hA; simp only [mem_insert_iff] at hA ⊢; tauto

/-! ## Equality -/

/-- `t`, `Θ`: a well-formed term with parameters in the operator. -/
structure Tm' (Θ : Set T3) (t : RT) : Prop where
  wf : t.wf
  k : t.k ⊆ Hu Θ
theorem Tm'.lv {t : RT} (h : Tm' Θ t) : t.lv ∈ Hu Θ := lv_hu h.wf h.k
theorem Tm'.mono {t : RT} (h : Tm' Θ t) (h' : Θ ⊆ Hu Θ') : Tm' Θ' t := ⟨h.wf, h.k.trans (Hu_hull h')⟩
theorem Tm'.ext {t : RT} (h : Tm' Θ t) (X : Set T3) : Tm' (Θ ∪ X) t := h.mono (subset_union_left.trans (Hu_sub _))
theorem Tm'.new (Θ : Set T3) {t : RT} (h : t.wf) : Tm' (Θ ∪ t.k) t := ⟨h, subset_union_right.trans (Hu_sub _)⟩
theorem ext_hu (h : β ∈ Hu Θ) (X : Set T3) : β ∈ Hu (Θ ∪ X) := Hu_mono subset_union_left h
theorem nice_ext (h : ∀ A ∈ Γ, Nice Θ A) (X : Set T3) : ∀ A ∈ Γ, Nice (Θ ∪ X) A := fun A hA =>
  (h A hA).mono (subset_union_left.trans (Hu_sub _))
theorem nice_mem {a b : RT} (ha : Tm' Θ a) (hb : Tm' Θ b) : Nice Θ (.mem (.tm a) (.tm b)) :=
  ⟨⟨⟨ha.wf, hb.wf⟩, trivial, trivial⟩, union_subset ha.k hb.k⟩
theorem nice_eq {a b : RT} (ha : Tm' Θ a) (hb : Tm' Θ b) : Nice Θ (eqF a b) :=
  ⟨eqF_wf ha.wf hb.wf, (eqF_k _ _).trans (union_subset ha.k hb.k)⟩
theorem Nice.dj {a t : RT} {X : Fo} (h : Nice Θ X) (ha : Tm' Θ a) (ht : Tm' Θ t) : Nice Θ (DJ a t X) :=
  DJ_nice ha.wf ha.k ht.wf ht.k h
theorem Nice.cj {a t : RT} {X : Fo} (h : Nice Θ X) (ha : Tm' Θ a) (ht : Tm' Θ t) : Nice Θ (CJ a t X) :=
  CJ_nice ha.wf ha.k ht.wf ht.k h
theorem Nice.inst {a t : RT} {C : Fo} (h : Nice Θ (.all (.tm a) C) ∨ Nice Θ (.ex (.tm a) C)) (ht : Tm' Θ t) :
    Nice Θ (C.inst t 0) := by
  have h : Nice Θ (.all (.tm a) C) := by rcases h with h | h <;> exact h
  exact ⟨⟨Fo.inst_wf ht.wf _ 0 h.1.1.2, Fo.inst_cl _ _ 0 h.1.2.2⟩, (Fo.inst_k _ _ 0).trans
    (union_subset (subset_union_right.trans h.2) ht.k)⟩


macro "mm" : tactic => `(tactic| (intro A hA; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA ⊢; tauto))
macro "mi" : tactic => `(tactic| simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])

theorem nice_single (h : Nice Θ A) : ∀ B ∈ ({A} : Set Fo), Nice Θ B := by rintro B rfl; exact h

theorem all_mem_nice {a b : RT} (ha : Tm' Θ a) (hb : Tm' Θ b) : Nice Θ (.all (.tm a) (.mem (.var 0) (.tm b))) :=
  (Nice.and_iff.1 (nice_eq ha hb)).1

/-- `a = a`; the height is `ω^{|a|+1} # 9`. -/
theorem W.refl : ∀ (x : T3) {a : RT} {Θ : Set T3}, a.lv = x → Tm' Θ a → W (ns3 x one3) 9 m Θ {eqF a a} := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rintro a Θ rfl ha
    have hβ : ns3 a.lv one3 ∈ Hu Θ := HT_ns.2 ⟨ha.lv, HT_one⟩
    have hn := nice_single (nice_eq ha ha)
    have h1 : W (ns3 a.lv one3) 8 m Θ (insert (.all (.tm a) (.mem (.var 0) (.tm a))) {eqF a a}) := by
      refine W.all (n := 7) (Or.inl rfl) hβ (nice_ins (all_mem_nice ha ha) hn) fun t ht hl => ?_
      have ht' := Tm'.new Θ ht
      have ha' := ha.ext t.k
      have hβ' := ext_hu hβ t.k
      have hn' := nice_ins ((nice_mem ht' ha').dj ha' ht') (nice_ext (nice_ins (all_mem_nice ha ha) hn) t.k)
      have hl' : t.lv < ns3 a.lv one3 := hl.trans (lt_one3 _)
      -- `t ε a → t ∈ a`
      cases a with
      | L α =>
        refine W.mem' (n := 6) t ht hl (Or.inl rfl) hβ' hn' ht'.k hl'.le ?_
        exact (ih _ hl rfl ht').weak (Hu_sub _) (Or.inl ((one_le3 hl).trans_lt (lt_one3 _))) hβ' le_rfl
          (singleton_subset_iff.2 (Or.inl rfl)) (nice_ins (nice_eq ht' ht') hn')
      | sep α φ =>
        have hor := Nice.or_iff.1 (hn' _ (Or.inl rfl))
        have hn2 := nice_ins hor.1 (nice_ins hor.2 hn')
        refine W.or (n := 5) (Or.inl rfl) hβ' hn' ?_
        refine W.mem' (n := 4) t ht hl (Or.inr (Or.inl rfl)) hβ' hn2 ht'.k hl'.le ?_
        have hn3 := nice_ins ((nice_eq ht' ht').cj ha' ht') hn2
        have h3 := Nice.and_iff.1 (hn3 _ (Or.inl rfl))
        refine W.and (n := 3) (Or.inl rfl) hβ' hn3 ?_ ?_
        · exact W.taut (A := φ.inst t 0) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (nice_ins h3.1 hn3) hβ'
            (inst_l ((sep_l ha.wf).trans_lt (lt_one3 _)) ht hl' 0)
        · exact (ih _ hl rfl ht').weak (Hu_sub _) (Or.inl ((one_le3 hl).trans_lt (lt_one3 _))) hβ' le_rfl
            (singleton_subset_iff.2 (Or.inl rfl)) (nice_ins (nice_eq ht' ht') hn3)
    exact W.and (A := .all (.tm a) (.mem (.var 0) (.tm a))) (B := .all (.tm a) (.mem (.var 0) (.tm a))) rfl hβ hn h1 h1
end
end ROCF.ON
