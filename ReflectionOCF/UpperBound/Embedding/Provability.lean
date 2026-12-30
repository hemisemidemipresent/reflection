import ReflectionOCF.UpperBound.Embedding.Equality

/-!
# Uniform derivability is a provability notion (all `N ≥ 3`)

`cong`: equal terms can be exchanged in every formula. `Prv`: derivability uniformly in the terms substituted for the
constants, with one height below `ε_{K+1}` and one cut rank `K + m`. `prv_ps`: it has the closure properties used by the
completeness theorem.
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]
variable {β β' κ : T3} {n n' m m' : ℕ} {Θ Θ' : Set T3} {Γ Γ' : Set Fo} {A B : Fo}

theorem nice_emb {j : ℕ} (φ : G j) {e : Fin j → RT} (hκ : κ ∈ Hu Θ) (he : ∀ i, Tk Θ (e i)) : Nice Θ (emb κ φ (tE e)) :=
  ⟨⟨emb_wf _ _ _ fun i => (he i).wf, emb_cl _ _ _ _ fun i => trivial⟩, emb_k κ hκ _ _ fun i => (he i).k⟩
theorem nice_emb0 {j : ℕ} (φ : G j) (h0 : φ.D0) {e : Fin j → RT} (he : ∀ i, Tk Θ (e i)) : Nice Θ (emb κ φ (tE e)) :=
  ⟨⟨emb_wf _ _ _ fun i => (he i).wf, emb_cl _ _ _ _ fun i => trivial⟩, emb_k0 κ _ _ h0 fun i => (he i).k⟩
theorem cons_tk {j : ℕ} {e : Fin j → RT} {t : RT} (ht : Tk Θ t) (he : ∀ i, Tk Θ (e i)) :
    ∀ i, Tk Θ ((Fin.cons t e : Fin (j + 1) → RT) i) := fun i => Fin.cases ht he i
theorem Tk.new (Θ : Set T3) {t : RT} (h : t.wf) (hl : t.lv < K3.o) : Tk (Θ ∪ t.k) t := ⟨Tm'.new Θ h, hl⟩
theorem ext_tk {j : ℕ} {e : Fin j → RT} (he : ∀ i, Tk Θ (e i)) (X : Set T3) : ∀ i, Tk (Θ ∪ X) (e i) := fun i => (he i).ext X

/-- `a` and `b` are identical, or `a ≠ b`, `b ≠ a` are among the side formulas. -/
def Eqv (Γ : Set Fo) (a b : RT) : Prop := a = b ∨ (eqF a b).neg ∈ Γ ∧ (eqF b a).neg ∈ Γ
theorem Eqv.swap {a b : RT} (h : Eqv Γ a b) : Eqv Γ b a := h.imp Eq.symm And.symm
theorem Eqv.mono {a b : RT} (h : Eqv Γ a b) (h' : Γ ⊆ Γ') : Eqv Γ' a b := h.imp id fun h => ⟨h' h.1, h' h.2⟩
theorem W.useE {a b : RT} (h : Eqv Γ a b) (ha : Tk Θ a) (hb : Tk Θ b) (hβ : β ∈ Hu Θ) (hK : K3.o < β)
    (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W β n m Θ (insert (eqF a b).neg (insert (eqF b a).neg Γ))) : W β (n + 1) m Θ Γ := by
  rcases h with rfl | ⟨h2, h3⟩
  · rw [insert_idem] at h1; exact W.useR ha hβ hK hn h1
  · rw [insert_eq_of_mem h3, insert_eq_of_mem h2] at h1; exact h1.up (Nat.le_succ _) hβ

/-- **Equal terms can be exchanged.** -/
theorem W.congF (hκK : κ ≤ K3.o) : ∀ {j : ℕ} (φ : G j), ∃ N : ℕ, ∀ {β : T3} {m : ℕ} {Θ : Set T3} {Γ : Set Fo} {e1 e2 : Fin j → RT},
    κ ∈ Hu Θ → β ∈ Hu Θ → K3.o < β → (∀ i, Tk Θ (e1 i)) → (∀ i, Tk Θ (e2 i)) → (∀ i, Eqv Γ (e1 i) (e2 i)) →
    (∀ A ∈ Γ, Nice Θ A) → (emb κ φ (tE e1)).neg ∈ Γ → emb κ φ (tE e2) ∈ Γ → W β N m Θ Γ := by
  intro j φ
  induction φ with
  | mem i j =>
    refine ⟨13, fun {β m Θ Γ e1 e2} hκ hβ hK he1 he2 hE hn h1 h2 => ?_⟩
    have h1 : Fo.nmem (.tm (e1 i)) (.tm (e1 j)) ∈ Γ := h1
    have h2 : Fo.mem (.tm (e2 i)) (.tm (e2 j)) ∈ Γ := h2
    refine W.useE (n := 12) (hE i) (he1 i) (he2 i) hβ hK hn ?_
    have n1 := nice_ins (nice_eq (he1 i).toTm' (he2 i).toTm').neg (nice_ins (nice_eq (he2 i).toTm' (he1 i).toTm').neg hn)
    refine W.useE (n := 11) ((hE j).mono ((subset_insert _ _).trans (subset_insert _ _))) (he1 j) (he2 j) hβ hK n1 ?_
    have n2 := nice_ins (nice_eq (he1 j).toTm' (he2 j).toTm').neg (nice_ins (nice_eq (he2 j).toTm' (he1 j).toTm').neg n1)
    have nm := nice_mem (he2 i).toTm' (he1 j).toTm'
    refine W.cut (n := 10) (.mem (.tm (e2 i)) (.tm (e1 j))) (lt_paK ?_) hβ n2 ?_ ?_
    · simp only [Fo.r, At.r, max_l, sh_l, RT.r_l _ (he2 i).wf, RT.r_l _ (he1 j).wf]; exact max_lt (he2 i).lt (he1 j).lt
    · have n3 := nice_ins nm.neg n2
      refine W.or (n := 8) (A := Ns (e1 j) (e2 j)) (B := Ns (e2 j) (e1 j)) (by rw [← neg_eqF]; mi) hβ n3 ?_
      have n4 := nice_ins (nice_ns (he1 j).toTm' (he2 j).toTm') (nice_ins (nice_ns (he2 j).toTm' (he1 j).toTm') n3)
      refine W.nmem' (a := e2 i) (b := e1 j) (n := 7) (Or.inr (Or.inr (Or.inl rfl))) hβ n4 fun d hd hl => ?_
      have hdK := hl.trans (he1 j).lt
      have d' := Tk.new Θ hd hdK
      have a' := (he1 j).ext d.k
      have b' := (he2 j).ext d.k
      have c' := (he2 i).ext d.k
      have hβ' := ext_hu hβ d.k
      have n5 := nice_ins ((nice_eq d'.toTm' c'.toTm').neg.dj a'.toTm' d'.toTm') (nice_ext n4 d.k)
      refine W.ex (n := 6) d hd hl (Or.inr (Or.inl rfl)) hβ' n5 d'.k (hdK.trans hK).le ?_
      have n6 := nice_ins ((nice_nmem d'.toTm' b'.toTm').cj a'.toTm' d'.toTm') n5
      refine (W.guard (n := 0) a'.wf a'.k d'.wf d'.k (a'.lt.trans hK) (hdK.trans hK) hβ' (Or.inr (Or.inl rfl)) (Or.inl rfl) n6
        (nice_eq d'.toTm' c'.toTm').neg (nice_nmem d'.toTm' b'.toTm') ?_).up (by omega) hβ'
      exact W.cong d' c' b' hβ' hK (Or.inl rfl) (Or.inr (Or.inl rfl)) (by simp only [mem_insert_iff]; simp only [h2, or_true])
        (nice_ins (nice_eq d'.toTm' c'.toTm').neg (nice_ins (nice_nmem d'.toTm' b'.toTm') n6))
    · refine (W.cong (he1 i) (he2 i) (he1 j) hβ hK ?_ ?_ (Or.inl rfl) (nice_ins nm n2)).up (Nat.zero_le _) hβ
      · simp only [mem_insert_iff, true_or, or_true]
      · simp only [mem_insert_iff, h1, or_true]
  | neg φ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N, fun {β m Θ Γ e1 e2} hκ hβ hK he1 he2 hE hn h1 h2 => ?_⟩
    have h1 : (emb κ φ (tE e1)).neg.neg ∈ Γ := h1
    rw [neg_negF] at h1
    exact ih hκ hβ hK he2 he1 (fun i => (hE i).swap) hn h2 h1
  | and φ ψ ih1 ih2 =>
    obtain ⟨N1, ih1⟩ := ih1
    obtain ⟨N2, ih2⟩ := ih2
    refine ⟨max N1 N2 + 1 + 2, fun {β m Θ Γ e1 e2} hκ hβ hK he1 he2 hE hn h1 h2 => ?_⟩
    have a1 := nice_emb φ hκ he1
    have b1 := nice_emb ψ hκ he1
    refine W.or (A := (emb κ φ (tE e1)).neg) (B := (emb κ ψ (tE e1)).neg) h1 hβ hn ?_
    have n1 := nice_ins a1.neg (nice_ins b1.neg hn)
    have hs : Γ ⊆ insert (emb κ φ (tE e1)).neg (insert (emb κ ψ (tE e1)).neg Γ) := (subset_insert _ _).trans (subset_insert _ _)
    refine W.and (A := emb κ φ (tE e2)) (B := emb κ ψ (tE e2)) (hs h2) hβ n1 ?_ ?_
    · exact (ih1 hκ hβ hK he1 he2 (fun i => (hE i).mono (hs.trans (subset_insert _ _))) (nice_ins (nice_emb φ hκ he2) n1)
        (Or.inr (Or.inl rfl)) (Or.inl rfl)).up (le_max_left _ _) hβ
    · exact (ih2 hκ hβ hK he1 he2 (fun i => (hE i).mono (hs.trans (subset_insert _ _))) (nice_ins (nice_emb ψ hκ he2) n1)
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)).up (le_max_right _ _) hβ
  | @all j φ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + 1 + 1, fun {β m Θ Γ e1 e2} hκ hβ hK he1 he2 hE hn h1 h2 => ?_⟩
    refine W.all (a := .L κ) (B := emb κ φ (upE (tE e2))) h2 hβ hn fun t ht hl => ?_
    have hl : t.lv < κ := hl
    have t' := Tk.new Θ ht (hl.trans_le hκK)
    have hβ' := ext_hu hβ t.k
    have hκ' := ext_hu hκ t.k
    rw [emb_open]
    have n2 := nice_ins (nice_emb φ hκ' (cons_tk t' (ext_tk he2 t.k))) (nice_ext hn t.k)
    refine W.ex (a := .L κ) (B := (emb κ φ (upE (tE e1))).neg) (n := N) t ht hl (Or.inr h1) hβ' n2 t'.k (t'.lt.trans hK).le ?_
    rw [neg_inst, emb_open]
    refine ih hκ' hβ' hK (cons_tk t' (ext_tk he1 t.k)) (cons_tk t' (ext_tk he2 t.k)) (fun i => ?_)
      (nice_ins (nice_emb φ hκ' (cons_tk t' (ext_tk he1 t.k))).neg n2) (Or.inl rfl) (Or.inr (Or.inl rfl))
    exact Fin.cases (Or.inl rfl) (fun i => (hE i).mono ((subset_insert _ _).trans (subset_insert _ _))) i
  | @ball j i φ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + 17, fun {β m Θ Γ e1 e2} hκ hβ hK he1 he2 hE hn h1 h2 => ?_⟩
    have h1 : Fo.ex (.tm (e1 i)) (emb κ φ (upE (tE e1))).neg ∈ Γ := h1
    have h2 : Fo.all (.tm (e2 i)) (emb κ φ (upE (tE e2))) ∈ Γ := h2
    refine W.useE (n := N + 16) (hE i) (he1 i) (he2 i) hβ hK hn ?_
    have n1 := nice_ins (nice_eq (he1 i).toTm' (he2 i).toTm').neg (nice_ins (nice_eq (he2 i).toTm' (he1 i).toTm').neg hn)
    refine W.or (n := N + 14) (A := Ns (e2 i) (e1 i)) (B := Ns (e1 i) (e2 i)) (by rw [← neg_eqF]; mi) hβ n1 ?_
    have n2 := nice_ins (nice_ns (he2 i).toTm' (he1 i).toTm') (nice_ins (nice_ns (he1 i).toTm' (he2 i).toTm') n1)
    refine W.all (a := e2 i) (B := emb κ φ (upE (tE e2))) (n := N + 13) (by simp only [mem_insert_iff, h2, or_true]) hβ n2 fun t ht hl => ?_
    have t' := Tk.new Θ ht (hl.trans (he2 i).lt)
    have hβ' := ext_hu hβ t.k
    have hκ' := ext_hu hκ t.k
    have f1 := ext_tk he1 t.k
    have f2 := ext_tk he2 t.k
    rw [emb_open]
    have x2 := nice_emb φ hκ' (cons_tk t' f2)
    have n3 := nice_ins (x2.dj (f2 i).toTm' t'.toTm') (nice_ext n2 t.k)
    refine W.ex (n := N + 12) t ht hl (Or.inr (Or.inl rfl)) hβ' n3 t'.k (t'.lt.trans hK).le ?_
    have n4 := nice_ins ((nice_nmem t'.toTm' (f1 i).toTm').cj (f2 i).toTm' t'.toTm') n3
    refine W.guard (n := N + 9) (f2 i).wf (f2 i).k t'.wf t'.k ((f2 i).lt.trans hK) (t'.lt.trans hK) hβ' (Or.inr (Or.inl rfl)) (Or.inl rfl)
      n4 x2 (nice_nmem t'.toTm' (f1 i).toTm') ?_
    have n5 := nice_ins x2 (nice_ins (nice_nmem t'.toTm' (f1 i).toTm') n4)
    refine W.nmem' (a := t) (b := e1 i) (n := N + 8) (Or.inr (Or.inl rfl)) hβ' n5 fun s hs hsl => ?_
    have s' := Tk.new (Θ ∪ t.k) hs (hsl.trans (he1 i).lt)
    have t'' := t'.ext s.k
    have hβ'' := ext_hu hβ' s.k
    have hκ'' := ext_hu hκ' s.k
    have g1 := ext_tk f1 s.k
    have g2 := ext_tk f2 s.k
    have n6 := nice_ins ((nice_eq s'.toTm' t''.toTm').neg.dj (g1 i).toTm' s'.toTm') (nice_ext n5 s.k)
    refine W.ex (a := e1 i) (B := (emb κ φ (upE (tE e1))).neg) (n := N + 7) s hs hsl
      (by simp only [mem_insert_iff, h1, or_true]) hβ'' n6 s'.k (s'.lt.trans hK).le ?_
    rw [neg_inst, emb_open]
    have x1 := (nice_emb φ hκ'' (cons_tk s' g1)).neg
    have n7 := nice_ins (x1.cj (g1 i).toTm' s'.toTm') n6
    refine (W.guard (n := N + 3 + 1) (g1 i).wf (g1 i).k s'.wf s'.k ((g1 i).lt.trans hK) (s'.lt.trans hK) hβ'' (Or.inr (Or.inl rfl)) (Or.inl rfl)
      n7 (nice_eq s'.toTm' t''.toTm').neg x1 ?_).up (by omega) hβ''
    have n8 := nice_ins (nice_eq s'.toTm' t''.toTm').neg (nice_ins x1 n7)
    refine W.swap (n := N) s' t'' hβ'' hK (Or.inl rfl) n8 ?_
    refine ih hκ'' hβ'' hK (cons_tk s' g1) (cons_tk t'' g2) (fun i => ?_)
      (nice_ins (nice_eq t''.toTm' s'.toTm').neg n8) (by simp only [mem_insert_iff, true_or, or_true])
      (by simp only [mem_insert_iff, true_or, or_true])
    refine Fin.cases (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩) (fun i => (hE i).mono ?_) i
    intro A hA; simp only [mem_insert_iff, hA, or_true]

/-! ## Uniform derivability -/

/-- `ω^{K·2+1}`: above every rank `K + m`. -/
def bt : T3 := ns3 (ns3 K3.o K3.o) one3
theorem bt_mem (Θ : Set T3) : bt ∈ Hu Θ := HT_ns.2 ⟨HT_ns.2 ⟨HT_K, HT_K⟩, HT_one⟩
theorem K_bt : K3.o < bt := (le_ns3 _ _).trans_lt (lt_one3 _)

/-- Assignments of terms to the constants; the constant `0` denotes `L_Ω`. -/
structure Asg (σ : ℕ → RT) : Prop where
  wf : ∀ i, (σ i).wf
  lt : ∀ i, (σ i).lv < K3.o
  om : σ 0 = .L sys3.Om
def Pm (σ : ℕ → RT) : Set T3 := ⋃ i, (σ i).k
theorem Asg.tk {σ : ℕ → RT} (h : Asg σ) (i : ℕ) : Tk (Pm σ) (σ i) :=
  ⟨⟨h.wf i, (subset_iUnion (fun i => (σ i).k) i).trans (Hu_sub _)⟩, h.lt i⟩
def eS (σ : ℕ → RT) (A : Sn) : Fo := emb K3.o A.2.1 (tE fun i => σ (A.2.2 i))
theorem eS_nice {σ : ℕ → RT} (h : Asg σ) (A : Sn) : Nice (Pm σ) (eS σ A) := nice_emb _ HT_K fun i => h.tk _
theorem im_nice {σ : ℕ → RT} (h : Asg σ) (Γ : Set Sn) : ∀ A ∈ eS σ '' Γ, Nice (Pm σ) A := by
  rintro _ ⟨A, _, rfl⟩; exact eS_nice h A
/-- **Provability**: derivable for every assignment, with fixed finite parts of height and rank. -/
def Prv (Γ : Set Sn) : Prop := ∃ n m : ℕ, ∀ σ, Asg σ → W bt n m (Pm σ) (eS σ '' Γ)

theorem Asg.upd {σ : ℕ → RT} (h : Asg σ) {c : ℕ} (hc : 0 < c) {t : RT} (ht : t.wf) (hl : t.lv < K3.o) :
    Asg (Function.update σ c t) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · by_cases hi : i = c
    · subst hi; rwa [Function.update_self]
    · rw [Function.update_of_ne hi]; exact h.wf i
  · by_cases hi : i = c
    · subst hi; rwa [Function.update_self]
    · rw [Function.update_of_ne hi]; exact h.lt i
  · rw [Function.update_of_ne hc.ne]; exact h.om
theorem Pm_upd {σ : ℕ → RT} {c : ℕ} {t : RT} : Pm (Function.update σ c t) ⊆ Pm σ ∪ t.k := by
  refine iUnion_subset fun i => ?_
  by_cases hi : i = c
  · subst hi; rw [Function.update_self]; exact subset_union_right
  · rw [Function.update_of_ne hi]; exact (subset_iUnion (fun i => (σ i).k) i).trans subset_union_left
theorem eS_upd {σ : ℕ → RT} {c : ℕ} {t : RT} {A : Sn} (h : A.bd c) : eS (Function.update σ c t) A = eS σ A := by
  unfold eS; congr 1; funext i
  show At.tm (Function.update σ c t (A.2.2 i)) = _
  rw [Function.update_of_ne (h i).ne]
theorem eS_new {σ : ℕ → RT} {c : ℕ} {t : RT} {j : ℕ} (φ : G (j + 1)) (v : Fin j → ℕ) (h : ∀ i, v i < c) :
    eS (Function.update σ c t) (Sn.mk φ (Fin.cons c v)) = emb K3.o φ (tE (Fin.cons t fun i => σ (v i) : Fin (j + 1) → RT)) := by
  unfold eS; congr 1; funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · show At.tm (Function.update σ c t ((Fin.cons c v : Fin (j + 1) → ℕ) 0)) = _
    rw [Fin.cons_zero, Function.update_self]; rfl
  · show At.tm (Function.update σ c t ((Fin.cons c v : Fin (j + 1) → ℕ) i.succ)) = _
    rw [Fin.cons_succ, Function.update_of_ne (h i).ne]; rfl
theorem eS_cons {σ : ℕ → RT} {c : ℕ} {j : ℕ} (φ : G (j + 1)) (v : Fin j → ℕ) :
    eS σ (Sn.mk φ (Fin.cons c v)) = emb K3.o φ (tE (Fin.cons (σ c) fun i => σ (v i) : Fin (j + 1) → RT)) := by
  unfold eS; congr 1; funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Sn.mk]

theorem emb_rK {j : ℕ} (φ : G j) {e : Fin j → RT} (he : ∀ i, Tk Θ (e i)) : (emb K3.o φ (tE e)).r ≤ pa K3.o (rb φ) :=
  emb_r (zero_lt_o _) φ _ fun i => by show (e i).r.l < _; rw [RT.r_l _ (he i).wf]; exact (he i).lt
theorem emb_lK {j : ℕ} (φ : G j) {e : Fin j → RT} (he : ∀ i, Tk Θ (e i)) : (emb K3.o φ (tE e)).r.l < bt :=
  (le_l (emb_rK φ he)).trans_lt K_bt

/-- Tautologies for embedded formulas. -/
theorem prv_taut {j : ℕ} (φ : G j) (v : Fin j → ℕ) {Γ : Set Sn} (h1 : Sn.mk φ v ∈ Γ) (h2 : Sn.mk (.neg φ) v ∈ Γ) : Prv Γ :=
  ⟨0, 0, fun σ hσ => W.taut (A := eS σ (Sn.mk φ v)) ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩ (im_nice hσ _) (bt_mem _)
    (emb_lK φ (Θ := Pm σ) fun i => hσ.tk _)⟩

/-- **`Prv` has the properties used by the completeness theorem.** -/
theorem prv_ps : PS Prv where
  weak := by
    rintro Γ Δ hs ⟨n, m, h⟩
    exact ⟨n, m, fun σ hσ => (h σ hσ).sub le_rfl (bt_mem _) (image_subset _ hs) (im_nice hσ _)⟩
  cut := by
    rintro Γ A ⟨n1, m1, h1⟩ ⟨n2, m2, h2⟩
    refine ⟨max n1 n2 + 1, max (max m1 m2) (rb A.2.1 + 1), fun σ hσ => ?_⟩
    refine W.cut (eS σ A) ?_ (bt_mem _) (im_nice hσ _) ?_ ?_
    · refine (emb_rK A.2.1 (Θ := Pm σ) fun i => hσ.tk _).trans_lt (pa_lt.2 (Or.inr ⟨rfl, ?_⟩))
      exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    · have := h2 σ hσ
      rw [image_insert_eq] at this
      exact this.weak (Hu_sub _) (Or.inr ⟨rfl, le_max_right _ _⟩) (bt_mem _) ((le_max_right _ _).trans (le_max_left _ _)) subset_rfl this.nice
    · have := h1 σ hσ
      rw [image_insert_eq] at this
      exact this.weak (Hu_sub _) (Or.inr ⟨rfl, le_max_left _ _⟩) (bt_mem _) ((le_max_left _ _).trans (le_max_left _ _)) subset_rfl this.nice
  em A := prv_taut A.2.1 A.2.2 (Or.inl rfl) (Or.inr rfl)
  memC := by
    intro n m i j i' j' v w h1 h2
    refine ⟨0, 0, fun σ hσ => W.taut (A := eS σ (Sn.mk (.mem i j) v)) ⟨_, Or.inl rfl, rfl⟩ ⟨_, Or.inr rfl, ?_⟩ (im_nice hσ _) (bt_mem _)
      (emb_lK (G.mem i j) (Θ := Pm σ) fun i => hσ.tk _)⟩
    show Fo.nmem (.tm (σ (w i'))) (.tm (σ (w j'))) = Fo.nmem (.tm (σ (v i))) (.tm (σ (v j)))
    rw [h1, h2]
  andI := by
    intro j φ ψ v
    refine ⟨1, 0, fun σ hσ => ?_⟩
    have n0 := im_nice hσ ({Sn.mk (.and φ ψ) v, Sn.mk (.neg φ) v, Sn.mk (.neg ψ) v} : Set Sn)
    refine W.and (n := 0) (A := eS σ (Sn.mk φ v)) (B := eS σ (Sn.mk ψ v)) ⟨_, Or.inl rfl, rfl⟩ (bt_mem _) n0 ?_ ?_
    · exact W.taut (A := eS σ (Sn.mk φ v)) (Or.inl rfl) (Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩) (nice_ins (eS_nice hσ _) n0) (bt_mem _)
        (emb_lK φ (Θ := Pm σ) fun i => hσ.tk _)
    · exact W.taut (A := eS σ (Sn.mk ψ v)) (Or.inl rfl) (Or.inr ⟨_, Or.inr (Or.inr rfl), rfl⟩) (nice_ins (eS_nice hσ _) n0) (bt_mem _)
        (emb_lK ψ (Θ := Pm σ) fun i => hσ.tk _)
  andL := by
    intro j φ ψ v
    refine ⟨1, 0, fun σ hσ => ?_⟩
    have n0 := im_nice hσ ({Sn.mk (.neg (.and φ ψ)) v, Sn.mk φ v} : Set Sn)
    refine W.or1 (n := 0) true (A := (eS σ (Sn.mk φ v)).neg) (B := (eS σ (Sn.mk ψ v)).neg) ⟨_, Or.inl rfl, rfl⟩ (bt_mem _) n0 ?_
    exact W.taut (A := eS σ (Sn.mk φ v)) (Or.inr ⟨_, Or.inr rfl, rfl⟩) (Or.inl rfl) (nice_ins (eS_nice hσ (Sn.mk φ v)).neg n0) (bt_mem _)
        (emb_lK φ (Θ := Pm σ) fun i => hσ.tk _)
  andR := by
    intro j φ ψ v
    refine ⟨1, 0, fun σ hσ => ?_⟩
    have n0 := im_nice hσ ({Sn.mk (.neg (.and φ ψ)) v, Sn.mk ψ v} : Set Sn)
    refine W.or1 (n := 0) false (A := (eS σ (Sn.mk φ v)).neg) (B := (eS σ (Sn.mk ψ v)).neg) ⟨_, Or.inl rfl, rfl⟩ (bt_mem _) n0 ?_
    exact W.taut (A := eS σ (Sn.mk ψ v)) (Or.inr ⟨_, Or.inr rfl, rfl⟩) (Or.inl rfl) (nice_ins (eS_nice hσ (Sn.mk ψ v)).neg n0) (bt_mem _)
        (emb_lK ψ (Θ := Pm σ) fun i => hσ.tk _)
  allE := by
    intro j φ v c
    refine ⟨1, 0, fun σ hσ => ?_⟩
    have n0 := im_nice hσ ({Sn.mk (.neg (.all φ)) v, Sn.mk φ (Fin.cons c v)} : Set Sn)
    have x := eS_nice hσ (Sn.mk φ (Fin.cons c v))
    refine W.ex (n := 0) (a := .L K3.o) (B := (emb K3.o φ (upE (tE fun i => σ (v i)))).neg) (σ c) (hσ.wf c) (hσ.lt c)
      ⟨_, Or.inl rfl, rfl⟩ (bt_mem _) n0 (hσ.tk c).k ((hσ.lt c).trans K_bt).le ?_
    rw [neg_inst, emb_open, ← eS_cons]
    exact W.taut (A := eS σ (Sn.mk φ (Fin.cons c v))) (Or.inr ⟨_, Or.inr rfl, rfl⟩) (Or.inl rfl) (nice_ins x.neg n0) (bt_mem _)
        (emb_lK φ (Θ := Pm σ) fun i => hσ.tk _)
  ballE := by
    intro j i φ v c
    obtain ⟨N, hN⟩ := W.congF (κ := K3.o) le_rfl φ
    refine ⟨N + 9, 0, fun σ hσ => ?_⟩
    set Γ0 : Set Sn := {Sn.mk (.neg (.ball i φ)) v, Sn.mk (.neg (.mem 0 i.succ)) (Fin.cons c v : Fin (j + 1) → ℕ), Sn.mk φ (Fin.cons c v)}
    have n0 := im_nice hσ Γ0
    have h1 : Fo.ex (.tm (σ (v i))) (emb K3.o φ (upE (tE fun i => σ (v i)))).neg ∈ eS σ '' Γ0 := ⟨_, Or.inl rfl, rfl⟩
    have h2 : Fo.nmem (.tm (σ c)) (.tm (σ (v i))) ∈ eS σ '' Γ0 := ⟨_, Or.inr (Or.inl rfl), by simp [eS, Sn.mk, emb, Fo.neg]⟩
    have h3 : emb K3.o φ (tE (Fin.cons (σ c) fun i => σ (v i) : Fin (j + 1) → RT)) ∈ eS σ '' Γ0 := ⟨_, Or.inr (Or.inr rfl), eS_cons _ _⟩
    refine W.nmem' (n := N + 8) h2 (bt_mem _) n0 fun s hs hsl => ?_
    have s' := Tk.new (Pm σ) hs (hsl.trans (hσ.lt _))
    have g := fun i => (hσ.tk i).ext s.k
    have hβ := bt_mem (Pm σ ∪ s.k)
    have n1 := nice_ins ((nice_eq s'.toTm' (g c).toTm').neg.dj (g (v i)).toTm' s'.toTm') (nice_ext n0 s.k)
    refine W.ex (n := N + 7) s hs hsl (Or.inr h1) hβ n1 s'.k (s'.lt.trans K_bt).le ?_
    rw [neg_inst, emb_open]
    have x1 := (nice_emb φ (κ := K3.o) HT_K (cons_tk s' fun i => g (v i))).neg
    have n2 := nice_ins (x1.cj (g (v i)).toTm' s'.toTm') n1
    refine W.guard (n := N + 4) (g (v i)).wf (g (v i)).k s'.wf s'.k ((g (v i)).lt.trans K_bt) (s'.lt.trans K_bt) hβ (Or.inr (Or.inl rfl)) (Or.inl rfl)
      n2 (nice_eq s'.toTm' (g c).toTm').neg x1 ?_
    have n3 := nice_ins (nice_eq s'.toTm' (g c).toTm').neg (nice_ins x1 n2)
    refine W.swap (n := N) s' (g c) hβ K_bt (Or.inl rfl) n3 ?_
    refine hN HT_K hβ K_bt (cons_tk s' fun i => g (v i)) (cons_tk (g c) fun i => g (v i)) (fun i => ?_)
      (nice_ins (nice_eq (g c).toTm' s'.toTm').neg n3) (by simp only [mem_insert_iff, true_or, or_true])
      (by simp only [mem_insert_iff, h3, or_true])
    exact Fin.cases (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩) (fun i => Or.inl rfl) i
  allI := by
    rintro Γ j φ v c hc0 hΓ hv hA ⟨n, m, h⟩
    refine ⟨n + 1, m, fun σ hσ => ?_⟩
    refine W.all (a := .L K3.o) (B := emb K3.o φ (upE (tE fun i => σ (v i)))) ⟨_, hA, rfl⟩ (bt_mem _) (im_nice hσ _) fun t ht hl => ?_
    have hl : t.lv < K3.o := hl
    rw [emb_open]
    have h1 := h _ (hσ.upd hc0 ht hl)
    rw [image_insert_eq, eS_new φ v hv, image_congr fun A hA => eS_upd (hΓ A hA)] at h1
    exact h1.weak (Pm_upd.trans (Hu_sub _)) (Or.inr ⟨rfl, le_rfl⟩) (bt_mem _) le_rfl subset_rfl
      (nice_ins (nice_emb φ HT_K (cons_tk (Tk.new _ ht hl) fun i => (hσ.tk _).ext t.k)) (nice_ext (im_nice hσ _) t.k))
  ballI := by
    rintro Γ j i φ v c hc0 hΓ hv hA ⟨n, m, h⟩
    refine ⟨n + 9 + 1, m, fun σ hσ => ?_⟩
    refine W.all (a := σ (v i)) (B := emb K3.o φ (upE (tE fun i => σ (v i)))) ⟨_, hA, rfl⟩ (bt_mem _) (im_nice hσ _) fun t ht hl => ?_
    have hlK := hl.trans (hσ.lt _)
    rw [emb_open]
    have t' := Tk.new (Pm σ) ht hlK
    have g := fun i => (hσ.tk i).ext t.k
    have x := nice_emb φ (κ := K3.o) HT_K (cons_tk t' fun i => g (v i))
    have n0 := nice_ins (x.dj (g (v i)).toTm' t'.toTm') (nice_ext (im_nice hσ Γ) t.k)
    refine W.unguard (g (v i)) t' hl (bt_mem _) K_bt (Or.inl rfl) x n0 ?_
    have h1 := h _ (hσ.upd hc0 ht hlK)
    rw [image_insert_eq, image_insert_eq, eS_new φ v hv, eS_new _ v hv, image_congr fun A hA => eS_upd (hΓ A hA)] at h1
    have h2 : emb K3.o (G.neg (.mem 0 i.succ)) (tE (Fin.cons t fun i => σ (v i) : Fin (j + 1) → RT)) = Fo.nmem (.tm t) (.tm (σ (v i))) := by
      simp [emb, Fo.neg]
    rw [h2] at h1
    refine h1.weak (Pm_upd.trans (Hu_sub _)) (Or.inr ⟨rfl, le_rfl⟩) (bt_mem _) le_rfl ?_
      (nice_ins (nice_nmem t'.toTm' (g (v i)).toTm') (nice_ins x n0))
    exact insert_subset_insert (insert_subset_insert (subset_insert _ _))
end
end ROCF.ON
