import ReflectionOCF.UpperBound.Embedding.Axioms3

/-!
# Reading off bounds (all `N ≥ 3`)

`read_off`: if `∃ x ∈ L_Ω θ(x)`, `θ` bounded, is derivable (uniformly), then `θ` holds in the universe of sets for some set of rank
less than some `δ < Ω`, and `δ` is in the hull `H_{ε_{K+1}}(∅)`. This combines `upper3` with soundness.
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]
variable {κ : T3}

/-- Truth of embedded bounded formulas is truth in the universe of sets. -/
theorem TF_emb : ∀ {k : ℕ} (φ : G k) (e : Fin k → RT), φ.D0 → (∀ i, (e i).wf) →
    (TF (emb κ φ (tE e)) ↔ G.SatG (· ∈ ·) φ fun i => val (e i)) := by
  intro k φ
  have hw : ∀ {j : ℕ} (φ : G j) (e : Fin j → RT), (∀ i, (e i).wf) → (emb κ φ (tE e)).wf ∧ (emb κ φ (tE e)).cl 0 := fun φ e he =>
    ⟨emb_wf _ _ _ he, emb_cl _ _ _ _ fun i => trivial⟩
  induction φ with
  | mem i j => exact fun e _ he => TF_mem (he i) (he j)
  | neg φ ih => exact fun e h he => (TF_neg (hw φ e he)).trans (not_congr (ih e h he))
  | and φ ψ h1 h2 =>
    exact fun e h he => (TF_and (hw (.and φ ψ) e he)).trans (and_congr (h1 e h.1 he) (h2 e h.2 he))
  | all φ ih => exact fun e h => absurd h id
  | ball i φ ih =>
    intro e h he
    have h1 : TF (emb κ (.ball i φ) (tE e)) ↔ _ := TF_cj (hw (.ball i φ) e he) (fun h => h)
    rw [h1]
    have key : ∀ t : RT, t.wf → (TF (disjN (.tm (e i)) t ((emb κ φ (upE (tE e))).inst t 0)) ↔
        (Ep t (e i) → G.SatG (· ∈ ·) φ (Fin.cons (val t) fun i => val (e i)))) := by
      intro t ht
      have he' : ∀ j, ((Fin.cons t e : Fin (_ + 1) → RT) j).wf := fun j => Fin.cases ht he j
      have h2 := hw φ (Fin.cons t e) he'
      have h3 : (emb κ φ (tE (Fin.cons t e))).neg.wf ∧ (emb κ φ (tE (Fin.cons t e))).neg.cl 0 :=
        ⟨(neg_wf _).2 h2.1, (neg_cl _ _).2 h2.2⟩
      have e1 : disjN (.tm (e i)) t (emb κ φ (tE (Fin.cons t e))) = (conjE (.tm (e i)) t (emb κ φ (tE (Fin.cons t e))).neg).neg := by
        rw [← disj_neg, neg_negF]
      rw [emb_open, e1, TF_neg (conj_wf (b := .tm (e i)) (he i) ht h3), TF_conjE (he i) ht h3, TF_neg h2, ih _ h he']
      have e2 : (fun j => val ((Fin.cons t e : Fin (_ + 1) → RT) j)) = Fin.cons (val t) fun i => val (e i) := by
        funext j; refine Fin.cases rfl (fun j => ?_) j; simp
      rw [e2]; tauto
    constructor
    · intro h2 x hx
      obtain ⟨t, ht, hl, hp, rfl⟩ := mem_val.1 hx
      exact (key t ht).1 (h2 (.inl ⟨t, ht⟩) hl) hp
    · intro h2 j hj
      exact (key j.t j.t_wf).2 fun hp => h2 _ (mem_val.2 ⟨j.t, j.t_wf, hj, hp, rfl⟩)

theorem asg0 : Asg fun i => if i = 0 then .L sys3.Om else .L T3.zero := by
  refine ⟨fun i => ?_, fun i => ?_, rfl⟩
  · dsimp only; split_ifs <;> trivial
  · dsimp only; split_ifs
    · exact Om_lt_K
    · exact zero_lt_o K3

theorem read_off (θ : G 1) (h0 : θ.D0) (h : Prv {Sn.mk (.bex 0 (θ.ren fun _ => 0) : G 1) ![0]}) :
    ∃ δ < Om3.o, Own.v δ ∈ Own.H BB.N BB.B.K (Own.st BB.B.th 0) ∅ ∧ ∃ X : ZFSet.{0}, X.rank < od δ ∧ G.SatG (· ∈ ·) θ fun _ => X := by
  obtain ⟨n, m, h⟩ := h
  have h1 := h _ asg0
  set σ : ℕ → RT := fun i => if i = 0 then .L sys3.Om else .L T3.zero with hσ
  let F : Fo := .ex (.tm (.L Om3.o)) (emb K3.o (θ.ren fun _ => 0) (upE (tE fun _ : Fin 1 => .L Om3.o)))
  have e1 : eS σ '' ({Sn.mk (.bex 0 (θ.ren fun _ => 0) : G 1) ![0]} : Set Sn) = {F} := by
    rw [image_singleton]; congr 1
    show emb K3.o (.bex 0 (θ.ren fun _ => 0) : G 1) (tE fun i => σ (![0] i)) = F
    have : (fun i => σ (![0] i)) = fun _ : Fin 1 => .L Om3.o := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [this, emb_bex]
  rw [e1] at h1
  have hP : Pm σ ⊆ Hu ∅ := by
    refine iUnion_subset fun i => ?_
    rintro x hx
    by_cases hi : i = 0
    · subst hi; obtain ⟨rfl, _⟩ := hx; exact Om_mem
    · simp only [hσ, hi, if_false] at hx; exact absurd hx.1 hx.2
  have h2 : W bt n m ∅ {F} := h1.weak hP (Or.inr ⟨rfl, le_rfl⟩) (bt_mem _) le_rfl subset_rfl
    (nice_single ⟨(h1.nice F rfl).1, (h1.nice F rfl).2.trans (Hu_hull hP)⟩)
  have hF := (h2.nice F rfl).1
  have hd := h2.der
  have e2 : Raw {F} = {ON.mk F hF} := by
    ext A; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [e2] at hd
  -- the matrix has rank below `Ω`
  have eM : emb K3.o (θ.ren fun _ => 0 : G 2) (upE (tE fun _ : Fin 1 => .L Om3.o)) = emb K3.o θ fun _ => .var 0 := by
    rw [emb_ren]; rfl
  have hM : (emb K3.o θ fun _ => .var 0).r.l < Om3.o := emb_r0' (zero_lt_o _) _ _ h0 fun _ => zero_lt_o _
  have hc : lang3.Cls false 1 sys3.Om (ON.mk F hF) := by
    have hKc : Cd3 Om3.o := Om_cd
    refine Or.inr (Or.inr ⟨hKc, _, rfl, ?_⟩)
    show em (emb K3.o (θ.ren fun _ => 0 : G 2) (upE (tE fun _ : Fin 1 => .L Om3.o))).r < Om3.o
    rw [eM]; exact (em_cd hKc _).2 hM
  obtain ⟨_, hδ, h3⟩ := upper3 hc hd
  set δ := _root_.ROCF.Upper.Arith.phi sys3.A (sys3.p0 sys3.Om (sys3.hat T3.zero sys3.K (sys3.A.ex^[m] (ht bt n))))
    (sys3.p0 sys3.Om (sys3.hat T3.zero sys3.K (sys3.A.ex^[m] (ht bt n))))
  obtain ⟨A, hA, h4⟩ := sound (h3 T3.zero (zero_lt_o Om3)) (zero_lt_o Om3)
  obtain rfl := hA
  have h5 := (TF_mk (A := lang3.rel δ sys3.Om (ON.mk F hF))).2 h4
  have e3 : F.rel δ Om3.o = .ex (.tm (.L δ)) (emb K3.o θ fun _ => .var 0) := by
    show Fo.ex ((At.tm (.L Om3.o)).rel δ Om3.o) (Fo.rel δ Om3.o _) = _
    rw [At.rel_pos, eM, rel_loF _ hM]
  have h5 : TF (.ex (.tm (.L δ)) (emb K3.o θ fun _ => .var 0)) := by rw [← e3]; exact h5
  obtain ⟨hw, _⟩ := id h5
  obtain ⟨i, hi, h6⟩ := (TF_dj hw trivial).1 h5
  have hi : i.t.lv < δ := hi
  obtain ⟨g, hg⟩ : ∃ g : T3, δ ∈ (sys3.H g).cl ∅ := ⟨_, by have := (h3 T3.zero (zero_lt_o Om3)).ht; rw [Upper.base_ext] at this; exact this⟩
  refine ⟨δ, hδ, Own.hop_empty hg, val i.t, (rank_val _ _ rfl).trans_lt (od_lt hi), ?_⟩
  have h6 : TF ((emb K3.o θ fun _ => .var 0).inst i.t 0) := h6
  rw [emb_inst] at h6
  exact (TF_emb (κ := K3.o) θ (fun _ => i.t) h0 fun _ => i.t_wf).1 h6
end
end ROCF.ON
