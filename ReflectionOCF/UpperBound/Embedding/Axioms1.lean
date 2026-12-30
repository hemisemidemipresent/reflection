import ReflectionOCF.UpperBound.Embedding.Provability

/-!
# Derivations of the axioms (all `N ≥ 3`), part 1: equality, foundation, closure under pairs and unions, separation
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]
variable {β β' κ : T3} {n n' m m' : ℕ} {Θ Θ' : Set T3} {Γ Γ' : Set Fo} {A B : Fo}

theorem upE_ren {n k : ℕ} (f : Fin n → Fin k) (e : Fin k → At) :
    (upE e) ∘ (Fin.cons 0 (Fin.succ ∘ f) : Fin (n + 1) → Fin (k + 1)) = upE (e ∘ f) := by
  funext i; refine Fin.cases rfl (fun i => ?_) i; simp [upE]
theorem emb_ren (κ : T3) : ∀ {n k : ℕ} (f : Fin n → Fin k) (φ : G n) (e : Fin k → At),
    emb κ (φ.ren f) e = emb κ φ (e ∘ f)
  | _, _, f, .mem i j, e => rfl
  | _, _, f, .neg φ, e => by simp only [G.ren, emb, emb_ren κ f φ]
  | _, _, f, .and φ ψ, e => by simp only [G.ren, emb, emb_ren κ f φ, emb_ren κ f ψ]
  | _, _, f, .all φ, e => by simp only [G.ren, emb, emb_ren, upE_ren]
  | _, _, f, .ball i φ, e => by simp only [G.ren, emb, emb_ren, upE_ren, Function.comp]
theorem tE_cons {k : ℕ} (t : RT) (e : Fin k → RT) : tE (Fin.cons t e : Fin (k + 1) → RT) = Fin.cons (.tm t) (tE e) := by
  funext i; refine Fin.cases rfl (fun i => ?_) i; simp

theorem emb_eq {k : ℕ} (e : Fin k → RT) (i j : Fin k) : emb κ (.eq i j) (tE e) = eqF (e i) (e j) := by
  simp [G.eq, emb, upE, At.s, eqF]

theorem zero_K : T3.zero ≤ K3.o := zero_le' _

/-- Embedded sentences with an unspecified environment. -/
theorem W.tautG {k : ℕ} (φ : G k) {e : Fin k → RT} (he : ∀ i, Tk Θ (e i)) (hκ : κ ≤ K3.o) (hβ : β ∈ Hu Θ) (hK : K3.o < β)
    (h1 : emb κ φ (tE e) ∈ Γ) (h2 : (emb κ φ (tE e)).neg ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) : W β 0 m Θ Γ :=
  W.taut h1 h2 hn hβ ((emb_rl κ hκ φ _ fun i => by
    show (e i).r.l ≤ _; rw [RT.r_l _ (he i).wf]; exact (he i).lt.le).trans_lt hK)

theorem tk_L {γ : T3} (h : γ ∈ Hu Θ) (hK : γ < K3.o) : Tk Θ (.L γ) := ⟨⟨trivial, by rintro x ⟨rfl, _⟩; exact h⟩, hK⟩
/-- `t ∈ L_γ` for `|t| < γ`. -/
theorem W.memL {γ : T3} {t : RT} (ht : Tk Θ t) (hl : t.lv < γ) (hβ : β ∈ Hu Θ) (hK : K3.o < β)
    (h : .mem (.tm t) (.tm (.L γ)) ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) : W β 1 m Θ Γ :=
  W.mem' (b := .L γ) (a := t) t ht.wf hl h hβ hn ht.k (ht.lt.trans hK).le
    (W.eqR ht hβ hK (Or.inl rfl) (nice_ins (nice_eq ht.toTm' ht.toTm') hn))
/-- From `X, Γ` infer `t ε a → X, Γ`. -/
theorem W.dropG {a t : RT} {X : Fo} (h : DJ a t X ∈ Γ) (hβ : β ∈ Hu Θ) (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W β n m Θ (insert X Γ)) :
    W β (n + 1) m Θ Γ := by
  cases a with
  | L α =>
    have h : X ∈ Γ := h
    rw [insert_eq_of_mem h] at h1; exact h1.up (Nat.le_succ _) hβ
  | sep α φ => exact W.or1 false (A := (φ.inst t 0).neg) (B := X) h hβ hn h1

/-! ### Congruence -/

theorem ax_cong (x y z : ℕ) : Prv {Sn.mk (.imp (.eq 0 1) (.imp (.mem 0 2) (.mem 1 2)) : G 3) ![x, y, z]} := by
  refine ⟨4, 0, fun σ hσ => ?_⟩
  have n0 := im_nice hσ ({Sn.mk (.imp (.eq 0 1) (.imp (.mem 0 2) (.mem 1 2)) : G 3) ![x, y, z]} : Set Sn)
  have h0 : Fo.or (eqF (σ x) (σ y)).neg (.or (.nmem (.tm (σ x)) (.tm (σ z))) (.mem (.tm (σ y)) (.tm (σ z)))) ∈
      eS σ '' ({Sn.mk (.imp (.eq 0 1) (.imp (.mem 0 2) (.mem 1 2)) : G 3) ![x, y, z]} : Set Sn) := by
    refine ⟨_, rfl, ?_⟩
    show emb K3.o (.imp (.eq 0 1) (.imp (.mem 0 2) (.mem 1 2)) : G 3) (tE fun i => σ (![x, y, z] i)) = _
    simp only [G.imp, emb, emb_eq, Fo.neg]; rfl
  have h1 := Nice.or_iff.1 (n0 _ h0)
  have h2 := Nice.or_iff.1 h1.2
  refine W.or (n := 2) h0 (bt_mem _) n0 (W.or (n := 0) (Or.inr (Or.inl rfl)) (bt_mem _) (nice_ins h1.1 (nice_ins h1.2 n0)) ?_)
  exact W.cong (hσ.tk x) (hσ.tk y) (hσ.tk z) (bt_mem _) K_bt (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (nice_ins h2.1 (nice_ins h2.2 (nice_ins h1.1 (nice_ins h1.2 n0))))

/-! ### Foundation -/

theorem found_aux {k : ℕ} (φ : G (k + 1)) (e : Fin k → RT) : ∀ (α : T3) {Θ : Set T3} {a : RT}, a.lv = α → (∀ i, Tk Θ (e i)) → Tk Θ a →
    W (ns3 (ns3 K3.o α) one3) 4 0 Θ {(emb K3.o (G.prog φ) (tE e)).neg, emb K3.o φ (tE (Fin.cons a e))} := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rintro Θ a rfl he ha
    set β := ns3 (ns3 K3.o a.lv) one3 with hβd
    have hβ : β ∈ Hu Θ := HT_ns.2 ⟨HT_ns.2 ⟨HT_K, ha.lv⟩, HT_one⟩
    have hK : K3.o < β := (le_ns3 _ _).trans_lt (lt_one3 _)
    set Γ : Set Fo := {(emb K3.o (G.prog φ) (tE e)).neg, emb K3.o φ (tE (Fin.cons a e))} with hΓ
    have n0 : ∀ A ∈ Γ, Nice Θ A := nice_ins (nice_emb _ HT_K he).neg (nice_single (nice_emb φ HT_K (cons_tk ha he)))
    have hp : (emb K3.o (G.prog φ) (tE e)).neg =
        .ex (.tm (.L K3.o)) (emb K3.o (.and (.ball 0 (φ.ren G.sk)) (.neg φ)) (upE (tE e))) := by
      simp only [G.prog, G.imp, emb, Fo.neg, neg_negF]
    have he2 : emb K3.o (.and (.ball 0 (φ.ren G.sk)) (.neg φ)) (tE (Fin.cons a e)) =
        .and (.all (.tm a) (emb K3.o (φ.ren G.sk) (upE (tE (Fin.cons a e))))) (emb K3.o φ (tE (Fin.cons a e))).neg := rfl
    refine W.ex (n := 3) (a := .L K3.o) (B := emb K3.o (.and (.ball 0 (φ.ren G.sk)) (.neg φ)) (upE (tE e))) a ha.wf ha.lt
      (Or.inl hp.symm) hβ n0 ha.k (ha.lt.trans hK).le ?_
    rw [emb_open]
    show W β 3 0 Θ (insert (emb K3.o (.and (.ball 0 (φ.ren G.sk)) (.neg φ)) (tE (Fin.cons a e))) Γ)
    have n1 := nice_ins (nice_emb (.and (.ball 0 (φ.ren G.sk)) (.neg φ)) HT_K (cons_tk ha he)) n0
    have h2 := Nice.and_iff.1 (he2 ▸ nice_emb (.and (.ball 0 (φ.ren G.sk)) (.neg φ)) HT_K (cons_tk ha he))
    refine W.and (n := 2) (Or.inl he2.symm) hβ n1 ?_ ?_
    · refine W.all (n := 1) (Or.inl rfl) hβ (nice_ins h2.1 n1) fun t ht hl => ?_
      have t' := Tk.new Θ ht (hl.trans ha.lt)
      have e3 : emb K3.o (φ.ren G.sk) (tE (Fin.cons t (Fin.cons a e : Fin (k + 1) → RT))) = emb K3.o φ (tE (Fin.cons t e)) := by
        rw [emb_ren]; congr 1; funext i; refine Fin.cases rfl (fun i => ?_) i; simp [G.sk]
      rw [emb_open, e3]
      have x := nice_emb φ (κ := K3.o) HT_K (cons_tk t' (ext_tk he t.k))
      have n2 := nice_ins (x.dj (ha.toTm'.ext t.k) t'.toTm') (nice_ext (nice_ins h2.1 n1) t.k)
      refine W.dropG (n := 0) (Or.inl rfl) (ext_hu hβ _) n2 ?_
      refine (ih _ hl rfl (ext_tk he t.k) t').weak (Hu_sub _) (Or.inl ?_) (ext_hu hβ _) le_rfl ?_ (nice_ins x n2)
      · exact ns3_lt_l (ns3_lt hl)
      · rintro A (rfl | rfl)
        · simp [hΓ]
        · exact Or.inl rfl
    · exact (W.tautG φ (cons_tk ha he) le_rfl hβ hK (by simp [hΓ]) (Or.inl rfl) (nice_ins h2.2 n1)).up (Nat.zero_le _) hβ

theorem ax_found {k : ℕ} (φ : G (k + 1)) (v : Fin k → ℕ) : Prv {Sn.mk (.neg (.prog φ)) v, Sn.mk (.all φ) v} := by
  refine ⟨1, 0, fun σ hσ => ?_⟩
  have n0 := im_nice hσ ({Sn.mk (.neg (.prog φ)) v, Sn.mk (.all φ) v} : Set Sn)
  refine W.all (a := .L K3.o) (B := emb K3.o φ (upE (tE fun i => σ (v i)))) (n := 0) ⟨_, Or.inr rfl, rfl⟩ (bt_mem _) n0 fun t ht hl => ?_
  have hl : t.lv < K3.o := hl
  rw [emb_open]
  have t' := Tk.new (Pm σ) ht hl
  refine (found_aux φ (fun i => σ (v i)) _ rfl (fun i => (hσ.tk _).ext t.k) t').weak (Hu_sub _) (Or.inl ?_) (bt_mem _) le_rfl ?_
    (nice_ins (nice_emb φ HT_K (cons_tk t' fun i => (hσ.tk _).ext t.k)) (nice_ext n0 t.k))
  · exact ns3_lt_l (ns3_lt hl)
  · rintro A (rfl | rfl)
    · exact Or.inr ⟨_, Or.inl rfl, rfl⟩
    · exact Or.inl rfl

/-! ### Separation -/

theorem upE_sm {n : ℕ} {e : Fin n → At} {γ : T3} (h : ∀ i, (e i).sm γ) : ∀ i, (upE e i).sm γ := by
  intro i
  refine Fin.cases trivial (fun i => ?_) i
  have := h i
  show ((e i).s).sm γ
  cases h1 : e i with
  | var j => trivial
  | tm a => rw [h1] at this; exact this
theorem neg_sm {γ : T3} : ∀ A : Fo, A.neg.sm γ ↔ A.sm γ
  | .mem _ _ => Iff.rfl
  | .nmem _ _ => Iff.rfl
  | .and A B => by simp only [Fo.neg, Fo.sm, neg_sm A, neg_sm B]
  | .or A B => by simp only [Fo.neg, Fo.sm, neg_sm A, neg_sm B]
  | .ex a B => by simp only [Fo.neg, Fo.sm, neg_sm B]
  | .all a B => by simp only [Fo.neg, Fo.sm, neg_sm B]
theorem emb_sm {γ : T3} : ∀ {n : ℕ} (φ : G n) (e : Fin n → At), φ.D0 → (∀ i, (e i).sm γ) → (emb κ φ e).sm γ := by
  intro n φ
  induction φ with
  | mem i j => exact fun e _ h => ⟨h i, h j⟩
  | neg φ ih => exact fun e h0 h => (neg_sm _).2 (ih e h0 h)
  | and φ ψ h1 h2 => exact fun e h0 h => ⟨h1 e h0.1 h, h2 e h0.2 h⟩
  | all φ ih => exact fun e h0 h => absurd h0 id
  | ball i φ ih => exact fun e h0 h => ⟨Or.inl (h i), ih _ h0 (upE_sm h)⟩

/-- `{x ∈ L_γ : x ∈ w ∧ ψ(x, w, p)}`. -/
def sepT (γ : T3) {k : ℕ} (ψ : G (k + 2)) (e : Fin (k + 1) → RT) : RT := .sep γ (emb K3.o (.and (.mem 0 1) ψ) (upE (tE e)))
theorem sepT_tk {γ : T3} {k : ℕ} {ψ : G (k + 2)} {e : Fin (k + 1) → RT} (hψ : ψ.D0) (he : ∀ i, Tk Θ (e i)) (hl : ∀ i, (e i).lv < γ)
    (hγ : γ ∈ Hu Θ) (hγK : γ < K3.o) : Tk Θ (sepT γ ψ e) := by
  have hD : (G.and (.mem 0 1) ψ).D0 := ⟨trivial, hψ⟩
  refine ⟨⟨⟨emb_wf _ _ _ ?_, emb_cl _ _ _ _ ?_, emb_sm _ _ hD (upE_sm hl)⟩, ?_⟩, hγK⟩
  · exact fun i => Fin.cases trivial (fun i => (he i).wf) i
  · exact fun i => Fin.cases (Nat.succ_pos 0) (fun i => trivial) i
  · exact union_subset (by rintro x ⟨rfl, _⟩; exact hγ) (emb_k0 _ _ _ hD (upE_k fun i => (he i).k))

/-- **Separation**: the term `sepT` has the right elements. -/
theorem W.sep {γ : T3} {k : ℕ} {ψ : G (k + 2)} {e : Fin (k + 1) → RT} (hψ : ψ.D0) (he : ∀ i, Tk Θ (e i)) (hl : ∀ i, (e i).lv < γ)
    (hγ : γ ∈ Hu Θ) (hγK : γ < K3.o) (hβ : β ∈ Hu Θ) (hK : K3.o < β)
    (h : emb K3.o (G.sB ψ) (tE (Fin.cons (sepT γ ψ e) e)) ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) : W β 20 m Θ Γ := by
  set y := sepT γ ψ e with hy
  have y' : Tk Θ y := sepT_tk hψ he hl hγ hγK
  set w := e 0 with hw
  let φ1 : G (k + 3) := .and (.mem 0 2) (ψ.ren G.sk)
  let φ2 : G (k + 3) := .imp (ψ.ren G.sk) (.mem 0 1)
  let e1 : Fin (k + 2) → RT := Fin.cons y e
  have e1k : ∀ i, Tk Θ (e1 i) := cons_tk y' he
  have h : Fo.and (.all (.tm y) (emb K3.o φ1 (upE (tE e1)))) (.all (.tm w) (emb K3.o φ2 (upE (tE e1)))) ∈ Γ := h
  have h1 := Nice.and_iff.1 (hn _ h)
  have er : ∀ t, emb K3.o (ψ.ren G.sk) (tE (Fin.cons t e1 : Fin (k + 3) → RT)) = emb K3.o ψ (tE (Fin.cons t e)) := fun t => by
    rw [emb_ren]; congr 1; funext i; refine Fin.cases rfl (fun i => ?_) i; simp [G.sk, e1]
  have ein : ∀ t, (emb K3.o (.and (.mem 0 1) ψ) (upE (tE e))).inst t 0 =
      .and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e))) := fun t => by
    rw [emb_open]; rfl
  refine W.and (n := 19) h hβ hn ?_ ?_
  · refine W.all (n := 18) (Or.inl rfl) hβ (nice_ins h1.1 hn) fun t ht hlt => ?_
    have hlt : t.lv < γ := hlt
    have t' := Tk.new Θ ht (hlt.trans hγK)
    have f := ext_tk he t.k
    have hβ' := ext_hu hβ t.k
    have eX : (emb K3.o φ1 (upE (tE e1))).inst t 0 = .and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e))) := by
      rw [emb_open]; show Fo.and _ (emb K3.o (ψ.ren G.sk) _) = _; rw [er]; rfl
    rw [eX]
    have x : Nice (Θ ∪ t.k) (.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))) :=
      Nice.and_iff.2 ⟨nice_mem t'.toTm' (f 0).toTm', nice_emb ψ HT_K (cons_tk t' f)⟩
    have n1 := nice_ins (x.dj (y'.toTm'.ext t.k) t'.toTm') (nice_ext (nice_ins h1.1 hn) t.k)
    have hD : DJ y t (.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))) =
        .or (Fo.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))).neg (.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))) := by
      show Fo.or ((emb K3.o (.and (.mem 0 1) ψ) (upE (tE e))).inst t 0).neg _ = _
      rw [ein]
    refine (W.or (n := 0) (Or.inl hD.symm) hβ' n1 ?_).up (by omega) hβ'
    have := W.tautG (m := m) (κ := K3.o) (Γ := insert (Fo.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))).neg
      (insert (.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))) (insert (DJ y t (.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))))
        (insert (.all (.tm y) (emb K3.o φ1 (upE (tE e1)))) Γ)))) (.and (.mem 0 1) ψ : G (k + 2)) (cons_tk t' f) le_rfl hβ' hK
      (Or.inr (Or.inl rfl)) (Or.inl rfl) (nice_ins x.neg (nice_ins x n1))
    exact this
  · refine W.all (n := 18) (Or.inl rfl) hβ (nice_ins h1.2 hn) fun t ht hlt => ?_
    have t' := Tk.new Θ ht (hlt.trans (he 0).lt)
    have f := ext_tk he t.k
    have hβ' := ext_hu hβ t.k
    have x := nice_emb ψ (κ := K3.o) HT_K (cons_tk t' f)
    have y2 := y'.ext t.k
    have xm := nice_mem t'.toTm' y2.toTm'
    have eX : (emb K3.o φ2 (upE (tE e1))).inst t 0 = .or (emb K3.o ψ (tE (Fin.cons t e))).neg (.mem (.tm t) (.tm y)) := by
      rw [emb_open]; show Fo.or (emb K3.o (ψ.ren G.sk) _).neg _ = _; rw [er]; rfl
    rw [eX]
    have xo : Nice (Θ ∪ t.k) (.or (emb K3.o ψ (tE (Fin.cons t e))).neg (.mem (.tm t) (.tm y))) := Nice.or_iff.2 ⟨x.neg, xm⟩
    have n1 := nice_ins (xo.dj (f 0).toTm' t'.toTm') (nice_ext (nice_ins h1.2 hn) t.k)
    refine W.unguard (n := 9) (f 0) t' hlt hβ' hK (Or.inl rfl) xo n1 ?_
    have n2 := nice_ins (nice_nmem t'.toTm' (f 0).toTm') (nice_ins xo n1)
    refine W.or (n := 7) (Or.inr (Or.inl rfl)) hβ' n2 ?_
    have n3 := nice_ins x.neg (nice_ins xm n2)
    refine W.mem' (n := 6) (a := t) (b := y) t ht (hlt.trans (hl 0)) (Or.inr (Or.inl rfl)) hβ' n3 t'.k (t'.lt.trans hK).le ?_
    have xe := nice_eq t'.toTm' t'.toTm'
    have n4 := nice_ins (xe.cj y2.toTm' t'.toTm') n3
    have xa := Nice.and_iff.2 ⟨nice_mem t'.toTm' (f 0).toTm', x⟩
    have hC : CJ y t (eqF t t) = .and (.and (.mem (.tm t) (.tm w)) (emb K3.o ψ (tE (Fin.cons t e)))) (eqF t t) := by
      show Fo.and ((emb K3.o (.and (.mem 0 1) ψ) (upE (tE e))).inst t 0) _ = _
      rw [ein]
    refine W.and (n := 5) (Or.inl hC.symm) hβ' n4 ?_ ?_
    · refine W.and (n := 4) (Or.inl rfl) hβ' (nice_ins xa n4) ?_ ?_
      · refine (W.tautG (κ := K3.o) (.mem 0 1 : G (k + 2)) (cons_tk t' f) le_rfl hβ' hK (Or.inl rfl) ?_
          (nice_ins (nice_mem t'.toTm' (f 0).toTm') (nice_ins xa n4))).up (Nat.zero_le _) hβ'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · refine (W.tautG (κ := K3.o) ψ (cons_tk t' f) le_rfl hβ' hK (Or.inl rfl) ?_ (nice_ins x (nice_ins xa n4))).up (Nat.zero_le _) hβ'
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact (W.eqR t' hβ' hK (Or.inl rfl) (nice_ins xe n4)).up (Nat.zero_le _) hβ'
end
end ROCF.ON
