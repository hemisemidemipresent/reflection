import ReflectionOCF.UpperBound.Embedding.Axioms1

/-!
# Derivations of the axioms (all `N ≥ 3`), part 2: closure of `L_λ`, separation in `L_K` and `L_Ω`, reflection
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]
variable {β β' κ : T3} {n n' m m' : ℕ} {Θ Θ' : Set T3} {Γ Γ' : Set Fo} {A B : Fo}

theorem emb_bex {k : ℕ} (i : Fin k) (φ : G (k + 1)) (e : Fin k → At) : emb κ (.bex i φ) e = .ex (e i) (emb κ φ (upE e)) := by
  simp only [G.bex, emb, Fo.neg, neg_negF]
theorem emb_ex {k : ℕ} (φ : G (k + 1)) (e : Fin k → At) : emb κ (.ex φ) e = .ex (.tm (.L κ)) (emb κ φ (upE e)) := by
  simp only [G.ex, emb, Fo.neg, neg_negF]
theorem emb_or {k : ℕ} (φ ψ : G k) (e : Fin k → At) : emb κ (.or φ ψ) e = .or (emb κ φ e) (emb κ ψ e) := by
  simp only [G.or, emb, Fo.neg, neg_negF]
theorem emb_imp {k : ℕ} (φ ψ : G k) (e : Fin k → At) : emb κ (.imp φ ψ) e = .or (emb κ φ e).neg (emb κ ψ e) := by
  simp only [G.imp, emb, Fo.neg, neg_negF]

/-! ### Limits -/
structure Lm (l : T3) : Prop where
  pos : T3.zero < l
  suc : ∀ {x}, x < l → ns3 x one3 < l
/-- `ω^{x+1}` -/
def lim (x : T3) : T3 := (pw3 (ns3 x one3)).o
theorem one_eq : one3 = (pw3 T3.zero).o := by
  exact Own.v_inj (by rw [v_pw3, show Own.v one3 = 1 from Own.v_1, show Own.v T3.zero = 0 from Own.v_0, Ordinal.opow_zero])
theorem lim_lm (x : T3) : Lm (lim x) :=
  ⟨zero_lt_o _, fun h => ns3_o h (one_eq.trans_lt (o_lt.2 (pw3_lt ((zero_le' _).trans_lt (lt_one3 _)))))⟩
theorem lt_lim (x : T3) : x < lim x := (lt_one3 _).trans_le (le_pw3 _)
theorem lim_cd {x : T3} {p : P3} (hp : CdP p) (h : x < p.o) : lim x < p.o :=
  o_lt.2 (pw3_lt_cd hp (succ_lt h (w0_lt hp)))
theorem lim_mem {x : T3} (h : x ∈ Hu Θ) : lim x ∈ Hu Θ := HT_o.2 (pw3_mem.2 (HT_ns.2 ⟨h, HT_one⟩))
theorem cd_lm {κ : T3} (h : Cd3 κ) : Lm κ := by
  exact ⟨zero_lt_o h.toP, fun h1 => succ_lt (p := h.toP) h1 (w0_lt h)⟩
theorem Om_lt_K : Om3.o < K3.o := lt_of_le_of_ne (sys3.reg_le_K sys3.reg_om) fun h => sys3.om_not_mah (by
  have : sys3.Om = sys3.K := h
  rw [this]; exact sys3.mah_K)
theorem Om_mem : Om3.o ∈ Hu Θ := sys3.om_mem _ _

/-- A common bound for the levels below a limit. -/
theorem bound {l : T3} (hl : Lm l) : ∀ {k : ℕ} (e : Fin k → RT), (∀ i, Tm' Θ (e i)) → (∀ i, (e i).lv < l) →
    ∃ γ < l, γ ∈ Hu Θ ∧ ∀ i, (e i).lv < γ
  | 0, e, _, _ => ⟨T3.zero, hl.pos, HT_zero, fun i => i.elim0⟩
  | k + 1, e, he, h => by
    obtain ⟨γ, h1, h2, h3⟩ := bound hl (fun i : Fin k => e i.succ) (fun i => he _) fun i => h _
    refine ⟨max γ (ns3 (e 0).lv one3), max_lt h1 (hl.suc (h 0)), ?_, fun i => ?_⟩
    · rcases max_choice γ (ns3 (e 0).lv one3) with h | h <;> rw [h]
      exacts [h2, HT_ns.2 ⟨(he 0).lv, HT_one⟩]
    · refine Fin.cases ((lt_one3 _).trans_le (le_max_right _ _)) (fun i => (h3 i).trans_le (le_max_left _ _)) i

/-! ### Closure of `L_λ` -/

/-- `t ∈ {x ∈ L_γ : x ∈ w ∧ ψ(x)}` -/
theorem W.memSep {γ : T3} {k : ℕ} {ψ : G (k + 2)} {e : Fin (k + 1) → RT} {t : RT} (hψ : ψ.D0) (he : ∀ i, Tk Θ (e i))
    (hy : Tk Θ (sepT γ ψ e)) (ht : Tk Θ t) (hl : t.lv < γ) (hβ : β ∈ Hu Θ) (hK : K3.o < β)
    (h : .mem (.tm t) (.tm (sepT γ ψ e)) ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W β n m Θ (insert (.mem (.tm t) (.tm (e 0))) Γ))
    (h2 : W β n m Θ (insert (emb K3.o ψ (tE (Fin.cons t e))) Γ)) : W β (n + 3) m Θ Γ := by
  have ein : (emb K3.o (.and (.mem 0 1) ψ) (upE (tE e))).inst t 0 =
      .and (.mem (.tm t) (.tm (e 0))) (emb K3.o ψ (tE (Fin.cons t e))) := by rw [emb_open]; rfl
  have xe := nice_eq ht.toTm' ht.toTm'
  have x := nice_emb ψ (κ := K3.o) HT_K (cons_tk ht he)
  have xm := nice_mem ht.toTm' (he 0).toTm'
  refine W.mem' (n := n + 2) (a := t) (b := sepT γ ψ e) t ht.wf hl h hβ hn ht.k (ht.lt.trans hK).le ?_
  have n1 := nice_ins (xe.cj hy.toTm' ht.toTm') hn
  have hC : CJ (sepT γ ψ e) t (eqF t t) = .and (.and (.mem (.tm t) (.tm (e 0))) (emb K3.o ψ (tE (Fin.cons t e)))) (eqF t t) := by
    show Fo.and ((emb K3.o (.and (.mem 0 1) ψ) (upE (tE e))).inst t 0) _ = _
    rw [ein]
  have xa := Nice.and_iff.2 ⟨xm, x⟩
  refine W.and (n := n + 1) (Or.inl hC.symm) hβ n1 ?_ ?_
  · refine W.and (n := n) (Or.inl rfl) hβ (nice_ins xa n1) ?_ ?_
    · refine h1.sub le_rfl hβ ?_ (nice_ins xm (nice_ins xa n1)); intro A hA; simp only [mem_insert_iff] at hA ⊢; tauto
    · refine h2.sub le_rfl hβ ?_ (nice_ins x (nice_ins xa n1)); intro A hA; simp only [mem_insert_iff] at hA ⊢; tauto
  · exact (W.eqR ht hβ hK (Or.inl rfl) (nice_ins xe n1)).up (Nat.zero_le _) hβ

/-- `ψ(u, w, x, y)`: `u = x ∨ u = y` -/
def prF : G 4 := .or (.eq 0 2) (.eq 0 3)
/-- `ψ(u, w, x, y)`: `u ∈ x ∨ u ∈ y` -/
def unF : G 4 := .or (.mem 0 2) (.mem 0 3)
theorem W.chi {l : T3} (hl : Lm l) (hlK : l < K3.o) (hlm : l ∈ Hu Θ) (hβ : β ∈ Hu Θ) (hK : K3.o < β) {e : Fin 1 → RT} (he0 : e 0 = .L l)
    (h : emb K3.o G.chi (tE e) ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) : W β 40 m Θ Γ := by
  obtain rfl : e = fun _ => .L l := by funext i; rw [Subsingleton.elim i 0]; exact he0
  set e : Fin 1 → RT := fun _ => .L l with hedef
  have L' : Tk Θ (.L l) := tk_L hlm hlK
  have he : ∀ i, Tk Θ (e i) := fun _ => L'
  have h : Fo.and (emb K3.o G.tr1 (tE e)) (.and (emb K3.o G.pr1 (tE e)) (.and (emb K3.o G.un1 (tE e)) (.and (emb K3.o G.em1 (tE e)) (emb K3.o G.un2 (tE e))))) ∈ Γ := h
  have x1 := nice_emb G.tr1 (κ := K3.o) HT_K he
  have x2 := nice_emb G.pr1 (κ := K3.o) HT_K he
  have x3 := nice_emb G.un1 (κ := K3.o) HT_K he
  have x4 := nice_emb G.em1 (κ := K3.o) HT_K he
  have x5 := nice_emb G.un2 (κ := K3.o) HT_K he
  have x45 := Nice.and_iff.2 ⟨x4, x5⟩
  have x34 := Nice.and_iff.2 ⟨x3, x45⟩
  let N34 := nice_ins x34 (nice_ins (Nice.and_iff.2 ⟨x2, x34⟩) hn)
  refine W.and (n := 39) h hβ hn ?_ (W.and (n := 38) (Or.inl rfl) hβ (nice_ins (Nice.and_iff.2 ⟨x2, x34⟩) hn) ?_
    (W.and (n := 37) (Or.inl rfl) hβ N34 ?_
    (W.and (n := 36) (Or.inl rfl) hβ (nice_ins x45 N34) ?_ ?_)))
  · -- transitive
    have hn := nice_ins x1 hn
    refine W.all (n := 38) (a := .L l) (B := emb K3.o (.ball 0 (.mem 0 2)) (upE (tE e))) (Or.inl rfl) hβ hn fun x hx hxl => ?_
    have hxl : x.lv < l := hxl
    have x' := Tk.new Θ hx (hxl.trans hlK)
    rw [emb_open]
    have g := cons_tk x' (ext_tk he x.k)
    have hβ1 := ext_hu hβ x.k
    have n1 := nice_ins (nice_emb (.ball 0 (.mem 0 2)) HT_K g) (nice_ext hn x.k)
    refine W.all (n := 37) (a := x) (B := emb K3.o (.mem 0 2) (upE (tE (Fin.cons x e)))) (Or.inl rfl) hβ1 n1 fun y hy hyl => ?_
    have y' := Tk.new (Θ ∪ x.k) hy (hyl.trans x'.lt)
    rw [emb_open]
    have g2 := cons_tk y' (ext_tk g y.k)
    have xm := nice_emb (.mem 0 2) (κ := K3.o) HT_K g2
    have hβ2 := ext_hu hβ1 y.k
    have n2 := nice_ins (xm.dj (x'.toTm'.ext y.k) y'.toTm') (nice_ext n1 y.k)
    refine (W.dropG (n := 1) (Or.inl rfl) hβ2 n2 ?_).up (by omega) hβ2
    exact W.memL y' (hyl.trans hxl) hβ2 hK (Or.inl rfl) (nice_ins xm n2)
  · -- pairs
    have hn := nice_ins x2 (nice_ins (Nice.and_iff.2 ⟨x2, x34⟩) hn)
    let q1 : G 2 := .ball 1 (.bex 2 (.and (.and (.mem 2 0) (.mem 1 0)) (.ball 0 (.or (.eq 0 3) (.eq 0 2)))))
    let q2 : G 3 := .bex 2 (.and (.and (.mem 2 0) (.mem 1 0)) (.ball 0 (.or (.eq 0 3) (.eq 0 2))))
    let q3 : G 4 := .and (.and (.mem 2 0) (.mem 1 0)) (.ball 0 (.or (.eq 0 3) (.eq 0 2)))
    refine W.all (n := 37) (a := .L l) (B := emb K3.o q1 (upE (tE e))) (Or.inl rfl) hβ hn fun x hx hxl => ?_
    have hxl : x.lv < l := hxl
    have x' := Tk.new Θ hx (hxl.trans hlK)
    rw [emb_open]
    have g := cons_tk x' (ext_tk he x.k)
    have hβ1 := ext_hu hβ x.k
    have n1 := nice_ins (nice_emb q1 HT_K g) (nice_ext hn x.k)
    refine W.all (n := 36) (a := .L l) (B := emb K3.o q2 (upE (tE (Fin.cons x e)))) (Or.inl rfl) hβ1 n1 fun y hy hyl => ?_
    have hyl : y.lv < l := hyl
    have y' := Tk.new (Θ ∪ x.k) hy (hyl.trans hlK)
    rw [emb_open]
    have g2 := cons_tk y' (ext_tk g y.k)
    have x'' := x'.ext y.k
    have hβ2 := ext_hu hβ1 y.k
    have hlm2 := ext_hu (ext_hu hlm x.k) y.k
    have n2 := nice_ins (nice_emb q2 HT_K g2) (nice_ext n1 y.k)
    -- the pair
    obtain ⟨γ, hγl, hγm, hγ⟩ := bound (Θ := Θ ∪ x.k ∪ y.k) hl ![x, y] (by
      intro i; refine Fin.cases x''.toTm' (fun i => ?_) i
      rw [Subsingleton.elim i 0]; exact y'.toTm') (by
      intro i; refine Fin.cases hxl (fun i => ?_) i
      rw [Subsingleton.elim i 0]; exact hyl)
    have hxγ : x.lv < γ := hγ 0
    have hyγ : y.lv < γ := hγ 1
    set γ' := ns3 γ one3 with hγ'
    have hγ'm : γ' ∈ Hu (Θ ∪ x.k ∪ y.k) := HT_ns.2 ⟨hγm, HT_one⟩
    have hγ'l := hl.suc hγl
    have G' : Tk (Θ ∪ x.k ∪ y.k) (.L γ) := tk_L hγm (hγl.trans hlK)
    let e3 : Fin 3 → RT := ![.L γ, x, y]
    have he3 : ∀ i, Tk (Θ ∪ x.k ∪ y.k) (e3 i) := cons_tk G' (cons_tk x'' (cons_tk y' fun i => i.elim0))
    have he3l : ∀ i, (e3 i).lv < γ' := by
      intro i
      refine Fin.cases (lt_one3 _) (fun i => Fin.cases (hxγ.trans (lt_one3 _)) (fun i => ?_) i) i
      rw [Subsingleton.elim i 0]; exact hyγ.trans (lt_one3 _)
    have hpd : prF.D0 := by simp [prF, G.or, G.eq, G.D0]
    set w := sepT γ' prF e3 with hw
    have w' : Tk (Θ ∪ x.k ∪ y.k) w := sepT_tk hpd he3 he3l hγ'm (hγ'l.trans hlK)
    have ep : ∀ t, emb K3.o prF (tE (Fin.cons t e3)) = .or (eqF t x) (eqF t y) := fun t => by
      rw [prF, emb_or, emb_eq, emb_eq]; rfl
    have e0 : emb K3.o q2 (tE (Fin.cons y (Fin.cons x e : Fin 2 → RT))) = .ex (.tm (.L l)) (emb K3.o q3 (upE (tE (Fin.cons y (Fin.cons x e : Fin 2 → RT))))) := by
      rw [emb_bex]; rfl
    refine W.ex (n := 35) (a := .L l) (B := emb K3.o q3 (upE (tE (Fin.cons y (Fin.cons x e : Fin 2 → RT))))) w w'.wf hγ'l (Or.inl e0.symm) hβ2 n2 w'.k
      (w'.lt.trans hK).le ?_
    rw [emb_open]
    have g3 := cons_tk w' g2
    have xq := nice_emb q3 (κ := K3.o) HT_K g3
    have n3 := nice_ins xq n2
    have e4 : emb K3.o q3 (tE (Fin.cons w (Fin.cons y (Fin.cons x e : Fin 2 → RT)))) = .and (.and (.mem (.tm x) (.tm w)) (.mem (.tm y) (.tm w)))
        (.all (.tm w) (emb K3.o (.or (.eq 0 3) (.eq 0 2)) (upE (tE (Fin.cons w (Fin.cons y (Fin.cons x e : Fin 2 → RT))))))) := rfl
    have xq' := Nice.and_iff.1 (e4 ▸ xq)
    have xq2 := Nice.and_iff.1 xq'.1
    refine W.and (n := 34) (Or.inl e4.symm) hβ2 n3 (W.and (n := 33) (Or.inl rfl) hβ2 (nice_ins xq'.1 n3) ?_ ?_) ?_
    · have n4 := nice_ins xq2.1 (nice_ins xq'.1 n3)
      refine (W.memSep (n := 1) hpd he3 w' x'' (hxγ.trans (lt_one3 _)) hβ2 hK (Or.inl rfl) n4 ?_ ?_).up (by omega) hβ2
      · exact W.memL x'' hxγ hβ2 hK (Or.inl rfl) (nice_ins (nice_mem x''.toTm' G'.toTm') n4)
      · have n5 := nice_ins (nice_emb prF (κ := K3.o) HT_K (cons_tk x'' he3)) n4
        refine W.or1 (n := 0) true (A := eqF x x) (B := eqF x y) (Or.inl (ep x).symm) hβ2 n5 ?_
        exact W.eqR x'' hβ2 hK (Or.inl rfl) (nice_ins (nice_eq x''.toTm' x''.toTm') n5)
    · have n4 := nice_ins xq2.2 (nice_ins xq'.1 n3)
      refine (W.memSep (n := 1) hpd he3 w' y' (hyγ.trans (lt_one3 _)) hβ2 hK (Or.inl rfl) n4 ?_ ?_).up (by omega) hβ2
      · exact W.memL y' hyγ hβ2 hK (Or.inl rfl) (nice_ins (nice_mem y'.toTm' G'.toTm') n4)
      · have n5 := nice_ins (nice_emb prF (κ := K3.o) HT_K (cons_tk y' he3)) n4
        refine W.or1 (n := 0) false (A := eqF y x) (B := eqF y y) (Or.inl (ep y).symm) hβ2 n5 ?_
        exact W.eqR y' hβ2 hK (Or.inl rfl) (nice_ins (nice_eq y'.toTm' y'.toTm') n5)
    · refine W.all (n := 33) (a := w) (Or.inl rfl) hβ2 (nice_ins xq'.2 n3) fun u hu hul => ?_
      have u' := Tk.new (Θ ∪ x.k ∪ y.k) hu (hul.trans w'.lt)
      have hβ3 := ext_hu hβ2 u.k
      rw [emb_open]
      have eu : emb K3.o (.or (.eq 0 3) (.eq 0 2)) (tE (Fin.cons u (Fin.cons w (Fin.cons y (Fin.cons x e : Fin 2 → RT))))) = .or (eqF u x) (eqF u y) := by
        rw [emb_or, emb_eq, emb_eq]; rfl
      rw [eu]
      have xx := x''.ext u.k
      have yy := y'.ext u.k
      have xo : Nice (Θ ∪ x.k ∪ y.k ∪ u.k) (.or (eqF u x) (eqF u y)) := Nice.or_iff.2 ⟨nice_eq u'.toTm' xx.toTm', nice_eq u'.toTm' yy.toTm'⟩
      have n4 := nice_ins (xo.dj (w'.toTm'.ext u.k) u'.toTm') (nice_ext (nice_ins xq'.2 n3) u.k)
      have hD : DJ w u (.or (eqF u x) (eqF u y)) = .or (.or (.nmem (.tm u) (.tm (.L γ))) (Fo.or (eqF u x) (eqF u y)).neg) (.or (eqF u x) (eqF u y)) := by
        show Fo.or ((emb K3.o (.and (.mem 0 1) prF) (upE (tE e3))).inst u 0).neg _ = _
        rw [emb_open]
        show Fo.or (.or _ (emb K3.o prF (tE (Fin.cons u e3))).neg) _ = _
        rw [ep]; rfl
      have xg : Nice (Θ ∪ x.k ∪ y.k ∪ u.k) (.or (.nmem (.tm u) (.tm (.L γ))) (Fo.or (eqF u x) (eqF u y)).neg) :=
        Nice.or_iff.2 ⟨nice_nmem u'.toTm' (G'.toTm'.ext u.k), xo.neg⟩
      refine W.or (n := 31) (Or.inl hD.symm) hβ3 n4 ?_
      have n5 := nice_ins xg (nice_ins xo n4)
      refine W.or (n := 29) (Or.inl rfl) hβ3 n5 ?_
      refine (W.taut (n := 0) (A := .or (eqF u x) (eqF u y)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inl rfl))
        (nice_ins (nice_nmem u'.toTm' (G'.toTm'.ext u.k)) (nice_ins xo.neg n5)) hβ3 ?_).up (Nat.zero_le _) hβ3
      simp only [Fo.r, max_l, sh_l]
      exact (max_lt ((r_eq u'.wf xx.wf).trans_lt (max_lt u'.lt xx.lt)) ((r_eq u'.wf yy.wf).trans_lt (max_lt u'.lt yy.lt))).trans hK
  · -- unions
    have hn := nice_ins x3 (nice_ins x34 (nice_ins (Nice.and_iff.2 ⟨x2, x34⟩) hn))
    let q1 : G 2 := .bex 1 (.ball 1 (.ball 0 (.mem 0 2)))
    let q2 : G 3 := .ball 1 (.ball 0 (.mem 0 2))
    let q3 : G 4 := .ball 0 (.mem 0 2)
    refine W.all (n := 36) (a := .L l) (B := emb K3.o q1 (upE (tE e))) (Or.inl rfl) hβ hn fun x hx hxl => ?_
    have hxl : x.lv < l := hxl
    have x' := Tk.new Θ hx (hxl.trans hlK)
    rw [emb_open]
    have g := cons_tk x' (ext_tk he x.k)
    have hβ1 := ext_hu hβ x.k
    have n1 := nice_ins (nice_emb q1 HT_K g) (nice_ext hn x.k)
    have w' : Tk (Θ ∪ x.k) (.L x.lv) := tk_L x'.toTm'.lv x'.lt
    have e0 : emb K3.o q1 (tE (Fin.cons x e)) = .ex (.tm (.L l)) (emb K3.o q2 (upE (tE (Fin.cons x e)))) := by rw [emb_bex]; rfl
    refine W.ex (n := 35) (a := .L l) (B := emb K3.o q2 (upE (tE (Fin.cons x e)))) (.L x.lv) trivial hxl (Or.inl e0.symm) hβ1 n1 w'.k
      (w'.lt.trans hK).le ?_
    rw [emb_open]
    have g2 := cons_tk w' g
    have n2 := nice_ins (nice_emb q2 HT_K g2) n1
    refine W.all (n := 34) (a := x) (B := emb K3.o q3 (upE (tE (Fin.cons (.L x.lv) (Fin.cons x e : Fin 2 → RT))))) (Or.inl rfl) hβ1 n2 fun y hy hyl => ?_
    have y' := Tk.new (Θ ∪ x.k) hy (hyl.trans x'.lt)
    rw [emb_open]
    have g3 := cons_tk y' (ext_tk g2 y.k)
    have hβ2 := ext_hu hβ1 y.k
    have x5 := nice_emb q3 (κ := K3.o) HT_K g3
    have n3 := nice_ins (x5.dj (x'.toTm'.ext y.k) y'.toTm') (nice_ext n2 y.k)
    refine W.dropG (n := 33) (Or.inl rfl) hβ2 n3 ?_
    have n4 := nice_ins x5 n3
    refine W.all (n := 32) (a := y) (B := emb K3.o (.mem 0 2) (upE (tE (Fin.cons y (Fin.cons (.L x.lv) (Fin.cons x e : Fin 2 → RT)))))) (Or.inl rfl) hβ2 n4 fun u hu hul => ?_
    have u' := Tk.new (Θ ∪ x.k ∪ y.k) hu (hul.trans y'.lt)
    rw [emb_open]
    have g4 := cons_tk u' (ext_tk g3 u.k)
    have hβ3 := ext_hu hβ2 u.k
    have x6 := nice_emb (.mem 0 2) (κ := K3.o) HT_K g4
    have n5 := nice_ins (x6.dj (y'.toTm'.ext u.k) u'.toTm') (nice_ext n4 u.k)
    refine (W.dropG (n := 1) (Or.inl rfl) hβ3 n5 ?_).up (by omega) hβ3
    exact W.memL u' (hul.trans hyl) hβ3 hK (Or.inl rfl) (nice_ins x6 n5)
  · -- the empty set
    have hn := nice_ins x4 (nice_ins x45 N34)
    have z' : Tk Θ (.L T3.zero) := tk_L HT_zero (hl.pos.trans hlK)
    have e0 : emb K3.o G.em1 (tE e) = .ex (.tm (.L l)) (emb K3.o (.ball 0 G.ff) (upE (tE e))) := by rw [G.em1, emb_bex]
    refine W.ex (n := 35) (a := .L l) (B := emb K3.o (.ball 0 G.ff) (upE (tE e))) (.L T3.zero) trivial hl.pos (Or.inl e0.symm) hβ hn z'.k
      (z'.lt.trans hK).le ?_
    rw [emb_open]
    refine W.all (n := 34) (a := .L T3.zero) (B := emb K3.o G.ff (upE (tE (Fin.cons (.L T3.zero) e)))) (Or.inl rfl) hβ
      (nice_ins (nice_emb _ HT_K (cons_tk z' he)) hn) fun t ht hl => ?_
    exact absurd hl (not_lt.2 (zero_le' _))
  · -- binary unions
    have hn := nice_ins x5 (nice_ins x45 N34)
    let q1 : G 2 := .ball 1 (.bex 2 (.and (.and (.ball 2 (.mem 0 1)) (.ball 1 (.mem 0 1))) (.ball 0 (.or (.mem 0 3) (.mem 0 2)))))
    let q2 : G 3 := .bex 2 (.and (.and (.ball 2 (.mem 0 1)) (.ball 1 (.mem 0 1))) (.ball 0 (.or (.mem 0 3) (.mem 0 2))))
    let q3 : G 4 := .and (.and (.ball 2 (.mem 0 1)) (.ball 1 (.mem 0 1))) (.ball 0 (.or (.mem 0 3) (.mem 0 2)))
    refine W.all (n := 35) (a := .L l) (B := emb K3.o q1 (upE (tE e))) (Or.inl rfl) hβ hn fun x hx hxl => ?_
    have hxl : x.lv < l := hxl
    have x' := Tk.new Θ hx (hxl.trans hlK)
    rw [emb_open]
    have g := cons_tk x' (ext_tk he x.k)
    have hβ1 := ext_hu hβ x.k
    have n1 := nice_ins (nice_emb q1 HT_K g) (nice_ext hn x.k)
    refine W.all (n := 34) (a := .L l) (B := emb K3.o q2 (upE (tE (Fin.cons x e)))) (Or.inl rfl) hβ1 n1 fun y hy hyl => ?_
    have hyl : y.lv < l := hyl
    have y' := Tk.new (Θ ∪ x.k) hy (hyl.trans hlK)
    rw [emb_open]
    have g2 := cons_tk y' (ext_tk g y.k)
    have x'' := x'.ext y.k
    have hβ2 := ext_hu hβ1 y.k
    have n2 := nice_ins (nice_emb q2 HT_K g2) (nice_ext n1 y.k)
    obtain ⟨γ, hγl, hγm, hγ⟩ := bound (Θ := Θ ∪ x.k ∪ y.k) hl ![x, y] (by
      intro i; refine Fin.cases x''.toTm' (fun i => ?_) i
      rw [Subsingleton.elim i 0]; exact y'.toTm') (by
      intro i; refine Fin.cases hxl (fun i => ?_) i
      rw [Subsingleton.elim i 0]; exact hyl)
    have hxγ : x.lv < γ := hγ 0
    have hyγ : y.lv < γ := hγ 1
    set γ' := ns3 γ one3 with hγ'
    have hγ'm : γ' ∈ Hu (Θ ∪ x.k ∪ y.k) := HT_ns.2 ⟨hγm, HT_one⟩
    have hγ'l := hl.suc hγl
    have G' : Tk (Θ ∪ x.k ∪ y.k) (.L γ) := tk_L hγm (hγl.trans hlK)
    let e3 : Fin 3 → RT := ![.L γ, x, y]
    have he3 : ∀ i, Tk (Θ ∪ x.k ∪ y.k) (e3 i) := cons_tk G' (cons_tk x'' (cons_tk y' fun i => i.elim0))
    have he3l : ∀ i, (e3 i).lv < γ' := by
      intro i
      refine Fin.cases (lt_one3 _) (fun i => Fin.cases (hxγ.trans (lt_one3 _)) (fun i => ?_) i) i
      rw [Subsingleton.elim i 0]; exact hyγ.trans (lt_one3 _)
    have hpd : unF.D0 := by simp [unF, G.or, G.D0]
    set w := sepT γ' unF e3 with hw
    have w' : Tk (Θ ∪ x.k ∪ y.k) w := sepT_tk hpd he3 he3l hγ'm (hγ'l.trans hlK)
    have ep : ∀ t, emb K3.o unF (tE (Fin.cons t e3)) = .or (.mem (.tm t) (.tm x)) (.mem (.tm t) (.tm y)) := fun t => by
      rw [unF, emb_or]; rfl
    have e0 : emb K3.o q2 (tE (Fin.cons y (Fin.cons x e : Fin 2 → RT))) = .ex (.tm (.L l)) (emb K3.o q3 (upE (tE (Fin.cons y (Fin.cons x e : Fin 2 → RT))))) := by
      rw [emb_bex]; rfl
    refine W.ex (n := 33) (a := .L l) (B := emb K3.o q3 (upE (tE (Fin.cons y (Fin.cons x e : Fin 2 → RT))))) w w'.wf hγ'l (Or.inl e0.symm) hβ2 n2 w'.k
      (w'.lt.trans hK).le ?_
    rw [emb_open]
    have g3 := cons_tk w' g2
    have xq := nice_emb q3 (κ := K3.o) HT_K g3
    have n3 := nice_ins xq n2
    let E4 : Fin 4 → RT := Fin.cons w (Fin.cons y (Fin.cons x e : Fin 2 → RT))
    have e4 : emb K3.o q3 (tE E4) = .and (.and (.all (.tm x) (emb K3.o (.mem 0 1) (upE (tE E4)))) (.all (.tm y) (emb K3.o (.mem 0 1) (upE (tE E4)))))
        (.all (.tm w) (emb K3.o (.or (.mem 0 3) (.mem 0 2)) (upE (tE E4)))) := rfl
    have xq' := Nice.and_iff.1 (e4 ▸ xq)
    have xq2 := Nice.and_iff.1 xq'.1
    refine W.and (n := 32) (Or.inl e4.symm) hβ2 n3 (W.and (n := 31) (Or.inl rfl) hβ2 (nice_ins xq'.1 n3) ?_ ?_) ?_
    · have n4 := nice_ins xq2.1 (nice_ins xq'.1 n3)
      refine W.all (n := 30) (a := x) (Or.inl rfl) hβ2 n4 fun u hu hul => ?_
      have u' := Tk.new (Θ ∪ x.k ∪ y.k) hu (hul.trans x'.lt)
      have hβ3 := ext_hu hβ2 u.k
      rw [emb_open]
      have eu : emb K3.o (.mem 0 1) (tE (Fin.cons u E4)) = .mem (.tm u) (.tm w) := rfl
      rw [eu]
      have w'' := w'.ext u.k
      have xx := x''.ext u.k
      have xm := nice_mem u'.toTm' w''.toTm'
      have n5 := nice_ins (xm.dj xx.toTm' u'.toTm') (nice_ext n4 u.k)
      refine (W.unguard (n := 4) xx u' hul hβ3 hK (Or.inl rfl) xm n5 ?_).up (by omega) hβ3
      have n6 := nice_ins (nice_nmem u'.toTm' xx.toTm') (nice_ins xm n5)
      refine W.memSep (n := 1) hpd (ext_tk he3 u.k) w'' u' ((hul.trans hxγ).trans (lt_one3 _)) hβ3 hK (Or.inr (Or.inl rfl)) n6 ?_ ?_
      · exact W.memL u' (hul.trans hxγ) hβ3 hK (Or.inl rfl) (nice_ins (nice_mem u'.toTm' (G'.toTm'.ext u.k)) n6)
      · have n7 := nice_ins (nice_emb unF (κ := K3.o) HT_K (cons_tk u' (ext_tk he3 u.k))) n6
        refine W.or1 (n := 0) true (A := .mem (.tm u) (.tm x)) (B := .mem (.tm u) (.tm y)) (Or.inl (ep u).symm) hβ3 n7 ?_
        exact W.tautG (κ := K3.o) (.mem 0 2 : G 4) (cons_tk u' (ext_tk he3 u.k)) le_rfl hβ3 hK (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
          (nice_ins (nice_mem u'.toTm' xx.toTm') n7)
    · have n4 := nice_ins xq2.2 (nice_ins xq'.1 n3)
      refine W.all (n := 30) (a := y) (Or.inl rfl) hβ2 n4 fun u hu hul => ?_
      have u' := Tk.new (Θ ∪ x.k ∪ y.k) hu (hul.trans y'.lt)
      have hβ3 := ext_hu hβ2 u.k
      rw [emb_open]
      have eu : emb K3.o (.mem 0 1) (tE (Fin.cons u E4)) = .mem (.tm u) (.tm w) := rfl
      rw [eu]
      have w'' := w'.ext u.k
      have yy := y'.ext u.k
      have xm := nice_mem u'.toTm' w''.toTm'
      have n5 := nice_ins (xm.dj yy.toTm' u'.toTm') (nice_ext n4 u.k)
      refine (W.unguard (n := 4) yy u' hul hβ3 hK (Or.inl rfl) xm n5 ?_).up (by omega) hβ3
      have n6 := nice_ins (nice_nmem u'.toTm' yy.toTm') (nice_ins xm n5)
      refine W.memSep (n := 1) hpd (ext_tk he3 u.k) w'' u' ((hul.trans hyγ).trans (lt_one3 _)) hβ3 hK (Or.inr (Or.inl rfl)) n6 ?_ ?_
      · exact W.memL u' (hul.trans hyγ) hβ3 hK (Or.inl rfl) (nice_ins (nice_mem u'.toTm' (G'.toTm'.ext u.k)) n6)
      · have n7 := nice_ins (nice_emb unF (κ := K3.o) HT_K (cons_tk u' (ext_tk he3 u.k))) n6
        refine W.or1 (n := 0) false (A := .mem (.tm u) (.tm x)) (B := .mem (.tm u) (.tm y)) (Or.inl (ep u).symm) hβ3 n7 ?_
        exact W.tautG (κ := K3.o) (.mem 0 3 : G 4) (cons_tk u' (ext_tk he3 u.k)) le_rfl hβ3 hK (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
          (nice_ins (nice_mem u'.toTm' yy.toTm') n7)
    · refine W.all (n := 31) (a := w) (Or.inl rfl) hβ2 (nice_ins xq'.2 n3) fun u hu hul => ?_
      have u' := Tk.new (Θ ∪ x.k ∪ y.k) hu (hul.trans w'.lt)
      have hβ3 := ext_hu hβ2 u.k
      rw [emb_open]
      have eu : emb K3.o (.or (.mem 0 3) (.mem 0 2)) (tE (Fin.cons u E4)) = .or (.mem (.tm u) (.tm x)) (.mem (.tm u) (.tm y)) := by
        rw [emb_or]; rfl
      rw [eu]
      have xx := x''.ext u.k
      have yy := y'.ext u.k
      have xo : Nice (Θ ∪ x.k ∪ y.k ∪ u.k) (.or (.mem (.tm u) (.tm x)) (.mem (.tm u) (.tm y))) :=
        Nice.or_iff.2 ⟨nice_mem u'.toTm' xx.toTm', nice_mem u'.toTm' yy.toTm'⟩
      have n4 := nice_ins (xo.dj (w'.toTm'.ext u.k) u'.toTm') (nice_ext (nice_ins xq'.2 n3) u.k)
      have hD : DJ w u (.or (.mem (.tm u) (.tm x)) (.mem (.tm u) (.tm y))) =
          .or (.or (.nmem (.tm u) (.tm (.L γ))) (Fo.or (.mem (.tm u) (.tm x)) (.mem (.tm u) (.tm y))).neg) (.or (.mem (.tm u) (.tm x)) (.mem (.tm u) (.tm y))) := by
        show Fo.or ((emb K3.o (.and (.mem 0 1) unF) (upE (tE e3))).inst u 0).neg _ = _
        rw [emb_open]
        show Fo.or (.or _ (emb K3.o unF (tE (Fin.cons u e3))).neg) _ = _
        rw [ep]; rfl
      have xg : Nice (Θ ∪ x.k ∪ y.k ∪ u.k) (.or (.nmem (.tm u) (.tm (.L γ))) (Fo.or (.mem (.tm u) (.tm x)) (.mem (.tm u) (.tm y))).neg) :=
        Nice.or_iff.2 ⟨nice_nmem u'.toTm' (G'.toTm'.ext u.k), xo.neg⟩
      refine W.or (n := 29) (Or.inl hD.symm) hβ3 n4 ?_
      have n5 := nice_ins xg (nice_ins xo n4)
      refine W.or (n := 27) (Or.inl rfl) hβ3 n5 ?_
      have n6 := nice_ins (nice_nmem u'.toTm' (G'.toTm'.ext u.k)) (nice_ins xo.neg n5)
      refine (W.tautG (κ := K3.o) (.or (.mem 0 2) (.mem 0 3) : G 4) (cons_tk u' (ext_tk he3 u.k)) le_rfl hβ3 hK
        (Or.inr (Or.inr (Or.inr (Or.inl ?_)))) (Or.inr (Or.inl ?_)) n6).up (Nat.zero_le _) hβ3
      · rw [emb_or]; rfl
      · rw [emb_or]; rfl
end
end ROCF.ON
