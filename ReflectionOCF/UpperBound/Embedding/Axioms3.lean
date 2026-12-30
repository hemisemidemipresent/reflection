import ReflectionOCF.UpperBound.Embedding.Axioms2
import ReflectionOCF.UpperBound.Models.StrictReflection

/-!
# Derivations of the axioms (all `N ≥ 3`), part 3: the sentences, and the two reflection rules
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]
variable {β β' κ : T3} {n n' m m' : ℕ} {Θ Θ' : Set T3} {Γ Γ' : Set Fo} {A B : Fo}

theorem K_le_Kr (m : ℕ) : K3.o ≤ Kr m := by
  rw [Kr_eq]; exact l_le_em (pa K3.o m)
theorem raw_union {A : Fo} (h : A.wf ∧ A.cl 0) : Raw (insert A Γ) = Raw Γ ∪ {ON.mk A h} := by
  rw [raw_insert h, union_comm]; rfl

/-- **`Π_N`-reflection at `K`.** -/
theorem W.reflK {F : Fo} (hF : Nice Θ F) (hc : Cl false BB.N K3.o F) (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W bt n m Θ (insert F.neg Γ))
    (h2 : ∀ ρ, Mah3 ρ → ρ < K3.o → (∀ x ∈ Hu Θ, x < K3.o → x < ρ) → W bt n m (Θ ∪ {ρ}) (insert (F.rel ρ K3.o) Γ)) :
    W bt (n + 1) m Θ Γ := by
  refine ⟨hn, Upper.ruleRefl (S := sys3) (L := lang3) (π := sys3.K) (k := BB.N) (ν := fun _ => sys3.z) (Δ := {ON.mk F hF.1}) (a0 := ht bt n)
    (W.kk hn) (by rw [base_eq]; exact ht_mem (bt_mem _) _) ?_ (K_le_Kr m) (by rw [base_eq]; exact ht_mem (bt_mem _) _)
    (ht_succ _ (Nat.lt_succ_self n)) ?_ ?_⟩
  · refine ⟨sys3.mah_K, by rw [base_eq]; exact HT_K, finite_singleton _, ?_, Or.inl ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
    · rintro _ rfl; exact ⟨hc, by rw [base_eq]; exact hF.2⟩
    · intro i _ _
      have := sys3.K_z
      refine ⟨by rw [this]; exact empty_subset _, ?_, sys3.coh_z _⟩
      rw [this]; exact fun c hc => absurd hc id
  · rintro _ rfl
    have h := h1.der
    rw [raw_union hF.neg.1] at h; exact h
  · rintro ρ ⟨hρ, hρK, hcl, _⟩
    refine ⟨_, le_rfl, ?_⟩
    have h := h2 ρ hρ hρK fun x hx hxK => hcl ⟨(H3 T3.zero).mono subset_union_left hx, hxK⟩
    have hd := h.der
    rw [raw_union (h.nice _ (Or.inl rfl)).1] at hd
    rw [image_singleton]
    exact hd.op (Upper.Op.ext_ext_ge _ _ _)

/-- **Reflection at `Ω`.** -/
theorem W.reflO {C : Fo} (hC : Nice Θ C) (hc : Cl true 2 Om3.o C) (hn : ∀ A ∈ Γ, Nice Θ A) (h1 : W bt n m Θ (insert C Γ))
    (h2 : ∀ α, α < Om3.o → one3 < α → (∀ x ∈ C.k, x < Om3.o → x < α) →
      W bt n m (Θ ∪ {α}) (insert (C.rel α Om3.o).neg Γ)) : W bt (n + 1) m Θ Γ := by
  refine ⟨hn, Upper.ruleOm (S := sys3) (L := lang3) (C := ON.mk C hC.1) (a0 := ht bt n) (W.kk hn)
    (by rw [base_eq]; exact ht_mem (bt_mem _) _) hc (Om_lt_K.le.trans (K_le_Kr m)) (ht_succ _ (Nat.lt_succ_self n)) ?_ ?_⟩
  · have h := h1.der
    rw [raw_union hC.1] at h; exact h
  · rintro α ⟨h3, h4, h5⟩
    refine ⟨_, ht_succ _ (Nat.lt_succ_self n), ?_⟩
    have h := h2 α h3 h4 h5
    have hd := h.der
    rw [raw_union (h.nice _ (Or.inl rfl)).1] at hd
    exact hd.op (Upper.Op.ext_ext_ge _ _ _)

/-! ### The sentences -/

theorem emb_chi {k : ℕ} (e : Fin (k + 1) → RT) (φ : G 1) : emb κ (φ.ren fun _ => 0) (tE e) = emb κ φ (tE fun _ : Fin 1 => e 0) := by
  rw [emb_ren]; rfl

theorem emb_cz {k : ℕ} (z : RT) (e : Fin k → RT) (φ : G 1) :
    emb κ (φ.ren fun _ => 0) (tE (Fin.cons z e : Fin (k + 1) → RT)) = emb κ φ (tE fun _ : Fin 1 => z) := by
  rw [emb_ren]; rfl
/-- Levels are transitive. -/
theorem W.tr {l : T3} (hlK : l < K3.o) (hlm : l ∈ Hu Θ) (h : emb K3.o G.tr1 (tE fun _ => .L l) ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) :
    W bt 5 m Θ Γ := by
  set e : Fin 1 → RT := fun _ => .L l with hedef
  have he : ∀ i, Tk Θ (e i) := fun _ => tk_L hlm hlK
  refine W.all (n := 4) (a := .L l) (B := emb K3.o (.ball 0 (.mem 0 2)) (upE (tE e))) h (bt_mem _) hn fun x hx hxl => ?_
  have hxl : x.lv < l := hxl
  have x' := Tk.new Θ hx (hxl.trans hlK)
  rw [emb_open]
  have g := cons_tk x' (ext_tk he x.k)
  have n1 := nice_ins (nice_emb (.ball 0 (.mem 0 2)) HT_K g) (nice_ext hn x.k)
  refine W.all (n := 3) (a := x) (B := emb K3.o (.mem 0 2) (upE (tE (Fin.cons x e)))) (Or.inl rfl) (bt_mem _) n1 fun y hy hyl => ?_
  have y' := Tk.new (Θ ∪ x.k) hy (hyl.trans x'.lt)
  rw [emb_open]
  have g2 := cons_tk y' (ext_tk g y.k)
  have xm := nice_emb (.mem 0 2) (κ := K3.o) HT_K g2
  have n2 := nice_ins (xm.dj (x'.toTm'.ext y.k) y'.toTm') (nice_ext n1 y.k)
  refine (W.dropG (n := 1) (Or.inl rfl) (bt_mem _) n2 ?_).up (by omega) (bt_mem _)
  exact W.memL y' (hyl.trans hxl) (bt_mem _) K_bt (Or.inl rfl) (nice_ins xm n2)

/-- `∃ z (z closed, x ∈ z, y ∈ z)` -/
abbrev pairS : G 2 := G.pairS
theorem ax_pair (x y : ℕ) : Prv {Sn.mk pairS ![x, y]} := by
  refine ⟨43, 0, fun σ hσ => ?_⟩
  have n0 := im_nice hσ ({Sn.mk pairS ![x, y]} : Set Sn)
  let e : Fin 2 → RT := fun i => σ (![x, y] i)
  have he : ∀ i, Tk (Pm σ) (e i) := fun i => hσ.tk _
  have h0 : Fo.ex (.tm (.L K3.o)) (emb K3.o (.and (G.chi.ren fun _ => 0) (.and (.mem 1 0) (.mem 2 0))) (upE (tE e))) ∈
      eS σ '' ({Sn.mk pairS ![x, y]} : Set Sn) := ⟨_, rfl, by show emb K3.o pairS (tE e) = _; rw [pairS, G.pairS, emb_ex]⟩
  have hx := hσ.tk x
  have hy := hσ.tk y
  set l := lim (ns3 (σ x).lv (σ y).lv) with hl
  have hlK : l < K3.o := lim_cd K_cd (K_princ hx.lt hy.lt)
  have hlm : l ∈ Hu (Pm σ) := lim_mem (HT_ns.2 ⟨hx.toTm'.lv, hy.toTm'.lv⟩)
  have hxl : (σ x).lv < l := (le_ns3 _ _).trans_lt (lt_lim _)
  have hyl : (σ y).lv < l := (by rw [ns3_comm]; exact le_ns3 _ _ : (σ y).lv ≤ ns3 (σ x).lv (σ y).lv).trans_lt (lt_lim _)
  have z' := tk_L (Θ := Pm σ) hlm hlK
  have g := cons_tk z' he
  refine W.ex (n := 42) (a := .L K3.o) (.L l) trivial hlK h0 (bt_mem _) n0 z'.k (z'.lt.trans K_bt).le ?_
  rw [emb_open]
  have x1 := nice_emb (.and (G.chi.ren fun _ => 0) (.and (.mem 1 0) (.mem 2 0))) (κ := K3.o) HT_K g
  have x2 := Nice.and_iff.1 x1
  have x3 := Nice.and_iff.1 x2.2
  have n1 := nice_ins x1 n0
  refine W.and (n := 41) (Or.inl rfl) (bt_mem _) n1 ?_ (W.and (n := 40) (Or.inl rfl) (bt_mem _) (nice_ins x2.2 n1) ?_ ?_)
  · have n2 := nice_ins x2.1 n1
    exact (W.chi (lim_lm _) hlK hlm (bt_mem _) K_bt (e := fun _ => .L l) rfl (Or.inl (emb_cz _ _ _).symm) n2).up (by omega) (bt_mem _)
  · exact (W.memL hx hxl (bt_mem _) K_bt (Or.inl rfl) (nice_ins x3.1 (nice_ins x2.2 n1))).up (by omega) (bt_mem _)
  · exact (W.memL hy hyl (bt_mem _) K_bt (Or.inl rfl) (nice_ins x3.2 (nice_ins x2.2 n1))).up (by omega) (bt_mem _)

theorem om_tk : Tk Θ (.L Om3.o) := tk_L Om_mem Om_lt_K
/-- `c` is closed. -/
theorem ax_chi : Prv {Sn.mk G.chi ![0]} := by
  refine ⟨40, 0, fun σ hσ => ?_⟩
  exact W.chi (cd_lm Om_cd) Om_lt_K Om_mem (bt_mem _) K_bt (e := fun i => σ (![0] i)) hσ.om ⟨_, rfl, rfl⟩ (im_nice hσ _)
/-- `c` has a closed element. -/
theorem ax_om : Prv {Sn.mk (.bex 0 (G.chi.ren fun _ => 0) : G 1) ![0]} := by
  refine ⟨41, 0, fun σ hσ => ?_⟩
  have n0 := im_nice hσ ({Sn.mk (.bex 0 (G.chi.ren fun _ => 0) : G 1) ![0]} : Set Sn)
  let e : Fin 1 → RT := fun i => σ (![0] i)
  have he : ∀ i, Tk (Pm σ) (e i) := fun i => hσ.tk _
  have h0 : Fo.ex (.tm (.L Om3.o)) (emb K3.o (G.chi.ren fun _ => 0) (upE (tE e))) ∈
      eS σ '' ({Sn.mk (.bex 0 (G.chi.ren fun _ => 0) : G 1) ![0]} : Set Sn) := ⟨_, rfl, by
    show emb K3.o (.bex 0 (G.chi.ren fun _ => 0) : G 1) (tE e) = _; rw [emb_bex]; congr 1; exact congrArg At.tm hσ.om⟩
  have hl : lim T3.zero < Om3.o := lim_cd Om_cd (zero_lt_o _)
  have hlm : lim T3.zero ∈ Hu (Pm σ) := lim_mem HT_zero
  have z' := tk_L (Θ := Pm σ) hlm (hl.trans Om_lt_K)
  refine W.ex (n := 40) (a := .L Om3.o) (.L (lim T3.zero)) trivial hl h0 (bt_mem _) n0 z'.k (z'.lt.trans K_bt).le ?_
  rw [emb_open]
  refine W.chi (lim_lm _) (hl.trans Om_lt_K) hlm (bt_mem _) K_bt (e := fun _ => .L (lim T3.zero)) rfl (Or.inl (emb_cz _ _ _).symm)
    (nice_ins (nice_emb _ HT_K (cons_tk z' he)) n0)

/-- Separation for bounded formulas. -/
theorem ax_sep {k : ℕ} (ψ : G (k + 2)) (hψ : ψ.D0) (v : Fin (k + 1) → ℕ) : Prv {Sn.mk (.ex (.sB ψ)) v} := by
  refine ⟨21, 0, fun σ hσ => ?_⟩
  have n0 := im_nice hσ ({Sn.mk (.ex (.sB ψ)) v} : Set Sn)
  let e : Fin (k + 1) → RT := fun i => σ (v i)
  have he : ∀ i, Tk (Pm σ) (e i) := fun i => hσ.tk _
  have h0 : Fo.ex (.tm (.L K3.o)) (emb K3.o (.sB ψ) (upE (tE e))) ∈ eS σ '' ({Sn.mk (.ex (.sB ψ)) v} : Set Sn) :=
    ⟨_, rfl, by show emb K3.o (.ex (.sB ψ)) (tE e) = _; rw [emb_ex]⟩
  obtain ⟨γ, hγ, hγm, hγl⟩ := bound (Θ := Pm σ) (cd_lm K_cd) e (fun i => (he i).toTm') fun i => (he i).lt
  have y' := sepT_tk hψ he hγl hγm hγ
  refine W.ex (n := 20) (a := .L K3.o) _ y'.wf y'.lt h0 (bt_mem _) n0 y'.k (y'.lt.trans K_bt).le ?_
  rw [emb_open]
  exact W.sep hψ he hγl hγm hγ (bt_mem _) K_bt (Or.inl rfl) (nice_ins (nice_emb _ HT_K (cons_tk y' he)) n0)

/-- Quantifying over parameters in `c`. -/
theorem W.allP {N : ℕ} : ∀ (k : ℕ) (θ : G (k + 1)) (N : ℕ),
    (∀ (Θ : Set T3) (Γ : Set Fo) (e : Fin (k + 1) → RT), e (Fin.last k) = .L Om3.o → (∀ i, Tk Θ (e i)) →
      (∀ i : Fin k, (e i.castSucc).lv < Om3.o) → emb K3.o θ (tE e) ∈ Γ → (∀ A ∈ Γ, Nice Θ A) → W bt N 0 Θ Γ) →
    ∀ (Θ : Set T3) (Γ : Set Fo) (e : Fin 1 → RT), e 0 = .L Om3.o → emb K3.o (G.allP k θ) (tE e) ∈ Γ → (∀ A ∈ Γ, Nice Θ A) →
      W bt (N + k) 0 Θ Γ
  | 0, θ, N, h, Θ, Γ, e, he, hA, hn => h Θ Γ e he (fun i => by rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, he]; exact om_tk) (fun i => i.elim0) hA hn
  | k + 1, θ, N, h, Θ, Γ, e, he, hA, hn => by
    have := W.allP (N := N) k (.ball (Fin.last k) θ) (N + 1) (fun Θ Γ e he hk hl hA hn => ?_) Θ Γ e he hA hn
    · rwa [Nat.add_assoc, Nat.add_comm 1 k] at this
    · have hA : Fo.all (.tm (.L Om3.o)) (emb K3.o θ (upE (tE e))) ∈ Γ := by rw [← he]; exact hA
      refine W.all hA (bt_mem _) hn fun t ht hl' => ?_
      have hl' : t.lv < Om3.o := hl'
      have t' := Tk.new Θ ht (hl'.trans Om_lt_K)
      rw [emb_open]
      have g := cons_tk t' (ext_tk hk t.k)
      refine h _ _ (Fin.cons t e) ?_ g ?_ (Or.inl rfl) (nice_ins (nice_emb _ HT_K g) (nice_ext hn t.k))
      · rw [← Fin.succ_last, Fin.cons_succ]; exact he
      · intro i
        refine Fin.cases (by simpa using hl') (fun i => ?_) i
        rw [← Fin.succ_castSucc, Fin.cons_succ]; exact hl i

/-- Separation inside `c`. -/
theorem ax_sepc {k : ℕ} (ψ : G (k + 2)) (hψ : ψ.D0) : Prv {Sn.mk (G.allP (k + 1) (G.sepc ψ)) ![0]} := by
  refine ⟨21 + (k + 1), 0, fun σ hσ => ?_⟩
  refine W.allP (N := 0) (k + 1) (G.sepc ψ) 21 (fun Θ Γ e he hk hl hA hn => ?_) _ _ (fun i => σ (![0] i)) hσ.om ⟨_, rfl, rfl⟩ (im_nice hσ _)
  have hA : Fo.ex (.tm (.L Om3.o)) (emb K3.o ((G.sB ψ).ren (Fin.cons 0 (Fin.succ ∘ Fin.castSucc))) (upE (tE e))) ∈ Γ := by
    have h1 : emb K3.o (G.sepc ψ) (tE e) = _ := emb_bex _ _ _
    rw [h1, show tE e (Fin.last (k + 1)) = At.tm (.L Om3.o) from congrArg At.tm he] at hA; exact hA
  let e1 : Fin (k + 1) → RT := fun i => e i.castSucc
  have he1 : ∀ i, Tk Θ (e1 i) := fun i => hk _
  obtain ⟨γ, hγ, hγm, hγl⟩ := bound (Θ := Θ) (cd_lm Om_cd) e1 (fun i => (he1 i).toTm') fun i => hl i
  have y' := sepT_tk hψ he1 hγl hγm (hγ.trans Om_lt_K)
  refine W.ex (n := 20) (a := .L Om3.o) _ y'.wf hγ hA (bt_mem _) hn y'.k (y'.lt.trans K_bt).le ?_
  rw [emb_open]
  refine W.sep hψ he1 hγl hγm (hγ.trans Om_lt_K) (bt_mem _) K_bt (Or.inl ?_) (nice_ins (nice_emb _ HT_K (cons_tk y' hk)) hn)
  rw [emb_ren]; congr 1; funext i; refine Fin.cases rfl (fun i => ?_) i; simp [e1]

/-- A finite conjunction. -/
theorem W.andL {k N : ℕ} {e : Fin (k + 1) → RT} (he : ∀ i, Tk Θ (e i)) : ∀ (l : List (G (k + 1))),
    (∀ φ ∈ l, ∀ Γ' : Set Fo, emb K3.o φ (tE e) ∈ Γ' → (∀ A ∈ Γ', Nice Θ A) → W bt N m Θ Γ') →
    ∀ Γ : Set Fo, emb K3.o (G.andL l) (tE e) ∈ Γ → (∀ A ∈ Γ, Nice Θ A) → W bt (N + 2 + l.length) m Θ Γ
  | [], _, Γ, h, hn => by
    have h : emb K3.o (.or (.neg (.mem 0 0)) (.mem 0 0) : G (k + 1)) (tE e) ∈ Γ := by
      have e1 : emb K3.o (G.andL [] : G (k + 1)) (tE e) = emb K3.o (.or (.neg (.mem 0 0)) (.mem 0 0) : G (k + 1)) (tE e) := by
        simp only [G.andL, G.tt, G.ff, G.or, emb, Fo.neg]
      rwa [e1] at h
    rw [emb_or] at h
    have h1 := Nice.or_iff.1 (hn _ h)
    refine (W.or (n := 0) h (bt_mem _) hn ?_).up (by omega) (bt_mem _)
    exact W.tautG (.mem 0 0 : G (k + 1)) he le_rfl (bt_mem _) K_bt (Or.inr (Or.inl rfl)) (Or.inl rfl) (nice_ins h1.1 (nice_ins h1.2 hn))
  | φ :: l, H, Γ, h, hn => by
    have h : Fo.and (emb K3.o φ (tE e)) (emb K3.o (G.andL l) (tE e)) ∈ Γ := h
    have h1 := Nice.and_iff.1 (hn _ h)
    refine W.and (n := N + 2 + l.length) h (bt_mem _) hn ?_ ?_
    · exact (H φ (List.mem_cons_self) _ (Or.inl rfl) (nice_ins h1.1 hn)).up (by omega) (bt_mem _)
    · exact W.andL he l (fun ψ hψ => H ψ (List.mem_cons_of_mem _ hψ)) _ (Or.inl rfl) (nice_ins h1.2 hn)

theorem W.inZ {k : ℕ} {l : T3} {e : Fin k → RT} (hl : l ∈ Hu Θ) (hlK : l < K3.o) (he : ∀ i, Tk Θ (e i)) (h : ∀ i, (e i).lv < l)
    {Γ : Set Fo} (hA : emb K3.o G.inZ (tE (Fin.cons (.L l) e)) ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) : W bt (1 + 2 + k) m Θ Γ := by
  have := W.andL (N := 1) (m := m) (cons_tk (tk_L hl hlK) he) (List.ofFn fun i : Fin k => G.mem i.succ 0) (fun φ hφ Γ' h1 h2 => ?_) Γ hA hn
  · rwa [List.length_ofFn] at this
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hφ
    exact W.memL (he i) (h i) (bt_mem _) K_bt (by simpa [emb] using h1) h2

theorem e3_eq {k : ℕ} (e : Fin k → RT) (z : RT) (ψ : G (k + 3)) :
    emb K3.o (G.rl3 ψ) (tE (Fin.cons z e)) = .all (.tm z) (.ex (.tm z) (.all (.tm z) (emb K3.o ψ (upE (upE (upE (tE e))))))) := by
  have e1 : upE (upE (upE (tE (Fin.cons z e : Fin (k + 1) → RT)))) ∘ G.s3 = upE (upE (upE (tE e))) := by
    unfold G.s3; rw [upE_ren, upE_ren, upE_ren]; rfl
  simp only [G.rl3, emb, emb_bex, emb_ren, e1]
  rfl
theorem upE_l {k : ℕ} {e : Fin k → At} {γ : T3} (hγ : T3.zero < γ) (h : ∀ i, (e i).r.l < γ) : ∀ i, (upE e i).r.l < γ := by
  intro i
  refine Fin.cases hγ (fun i => ?_) i
  have := h i
  show ((e i).s).r.l < γ
  cases h1 : e i with
  | var j => exact hγ
  | tm a => rw [h1] at this; exact this
theorem emb_r0' {γ : T3} (hγ : T3.zero < γ) {k : ℕ} (φ : G k) (e : Fin k → At) (h0 : φ.D0) (h : ∀ i, (e i).r.l < γ) :
    (emb κ φ e).r.l < γ := by
  have : ∃ δ < γ, ∀ i, (e i).r.l ≤ δ := by
    clear h0 φ
    induction k with
    | zero => exact ⟨_, hγ, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨δ, h1, h2⟩ := ih (fun i => e i.succ) fun i => h _
      exact ⟨max (e 0).r.l δ, max_lt (h 0) h1, fun i => Fin.cases (le_max_left _ _) (fun i => (h2 i).trans (le_max_right _ _)) i⟩
  obtain ⟨δ, h1, h2⟩ := this
  exact (emb_r0 κ φ e h0 h2).trans_lt h1

theorem emb_rlz {ρ : T3} : ∀ {j k : ℕ} (φ : G j) (f : Fin j → Fin k) (z : Fin k) (e : Fin j → At) (e' : Fin k → At), (∀ i, e' (f i) = e i) →
    e' z = .tm (.L ρ) → (∀ i, e i ≠ .tm (.L κ)) → (emb κ φ e).rel ρ κ = emb κ (φ.rlz f z) e' := by
  have up : ∀ {j k : ℕ} {f : Fin j → Fin k} {z : Fin k} {e : Fin j → At} {e' : Fin k → At}, (∀ i, e' (f i) = e i) → e' z = .tm (.L ρ) → (∀ i, e i ≠ .tm (.L κ)) →
      (∀ i, upE e' ((Fin.cons 0 (Fin.succ ∘ f) : Fin (j + 1) → Fin (k + 1)) i) = upE e i) ∧ upE e' z.succ = .tm (.L ρ) ∧ ∀ i, upE e i ≠ .tm (.L κ) := by
    intro j k f z e e' h1 h2 h3
    refine ⟨fun i => ?_, by show (e' z).s = _; rw [h2]; rfl, fun i => ?_⟩
    · refine Fin.cases rfl (fun i => ?_) i
      show (e' (f i)).s = (e i).s; rw [h1]
    · refine Fin.cases (fun h => by cases h) (fun i => ?_) i
      show (e i).s ≠ _
      have := h3 i
      cases h4 : e i with
      | var _ => intro h; cases h
      | tm a => rw [h4] at this; exact this
  intro j k φ
  induction φ generalizing k with
  | mem i j => intro f z e e' h1 h2 h3; simp only [emb, G.rlz, Fo.rel, h1]
  | neg φ ih => intro f z e e' h1 h2 h3; simp only [emb, G.rlz, rel_negF, ih f z e e' h1 h2 h3]
  | and φ ψ ih1 ih2 => intro f z e e' h1 h2 h3; simp only [emb, G.rlz, Fo.rel, ih1 f z e e' h1 h2 h3, ih2 f z e e' h1 h2 h3]
  | all φ ih =>
    intro f z e e' h1 h2 h3
    obtain ⟨g1, g2, g3⟩ := up h1 h2 h3
    simp only [emb, G.rlz, Fo.rel, At.rel_pos, h2, ih _ _ _ _ g1 g2 g3]
  | ball i φ ih =>
    intro f z e e' h1 h2 h3
    obtain ⟨g1, g2, g3⟩ := up h1 h2 h3
    simp only [emb, G.rlz, Fo.rel, At.rel_ne (h3 i), h1, ih _ _ _ _ g1 g2 g3]
theorem cl_st {b : Bool} {j k : ℕ} {ψ : G k} (h : G.St b j ψ) : ∀ e : Fin k → At, (∀ i, (e i).r.l < K3.o) → Cl b j K3.o (emb K3.o ψ e) := by
  induction h with
  | z h0 => exact fun e he => (em_cd K_cd _).2 (emb_r0' (zero_lt_o _) _ _ h0 he)
  | a _ ih => exact fun e he => Or.inr (Or.inr ⟨K_cd, _, rfl, ih _ (upE_l (zero_lt_o _) he)⟩)
  | e _ ih => exact fun e he => Or.inr (Or.inr ⟨K_cd, _, emb_ex _ _, ih _ (upE_l (zero_lt_o _) he)⟩)

/-- **`Π_N`-reflection**, for strict `Π_N` formulas. -/
theorem ax_rfN {k : ℕ} (ψ : G k) (hψ : G.St true BB.N ψ) (v : Fin k → ℕ) : Prv {Sn.mk (.rfN ψ) v} := by
  refine ⟨40 + k + 20, 0, fun σ hσ => ?_⟩
  have n0 := im_nice hσ ({Sn.mk (.rfN ψ) v} : Set Sn)
  let e : Fin k → RT := fun i => σ (v i)
  have he : ∀ i, Tk (Pm σ) (e i) := fun i => hσ.tk _
  let E1 : G (k + 1) := .and (G.chi.ren fun _ => 0) (.and G.inZ (ψ.rlz Fin.succ 0))
  have h0 : Fo.or (emb K3.o ψ (tE e)).neg (.ex (.tm (.L K3.o)) (emb K3.o E1 (upE (tE e)))) ∈ eS σ '' ({Sn.mk (.rfN ψ) v} : Set Sn) :=
    ⟨_, rfl, by show emb K3.o (.rfN ψ) (tE e) = _; rw [G.rfN, emb_imp, emb_ex]⟩
  have h1 := Nice.or_iff.1 (n0 _ h0)
  refine W.or (n := 40 + k + 18) h0 (bt_mem _) n0 ?_
  have n1 := nice_ins h1.1 (nice_ins h1.2 n0)
  have hl : ∀ i, (tE e i).r.l < K3.o := fun i => by show (e i).r.l < _; rw [RT.r_l _ (he i).wf]; exact (he i).lt
  have hcl : Cl false BB.N K3.o (emb K3.o ψ (tE e)).neg := Cl_neg (b := true) (cl_st hψ _ hl)
  refine W.reflK (F := (emb K3.o ψ (tE e)).neg) (n := 40 + k + 17) h1.1 hcl n1 ?_ fun ρ hρ hρK hρΘ => ?_
  · rw [neg_negF]
    exact (W.tautG ψ he le_rfl (bt_mem _) K_bt (Or.inl rfl) (Or.inr (Or.inl rfl)) (nice_ins h1.1.of_neg n1)).up (Nat.zero_le _) (bt_mem _)
  · -- the witness `L_ρ`
    have hsub : Pm σ ⊆ Hu (Pm σ ∪ {ρ}) := subset_union_left.trans (Hu_sub _)
    have hρm : ρ ∈ Hu (Pm σ ∪ {ρ}) := Hu_sub _ (Or.inr rfl)
    have he' := ext_tk he {ρ}
    have z' := tk_L hρm hρK
    have g := cons_tk z' he'
    have hrel : (emb K3.o ψ (tE e)).neg.rel ρ K3.o = (emb K3.o (ψ.rlz Fin.succ 0) (tE (Fin.cons (.L ρ) e))).neg := by
      rw [rel_negF, emb_rlz ψ Fin.succ 0 (tE e) (tE (Fin.cons (.L ρ) e)) (fun i => by simp) (by simp) fun i => At.ne_of_lt (hl i)]
    rw [hrel]
    have xr := nice_emb (ψ.rlz Fin.succ 0) (κ := K3.o) HT_K g
    have n2 := nice_ins xr.neg (nice_ext n1 {ρ})
    refine W.ex (n := 40 + k + 16) (a := .L K3.o) (B := emb K3.o E1 (upE (tE e))) (.L ρ) trivial hρK (Or.inr (Or.inr (Or.inl rfl))) (bt_mem _) n2 z'.k
      (z'.lt.trans K_bt).le ?_
    rw [emb_open]
    have x1 := nice_emb E1 (κ := K3.o) HT_K g
    have x2 := Nice.and_iff.1 x1
    have x3 := Nice.and_iff.1 x2.2
    have n3 := nice_ins x1 n2
    refine W.and (n := 40 + k + 15) (Or.inl rfl) (bt_mem _) n3 ?_ (W.and (n := 40 + k + 14) (Or.inl rfl) (bt_mem _) (nice_ins x2.2 n3) ?_ ?_)
    · exact (W.chi (cd_lm (sys3.reg_cd (sys3.mah_reg hρ))) hρK hρm (bt_mem _) K_bt (e := fun _ => .L ρ) rfl (Or.inl (emb_cz _ _ _).symm)
        (nice_ins x2.1 n3)).up (by omega) (bt_mem _)
    · exact (W.inZ hρm hρK he' (fun i => hρΘ _ (he i).toTm'.lv (he i).lt) (Or.inl rfl) (nice_ins x3.1 (nice_ins x2.2 n3))).up (by omega) (bt_mem _)
    · exact (W.tautG (ψ.rlz Fin.succ 0) g le_rfl (bt_mem _) K_bt (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (nice_ins x3.2 (nice_ins x2.2 n3))).up
        (Nat.zero_le _) (bt_mem _)

theorem mem_andL_k {k : ℕ} {φ : G (k + 1)} {e : Fin (k + 1) → At} : ∀ {l : List (G (k + 1))}, φ ∈ l → (emb κ φ e).k ⊆ (emb κ (G.andL l) e).k
  | χ :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact subset_union_left
    · exact (mem_andL_k h).trans subset_union_right
theorem d0_andL {k : ℕ} : ∀ {l : List (G (k + 1))}, (∀ φ ∈ l, φ.D0) → (G.andL l).D0
  | [], _ => ⟨trivial, trivial⟩
  | φ :: l, h => ⟨h φ List.mem_cons_self, d0_andL fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩
theorem d0_cov {k : ℕ} {ψ : G (k + 2)} (h : ψ.D0) : (G.cov ψ).D0 := by
  refine ⟨h, d0_andL fun φ hφ => ?_⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hφ
  exact ⟨trivial, trivial⟩

/-- **`Π_2`-reflection in `c`**, for strict `Π_2` formulas with parameters in `c`. -/
theorem ax_rf2 {k : ℕ} (ψ : G (k + 2)) (hψ : ψ.D0) : Prv {Sn.mk (G.allP k (.rf2 ψ)) ![0]} := by
  refine ⟨30 + k + k, 0, fun σ hσ => ?_⟩
  refine W.allP (N := 0) k (G.rf2 ψ) (30 + k) (fun Θ Γ e he hk hl hA hn => ?_) _ _ (fun i => σ (![0] i)) hσ.om ⟨_, rfl, rfl⟩ (im_nice hσ _)
  let e1 : Fin k → RT := fun i => e i.castSucc
  have he1 : ∀ i, Tk Θ (e1 i) := fun i => hk _
  have heT : tE e (Fin.last k) = At.tm (.L Om3.o) := congrArg At.tm he
  let f : Fin (k + 1) → Fin (k + 2) := Fin.cons 0 (Fin.succ ∘ Fin.castSucc)
  let E1 : G (k + 2) := .and (G.tr1.ren fun _ => 0) (.and (G.inZ.ren f) ((G.rl2 ψ).ren f))
  have h0 : Fo.or (emb K3.o (.F2 ψ) (tE e)).neg (.ex (.tm (.L Om3.o)) (emb K3.o E1 (upE (tE e)))) ∈ Γ := by
    have : emb K3.o (G.rf2 ψ) (tE e) = Fo.or (emb K3.o (.F2 ψ) (tE e)).neg (.ex (.tm (.L Om3.o)) (emb K3.o E1 (upE (tE e)))) := by
      rw [G.rf2, emb_imp, emb_bex, heT]
    rw [← this]; exact hA
  have h1 := Nice.or_iff.1 (hn _ h0)
  refine W.or (n := k + 28) h0 (bt_mem _) hn ?_ |>.up (by omega) (bt_mem _)
  have n1 := nice_ins h1.1 (nice_ins h1.2 hn)
  let M := emb K3.o (G.cov ψ) (upE (upE (tE e1)))
  have eF : emb K3.o (.F2 ψ) (tE e) = .all (.tm (.L Om3.o)) (.ex (.tm (.L Om3.o)) M) := by
    have e2 : upE (upE (tE e)) ∘ Fin.castSucc = upE (upE (tE e1)) := by
      funext i
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
      show upE (upE (tE e)) i.castSucc.succ.succ = _
      simp [upE, e1]
    have e3 : upE (tE e) (Fin.last (k + 1)) = .tm (.L Om3.o) := by
      rw [← Fin.succ_last]; simp [upE, he, At.s]
    simp only [G.F2, emb, emb_bex, emb_ren, e2, e3]; rw [heT]
  have hM : M.r.l < Om3.o := by
    refine emb_r0' (zero_lt_o _) _ _ (d0_cov hψ) (upE_l (zero_lt_o _) (upE_l (zero_lt_o _) fun i => ?_))
    show (e1 i).r.l < _; rw [RT.r_l _ (he1 i).wf]; exact hl i
  have hcl : Cl true 2 Om3.o (emb K3.o (.F2 ψ) (tE e)) := by
    have hKc : Cd3 Om3.o := Om_cd
    refine Or.inr (Or.inr ⟨hKc, _, eF, Or.inr (Or.inr ⟨hKc, _, rfl, ?_⟩)⟩)
    exact (em_cd hKc _).2 hM
  have hpk : ∀ i, (e1 i).k ⊆ (emb K3.o (.F2 ψ) (tE e)).k := by
    intro i
    rw [eF]
    refine Subset.trans ?_ (subset_union_right.trans subset_union_right : M.k ⊆ _)
    refine Subset.trans ?_ (subset_union_right : _ ⊆ M.k)
    refine Subset.trans ?_ (mem_andL_k (φ := .imp (.mem i.succ.succ i.succ.succ) (.mem i.succ.succ i.succ.succ)) ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩))
    rw [emb_imp]
    refine Subset.trans ?_ (subset_union_right.trans' (subset_union_left))
    simp [emb, upE, At.s, At.k]
  refine W.reflO (C := emb K3.o (.F2 ψ) (tE e)) (n := k + 27) h1.1.of_neg hcl n1 ?_ fun α hα hα1 hαp => ?_
  · exact (W.tautG (.F2 ψ) hk le_rfl (bt_mem _) K_bt (Or.inl rfl) (Or.inr (Or.inl rfl)) (nice_ins h1.1.of_neg n1)).up (Nat.zero_le _) (bt_mem _)
  · have hαm : α ∈ Hu (Θ ∪ {α}) := Hu_sub _ (Or.inr rfl)
    have he' := ext_tk hk {α}
    have he1' := ext_tk he1 {α}
    have hαK := hα.trans Om_lt_K
    have z' := tk_L hαm hαK
    have g := cons_tk z' he'
    have g1 := cons_tk z' he1'
    have ef : ∀ φ : G (k + 1), emb K3.o (φ.ren f) (tE (Fin.cons (.L α) e)) = emb K3.o φ (tE (Fin.cons (.L α) e1)) := fun φ => by
      rw [emb_ren]; congr 1; funext i; refine Fin.cases rfl (fun i => ?_) i; simp [f, e1]
    have er : emb K3.o (G.rl2 ψ) (tE (Fin.cons (.L α) e1)) = .all (.tm (.L α)) (.ex (.tm (.L α)) M) := by
      have e1' : upE (upE (tE (Fin.cons (.L α) e1 : Fin (k + 1) → RT))) ∘ G.s2 = upE (upE (tE e1)) := by
        unfold G.s2; rw [upE_ren, upE_ren]; rfl
      simp only [G.rl2, emb, emb_bex, emb_ren, e1']; rfl
    have hrel : (emb K3.o (.F2 ψ) (tE e)).rel α Om3.o = emb K3.o (G.rl2 ψ) (tE (Fin.cons (.L α) e1)) := by
      rw [eF, er]; simp only [Fo.rel, At.rel_pos]; rw [rel_loF M hM]
    rw [hrel]
    have xr := nice_emb (.rl2 ψ) (κ := K3.o) HT_K g1
    have n2 := nice_ins xr.neg (nice_ext n1 {α})
    refine W.ex (n := k + 26) (a := .L Om3.o) (B := emb K3.o E1 (upE (tE e))) (.L α) trivial hα (Or.inr (Or.inr (Or.inl rfl))) (bt_mem _) n2 z'.k
      (z'.lt.trans K_bt).le ?_
    rw [emb_open]
    have x1 := nice_emb E1 (κ := K3.o) HT_K g
    have x2 := Nice.and_iff.1 x1
    have x3 := Nice.and_iff.1 x2.2
    have n3 := nice_ins x1 n2
    refine W.and (n := k + 25) (Or.inl rfl) (bt_mem _) n3 ?_ (W.and (n := k + 24) (Or.inl rfl) (bt_mem _) (nice_ins x2.2 n3) ?_ ?_)
    · exact (W.tr hαK hαm (Or.inl (emb_cz _ _ _).symm) (nice_ins x2.1 n3)).up (by omega) (bt_mem _)
    · refine (W.inZ hαm hαK he1' (fun i => ?_) (Or.inl (ef _).symm) (nice_ins x3.1 (nice_ins x2.2 n3))).up (by omega) (bt_mem _)
      rcases (RT.kl (e1 i)).1 with h2 | h2
      · rw [RT.r_l _ (he1 i).wf] at h2; rw [h2]; exact (zero_le' _).trans_lt hα1
      · rw [RT.r_l _ (he1 i).wf] at h2; exact hαp _ (hpk i h2) (hl i)
    · refine (W.tautG (.rl2 ψ) g1 le_rfl (bt_mem _) K_bt (Or.inl (ef _).symm) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (nice_ins x3.2 (nice_ins x2.2 n3))).up
        (Nat.zero_le _) (bt_mem _)
end
end ROCF.ON
