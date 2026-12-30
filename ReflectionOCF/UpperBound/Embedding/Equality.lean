import ReflectionOCF.UpperBound.Embedding.Derivations

/-!
# Equality in the ramified calculus, and the embedding of formulas (all `N ≥ 3`)
-/
namespace ROCF.ON
open Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
variable [BB]
variable {β β' : T3} {n n' m m' : ℕ} {Θ Θ' : Set T3} {Γ Γ' : Set Fo} {A B : Fo}

/-- `¬(a ⊆ b)`. -/
abbrev Ns (a b : RT) : Fo := .ex (.tm a) (.nmem (.var 0) (.tm b))
abbrev Sb (a b : RT) : Fo := .all (.tm a) (.mem (.var 0) (.tm b))
theorem nice_sb {a b : RT} (ha : Tm' Θ a) (hb : Tm' Θ b) : Nice Θ (Sb a b) := all_mem_nice ha hb
theorem nice_ns {a b : RT} (ha : Tm' Θ a) (hb : Tm' Θ b) : Nice Θ (Ns a b) := (nice_sb ha hb).neg
theorem nice_nmem {a b : RT} (ha : Tm' Θ a) (hb : Tm' Θ b) : Nice Θ (.nmem (.tm a) (.tm b)) := (nice_mem ha hb).neg
theorem neg_eqF (a b : RT) : (eqF a b).neg = .or (Ns a b) (Ns b a) := rfl

theorem W.half {a b x : RT} (ha : Tm' Θ a) (hb : Tm' Θ b) (hx : Tm' Θ x) (hal : a.lv < β) (hxl : x.lv < β) (hβ : β ∈ Hu Θ)
    (H : ∀ (Θ' : Set T3) (s t : RT), Tm' Θ' s → Tm' Θ' t → Tm' Θ' b → β ∈ Hu Θ' → s.lv < x.lv → t.lv < a.lv →
      W β n m Θ' {(eqF s t).neg, .nmem (.tm s) (.tm b), .mem (.tm t) (.tm b)})
    (h1 : Ns a x ∈ Γ) (h2 : Ns x b ∈ Γ) (h3 : Sb a b ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) : W β (n + 10) m Θ Γ := by
  refine W.all h3 hβ hn fun t ht hl => ?_
  have t' := Tm'.new Θ ht
  have a' := ha.ext t.k
  have b' := hb.ext t.k
  have x' := hx.ext t.k
  have hβ' := ext_hu hβ t.k
  have n1 := nice_ins ((nice_mem t' b').dj a' t') (nice_ext hn t.k)
  refine W.ex (n := n + 8) t ht hl (Or.inr h1) hβ' n1 t'.k (hl.trans hal).le ?_
  have n2 := nice_ins ((nice_nmem t' x').cj a' t') n1
  refine W.guard (n := n + 5) a'.wf a'.k t'.wf t'.k hal (hl.trans hal) hβ' (Or.inr (Or.inl rfl)) (Or.inl rfl) n2 (nice_mem t' b')
    (nice_nmem t' x') ?_
  have n3 := nice_ins (nice_mem t' b') (nice_ins (nice_nmem t' x') n2)
  refine W.nmem' (n := n + 4) (Or.inr (Or.inl rfl)) hβ' n3 fun s hs hsl => ?_
  have s' := Tm'.new (Θ ∪ t.k) hs
  have t'' := t'.ext s.k
  have b'' := b'.ext s.k
  have x'' := x'.ext s.k
  have hβ'' := ext_hu hβ' s.k
  have n4 := nice_ins ((nice_eq s' t'').neg.dj x'' s') (nice_ext n3 s.k)
  refine W.ex (n := n + 3) s hs hsl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))) hβ'' n4 s'.k (hsl.trans hxl).le ?_
  have n5 := nice_ins ((nice_nmem s' b'').cj x'' s') n4
  refine W.guard (n := n) x''.wf x''.k s'.wf s'.k hxl (hsl.trans hxl) hβ'' (Or.inr (Or.inl rfl)) (Or.inl rfl) n5
    (nice_eq s' t'').neg (nice_nmem s' b'') ?_
  refine (H _ s t s' t'' b'' hβ'' hsl hl).sub le_rfl hβ'' ?_ (nice_ins (nice_eq s' t'').neg (nice_ins (nice_nmem s' b'') n5))
  mm

theorem W.trans0 {d x y : RT} (hd : Tm' Θ d) (hx : Tm' Θ x) (hy : Tm' Θ y) (hdl : d.lv < β) (hxl : x.lv < β) (hyl : y.lv < β)
    (hβ : β ∈ Hu Θ)
    (H1 : ∀ (Θ' : Set T3) (s t : RT), Tm' Θ' s → Tm' Θ' t → Tm' Θ' y → β ∈ Hu Θ' → s.lv < x.lv → t.lv < d.lv →
      W β n m Θ' {(eqF s t).neg, .nmem (.tm s) (.tm y), .mem (.tm t) (.tm y)})
    (H2 : ∀ (Θ' : Set T3) (s t : RT), Tm' Θ' s → Tm' Θ' t → Tm' Θ' d → β ∈ Hu Θ' → s.lv < x.lv → t.lv < y.lv →
      W β n m Θ' {(eqF s t).neg, .nmem (.tm s) (.tm d), .mem (.tm t) (.tm d)})
    (h1 : (eqF d x).neg ∈ Γ) (h2 : (eqF x y).neg ∈ Γ) (h3 : eqF d y ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) :
    W β (n + 15) m Θ Γ := by
  refine W.or (n := n + 13) (A := Ns d x) (B := Ns x d) h1 hβ hn ?_
  have n1 := nice_ins (nice_ns hd hx) (nice_ins (nice_ns hx hd) hn)
  refine W.or (n := n + 11) (A := Ns x y) (B := Ns y x) (Or.inr (Or.inr h2)) hβ n1 ?_
  have n2 := nice_ins (nice_ns hx hy) (nice_ins (nice_ns hy hx) n1)
  refine W.and (n := n + 10) (A := Sb d y) (B := Sb y d) (Or.inr (Or.inr (Or.inr (Or.inr h3)))) hβ n2 ?_ ?_
  · exact W.half hd hy hx hdl hxl hβ H1 (by mi) (by mi) (by mi) (nice_ins (nice_sb hd hy) n2)
  · exact W.half hy hd hx hyl hxl hβ H2 (by mi) (by mi) (by mi) (nice_ins (nice_sb hy hd) n2)

/-- `x = y, x ∈ z ⊢ y ∈ z`, by induction on `|x| # |y| # |z|`. -/
theorem W.cong0 : ∀ (S : T3) {Θ : Set T3} {x y z : RT}, ns3 (ns3 x.lv y.lv) z.lv = S → Tm' Θ x → Tm' Θ y → Tm' Θ z →
    W (ns3 S one3) 20 m Θ {(eqF x y).neg, .nmem (.tm x) (.tm z), .mem (.tm y) (.tm z)} := by
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    rintro Θ x y z rfl hx hy hz
    set β := ns3 (ns3 (ns3 x.lv y.lv) z.lv) one3 with hβd
    have hβ : β ∈ Hu Θ := HT_ns.2 ⟨HT_ns.2 ⟨HT_ns.2 ⟨hx.lv, hy.lv⟩, hz.lv⟩, HT_one⟩
    have hxl : x.lv < β := ((le_ns3 _ _).trans (le_ns3 _ _)).trans_lt (lt_one3 _)
    have hyl : y.lv < β := ((by rw [ns3_comm]; exact le_ns3 _ _ : y.lv ≤ ns3 x.lv y.lv).trans (le_ns3 _ _)).trans_lt (lt_one3 _)
    have hzl : z.lv < β := (by rw [ns3_comm]; exact le_ns3 _ _ : z.lv ≤ ns3 (ns3 x.lv y.lv) z.lv).trans_lt (lt_one3 _)
    have n0 : ∀ A ∈ ({(eqF x y).neg, .nmem (.tm x) (.tm z), .mem (.tm y) (.tm z)} : Set Fo), Nice Θ A :=
      nice_ins (nice_eq hx hy).neg (nice_ins (nice_nmem hx hz) (nice_single (nice_mem hy hz)))
    refine W.nmem' (n := 19) (Or.inr (Or.inl rfl)) hβ n0 fun d hd hdl => ?_
    have d' := Tm'.new Θ hd
    have x' := hx.ext d.k
    have y' := hy.ext d.k
    have z' := hz.ext d.k
    have hβ' := ext_hu hβ d.k
    have n1 := nice_ins ((nice_eq d' x').neg.dj z' d') (nice_ext n0 d.k)
    refine W.mem' (a := y) (n := 18) d hd hdl (by mi) hβ' n1 d'.k (hdl.trans hzl).le ?_
    have n2 := nice_ins ((nice_eq d' y').cj z' d') n1
    refine W.guard (n := 15) z'.wf z'.k d'.wf d'.k hzl (hdl.trans hzl) hβ' (by mi) (Or.inl rfl) n2 (nice_eq d' x').neg
      (nice_eq d' y') ?_
    have n3 := nice_ins (nice_eq d' x').neg (nice_ins (nice_eq d' y') n2)
    refine W.trans0 (n := 0) d' x' y' (hdl.trans hzl) hxl hyl hβ' ?_ ?_ (by mi) (by mi) (by mi) n3
    · intro Θ' s t hs ht hy2 hβ2 hsl htl
      have h1 : ns3 (ns3 s.lv t.lv) y.lv < ns3 (ns3 x.lv y.lv) z.lv := by
        rw [ns3_assoc, ns3_assoc, ns3_comm t.lv]
        exact (ns3_lt_l hsl).trans (ns3_lt (ns3_lt (htl.trans hdl)))
      refine (ih _ h1 rfl hs ht hy2).weak (Hu_sub _) (Or.inl ?_) hβ2 le_rfl subset_rfl
        (nice_ins (nice_eq hs ht).neg (nice_ins (nice_nmem hs hy2) (nice_single (nice_mem ht hy2))))
      exact (one_le3 h1).trans_lt (lt_one3 _)
    · intro Θ' s t hs ht hy2 hβ2 hsl htl
      have h1 : ns3 (ns3 s.lv t.lv) d.lv < ns3 (ns3 x.lv y.lv) z.lv :=
        (ns3_lt hdl).trans (ns3_lt_l ((ns3_lt_l hsl).trans (ns3_lt htl)))
      refine (ih _ h1 rfl hs ht hy2).weak (Hu_sub _) (Or.inl ?_) hβ2 le_rfl subset_rfl
        (nice_ins (nice_eq hs ht).neg (nice_ins (nice_nmem hs hy2) (nice_single (nice_mem ht hy2))))
      exact (one_le3 h1).trans_lt (lt_one3 _)

/-! ### Uniform versions, for levels below `K` and height `≥ ω^β`, `β > K` -/

theorem K_princ {x y : T3} (hx : x < K3.o) (hy : y < K3.o) : ns3 x y < K3.o := sys3.reg_ns (sys3.mah_reg sys3.mah_K) hx hy
theorem one_lt_K : one3 < K3.o := sys3.reg_one (sys3.mah_reg sys3.mah_K)

/-- A term of level `< K` over `Θ`. -/
structure Tk (Θ : Set T3) (t : RT) : Prop extends Tm' Θ t where
  lt : t.lv < K3.o
theorem Tk.ext {t : RT} (h : Tk Θ t) (X : Set T3) : Tk (Θ ∪ X) t := ⟨h.toTm'.ext X, h.lt⟩

theorem W.eqR {a : RT} (ha : Tk Θ a) (hβ : β ∈ Hu Θ) (hK : K3.o < β) (h : eqF a a ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) :
    W β 0 m Θ Γ :=
  (W.refl _ rfl ha.toTm').weak (Hu_sub _) (Or.inl ((K_princ ha.lt one_lt_K).trans hK)) hβ le_rfl (singleton_subset_iff.2 h) hn
theorem W.cong {x y z : RT} (hx : Tk Θ x) (hy : Tk Θ y) (hz : Tk Θ z) (hβ : β ∈ Hu Θ) (hK : K3.o < β) (h1 : (eqF x y).neg ∈ Γ)
    (h2 : .nmem (.tm x) (.tm z) ∈ Γ) (h3 : .mem (.tm y) (.tm z) ∈ Γ) (hn : ∀ A ∈ Γ, Nice Θ A) : W β 0 m Θ Γ := by
  refine (W.cong0 _ rfl hx.toTm' hy.toTm' hz.toTm').weak (Hu_sub _)
    (Or.inl ((K_princ (K_princ (K_princ hx.lt hy.lt) hz.lt) one_lt_K).trans hK)) hβ le_rfl ?_ hn
  rintro A (rfl | rfl | rfl); exacts [h1, h2, h3]
theorem r_eq {a b : RT} (ha : a.wf) (hb : b.wf) : (eqF a b).r.l ≤ max a.lv b.lv := by
  simp only [eqF, Fo.r, At.r, max_l, sh_l, RT.r_l a ha, RT.r_l b hb]
  have h0 : ∀ x, (pa T3.zero 0).l ≤ x := fun x => zero_le' x
  refine max_le (max_le (le_max_left _ _) (max_le (h0 _) (le_max_right _ _))) (max_le (le_max_right _ _) (max_le (h0 _) (le_max_left _ _)))
theorem r_sb {a b : RT} (ha : a.wf) (hb : b.wf) : (Sb a b).r.l ≤ max a.lv b.lv := by
  simp only [Fo.r, At.r, max_l, sh_l, RT.r_l a ha, RT.r_l b hb]
  exact max_le (le_max_left _ _) (max_le (zero_le' _) (le_max_right _ _))
theorem W.symm {a b : RT} (ha : Tk Θ a) (hb : Tk Θ b) (hβ : β ∈ Hu Θ) (hK : K3.o < β) (h1 : (eqF a b).neg ∈ Γ) (h2 : eqF b a ∈ Γ)
    (hn : ∀ A ∈ Γ, Nice Θ A) : W β 3 m Θ Γ := by
  refine W.or (n := 1) (A := Ns a b) (B := Ns b a) h1 hβ hn ?_
  have n1 := nice_ins (nice_ns ha.toTm' hb.toTm') (nice_ins (nice_ns hb.toTm' ha.toTm') hn)
  refine W.and (n := 0) (A := Sb b a) (B := Sb a b) (by mi; exact Or.inr (Or.inr h2)) hβ n1 ?_ ?_
  · exact W.taut (A := Sb b a) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (nice_ins (nice_sb hb.toTm' ha.toTm') n1) hβ
      (((r_sb hb.wf ha.wf).trans_lt (max_lt hb.lt ha.lt)).trans hK)
  · exact W.taut (A := Sb a b) (Or.inl rfl) (Or.inr (Or.inl rfl)) (nice_ins (nice_sb ha.toTm' hb.toTm') n1) hβ
      (((r_sb ha.wf hb.wf).trans_lt (max_lt ha.lt hb.lt)).trans hK)
theorem lt_paK {A : Fo} (h : A.r.l < K3.o) : A.r < pa K3.o m := pa_lt.2 (Or.inl h)
/-- Replacing `¬(b = a)` by `¬(a = b)`. -/
theorem W.swap {a b : RT} (ha : Tk Θ a) (hb : Tk Θ b) (hβ : β ∈ Hu Θ) (hK : K3.o < β) (h1 : (eqF a b).neg ∈ Γ)
    (hn : ∀ A ∈ Γ, Nice Θ A) (h : W β n m Θ (insert (eqF b a).neg Γ)) : W β (n + 4) m Θ Γ := by
  have n1 := nice_ins (nice_eq hb.toTm' ha.toTm') hn
  refine W.cut (n := n + 3) (eqF b a) (lt_paK ((r_eq hb.wf ha.wf).trans_lt (max_lt hb.lt ha.lt))) hβ hn (h.up (by omega) hβ) ?_
  exact (W.symm ha hb hβ hK (Or.inr h1) (Or.inl rfl) n1).up (by omega) hβ
theorem W.useR {a : RT} (ha : Tk Θ a) (hβ : β ∈ Hu Θ) (hK : K3.o < β)
    (hn : ∀ A ∈ Γ, Nice Θ A) (h : W β n m Θ (insert (eqF a a).neg Γ)) : W β (n + 1) m Θ Γ :=
  W.cut (eqF a a) (lt_paK ((r_eq ha.wf ha.wf).trans_lt (max_lt ha.lt ha.lt))) hβ hn h
    ((W.eqR ha hβ hK (Or.inl rfl) (nice_ins (nice_eq ha.toTm' ha.toTm') hn)).up (Nat.zero_le _) hβ)
/-- The guard `t ε a` may be replaced by `t ∈ a`. -/
theorem W.unguard {a t : RT} {X : Fo} (ha : Tk Θ a) (ht : Tk Θ t) (hl : t.lv < a.lv) (hβ : β ∈ Hu Θ) (hK : K3.o < β)
    (h2 : DJ a t X ∈ Γ) (hX : Nice Θ X) (hn : ∀ A ∈ Γ, Nice Θ A)
    (h : W β n m Θ (insert (.nmem (.tm t) (.tm a)) (insert X Γ))) : W β (n + 9) m Θ Γ := by
  have nm := nice_mem ht.toTm' ha.toTm'
  have hr : (Fo.mem (.tm t) (.tm a)).r.l < K3.o := by
    simp only [Fo.r, At.r, max_l, sh_l, RT.r_l a ha.wf, RT.r_l t ht.wf]; exact max_lt ht.lt ha.lt
  have key : ∀ (Γ1 : Set Fo), DJ a t X ∈ Γ1 → .mem (.tm t) (.tm a) ∈ Γ1 → (∀ A ∈ Γ1, Nice Θ A) → W β 5 m Θ Γ1 := by
    intro Γ1 h1 h2 hn
    have neq := nice_eq ht.toTm' ht.toTm'
    cases a with
    | L α =>
      refine W.mem' (n := 4) t ht.wf hl h2 hβ hn ht.k (ht.lt.trans hK).le ?_
      exact (W.eqR ht hβ hK (Or.inl rfl) (nice_ins neq hn)).up (Nat.zero_le _) hβ
    | sep α φ =>
      have h1 : Fo.or (φ.inst t 0).neg X ∈ Γ1 := h1
      have n0 := Nice.or_iff.1 (hn _ h1)
      refine W.or (n := 3) h1 hβ hn ?_
      have n1 := nice_ins n0.1 (nice_ins n0.2 hn)
      refine W.mem' (n := 2) t ht.wf hl (Or.inr (Or.inr h2)) hβ n1 ht.k (ht.lt.trans hK).le ?_
      have n2 := nice_ins (neq.cj ha.toTm' ht.toTm') n1
      refine W.and (n := 1) (A := φ.inst t 0) (B := eqF t t) (Or.inl rfl) hβ n2 ?_ ?_
      · exact W.taut (A := φ.inst t 0) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (nice_ins n0.1.of_neg n2) hβ
          (inst_l ((sep_l ha.wf).trans_lt (ha.lt.trans hK)) ht.wf (ht.lt.trans hK) 0)
      · exact (W.eqR ht hβ hK (Or.inl rfl) (nice_ins neq n2)).up (Nat.zero_le _) hβ
  -- first add `X`
  have k2 : W β (n + 5) m Θ (insert (.mem (.tm t) (.tm a)) (insert X Γ)) :=
    (key (insert (.mem (.tm t) (.tm a)) (insert X Γ)) (Or.inr (Or.inr h2)) (Or.inl rfl) (nice_ins nm (nice_ins hX hn))).up (by omega) hβ
  have k3 : W β (n + 6) m Θ (insert X Γ) := W.cut _ (lt_paK hr) hβ (nice_ins hX hn) (h.up (by omega) hβ) k2
  cases a with
  | L α =>
    have h2 : X ∈ Γ := h2
    rw [insert_eq_of_mem h2] at k3
    exact k3.up (by omega) hβ
  | sep α φ =>
    exact (W.or1 false (A := (φ.inst t 0).neg) (B := X) h2 hβ hn k3).up (by omega) hβ

/-! ## Embedding formulas -/

def At.s : At → At
  | .var i => .var (i + 1)
  | .tm a => .tm a
/-- The environment under a quantifier. -/
def upE {n : ℕ} (e : Fin n → At) : Fin (n + 1) → At := Fin.cons (.var 0) (At.s ∘ e)
/-- The formula `φ` with unbounded quantifiers over `L_κ`. -/
def emb (κ : T3) : {n : ℕ} → G n → (Fin n → At) → Fo
  | _, .mem i j, e => .mem (e i) (e j)
  | _, .neg φ, e => (emb κ φ e).neg
  | _, .and φ ψ, e => .and (emb κ φ e) (emb κ ψ e)
  | _, .all φ, e => .all (.tm (.L κ)) (emb κ φ (upE e))
  | _, .ball i φ, e => .all (e i) (emb κ φ (upE e))
theorem At.inst_s (c : RT) (d : ℕ) (a : At) : (a.s).inst (d + 1) c = (a.inst d c).s := by
  cases a with
  | tm a => rfl
  | var i =>
    simp only [At.s, At.inst]
    split_ifs <;> first | rfl | omega | (simp only [At.s]; congr 1; omega)
theorem upE_inst (c : RT) (d : ℕ) {n : ℕ} (e : Fin n → At) :
    (fun i => (upE e i).inst (d + 1) c) = upE fun i => (e i).inst d c := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [upE, At.inst]
  · simp [upE, At.inst_s]
theorem emb_inst (κ : T3) (c : RT) : ∀ {n : ℕ} (φ : G n) (e : Fin n → At) (d : ℕ),
    (emb κ φ e).inst c d = emb κ φ fun i => (e i).inst d c
  | _, .mem i j, e, d => rfl
  | _, .neg φ, e, d => by simp only [emb, neg_inst, emb_inst κ c φ]
  | _, .and φ ψ, e, d => by simp only [emb, Fo.inst, emb_inst κ c φ, emb_inst κ c ψ]
  | _, .all φ, e, d => by simp only [emb, Fo.inst, emb_inst κ c φ, upE_inst]; rfl
  | _, .ball i φ, e, d => by simp only [emb, Fo.inst, emb_inst κ c φ, upE_inst]
/-- Closed environments. -/
abbrev tE {n : ℕ} (e : Fin n → RT) : Fin n → At := fun i => .tm (e i)
theorem emb_open (κ : T3) (c : RT) {n : ℕ} (φ : G (n + 1)) (e : Fin n → RT) :
    (emb κ φ (upE (tE e))).inst c 0 = emb κ φ (tE (Fin.cons c e : Fin (n + 1) → RT)) := by
  rw [emb_inst]; congr 1; funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [upE, At.inst]
  · simp [upE, At.s, At.inst]
theorem emb_wf (κ : T3) : ∀ {n : ℕ} (φ : G n) (e : Fin n → At), (∀ i, (e i).wf) → (emb κ φ e).wf := by
  have u : ∀ {n : ℕ} {e : Fin n → At}, (∀ i, (e i).wf) → ∀ i, (upE e i).wf := by
    intro n e h i
    refine Fin.cases trivial (fun i => ?_) i
    have := h i
    show ((e i).s).wf
    cases h1 : e i with
    | var j => trivial
    | tm a => rw [h1] at this; exact this
  intro n φ
  induction φ with
  | mem i j => exact fun e h => ⟨h i, h j⟩
  | neg φ ih => exact fun e h => (neg_wf _).2 (ih e h)
  | and φ ψ h1 h2 => exact fun e h => ⟨h1 e h, h2 e h⟩
  | all φ ih => exact fun e h => ⟨trivial, ih _ (u h)⟩
  | ball i φ ih => exact fun e h => ⟨h i, ih _ (u h)⟩
theorem emb_cl (κ : T3) : ∀ {n : ℕ} (φ : G n) (e : Fin n → At) (d : ℕ), (∀ i, (e i).cl d) → (emb κ φ e).cl d := by
  have u : ∀ {n : ℕ} {e : Fin n → At} {d : ℕ}, (∀ i, (e i).cl d) → ∀ i, (upE e i).cl (d + 1) := by
    intro n e d h i
    refine Fin.cases (Nat.succ_pos d) (fun i => ?_) i
    have := h i
    show ((e i).s).cl (d + 1)
    cases h1 : e i with
    | var j => rw [h1] at this; exact Nat.succ_lt_succ this
    | tm a => trivial
  intro n φ
  induction φ with
  | mem i j => exact fun e d h => ⟨h i, h j⟩
  | neg φ ih => exact fun e d h => (neg_cl _ _).2 (ih e d h)
  | and φ ψ h1 h2 => exact fun e d h => ⟨h1 e d h, h2 e d h⟩
  | all φ ih => exact fun e d h => ⟨trivial, ih _ _ (u h)⟩
  | ball i φ ih => exact fun e d h => ⟨h i, ih _ _ (u h)⟩
theorem upE_k {n : ℕ} {e : Fin n → At} {X : Set T3} (h : ∀ i, (e i).k ⊆ X) : ∀ i, (upE e i).k ⊆ X := by
  intro i
  refine Fin.cases (empty_subset _) (fun i => ?_) i
  have := h i
  show ((e i).s).k ⊆ X
  cases h1 : e i with
  | var j => exact empty_subset _
  | tm a => rw [h1] at this; exact this
theorem emb_k (κ : T3) {X : Set T3} (hκ : κ ∈ X) : ∀ {n : ℕ} (φ : G n) (e : Fin n → At), (∀ i, (e i).k ⊆ X) → (emb κ φ e).k ⊆ X := by
  intro n φ
  induction φ with
  | mem i j => exact fun e h => union_subset (h i) (h j)
  | neg φ ih => intro e h; simp only [emb, neg_k]; exact ih e h
  | and φ ψ h1 h2 => exact fun e h => union_subset (h1 e h) (h2 e h)
  | all φ ih => exact fun e h => union_subset (by rintro x ⟨rfl, _⟩; exact hκ) (ih _ (upE_k h))
  | ball i φ ih => exact fun e h => union_subset (h i) (ih _ (upE_k h))
/-- Bounded formulas do not mention `κ`. -/
theorem emb_k0 (κ : T3) {X : Set T3} : ∀ {n : ℕ} (φ : G n) (e : Fin n → At), φ.D0 → (∀ i, (e i).k ⊆ X) → (emb κ φ e).k ⊆ X := by
  intro n φ
  induction φ with
  | mem i j => exact fun e _ h => union_subset (h i) (h j)
  | neg φ ih => intro e h0 h; simp only [emb, neg_k]; exact ih e h0 h
  | and φ ψ h1 h2 => exact fun e h0 h => union_subset (h1 e h0.1 h) (h2 e h0.2 h)
  | all φ ih => exact fun e h0 h => absurd h0 id
  | ball i φ ih => exact fun e h0 h => union_subset (h i) (ih _ h0 (upE_k h))
theorem upE_r {n : ℕ} {e : Fin n → At} {γ : T3} (h : ∀ i, (e i).r.l ≤ γ) : ∀ i, (upE e i).r.l ≤ γ := by
  intro i
  refine Fin.cases (zero_le' _) (fun i => ?_) i
  have := h i
  show ((e i).s).r.l ≤ γ
  cases h1 : e i with
  | var j => exact zero_le' _
  | tm a => rw [h1] at this; exact this
theorem emb_r0 (κ : T3) {γ : T3} : ∀ {n : ℕ} (φ : G n) (e : Fin n → At), φ.D0 → (∀ i, (e i).r.l ≤ γ) → (emb κ φ e).r.l ≤ γ := by
  intro n φ
  induction φ with
  | mem i j => intro e _ h; simp only [emb, Fo.r, max_l, sh_l]; exact max_le (h i) (h j)
  | neg φ ih => intro e h0 h; simp only [emb, neg_r]; exact ih e h0 h
  | and φ ψ h1 h2 => intro e h0 h; simp only [emb, Fo.r, max_l, sh_l]; exact max_le (h1 e h0.1 h) (h2 e h0.2 h)
  | all φ ih => exact fun e h0 h => absurd h0 id
  | ball i φ ih => intro e h0 h; simp only [emb, Fo.r, max_l, sh_l]; exact max_le (h i) (ih _ h0 (upE_r h))
theorem emb_rl (κ : T3) {γ : T3} (hκ : κ ≤ γ) : ∀ {n : ℕ} (φ : G n) (e : Fin n → At), (∀ i, (e i).r.l ≤ γ) → (emb κ φ e).r.l ≤ γ := by
  intro n φ
  induction φ with
  | mem i j => intro e h; simp only [emb, Fo.r, max_l, sh_l]; exact max_le (h i) (h j)
  | neg φ ih => intro e h; simp only [emb, neg_r]; exact ih e h
  | and φ ψ h1 h2 => intro e h; simp only [emb, Fo.r, max_l, sh_l]; exact max_le (h1 e h) (h2 e h)
  | all φ ih => intro e h; simp only [emb, Fo.r, max_l, sh_l]; exact max_le hκ (ih _ (upE_r h))
  | ball i φ ih => intro e h; simp only [emb, Fo.r, max_l, sh_l]; exact max_le (h i) (ih _ (upE_r h))
/-- A finite bound for the rank over `K`. -/
def rb : {n : ℕ} → G n → ℕ
  | _, .mem _ _ => 0
  | _, .neg φ => rb φ
  | _, .and φ ψ => max (rb φ) (rb ψ) + 1
  | _, .all φ => rb φ + 2
  | _, .ball _ φ => rb φ + 2
theorem pa_mono {γ : T3} {a b : ℕ} (h : a ≤ b) : pa γ a ≤ pa γ b := pa_le.2 (Or.inr ⟨rfl, h⟩)
theorem emb_r {γ : T3} (hγ : T3.zero < γ) : ∀ {n : ℕ} (φ : G n) (e : Fin n → At), (∀ i, (e i).r.l < γ) → (emb γ φ e).r ≤ pa γ (rb φ) := by
  have lo : ∀ {a : Pa} {k j : ℕ}, a.l < γ → sh a k ≤ pa γ j := fun h => (lvl_lt (q := pa γ _) h _).le
  have u : ∀ {n : ℕ} {e : Fin n → At}, (∀ i, (e i).r.l < γ) → ∀ i, (upE e i).r.l < γ := by
    intro n e h i
    refine Fin.cases hγ (fun i => ?_) i
    have := h i
    show ((e i).s).r.l < γ
    cases h1 : e i with
    | var j => exact hγ
    | tm a => rw [h1] at this; exact this
  intro n φ
  induction φ with
  | mem i j => intro e h; exact max_le (lo (h i)) (lo (h j))
  | neg φ ih => intro e h; simp only [emb, neg_r]; exact ih e h
  | and φ ψ h1 h2 =>
    intro e h
    show sh (max _ _) 1 ≤ sh (pa γ _) 1
    exact (sh_le 1).2 (max_le ((h1 e h).trans (pa_mono (le_max_left _ _))) ((h2 e h).trans (pa_mono (le_max_right _ _))))
  | @all n φ ih =>
    intro e h
    show sh (max _ _) 2 ≤ sh (pa γ _) 2
    exact (sh_le 2).2 (max_le (pa_mono (Nat.zero_le _)) (ih _ (u h)))
  | ball i φ ih =>
    intro e h
    show sh (max _ _) 2 ≤ sh (pa γ _) 2
    exact (sh_le 2).2 (max_le (lo (k := 0) (h i)) (ih _ (u h)))
end
end ROCF.ON
