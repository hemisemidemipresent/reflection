import ReflectionOCF.LowerBound.Terms.Legality2

/-!
# Sequences of degrees as terms, and the definition of legal terms inside `V_ω`
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt

section
variable {k : ℕ}
/-- Finite disjunctions and conjunctions. -/
theorem Dr.exN {R : ℕ → Lb.Hf → (Fin k → Tt) → Prop} : ∀ n, (∀ i, Dr k (R i)) → Dr k fun s v => ∃ i, i < n ∧ R i s v
  | 0, _ => Dr.fa.cg fun s v => by simp
  | n + 1, h => ((Dr.exN n h).or (h n)).cg fun s v =>
      ⟨fun h => h.elim (fun ⟨i, h1, h2⟩ => ⟨i, by omega, h2⟩) fun h => ⟨n, by omega, h⟩, fun ⟨i, h1, h2⟩ => (Nat.lt_succ_iff_lt_or_eq.1 h1).imp (fun h => ⟨i, h, h2⟩) fun h => by subst h; exact h2⟩
theorem Dr.alN {R : ℕ → Lb.Hf → (Fin k → Tt) → Prop} (n : ℕ) (h : ∀ i, Dr k (R i)) : Dr k fun s v => ∀ i, i < n → R i s v :=
  (Dr.exN n fun i => (h i).not).not.cg fun s v => by push_neg; exact Iff.rfl
theorem Dr.if (p : Prop) {R S : Lb.Hf → (Fin k → Tt) → Prop} (h1 : p → Dr k R) (h2 : ¬ p → Dr k S) : Dr k fun s v => (p → R s v) ∧ (¬ p → S s v) := by
  by_cases h : p
  exacts [(h1 h).cg fun s v => by simp [h], (h2 h).cg fun s v => by simp [h]]
end

/-! ## Sequences -/
/-- `ζ` lists `ν_2, …, ν_{n+1}`, and `d` is their code. -/
def SqR : ℕ → Tt → Tt → Prop
  | 0, ζ, d => ζ = oo ∧ d = oo
  | n + 1, ζ, d => ∃ ζ' ξ, ζ = cons ζ' ξ ∧ ((ξ = oo ∧ SqR n ζ' d) ∨ (¬ ξ = oo ∧ ∃ d' z r l, SqR n ζ' d' ∧ TcR ξ z ∧ r = rpT (n + 2) ∧ l = labT r z ∧ InsR l d' d))
theorem dc_sq : ∀ n, Dc 2 fun v => SqR n (v 0) (v 1)
  | 0 => by simp only [SqR]; dr []
  | n + 1 => by
    have ih := dc_sq n
    simp only [SqR]
    repeat' first | exact Dr.con _ _ | exact Dr.labT _ _ _ | exact Dc.s2 (R := SqR n) ih _ _ | dt dc_tc | dt dc_ins | dr1
def sqT : ℕ → Tt → ℕ → Tt
  | n + 1, cons ζ ξ, i => if i = n + 2 then ξ else sqT n ζ i
  | _, _, _ => oo
theorem dc_sqT : ∀ n i, Dc 2 fun v => v 1 = sqT n (v 0) i
  | 0, i => (Dr.oo 1).cg fun s v => by simp [sqT]
  | n + 1, i => by
    have ih := dc_sqT n i
    refine (show Dc 2 fun v => (∃ ζ ξ, v 0 = cons ζ ξ ∧ ((i = n + 2 → v 1 = ξ) ∧ (¬ i = n + 2 → v 1 = sqT n ζ i))) ∨ ((∀ ζ ξ, ¬ v 0 = cons ζ ξ) ∧ v 1 = oo) from ?_).cg fun s v => ?_
    · refine Dr.or (Dr.ex (Dr.ex (Dr.and ?_ (Dr.if _ (fun _ => ?_) fun _ => ?_)))) (Dr.and (Dr.all (Dr.all (Dr.not ?_))) ?_)
      · dr1
      · exact Dr.eq _ _
      · exact Dc.s2 (R := fun a b => b = sqT n a i) ih _ _
      · dr1
      · dr1
    · generalize v 0 = a; generalize v 1 = b
      cases a with
      | cons ζ ξ =>
        simp only [sqT, cons.injEq, not_and, forall_eq_apply_imp_iff, forall_eq, not_true_eq_false, false_and, or_false]
        constructor
        · rintro (⟨ζ', ξ', ⟨rfl, rfl⟩, h1, h2⟩ | ⟨h, _⟩)
          · split_ifs with h; exacts [h1 h, h2 h]
          · exact absurd rfl (h ζ ξ rfl)
        · intro h; left; refine ⟨ζ, ξ, ⟨rfl, rfl⟩, fun h1 => by rwa [if_pos h1] at h, fun h1 => by rwa [if_neg h1] at h⟩
      | _ => simp [sqT]
theorem sqT_out : ∀ {n : ℕ} {ζ : Tt} {i : ℕ}, ¬ (2 ≤ i ∧ i < n + 2) → sqT n ζ i = oo
  | 0, ζ, i, h => by cases ζ <;> rfl
  | n + 1, ζ, i, h => by
    cases ζ with
    | cons ζ ξ => rw [sqT, if_neg (by omega)]; exact sqT_out (by omega)
    | _ => rfl

variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}
theorem sqv_congr {ν μ : ℕ → Deg} : ∀ {n : ℕ}, (∀ i, i < n + 2 → ν i = μ i) → sqv B.K ν n = sqv B.K μ n
  | 0, _ => rfl
  | n + 1, h => by rw [sqv, sqv, sqv_congr (n := n) fun i hi => h i (by omega), h (n + 2) (by omega)]
theorem sq_cf {e : Tt} : ∀ {n : ℕ} {ζ d : Tt}, SqR n ζ d → (CfR ζ e ↔ ∃ i, CfR (sqT n ζ i) e)
  | 0, ζ, d, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun h => absurd h cfR_oo, fun ⟨i, h⟩ => absurd h cfR_oo⟩
  | n + 1, ζ, d, h => by
    obtain ⟨ζ', ξ, rfl, h⟩ := h
    have ih : CfR ζ' e ↔ ∃ i, CfR (sqT n ζ' i) e := by
      rcases h with ⟨_, h⟩ | ⟨_, d', _, _, _, h, _⟩
      exacts [sq_cf h, sq_cf h]
    rw [cfR_cons, ih]
    constructor
    · rintro (⟨i, h1⟩ | h1)
      · refine ⟨i, ?_⟩
        have : i ≠ n + 2 := by rintro rfl; rw [sqT_out (by omega)] at h1; exact cfR_oo h1
        rwa [sqT, if_neg this]
      · exact ⟨n + 2, by rwa [sqT, if_pos rfl]⟩
    · rintro ⟨i, h1⟩
      rw [sqT] at h1; split_ifs at h1
      exacts [Or.inr h1, Or.inl ⟨i, h1⟩]
theorem sh_nil {ξ : Tt} (h : Sh ξ) : dgv B ξ = .nil ↔ ξ = oo := by cases h <;> simp [dgv]
theorem sq_back : ∀ {n : ℕ} {ζ d : Tt}, SqR n ζ d → Lg B β d → d.isO ∧ (∀ e, CfR ζ e → e.isO ∧ Lg B β e) ∧ (∀ i, Sh (sqT n ζ i)) ∧ ev B d = sqv B.K (fun i => dgv B (sqT n ζ i)) n
  | 0, ζ, d, h, _ => by obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, fun e h => absurd h cfR_oo, fun i => .oo, rfl⟩
  | n + 1, ζ, d, h, hd => by
    obtain ⟨ζ', ξ, rfl, h⟩ := h
    have e1 : ∀ i, i < n + 2 → dgv B (sqT (n + 1) (cons ζ' ξ) i) = dgv B (sqT n ζ' i) := fun i hi => by rw [sqT, if_neg (by omega)]
    have e2 : sqT (n + 1) (cons ζ' ξ) (n + 2) = ξ := by rw [sqT, if_pos rfl]
    rcases h with ⟨rfl, h⟩ | ⟨h0, d', z, _, _, h, h1, rfl, rfl, h2⟩
    · obtain ⟨g1, g2, g3, g4⟩ := sq_back h hd
      refine ⟨g1, fun e he => (cfR_cons.1 he).elim (g2 e) fun h => absurd h cfR_oo, fun i => ?_, ?_⟩
      · rw [sqT]; split_ifs; exacts [.oo, g3 i]
      · rw [sqv, e2, sqv_congr e1, ← g4, if_pos (show dgv B oo = .nil from rfl), nadd_zero]
    · obtain ⟨j1, j2, j3, j4⟩ := ins_back h2 hd
      obtain ⟨g1, g2, g3, g4⟩ := sq_back h j3
      obtain ⟨c1, c2, c3⟩ := labT_back j2
      obtain ⟨t1, t2, t3⟩ := tcR_back h1 c2
      refine ⟨(ins_O h2).2, fun e he => (cfR_cons.1 he).elim (g2 e) (t3 e), fun i => ?_, ?_⟩
      · rw [sqT]; split_ifs; exacts [tcR_sh h1, g3 i]
      · rw [sqv, e2, sqv_congr e1, ← g4, if_neg (fun h => h0 ((sh_nil (tcR_sh h1)).1 h)), j4, (labT_ok c1 c2 c3).2.2, t2, nadd_comm]
theorem sq_ex {x : ℕ → Tt} (hx : ∀ i, Dt B β (x i)) : ∀ n, ∃ ζ d, SqR n ζ d ∧ Lg B β d ∧ ∀ i, 2 ≤ i → i < n + 2 → sqT n ζ i = x i
  | 0 => ⟨oo, oo, ⟨rfl, rfl⟩, trivial, fun i h h' => by omega⟩
  | n + 1 => by
    obtain ⟨ζ, d, h1, h2, h3⟩ := sq_ex hx n
    have h4 : ∀ i, 2 ≤ i → i < n + 1 + 2 → sqT (n + 1) (cons ζ (x (n + 2))) i = x i := fun i hi hi' => by
      rw [sqT]; split_ifs with h; exacts [h ▸ rfl, h3 i hi (by omega)]
    by_cases h0 : x (n + 2) = oo
    · exact ⟨cons ζ (x (n + 2)), d, ⟨ζ, _, rfl, Or.inl ⟨h0, h1⟩⟩, h2, h4⟩
    · obtain ⟨z, t1, t2, t3, t4⟩ := tcR_ex (hx (n + 2))
      obtain ⟨c1, c2, _⟩ := labT_ok (j := n + 2) t3 t2 (by rw [t4]; exact tc_gt (Kpos B) _)
      obtain ⟨d', i1, i2, _⟩ := ins_exR _ c1 c2 (sq_back h1 h2).1 h2
      exact ⟨cons ζ (x (n + 2)), d', ⟨ζ, _, rfl, Or.inr ⟨h0, d, z, _, _, h1, t1, rfl, rfl, i1⟩⟩, i2, h4⟩
/-- `ζ` lists the degrees coded by `d`. -/
def VS (N : ℕ) (ζ d : Tt) : Prop := SqR (N - 2) ζ d ∧ Zc ζ
theorem dc_VS : Dc 2 fun v => VS N (v 0) (v 1) := by
  have h1 := dc_sq (N - 2)
  unfold VS
  repeat' first | exact Dc.s2 (R := SqR (N - 2)) h1 _ _ | dt dc_Zc | dr1
/-- The `i`-th degree. -/
abbrev cp (N : ℕ) (ζ : Tt) (i : ℕ) : Tt := sqT (N - 2) ζ i
theorem vs_ok {ζ d : Tt} (h : VS N ζ d) (hd : Lg B β d) : Vq B (ev B d) ∧ (∀ i, Dt B β (cp N ζ i)) ∧ (nu B d = fun i => dgv B (cp N ζ i)) ∧ (∀ e, CfR ζ e → e.isO ∧ Lg B β e ∧ Zz B.K ≤ ev B e) := by
  have h3 := B.h3
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := sq_back h1 hd
  have hD : ∀ i, Dt B β (cp N ζ i) := fun i => dt_iff.2 ⟨g3 i, fun e he => h2 e ((sq_cf h1).2 ⟨i, he⟩), fun e he => g2 e ((sq_cf h1).2 ⟨i, he⟩)⟩
  have hV : Vc B fun i => dgv B (cp N ζ i) := by
    refine ⟨fun i hi hi' c hc => ?_, fun i hi => ?_⟩
    · obtain ⟨e, he, rfl⟩ := (cf_dgv (hD i) c).1 hc
      exact (cfR_L (hD i) he).2.2
    · show dgv B (sqT (N - 2) ζ i) = _; rw [sqT_out (by omega)]; rfl
  have e : Own.code N B.K (fun i => dgv B (cp N ζ i)) = ev B d := g4.symm
  refine ⟨⟨_, hV, e⟩, hD, ?_, fun e he => ?_⟩
  · show dc B (ev B d) = _; rw [← e, dc_code B hV]
  · obtain ⟨i, hi⟩ := (sq_cf h1).1 he; exact cfR_L (hD i) hi
theorem vs_ex {d : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) : ∃ ζ, VS N ζ d := by
  have h3 := B.h3
  obtain ⟨hV, hc⟩ := dc_spec B hv
  have : ∀ i, ∃ x, Dt B β x ∧ dgv B x = nu B d i := fun i => by
    refine dgv_ex (gd_nu hv) fun c hc => ?_
    by_cases hi : 2 ≤ i ∧ i < N
    · obtain ⟨x, h1, h2, h4, _⟩ := cf_sub hO hd hv (c := c) ⟨i, hi.1, hi.2, hc⟩
      exact ⟨x, h1, h2, h4⟩
    · unfold nu at hc; rw [hV.2 i hi] at hc; exact absurd hc id
  choose x hx hx' using this
  obtain ⟨ζ, d', h1, h2, h4⟩ := sq_ex hx (N - 2)
  obtain ⟨g1, g2, g3, g4⟩ := sq_back h1 h2
  have e : ev B d' = ev B d := by
    rw [g4, ← hc]
    refine code_congr (N := N) (K := B.K) fun i hi hi' => ?_
    show dgv B (sqT (N - 2) ζ i) = _
    rw [h4 i hi (by omega), hx']
  obtain rfl := ev_inj h2 hd g1 hO e
  refine ⟨ζ, h1, fun e he => ?_⟩
  obtain ⟨i, hi⟩ := (sq_cf h1).1 he
  have hi2 : 2 ≤ i ∧ i < N := by by_contra h; rw [sqT_out (by omega)] at hi; exact cfR_oo hi
  rw [h4 i hi2.1 (by omega)] at hi
  exact (dt_iff.1 (hx i)).2.1 e hi

/-! ## Components as terms -/
def KtR (j : ℕ) (k ξ : Tt) : Prop := Zc ξ ∧ ∃ z r l, TcR ξ z ∧ r = rpT j ∧ l = labT r z ∧ k = cons l oo
theorem dc_KtR (j : ℕ) : Dc 2 fun v => KtR j (v 0) (v 1) := by
  unfold KtR
  repeat' first | exact Dr.con _ _ | exact Dr.labT _ _ _ | exact Dr.sgl _ _ | dt dc_tc | dt dc_Zc | dr1
theorem ktR_ok {j : ℕ} {k ξ : Tt} (h : KtR j k ξ) (hk : Lg B β k) : Dt B β ξ ∧ Kt B j k (dgv B ξ) := by
  obtain ⟨h1, z, _, _, h2, rfl, rfl, rfl⟩ := h
  obtain ⟨c1, c2, c3⟩ := labT_back (L_sg hk).2
  obtain ⟨t1, t2, t3⟩ := tcR_back h2 c2
  have hD : Dt B β ξ := dt_iff.2 ⟨tcR_sh h2, h1, t3⟩
  refine ⟨hD, fun c hc => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := (cf_dgv hD c).1 hc; exact (cfR_L hD he).2.2
  · rw [ev_one, (labT_ok c1 c2 c3).2.2, t2]
theorem ktR_ex {j : ℕ} {k : Tt} {ξ' : Deg} (hO : k.isO) (hk : Lg B β k) (h : Kt B j k ξ') : ∃ ξ, Dt B β ξ ∧ dgv B ξ = ξ' ∧ KtR j k ξ := by
  obtain ⟨z, h1, h2, h3, _⟩ := lab_sub (j := j) hO hk (tc_gt (Kpos B) ξ') (Or.inl (by rw [h.2]; exact pc_self _))
  obtain ⟨ξ, h4, rfl⟩ := dgv_ex (B := B) (β := β) h.1 fun c hc => by obtain ⟨x, g1, g2, g3, _⟩ := tc_sub h1 h2 h.1 h3 c hc; exact ⟨x, g1, g2, g3⟩
  obtain ⟨z', t1, t2, t3, t4⟩ := tcR_ex h4
  obtain ⟨l1, l2, l3⟩ := labT_ok (j := j) t3 t2 (by rw [t4]; exact tc_gt (Kpos B) _)
  refine ⟨ξ, h4, rfl, (dt_iff.1 h4).2.1, z', _, _, t1, rfl, rfl, ev_inj hk (lg_one l1 l2) hO trivial ?_⟩
  rw [ev_one, l3, t4, h.2]

/-! ## Order of degrees -/
/-- `p + Λ^y·c` arises by lowering a coefficient. -/
inductive RdR : Tt → Tt → Prop
  | h {x y c c'} : Lt' c' c → RdR (ps x y c) (ps x y c')
  | t {x y c e} : RdR x e → RdR (ps x y c) e
theorem dc_rd : Dc 2 fun v => RdR (v 0) (v 1) := by
  refine ind2 (fun S x e => ∃ a b c, x = ps a b c ∧ (S a e ∨ ∃ c', e = ps a b c' ∧ Lt' c' c)) ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.S2 _ _ | dt dc_lt | dr1
  · rintro S S' h x e ⟨a, b, c, h1, h2⟩; exact ⟨a, b, c, h1, h2.imp_left (h _ _)⟩
  · rintro x e ⟨a, b, c, rfl, h | ⟨c', rfl, h⟩⟩
    exacts [.t h, .h h]
  · intro Ok hOk x e h
    induction h with
    | @h x y c c' h => exact hOk [] _ _ (by simp) ⟨x, y, c, rfl, Or.inr ⟨c', rfl, h⟩⟩
    | @t x y c e _ ih => exact hOk [(x, e)] _ _ (by simpa using ih) ⟨x, y, c, rfl, Or.inl (by simp)⟩
theorem rd_iff {p y c : Tt} (hp : Dt B β (ps p y c)) : ∀ {ξ : Tt}, Dt B β ξ → (RdR ξ (ps p y c) ↔ (dgv B ξ).Rd (dgv B p) (dgv B y) (ev B c)) := by
  intro ξ
  induction ξ with
  | oo => intro _; exact ⟨fun h => (by cases h), fun h => absurd h id⟩
  | ps a b d i1 _ _ =>
    intro h
    have e : (dgv B (ps a b d)).Rd (dgv B p) (dgv B y) (ev B c) ↔ (dgv B a).Rd (dgv B p) (dgv B y) (ev B c) ∨ (dgv B p = dgv B a ∧ dgv B y = dgv B b ∧ ev B c < ev B d) := Iff.rfl
    rw [e, ← i1 h.1]
    constructor
    · intro h1
      cases h1 with
      | h h1 => exact Or.inr ⟨rfl, rfl, (lt_ok hp.2.2.2.1 h.2.2.2.1 (Or.inl ⟨hp.2.2.1, h.2.2.1⟩)).1 h1⟩
      | t h1 => exact Or.inl h1
    · rintro (h1 | ⟨h1, h2, h3⟩)
      · exact .t h1
      · obtain rfl := dgv_inj hp.1 h.1 h1; obtain rfl := dgv_inj hp.2.1 h.2.1 h2
        exact .h ((lt_ok hp.2.2.2.1 h.2.2.2.1 (Or.inl ⟨hp.2.2.1, h.2.2.1⟩)).2 h3)
  | _ => intro h; exact absurd h id
def LtR (N : ℕ) (ζ : Tt) : ℕ → ℕ → Tt → Prop
  | 0, _, _ => False
  | m + 1, k, ξ => ∃ p y c e, e = ps p y c ∧ RdR ξ e ∧ e = cp N ζ k ∧ (LtR N ζ m (k + 1) y ∨ ∀ i, i < N → (k < i → ∃ o, o = oo ∧ o = cp N ζ i))
theorem dc_LtR : ∀ m k, Dc 2 fun v => LtR N (v 0) m k (v 1)
  | 0, k => by simp only [LtR]; dr []
  | m + 1, k => by
    have ih := dc_LtR m (k + 1)
    simp only [LtR]
    refine Dr.ex (Dr.ex (Dr.ex (Dr.ex (Dr.and (by dr1) (Dr.and (Dc.s2 dc_rd _ _) (Dr.and ?_ (Dr.or ?_ (Dr.alN N fun i => Dr.imp (Dr.ct _) (Dr.ex (Dr.and (Dr.oo _) ?_))))))))))
    · exact Dc.s2 (R := fun a b => b = cp N a k) (dc_sqT (N - 2) k) _ _
    · exact Dc.s2 (R := fun a b => LtR N a m (k + 1) b) ih _ _
    · exact Dc.s2 (R := fun a b => b = cp N a i) (dc_sqT (N - 2) i) _ _
theorem ltR_iff {ζ : Tt} (hζ : ∀ i, Dt B β (cp N ζ i)) : ∀ m k {ξ : Tt}, Dt B β ξ → N ≤ m + k → (LtR N ζ m k ξ ↔ Dg.Lt N (fun i => dgv B (cp N ζ i)) k (dgv B ξ)) := by
  have h3 := B.h3
  intro m
  induction m with
  | zero =>
    intro k ξ _ h
    refine ⟨fun h => absurd h id, fun h1 => ?_⟩
    have h2 : dgv B (cp N ζ k) = .nil := by show dgv B (sqT (N - 2) ζ k) = _; rw [sqT_out (by omega)]; rfl
    cases h1 with
    | mk _ h4 _ => exact absurd (h2.symm.trans h4) (by simp)
    | fin _ h4 _ => exact absurd (h2.symm.trans h4) (by simp)
  | succ m ih =>
    intro k ξ hξ h
    have cz : ∀ i, (∃ o, o = oo ∧ o = cp N ζ i) ↔ dgv B (cp N ζ i) = .nil := fun i => by rw [dgv_nil (hζ i)]; exact ⟨fun ⟨_, h1, h2⟩ => h2 ▸ h1, fun h => ⟨_, rfl, h.symm⟩⟩
    constructor
    · rintro ⟨p, y, c, _, rfl, h1, h2, h4⟩
      have hk := hζ k; rw [← h2] at hk
      have h5 : dgv B (cp N ζ k) = .sn (dgv B p) (dgv B y) (ev B c) := by rw [← h2]; rfl
      rcases h4 with h4 | h4
      · exact .mk ((rd_iff hk hξ).1 h1) h5 ((ih (k + 1) hk.2.1 (by omega)).1 h4)
      · exact .fin ((rd_iff hk hξ).1 h1) h5 fun i hi hi' => (cz i).1 (h4 i hi' hi)
    · intro h1
      have key : ∀ {p' y' c'}, (dgv B ξ).Rd p' y' c' → dgv B (cp N ζ k) = .sn p' y' c' → (Dg.Lt N (fun i => dgv B (cp N ζ i)) (k + 1) y' ∨ ∀ i, k < i → i < N → dgv B (cp N ζ i) = .nil) → LtR N ζ (m + 1) k ξ := by
        intro p' y' c' g1 g2 g3
        have hk := hζ k
        generalize hx : cp N ζ k = x at hk g2
        cases x with
        | oo => exact absurd g2 (by simp [dgv])
        | ps p y c =>
          injection g2 with e1 e2 e3; subst e1 e2 e3
          refine ⟨p, y, c, _, rfl, (rd_iff hk hξ).2 g1, hx.symm, g3.imp (ih (k + 1) hk.2.1 (by omega)).2 fun h i hi hi' => (cz i).2 (h i hi' hi)⟩
        | _ => exact absurd hk id
      cases h1 with
      | mk g1 g2 g3 => exact key g1 g2 (Or.inl g3)
      | fin g1 g2 g3 => exact key g1 g2 (Or.inr g3)

/-! ## The formation rule -/
/-- `ζ` lowers the level `k` of `μ`. -/
def LowR (N k : ℕ) (μ ζ s : Tt) : Prop := (¬ ∃ o, o = oo ∧ o = cp N μ (k + 1)) ∧ (∀ i, i < N → (k + 1 < i → ∃ o, o = oo ∧ o = cp N μ i)) ∧
  ∀ i, i < N → (2 ≤ i → ((i < k → ∃ x, x = cp N μ i ∧ x = cp N ζ i) ∧ (¬ i < k → (i = k → ∃ x y z, x = cp N μ k ∧ y = cp N μ (k + 1) ∧ z = ps x y s ∧ z = cp N ζ i) ∧ (¬ i = k → ∃ o, o = oo ∧ o = cp N ζ i))))
def TopT (N : ℕ) (ζ s : Tt) : Prop := ∀ i, i < N → (2 ≤ i → ((i = N - 1 → ∃ o z, o = oo ∧ z = ps o o s ∧ z = cp N ζ i) ∧ (¬ i = N - 1 → ∃ o, o = oo ∧ o = cp N ζ i)))
def RulT (N : ℕ) (μ ζ s : Tt) : Prop := (∃ k, k < N ∧ ((2 ≤ k ∧ k + 1 < N) ∧ LowR N k μ ζ s)) ∨ ∃ x, x = cp N μ 2 ∧ LtR N ζ N 2 x
def AdT (N : ℕ) (ζ π s : Tt) : Prop := (∀ i, i < N → ∃ o, o = oo ∧ o = cp N ζ i) ∨ (π = kk ∧ TopT N ζ s) ∨ ∃ σ m b μ, π = ps σ m b ∧ Lt' b s ∧ VS N μ m ∧ RulT N μ ζ s
section
variable {k : ℕ}
theorem Dr.cp (i : ℕ) (a b : Fin k) : Dr k fun _ v => v a = cp N (v b) i := Dc.s2 (R := fun a b => b = Nt.cp N a i) (dc_sqT (N - 2) i) b a
theorem Dr.imc (p : Prop) {R : Lb.Hf → (Fin k → Tt) → Prop} (h : Dr k R) : Dr k fun s v => p → R s v := (Dr.ct p).imp h
end
theorem dc_AdT : Dc 3 fun v => AdT N (v 0) (v 1) (v 2) := by
  have h1 : ∀ k, Dc 3 fun v => LowR N k (v 0) (v 1) (v 2) := fun k => by
    unfold LowR
    repeat' first | exact Dr.cp _ _ _ | with_reducible refine Dr.alN N fun i => ?_ | with_reducible refine Dr.imc _ ?_ | dr1
  have h2 : Dc 2 fun v => TopT N (v 0) (v 1) := by
    unfold TopT
    repeat' first | exact Dr.cp _ _ _ | with_reducible refine Dr.alN N fun i => ?_ | with_reducible refine Dr.imc _ ?_ | dr1
  have h3 : Dc 3 fun v => RulT N (v 0) (v 1) (v 2) := by
    unfold RulT
    refine Dr.or (Dr.exN N fun k => (Dr.ct _).and (Dc.s3 (R := LowR N k) (h1 k) _ _ _)) (Dr.ex (Dr.and (Dr.cp _ _ _) (Dc.s2 (R := fun a b => LtR N a N 2 b) (dc_LtR N 2) _ _)))
  unfold AdT
  refine Dr.or (Dr.alN N fun i => ?_) ?_
  · repeat' first | exact Dr.cp _ _ _ | dr1
  · repeat' first | exact Dc.s2 (R := TopT N) h2 _ _ | exact Dc.s3 (R := RulT N) h3 _ _ _ | exact Dc.s2 (R := VS N) dc_VS _ _ | dt dc_lt | dr1
section
variable {ζ μ d m s : Tt}
theorem oo_iff {x : Tt} (hx : Dt B β x) : (∃ o, o = oo ∧ o = x) ↔ dgv B x = .nil := by rw [dgv_nil hx]; exact ⟨fun ⟨_, h1, h2⟩ => h2 ▸ h1, fun h => ⟨_, rfl, h.symm⟩⟩
theorem ps_eq {x a b : Tt} (hx : Dt B β x) (ha : Dt B β a) (hb : Dt B β b) (hs : s.isO) (hsL : Lg B β s) : ps a b s = x ↔ dgv B x = .sn (dgv B a) (dgv B b) (ev B s) := by
  constructor
  · rintro rfl; rfl
  · intro h
    cases x with
    | oo => exact absurd h (by simp [dgv])
    | ps p y c =>
      injection h with h1 h2 h3
      rw [dgv_inj hx.1 ha h1, dgv_inj hx.2.1 hb h2, ev_inj hx.2.2.2.1 hsL hx.2.2.1 hs h3]
    | _ => exact absurd hx id
theorem rulT_iff (hμ : ∀ i, Dt B β (cp N μ i)) (hζ : ∀ i, Dt B β (cp N ζ i)) (hs : s.isO) (hsL : Lg B β s) :
    RulT N μ ζ s ↔ Own.Rul N (fun i => dgv B (cp N μ i)) (fun i => dgv B (cp N ζ i)) (ev B s) := by
  have h3 := B.h3
  refine or_congr (exists_congr fun k => ?_) ?_
  · constructor
    · rintro ⟨_, ⟨h1, h2⟩, g1, g2, g3⟩
      refine ⟨h1, h2, fun h => g1 ((oo_iff (hμ _)).2 h), fun i hi hi' => (oo_iff (hμ _)).1 (g2 i hi' hi), fun i hi hi' => ?_⟩
      obtain ⟨j1, j2⟩ := g3 i hi' hi
      split_ifs with h4 h5
      · obtain ⟨_, rfl, h⟩ := j1 h4; exact congrArg (dgv B) h.symm
      · subst h5; obtain ⟨_, _, _, rfl, rfl, rfl, h⟩ := (j2 h4).1 rfl; exact (ps_eq (hζ _) (hμ _) (hμ _) hs hsL).1 h
      · exact (oo_iff (hζ _)).1 ((j2 h4).2 h5)
    · rintro ⟨h1, h2, g1, g2, g3⟩
      refine ⟨by omega, ⟨h1, h2⟩, fun h => g1 ((oo_iff (hμ _)).1 h), fun i hi hi' => (oo_iff (hμ _)).2 (g2 i hi' hi), fun i hi hi' => ?_⟩
      have := g3 i hi' hi
      refine ⟨fun h4 => ?_, fun h4 => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩
      · rw [if_pos h4] at this; exact ⟨_, rfl, dgv_inj (hμ _) (hζ _) this.symm⟩
      · subst h5; rw [if_neg h4, if_pos rfl] at this
        exact ⟨_, _, _, rfl, rfl, rfl, (ps_eq (hζ _) (hμ _) (hμ _) hs hsL).2 this⟩
      · rw [if_neg h4, if_neg h5] at this; exact (oo_iff (hζ _)).2 this
  · constructor
    · rintro ⟨_, rfl, h⟩; exact ⟨h3, (ltR_iff hζ N 2 (hμ 2) (by omega)).1 h⟩
    · rintro ⟨_, h⟩; exact ⟨_, rfl, (ltR_iff hζ N 2 (hμ 2) (by omega)).2 h⟩
theorem topT_iff (hζ : ∀ i, Dt B β (cp N ζ i)) (hs : s.isO) (hsL : Lg B β s) : TopT N ζ s ↔ Own.TopR N (fun i => dgv B (cp N ζ i)) (ev B s) := by
  constructor
  · intro h i hi hi'
    obtain ⟨j1, j2⟩ := h i hi' hi
    split_ifs with h4
    · obtain ⟨_, _, rfl, rfl, h⟩ := j1 h4; exact (ps_eq (B := B) (β := β) (a := oo) (b := oo) (hζ _) trivial trivial hs hsL).1 h
    · exact (oo_iff (hζ _)).1 (j2 h4)
  · intro h i hi hi'
    have := h i hi' hi
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · rw [if_pos h4] at this; exact ⟨_, _, rfl, rfl, (ps_eq (B := B) (β := β) (a := oo) (b := oo) (hζ _) trivial trivial hs hsL).2 this⟩
    · rw [if_neg h4] at this; exact (oo_iff (hζ _)).2 this
end
end ROCF.Nt
end
