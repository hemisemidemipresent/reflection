import ReflectionOCF.LowerBound.Terms.Definability
import ReflectionOCF.LowerBound.Terms.Facts3

/-!
# Comparison of terms is definable

`Pc3 oo x y`: a relation on all terms, defined by recursion, that is `ev x < ev y` on legal terms. `Pc3 kk κ y`: `ev y` is in the hull of the collapse `κ`.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Tt

/-- A relation given by recursion on a rank. -/
theorem fix3 (Φ : (Tt → Tt → Tt → Prop) → Tt → Tt → Tt → Prop) (rk : Tt → Tt → Tt → ℕ)
    (hl : ∀ S S' a b c, (∀ a' b' c', rk a' b' c' < rk a b c → (S a' b' c' ↔ S' a' b' c')) → (Φ S a b c ↔ Φ S' a b c)) :
    ∃ P : Tt → Tt → Tt → Prop, ∀ a b c, P a b c ↔ Φ P a b c := by
  let F : ℕ → Tt → Tt → Tt → Prop := fun n => Nat.rec (motive := fun _ => Tt → Tt → Tt → Prop) (fun _ _ _ => False) (fun _ S => Φ S) n
  have hF : ∀ m n a b c, rk a b c < m → rk a b c < n → (F m a b c ↔ F n a b c) := by
    intro m
    induction m with
    | zero => intro n a b c h; omega
    | succ m ih =>
      intro n a b c h h'
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact hl _ _ _ _ _ fun a' b' c' h1 => ih n a' b' c' (by omega) (by omega)
  refine ⟨fun a b c => F (rk a b c + 1) a b c, fun a b c => ?_⟩
  exact hl (F (rk a b c)) _ a b c fun a' b' c' h => hF (rk a b c) (rk a' b' c' + 1) _ _ _ h (by omega)

/-- `x` is a collapse, as a statement on constructors. -/
def isC' (x : Tt) : Prop := (∃ m, x = nx m) ∨ ∃ π d s, x = ps π d s
theorem isC'_iff {x : Tt} : isC' x ↔ x.isC := by
  cases x <;> simp [isC', isC]
section
variable (S : Tt → Tt → Tt → Prop)
/-- `m < y`, for `m` zero or a collapse. -/
def Np (m y : Tt) : Prop := m = oo ∨ ∃ q, m = cons q oo ∧ S oo q y
def Lex (d s d' s' : Tt) : Prop := S oo s s' ∨ (s = s' ∧ S oo d d')
def LtN (y m π : Tt) : Prop := Np S m y ∧ S oo (nx m) π
def Below (κ π d s d' s' π' : Tt) (x : Tt) : Prop := Lex S d s d' s' ∧ S oo x π' ∧ S kk κ π ∧ S kk κ d ∧ S kk κ s
def LtC (x y π d s π' d' s' : Tt) : Prop :=
  Below S y π d s d' s' π' x ∨ (Lex S d' s' d s ∧ ¬ (S oo y π ∧ S kk x π' ∧ S kk x d' ∧ S kk x s')) ∨ ((s = s' ∧ d = d') ∧ ((S oo π π' ∧ S oo π y) ∨ (S oo π' π ∧ ¬ S oo π' x)))
def LtP (x y : Tt) : Prop :=
  (x = oo ∧ ∃ p r, y = cons p r) ∨ (∃ p r p' r', x = cons p r ∧ y = cons p' r' ∧ (S oo p p' ∨ (p = p' ∧ S oo r r'))) ∨
  (x = kk ∧ ∃ y', y = w y') ∨ (∃ x' y', x = w x' ∧ y = w y' ∧ S oo x' y') ∨ (isC' x ∧ (y = kk ∨ ∃ y', y = w y')) ∨
  (∃ m m', x = nx m ∧ y = nx m' ∧ S oo m m') ∨ (∃ m π d s, x = nx m ∧ y = ps π d s ∧ LtN S y m π) ∨
  (∃ π d s m, x = ps π d s ∧ y = nx m ∧ ¬ LtN S x m π) ∨ ∃ π d s π' d' s', x = ps π d s ∧ y = ps π' d' s' ∧ LtC S x y π d s π' d' s'
def InP (κ y : Tt) : Prop :=
  y = oo ∨ y = kk ∨ (∃ p r, y = cons p r ∧ S kk κ p ∧ S kk κ r) ∨ (∃ y', y = w y' ∧ S kk κ y') ∨ (∃ m, y = nx m ∧ (S oo y κ ∨ S kk κ m)) ∨
  ∃ π d s π' d' s', y = ps π d s ∧ κ = ps π' d' s' ∧ (S oo y κ ∨ (Lex S d s d' s' ∧ S kk κ π ∧ S kk κ d ∧ S kk κ s))
end
def CmP (S : Tt → Tt → Tt → Prop) (g x y : Tt) : Prop := (g = oo ∧ LtP S x y) ∨ (g = kk ∧ InP S x y)
open Classical in
def rkC (g x y : Tt) : ℕ := 2 * (x.sz + y.sz) + if g = oo then 0 else 1
theorem rkC_o (x y : Tt) : rkC oo x y = 2 * (x.sz + y.sz) := by simp [rkC]
theorem rkC_k (x y : Tt) : rkC kk x y = 2 * (x.sz + y.sz) + 1 := by simp [rkC]

/-- Subterms. -/
macro "sbt" : tactic => `(tactic| (intro A hA h0 h1 h2; first
  | assumption | exact hA.o | exact hA.k
  | exact (hA.p _ _ _ h1).1 | exact (hA.p _ _ _ h1).2.1 | exact (hA.p _ _ _ h1).2.2 | exact (hA.p _ _ _ h2).1 | exact (hA.p _ _ _ h2).2.1 | exact (hA.p _ _ _ h2).2.2
  | exact (hA.c _ _ h1).1 | exact (hA.c _ _ h1).2 | exact (hA.c _ _ h2).1 | exact (hA.c _ _ h2).2 | exact hA.w _ h1 | exact hA.w _ h2 | exact hA.n _ h1 | exact hA.n _ h2
  | exact (hA.c _ _ (hA.n _ h1)).1 | exact (hA.c _ _ (hA.n _ h2)).1))
macro "rks" : tactic => `(tactic| (simp only [rkC_o, rkC_k, Tt.sz]; omega))

theorem cmP_loc (S S' : Tt → Tt → Tt → Prop) (a b c : Tt)
    (h : ∀ a' b' c', rkC a' b' c' < rkC a b c → Sb3 a b c a' → Sb3 a b c b' → Sb3 a b c c' → (S a' b' c' ↔ S' a' b' c')) : CmP S a b c ↔ CmP S' a b c := by
  refine or_congr (and_congr_right fun e => ?_) (and_congr_right fun e => ?_) <;> subst e
  · refine or_congr Iff.rfl (or_congr ?_ (or_congr Iff.rfl (or_congr ?_ (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))))))
    · refine exists_congr fun p => exists_congr fun r => exists_congr fun p' => exists_congr fun r' => and_congr_right fun e1 => and_congr_right fun e2 => ?_
      subst e1 e2
      rw [h oo p p' (by rks) (by sbt) (by sbt) (by sbt), h oo r r' (by rks) (by sbt) (by sbt) (by sbt)]
    · refine exists_congr fun p => exists_congr fun r => and_congr_right fun e1 => and_congr_right fun e2 => ?_
      subst e1 e2
      rw [h oo p r (by rks) (by sbt) (by sbt) (by sbt)]
    · refine exists_congr fun p => exists_congr fun r => and_congr_right fun e1 => and_congr_right fun e2 => ?_
      subst e1 e2
      rw [h oo p r (by rks) (by sbt) (by sbt) (by sbt)]
    · refine exists_congr fun m => exists_congr fun π => exists_congr fun d => exists_congr fun s => and_congr_right fun e1 => and_congr_right fun e2 => ?_
      subst e1 e2
      refine and_congr (or_congr Iff.rfl (exists_congr fun q => and_congr_right fun e => ?_)) (h oo _ π (by rks) (by sbt) (by sbt) (by sbt))
      subst e; exact h oo q _ (by rks) (by sbt) (by sbt) (by sbt)
    · refine exists_congr fun π => exists_congr fun d => exists_congr fun s => exists_congr fun m => and_congr_right fun e1 => and_congr_right fun e2 => ?_
      subst e1 e2
      refine not_congr (and_congr (or_congr Iff.rfl (exists_congr fun q => and_congr_right fun e => ?_)) (h oo _ π (by rks) (by sbt) (by sbt) (by sbt)))
      subst e; exact h oo q _ (by rks) (by sbt) (by sbt) (by sbt)
    · refine exists_congr fun π => exists_congr fun d => exists_congr fun s => exists_congr fun π' => exists_congr fun d' => exists_congr fun s' => and_congr_right fun e1 => and_congr_right fun e2 => ?_
      subst e1 e2
      unfold LtC Below Lex
      rw [h oo s s' (by rks) (by sbt) (by sbt) (by sbt), h oo d d' (by rks) (by sbt) (by sbt) (by sbt), h oo s' s (by rks) (by sbt) (by sbt) (by sbt), h oo d' d (by rks) (by sbt) (by sbt) (by sbt),
        h oo π π' (by rks) (by sbt) (by sbt) (by sbt), h oo π' π (by rks) (by sbt) (by sbt) (by sbt), h oo π _ (by rks) (by sbt) (by sbt) (by sbt), h oo π' _ (by rks) (by sbt) (by sbt) (by sbt), h oo _ π' (by rks) (by sbt) (by sbt) (by sbt), h oo _ π (by rks) (by sbt) (by sbt) (by sbt),
        h kk _ π (by rks) (by sbt) (by sbt) (by sbt), h kk _ d (by rks) (by sbt) (by sbt) (by sbt), h kk _ s (by rks) (by sbt) (by sbt) (by sbt),
        h kk _ π' (by rks) (by sbt) (by sbt) (by sbt), h kk _ d' (by rks) (by sbt) (by sbt) (by sbt), h kk _ s' (by rks) (by sbt) (by sbt) (by sbt)]
  · refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
    · refine exists_congr fun p => exists_congr fun r => and_congr_right fun e1 => ?_
      subst e1
      rw [h kk _ p (by rks) (by sbt) (by sbt) (by sbt), h kk _ r (by rks) (by sbt) (by sbt) (by sbt)]
    · refine exists_congr fun p => and_congr_right fun e1 => ?_
      subst e1
      rw [h kk _ p (by rks) (by sbt) (by sbt) (by sbt)]
    · refine exists_congr fun p => and_congr_right fun e1 => ?_
      subst e1
      rw [h kk _ p (by rks) (by sbt) (by sbt) (by sbt), h oo _ _ (by rks) (by sbt) (by sbt) (by sbt)]
    · refine exists_congr fun π => exists_congr fun d => exists_congr fun s => exists_congr fun π' => exists_congr fun d' => exists_congr fun s' => and_congr_right fun e1 => and_congr_right fun e2 => ?_
      subst e1 e2
      unfold Lex
      rw [h oo s s' (by rks) (by sbt) (by sbt) (by sbt), h oo d d' (by rks) (by sbt) (by sbt) (by sbt), h oo _ _ (by rks) (by sbt) (by sbt) (by sbt),
        h kk _ π (by rks) (by sbt) (by sbt) (by sbt), h kk _ d (by rks) (by sbt) (by sbt) (by sbt), h kk _ s (by rks) (by sbt) (by sbt) (by sbt)]
def Pc3 : Tt → Tt → Tt → Prop := (fix3 CmP rkC fun S S' a b c h => cmP_loc S S' a b c fun a' b' c' h1 _ _ _ => h a' b' c' h1).choose
theorem pc3 (a b c : Tt) : Pc3 a b c ↔ CmP Pc3 a b c := (fix3 CmP rkC fun S S' a b c h => cmP_loc S S' a b c fun a' b' c' h1 _ _ _ => h a' b' c' h1).choose_spec a b c
theorem dc_isC' : Dc 1 fun v => isC' (v 0) := by unfold isC'; dr []
theorem dc_pc3 : Dc 3 fun v => Pc3 (v 0) (v 1) (v 2) := by
  refine rec3 CmP rkC pc3 ?_ cmP_loc
  -- the tags become variables
  let CmQ (S : Tt → Tt → Tt → Prop) (g x y : Tt) : Prop := ∃ o k, o = oo ∧ k = kk ∧ CmP (fun a b c => S a b c) g x y
  have h1 : ∀ {k : ℕ} (i j : Fin k), Dr k fun s v => S3 s oo (v i) (v j) := fun i j =>
    (show Dr _ fun s v => ∃ o, o = oo ∧ S3 s o (v i) (v j) from Dr.ex (R := fun s v o => o = oo ∧ S3 s o (v i) (v j)) ((Dr.oo 0).and (Dr.S3 0 i.succ j.succ))).cg fun s v => by simp
  have h2 : ∀ {k : ℕ} (i j : Fin k), Dr k fun s v => S3 s kk (v i) (v j) := fun i j =>
    (show Dr _ fun s v => ∃ o, o = kk ∧ S3 s o (v i) (v j) from Dr.ex (R := fun s v o => o = kk ∧ S3 s o (v i) (v j)) ((Dr.kk 0).and (Dr.S3 0 i.succ j.succ))).cg fun s v => by simp
  have h3 : ∀ {k : ℕ} (i j : Fin k), Dr k fun s v => v i = cons (v j) oo := fun i j =>
    (show Dr _ fun s v => ∃ o, o = oo ∧ v i = cons (v j) o from Dr.ex (R := fun s v o => o = oo ∧ v i = cons (v j) o) ((Dr.oo 0).and (Dr.cons i.succ j.succ 0))).cg fun s v => by simp
  have h4 : ∀ {k : ℕ} (i j : Fin k), Dr k fun s v => S3 s oo (nx (v i)) (v j) := fun i j =>
    (show Dr _ fun s v => ∃ o, o = nx (v i) ∧ S3 s oo o (v j) from Dr.ex (R := fun s v o => o = nx (v i) ∧ S3 s oo o (v j)) ((Dr.nx 0 i.succ).and (h1 0 j.succ))).cg fun s v => by simp
  unfold CmP LtP InP LtC LtN Below Np Lex
  repeat' first | exact h1 _ _ | exact h2 _ _ | exact h3 _ _ | exact h4 _ _ | dt dc_isC' | dr1
/-- `x < y`. -/
def Lt' (x y : Tt) : Prop := Pc3 oo x y
theorem dc_lt : Dc 2 fun v => Lt' (v 0) (v 1) :=
  (show Dc 2 fun v => ∃ o, o = oo ∧ Pc3 o (v 0) (v 1) by have := dc_pc3; dr [this]).cg fun s v => by simp [Lt']

/-! ## The meaning on legal terms -/
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}
theorem nxt_lt_iff {x y : Ordinal.{0}} (hx : x = 0 ∨ IsCd x) (hy : y = 0 ∨ IsCd y) : nxt x < nxt y ↔ x < y := by
  have key : ∀ {x y : Ordinal.{0}}, (y = 0 ∨ IsCd y) → x < y → nxt x < nxt y := fun {x y} hy h => by
    rcases hy with rfl | hy
    · exact absurd h (Ordinal.not_lt_zero _)
    · exact (hy.nxt_le h).trans_lt (lt_nxt y)
  refine ⟨fun h => ?_, key hy⟩
  rcases lt_trichotomy x y with h1 | rfl | h1
  exacts [h1, absurd h (lt_irrefl _), absurd h (key hx h1).not_lt]
theorem np_iff {m y : Tt} (hL : Lg B β (nx m)) (hy : y.isP) (hyL : Lg B β y) (h : ∀ q, m = cons q oo → (Lt' q y ↔ ev B q < ev B y)) : Np Pc3 m y ↔ ev B m < ev B y := by
  rcases hL.2.2.2 with rfl | ⟨q, rfl, _⟩
  · exact ⟨fun _ => ev_pos hy hyL, fun _ => Or.inl rfl⟩
  · rw [ev_one, ← h q rfl]
    constructor
    · rintro (h1 | ⟨q', h1, h2⟩)
      · cases h1
      · injection h1 with h1; rw [h1]; exact h2
    · exact fun h1 => Or.inr ⟨q, rfl, h1⟩
/-- `nx m < ψ`. -/
theorem nx_ps {m π d s : Tt} (hL : Lg B β (nx m)) (h : PsL B β π d s) : ev B (nx m) < ev B (ps π d s) ↔ ev B m < ev B (ps π d s) ∧ ev B (nx m) < ev B π :=
  ⟨fun h1 => ⟨(lt_nxt _).trans h1, h1.trans h.lt⟩, fun h1 => h.cand.cl _ (h_nxt (H_sub _ _ h1.1) hL.2.2.1) h1.2⟩
/-- Hull of a collapse. -/
abbrev Hcl (B : Big N) (κ d s : Tt) : Set Ordinal.{0} := H N B.K (Own.st (ev B s) (ev B d)) (Iio (ev B κ))
theorem hc_ps {π d s : Tt} (h : PsL B β π d s) {κ d' s' : Tt} (hκ : κ.isP) (hκL : Lg B β κ) : ev B (ps π d s) ∈ Hcl B κ d' s' ↔
    ev B (ps π d s) < ev B κ ∨ (Own.st (ev B s) (ev B d) < Own.st (ev B s') (ev B d') ∧ ev B π ∈ Hcl B κ d' s' ∧ ev B d ∈ Hcl B κ d' s' ∧ ev B s ∈ Hcl B κ d' s') := by
  constructor
  · intro h1
    by_cases h2 : ev B (ps π d s) < ev B κ
    · exact Or.inl h2
    · right
      have h3 := (hu h.lg).1 h1
      have h4 : ∀ x, (x = π ∨ x = d ∨ x = s) → ev B x ∈ Hcl B κ d' s' := fun x hx => (hu (Lx h hx)).2 fun π1 d1 s1 h5 => h3 π1 d1 s1 (by
        rw [sbL, if_neg h2]; simp only [List.mem_cons, List.mem_append]; right
        rcases hx with rfl | rfl | rfl
        · exact Or.inl (Or.inl h5)
        · exact Or.inl (Or.inr h5)
        · exact Or.inr h5)
      exact ⟨h3 _ _ _ (by rw [sbL, if_neg h2]; exact List.mem_cons_self), h4 _ (Or.inl rfl), h4 _ (Or.inr (Or.inl rfl)), h4 _ (Or.inr (Or.inr rfl))⟩
  · rintro (h1 | ⟨h1, h2, h3, h4⟩)
    · exact H_sub _ _ h1
    · refine h_psi h2 h4 h.rg ((code_mem (dc_spec B h.vq).1.1).1 (by rw [(dc_spec B h.vq).2]; exact h3)) h.ad ?_
      rw [(dc_spec B h.vq).2]; exact h1
theorem Lex_iff {d s d' s' : Tt} (hs : Lt' s s' ↔ ev B s < ev B s') (hd : Lt' d d' ↔ ev B d < ev B d') (h1 : s.isO) (h2 : Lg B β s) (h3 : s'.isO) (h4 : Lg B β s') :
    Lex Pc3 d s d' s' ↔ Own.st (ev B s) (ev B d) < Own.st (ev B s') (ev B d') := by
  rw [Own.st_lt]
  exact or_congr hs (and_congr ⟨fun h => h ▸ rfl, fun h => ev_inj h2 h4 h1 h3 h⟩ hd)
/-- Smaller stage. -/
theorem lt_stg {π d s π' d' s' : Tt} (h : PsL B β π d s) (h' : PsL B β π' d' s') (hs : Own.st (ev B s) (ev B d) < Own.st (ev B s') (ev B d')) :
    ev B (ps π d s) < ev B (ps π' d' s') ↔ ev B (ps π d s) < ev B π' ∧ ev B π ∈ Hcl B (ps π' d' s') d' s' ∧ ev B d ∈ Hcl B (ps π' d' s') d' s' ∧ ev B s ∈ Hcl B (ps π' d' s') d' s' := by
  constructor
  · intro h1
    refine ⟨h1.trans h'.lt, ?_⟩
    have h2 : ∀ x, ev B x ∈ H N B.K (Own.st (ev B s) 0) (Iio (ev B (ps π d s))) → ev B x ∈ Hcl B (ps π' d' s') d' s' := fun x hx =>
      H_mono ((st0_le le_rfl).trans hs.le) (Iio_subset_Iio h1.le) hx
    exact ⟨h2 _ h.cand.pi, h2 _ h.hd, h2 _ h.cand.arg⟩
  · rintro ⟨h1, h2⟩
    exact h'.cand.cl _ ((hc_ps h (κ := ps π' d' s') trivial h'.lg).2 (Or.inr ⟨hs, h2⟩)) h1
/-- The same stage. -/
theorem lt_idx {π d s π' : Tt} (h : PsL B β π d s) (h' : PsL B β π' d s) (h1 : ev B π < ev B π') : ev B (ps π d s) < ev B (ps π' d s) ↔ ev B π < ev B (ps π' d s) :=
  ⟨fun h2 => h'.cand.cl _ (H_mono (st0_le le_rfl) (Iio_subset_Iio h2.le) h.cand.pi) h1, fun h2 => h.lt.trans h2⟩
/-- **Correctness.** -/
theorem cmp_ok : ∀ n, (∀ x y : Tt, x.sz + y.sz ≤ n → Lg B β x → Lg B β y → (x.isO ∧ y.isO ∨ x.isP ∧ y.isP) → (Lt' x y ↔ ev B x < ev B y)) ∧
    ∀ π d s y : Tt, (ps π d s).sz + y.sz ≤ n → Lg B β (ps π d s) → Lg B β y → (y.isO ∨ y.isP) → (Pc3 kk (ps π d s) y ↔ ev B y ∈ Hcl B (ps π d s) d s) := by
  intro n
  induction n with
  | zero => exact ⟨fun x y h => by have := x.sz_pos; omega, fun π d s y h => by have := y.sz_pos; omega⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    have A : ∀ x y : Tt, x.sz + y.sz ≤ n + 1 → Lg B β x → Lg B β y → (x.isO ∧ y.isO ∨ x.isP ∧ y.isP) → (Lt' x y ↔ ev B x < ev B y) := by
      intro x y hn hx hy hO
      have e0 : Lt' x y ↔ LtP Pc3 x y := by
        unfold Lt'; rw [pc3]; unfold CmP; simp
      rw [e0]
      rcases hO with ⟨hxO, hyO⟩ | ⟨hxP, hyP⟩
      · cases x with
        | oo =>
          cases y with
          | oo => simp [LtP, isC', ev]
          | cons p r => exact ⟨fun _ => (ev_pos hy.1 hy.2.1).trans_le le_self_nadd, fun _ => Or.inl ⟨rfl, p, r, rfl⟩⟩
          | _ => exact absurd hyO id
        | cons p r =>
          cases y with
          | oo => simp [LtP, isC', ev]
          | cons p' r' =>
            simp only [Tt.sz] at hn
            have := p.sz_pos; have := r.sz_pos; have := p'.sz_pos; have := r'.sz_pos
            rw [lt_cons hx hy, ← i1 p p' (by omega) hx.2.1 hy.2.1 (Or.inr ⟨hx.1, hy.1⟩), ← i1 r r' (by omega) hx.2.2.2.1 hy.2.2.2.1 (Or.inl ⟨hx.2.2.1, hy.2.2.1⟩)]
            have : ev B p = ev B p' ↔ p = p' := ⟨fun h => evP_inj hx.2.1 hy.2.1 hx.1 hy.1 h, fun h => h ▸ rfl⟩
            rw [this]
            simp [LtP, isC', Lt']
          | _ => exact absurd hyO id
        | _ => exact absurd hxO id
      · have hKK : ∀ {z}, Lg B β (w z) → B.K < ev B (w z) := fun h => ev_wK h
        cases x with
        | kk =>
          cases y with
          | kk => simp [LtP, isC', ev]
          | w y' => exact ⟨fun _ => hKK hy, fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, y', rfl⟩))⟩
          | nx m => have := ev_C (p := nx m) trivial hy; simp only [ev] at this ⊢; simp [LtP, isC', this.le]
          | ps π d s => have := ev_C (p := ps π d s) trivial hy; simp only [ev] at this ⊢; simp [LtP, isC', this.le]
          | _ => exact absurd hyP id
        | w x' =>
          have h1 := hKK hx
          cases y with
          | kk => simp only [ev] at h1 ⊢; simp [LtP, isC', h1.le]
          | w y' =>
            simp only [Tt.sz] at hn
            have : ev B (w x') < ev B (w y') ↔ ev B x' < ev B y' := opow_lt_opow_iff_right one_lt_omega0
            rw [this, ← i1 x' y' (by omega) hx.2.1 hy.2.1 (Or.inl ⟨hx.1, hy.1⟩)]
            simp [LtP, isC', Lt']
          | nx m => have := (ev_C (p := nx m) trivial hy).trans h1; simp only [ev] at this ⊢; simp [LtP, isC', this.le]
          | ps π d s => have := (ev_C (p := ps π d s) trivial hy).trans h1; simp only [ev] at this ⊢; simp [LtP, isC', this.le]
          | _ => exact absurd hyP id
        | nx m =>
          have h1 := ev_C (p := nx m) trivial hx
          cases y with
          | kk => exact ⟨fun _ => h1, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨m, rfl⟩, Or.inl rfl⟩))))⟩
          | w y' => exact ⟨fun _ => h1.trans (hKK hy), fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨m, rfl⟩, Or.inr ⟨y', rfl⟩⟩))))⟩
          | nx m' =>
            simp only [Tt.sz] at hn
            have : ev B (nx m) < ev B (nx m') ↔ ev B m < ev B m' := nxt_lt_iff (cd_of hx) (cd_of hy)
            rw [this, ← i1 m m' (by omega) hx.2.1 hy.2.1 (Or.inl ⟨hx.1, hy.1⟩)]
            simp [LtP, isC', Lt']
          | ps π d s =>
            have h := lg_ps.1 hy
            simp only [Tt.sz] at hn
            have := d.sz_pos; have := s.sz_pos
            rw [nx_ps hx h, ← i1 (nx m) π (by simp only [Tt.sz]; omega) hx h.pL (Or.inr ⟨trivial, h.pP⟩), ← np_iff hx (y := ps π d s) trivial hy fun q hq => by
              subst hq
              have hq := hx.2.1
              exact i1 q _ (by simp only [Tt.sz] at hn ⊢; omega) hq.2.1 hy (Or.inr ⟨hq.1, trivial⟩)]
            simp [LtP, isC', LtN, Lt']
          | _ => exact absurd hyP id
        | ps π d s =>
          have h1 := ev_C (p := ps π d s) trivial hx
          have h := lg_ps.1 hx
          have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
          cases y with
          | kk => exact ⟨fun _ => h1, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨_, _, _, rfl⟩, Or.inl rfl⟩))))⟩
          | w y' => exact ⟨fun _ => h1.trans (hKK hy), fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨_, _, _, rfl⟩, Or.inr ⟨y', rfl⟩⟩))))⟩
          | nx m =>
            simp only [Tt.sz] at hn
            have e1 := nx_ps hy h
            rw [← i1 (nx m) π (by simp only [Tt.sz]; omega) hy h.pL (Or.inr ⟨trivial, h.pP⟩), ← np_iff hy (y := ps π d s) trivial hx fun q hq => by
              subst hq
              have hq := hy.2.1
              exact i1 q _ (by simp only [Tt.sz] at hn ⊢; omega) hq.2.1 hx (Or.inr ⟨hq.1, trivial⟩)] at e1
            have e2 : ev B (ps π d s) < ev B (nx m) ↔ ¬ ev B (nx m) < ev B (ps π d s) := by
              rw [not_lt]
              exact ⟨le_of_lt, fun h2 => h2.lt_of_ne fun h3 => by have := evP_inj hx hy hxP hyP h3; cases this⟩
            rw [e2, e1]
            simp [LtP, isC', LtN, Lt']
          | ps π' d' s' =>
            have h' := lg_ps.1 hy
            have p1' := π'.sz_pos; have p2' := d'.sz_pos; have p3' := s'.sz_pos
            have hn' := hn
            simp only [Tt.sz] at hn'
            have e1 : LtP Pc3 (ps π d s) (ps π' d' s') ↔ LtC Pc3 (ps π d s) (ps π' d' s') π d s π' d' s' := by simp [LtP, isC']
            have a1 := i1 s s' (by omega) h.sL h'.sL (Or.inl ⟨h.sO, h'.sO⟩)
            have a2 := i1 d d' (by omega) h.dL h'.dL (Or.inl ⟨h.dO, h'.dO⟩)
            have a1' := i1 s' s (by omega) h'.sL h.sL (Or.inl ⟨h'.sO, h.sO⟩)
            have a2' := i1 d' d (by omega) h'.dL h.dL (Or.inl ⟨h'.dO, h.dO⟩)
            have b1 := Lex_iff a1 a2 h.sO h.sL h'.sO h'.sL
            have b2 := Lex_iff a1' a2' h'.sO h'.sL h.sO h.sL
            have c1 := i1 (ps π d s) π' (by simp only [Tt.sz]; omega) hx h'.pL (Or.inr ⟨trivial, h'.pP⟩)
            have c2 := i1 (ps π' d' s') π (by simp only [Tt.sz]; omega) hy h.pL (Or.inr ⟨trivial, h.pP⟩)
            have c3 := i1 π (ps π' d' s') (by simp only [Tt.sz]; omega) h.pL hy (Or.inr ⟨h.pP, trivial⟩)
            have c4 := i1 π' (ps π d s) (by simp only [Tt.sz]; omega) h'.pL hx (Or.inr ⟨h'.pP, trivial⟩)
            have c5 := i1 π π' (by omega) h.pL h'.pL (Or.inr ⟨h.pP, h'.pP⟩)
            have c6 := i1 π' π (by omega) h'.pL h.pL (Or.inr ⟨h'.pP, h.pP⟩)
            have d1 := i2 π' d' s' π (by simp only [Tt.sz]; omega) hy h.pL (Or.inr h.pP)
            have d2 := i2 π' d' s' d (by simp only [Tt.sz]; omega) hy h.dL (Or.inl h.dO)
            have d3 := i2 π' d' s' s (by simp only [Tt.sz]; omega) hy h.sL (Or.inl h.sO)
            have d4 := i2 π d s π' (by simp only [Tt.sz]; omega) hx h'.pL (Or.inr h'.pP)
            have d5 := i2 π d s d' (by simp only [Tt.sz]; omega) hx h'.dL (Or.inl h'.dO)
            have d6 := i2 π d s s' (by simp only [Tt.sz]; omega) hx h'.sL (Or.inl h'.sO)
            unfold Lt' at c1 c2 c3 c4 c5 c6
            rw [e1]; unfold LtC Below
            rw [b1, b2, c1, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6]
            rcases lt_trichotomy (Own.st (ev B s) (ev B d)) (Own.st (ev B s') (ev B d')) with g | g | g
            · rw [lt_stg h h' g]
              have n1 : ¬ (s = s' ∧ d = d') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ g
              simp only [g, g.not_lt, n1, false_and, or_false, true_and]
            · have g' : ev B s = ev B s' ∧ ev B d = ev B d' := by
                rcases lt_trichotomy (ev B s) (ev B s') with g1 | g1 | g1
                · exact absurd g (Own.st_lt.2 (Or.inl g1)).ne
                · rcases lt_trichotomy (ev B d) (ev B d') with g2 | g2 | g2
                  exacts [absurd g (Own.st_lt.2 (Or.inr ⟨g1, g2⟩)).ne, ⟨g1, g2⟩, absurd g (Own.st_lt.2 (Or.inr ⟨g1.symm, g2⟩)).ne']
                · exact absurd g (Own.st_lt.2 (Or.inl g1)).ne'
              obtain rfl := ev_inj h.sL h'.sL h.sO h'.sO g'.1
              obtain rfl := ev_inj h.dL h'.dL h.dO h'.dO g'.2
              simp only [lt_irrefl, false_and, false_or, and_self, true_and]
              rcases lt_trichotomy (ev B π) (ev B π') with g1 | g1 | g1
              · rw [lt_idx h h' g1]; simp only [g1, g1.not_lt, true_and, false_and, or_false]
              · obtain rfl := evP_inj h.pL h'.pL h.pP h'.pP g1; simp
              · have e2 : ev B (ps π d s) < ev B (ps π' d s) ↔ ¬ ev B (ps π' d s) < ev B (ps π d s) := by
                  rw [not_lt]
                  exact ⟨le_of_lt, fun h2 => h2.lt_of_ne fun h3 => by have := evP_inj hx hy hxP hyP h3; injection this with this; rw [this] at g1; exact lt_irrefl _ g1⟩
                rw [e2, lt_idx h' h g1]; simp only [g1, g1.not_lt, true_and, false_and, false_or]
            · have e2 : ev B (ps π d s) < ev B (ps π' d' s') ↔ ¬ ev B (ps π' d' s') < ev B (ps π d s) := by
                rw [not_lt]
                exact ⟨le_of_lt, fun h2 => h2.lt_of_ne fun h3 => by have := evP_inj hx hy hxP hyP h3; injection this with _ q1 q2; rw [q1, q2] at g; exact lt_irrefl _ g⟩
              rw [e2, lt_stg h' h g]
              have n1 : ¬ (s = s' ∧ d = d') := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ g
              simp only [g, g.not_lt, n1, false_and, or_false, false_or, true_and]
          | _ => exact absurd hyP id
        | _ => exact absurd hxP id
    refine ⟨A, fun π d s y hn hκ hy hO => ?_⟩
    have h := lg_ps.1 hκ
    have e0 : Pc3 kk (ps π d s) y ↔ InP Pc3 (ps π d s) y := by rw [pc3]; unfold CmP; simp
    rw [e0]
    have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
    cases y with
    | oo => exact ⟨fun _ => h_zero, fun _ => Or.inl rfl⟩
    | kk => exact ⟨fun _ => h_K, fun _ => Or.inr (Or.inl rfl)⟩
    | cons p r =>
      simp only [Tt.sz] at hn
      have := p.sz_pos; have := r.sz_pos
      have e1 : ev B (cons p r) ∈ Hcl B (ps π d s) d s ↔ ev B p ∈ Hcl B (ps π d s) d s ∧ ev B r ∈ Hcl B (ps π d s) d s := H_add_iff B.rg.sc (comp_Iio _)
      rw [e1, ← i2 π d s p (by simp only [Tt.sz]; omega) hκ hy.2.1 (Or.inr hy.1), ← i2 π d s r (by simp only [Tt.sz]; omega) hκ hy.2.2.2.1 (Or.inl hy.2.2.1)]
      simp [InP]
    | w x =>
      simp only [Tt.sz] at hn
      have e1 : ev B (w x) ∈ Hcl B (ps π d s) d s ↔ ev B x ∈ Hcl B (ps π d s) d s := by rw [hu hy, hu hy.2.1]; rfl
      rw [e1, ← i2 π d s x (by simp only [Tt.sz]; omega) hκ hy.2.1 (Or.inl hy.1)]
      simp [InP]
    | nx m =>
      simp only [Tt.sz] at hn
      have e1 : ev B (nx m) ∈ Hcl B (ps π d s) d s ↔ ev B (nx m) < ev B (ps π d s) ∨ ev B m ∈ Hcl B (ps π d s) d s := by
        rw [hu hy, hu hy.2.1]
        by_cases h1 : ev B (nx m) < ev B (ps π d s)
        · refine ⟨fun _ => Or.inl h1, fun _ π1 d1 s1 h2 => ?_⟩
          rw [sbL, if_pos h1] at h2; simp at h2
        · rw [or_iff_right h1]
          constructor
          · intro h2 π1 d1 s1 h3; exact h2 _ _ _ (by rw [sbL, if_neg h1]; exact List.mem_cons_of_mem _ h3)
          · intro h2 π1 d1 s1 h3
            rw [sbL, if_neg h1] at h3
            rcases List.mem_cons.1 h3 with h3 | h3
            · cases h3
            · exact h2 _ _ _ h3
      have a := A (nx m) (ps π d s) (by simp only [Tt.sz]; omega) hy hκ (Or.inr ⟨trivial, trivial⟩)
      unfold Lt' at a
      rw [e1, ← i2 π d s m (by simp only [Tt.sz]; omega) hκ hy.2.1 (Or.inl hy.1), ← a]
      simp [InP]
    | ps π' d' s' =>
      have h' := lg_ps.1 hy
      have p1' := π'.sz_pos; have p2' := d'.sz_pos; have p3' := s'.sz_pos
      have hn' := hn
      simp only [Tt.sz] at hn'
      have a := A (ps π' d' s') (ps π d s) (by omega) hy hκ (Or.inr ⟨trivial, trivial⟩)
      unfold Lt' at a
      have a1 := i1 s' s (by omega) h'.sL h.sL (Or.inl ⟨h'.sO, h.sO⟩)
      have a2 := i1 d' d (by omega) h'.dL h.dL (Or.inl ⟨h'.dO, h.dO⟩)
      rw [hc_ps h' (κ := ps π d s) trivial hκ, ← a, ← Lex_iff a1 a2 h'.sO h'.sL h.sO h.sL, ← i2 π d s π' (by simp only [Tt.sz]; omega) hκ h'.pL (Or.inr h'.pP),
        ← i2 π d s d' (by simp only [Tt.sz]; omega) hκ h'.dL (Or.inl h'.dO), ← i2 π d s s' (by simp only [Tt.sz]; omega) hκ h'.sL (Or.inl h'.sO)]
      simp [InP]
theorem lt_ok {x y : Tt} (hx : Lg B β x) (hy : Lg B β y) (h : x.isO ∧ y.isO ∨ x.isP ∧ y.isP) : Lt' x y ↔ ev B x < ev B y := (cmp_ok _).1 x y le_rfl hx hy h
end ROCF.Nt
end
