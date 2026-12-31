import ReflectionOCF.Single.Upper.Concrete
import ReflectionOCF.LowerBound.Terms.RelationsDefinable

/-!
# Legality and the order of terms are definable over `V_ω`

`PR`: one relation, defined by recursion on subterms, that contains the order (`PR oo x y`), coherence (`PR kk κ α`), and membership in the hulls (`PR κ s x`). `pr_ok`: on legal terms it is the
intended one.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt Dr Dc S3 Sb3 Clo rec3 Is dc_is)
open Lb (Hf Ef)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-- Recursive relations exist. -/
theorem fix3 (Φ : (Tt → Tt → Tt → Prop) → Tt → Tt → Tt → Prop) (rk : Tt → Tt → Tt → ℕ)
    (hl : ∀ S S' a b c, (∀ a' b' c', rk a' b' c' < rk a b c → Sb3 a b c a' → Sb3 a b c b' → Sb3 a b c c' → (S a' b' c' ↔ S' a' b' c')) → (Φ S a b c ↔ Φ S' a b c)) :
    ∃ P : Tt → Tt → Tt → Prop, ∀ a b c, P a b c ↔ Φ P a b c := by
  let r : Tt × Tt × Tt → ℕ := fun t => rk t.1 t.2.1 t.2.2
  have wf : WellFounded fun x y : Tt × Tt × Tt => r x < r y := InvImage.wf r Nat.lt_wfRel.wf
  let F : ∀ t : Tt × Tt × Tt, (∀ u, r u < r t → Prop) → Prop := fun t f => Φ (fun a b c => ∃ h : r (a, b, c) < r t, f (a, b, c) h) t.1 t.2.1 t.2.2
  refine ⟨fun a b c => wf.fix F (a, b, c), fun a b c => ?_⟩
  show wf.fix F (a, b, c) ↔ _
  rw [wf.fix_eq]
  exact hl _ _ a b c fun a' b' c' h _ _ _ => ⟨fun ⟨_, h⟩ => h, fun h' => ⟨h, h'⟩⟩

def Cn (x : Tt) : Prop := ∃ a b, x = cons a b
def Pn (x : Tt) : Prop := ∃ a b c, x = ps a b c
/-- The clauses. -/
def Lc (S : Tt → Tt → Tt → Prop) (x y : Tt) : Prop :=
  (x = oo ∧ y ≠ oo) ∨ (Cn x ∧ Pn y) ∨
  (∃ a b c a' b' c' o, o = oo ∧ x = ps a b c ∧ y = ps a' b' c' ∧ (S o a a' ∨ (a = a' ∧ (S o b b' ∨ (b = b' ∧ S o c c'))))) ∨
  ∃ a b a' b' o k, o = oo ∧ k = kk ∧ x = cons a b ∧ y = cons a' b' ∧ ((S o a a' ∧ S o b y ∧ S k y a) ∨ (a = a' ∧ S o b b') ∨ (S o a' a ∧ ¬ (S o b' x ∧ S k x a')))
def Uc (S : Tt → Tt → Tt → Prop) (κ s x : Tt) : Prop :=
  x = oo ∨ (∃ a b o, o = oo ∧ x = cons a b ∧ (S o x κ ∨ ((S κ s a ∧ (Cn a → S o a s)) ∧ S κ s b))) ∨
  ∃ a b c o, o = oo ∧ x = ps a b c ∧ (S κ s a ∧ (Cn a → S o a s)) ∧ (S o b s ∧ S κ s b) ∧ S κ s c ∧ (Cn c → S o c s)
def Cc (S : Tt → Tt → Tt → Prop) (κ x : Tt) : Prop :=
  Cn κ ∧ (x = oo ∨ (Cn x ∧ S κ x x) ∨ ∃ a b c k, k = kk ∧ x = ps a b c ∧ S k κ a ∧ S κ b b ∧ S k κ c)
def Ph (S : Tt → Tt → Tt → Prop) (t x y : Tt) : Prop := (t = oo ∧ Lc S x y) ∨ (t = kk ∧ Cc S x y) ∨ (Cn t ∧ Uc S t x y)
def pw (x : Tt) : ℕ := 3 ^ x.sz
theorem pw_pos (x : Tt) : 3 ≤ pw x := by
  have : 3 ^ 1 ≤ 3 ^ x.sz := Nat.pow_le_pow_right (by norm_num) x.sz_pos
  unfold pw; omega
theorem pw_lt {x y : Tt} (h : x.sz < y.sz) : 3 * pw x ≤ pw y := by
  have : 3 ^ (x.sz + 1) ≤ 3 ^ y.sz := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ] at this; unfold pw; omega
theorem pw_c (a b : Tt) : 3 * pw a ≤ pw (cons a b) ∧ 3 * pw b ≤ pw (cons a b) := ⟨pw_lt (by simp only [Nt.Tt.sz]; omega), pw_lt (by simp only [Nt.Tt.sz]; omega)⟩
theorem pw_p (a b c : Tt) : 3 * pw a ≤ pw (ps a b c) ∧ 3 * pw b ≤ pw (ps a b c) ∧ 3 * pw c ≤ pw (ps a b c) :=
  ⟨pw_lt (by simp only [Nt.Tt.sz]; omega), pw_lt (by simp only [Nt.Tt.sz]; omega), pw_lt (by simp only [Nt.Tt.sz]; omega)⟩
def rk : Tt → Tt → Tt → ℕ
  | oo, x, y => 2 * (pw x + pw y)
  | kk, κ, x => 2 * (2 * pw x + pw κ) + 2
  | κ, s, x => 2 * (pw x + pw κ + pw s) + 1
theorem rk_c {κ : Tt} (h : Cn κ) (s x : Tt) : rk κ s x = 2 * (pw x + pw κ + pw s) + 1 := by obtain ⟨a, b, rfl⟩ := h; rfl
theorem s_1 {a b c : Tt} : Sb3 a b c a := fun A _ h _ _ => h
theorem s_2 {a b c : Tt} : Sb3 a b c b := fun A _ _ h _ => h
theorem s_3 {a b c : Tt} : Sb3 a b c c := fun A _ _ _ h => h
theorem s_o {a b c : Tt} : Sb3 a b c oo := fun A h _ _ _ => h.o
theorem s_k {a b c : Tt} : Sb3 a b c kk := fun A h _ _ _ => h.k
theorem sb_cons {a b c p q : Tt} (h : Sb3 a b c (cons p q)) : Sb3 a b c p ∧ Sb3 a b c q := ⟨fun A h1 h2 h3 h4 => (h1.c _ _ (h A h1 h2 h3 h4)).1, fun A h1 h2 h3 h4 => (h1.c _ _ (h A h1 h2 h3 h4)).2⟩
theorem sb_ps {a b c p q r : Tt} (h : Sb3 a b c (ps p q r)) : Sb3 a b c p ∧ Sb3 a b c q ∧ Sb3 a b c r :=
  ⟨fun A h1 h2 h3 h4 => (h1.p _ _ _ (h A h1 h2 h3 h4)).1, fun A h1 h2 h3 h4 => (h1.p _ _ _ (h A h1 h2 h3 h4)).2.1, fun A h1 h2 h3 h4 => (h1.p _ _ _ (h A h1 h2 h3 h4)).2.2⟩

theorem ph_loc (S S' : Tt → Tt → Tt → Prop) (t x y : Tt)
    (h : ∀ a' b' c', rk a' b' c' < rk t x y → Sb3 t x y a' → Sb3 t x y b' → Sb3 t x y c' → (S a' b' c' ↔ S' a' b' c')) : Ph S t x y ↔ Ph S' t x y := by
  unfold Ph
  refine or_congr (and_congr_right fun ht => ?_) (or_congr (and_congr_right fun ht => ?_) (and_congr_right fun ht => ?_))
  · subst ht
    have hx : Sb3 oo x y x := s_2
    have hy : Sb3 oo x y y := s_3
    have L : ∀ a b, 2 * (pw a + pw b) < rk oo x y → Sb3 oo x y a → Sb3 oo x y b → (S oo a b ↔ S' oo a b) := fun a b h1 h2 h3 => h _ _ _ h1 s_o h2 h3
    have K : ∀ a b, 2 * (2 * pw b + pw a) + 2 < rk oo x y → Sb3 oo x y a → Sb3 oo x y b → (S kk a b ↔ S' kk a b) := fun a b h1 h2 h3 => h _ _ _ h1 s_k h2 h3
    unfold Lc
    refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
    · refine exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun a' => exists_congr fun b' => exists_congr fun c' => exists_congr fun o => ?_
      refine and_congr_right fun ho => and_congr_right fun e => and_congr_right fun e' => ?_
      subst ho; subst e; subst e'
      have p1 := pw_p a b c; have p2 := pw_p a' b' c'; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos c
      have b1 := sb_ps hx; have b2 := sb_ps hy
      have r1 : rk oo (ps a b c) (ps a' b' c') = 2 * (pw (ps a b c) + pw (ps a' b' c')) := rfl
      rw [L a a' (by omega) b1.1 b2.1, L b b' (by omega) b1.2.1 b2.2.1, L c c' (by omega) b1.2.2 b2.2.2]
    · refine exists_congr fun a => exists_congr fun b => exists_congr fun a' => exists_congr fun b' => exists_congr fun o => exists_congr fun k => ?_
      refine and_congr_right fun ho => and_congr_right fun hk => and_congr_right fun e => and_congr_right fun e' => ?_
      subst ho; subst hk; subst e; subst e'
      have p1 := pw_c a b; have p2 := pw_c a' b'; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos a'; have q4 := pw_pos b'
      have b1 := sb_cons hx; have b2 := sb_cons hy
      have r1 : rk oo (cons a b) (cons a' b') = 2 * (pw (cons a b) + pw (cons a' b')) := rfl
      rw [L a a' (by omega) b1.1 b2.1, L b _ (by omega) b1.2 hy, K _ a (by omega) hy b1.1, L b b' (by omega) b1.2 b2.2, L a' a (by omega) b2.1 b1.1, L b' _ (by omega) b2.2 hx, K _ a' (by omega) hx b2.1]
  · subst ht
    have hx : Sb3 kk x y x := s_2
    have hy : Sb3 kk x y y := s_3
    have r1 : rk kk x y = 2 * (2 * pw y + pw x) + 2 := rfl
    have K : ∀ b, 2 * (2 * pw b + pw x) + 2 < rk kk x y → Sb3 kk x y b → (S kk x b ↔ S' kk x b) := fun b h1 h3 => h _ _ _ h1 s_k hx h3
    unfold Cc
    refine and_congr_right fun hc => ?_
    have U : ∀ b, 2 * (2 * pw b + pw x) + 1 < rk kk x y → Sb3 kk x y b → (S x b b ↔ S' x b b) := fun b h1 h3 =>
      h _ _ _ (by rw [rk_c hc]; omega) hx h3 h3
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · exact and_congr_right fun _ => U y (by omega) hy
    · refine exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun k => and_congr_right fun hk => and_congr_right fun e => ?_
      subst hk; subst e
      have p1 := pw_p a b c; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos c
      have b1 := sb_ps hy
      rw [K a (by omega) b1.1, U b (by omega) b1.2.1, K c (by omega) b1.2.2]
  · have hx : Sb3 t x y x := s_2
    have hy : Sb3 t x y y := s_3
    have r1 := rk_c ht x y
    have L : ∀ a b, 2 * (pw a + pw b) < rk t x y → Sb3 t x y a → Sb3 t x y b → (S oo a b ↔ S' oo a b) := fun a b h1 h2 h3 => h _ _ _ h1 s_o h2 h3
    have U : ∀ b, 2 * (pw b + pw t + pw x) + 1 < rk t x y → Sb3 t x y b → (S t x b ↔ S' t x b) := fun b h1 h3 => h _ _ _ (by rw [rk_c ht]; exact h1) s_1 hx h3
    have q0 := pw_pos t; have q0' := pw_pos x
    unfold Uc
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · refine exists_congr fun a => exists_congr fun b => exists_congr fun o => and_congr_right fun ho => and_congr_right fun e => ?_
      subst ho; subst e
      have p1 := pw_c a b; have q1 := pw_pos a; have q2 := pw_pos b
      have b1 := sb_cons hy
      rw [L _ t (by omega) hy s_1, U a (by omega) b1.1, L a x (by omega) b1.1 hx, U b (by omega) b1.2]
    · refine exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun o => and_congr_right fun ho => and_congr_right fun e => ?_
      subst ho; subst e
      have p1 := pw_p a b c; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos c
      have b1 := sb_ps hy
      rw [U a (by omega) b1.1, L a x (by omega) b1.1 hx, L b x (by omega) b1.2.1 hx, U b (by omega) b1.2.1, U c (by omega) b1.2.2, L c x (by omega) b1.2.2 hx]
end ROCF.Single.Ct
