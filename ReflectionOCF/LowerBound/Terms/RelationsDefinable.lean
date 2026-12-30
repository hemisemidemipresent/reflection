import ReflectionOCF.LowerBound.Terms.LegalityDefinable
import ReflectionOCF.LowerBound.Terms.FactsAll
import ReflectionOCF.LowerBound.WellOrdering.LeastElements

/-!
# All relations on terms are definable over `V_ω`
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
open Lb (Hf Ef im1 im2 im3)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

/-! ## More inductive relations -/
inductive CmR : Tt → Tt → Prop
  | h {x} : x.isC → CmR x x
  | cl {p r q} : CmR p q → CmR (cons p r) q
  | cr {p r q} : CmR r q → CmR (cons p r) q
  | w {x q} : CmR x q → CmR (w x) q
theorem dc_cm : Dc 2 fun v => CmR (v 0) (v 1) := by
  refine ind2 (fun S x q => (x.isC ∧ q = x) ∨ (∃ p r, x = cons p r ∧ (S p q ∨ S r q)) ∨ ∃ y, x = Tt.w y ∧ S y q) ?_ ?_ ?_ ?_
  · repeat' first | exact dc_isC.s1 _ | exact Dr.S2 _ _ | dr1
  · rintro S S' h x q (h1 | ⟨p, r, h1, h2⟩ | ⟨y, h1, h2⟩)
    exacts [Or.inl h1, Or.inr (Or.inl ⟨p, r, h1, h2.imp (h _ _) (h _ _)⟩), Or.inr (Or.inr ⟨y, h1, h _ _ h2⟩)]
  · rintro x q (⟨h1, rfl⟩ | ⟨p, r, rfl, h2 | h2⟩ | ⟨y, rfl, h2⟩)
    exacts [.h h1, .cl h2, .cr h2, .w h2]
  · intro Ok hOk x q h
    induction h with
    | h h1 => exact hOk [] _ _ (by simp) (Or.inl ⟨h1, rfl⟩)
    | @cl p r q _ ih => exact hOk [(p, q)] _ _ (by simpa using ih) (Or.inr (Or.inl ⟨p, r, rfl, Or.inl (by simp)⟩))
    | @cr p r q _ ih => exact hOk [(r, q)] _ _ (by simpa using ih) (Or.inr (Or.inl ⟨p, r, rfl, Or.inr (by simp)⟩))
    | @w x q _ ih => exact hOk [(x, q)] _ _ (by simpa using ih) (Or.inr (Or.inr ⟨x, rfl, by simp⟩))
theorem cm_iff {q : Tt} : ∀ {x : Tt}, CmR x q ↔ q ∈ cmL x := by
  intro x
  induction x with
  | oo => exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id), fun h => by simp [cmL] at h⟩
  | kk => exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id), fun h => by simp [cmL] at h⟩
  | cons p r i1 i2 =>
    rw [cmL, List.mem_append, ← i1, ← i2]
    exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id | cl h => exact Or.inl h | cr h => exact Or.inr h), fun h => h.elim .cl .cr⟩
  | w x ih => rw [cmL, ← ih]; exact ⟨fun h => (by cases h with | h h1 => exact absurd h1 id | w h => exact h), .w⟩
  | nx m _ => rw [cmL, List.mem_singleton]; exact ⟨fun h => (by cases h; rfl), fun h => (by subst h; exact .h trivial)⟩
  | ps π d s _ _ _ => rw [cmL, List.mem_singleton]; exact ⟨fun h => (by cases h; rfl), fun h => (by subst h; exact .h trivial)⟩
def ArR (p q : Tt) : Prop := (∃ m, p = nx m ∧ CmR m q) ∨ ∃ π d s, p = ps π d s ∧ (CmR π q ∨ CmR d q ∨ CmR s q)
theorem dc_ar : Dc 2 fun v => ArR (v 0) (v 1) := by unfold ArR; dr [dc_cm]
theorem ar_iff {p q : Tt} : ArR p q ↔ q ∈ arL p := by
  cases p <;> simp [ArR, arL, cm_iff]
inductive AnR : Tt → Tt → Prop
  | h {π d s} : π.isC → AnR (ps π d s) π
  | t {π d s q} : π.isC → AnR π q → AnR (ps π d s) q
theorem dc_an : Dc 2 fun v => AnR (v 0) (v 1) := by
  refine ind2 (fun S x q => ∃ π d s, x = ps π d s ∧ π.isC ∧ (q = π ∨ S π q)) ?_ ?_ ?_ ?_
  · repeat' first | exact dc_isC.s1 _ | exact Dr.S2 _ _ | dr1
  · rintro S S' h x q ⟨π, d, s, h1, h2, h3⟩; exact ⟨π, d, s, h1, h2, h3.imp_right (h _ _)⟩
  · rintro x q ⟨π, d, s, rfl, h2, rfl | h3⟩
    exacts [.h h2, .t h2 h3]
  · intro Ok hOk x q h
    induction h with
    | @h π d s h1 => exact hOk [] _ _ (by simp) ⟨π, d, s, rfl, h1, Or.inl rfl⟩
    | @t π d s q h1 _ ih => exact hOk [(π, q)] _ _ (by simpa using ih) ⟨π, d, s, rfl, h1, Or.inr (by simp)⟩
theorem an_iff {q : Tt} : ∀ {x : Tt}, AnR x q ↔ q ∈ anL x := by
  intro x
  induction x with
  | ps π d s ih _ _ =>
    by_cases h : π.isC
    · rw [an_ps h, List.mem_cons, ← ih]
      exact ⟨fun h => (by cases h with | h _ => exact Or.inl rfl | t _ h => exact Or.inr h), fun h1 => (by rcases h1 with rfl | h1; exacts [.h h, .t h h1])⟩
    · rw [an_no h]; exact ⟨fun h1 => (by cases h1 with | h h1 => exact absurd h1 h | t h1 => exact absurd h1 h), fun h => by simp at h⟩
  | _ => exact ⟨fun h => (by cases h), fun h => by simp [anL] at h⟩
inductive MeR : Tt → Tt → Prop
  | h {p r} : MeR p (cons p r)
  | t {p r q} : MeR q r → MeR q (cons p r)
theorem dc_me : Dc 2 fun v => MeR (v 0) (v 1) := by
  refine ind2 (fun S q x => ∃ p r, x = cons p r ∧ (q = p ∨ S q r)) ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.S2 _ _ | dr1
  · rintro S S' h x q ⟨π, d, h1, h3⟩; exact ⟨π, d, h1, h3.imp_right (h _ _)⟩
  · rintro x q ⟨π, d, rfl, rfl | h3⟩
    exacts [.h, .t h3]
  · intro Ok hOk x q h
    induction h with
    | @h p r => exact hOk [] _ _ (by simp) ⟨p, r, rfl, Or.inl rfl⟩
    | @t p r q _ ih => exact hOk [(q, r)] _ _ (by simpa using ih) ⟨p, r, rfl, Or.inr (by simp)⟩
theorem me_iff {q : Tt} : ∀ {x : Tt}, MeR q x ↔ Mem q x := by
  intro x
  induction x with
  | cons p r _ ih => exact ⟨fun h => (by cases h with | h => exact Or.inl rfl | t h => exact Or.inr (ih.1 h)), fun h => (by rcases h with rfl | h; exacts [.h, .t (ih.2 h)])⟩
  | _ => exact ⟨fun h => (by cases h), fun h => absurd h id⟩
def ExR (q e : Tt) : Prop := (∃ x, q = Tt.w x ∧ e = x) ∨ ((¬ ∃ x, q = Tt.w x) ∧ e = cons q oo)
theorem dc_ex : Dc 2 fun v => ExR (v 0) (v 1) := by unfold ExR; repeat' first | exact Dr.sgl _ _ | dr1
theorem exR_iff {q e : Tt} : ExR q e ↔ e = ex q := by cases q <;> simp [ExR, ex, sg]
inductive SnR (q : Tt) : Tt → Tt → Prop
  | oo : SnR q oo (cons q oo)
  | c {p r z} : SnR q r z → SnR q (cons p r) (cons p z)
theorem dc_sn : Dc 3 fun v => SnR (v 0) (v 1) (v 2) := by
  refine ind3 (fun S q y z => (y = oo ∧ z = cons q oo) ∨ ∃ p r z', y = cons p r ∧ z = cons p z' ∧ S q r z') ?_ ?_ ?_ ?_
  · repeat' first | exact Dr.sgl _ _ | dr1
  · rintro S S' h q y z (h1 | ⟨p, r, z', h1, h2, h3⟩)
    exacts [Or.inl h1, Or.inr ⟨p, r, z', h1, h2, h _ _ _ h3⟩]
  · rintro q y z (⟨rfl, rfl⟩ | ⟨p, r, z', rfl, rfl, h3⟩)
    exacts [.oo, .c h3]
  · intro Ok hOk q y z h
    induction h with
    | oo => exact hOk [] _ _ _ (by simp) (Or.inl ⟨rfl, rfl⟩)
    | @c p r z _ ih => exact hOk [(q, r, z)] _ _ _ (by simpa using ih) (Or.inr ⟨p, r, z, rfl, rfl, by simp⟩)
theorem sn_iff {q : Tt} : ∀ {y z : Tt}, y.isO → Lg B β y → (SnR q y z ↔ z = snoc y q) := by
  intro y
  induction y with
  | oo => intro z _ _; exact ⟨fun h => (by cases h; rfl), fun h => (by rw [h]; exact .oo)⟩
  | cons p r _ ih =>
    intro z _ h
    constructor
    · intro h1; cases h1 with | c h1 => rw [(ih h.2.2.1 h.2.2.2.1).1 h1]; rfl
    · rintro rfl; exact .c ((ih h.2.2.1 h.2.2.2.1).2 rfl)
  | _ => intro z h; exact absurd h id
/-! ### Sizes -/
def nxs : ℕ → Tt → Tt
  | 0, m => m
  | k + 1, m => nx (nxs k m)
theorem nxs_add : ∀ a b m, nxs (a + b) m = nxs a (nxs b m)
  | 0, b, m => by rw [Nat.zero_add]; rfl
  | a + 1, b, m => by rw [show a + 1 + b = (a + b) + 1 by omega, nxs, nxs_add]; rfl
theorem nxs_inj : ∀ {a b : ℕ}, nxs a oo = nxs b oo → a = b
  | 0, 0, _ => rfl
  | a + 1, b + 1, h => by injection h with h; rw [nxs_inj h]
  | 0, b + 1, h => by cases h
  | a + 1, 0, h => by cases h
inductive SzR : Tt → Tt → Tt → Prop
  | oo {m} : SzR oo (nx m) m
  | kk {m} : SzR kk (nx m) m
  | w {x m m'} : SzR x m m' → SzR (w x) (nx m) m'
  | n {x m m'} : SzR x m m' → SzR (nx x) (nx m) m'
  | c {p r m m1 m'} : SzR p m m1 → SzR r m1 m' → SzR (cons p r) (nx m) m'
  | p {π d s m m1 m2 m'} : SzR π m m1 → SzR d m1 m2 → SzR s m2 m' → SzR (ps π d s) (nx m) m'
theorem dc_sz : Dc 3 fun v => SzR (v 0) (v 1) (v 2) := by
  refine ind3 (fun S x m m' => ∃ m0, m = nx m0 ∧ (((x = oo ∨ x = kk) ∧ m0 = m') ∨ (∃ y, (x = Tt.w y ∨ x = nx y) ∧ S y m0 m') ∨ (∃ p r m1, x = cons p r ∧ S p m0 m1 ∧ S r m1 m') ∨
    ∃ π d s m1 m2, x = ps π d s ∧ S π m0 m1 ∧ S d m1 m2 ∧ S s m2 m')) ?_ ?_ ?_ ?_
  · dr []
  · rintro S S' h x m m' ⟨m0, h0, (h1 | ⟨y, h1, h2⟩ | ⟨p, r, m1, h1, h2, h3⟩ | ⟨π, d, s, m1, m2, h1, h2, h3, h4⟩)⟩
    exacts [⟨m0, h0, Or.inl h1⟩, ⟨m0, h0, Or.inr (Or.inl ⟨y, h1, h _ _ _ h2⟩)⟩, ⟨m0, h0, Or.inr (Or.inr (Or.inl ⟨p, r, m1, h1, h _ _ _ h2, h _ _ _ h3⟩))⟩,
      ⟨m0, h0, Or.inr (Or.inr (Or.inr ⟨π, d, s, m1, m2, h1, h _ _ _ h2, h _ _ _ h3, h _ _ _ h4⟩))⟩]
  · rintro x m m' ⟨m0, rfl, (⟨rfl | rfl, rfl⟩ | ⟨y, rfl | rfl, h2⟩ | ⟨p, r, m1, rfl, h2, h3⟩ | ⟨π, d, s, m1, m2, rfl, h2, h3, h4⟩)⟩
    exacts [.oo, .kk, .w h2, .n h2, .c h2 h3, .p h2 h3 h4]
  · intro Ok hOk x m m' h
    induction h with
    | oo => exact hOk [] _ _ _ (by simp) ⟨_, rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    | kk => exact hOk [] _ _ _ (by simp) ⟨_, rfl, Or.inl ⟨Or.inr rfl, rfl⟩⟩
    | @w x m m' _ ih => exact hOk [(x, m, m')] _ _ _ (by simpa using ih) ⟨_, rfl, Or.inr (Or.inl ⟨x, Or.inl rfl, by simp⟩)⟩
    | @n x m m' _ ih => exact hOk [(x, m, m')] _ _ _ (by simpa using ih) ⟨_, rfl, Or.inr (Or.inl ⟨x, Or.inr rfl, by simp⟩)⟩
    | @c p r m m1 m' _ _ i1 i2 => exact hOk [(p, m, m1), (r, m1, m')] _ _ _ (by simpa using ⟨i1, i2⟩) ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨p, r, m1, rfl, by simp, by simp⟩))⟩
    | @p π d s m m1 m2 m' _ _ _ i1 i2 i3 =>
      exact hOk [(π, m, m1), (d, m1, m2), (s, m2, m')] _ _ _ (by simpa using ⟨i1, i2, i3⟩) ⟨_, rfl, Or.inr (Or.inr (Or.inr ⟨π, d, s, m1, m2, rfl, by simp, by simp, by simp⟩))⟩
theorem sz_iff : ∀ {x m m' : Tt}, SzR x m m' ↔ m = nxs x.sz m' := by
  intro x m m'
  constructor
  · intro h
    induction h with
    | oo => rfl
    | kk => rfl
    | w _ ih => rw [ih]; rfl
    | n _ ih => rw [ih]; rfl
    | c _ _ i1 i2 => rw [i1, i2, Tt.sz, nxs, nxs_add]
    | p _ _ _ i1 i2 i3 => rw [i1, i2, i3, Tt.sz, nxs, nxs_add, nxs_add]
  · rintro rfl
    induction x generalizing m' with
    | oo => exact .oo
    | kk => exact .kk
    | w x ih => exact .w ih
    | nx x ih => exact .n ih
    | cons p r i1 i2 => rw [Tt.sz, nxs, nxs_add]; exact .c i1 i2
    | ps π d s i1 i2 i3 => rw [Tt.sz, nxs, nxs_add, nxs_add]; exact .p i1 i2 i3
def SmR (y x : Tt) : Prop := ∃ m k k' o, o = oo ∧ SzR x m o ∧ k' = nx k ∧ SzR y m k'
theorem dc_sm : Dc 2 fun v => SmR (v 0) (v 1) := by unfold SmR; dr [dc_sz]
theorem nxs_le : ∀ {a b : ℕ} {k : Tt}, nxs a oo = nxs b (nx k) → b < a
  | 0, 0, k, h => by cases h
  | a + 1, 0, k, h => by omega
  | 0, b + 1, k, h => by cases h
  | a + 1, b + 1, k, h => by injection h with h; have := nxs_le h; omega
theorem sm_iff {y x : Tt} : SmR y x ↔ y.sz < x.sz := by
  constructor
  · rintro ⟨m, k, _, _, rfl, h1, rfl, h2⟩
    rw [sz_iff] at h1 h2; exact nxs_le (h1.symm.trans h2)
  · intro h
    refine ⟨_, nxs (x.sz - y.sz - 1) oo, _, _, rfl, sz_iff.2 rfl, rfl, sz_iff.2 ?_⟩
    have : x.sz = y.sz + (x.sz - y.sz - 1 + 1) := by omega
    conv_lhs => rw [this, nxs_add]
    rfl
end ROCF.Nt
end
