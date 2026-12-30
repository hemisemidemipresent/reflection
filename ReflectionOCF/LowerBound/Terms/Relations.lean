import ReflectionOCF.LowerBound.Terms.Values
import ReflectionOCF.LowerBound.WellOrdering.Facts

/-!
# The relations on terms

Definitions of the relations `Ln.Rl` on terms, and the general facts on decompositions and degrees that are used to prove `Ln.Fg`.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt

def sg (q : Tt) : Tt := cons q oo
/-- Formal exponents. -/
def ex : Tt → Tt
  | w x => x
  | q => sg q
def snoc : Tt → Tt → Tt
  | cons p r, q => cons p (snoc r q)
  | _, q => sg q
/-- Maximal collapses. -/
def cmL : Tt → List Tt
  | cons p r => cmL p ++ cmL r
  | w x => cmL x
  | nx m => [nx m]
  | ps π d s => [ps π d s]
  | _ => []
/-- Maximal collapses in the arguments. -/
def arL : Tt → List Tt
  | nx m => cmL m
  | ps π d s => cmL π ++ cmL d ++ cmL s
  | _ => []
open Classical in
/-- Iterated indices. -/
def anL : Tt → List Tt
  | ps π d s => if π.isC then π :: anL π else []
  | _ => []
variable {N : ℕ} (B : Big N) (β : Ordinal.{0})
def Gd (ξ : Deg) : Prop := ∀ c ∈ ξ.cf, Zz B.K ≤ c
/-- `k` codes the degree `ξ` at level `j`. -/
def Kt (j : ℕ) (k : Tt) (ξ : Deg) : Prop := Gd B ξ ∧ ev B k = lab B.K j (tc B.K ξ)
/-- Degrees given by a term. -/
abbrev nu (d : Tt) : ℕ → Deg := dc B (ev B d)
def lvR (j : ℕ) (k : Tt) : Prop := j + 2 < N ∧ ∃ ξ, ξ ≠ .nil ∧ Kt B (j + 2) k ξ
def TT : Type := {x : Tt // x.isO ∧ Lg B β x}
variable {B β}
def RT (n : ℕ) (ds : TT B β) : Ln.Rl (TT B β) where
  V x := ∃ q, x.1 = sg q ∧ q.isC
  Nx x := ∃ m, x.1 = sg (nx m)
  lt x y := ev B x.1 < ev B y.1
  Bt t s := ((∃ q, t.1 = sg q ∧ q.isC) ∧ ∃ q, s.1 = sg q ∧ q.isC) ∧ ev B s.1 < ev B t.1 ∧ ∀ π d a, s.1 = sg (ps π d a) → ev B t.1 < ev B π
  Bl t η := ∃ p q, t.1 = sg p ∧ η.1 = sg q ∧ q ∈ anL p
  dg t d := (∃ π a, t.1 = sg (ps π d.1 a)) ∨ (∃ m, t.1 = sg (nx m)) ∧ d = ds
  Cm x d := ∃ q ∈ cmL x.1, d.1 = sg q
  ar t d := ∃ p, t.1 = sg p ∧ ∃ q ∈ arL p, d.1 = sg q
  Sc t d := ∃ π e a, t.1 = sg (ps π e a) ∧ ∃ q, (q ∈ sbL B (ev B t.1) π ∨ q ∈ sbL B (ev B t.1) e ∨ q ∈ sbL B (ev B t.1) a) ∧ d.1 = sg q
  st t a := ∃ π d, t.1 = sg (ps π d a.1)
  LE x e := ∀ q, Mem q x.1 → ev B (ex q) ≤ ev B e.1
  Sm y x := y.1.sz < x.1.sz
  ix t π := ∃ p d a, t.1 = sg (ps p d a) ∧ π.1 = sg p
  Hs θ c := (∃ q, θ.1 = sg q ∧ q.isC) ∧ ∀ π d a, ps π d a ∈ sbL B (ev B θ.1) c.1 → ev B a < ev B c.1
  Ky d k := Vq B (ev B d.1) ∧ ∃ q, Mem q d.1 ∧ k.1 = sg q
  Cf d c := Vq B (ev B d.1) ∧ ev B c.1 ∈ cfs N (nu B d.1)
  Lw d k := Vq B (ev B d.1) ∧ ∃ j ξ, 2 ≤ j ∧ j < N ∧ ξ ≠ .nil ∧ Kt B j k.1 ξ ∧ (Dg.Lt N (nu B d.1) j ξ ∨ ∀ i, j ≤ i → i < N → nu B d.1 i = .nil)
  ll i k := ∃ j j', j < j' ∧ lvR B j i.1 ∧ lvR B j' k.1
  Tp c k := Zz B.K ≤ ev B c.1 ∧ Kt B (N - 1) k.1 (.sn .nil .nil (ev B c.1))
  Cr θ c d := (∃ q, θ.1 = sg q ∧ q.isC) ∧ ∃ q ∈ crL B (ev B θ.1) c.1, d.1 = sg q
  Sn y e z := ∃ q, z.1 = snoc y.1 q ∧ e.1 = ex q
  Sb θ c d := (∃ q, θ.1 = sg q ∧ q.isC) ∧ ∃ q ∈ sbL B (ev B θ.1) c.1, d.1 = sg q
  Up m c k := Vq B (ev B m.1) ∧ Zz B.K ≤ ev B c.1 ∧ ∃ j, 2 ≤ j ∧ j + 1 < N ∧ nu B m.1 (j + 1) ≠ .nil ∧ (∀ i, j + 1 < i → i < N → nu B m.1 i = .nil) ∧
    Kt B j k.1 (.sn (nu B m.1 j) (nu B m.1 (j + 1)) (ev B c.1))
  Bd k x := k ≤ n ∧ ev B x.1 < tow B k
  Lv j k := lvR B j k.1
  kk := ⟨sg kk, trivial, lg_one trivial trivial⟩
  z0 := ⟨oo, trivial, trivial⟩

section
variable {t u : Ordinal.{0}}
theorem ev_sg (q : Tt) : ev B (sg q) = ev B q := ev_one q
theorem sg_inj {p q : Tt} (h : sg p = sg q) : p = q := by injection h
theorem sg_L {q : Tt} (h : q.isP) (hL : Lg B β q) : (sg q).isO ∧ Lg B β (sg q) := ⟨trivial, lg_one h hL⟩
theorem L_sg {q : Tt} (h : Lg B β (sg q)) : q.isP ∧ Lg B β q := ⟨h.1, h.2.1⟩
theorem T_eq {x y : TT B β} (h : ev B x.1 = ev B y.1) : x = y := Subtype.ext (ev_inj x.2.2 y.2.2 x.2.1 y.2.1 h)

/-! ## Lists of collapses -/
theorem isC_sz (q : Tt) : 0 < q.sz := q.sz_pos
theorem cmL_L : ∀ {x q : Tt}, Lg B β x → q ∈ cmL x → q.isC ∧ Lg B β q ∧ q.sz ≤ x.sz := by
  intro x
  induction x with
  | cons p r i1 i2 =>
    intro q hx h
    simp only [cmL, List.mem_append] at h; simp only [Tt.sz]
    rcases h with h | h
    · obtain ⟨h1, h2, h3⟩ := i1 hx.2.1 h; exact ⟨h1, h2, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := i2 hx.2.2.2.1 h; exact ⟨h1, h2, by omega⟩
  | w x ih => intro q hx h; obtain ⟨h1, h2, h3⟩ := ih hx.2.1 h; exact ⟨h1, h2, by simp only [Tt.sz]; omega⟩
  | nx m _ => intro q hx h; simp only [cmL, List.mem_singleton] at h; subst h; exact ⟨trivial, hx, le_rfl⟩
  | ps π d s _ _ _ => intro q hx h; simp only [cmL, List.mem_singleton] at h; subst h; exact ⟨trivial, hx, le_rfl⟩
  | _ => intro q _ h; simp [cmL] at h
theorem cmL_C {p : Tt} (h : p.isC) : cmL p = [p] := by cases p <;> first | rfl | exact absurd h id
theorem crL_L : ∀ {x q : Tt}, Lg B β x → q ∈ crL B t x → q.isC ∧ Lg B β q ∧ ev B q < t ∧ q.sz ≤ x.sz := by
  intro x
  induction x with
  | cons p r i1 i2 =>
    intro q hx h
    simp only [crL, List.mem_append] at h; simp only [Tt.sz]
    rcases h with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := i1 hx.2.1 h; exact ⟨h1, h2, h3, by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := i2 hx.2.2.2.1 h; exact ⟨h1, h2, h3, by omega⟩
  | w x ih => intro q hx h; obtain ⟨h1, h2, h3, h4⟩ := ih hx.2.1 h; exact ⟨h1, h2, h3, by simp only [Tt.sz]; omega⟩
  | nx m ih =>
    intro q hx h
    simp only [crL] at h
    split_ifs at h with h0
    · simp only [List.mem_singleton] at h; subst h; exact ⟨trivial, hx, h0, le_rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih hx.2.1 h; exact ⟨h1, h2, h3, by simp only [Tt.sz]; omega⟩
  | ps π d s i1 i2 i3 =>
    intro q hx h
    have hx' := lg_ps.1 hx
    simp only [crL] at h
    split_ifs at h with h0
    · simp only [List.mem_singleton] at h; subst h; exact ⟨trivial, hx, h0, le_rfl⟩
    · simp only [List.mem_append] at h; simp only [Tt.sz]
      rcases h with (h | h) | h
      · obtain ⟨h1, h2, h3, h4⟩ := i1 hx'.pL h; exact ⟨h1, h2, h3, by omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := i2 hx'.dL h; exact ⟨h1, h2, h3, by omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := i3 hx'.sL h; exact ⟨h1, h2, h3, by omega⟩
  | _ => intro q _ h; simp [crL] at h
theorem sbL_L : ∀ {x q : Tt}, Lg B β x → q ∈ sbL B t x → q.isC ∧ Lg B β q ∧ t ≤ ev B q ∧ q.sz ≤ x.sz := by
  intro x
  induction x with
  | cons p r i1 i2 =>
    intro q hx h
    simp only [sbL, List.mem_append] at h; simp only [Tt.sz]
    rcases h with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := i1 hx.2.1 h; exact ⟨h1, h2, h3, by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := i2 hx.2.2.2.1 h; exact ⟨h1, h2, h3, by omega⟩
  | w x ih => intro q hx h; obtain ⟨h1, h2, h3, h4⟩ := ih hx.2.1 h; exact ⟨h1, h2, h3, by simp only [Tt.sz]; omega⟩
  | nx m ih =>
    intro q hx h
    simp only [sbL] at h
    split_ifs at h with h0
    · simp at h
    · simp only [List.mem_cons] at h; simp only [Tt.sz]
      rcases h with rfl | h
      · exact ⟨trivial, hx, not_lt.1 h0, by simp only [Tt.sz]; omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih hx.2.1 h; exact ⟨h1, h2, h3, by omega⟩
  | ps π d s i1 i2 i3 =>
    intro q hx h
    have hx' := lg_ps.1 hx
    simp only [sbL] at h
    split_ifs at h with h0
    · simp at h
    · simp only [List.mem_cons, List.mem_append] at h; simp only [Tt.sz]
      rcases h with rfl | (h | h) | h
      · exact ⟨trivial, hx, not_lt.1 h0, by simp only [Tt.sz]; omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := i1 hx'.pL h; exact ⟨h1, h2, h3, by omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := i2 hx'.dL h; exact ⟨h1, h2, h3, by omega⟩
      · obtain ⟨h1, h2, h3, h4⟩ := i3 hx'.sL h; exact ⟨h1, h2, h3, by omega⟩
  | _ => intro q _ h; simp [sbL] at h
/-- Decomposition through the maximal collapses. -/
theorem cr_cm : ∀ {x e : Tt}, e ∈ crL B t x ↔ ∃ q ∈ cmL x, e ∈ crL B t q := by
  intro x
  induction x with
  | cons p r i1 i2 =>
    intro e; simp only [crL, cmL, List.mem_append, i1, i2]
    exact ⟨fun h => h.elim (fun ⟨q, h1, h2⟩ => ⟨q, Or.inl h1, h2⟩) fun ⟨q, h1, h2⟩ => ⟨q, Or.inr h1, h2⟩, fun ⟨q, h1, h2⟩ => h1.imp (fun h => ⟨q, h, h2⟩) fun h => ⟨q, h, h2⟩⟩
  | w x ih => intro e; exact ih
  | nx m _ => intro e; simp only [cmL, List.mem_singleton, exists_eq_left]
  | ps π d s _ _ _ => intro e; simp only [cmL, List.mem_singleton, exists_eq_left]
  | _ => intro e; simp [crL, cmL]
theorem sb_cm : ∀ {x e : Tt}, e ∈ sbL B t x ↔ ∃ q ∈ cmL x, e ∈ sbL B t q := by
  intro x
  induction x with
  | cons p r i1 i2 =>
    intro e; simp only [sbL, cmL, List.mem_append, i1, i2]
    exact ⟨fun h => h.elim (fun ⟨q, h1, h2⟩ => ⟨q, Or.inl h1, h2⟩) fun ⟨q, h1, h2⟩ => ⟨q, Or.inr h1, h2⟩, fun ⟨q, h1, h2⟩ => h1.imp (fun h => ⟨q, h, h2⟩) fun h => ⟨q, h, h2⟩⟩
  | w x ih => intro e; exact ih
  | nx m _ => intro e; simp only [cmL, List.mem_singleton, exists_eq_left]
  | ps π d s _ _ _ => intro e; simp only [cmL, List.mem_singleton, exists_eq_left]
  | _ => intro e; simp [sbL, cmL]
/-- A collapse `≥ t` is decomposed into its arguments. -/
theorem cr_ar {q e : Tt} (hq : q.isC) (h : ¬ ev B q < t) : e ∈ crL B t q ↔ ∃ a ∈ arL q, e ∈ crL B t a := by
  cases q with
  | nx m => rw [crL, if_neg h, cr_cm]; rfl
  | ps π d s =>
    rw [crL, if_neg h]; simp only [List.mem_append, arL]
    rw [cr_cm (x := π), cr_cm (x := d), cr_cm (x := s)]
    constructor
    · rintro ((⟨a, h1, h2⟩ | ⟨a, h1, h2⟩) | ⟨a, h1, h2⟩)
      exacts [⟨a, Or.inl (Or.inl h1), h2⟩, ⟨a, Or.inl (Or.inr h1), h2⟩, ⟨a, Or.inr h1, h2⟩]
    · rintro ⟨a, (h1 | h1) | h1, h2⟩
      exacts [Or.inl (Or.inl ⟨a, h1, h2⟩), Or.inl (Or.inr ⟨a, h1, h2⟩), Or.inr ⟨a, h1, h2⟩]
  | _ => exact absurd hq id
theorem sb_ar {q e : Tt} (hq : q.isC) (h : ¬ ev B q < t) : e ∈ sbL B t q ↔ e = q ∨ ∃ a ∈ arL q, e ∈ sbL B t a := by
  cases q with
  | nx m => rw [sbL, if_neg h, List.mem_cons, sb_cm]; rfl
  | ps π d s =>
    rw [sbL, if_neg h]; simp only [List.mem_append, List.mem_cons, arL]
    rw [sb_cm (x := π), sb_cm (x := d), sb_cm (x := s)]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ((⟨a, h1, h2⟩ | ⟨a, h1, h2⟩) | ⟨a, h1, h2⟩)
      exacts [⟨a, Or.inl (Or.inl h1), h2⟩, ⟨a, Or.inl (Or.inr h1), h2⟩, ⟨a, Or.inr h1, h2⟩]
    · rintro ⟨a, (h1 | h1) | h1, h2⟩
      exacts [Or.inl (Or.inl ⟨a, h1, h2⟩), Or.inl (Or.inr ⟨a, h1, h2⟩), Or.inr ⟨a, h1, h2⟩]
  | _ => exact absurd hq id
theorem cr_lt {q : Tt} (hq : q.isC) (h : ev B q < t) : crL B t q = [q] := by
  cases q <;> first | exact absurd hq id | (rw [crL, if_pos h])
theorem sb_lt {q : Tt} (hq : q.isC) (h : ev B q < t) : sbL B t q = [] := by
  cases q <;> first | exact absurd hq id | (rw [sbL, if_pos h])
theorem arL_L {p a : Tt} (hp : p.isC) (h : Lg B β p) (ha : a ∈ arL p) : a.isC ∧ Lg B β a ∧ a.sz < p.sz := by
  cases p with
  | nx m => obtain ⟨h1, h2, h3⟩ := cmL_L h.2.1 ha; exact ⟨h1, h2, by simp only [Tt.sz]; omega⟩
  | ps π d s =>
    have h' := lg_ps.1 h
    simp only [arL, List.mem_append] at ha; simp only [Tt.sz]
    rcases ha with (ha | ha) | ha
    · obtain ⟨h1, h2, h3⟩ := cmL_L h'.pL ha; exact ⟨h1, h2, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := cmL_L h'.dL ha; exact ⟨h1, h2, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := cmL_L h'.sL ha; exact ⟨h1, h2, by omega⟩
  | _ => exact absurd hp id
/-- Transitivity: arguments of decomposed collapses. -/
theorem sb_step : ∀ n : ℕ, ∀ {x q a : Tt}, x.sz ≤ n → Lg B β x → q ∈ sbL B t x → a ∈ arL q → (ev B a < t → a ∈ crL B t x) ∧ (t ≤ ev B a → a ∈ sbL B t x) := by
  intro n
  induction n with
  | zero => intro x q a h; have := x.sz_pos; omega
  | succ n ih =>
    intro x q a hn hx hq ha
    obtain ⟨p, hp, hqp⟩ := sb_cm.1 hq
    obtain ⟨pC, pL, psz⟩ := cmL_L hx hp
    have hpt : ¬ ev B p < t := fun h => by rw [sb_lt pC h] at hqp; simp at hqp
    suffices h : (ev B a < t → a ∈ crL B t p) ∧ (t ≤ ev B a → a ∈ sbL B t p) from
      ⟨fun h1 => cr_cm.2 ⟨p, hp, h.1 h1⟩, fun h1 => sb_cm.2 ⟨p, hp, h.2 h1⟩⟩
    rcases (sb_ar pC hpt).1 hqp with rfl | ⟨b, hb, hqb⟩
    · obtain ⟨aC, aL, _⟩ := arL_L pC pL ha
      exact ⟨fun h1 => (cr_ar pC hpt).2 ⟨a, ha, by rw [cr_lt aC h1]; exact List.mem_singleton_self a⟩,
        fun h1 => (sb_ar pC hpt).2 (Or.inr ⟨a, ha, (sb_ar aC (not_lt.2 h1)).2 (Or.inl rfl)⟩)⟩
    · obtain ⟨bC, bL, bs⟩ := arL_L pC pL hb
      obtain ⟨h1, h2⟩ := ih (x := b) (by omega) bL hqb ha
      exact ⟨fun h => (cr_ar pC hpt).2 ⟨b, hb, h1 h⟩, fun h => (sb_ar pC hpt).2 (Or.inr ⟨b, hb, h2 h⟩)⟩
/-- Decomposition with a larger base point `u ≥ t`. -/
theorem cr_up (htu : t ≤ u) : ∀ n : ℕ, ∀ {x e : Tt}, x.sz ≤ n → Lg B β x → e ∈ crL B t x → ∃ d ∈ crL B u x, (d = e ∧ ev B e < t) ∨ (t ≤ ev B d ∧ e ∈ crL B t d) := by
  intro n
  induction n with
  | zero => intro x e h; have := x.sz_pos; omega
  | succ n ih =>
    intro x e hn hx he
    obtain ⟨p, hp, hep⟩ := cr_cm.1 he
    obtain ⟨pC, pL, psz⟩ := cmL_L hx hp
    suffices h : ∃ d ∈ crL B u p, (d = e ∧ ev B e < t) ∨ (t ≤ ev B d ∧ e ∈ crL B t d) by
      obtain ⟨d, h1, h2⟩ := h; exact ⟨d, cr_cm.2 ⟨p, hp, h1⟩, h2⟩
    by_cases h1 : ev B p < t
    · rw [cr_lt pC h1, List.mem_singleton] at hep; subst hep
      exact ⟨e, by rw [cr_lt pC (h1.trans_le htu)]; exact List.mem_singleton_self e, Or.inl ⟨rfl, h1⟩⟩
    · by_cases h2 : ev B p < u
      · exact ⟨p, by rw [cr_lt pC h2]; exact List.mem_singleton_self p, Or.inr ⟨not_lt.1 h1, hep⟩⟩
      · obtain ⟨a, ha, hea⟩ := (cr_ar pC h1).1 hep
        obtain ⟨aC, aL, as⟩ := arL_L pC pL ha
        obtain ⟨d, h3, h4⟩ := ih (x := a) (by omega) aL hea
        exact ⟨d, (cr_ar pC h2).2 ⟨a, ha, h3⟩, h4⟩
/-- Parts found with a larger base point are found with a smaller one. -/
theorem cr_down (htu : t ≤ u) : ∀ n : ℕ, ∀ {x e : Tt}, x.sz ≤ n → Lg B β x → e ∈ crL B u x → (ev B e < t → e ∈ crL B t x) ∧ (t ≤ ev B e → e ∈ sbL B t x) := by
  intro n
  induction n with
  | zero => intro x e h; have := x.sz_pos; omega
  | succ n ih =>
    intro x e hn hx he
    obtain ⟨p, hp, hep⟩ := cr_cm.1 he
    obtain ⟨pC, pL, psz⟩ := cmL_L hx hp
    suffices h : (ev B e < t → e ∈ crL B t p) ∧ (t ≤ ev B e → e ∈ sbL B t p) from
      ⟨fun h1 => cr_cm.2 ⟨p, hp, h.1 h1⟩, fun h1 => sb_cm.2 ⟨p, hp, h.2 h1⟩⟩
    by_cases h2 : ev B p < u
    · rw [cr_lt pC h2, List.mem_singleton] at hep; subst hep
      exact ⟨fun h => by rw [cr_lt pC h]; exact List.mem_singleton_self e, fun h => (sb_ar pC (not_lt.2 h)).2 (Or.inl rfl)⟩
    · have h1 : ¬ ev B p < t := fun h => h2 (h.trans_le htu)
      obtain ⟨a, ha, hea⟩ := (cr_ar pC h2).1 hep
      obtain ⟨aC, aL, as⟩ := arL_L pC pL ha
      obtain ⟨h3, h4⟩ := ih (x := a) (by omega) aL hea
      exact ⟨fun h => (cr_ar pC h1).2 ⟨a, ha, h3 h⟩, fun h => (sb_ar pC h1).2 (Or.inr ⟨a, ha, h4 h⟩)⟩
/-- **Change of the base point** `t` to `u`, if no collapse is between them. -/
theorem rebase : ∀ n : ℕ, ∀ {x : Tt}, x.sz ≤ n → Lg B β x → (∀ d ∈ sbL B t x, u ≤ ev B d) → (∀ e ∈ crL B t x, ev B e < u) →
    (∀ e, e ∈ crL B u x ↔ e ∈ crL B t x) ∧ ∀ e, e ∈ sbL B u x ↔ e ∈ sbL B t x := by
  intro n
  induction n with
  | zero => intro x h; have := x.sz_pos; omega
  | succ n ih =>
    intro x hn hx h1 h2
    have key : ∀ p ∈ cmL x, (∀ e, e ∈ crL B u p ↔ e ∈ crL B t p) ∧ ∀ e, e ∈ sbL B u p ↔ e ∈ sbL B t p := by
      intro p hp
      obtain ⟨pC, pL, psz⟩ := cmL_L hx hp
      by_cases h3 : ev B p < t
      · have h4 : ev B p < u := h2 p (cr_cm.2 ⟨p, hp, by rw [cr_lt pC h3]; exact List.mem_singleton_self p⟩)
        rw [cr_lt pC h3, cr_lt pC h4, sb_lt pC h3, sb_lt pC h4]; exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      · have h4 : ¬ ev B p < u := not_lt.2 (h1 p (sb_cm.2 ⟨p, hp, (sb_ar pC h3).2 (Or.inl rfl)⟩))
        have h5 : ∀ a ∈ arL p, (∀ e, e ∈ crL B u a ↔ e ∈ crL B t a) ∧ ∀ e, e ∈ sbL B u a ↔ e ∈ sbL B t a := fun a ha => by
          obtain ⟨aC, aL, as⟩ := arL_L pC pL ha
          exact ih (by omega) aL (fun d hd => h1 d (sb_cm.2 ⟨p, hp, (sb_ar pC h3).2 (Or.inr ⟨a, ha, hd⟩)⟩)) fun e he => h2 e (cr_cm.2 ⟨p, hp, (cr_ar pC h3).2 ⟨a, ha, he⟩⟩)
        refine ⟨fun e => ?_, fun e => ?_⟩
        · rw [cr_ar pC h3, cr_ar pC h4]; exact exists_congr fun a => and_congr_right fun ha => (h5 a ha).1 e
        · rw [sb_ar pC h3, sb_ar pC h4]; exact or_congr Iff.rfl (exists_congr fun a => and_congr_right fun ha => (h5 a ha).2 e)
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [cr_cm, cr_cm]; exact exists_congr fun p => and_congr_right fun hp => (key p hp).1 e
    · rw [sb_cm, sb_cm]; exact exists_congr fun p => and_congr_right fun hp => (key p hp).2 e
/-- A nonempty list has an element of largest value. -/
theorem lmax : ∀ {l : List Tt} {a : Tt}, a ∈ l → ∃ m ∈ l, ∀ b ∈ l, ev B b ≤ ev B m := by
  intro l
  induction l with
  | nil => intro a h; simp at h
  | cons x l ih =>
    intro a _
    rcases l with _ | ⟨y, l⟩
    · exact ⟨x, List.mem_singleton_self x, fun b hb => by rw [List.mem_singleton.1 hb]⟩
    · obtain ⟨m, h1, h2⟩ := ih (List.mem_cons_self (a := y))
      rcases le_total (ev B x) (ev B m) with h3 | h3
      · refine ⟨m, List.mem_cons_of_mem _ h1, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [h3, h2 b hb]
      · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [le_rfl, (h2 b hb).trans h3]
end
end ROCF.Nt
end
