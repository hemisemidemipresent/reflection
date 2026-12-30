import ReflectionOCF.UpperBound.Main

/-!
# A notation system for the collapsing functions, for every `N ≥ 3`

`Tt`: terms, one sort. `ev`: values in the ordinals, for a fixed `K`. A degree is coded by a term `d`: `ps π d s` has the value `ψ_π^ν(s)` with `code ν = ev d`. `Lg β`: legal
terms in which all stages are `< β`: normal forms, and only admissible collapses with proper values. `ev_inj`: legal terms with the same value are equal.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive Tt
  | oo
  | cons (p r : Tt)
  | kk
  | w (x : Tt)
  | nx (m : Tt)
  | ps (π d s : Tt)
namespace Tt
def isO : Tt → Prop
  | oo => True
  | cons _ _ => True
  | _ => False
def isC : Tt → Prop
  | nx _ => True
  | ps _ _ _ => True
  | _ => False
def isP : Tt → Prop
  | kk => True
  | w _ => True
  | nx _ => True
  | ps _ _ _ => True
  | _ => False
def sz : Tt → ℕ
  | oo => 1
  | cons p r => p.sz + r.sz + 1
  | kk => 1
  | w x => x.sz + 1
  | nx m => m.sz + 1
  | ps π d s => π.sz + d.sz + s.sz + 1
theorem sz_pos : ∀ x : Tt, 0 < x.sz := fun x => by cases x <;> simp [sz]
/-- Principal terms in a sum. -/
def Mem (q : Tt) : Tt → Prop
  | cons p r => q = p ∨ Mem q r
  | _ => False
theorem isC.isP : ∀ {p : Tt}, p.isC → p.isP
  | nx _, _ => trivial
  | ps _ _ _, _ => trivial
end Tt
open Tt

variable {N : ℕ} (B : Big N)
/-- Sequences of degrees that have codes. -/
def Vc (ν : ℕ → Deg) : Prop := (∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz B.K ≤ c) ∧ ∀ i, ¬ (2 ≤ i ∧ i < N) → ν i = .nil
def Vq (u : Ordinal.{0}) : Prop := ∃ ν, Vc B ν ∧ Own.code N B.K ν = u
open Classical in
/-- The sequence with code `u`. -/
def dc (u : Ordinal.{0}) : ℕ → Deg := if h : Vq B u then h.choose else fun _ => .nil
theorem dc_spec {u : Ordinal.{0}} (h : Vq B u) : Vc B (dc B u) ∧ Own.code N B.K (dc B u) = u := by unfold dc; rw [dif_pos h]; exact h.choose_spec
theorem Kpos : 0 < B.K := B.rg.limit.pos
theorem vc_ext {ν μ : ℕ → Deg} (h1 : Vc B ν) (h2 : Vc B μ) (h : Own.code N B.K ν = Own.code N B.K μ) : ν = μ := by
  funext i
  by_cases hi : 2 ≤ i ∧ i < N
  · exact code_inj (Kpos B) h1.1 h2.1 h i hi.1 hi.2
  · rw [h1.2 i hi, h2.2 i hi]
theorem dc_code {ν : ℕ → Deg} (h : Vc B ν) : dc B (Own.code N B.K ν) = ν := vc_ext B (dc_spec B ⟨ν, h, rfl⟩).1 h (dc_spec B ⟨ν, h, rfl⟩).2
theorem vc_nil : Vc B fun _ => .nil := ⟨fun _ _ _ _ h => absurd h id, fun _ _ => rfl⟩
theorem dc_zero : dc B 0 = fun _ => .nil := by have := dc_code B (vc_nil B); rwa [code_nil] at this

def ev : Tt → Ordinal.{0}
  | oo => 0
  | cons p r => ev p ♯ ev r
  | kk => B.K
  | w x => ω ^ ev x
  | nx m => nxt (ev m)
  | ps π d s => psi N B.K (ev π) (dc B (ev d)) (ev s)
/-- Legal terms with stages `< β`. -/
def Lg (β : Ordinal.{0}) : Tt → Prop
  | oo => True
  | cons p r => p.isP ∧ Lg β p ∧ r.isO ∧ Lg β r ∧ ∀ q, Mem q r → ev B q ≤ ev B p
  | kk => True
  | w x => x.isO ∧ Lg β x ∧ B.K < ev B x
  | nx m => m.isO ∧ Lg β m ∧ ev B m < B.K ∧ (m = oo ∨ ∃ q, m = cons q oo ∧ q.isC ∧ IsCd (ev B q))
  | ps π d s => π.isP ∧ Lg β π ∧ d.isO ∧ Lg β d ∧ s.isO ∧ Lg β s ∧ RegK B.K (ev B π) ∧ Vq B (ev B d) ∧ AdmK N B.K (ev B π) (dc B (ev B d)) (ev B s) ∧
      psi N B.K (ev B π) (dc B (ev B d)) (ev B s) < ev B π ∧ ev B s < β

structure PsL (β : Ordinal.{0}) (π d s : Tt) : Prop where
  pP : π.isP
  pL : Lg B β π
  dO : d.isO
  dL : Lg B β d
  sO : s.isO
  sL : Lg B β s
  rg : RegK B.K (ev B π)
  vq : Vq B (ev B d)
  ad : AdmK N B.K (ev B π) (dc B (ev B d)) (ev B s)
  lt : psi N B.K (ev B π) (dc B (ev B d)) (ev B s) < ev B π
  sb : ev B s < β

section
variable {B} {β : Ordinal.{0}} {t : Ordinal.{0}}
theorem lg_ps {π d s : Tt} : Lg B β (ps π d s) ↔ PsL B β π d s :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩, fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k⟩⟩
theorem PsL.cand {π d s : Tt} (h : PsL B β π d s) : Cand N (Hc N B.K) (H N B.K (st (ev B s) (ev B d))) (ev B π) (dc B (ev B d)) (ev B s) (ev B (ps π d s)) := by
  have := psi_cand h.lt; rwa [(dc_spec B h.vq).2] at this
theorem Kcd : IsCd B.K := B.rg.cd
theorem K_eq : ω ^ B.K = B.K := Kcd.np.1
theorem ev_C {p : Tt} (hp : p.isC) (h : Lg B β p) : ev B p < B.K := by
  cases p with
  | nx m => exact B.nx h.2.2.1
  | ps π d s => have h := lg_ps.1 h; exact h.lt.trans_le h.rg.2
  | _ => exact absurd hp id
theorem ev_ap {p : Tt} (hp : p.isP) (h : Lg B β p) : ∃ e : Ordinal.{0}, ev B p = ω ^ e := by
  cases p with
  | kk => exact ⟨_, K_eq.symm⟩
  | w x => exact ⟨_, rfl⟩
  | nx m => exact ⟨_, (rg_nxt _).sc.eq.symm⟩
  | ps π d s => exact psi_ap (lg_ps.1 h).rg
  | _ => exact absurd hp id
theorem ev_pos {p : Tt} (hp : p.isP) (h : Lg B β p) : 0 < ev B p := by obtain ⟨e, h⟩ := ev_ap hp h; rw [h]; exact opow_pos _ omega0_pos
theorem ev_np {p : Tt} (hp : p.isP) (h : Lg B β p) : NP (ev B p) := by obtain ⟨e, h⟩ := ev_ap hp h; rw [h]; exact np_pow e
theorem ev_wK {x : Tt} (h : Lg B β (w x)) : B.K < ev B (w x) := lt_pow h.2.2
theorem ev_one (p : Tt) : ev B (cons p oo) = ev B p := nadd_zero _
theorem Lg.mono {γ : Ordinal.{0}} (hβ : β ≤ γ) : ∀ {x : Tt}, Lg B β x → Lg B γ x := by
  intro x
  induction x with
  | oo => exact id
  | kk => exact id
  | cons p r i1 i2 => exact fun ⟨a, b, c, d, e⟩ => ⟨a, i1 b, c, i2 d, e⟩
  | w x i => exact fun ⟨a, b, c⟩ => ⟨a, i b, c⟩
  | nx m i => exact fun ⟨a, b, c⟩ => ⟨a, i b, c⟩
  | ps π d s i1 i2 i3 => exact fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨a, i1 b, c, i2 d, e, i3 f, g, h, i, j, k.trans_le hβ⟩

/-! ## Sums -/
theorem Mem.lg {q : Tt} : ∀ {x : Tt}, Lg B β x → Mem q x → q.isP ∧ Lg B β q
  | cons p r, h, h1 => by
    rcases h1 with rfl | h1
    exacts [⟨h.1, h.2.1⟩, Mem.lg h.2.2.2.1 h1]
theorem Mem.sz {q : Tt} : ∀ {x : Tt}, Mem q x → q.sz < x.sz
  | cons p r, h1 => by
    simp only [Tt.sz]
    rcases h1 with rfl | h1
    · omega
    · have := Mem.sz h1; omega
theorem Mem.O {q : Tt} : ∀ {x : Tt}, Mem q x → x.isO
  | cons p r, h1 => trivial
theorem lg_one {p : Tt} (hp : p.isP) (h : Lg B β p) : Lg B β (cons p oo) := ⟨hp, h, trivial, trivial, fun _ h => absurd h id⟩
theorem pc_ev {u : Ordinal.{0}} : ∀ {x : Tt}, x.isO → Lg B β x → (Pc (ev B x) u ↔ ∃ q, Mem q x ∧ u = ev B q)
  | oo, _, _ => ⟨fun h => (pc_zero h).elim, fun ⟨_, h, _⟩ => absurd h id⟩
  | cons p r, _, h => by
    obtain ⟨e, he⟩ := ev_ap h.1 h.2.1
    rw [ev, pc_add, pc_ev h.2.2.1 h.2.2.2.1]
    constructor
    · rintro (h1 | ⟨q, h1, h2⟩)
      · rw [he] at h1; exact ⟨p, Or.inl rfl, (pc_pow h1).trans he.symm⟩
      · exact ⟨q, Or.inr h1, h2⟩
    · rintro ⟨q, rfl | h1, rfl⟩
      · left; rw [he]; exact pc_self e
      · exact Or.inr ⟨q, h1, rfl⟩
theorem ev_lt_np {x : Tt} {u : Ordinal.{0}} (hu : NP u) (h0 : 0 < u) (hO : x.isO) (h : Lg B β x) (h1 : ∀ q, Mem q x → ev B q < u) : ev B x < u := by
  induction x with
  | oo => exact h0
  | cons p r _ ih => exact hu _ (h1 p (Or.inl rfl)) _ (ih h.2.2.1 h.2.2.2.1 fun q hq => h1 q (Or.inr hq))
  | _ => exact absurd hO id
theorem Mem.le {q x : Tt} (h : Lg B β x) (hq : Mem q x) : ev B q ≤ ev B x := by
  induction x with
  | cons p r _ ih =>
    rcases hq with rfl | hq
    exacts [le_self_nadd, (ih h.2.2.2.1 hq).trans le_nadd_self]
  | _ => exact absurd hq id
/-- Comparison of sums. -/
theorem lt_cons {p r q s : Tt} (h : Lg B β (cons p r)) (h' : Lg B β (cons q s)) :
    ev B (cons p r) < ev B (cons q s) ↔ ev B p < ev B q ∨ ev B p = ev B q ∧ ev B r < ev B s := by
  have key : ∀ {p r q s : Tt}, Lg B β (cons p r) → Lg B β (cons q s) → ev B p < ev B q → ev B (cons p r) < ev B (cons q s) := by
    intro p r q s h h' h1
    refine lt_of_lt_of_le ?_ (le_self_nadd (b := ev B s))
    exact ev_lt_np (ev_np h'.1 h'.2.1) (ev_pos h'.1 h'.2.1) trivial h fun a ha => by
      rcases ha with rfl | ha
      exacts [h1, (h.2.2.2.2 a ha).trans_lt h1]
  rcases lt_trichotomy (ev B p) (ev B q) with h1 | h1 | h1
  · exact ⟨fun _ => Or.inl h1, fun _ => key h h' h1⟩
  · rw [ev, ev, h1]
    exact ⟨fun h2 => Or.inr ⟨rfl, (nadd_lt_nadd_iff_left _).1 h2⟩, fun h2 => h2.elim (fun h => absurd h (lt_irrefl _)) fun h => nadd_lt_nadd_left h.2 _⟩
  · exact ⟨fun h2 => absurd h2 (key h' h h1).not_lt, fun h2 => h2.elim (fun h => absurd h h1.not_lt) fun h => absurd h.1 h1.ne'⟩

/-! ## Uniqueness of terms -/
theorem cd_of {m : Tt} (h : Lg B β (nx m)) : ev B m = 0 ∨ IsCd (ev B m) := by
  rcases h.2.2.2 with h | ⟨q, rfl, _, h⟩
  · left; rw [h]; rfl
  · right; rwa [ev_one]
theorem nxt_inj' {x y : Ordinal.{0}} (hx : x = 0 ∨ IsCd x) (hy : y = 0 ∨ IsCd y) (h : nxt x = nxt y) : x = y := by
  have key : ∀ {y : Ordinal.{0}}, IsCd y → nxt 0 = nxt y → False := fun {y} hy h => absurd ((lt_nxt y).trans_eq h.symm) (not_lt.2 hy.2)
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · exact (key hy h).elim
  · exact (key hx h.symm).elim
  · have := nxt_inj (rg_nxt 0) hx.2 h; rwa [hx.1, hy.1] at this
theorem ev_inj' : ∀ {x y : Tt}, Lg B β x → Lg B β y → ((x.isO ∧ y.isO) ∨ (x.isP ∧ y.isP)) → ev B x = ev B y → x = y := by
  intro x
  -- values of different kinds
  have kw : ∀ {p q : Tt}, Lg B β (w p) → (q.isC ∨ q = kk) → Lg B β q → ev B (w p) ≠ ev B q := by
    rintro p q h (h1 | rfl) h2 e
    · exact absurd (ev_wK h) (not_lt.2 (e ▸ (ev_C h1 h2).le))
    · exact (ev_wK h).ne' e
  have kC : ∀ {q : Tt}, q.isC → Lg B β q → ev B kk ≠ ev B q := fun h1 h2 e => (ev_C h1 h2).ne e.symm
  have np : ∀ {m π d s : Tt}, Lg B β (nx m) → Lg B β (ps π d s) → ev B (nx m) ≠ ev B (ps π d s) := fun h h' e => by
    have h' := lg_ps.1 h'
    exact psi_nxt h'.rg h'.lt (lt_of_lt_of_eq (lt_nxt _) (show nxt _ = _ from e)) (show nxt _ = _ from e)
  induction x with
  | oo =>
    intro y _ hy hO e
    cases y with
    | oo => rfl
    | cons q s => exact absurd e (lt_of_lt_of_le (ev_pos hy.1 hy.2.1) le_self_nadd).ne
    | _ => rcases hO with h | h <;> exact absurd h (by simp [isO, isP])
  | cons p r i1 i2 =>
    intro y hx hy hO e
    cases y with
    | oo => exact absurd e.symm (lt_of_lt_of_le (ev_pos hx.1 hx.2.1) le_self_nadd).ne
    | cons q s =>
      have e1 : ev B p = ev B q := by
        rcases lt_trichotomy (ev B p) (ev B q) with h1 | h1 | h1
        exacts [absurd e ((lt_cons hx hy).2 (Or.inl h1)).ne, h1, absurd e ((lt_cons hy hx).2 (Or.inl h1)).ne']
      rw [i1 hx.2.1 hy.2.1 (Or.inr ⟨hx.1, hy.1⟩) e1, i2 hx.2.2.2.1 hy.2.2.2.1 (Or.inl ⟨hx.2.2.1, hy.2.2.1⟩) (by rw [ev, ev, e1] at e; exact nadd_left_cancel e)]
    | _ => rcases hO with h | h <;> exact absurd h (by simp [isO, isP])
  | kk =>
    intro y hx hy hO e
    cases y with
    | kk => rfl
    | w x => exact absurd e.symm (kw hy (Or.inr rfl) trivial)
    | nx m => exact absurd e (kC (q := nx m) trivial hy)
    | ps π d s => exact absurd e (kC (q := ps π d s) trivial hy)
    | _ => rcases hO with h | h <;> exact absurd h (by simp [isO, isP])
  | w x ih =>
    intro y hx hy hO e
    cases y with
    | kk => exact absurd e (kw hx (Or.inr rfl) trivial)
    | w y => rw [ih hx.2.1 hy.2.1 (Or.inl ⟨hx.1, hy.1⟩) ((opow_right_inj one_lt_omega0).1 e)]
    | nx m => exact absurd e (kw (q := nx m) hx (Or.inl trivial) hy)
    | ps π d s => exact absurd e (kw (q := ps π d s) hx (Or.inl trivial) hy)
    | _ => rcases hO with h | h <;> exact absurd h (by simp [isO, isP])
  | nx m ih =>
    intro y hx hy hO e
    cases y with
    | kk => exact absurd e.symm (kC (q := nx m) trivial hx)
    | w y => exact absurd e.symm (kw (q := nx m) hy (Or.inl trivial) hx)
    | nx m' => rw [ih hx.2.1 hy.2.1 (Or.inl ⟨hx.1, hy.1⟩) (nxt_inj' (cd_of hx) (cd_of hy) e)]
    | ps π d s => exact absurd e (np hx hy)
    | _ => rcases hO with h | h <;> exact absurd h (by simp [isO, isP])
  | ps π d s i1 i2 i3 =>
    intro y hx hy hO e
    cases y with
    | kk => exact absurd e.symm (kC (q := ps π d s) trivial hx)
    | w y => exact absurd e.symm (kw (q := ps π d s) hy (Or.inl trivial) hx)
    | nx m' => exact absurd e.symm (np hy hx)
    | ps π' d' s' =>
      have h1 := lg_ps.1 hx; have h2 := lg_ps.1 hy
      obtain ⟨e1, e2, e3⟩ := psi_inj h1.rg h2.rg h1.ad h2.ad h1.lt h2.lt e
      have e4 : ev B d = ev B d' := by rw [← (dc_spec B h1.vq).2, ← (dc_spec B h2.vq).2]; exact code_congr e3
      rw [i1 h1.pL h2.pL (Or.inr ⟨h1.pP, h2.pP⟩) e1, i2 h1.dL h2.dL (Or.inl ⟨h1.dO, h2.dO⟩) e4, i3 h1.sL h2.sL (Or.inl ⟨h1.sO, h2.sO⟩) e2]
    | _ => rcases hO with h | h <;> exact absurd h (by simp [isO, isP])
theorem ev_inj {x y : Tt} (hx : Lg B β x) (hy : Lg B β y) (h1 : x.isO) (h2 : y.isO) (e : ev B x = ev B y) : x = y := ev_inj' hx hy (Or.inl ⟨h1, h2⟩) e
theorem evP_inj {x y : Tt} (hx : Lg B β x) (hy : Lg B β y) (h1 : x.isP) (h2 : y.isP) (e : ev B x = ev B y) : x = y := ev_inj' hx hy (Or.inr ⟨h1, h2⟩) e

/-! ## Codes and hulls -/
variable {s : Own.Stg} {η : Ordinal.{0}}
theorem rp_mem {X : Set Ordinal.{0}} : ∀ j, rp B.K j ∈ H N B.K s X
  | 0 => h_zero
  | j + 1 => h_add (rp_mem j) h_K
theorem Zz_mem {X : Set Ordinal.{0}} : Zz B.K ∈ H N B.K s X := B.Z_mem
theorem lab_mem {j : ℕ} {u : Ordinal.{0}} (hu : B.K < u) : lab B.K j u ∈ H N B.K s (Iio η) ↔ u ∈ H N B.K s (Iio η) := by
  constructor
  · intro h
    exact H_pow B.rg (fun _ => B.nx) hu ((H_add_iff B.rg.sc (comp_Iio η)).1 (H_pow B.rg (fun _ => B.nx) (exp_gt hu j) h)).1
  · exact fun h => h_pow (h_add (h_pow h hu) (rp_mem j)) (exp_gt hu j)
theorem labY_mem {j : ℕ} {u : Ordinal.{0}} (hu : B.K < u) : labY B.K j u ∈ H N B.K s (Iio η) ↔ u ∈ H N B.K s (Iio η) := by
  have hg : B.K < ω ^ u ♯ Zz B.K ♯ rp B.K j := (lt_opow_of hu).trans_le (le_self_nadd.trans le_self_nadd)
  constructor
  · intro h
    exact H_pow B.rg (fun _ => B.nx) hu ((H_add_iff B.rg.sc (comp_Iio η)).1 ((H_add_iff B.rg.sc (comp_Iio η)).1 (H_pow B.rg (fun _ => B.nx) hg h)).1).1
  · exact fun h => h_pow (h_add (h_add (h_pow h hu) Zz_mem) (rp_mem j)) hg
theorem tc_mem : ∀ {x : Deg}, (∀ c ∈ x.cf, Zz B.K ≤ c) → (tc B.K x ∈ H N B.K s (Iio η) ↔ ∀ c ∈ x.cf, c ∈ H N B.K s (Iio η))
  | .nil, _ => ⟨fun _ c h => absurd h id, fun _ => h_add h_K h_K⟩
  | .sn x y c, h => by
    have hc : B.K < c := (K_Zz (Kpos B)).trans_le (h c (Or.inr rfl))
    rw [tc, H_add_iff B.rg.sc (comp_Iio η), H_add_iff B.rg.sc (comp_Iio η), labY_mem (tc_gt (Kpos B) y), lab_mem hc,
      tc_mem fun d hd => h d (Or.inl (Or.inl hd)), tc_mem fun d hd => h d (Or.inl (Or.inr hd))]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ d ((hd | hd) | rfl)
      exacts [h1 d hd, h2 d hd, h3]
    · exact fun h1 => ⟨⟨fun d hd => h1 d (Or.inl (Or.inl hd)), fun d hd => h1 d (Or.inl (Or.inr hd))⟩, h1 c (Or.inr rfl)⟩
open Classical in
/-- A code is in a hull iff the coefficients are. -/
theorem code_mem {ν : ℕ → Deg} (h : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz B.K ≤ c) : Own.code N B.K ν ∈ H N B.K s (Iio η) ↔ ∀ c ∈ cfs N ν, c ∈ H N B.K s (Iio η) := by
  have key : ∀ n, n + 2 ≤ N ∨ n = 0 → (sqv B.K ν n ∈ H N B.K s (Iio η) ↔ ∀ i, 2 ≤ i → i < n + 2 → ∀ c ∈ (ν i).cf, c ∈ H N B.K s (Iio η)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ i h1 h2 => by omega, fun _ => h_zero⟩
    | succ n ih =>
      intro hn
      rw [sqv, H_add_iff B.rg.sc (comp_Iio η), ih (by omega)]
      have e : (if ν (n + 2) = .nil then 0 else lab B.K (n + 2) (tc B.K (ν (n + 2)))) ∈ H N B.K s (Iio η) ↔ ∀ c ∈ (ν (n + 2)).cf, c ∈ H N B.K s (Iio η) := by
        split_ifs with h1
        · rw [h1]; exact ⟨fun _ c h => absurd h id, fun _ => h_zero⟩
        · rw [lab_mem (tc_gt (Kpos B) _), tc_mem (h (n + 2) (by omega) (by omega))]
      rw [e]
      constructor
      · rintro ⟨h1, h2⟩ i hi hi' c hc
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h3 | rfl
        exacts [h1 i hi h3 c hc, h2 c hc]
      · exact fun h1 => ⟨fun i hi hi' => h1 i hi (by omega), h1 (n + 2) (by omega) (by omega)⟩
  rw [Own.code, key _ (by omega)]
  exact ⟨fun h1 c ⟨i, h2, h3, h4⟩ => h1 i h2 (by omega) c h4, fun h1 i h2 h3 c hc => h1 c ⟨i, h2, by have := B.h3; omega, hc⟩⟩

/-! ## Decomposition of terms -/
end
open Classical in
/-- Collapses `< t` in `x`, where collapses `≥ t` are decomposed. -/
def crL (t : Ordinal.{0}) : Tt → List Tt
  | oo => []
  | cons p r => crL t p ++ crL t r
  | kk => []
  | w x => crL t x
  | nx m => if ev B (nx m) < t then [nx m] else crL t m
  | ps π d s => if ev B (ps π d s) < t then [ps π d s] else crL t π ++ crL t d ++ crL t s
open Classical in
/-- The decomposed collapses. -/
def sbL (t : Ordinal.{0}) : Tt → List Tt
  | oo => []
  | cons p r => sbL t p ++ sbL t r
  | kk => []
  | w x => sbL t x
  | nx m => if ev B (nx m) < t then [] else nx m :: sbL t m
  | ps π d s => if ev B (ps π d s) < t then [] else ps π d s :: (sbL t π ++ sbL t d ++ sbL t s)
section
variable {B} {β : Ordinal.{0}} {t : Ordinal.{0}} {s0 : Own.Stg}
/-- **Membership in hulls.** -/
theorem hu {x : Tt} (hx : Lg B β x) : ev B x ∈ H N B.K s0 (Iio t) ↔ ∀ π d s, ps π d s ∈ sbL B t x → st (ev B s) (ev B d) < s0 := by
  induction x with
  | oo => exact ⟨fun _ _ _ _ h => by simp [sbL] at h, fun _ => h_zero⟩
  | kk => exact ⟨fun _ _ _ _ h => by simp [sbL] at h, fun _ => h_K⟩
  | cons p r i1 i2 =>
    rw [ev, H_add_iff B.rg.sc (comp_Iio t), i1 hx.2.1, i2 hx.2.2.2.1]
    simp only [sbL, List.mem_append]
    exact ⟨fun ⟨h1, h2⟩ π d s h => h.elim (h1 π d s) (h2 π d s), fun h => ⟨fun π d s h1 => h π d s (Or.inl h1), fun π d s h1 => h π d s (Or.inr h1)⟩⟩
  | w x ih =>
    rw [ev]; simp only [sbL]; rw [← ih hx.2.1]
    exact ⟨H_pow B.rg (fun _ => B.nx) hx.2.2, fun h => h_pow h hx.2.2⟩
  | nx m ih =>
    simp only [sbL]
    split_ifs with h1
    · exact ⟨fun _ _ _ _ h => by simp at h, fun _ => H_sub _ _ h1⟩
    · have : ev B (nx m) ∈ H N B.K s0 (Iio t) ↔ ev B m ∈ H N B.K s0 (Iio t) := by
        refine ⟨fun h => ?_, fun h => h_nxt h hx.2.2.1⟩
        rcases cd_of hx with h2 | h2
        · rw [h2]; exact h_zero
        · rw [← H_cm_Iio B.rg fun _ => B.nx] at h ⊢
          exact (H_cd B.rg (fun _ => B.nx) h).2 _ h2 rfl
      rw [this, ih hx.2.1]
      simp only [List.mem_cons, reduceCtorEq, false_or]
  | ps π d s i1 i2 i3 =>
    have h := lg_ps.1 hx
    obtain ⟨hv, hc⟩ := dc_spec B h.vq
    simp only [sbL]
    split_ifs with h1
    · exact ⟨fun _ _ _ _ h => by simp at h, fun _ => H_sub _ _ h1⟩
    · simp only [List.mem_cons, List.mem_append]
      have e : (∀ c ∈ cfs N (dc B (ev B d)), c ∈ H N B.K s0 (Iio t)) ↔ ev B d ∈ H N B.K s0 (Iio t) := by rw [← code_mem hv.1, hc]
      constructor
      · intro hm
        rcases psi_inv B.rg.sc h.rg h.ad h.lt hm with h2 | ⟨h2, h3, h4, h5⟩
        · exact absurd h2 h1
        · rw [hc] at h5
          rintro π' d' s' (h6 | (h6 | h6) | h6)
          · injection h6 with e1 e2 e3; rw [e2, e3]; exact h5
          · exact (i1 h.pL).1 h2 _ _ _ h6
          · exact (i2 h.dL).1 (e.1 h4) _ _ _ h6
          · exact (i3 h.sL).1 h3 _ _ _ h6
      · intro h2
        refine h_psi ((i1 h.pL).2 fun _ _ _ h3 => h2 _ _ _ (Or.inr (Or.inl (Or.inl h3)))) ((i3 h.sL).2 fun _ _ _ h3 => h2 _ _ _ (Or.inr (Or.inr h3))) h.rg
          (e.2 ((i2 h.dL).2 fun _ _ _ h3 => h2 _ _ _ (Or.inr (Or.inl (Or.inr h3))))) h.ad ?_
        rw [hc]; exact h2 _ _ _ (Or.inl rfl)
end
end ROCF.Nt
