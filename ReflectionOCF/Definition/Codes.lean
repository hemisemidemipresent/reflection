import ReflectionOCF.Definition.Degrees
import ReflectionOCF.Definition.NaturalSum

/-!
# Codes of degrees, and the formation rule for collapses

A degree `Λ^{y_0}·c_0 + ⋯ + Λ^{y_{m-1}}·c_{m-1}` with coefficients `c_i ≥ Z = ω^(K ♯ K)` is coded by the natural sum of `K ♯ K` and all `labY i y_i`, `lab i c_i` (with the codes of the `y_i`),
where `lab j u = ω^(ω^u ♯ K·j)`, `labY j u = ω^(ω^u ♯ Z ♯ K·j)`.
A sequence `(ν_2, …, ν_{N-1})` is coded by the natural sum of the `lab i ν_i`, `ν_i ≠ 0`. So codes are built with `♯` and `ω^x`, `x > K`, only.

`Rul N μ ν b`: from an ordinal of degree `μ`, a collapse of degree `ν` may be formed at stage `b`: either `ν_i = μ_i` for `i < k`, `ν_k = μ_k + Λ^{μ_{k+1}}·b`, `ν_i = 0` for `i > k`, where `k + 1`
is the largest index with `μ_{k+1} ≠ 0`; or `(ν_2, …, ν_{N-1}) < μ_2`.
-/
noncomputable section
open Ordinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false
abbrev Deg := Dg Ordinal.{0}

def rp (K : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => 0
  | j + 1 => rp K j ♯ K
def lab (K : Ordinal.{0}) (j : ℕ) (u : Ordinal.{0}) : Ordinal.{0} := ω ^ (ω ^ u ♯ rp K j)
/-- `ω^(K+K)` -/
def Zz (K : Ordinal.{0}) : Ordinal.{0} := ω ^ (K ♯ K)
def labY (K : Ordinal.{0}) (j : ℕ) (u : Ordinal.{0}) : Ordinal.{0} := ω ^ (ω ^ u ♯ Zz K ♯ rp K j)
/-- Number of terms. -/
def len {C : Type*} : Dg C → ℕ
  | .nil => 0
  | .sn x _ _ => len x + 1
def tc (K : Ordinal.{0}) : Deg → Ordinal.{0}
  | .nil => K ♯ K
  | .sn x y c => tc K x ♯ labY K (len x) (tc K y) ♯ lab K (len x) c
/-- `Λ^y·c` is the `i`-th term of the degree. -/
def It {C : Type*} : Dg C → ℕ → Dg C → C → Prop
  | .nil, _, _, _ => False
  | .sn x y c, i, y', c' => It x i y' c' ∨ (i = len x ∧ y' = y ∧ c' = c)
open Classical in
def sqv (K : Ordinal.{0}) (ν : ℕ → Deg) : ℕ → Ordinal.{0}
  | 0 => 0
  | n + 1 => sqv K ν n ♯ if ν (n + 2) = .nil then 0 else lab K (n + 2) (tc K (ν (n + 2)))
/-- The code of `(ν_2, …, ν_{N-1})`. -/
def code (N : ℕ) (K : Ordinal.{0}) (ν : ℕ → Deg) : Ordinal.{0} := sqv K ν (N - 2)

variable {K : Ordinal.{0}} {N : ℕ}
theorem pc_rp {p : Ordinal.{0}} : ∀ {j : ℕ}, Pc (rp K j) p → p ≤ K
  | 0, h => (pc_zero h).elim
  | j + 1, h => (pc_add.1 h).elim pc_rp pc_le
theorem lt_opow_of {u : Ordinal.{0}} (h : K < u) : K < ω ^ u := h.trans_le (right_le_opow _ one_lt_omega0)
theorem exp_gt {u : Ordinal.{0}} (h : K < u) (j : ℕ) : K < ω ^ u ♯ rp K j := (lt_opow_of h).trans_le le_self_nadd
theorem lab_gt {u : Ordinal.{0}} (h : K < u) (j : ℕ) : K < lab K j u := lt_opow_of (exp_gt h j)
theorem pc_lab {j : ℕ} {u p : Ordinal.{0}} : Pc (lab K j u) p ↔ p = lab K j u := ⟨pc_pow, fun h => by rw [h]; exact pc_self _⟩
theorem rp_lt (hK : 0 < K) {i j : ℕ} (h : i < j) : rp K i < rp K j := by
  induction h with
  | refl => simpa using nadd_lt_nadd_left hK (rp K i)
  | step _ ih => exact ih.trans (by simpa using nadd_lt_nadd_left hK (rp K _))
theorem lab_inj (hK : 0 < K) {i j : ℕ} {u v : Ordinal.{0}} (hu : K < u) (hv : K < v) (h : lab K i u = lab K j v) : i = j ∧ u = v := by
  have h1 := (opow_right_inj one_lt_omega0).1 h
  have h2 : ω ^ u = ω ^ v := by
    have h3 : Pc (ω ^ v ♯ rp K j) (ω ^ u) := h1 ▸ pc_add.2 (Or.inl (pc_self u))
    rcases pc_add.1 h3 with h4 | h4
    · exact pc_pow h4
    · exact absurd (pc_rp h4) (not_le.2 (lt_opow_of hu))
  refine ⟨?_, (opow_right_inj one_lt_omega0).1 h2⟩
  rw [h2] at h1
  have h3 := nadd_left_cancel h1
  rcases lt_trichotomy i j with h4 | h4 | h4
  exacts [absurd h3 (rp_lt hK h4).ne, h4, absurd h3 (rp_lt hK h4).ne']
theorem K_Zz (hK : 0 < K) : K < Zz K := lt_opow_of (by simpa using nadd_lt_nadd_left hK K)
theorem KK_Zz : K ♯ K ≤ Zz K := right_le_opow _ one_lt_omega0
theorem labY_gt {u : Ordinal.{0}} (h : K < u) (j : ℕ) : K < labY K j u := lt_opow_of ((lt_opow_of h).trans_le (le_self_nadd.trans le_self_nadd))
theorem pc_labY {j : ℕ} {u p : Ordinal.{0}} : Pc (labY K j u) p ↔ p = labY K j u := ⟨pc_pow, fun h => by rw [h]; exact pc_self _⟩
theorem labY_inj (hK : 0 < K) {i j : ℕ} {u v : Ordinal.{0}} (hu : K < u) (hv : K < v) (h : labY K i u = labY K j v) : i = j ∧ u = v := by
  have h1 := (opow_right_inj one_lt_omega0).1 h
  rw [nadd_right_comm, nadd_right_comm (ω ^ v)] at h1
  exact lab_inj hK hu hv (congrArg (ω ^ ·) (nadd_right_cancel h1))
theorem lab_ne (hK : 0 < K) {i j : ℕ} {u c : Ordinal.{0}} (hc : Zz K ≤ c) : labY K i u ≠ lab K j c := by
  intro h
  have h1 := (opow_right_inj one_lt_omega0).1 h
  have h2 : Pc (ω ^ c ♯ rp K j) (Zz K) := h1 ▸ pc_add.2 (Or.inl (pc_add.2 (Or.inr (pc_self _))))
  rcases pc_add.1 h2 with h3 | h3
  · have h4 := (opow_right_inj one_lt_omega0).1 (pc_pow h3)
    exact absurd (h4 ▸ hc) (not_le.2 (lt_of_le_of_ne KK_Zz fun h5 => by
      -- `K ♯ K` is not a power of `ω`
      have h6 : (K ♯ K : Ordinal.{0}) < ω ^ (K ♯ K) := by
        have h7 : K < ω ^ (K ♯ K) := K_Zz hK
        exact np_pow _ _ h7 _ h7
      exact absurd h5 h6.ne))
  · exact absurd (pc_rp h3) (not_le.2 (K_Zz hK))
theorem KK_lt (hK : 0 < K) : K ♯ K < Zz K := np_pow _ _ (K_Zz hK) _ (K_Zz hK)
theorem tc_ge : ∀ x : Deg, K ♯ K ≤ tc K x
  | .nil => le_rfl
  | .sn x y c => (tc_ge x).trans (le_self_nadd.trans le_self_nadd)
theorem tc_gt (hK : 0 < K) (x : Deg) : K < tc K x := (by simpa using nadd_lt_nadd_left hK K : K < K ♯ K).trans_le (tc_ge x)
theorem It.lt {C : Type*} : ∀ {x : Dg C} {i : ℕ} {y : Dg C} {c : C}, It x i y c → i < len x
  | .sn x y c, i, y', c', h => by
    show i < len x + 1
    rcases h with h | ⟨h, _⟩
    exacts [h.lt.trans (Nat.lt_succ_self _), by omega]
theorem It.uniq {C : Type*} : ∀ {x : Dg C} {i : ℕ} {y y' : Dg C} {c c' : C}, It x i y c → It x i y' c' → y = y' ∧ c = c'
  | .sn x _ _, i, _, _, _, _, h, h' => by
    rcases h with h | ⟨h1, rfl, rfl⟩ <;> rcases h' with h' | ⟨h1', rfl, rfl⟩
    · exact h.uniq h'
    · have := h.lt; omega
    · have := h'.lt; omega
    · exact ⟨rfl, rfl⟩
theorem It.ex {C : Type*} : ∀ {x : Dg C} {i : ℕ}, i < len x → ∃ y c, It x i y c
  | .sn x y c, i, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < len x + 1 from h) with h | h
    · obtain ⟨y', c', h⟩ := It.ex h; exact ⟨y', c', Or.inl h⟩
    · exact ⟨y, c, Or.inr ⟨h, rfl, rfl⟩⟩
theorem It.cf {C : Type*} : ∀ {x : Dg C} {i : ℕ} {y : Dg C} {c : C}, It x i y c → c ∈ x.cf ∧ y.cf ⊆ x.cf
  | .sn x _ _, i, _, _, h => by
    rcases h with h | ⟨_, rfl, rfl⟩
    · exact ⟨Or.inl (Or.inl h.cf.1), fun d hd => Or.inl (Or.inl (h.cf.2 hd))⟩
    · exact ⟨Or.inr rfl, fun d hd => Or.inl (Or.inr hd)⟩
/-- Degrees with the same terms are equal. -/
theorem It.ext {C : Type*} : ∀ {x x' : Dg C}, (∀ i y c, It x i y c ↔ It x' i y c) → x = x' := by
  intro x
  induction x with
  | nil =>
    intro x' h
    cases x' with
    | nil => rfl
    | sn x y c => exact ((h (len x) y c).2 (Or.inr ⟨rfl, rfl, rfl⟩)).elim
  | sn x y c ih _ =>
    intro x' h
    have hl : ∀ {z z' : Dg C}, (∀ i y c, It z i y c → It z' i y c) → len z ≤ len z' := fun {z z'} h1 => by
      by_contra h2
      obtain ⟨y, c, h3⟩ := It.ex (x := z) (i := len z') (by omega)
      exact absurd (h1 _ _ _ h3).lt (lt_irrefl _)
    have hL : len (Dg.sn x y c) = len x' := le_antisymm (hl fun i y c => (h i y c).1) (hl fun i y c => (h i y c).2)
    cases x' with
    | nil => exact absurd hL (Nat.succ_ne_zero _)
    | sn x' y' c' =>
      have hL' : len x = len x' := Nat.succ_injective hL
      have h1 : It (Dg.sn x' y' c') (len x) y c := (h _ _ _).1 (Or.inr ⟨rfl, rfl, rfl⟩)
      obtain ⟨rfl, rfl⟩ : y = y' ∧ c = c' := by
        rcases h1 with h1 | ⟨_, h1⟩
        exacts [absurd h1.lt (by omega), h1]
      rw [ih fun i y1 c1 => ⟨fun h2 => ?_, fun h2 => ?_⟩]
      · rcases (h i y1 c1).1 (Or.inl h2) with h3 | ⟨h3, _⟩
        exacts [h3, absurd h2.lt (by omega)]
      · rcases (h i y1 c1).2 (Or.inl h2) with h3 | ⟨h3, _⟩
        exacts [h3, absurd h2.lt (by omega)]
theorem pc_tc {p : Ordinal.{0}} : ∀ {x : Deg}, Pc (tc K x) p ↔ Pc K p ∨ ∃ i y c, It x i y c ∧ (p = labY K i (tc K y) ∨ p = lab K i c)
  | .nil => by rw [tc, pc_add, or_self]; exact ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, h, _⟩ => h.elim⟩
  | .sn x y c => by
    rw [tc, pc_add, pc_add, pc_tc, pc_labY, pc_lab]
    constructor
    · rintro (((h | ⟨i, y', c', h, h'⟩) | h) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, y', c', Or.inl h, h'⟩
      · exact Or.inr ⟨len x, y, c, Or.inr ⟨rfl, rfl, rfl⟩, Or.inl h⟩
      · exact Or.inr ⟨len x, y, c, Or.inr ⟨rfl, rfl, rfl⟩, Or.inr h⟩
    · rintro (h | ⟨i, y', c', h | ⟨rfl, rfl, rfl⟩, h'⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr ⟨i, y', c', h, h'⟩))
      · rcases h' with h' | h'
        exacts [Or.inl (Or.inr h'), Or.inr h']
theorem It.sz {C : Type*} : ∀ {x : Dg C} {i : ℕ} {y : Dg C} {c : C}, It x i y c → sizeOf y < sizeOf x
  | .sn x _ _, i, _, _, h => by
    rcases h with h | ⟨_, rfl, rfl⟩
    · have := h.sz; simp only [Dg.sn.sizeOf_spec]; omega
    · simp only [Dg.sn.sizeOf_spec]; omega
theorem tc_inj (hK : 0 < K) : ∀ (n : ℕ) {x y : Deg}, sizeOf x ≤ n → (∀ c ∈ x.cf, Zz K ≤ c) → (∀ c ∈ y.cf, Zz K ≤ c) → tc K x = tc K y → x = y := by
  have hZ := K_Zz hK
  -- the two labels of a term
  have key : ∀ {x' : Deg}, (∀ c ∈ x'.cf, Zz K ≤ c) → ∀ {i : ℕ} {y : Deg}, Pc (tc K x') (labY K i (tc K y)) → ∃ y' c', It x' i y' c' ∧ tc K y = tc K y' := by
    intro x' hx i y h
    rcases pc_tc.1 h with h1 | ⟨i', y', c', h1, h2 | h2⟩
    · exact absurd (pc_le h1) (not_le.2 (labY_gt (tc_gt hK _) i))
    · obtain ⟨rfl, h3⟩ := labY_inj hK (tc_gt hK _) (tc_gt hK _) h2; exact ⟨y', c', h1, h3⟩
    · exact absurd h2 (lab_ne hK (hx c' h1.cf.1))
  have key' : ∀ {x' : Deg}, (∀ c ∈ x'.cf, Zz K ≤ c) → ∀ {i : ℕ} {c : Ordinal.{0}}, Zz K ≤ c → Pc (tc K x') (lab K i c) → ∃ y', It x' i y' c := by
    intro x' hx i c hc h
    rcases pc_tc.1 h with h1 | ⟨i', y', c', h1, h2 | h2⟩
    · exact absurd (pc_le h1) (not_le.2 (lab_gt (hZ.trans_le hc) i))
    · exact absurd h2.symm (lab_ne hK hc)
    · obtain ⟨rfl, rfl⟩ := lab_inj hK (hZ.trans_le hc) (hZ.trans_le (hx c' h1.cf.1)) h2; exact ⟨y', h1⟩
  intro n
  induction n with
  | zero => intro x y h; exact absurd h (by cases x <;> simp)
  | succ n ih =>
    intro x x' hn h1 h2 h
    have fw : ∀ i y c, It x i y c → It x' i y c := by
      intro i y c hi
      obtain ⟨y', c', h3, h4⟩ := key h2 (h ▸ pc_tc.2 (Or.inr ⟨i, y, c, hi, Or.inl rfl⟩))
      obtain ⟨y'', h5⟩ := key' h2 (h1 c hi.cf.1) (h ▸ pc_tc.2 (Or.inr ⟨i, y, c, hi, Or.inr rfl⟩))
      obtain ⟨rfl, rfl⟩ := h3.uniq h5
      have hs := hi.sz
      rw [ih (by omega) (fun d hd => h1 d (hi.cf.2 hd)) (fun d hd => h2 d (h3.cf.2 hd)) h4]; exact h3
    refine It.ext fun i y c => ⟨fw i y c, fun hi => ?_⟩
    obtain ⟨y', c', h3, _⟩ := key h1 (h ▸ pc_tc.2 (Or.inr ⟨i, y, c, hi, Or.inl rfl⟩) : Pc (tc K x) (labY K i (tc K y)))
    obtain ⟨rfl, rfl⟩ := hi.uniq (fw _ _ _ h3); exact h3
theorem pc_sqv {ν : ℕ → Deg} {p : Ordinal.{0}} : ∀ {n : ℕ}, Pc (sqv K ν n) p ↔ ∃ i, 2 ≤ i ∧ i < n + 2 ∧ ν i ≠ .nil ∧ p = lab K i (tc K (ν i))
  | 0 => ⟨fun h => (pc_zero h).elim, fun ⟨i, h, h', _⟩ => by omega⟩
  | n + 1 => by
    rw [sqv, pc_add, pc_sqv]
    constructor
    · rintro (⟨i, h1, h2, h3⟩ | h)
      · exact ⟨i, h1, by omega, h3⟩
      · split_ifs at h with h1
        · exact (pc_zero h).elim
        · exact ⟨n + 2, by omega, by omega, h1, pc_lab.1 h⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h5 | rfl
      · exact Or.inl ⟨i, h1, h5, h3, h4⟩
      · right; rw [if_neg h3]; exact pc_lab.2 h4
/-- Summands of codes. -/
theorem pc_code {ν : ℕ → Deg} {p : Ordinal.{0}} : Pc (code N K ν) p ↔ ∃ i, 2 ≤ i ∧ i < N ∧ ν i ≠ .nil ∧ p = lab K i (tc K (ν i)) := by
  rw [code, pc_sqv]
  exact exists_congr fun i => and_congr_right fun h => and_congr_left fun _ => by omega
theorem code_congr {ν μ : ℕ → Deg} (h : ∀ i, 2 ≤ i → i < N → ν i = μ i) : code N K ν = code N K μ := by
  have key : ∀ n, n + 2 ≤ N ∨ n = 0 → sqv K ν n = sqv K μ n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro hn; rw [sqv, sqv, ih (by omega), h (n + 2) (by omega) (by omega)]
  exact key _ (by omega)
theorem code_nil : code N K (fun _ => Dg.nil) = 0 := by
  have : ∀ n, sqv K (fun _ => Dg.nil) n = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [sqv, ih, if_pos rfl, nadd_zero]
  exact this _
theorem code_inj (hK : 0 < K) {ν μ : ℕ → Deg} (h1 : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz K ≤ c) (h2 : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (μ i).cf, Zz K ≤ c)
    (h : code N K ν = code N K μ) : ∀ i, 2 ≤ i → i < N → ν i = μ i := by
  have key : ∀ {ν μ : ℕ → Deg}, (∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz K ≤ c) → (∀ i, 2 ≤ i → i < N → ∀ c ∈ (μ i).cf, Zz K ≤ c) → code N K ν = code N K μ →
      ∀ i, 2 ≤ i → i < N → ν i ≠ .nil → ν i = μ i := by
    intro ν μ h1 h2 h i hi hi' h3
    obtain ⟨i', h4, h5, _, h6⟩ := pc_code.1 (h ▸ pc_code.2 ⟨i, hi, hi', h3, rfl⟩ : Pc (code N K μ) (lab K i (tc K (ν i))))
    obtain ⟨rfl, h7⟩ := lab_inj hK (tc_gt hK _) (tc_gt hK _) h6
    exact tc_inj hK _ le_rfl (h1 i hi hi') (h2 i hi hi') h7
  intro i hi hi'
  by_cases h3 : ν i = .nil
  · by_contra h4
    have h5 : μ i ≠ .nil := fun h5 => h4 (h3.trans h5.symm)
    exact h4 (key h2 h1 h.symm i hi hi' h5).symm
  · exact key h1 h2 h i hi hi' h3

/-! ## The formation rule -/
def Nil (N : ℕ) (ν : ℕ → Deg) : Prop := ∀ i, 2 ≤ i → i < N → ν i = .nil
def Rul (N : ℕ) (μ ν : ℕ → Deg) (b : Ordinal.{0}) : Prop :=
  (∃ k, 2 ≤ k ∧ k + 1 < N ∧ μ (k + 1) ≠ .nil ∧ (∀ i, k + 1 < i → i < N → μ i = .nil) ∧
    ∀ i, 2 ≤ i → i < N → ν i = if i < k then μ i else if i = k then .sn (μ k) (μ (k + 1)) b else .nil) ∨ 2 < N ∧ Dg.Lt N ν 2 (μ 2)
/-- `ν = (0, …, 0, b)` -/
def TopR (N : ℕ) (ν : ℕ → Deg) (b : Ordinal.{0}) : Prop := ∀ i, 2 ≤ i → i < N → ν i = if i = N - 1 then .sn .nil .nil b else .nil
/-- **Admissible collapses** `ψ_π^ν(b)`: the coefficients of `ν` are in `[Z, b]`, and `ν = 0`, or `π = K` and `ν = (0, …, 0, b)`, or `π` is an admissible collapse `ψ_σ^μ(b')` with
`b' < b` and `ν` is obtained from `μ` by the formation rule. -/
inductive Adm (N : ℕ) (K : Ordinal.{0}) (Reg : Ordinal.{0} → Prop) (Ψ : Ordinal.{0} → (ℕ → Deg) → Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → (ℕ → Deg) → Ordinal.{0} → Prop
  | nil {π ν b} : (∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz K ≤ c ∧ c ≤ b) → Nil N ν → Adm N K Reg Ψ π ν b
  | top {ν b} : (∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz K ≤ c ∧ c ≤ b) → TopR N ν b → Adm N K Reg Ψ K ν b
  | step {π ν b σ μ b'} : (∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz K ≤ c ∧ c ≤ b) → b' < b → Reg σ → Adm N K Reg Ψ σ μ b' → Ψ σ μ b' = π → π < σ → Rul N μ ν b → Adm N K Reg Ψ π ν b
theorem Adm.cf {Reg : Ordinal.{0} → Prop} {Ψ : Ordinal.{0} → (ℕ → Deg) → Ordinal.{0} → Ordinal.{0}} {π b : Ordinal.{0}} {ν : ℕ → Deg} (h : Adm N K Reg Ψ π ν b) :
    ∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz K ≤ c ∧ c ≤ b := by cases h <;> assumption
theorem Adm.congrΨ {Reg : Ordinal.{0} → Prop} {Ψ Ψ' : Ordinal.{0} → (ℕ → Deg) → Ordinal.{0} → Ordinal.{0}} {π b : Ordinal.{0}} {ν : ℕ → Deg}
    (h : ∀ σ μ b', b' < b → (∀ i, 2 ≤ i → i < N → ∀ c ∈ (μ i).cf, c ≤ b') → Ψ σ μ b' = Ψ' σ μ b') (hA : Adm N K Reg Ψ π ν b) : Adm N K Reg Ψ' π ν b := by
  induction hA with
  | nil h1 h2 => exact .nil h1 h2
  | top h1 h2 => exact .top h1 h2
  | step h1 h2 h3 h4 h5 h6 h7 ih =>
    exact .step h1 h2 h3 (ih fun σ μ b'' h8 h9 => h σ μ b'' (h8.trans h2) h9) ((h _ _ _ h2 fun i hi hi' c hc => (h4.cf i hi hi' c hc).2).symm.trans h5) h6 h7
theorem Rul.congr {μ ν ν' : ℕ → Deg} {b : Ordinal.{0}} (h : ∀ i, 2 ≤ i → i < N → ν i = ν' i) (hR : Rul N μ ν b) : Rul N μ ν' b := by
  rcases hR with ⟨k, h1, h2, h4, h5, h6⟩ | hR
  · exact Or.inl ⟨k, h1, h2, h4, h5, fun i hi hi' => (h i hi hi').symm.trans (h6 i hi hi')⟩
  · exact Or.inr ⟨hR.1, hR.2.congr h hR.1⟩
theorem Adm.congr {Reg : Ordinal.{0} → Prop} {Ψ : Ordinal.{0} → (ℕ → Deg) → Ordinal.{0} → Ordinal.{0}} {π b : Ordinal.{0}} {ν ν' : ℕ → Deg}
    (h : ∀ i, 2 ≤ i → i < N → ν i = ν' i) (hA : Adm N K Reg Ψ π ν b) : Adm N K Reg Ψ π ν' b := by
  have hc : ∀ {b}, (∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, Zz K ≤ c ∧ c ≤ b) → ∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν' i).cf, Zz K ≤ c ∧ c ≤ b := fun h1 i hi hi' c hc => h1 i hi hi' c (h i hi hi' ▸ hc)
  cases hA with
  | nil h1 h2 => exact .nil (hc h1) fun i hi hi' => (h i hi hi').symm.trans (h2 i hi hi')
  | top h1 h2 => exact .top (hc h1) fun i hi hi' => (h i hi hi').symm.trans (h2 i hi hi')
  | step h1 h2 h4 h5 h6 h7 h8 => exact .step (hc h1) h2 h4 h5 h6 h7 (h8.congr h)
end ROCF.Own
