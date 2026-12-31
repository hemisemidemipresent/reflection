import Mathlib.SetTheory.Ordinal.NaturalOps
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Data.Prod.Lex
import ReflectionOCF.Definition.Codes

/-!
# Modified Arai's OCF: the collapsing functions `ψ_π^ν(a)`

For fixed `N ≥ 3` and an ordinal `K` which is `(N-1)`-positive (`Pos (N-1) K univ`, a combinatorial consequence of `Π^1_{N-2}`-indescribability, see `Properties/Indescribable`), define by
recursion on the stage `(a, e)`, ordered lexicographically:

* `H_{(a,e)}(X)`: the least set with `X ∪ {0, K}` closed under `♯`, `x ↦ ω^x` for `x > K`, `x ↦ |x|⁺` below `K`, and under `π, b, ν ↦ ψ_π^ν(b)`
  for regular `π ≤ K`, coefficients of `ν` in the set, `(b, code ν) < (a, e)`, and `(π, ν, b)` admissible (`Adm` in `Definition.Codes`): the coefficients of `ν` are in
  `[Z, b]`, `Z = ω^(K♯K)`, and `ν = 0`, or `π = K` and `ν = (0, …, 0, b)`, or `π` is itself an admissible collapse `ψ_σ^μ(b')`, `b' < b`, and `ν` arises from `μ` by the
  formation rule `Rul`.
* `π ∈ Mh_k(ξ)`: if `ξ ≠ 0` then `π` is `(k-1)`-positive, and for all `(ν_k, …, ν_{N-1}) < ξ` with coefficients coherent at `π`, the set
  `{κ < π | κ ∈ Mh_i(ν_i), k ≤ i < N}` is `(k-1)`-positive in `π`. (`c` is coherent at `π` if `c ∈ H_{(c,0)}(π)`.)
* `ψ_π^ν(a)`: the least `κ < π` with `κ ∈ Mh_i(ν_i)` for `2 ≤ i < N`, `H_s(κ) ∩ π ⊆ κ`, `π, a` and the coefficients of `ν` in `H_{(a,0)}(κ)`, the latter
  coherent at `κ`, where `s = (a, code ν)`; and `π` if there is none.

Below `K` the hulls are not closed under `ω^x` (nor under the Veblen function) by definition: as in Buchholz's function, the collapses supply these ordinals,
`ψ_Ω(0) = 1`, `ψ_Ω(1) = ω`, … (`Properties.Powers`).

Compared with Arai's functions: degrees are formal expressions compared by `Lt` (`Definition.Degrees`), there is no index at `Mh`, and the sequence `ν` takes part in the
stage. The last point makes collapses injective in all arguments (`psi_inj`).
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

abbrev Fam := Ordinal.{0} → Set Ordinal.{0} → Set Ordinal.{0}
abbrev Stg := Ordinal.{0} ×ₗ Ordinal.{0}
def st (a e : Ordinal.{0}) : Stg := toLex (a, e)
theorem st_lt {a b e f : Ordinal.{0}} : st a e < st b f ↔ a < b ∨ a = b ∧ e < f := Prod.Lex.lt_iff
theorem st_le {a b e f : Ordinal.{0}} : st a e ≤ st b f ↔ a < b ∨ a = b ∧ e ≤ f := Prod.Lex.le_iff
theorem st0_le {a b e : Ordinal.{0}} (h : a ≤ b) : st a 0 ≤ st b e := st_le.2 (h.lt_or_eq.imp id fun h => ⟨h, Ordinal.zero_le _⟩)

def Coh (F : Fam) (X : Set Ordinal.{0}) (ξ : Deg) : Prop := ∀ c ∈ ξ.cf, c ∈ F c X
variable (N : ℕ) (K : Ordinal.{0})
/-- `π ∈ Mh_k(ξ)`. -/
def Mh (F : Fam) (π : Ordinal.{0}) (k : ℕ) (ξ : Deg) : Prop :=
  (ξ ≠ .nil → Pos (k - 1) π univ) ∧ ∀ ν : ℕ → Deg, Dg.Lt N ν k ξ → (∀ i, k ≤ i → i < N → Coh F (Iio π) (ν i)) →
    Pos (k - 1) π {κ | ∃ _ : κ < π, ∀ i, k ≤ i → i < N → Mh F κ i (ν i)}
termination_by π
/-- Candidates for `ψ_π^ν(a)`. -/
structure Cand (F : Fam) (G : Set Ordinal.{0} → Set Ordinal.{0}) (π : Ordinal.{0}) (ν : ℕ → Deg) (a κ : Ordinal.{0}) : Prop where
  lt : κ < π
  mh : ∀ i, 2 ≤ i → i < N → Mh N F κ i (ν i)
  coh : ∀ i, 2 ≤ i → i < N → Coh F (Iio κ) (ν i)
  cf : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, c ∈ F a (Iio κ)
  cl : ∀ x ∈ G (Iio κ), x < π → x < κ
  pi : π ∈ F a (Iio κ)
  arg : a ∈ F a (Iio κ)
def psiV (F : Fam) (G : Set Ordinal.{0} → Set Ordinal.{0}) (π : Ordinal.{0}) (ν : ℕ → Deg) (a : Ordinal.{0}) : Ordinal.{0} :=
  sInf ({π} ∪ {κ | Cand N F G π ν a κ})
/-- `|x|⁺`, at least `ω₁`. -/
def nxt (x : Ordinal.{0}) : Ordinal.{0} := (Order.succ (max ℵ₀ x.card)).ord
/-- Regular uncountable, `≤ K`. -/
def RegK (π : Ordinal.{0}) : Prop := Rg π ∧ π ≤ K
/-- Coefficients of `ν_2, …, ν_{N-1}`. -/
def cfs (ν : ℕ → Deg) : Set Ordinal.{0} := {c | ∃ i, 2 ≤ i ∧ i < N ∧ c ∈ (ν i).cf}

inductive Hl (F : Stg → Set Ordinal.{0} → Set Ordinal.{0}) (s : Stg) (X : Set Ordinal.{0}) : Ordinal.{0} → Prop
  | base {x} : x ∈ X → Hl F s X x
  | zero : Hl F s X 0
  | K : Hl F s X K
  | add {x y} : Hl F s X x → Hl F s X y → Hl F s X (x ♯ y)
  | pow {x} : Hl F s X x → K < x → Hl F s X (ω ^ x)
  | nxt {x} : Hl F s X x → x < K → Hl F s X (nxt x)
  | psi {π b ν} : Hl F s X π → Hl F s X b → RegK K π → (∀ c ∈ cfs N ν, Hl F s X c) → Adm N K (RegK K) (fun σ μ b' => psiV N (fun c => F (st c 0)) (F (st b' (code N K μ))) σ μ b') π ν b →
      st b (code N K ν) < s → Hl F s X (psiV N (fun c => F (st c 0)) (F (st b (code N K ν))) π ν b)

open Classical in
/-- The hulls. -/
def H (s : Stg) : Set Ordinal.{0} → Set Ordinal.{0} := fun X => {x | Hl N K (fun t Y => if _h : t < s then H t Y else ∅) s X x}
termination_by (wellFounded_lt : WellFounded ((· < ·) : Stg → Stg → Prop)).wrap s
decreasing_by exact _h
/-- `c ↦ H_{(c,0)}`. -/
def Hc : Fam := fun c => H N K (st c 0)
/-- **`ψ_π^ν(a)`.** -/
def psi (π : Ordinal.{0}) (ν : ℕ → Deg) (a : Ordinal.{0}) : Ordinal.{0} := psiV N (Hc N K) (H N K (st a (code N K ν))) π ν a

/-- Admissible arguments of `ψ_π^ν(b)`. -/
abbrev AdmK (π : Ordinal.{0}) (ν : ℕ → Deg) (b : Ordinal.{0}) : Prop := Adm N K (RegK K) (psi N K) π ν b

variable {N K}
/-! ## Only finitely many stages matter -/
theorem mem_cfs {ν : ℕ → Deg} {c : Ordinal.{0}} : c ∈ cfs N ν ↔ ∃ i, 2 ≤ i ∧ i < N ∧ c ∈ (ν i).cf := Iff.rfl
theorem cfs_fin (ν : ℕ → Deg) : (cfs N ν).Finite := by
  refine ((finite_lt_nat N).biUnion fun i _ => (ν i).cf_fin).subset ?_
  rintro c ⟨i, _, h, h'⟩; exact mem_biUnion h h'
theorem Mh.congr {F F' : Fam} {b : Ordinal.{0}} (h : ∀ c ≤ b, F c = F' c) : ∀ (π : Ordinal.{0}) (k : ℕ) (ξ : Deg), (∀ c ∈ ξ.cf, c ≤ b) →
    (Mh N F π k ξ ↔ Mh N F' π k ξ) := by
  intro π
  induction π using WellFoundedLT.induction with
  | ind π ih =>
    intro k ξ hξ
    rw [Mh, Mh]
    refine and_congr Iff.rfl (forall_congr' fun ν => ?_)
    refine forall_congr' fun hν => ?_
    have h1 : ∀ i, k ≤ i → i < N → ∀ c ∈ (ν i).cf, c ≤ b := fun i hi hi' c hc => by
      obtain ⟨d, hd, h2⟩ := hν.cf i hi hi' c hc; exact h2.trans (hξ d hd)
    have h2 : (∀ i, k ≤ i → i < N → Coh F (Iio π) (ν i)) ↔ ∀ i, k ≤ i → i < N → Coh F' (Iio π) (ν i) :=
      forall_congr' fun i => forall₂_congr fun hi hi' => forall₂_congr fun c hc => by rw [h c (h1 i hi hi' c hc)]
    have h3 : {κ | ∃ _ : κ < π, ∀ i, k ≤ i → i < N → Mh N F κ i (ν i)} = {κ | ∃ _ : κ < π, ∀ i, k ≤ i → i < N → Mh N F' κ i (ν i)} := by
      ext κ
      exact exists_congr fun hκ => forall_congr' fun i => forall₂_congr fun hi hi' => ih κ hκ i (ν i) (h1 i hi hi')
    rw [h2, h3]
theorem psiV_congr {F F' : Fam} {G G' : Set Ordinal.{0} → Set Ordinal.{0}} {π b : Ordinal.{0}} {ν : ℕ → Deg} (h : ∀ c ≤ b, F c = F' c) (hG : G = G')
    (hν : ∀ c ∈ cfs N ν, c ≤ b) : psiV N F G π ν b = psiV N F' G' π ν b := by
  subst hG
  have key : ∀ {F F' : Fam}, (∀ c ≤ b, F c = F' c) → ∀ κ, Cand N F G π ν b κ → Cand N F' G π ν b κ := fun h κ hκ =>
    { hκ with
      mh := fun i h1 h2 => (Mh.congr h κ i (ν i) fun c hc => hν c ⟨i, h1, h2, hc⟩).1 (hκ.mh i h1 h2)
      coh := fun i h1 h2 c hc => by rw [← h c (hν c ⟨i, h1, h2, hc⟩)]; exact hκ.coh i h1 h2 c hc
      cf := by rw [← h b le_rfl]; exact hκ.cf
      pi := by rw [← h b le_rfl]; exact hκ.pi
      arg := by rw [← h b le_rfl]; exact hκ.arg }
  unfold psiV; congr 2; ext κ
  exact ⟨key h κ, key (fun c hc => (h c hc).symm) κ⟩
theorem Hl.congr {F F' : Stg → Set Ordinal.{0} → Set Ordinal.{0}} {s : Stg} {X : Set Ordinal.{0}} {x : Ordinal.{0}} (hF : ∀ t < s, F t = F' t)
    (h : Hl N K F s X x) : Hl N K F' s X x := by
  induction h with
  | base h => exact .base h
  | zero => exact .zero
  | K => exact .K
  | add _ _ h1 h2 => exact .add h1 h2
  | pow _ h1 h => exact .pow h h1
  | nxt _ h1 h2 => exact .nxt h2 h1
  | psi _ _ h1 _ h2 h3 i1 i2 i3 =>
    have h4 : ∀ c ∈ cfs N _, c ≤ _ := fun c ⟨i, hi, hi', hc⟩ => (h2.cf i hi hi' c hc).2
    rw [psiV_congr (fun c hc => hF _ ((st0_le hc).trans_lt h3)) (hF _ h3) h4]
    refine .psi i1 i2 h1 i3 (h2.congrΨ fun σ μ b' hb hc => ?_) h3
    have h5 : ∀ e : Ordinal.{0}, st b' e < s := fun e => (st_lt.2 (Or.inl hb)).trans h3
    exact psiV_congr (fun c hc => hF _ ((st0_le (e := 0) hc).trans_lt (h5 0))) (hF _ (h5 _)) fun c ⟨i, hi, hi', h⟩ => hc i hi hi' c h
theorem mem_H {s : Stg} {x : Ordinal.{0}} {X : Set Ordinal.{0}} : x ∈ H N K s X ↔ Hl N K (H N K) s X x := by
  rw [H]
  constructor <;> refine Hl.congr fun t ht => ?_ <;> funext Y <;> simp [ht]

/-! ## Closure properties -/
section
variable {s t : Stg} {X Y : Set Ordinal.{0}} {x y : Ordinal.{0}}
theorem H_sub (s : Stg) (X : Set Ordinal.{0}) : X ⊆ H N K s X := fun x hx => mem_H.2 (.base hx)
theorem h_zero : (0 : Ordinal.{0}) ∈ H N K s X := mem_H.2 .zero
theorem h_K : K ∈ H N K s X := mem_H.2 .K
theorem h_add (h : x ∈ H N K s X) (h' : y ∈ H N K s X) : x ♯ y ∈ H N K s X := mem_H.2 (.add (mem_H.1 h) (mem_H.1 h'))
theorem h_pow (h : x ∈ H N K s X) (hx : K < x) : ω ^ x ∈ H N K s X := mem_H.2 (.pow (mem_H.1 h) hx)
theorem h_nxt (h : x ∈ H N K s X) (hx : x < K) : nxt x ∈ H N K s X := mem_H.2 (.nxt (mem_H.1 h) hx)
theorem h_psi {π b : Ordinal.{0}} {ν : ℕ → Deg} (h1 : π ∈ H N K s X) (h2 : b ∈ H N K s X) (h3 : RegK K π) (h4 : ∀ c ∈ cfs N ν, c ∈ H N K s X)
    (h5 : AdmK N K π ν b) (h6 : st b (code N K ν) < s) : psi N K π ν b ∈ H N K s X :=
  mem_H.2 (.psi (mem_H.1 h1) (mem_H.1 h2) h3 (fun c hc => mem_H.1 (h4 c hc)) h5 h6)
/-- Induction on hulls. -/
theorem H_ind {P : Ordinal.{0} → Prop} (hx : x ∈ H N K s X) (base : ∀ x ∈ X, P x) (zero : P 0) (hK : P K) (add : ∀ x y, P x → P y → P (x ♯ y))
    (pow : ∀ x, P x → K < x → P (ω ^ x)) (hn : ∀ x, P x → x < K → P (nxt x))
    (psi : ∀ π b ν, π ∈ H N K s X → b ∈ H N K s X → (∀ c ∈ cfs N ν, c ∈ H N K s X) → P π → P b → RegK K π → (∀ c ∈ cfs N ν, P c) → AdmK N K π ν b →
      st b (code N K ν) < s → P (psi N K π ν b)) : P x := by
  have h := mem_H.1 hx
  clear hx
  induction h with
  | base h => exact base _ h
  | zero => exact zero
  | K => exact hK
  | add _ _ h1 h2 => exact add _ _ h1 h2
  | pow _ h1 h => exact pow _ h h1
  | nxt _ h1 h2 => exact hn _ h2 h1
  | psi g1 g2 h1 g3 h2 h3 i1 i2 i3 => exact psi _ _ _ (mem_H.2 g1) (mem_H.2 g2) (fun c hc => mem_H.2 (g3 c hc)) i1 i2 h1 i3 h2 h3
theorem H_hull (hs : s ≤ t) (hX : X ⊆ H N K t Y) : H N K s X ⊆ H N K t Y := fun x hx =>
  H_ind hx hX h_zero h_K (fun _ _ => h_add) (fun _ => h_pow) (fun _ => h_nxt)
    fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => h_psi h1 h2 h3 h4 h5 (h6.trans_le hs)
theorem H_mono (hs : s ≤ t) (hX : X ⊆ Y) : H N K s X ⊆ H N K t Y := H_hull hs (hX.trans (H_sub _ _))

theorem fin_bd {η : Ordinal.{0}} (h0 : 0 < η) {S : Set Ordinal.{0}} (hS : S.Finite) {P : Ordinal.{0} → Ordinal.{0} → Prop}
    (hP : ∀ c y z, y ≤ z → P c y → P c z) (h : ∀ c ∈ S, ∃ y < η, P c y) : ∃ y < η, ∀ c ∈ S, P c y := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, h0, fun c hc => absurd hc id⟩
  | @insert c S _ _ ih =>
    obtain ⟨y, hy, h1⟩ := ih fun c hc => h c (Or.inr hc)
    obtain ⟨z, hz, h2⟩ := h c (Or.inl rfl)
    refine ⟨max y z, max_lt hy hz, ?_⟩
    rintro d (rfl | hd)
    exacts [hP _ _ _ (le_max_right _ _) h2, hP _ _ _ (le_max_left _ _) (h1 d hd)]
/-- Finite support. -/
theorem H_cont {η : Ordinal.{0}} (hη : IsLimit η) (h : x ∈ H N K s (Iio η)) : ∃ y < η, x ∈ H N K s (Iio y) := by
  have m : ∀ c y z : Ordinal.{0}, y ≤ z → c ∈ H N K s (Iio y) → c ∈ H N K s (Iio z) := fun c y z hy h => H_mono le_rfl (Iio_subset_Iio hy) h
  have two : ∀ {p q : Ordinal.{0}}, (∃ y < η, p ∈ H N K s (Iio y)) → (∃ y < η, q ∈ H N K s (Iio y)) → ∃ y < η, p ∈ H N K s (Iio y) ∧ q ∈ H N K s (Iio y) := by
    rintro a b ⟨y, hy, h1⟩ ⟨z, hz, h2⟩
    exact ⟨max y z, max_lt hy hz, m _ _ _ (le_max_left _ _) h1, m _ _ _ (le_max_right _ _) h2⟩
  refine H_ind (P := fun x => ∃ y < η, x ∈ H N K s (Iio y)) h (fun x h => ⟨Order.succ x, hη.succ_lt h, H_sub _ _ (Order.lt_succ x)⟩) ⟨0, hη.pos, h_zero⟩ ⟨0, hη.pos, h_K⟩
    (fun x y h1 h2 => ?_) (fun x h hx => ?_) (fun x h1 h2 => ?_) fun π b ν _ _ _ h1 h2 h3 h4 h5 h6 => ?_
  · obtain ⟨y, hy, h1, h2⟩ := two h1 h2; exact ⟨y, hy, h_add h1 h2⟩
  · obtain ⟨y, hy, h⟩ := h; exact ⟨y, hy, h_pow h hx⟩
  · obtain ⟨y, hy, h⟩ := h1; exact ⟨y, hy, h_nxt h h2⟩
  · obtain ⟨y, hy, h1, h2⟩ := two h1 h2
    obtain ⟨z, hz, h4⟩ := fin_bd hη.pos (cfs_fin ν) m h4
    exact ⟨max y z, max_lt hy hz, h_psi (m _ _ _ (le_max_left _ _) h1) (m _ _ _ (le_max_left _ _) h2) h3
      (fun c hc => m _ _ _ (le_max_right _ _) (h4 c hc)) h5 h6⟩
end
/-- Collapses with `ν = 0` are admissible. -/
theorem adm_nil {π b : Ordinal.{0}} : AdmK N K π (fun _ => .nil) b := .nil (fun _ _ _ _ h => absurd h id) fun _ _ _ => rfl
theorem AdmK.le {π b : Ordinal.{0}} {ν : ℕ → Deg} (h : AdmK N K π ν b) : ∀ c ∈ cfs N ν, c ≤ b := fun c ⟨i, hi, hi', hc⟩ => (h.cf i hi hi' c hc).2
theorem AdmK.gt {π b : Ordinal.{0}} {ν : ℕ → Deg} (h : AdmK N K π ν b) : ∀ c ∈ cfs N ν, Zz K ≤ c := fun c ⟨i, hi, hi', hc⟩ => (h.cf i hi hi' c hc).1
theorem cfs_congr {ν μ : ℕ → Deg} (h : ∀ i, 2 ≤ i → i < N → ν i = μ i) : cfs N ν = cfs N μ := by
  ext c; exact exists_congr fun i => and_congr_right fun h1 => and_congr_right fun h2 => by rw [h i h1 h2]
/-- `ψ_π^ν(a)` depends on `ν_2, …, ν_{N-1}` only. -/
theorem psi_ext {π a : Ordinal.{0}} {ν μ : ℕ → Deg} (h : ∀ i, 2 ≤ i → i < N → ν i = μ i) : psi N K π ν a = psi N K π μ a := by
  unfold psi; rw [code_congr h]
  have key : ∀ {ν μ : ℕ → Deg} {F G κ}, (∀ i, 2 ≤ i → i < N → ν i = μ i) → Cand N F G π ν a κ → Cand N F G π μ a κ := fun h c =>
    ⟨c.lt, fun i h1 h2 => h i h1 h2 ▸ c.mh i h1 h2, fun i h1 h2 => h i h1 h2 ▸ c.coh i h1 h2, fun i h1 h2 => h i h1 h2 ▸ c.cf i h1 h2, c.cl, c.pi, c.arg⟩
  unfold psiV; congr 2; ext κ
  exact ⟨key h, key fun i h1 h2 => (h i h1 h2).symm⟩
theorem psi_le (π : Ordinal.{0}) (ν : ℕ → Deg) (a : Ordinal.{0}) : psi N K π ν a ≤ π := csInf_le' (Or.inl rfl)
theorem psi_cand {π a : Ordinal.{0}} {ν : ℕ → Deg} (h : psi N K π ν a < π) : Cand N (Hc N K) (H N K (st a (code N K ν))) π ν a (psi N K π ν a) := by
  have h1 := csInf_mem (s := {π} ∪ {κ | Cand N (Hc N K) (H N K (st a (code N K ν))) π ν a κ}) ⟨π, Or.inl rfl⟩
  rcases h1 with h1 | h1
  · exact absurd (show psi N K π ν a = π from h1) h.ne
  · exact h1
theorem psi_le_cand {π a κ : Ordinal.{0}} {ν : ℕ → Deg} (h : Cand N (Hc N K) (H N K (st a (code N K ν))) π ν a κ) : psi N K π ν a ≤ κ :=
  csInf_le' (Or.inr h)

/-- **Collapses determine their arguments.** -/
theorem psi_inj {π π' a a' : Ordinal.{0}} {ν ν' : ℕ → Deg} (hπ : RegK K π) (hπ' : RegK K π') (hν : AdmK N K π ν a) (hν' : AdmK N K π' ν' a')
    (h : psi N K π ν a < π) (h' : psi N K π' ν' a' < π') (e : psi N K π ν a = psi N K π' ν' a') :
    π = π' ∧ a = a' ∧ ∀ i, 2 ≤ i → i < N → ν i = ν' i := by
  have key : ∀ {π π' a a' : Ordinal.{0}} {ν ν' : ℕ → Deg}, RegK K π → AdmK N K π ν a → psi N K π ν a < π → psi N K π' ν' a' < π' →
      psi N K π ν a = psi N K π' ν' a' → ¬ st a (code N K ν) < st a' (code N K ν') := by
    intro π π' a a' ν ν' hπ hν h h' e hs
    have c := psi_cand h
    have c' := psi_cand h'
    have h1 : psi N K π ν a ∈ H N K (st a' (code N K ν')) (Iio (psi N K π ν a)) :=
      h_psi (H_mono ((st0_le le_rfl).trans hs.le) subset_rfl c.pi) (H_mono ((st0_le le_rfl).trans hs.le) subset_rfl c.arg) hπ
        (fun x ⟨i, h1, h2, h3⟩ => H_mono ((st0_le le_rfl).trans hs.le) subset_rfl (c.cf i h1 h2 x h3)) hν hs
    rw [e] at h1
    exact lt_irrefl _ (c'.cl _ h1 h')
  have hs : st a (code N K ν) = st a' (code N K ν') := by
    rcases lt_trichotomy (st a (code N K ν)) (st a' (code N K ν')) with h1 | h1 | h1
    exacts [absurd h1 (key hπ hν h h' e), h1, absurd h1 (key hπ' hν' h' h e.symm)]
  have hs' := congrArg (fun s : Stg => ofLex s) hs
  have ha : a = a' := congrArg Prod.fst hs'
  have hc : code N K ν = code N K ν' := congrArg Prod.snd hs'
  have c := psi_cand h
  have c' := psi_cand h'
  refine ⟨?_, ha, code_inj (hπ.1.limit.pos.trans_le hπ.2) (fun i hi hi' c hc => (hν.cf i hi hi' c hc).1) (fun i hi hi' c hc => (hν'.cf i hi hi' c hc).1) hc⟩
  rcases lt_trichotomy π π' with h1 | h1 | h1
  · have := H_mono (st0_le (e := code N K ν) le_rfl) subset_rfl c.pi; rw [hs, e] at this
    have := c'.cl _ this h1; rw [← e] at this; exact absurd this (not_lt.2 h.le)
  · exact h1
  · have := H_mono (st0_le (e := code N K ν') le_rfl) subset_rfl c'.pi; rw [← hs, ← e] at this
    have := c.cl _ this h1; rw [e] at this; exact absurd this (not_lt.2 h'.le)
end ROCF.Own
