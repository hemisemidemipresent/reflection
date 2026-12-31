import ReflectionOCF.Single.Arguments

/-!
# Exponents for sequences of degrees

`hh f ξ`: the degree `ξ` as an ordinal in base `T`, with the coefficient `c` replaced by `f c + 1`. `Os f N ν k`: one exponent for `(ν_k, …, ν_{N-1})`; it is
`hh ν_k` if the later degrees are `0`, and `hh ν_k + T^(Os (k+1) + 1)` otherwise. The formation rule of the functions `ψ` lowers this exponent (`Os_rul`).
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
open Own (Dg Deg)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {N : ℕ} {f : Ordinal.{0} → Ordinal.{0}}

def hh (T : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Deg → Ordinal.{0}
  | .nil => 0
  | .sn x y c => hh T f x + T ^ hh T f y * Order.succ (f c)
theorem hh_congr {f g : Ordinal.{0} → Ordinal.{0}} : ∀ {ξ : Deg}, (∀ c ∈ ξ.cf, f c = g c) → hh T f ξ = hh T g ξ
  | .nil, _ => rfl
  | .sn x y c, h => by
    rw [hh, hh, hh_congr fun d hd => h d (Or.inl (Or.inl hd)), hh_congr fun d hd => h d (Or.inl (Or.inr hd)), h c (Or.inr rfl)]
/-- Exponents decrease, hereditarily. -/
def Nc (T : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) : Deg → Prop
  | .nil => True
  | .sn x y _ => Nc T f x ∧ Nc T f y ∧ ∀ p z c, x = .sn p z c → hh T f y < hh T f z
/-- `f` is increasing on `s`, with gaps, and below `T`. -/
structure Gap (T : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (s : Set Ordinal.{0}) : Prop where
  lt : ∀ c ∈ s, f c < T
  gap : ∀ c ∈ s, ∀ d ∈ s, c < d → Order.succ (Order.succ (f c)) < Order.succ (f d)
theorem Gap.mono {s t : Set Ordinal.{0}} (h : Gap T f s) (hs : t ⊆ s) : Gap T f t := ⟨fun c hc => h.lt c (hs hc), fun c hc d hd => h.gap c (hs hc) d (hs hd)⟩

section
variable (hT : 1 < T) (hl : IsLimit T)
include hT hl
theorem hh_su : ∀ {ξ : Deg}, Nc T f ξ → (∀ c ∈ ξ.cf, f c < T) → Su T (hh T f ξ) ∧ (∀ p z c, ξ = .sn p z c → T ^ hh T f z ∣ hh T f ξ) ∧
    ∀ X, Cls T X → (∀ c ∈ ξ.cf, f c ∈ X) → G T X (hh T f ξ)
  | .nil, _, _ => ⟨Su.zero, fun _ _ _ h => (by cases h), fun _ _ _ => G.zero⟩
  | .sn x y c, h, hc => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨a1, a2, a3⟩ := hh_su h1 fun d hd => hc d (Or.inl (Or.inl hd))
    obtain ⟨b1, _, b3⟩ := hh_su h2 fun d hd => hc d (Or.inl (Or.inr hd))
    have hcT := hc c (Or.inr rfl)
    have hd : T ^ Order.succ (hh T f y) ∣ hh T f x := by
      cases x with
      | nil => exact dvd_zero _
      | sn p z e => exact (opow_dvd_opow T (Order.succ_le_of_lt (h3 p z e rfl))).trans (a2 p z e rfl)
    have hd' : T ^ hh T f y ∣ hh T f x := (opow_dvd_opow T (Order.le_succ _)).trans hd
    have e : hh T f (.sn x y c) = hh T f x + T ^ hh T f y * f c + T ^ hh T f y := by rw [hh, mul_succ, add_assoc]
    have k1 : ∀ X, Cls T X → (∀ d ∈ (Dg.sn x y c).cf, f d ∈ X) → G T X (hh T f (.sn x y c)) := fun X hX h =>
      (G.snoc hT (a1.ex hT hl) hd (Ordinal.succ_pos _) (hl.succ_lt hcT)).2 ⟨a3 X hX fun d hd => h d (Or.inl (Or.inl hd)), b3 X hX fun d hd => h d (Or.inl (Or.inr hd)),
        hX.s.2 _ (h c (Or.inr rfl)) hcT⟩
    refine ⟨?_, ?_, k1⟩
    · have d1 : T ^ hh T f y ∣ hh T f x + T ^ hh T f y * f c := dvd_add hd' (dvd_mul_right _ _)
      rw [e]; refine .add b1 ?_ d1
      rcases eq_or_ne (f c) 0 with h0 | h0
      · rw [h0, mul_zero, add_zero]; exact a1.ex hT hl
      · exact (G.snoc hT (a1.ex hT hl) hd (Ordinal.pos_iff_ne_zero.2 h0) hcT).2 ⟨a1.ex hT hl, b1.ex hT hl, trivial⟩
    · rintro p z d h; injection h with e1 e2 e3; subst e1 e2 e3
      rw [hh]; exact dvd_add hd' (dvd_mul_right _ _)
omit hl in
theorem Rd.nc : ∀ {ξ p y : Deg} {c : Ordinal.{0}}, Nc T f ξ → ξ.Rd p y c → Nc T f (.sn p y c)
  | .nil, _, _, _, _, h => absurd h id
  | .sn x y0 c0, _, _, _, h, h' => by
    rcases h' with h' | ⟨rfl, rfl, _⟩
    · exact Rd.nc h.1 h'
    · exact h
omit hl in
theorem Rd.hh_lt : ∀ {ξ p y : Deg} {c : Ordinal.{0}}, ξ.Rd p y c → (∀ d ∈ ξ.cf, c < d → Order.succ (Order.succ (f c)) < Order.succ (f d)) →
    hh T f (.sn p y c) + T ^ hh T f y < hh T f ξ
  | .nil, _, _, _, h, _ => absurd h id
  | .sn x y0 c0, p, y, c, h, hg => by
    rcases h with h | ⟨rfl, rfl, h⟩
    · exact (Rd.hh_lt h fun d hd => hg d (Or.inl (Or.inl hd))).trans_le (le_add_right _ _)
    · rw [hh, hh, add_assoc, ← mul_succ]
      exact (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_left (Tpos hT _)).2 (hg c0 (Or.inr rfl) h))
end

open Classical in
def Oj (T : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (N : ℕ) (ν : ℕ → Deg) : ℕ → Ordinal.{0}
  | 0 => hh T f (ν (N - 1))
  | j + 1 => hh T f (ν (N - 1 - (j + 1))) + if ∀ i, N - 1 - (j + 1) < i → i < N → ν i = .nil then 0 else T ^ Order.succ (Oj T f N ν j)
def Os (T : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (N : ℕ) (ν : ℕ → Deg) (k : ℕ) : Ordinal.{0} := Oj T f N ν (N - 1 - k)
theorem Os_nil {ν : ℕ → Deg} {k : ℕ} (hk : k < N) (h : ∀ i, k < i → i < N → ν i = .nil) : Os T f N ν k = hh T f (ν k) := by
  unfold Os
  rcases hj : N - 1 - k with _ | j
  · rw [Oj, show N - 1 = k by omega]
  · rw [Oj, show N - 1 - (j + 1) = k by omega, if_pos h, add_zero]
theorem Os_ne {ν : ℕ → Deg} {k : ℕ} (hk : k < N) (h : ¬ ∀ i, k < i → i < N → ν i = .nil) : k + 1 < N ∧ Os T f N ν k = hh T f (ν k) + T ^ Order.succ (Os T f N ν (k + 1)) := by
  have h1 : k + 1 < N := by by_contra h1; exact h fun i hi hi' => by omega
  refine ⟨h1, ?_⟩
  unfold Os
  obtain ⟨j, hj⟩ : ∃ j, N - 1 - k = j + 1 := ⟨N - 1 - k - 1, by omega⟩
  rw [hj, Oj, show N - 1 - (j + 1) = k by omega, if_neg h, show N - 1 - (k + 1) = j by omega]
theorem Os_congr {f g : Ordinal.{0} → Ordinal.{0}} {ν : ℕ → Deg} (h : ∀ i, i < N → ∀ c ∈ (ν i).cf, 2 ≤ i → f c = g c) : ∀ n k, N - k ≤ n → 2 ≤ k → k < N → Os T f N ν k = Os T g N ν k := by
  intro n
  induction n with
  | zero => intro k h1 h2 h3; omega
  | succ n ih =>
    intro k h1 h2 h3
    have e := hh_congr (T := T) fun c hc => h k h3 c hc h2
    by_cases h4 : ∀ i, k < i → i < N → ν i = .nil
    · rw [Os_nil h3 h4, Os_nil h3 h4, e]
    · obtain ⟨h5, h6⟩ := Os_ne (T := T) (f := f) h3 h4
      rw [h6, (Os_ne (T := T) (f := g) h3 h4).2, e, ih (k + 1) (by omega) (by omega) h5]

/-- Regular sequences of degrees. -/
def Jj (T : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (N : ℕ) (ν : ℕ → Deg) (k : ℕ) : Prop :=
  Nc T f (ν k) ∧ ∀ p y c, ν k = .sn p y c → (∀ i, k < i → i < N → ν i = .nil) ∨ Os T f N ν (k + 1) < hh T f y
section
variable (hT : 1 < T) (hl : IsLimit T)
include hT hl
theorem Os_su {ν : ℕ → Deg} : ∀ n k, N - k ≤ n → k < N → (∀ i, k ≤ i → i < N → Jj T f N ν i ∧ ∀ c ∈ (ν i).cf, f c < T) →
    Su T (Os T f N ν k) ∧ ∀ X, Cls T X → (∀ i, k ≤ i → i < N → ∀ c ∈ (ν i).cf, f c ∈ X) → G T X (Os T f N ν k) := by
  intro n
  induction n with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    intro k h1 h2 hJ
    obtain ⟨⟨a1, a2⟩, a3⟩ := hJ k le_rfl h2
    obtain ⟨b1, b2, b3⟩ := hh_su hT hl a1 a3
    by_cases h4 : ∀ i, k < i → i < N → ν i = .nil
    · rw [Os_nil h2 h4]; exact ⟨b1, fun X hX h => b3 X hX (h k le_rfl h2)⟩
    · obtain ⟨h5, h6⟩ := Os_ne (T := T) (f := f) h2 h4
      obtain ⟨c1, c2⟩ := ih (k + 1) (by omega) h5 fun i hi => hJ i (by omega)
      have hd : T ^ Order.succ (Os T f N ν (k + 1)) ∣ hh T f (ν k) := by
        rcases hv : ν k with _ | ⟨p, y, c⟩
        · exact dvd_zero _
        · rw [← hv]; exact (opow_dvd_opow T (Order.succ_le_of_lt ((a2 p y c hv).resolve_left h4))).trans (b2 p y c hv)
      have c3 := c1.ex hT hl
      rw [h6]
      exact ⟨.add (Su.succ hT hl c3) (b1.ex hT hl) hd, fun X hX h => (G.addp hT hl hX (b1.ex hT hl) hd).2
        ⟨b3 X hX (h k le_rfl h2), G.succ hT hl hX (c2 X hX fun i hi => h i (by omega))⟩⟩
omit hl in
/-- `(ν_k, …) < ξ`. -/
theorem Os_lt {ν : ℕ → Deg} {k : ℕ} {ξ : Deg} (h : Dg.Lt N ν k ξ) : k < N → Nc T f ξ → Gap T f ((⋃ i ∈ Ico k N, (ν i).cf) ∪ ξ.cf) → Os T f N ν k < hh T f ξ ∧ ∀ i, k ≤ i → i < N → Jj T f N ν i := by
  have low : ∀ {k : ℕ} {p y : Deg} {c : Ordinal.{0}}, k < N → ν k = .sn p y c → (∀ i, k < i → i < N → ν i = .nil) → ∀ i, k < i → i < N → Jj T f N ν i := by
    intro k p y c _ _ h i hi hi'
    refine ⟨by rw [h i hi hi']; trivial, fun p y c e => by rw [h i hi hi'] at e; cases e⟩
  induction h with
  | @mk k ξ p y c h1 h2 h3 ih =>
    intro hk hξ hg
    have hc : c ∈ (⋃ i ∈ Ico k N, (ν i).cf) ∪ ξ.cf := Or.inl (mem_biUnion (show k ∈ Ico k N from ⟨le_rfl, hk⟩) (by rw [h2]; exact Or.inr rfl))
    have k1 := Rd.hh_lt hT h1 fun d hd hcd => hg.gap c hc d (Or.inr hd) hcd
    have k2 := Rd.nc hT hξ h1
    by_cases h4 : ∀ i, k < i → i < N → ν i = .nil
    · refine ⟨by rw [Os_nil hk h4, h2]; exact (le_add_right _ _).trans_lt k1, fun i hi hi' => ?_⟩
      rcases hi.eq_or_lt with rfl | hi
      · exact ⟨by rw [h2]; exact k2, fun _ _ _ _ => Or.inl h4⟩
      · exact low hk h2 h4 i hi hi'
    · obtain ⟨h5, h6⟩ := Os_ne (T := T) (f := f) hk h4
      obtain ⟨g1, g2⟩ := ih h5 k2.2.1 (hg.mono (union_subset (fun d hd => by
        obtain ⟨i, hi, hd⟩ := mem_iUnion₂.1 hd
        exact Or.inl (mem_biUnion (show i ∈ Ico k N from ⟨by have := hi.1; omega, hi.2⟩) hd)) fun d hd => Or.inr (h1.cf.2.1 hd)))
      refine ⟨?_, fun i hi hi' => ?_⟩
      · rw [h6, h2]
        exact ((add_le_add_iff_left _).2 (opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt g1))).trans_lt k1
      · rcases hi.eq_or_lt with rfl | hi
        · refine ⟨by rw [h2]; exact k2, fun p' y' c' e => Or.inr ?_⟩
          rw [h2] at e; injection e with _ e2 _; rw [← e2]; exact g1
        · exact g2 i hi hi'
  | @fin k ξ p y c h1 h2 h4 =>
    intro hk hξ hg
    have hc : c ∈ (⋃ i ∈ Ico k N, (ν i).cf) ∪ ξ.cf := Or.inl (mem_biUnion (show k ∈ Ico k N from ⟨le_rfl, hk⟩) (by rw [h2]; exact Or.inr rfl))
    have k1 := Rd.hh_lt hT h1 fun d hd hcd => hg.gap c hc d (Or.inr hd) hcd
    have k2 := Rd.nc hT hξ h1
    refine ⟨by rw [Os_nil hk h4, h2]; exact (le_add_right _ _).trans_lt k1, fun i hi hi' => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact ⟨by rw [h2]; exact k2, fun _ _ _ _ => Or.inl h4⟩
    · exact low hk h2 h4 i hi hi'
theorem Os_ge {ν : ℕ → Deg} {k : ℕ} (hk : k < N) : hh T f (ν k) ≤ Os T f N ν k := by
  by_cases h4 : ∀ i, k < i → i < N → ν i = .nil
  · rw [Os_nil hk h4]
  · rw [(Os_ne (T := T) (f := f) hk h4).2]; exact le_add_right _ _
theorem Os_pos {ν : ℕ → Deg} {k : ℕ} (hk : k < N) (h : ∃ i, k ≤ i ∧ i < N ∧ ν i ≠ .nil) : Os T f N ν k ≠ 0 := by
  by_cases h4 : ∀ i, k < i → i < N → ν i = .nil
  · obtain ⟨i, h1, h2, h3⟩ := h
    rcases h1.eq_or_lt with rfl | h1
    · rw [Os_nil hk h4]
      cases hv : ν k with
      | nil => exact absurd hv h3
      | sn x y c => rw [hh]; exact ((mul_pos (Tpos hT _) (Ordinal.succ_pos _)).trans_le (le_add_left _ _)).ne'
    · exact absurd (h4 i h1 h2) h3
  · rw [(Os_ne (T := T) (f := f) hk h4).2]; exact ((Tpos hT _).trans_le (le_add_left _ _)).ne'
/-- **The formation rule lowers the exponent.** -/
theorem Os_rul {μ ν : ℕ → Deg} {b : Ordinal.{0}} (h : Own.Rul N μ ν b) (hJ : ∀ i, 2 ≤ i → i < N → Jj T f N μ i) (hg : Gap T f ((⋃ i ∈ Ico 2 N, (ν i).cf) ∪ ⋃ i ∈ Ico 2 N, (μ i).cf)) :
    Os T f N ν 2 < Os T f N μ 2 ∧ ∀ i, 2 ≤ i → i < N → Jj T f N ν i := by
  rcases h with ⟨k, h2, hk, h3, h4, h5⟩ | ⟨hN, h⟩
  · have hkN : k < N := by omega
    have n1 : ¬ ∀ i, k < i → i < N → μ i = .nil := fun h => h3 (h (k + 1) (by omega) hk)
    have e1 : ν k = .sn (μ k) (μ (k + 1)) b := by rw [h5 k h2 hkN, if_neg (lt_irrefl k), if_pos rfl]
    have e2 : ∀ i, k < i → i < N → ν i = .nil := fun i hi hi' => by rw [h5 i (by omega) hi', if_neg (by omega), if_neg (by omega)]
    have e3 : Os T f N μ (k + 1) = hh T f (μ (k + 1)) := Os_nil hk fun i hi => h4 i hi
    have hb : f b < T := hg.lt b (Or.inl (mem_biUnion (show k ∈ Ico 2 N from ⟨h2, hkN⟩) (by rw [e1]; exact Or.inr rfl)))
    have g0 : Os T f N ν k < Os T f N μ k := by
      rw [Os_nil hkN e2, (Os_ne (T := T) (f := f) hkN n1).2, e1, e3, hh, opow_succ]
      exact (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_left (Tpos hT _)).2 (hl.succ_lt hb))
    have g1 : ∀ j i, i + j = k → 2 ≤ i → Os T f N ν i < Os T f N μ i ∧ Jj T f N ν i := by
      intro j
      induction j with
      | zero =>
        intro i hi _
        obtain rfl : i = k := by omega
        refine ⟨g0, ?_, fun _ _ _ _ => Or.inl e2⟩
        rw [e1]; exact ⟨(hJ i h2 hkN).1, (hJ (i + 1) (by omega) hk).1, fun p z c e => by rw [← e3]; exact ((hJ i h2 hkN).2 p z c e).resolve_left n1⟩
      | succ j ih =>
        intro i hi hi2
        obtain ⟨i1, i2⟩ := ih (i + 1) (by omega) (by omega)
        have hik : i < k := by omega
        have e : ν i = μ i := by rw [h5 i hi2 (by omega), if_pos hik]
        have m1 : ¬ ∀ l, i < l → l < N → μ l = .nil := fun h => n1 fun l hl => h l (by omega)
        have m2 : ¬ ∀ l, i < l → l < N → ν l = .nil := fun h => by have := h k hik hkN; rw [e1] at this; cases this
        refine ⟨?_, by rw [e]; exact (hJ i hi2 (by omega)).1, fun p y c h => Or.inr (i1.trans (((hJ i hi2 (by omega)).2 p y c (e ▸ h)).resolve_left m1))⟩
        rw [(Os_ne (T := T) (f := f) (by omega) m1).2, (Os_ne (T := T) (f := f) (by omega) m2).2, e]
        exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right hT).2 (Order.succ_lt_succ i1))
    refine ⟨(g1 (k - 2) 2 (by omega) le_rfl).1, fun i hi hi' => ?_⟩
    rcases Nat.lt_or_ge k i with h6 | h6
    · exact ⟨by rw [e2 i h6 hi']; trivial, fun p y c e => by rw [e2 i h6 hi'] at e; cases e⟩
    · exact (g1 (k - i) i (by omega) hi).2
  · obtain ⟨g1, g2⟩ := Os_lt hT h hN (hJ 2 le_rfl hN).1 (hg.mono (union_subset_union_right _ fun d hd => mem_biUnion (show 2 ∈ Ico 2 N from ⟨le_rfl, hN⟩) hd))
    exact ⟨g1.trans_le (Os_ge hT hl hN), g2⟩
/-- The degrees of a collapse of `K`. -/
theorem Os_top {ν : ℕ → Deg} {b : Ordinal.{0}} (h3 : 3 ≤ N) (h : Own.TopR N ν b) (hb : f b < T) (htw : ∀ n, IsLimit (twr T (n + 1))) :
    Os T f N ν 2 < twr T (N - 2) ∧ ∀ i, 2 ≤ i → i < N → Jj T f N ν i := by
  have e1 : ν (N - 1) = .sn .nil .nil b := by rw [h _ (by omega) (by omega), if_pos rfl]
  have e2 : ∀ i, 2 ≤ i → i < N - 1 → ν i = .nil := fun i hi hi' => by rw [h i hi (by omega), if_neg (by omega)]
  refine ⟨?_, fun i hi hi' => ?_⟩
  · have key : ∀ j i, i + j = N - 1 → 2 ≤ i → Os T f N ν i < twr T (j + 1) := by
      intro j
      induction j with
      | zero =>
        intro i hi _
        obtain rfl : i = N - 1 := by omega
        rw [Os_nil (by omega) fun i h h' => by omega, e1, hh, hh, zero_add, opow_zero, one_mul]
        show _ < T ^ (1 : Ordinal.{0}); rw [opow_one]; exact hl.succ_lt hb
      | succ j ih =>
        intro i hi hi2
        have m1 : ¬ ∀ l, i < l → l < N → ν l = .nil := fun h => by have := h (N - 1) (by omega) (by omega); rw [e1] at this; cases this
        rw [(Os_ne (T := T) (f := f) (by omega) m1).2, e2 i hi2 (by omega), hh, zero_add]
        exact (opow_lt_opow_iff_right hT).2 ((htw j).succ_lt (ih (i + 1) (by omega) (by omega)))
    have := key (N - 3) 2 (by omega) le_rfl
    rwa [show N - 3 + 1 = N - 2 by omega] at this
  · rcases Nat.lt_or_ge i (N - 1) with h4 | h4
    · exact ⟨by rw [e2 i hi h4]; trivial, fun p y c e => by rw [e2 i hi h4] at e; cases e⟩
    · obtain rfl : i = N - 1 := by omega
      exact ⟨by rw [e1]; exact ⟨trivial, trivial, fun p z c e => by cases e⟩, fun _ _ _ _ => Or.inl fun i h h' => by omega⟩
theorem Os_zero {ν : ℕ → Deg} (h2 : 2 < N) (h : Own.Nil N ν) : Os T f N ν 2 = 0 := by
  rw [Os_nil h2 fun i hi hi' => h i (by omega) hi', h 2 le_rfl h2, hh]
end
end ROCF.Single
