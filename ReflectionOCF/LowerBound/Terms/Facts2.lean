import ReflectionOCF.LowerBound.Terms.Facts1

/-!
# Facts on terms, II: degrees
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

/-- A collapse of degree `0` is not regular. -/
theorem not_rg {π a : Ordinal.{0}} {ν : ℕ → Deg} (h : psi N B.K π ν a < π) (hν : Own.Nil N ν) (hr : Rg (psi N B.K π ν a)) : False := by
  have c := psi_cand h
  set κ := psi N B.K π ν a with hκ
  have hl := hr.limit
  obtain ⟨f, hf, hf'⟩ := hull_club (N := N) (K := B.K) (Own.st a (Own.code N B.K ν)) hr
  obtain ⟨y1, hy1, g1⟩ := H_cont hl c.pi
  obtain ⟨y2, hy2, g2⟩ := H_cont hl c.arg
  obtain ⟨κ', ⟨_, h5, h6⟩, h7, h8⟩ := (hr.pos1.cl hf).ex (max_lt hy1 hy2)
  refine absurd (psi_le_cand (N := N) (K := B.K) (π := π) (a := a) (ν := ν) (κ := κ') ⟨h8.trans h, fun i hi hi' => by rw [hν i hi hi']; exact Mh.nil,
    fun i hi hi' c hc => by rw [hν i hi hi'] at hc; exact absurd hc id, fun i hi hi' c hc => by rw [hν i hi hi'] at hc; exact absurd hc id,
    fun x hx hxπ => hf' κ' h8 h5 h6 x hx (c.cl x (H_mono le_rfl (Iio_subset_Iio h8.le) hx) hxπ),
    H_mono le_rfl (Iio_subset_Iio ((le_max_left _ _).trans h7.le)) g1, H_mono le_rfl (Iio_subset_Iio ((le_max_right _ _).trans h7.le)) g2⟩) (not_le.2 h8)

/-! ## Components of codes -/
theorem kt_uniq {j j' : ℕ} {k : Tt} {ξ ξ' : Deg} (h : Kt B j k ξ) (h' : Kt B j' k ξ') : j = j' ∧ ξ = ξ' := by
  obtain ⟨h1, h2⟩ := lab_inj (Kpos B) (tc_gt (Kpos B) ξ) (tc_gt (Kpos B) ξ') (h.2.symm.trans h'.2)
  exact ⟨h1, tc_inj (Kpos B) _ le_rfl h.1 h'.1 h2⟩
theorem gd_nu {d : Tt} (hv : Vq B (ev B d)) {i : ℕ} : Gd B (nu B d i) := by
  by_cases hi : 2 ≤ i ∧ i < N
  · exact (dc_spec B hv).1.1 i hi.1 hi.2
  · intro c hc; unfold nu at hc; rw [(dc_spec B hv).1.2 i hi] at hc; exact absurd hc id
theorem rng_nu {d : Tt} (hv : Vq B (ev B d)) {i : ℕ} (h : nu B d i ≠ .nil) : 2 ≤ i ∧ i < N := by
  by_contra h1; exact h ((dc_spec B hv).1.2 i h1)
/-- Components of a code of degrees. -/
theorem key_iff {d q : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) (hq : Mem q d) : ∃ i, nu B d i ≠ .nil ∧ Kt B i (sg q) (nu B d i) := by
  have h1 : Pc (Own.code N B.K (dc B (ev B d))) (ev B q) := by rw [(dc_spec B hv).2]; exact (pc_ev hO hd).2 ⟨q, hq, rfl⟩
  obtain ⟨i, hi, hi', h2, h3⟩ := pc_code.1 h1
  exact ⟨i, h2, gd_nu hv, by rw [ev_sg]; exact h3⟩
theorem key_ex {d : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) {i : ℕ} (h : nu B d i ≠ .nil) : ∃ q, Mem q d ∧ Kt B i (sg q) (nu B d i) := by
  obtain ⟨h1, h2⟩ := rng_nu hv h
  have h3 : Pc (Own.code N B.K (dc B (ev B d))) (lab B.K i (tc B.K (nu B d i))) := pc_code.2 ⟨i, h1, h2, h, rfl⟩
  rw [(dc_spec B hv).2] at h3
  obtain ⟨q, hq, h4⟩ := (pc_ev hO hd).1 h3
  exact ⟨q, hq, gd_nu hv, by rw [ev_sg]; exact h4.symm⟩
theorem lvR_iff {j : ℕ} {k : Tt} {i : ℕ} {ξ : Deg} (h : Kt B i k ξ) (hξ : ξ ≠ .nil) : lvR B j k ↔ i = j + 2 ∧ i < N := by
  constructor
  · rintro ⟨h1, ξ', _, h2⟩; obtain ⟨rfl, _⟩ := kt_uniq h h2; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩; exact ⟨h1, ξ, hξ, h⟩

/-! ## Bounds for codes -/
def dp : Deg → ℕ
  | .nil => 0
  | .sn x y _ => max (dp x) (dp y + 1)
theorem rd_dp : ∀ {ξ p y : Deg} {c : Ordinal.{0}}, ξ.Rd p y c → dp p ≤ dp ξ ∧ dp y + 1 ≤ dp ξ
  | .nil, _, _, _, h => absurd h id
  | .sn x y0 c0, _, _, _, h => by
    simp only [Nt.dp]
    rcases h with h | ⟨rfl, rfl, _⟩
    · obtain ⟨h1, h2⟩ := rd_dp h; exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
    · exact ⟨le_max_left _ _, le_max_right _ _⟩
theorem lt_dp {ν : ℕ → Deg} {k : ℕ} {ξ : Deg} (h : Dg.Lt N ν k ξ) (hξ : k + dp ξ ≤ N) : ∀ i, k ≤ i → i < N → i + dp (ν i) ≤ N := by
  have key : ∀ {k : ℕ} {ξ p y : Deg} {c : Ordinal.{0}}, ξ.Rd p y c → ν k = .sn p y c → dp (ν k) ≤ dp ξ := fun h1 h2 => by
    obtain ⟨h3, h4⟩ := rd_dp h1; rw [h2]; exact max_le h3 h4
  induction h with
  | @mk k ξ p y c h1 h2 h3 ih =>
    intro i hi hi'
    rcases hi.eq_or_lt with rfl | hi
    · have := key h1 h2; omega
    · have := (rd_dp h1).2; exact ih (by omega) i hi hi'
  | @fin k ξ p y c h1 h2 h3 =>
    intro i hi hi'
    rcases hi.eq_or_lt with rfl | hi
    · have := key h1 h2; omega
    · rw [h3 i hi hi']; simp only [Nt.dp]; omega
theorem adm_dp {π b : Ordinal.{0}} {ν : ℕ → Deg} (h : AdmK N B.K π ν b) : ∀ i, 2 ≤ i → i < N → i + dp (ν i) ≤ N := by
  have h3 := B.h3
  induction h with
  | nil _ h => intro i hi hi'; rw [h i hi hi']; simp only [dp]; omega
  | top _ h => intro i hi hi'; rw [h i hi hi']; split_ifs with h1 <;> simp only [dp] <;> omega
  | step _ _ _ _ _ _ hR ih =>
    rcases hR with ⟨k, h1, h2, _, _, h4⟩ | ⟨h1, h2⟩
    · intro i hi hi'
      rw [h4 i hi hi']
      split_ifs with h5 h6
      · exact ih i hi hi'
      · subst h6
        have a := ih i hi hi'; have b := ih (i + 1) (by omega) h2
        simp only [dp]; rcases max_choice (dp (_ : Deg)) (dp (_ : Deg) + 1) with g | g <;> rw [g] <;> omega
      · simp only [dp]; omega
    · exact lt_dp h2 (ih 2 le_rfl h1)
theorem tow_np : ∀ m, NP (tow B (m + 1)) := fun m => np_pow _
theorem tow_le' {m n : ℕ} (h : m ≤ n) : tow B m ≤ tow B n := tow_mono B h
theorem rp_tow : ∀ (j m : ℕ), rp B.K j < tow B (m + 1)
  | 0, m => opow_pos _ omega0_pos
  | j + 1, m => tow_np m _ (rp_tow j m) _ (tow_K B _)
theorem pow_tow {x : Ordinal.{0}} {m : ℕ} (h : x < tow B m) : ω ^ x < tow B (m + 1) := (opow_lt_opow_iff_right one_lt_omega0).2 h
theorem Zz_tow : Zz B.K < tow B 2 := pow_tow (tow_np 0 _ (tow_K B _) _ (tow_K B _))
theorem tc_tow {m : ℕ} : ∀ {ξ : Deg} {r : ℕ}, (∀ c ∈ ξ.cf, c < tow B m) → dp ξ ≤ r → tc B.K ξ < tow B (m + 2 * r + 2)
  | .nil, r, _, _ => tow_np _ _ (tow_K B _) _ (tow_K B _)
  | .sn x y c, r, h, hr => by
    simp only [dp] at hr
    have r1 := (le_max_left _ _).trans hr
    have r2 := (le_max_right _ _).trans hr
    obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    refine tow_np _ _ (tow_np _ _ (tc_tow (fun d hd => h d (Or.inl (Or.inl hd))) r1) _ ?_) _ ?_
    · have h1 := tc_tow (ξ := y) (r := r) (fun d hd => h d (Or.inl (Or.inr hd))) (by omega)
      refine pow_tow (m := m + 2 * (r + 1) + 1) (tow_np _ _ (tow_np _ _ (pow_tow (h1.trans_le (tow_le' (by omega)))) _ (Zz_tow.trans_le (tow_le' (by omega)))) _ (rp_tow _ _))
    · exact pow_tow (m := m + 2 * (r + 1) + 1) (tow_np _ _ (pow_tow ((h c (Or.inr rfl)).trans_le (tow_le' (by omega)))) _ (rp_tow _ _))
open Classical in
theorem code_tow {m : ℕ} {ν : ℕ → Deg} (h : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (ν i).cf, c < tow B m) (hd : ∀ i, 2 ≤ i → i < N → i + dp (ν i) ≤ N) :
    Own.code N B.K ν < tow B (m + 2 * N + 4) := by
  have key : ∀ n, n + 2 ≤ N ∨ n = 0 → sqv B.K ν n < tow B (m + 2 * N + 4) := by
    intro n
    induction n with
    | zero => exact fun _ => opow_pos _ omega0_pos
    | succ n ih =>
      intro hn
      rw [sqv]
      refine tow_np _ _ (ih (by omega)) _ ?_
      split_ifs
      · exact opow_pos _ omega0_pos
      · have h1 := tc_tow (h (n + 2) (by omega) (by omega)) (show dp (ν (n + 2)) ≤ N by have := hd (n + 2) (by omega) (by omega); omega)
        exact pow_tow (m := m + 2 * N + 3) (tow_np _ _ (pow_tow h1) _ (rp_tow _ _))
  exact key _ (by omega)
theorem PsL.d_tow {m : ℕ} {π d s : Tt} (h : PsL B β π d s) (hs : ev B s < tow B m) : ev B d < tow B (m + 2 * N + 4) := by
  rw [← (dc_spec B h.vq).2]
  exact code_tow (fun i hi hi' c hc => (h.ad.cf i hi hi' c hc).2.trans_lt hs) (adm_dp h.ad)

/-! ## The formation rule on terms -/
theorem no_key {d q : Tt} (hO : d.isO) (hd : Lg B β d) (hv : Vq B (ev B d)) (h : ∀ i, 2 ≤ i → i < N → nu B d i = .nil) : ¬ Mem q d := by
  intro hq
  obtain ⟨i, h1, _⟩ := key_iff hO hd hv hq
  obtain ⟨h2, h3⟩ := rng_nu hv h1
  exact h1 (h i h2 h3)
/-- A regular collapse has a nonzero degree. -/
theorem deg_ne {π d s : Tt} (h : PsL B β π d s) (hr : Rg (ev B (ps π d s))) : ∃ i, nu B d i ≠ .nil := by
  by_contra h1; push_neg at h1
  exact not_rg h.lt (fun i _ _ => h1 i) hr
/-- `π` is a collapse. -/
theorem rul_of {π m b d s : Tt} (h : PsL B β (ps π m b) d s) : Own.Nil N (nu B d) ∨ Own.Rul N (nu B m) (nu B d) (ev B s) := by
  have h' := lg_ps.1 h.pL
  have h1 := h.ad
  generalize hπ : ev B (ps π m b) = π' at h1
  cases h1 with
  | nil _ h2 => exact Or.inl h2
  | top _ _ => exact absurd hπ (h'.lt.trans_le h'.rg.2).ne
  | step h3 h4 h5 h6 h7 h8 h9 =>
    right
    subst hπ
    obtain ⟨rfl, rfl, e⟩ := psi_inj h5 h'.rg h6 h'.ad (h7.trans_lt h8) h'.lt h7
    rcases h9 with ⟨k, g1, g2, g3, g4, g5⟩ | ⟨g1, g2⟩
    · refine Or.inl ⟨k, g1, g2, by rwa [e (k + 1) (by omega) g2] at g3, fun i hi hi' => (e i (by omega) hi').symm.trans (g4 i hi hi'), fun i hi hi' => (g5 i hi hi').trans ?_⟩
      rw [e k g1 (by omega), e (k + 1) (by omega) g2]
      split_ifs with g6
      exacts [e i hi hi', rfl, rfl]
    · exact Or.inr ⟨g1, by rwa [e 2 le_rfl g1] at g2⟩
theorem rul_nx {m d s : Tt} (h : PsL B β (nx m) d s) : Own.Nil N (nu B d) := by
  have h1 := h.ad
  generalize hπ : ev B (nx m) = π' at h1
  cases h1 with
  | nil _ h2 => exact h2
  | top _ _ => exact absurd hπ (ev_C (p := nx m) trivial h.pL).ne
  | step h3 h4 h5 h6 h7 h8 h9 =>
    subst hπ
    exact absurd h7.symm (psi_nxt h5 (h7.trans_lt h8) (h7 ▸ lt_nxt (ev B m)))
theorem rul_K {d s : Tt} (h : PsL B β kk d s) : Own.Nil N (nu B d) ∨ Own.TopR N (nu B d) (ev B s) := by
  have h1 := h.ad
  generalize hπ : ev B kk = π' at h1
  cases h1 with
  | nil _ h2 => exact Or.inl h2
  | top _ h2 => exact Or.inr h2
  | step h3 h4 h5 h6 h7 h8 h9 => subst hπ; exact absurd h8 (not_lt.2 h5.2)
end ROCF.Nt
end
