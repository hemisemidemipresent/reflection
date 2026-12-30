import ReflectionOCF.UpperBound.Main

/-!
# The first values of `ψ_Ω`

As in Buchholz's function: `ψ_Ω(0) = 1`, `ψ_Ω(1) = ω`, `ψ_Ω(Ω) = ε₀`. (`nl` is the sequence of zero degrees.)
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Own
variable {N : ℕ} (B : Big N)
theorem no_eps {b : Ordinal.{0}} (h : b < ω) : ¬ Tl 0 b := by
  rintro ⟨ε, n, _, h1, rfl⟩
  have h2 : ω ≤ ε := by
    have h3 : ε ≠ 0 := by rintro rfl; rw [opow_zero] at h1; exact one_ne_zero h1
    calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
      _ ≤ ω ^ ε := opow_le_opow_right omega0_pos (Ordinal.one_le_iff_ne_zero.2 h3)
      _ = ε := h1
  exact absurd (h2.trans (Ordinal.le_add_right _ _)) (not_le.2 h)
/-- `ψ_Ω(n) = ω^n`. -/
theorem psi_fin {b : Ordinal.{0}} (h : b < ω) : psi N B.K Om1 nl b = ω ^ b := by
  have := (Loc.val (N := N) B.rg (fun _ => B.nx) (Or.inl ⟨rfl, rfl⟩ : Loc B.K Om1 0) b (h.trans (by have := (rg_nxt 0).wpow (rg_nxt 0).sc.one_lt; rwa [opow_one] at this))).1
  rwa [zero_add, Ex, if_neg (no_eps h)] at this
theorem psi_zero : psi N B.K Om1 nl 0 = 1 := by rw [psi_fin B omega0_pos, opow_zero]
theorem psi_1 : psi N B.K Om1 nl 1 = ω := by rw [psi_fin B one_lt_omega0, opow_one]
/-- **`ψ_Ω(Ω) = ε₀`.** -/
theorem psi_Om : psi N B.K Om1 nl Om1 = ε_ 0 := by
  have hL : Loc B.K Om1 0 := Or.inl ⟨rfl, rfl⟩
  have hO : Rg Om1 := rg_nxt 0
  have he : ω ^ (ε_ 0 : Ordinal.{0}) = ε_ 0 := by rw [← veblen_zero_apply]; exact veblen_veblen_of_lt zero_lt_one _
  have hlt : (ε_ 0 : Ordinal.{0}) < Om1 := hO.sc.veb _ hO.sc.one_lt _ hO.limit.pos
  have hp : ∀ {x : Ordinal.{0}}, x < ε_ 0 → ω ^ x < ε_ 0 := fun h => by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 h; rwa [he] at this
  have hs : ∀ {x : Ordinal.{0}}, x < ε_ 0 → x + 1 < ε_ 0 := fun {x} h => by
    have h1 : (1 : Ordinal.{0}) < ε_ 0 := by have := hp (hp (Ordinal.pos_iff_ne_zero.2 fun h => by rw [h, opow_zero] at he; exact one_ne_zero he)); rw [opow_zero, opow_one] at this; exact one_lt_omega0.trans this
    have := np_pow (ε_ 0) x (by rwa [he]) 1 (by rwa [he])
    rwa [he, nadd_one, ← add_one_eq_succ] at this
  have hOK : ∀ {X : Set Ordinal.{0}} {s : Stg}, Om1 ∈ H N B.K s X := h_nxt h_zero B.rg.limit.pos
  have hmem : ∀ y ∈ H N B.K (st Om1 0) (Iio (ε_ 0)), y < Om1 → y < ε_ 0 := by
    intro y hy
    refine H_ind2 (P := fun y => y < Om1 → y < ε_ 0) hy ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun x hx _ => hx
    · exact fun _ => he ▸ opow_pos _ omega0_pos
    · exact fun h => absurd h (not_lt.2 (B.nx B.rg.limit.pos).le)
    · intro x y _ _ i1 i2 h
      have := np_pow (ε_ 0) _ (by rw [he]; exact i1 (le_self_nadd.trans_lt h)) _ (by rw [he]; exact i2 (le_nadd_self.trans_lt h))
      rwa [he] at this
    · exact fun x _ _ hx h => absurd (h.trans (B.nx B.rg.limit.pos)) (not_lt.2 (lt_pow hx).le)
    · exact fun x _ _ _ h => absurd h (not_lt.2 (rg_nxt x).om_le)
    · intro π c ν _ _ _ i1 i2 h4 _ _ h6 hlt'
      have hc : c < Om1 := by
        rcases st_lt.1 h6 with h | ⟨_, h⟩
        exacts [h, absurd h (Ordinal.not_lt_zero _)]
      rcases (psi_le (N := N) (K := B.K) π ν c).lt_or_eq with h7 | h7
      swap; · rw [h7] at hlt' ⊢; exact i1 hlt'
      have cd := psi_cand h7
      obtain rfl : π = Om1 := le_antisymm (not_lt.1 fun h9 => absurd (cd.cl _ hOK h9) (not_lt.2 hlt'.le)) h4.1.om_le
      have hν : ∀ i, 2 ≤ i → i < N → ν i = nl i := by
        intro i h9 h10
        by_contra h11
        have := (Mh.iff.1 (cd.mh i h9 h10)).1 h11
        obtain ⟨n, hn⟩ : ∃ n, i - 1 = n + 1 := ⟨i - 2, by omega⟩
        rw [hn] at this
        exact absurd hlt' (not_lt.2 this.rg.om_le)
      rw [psi_ext hν, (Loc.val B.rg (fun _ => B.nx) hL c hc).1, zero_add]
      exact hp ((Ex_le _ _).2.trans_lt (hs (i2 hc)))
  have hle : psi N B.K Om1 nl Om1 ≤ ε_ 0 :=
    psi_le_cand ⟨hlt, fun _ _ _ => Mh.nil, fun _ _ _ _ h => absurd h id, fun _ _ _ _ h => absurd h id, fun x hx => hmem x (by rw [code_nl] at hx; exact hx), hOK, hOK⟩
  refine le_antisymm hle ?_
  have cd := psi_cand (hle.trans_lt hlt)
  have cl := cd.cl
  rw [code_nl] at cl
  set κ := psi N B.K Om1 nl Om1 with hκ
  have h1 : ∀ x < κ, ω ^ x < κ := fun x hx =>
    have hx' : x < Om1 := hx.trans (hle.trans_lt hlt)
    cl _ (h_powK B.rg (fun _ => B.nx) (comp_Iio _) (fun b hb => st_lt.2 (Or.inl (hb.trans_lt hx'))) (H_sub _ _ hx) (hx'.trans (B.nx B.rg.limit.pos))) (hO.wpow hx')
  obtain ⟨e, h2⟩ := psi_ap (N := N) (K := B.K) (a := Om1) (ν := nl) (om_reg B)
  rw [← hκ] at h2
  have h3 : ω ^ κ = κ := by
    refine le_antisymm (not_lt.1 fun h4 => ?_) (right_le_opow _ one_lt_omega0)
    have h5 : e < κ := by
      have h6 : e ≤ κ := by conv_rhs => rw [h2]
                            exact right_le_opow _ one_lt_omega0
      refine lt_of_le_of_ne h6 fun h7 => ?_
      rw [← h7, ← h2, h7] at h4; exact lt_irrefl _ h4
    have := h1 e h5; rw [← h2] at this; exact lt_irrefl _ this
  obtain ⟨a, ha⟩ : ∃ a, veblen 1 a = κ := by
    have e : veblen 1 = deriv (veblen 0) := by rw [← veblen_succ, Ordinal.succ_zero]
    rw [e]
    obtain ⟨a, ha⟩ := ((isNormal_veblen 0).fp_iff_deriv).1 (show veblen 0 κ = κ by rw [veblen_zero_apply]; exact h3)
    exact ⟨a, ha⟩
  rw [← ha]; exact (veblen_right_strictMono 1).monotone (Ordinal.zero_le _)
end ROCF.Own
