import ReflectionOCF.LowerBound.Terms.Comparison
import ReflectionOCF.LowerBound.Terms.Facts2

/-!
# When a collapse is legal

`adm_pos`, `ps_ok`: an admissible triple with closed arguments gives a proper collapse. `rg_ps`: regular collapses. `cd_ps`: collapses that are cardinals.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Nt
open Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Tt
variable {N : ℕ} {B : Big N} {β : Ordinal.{0}}

/-- `K` has all degrees `(0, …, 0, b)`; collapses have their degrees. -/
theorem adm_pos {π b : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK B.K π) (h : AdmK N B.K π ν b) (hc : ∀ i, 2 ≤ i → i < N → Coh (Hc N B.K) (Iio π) (ν i)) :
    Pos 1 π (Mhs N B.K 2 ν) := by
  have h3 := B.h3
  -- one lowered level `k`, and `ν_i = 0` for `i > k`
  have key : ∀ k, 2 ≤ k → k < N → Pos k π univ → (∀ i, 2 ≤ i → i ≤ k → Mh N (Hc N B.K) π i (ν i)) → (∀ i, k < i → i < N → ν i = .nil) → Pos 1 π (Mhs N B.K 2 ν) := by
    intro k hk hkN hP hm hn
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine ((refl_all (N := N) (K := B.K) (ξ := ν) (n + 1) le_rfl hkN hm hP).le (by omega)).mono fun κ h5 _ i h6 h7 => ?_
    rcases Nat.lt_or_ge (n + 1) i with h8 | h8
    · rw [hn i h8 h7]; exact Mh.nil
    · exact h5 i h6 h8
  cases h with
  | nil _ h2 => exact hπ.1.pos1.mono fun κ _ _ i hi hi' => by rw [h2 i hi hi']; exact Mh.nil
  | top _ h2 =>
    refine key (N - 1) (by omega) (by omega) B.hK (fun i hi hi' => ?_) fun i hi hi' => by omega
    rw [h2 i hi (by omega)]
    split_ifs with h4
    · subst h4; exact Mh.sn (by omega) (by omega) B.hK Mh.nil (fun _ => Mh.nil) (fun _ => rfl) _
    · exact Mh.nil
  | @step _ _ _ σ μ b' h4 h5 h6 h7 h8 h9 hR =>
    have hcd := psi_cand (N := N) (K := B.K) (h8.trans_lt h9)
    rw [h8] at hcd
    rcases hR with ⟨k, g1, g2, g3, g4, g5⟩ | ⟨g1, g2⟩
    · have hP : Pos k π univ := (Mh.iff.1 (hcd.mh (k + 1) (by omega) g2)).1 g3
      refine key k g1 (by omega) hP (fun i hi hi' => ?_) fun i hi hi' => by rw [g5 i (by omega) hi', if_neg (by omega), if_neg (by omega)]
      rw [g5 i hi (by omega)]
      split_ifs with g6 g7
      · exact hcd.mh i hi (by omega)
      · subst g7; exact Mh.sn (by omega) (by omega) hP (hcd.mh i hi (by omega)) (fun h => hcd.mh _ (by omega) h) (fun h => by omega) _
      · omega
    · exact (Mh.iff.1 (hcd.mh 2 le_rfl g1)).2 ν g2 hc
theorem ps_ok {π b : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK B.K π) (h : AdmK N B.K π ν b) (h1 : π ∈ Hc N B.K b (Iio π)) (h2 : b ∈ Hc N B.K b (Iio π))
    (h3 : ∀ c ∈ cfs N ν, c ∈ Hc N B.K b (Iio π) ∧ c ∈ Hc N B.K c (Iio π)) : psi N B.K π ν b < π :=
  psi_lt (adm_pos hπ h fun i hi hi' c hc => (h3 c ⟨i, hi, hi', hc⟩).2) h1 h2 h3
/-- The conditions are necessary. -/
theorem ps_nec {π d s : Tt} (h : PsL B β π d s) : ev B π ∈ Hc N B.K (ev B s) (Iio (ev B π)) ∧ ev B s ∈ Hc N B.K (ev B s) (Iio (ev B π)) ∧
    ∀ c ∈ cfs N (nu B d), c ∈ Hc N B.K (ev B s) (Iio (ev B π)) ∧ c ∈ Hc N B.K c (Iio (ev B π)) := by
  have c := h.cand
  have m : Iio (ev B (ps π d s)) ⊆ Iio (ev B π) := Iio_subset_Iio h.lt.le
  refine ⟨H_mono le_rfl m c.pi, H_mono le_rfl m c.arg, ?_⟩
  rintro x ⟨i, hi, hi', hx⟩
  exact ⟨H_mono le_rfl m (c.cf i hi hi' x hx), H_mono le_rfl m (c.coh i hi hi' x hx)⟩
/-- Collapses of nonzero degree are regular. -/
theorem rg_ps {π d s : Tt} (h : PsL B β π d s) : RegK B.K (ev B (ps π d s)) ↔ ∃ i, nu B d i ≠ .nil := by
  refine ⟨fun h1 => deg_ne h h1.1, fun ⟨i, h1⟩ => ⟨?_, h.lt.le.trans h.rg.2⟩⟩
  obtain ⟨h2, h3⟩ := rng_nu h.vq h1
  have h4 := (Mh.iff.1 (h.cand.mh i h2 h3)).1 h1
  exact (h4.le (show 1 ≤ i - 1 by omega)).rg
/-- Cardinals among the collapses. -/
theorem cd_ps {π d s : Tt} (h : PsL B β π d s) : IsCd (ev B (ps π d s)) ↔ ¬ ∃ m, π = nx m := by
  constructor
  · rintro h1 ⟨m, rfl⟩
    have hm := h.pL
    have h2 := (hu h.pL).1 h.cand.pi
    have h3 : ev B m ∈ Hc N B.K (ev B s) (Iio (ev B (ps (nx m) d s))) := (hu hm.2.1).2 fun π' d' s' h4 => h2 π' d' s' (by
      have h5 : ¬ ev B (nx m) < ev B (ps (nx m) d s) := h.lt.not_lt
      rw [sbL, if_neg h5]; exact List.mem_cons_of_mem _ h4)
    have h4 : ev B m < ev B (ps (nx m) d s) := h.cand.cl _ (H_mono (st0_le le_rfl) subset_rfl h3) (lt_nxt _)
    have h5 : ev B (nx m) ≤ ev B (ps (nx m) d s) := h1.nxt_le h4
    exact absurd h.lt (not_lt.2 h5)
  · intro h1
    have h2 : Om1 < ev B π := by
      rcases h.idx with h2 | rfl
      · cases π with
        | nx m => exact absurd ⟨m, rfl⟩ h1
        | ps σ m b =>
          have h3 := lg_ps.1 h.pL
          exact (h.rg.1.om_le).lt_of_ne (psi_nxt h3.rg h3.lt (ev_pos (p := ps σ m b) trivial h.pL))
        | _ => exact absurd h2 id
      · exact B.nx B.rg.limit.pos
    have h3 : Om1 < ev B (ps π d s) := h.cand.cl _ (h_nxt h_zero B.rg.limit.pos) h2
    rcases psi_crd h.rg h.lt with h4 | h4
    · exact ⟨h4, h3.le⟩
    · exfalso
      have h6 : ev B (ps π d s) < ev B π := h.lt
      rcases h.idx with h5 | rfl
      · cases π with
        | nx m => exact h1 ⟨m, rfl⟩
        | ps σ m b => have h5 := lg_ps.1 h.pL; exact psi_nxt h5.rg h5.lt h6 h4.symm
        | _ => exact absurd h5 id
      · exact absurd h4 (B.nx h6).ne'
theorem cd_nx (m : Tt) : IsCd (ev B (nx m)) := (rg_nxt _).cd
end ROCF.Nt
end
