import ReflectionOCF.UpperBound.Abstract.Collapsing

/-!
# The upper bound, up to embedding and soundness (arXiv:1907.07611, proof of Theorem 1.1), `N ≥ 3`

A controlled derivation of a `Σ₁(Ω)` sentence `θ` with height `b` and cut rank `K + m` (this is what the
embedding of `KP + Π_N`-reflection provides) is turned into a derivation of `θ^{(δ,Ω)}` with `δ < Ω` and
arbitrarily small cut rank, `δ = φ_β(β)`, `β = ψ_Ω(ω^{K + b_m + 1})`, `b_m` an `m`-fold power of `b`.

Instances of the assumptions: `UpperBound.Instance`, `UpperBound.Embedding.LanguageLinks` (the functions of `Definition.Psi`, every `N ≥ 3`).
-/

namespace ROCF.Upper
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Set

variable {T : Type} [LinearOrder T] [WellFoundedLT T] {N : ℕ} {S : Sys T N} {L : RLang T S.Cd}
  (Q : Link S L)

/-- `K + m`. -/
def Sys.Kp (S : Sys T N) (m : ℕ) : T := (fun x => S.ns x S.one)^[m] S.K

/-- Cut rank `K + m` can be lowered to `K`. -/
theorem lowerK {Θ : Set T} {γ : T} {Γ : Set L.F} : ∀ (m : ℕ) {b : T}, Der S L γ Θ b (S.Kp m) Γ →
    Der S L γ Θ (S.A.ex^[m] b) S.K Γ := by
  intro m
  induction m with
  | zero => exact fun h => h
  | succ m ih =>
    intro b h
    have hK : S.K ≤ S.Kp m := by
      have : ∀ n : ℕ, S.K ≤ S.Kp n := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n ih =>
          show S.K ≤ (fun x => S.ns x S.one)^[n + 1] S.K
          rw [Function.iterate_succ_apply']; exact ih.trans (S.lt_one _).le
      exact this m
    have e : S.Kp (m + 1) = S.ns (S.Kp m) S.one := Function.iterate_succ_apply' _ _ _
    rw [e] at h
    rw [Function.iterate_succ_apply]
    refine ih (h.elimStep S.A (fun C hC => ?_) (fun q H' hq _ => (S.reg_le_K (okR_reg q hq)).trans hK)
      (S.A.good_ext Θ (S.good_H γ)))
    by_contra h1
    exact absurd (S.one_le (not_le.1 h1)) (not_le.2 hC)

include Q in
/-- **Main theorem of this part, for every `N ≥ 3`.** `o` is any index with `o ∈ H_o(∅)` (e.g. `0`). -/
theorem upper (hN : 3 ≤ N) {θ : L.F} (hθ : L.Cls false 1 S.Om θ) {o : T} (ho : o ∈ (S.H o).cl ∅)
    (hKm : ∀ γ, S.K ∈ (S.H γ).cl ∅) {m : ℕ} {b : T} (h : Der S L o ∅ b (S.Kp m) {θ}) :
    let β := S.p0 S.Om (S.hat o S.K (S.A.ex^[m] b))
    let δ := S.A.phi β β
    β < S.Om ∧ δ < S.Om ∧ ∀ c < S.Om,
      Der S L (S.ns (S.hat o S.K (S.A.ex^[m] b)) S.one) ∅ δ c {L.rel δ S.Om θ} := by
  intro β δ
  have hOK := S.reg_le_K S.reg_om
  have h1 := lowerK m h
  have hbm := h1.ht
  rw [base_ext] at hbm
  have h2 := coll Q hN S.K (S.reg_cd (S.mah_reg S.mah_K)) le_rfl _ o ∅ S.Om {θ} S.reg_om hOK ho
    (S.om_mem _ _) (hKm _) (empty_subset _) (fun _ _ _ _ _ _ _ => empty_subset _) (finite_singleton θ)
    (by rintro _ rfl; exact hθ) h1
  have hle : o ≤ S.hat o S.K (S.A.ex^[m] b) := S.le_ns _ _
  have hs : (S.H o).cl ∅ ⊆ (S.H (S.hat o S.K (S.A.ex^[m] b))).cl (Iio S.Om) :=
    cl_mono hle (empty_subset _)
  have hβ : β < S.Om := S.ok_lt (S.ok_zero S.reg_om (S.om_mem _ _)
    (S.ns_mem.2 ⟨hs ho, S.w_mem (hKm _ |> fun h => cl_mono le_rfl (empty_subset _) h) (hs hbm)⟩))
  have hδ : δ < S.Om := S.reg_phi S.reg_om hβ hβ
  refine ⟨hβ, hδ, fun c hc => ?_⟩
  have h3 := h2.up le_rfl h2.ht (S.le_up c _)
  have hβm := h2.ht
  have h4 := D.predicative S.A (fun H C hg hC => Q.rk_op hg hC) (S.A.good_ext ∅ (S.good_H _)) hβm
    (by rw [S.A_K]; exact hβ.trans_le hOK) (by rw [S.A_K]; exact hβ.trans_le hOK)
    (fun q H' hq hp => absurd ((S.om_le (okR_reg q hq)).trans hp) (not_le.2 (S.reg_up S.reg_om hc hβ))) h3
  have h5 := boundedness (β := δ) hθ hδ h4 ∅ le_rfl h4.ht (by simp) (by simpa using h4.k)
  simpa using h5
end ROCF.Upper
