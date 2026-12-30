import ReflectionOCF.UpperBound.Abstract.Lowering

/-!
# Collapsing (arXiv:1907.07611, Lemma 5.2), for every `N ≥ 3`

From `(H_γ, Θ) ⊢^a_μ Γ` with `Γ ⊆ Σ₁(λ)`, `λ ≤ μ`, to `(H_{â+1}, Θ) ⊢^β_β Γ`, `â = γ # ω^{μ+a+1}`,
`β = ψ_λ(â)`. In the paper `μ` is regular; the case of a cut whose rank lies above a singular cardinal needs
the lemma for all cardinals `μ`, so it is stated in that generality.
-/

namespace ROCF.Upper
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Set

variable {T : Type} [LinearOrder T] {N : ℕ} {S : Sys T N} {L : RLang T S.Cd}

/-- `â = γ # ω^{μ+a+1}`. -/
def Sys.hat (S : Sys T N) (γ μ a : T) : T := S.ns γ (S.w μ a)

/-- Assumption (31) of the paper, for those `d` for which `ψ_ρ(γ#d)` is a term. -/
def Asm (S : Sys T N) (γ lam μ : T) (Θ : Set T) : Prop :=
  ∀ ρ d, S.Reg ρ → lam ≤ ρ → ρ ≤ μ → ρ ∈ (S.H (S.ns γ d)).cl (Iio ρ) →
    S.ns γ d ∈ (S.H (S.ns γ d)).cl (Iio ρ) → Θ ⊆ Iio (S.p0 ρ (S.ns γ d))

theorem Asm.shift {γ lam μ lam' μ' e : T} {Θ : Set T} (h : Asm S γ lam μ Θ) (h1 : lam ≤ lam')
    (h2 : μ' ≤ μ) : Asm S (S.ns γ e) lam' μ' Θ := by
  intro ρ d hρ h3 h4 h5 h6
  rw [S.ns_assoc] at h5 h6 ⊢
  exact h ρ _ hρ (h1.trans h3) (h4.trans h2) h5 h6

theorem okR_reg {H : Op T} (r : (rules S L).R) (h : (rules S L).ok r H) : S.Reg ((rules S L).pos r) := by
  rcases r with C | ⟨π, k, ν, Δ⟩
  · exact S.reg_om
  · exact S.mah_reg h.1

variable [WellFoundedLT T] (Q : Link S L)
include Q

/-- **Lemma 5.2**, for every `N ≥ 3`. -/
theorem coll (hN : 3 ≤ N) : ∀ (μ : T), S.Cd μ → μ ≤ S.K → ∀ (a γ : T) (Θ : Set T) (lam : T)
    (Γ : Set L.F), S.Reg lam → lam ≤ μ → γ ∈ (S.H γ).cl Θ → lam ∈ (S.H γ).cl Θ → μ ∈ (S.H γ).cl Θ →
    Θ ⊆ Iio lam → Asm S γ lam μ Θ → Γ.Finite → (∀ A ∈ Γ, L.Cls false 1 lam A) →
    Der S L γ Θ a μ Γ →
    Der S L (S.ns (S.hat γ μ a) S.one) Θ (S.p0 lam (S.hat γ μ a)) (S.p0 lam (S.hat γ μ a)) Γ := by
  classical
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ MIH =>
  intro hμc hμK a
  induction a using WellFoundedLT.induction with
  | ind a SIH =>
  intro γ Θ lam Γ hlam hlμ hγm hlm hμm hΘ hAsm hfin hcl h
  have hKz : ∀ {γ' : T} {X : Set T} (i : ℕ), 2 ≤ i → i < N → S.Kc S.z ⊆ (S.H γ').cl X :=
    fun i _ _ => by rw [S.K_z]; exact empty_subset _
  have ham : a ∈ (S.H γ).cl Θ := by have := h.ht; rwa [base_ext] at this
  have hkm : ∀ A ∈ Γ, L.k A ⊆ (S.H γ).cl Θ := fun A hA => by
    have := h.k A hA; rwa [base_ext] at this
  have hΘμ : Θ ⊆ Iio μ := hΘ.trans (Iio_subset_Iio hlμ)
  -- `ψ_σ(y)` for `σ ∈ [λ, μ]` in the hull and `y = γ # e`
  have okp : ∀ {σ e : T}, S.Reg σ → lam ≤ σ → σ ≤ μ → σ ∈ (S.H (S.ns γ e)).cl Θ →
      S.ns γ e ∈ (S.H (S.ns γ e)).cl Θ →
      S.Ok σ (fun _ => S.z) (S.ns γ e) ∧ Θ ⊆ Iio (S.p0 σ (S.ns γ e)) ∧
        ∀ x ∈ (S.H (S.ns γ e)).cl Θ, x < σ → x < S.p0 σ (S.ns γ e) := by
    intro σ e h1 h2 h3 h4 h5
    have hsub := cl_mono (S := S) (le_refl (S.ns γ e)) (hΘ.trans (Iio_subset_Iio h2))
    have h6 := S.ok_zero h1 (hsub h4) (hsub h5)
    have h7 := hAsm σ e h1 h2 h3 (hsub h4) (hsub h5)
    exact ⟨h6, h7, fun x hx hl => in_psi h6 (cl_mono le_rfl h7 hx) hl⟩
  have hge : ∀ e, (S.H γ).cl Θ ⊆ (S.H (S.ns γ e)).cl Θ := fun e => cl_mono (S.le_ns _ _) subset_rfl
  have hatm : ∀ {b : T}, b ∈ (S.H γ).cl Θ → S.hat γ μ b ∈ (S.H (S.hat γ μ b)).cl Θ := fun hb =>
    S.ns_mem.2 ⟨hge _ hγm, S.w_mem (hge _ hμm) (hge _ hb)⟩
  set y := S.hat γ μ a with hy
  set β := S.p0 lam y with hβ
  obtain ⟨hokβ, hΘβ, hβb⟩ := okp hlam le_rfl hlμ (hge (S.w μ a) hlm) (hatm ham)
  have hβb' : ∀ x ∈ (S.H γ).cl Θ, x < lam → x < β := fun x hx => hβb x (hge _ hx)
  -- smaller arguments
  have mono2 : ∀ {σ y0 e : T} {X : Set T}, S.Reg σ → lam ≤ σ → σ ≤ μ → σ ∈ (S.H (S.ns γ e)).cl Θ →
      S.ns γ e ∈ (S.H (S.ns γ e)).cl Θ → X ⊆ Iio (S.p0 σ (S.ns γ e)) → γ ≤ y0 → y0 < S.ns γ e →
      σ ∈ (S.H y0).cl (Θ ∪ X) → y0 ∈ (S.H y0).cl (Θ ∪ X) → S.p0 σ y0 < S.p0 σ (S.ns γ e) := by
    intro σ y0 e X h1 h2 h3 h4 h5 hX h6 h7 h8 h9
    obtain ⟨h10, h11, h12⟩ := okp h1 h2 h3 h4 h5
    have hs : Θ ∪ X ⊆ Iio σ := union_subset (hΘ.trans (Iio_subset_Iio h2))
      (hX.trans (Iio_subset_Iio (S.ok_lt h10).le))
    exact psi_mono (S.ok_zero h1 (cl_mono le_rfl hs h8) (cl_mono le_rfl hs h9)) h10 h7
      (cl_mono h7.le (union_subset h11 hX) h9)
  have hya : S.ns γ (S.w μ a) = y := rfl
  have hlow : ∀ {y0 : T}, γ ≤ y0 → y0 < y → y0 ∈ (S.H y0).cl Θ → S.p0 lam y0 < β := by
    intro y0 h1 h2 h3
    refine mono2 (X := ∅) (e := S.w μ a) hlam le_rfl hlμ (hge _ hlm) (hatm ham) (empty_subset _) h1 h2 ?_ ?_
    · rw [union_empty]; exact cl_mono h1 subset_rfl hlm
    · rw [union_empty]; exact h3
  have hbasey : (S.H γ).cl Θ ⊆ ((S.H (S.ns y S.one)).ext Θ).base := by
    rw [base_ext]; exact cl_mono ((S.le_ns _ _).trans (S.le_ns _ _)) subset_rfl
  have hβm : β ∈ ((S.H (S.ns y S.one)).ext Θ).base := by
    rw [base_ext]
    have h1 : (S.H y).cl Θ ⊆ (S.H (S.ns y S.one)).cl Θ := cl_mono (S.le_ns _ _) subset_rfl
    exact S.ok_mem hokβ (S.lt_one _) (h1 (hge _ hlm)) (h1 (hatm ham)) fun i h1 h2 => hKz i h1 h2
  have hkΓ : ∀ A ∈ Γ, L.k A ⊆ ((S.H (S.ns y S.one)).ext Θ).base := fun A hA => (hkm A hA).trans hbasey
  have hopy : ∀ {g : T}, g ≤ S.ns y S.one → (S.H g).ext Θ ≤ (S.H (S.ns y S.one)).ext Θ := fun h =>
    Op.ext_mono (S.H_mono h) Θ
  -- the goal follows from smaller data
  have fin0 : ∀ {g h r : T}, g ≤ S.ns y S.one → h ≤ β → r ≤ β → Der S L g Θ h r Γ →
      Der S L (S.ns y S.one) Θ β β Γ := fun h1 h2 h3 h4 =>
    h4.weaken (hopy h1) h2 hβm h3 subset_rfl hkΓ
  have clsUp : ∀ {σ : T}, S.Reg σ → lam ≤ σ → ∀ A ∈ Γ, L.Cls false 1 σ A := by
    intro σ h1 h2 A hA
    rcases h2.lt_or_eq with h2 | rfl
    · exact L.cls_lo (L.cls_rk (S.reg_cd h1) h2 (hcl A hA))
    · exact hcl A hA
  -- the main induction hypothesis, for a smaller cut rank `ρ`
  have mihEnd : ∀ {ρ e δ : T}, ρ < μ → S.Cd ρ → lam ≤ ρ → e < S.w μ a →
      S.ns γ e ∈ (S.H (S.ns γ e)).cl Θ → ρ ∈ (S.H (S.ns γ e)).cl Θ → δ < μ →
      Der S L (S.ns γ e) Θ δ ρ Γ → Der S L (S.ns y S.one) Θ β β Γ := by
    intro ρ e δ h1 h2 h3 h4 h5 h6 h7 h8
    have h9 := MIH ρ h1 h2 (h1.le.trans hμK) δ (S.ns γ e) Θ lam Γ hlam h3 h5 (hge _ hlm) h6 hΘ
      (hAsm.shift le_rfl h1.le) hfin hcl h8
    have hδm : δ ∈ (S.H (S.ns γ e)).cl Θ := by have := h8.ht; rwa [base_ext] at this
    have h10 : S.hat (S.ns γ e) ρ δ < y := by
      show S.ns (S.ns γ e) (S.w ρ δ) < S.ns γ (S.w μ a)
      rw [S.ns_assoc]; exact S.ns_lt (S.w_ns h4 (S.w_small hμc h1 h7))
    have hm1 : S.ns γ e ≤ S.hat (S.ns γ e) ρ δ := S.le_ns _ _
    have h11 : S.hat (S.ns γ e) ρ δ ∈ (S.H (S.hat (S.ns γ e) ρ δ)).cl Θ :=
      cl_mono hm1 subset_rfl (S.ns_mem.2 ⟨h5, S.w_mem h6 hδm⟩)
    have h12 := (hlow ((S.le_ns _ _).trans hm1) h10 h11).le
    exact fin0 (ns_le h10.le le_rfl) h12 h12 h9
  -- cut rank below the next regular ordinal after `x`: predicative cut elimination, then `mihEnd`
  have finish : ∀ {x e h r : T}, lam ≤ x → x < μ → e < S.w μ a → S.ns γ e ∈ (S.H (S.ns γ e)).cl Θ →
      x ∈ (S.H (S.ns γ e)).cl Θ → h < S.nx x → r < S.nx x → r ∈ (S.H (S.ns γ e)).cl Θ →
      Der S L (S.ns γ e) Θ h r Γ → Der S L (S.ns y S.one) Θ β β Γ := by
    intro x e h r h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hxK : x < S.K := h2.trans_le hμK
    have hσ := S.nx_reg hxK
    have hσμ := S.nx_le hμc h2
    have hσK := hσμ.trans hμK
    have hρx := S.crd_le x
    have hρσ : S.crd x < S.nx x := hρx.trans_lt (S.lt_nx hxK)
    have hlρ : lam ≤ S.crd x := S.le_crd hlam (h1.trans_lt (S.lt_nx hxK))
    have h10 := h9.up le_rfl h9.ht (S.le_up (S.crd x) r)
    have h11 := D.predicative S.A (fun H C hg hC => ?_) (S.A.good_ext Θ (S.good_H _)) (by rw [base_ext]; exact h8)
      (by rw [S.A_K]; exact h7.trans_le hσK) (by rw [S.A_K]; exact h6.trans_le hσK)
      (fun q H' hq hp => S.le_crd (okR_reg q hq) (hp.trans_lt (S.reg_up hσ hρσ h7))) h10
    · exact mihEnd (hρx.trans_lt h2) (S.crd_cd ((S.om_le hlam).trans h1)) hlρ h3 h4
        (S.crd_mem hlam hΘ h1 h5).1 ((S.reg_phi hσ h7 h6).trans_le hσμ) h11
    · exact Q.rk_op hg hC
  -- the subsidiary induction hypothesis
  have sih2 : ∀ {σ a1 z : T} {X : Set T} {Γ1 : Set L.F}, S.Reg σ → lam ≤ σ → σ ≤ μ →
      σ ∈ (S.H γ).cl Θ → a1 < a → z ∈ (S.H γ).cl Θ → z < σ → (∀ x ∈ X, x ≤ z) → Γ1.Finite →
      (∀ A ∈ Γ1, L.Cls false 1 σ A) → D (rules S L) (((S.H γ).ext Θ).ext X) a1 μ Γ1 →
      D (rules S L) (((S.H (S.ns (S.hat γ μ a1) S.one)).ext Θ).ext X) (S.p0 σ (S.hat γ μ a1))
        (S.p0 σ (S.hat γ μ a1)) Γ1 := by
    intro σ a1 z X Γ1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    have hle : (S.H γ).cl Θ ⊆ (S.H γ).cl (Θ ∪ X) := (S.H γ).mono subset_union_left
    have h12 := SIH a1 h5 γ (Θ ∪ X) σ Γ1 h1 h3 (hle hγm) (hle h4) (hle hμm)
      (union_subset (hΘ.trans (Iio_subset_Iio h2)) fun x hx => (h8 x hx).trans_lt h7)
      ((by
        have := hAsm.shift (e := S.one) h2 (le_refl μ)
        intro ρ d hρ h13 h14 h15 h16
        have h17 := hAsm ρ d hρ (h2.trans h13) h14 h15 h16
        refine union_subset h17 fun x hx => (h8 x hx).trans_lt ?_
        exact in_psi (S.ok_zero hρ h15 h16) (cl_mono (S.le_ns _ _) h17 h6) (h7.trans_le h13)) :
        Asm S γ σ μ (Θ ∪ X)) h9 h10 (h11.op (Op.ext_ext_le _ _ _))
    exact h12.op (Op.ext_ext_ge _ _ _)
  have hatlt : ∀ {a1 : T}, a1 < a → S.hat γ μ a1 < y := fun h => S.ns_lt (S.w_lt h)
  -- comparison of `ψ_σ(â₁)` and `ψ_σ(â₂)`
  have mono3 : ∀ {σ a1 a2 z : T} {X : Set T}, S.Reg σ → lam ≤ σ → σ ≤ μ → σ ∈ (S.H γ).cl Θ →
      a2 ∈ (S.H γ).cl Θ → z ∈ (S.H γ).cl Θ → z < σ → (∀ x ∈ X, x ≤ z) → a1 ∈ (S.H γ).cl (Θ ∪ X) →
      a1 < a2 → S.p0 σ (S.hat γ μ a1) < S.p0 σ (S.hat γ μ a2) := by
    intro σ a1 a2 z X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨-, -, h11⟩ := okp h1 h2 h3 (hge (S.w μ a2) h4) (hatm h5)
    have hle : (S.H γ).cl Θ ⊆ (S.H γ).cl (Θ ∪ X) := (S.H γ).mono subset_union_left
    have hle2 : (S.H γ).cl (Θ ∪ X) ⊆ (S.H (S.hat γ μ a1)).cl (Θ ∪ X) := cl_mono (S.le_ns _ _) subset_rfl
    exact mono2 h1 h2 h3 (hge _ h4) (hatm h5) (fun x hx => (h8 x hx).trans_lt (h11 z (hge _ h6) h7))
      (S.le_ns _ _) (S.ns_lt (S.w_lt h10)) (hle2 (hle h4))
      (S.ns_mem.2 ⟨hle2 (hle hγm), S.w_mem (hle2 (hle hμm)) (hle2 h9)⟩)
  have memD : ∀ {X : Set T} {a1 b : T} {Γ1 : Set L.F}, D (rules S L) (((S.H γ).ext Θ).ext X) a1 b Γ1 →
      a1 ∈ (S.H γ).cl (Θ ∪ X) := fun h => by
    have := (h.op (Op.ext_ext_le _ _ _)).ht; rwa [base_ext] at this
  -- the case `σ = λ`, with the final operator
  have sih1 : ∀ {a1 z : T} {X : Set T} {Γ1 : Set L.F}, a1 < a → z ∈ (S.H γ).cl Θ → z < lam →
      (∀ x ∈ X, x ≤ z) → Γ1.Finite → (∀ A ∈ Γ1, L.Cls false 1 lam A) →
      D (rules S L) (((S.H γ).ext Θ).ext X) a1 μ Γ1 →
      S.p0 lam (S.hat γ μ a1) < β ∧
      D (rules S L) (((S.H (S.ns y S.one)).ext Θ).ext X) (S.p0 lam (S.hat γ μ a1)) β Γ1 := by
    intro a1 z X Γ1 h1 h2 h3 h4 h5 h6 h7
    have h8 := mono3 hlam le_rfl hlμ hlm ham h2 h3 h4 (memD h7) h1
    have h9 := (sih2 hlam le_rfl hlμ hlm h1 h2 h3 h4 h5 h6 h7).op
      (Op.ext_mono (hopy (ns_le (hatlt h1).le le_rfl)) X)
    exact ⟨h8, h9.up le_rfl h9.ht h8.le⟩
  have hone : S.one ∈ (S.H γ).cl Θ := S.one_mem _ _
  have hone' : S.one < lam := S.reg_one hlam
  have sih0 : ∀ {a1 : T} {Γ1 : Set L.F}, a1 < a → Γ1.Finite → (∀ A ∈ Γ1, L.Cls false 1 lam A) →
      D (rules S L) ((S.H γ).ext Θ) a1 μ Γ1 → S.p0 lam (S.hat γ μ a1) < β ∧
      D (rules S L) ((S.H (S.ns y S.one)).ext Θ) (S.p0 lam (S.hat γ μ a1)) β Γ1 := by
    intro a1 Γ1 h1 h2 h3 h4
    obtain ⟨h5, h6⟩ := sih1 (X := ∅) h1 hone hone' (by simp) h2 h3 (h4.op (Op.le_ext _ _))
    exact ⟨h5, h6.drop (empty_subset _)⟩
  have clsI : ∀ {σ : T} {X : L.F}, S.Reg σ → lam ≤ σ → L.Cls false 1 σ X →
      ∀ A ∈ insert X Γ, L.Cls false 1 σ A := by
    rintro σ X h1 h2 hX A (rfl | hA)
    · exact hX
    · exact clsUp h1 h2 A hA
  have clsU : ∀ {σ : T} {Δ : Set L.F}, S.Reg σ → lam ≤ σ → (∀ A ∈ Δ, L.rk A < σ) →
      ∀ A ∈ Γ ∪ Δ, L.Cls false 1 σ A := by
    rintro σ Δ h1 h2 hX A (hA | hA)
    · exact clsUp h1 h2 A hA
    · exact L.cls_lo (hX A hA)
  by_cases htop : S.Mah μ ∧ ∃ k, 2 ≤ k ∧ Top S μ k
  · -- Case 1 of the paper: lower the degree of `μ` first
    obtain ⟨hμM, k, hk2, hT⟩ := htop
    have hμr := S.mah_reg hμM
    set y1 := S.ns (S.ns γ a) S.one with hy1
    have hγ1 : γ ≤ y1 := (S.le_ns _ _).trans (S.le_ns _ _)
    have hs1 : (S.H γ).cl Θ ⊆ (S.H y1).cl (Iio μ) := cl_mono hγ1 hΘμ
    have hy1m : y1 ∈ (S.H γ).cl Θ := S.ns_mem.2 ⟨S.ns_mem.2 ⟨hγm, ham⟩, hone⟩
    have hpar := S.mah_par hμM hk2 hT hΘμ hμm
    have hkN : k < N := by rcases hT with h1 | h1 <;> omega
    have hokκ : S.Ok μ (zt S μ k (S.ns γ a)) y1 := S.ok_low hμM hk2 hT (hs1 hμm) (hs1 hy1m)
      fun i => ⟨(hpar i).1.trans hs1, fun c hc => ((hpar i).2.1 c hc).trans hγ1⟩
    set κ := S.psi μ (zt S μ k (S.ns γ a)) y1 with hκ
    have hκμ : κ < μ := S.ok_lt hokκ
    have hκM : S.Mah κ := S.ok_mah hokκ ⟨k, hk2, hkN, by rw [zt_eq]; exact S.lo_ne _ _ _⟩
    have hκr := S.mah_reg hκM
    have hΘκ : Θ ⊆ Iio κ := by
      have h1 := hAsm μ (S.ns a S.one) hμr hlμ le_rfl
      rw [← S.ns_assoc] at h1
      exact (h1 (hs1 hμm) (hs1 hy1m)).trans (Iio_subset_Iio (S.ok_ge hokκ))
    have hCκ : (S.H γ).cl (Θ ∪ Iio κ) ∩ Iio μ ⊆ Iio κ := fun x hx =>
      S.ok_cl hokκ ⟨cl_mono hγ1 (union_subset hΘκ subset_rfl) hx.1, hx.2⟩
    set y2 := S.ns (S.ns γ a) κ with hy2
    have hΓk : ∀ A ∈ Γ, L.Cls true (k + 1) μ A := by
      intro A hA
      rcases hlμ.lt_or_eq with h1 | h1
      · exact L.cls_lo (L.cls_rk hμc h1 (hcl A hA))
      · rw [← h1]; exact L.cls_up (by omega) (hcl A hA)
    have h1 := lower Q hμM hk2 hT a Θ Γ κ hΘμ hμm hγm hpar hfin hΓk hκM hκμ hCκ
      (fun i h1 h2 => by rw [S.ok_m hokκ h1 h2]) h (S.ns y2 S.one) (S.lt_one _)
    have hy12 : y1 < S.ns y2 S.one := (S.ns_lt (S.reg_one hκr)).trans (S.lt_one _)
    have hγ2 : γ ≤ y2 := (S.le_ns _ _).trans (S.le_ns _ _)
    have hs2 : (S.H γ).cl Θ ⊆ (S.H (S.ns y2 S.one)).cl Θ :=
      cl_mono (hγ2.trans (S.le_ns _ _)) subset_rfl
    have hKζ : ∀ i, 2 ≤ i → i < N → S.Kc (zt S μ k (S.ns γ a) i) ⊆ (S.H γ).cl Θ := by
      intro i hi2 _
      rcases lt_trichotomy i k with h3 | rfl | h3
      · rw [zt_lt h3]; exact (hpar i).1
      · rw [zt_eq]
        exact (S.K_lo _ hμM hi2 hT).trans (union_subset (union_subset (hpar i).1 (hpar (i + 1)).1)
          (singleton_subset_iff.2 hy1m))
      · rw [zt_gt h3, S.K_z]; exact empty_subset _
    have hκm : κ ∈ (S.H (S.ns y2 S.one)).cl Θ := S.ok_mem hokκ hy12 (hs2 hμm) (hs2 hy1m)
      fun i h3 h4 => (hKζ i h3 h4).trans hs2
    have h2 : Der S L (S.ns y2 S.one) Θ (S.p0 μ y2) κ (L.rel κ μ '' Γ) := by
      refine h1.op (Op.ext_to (Op.le_ext _ _) ?_)
      rw [base_ext]
      exact union_subset ((S.H _).sub _) (singleton_subset_iff.2 hκm)
    have hκs : (S.H γ).cl Θ ⊆ (S.H γ).cl (Iio κ) := (S.H γ).mono hΘκ
    obtain ⟨hokB, hκB⟩ := bt hμr hκμ (hκs hμm) (hκs hγm) (hκs ham)
    have hey : S.ns a κ < S.w μ a := S.w_ns (S.w_arg _ _) (hκμ.trans (S.w_base _ _))
    have hy2y : y2 < y := by
      show S.ns (S.ns γ a) κ < S.ns γ (S.w μ a)
      rw [S.ns_assoc]; exact S.ns_lt hey
    have hκm2 : κ ∈ (S.H y2).cl Θ ∨ y2 = y1 := by
      rcases ((S.one_le (S.reg_one hκr)).trans (le_refl κ)) with _
      have : S.one ≤ κ := (S.reg_one hκr).le
      have h3 : y1 < y2 := S.ns_lt (S.reg_one hκr)
      exact Or.inl (S.ok_mem hokκ h3 (cl_mono hγ2 subset_rfl hμm) (cl_mono hγ2 subset_rfl hy1m)
        fun i h4 h5 => (hKζ i h4 h5).trans (cl_mono hγ2 subset_rfl))
    have hκm2' : κ ∈ (S.H y2).cl Θ := by
      rcases hκm2 with h3 | h3
      · exact h3
      · exact absurd h3 (S.ns_lt (S.reg_one hκr)).ne'
    have hy2m : y2 ∈ (S.H y2).cl Θ := S.ns_mem.2 ⟨S.ns_mem.2 ⟨cl_mono hγ2 subset_rfl hγm,
      cl_mono hγ2 subset_rfl ham⟩, hκm2'⟩
    rcases hlμ.lt_or_eq with hlμ' | rfl
    · have hlκ : lam < κ := hCκ ⟨(S.H γ).mono subset_union_left hlm, hlμ'⟩
      have e1 : L.rel κ μ '' Γ = Γ := by
        have : ∀ A ∈ Γ, L.rel κ μ A = A := fun A hA =>
          L.rel_lo ((L.cls_rk (S.reg_cd hκr) hlκ (hcl A hA)).trans hκμ)
        ext X; constructor
        · rintro ⟨A, hA, rfl⟩; rw [this A hA]; exact hA
        · intro hX; exact ⟨X, hX, this X hX⟩
      rw [e1] at h2
      have e2 : S.ns y2 S.one = S.ns γ (S.ns (S.ns a κ) S.one) := by
        rw [hy2, S.ns_assoc, S.ns_assoc, S.ns_assoc]
      rw [e2] at h2 hκm
      refine mihEnd hκμ (S.reg_cd hκr) hlκ.le (S.w_ns hey (S.w_one _ _)) ?_ hκm (S.ok_lt hokB) h2
      rw [← e2]
      exact S.ns_mem.2 ⟨cl_mono (S.le_ns _ _) subset_rfl hy2m, S.one_mem _ _⟩
    · have h3 := persistency (Γ₀ := Γ) hcl hκμ h2 Γ subset_rfl subset_union_right
        fun A hA => by rw [base_ext]; exact (hkm A hA).trans hs2
      have h4 := (hlow hγ2 hy2y hy2m).le
      exact fin0 (ns_le hy2y.le le_rfl) h4 (hκB.le.trans h4) h3
  -- left premises of a reflecting inference at `π'`, collapsed (Case 2 of the paper)
  have LC : ∀ {π' a0 : T} {ν : ℕ → S.E} {E : L.F}, S.Reg π' → lam ≤ π' → π' ≤ μ →
      π' ∈ (S.H γ).cl Θ → a0 < a → L.Cls true 2 π' E → Der S L γ Θ a0 μ (Γ ∪ {E}) →
      ∀ yy, yy = S.ns (S.hat γ μ a0) π' → S.Ok π' ν yy →
      (∀ i, 2 ≤ i → i < N → S.Kc (ν i) ⊆ (S.H γ).cl Θ) →
      Der S L (S.ns yy S.one) Θ (S.psi π' ν yy) (S.psi π' ν yy) (Γ ∪ {L.rel (S.psi π' ν yy) π' E}) := by
    intro π' a0 ν E h1 h2 h3 h4 h5 hE h6 yy hyy hok hKν
    set ρ := S.psi π' ν yy with hρ
    have hρπ : ρ < π' := S.ok_lt hok
    have ha0m : a0 ∈ (S.H γ).cl Θ := by have := h6.ht; rwa [base_ext] at this
    have hγy : γ ≤ yy := by rw [hyy]; exact (S.le_ns _ _).trans (S.le_ns _ _)
    have hyyg : yy ∈ (S.H γ).cl Θ := by
      rw [hyy]; exact S.ns_mem.2 ⟨S.ns_mem.2 ⟨hγm, S.w_mem hμm ha0m⟩, h4⟩
    have hsy : (S.H γ).cl Θ ⊆ (S.H yy).cl Θ := cl_mono hγy subset_rfl
    have eyy : yy = S.ns γ (S.ns (S.w μ a0) π') := by rw [hyy]; exact S.ns_assoc _ _ _
    have hΘρ : Θ ⊆ Iio ρ := by
      obtain ⟨-, h7, -⟩ := okp h1 h2 h3 (e := S.ns (S.w μ a0) π') (hge _ h4) (by
        rw [← eyy]; exact hsy hyyg)
      rw [← eyy] at h7
      exact h7.trans (Iio_subset_Iio (S.ok_ge hok))
    have hs1 : (S.H γ).cl Θ ⊆ (S.H yy).cl (Iio ρ) := cl_mono hγy hΘρ
    have hs2 : (S.H γ).cl Θ ⊆ ((S.H (S.ns yy S.one)).ext Θ).base := by
      rw [base_ext]; exact cl_mono (hγy.trans (S.le_ns _ _)) subset_rfl
    have hρm : ρ ∈ ((S.H (S.ns yy S.one)).ext Θ).base := by
      rw [base_ext]; rw [base_ext] at hs2
      exact S.ok_mem hok (S.lt_one _) (hs2 h4) (hs2 hyyg) fun i h7 h8 => (hKν i h7 h8).trans hs2
    -- `ψ_{π'}(y') < ρ` for `y' < yy` built from parameters below `ρ`
    have small : ∀ {y' : T} {X : Set T}, X ⊆ Iio ρ → γ ≤ y' → y' < yy → y' ∈ (S.H y').cl (Θ ∪ X) →
        S.p0 π' y' < ρ := by
      intro y' X hX h7 h8 h9
      have hs : Θ ∪ X ⊆ Iio ρ := union_subset hΘρ hX
      have hs' : Θ ∪ X ⊆ Iio π' := hs.trans (Iio_subset_Iio hρπ.le)
      have h10 : S.Ok π' (fun _ => S.z) y' := S.ok_zero h1
        (cl_mono h7 (subset_union_left.trans hs') h4) (cl_mono le_rfl hs' h9)
      exact in_psi hok (S.ok_mem h10 h8 (S.ok_in hok).1 (cl_mono h8.le hs h9)
        fun i h11 h12 => hKz i h11 h12) (S.ok_lt h10)
    have hkE : L.k E ⊆ (S.H γ).cl Θ := by have := h6.k E (Or.inr rfl); rwa [base_ext] at this
    have hkG : ∀ A ∈ Γ ∪ {L.rel ρ π' E}, L.k A ⊆ ((S.H (S.ns yy S.one)).ext Θ).base := by
      rintro A (hA | hA)
      · exact (hkm A hA).trans hs2
      · rw [mem_singleton_iff.1 hA]
        exact (L.rel_k hE).trans (insert_subset_iff.2 ⟨hρm, inter_subset_left.trans (hkE.trans hs2)⟩)
    by_cases hS1 : L.Cls false 1 π' E
    · -- `E` is `Σ₁(π')` (this includes sentences of rank `< π'`)
      have h7 := (sih2 (X := ∅) h1 h2 h3 h4 h5 hone (S.reg_one h1) (by simp)
        (hfin.union (finite_singleton E)) (by
          rintro A (hA | hA)
          · exact clsUp h1 h2 A hA
          · rw [mem_singleton_iff.1 hA]; exact hS1) (h6.op (Op.le_ext _ _))).drop (empty_subset _)
      have h8 : S.hat γ μ a0 < yy := by
        rw [hyy]; exact lt_of_lt_of_le (S.lt_one _) (ns_le le_rfl (S.reg_one h1).le)
      have h9 : S.p0 π' (S.hat γ μ a0) < ρ := small (X := ∅) (empty_subset _) (S.le_ns _ _) h8
        (by rw [union_empty]; exact hatm ha0m)
      have h10 : (S.H (S.ns (S.hat γ μ a0) S.one)).ext Θ ≤ (S.H (S.ns yy S.one)).ext Θ :=
        Op.ext_mono (S.H_mono (ns_le h8.le le_rfl)) Θ
      have h11 := (h7.op h10)
      have h12 := boundedness (C := E) (β := ρ) hS1 hρπ h11 Γ h9.le hρm
        (by rintro A (hA | hA); exacts [Or.inr hA, Or.inl hA])
        (D.k_insert (fun A hA => (hkm A hA).trans hs2) (hkE.trans hs2))
      exact h12.weaken (Op.le_refl' _) h9.le hρm h9.le
        (by rintro A (rfl | hA); exacts [Or.inr rfl, Or.inl hA]) hkG
    · -- `E ≡ ∀x∈L_{π'} E₁(x)`
      have hhi : π' ≤ L.rk E := not_lt.1 fun h7 => hS1 (L.cls_lo h7)
      have hdE : ¬ L.dj E := fun h7 => hS1 (L.cls_or hE h7)
      have key : ∀ i, L.J (L.rel ρ π' E) i → L.lv i < ρ ∧ L.J E i ∧
          L.cp (L.rel ρ π' E) i = L.rel ρ π' (L.cp E i) := by
        intro i hi
        have h7 := (L.rel_J hE hhi i).1 hi
        have h8 := (L.J_hi hE hhi i).2 (h7.trans hρπ)
        exact ⟨h7, h8, (rel_comp hρπ hE h8 h7).2⟩
      have facts : ∀ i, L.lv i < ρ → S.hat (S.ns γ (L.lv i)) μ a0 < yy ∧ L.kI i ⊆ Iio ρ ∧
          (S.H γ).cl Θ ⊆ (S.H (S.ns γ (L.lv i))).cl (Θ ∪ L.kI i) ∧
          S.ns γ (L.lv i) ∈ (S.H (S.ns γ (L.lv i))).cl (Θ ∪ L.kI i) ∧
          S.p0 π' (S.hat (S.ns γ (L.lv i)) μ a0) < ρ := by
        intro i h7
        have hyi : S.hat (S.ns γ (L.lv i)) μ a0 < yy := by
          rw [eyy]
          show S.ns (S.ns γ (L.lv i)) (S.w μ a0) < _
          rw [S.ns_assoc, S.ns_comm (L.lv i)]
          exact S.ns_lt (S.ns_lt (h7.trans hρπ))
        have hkI : L.kI i ⊆ Iio ρ := fun x hx => (L.kI_lv hx).trans_lt h7
        have hlvm : L.lv i ∈ (S.H (S.ns γ (L.lv i))).cl (Θ ∪ L.kI i) :=
          Q.lv_mem (subset_union_right.trans ((S.H _).sub _))
        have hsi : (S.H γ).cl Θ ⊆ (S.H (S.ns γ (L.lv i))).cl (Θ ∪ L.kI i) :=
          cl_mono (S.le_ns _ _) subset_union_left
        have hγi : S.ns γ (L.lv i) ∈ (S.H (S.ns γ (L.lv i))).cl (Θ ∪ L.kI i) :=
          S.ns_mem.2 ⟨hsi hγm, hlvm⟩
        refine ⟨hyi, hkI, hsi, hγi, small (X := L.kI i) hkI ((S.le_ns _ _).trans (S.le_ns _ _)) hyi ?_⟩
        have h10 : S.ns γ (L.lv i) ≤ S.hat (S.ns γ (L.lv i)) μ a0 := S.le_ns _ _
        exact cl_mono h10 subset_rfl (S.ns_mem.2 ⟨hγi, S.w_mem (hsi hμm) (hsi ha0m)⟩)
      refine .cj (L.rel ρ π' E) (fun i => S.p0 π' (S.hat (S.ns γ (L.lv i)) μ a0)) hkG hρm (Or.inr rfl)
        (fun h7 => hdE (L.rel_dj.1 h7)) (fun i hi => (facts i (key i hi).1).2.2.2.2) fun i hi => ?_
      · obtain ⟨h7, h8, h9⟩ := key i hi
        obtain ⟨hyi, hkI, hsi, hγi, hlt⟩ := facts i h7
        have h10 := h6.inversion hdE h8 (Γ' := Γ)
          (by rintro A (hA | hA); exacts [Or.inr hA, Or.inl hA])
          (D.k_insert (fun A hA => h6.k A (Or.inl hA)) (h6.k E (Or.inr rfl)))
        have hopi : ((S.H γ).ext Θ).ext (L.kI i) ≤ (S.H (S.ns γ (L.lv i))).ext (Θ ∪ L.kI i) :=
          Op.le_trans' (Op.ext_ext_le _ _ _) (Op.ext_mono (S.H_mono (S.le_ns _ _)) _)
        have hc1 : L.Cls false 1 π' (L.cp E i) := L.cls_cj hE hdE h8
        have h11 := SIH a0 h5 (S.ns γ (L.lv i)) (Θ ∪ L.kI i) π' (insert (L.cp E i) Γ) h1 h3 hγi
          (hsi h4) (hsi hμm) (union_subset (hΘ.trans (Iio_subset_Iio h2))
            (hkI.trans (Iio_subset_Iio hρπ.le))) (by
            intro ρ' d hρ' h12 h13 h14 h15
            refine union_subset (hAsm.shift h2 le_rfl ρ' d hρ' h12 h13 h14 h15) fun x hx => ?_
            have h16 := S.ok_zero hρ' h14 h15
            exact (L.kI_lv hx).trans_lt (in_psi h16
              (S.ns_mem.1 (S.ns_mem.1 (S.ok_in h16).2).1).2 ((h7.trans hρπ).trans_le h12)))
          (hfin.insert _) (clsI h1 h2 hc1) (h10.op hopi)
        have hopj : (S.H (S.ns (S.hat (S.ns γ (L.lv i)) μ a0) S.one)).ext (Θ ∪ L.kI i) ≤
            ((S.H (S.ns yy S.one)).ext Θ).ext (L.kI i) :=
          Op.le_trans' (Op.ext_mono (S.H_mono (ns_le hyi.le le_rfl)) _) (Op.ext_ext_ge _ _ _)
        have h12 := h11.op hopj
        have hle' := Op.base_mono (Op.le_ext ((S.H (S.ns yy S.one)).ext Θ) (L.kI i))
        have h13 := boundedness (C := L.cp E i) (β := ρ) hc1 hρπ h12 Γ hlt.le (hle' hρm) subset_rfl
          (D.k_insert (fun A hA => ((hkm A hA).trans hs2).trans hle') (h12.k _ (Or.inl rfl)))
        rw [h9]
        refine h13.weaken (Op.le_refl' _) le_rfl h13.ht hlt.le (insert_subset_insert subset_union_left) ?_
        exact D.k_insert (fun A hA => (hkG A hA).trans hle') (h13.k _ (Or.inl rfl))
  set sc : T → T := fun x => S.ns x S.one with hsc
  -- the right premise for the chosen `ρ`, and the cuts
  have RC : ∀ {π' a0 lam' e : T} {ν : ℕ → S.E} {Δ : Set L.F} {k' : ℕ} {b : Bool}, S.Reg π' → lam ≤ π' →
      π' ≤ μ → π' ∈ (S.H γ).cl Θ → a0 < a → a0 ∈ (S.H γ).cl Θ → e < a →
      ∀ yy, yy = S.ns (S.hat γ μ a0) π' → S.Ok π' ν yy →
      (∀ i, 2 ≤ i → i < N → S.Kc (ν i) ⊆ (S.H γ).cl Θ) →
      S.Reg lam' → lam ≤ lam' → lam' ≤ μ → lam' ∈ (S.H (S.ns yy S.one)).cl Θ → S.psi π' ν yy < lam' →
      Δ.Finite → (∀ δ ∈ Δ, L.Cls b k' π' δ) → (∀ δ ∈ Δ, L.k δ ⊆ (S.H γ).cl Θ) →
      (∀ δ ∈ Δ, L.rk (L.rel (S.psi π' ν yy) π' δ) < lam') →
      (∀ δ ∈ Δ, Der S L (S.ns yy S.one) Θ (S.psi π' ν yy) (S.psi π' ν yy)
        (Γ ∪ {L.neg (L.rel (S.psi π' ν yy) π' δ)})) →
      D (rules S L) (((S.H γ).ext Θ).ext {S.psi π' ν yy}) e μ (Γ ∪ L.rel (S.psi π' ν yy) π' '' Δ) →
      ∃ (e' : T) (n : ℕ), e' < S.w μ a ∧ S.ns γ e' ∈ (S.H (S.ns γ e')).cl Θ ∧
        S.psi π' ν yy ∈ (S.H (S.ns γ e')).cl Θ ∧
        S.Ok lam' (fun _ => S.z) (S.ns γ e') ∧
        Der S L (S.ns (S.ns γ e') S.one) Θ (sc^[n] (S.p0 lam' (S.ns γ e'))) (S.p0 lam' (S.ns γ e')) Γ := by
    intro π' a0 lam' e ν Δ k' b h1 h2 h3 h4 h5 ha0m he yy hyy hok hKν hl1 hl2 hl3 hl4 hl5 hΔf hΔc hΔk
      hΔr hL hR
    set ρ := S.psi π' ν yy with hρ
    have eyy : yy = S.ns γ (S.ns (S.w μ a0) π') := by rw [hyy]; exact S.ns_assoc _ _ _
    have hγy : γ ≤ yy := by rw [eyy]; exact S.le_ns _ _
    have hyyg : yy ∈ (S.H γ).cl Θ := by
      rw [hyy]; exact S.ns_mem.2 ⟨S.ns_mem.2 ⟨hγm, S.w_mem hμm ha0m⟩, h4⟩
    set g := S.ns yy S.one with hg
    have eg : g = S.ns γ (S.ns (S.ns (S.w μ a0) π') S.one) := by rw [hg, eyy, S.ns_assoc]
    have hs2 : (S.H γ).cl Θ ⊆ (S.H g).cl Θ := cl_mono (hγy.trans (S.le_ns _ _)) subset_rfl
    have hgm : g ∈ (S.H g).cl Θ := S.ns_mem.2 ⟨hs2 hyyg, S.one_mem _ _⟩
    have hρm : ρ ∈ (S.H g).cl Θ :=
      S.ok_mem hok (S.lt_one _) (hs2 h4) (hs2 hyyg) fun i h7 h8 => (hKν i h7 h8).trans hs2
    have hR' : Der S L g Θ e μ (Γ ∪ L.rel ρ π' '' Δ) := by
      refine hR.op (Op.ext_to (Op.ext_mono (S.H_mono (hγy.trans (S.le_ns _ _))) Θ) ?_)
      rw [base_ext]; exact singleton_subset_iff.2 hρm
    have hem : e ∈ (S.H g).cl Θ := by have := hR'.ht; rwa [base_ext] at this
    have h6 := SIH e he g Θ lam' (Γ ∪ L.rel ρ π' '' Δ) hl1 hl3 hgm hl4 (hs2 hμm)
      (hΘ.trans (Iio_subset_Iio hl2)) (by rw [eg]; exact hAsm.shift hl2 le_rfl)
      (hfin.union (hΔf.image _)) (clsU hl1 hl2 (by rintro _ ⟨δ, hδ, rfl⟩; exact hΔr δ hδ)) hR'
    set e' := S.ns (S.ns (S.ns (S.w μ a0) π') S.one) (S.w μ e)
    have ee : S.hat g μ e = S.ns γ e' := by
      show S.ns g (S.w μ e) = _; rw [eg, S.ns_assoc]
    have he' : e' < S.w μ a := S.w_ns (S.w_ns (S.w_ns (S.w_lt h5) (h3.trans_lt (S.w_base _ _)))
      (S.w_one _ _)) (S.w_lt he)
    rw [ee] at h6
    have hgle : g ≤ S.ns γ e' := by rw [← ee]; exact S.le_ns _ _
    have hs3 : (S.H g).cl Θ ⊆ (S.H (S.ns γ e')).cl Θ := cl_mono hgle subset_rfl
    have hem' : S.ns γ e' ∈ (S.H (S.ns γ e')).cl Θ := by
      rw [← ee]; rw [← ee] at hs3; exact S.ns_mem.2 ⟨hs3 hgm, S.w_mem (hs3 (hs2 hμm)) (hs3 hem)⟩
    obtain ⟨h7, h8, h9⟩ := okp hl1 hl2 hl3 (hs3 hl4) hem'
    set β2 := S.p0 lam' (S.ns γ e')
    have hρβ : ρ < β2 := h9 ρ (hs3 hρm) hl5
    refine ⟨e', hΔf.toFinset.card, he', hem', hs3 hρm, h7, ?_⟩
    have hs4 : (S.H g).cl Θ ⊆ ((S.H (S.ns (S.ns γ e') S.one)).ext Θ).base := by
      rw [base_ext]; exact cl_mono (hgle.trans (S.le_ns _ _)) subset_rfl
    have hopg : (S.H g).ext Θ ≤ (S.H (S.ns (S.ns γ e') S.one)).ext Θ :=
      Op.ext_mono (S.H_mono (hgle.trans (S.le_ns _ _))) Θ
    refine multiCut (𝓡 := rules S L) (H := (S.H (S.ns (S.ns γ e') S.one)).ext Θ) sc hΔf.toFinset
      (L.rel ρ π') S.lt_one (fun x hx => S.ns_mem.2 ⟨hx, S.one_mem _ _⟩) ?_ ?_ ?_
    · intro δ hδ
      have hδ' := hΔf.mem_toFinset.1 hδ
      refine h9 _ (Q.rk_mem ?_) (hΔr δ hδ')
      exact (L.rel_k (hΔc δ hδ')).trans (insert_subset_iff.2 ⟨hs3 hρm,
        inter_subset_left.trans ((hΔk δ hδ').trans (hs2.trans hs3))⟩)
    · intro δ hδ
      have h10 := (hL δ (hΔf.mem_toFinset.1 hδ)).op hopg
      exact (h10.up hρβ.le h6.ht hρβ.le).sub (by rintro A (hA | hA); exacts [Or.inr hA, Or.inl hA])
        (by rintro A (rfl | hA); exacts [h10.k _ (Or.inr rfl), h10.k _ (Or.inl hA)])
    · simpa using h6
  rcases lastInf h with ⟨A, i, a1, hA, hd, hi, hki, hl, ha1, h1⟩ | ⟨A, hA, hd, h1⟩ |
    ⟨C, a1, hr, ha1, h1, h2⟩ | ⟨C, a1, hC2, hOm, ha1, h1, h2⟩ |
    ⟨τ, k', ν, Δ, a0, hokR, hτ, ha0m, ha0, hl, hr⟩
  · -- (⋁)
    have hAc := hcl A hA
    obtain ⟨h2, h3⟩ := sih0 ha1 (hfin.insert _) (clsI hlam le_rfl (L.cls_cp hAc hi)) h1
    have hlv : L.lv i < lam := by
      by_cases hlo : L.rk A < lam
      · exact (L.J_lv hi).trans hlo
      · exact (L.J_hi hAc (not_lt.1 hlo) i).1 hi
    rw [base_ext] at hki
    exact .dj A i _ hkΓ hβm hA hd hi (hki.trans hbasey) (hβb' _ (Q.lv_mem hki) hlv) h2 h3
  · -- (⋀)
    have hAr : L.rk A < lam := by
      have h2 := L.cls_zero (L.cls_or (L.cls_neg (hcl A hA)) ((L.dj_neg A).2 hd))
      rwa [L.rk_neg] at h2
    haveI : Nonempty T := ⟨a⟩
    choose! f hf hD using h1
    have hS : ∀ i (hi : L.J A i), S.p0 lam (S.hat γ μ (f i)) < β ∧
        D (rules S L) (((S.H (S.ns y S.one)).ext Θ).ext (L.kI i)) (S.p0 lam (S.hat γ μ (f i))) β
          (insert (L.cp A i) Γ) := by
      intro i hi
      have hz : ∃ z ∈ (S.H γ).cl Θ, z < lam ∧ ∀ x ∈ L.kI i, x ≤ z := by
        rcases L.J_k (S.reg_cd hlam) hAr hi with h2 | ⟨x, hx, h2⟩
        · exact ⟨S.one, hone, hone', by rw [h2]; simp⟩
        · exact ⟨x, hkm A hA hx, (L.rk_k hx).trans_lt hAr, fun y hy => (h2 y hy).le⟩
      obtain ⟨z, h2, h3, h4⟩ := hz
      exact sih1 (hf i hi) h2 h3 h4 (hfin.insert _) (clsI hlam le_rfl (L.cls_cp (hcl A hA) hi)) (hD i hi)
    exact .cj A (fun i => S.p0 lam (S.hat γ μ (f i))) hkΓ hβm hA hd (fun i hi => (hS i hi).1)
      fun i hi => (hS i hi).2
  · -- (cut)
    have hkC : L.k C ⊆ (S.H γ).cl Θ := by have := h2.k C (Or.inl rfl); rwa [base_ext] at this
    have hrm : L.rk C ∈ (S.H γ).cl Θ := Q.rk_mem hkC
    rcases lt_or_ge (L.rk C) lam with hlo | hhi
    · obtain ⟨h3, h4⟩ := sih0 ha1 (hfin.insert _) (clsI hlam le_rfl (L.cls_lo (by rwa [L.rk_neg]))) h1
      obtain ⟨-, h5⟩ := sih0 ha1 (hfin.insert _) (clsI hlam le_rfl (L.cls_lo hlo)) h2
      exact .cut C _ hkΓ hβm (hβb' _ hrm hlo) h3 h4 h5
    · have hxK := hr.trans_le hμK
      have hσ := S.nx_reg hxK
      have hxσ := S.lt_nx hxK
      have hlσ : lam ≤ S.nx (L.rk C) := hhi.trans hxσ.le
      have hσμ := S.nx_le hμc hr
      have hσm := (S.crd_mem hlam hΘ hhi hrm).2
      have ha1m : a1 ∈ (S.H γ).cl Θ := by have := h1.ht; rwa [base_ext] at this
      have q : ∀ {X : L.F}, L.rk X < S.nx (L.rk C) → Der S L γ Θ a1 μ (insert X Γ) →
          Der S L (S.ns (S.hat γ μ a1) S.one) Θ (S.p0 (S.nx (L.rk C)) (S.hat γ μ a1))
            (S.p0 (S.nx (L.rk C)) (S.hat γ μ a1)) (insert X Γ) := fun hX hD =>
        (sih2 (X := ∅) hσ hlσ hσμ hσm ha1 hone (S.reg_one hσ) (by simp) (hfin.insert _)
          (clsI hσ hlσ (L.cls_lo hX)) (hD.op (Op.le_ext _ _))).drop (empty_subset _)
      have h3 := q (by rwa [L.rk_neg]) h1
      have h4 := q hxσ h2
      obtain ⟨h5, h6, h7⟩ := okp hσ hlσ hσμ (hge (S.w μ a1) hσm) (hatm ha1m)
      set β0 := S.p0 (S.nx (L.rk C)) (S.hat γ μ a1)
      have hle1 : (S.H γ).cl Θ ⊆ ((S.H (S.ns (S.hat γ μ a1) S.one)).ext Θ).base := by
        rw [base_ext]; exact cl_mono ((S.le_ns _ _).trans (S.le_ns _ _)) subset_rfl
      have hβ0 := h3.ht
      have h8 : Der S L (S.ns (S.hat γ μ a1) S.one) Θ (S.ns β0 S.one) β0 Γ :=
        .cut C β0 (fun A hA => (hkm A hA).trans hle1) (S.ns_mem.2 ⟨hβ0, S.one_mem _ _⟩)
          (h7 _ (hge _ hrm) hxσ) (S.lt_one _) h3 h4
      have e1 : S.ns (S.hat γ μ a1) S.one = S.ns γ (S.ns (S.w μ a1) S.one) := S.ns_assoc _ _ _
      rw [e1] at h8 hβ0; rw [base_ext] at hβ0
      have hβσ : β0 < S.nx (L.rk C) := S.ok_lt h5
      exact finish hhi hr (S.w_ns (S.w_lt ha1) (S.w_one _ _))
        (S.ns_mem.2 ⟨hge _ hγm, S.ns_mem.2 ⟨S.w_mem (hge _ hμm) (hge _ ha1m), S.one_mem _ _⟩⟩)
        (hge _ hrm) (S.reg_ns hσ hβσ (S.reg_one hσ)) hβσ hβ0 h8
  · -- (Ω ∈ M₂)
    have hOmm : S.Om ∈ (S.H γ).cl Θ := S.om_mem _ _
    have hkC : L.k C ⊆ (S.H γ).cl Θ := by have := h1.k C (Or.inr rfl); rwa [base_ext] at this
    have hs : ∀ {X : L.F} {σ : T}, L.rk X < σ → ∀ A ∈ ({X} : Set L.F), L.rk A < σ := by
      rintro X σ hX A rfl; exact hX
    rcases (S.om_le hlam).lt_or_eq with hOl | hOl
    · have hCr := L.cls_rk (S.reg_cd hlam) hOl hC2
      obtain ⟨h3, h4⟩ := sih0 ha1 (hfin.union (finite_singleton C)) (clsU hlam le_rfl (hs hCr)) h1
      refine ruleOm hkΓ hβm hC2 (hβb' _ hOmm hOl).le h3 h4 fun α hα' => ?_
      obtain ⟨e, he, h5⟩ := h2 α hα'
      have hα := hα'.1
      have hαr : L.rk (L.neg (L.rel α S.Om C)) < lam := by
        rw [L.rk_neg]
        exact L.rel_rk (S.reg_cd hlam) (hα.trans hOl) hα hC2 fun x hx => hx.2.trans hOl
      exact ⟨_, sih1 (X := {α}) he hOmm hOl (by rintro _ rfl; exact hα.le)
        (hfin.union (finite_singleton _)) (clsU hlam le_rfl (hs hαr)) h5⟩
    · -- `λ = Ω`
      subst hOl
      have ha1m : a1 ∈ (S.H γ).cl Θ := by have := h1.ht; rwa [base_ext] at this
      set yy := S.ns (S.hat γ μ a1) S.Om with hyy
      have hγy : γ ≤ yy := (S.le_ns _ _).trans (S.le_ns _ _)
      have hsO : (S.H γ).cl Θ ⊆ (S.H yy).cl (Iio S.Om) := cl_mono hγy hΘ
      have hokO : S.Ok S.Om (fun _ => S.z) yy := S.ok_zero hlam (hsO hOmm)
        (hsO (S.ns_mem.2 ⟨S.ns_mem.2 ⟨hγm, S.w_mem hμm ha1m⟩, hOmm⟩))
      have hρO := S.ok_lt hokO
      have hpar : ∀ x ∈ (S.H γ).cl Θ, x < S.Om → x < S.psi S.Om (fun _ => S.z) yy := by
        have e1 : yy = S.ns γ (S.ns (S.w μ a1) S.Om) := S.ns_assoc _ _ _
        rw [e1]
        exact fun x hx => (okp hlam le_rfl hlμ (hge _ hOmm) (by
          rw [← e1]
          exact cl_mono hγy subset_rfl (S.ns_mem.2 ⟨S.ns_mem.2 ⟨hγm, S.w_mem hμm ha1m⟩, hOmm⟩))).2.2 x (hge _ hx)
      obtain ⟨e, he, h5⟩ := h2 _ ⟨hρO, hpar _ hone (S.reg_one hlam), fun x hx => hpar x (hkC hx)⟩
      have hKν : ∀ i, 2 ≤ i → i < N → S.Kc S.z ⊆ (S.H γ).cl Θ := fun i h3 h4 => hKz i h3 h4
      have h6 := LC hlam le_rfl hlμ hOmm ha1 hC2 h1 yy hyy hokO hKν
      have hrr : ∀ δ ∈ ({L.neg C} : Set L.F),
          L.rk (L.rel (S.psi S.Om (fun _ => S.z) yy) S.Om δ) < S.Om := by
        rintro _ rfl
        exact L.rel_rk (S.reg_cd hlam) hρO hρO (L.cls_neg hC2) inter_subset_right
      obtain ⟨e', n, h7, h8, h9, h10, h11⟩ := RC (Δ := {L.neg C}) hlam le_rfl hlμ hOmm ha1 ha1m he yy hyy
        hokO hKν hlam le_rfl hlμ (cl_mono (hγy.trans (S.le_ns _ _)) subset_rfl hOmm) hρO
        (finite_singleton _) (by rintro _ rfl; exact L.cls_neg hC2)
        (by rintro _ rfl; rw [L.k_neg]; exact hkC) hrr
        (by rintro _ rfl; rw [L.rel_neg, L.neg_neg]; exact h6)
        (by rw [image_singleton, L.rel_neg]; exact h5)
      have h12 := hlow (S.le_ns _ _) (S.ns_lt h7) h8
      exact fin0 (ns_le (S.ns_lt h7).le le_rfl) (psi_iter hlam hokβ h12 n).le h12.le h11
  · -- reflection rules
    obtain ⟨hτM, hτm, hΔf, hΔ, hside, hν⟩ := id hokR
    rw [base_ext] at hτm ha0m
    have hτr := S.mah_reg hτM
    have hkΔ : ∀ δ ∈ Δ, L.k δ ⊆ (S.H γ).cl Θ := fun δ hδ => by
      have := (hΔ δ hδ).2; rwa [base_ext] at this
    rcases hτ.lt_or_eq with hτμ | rfl
    · -- the rule sits below `μ`
      have lowr : ∀ {σ : T}, S.Reg σ → τ < σ → (∀ δ ∈ Δ, L.rk (L.neg δ) < σ) ∧
          ∀ ρ < τ, ∀ A ∈ L.rel ρ τ '' Δ, L.rk A < σ := by
        intro σ h1 h2
        refine ⟨fun δ hδ => by rw [L.rk_neg]; exact L.cls_rk (S.reg_cd h1) h2 (hΔ δ hδ).1, ?_⟩
        rintro ρ hρ _ ⟨δ, hδ, rfl⟩
        exact L.rel_rk (S.reg_cd h1) (hρ.trans h2) hρ (hΔ δ hδ).1 fun x hx => hx.2.trans h2
      have hs : ∀ {X : L.F} {σ : T}, L.rk X < σ → ∀ A ∈ ({X} : Set L.F), L.rk A < σ := by
        rintro X σ hX A rfl; exact hX
      rcases lt_or_ge τ lam with hτl | hτl
      · obtain ⟨hr1, hr2⟩ := lowr hlam hτl
        have hop : (S.H γ).ext Θ ≤ (S.H (S.ns y S.one)).ext Θ :=
          Op.ext_mono (S.H_mono ((S.le_ns _ _).trans (S.le_ns _ _))) Θ
        obtain ⟨h1, h2, h3⟩ := okp hlam le_rfl hlμ (hge (S.w μ a0) hlm) (hatm ha0m)
        have h4 : S.p0 lam (S.hat γ μ a0) < β :=
          hlow (S.le_ns _ _) (hatlt ha0) (hatm ha0m)
        have h5 : S.p0 lam (S.hat γ μ a0) ∈ ((S.H (S.ns y S.one)).ext Θ).base := by
          rw [base_ext]
          have h6 : (S.H (S.hat γ μ a0)).cl Θ ⊆ (S.H (S.ns y S.one)).cl Θ :=
            cl_mono ((hatlt ha0).le.trans (S.le_ns _ _)) subset_rfl
          exact S.ok_mem h1 ((hatlt ha0).trans (S.lt_one _)) (h6 (hge _ hlm)) (h6 (hatm ha0m))
            fun i h7 h8 => hKz i h7 h8
        refine ruleRefl hkΓ hβm (hokR.mono hop) (hβb' _ hτm hτl).le h5 h4 (fun δ hδ => ?_) fun ρ hρ => ?_
        · exact (sih0 ha0 (hfin.union (finite_singleton _)) (clsU hlam le_rfl (hs (hr1 δ hδ)))
            (hl δ hδ)).2
        · obtain ⟨e, he, h6⟩ := hr ρ (hρ.anti hop)
          have hX : ∀ x ∈ ({ρ} : Set T), x ≤ τ := by rintro _ rfl; exact hρ.2.1.le
          refine ⟨S.p0 lam (S.hat γ μ e), ?_, (sih1 (X := {ρ}) (he.trans_lt ha0) hτm hτl hX
            (hfin.union (hΔf.image _)) (clsU hlam le_rfl (hr2 ρ hρ.2.1)) h6).2⟩
          rcases he.lt_or_eq with he | rfl
          · exact (mono3 hlam le_rfl hlμ hlm ha0m hτm hτl hX (memD h6) he).le
          · exact le_rfl
      · -- `λ ≤ τ < μ`
        have hτK := hτμ.trans_le hμK
        have hσ := S.nx_reg hτK
        have hτσ := S.lt_nx hτK
        have hlσ : lam ≤ S.nx τ := hτl.trans hτσ.le
        have hσμ := S.nx_le hμc hτμ
        have hσm := (S.crd_mem hlam hΘ hτl hτm).2
        obtain ⟨hr1, hr2⟩ := lowr hσ hτσ
        obtain ⟨h1, h2, h3⟩ := okp hσ hlσ hσμ (hge (S.w μ a0) hσm) (hatm ha0m)
        set β0 := S.p0 (S.nx τ) (S.hat γ μ a0)
        set g := S.ns (S.hat γ μ a0) S.one
        have hγg : γ ≤ g := (S.le_ns _ _).trans (S.le_ns _ _)
        have hop : (S.H γ).ext Θ ≤ (S.H g).ext Θ := Op.ext_mono (S.H_mono hγg) Θ
        have hbg : (S.H γ).cl Θ ⊆ ((S.H g).ext Θ).base := by
          rw [base_ext]; exact cl_mono hγg subset_rfl
        have hβ0m : β0 ∈ ((S.H g).ext Θ).base := by
          rw [base_ext]
          have h6 : (S.H (S.hat γ μ a0)).cl Θ ⊆ (S.H g).cl Θ := cl_mono (S.le_ns _ _) subset_rfl
          exact S.ok_mem h1 (S.lt_one _) (h6 (hge _ hσm)) (h6 (hatm ha0m)) fun i h7 h8 => hKz i h7 h8
        have hle : ∀ {e : T} {X : Set T}, e ≤ a0 → (∀ x ∈ X, x ≤ τ) → e ∈ (S.H γ).cl (Θ ∪ X) →
            S.p0 (S.nx τ) (S.hat γ μ e) ≤ β0 := by
          intro e X he hX hem
          rcases he.lt_or_eq with he | rfl
          · exact (mono3 hσ hlσ hσμ hσm ha0m hτm hτσ hX hem he).le
          · exact le_rfl
        have h4 : Der S L g Θ (S.ns β0 S.one) β0 Γ := by
          refine ruleRefl (fun A hA => (hkm A hA).trans hbg) (S.ns_mem.2 ⟨hβ0m, S.one_mem _ _⟩)
            (hokR.mono hop) (h3 τ (hge _ hτm) hτσ).le hβ0m (S.lt_one _) (fun δ hδ => ?_) fun ρ hρ => ?_
          · exact (sih2 (X := ∅) hσ hlσ hσμ hσm ha0 hone (S.reg_one hσ) (by simp)
              (hfin.union (finite_singleton _)) (clsU hσ hlσ (hs (hr1 δ hδ)))
              ((hl δ hδ).op (Op.le_ext _ _))).drop (empty_subset _)
          · obtain ⟨e, he, h6⟩ := hr ρ (hρ.anti hop)
            have hX : ∀ x ∈ ({ρ} : Set T), x ≤ τ := by rintro _ rfl; exact hρ.2.1.le
            have h7 := hle he hX (memD h6)
            have hee : S.ns (S.hat γ μ e) S.one ≤ g := ns_le (ns_le le_rfl (by
              rcases he.lt_or_eq with he | rfl
              · exact (S.w_lt he).le
              · exact le_rfl)) le_rfl
            have h8 := (sih2 (X := {ρ}) hσ hlσ hσμ hσm (he.trans_lt ha0) hτm hτσ hX
              (hfin.union (hΔf.image _)) (clsU hσ hlσ (hr2 ρ hρ.2.1)) h6).op
              (Op.ext_mono (Op.ext_mono (S.H_mono hee) Θ) _)
            exact ⟨_, h7, h8.up le_rfl h8.ht h7⟩
        have e1 : g = S.ns γ (S.ns (S.w μ a0) S.one) := S.ns_assoc _ _ _
        rw [e1] at h4 hβ0m; rw [base_ext] at hβ0m
        have hβσ : β0 < S.nx τ := S.ok_lt h1
        exact finish hτl hτμ (S.w_ns (S.w_lt ha0) (S.w_one _ _))
          (S.ns_mem.2 ⟨hge _ hγm, S.ns_mem.2 ⟨S.w_mem (hge _ hμm) (hge _ ha0m), S.one_mem _ _⟩⟩)
          (hge _ hτm) (S.reg_ns hσ hβσ (S.reg_one hσ)) hβσ hβ0m h4
    · -- the rule sits at `μ` (now `τ`), which has no degree above 2
      have hno : ∀ k, 2 ≤ k → ¬ Top S τ k := fun k h1 h2 => htop ⟨hτM, k, h1, h2⟩
      have hτK : τ < S.K := by
        refine lt_of_le_of_ne hμK fun h1 => hno (N - 1) (by omega) (Or.inl ⟨h1, by omega⟩)
      have hm0 : ∀ i, 2 < i → S.m τ i = S.z := by
        intro i h1
        by_contra h2
        have hiN : i < N := by by_contra h3; exact h2 (S.m_out _ _ (by omega))
        let P : ℕ → Prop := fun j => S.m τ j ≠ S.z
        have h3 : P (Nat.findGreatest P N) := Nat.findGreatest_spec (P := P) hiN.le h2
        have h4 : i ≤ Nat.findGreatest P N := Nat.le_findGreatest hiN.le h2
        have h5 : Nat.findGreatest P N < N := by
          by_contra h6; exact h3 (S.m_out _ _ (by omega))
        refine hno (Nat.findGreatest P N - 1) (by omega) (Or.inr ⟨hτK, by omega, ?_, ?_⟩)
        · rw [show Nat.findGreatest P N - 1 + 1 = Nat.findGreatest P N by omega]; exact h3
        · intro j hj
          by_contra h6
          have hjN : j < N := by by_contra h7; exact h6 (S.m_out _ _ (by omega))
          have := Nat.le_findGreatest (P := P) hjN.le h6
          omega
      obtain ⟨h2', hk'N, hνne, hνlt, hνL⟩ : 2 ≤ k' ∧ k' < N ∧ (∃ i, 2 ≤ i ∧ i < N ∧ ν i ≠ S.z) ∧
          (∀ i, 2 ≤ i → i < k' → ν i ≤ S.m τ i) ∧ S.Lt ν k' (S.m τ k') := by
        rcases hside with h1 | h1
        · exact absurd h1.1 hτK.ne
        · exact h1.2
      obtain rfl : k' = 2 := by
        by_contra h1
        rw [hm0 k' (by omega)] at hνL; exact S.Lt_z _ _ hνL
      set yy := S.ns (S.hat γ τ a0) τ with hyy
      have eyy : yy = S.ns γ (S.ns (S.w τ a0) τ) := S.ns_assoc _ _ _
      have hγy : γ ≤ yy := (S.le_ns _ _).trans (S.le_ns _ _)
      have hyyg : yy ∈ (S.H γ).cl Θ := S.ns_mem.2 ⟨S.ns_mem.2 ⟨hγm, S.w_mem hμm ha0m⟩, hτm⟩
      have hsτ : (S.H γ).cl Θ ⊆ (S.H yy).cl (Iio τ) := cl_mono hγy hΘμ
      have hsy : (S.H γ).cl Θ ⊆ (S.H yy).cl Θ := cl_mono hγy subset_rfl
      obtain ⟨-, hΘ0, hb0⟩ := okp hτr hlμ le_rfl (e := S.ns (S.w τ a0) τ) (hge _ hτm)
        (by rw [← eyy]; exact hsy hyyg)
      rw [← eyy] at hΘ0 hb0
      have hν' : ∀ i, 2 ≤ i → i < N → S.Kc (ν i) ⊆ (S.H γ).cl Θ ∧ (∀ c ∈ S.Kc (ν i), c ≤ γ) ∧
          S.coh ((S.H γ).cl Θ ∩ Iio τ) (ν i) := by
        intro i h1 h2
        obtain ⟨h3, h4, h5⟩ := hν i h1 h2
        rw [base_ext] at h3 h5
        refine ⟨h3, fun c hc => (h4 c hc).trans ?_, h5⟩
        show (S.H γ).bd ≤ γ
        rw [S.H_bd]
      have hokρ : S.Ok τ ν yy := S.ok_below (Y := (S.H γ).cl Θ ∩ Iio τ) hτM hτK hm0 hνne hνL (hsτ hτm)
        (hsτ hyyg) (fun x hx => hb0 x (hsy hx.1) hx.2) fun i h1 h2 =>
          ⟨(hν' i h1 h2).1.trans hsτ, fun c hc => ((hν' i h1 h2).2.1 c hc).trans hγy, (hν' i h1 h2).2.2⟩
      have hKν : ∀ i, 2 ≤ i → i < N → S.Kc (ν i) ⊆ (S.H γ).cl Θ := fun i h1 h2 => (hν' i h1 h2).1
      set ρ := S.psi τ ν yy with hρ
      have hρτ : ρ < τ := S.ok_lt hokρ
      have hρM : S.Mah ρ := S.ok_mah hokρ hνne
      have hρr := S.mah_reg hρM
      have hΘρ : Θ ⊆ Iio ρ := hΘ0.trans (Iio_subset_Iio (S.ok_ge hokρ))
      have hbρ : ∀ x ∈ (S.H γ).cl Θ, x < τ → x < ρ := fun x hx hl =>
        (hb0 x (hsy hx) hl).trans_le (S.ok_ge hokρ)
      have hAct : ActR S ((S.H γ).ext Θ) τ ν ρ := ⟨hρM, hρτ, fun x hx =>
        S.ok_cl hokρ ⟨cl_mono hγy (union_subset hΘρ subset_rfl) hx.1, hx.2⟩,
        fun i h1 h2 => (S.ok_m hokρ h1 h2).ge⟩
      obtain ⟨e, he, hR⟩ := hr ρ hAct
      have hL : ∀ δ ∈ Δ, Der S L (S.ns yy S.one) Θ ρ ρ (Γ ∪ {L.neg (L.rel ρ τ δ)}) := by
        intro δ hδ
        have h1 := LC hτr hlμ le_rfl hτm ha0 (L.cls_neg (hΔ δ hδ).1) (hl δ hδ) yy hyy hokρ hKν
        rwa [L.rel_neg] at h1
      have hsg : (S.H γ).cl Θ ⊆ (S.H (S.ns yy S.one)).cl Θ :=
        cl_mono (hγy.trans (S.le_ns _ _)) subset_rfl
      have hρg : ρ ∈ (S.H (S.ns yy S.one)).cl Θ :=
        S.ok_mem hokρ (S.lt_one _) (hsg hτm) (hsg hyyg) fun i h7 h8 => (hKν i h7 h8).trans hsg
      rcases hlμ.lt_or_eq with hlτ | rfl
      · -- `λ < μ`
        have hlρ : lam < ρ := hbρ _ hlm hlτ
        have hρK := hρτ.trans hτK
        have hσ := S.nx_reg hρK
        have hρσ := S.lt_nx hρK
        have hσμ := S.nx_le hμc hρτ
        have hσm := (S.crd_mem hlam hΘ hlρ.le hρg).2
        obtain ⟨e', n, h7, h8, h9, h10, h11⟩ := RC hτr hlμ le_rfl hτm ha0 ha0m (he.trans_lt ha0) yy hyy
          hokρ hKν hσ (hlρ.le.trans hρσ.le) hσμ hσm hρσ hΔf (fun δ hδ => (hΔ δ hδ).1) hkΔ
          (fun δ hδ => L.rel_rk (S.reg_cd hσ) hρσ hρτ (hΔ δ hδ).1 fun x hx =>
            (hbρ x (hkΔ δ hδ hx.1) hx.2).trans hρσ) hL hR
        have e1 : S.ns (S.ns γ e') S.one = S.ns γ (S.ns e' S.one) := S.ns_assoc _ _ _
        have hle1 : (S.H (S.ns γ e')).cl Θ ⊆ (S.H (S.ns γ (S.ns e' S.one))).cl Θ := by
          rw [← e1]; exact cl_mono (S.le_ns _ _) subset_rfl
        have hβσ := S.ok_lt h10
        have hβm' : S.p0 (S.nx ρ) (S.ns γ e') ∈ (S.H (S.ns γ (S.ns e' S.one))).cl Θ := by
          refine S.ok_mem h10 (by rw [← e1]; exact S.lt_one _) ?_ (hle1 h8) fun i h3 h4 => hKz i h3 h4
          exact hle1 (S.crd_mem hlam hΘ hlρ.le h9).2
        have hnσ : ∀ n : ℕ, sc^[n] (S.p0 (S.nx ρ) (S.ns γ e')) < S.nx ρ := by
          intro n
          induction n with
          | zero => exact hβσ
          | succ n ih => rw [Function.iterate_succ_apply']; exact S.reg_ns hσ ih (S.reg_one hσ)
        rw [e1] at h11
        exact finish hlρ.le hρτ (S.w_ns h7 (S.w_one _ _))
          (by rw [← e1]; rw [← e1] at hle1; exact S.ns_mem.2 ⟨hle1 h8, S.one_mem _ _⟩)
          (hle1 h9) (hnσ n) hβσ hβm' h11
      · -- `λ = μ`
        obtain ⟨e', n, h7, h8, h9, h10, h11⟩ := RC hτr le_rfl le_rfl hτm ha0 ha0m (he.trans_lt ha0) yy hyy
          hokρ hKν hlam le_rfl le_rfl (hsg hτm) hρτ hΔf (fun δ hδ => (hΔ δ hδ).1) hkΔ
          (fun δ hδ => L.rel_rk hμc hρτ hρτ (hΔ δ hδ).1 inter_subset_right) hL hR
        have h12 := hlow (S.le_ns _ _) (S.ns_lt h7) h8
        exact fin0 (ns_le (S.ns_lt h7).le le_rfl) (psi_iter hlam hokβ h12 n).le h12.le h11
end ROCF.Upper
