import ReflectionOCF.UpperBound.Abstract.System

/-!
# Lowering the Mahlo degree (arXiv:1907.07611, Lemma 5.1), for every `N ≥ 3`

From `(H_γ, Θ) ⊢^a_π Γ` with `Γ ⊆ Π_{k+1}(π)` to `(H_c, Θ ∪ {κ}) ⊢^{ψ_π(γ#a#κ)}_κ Γ^{(κ,π)}` for `κ < π`
with one degree less.
-/

namespace ROCF.Upper
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Set

variable {T : Type} [LinearOrder T] {N : ℕ} {S : Sys T N} {L : RLang T S.Cd}

/-- `ψ_π(y)`. -/
def Sys.p0 (S : Sys T N) (π y : T) : T := S.psi π (fun _ => S.z) y

theorem base_ext (H : Op T) (Θ : Set T) : (H.ext Θ).base = H.cl Θ := by
  show H.cl (Θ ∪ ∅) = H.cl Θ
  rw [union_empty]

section Ord
theorem cl_mono {γ δ : T} {X Y : Set T} (h : γ ≤ δ) (hX : X ⊆ Y) : (S.H γ).cl X ⊆ (S.H δ).cl Y :=
  ((S.H_mono h).1 X).trans ((S.H δ).mono hX)
theorem ns_lt' {a b c : T} (h : a < b) : S.ns a c < S.ns b c := by
  rw [S.ns_comm a, S.ns_comm b]; exact S.ns_lt h
theorem ns_le {a b c d : T} (h : a ≤ b) (h' : c ≤ d) : S.ns a c ≤ S.ns b d := by
  rcases h.lt_or_eq with h | rfl
  · rcases h'.lt_or_eq with h' | rfl
    · exact ((ns_lt' h).trans (S.ns_lt h')).le
    · exact (ns_lt' h).le
  · rcases h'.lt_or_eq with h' | rfl
    · exact (S.ns_lt h').le
    · exact le_rfl

/-- What lies in the hull of `ψ_π^{ν}(y)` below `π` lies below it. -/
theorem in_psi {π y x : T} {ν : ℕ → S.E} (h : S.Ok π ν y) (hx : x ∈ (S.H y).cl (Iio (S.psi π ν y)))
    (hl : x < π) : x < S.psi π ν y := S.ok_cl h ⟨hx, hl⟩

theorem psi_mono {π y0 y : T} (h0 : S.Ok π (fun _ => S.z) y0) (h : S.Ok π (fun _ => S.z) y)
    (hl : y0 < y) (hy0 : y0 ∈ (S.H y).cl (Iio (S.p0 π y))) : S.p0 π y0 < S.p0 π y :=
  in_psi h (S.ok_mem h0 hl (S.ok_in h).1 hy0 (fun i _ _ => by rw [S.K_z]; exact empty_subset _))
    (S.ok_lt h0)

theorem psi_succ {π y x : T} {ν : ℕ → S.E} (hπ : S.Reg π) (h : S.Ok π ν y) (hx : x < S.psi π ν y) :
    S.ns x S.one < S.psi π ν y :=
  in_psi h (S.ns_mem.2 ⟨(S.H y).sub _ hx, S.one_mem _ _⟩)
    (S.reg_ns hπ (hx.trans (S.ok_lt h)) (S.reg_one hπ))
theorem psi_iter {π y x : T} {ν : ℕ → S.E} (hπ : S.Reg π) (h : S.Ok π ν y) (hx : x < S.psi π ν y)
    (n : ℕ) : (fun x => S.ns x S.one)^[n] x < S.psi π ν y := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact psi_succ hπ h ih

section Bt
variable {π γ κ a : T} (hπ : S.Reg π) (hκ : κ < π) (h1 : π ∈ (S.H γ).cl (Iio κ))
  (h2 : γ ∈ (S.H γ).cl (Iio κ)) (h3 : a ∈ (S.H γ).cl (Iio κ))
include hπ hκ h1 h2 h3
/-- `ψ_π(γ # a # κ)` is defined and above `κ`. -/
theorem bt : S.Ok π (fun _ => S.z) (S.ns (S.ns γ a) κ) ∧ κ < S.p0 π (S.ns (S.ns γ a) κ) := by
  have hγ : γ ≤ S.ns (S.ns γ a) κ := (S.le_ns _ _).trans (S.le_ns _ _)
  have hsub := cl_mono (S := S) hγ (Iio_subset_Iio hκ.le)
  have hok : S.Ok π (fun _ => S.z) (S.ns (S.ns γ a) κ) :=
    S.ok_zero hπ (hsub h1) (S.ns_mem.2 ⟨S.ns_mem.2 ⟨hsub h2, hsub h3⟩, (S.H _).sub _ hκ⟩)
  exact ⟨hok, in_psi hok (S.ns_mem.1 (S.ok_in hok).2).2 hκ⟩
theorem bt_lt {a0 κ0 : T} (h0 : a0 ∈ (S.H γ).cl (Iio κ)) (hκ0 : κ0 ≤ κ) (h2' : π ∈ (S.H γ).cl (Iio κ))
    (hl : S.ns (S.ns γ a0) κ0 < S.ns (S.ns γ a) κ) :
    S.p0 π (S.ns (S.ns γ a0) κ0) < S.p0 π (S.ns (S.ns γ a) κ) := by
  obtain ⟨hok, hlt⟩ := bt hπ hκ h1 h2 h3
  have hγ : γ ≤ S.ns (S.ns γ a) κ := (S.le_ns _ _).trans (S.le_ns _ _)
  have hγ0 : γ ≤ S.ns (S.ns γ a0) κ0 := (S.le_ns _ _).trans (S.le_ns _ _)
  have hsub0 := cl_mono (S := S) hγ0 (Iio_subset_Iio hκ.le)
  have hsub := cl_mono (S := S) hγ (Iio_subset_Iio hlt.le)
  refine psi_mono (S.ok_zero hπ (hsub0 h1) (S.ns_mem.2 ⟨S.ns_mem.2 ⟨hsub0 h2, hsub0 h0⟩,
    (S.H _).sub _ (hκ0.trans_lt hκ)⟩)) hok hl ?_
  exact S.ns_mem.2 ⟨S.ns_mem.2 ⟨hsub h2, hsub h0⟩, (S.H _).sub _ (hκ0.trans_lt hlt)⟩
end Bt
end Ord

/-- See `IsTop`. -/
abbrev Top (S : Sys T N) (π : T) (k : ℕ) : Prop := IsTop N S.K S.z S.m π k

/-- `ζ⃗ = (m₂(π), …, m_{k-1}(π), m_k(π) + Λ^{m_{k+1}(π)}(x + 1), 0, …)`. -/
def zt (S : Sys T N) (π : T) (k : ℕ) (x : T) : ℕ → S.E := fun i =>
  if i < k then S.m π i else if i = k then S.lo (S.m π k) (S.m π (k + 1)) (S.ns x S.one) else S.z

theorem zt_lt {π : T} {k i : ℕ} {x : T} (h : i < k) : zt S π k x i = S.m π i := by simp [zt, h]
theorem zt_eq {π : T} {k : ℕ} {x : T} : zt S π k x k = S.lo (S.m π k) (S.m π (k + 1)) (S.ns x S.one) := by
  simp [zt]
theorem zt_gt {π : T} {k i : ℕ} {x : T} (h : k < i) : zt S π k x i = S.z := by
  simp [zt, not_lt.2 h.le, h.ne']
theorem zt_mono {π : T} {k i : ℕ} {x y : T} (h : x ≤ y) : zt S π k x i ≤ zt S π k y i := by
  rcases lt_trichotomy i k with h1 | rfl | h1
  · rw [zt_lt h1, zt_lt h1]
  · rw [zt_eq, zt_eq]; exact S.lo_mono (ns_le h le_rfl)
  · rw [zt_gt h1, zt_gt h1]

section Rel
variable {π κ : T}
/-- Components of relativized sentences. -/
theorem rel_comp {b : Bool} {n : ℕ} {A : L.F} {i : L.I} (hκ : κ < π) (hA : L.Cls b n π A) (hi : L.J A i)
    (hl : L.lv i < κ) : L.J (L.rel κ π A) i ∧ L.cp (L.rel κ π A) i = L.rel κ π (L.cp A i) := by
  by_cases h : L.rk A < π
  · rw [L.rel_lo h, L.rel_lo ((L.rk_cp A i hi).trans h)]; exact ⟨hi, rfl⟩
  · exact ⟨(L.rel_J hA (not_lt.1 h) i).2 hl, L.rel_cp hA (not_lt.1 h) hl hκ⟩
end Rel

variable [WellFoundedLT T] (Q : Link S L)
include Q

/-- **Lemma 5.1**, for every `N ≥ 3`. -/
theorem lower {π γ : T} {k : ℕ} (hπ : S.Mah π) (hk2 : 2 ≤ k) (htop : Top S π k) :
    ∀ (a : T) (Θ : Set T) (Γ : Set L.F) (κ : T), Θ ⊆ Iio π → π ∈ (S.H γ).cl Θ → γ ∈ (S.H γ).cl Θ →
      (∀ i, S.Kc (S.m π i) ⊆ (S.H γ).cl Θ ∧ (∀ c ∈ S.Kc (S.m π i), c ≤ γ) ∧
        S.coh ((S.H γ).cl Θ ∩ Iio π) (S.m π i)) →
      Γ.Finite → (∀ A ∈ Γ, L.Cls true (k + 1) π A) → S.Mah κ → κ < π →
      (S.H γ).cl (Θ ∪ Iio κ) ∩ Iio π ⊆ Iio κ →
      (∀ i, 2 ≤ i → i < N → zt S π k (S.ns γ a) i ≤ S.m κ i) →
      Der S L γ Θ a π Γ → ∀ c, S.ns (S.ns γ a) κ < c →
      Der S L c (Θ ∪ {κ}) (S.p0 π (S.ns (S.ns γ a) κ)) κ (L.rel κ π '' Γ) := by
  classical
  have hπr := S.mah_reg hπ
  have hπc := S.reg_cd hπr
  intro a
  induction a using WellFoundedLT.induction with
  | ind a IH =>
  intro Θ Γ κ hΘ hπm hγm hξ hfin hcl hκM hκ hC hm h c hc
  have hκr := S.mah_reg hκM
  have hκc := S.reg_cd hκr
  -- the parameters lie below `κ`
  have hΘκ : Θ ⊆ Iio κ := fun x hx => hC ⟨(S.H γ).sub _ (Or.inl hx), hΘ hx⟩
  have hsub : (S.H γ).cl Θ ⊆ (S.H γ).cl (Iio κ) := (S.H γ).mono hΘκ
  have hCκ : (S.H γ).cl (Iio κ) ∩ Iio π ⊆ Iio κ := fun x hx =>
    hC ⟨(S.H γ).mono subset_union_right hx.1, hx.2⟩
  have hbelow : ∀ x ∈ (S.H γ).cl Θ, x < π → x < κ := fun x hx hl => hCκ ⟨hsub hx, hl⟩
  have ham : a ∈ (S.H γ).cl Θ := by have := h.ht; rwa [base_ext] at this
  have hkm : ∀ A ∈ Γ, L.k A ⊆ (S.H γ).cl Θ := fun A hA => by
    have := h.k A hA; rwa [base_ext] at this
  have hγc : γ ≤ c := ((S.le_ns _ _).trans (S.le_ns _ _)).trans hc.le
  have hκm : κ ∈ (S.H c).cl (Θ ∪ {κ}) := (S.H c).sub _ (Or.inr rfl)
  have hbase : (S.H γ).cl Θ ⊆ (S.H c).cl (Θ ∪ {κ}) := cl_mono hγc subset_union_left
  obtain ⟨hok, hκB⟩ := bt hπr hκ (hsub hπm) (hsub hγm) (hsub ham)
  set B : T → T := fun x => S.p0 π (S.ns (S.ns γ x) κ) with hB
  -- heights
  have hBlt : ∀ x ∈ (S.H γ).cl (Iio κ), ∀ y ∈ (S.H γ).cl (Iio κ), x < y → B x < B y :=
    fun x hx y hy hxy => bt_lt hπr hκ (hsub hπm) (hsub hγm) hy hx le_rfl (hsub hπm)
      (ns_lt' (S.ns_lt hxy))
  have hBmem : ∀ {γ' : T} {X : Set T} (x : T), x ∈ (S.H γ).cl (Iio κ) → S.ns (S.ns γ x) κ < γ' →
      π ∈ (S.H γ').cl X → γ ∈ (S.H γ').cl X → x ∈ (S.H γ').cl X → κ ∈ (S.H γ').cl X →
      B x ∈ (S.H γ').cl X := by
    intro γ' X x hx hl h1 h2 h3 h4
    exact S.ok_mem (bt hπr hκ (hsub hπm) (hsub hγm) hx).1 hl h1
      (S.ns_mem.2 ⟨S.ns_mem.2 ⟨h2, h3⟩, h4⟩) fun i _ _ => by rw [S.K_z]; exact empty_subset _
  have hBa : B a ∈ ((S.H c).ext (Θ ∪ {κ})).base := by
    rw [base_ext]
    exact hBmem a (hsub ham) hc (hbase hπm) (hbase hγm) (hbase ham) hκm
  -- parameters of relativized sentences
  have kr : ∀ {b n A} {X : Set T}, L.Cls b n π A → κ ∈ X → L.k A ⊆ X → L.k (L.rel κ π A) ⊆ X :=
    fun h1 h2 h3 => (L.rel_k h1).trans (insert_subset_iff.2 ⟨h2, inter_subset_left.trans h3⟩)
  have hkΓ : ∀ B ∈ L.rel κ π '' Γ, L.k B ⊆ ((S.H c).ext (Θ ∪ {κ})).base := by
    rintro _ ⟨A, hA, rfl⟩
    rw [base_ext]
    exact kr (hcl A hA) hκm ((hkm A hA).trans hbase)
  have hop0 : (S.H γ).ext Θ ≤ (S.H c).ext (Θ ∪ {κ}) :=
    Op.le_trans' (Op.ext_mono (S.H_mono hγc) Θ) (Op.ext_sub _ subset_union_left)
  -- the induction hypothesis, with further parameters `X < κ`
  have step : ∀ {a1 : T} {X : Set T} {Γ1 : Set L.F}, a1 < a → X ⊆ Iio κ → Γ1.Finite →
      (∀ A ∈ Γ1, L.Cls true (k + 1) π A) → D (rules S L) (((S.H γ).ext Θ).ext X) a1 π Γ1 →
      B a1 < B a ∧ a1 ∈ (S.H γ).cl (Iio κ) ∧
        D (rules S L) (((S.H c).ext (Θ ∪ {κ})).ext X) (B a1) κ (L.rel κ π '' Γ1) := by
    intro a1 X Γ1 ha1 hX hf hcl1 h1
    have h2 := h1.op (Op.ext_ext_le _ _ _)
    have hΘX : Θ ∪ X ⊆ Iio κ := union_subset hΘκ hX
    have hm1 : a1 ∈ (S.H γ).cl (Iio κ) := by
      have := h2.ht; rw [base_ext] at this; exact (S.H γ).mono hΘX this
    refine ⟨hBlt _ hm1 _ (hsub ham) ha1, hm1, ?_⟩
    have hle : (S.H γ).cl Θ ⊆ (S.H γ).cl (Θ ∪ X) := (S.H γ).mono subset_union_left
    have h3 := IH a1 ha1 (Θ ∪ X) Γ1 κ (hΘX.trans (Iio_subset_Iio hκ.le)) (hle hπm) (hle hγm)
      (fun i => ⟨(hξ i).1.trans hle, (hξ i).2.1, S.coh_mono (inter_subset_inter_left _ hle) (hξ i).2.2⟩)
      hf hcl1 hκM hκ (fun x hx => hCκ ⟨(S.H γ).mono (union_subset hΘX subset_rfl) hx.1, hx.2⟩)
      (fun i h4 h5 => (zt_mono (S.ns_lt ha1).le).trans (hm i h4 h5)) h2 c
      ((ns_lt' (S.ns_lt ha1)).trans hc)
    refine h3.op (Op.ext_to (Op.le_trans' (Op.le_ext _ _) (Op.le_ext _ _)) ?_)
    rintro x ((hx | hx) | hx)
    · exact Op.base_mono (Op.le_ext _ _) (Op.sub_ext _ _ (Or.inl hx))
    · exact Op.sub_ext _ _ hx
    · exact Op.base_mono (Op.le_ext _ _) (Op.sub_ext _ _ (Or.inr hx))
  have step0 : ∀ {a1 : T} {Γ1 : Set L.F}, a1 < a → Γ1.Finite →
      (∀ A ∈ Γ1, L.Cls true (k + 1) π A) → D (rules S L) ((S.H γ).ext Θ) a1 π Γ1 →
      B a1 < B a ∧ a1 ∈ (S.H γ).cl (Iio κ) ∧
        D (rules S L) ((S.H c).ext (Θ ∪ {κ})) (B a1) κ (L.rel κ π '' Γ1) := by
    intro a1 Γ1 ha1 hf hcl1 h1
    obtain ⟨h2, h3, h4⟩ := step ha1 (empty_subset _) hf hcl1 (h1.op (Op.le_ext _ ∅))
    exact ⟨h2, h3, h4.drop (empty_subset _)⟩
  have clsI : ∀ {X : L.F}, L.Cls true (k + 1) π X → ∀ A ∈ insert X Γ, L.Cls true (k + 1) π A := by
    rintro X hX A (rfl | hA)
    · exact hX
    · exact hcl A hA
  have clsU : ∀ {Δ : Set L.F}, (∀ A ∈ Δ, L.Cls true (k + 1) π A) →
      ∀ A ∈ Γ ∪ Δ, L.Cls true (k + 1) π A := by
    rintro Δ hX A (hA | hA)
    · exact hcl A hA
    · exact hX A hA
  -- sentences of low rank are not changed
  have relU : ∀ {Δ : Set L.F}, (∀ A ∈ Δ, L.rk A < π) → L.rel κ π '' (Γ ∪ Δ) = L.rel κ π '' Γ ∪ Δ := by
    intro Δ hΔ
    rw [image_union]; congr 1
    ext X; constructor
    · rintro ⟨A, hA, rfl⟩; rw [L.rel_lo (hΔ A hA)]; exact hA
    · intro hX; exact ⟨X, hX, L.rel_lo (hΔ X hX)⟩
  have klo : ∀ {A : L.F}, L.rk A < π → L.k A ⊆ (S.H γ).cl Θ → L.k A ⊆ Iio κ := fun h1 h2 x hx =>
    hbelow x (h2 hx) ((L.rk_k hx).trans_lt h1)
  rcases lastInf h with ⟨A, i, a1, hA, hd, hi, hki, hl, ha1, h1⟩ | ⟨A, hA, hd, h1⟩ |
    ⟨C, a1, hr, ha1, h1, h2⟩ | ⟨C, a1, hC2, hOm, ha1, h1, h2⟩ |
    ⟨σ, k', ν, Δ, a0, hokR, hσ, ha0m, ha0, hl, hr⟩
  · -- (⋁)
    have hAc := hcl A hA
    obtain ⟨h2, -, h3⟩ := step0 ha1 (hfin.insert _) (clsI (L.cls_cp hAc hi)) h1
    have hlv : L.lv i < κ := by
      refine hbelow _ (Q.lv_mem (by rwa [base_ext] at hki)) ?_
      by_cases hlo : L.rk A < π
      · exact (L.J_lv hi).trans hlo
      · exact (L.J_hi hAc (not_lt.1 hlo) i).1 hi
    obtain ⟨h4, h5⟩ := rel_comp hκ hAc hi hlv
    refine .dj (L.rel κ π A) i (B a1) hkΓ hBa ⟨A, hA, rfl⟩ (L.rel_dj.2 hd) h4
      (hki.trans (Op.base_mono hop0)) (hlv.trans hκB) h2 ?_
    rw [h5, ← image_insert_eq]; exact h3
  · -- (⋀)
    have hAc := hcl A hA
    have key : ∀ i, L.J (L.rel κ π A) i → L.J A i ∧ L.lv i < κ := by
      intro i hi
      by_cases hlo : L.rk A < π
      · rw [L.rel_lo hlo] at hi
        exact ⟨hi, (L.J_lv hi).trans (L.k_rk hκc (klo hlo (hkm A hA)))⟩
      · have h2 := (L.rel_J hAc (not_lt.1 hlo) i).1 hi
        exact ⟨(L.J_hi hAc (not_lt.1 hlo) i).2 (h2.trans hκ), h2⟩
    haveI : Nonempty T := ⟨a⟩
    choose! f hf hD using h1
    have hS : ∀ i (hi : L.J (L.rel κ π A) i), _ := fun i hi =>
      step (hf i (key i hi).1) (fun x hx => (L.kI_lv hx).trans_lt (key i hi).2) (hfin.insert _)
        (clsI (L.cls_cp hAc (key i hi).1)) (hD i (key i hi).1)
    refine .cj (L.rel κ π A) (fun i => B (f i)) hkΓ hBa ⟨A, hA, rfl⟩ (fun h => hd (L.rel_dj.1 h))
      (fun i hi => (hS i hi).1) fun i hi => ?_
    rw [(rel_comp hκ hAc (key i hi).1 (key i hi).2).2, ← image_insert_eq]
    exact (hS i hi).2.2
  · -- (cut)
    have hkC : L.k C ⊆ (S.H γ).cl Θ := by have := h2.k C (Or.inl rfl); rwa [base_ext] at this
    have hrn : L.rk (L.neg C) < π := by rwa [L.rk_neg]
    obtain ⟨h3, -, h4⟩ := step0 ha1 (hfin.insert _) (clsI (L.cls_lo hrn)) h1
    obtain ⟨-, -, h5⟩ := step0 ha1 (hfin.insert _) (clsI (L.cls_lo hr)) h2
    rw [image_insert_eq, L.rel_lo hrn] at h4
    rw [image_insert_eq, L.rel_lo hr] at h5
    exact .cut C (B a1) hkΓ hBa (L.k_rk hκc (klo hr hkC)) h3 h4 h5
  · -- (Ω ∈ M₂)
    have hOmπ : S.Om < π := lt_of_le_of_ne hOm fun e => S.om_not_mah (e ▸ hπ)
    have hOmκ : S.Om < κ := hbelow _ (S.om_mem _ _) hOmπ
    have hCr := L.cls_rk hπc hOmπ hC2
    have hkC : L.k C ⊆ (S.H γ).cl Θ := by have := h1.k C (Or.inr rfl); rwa [base_ext] at this
    have hs : ∀ {X : L.F}, L.rk X < π → ∀ A ∈ ({X} : Set L.F), L.rk A < π := by
      rintro X hX A rfl; exact hX
    obtain ⟨h3, -, h4⟩ := step0 ha1 (hfin.union (finite_singleton C))
      (clsU fun A hA => L.cls_lo (hs hCr A hA)) h1
    rw [relU (hs hCr)] at h4
    refine ruleOm hkΓ hBa hC2 hOmκ.le h3 h4 fun α hα' => ?_
    obtain ⟨e, he, h5⟩ := h2 α hα'
    have hα := hα'.1
    have hαr : L.rk (L.neg (L.rel α S.Om C)) < π := by
      rw [L.rk_neg]
      exact L.rel_rk hπc (hα.trans hOmπ) hα hC2 fun x hx => hx.2.trans hOmπ
    obtain ⟨h6, -, h7⟩ := step he (X := {α}) (by rintro _ rfl; exact hα.trans hOmκ)
      (hfin.union (finite_singleton _)) (clsU fun A hA => L.cls_lo (hs hαr A hA)) h5
    rw [relU (hs hαr)] at h7
    exact ⟨B e, h6, h7⟩
  · -- reflection rules
    obtain ⟨hσM, hσm, hΔf, hΔ, hside, hν⟩ := id hokR
    rw [base_ext] at hσm ha0m
    have hBa0 : B a0 ∈ ((S.H c).ext (Θ ∪ {κ})).base := by
      rw [base_ext]
      exact hBmem a0 (hsub ha0m) ((ns_lt' (S.ns_lt ha0)).trans hc) (hbase hπm) (hbase hγm)
        (hbase ha0m) hκm
    have hB0 : B a0 < B a := hBlt _ (hsub ha0m) _ (hsub ham) ha0
    have hBle : ∀ {e : T}, e ∈ (S.H γ).cl (Iio κ) → e ≤ a0 → B e ≤ B a0 := by
      intro e he h1
      rcases h1.lt_or_eq with h1 | rfl
      · exact (hBlt _ he _ (hsub ha0m) h1).le
      · exact le_rfl
    have hkΔ : ∀ δ ∈ Δ, L.k δ ⊆ (S.H γ).cl Θ := fun δ hδ => by
      have := (hΔ δ hδ).2; rwa [base_ext] at this
    rcases hσ.lt_or_eq with hσπ | rfl
    · -- the rule sits below `π`
      have hσκ : σ < κ := hbelow σ hσm hσπ
      have hrkn : ∀ δ ∈ Δ, L.rk (L.neg δ) < π := fun δ hδ => by
        rw [L.rk_neg]; exact L.cls_rk hπc hσπ (hΔ δ hδ).1
      refine ruleRefl hkΓ hBa (hokR.mono hop0) hσκ.le hBa0 hB0 (fun δ hδ => ?_) fun ρ hρ => ?_
      · have hs : ∀ A ∈ ({L.neg δ} : Set L.F), L.rk A < π := by rintro A rfl; exact hrkn δ hδ
        obtain ⟨-, -, h3⟩ := step0 ha0 (hfin.union (finite_singleton _))
          (clsU fun A hA => L.cls_lo (hs A hA)) (hl δ hδ)
        rwa [relU hs] at h3
      · obtain ⟨e, he, h3⟩ := hr ρ (hρ.anti hop0)
        have hs : ∀ A ∈ L.rel ρ σ '' Δ, L.rk A < π := by
          rintro _ ⟨δ, hδ, rfl⟩
          exact L.rel_rk hπc (hρ.2.1.trans hσπ) hρ.2.1 (hΔ δ hδ).1 fun x hx => hx.2.trans hσπ
        obtain ⟨-, h4, h5⟩ := step (he.trans_lt ha0) (X := {ρ})
          (by rintro _ rfl; exact hρ.2.1.trans hσκ) (hfin.union (hΔf.image _))
          (clsU fun A hA => L.cls_lo (hs A hA)) h3
        rw [relU hs] at h5
        exact ⟨B e, hBle h4 he, h5⟩
    · -- the rule sits at `π` (now called `σ`)
      have hkN : k < N := by rcases htop with h1 | h1 <;> omega
      have hκK : κ < S.K := hκ.trans_le (S.reg_le_K hπr)
      have hξκ : ∀ i, 2 ≤ i → i ≤ k → S.m σ i ≤ S.m κ i := by
        intro i h1 h2
        refine le_trans ?_ (hm i h1 (h2.trans_lt hkN))
        rcases h2.lt_or_eq with h2 | rfl
        · rw [zt_lt h2]
        · rw [zt_eq]; exact S.le_lo _ _ _
      have hrkρ : ∀ {ρ}, ρ < σ → ∀ A ∈ L.rel ρ σ '' Δ, L.rk A < σ := by
        rintro ρ hρ _ ⟨δ, hδ, rfl⟩
        exact L.rel_rk hπc hρ hρ (hΔ δ hδ).1 inter_subset_right
      -- which premise index occurs
      have hcase : (k' ≤ k ∧ σ < S.K) ∨ k' = k + 1 := by
        rcases hside with ⟨h1, h2, -⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
        · rcases htop with h7 | h7
          · exact Or.inr (by omega)
          · exact absurd h1 h7.1.ne
        · rcases htop with h7 | h7
          · exact absurd h7.1 h1.ne
          · rcases Nat.lt_or_ge (k + 1) k' with h8 | h8
            · rw [h7.2.2.2 k' h8] at h6; exact absurd h6 (S.Lt_z _ _)
            · rcases Nat.lt_or_ge k k' with h9 | h9
              · exact Or.inr (by omega)
              · exact Or.inl ⟨h9, h1⟩
      rcases hcase with ⟨hk', hσK⟩ | rfl
      · -- Case 2 of the paper: `k' ≤ k`
        obtain ⟨h2', hk'N, hνne, hνlt, hνL⟩ : 2 ≤ k' ∧ k' < N ∧ (∃ i, 2 ≤ i ∧ i < N ∧ ν i ≠ S.z) ∧
            (∀ i, 2 ≤ i → i < k' → ν i ≤ S.m σ i) ∧ S.Lt ν k' (S.m σ k') := by
          rcases hside with h1 | h1
          · exact absurd h1.1 hσK.ne
          · exact h1.2
        have hkδ : ∀ δ ∈ Δ, L.k δ ∩ Iio σ ⊆ Iio κ := fun δ hδ x hx => hbelow x (hkΔ δ hδ hx.1) hx.2
        have hok' : OkR S L ((S.H c).ext (Θ ∪ {κ})) κ k' ν (L.rel κ σ '' Δ) := by
          refine ⟨hκM, by rw [base_ext]; exact hκm, hΔf.image _, ?_, Or.inr ⟨hκK, h2', hk'N, hνne,
            fun i h1 h3 => (hνlt i h1 h3).trans (hξκ i h1 (by omega)),
            S.Lt_mono hνL (hξκ k' h2' hk')⟩, fun i h1 h3 => ?_⟩
          · rintro _ ⟨δ, hδ, rfl⟩
            exact ⟨L.rel_cls hκ hκc (hΔ δ hδ).1 (hkδ δ hδ), by
              rw [base_ext]; exact kr (hΔ δ hδ).1 hκm ((hkΔ δ hδ).trans hbase)⟩
          · obtain ⟨h4, h5, h6⟩ := hν i h1 h3
            rw [base_ext] at h4 h6 ⊢
            refine ⟨h4.trans hbase, fun x hx => (h5 x hx).trans ?_, S.coh_mono ?_ h6⟩
            · show (S.H γ).bd ≤ (S.H c).bd
              rw [S.H_bd, S.H_bd]; exact hγc
            · exact fun x hx => ⟨hbase hx.1, hbelow x hx.1 hx.2⟩
        refine ruleRefl hkΓ hBa hok' le_rfl hBa0 hB0 ?_ fun ρ hρ => ?_
        · rintro _ ⟨δ, hδ, rfl⟩
          obtain ⟨-, -, h3⟩ := step0 ha0 (hfin.union (finite_singleton _))
            (clsU (by
              rintro A rfl
              exact (L.cls_neg (hΔ δ hδ).1 : L.Cls true k' σ _) |> L.cls_up (by omega))) (hl δ hδ)
          rwa [image_union, image_singleton, L.rel_neg] at h3
        · -- the class of the new rule lies in that of the old one
          have hρσ := hρ.2.1.trans hκ
          have hAct : ActR S ((S.H γ).ext Θ) σ ν ρ := by
            refine ⟨hρ.1, hρσ, fun x hx => hρ.2.2.1 ⟨?_, ?_⟩, hρ.2.2.2⟩
            · exact hop0.1 _ hx.1
            · exact hCκ ⟨(S.H γ).mono (union_subset hΘκ (Iio_subset_Iio hρ.2.1.le)) hx.1, hx.2⟩
          obtain ⟨e, he, h3⟩ := hr ρ hAct
          have hs := hrkρ hρσ
          obtain ⟨-, h4, h5⟩ := step (he.trans_lt ha0) (X := {ρ}) (by rintro _ rfl; exact hρ.2.1)
            (hfin.union (hΔf.image _)) (clsU fun A hA => L.cls_lo (hs A hA)) h3
          rw [relU hs] at h5
          refine ⟨B e, hBle h4 he, ?_⟩
          have e1 : L.rel ρ κ '' (L.rel κ σ '' Δ) = L.rel ρ σ '' Δ := by
            rw [image_image]
            exact image_congr fun δ hδ => L.rel_rel hκc hρ.2.1 hκ (hΔ δ hδ).1 (hkδ δ hδ)
          rw [e1]; exact h5
      · -- Case 1 of the paper: `k' = k + 1`
        have hνσ : ∀ i, 2 ≤ i → i ≤ k → ν i ≤ S.m σ i := by
          intro i h1 h3
          rcases hside with ⟨-, -, h4⟩ | ⟨-, -, -, -, h4, -⟩
          · rw [h4]; exact S.z_le _
          · exact h4 i h1 (by omega)
        have hνL : S.Lt ν (k + 1) (S.m σ (k + 1)) ∨ ∀ i, k < i → i < N → ν i = S.z := by
          rcases hside with ⟨-, -, h4⟩ | ⟨-, -, -, -, -, h4⟩
          · exact Or.inr fun i _ _ => h4 i
          · exact Or.inl h4
        have hB0m := hsub ha0m
        obtain ⟨hok0, hκB0⟩ := bt hπr hκ (hsub hπm) (hsub hγm) hB0m
        -- the sentences `∀x∈L_π θ(x)` of `Γ`
        have hsfin : {A ∈ Γ | ¬ L.Cls false k σ A}.Finite := hfin.subset (sep_subset _ _)
        set s : Finset L.F := hsfin.toFinset with hsdef
        have hs : ∀ A, A ∈ s ↔ A ∈ Γ ∧ ¬ L.Cls false k σ A := fun A => by simp [hsdef]
        have hsd : ∀ A ∈ s, ¬ L.dj A := fun A hA h => ((hs A).1 hA).2 (L.cls_or (hcl A ((hs A).1 hA).1) h)
        have hsr : ∀ A ∈ s, σ ≤ L.rk A := fun A hA => not_lt.1 fun h => ((hs A).1 hA).2 (L.cls_lo h)
        have hsJ : ∀ A ∈ s, ∀ i, L.lv i < κ → L.J A i := fun A hA i hi =>
          (L.J_hi (hcl A ((hs A).1 hA).1) (hsr A hA) i).2 (hi.trans hκ)
        set sc : T → T := fun x => S.ns x S.one with hsc
        have hsclt : ∀ x, x < sc x := S.lt_one
        have hscm : ∀ {γ' : T} {Y X : Set T} {x : T}, x ∈ ((S.H γ').ext Y).cl X →
            sc x ∈ ((S.H γ').ext Y).cl X := fun h => S.ns_mem.2 ⟨h, S.one_mem _ _⟩
        set n := hΔf.toFinset.card
        set h0 := sc^[n] (B a0) with hh0
        have hh0B : h0 < B a := by
          have hoka := (bt hπr hκ (hsub hπm) (hsub hγm) (hsub ham)).1
          exact psi_iter hπr hoka hB0 n
        have hB0h : B a0 ≤ h0 := by
          have : ∀ n : ℕ, B a0 ≤ sc^[n] (B a0) := by
            intro n
            induction n with
            | zero => exact le_rfl
            | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hsclt _).le
          exact this n
        have hitm : ∀ {γ' : T} {Y X : Set T} {x : T} (n : ℕ), x ∈ ((S.H γ').ext Y).cl X →
            sc^[n] x ∈ ((S.H γ').ext Y).cl X := by
          intro γ' Y X x n hx
          induction n with
          | zero => exact hx
          | succ n ih => rw [Function.iterate_succ_apply']; exact hscm ih
        -- the core: a derivation for each choice of instances `d`
        have core : ∀ d : L.F → L.I, (∀ A ∈ s, L.lv (d A) < κ) →
            D (rules S L) (((S.H c).ext (Θ ∪ {κ})).ext (⋃ A ∈ s, L.kI (d A))) (sc h0) κ
              (L.rel κ σ '' Γ ∪ (fun A => L.rel κ σ (L.cp A (d A))) '' s) := by
          intro d hd
          set X := ⋃ A ∈ s, L.kI (d A) with hX
          have hXκ : X ⊆ Iio κ := iUnion₂_subset fun A hA x hx => (L.kI_lv hx).trans_lt (hd A hA)
          set Hd := ((S.H c).ext (Θ ∪ {κ})).ext X with hHd
          have hopd : (S.H c).ext (Θ ∪ {κ}) ≤ Hd := Op.le_ext _ _
          have hXd : X ⊆ Hd.base := Op.sub_ext _ _
          have hΘd : (S.H γ).cl Θ ⊆ Hd.base := by
            have := Op.base_mono (Op.le_trans' hop0 hopd); rwa [base_ext] at this
          have hκd : κ ∈ Hd.base := Op.base_mono hopd (by rw [base_ext]; exact hκm)
          have hΘXd : (S.H γ).cl (Θ ∪ X) ⊆ Hd.base := by
            have h1 : (S.H γ).ext (Θ ∪ X) ≤ Hd := Op.ext_to (Op.le_trans' (Op.le_trans'
              (S.H_mono hγc) (Op.le_ext _ _)) hopd) (union_subset (fun x hx => hΘd ((S.H γ).sub _ hx)) hXd)
            have := Op.base_mono h1; rwa [base_ext] at this
          have hsubX : (S.H γ).cl Θ ⊆ (S.H γ).cl (Θ ∪ X) := (S.H γ).mono subset_union_left
          have hΘXκ : Θ ∪ X ⊆ Iio κ := union_subset hΘκ hXκ
          have hXb : ∀ x ∈ (S.H γ).cl (Θ ∪ X), x < σ → x < κ := fun x hx hl =>
            hCκ ⟨(S.H γ).mono hΘXκ hx, hl⟩
          -- the instantiated sequent `Γ(d)`
          set Γd : Set L.F := (Γ \ s) ∪ (fun A => L.cp A (d A)) '' s with hΓd
          have hΓdf : Γd.Finite := (hfin.subset diff_subset).union (s.finite_toSet.image _)
          have hΓdc : ∀ A ∈ Γd, L.Cls false k σ A := by
            rintro _ (⟨h1, h2⟩ | ⟨A, hA, rfl⟩)
            · by_contra h3; exact h2 (Finset.mem_coe.2 ((hs _).2 ⟨h1, h3⟩))
            · exact L.cls_cj (hcl A ((hs A).1 hA).1) (hsd A hA) (hsJ A hA _ (hd A hA))
          have hΓdk : ∀ A ∈ Γd, L.k A ⊆ (S.H γ).cl (Θ ∪ X) := by
            rintro _ (h1 | ⟨A, hA, rfl⟩)
            · exact (hkm _ h1.1).trans hsubX
            · refine D.k_comp (hsJ A hA _ (hd A hA)) ((hkm A ((hs A).1 hA).1).trans hsubX) ?_
              exact (subset_biUnion_of_mem (u := fun A => L.kI (d A)) hA).trans
                (subset_union_right.trans ((S.H γ).sub _))
          have hΓdκ : ∀ A ∈ Γd, L.k A ∩ Iio σ ⊆ Iio κ := fun A hA x hx => hXb x (hΓdk A hA hx.1) hx.2
          set Γs : Set L.F := L.rel κ σ '' Γ ∪ (fun A => L.rel κ σ (L.cp A (d A))) '' s with hΓs
          have hΓdΓs : L.rel κ σ '' Γd ⊆ Γs := by
            rintro _ ⟨A, hA | ⟨C, hC, rfl⟩, rfl⟩
            · exact Or.inl ⟨A, hA.1, rfl⟩
            · exact Or.inr ⟨C, hC, rfl⟩
          have hkΓs : ∀ A ∈ Γs, L.k A ⊆ Hd.base := by
            rintro _ (h1 | ⟨A, hA, rfl⟩)
            · exact (hkΓ _ h1).trans (Op.base_mono hopd)
            · have hA' : L.cp A (d A) ∈ Γd := Or.inr ⟨A, hA, rfl⟩
              exact kr (hΓdc _ hA') hκd ((hΓdk _ hA').trans hΘXd)
          have hBa0d : B a0 ∈ Hd.base := Op.base_mono hopd hBa0
          have hh0d : h0 ∈ Hd.base := hitm n hBa0d
          have hkck : k + 1 ≤ N := hkN
          -- the new sequence `μ⃗`
          set y := S.ns γ a0
          set μ : ℕ → S.E := fun i => if i ≤ k then zt S σ k y i else ν i with hμ
          have hμle : ∀ {i}, i ≤ k → μ i = zt S σ k y i := fun h => by simp [hμ, h]
          have hμgt : ∀ {i}, k < i → μ i = ν i := fun h => by simp [hμ, not_le.2 h]
          have hyc : S.ns y S.one ≤ c := by
            have h1 : y < S.ns γ a := S.ns_lt ha0
            exact (S.one_le h1).trans ((S.le_ns _ _).trans hc.le)
          have hγy : γ ≤ S.ns y S.one := (S.le_ns _ _).trans (S.le_ns _ _)
          have hok' : OkR S L Hd κ k μ (L.rel κ σ '' Γd) := by
            refine ⟨hκM, hκd, hΓdf.image _, ?_, Or.inr ⟨hκK, hk2, hkN,
              ⟨k, hk2, hkN, by rw [hμle le_rfl, zt_eq]; exact S.lo_ne _ _ _⟩, ?_, ?_⟩, ?_⟩
            · rintro _ ⟨A, hA, rfl⟩
              exact ⟨L.rel_cls hκ hκc (hΓdc A hA) (hΓdκ A hA),
                kr (hΓdc A hA) hκd ((hΓdk A hA).trans hΘXd)⟩
            · intro i h1 h2
              rw [hμle h2.le, zt_lt h2]; exact hξκ i h1 h2.le
            · have h1 : S.Lt μ k (S.lo (S.m σ k) (S.m σ (k + 1)) (S.ns (S.ns γ a) S.one)) := by
                refine S.Lt_lo (a := S.ns y S.one) (ns_lt' (S.ns_lt ha0)) (by rw [hμle le_rfl, zt_eq]) ?_
                rcases hνL with h1 | h1
                · exact Or.inl (S.Lt_congr (fun i h2 => (hμgt (by omega)).symm) h1)
                · exact Or.inr fun i h2 h3 => by rw [hμgt h2]; exact h1 i h2 h3
              refine S.Lt_mono h1 ?_
              have := hm k hk2 hkN; rwa [zt_eq] at this
            · intro i h1 h2
              have hset : (S.H γ).cl Θ ∩ Iio σ ⊆ Hd.base ∩ Iio κ := fun x hx =>
                ⟨hΘd hx.1, hbelow x hx.1 hx.2⟩
              have hbd : Hd.bd = c := S.H_bd c
              rw [hbd]
              have hold : ∀ i, S.Kc (S.m σ i) ⊆ Hd.base ∧ (∀ x ∈ S.Kc (S.m σ i), x ≤ c) ∧
                  S.coh (Hd.base ∩ Iio κ) (S.m σ i) := fun i =>
                ⟨(hξ i).1.trans hΘd, fun x hx => ((hξ i).2.1 x hx).trans hγc,
                  S.coh_mono hset (hξ i).2.2⟩
              rcases lt_trichotomy i k with h3 | rfl | h3
              · rw [hμle h3.le, zt_lt h3]; exact hold i
              · rw [hμle le_rfl, zt_eq]
                have hym : S.ns y S.one ∈ (S.H γ).cl Θ :=
                  S.ns_mem.2 ⟨S.ns_mem.2 ⟨hγm, ha0m⟩, S.one_mem _ _⟩
                refine ⟨(S.K_lo _ hπ h1 htop).trans (union_subset (union_subset (hold i).1 (hold (i + 1)).1)
                  (singleton_subset_iff.2 (hΘd hym))), fun x hx => ?_, ?_⟩
                · rcases S.K_lo _ hπ h1 htop hx with (hx | hx) | hx
                  · exact (hold i).2.1 x hx
                  · exact (hold (i + 1)).2.1 x hx
                  · rw [mem_singleton_iff.1 hx]; exact hyc
                · refine S.coh_lo hπ h1 htop (hold i).2.2 (hold (i + 1)).2.2 ?_ ?_
                  · exact cl_mono hγy (show Θ ⊆ Hd.base ∩ Iio κ from
                      fun x hx => ⟨hΘd ((S.H γ).sub _ hx), hΘκ hx⟩) hym
                  · rintro x (hx | hx)
                    · exact ((hξ i).2.1 x hx).trans hγy
                    · exact ((hξ (i + 1)).2.1 x hx).trans hγy
              · rw [hμgt h3]
                obtain ⟨h4, h5, h6⟩ := hν i h1 h2
                rw [base_ext] at h4 h6
                refine ⟨h4.trans hΘd, fun x hx => (h5 x hx).trans ?_, S.coh_mono hset h6⟩
                show (S.H γ).bd ≤ c
                rw [S.H_bd]; exact hγc
          refine ruleRefl hkΓs (hscm hh0d) hok' le_rfl hh0d (hsclt _) ?_ fun ρ hρ => ?_
          · -- the tautologies `¬θ^κ, θ^κ`
            rintro _ ⟨A, hA, rfl⟩
            have hA1 := hΓdc A hA
            have htt : Q.tt (L.rel κ σ A) < B a0 := by
              refine in_psi hok0 (Q.tt_mem ?_) (Q.tt_reg hπr (L.rel_rk hπc hκ hκ hA1 inter_subset_right))
              refine (L.rel_k hA1).trans (Subset.trans ?_ ((S.H _).sub _))
              exact insert_subset_iff.2 ⟨hκB0, fun x hx => (hΓdκ A hA hx).trans hκB0⟩
            have hkA : ∀ C ∈ Γs ∪ {L.neg (L.rel κ σ A)}, L.k C ⊆ Hd.base := by
              rintro C (hC | hC)
              · exact hkΓs C hC
              · rw [mem_singleton_iff.1 hC, L.k_neg]; exact hkΓs _ (hΓdΓs ⟨A, hA, rfl⟩)
            have hopT : (S.H c).ext ((Θ ∪ {κ}) ∪ X) ≤ Hd := Op.ext_ext_ge _ _ _
            have hopT' : Hd ≤ (S.H c).ext ((Θ ∪ {κ}) ∪ X) := Op.ext_ext_le _ _ _
            have h1 := taut Q (γ := c) _ (Θ := (Θ ∪ {κ}) ∪ X) (b := κ) (L.rel κ σ A) rfl
              (Or.inl (hΓdΓs ⟨A, hA, rfl⟩)) (Or.inr rfl)
              fun C hC => (hkA C hC).trans (Op.base_mono hopT')
            exact (h1.op hopT).up (htt.le.trans hB0h) hh0d le_rfl
          · -- the premises for `ρ` in the new class
            have hρκ := hρ.2.1
            have hρσ := hρκ.trans hκ
            have hρr := S.mah_reg hρ.1
            have hΘXρ : Θ ∪ X ⊆ Iio ρ := fun x hx => hρ.2.2.1
              ⟨Hd.mono (empty_subset _) (hΘXd ((S.H γ).sub _ hx)), hΘXκ hx⟩
            have hρcl : (S.H γ).cl (Iio ρ) ∩ Iio σ ⊆ Iio ρ := fun x hx => hρ.2.2.1
              ⟨(Op.le_trans' (Op.le_trans' (S.H_mono hγc) (Op.le_ext _ _)) hopd).1 _ hx.1,
                hCκ ⟨(S.H γ).mono (Iio_subset_Iio hρκ.le) hx.1, hx.2⟩⟩
            have hAct : ActR S ((S.H γ).ext Θ) σ ν ρ := by
              refine ⟨hρ.1, hρσ, fun x hx => hρcl ⟨(S.H γ).mono (union_subset
                (subset_union_left.trans hΘXρ) subset_rfl) hx.1, hx.2⟩, fun i h1 h2 => ?_⟩
              refine le_trans ?_ (hρ.2.2.2 i h1 h2)
              rcases Nat.lt_or_ge k i with h3 | h3
              · rw [hμgt h3]
              · rw [hμle h3]
                refine (hνσ i h1 h3).trans ?_
                rcases h3.lt_or_eq with h3 | rfl
                · rw [zt_lt h3]
                · rw [zt_eq]; exact S.le_lo _ _ _
            obtain ⟨e, he, h3⟩ := hr ρ hAct
            have hsρ := hrkρ hρσ
            -- right premise, at `κ`
            obtain ⟨-, h4, h5⟩ := step (he.trans_lt ha0) (X := {ρ}) (by rintro _ rfl; exact hρκ)
              (hfin.union (hΔf.image _)) (clsU fun A hA => L.cls_lo (hsρ A hA)) h3
            rw [relU hsρ] at h5
            -- operators
            have hρH : ρ ∈ (Hd.ext {ρ}).base := Op.sub_ext _ _ rfl
            have hopr : ((S.H c).ext (Θ ∪ {κ})).ext {ρ} ≤ Hd.ext {ρ} := Op.ext_mono hopd _
            have hB0r : B a0 ∈ (Hd.ext {ρ}).base := Op.base_mono (Op.le_ext _ _) hBa0d
            have hkΛ : ∀ A ∈ Γs ∪ L.rel ρ σ '' Γd, L.k A ⊆ (Hd.ext {ρ}).base := by
              rintro _ (hA | ⟨A, hA, rfl⟩)
              · exact (hkΓs _ hA).trans (Op.base_mono (Op.le_ext _ _))
              · exact (L.rel_k (hΓdc A hA)).trans (insert_subset_iff.2 ⟨hρH, inter_subset_left.trans
                  (((hΓdk A hA).trans hΘXd).trans (Op.base_mono (Op.le_ext _ _)))⟩)
            have e1 : L.rel ρ κ '' (L.rel κ σ '' Γd) = L.rel ρ σ '' Γd := by
              rw [image_image]
              exact image_congr fun A hA => L.rel_rel hκc hρκ hκ (hΓdc A hA) (hΓdκ A hA)
            rw [e1]
            refine ⟨h0, le_rfl, ?_⟩
            refine multiCut (𝓡 := rules S L) (H := Hd.ext {ρ}) sc hΔf.toFinset (L.rel ρ σ) hsclt (fun x hx =>
              (S.ns_mem (γ := c) (X := (Θ ∪ {κ}) ∪ (X ∪ ({ρ} ∪ ∅)))).2 ⟨hx, S.one_mem _ _⟩) ?_ ?_ ?_
            · intro δ hδ
              have hδ' := hΔf.mem_toFinset.1 hδ
              exact L.rel_rk hκc hρκ hρσ (hΔ δ hδ').1 fun x hx => hbelow x (hkΔ δ hδ' hx.1) hx.2
            · intro δ hδ
              have hδ' := hΔf.mem_toFinset.1 hδ
              -- left premise, at `ρ`, after inversion
              have h6 := multiInv s d (fun A hA => ⟨hsd A hA, hsJ A hA _ (hd A hA)⟩) (hl δ hδ')
                (fun A hA => h.k A ((hs A).1 hA).1)
              have hopi := Op.ext_ext_le (S.H γ) Θ X
              have hkn : L.k (L.neg δ) ⊆ (S.H γ).cl (Θ ∪ X) := by
                rw [L.k_neg]; exact (hkΔ δ hδ').trans hsubX
              have h7 : Der S L γ (Θ ∪ X) a0 σ (insert (L.neg δ) Γd) := by
                refine h6.weaken hopi le_rfl (Op.base_mono hopi h6.ht) le_rfl ?_ ?_
                · rintro A (⟨hA | hA, h8⟩ | hA)
                  · exact Or.inr (Or.inl ⟨hA, h8⟩)
                  · exact Or.inl hA
                  · exact Or.inr (Or.inr hA)
                · exact D.k_insert (fun A hA => by rw [base_ext]; exact hΓdk A hA)
                    (by rw [base_ext]; exact hkn)
              have hlt0 : S.ns (S.ns γ a0) ρ < S.ns (S.ns γ a0) κ := S.ns_lt hρκ
              have h8 := IH a0 ha0 (Θ ∪ X) (insert (L.neg δ) Γd) ρ
                (hΘXκ.trans (Iio_subset_Iio hκ.le)) (hsubX hπm) (hsubX hγm)
                (fun i => ⟨(hξ i).1.trans hsubX, (hξ i).2.1,
                  S.coh_mono (inter_subset_inter_left _ hsubX) (hξ i).2.2⟩)
                (hΓdf.insert _) (by
                  rintro A (rfl | hA)
                  · exact L.cls_neg (hΔ δ hδ').1
                  · exact L.cls_up (Nat.lt_succ_self k) (hΓdc A hA))
                hρ.1 hρσ (fun x hx => hρcl ⟨(S.H γ).mono (union_subset hΘXρ subset_rfl) hx.1, hx.2⟩)
                (fun i h1 h2 => by
                  rcases Nat.lt_or_ge k i with h9 | h9
                  · rw [zt_gt h9]; exact S.z_le _
                  · have := hρ.2.2.2 i h1 h2; rwa [hμle h9] at this)
                h7 c (hlt0.trans ((ns_lt' (S.ns_lt ha0)).trans hc))
              have hopl : (S.H c).ext ((Θ ∪ X) ∪ {ρ}) ≤ Hd.ext {ρ} := by
                refine Op.ext_to (Op.le_trans' (Op.le_ext _ _) (Op.le_trans' hopd (Op.le_ext _ _))) ?_
                rintro x (hx | hx)
                · exact Op.base_mono (Op.le_ext _ _) (hΘXd ((S.H γ).sub _ hx))
                · rw [mem_singleton_iff.1 hx]; exact hρH
              have h9 := h8.op hopl
              have hBρ : S.p0 σ (S.ns (S.ns γ a0) ρ) ≤ B a0 :=
                (bt_lt hπr hκ (hsub hπm) (hsub hγm) hB0m hB0m hρκ.le (hsub hπm) hlt0).le
              refine h9.weaken (Op.le_refl' _) hBρ hB0r hρκ.le ?_ ?_
              · rintro _ ⟨A, hA | hA, rfl⟩
                · rw [hA, L.rel_neg]; exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨A, hA, rfl⟩)
              · exact D.k_insert hkΛ (h9.k _ ⟨L.neg δ, Or.inl rfl, L.rel_neg _ _ _⟩)
            · have h6 := h5.op hopr
              refine h6.weaken (Op.le_refl' _) (hBle h4 he) hB0r le_rfl ?_ ?_
              · rintro A (hA | hA)
                · exact Or.inl (Or.inl (Or.inl hA))
                · exact Or.inr (by simpa using hA)
              · rintro A (hA | hA)
                · exact hkΛ A hA
                · exact h6.k A (Or.inr (by simpa using hA))
        -- several (⋀)
        have hfinal := multiAll (𝓡 := rules S L) sc (s.image (L.rel κ σ)) (b := κ) (h0 := sc h0) hsclt
          (by
            intro A' hA'
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hA'
            exact fun h => hsd A hA (L.rel_dj.1 h))
          (H := (S.H c).ext (Θ ∪ {κ})) (Γ := L.rel κ σ '' Γ) (fun X x hx => hscm hx)
          (hscm (hitm n hBa0)) hkΓ (by
            intro A' hA'
            obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA')
            exact ⟨A, ((hs A).1 hA).1, rfl⟩) (by
            intro d' hd'
            have hlv : ∀ A ∈ s, L.lv (d' (L.rel κ σ A)) < κ := fun A hA =>
              (L.rel_J (hcl A ((hs A).1 hA).1) (hsr A hA) _).1
                (hd' _ (Finset.mem_image_of_mem _ hA))
            have h1 := core (fun A => d' (L.rel κ σ A)) hlv
            have e1 : (⋃ A ∈ s.image (L.rel κ σ), L.kI (d' A)) = ⋃ A ∈ s, L.kI (d' (L.rel κ σ A)) := by
              ext x; simp
            have e2 : (fun A => L.cp A (d' A)) '' (s.image (L.rel κ σ) : Set L.F) =
                (fun A => L.rel κ σ (L.cp A (d' (L.rel κ σ A)))) '' s := by
              rw [Finset.coe_image, image_image]
              refine image_congr fun A hA => ?_
              exact (rel_comp hκ (hcl A ((hs A).1 hA).1) (hsJ A hA _ (hlv A hA)) (hlv A hA)).2
            rw [e1, e2]; exact h1)
        have hoka := (bt hπr hκ (hsub hπm) (hsub hγm) (hsub ham)).1
        exact hfinal.up (psi_iter hπr hoka (psi_succ hπr hoka hh0B) _).le hBa le_rfl
end ROCF.Upper
