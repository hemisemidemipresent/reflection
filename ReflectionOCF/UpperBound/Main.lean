import ReflectionOCF.UpperBound.Embedding.ReadOff
import ReflectionOCF.LowerBound.Definability.InModels

/-!
# The upper bound for `KP + Π_N`-reflection with the functions `ψ_π^ν(a)`, for every `N ≥ 3`

`upper_boundN`: if `KP + Π_N`-reflection proves transfinite induction along an arithmetical well-ordering `≺`, the order type of `≺` is below
`limO`, the least `κ` such that the closure of `κ` under `♯`, `ω^x` for `x > K`, `|x|⁺` for `x < K` and all `ψ_π^ν(b)`, `b < ε_{K+1}`, has no elements in `[κ, Ω)`. This is `ψ_Ω(ε_{K+1})`.
-/
namespace ROCF
open G ON
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Reflection of strict `Π_N` formulas. -/
def RfN (N : ℕ) {M : Type} (E : M → M → Prop) : Prop := ∀ {k : ℕ} (ψ : G k), G.St true N ψ → ∀ v, SatG E (.rfN ψ) v

section
variable [BB]
theorem exists_modelN {θ : G 1} (h : ¬ ON.Prv {Sn.mk θ ![0]}) : ∃ (M : Type) (E : M → M → Prop) (c : M), KPc M E c ∧ RfN BB.N E ∧
    ¬ SatG E θ fun _ => c := by
  obtain ⟨E, h1, h2⟩ := ON.prv_ps.henkin (Set.finite_singleton _) h
  have s1 : ∀ {k : ℕ} (φ : G k) (v : Fin k → ℕ), ON.Prv {Sn.mk φ v} → SatG E φ v := by
    intro k φ v hp
    obtain ⟨A, hA, h3⟩ := h1 _ (Set.finite_singleton _) hp
    obtain rfl := hA
    exact h3
  have hc : ∀ x y z, (∀ u, E u x ↔ E u y) → E x z → E y z := by
    intro x y z hu hz
    have h3 := s1 _ _ (ON.ax_cong x y z)
    simp only [sat_imp, sat_eq] at h3
    exact h3 ⟨fun u h => (hu u).1 h, fun u h => (hu u).2 h⟩ hz
  have lift : ∀ {k : ℕ} (v : Fin k → QM E), ∃ w : Fin k → ℕ, v = qm E ∘ w := fun v => by
    choose w hw using fun i => qm_surj E (v i)
    exact ⟨w, funext fun i => (hw i).symm⟩
  have s2 : ∀ {k : ℕ} (φ : G k), (∀ v, ON.Prv {Sn.mk φ v}) → ∀ v, SatG (qE E hc) φ v := by
    intro k φ hp v
    obtain ⟨w, rfl⟩ := lift v
    exact (sat_q E hc φ w).2 (s1 φ w (hp w))
  have s3 : ∀ (φ : G 1), SatG (qE E hc) φ (fun _ => qm E 0) ↔ SatG E φ ![0] := by
    intro φ
    rw [← sat_q E hc]
    have : (fun _ : Fin 1 => qm E 0) = qm E ∘ ![0] := by funext i; rw [Subsingleton.elim i 0]; rfl
    rw [this]
  refine ⟨QM E, qE E hc, qm E 0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun ψ h => s2 _ fun v => ON.ax_rfN ψ h v, ?_⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := qm_surj E x
    obtain ⟨y, rfl⟩ := qm_surj E y
    exact Quotient.sound (s := exS E) fun u => hxy (qm E u)
  · intro k φ v hp
    obtain ⟨w, rfl⟩ := lift v
    obtain ⟨A, hA, h3⟩ := h1 _ (Set.toFinite _) (ON.ax_found φ w)
    have h4 : SatG E (.all φ) w := by
      rcases hA with rfl | hA
      · refine absurd ?_ h3
        rw [← sat_q E hc]
        show ∀ x, SatG (qE E hc) (.imp (.ball 0 (φ.ren G.sk)) φ) _
        intro x
        rw [sat_imp]
        intro h5
        refine hp x fun y hy => ?_
        have h6 := h5 y hy
        rw [sat_ren] at h6
        have : (Fin.cons y (Fin.cons x (qm E ∘ w) : Fin (k + 1) → QM E) : Fin (k + 2) → QM E) ∘ G.sk = Fin.cons y (qm E ∘ w) := by
          funext i; refine Fin.cases rfl (fun i => ?_) i; simp [G.sk]
        exact (congrArg (SatG (qE E hc) φ) this).mp h6
      · obtain rfl := hA; exact h3
    exact (sat_q E hc (.all φ) w).2 h4
  · intro x y
    refine s2 _ (fun v => ?_) _
    have : v = ![v 0, v 1] := by funext i; exact Fin.cases rfl (fun i => by rw [Subsingleton.elim i 0]; rfl) i
    rw [this]; exact ON.ax_pair _ _
  · exact fun ψ h => s2 _ fun v => ON.ax_sep ψ h v
  · exact (s3 _).2 (s1 _ _ ON.ax_chi)
  · exact (s3 _).2 (s1 _ _ ON.ax_om)
  · exact fun ψ h => (s3 _).2 (s1 _ _ (ON.ax_sepc ψ h))
  · exact fun ψ h => (s3 _).2 (s1 _ _ (ON.ax_rf2 ψ h))
  · exact fun h3 => h2 _ _ rfl ((s3 θ).1 h3)

end
namespace KPc
variable {M : Type} {E : M → M → Prop} {c : M} (H : KPc M E c)
include H
/-- Full `Π_N`-reflection. -/
theorem ReflN {N : ℕ} (HN : RfN N E) (k : ℕ) (φ : Fml k) (hφ : Fml.Levy true N φ) (p : Fin k → M) (h : Fml.Sat E φ p) :
    ∃ z, Ch E z ∧ ∃ h : ∀ i, E (p i) z, Fml.Sat (inner E z) φ fun i => ⟨p i, h i⟩ := by
  obtain ⟨ψ, hs, h1⟩ := strict hφ
  have h2 := HN ψ hs p
  rw [G.rfN, sat_imp, sat_ex] at h2
  obtain ⟨z, h3⟩ := h2 ((h1 M E ⟨c⟩ H.ext H.ups p).2 h)
  rw [sat_and, sat_and, sat_ren, H.sat_inZ] at h3
  have hz : Ch E z := (ch_iff H.ext (k := 0)).1 h3.1
  obtain ⟨y, hy, _⟩ := hz.em
  refine ⟨z, hz, h3.2.1, ?_⟩
  refine (h1 _ (inner E z) ⟨⟨y, hy⟩⟩ (inner_ex H.ext hz.tr) (fun x y => ?_) _).1 ?_
  · obtain ⟨s, hs, h4⟩ := hz.pr x.1 x.2 y.1 y.2
    refine ⟨⟨s, hs⟩, fun u => (h4 u.1).trans ?_⟩
    rw [Subtype.ext_iff, Subtype.ext_iff]
  · exact (s_rlz hz.tr ψ Fin.succ 0 (fun i => ⟨p i, h3.2.1 i⟩) (Fin.cons z p : Fin (k + 1) → M) rfl fun i => by simp).1 h3.2.2
theorem abs_d0 {z : M} (hz : Ch E z) {k : ℕ} {φ : Fml k} (hφ : Fml.IsDelta0 φ) (e : Fin k → {y // E y z}) :
    Fml.Sat (inner E z) φ e ↔ Fml.Sat E φ fun i => (e i).1 := by
  obtain ⟨ψ, h0, h1⟩ := d0_tr hφ
  rw [← h1 _ (inner E z) (inner_ex H.ext hz.tr), ← h1 M E H.ext, s_inner hz.tr ψ h0]
/-- **The structures with `Π_N`-reflection for strict formulas are models of `KP + Π_N`-reflection**, `N ≥ 2`. -/
theorem modelN {N : ℕ} (h2 : 2 ≤ N) (HN : RfN N E) : ModelKPRef E N := by
  refine H.modelOf ?_ ?_
  · intro k φ hφ p w h
    let f : Fin (k + 2) → Fin (k + 3) := Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ)
    let χ : Fml (k + 3) := .neg (.and (.mem 1 2) (.neg (φ.ren f)))
    have hχ : Fml.IsDelta0 χ := .neg (.and (.mem _ _) (.neg (hφ.ren f)))
    have hf : ∀ b a : M, (Fin.cons b (Fin.cons a (Fin.cons w p : Fin (k + 1) → M) : Fin (k + 2) → M) : Fin (k + 3) → M) ∘ f = Fin.cons b (Fin.cons a p : Fin (k + 1) → M) := by
      intro b a; funext i
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
      simp [f]
    have sχ : ∀ b a : M, Fml.Sat E χ (Fin.cons b (Fin.cons a (Fin.cons w p : Fin (k + 1) → M) : Fin (k + 2) → M) : Fin (k + 3) → M) ↔
        (E a w → Fml.Sat E φ (Fin.cons b (Fin.cons a p : Fin (k + 1) → M) : Fin (k + 2) → M)) := by
      intro b a
      show ¬ (E a w ∧ ¬ Fml.Sat E (φ.ren f) _) ↔ _
      rw [Fml.sat_ren, hf]; tauto
    obtain ⟨z, hz, hv, h3⟩ := H.ReflN HN (k + 1) (.all (.ex χ)) (.mono h2 (.all (.step (.ex (.step (.zero _ hχ)))))) (Fin.cons w p) (by
      intro a
      rw [Fml.sat_ex']
      by_cases ha : E a w
      · obtain ⟨b, hb⟩ := h a ha; exact ⟨b, (sχ b a).2 fun _ => hb⟩
      · exact ⟨c, (sχ c a).2 fun h => absurd h ha⟩)
    refine ⟨z, fun x hx => ?_⟩
    have hxz := hz.tr _ (hv 0) x hx
    obtain ⟨b, h4⟩ := Fml.sat_ex'.1 (h3 ⟨x, hxz⟩)
    rw [H.abs_d0 hz hχ] at h4
    have e : (fun i => ((Fin.cons b (Fin.cons ⟨x, hxz⟩ fun i => ⟨(Fin.cons w p : Fin (k + 1) → M) i, hv i⟩ : Fin (k + 2) → {y // E y z}) :
        Fin (k + 3) → {y // E y z}) i).1) = Fin.cons b.1 (Fin.cons x (Fin.cons w p : Fin (k + 1) → M) : Fin (k + 2) → M) := by
      funext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i; simp
    rw [e] at h4
    exact ⟨b.1, b.2, (sχ b.1 x).1 h4 hx⟩
  · intro k φ hφ p h
    obtain ⟨z, hz, h3⟩ := H.ReflN HN k φ hφ p h
    obtain ⟨y, hy, _⟩ := hz.em
    exact ⟨z, ⟨y, hy⟩, fun x hx u hu => hz.tr x hx u hu, h3⟩
end KPc

/-! ## `ψ_Ω(ε_{K+1})` -/
namespace Own
open Ordinal Cardinal Set NaturalOps
noncomputable section
variable {N : ℕ} (B : Big N)
/-- `ψ_Ω(ε_{K+1})`: the least `κ` with `H_{ε_{K+1}}(κ) ∩ Ω ⊆ κ`. -/
def limO : Ordinal.{0} := sInf {κ | ∀ x ∈ H N B.K (st B.th 0) (Iio κ), x < Om1 → x < κ}
theorem limO_cl : ∀ x ∈ H N B.K (st B.th 0) (Iio (limO B)), x < Om1 → x < limO B :=
  csInf_mem (s := {κ | ∀ x ∈ H N B.K (st B.th 0) (Iio κ), x < Om1 → x < κ}) ⟨Om1, fun _ _ h => h⟩
/-- `K + 1`, `ω^{K+1}`, … -/
def tow : ℕ → Ordinal.{0}
  | 0 => B.K ♯ 1
  | n + 1 => ω ^ tow n
theorem tow_lt : ∀ n, tow B n < B.th
  | 0 => B.th_np _ B.K_th _ B.th_one
  | n + 1 => B.th_pow (tow_lt n)
theorem tow_le (n : ℕ) : tow B n ≤ tow B (n + 1) := right_le_opow _ one_lt_omega0
theorem tow_mono {m n : ℕ} (h : m ≤ n) : tow B m ≤ tow B n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tow_le B _)
theorem tow_K : ∀ n, B.K < tow B n
  | 0 => by show B.K < B.K ♯ 1; rw [nadd_one]; exact Order.lt_succ _
  | n + 1 => lt_pow (tow_K n)
theorem tow_pos {n : ℕ} : st 0 0 < st (tow B n) 0 := st_lt.2 (Or.inl (B.rg.limit.pos.trans (tow_K B n)))
theorem th_pos : st 0 0 < st B.th 0 := st_lt.2 (Or.inl (B.rg.limit.pos.trans B.K_th))
theorem tow_mem {s : Stg} {η : Ordinal.{0}} (hs : st 0 0 < s) : ∀ n, tow B n ∈ H N B.K s (Iio η)
  | 0 => h_add h_K (h_one B.rg (fun _ => B.nx) (comp_Iio η) hs)
  | n + 1 => h_pow (tow_mem hs n) (tow_K B n)
/-- The towers are cofinal in `ε_{K+1}`. -/
theorem tow_cof {b : Ordinal.{0}} (hb : b < B.th) : ∃ n, b < tow B n := by
  by_contra h; push_neg at h
  set μ := ⨆ n, tow B n with hμ
  have h1 : ∀ n, tow B n ≤ μ := Ordinal.le_iSup _
  have h2 : ω ^ μ ≤ μ := by
    rw [hμ, (isNormal_opow one_lt_omega0).map_iSup]
    exact Ordinal.iSup_le fun n => h1 (n + 1)
  have h3 : ω ^ μ = μ := le_antisymm h2 (right_le_opow _ one_lt_omega0)
  have hK : B.K < μ := by
    refine lt_of_lt_of_le ?_ (h1 0); show B.K < B.K ♯ 1; rw [nadd_one]; exact Order.lt_succ _
  -- `μ` is an epsilon number above `K = ε_K`
  have h4 : μ ∈ Set.range (veblen 1) := by
    have e : veblen 1 = deriv (veblen 0) := by rw [← veblen_succ, Ordinal.succ_zero]
    rw [e]
    obtain ⟨a, ha⟩ := ((isNormal_veblen 0).fp_iff_deriv).1 (show veblen 0 μ = μ by rw [veblen_zero_apply]; exact h3)
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := h4
  have h5 : B.K < a := by
    by_contra h5
    have := (veblen_right_strictMono 1).monotone (not_lt.1 h5)
    have h6 : veblen 1 B.K ≤ B.K := by
      have := ((isNormal_veblen 1).2 _ B.rg.limit B.K).2 fun x hx => (B.rg.veb 1 B.rg.sc.one_lt x hx).le
      exact this
    rw [ha] at this; exact absurd hK (not_lt.2 (this.trans h6))
  have h7 : B.th ≤ μ := by rw [← ha]; exact (veblen_right_strictMono 1).monotone (Order.succ_le_of_lt h5)
  exact absurd (hb.trans_le h7) (not_lt.2 (Ordinal.iSup_le h))
/-- `ψ_Ω(ω_n(K+1))`. -/
def pOm (n : ℕ) : Ordinal.{0} := psi N B.K Om1 (fun _ => .nil) (tow B n)
theorem code0 : code N B.K (fun _ => (.nil : Deg)) = 0 := code_nil
theorem om_reg : RegK B.K Om1 := ⟨rg_nxt 0, (B.nx B.rg.limit.pos).le⟩
theorem pOm_lt (n : ℕ) : pOm B n < Om1 :=
  psi_lt ((rg_nxt 0).pos1.mono fun κ _ _ i _ _ => Mh.nil) (h_nxt h_zero B.rg.limit.pos) (tow_mem B (tow_pos B) n) fun c ⟨_, _, _, h⟩ => absurd h id
theorem pOm_limO (n : ℕ) : pOm B n < limO B :=
  limO_cl B _ (h_psi (h_nxt h_zero B.rg.limit.pos) (tow_mem B (th_pos B) n) (om_reg B) (fun c ⟨_, _, _, h⟩ => absurd h id) adm_nil
    (st_lt.2 (Or.inl (tow_lt B n)))) (pOm_lt B n)
theorem pOm_mono {m n : ℕ} (h : m ≤ n) : pOm B m ≤ pOm B n := by
  have c := psi_cand (pOm_lt B n)
  have hs : st (tow B m) (code N B.K fun _ => (.nil : Deg)) ≤ st (tow B n) (code N B.K fun _ => (.nil : Deg)) := by rw [code0]; exact st0_le (tow_mono B h)
  exact psi_le_cand ⟨c.lt, fun _ _ _ => Mh.nil, fun _ _ _ _ h => absurd h id, fun _ _ _ _ h => absurd h id, fun x hx => c.cl x (H_mono hs subset_rfl hx),
    h_nxt h_zero B.rg.limit.pos, tow_mem B (tow_pos B) m⟩
/-- **`ψ_Ω(ε_{K+1}) = sup_n ψ_Ω(ω_n(K+1))`.** -/
theorem limO_eq : limO B = ⨆ n, pOm B n := by
  refine le_antisymm (csInf_le' ?_) (Ordinal.iSup_le fun n => (pOm_limO B n).le)
  intro x hx hxΩ
  suffices h : ∃ n, x ∈ H N B.K (st (tow B n) 0) (Iio (pOm B n)) by
    obtain ⟨n, h⟩ := h
    exact ((psi_cand (pOm_lt B n)).cl x (by rw [code0]; exact h) hxΩ).trans_le (Ordinal.le_iSup (pOm B) n)
  have up : ∀ {m n : ℕ} {y}, m ≤ n → y ∈ H N B.K (st (tow B m) 0) (Iio (pOm B m)) → y ∈ H N B.K (st (tow B n) 0) (Iio (pOm B n)) := fun h hy =>
    H_mono (st0_le (tow_mono B h)) (Iio_subset_Iio (pOm_mono B h)) hy
  let P : Ordinal.{0} → Prop := fun x => ∃ n, x ∈ H N B.K (st (tow B n) 0) (Iio (pOm B n))
  have two : ∀ {y z}, P y → P z → ∃ n, y ∈ H N B.K (st (tow B n) 0) (Iio (pOm B n)) ∧ z ∈ H N B.K (st (tow B n) 0) (Iio (pOm B n)) := by
    rintro y z ⟨m, h1⟩ ⟨n, h2⟩; exact ⟨max m n, up (le_max_left _ _) h1, up (le_max_right _ _) h2⟩
  refine H_ind (P := P) hx (fun y hy => ?_) ⟨0, h_zero⟩ ⟨0, h_K⟩ (fun y z h1 h2 => ?_) (fun y ⟨n, h⟩ hy => ⟨n, h_pow h hy⟩)
    (fun y ⟨n, h⟩ h1 => ⟨n, h_nxt h h1⟩) fun π b ν _ _ _ h1 h2 h3 h4 h5 h6 => ?_
  · obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 (show y < _ from hy); exact ⟨n, H_sub _ _ hn⟩
  · obtain ⟨n, h1, h2⟩ := two h1 h2; exact ⟨n, h_add h1 h2⟩
  · have hb : b < B.th := by
      rcases st_lt.1 h6 with h | ⟨_, h⟩
      · exact h
      · exact absurd h (Ordinal.not_lt_zero _)
    obtain ⟨n1, g1⟩ := tow_cof B hb
    obtain ⟨n2, g2, g3⟩ := two h1 h2
    obtain ⟨n3, g4⟩ : ∃ n, ∀ c ∈ cfs N ν, c ∈ H N B.K (st (tow B n) 0) (Iio (pOm B n)) := by
      have hf := cfs_fin (N := N) ν
      clear h5 h6
      revert h4
      generalize cfs N ν = S at hf ⊢
      induction S, hf using Set.Finite.induction_on with
      | empty => exact fun _ => ⟨0, fun c h => absurd h id⟩
      | @insert c S _ _ ih =>
        intro h
        obtain ⟨m, hm⟩ := ih fun c hc => h c (Or.inr hc)
        obtain ⟨n, hn⟩ := h c (Or.inl rfl)
        refine ⟨max m n, ?_⟩
        rintro d (rfl | hd)
        exacts [up (le_max_right _ _) hn, up (le_max_left _ _) (hm d hd)]
    let n := max n1 (max n2 n3)
    have m2 : n2 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have m3 : n3 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨n, h_psi (up m2 g2) (up m2 g3) h3 (fun c hc => up m3 (g4 c hc)) h5 (st_lt.2 (Or.inl (g1.trans_le (tow_mono B (le_max_left _ _)))))⟩
theorem limO_lt : limO B < Om1 := by
  rw [limO_eq]
  obtain ⟨b, hb, h⟩ := (rg_nxt 0).sup (ι := ℕ) ((mk_le_aleph0).trans_lt ((le_max_right _ _).trans_lt ((rg_nxt 0).card_lt (rg_nxt 0).limit.pos))) (pOm B) (pOm_lt B)
  exact (Ordinal.iSup_le fun n => (h n).le).trans_lt hb
end
end Own

/-! ## The bound -/
section
open Ordinal Set Own
/-- **Upper bound, order by order.** -/
theorem upper_boundN {N : ℕ} (B : Big N) {o : Ordinal.{0}} (ho : o ∈ OTypes (ProvesTI N)) : o < limO B := by
  letI : BB := ⟨N, B⟩
  obtain ⟨φ, hp, hw, ho⟩ := ho
  have h : ON.Prv {Sn.mk (.bex 0 ((thR φ).ren fun _ => 0) : G 1) ![0]} := by
    by_contra h
    obtain ⟨M, E, c, H, HN, h1⟩ := exists_modelN h
    exact h1 (H.ranking φ (hp M E (H.modelN (le_trans (by omega) B.h3) HN)))
  obtain ⟨δ, hδ, hm, X, hX, hs⟩ := ON.read_off (thR φ) (d0_thR φ) h
  have h1 : o < v δ := (thR_real hs hw ho).trans_lt hX
  refine h1.trans (limO_cl B _ (H_mono le_rfl (empty_subset _) hm) ?_)
  have := v_lt.2 hδ
  rwa [show v ON.Om3.o = Om1 from v_om B] at this
/-- **`|KP + Π_N-reflection| ≤ ψ_Ω(ε_{K+1})` for the functions of `Definition.Psi`, for every `N ≥ 3`** and every `K` with `Pos (N-1) K univ`. -/
theorem PTO_le_limO {N : ℕ} (B : Big N) : PTO N ≤ limO B := csSup_le' fun o ho => (upper_boundN B ho).le
/-- The same with everything written out. -/
theorem PTO_le_own {N : ℕ} (hN : 3 ≤ N) {K : Ordinal.{0}} (hK : Pos (N - 1) K univ) : PTO N ≤ ⨆ n, pOm (⟨K, hN, hK⟩ : Big N) n :=
  (PTO_le_limO ⟨K, hN, hK⟩).trans (limO_eq _).le
end
end ROCF
