import ReflectionOCF.Properties.Arithmetic

/-! # Structure of the hulls: summands, inversion, cardinalities, interpolation -/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {N : ℕ} {K : Ordinal.{0}}

/-! ## `K` -/
theorem K_rg (h3 : 3 ≤ N) (hK : Pos (N - 1) K univ) : Rg K := by
  obtain ⟨n, hn⟩ : ∃ n, N - 1 = n + 1 := ⟨N - 2, by omega⟩
  rw [hn] at hK; exact hK.rg
theorem nxt_K (h3 : 3 ≤ N) (hK : Pos (N - 1) K univ) {x : Ordinal.{0}} (hx : x < K) : nxt x < K := by
  obtain ⟨n, hn⟩ : ∃ n, N - 1 = n + 1 + 1 := ⟨N - 3, by omega⟩
  rw [hn] at hK
  have h1 : Pos 1 K univ := hK.le (by omega)
  obtain ⟨κ, h4, h5, h6⟩ := (hK.inter1 (by omega) h1).ex hx
  exact (nxt_le h4.2.rg h5).trans_lt h6

/-! ## Values of `ψ` -/
/-- Values are additively closed. -/
theorem np_ap {p : Ordinal.{0}} (h0 : 0 < p) (h : NP p) : ∃ e : Ordinal.{0}, p = ω ^ e := by
  obtain ⟨e, y, h2, h3⟩ := pc_ex h0.ne'
  exact ⟨e, (h2 ▸ le_self_nadd).lt_or_eq.elim (fun h4 => absurd h2 (h _ h4 _ h3).ne') Eq.symm⟩
theorem psi_np {π a : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK K π) : 0 < psi N K π ν a ∧ NP (psi N K π ν a) := by
  rcases (psi_le (N := N) (K := K) π ν a).lt_or_eq with h | h
  · have c := psi_cand h
    exact ⟨c.cl 0 h_zero hπ.1.limit.pos, fun x hx y hy => c.cl _ (h_add (H_sub _ _ hx) (H_sub _ _ hy)) (hπ.1.nadd (hx.trans h) (hy.trans h))⟩
  · rw [h]; exact ⟨hπ.1.limit.pos, hπ.1.sc.add⟩
theorem psi_ap {π a : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK K π) : ∃ e : Ordinal.{0}, psi N K π ν a = ω ^ e := np_ap (psi_np hπ).1 (psi_np hπ).2
theorem psi_pc {π a p : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK K π) (h : Pc (psi N K π ν a) p) : p = psi N K π ν a := by
  obtain ⟨e, he⟩ := psi_ap (N := N) (K := K) (a := a) (ν := ν) hπ; rw [he] at h ⊢; exact pc_pow h
theorem lt_pow {x : Ordinal.{0}} (h : K < x) : K < ω ^ x := h.trans_le (right_le_opow _ one_lt_omega0)
theorem psi_nxt {π a y : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK K π) (h : psi N K π ν a < π) (hy : y < psi N K π ν a) : nxt y ≠ psi N K π ν a := by
  intro e
  have := (psi_cand h).cl _ (h_nxt (H_sub _ _ hy) ((hy.trans h).trans_le hπ.2)) (by rw [e]; exact h)
  rw [e] at this; exact lt_irrefl _ this
theorem psi_crd {π a : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK K π) (h : psi N K π ν a < π) :
    crd (psi N K π ν a) = psi N K π ν a ∨ π = nxt (psi N K π ν a) := by
  rcases (crd_le (psi N K π ν a)).eq_or_lt with h1 | h1
  · exact Or.inl h1
  refine Or.inr (le_antisymm ?_ (nxt_le hπ.1 h))
  by_contra h2
  have := (psi_cand h).cl _ (h_nxt (H_sub _ _ h1) ((h1.trans h).trans_le hπ.2)) (by rw [nxt_crd]; exact not_le.1 h2)
  rw [nxt_crd] at this; exact absurd this (lt_nxt _).not_lt

/-! ## Summands -/
def Comp (X : Set Ordinal.{0}) : Set Ordinal.{0} := {p | ∃ x ∈ X, Pc x p}
theorem comp_Iio (η : Ordinal.{0}) : Comp (Iio η) ⊆ Iio η := by rintro p ⟨x, hx, h⟩; exact (pc_le h).trans_lt hx
theorem comp_mono {X Y : Set Ordinal.{0}} (h : X ⊆ Y) : Comp X ⊆ Comp Y := by rintro p ⟨x, hx, h1⟩; exact ⟨x, h hx, h1⟩
theorem pc_pc {x p q : Ordinal.{0}} (h : Pc x p) (h' : Pc p q) : Pc x q := by obtain ⟨e, rfl, _⟩ := id h; rwa [pc_pow h']
theorem comp_comp (X : Set Ordinal.{0}) : Comp (Comp X) ⊆ Comp X := by rintro p ⟨q, ⟨x, hx, h⟩, h'⟩; exact ⟨x, hx, pc_pc h h'⟩
theorem SC.pc {p q : Ordinal.{0}} (h : SC p) (h' : Pc p q) : q = p := by rw [← h.eq] at h' ⊢; exact pc_pow h'
variable {s t : Stg} {X : Set Ordinal.{0}} {x y : Ordinal.{0}}
/-- Induction on hulls with membership of all arguments. -/
theorem H_ind2 {P : Ordinal.{0} → Prop} (hx : x ∈ H N K s X) (base : ∀ x ∈ X, P x) (zero : P 0) (hK : P K)
    (add : ∀ x y, x ∈ H N K s X → y ∈ H N K s X → P x → P y → P (x ♯ y)) (pow : ∀ x, x ∈ H N K s X → P x → K < x → P (ω ^ x))
    (hn : ∀ x, x ∈ H N K s X → P x → x < K → P (nxt x))
    (psi : ∀ π b ν, π ∈ H N K s X → b ∈ H N K s X → (∀ c ∈ cfs N ν, c ∈ H N K s X) → P π → P b → RegK K π → (∀ c ∈ cfs N ν, P c) → AdmK N K π ν b →
      st b (code N K ν) < s → P (psi N K π ν b)) : P x := by
  refine (H_ind (P := fun x => x ∈ H N K s X ∧ P x) hx (fun x h => ⟨H_sub _ _ h, base x h⟩) ⟨h_zero, zero⟩ ⟨h_K, hK⟩
    (fun x y h h' => ⟨h_add h.1 h'.1, add x y h.1 h'.1 h.2 h'.2⟩) (fun x h hx => ⟨h_pow h.1 hx, pow x h.1 h.2 hx⟩)
    (fun x h h1 => ⟨h_nxt h.1 h1, hn x h.1 h.2 h1⟩)
    fun π b ν h1 h2 h3 h4 h5 h6 h7 h8 h9 => ⟨h_psi h1 h2 h6 h3 h8 h9, psi π b ν h1 h2 h3 h4.2 h5.2 h6 (fun c hc => (h7 c hc).2) h8 h9⟩).2
/-- **Hulls of sets closed under summands are closed under summands.** -/
theorem H_comp (hK : SC K) (hX : Comp X ⊆ X) (hx : x ∈ H N K s X) : ∀ p, Pc x p → p ∈ H N K s X := by
  refine H_ind2 (P := fun x => ∀ p, Pc x p → p ∈ H N K s X) hx (fun x hx p hp => H_sub _ _ (hX ⟨x, hx, hp⟩)) (fun p hp => absurd hp pc_zero)
    (fun p hp => hK.pc hp ▸ h_K) (fun x y _ _ h1 h2 p hp => (pc_add.1 hp).elim (h1 p) (h2 p)) (fun x h _ hx p hp => pc_pow hp ▸ h_pow h hx)
    (fun x h _ h1 p hp => (rg_nxt x).sc.pc hp ▸ h_nxt h h1)
    fun π b ν h1 h2 h3 _ _ h4 _ h5 h6 p hp => psi_pc h4 hp ▸ h_psi h1 h2 h4 h3 h5 h6
theorem H_of_comp (hx : ∀ p, Pc x p → p ∈ H N K s X) : x ∈ H N K s X := pc_ind h_zero (fun _ _ => h_add) x hx
theorem H_add_iff (hK : SC K) (hX : Comp X ⊆ X) : x ♯ y ∈ H N K s X ↔ x ∈ H N K s X ∧ y ∈ H N K s X :=
  ⟨fun h => ⟨H_of_comp fun p hp => H_comp hK hX h p (pc_add.2 (Or.inl hp)), H_of_comp fun p hp => H_comp hK hX h p (pc_add.2 (Or.inr hp))⟩, fun h => h_add h.1 h.2⟩

/-! ## Inversion -/
/-- Exponents above `K`. -/
theorem H_pow (hK : Rg K) (hK' : ∀ x < K, nxt x < K) {η a : Ordinal.{0}} (ha : K < a) (h : ω ^ a ∈ H N K s (Iio η)) : a ∈ H N K s (Iio η) := by
  have key : ∀ x ∈ H N K s (Iio η), x = ω ^ a → a ∈ H N K s (Iio η) := by
    intro x hx
    refine H_ind2 (P := fun x => x = ω ^ a → a ∈ H N K s (Iio η)) hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun x hx e => H_sub _ _ (((right_le_opow a one_lt_omega0).trans_eq e.symm).trans_lt hx)
    · exact fun e => absurd e.symm (opow_pos _ omega0_pos).ne'
    · exact fun e => absurd e (lt_pow ha).ne
    · exact fun x y _ _ i1 i2 e => (add_pow e).elim i1 i2
    · exact fun x hx _ _ e => (opow_right_inj one_lt_omega0).1 e ▸ hx
    · exact fun x _ _ hx e => absurd e ((hK' x hx).trans (lt_pow ha)).ne
    · exact fun π b ν _ _ _ _ _ h _ _ _ e => absurd e (((psi_le _ _ _).trans h.2).trans_lt (lt_pow ha)).ne
  exact key _ h rfl
/-- **Arguments of collapses**: a collapse in a hull is a generator or has its arguments in the hull, at a smaller stage. -/
theorem psi_inv (hK : SC K) {π a : Ordinal.{0}} {ν : ℕ → Deg} (hπ : RegK K π) (hν : AdmK N K π ν a) (h : psi N K π ν a < π) (hx : psi N K π ν a ∈ H N K s X) :
    psi N K π ν a ∈ X ∨ π ∈ H N K s X ∧ a ∈ H N K s X ∧ (∀ c ∈ cfs N ν, c ∈ H N K s X) ∧ st a (code N K ν) < s := by
  obtain ⟨e0, he0⟩ := psi_ap (N := N) (K := K) (a := a) (ν := ν) hπ
  have main : ∀ x ∈ H N K s X, x = psi N K π ν a → psi N K π ν a ∈ X ∨ π ∈ H N K s X ∧ a ∈ H N K s X ∧ (∀ c ∈ cfs N ν, c ∈ H N K s X) ∧ st a (code N K ν) < s := by
    intro x hx
    refine H_ind2 (P := fun x => x = psi N K π ν a → _) hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun x hx e => Or.inl (e ▸ hx)
    · exact fun e => absurd e.symm (psi_np hπ).1.ne'
    · exact fun e => absurd e (h.trans_le hπ.2).ne'
    · exact fun x y _ _ i1 i2 e => (add_pow (e.trans he0)).elim (fun h => i1 (h.trans he0.symm)) fun h => i2 (h.trans he0.symm)
    · exact fun x _ _ hx e => absurd e ((h.trans_le hπ.2).trans (lt_pow hx)).ne'
    · exact fun x _ _ hx e => absurd e (psi_nxt hπ h (e ▸ lt_nxt x))
    · intro π' b μ h1 h2 h3 i1 _ h4 _ h5 h6 e
      rcases (psi_le (N := N) (K := K) π' μ b).lt_or_eq with h7 | h7
      · obtain ⟨rfl, rfl, h8⟩ := psi_inj h4 hπ h5 hν h7 h e
        rw [code_congr h8] at h6; rw [cfs_congr h8] at h3
        exact Or.inr ⟨h1, h2, h3, h6⟩
      · exact i1 (h7.symm.trans e)
  exact main _ hx rfl

/-! ## Cardinalities -/
/-- **`|x|` is in the hull of `x`** if `x` is above the parameters; and `|a|` is in the hull of `|a|⁺`. -/
theorem H_crd (hK : Rg K) (hK' : ∀ x < K, nxt x < K) {π : Ordinal.{0}} (hπ : Rg π) {Θ : Set Ordinal.{0}} (hΘ : Θ ⊆ Iio π) (hx : x ∈ H N K s Θ) :
    (π ≤ x → crd x ∈ H N K s Θ) ∧ ∀ a, π ≤ a → a < K → x = nxt a → crd a ∈ H N K s Θ := by
  have mx : ∀ {x y : Ordinal.{0}}, (π ≤ x → crd x ∈ H N K s Θ) → (π ≤ y → crd y ∈ H N K s Θ) → π ≤ max x y → crd (max x y) ∈ H N K s Θ := by
    intro x y h1 h2 h3
    rcases max_choice x y with h | h
    · rw [h] at h3 ⊢; exact h1 h3
    · rw [h] at h3 ⊢; exact h2 h3
  have up : ∀ {z m : Ordinal.{0}}, π ≤ z → crd z = crd m → π ≤ m := fun h e => (hπ.le_crd h).trans (e ▸ crd_le _)
  refine H_ind2 (P := fun x => (π ≤ x → crd x ∈ H N K s Θ) ∧ ∀ a, π ≤ a → a < K → x = nxt a → crd a ∈ H N K s Θ) hx ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x hx => ⟨fun h => absurd (hΘ hx) (not_lt.2 h), fun a h _ e => absurd (h.trans_lt (e ▸ lt_nxt a : a < x)) (not_lt.2 (le_of_lt (hΘ hx)))⟩
  · exact ⟨fun h => absurd hπ.limit.pos (not_lt.2 h), fun a _ _ e => absurd (e ▸ lt_nxt a : a < 0) (Ordinal.not_lt_zero _)⟩
  · exact ⟨fun _ => by rw [hK.crd]; exact h_K, fun a _ h e => absurd e (hK' a h).ne'⟩
  · intro x y _ _ i1 i2
    refine ⟨fun h => ?_, fun a h1 h2 e => ((rg_nxt a).sc.of_add e).elim (i1.2 a h1 h2) (i2.2 a h1 h2)⟩
    have e := crd_add hπ h
    rw [e]; exact mx i1.1 i2.1 (up h e)
  · intro x _ i _
    refine ⟨fun h => ?_, fun a h1 h2 e => i.2 a h1 h2 ((rg_nxt a).sc.of_pow e)⟩
    have e := crd_pow hπ h
    rw [e]; exact i.1 (up h e)
  · intro x hx i h
    refine ⟨fun _ => by rw [crd_nxt]; exact h_nxt hx h, fun a h1 h2 e => ?_⟩
    have e1 := nxt_inj hπ h1 e.symm
    rw [e1]; exact i.1 (up h1 e1)
  · intro π' b ν h1 h2 h3 i1 _ h4 _ h5 h6
    rcases (psi_le (N := N) (K := K) π' ν b).lt_or_eq with h7 | h7
    · refine ⟨fun h => ?_, fun a h8 h9 e => absurd e.symm (psi_nxt h4 h7 (e ▸ lt_nxt a))⟩
      rcases psi_crd h4 h7 with h8 | h8
      · rw [h8]; exact h_psi h1 h2 h4 h3 h5 h6
      · exact i1.2 _ h (h7.trans_le h4.2) h8
    · rw [h7]; exact i1

/-! ## Interpolation -/
/-- **Interpolation**: an element of `H_s(Θ)` which is in `H_t(π)` is in `H_t(H_s(Θ) ∩ π)`. -/
theorem H_interp (hK : Rg K) (hK' : ∀ x < K, nxt x < K) {π : Ordinal.{0}} (hπ : Rg π) {Θ : Set Ordinal.{0}} (hΘ : Θ ⊆ Iio π) (hx : x ∈ H N K s Θ) :
    x ∈ H N K t (Iio π) → x ∈ H N K t (H N K s Θ ∩ Iio π) := by
  have hZ : H N K s Θ ∩ Iio π ⊆ Iio π := inter_subset_right
  have ks := hK.sc
  have ci := comp_Iio π
  have up : ∀ {z m : Ordinal.{0}}, π ≤ z → crd z = crd m → π ≤ m := fun h e => (hπ.le_crd h).trans (e ▸ crd_le _)
  let P : Ordinal.{0} → Prop := fun x => (x ∈ H N K t (Iio π) → x ∈ H N K t (H N K s Θ ∩ Iio π)) ∧
    (π ≤ x → crd x ∈ H N K t (Iio π) → crd x ∈ H N K t (H N K s Θ ∩ Iio π))
  have mx : ∀ {x y : Ordinal.{0}}, P x → P y → π ≤ max x y → crd (max x y) ∈ H N K t (Iio π) → crd (max x y) ∈ H N K t (H N K s Θ ∩ Iio π) := by
    intro x y h1 h2 h3
    rcases max_choice x y with h | h
    · rw [h] at h3 ⊢; exact h1.2 h3
    · rw [h] at h3 ⊢; exact h2.2 h3
  refine (H_ind2 (P := P) hx ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  · exact fun x hx => ⟨fun _ => H_sub _ _ ⟨H_sub _ _ hx, hΘ hx⟩, fun h => absurd (hΘ hx) (not_lt.2 h)⟩
  · exact ⟨fun _ => h_zero, fun h => absurd hπ.limit.pos (not_lt.2 h)⟩
  · exact ⟨fun _ => h_K, fun _ _ => by rw [hK.crd]; exact h_K⟩
  · intro x y _ _ i1 i2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := (H_add_iff ks ci).1 h; exact h_add (i1.1 h1) (i2.1 h2)
    · have e := crd_add hπ h
      rw [e]; exact mx i1 i2 (up h e)
  · intro x _ i hxK
    refine ⟨fun h => h_pow (i.1 (H_pow hK hK' hxK h)) hxK, fun h => ?_⟩
    have e := crd_pow hπ h
    rw [e]; exact i.2 (up h e)
  · intro x hx i hxK
    have key : nxt x ∈ H N K t (Iio π) → nxt x ∈ H N K t (H N K s Θ ∩ Iio π) := by
      intro h
      rcases lt_or_ge x π with h1 | h1
      · exact h_nxt (H_sub _ _ ⟨hx, h1⟩) hxK
      · rw [← nxt_crd]
        exact h_nxt (i.2 h1 ((H_crd hK hK' hπ subset_rfl h).2 x h1 hxK rfl)) ((crd_le x).trans_lt hxK)
    exact ⟨key, fun _ => by rw [crd_nxt]; exact key⟩
  · intro π' b ν h1 h2 h3 i1 i2 h4 i3 h5 h6
    rcases (psi_le (N := N) (K := K) π' ν b).lt_or_eq with h7 | h7
    · have key : psi N K π' ν b ∈ H N K t (Iio π) → psi N K π' ν b ∈ H N K t (H N K s Θ ∩ Iio π) := by
        intro h
        rcases lt_or_ge (psi N K π' ν b) π with h8 | h8
        · exact H_sub _ _ ⟨h_psi h1 h2 h4 h3 h5 h6, h8⟩
        · rcases psi_inv ks h4 h5 h7 h with h9 | ⟨g1, g2, g3, g4⟩
          · exact absurd h9 (not_lt.2 h8)
          · exact h_psi (i1.1 g1) (i2.1 g2) h4 (fun c hc => (i3 c hc).1 (g3 c hc)) h5 g4
      refine ⟨key, fun h8 h => ?_⟩
      rcases psi_crd h4 h7 with h9 | h9
      · rw [h9] at h ⊢; exact key h
      · have hc : crd (psi N K π' ν b) < K := (crd_le _).trans_lt (h7.trans_le h4.2)
        have g1 : π' ∈ H N K t (Iio π) := by have := h_nxt h hc; rwa [nxt_crd, ← h9] at this
        exact (H_crd hK hK' hπ hZ (i1.1 g1)).2 _ h8 (h7.trans_le h4.2) h9
    · rw [h7]; exact i1
end ROCF.Own
