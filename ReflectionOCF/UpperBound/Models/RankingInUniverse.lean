import ReflectionOCF.UpperBound.Models.Ranking

/-! # Rankings of provably well-founded relations, and their meaning in the universe of sets -/
namespace ROCF
open G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem rl_iff {M : Type*} {E : M → M → Prop} (h : Ex E) (φ : Fml 2) {a y x : M} (hy : E y a) (hx : E x a) :
    Rl E φ a y x ↔ Fml.Sat (inn E a) φ ![⟨y, hy⟩, ⟨x, hx⟩] := by
  rw [← s_rla h, Rl]
  have : (![y, x, a] : Fin 3 → M) = Fin.snoc (fun i => ((![⟨y, hy⟩, ⟨x, hx⟩] : Fin 2 → {y // E y a}) i).1) a := by
    funext i
    refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
    rw [Subsingleton.elim i 0]; rfl
  rw [this]

theorem InP.mono {M : Type*} {E : M → M → Prop} {g g' x v : M} (h : InP E g x v) (h' : ∀ p, E p g → E p g') : InP E g' x v := by
  obtain ⟨p, hp, h1⟩ := h; exact ⟨p, h' p hp, h1⟩

namespace KPc
variable {M : Type} {E : M → M → Prop} {c : M} (H : KPc M E c)
include H

/-- Good sets in a transitive set can be united. -/
theorem amal (φ : Fml 2) {A z : M} (hA : E A c) (hz : E z c) (ht : ∀ x, E x z → ∀ y, E y x → E y z) :
    ∃ g, E g c ∧ (∀ p, E p g → E p z) ∧ Good E (Rl E φ A) A g ∧
      ∀ b, E b z → Good E (Rl E φ A) A b → ∀ x v, InP E b x v → InP E g x v := by
  have hE : Ex E := H.ext
  obtain ⟨g, hg, h⟩ := H.Sepc (k := 1) (.bex 1 (.and ((goodG φ).ren ![0, 3]) (.mem 1 0))) ⟨d0_ren _ _ (d0_good φ), trivial⟩ z ![A] hz
    (fun i => by rw [Subsingleton.elim i 0]; exact hA)
  have h : ∀ p, E p g ↔ E p z ∧ ∃ b, E b z ∧ Good E (Rl E φ A) A b ∧ E p b := fun p => by
    rw [h p]; simp only [sat_bex, sat_and, s_good hE, sat_mem]; exact Iff.rfl
  refine ⟨g, hg, fun p hp => ((h p).1 hp).1, ?_, ?_⟩
  · intro p hp x v hpr y hy hR
    obtain ⟨_, b, hb, hgb, hpb⟩ := (h p).1 hp
    obtain ⟨v', hv', hi⟩ := hgb p hpb x v hpr y hy hR
    exact ⟨v', hv', hi.mono fun q hq => (h q).2 ⟨ht b hb q hq, b, hb, hgb, hq⟩⟩
  · intro b hb hgb x v hi
    exact hi.mono fun q hq => (h q).2 ⟨ht b hb q hq, b, hb, hgb, hq⟩

/-- **A provably well-founded relation has a ranking in `c`.** -/
theorem ranking (φ : Fml 2) (hT : ModelTI E φ) : SatG E (.bex 0 ((thR φ).ren fun _ => 0) : G 1) fun _ => c := by
  have hE : Ex E := H.ext
  obtain ⟨A, hAc, hHF, hAh, z0, hz0, hcst⟩ := H.hf
  have hT := hT A hHF
  let R := Rl E φ A
  -- the elements without ranking
  obtain ⟨s, hs⟩ := H.Sep (k := 1) (.neg (.bex 2 (.and ((goodG φ).ren ![0, 2]) (exV 0 1)))) ⟨d0_ren _ _ (d0_good φ), d0_exV _ _⟩ A ![c]
  have hs : ∀ x, E x s ↔ E x A ∧ ¬ ∃ g, E g c ∧ Good E R A g ∧ ∃ v, InP E g x v := fun x => by
    rw [hs x]; simp only [sat_neg, sat_bex, sat_and, s_good hE, s_exV hE]; exact Iff.rfl
  have all : ∀ x, E x A → ∃ g, E g c ∧ Good E R A g ∧ ∃ v, InP E g x v := by
    by_contra h0
    push_neg at h0
    obtain ⟨x0, hx0, h0⟩ := h0
    obtain ⟨m, hm, hmin⟩ := hT s ⟨x0, (hs x0).2 ⟨hx0, by push_neg; exact h0⟩⟩ fun y hy => ((hs y).1 hy).1
    obtain ⟨m, hmA⟩ := m
    refine ((hs m).1 hm).2 ?_
    have hmc := H.chC.tr A hAc m hmA
    have hlo : ∀ y, E y A → R y m → ∃ g, E g c ∧ Good E R A g ∧ ∃ v, InP E g y v := by
      intro y hy hR
      by_contra h1
      exact hmin ⟨y, hy⟩ ((hs y).2 ⟨hy, h1⟩) ((rl_iff hE φ hy hmA).1 hR)
    -- collect the rankings of the predecessors of `m`
    obtain ⟨z, hz, ht, hv, h1⟩ := H.Refl2 (k := 2) (.imp (.and (.mem 1 2) ((rla φ).ren ![1, 3, 2])) (.and ((goodG φ).ren ![0, 2]) (exV 0 1)))
      ⟨⟨trivial, d0_ren _ _ (d0_rla φ)⟩, d0_ren _ _ (d0_good φ), d0_exV _ _⟩ ![A, m]
      (fun i => by refine Fin.cases hAc (fun i => ?_) i; rw [Subsingleton.elim i 0]; exact hmc) (by
        intro y _
        have hR : ∀ g : M, (Fin.cons g (Fin.cons y ![A, m] : Fin 3 → M) : Fin 4 → M) ∘ ![1, 3, 2] = ![y, m, A] := by
          intro g; funext i
          refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
          rw [Subsingleton.elim i 0]; rfl
        by_cases hy : E y A ∧ R y m
        · obtain ⟨g, hg, h2, h3⟩ := hlo y hy.1 hy.2
          refine ⟨g, hg, ?_⟩
          rw [sat_imp, sat_and, sat_and, s_good hE, s_exV hE]; exact fun _ => ⟨h2, h3⟩
        · refine ⟨A, hAc, ?_⟩
          rw [sat_imp, sat_and, sat_ren, hR]; exact fun h => absurd h hy)
    have hAz : E A z := hv 0
    have hmz : E m z := hv 1
    have h1 : ∀ y, E y A → R y m → ∃ g, E g z ∧ Good E R A g ∧ ∃ v, InP E g y v := by
      intro y hy hR
      obtain ⟨g, hg, h2⟩ := h1 y (ht A hAz y hy)
      have hR' : (Fin.cons g (Fin.cons y ![A, m] : Fin 3 → M) : Fin 4 → M) ∘ ![1, 3, 2] = ![y, m, A] := by
        funext i
        refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
        rw [Subsingleton.elim i 0]; rfl
      rw [sat_imp, sat_and, sat_and, s_good hE, s_exV hE, sat_ren, hR'] at h2
      exact ⟨g, hg, h2 ⟨hy, hR⟩⟩
    obtain ⟨g1, hg1, hg1z, hgood, ham⟩ := H.amal φ hAc hz ht
    -- the rank of `m`
    obtain ⟨w, hw, hwv⟩ := H.Sepc (k := 3) (.bex 2 (.and ((rla φ).ren ![0, 4, 3]) (inG 5 0 1))) ⟨d0_ren _ _ (d0_rla φ), d0_inG _ _ _⟩ z ![A, m, g1] hz
      (fun i => by
        refine Fin.cases hAc (fun i => Fin.cases hmc (fun i => ?_) i) i
        rw [Subsingleton.elim i 0]; exact hg1)
    have hwv : ∀ v, E v w ↔ E v z ∧ ∃ y, E y A ∧ R y m ∧ InP E g1 y v := fun v => by
      rw [hwv v]
      simp only [sat_bex, sat_and, s_in hE, sat_ren]
      refine and_congr Iff.rfl (exists_congr fun y => and_congr Iff.rfl (and_congr ?_ Iff.rfl))
      have : (Fin.cons y (Fin.cons v (Fin.cons z ![A, m, g1] : Fin 4 → M) : Fin 5 → M) : Fin 6 → M) ∘ ![0, 4, 3] = ![y, m, A] := by
        funext i
        refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => ?_) i) i
        rw [Subsingleton.elim i 0]; rfl
      rw [this]; exact Iff.rfl
    obtain ⟨q, hq, hqr⟩ := H.chC.pair hmc hw
    obtain ⟨g2, hg2, hg2u⟩ := H.chC.adj hg1 hq
    have mon : ∀ {a b}, InP E g1 a b → InP E g2 a b := fun h => h.mono fun p hp => (hg2u p).2 (Or.inl hp)
    refine ⟨g2, hg2, fun p hp x v hpr y hy hR => ?_, w, q, (hg2u q).2 (Or.inr rfl), hqr⟩
    rcases (hg2u p).1 hp with hp | rfl
    · obtain ⟨v', hv', hi⟩ := hgood p hp x v hpr y hy hR
      exact ⟨v', hv', mon hi⟩
    · obtain ⟨rfl, rfl⟩ := hqr.inj hpr
      obtain ⟨b, hb, hgb, v', hi⟩ := h1 y hy hR
      have hi := ham b hb hgb y v' hi
      refine ⟨v', (hwv v').2 ⟨?_, y, hy, hR, hi⟩, mon hi⟩
      obtain ⟨p, hp, h2⟩ := hi
      obtain ⟨t, ht', _, h3⟩ := h2.mem
      exact ht t (ht p (hg1z p hp) t ht') v' h3
  -- one ranking for all elements
  obtain ⟨z, hz, ht, hv, h1⟩ := H.Refl2 (k := 1) (.imp (.mem 1 2) (.and ((goodG φ).ren ![0, 2]) (exV 0 1)))
    ⟨trivial, d0_ren _ _ (d0_good φ), d0_exV _ _⟩ ![A] (fun i => by rw [Subsingleton.elim i 0]; exact hAc) (by
      intro y _
      by_cases hy : E y A
      · obtain ⟨g, hg, h2, h3⟩ := all y hy
        refine ⟨g, hg, ?_⟩
        rw [sat_imp, sat_and, s_good hE, s_exV hE]; exact fun _ => ⟨h2, h3⟩
      · refine ⟨A, hAc, ?_⟩
        rw [sat_imp]; exact fun h => absurd h hy)
  obtain ⟨g1, hg1, _, hgood, ham⟩ := H.amal φ hAc hz ht
  obtain ⟨X1, hX1, hX1u⟩ := H.chC.pr A hAc g1 hg1
  obtain ⟨X, hX, hXu⟩ := H.chC.adj hX1 hz0
  refine sat_bex.2 ⟨X, hX, ?_⟩
  rw [sat_ren, s_thR hE]
  refine ⟨A, (hXu A).2 (Or.inl ((hX1u A).2 (Or.inl rfl))), g1, (hXu g1).2 (Or.inl ((hX1u g1).2 (Or.inr rfl))), z0, (hXu z0).2 (Or.inr rfl), hAh, hgood,
    fun y hy => ?_, hcst⟩
  obtain ⟨g, hg, h2⟩ := h1 y (ht A (hv 0) y hy)
  rw [sat_imp, sat_and, s_good hE, s_exV hE] at h2
  obtain ⟨h3, v, h4⟩ := h2 hy
  exact ⟨v, ham g hg h3 y v h4⟩
end KPc

/-! ## In the universe of sets -/

section Real
open Ordinal Set

/-- `Δ₀` formulas are absolute between transitive structures. -/
theorem d0_abs {M N : Type*} {E : M → M → Prop} {E' : N → N → Prop} (i : M → N) (hi : Function.Injective i) (h : ∀ x y, E x y ↔ E' (i x) (i y))
    (ht : ∀ x y, E' y (i x) → ∃ y', i y' = y) {n : ℕ} {φ : Fml n} (hφ : Fml.IsDelta0 φ) : ∀ e : Fin n → M,
    Fml.Sat E φ e ↔ Fml.Sat E' φ (i ∘ e) := by
  induction hφ with
  | mem a b => exact fun e => h _ _
  | eq a b => exact fun e => hi.eq_iff.symm
  | neg _ ih => exact fun e => not_congr (ih e)
  | and _ _ h1 h2 => exact fun e => and_congr (h1 e) (h2 e)
  | @ball n a φ _ ih =>
    intro e
    have hc : ∀ x, (i ∘ (Fin.cons x e : Fin (n + 1) → M)) = Fin.cons (i x) (i ∘ e) := by
      intro x; funext j; exact Fin.cases rfl (fun j => rfl) j
    constructor
    · intro h1 y hy
      obtain ⟨x, rfl⟩ := ht (e a) y (by simpa using hy.1)
      refine h1 x ⟨?_, fun h2 => hy.2 ?_⟩
      · have := hy.1; exact (h _ _).2 (by simpa using this)
      · rw [← hc]; exact (ih _).1 h2
    · intro h1 x hx
      refine h1 (i x) ⟨?_, fun h2 => hx.2 ?_⟩
      · have := hx.1; exact (h _ _).1 (by simpa using this)
      · rw [← hc] at h2; exact (ih _).2 h2

theorem zf_ex : Ex (M := ZFSet.{0}) (· ∈ ·) := fun x y h => ZFSet.ext h
/-- Hereditarily finite sets lie in every set closed under `x ∪ {y}`. -/
theorem hf_sub {a : ZFSet.{0}} (ha : HFc (· ∈ ·) a) : ∀ n : ℕ, V n ⊆ {x | x ∈ a} := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have h : x.rank < ((0 : ℕ) : Ordinal.{0}) := hx
    rw [Nat.cast_zero] at h; exact absurd h (Ordinal.zero_le _).not_lt
  | succ n ih =>
    intro x hx
    have hx : x.rank < ((n + 1 : ℕ) : Ordinal.{0}) := hx
    have hsub : {y | y ∈ x} ⊆ V n := by
      intro y hy
      have h2 := ZFSet.rank_lt_of_mem hy
      rw [Nat.cast_succ, add_one_eq_succ, Order.lt_succ_iff] at hx
      exact h2.trans_le hx
    have hfin : {y | y ∈ x}.Finite := (finite_V n).subset hsub
    -- finite subsets of `a` are elements of `a`
    have key : ∀ s : Set ZFSet.{0}, s.Finite → s ⊆ {y | y ∈ a} → ∃ w ∈ a, ∀ u, u ∈ w ↔ u ∈ s := by
      intro s hs
      induction s, hs using Set.Finite.induction_on with
      | empty => intro _; obtain ⟨o, ho, h1⟩ := ha.em; exact ⟨o, ho, fun u => ⟨fun h => absurd h (h1 u), fun h => absurd h id⟩⟩
      | @insert y s _ _ ih2 =>
        intro h1
        obtain ⟨w, hw, h2⟩ := ih2 ((Set.subset_insert _ _).trans h1)
        obtain ⟨w', hw', h3⟩ := ha.adj w hw y (h1 (Or.inl rfl))
        exact ⟨w', hw', fun u => by rw [h3 u, h2 u]; exact or_comm⟩
    obtain ⟨w, hw, h1⟩ := key _ hfin (hsub.trans ih)
    have : x = w := ZFSet.ext fun u => (h1 u).symm
    rw [this]; exact hw

theorem mem_HF {x : ZFSet.{0}} : x ∈ HF ↔ ∃ n : ℕ, x ∈ V n := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := lt_omega0.1 (show x.rank < ω from hx)
    refine ⟨n + 1, ?_⟩
    show x.rank < ((n + 1 : ℕ) : Ordinal.{0})
    rw [hn]; exact_mod_cast Nat.lt_succ_self n
  · rintro ⟨n, hn⟩; exact (show x.rank < _ from hn).trans (nat_lt_omega0 n)

/-- Constructed sets are hereditarily finite. -/
theorem stg_real {h : ZFSet.{0}} (hh : Stg (· ∈ ·) h) : ∀ n x : ZFSet.{0}, InP (· ∈ ·) h n x → x.rank < ω := by
  intro n
  induction n using ZFSet.inductionOn with
  | _ n ih =>
    rintro x ⟨p, hp, hpr⟩
    rcases hh p hp n x hpr with h1 | ⟨m1, m2, y, z, h1, h2, h3, h4, h5⟩
    · have : x.rank ≤ 0 := ZFSet.rank_le_iff.2 fun u hu => absurd hu (h1 u)
      exact this.trans_lt omega0_pos
    · have hy := ih m1 h1 y h3
      have hz := isLimit_omega0.succ_lt (ih m2 h2 z h4)
      refine lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun u hu => ?_) (max_lt hy hz)
      rcases (h5 u).1 hu with h6 | rfl
      · exact (ZFSet.rank_lt_of_mem h6).trans_le (le_max_left _ _)
      · exact (Order.lt_succ _).trans_le (le_max_right _ _)

/-- **The meaning of `thR` in the universe**: the order type of `≺` is at most the rank of the set. -/
theorem thR_real {φ : Fml 2} {X : ZFSet.{0}} (hX : SatG (· ∈ ·) (thR φ) fun _ : Fin 1 => X)
    (hw : IsWellOrder (Fld φ) (relF φ)) {o : Ordinal.{0}} (ho : Ordinal.lift.{1, 0} o = @Ordinal.type (Fld φ) (relF φ) hw) : o ≤ X.rank := by
  obtain ⟨a, haX, g, hgX, z, _, ha, hg, hall, hc⟩ := (s_thR zf_ex).1 hX
  have hin : ∀ x : HF, x.1 ∈ a := fun x => by obtain ⟨n, hn⟩ := mem_HF.1 x.2; exact hf_sub ha n hn
  have hout : ∀ x ∈ a, x ∈ HF := fun x hx => by obtain ⟨h, _, n, _, h1, h2⟩ := hc x hx; exact stg_real h1 n x h2
  -- `a` is `V_ω`, so `≺` agrees with its relativization to `a`
  have hrel : ∀ y x : HF, relHF φ y x ↔ Rl (· ∈ ·) φ a y.1 x.1 := by
    intro y x
    rw [rl_iff zf_ex φ (hin y) (hin x)]
    let f : HF ≃ {y // y ∈ a} := ⟨fun x => ⟨x.1, hin x⟩, fun x => ⟨x.1, hout _ x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have iso : ∀ {n : ℕ} (ψ : Fml n) (e : Fin n → HF), Fml.Sat (memOn HF) ψ e ↔ Fml.Sat (inn (· ∈ ·) a) ψ (f ∘ e) := by
      intro n ψ
      induction ψ with
      | mem i j => exact fun e => Iff.rfl
      | eq i j => exact fun e => f.injective.eq_iff.symm
      | neg ψ ih => exact fun e => not_congr (ih e)
      | and ψ χ h1 h2 => exact fun e => and_congr (h1 e) (h2 e)
      | all ψ ih =>
        intro e
        have hcs : ∀ x, (f ∘ (Fin.cons x e : Fin (_ + 1) → HF)) = Fin.cons (f x) (f ∘ e) := by
          intro x; funext j; exact Fin.cases rfl (fun j => rfl) j
        exact ⟨fun h y => by have := (ih _).1 (h (f.symm y)); rwa [hcs, f.apply_symm_apply] at this, fun h x => (ih _).2 (by rw [hcs]; exact h (f x))⟩
    have h2 : f ∘ ![y, x] = ![⟨y.1, hin y⟩, ⟨x.1, hin x⟩] := by
      funext i; refine Fin.cases rfl (fun i => ?_) i; rw [Subsingleton.elim i 0]; rfl
    have h1 := iso φ ![y, x]
    rw [h2] at h1; exact h1
  have key : ∀ x : Fld φ, ∀ v, InP (· ∈ ·) g x.1.1 v → Ordinal.typein (relF φ) x ≤ Ordinal.lift.{1, 0} v.rank := by
    intro x
    induction x using hw.wf.induction with
    | _ x ih =>
      rintro v ⟨p, hp, hpr⟩
      refine le_of_forall_lt fun o' ho' => ?_
      obtain ⟨y, rfl⟩ := Ordinal.typein_surj (relF φ) (ho'.trans (Ordinal.typein_lt_type _ x))
      have hyx := (Ordinal.typein_lt_typein (relF φ)).1 ho'
      obtain ⟨v', hv', hi⟩ := hg p hp x.1.1 v hpr y.1.1 (hin y.1) ((hrel y.1 x.1).1 hyx)
      exact (ih y hyx v' hi).trans_lt (Ordinal.lift_lt.2 (ZFSet.rank_lt_of_mem hv'))
  rw [← Ordinal.lift_le.{1, 0}, ho]
  refine le_of_forall_lt fun o' ho' => ?_
  obtain ⟨x, rfl⟩ := Ordinal.typein_surj (relF φ) ho'
  obtain ⟨v, hi⟩ := hall x.1.1 (hin x.1)
  refine (key x v hi).trans_lt (Ordinal.lift_lt.2 ?_)
  obtain ⟨p, hp, hpr⟩ := hi
  obtain ⟨t, ht, _, hv⟩ := hpr.mem
  exact (((ZFSet.rank_lt_of_mem hv).trans (ZFSet.rank_lt_of_mem ht)).trans (ZFSet.rank_lt_of_mem hp)).trans (ZFSet.rank_lt_of_mem hgX)
end Real
end ROCF
