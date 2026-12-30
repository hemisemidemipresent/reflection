import Mathlib.SetTheory.Ordinal.NaturalOps
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import ReflectionOCF.Definition.Reflection

/-! # Natural sums and Cantor normal forms

`Pc x p`: `p = ω^e` is one of the summands of `x`, i.e. `x = p ♯ y` for some `y`. `pc_add`: the summands of `x ♯ y` are those of `x` and `y`.
-/
noncomputable section
open Ordinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false

/-- `ω^d` is closed under `♯`. -/
def NP (p : Ordinal.{0}) : Prop := ∀ a < p, ∀ b < p, a ♯ b < p
theorem div_dec {w x : Ordinal.{0}} (hw : 0 < w) : ∃ q r, r < w ∧ x = w * q + r := ⟨x / w, x % w, mod_lt _ hw.ne', (div_add_mod x w).symm⟩
theorem dec_lt {w q r q' r' : Ordinal.{0}} (hr : r < w) (hr' : r' < w) : w * q + r < w * q' + r' ↔ q < q' ∨ q = q' ∧ r < r' := by
  have key : ∀ {q q' r r' : Ordinal.{0}}, r < w → q < q' → w * q + r < w * q' + r' := fun {q q' r r'} hr h =>
    ((add_lt_add_iff_left _).2 hr).trans_le ((mul_succ w q ▸ mul_le_mul_left' (Order.succ_le_of_lt h) w).trans (le_add_right _ _))
  constructor
  · intro h
    rcases lt_trichotomy q q' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, (add_lt_add_iff_left _).1 h⟩
    · exact absurd h (key hr' h1).not_lt
  · rintro (h | ⟨rfl, h⟩)
    exacts [key hr h, (add_lt_add_iff_left _).2 h]
/-- Low parts are added separately. -/
theorem nadd_low {w : Ordinal.{0}} (hw : NP w) (q : Ordinal.{0}) : ∀ c < w, ∀ d < w, (w * q + c) ♯ d = w * q + (c ♯ d) := by
  induction q using WellFoundedLT.induction with
  | ind q ihq =>
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ihc =>
  intro hc d
  induction d using WellFoundedLT.induction with
  | ind d ihd =>
  intro hd
  have h0 : 0 < w := (Ordinal.zero_le c).trans_lt hc
  apply le_antisymm
  · refine nadd_le_iff.2 ⟨fun z hz => ?_, fun d' hd' => ?_⟩
    · obtain ⟨q', c', hc', rfl⟩ := div_dec (x := z) h0
      rcases (dec_lt hc' hc).1 hz with h | ⟨rfl, h⟩
      · rw [ihq q' h c' hc' d hd]; exact (dec_lt (hw _ hc' _ hd) (hw _ hc _ hd)).2 (Or.inl h)
      · rw [ihc c' h hc' d hd]; exact (add_lt_add_iff_left _).2 (nadd_lt_nadd_right h d)
    · rw [ihd d' hd' (hd'.trans hd)]; exact (add_lt_add_iff_left _).2 (nadd_lt_nadd_left hd' c)
  · refine le_of_forall_lt fun z hz => ?_
    rcases lt_or_ge z (w * q) with h | h
    · exact h.trans_le ((le_add_right _ c).trans le_self_nadd)
    · obtain ⟨e, rfl⟩ : ∃ e, z = w * q + e := ⟨z - w * q, (Ordinal.add_sub_cancel_of_le h).symm⟩
      rcases lt_nadd_iff.1 ((add_lt_add_iff_left _).1 hz) with ⟨c', h1, h2⟩ | ⟨d', h1, h2⟩
      · refine ((add_le_add_iff_left _).2 h2).trans_lt ?_
        rw [← ihc c' h1 (h1.trans hc) d hd]; exact nadd_lt_nadd_right ((add_lt_add_iff_left _).2 h1) d
      · refine ((add_le_add_iff_left _).2 h2).trans_lt ?_
        rw [← ihd d' h1 (h1.trans hd)]; exact nadd_lt_nadd_left h1 _
theorem nadd_dec {w : Ordinal.{0}} (hw : NP w) {q d : Ordinal.{0}} (hd : d < w) : w * q + d = (w * q) ♯ d := by
  have := nadd_low hw q 0 ((Ordinal.zero_le d).trans_lt hd) d hd
  rw [add_zero, zero_nadd] at this; exact this.symm
/-- Finite multiples. -/
theorem nadd_mul {w : Ordinal.{0}} (hw : NP w) (h0 : 0 < w) : ∀ (k : ℕ), ∀ (m : ℕ), ∀ c < w, ∀ d < w,
    (w * k + c) ♯ (w * m + d) ≤ w * ((k + m : ℕ) : Ordinal.{0}) + (c ♯ d) := by
  -- induction on the two summands
  have main : ∀ x y : Ordinal.{0}, ∀ (k m : ℕ), ∀ c < w, ∀ d < w, x = w * k + c → y = w * m + d → x ♯ y ≤ w * ((k + m : ℕ) : Ordinal.{0}) + (c ♯ d) := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ihx =>
    intro y
    induction y using WellFoundedLT.induction with
    | ind y ihy =>
    rintro k m c hc d hd rfl rfl
    refine nadd_le_iff.2 ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨q, c', hc', rfl⟩ := div_dec (x := z) h0
      have hq : q ≤ k := by
        rcases (dec_lt hc' hc).1 hz with h | ⟨h, _⟩
        exacts [h.le, h.le]
      obtain ⟨j, rfl⟩ := lt_omega0.1 (hq.trans_lt (nat_lt_omega0 k))
      refine (ihx _ hz _ j m c' hc' d hd rfl rfl).trans_lt ((dec_lt (hw _ hc' _ hd) (hw _ hc _ hd)).2 ?_)
      rcases (dec_lt hc' hc).1 hz with h | ⟨h, h'⟩
      · left; have := Nat.cast_lt.1 h; exact_mod_cast Nat.add_lt_add_right this m
      · right; have := Nat.cast_injective h; subst this; exact ⟨rfl, nadd_lt_nadd_right h' d⟩
    · obtain ⟨q, d', hd', rfl⟩ := div_dec (x := z) h0
      have hq : q ≤ m := by
        rcases (dec_lt hd' hd).1 hz with h | ⟨h, _⟩
        exacts [h.le, h.le]
      obtain ⟨j, rfl⟩ := lt_omega0.1 (hq.trans_lt (nat_lt_omega0 m))
      refine (ihy _ hz k j c hc d' hd' rfl rfl).trans_lt ((dec_lt (hw _ hc _ hd') (hw _ hc _ hd)).2 ?_)
      rcases (dec_lt hd' hd).1 hz with h | ⟨h, h'⟩
      · left; have := Nat.cast_lt.1 h; exact_mod_cast Nat.add_lt_add_left this k
      · right; have := Nat.cast_injective h; subst this; exact ⟨rfl, nadd_lt_nadd_left h' c⟩
  exact fun k m c hc d hd => main _ _ k m c hc d hd rfl rfl
theorem np_pow (e : Ordinal.{0}) : NP (ω ^ e) := by
  induction e using Ordinal.limitRecOn with
  | zero =>
    intro a ha b hb
    rw [opow_zero, lt_one_iff_zero] at ha hb; rw [ha, hb, nadd_zero, opow_zero]; exact zero_lt_one
  | succ e ih =>
    intro a ha b hb
    have h0 : 0 < ω ^ e := opow_pos _ omega0_pos
    rw [opow_succ] at ha hb ⊢
    obtain ⟨q, c, hc, rfl⟩ := div_dec (x := a) h0
    obtain ⟨q', d, hd, rfl⟩ := div_dec (x := b) h0
    have f : ∀ {q c : Ordinal.{0}}, c < ω ^ e → ω ^ e * q + c < ω ^ e * ω → ∃ k : ℕ, q = k := fun {q c} hc h =>
      lt_omega0.1 ((mul_lt_mul_iff_left h0).1 ((le_add_right _ _).trans_lt h))
    obtain ⟨k, rfl⟩ := f hc ha
    obtain ⟨m, rfl⟩ := f hd hb
    refine (nadd_mul ih h0 k m c hc d hd).trans_lt ?_
    refine ((add_lt_add_iff_left _).2 (ih _ hc _ hd)).trans_le ?_
    rw [← mul_succ]; exact mul_le_mul_left' (Order.succ_le_of_lt (nat_lt_omega0 _)) _
  | isLimit e he ih =>
    intro a ha b hb
    obtain ⟨c, hc, ha⟩ := (lt_opow_of_limit omega0_ne_zero he).1 ha
    obtain ⟨d, hd, hb⟩ := (lt_opow_of_limit omega0_ne_zero he).1 hb
    have m : ∀ {x y : Ordinal.{0}}, x ≤ y → ω ^ x ≤ ω ^ y := fun h => opow_le_opow_right omega0_pos h
    exact (ih _ (max_lt hc hd) a (ha.trans_le (m (le_max_left _ _))) b (hb.trans_le (m (le_max_right _ _)))).trans_le (m (max_lt hc hd).le)

/-! ## The normal form as a homomorphism -/
/-- `Σ f(e) • ω^e` (natural sum). -/
def S : (Ordinal.{0} →₀ ℕ) →+ NatOrdinal.{0} := Finsupp.liftAddHom fun e => multiplesHom NatOrdinal.{0} (toNatOrdinal (ω ^ e))
theorem S_single (e : Ordinal.{0}) (n : ℕ) : S (Finsupp.single e n) = n • toNatOrdinal (ω ^ e) := by simp [S]
theorem np_add {p : Ordinal.{0}} (hp : NP p) {x y : NatOrdinal.{0}} (hx : x < toNatOrdinal p) (hy : y < toNatOrdinal p) : x + y < toNatOrdinal p :=
  hp x.toOrdinal hx y.toOrdinal hy
theorem S_lt {d : Ordinal.{0}} : ∀ {f : Ordinal.{0} →₀ ℕ}, (∀ e, f e ≠ 0 → e < d) → S f < toNatOrdinal (ω ^ d) := by
  intro f
  induction f using Finsupp.induction with
  | zero => intro _; rw [map_zero]; exact opow_pos _ omega0_pos
  | single_add e n f he hn ih =>
    intro h
    have h1 : e < d := h e (by rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega)
    rw [map_add, S_single]
    refine np_add (np_pow d) ?_ (ih fun x hx => h x (by rw [Finsupp.add_apply]; omega))
    clear hn h ih
    induction n with
    | zero => rw [zero_nsmul]; exact opow_pos _ omega0_pos
    | succ n ihn => rw [succ_nsmul]; exact np_add (np_pow d) ihn (show ω ^ e < ω ^ d from (opow_lt_opow_iff_right one_lt_omega0).2 h1)
theorem S_ge {f : Ordinal.{0} →₀ ℕ} {e : Ordinal.{0}} (h : f e ≠ 0) : ∃ g, f = Finsupp.single e 1 + g ∧ S f = toNatOrdinal (ω ^ e) + S g := by
  classical
  have h1 : Finsupp.single e 1 ≤ f := by
    intro x
    by_cases hx : e = x
    · subst hx; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hx]; exact Nat.zero_le _
  refine ⟨f - Finsupp.single e 1, (add_tsub_cancel_of_le h1).symm, ?_⟩
  conv_lhs => rw [← add_tsub_cancel_of_le h1]
  rw [map_add, S_single, one_nsmul]
theorem S_inj : Function.Injective S := by
  classical
  -- strong induction on the size of `f + g`
  have main : ∀ (n : ℕ) (f g : Ordinal.{0} →₀ ℕ), (f.sum fun _ k => k) + (g.sum fun _ k => k) ≤ n → S f = S g → f = g := by
    intro n
    induction n with
    | zero =>
      intro f g h _
      have key : ∀ {f : Ordinal.{0} →₀ ℕ}, (f.sum fun _ k => k) = 0 → f = 0 := fun {f} h => by
        ext e; by_contra h1
        have := Finset.sum_eq_zero_iff.1 h e (Finsupp.mem_support_iff.2 h1); exact h1 this
      rw [key (f := f) (by omega), key (f := g) (by omega)]
    | succ n ih =>
      intro f g h e
      by_cases h0 : f.support ∪ g.support = ∅
      · rw [Finset.union_eq_empty, Finsupp.support_eq_empty, Finsupp.support_eq_empty] at h0; rw [h0.1, h0.2]
      obtain ⟨d, hd, hmax⟩ := (f.support ∪ g.support).exists_max_image id (Finset.nonempty_iff_ne_empty.2 h0)
      have hf : ∀ x, f x ≠ 0 → x ≤ d := fun x hx => hmax x (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hx))
      have hg : ∀ x, g x ≠ 0 → x ≤ d := fun x hx => hmax x (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hx))
      -- both contain `d`
      have both : ∀ {f g : Ordinal.{0} →₀ ℕ}, (∀ x, g x ≠ 0 → x ≤ d) → S f = S g → f d ≠ 0 → g d ≠ 0 := by
        intro f g hg e h1 h2
        obtain ⟨f', _, h3⟩ := S_ge h1
        have h4 : S g < toNatOrdinal (ω ^ d) := S_lt fun x hx => lt_of_le_of_ne (hg x hx) (by rintro rfl; exact hx h2)
        rw [← e, h3] at h4
        exact absurd h4 (not_lt.2 (le_add_of_nonneg_right (NatOrdinal.zero_le _)))
      have h1 : f d ≠ 0 ∧ g d ≠ 0 := by
        rcases Finset.mem_union.1 hd with h1 | h1 <;> rw [Finsupp.mem_support_iff] at h1
        exacts [⟨h1, both hg e h1⟩, ⟨both hf e.symm h1, h1⟩]
      obtain ⟨f', rfl, h2⟩ := S_ge h1.1
      obtain ⟨g', rfl, h3⟩ := S_ge h1.2
      rw [h2, h3] at e
      have hs : ∀ f : Ordinal.{0} →₀ ℕ, ((Finsupp.single d 1 + f).sum fun _ k => k) = 1 + f.sum fun _ k => k := fun f => by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      rw [hs, hs] at h
      rw [ih f' g' (by omega) (add_left_cancel e)]
  exact fun f g h => main _ f g le_rfl h
theorem S_surj (x : Ordinal.{0}) : ∃ f, S f = toNatOrdinal x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  rcases eq_or_ne x 0 with rfl | h0
  · exact ⟨0, map_zero S⟩
  obtain ⟨e, he⟩ : ∃ e, e = log ω x := ⟨_, rfl⟩
  have hw : 0 < ω ^ e := opow_pos _ omega0_pos
  obtain ⟨q, r, hr, h1⟩ := div_dec (x := x) (opow_pos (Order.succ e) omega0_pos)
  have hq : q = 0 := by
    by_contra hq
    have : ω ^ Order.succ e ≤ x := by
      rw [h1]; exact (le_mul_left _ (Ordinal.pos_iff_ne_zero.2 hq)).trans (le_add_right _ _)
    exact absurd (lt_opow_succ_log_self one_lt_omega0 x) (not_lt.2 (he ▸ this))
  rw [hq, mul_zero, zero_add] at h1
  rw [← h1] at hr
  -- `x = ω^e·k + s`
  obtain ⟨q, s, hs, h2⟩ := div_dec (x := x) hw
  rw [opow_succ] at hr
  obtain ⟨k, rfl⟩ := lt_omega0.1 ((mul_lt_mul_iff_left hw).1 (((le_add_right _ s).trans h2.ge).trans_lt hr))
  have hk : k ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, mul_zero, zero_add] at h2
    exact absurd (he ▸ opow_log_le_self ω h0) (not_le.2 (h2 ▸ hs))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have h3 : ω ^ e * k + s < x := by
    rw [h2]; exact (dec_lt hs hs).2 (Or.inl (by exact_mod_cast Nat.lt_succ_self k))
  obtain ⟨f, hf⟩ := ih _ h3
  refine ⟨Finsupp.single e 1 + f, ?_⟩
  rw [map_add, S_single, one_nsmul, hf]
  show ω ^ e ♯ (ω ^ e * k + s) = x
  apply le_antisymm
  · have := nadd_mul (np_pow e) hw 1 k 0 hw s hs
    rw [Nat.cast_one, mul_one, add_zero, zero_nadd, Nat.add_comm] at this
    rw [h2]; exact this
  · rw [h2]
    have e1 : ω ^ e * ((k.succ : ℕ) : Ordinal.{0}) + s = ω ^ e + (ω ^ e * k + s) := by
      rw [← add_assoc, Nat.succ_eq_add_one, Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [e1]; exact add_le_nadd _ _

/-! ## Summands -/
def Pc (x p : Ordinal.{0}) : Prop := ∃ e : Ordinal.{0}, p = ω ^ e ∧ ∃ y, x = p ♯ y
theorem pc_iff {f : Ordinal.{0} →₀ ℕ} {x e : Ordinal.{0}} (h : S f = toNatOrdinal x) : Pc x (ω ^ e) ↔ f e ≠ 0 := by
  constructor
  · rintro ⟨e', h1, y, rfl⟩
    obtain rfl : e = e' := (opow_right_inj one_lt_omega0).1 h1
    obtain ⟨g, hg⟩ := S_surj y
    have : f = Finsupp.single e 1 + g := S_inj (by rw [h, map_add, S_single, one_nsmul, hg]; rfl)
    rw [this, Finsupp.add_apply, Finsupp.single_eq_same]; omega
  · intro h1
    obtain ⟨g, _, h2⟩ := S_ge h1
    exact ⟨e, rfl, (S g).toOrdinal, by rw [h] at h2; exact h2⟩
/-- **Summands of a natural sum.** -/
theorem pc_add {x y p : Ordinal.{0}} : Pc (x ♯ y) p ↔ Pc x p ∨ Pc y p := by
  constructor
  · intro h
    obtain ⟨e, rfl, _⟩ := id h
    obtain ⟨f, hf⟩ := S_surj x
    obtain ⟨g, hg⟩ := S_surj y
    have h1 := (pc_iff (f := f + g) (x := x ♯ y) (by rw [map_add, hf, hg]; rfl)).1 h
    rw [Finsupp.add_apply] at h1
    rw [pc_iff hf, pc_iff hg]; omega
  · rintro (⟨e, h, z, rfl⟩ | ⟨e, h, z, rfl⟩)
    · exact ⟨e, h, z ♯ y, nadd_assoc _ _ _⟩
    · exact ⟨e, h, x ♯ z, by rw [nadd_left_comm]⟩
theorem pc_self (e : Ordinal.{0}) : Pc (ω ^ e) (ω ^ e) := ⟨e, rfl, 0, (nadd_zero _).symm⟩
theorem pc_zero {p : Ordinal.{0}} (h : Pc 0 p) : False := by
  obtain ⟨e, rfl, y, h⟩ := h
  exact absurd (le_self_nadd.trans h.ge) (not_le.2 (opow_pos _ omega0_pos))
theorem pc_le {x p : Ordinal.{0}} (h : Pc x p) : p ≤ x := by obtain ⟨_, _, y, rfl⟩ := h; exact le_self_nadd
theorem pc_pow {e p : Ordinal.{0}} (h : Pc (ω ^ e) p) : p = ω ^ e := by
  refine (pc_le h).eq_or_lt.resolve_right fun h1 => ?_
  obtain ⟨d, rfl, y, h2⟩ := h
  have h3 : y < ω ^ e := lt_of_le_of_ne (h2 ▸ le_nadd_self) (by
    rintro rfl
    have : (0 : Ordinal.{0}) ♯ ω ^ e = ω ^ d ♯ ω ^ e := by rw [zero_nadd]; exact h2
    exact (opow_pos d omega0_pos).ne (nadd_right_cancel this))
  exact absurd h2 (np_pow e _ h1 _ h3).ne'
/-- Splitting off a summand. -/
theorem pc_ex {x : Ordinal.{0}} (h : x ≠ 0) : ∃ e y : Ordinal.{0}, x = ω ^ e ♯ y ∧ y < x := by
  obtain ⟨f, hf⟩ := S_surj x
  have : f ≠ 0 := by rintro rfl; rw [map_zero] at hf; exact h hf.symm
  obtain ⟨e, he⟩ := Finsupp.ne_iff.1 this
  obtain ⟨_, _, y, h1⟩ := (pc_iff hf).2 he
  refine ⟨e, y, h1, ?_⟩
  conv_rhs => rw [h1]
  have := nadd_lt_nadd_right (opow_pos e omega0_pos) y
  rwa [zero_nadd] at this
/-- Induction along summands. -/
theorem pc_ind {P : Ordinal.{0} → Prop} (h0 : P 0) (h : ∀ x y, P x → P y → P (x ♯ y)) (x : Ordinal.{0}) (hx : ∀ p, Pc x p → P p) : P x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  rcases eq_or_ne x 0 with rfl | hx0
  · exact h0
  obtain ⟨e, y, h1, h2⟩ := pc_ex hx0
  have h3 : ∀ p, Pc y p → P p := fun p hp => hx p (by rw [h1]; exact pc_add.2 (Or.inr hp))
  have h4 : P (ω ^ e) := hx _ (by rw [h1]; exact pc_add.2 (Or.inl (pc_self e)))
  rw [h1]; exact h _ _ h4 (ih y h2 h3)
end ROCF.Own
