import ReflectionOCF.Single.Notation
import ReflectionOCF.Single.Upper.UpperBound

/-!
# The computable notation system is correct

For `Large T` let `x.val T` be the ordinal denoted by the term `x`.

* `CT.legal_iff`: `legal` decides the normal forms. `CT.val_inj`: legal terms with the same value are equal.
* `CT.lt_iff`: `lt x y` decides `x.val T < y.val T` for legal terms.
* `CT.exists_iff`: the ordinals below `lim T` are the values of the terms with `countable x`.
* `CT.type_eq`: the order `lt` on these terms is a well-ordering of type `sup_n |KP + Π_n-reflection|`. In this statement `T` does not occur.
-/
noncomputable section
open Ordinal Set
namespace ROCF
open Single Single.Ct
open Nt (Tt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace CT
/-- The same term in the type used for the proofs. -/
def e : CT → Tt
  | zero => .oo
  | C a b => .cons (e a) (e b)
  | add a b c => .ps (e a) (e b) (e c)
/-- The value of a term. -/
def val (T : Ordinal.{0}) : CT → Ordinal.{0}
  | zero => 0
  | C a b => Single.C T (val T a) (val T b)
  | add a b c => T ^ val T a * val T b + val T c
theorem val_e (T : Ordinal.{0}) : ∀ x, Ct.val T (e x) = val T x
  | zero => rfl
  | C a b => by show Single.C T (Ct.val T (e a)) (Ct.val T (e b)) = _; rw [val_e T a, val_e T b]; rfl
  | add a b c => by show T ^ Ct.val T (e a) * Ct.val T (e b) + Ct.val T (e c) = _; rw [val_e T a, val_e T b, val_e T c]; rfl
theorem e_inj : ∀ {x y}, e x = e y → x = y := by
  intro x
  induction x with
  | zero => intro y h; cases y <;> first | rfl | cases h
  | C a b i1 i2 => intro y h; cases y with
    | C a' b' => injection h with h1 h2; rw [i1 h1, i2 h2]
    | _ => cases h
  | add a b c i1 i2 i3 => intro y h; cases y with
    | add a' b' c' => injection h with h1 h2 h3; rw [i1 h1, i2 h2, i3 h3]
    | _ => cases h
theorem e_iff {x y : CT} : x = y ↔ e x = e y := ⟨congrArg e, e_inj⟩
theorem sz_e : ∀ x, (e x).sz = x.sz
  | zero => rfl
  | C a b => by simp only [e, Nt.Tt.sz, sz, sz_e a, sz_e b]
  | add a b c => by simp only [e, Nt.Tt.sz, sz, sz_e a, sz_e b, sz_e c]
theorem pw_e (x : CT) : Ct.pw (e x) = pw x := by unfold Ct.pw pw; rw [sz_e]
theorem isC_iff {x : CT} : x.isC = true ↔ Cn (e x) := by
  cases x with
  | C a b => exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩
  | _ => exact ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
theorem imp_b {p q : Bool} : (!p || q) = true ↔ (p = true → q = true) := by cases p <;> cases q <;> decide
theorem isO_e {x : CT} : (e x).isO ↔ x.isAdd = false := by
  cases x with
  | add a b c => exact ⟨fun h => h.elim, fun h => (by cases h)⟩
  | _ => exact ⟨fun _ => rfl, fun _ => trivial⟩

/-! ## The programs satisfy the recursion for the order -/
section
variable {P : Tt → Tt → Tt → Prop} (hP : ∀ a b c, P a b c ↔ Ph P a b c)
include hP
theorem p_lt {x y : Tt} : P .oo x y ↔ Lc P x y := by
  rw [hP]; exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨⟨_, _, h⟩, _⟩; exacts [h, (by cases h), (by cases h)], fun h => Or.inl ⟨rfl, h⟩⟩
theorem p_co {x y : Tt} : P .kk x y ↔ Cc P x y := by
  rw [hP]; exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨⟨_, _, h⟩, _⟩; exacts [(by cases h), h, (by cases h)], fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
theorem p_hu {κ x y : Tt} (hκ : Cn κ) : P κ x y ↔ Uc P κ x y := by
  obtain ⟨p, q, rfl⟩ := hκ
  rw [hP]; exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exacts [(by cases h), (by cases h), h], fun h => Or.inr (Or.inr ⟨⟨_, _, rfl⟩, h⟩)⟩
theorem prog : ∀ N : ℕ, (∀ x y, 2 * (pw x + pw y) = N → (lt x y = true ↔ P .oo (e x) (e y))) ∧
    (∀ κ x, Cn (e κ) → 2 * (2 * pw x + pw κ) + 2 = N → (coh κ x = true ↔ P .kk (e κ) (e x))) ∧
    ∀ κ s x, Cn (e κ) → 2 * (pw x + pw κ + pw s) + 1 = N → (hull κ s x = true ↔ P (e κ) (e s) (e x)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have L : ∀ x y, 2 * (pw x + pw y) < N → (lt x y = true ↔ P .oo (e x) (e y)) := fun x y h => (ih _ h).1 x y rfl
  have K : ∀ κ x, Cn (e κ) → 2 * (2 * pw x + pw κ) + 2 < N → (coh κ x = true ↔ P .kk (e κ) (e x)) := fun κ x h0 h => (ih _ h).2.1 κ x h0 rfl
  have U : ∀ κ s x, Cn (e κ) → 2 * (pw x + pw κ + pw s) + 1 < N → (hull κ s x = true ↔ P (e κ) (e s) (e x)) := fun κ s x h0 h => (ih _ h).2.2 κ s x h0 rfl
  refine ⟨fun x y hN => ?_, fun κ x hκ hN => ?_, fun κ s x hκ hN => ?_⟩
  · rw [p_lt hP]
    cases y with
    | zero => cases x <;> (rw [lt]; exact ⟨fun h => (by cases h), fun h => (lc_o h).elim⟩)
    | C a' b' =>
      cases x with
      | zero => rw [lt]; exact ⟨fun _ => Or.inl ⟨rfl, fun h => by cases h⟩, fun _ => rfl⟩
      | C a b =>
        have h1 := pw_C a b; have h2 := pw_C a' b'
        rw [lt]
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq]
        rw [L a a' (by omega), L b (C a' b') (by omega), K (C a' b') a ⟨_, _, rfl⟩ (by omega), L b b' (by omega), L a' a (by omega), L b' (C a b) (by omega),
          K (C a b) a' ⟨_, _, rfl⟩ (by omega), e_iff]
        exact lc_cc.symm
      | add a b c => rw [lt]; exact ⟨fun h => (by cases h), fun h => (lc_pc h).elim⟩
    | add a' b' c' =>
      cases x with
      | zero => rw [lt]; exact ⟨fun _ => Or.inl ⟨rfl, fun h => by cases h⟩, fun _ => rfl⟩
      | C a b => rw [lt]; exact ⟨fun _ => Or.inr (Or.inl ⟨⟨_, _, rfl⟩, ⟨_, _, _, rfl⟩⟩), fun _ => rfl⟩
      | add a b c =>
        have h1 := pw_add a b c; have h2 := pw_add a' b' c'
        rw [lt]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rw [L a a' (by omega), L b b' (by omega), L c c' (by omega), e_iff, e_iff (x := b)]
        exact lc_pp.symm
  · rw [p_co hP]
    cases x with
    | zero => rw [coh]; exact ⟨fun _ => ⟨hκ, Or.inl rfl⟩, fun _ => rfl⟩
    | C a b =>
      rw [coh, U κ (C a b) (C a b) hκ (by omega)]
      exact (cc_c hκ).symm
    | add a b c =>
      have h1 := pw_add a b c
      rw [coh]
      simp only [Bool.and_eq_true]
      rw [K κ a hκ (by omega), U κ b b hκ (by omega), K κ c hκ (by omega)]
      exact (cc_p hκ).symm
  · rw [p_hu hP hκ]
    have h3 := pw_pos κ; have h4 := pw_pos s
    cases x with
    | zero => rw [hull]; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | C a b =>
      have h1 := pw_C a b
      rw [hull]
      simp only [Bool.or_eq_true (lt _ _), Bool.and_eq_true, imp_b]
      rw [L (C a b) κ (by omega), U κ s a hκ (by omega), L a s (by omega), U κ s b hκ (by omega), isC_iff]
      exact uc_c.symm
    | add a b c =>
      have h1 := pw_add a b c
      rw [hull]
      simp only [Bool.and_eq_true, imp_b]
      rw [U κ s a hκ (by omega), L a s (by omega), L b s (by omega), U κ s b hκ (by omega), U κ s c hκ (by omega), L c s (by omega), isC_iff, isC_iff]
      exact uc_p.symm
end

variable {T : Ordinal.{0}} {n m : ℕ} {x y : CT}
theorem lt_lg (hL : Large T) (hx : Lg T n (e x)) (hy : Lg T n (e y)) : lt x y = true ↔ Ct.val T (e x) < Ct.val T (e y) := by
  obtain ⟨P, hP⟩ := fix3 Ph rk ph_loc
  exact ((prog hP _).1 x y rfl).trans ((pr_ok hL hP _ .oo _ _ rfl hx hy).1 rfl)
theorem coh_lg (hL : Large T) (h0 : Cn (e x)) (hx : Lg T n (e x)) (hy : Lg T n (e y)) : coh x y = true ↔ Co T (Ct.val T (e x)) (Ct.val T (e y)) := by
  obtain ⟨P, hP⟩ := fix3 Ph rk ph_loc
  exact ((prog hP _).2.1 x y h0 rfl).trans ((pr_ok hL hP _ .kk _ _ rfl hx hy).2.1 rfl h0)

/-! ## Legal terms -/
theorem least_iff (hL : Large T) {a b : CT} (ha : Lg T n (e a)) (hb : Lg T n (e b)) (hO : (e b).isO) :
    least a b = true ↔ Lst T (Ct.val T (e a)) (Ct.val T (e b)) := by
  rw [lst_iff hL ha hb hO]
  unfold least
  simp only [Bool.or_eq_true (decide _), decide_eq_true_eq]
  refine or_congr (e_iff (y := zero)) (or_congr (e_iff (y := zero)) ?_)
  cases b with
  | zero => exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h)⟩
  | add _ _ _ => exact hO.elim
  | C z d =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [lt_lg hL ha hb.1, coh_lg hL ⟨_, _, rfl⟩ hb ha, e_iff]
    exact ⟨fun h => ⟨_, _, rfl, h⟩, fun ⟨_, _, h, h'⟩ => by cases h; exact h'⟩
theorem small_iff (hL : Large T) {a c : CT} (ha : Lg T n (e a)) (hc : Lg T n (e c)) (h0 : e a ≠ .oo) : small a c = true ↔ Ct.val T (e c) < T ^ Ct.val T (e a) := by
  have lT : T ≤ T ^ Ct.val T (e a) := by
    have := opow_le_opow_right hL.limit.pos (Order.one_le_iff_pos.2 (ha.pos hL h0)); rwa [opow_one] at this
  cases c with
  | zero => exact ⟨fun _ => Tpos hL.one _, fun _ => rfl⟩
  | C p q => exact ⟨fun _ => (hc.ltT hL trivial).trans_le lT, fun _ => rfl⟩
  | add p q r =>
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := id hc
    show lt p a = true ↔ _
    rw [lt_lg hL k1 ha]
    exact ⟨fun h => (lt_succ_pow hL.one (k2.ltT hL k6) k7).trans_le (opow_le_opow_right hL.limit.pos (Order.succ_le_of_lt h)),
      fun h => (opow_lt_opow_iff_right hL.one).1 ((le_step hL.one (k2.pos hL k5)).trans_lt h)⟩
/-- **`legal` decides the legal terms.** -/
theorem legal_iff_lg (hL : Large T) : ∀ x, legal x = true ↔ ∃ n, Lg T n (e x)
  | zero => ⟨fun _ => ⟨0, trivial⟩, fun _ => rfl⟩
  | C a b => by
    simp only [legal, Bool.and_eq_true, Bool.not_eq_true']
    rw [legal_iff_lg hL a, legal_iff_lg hL b, ← isO_e]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩
      obtain ⟨k, hk⟩ := ex_tw hL (hi.ex hL)
      have g1 := lg_mono hL (show i ≤ max (max i j) k by omega) hi
      have g2 := lg_mono hL (show j ≤ max (max i j) k by omega) hj
      exact ⟨_, g1, g2, h1, hk.trans_le (twr_mono hL (by omega)), (least_iff hL g1 g2 h1).1 h2⟩
    · rintro ⟨n, g1, g2, h1, _, h2⟩
      exact ⟨⟨n, g1⟩, ⟨n, g2⟩, h1, (least_iff hL g1 g2 h1).2 h2⟩
  | add a b c => by
    simp only [legal, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [legal_iff_lg hL a, legal_iff_lg hL b, legal_iff_lg hL c, ← isO_e, e_iff (y := zero), e_iff (y := zero)]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, h1, h2, h3, h4⟩
      have g1 := lg_mono hL (show i ≤ max (max i j) k by omega) hi
      have g2 := lg_mono hL (show j ≤ max (max i j) k by omega) hj
      have g3 := lg_mono hL (show k ≤ max (max i j) k by omega) hk
      exact ⟨_, g1, g2, g3, h1, h2, h3, (small_iff hL g1 g3 h1).1 h4⟩
    · rintro ⟨n, g1, g2, g3, h1, h2, h3, h4⟩
      exact ⟨⟨n, g1⟩, ⟨n, g2⟩, ⟨n, g3⟩, h1, h2, h3, (small_iff hL g1 g3 h1).2 h4⟩
/-- Two legal terms have a common height. -/
theorem lg2 (hL : Large T) (hx : legal x = true) (hy : legal y = true) : ∃ n, Lg T n (e x) ∧ Lg T n (e y) := by
  obtain ⟨i, hi⟩ := (legal_iff_lg hL x).1 hx
  obtain ⟨j, hj⟩ := (legal_iff_lg hL y).1 hy
  exact ⟨max i j, lg_mono hL (le_max_left _ _) hi, lg_mono hL (le_max_right _ _) hj⟩
/-- **`lt` decides the order of the values.** -/
theorem lt_iff (hL : Large T) (hx : legal x = true) (hy : legal y = true) : lt x y = true ↔ x.val T < y.val T := by
  obtain ⟨n, h1, h2⟩ := lg2 hL hx hy
  rw [lt_lg hL h1 h2, val_e, val_e]
/-- Legal terms are determined by their values. -/
theorem val_inj (hL : Large T) (hx : legal x = true) (hy : legal y = true) (h : x.val T = y.val T) : x = y := by
  obtain ⟨n, h1, h2⟩ := lg2 hL hx hy
  exact e_inj (Ct.val_inj hL h1 h2 (by rw [val_e, val_e, h]))
/-- **Normal forms, in terms of ordinals.** `b` is the least second argument for the value `C(a, b)`; `a`, `b` are legal and `b` is a value. -/
theorem legal_C_iff (hL : Large T) {a b : CT} : legal (C a b) = true ↔ legal a = true ∧ legal b = true ∧ b.val T < T ∧ ∀ β < b.val T, Single.C T (a.val T) β ≠ Single.C T (a.val T) (b.val T) := by
  constructor
  · intro h
    obtain ⟨n, g1, g2, g3, _, g5⟩ := (legal_iff_lg hL _).1 h
    have h5 := g2.ltT hL g3
    rw [val_e] at h5; rw [val_e, val_e] at g5
    exact ⟨(legal_iff_lg hL a).2 ⟨n, g1⟩, (legal_iff_lg hL b).2 ⟨n, g2⟩, h5, g5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨n, g1, g2⟩ := lg2 hL h1 h2
    have hO : (e b).isO := (g2.isO_iff hL).2 (by rw [val_e]; exact h3)
    simp only [legal, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨h1, h2, isO_e.1 hO, (least_iff hL g1 g2 hO).2 (by rw [val_e, val_e]; exact h4)⟩

/-! ## The countable terms -/
theorem om_e : e Om = om := rfl
theorem om_legal : legal Om = true := by decide +kernel
theorem val_Om (hL : Large T) : Om.val T = Single.C T T 0 := by rw [← val_e, om_e, om_val hL]
theorem countable_iff (hL : Large T) : countable x = true ↔ legal x = true ∧ x.val T < Single.C T T 0 := by
  unfold countable
  rw [Bool.and_eq_true, ← val_Om hL]
  exact and_congr_right fun h => lt_iff hL h om_legal
/-- Every value is in every hull with stages `< T`. -/
theorem mem_H (hL : Large T) {X : Set Ordinal.{0}} : ∀ {t : Tt}, Lg T n t → (∀ c, Cf t c → Ct.val T c ∈ H T T X) ∧ (t.isO → Ct.val T t ∈ H T T X)
  | .oo, _ => ⟨fun c h => h.elim, fun _ => h_zero hL.one⟩
  | .cons a b, h => by
    have h1 : Ct.val T (.cons a b) ∈ H T T X := h_C hL.one ((g_cf hL h.1).2 fun c hc => ⟨(mem_H hL h.1).1 c hc, (cf_lg h.1 hc).1.ltT hL (cf_lg h.1 hc).2.1⟩) ((mem_H hL h.2.1).2 h.2.2.1)
    exact ⟨fun c hc => by obtain rfl : c = .cons a b := hc; exact h1, fun _ => h1⟩
  | .ps a b c, h => by
    refine ⟨fun d hd => ?_, fun h => h.elim⟩
    rcases hd with hd | rfl | hd
    exacts [(mem_H hL h.1).1 d hd, (mem_H hL h.2.1).2 h.2.2.2.2.2.1, (mem_H hL h.2.2.1).1 d hd]
  | .kk, h => h.elim
  | .w _, h => h.elim
  | .nx _, h => h.elim
/-- **The ordinals below `lim T` are the values of the countable terms.** -/
theorem exists_iff (hL : Large T) {u : Ordinal.{0}} : u < lim T ↔ ∃ x, countable x = true ∧ x.val T = u := by
  constructor
  · intro hu
    refine Classical.byContradiction fun hno => ?_
    have key : ∀ n v, Va T n v → v < Single.C T T 0 → v < u := by
      intro n v hv hΩ
      refine Classical.byContradiction fun hle => ?_
      obtain ⟨t, h1, h2, h3⟩ : Va T n u := by
        rcases (not_lt.1 hle).eq_or_lt with rfl | h
        exacts [hv, nogap hL hv hΩ h]
      obtain ⟨x, rfl⟩ := ex_e h1
      rw [val_e] at h3
      exact hno ⟨x, (countable_iff hL).2 ⟨(legal_iff_lg hL x).2 ⟨n, h1⟩, h3 ▸ (not_lt.1 hle).trans_lt hΩ⟩, h3⟩
    exact (lim_seg hL key).not_lt hu
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (countable_iff hL).1 hx
    obtain ⟨n, h3⟩ := (legal_iff_lg hL x).1 h1
    have h4 : (e x).isO := (h3.isO_iff hL).2 (by rw [val_e]; exact h2.trans (C_lt hL (T_ex hL) hL.limit.pos))
    exact lim_closed (by rw [← val_e]; exact (mem_H hL h3).2 h4) h2
where
  ex_e {n : ℕ} : ∀ {t : Tt}, Lg T n t → ∃ x, e x = t
    | .oo, _ => ⟨zero, rfl⟩
    | .cons a b, h => by obtain ⟨x, rfl⟩ := ex_e h.1; obtain ⟨y, rfl⟩ := ex_e h.2.1; exact ⟨C x y, rfl⟩
    | .ps a b c, h => by obtain ⟨x, rfl⟩ := ex_e h.1; obtain ⟨y, rfl⟩ := ex_e h.2.1; obtain ⟨z, rfl⟩ := ex_e h.2.2.1; exact ⟨add x y z, rfl⟩
    | .kk, h => h.elim
    | .w _, h => h.elim
    | .nx _, h => h.elim
  T_ex (hL : Large T) : Single.Ex T T := by have := tw_ex hL 1; rwa [twr_one] at this

/-! ## The order type -/
/-- The countable terms. -/
abbrev Cnt : Type := {x : CT // countable x = true}
/-- Their order. -/
def ltc (x y : Cnt) : Prop := lt x.1 y.1 = true
instance : DecidableRel ltc := fun x y => inferInstanceAs (Decidable (lt x.1 y.1 = true))
/-- The values, as an isomorphism with the ordinals below `lim T`. -/
def iso (hL : Large T) : ltc ≃r ((· < ·) : (Iio (lim T)) → (Iio (lim T)) → Prop) where
  toEquiv := Equiv.ofBijective (fun x => ⟨x.1.val T, (exists_iff hL).2 ⟨_, x.2, rfl⟩⟩)
    ⟨fun x y h => Subtype.ext (val_inj hL ((countable_iff hL).1 x.2).1 ((countable_iff hL).1 y.2).1 (congrArg Subtype.val h)),
      fun ⟨u, hu⟩ => by obtain ⟨x, h1, h2⟩ := (exists_iff hL).1 hu; exact ⟨⟨x, h1⟩, Subtype.ext h2⟩⟩
  map_rel_iff' {x y} := (lt_iff hL ((countable_iff hL).1 x.2).1 ((countable_iff hL).1 y.2).1).symm
theorem wo (hL : Large T) : IsWellOrder Cnt ltc :=
  haveI : IsWellOrder (Iio (lim T)) (· < ·) := isWellOrder_lt
  (iso hL).toRelEmbedding.isWellOrder
/-- **The computable order has type `sup_n |KP + Π_n-reflection|`.** -/
theorem type_eq (hL : Large T) : haveI := wo hL; Ordinal.type ltc = PTOω := by
  haveI := wo hL
  let f : ((· < ·) : (Iio (lim T)) → (Iio (lim T)) → Prop) ≃r ((· < ·) : (lim T).toType → (lim T).toType → Prop) := (enumIsoToType (lim T)).toRelIsoLT
  rw [Ordinal.type_eq.2 ⟨(iso hL).trans f⟩, type_toType, limit_claim hL]
end CT
end ROCF
