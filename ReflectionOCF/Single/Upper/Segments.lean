import ReflectionOCF.Single.Upper.Exprs
import ReflectionOCF.Single.Limit

/-!
# The countable values of height `n` have no gaps

`Va T n x`: `x` is a value of a term of height `n`. `va_hull`: all elements `< C(T↑↑n, 0)` of a hull `H_s(κ)` with `s ≤ C(T↑↑n, 0)`, `κ` a set of values, are values. `nogap`: every ordinal below a value `< Ω` is a value.
`lim_seg`: `lim T` is at most the least ordinal that is not a value `< Ω` of any height.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {n m : ℕ} {x y a b c : Tt} {α β γ η κ s u : Ordinal.{0}}

/-- `u` is a value of height `n`. -/
def Va (T : Ordinal.{0}) (n : ℕ) (u : Ordinal.{0}) : Prop := ∃ x, Lg T n x ∧ x.isO ∧ val T x = u

section
variable (hL : Large T)
include hL
theorem lg_mono (h : n ≤ m) : ∀ {x}, Lg T n x → Lg T m x
  | oo, _ => trivial
  | cons a b, ⟨g1, g2, g3, g4, g5⟩ => ⟨lg_mono h g1, lg_mono h g2, g3, g4.trans_le (tw h), g5⟩
  | ps a b c, ⟨g1, g2, g3, g4, g5, g6, g7⟩ => ⟨lg_mono h g1, lg_mono h g2, lg_mono h g3, g4, g5, g6, g7⟩
where tw {j k : ℕ} (h : j ≤ k) : twr T j ≤ twr T k := by
        induction h with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (right_le_opow _ hL.one)
theorem Va.mono (h : n ≤ m) (hu : Va T n u) : Va T m u := by obtain ⟨x, h1, h2, h3⟩ := hu; exact ⟨x, lg_mono hL h h1, h2, h3⟩
omit hL in
theorem Va.zero : Va T n 0 := ⟨oo, trivial, trivial, rfl⟩
theorem Va.suc (h : Va T n u) : Va T n (Order.succ u) := by
  obtain ⟨x, h1, h2, rfl⟩ := h
  obtain ⟨h3, h4⟩ := su_lg hL h1 h2 1
  exact ⟨_, h3, h4, val_succ hL _⟩
omit hL in
theorem g_pos {X Y : Set Ordinal.{0}} (h : G T X α) (hX : ∀ x ∈ X, 0 < x → x ∈ Y) : G T Y α := by
  induction h with
  | zero => exact .zero
  | step _ h1 h2 h3 _ h4 i1 i2 => exact .step i1 (hX _ h1 h2) h2 h3 i2 h4
theorem Va.app (h : G T {c | Va T n c} α) (hα : α < twr T n) (hu : Va T n u) : Va T n (C T α u) := by
  obtain ⟨x, h1, h2, rfl⟩ := hu
  obtain ⟨t, t1, rfl, _⟩ := tree_of (T := T) (n := n) (A := {c | Lg T n c ∧ c.isO ∧ c ≠ oo}) (fun c hc => hc)
    (g_pos h fun c ⟨x, h1, h2, h3⟩ h0 => ⟨x, ⟨h1, h2, fun e => by subst e; exact h0.ne h3⟩, h3⟩)
  have et := t1.ex hL
  obtain ⟨y, y1, y2, y3, _⟩ := nb_tree hL _ _ le_rfl h1 h2 _ et
  obtain ⟨l1, l2⟩ := Lst.nb hL et (h1.ltT hL h2)
  exact ⟨cons t y, ⟨t1, y1, y2, hα, by rw [y3]; exact l1⟩, trivial, by show C T (val T t) (val T y) = _; rw [y3]; exact l2⟩
/-- `K_n = C(T↑↑n, 0)`. -/
theorem tw_ex (n : ℕ) : Ex T (twr T n) := twr_G hL (X := univ) trivial n
theorem K_le (hη : Ex T η) (hγ : γ < T) (h : twr T n ≤ η) : C T (twr T n) 0 ≤ C T η γ := by
  have E := tw_ex hL n
  have T0 := hL.limit.pos
  rcases h.lt_or_eq with h | h
  · have h0 : η ≠ 0 := ((Ordinal.zero_le _).trans_lt h).ne'
    have hl := C_limit hL hη h0 hγ
    exact (C_closed hL hη hγ h (twr_G hL (X := Q (H T) (C T η γ)) (Q_lt hL.one (show (1 : Ordinal.{0}) < _ from hl.one_lt)) n) hl.pos).le
  · subst h
    rcases lt_or_ge γ (C T (twr T n) 0) with h | h
    · exact (C_const hL E hγ (Ordinal.zero_le _) h).le
    · exact h.trans (C_mem hL E hγ).1.le
theorem lt_K : ∀ {x}, Lg T n x → x.isO → val T x < C T (twr T n) 0
  | oo, _, _ => (C_mem hL (tw_ex hL n) hL.limit.pos).1
  | cons a b, h, _ => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := h
    refine C_closed hL (tw_ex hL n) hL.limit.pos g4 ((co_cf hL g1).2 fun c hc => H_sub hL.one (lt_Kc g1 hc)) (lt_K g2 g3)
where lt_Kc : ∀ {x}, Lg T n x → ∀ {c}, Cf x c → val T c < C T (twr T n) 0
  | cons a b, h, c, hc => by obtain rfl : c = cons a b := hc; exact lt_K h trivial
  | ps a b c', h, c, hc => by
    rcases hc with hc | rfl | hc
    exacts [lt_Kc h.1 hc, lt_K h.2.1 h.2.2.2.2.2.1, lt_Kc h.2.2.1 hc]
theorem va_hull (hs : s ≤ C T (twr T n) 0) (hκT : κ ≤ T) (hκ : ∀ x < κ, Va T n x) {x : Ordinal.{0}} (hx : x ∈ H T s (Iio κ)) : x < C T (twr T n) 0 → Va T n x := by
  refine H_ind hL.one (P := fun x => x < C T (twr T n) 0 → Va T n x) hx (fun x h _ => hκ x h) (fun _ => .zero) fun η γ h1 h0 h2 h3 => ?_
  have hη := h1.ex
  have hγ : γ < T := H_lt hL (Iio_subset_Iio hκT) h0
  have h4 : η < twr T n := not_le.1 fun h => absurd h3 (K_le hL hη hγ h).not_lt
  exact Va.app hL (h1.mono fun c hc _ => hc.1.2 (hc.2.trans_le hs)) h4 (h2 ((C_mem hL hη hγ).1.trans h3))
/-- **No gaps below `Ω`.** -/
theorem nogap (hu : Va T n u) (hΩ : u < C T T 0) {δ : Ordinal.{0}} (hδ : δ < u) : Va T n δ := by
  by_contra hn
  -- the least gap
  obtain ⟨κ, k1, k2⟩ : ∃ κ, ¬ Va T n κ ∧ ∀ x < κ, Va T n x :=
    ⟨sInf {κ | ¬ Va T n κ}, csInf_mem (s := {κ | ¬ Va T n κ}) ⟨δ, hn⟩, fun x hx => not_not.1 (notMem_of_lt_csInf' (s := {κ | ¬ Va T n κ}) hx)⟩
  have hκu : κ < u := (not_lt.1 fun h => hn (k2 δ h)).trans_lt hδ
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y, Va T n y ∧ κ < y ∧ y ≤ u ∧ ∀ v, Va T n v → v < y → v < κ := by
    have hm := csInf_mem (s := {v | Va T n v ∧ κ ≤ v}) ⟨u, hu, hκu.le⟩
    exact ⟨_, hm.1, lt_of_le_of_ne hm.2 fun e => k1 (e ▸ hm.1), csInf_le' ⟨hu, hκu.le⟩, fun v h1 h2 => not_le.1 fun h3 => notMem_of_lt_csInf' h2 ⟨h1, h3⟩⟩
  have hsu : ∀ v < κ, Order.succ v < κ := fun v hv => lt_of_le_of_ne (Order.succ_le_of_lt hv) fun e => k1 (e ▸ (k2 v hv).suc hL)
  have k0 : 0 < κ := Ordinal.pos_iff_ne_zero.2 fun e => k1 (e ▸ .zero)
  obtain ⟨x, h1, h2, rfl⟩ := y1
  have yT := h1.ltT hL h2
  cases x with
  | oo => exact absurd y2 (Ordinal.not_lt_zero _)
  | cons a b =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := id h1
    have hb : val T b < κ := y4 _ ⟨b, g2, g3, rfl⟩ (lt_arg hL h1)
    have bT := g2.ltT hL g3
    by_cases h0 : a = oo
    · subst h0
      rw [val_succ hL] at y2
      exact absurd (Order.succ_le_of_lt hb) y2.not_le
    have ea := g1.ex hL
    have aT : val T a < T := by
      by_contra h
      have := K_le (n := 1) hL ea bT (by rw [twr_one]; exact not_lt.1 h)
      rw [twr_one] at this
      exact absurd (this.trans y3) hΩ.not_le
    have a0 := g1.pos hL h0
    have aK := lt_K hL g1 ((g1.isO_iff hL).2 aT)
    have hlx : lx T (val T a) = 0 := by
      have := lx_mul hL.one (a := 0) a0 aT
      rwa [opow_zero, one_mul] at this
    have co := (C_mem hL ea bT).2.1
    have cκ : Co T κ (val T a) := co_in hL yT.le g1 co fun d hd hd' => by
      have hv := nd_V g1 hd
      exact y4 _ ⟨d, hv.1, by obtain ⟨_, _, _, rfl, _⟩ := hv; trivial, rfl⟩ hd'
    refine absurd (C_le hb cκ (Lv.iff.2 ⟨A.iff.2 ⟨fun _ => Own.pos0.2 fun v hv => ⟨_, trivial, Order.lt_succ v, hsu v hv⟩, fun α' h3 h4 => Own.pos0.2 fun v hv => ?_⟩, by rw [hlx]; exact Lv.zero⟩)) y2.not_le
    have a'T := h3.trans aT
    have va : Va T n α' := by
      by_cases h5 : α' = 0
      · rw [h5]; exact .zero
      · have h6 : α' ∈ H T α' (Iio κ) := (h4.digit hL.one a'T h5).1
        exact va_hull hL (h3.trans aK).le (y2.trans yT).le k2 h6 (h3.trans aK)
    have e' : Ex T α' := G.of_lt a'T trivial
    have vT := hv.trans (y2.trans yT)
    obtain ⟨m1, m2, m3⟩ := C_mem hL e' vT
    refine ⟨C T α' v, Lv.up hL.one hL.limit _ _ _ ((Ordinal.zero_le _).trans_lt m1) (m2.inter hL.one e'.mc) m3, m1, ?_⟩
    refine y4 _ (Va.app hL (G.of_lt a'T va) (h3.trans g4) (k2 v hv)) (C_closed hL ea bT h3 (h4.mono fun c hc _ => Q_mono hL.one y2.le hc.1) (hv.trans y2))
  | _ => exact h2.elim

omit hL in
theorem g_sup {P : ℕ → Set Ordinal.{0}} (hP : ∀ i j, i ≤ j → P i ⊆ P j) (h : G T {c | ∃ n, c ∈ P n} η) : ∃ n, G T (P n) η := by
  induction h with
  | zero => exact ⟨0, .zero⟩
  | step _ h1 h2 h3 _ h4 i1 i2 =>
    obtain ⟨i, g1⟩ := i1; obtain ⟨j, g2⟩ := h1; obtain ⟨k, g3⟩ := i2
    exact ⟨max i (max j k), .step (g1.mono fun c hc _ => hP _ _ (le_max_left _ _) hc) (hP _ _ ((le_max_left _ _).trans (le_max_right _ _)) g2) h2 h3
      (g3.mono fun c hc _ => hP _ _ ((le_max_right _ _).trans (le_max_right _ _)) hc) h4⟩
theorem ex_tw (h : Ex T η) : ∃ n, η < twr T n := by
  induction h with
  | zero => exact ⟨0, zero_lt_one⟩
  | @step a b c _ _ _ h3 _ h4 i1 _ =>
    obtain ⟨n, h⟩ := i1
    exact ⟨n + 1, (lt_succ_pow hL.one h3 h4).trans_le (opow_le_opow_right hL.limit.pos (Order.succ_le_of_lt h))⟩
omit hL in
theorem va_hull_T (hL : Large T) (hκT : κ ≤ T) (hκ : ∀ x < κ, ∃ n, Va T n x) {x : Ordinal.{0}} (hx : x ∈ H T T (Iio κ)) : ∃ n, Va T n x := by
  refine H_ind hL.one (P := fun x => ∃ n, Va T n x) hx (fun x h => hκ x h) ⟨0, .zero⟩ fun η γ h1 h0 h2 => ?_
  obtain ⟨i, g1⟩ := g_sup (P := fun n => {c | Va T n c}) (fun i j h c hc => Va.mono hL h hc) (h1.mono (Y := {c | ∃ n, c ∈ {c | Va T n c}}) fun c hc _ => hc.1.2)
  obtain ⟨j, g2⟩ := ex_tw hL h1.ex
  obtain ⟨k, g3⟩ := h2
  exact ⟨max i (max j k), Va.app hL (g1.mono fun c hc _ => Va.mono hL (le_max_left _ _) hc) (g2.trans_le (lg_mono.tw hL ((le_max_left _ _).trans (le_max_right _ _)))) (g3.mono hL ((le_max_right _ _).trans (le_max_right _ _)))⟩
/-- `lim T ≤ B`, if all values `< Ω` are `< B`. -/
theorem lim_seg {B : Ordinal.{0}} (hB : ∀ n, ∀ u, Va T n u → u < C T T 0 → u < B) : lim T ≤ B := by
  have ΩT : C T T 0 < T := C_lt hL (by have := tw_ex hL 1; rwa [twr_one] at this) hL.limit.pos
  obtain ⟨κ, k1, k2⟩ : ∃ κ, ¬ (∃ n, Va T n κ ∧ κ < C T T 0) ∧ ∀ x < κ, ∃ n, Va T n x ∧ x < C T T 0 :=
    ⟨sInf {κ | ¬ ∃ n, Va T n κ ∧ κ < C T T 0}, csInf_mem (s := {κ | ¬ ∃ n, Va T n κ ∧ κ < C T T 0}) ⟨C T T 0, fun ⟨_, _, h⟩ => lt_irrefl _ h⟩,
      fun x hx => not_not.1 (notMem_of_lt_csInf' (s := {κ | ¬ ∃ n, Va T n κ ∧ κ < C T T 0}) hx)⟩
  have hκ : κ ≤ C T T 0 := not_lt.1 fun h => by obtain ⟨_, _, h⟩ := k2 _ h; exact lt_irrefl _ h
  have h1 : lim T ≤ κ := csInf_le' (s := {κ | ∀ x ∈ H T T (Iio κ), x < C T T 0 → x < κ}) fun x hx hΩ => by
    obtain ⟨n, h⟩ := va_hull_T hL (hκ.trans ΩT.le) (fun x hx => (k2 x hx).imp fun _ h => h.1) hx
    by_contra h2
    rcases (not_lt.1 h2).lt_or_eq with h3 | rfl
    · exact k1 ⟨n, nogap hL h hΩ h3, h3.trans hΩ⟩
    · exact k1 ⟨n, h, hΩ⟩
  exact h1.trans (le_of_forall_lt fun x hx => by obtain ⟨n, h, h'⟩ := k2 x hx; exact hB n x h h')
end
end ROCF.Single.Ct
