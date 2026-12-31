import ReflectionOCF.Single.NormalForm

/-!
# Arguments of `C` for collapses

`α = ρ + T^γ` with `T^γ ∣ ρ` and `γ` in the class `Su` (last coefficients are successors, hereditarily). `bd T γ u`: a bound below `γ` of all `δ < γ` with coefficients `≤ u`.
A collapse of `C(ρ + T^γ, β)` with stage code `u` gets the argument `ρ + T^(bd γ u)·(u+1) + T^γ'`, `γ' ≤ bd γ u`. `close`: it is closed under all `C(α, ·)` with coefficients of `α` at most `u`,
as far as the values are below `C(ρ + T^γ, β)`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
open Own (NP)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {X Y : Set Ordinal.{0}}

/-- Closed under `1`, successors and predecessors (below `T`). -/
structure Cls (T : Ordinal.{0}) (X : Set Ordinal.{0}) : Prop where
  s : SuccCl T X
  p : ∀ x < T, Order.succ x ∈ X → x ∈ X

section
variable (hT : 1 < T)
include hT
theorem dvd_low {a e x : Ordinal.{0}} (h0 : x ≠ 0) (hx : x < T ^ Order.succ a) (h : T ^ e ∣ x) : e ≤ a := by
  by_contra h1
  exact absurd (le_of_dvd h0 h) (not_le.2 (hx.trans_le (opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt (not_le.1 h1)))))
/-- Two multiples of `T^e`: there is room for `T^e`. -/
theorem dvd_room {e a c q : Ordinal.{0}} (h : e ≤ a) (hc : c < T ^ a) (hd : T ^ e ∣ c) (hq : q < T ^ e) : c + q < T ^ a := by
  obtain ⟨x, rfl⟩ := hd
  obtain ⟨y, hy⟩ : T ^ e ∣ T ^ a := opow_dvd_opow T h
  rw [hy] at hc ⊢
  have h1 : x < y := (mul_lt_mul_iff_left (Tpos hT e)).1 hc
  calc T ^ e * x + q < T ^ e * x + T ^ e := (add_lt_add_iff_left _).2 hq
    _ = T ^ e * Order.succ x := (mul_succ _ _).symm
    _ ≤ _ := mul_le_mul_left' (Order.succ_le_of_lt h1) _
/-- Normal forms split at a multiple of `T^e`. -/
theorem G.split {ρ e q : Ordinal.{0}} (hρ : G T univ ρ) (hd : T ^ e ∣ ρ) (hq : q < T ^ e) : G T X (ρ + q) ↔ G T X ρ ∧ G T X q := by
  induction hρ with
  | zero => rw [zero_add]; exact ⟨fun h => ⟨.zero, h⟩, fun h => h.2⟩
  | @step a b c ga _ h2 h3 gc h4 _ ih =>
    have h0 : T ^ a * b + c ≠ 0 := ((Tpos hT a).trans_le (le_step hT h2)).ne'
    have hea := dvd_low hT h0 (lt_succ_pow hT h3 h4) hd
    have hc : T ^ e ∣ c := (dvd_add_iff (Dvd.dvd.mul_right (opow_dvd_opow T hea) b)).1 hd
    have h5 := dvd_room hT hea h4 hc hq
    rw [add_assoc]
    constructor
    · intro h
      obtain ⟨g1, g2, g3⟩ := h.inv hT h2 h3 h5 rfl
      obtain ⟨g4, g5⟩ := (ih hc).1 g3
      exact ⟨.step g1 g2 h2 h3 g4 h4, g5⟩
    · rintro ⟨h, h'⟩
      obtain ⟨g1, g2, g3⟩ := h.inv hT h2 h3 h4 rfl
      exact .step g1 g2 h2 h3 ((ih hc).2 ⟨g3, h'⟩) h5
theorem G.mul {e d : Ordinal.{0}} (h0 : 0 < d) (hd : d < T) : G T X (T ^ e * d) ↔ G T X e ∧ d ∈ X := by
  constructor
  · intro h
    obtain ⟨g1, g2, _⟩ := h.inv hT (a := e) (b := d) (c := 0) h0 hd (Tpos hT e) (add_zero _).symm
    exact ⟨g1, g2⟩
  · rintro ⟨h1, h2⟩
    have := G.step h1 h2 h0 hd .zero (Tpos hT e); rwa [add_zero] at this
theorem G.snoc {ρ e d : Ordinal.{0}} (hρ : G T univ ρ) (hd : T ^ Order.succ e ∣ ρ) (h0 : 0 < d) (h1 : d < T) : G T X (ρ + T ^ e * d) ↔ G T X ρ ∧ G T X e ∧ d ∈ X := by
  rw [G.split hT hρ hd, G.mul hT h0 h1]
  rw [opow_succ]; exact (mul_lt_mul_iff_left (Tpos hT e)).2 h1
/-- The coefficient of `T^e` in a multiple of `T^e`. -/
theorem G.last {ρ e : Ordinal.{0}} (hρ : G T univ ρ) (hd : T ^ e ∣ ρ) : ∃ ρ1 c, ρ = ρ1 + T ^ e * c ∧ T ^ Order.succ e ∣ ρ1 ∧ c < T ∧ G T univ ρ1 := by
  induction hρ with
  | zero => exact ⟨0, 0, by simp, dvd_zero _, zero_lt_one.trans hT, .zero⟩
  | @step a b c ga _ h2 h3 gc h4 _ ih =>
    have h0 : T ^ a * b + c ≠ 0 := ((Tpos hT a).trans_le (le_step hT h2)).ne'
    have hea := dvd_low hT h0 (lt_succ_pow hT h3 h4) hd
    have hc : T ^ e ∣ c := (dvd_add_iff (Dvd.dvd.mul_right (opow_dvd_opow T hea) b)).1 hd
    rcases hea.eq_or_lt with rfl | hea
    · have : c = 0 := by by_contra h; exact absurd (le_of_dvd h hc) (not_le.2 h4)
      subst this
      exact ⟨0, b, by rw [zero_add, add_zero], dvd_zero _, h3, .zero⟩
    · obtain ⟨ρ1, d, rfl, g1, g2, g3⟩ := ih hc
      refine ⟨T ^ a * b + ρ1, d, (add_assoc _ _ _).symm, dvd_add (Dvd.dvd.mul_right (opow_dvd_opow T (Order.succ_le_of_lt hea)) _) g1, g2, ?_⟩
      exact .step ga trivial h2 h3 g3 ((le_add_right _ _).trans_lt h4)
theorem G.addp (hl : IsLimit T) (hX : Cls T X) {ρ e : Ordinal.{0}} (hρ : G T univ ρ) (hd : T ^ e ∣ ρ) : G T X (ρ + T ^ e) ↔ G T X ρ ∧ G T X e := by
  obtain ⟨ρ1, c, rfl, h1, h2, h3⟩ := G.last hT hρ hd
  have e1 : ρ1 + T ^ e * c + T ^ e = ρ1 + T ^ e * Order.succ c := by rw [add_assoc, mul_succ]
  rw [e1, G.snoc hT h3 h1 (Ordinal.succ_pos c) (hl.succ_lt h2)]
  rcases eq_or_ne c 0 with rfl | h0
  · rw [mul_zero, add_zero, Ordinal.succ_zero]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hX.s.1⟩⟩
  · rw [G.snoc hT h3 h1 (Ordinal.pos_iff_ne_zero.2 h0) h2]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, hX.p c h2 h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, hX.s.2 c h.1.2.2 h2⟩⟩
end
theorem Cls.univ : Cls T univ := ⟨⟨trivial, fun _ _ _ => trivial⟩, fun _ _ _ => trivial⟩
theorem Cls.Iio {S : Ordinal.{0}} (hS : IsLimit S) : Cls T (Iio S) := ⟨⟨hS.one_lt, fun x hx _ => hS.succ_lt hx⟩, fun x _ hx => (Order.lt_succ x).trans hx⟩
theorem Cls.inter (h : Cls T X) (h' : Cls T Y) : Cls T (X ∩ Y) :=
  ⟨⟨⟨h.s.1, h'.s.1⟩, fun x hx hT => ⟨h.s.2 x hx.1 hT, h'.s.2 x hx.2 hT⟩⟩, fun x hT hx => ⟨h.p x hT hx.1, h'.p x hT hx.2⟩⟩

/-! ## The class `Su` and the bound -/
inductive Su (T : Ordinal.{0}) : Ordinal.{0} → Prop
  | zero : Su T 0
  | add {ρ e} : Su T e → G T univ ρ → T ^ e ∣ ρ → Su T (ρ + T ^ e)
structure Bd (T γ u b : Ordinal.{0}) : Prop where
  lt : b < γ
  bd : ∀ δ < γ, G T (Iic u) δ → δ ≤ b
  mem : ∀ X, Cls T X → u ∈ X → G T X γ → G T X b
  back : ∀ X, Cls T X → G T X b → G T X γ
section
variable (hT : 1 < T) (hl : IsLimit T)
include hT hl
theorem Su.ex {γ : Ordinal.{0}} (h : Su T γ) : G T univ γ := by
  induction h with
  | zero => exact .zero
  | add _ h1 h2 i => exact (G.addp hT hl .univ h1 h2).2 ⟨h1, i⟩
theorem Su.succ {γ : Ordinal.{0}} (h : G T univ γ) : Su T (Order.succ γ) := by
  have := Su.add (T := T) .zero h (by rw [opow_zero]; exact one_dvd γ); rwa [opow_zero] at this
theorem G.succ (hX : Cls T X) {γ : Ordinal.{0}} (h : G T X γ) : G T X (Order.succ γ) := by
  have := (G.addp hT hl hX (h.mono fun _ _ _ => trivial) (e := 0) (by rw [opow_zero]; exact one_dvd γ)).2 ⟨h, .zero⟩; rwa [opow_zero] at this
/-- What is below `ρ + T^e` with coefficients `≤ u`. -/
theorem below {ρ e u b δ : Ordinal.{0}} (hρ : G T univ ρ) (hd : T ^ e ∣ ρ) (hb : ∀ δ < e, G T (Iic u) δ → δ ≤ b) (h : δ < ρ + T ^ e) (h1 : G T (Iic u) δ) :
    δ < ρ + T ^ b * Order.succ u := by
  have h0 : 0 < T ^ b * Order.succ u := mul_pos (Tpos hT b) (Ordinal.succ_pos u)
  rcases le_or_gt δ ρ with h2 | h2
  · exact h2.trans_lt (lt_add_of_pos_right _ h0)
  obtain ⟨q, rfl⟩ : ∃ q, δ = ρ + q := ⟨δ - ρ, (Ordinal.add_sub_cancel_of_le h2.le).symm⟩
  have h3 := (add_lt_add_iff_left ρ).1 h
  refine (add_lt_add_iff_left ρ).2 ?_
  have h4 := ((G.split hT hρ hd h3).1 h1).2
  cases h4 with
  | zero => exact h0
  | @step a c r g1 g2 g3 g4 g5 g6 =>
    have h5 : a < e := (opow_lt_opow_iff_right hT).1 ((le_step hT g3).trans_lt h3)
    rcases (hb a h5 g1).lt_or_eq with h6 | rfl
    · exact (lt_succ_pow hT g4 g6).trans_le ((opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt h6)).trans (le_mul_left _ (Ordinal.succ_pos u)))
    · calc T ^ a * c + r < T ^ a * c + T ^ a := (add_lt_add_iff_left _).2 g6
        _ = T ^ a * Order.succ c := (mul_succ _ _).symm
        _ ≤ _ := mul_le_mul_left' (Order.succ_le_succ g2) _
theorem Su.bd_ex {γ u : Ordinal.{0}} (h : Su T γ) (h0 : γ ≠ 0) (hu : u < T) : ∃ b, Bd T γ u b := by
  induction h with
  | zero => exact absurd rfl h0
  | @add ρ e he h1 h2 ih =>
    rcases eq_or_ne e 0 with rfl | h3
    · refine ⟨ρ, ?_, fun δ hδ _ => ?_, fun X hX _ h => ((G.addp hT hl hX h1 h2).1 h).1, fun X hX h => (G.addp hT hl hX h1 h2).2 ⟨h, .zero⟩⟩
      · exact lt_add_of_pos_right _ (Tpos hT _)
      · rw [opow_zero] at hδ; exact Order.lt_succ_iff.1 hδ
    · obtain ⟨b, hb⟩ := ih h3
      refine ⟨ρ + T ^ b * Order.succ u, ?_, fun δ hδ h => (ROCF.Single.below hT hl h1 h2 hb.bd hδ h).le, fun X hX hu' h => ?_, fun X hX h => ?_⟩
      · refine (add_lt_add_iff_left _).2 (lt_of_lt_of_le ?_ (opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt hb.lt)))
        rw [opow_succ]; exact (mul_lt_mul_iff_left (Tpos hT b)).2 (hl.succ_lt hu)
      · obtain ⟨g1, g2⟩ := (G.addp hT hl hX h1 h2).1 h
        exact (G.snoc hT h1 ((opow_dvd_opow T (Order.succ_le_of_lt hb.lt)).trans h2) (Ordinal.succ_pos u) (hl.succ_lt hu)).2 ⟨g1, hb.mem X hX hu' g2, hX.s.2 u hu' hu⟩
      · obtain ⟨g1, g2, _⟩ := (G.snoc hT h1 ((opow_dvd_opow T (Order.succ_le_of_lt hb.lt)).trans h2) (Ordinal.succ_pos u) (hl.succ_lt hu)).1 h
        exact (G.addp hT hl hX h1 h2).2 ⟨g1, hb.back X hX g2⟩
end
open Classical in
def bd (T γ u : Ordinal.{0}) : Ordinal.{0} := if h : ∃ b, Bd T γ u b then h.choose else 0
/-- The argument of a collapse, without the last term. -/
def nr (T ρ γ u : Ordinal.{0}) : Ordinal.{0} := ρ + T ^ bd T γ u * Order.succ u
/-- `ρ + T^γ` is an argument of a regular collapse. -/
structure Ar (T ρ γ : Ordinal.{0}) : Prop where
  r : G T univ ρ
  g : Su T γ
  d : T ^ γ ∣ ρ
section
variable (hT : 1 < T) (hl : IsLimit T) {ρ γ γ' u : Ordinal.{0}}
include hT hl
theorem bd_spec (h : Su T γ) (h0 : γ ≠ 0) (hu : u < T) : Bd T γ u (bd T γ u) := by
  have := h.bd_ex hT hl h0 hu; unfold bd; rw [dif_pos this]; exact this.choose_spec
theorem Ar.ex (h : Ar T ρ γ) : G T univ (ρ + T ^ γ) := (G.addp hT hl .univ h.r h.d).2 ⟨h.r, h.g.ex hT hl⟩
theorem Ar.nr_mem (h : Ar T ρ γ) (h0 : γ ≠ 0) (hu : u < T) (hX : Cls T X) (h1 : G T X ρ) (h2 : G T X γ) (h3 : u ∈ X) : G T X (nr T ρ γ u) := by
  have hb := bd_spec hT hl h.g h0 hu
  exact (G.snoc hT h.r ((opow_dvd_opow T (Order.succ_le_of_lt hb.lt)).trans h.d) (Ordinal.succ_pos u) (hl.succ_lt hu)).2 ⟨h1, hb.mem X hX h3 h2, hX.s.2 u h3 hu⟩
theorem Ar.nr_back (h : Ar T ρ γ) (h0 : γ ≠ 0) (hu : u < T) (hX : Cls T X) (h1 : G T X (nr T ρ γ u)) : G T X ρ ∧ G T X γ ∧ u ∈ X := by
  have hb := bd_spec hT hl h.g h0 hu
  obtain ⟨g1, g2, g3⟩ := (G.snoc hT h.r ((opow_dvd_opow T (Order.succ_le_of_lt hb.lt)).trans h.d) (Ordinal.succ_pos u) (hl.succ_lt hu)).1 h1
  exact ⟨g1, hb.back X hX g2, hX.p u hu g3⟩
theorem Ar.next (h : Ar T ρ γ) (h0 : γ ≠ 0) (hu : u < T) (h1 : Su T γ') (h2 : γ' ≤ bd T γ u) : Ar T (nr T ρ γ u) γ' := by
  have hb := bd_spec hT hl h.g h0 hu
  refine ⟨h.nr_mem hT hl h0 hu .univ h.r (h.g.ex hT hl) trivial, h1, ?_⟩
  exact dvd_add ((opow_dvd_opow T (h2.trans hb.lt.le)).trans h.d) (Dvd.dvd.mul_right (opow_dvd_opow T h2) _)
theorem Ar.lt (h : Ar T ρ γ) (h0 : γ ≠ 0) (hu : u < T) (h2 : γ' ≤ bd T γ u) : nr T ρ γ u + T ^ γ' < ρ + T ^ γ := by
  have hb := bd_spec hT hl h.g h0 hu
  unfold nr; rw [add_assoc]
  refine (add_lt_add_iff_left _).2 ?_
  calc T ^ bd T γ u * Order.succ u + T ^ γ' ≤ T ^ bd T γ u * Order.succ u + T ^ bd T γ u := (add_le_add_iff_left _).2 (opow_le_opow_right (zero_lt_one.trans hT) h2)
    _ = T ^ bd T γ u * Order.succ (Order.succ u) := (mul_succ _ _).symm
    _ < T ^ bd T γ u * T := (mul_lt_mul_iff_left (Tpos hT _)).2 (hl.succ_lt (hl.succ_lt hu))
    _ = T ^ Order.succ (bd T γ u) := (opow_succ _ _).symm
    _ ≤ _ := opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt hb.lt)
omit hl in
theorem nr_gt : u < nr T ρ γ u := (Order.lt_succ u).trans_le ((le_mul_right _ (Tpos hT _)).trans (le_add_left _ _))
end

/-! ## Values -/
section
variable (hL : Large T)
include hL
/-- `C(α, β)` with `α` above its value is closed under `ω^x`. -/
theorem C_eps {α β : Ordinal.{0}} (hα : Ex T α) (h0 : 0 < α) (hβ : β < T) (h : ∀ x < C T α β, x < α) : IsLimit (C T α β) ∧ ∀ x < C T α β, ω ^ x < C T α β := by
  have h1 := (C_mem hL hα hβ).1
  have hv := C_lt hL hα hβ
  refine ⟨isLimit_iff.2 ⟨((Ordinal.zero_le _).trans_lt h1).ne', Order.isSuccPrelimit_of_succ_lt fun a ha => ?_⟩, fun x hx => ?_⟩
  · have := C_closed hL hα hβ h0 .zero ha; rwa [C_zero] at this
  · have := C_closed hL hα hβ (h x hx) (G.of_lt (hx.trans hv) (Q_lt hL.one hx)) hx
    rw [C_low hL le_rfl (hx.trans hv)] at this
    exact (le_add_left _ _).trans_lt this
omit hL in
theorem np_eps {κ : Ordinal.{0}} (h : IsLimit κ ∧ ∀ x < κ, ω ^ x < κ) : NP κ := by
  intro a ha b hb
  have h1 := h.1.succ_lt (max_lt ha hb)
  refine lt_trans ?_ (h.2 _ h1)
  exact Own.np_pow _ _ ((Order.lt_succ_of_le (le_max_left a b)).trans_le (right_le_opow _ one_lt_omega0)) _ ((Order.lt_succ_of_le (le_max_right a b)).trans_le (right_le_opow _ one_lt_omega0))
theorem pred_mem {s κ x : Ordinal.{0}} (hκ : κ ≤ T) (hx : x < T) (h : Order.succ x ∈ H T s (Iio κ)) : x ∈ H T s (Iio κ) := by
  rcases lt_or_ge (Order.succ x) κ with h1 | h1
  · exact H_sub hL.one ((Order.lt_succ x).trans h1)
  · have hl : Lst T 0 x := fun β hβ e => by rw [C_zero, C_zero] at e; exact hβ.ne (Order.succ_injective e)
    exact ((H_normal hL hκ .zero hx hl (by rw [C_zero]; exact h1)).1 (by rw [C_zero]; exact h)).2
theorem succ_mem {s κ x : Ordinal.{0}} (h : x ∈ H T s (Iio κ)) : Order.succ x ∈ H T s (Iio κ) := by rw [← C_zero (T := T)]; exact h_C hL.one .zero h
/-- `c` does not help to generate itself. -/
theorem self_mem {c κ : Ordinal.{0}} (h : c ∈ H T (Order.succ c) (Iio κ)) : c ∈ H T c (Iio κ) := by
  by_contra h0
  refine h0 (H_ind hL.one (P := fun x => x ∈ H T c (Iio κ)) h (fun x h => H_sub hL.one h) (h_zero hL.one) fun η γ h1 _ h2 => h_C hL.one (h1.mono fun x hx _ => ⟨hx.1.2, ?_⟩) h2)
  have h5 : x ≤ c := Order.lt_succ_iff.1 (show x < Order.succ c from hx.2)
  exact h5.lt_of_ne fun e => h0 (by have h6 : x ∈ H T c (Iio κ) := hx.1.2; rw [e] at h6; exact h6)
theorem Q_cls {κ : Ordinal.{0}} (hκ : IsLimit κ) (h : κ ≤ T) : Cls T (Q (H T) κ) :=
  ⟨Q_succ hL.one hκ, fun x hx h1 => self_mem hL (pred_mem hL h hx h1)⟩
theorem one_mem {s κ : Ordinal.{0}} : (1 : Ordinal.{0}) ∈ H T s (Iio κ) := by rw [← Ordinal.succ_zero]; exact succ_mem hL (h_zero hL.one)
theorem H_cls {S κ : Ordinal.{0}} (hS : IsLimit S) (h : κ ≤ T) : Cls T (H T S (Iio κ) ∩ Iio S) :=
  Cls.inter ⟨⟨one_mem hL, fun x hx _ => succ_mem hL hx⟩, fun x hx h1 => pred_mem hL h hx h1⟩ (.Iio hS)

/-- **Closure of collapses.** `κ` is a value with the argument `nr ρ γ u + T^γ'`, below `C(ρ + T^γ, β)`. -/
theorem close {ρ γ γ' u β β' κ α δ : Ordinal.{0}} (hA : Ar T ρ γ) (h0 : γ ≠ 0) (hu : u < T) (hA' : Ar T (nr T ρ γ u) γ') (hβ : β < T) (hβ' : β' < T)
    (hκ : κ = C T (nr T ρ γ u + T ^ γ') β') (h1 : β < κ) (h2 : Co T κ (ρ + T ^ γ)) (hα : G T (Iic u) α) (h3 : Co T κ α) (h4 : δ < κ) (h5 : C T α δ < C T (ρ + T ^ γ) β) : C T α δ < κ := by
  have hT := hL.one; have hl := hL.limit
  have E := hA.ex hT hl; have E' := hA'.ex hT hl
  have hκT : κ < T := hκ ▸ C_lt hL E' hβ'
  have hδ := h4.trans hκT
  rcases lt_trichotomy α (ρ + T ^ γ) with h6 | rfl | h6
  · have h7 := (below hT hl hA.r hA.d (bd_spec hT hl hA.g h0 hu).bd h6 hα).le.trans_lt (lt_add_of_pos_right (nr T ρ γ u) (Tpos hT γ'))
    subst hκ; exact C_closed hL E' hβ' h7 h3 h4
  · by_contra h7
    exact absurd h5 (C_le_val hL E hδ (h1.trans_le (not_lt.1 h7))).not_lt
  · by_contra h7
    have h7 := not_lt.1 h7
    exact absurd h5 (C_closed hL hα.ex hδ h6 (h2.mono hT h7) (h1.trans_le h7)).not_lt
theorem G.T_add {a : Ordinal.{0}} (ha : a < T) (h1 : 1 ∈ X) (h : a ∈ X) : G T X (T + a) := by
  have := G.step (T := T) (X := X) (G.of_lt hL.one h1) h1 zero_lt_one hL.one (G.of_lt ha h) (by rw [opow_one]; exact ha)
  rwa [opow_one, mul_one] at this

/-! ## Codes of stages -/
/-- `Rs Λ a`: increasing in `a < Λ`. -/
def Rs (T Λ a : Ordinal.{0}) : Ordinal.{0} := C T (T + a) Λ
/-- Code of the stage `(a, d)`. -/
def Us (T Λ a d : Ordinal.{0}) : Ordinal.{0} := C T d (Rs T Λ a)
variable {Λ a a' d d' : Ordinal.{0}} (hΛ : Λ < T)
include hΛ
theorem Rs_gt (ha : a < Λ) : Λ < Rs T Λ a ∧ Rs T Λ a < T ∧ IsLimit (Rs T Λ a) ∧ ∀ x < Rs T Λ a, ω ^ x < Rs T Λ a := by
  have E : Ex T (T + a) := G.T_add hL (ha.trans hΛ) trivial trivial
  have h1 := C_lt hL E hΛ
  exact ⟨(C_mem hL E hΛ).1, h1, C_eps hL E (hL.limit.pos.trans_le (le_add_right _ _)) hΛ fun x hx => (hx.trans h1).trans_le (le_add_right _ _)⟩
theorem Us_eq (ha : a < Λ) (hd : d < Λ) : Us T Λ a d = Rs T Λ a + ω ^ d := C_low hL (hd.trans (Rs_gt hL hΛ ha).1).le (Rs_gt hL hΛ ha).2.1
theorem Rs_lt (h : a < a') (ha' : a' < Λ) : Rs T Λ a < Rs T Λ a' := by
  have E : Ex T (T + a') := G.T_add hL (ha'.trans hΛ) trivial trivial
  have g := Rs_gt hL hΛ ha'
  exact C_closed hL E hΛ ((add_lt_add_iff_left _).2 h) (G.T_add hL ((h.trans ha').trans hΛ) (Q_lt hL.one g.2.2.1.one_lt) (Q_lt hL.one ((h.trans ha').trans g.1))) g.1
theorem Rs_le (h : a ≤ a') (ha' : a' < Λ) : Rs T Λ a ≤ Rs T Λ a' := h.lt_or_eq.elim (fun h => (Rs_lt hL hΛ h ha').le) fun h => h ▸ le_rfl
theorem Us_lt_Rs (h : a < a') (ha' : a' < Λ) (hd : d < Λ) : Us T Λ a d < Rs T Λ a' := by
  have g := Rs_gt hL hΛ ha'
  rw [Us_eq hL hΛ (h.trans ha') hd]
  refine lt_of_le_of_lt ?_ (np_eps g.2.2 _ (Rs_lt hL hΛ h ha') _ (g.2.2.2 d (hd.trans g.1)))
  exact Ordinal.add_le_nadd _ _
theorem Rs_lt_Us (ha : a < Λ) (hd : d < Λ) : Rs T Λ a < Us T Λ a d := by rw [Us_eq hL hΛ ha hd]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
theorem Us_T (ha : a < Λ) (hd : d < Λ) : Us T Λ a d < T := C_lt hL (G.of_lt (hd.trans hΛ) trivial) (Rs_gt hL hΛ ha).2.1
/-- Codes of different stages are at a distance of at least `ω`. -/
theorem Us_lt (h : a < a' ∨ a = a' ∧ d < d') (ha' : a' < Λ) (hd : d < Λ) (hd' : d' < Λ) : Us T Λ a d + ω ≤ Us T Λ a' d' := by
  rcases h with h | ⟨rfl, h⟩
  · refine le_trans ?_ (Rs_lt_Us hL hΛ ha' hd').le
    have g := Rs_gt hL hΛ ha'
    refine ((Ordinal.add_le_nadd _ _).trans_lt (np_eps g.2.2 _ (Us_lt_Rs hL hΛ h ha' hd) _ ?_)).le
    have := g.2.2.2 1 g.2.2.1.one_lt; rwa [opow_one] at this
  · rw [Us_eq hL hΛ ha' hd, Us_eq hL hΛ ha' hd', add_assoc]
    refine (add_le_add_iff_left _).2 (le_trans ?_ (opow_le_opow_right omega0_pos (Order.succ_le_of_lt h)))
    rcases eq_or_ne d 0 with rfl | h0
    · rw [opow_zero, one_add_omega0, Ordinal.succ_zero, opow_one]
    · have h1 : ω ≤ ω ^ d := left_le_opow _ (Ordinal.pos_iff_ne_zero.2 h0)
      calc ω ^ d + ω ≤ ω ^ d + ω ^ d := (add_le_add_iff_left _).2 h1
        _ = ω ^ d * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
        _ ≤ ω ^ d * ω := mul_le_mul_left' (nat_lt_omega0 2).le _
        _ = _ := (opow_succ _ _).symm
end

/-! ## Sums and powers in hulls -/
section
variable (hL : Large T) {S κ : Ordinal.{0}}
include hL
theorem mem_add {A y : Ordinal.{0}} (hA : A ∈ H T S (Iio κ)) (hAT : A < T) (hy : y ∈ H T S (Iio κ)) (hyS : y < S) (h : y ≤ A) : A + ω ^ y ∈ H T S (Iio κ) := by
  rw [← C_low hL h hAT]; exact h_C hL.one (G.of_lt (h.trans_lt hAT) ⟨hy, hyS⟩) hA
theorem mem_pow {y : Ordinal.{0}} (hyT : y < T) (hy : y ∈ H T S (Iio κ)) (hyS : y < S) : ω ^ y ∈ H T S (Iio κ) := by
  rcases (right_le_opow y one_lt_omega0).lt_or_eq with h | h
  · have := mem_add hL hy hyT hy hyS le_rfl
    rwa [add_absorp h le_rfl] at this
  · rwa [← h]
end
end ROCF.Single
