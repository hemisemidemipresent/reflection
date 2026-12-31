import ReflectionOCF.Single.Values

/-!
# The limit of the Degrees of Reflection OCF

`lim T`: the least `κ` such that all countable elements of the hull of `κ` (with all stages `< T`) are below `κ`. `lim_closed`, `lim_lt`: it is such a point, and countable.

`LimitClaim T` is the statement `lim T = |KP + Π_ω-reflection|`. It is only a definition here. `PTOω ≤ lim T` is proved in
`Single.LowerBound` (`PTOω_le_lim`), `lim T ≤ PTOω` in `Single.Upper.UpperBound` (`lim_le_PTOω`), and `LimitClaim T` for `Large T` is `limit_claim`.
-/
noncomputable section
open Ordinal Cardinal Set
namespace ROCF.Single
open Own (Pos)
variable {T : Ordinal.{0}}
/-- The limit of the countable values. -/
def lim (T : Ordinal.{0}) : Ordinal.{0} := sInf {κ | ∀ x ∈ H T T (Iio κ), x < C T T 0 → x < κ}
theorem lim_closed {x : Ordinal.{0}} (h : x ∈ H T T (Iio (lim T))) (hx : x < C T T 0) : x < lim T :=
  csInf_mem (s := {κ | ∀ x ∈ H T T (Iio κ), x < C T T 0 → x < κ}) ⟨C T T 0, fun _ _ h => h⟩ x h hx
theorem lim_lt (hL : Large T) : lim T < C T T 0 := by
  have hΩ := (C_T_rg hL hL.limit.pos).2
  have hb : ∀ γ < C T T 0, ∃ b < C T T 0, ∀ x ∈ H T T (Iio γ), x < C T T 0 → x < b := by
    intro γ hγ
    obtain ⟨b, hb, h⟩ := hΩ.sup ((mk_Tm γ.toType).trans_lt (by rw [mk_toType]; exact hΩ.card_lt hγ))
      (fun t => if tev T t < C T T 0 then tev T t else 0) (fun t => by dsimp only; split_ifs with h; exacts [h, hΩ.limit.pos])
    refine ⟨b, hb, fun x hx hxΩ => ?_⟩
    obtain ⟨t, rfl⟩ := tev_surj hL.one hx
    have := h t; rwa [if_pos hxΩ] at this
  choose! b hbΩ hb using hb
  obtain ⟨κ, ⟨_, h1, h2⟩, _, h3⟩ := (hΩ.pos1.cl hbΩ).ex hΩ.limit.pos
  refine (csInf_le' (s := {κ | ∀ x ∈ H T T (Iio κ), x < C T T 0 → x < κ}) (show κ ∈ _ from fun x hx hxΩ => ?_)).trans_lt h3
  obtain ⟨y, hy, h4⟩ := H_cont hL.one h1 hx
  exact (hb y (hy.trans h3) x h4 hxΩ).trans (h2 y hy)
/-- `ε_0` is below the limit. -/
theorem eps_lt_lim (hL : Large T) : eps < lim T := by
  have hT := hL.one
  have ET : Ex T T := by have := twr_G hL (X := univ) trivial 1; rwa [twr_one] at this
  have hΩT := C_lt hL ET hL.limit.pos
  have h1 : (1 : Ordinal.{0}) ∈ H T T (Iio (lim T)) := by
    have := h_C hT (s := T) (X := Iio (lim T)) (γ := 0) .zero (h_zero hT); rwa [C_zero, Ordinal.succ_zero] at this
  have h2 : C T T 0 ∈ H T T (Iio (lim T)) := by
    have := twr_G hL (T := T) (X := H T T (Iio (lim T)) ∩ Iio T) ⟨h1, hT⟩ 1
    rw [twr_one] at this; exact h_C hT this (h_zero hT)
  rw [← C_Om hL]
  refine lim_closed (h_C hT (G.of_lt hΩT ⟨h2, hΩT⟩) (h_zero hT)) ?_
  refine C_closed hL ET hL.limit.pos hΩT (G.of_lt hΩT ?_) (C_T_rg hL hL.limit.pos).1
  have := twr_G hL (T := T) (X := H T (C T T 0) (Iio (C T T 0)) ∩ Iio (C T T 0)) ⟨H_sub hT (C_T_rg hL hL.limit.pos).2.limit.one_lt, (C_T_rg hL hL.limit.pos).2.limit.one_lt⟩ 1
  rw [twr_one] at this
  exact h_C hT this (h_zero hT)
/-- The statement of the limit theorem. It is proved in `Single.Upper.UpperBound` (`limit_claim`). -/
def LimitClaim (T : Ordinal.{0}) : Prop := lim T = PTOω
end ROCF.Single
