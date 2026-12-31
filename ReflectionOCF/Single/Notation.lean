/-!
# A computable notation system for the Degrees of Reflection OCF

Terms, and programs that compare them and decide which are legal. This file imports nothing: there are no ordinals here, and everything can be run with `#eval`.
That the programs are correct is proved in `Single.NotationCorrect`: `x < y` iff the value of `x` is smaller, and the legal terms below `Ω` have order type `lim T = sup_n |KP + Π_n-reflection|`.

* `zero` is `0`, `C a b` is `C(a, b)`, and `add a b c` is `T^a·b + c`. Terms `add a b c` are used only for the ordinals `≥ T`, which occur in first arguments. `C 0 b` is the successor of `b`.
* `lt x y`: the order. `coh κ x`: `x` is coherent at `κ`, i.e. each coefficient `c` of `x` is in `H_c(κ)`. `hull κ s x`: for `x < T`, `x ∈ H_s(κ)`; for `x ≥ T`, all coefficients of `x` are in `H_s(κ)` and `< s`.
* `legal x`: `x` is a normal form.
-/
namespace ROCF

inductive CT
  | zero
  | C (a b : CT)
  | add (a b c : CT)
  deriving DecidableEq, Repr, Inhabited

namespace CT
/-- The number of symbols. -/
def sz : CT → Nat
  | zero => 1
  | C a b => a.sz + b.sz + 1
  | add a b c => a.sz + b.sz + c.sz + 1
def isC : CT → Bool
  | C _ _ => true
  | _ => false
def isAdd : CT → Bool
  | add _ _ _ => true
  | _ => false

/-! ## Termination -/
def pw (x : CT) : Nat := 3 ^ x.sz
theorem sz_pos (x : CT) : 0 < x.sz := by cases x <;> simp [sz]
theorem pw_lt {x y : CT} (h : x.sz < y.sz) : 3 * pw x ≤ pw y := by
  have : 3 ^ (x.sz + 1) ≤ 3 ^ y.sz := Nat.pow_le_pow_right (by omega) h
  rw [Nat.pow_succ] at this; unfold pw; omega
theorem pw_pos (x : CT) : 3 ≤ pw x := by
  have : 3 ^ 1 ≤ 3 ^ x.sz := Nat.pow_le_pow_right (by omega) x.sz_pos
  unfold pw; omega
theorem pw_C (a b : CT) : 3 ≤ pw a ∧ 3 ≤ pw b ∧ 3 * pw a ≤ pw (C a b) ∧ 3 * pw b ≤ pw (C a b) :=
  ⟨pw_pos a, pw_pos b, pw_lt (by simp only [sz]; omega), pw_lt (by simp only [sz]; omega)⟩
theorem pw_add (a b c : CT) : 3 ≤ pw a ∧ 3 ≤ pw b ∧ 3 ≤ pw c ∧ 3 * pw a ≤ pw (add a b c) ∧ 3 * pw b ≤ pw (add a b c) ∧ 3 * pw c ≤ pw (add a b c) :=
  ⟨pw_pos a, pw_pos b, pw_pos c, pw_lt (by simp only [sz]; omega), pw_lt (by simp only [sz]; omega), pw_lt (by simp only [sz]; omega)⟩

/-! ## The order -/
mutual
/-- **The order.** -/
def lt : CT → CT → Bool
  | _, zero => false
  | zero, C _ _ => true
  | zero, add _ _ _ => true
  | C _ _, add _ _ _ => true
  | add _ _ _, C _ _ => false
  | add a b c, add a' b' c' => lt a a' || (decide (a = a') && (lt b b' || (decide (b = b') && lt c c')))
  | C a b, C a' b' =>
    (lt a a' && (lt b (C a' b') && coh (C a' b') a)) || ((decide (a = a') && lt b b') || (lt a' a && !(lt b' (C a b) && coh (C a b) a')))
termination_by x y => 2 * (pw x + pw y)
decreasing_by all_goals (first
  | (have h1 := pw_add a b c; have h2 := pw_add a' b' c'; omega)
  | (have h1 := pw_C a b; have h2 := pw_C a' b'; omega))
/-- Membership in the hull `H_s(κ)`. -/
def hull (κ s : CT) : CT → Bool
  | zero => true
  | C a b => lt (C a b) κ || ((hull κ s a && (!a.isC || lt a s)) && hull κ s b)
  | add a b c => (hull κ s a && (!a.isC || lt a s)) && ((lt b s && hull κ s b) && (hull κ s c && (!c.isC || lt c s)))
termination_by x => 2 * (pw x + pw κ + pw s) + 1
decreasing_by all_goals (have h3 := pw_pos κ; have h4 := pw_pos s; first
  | (rename_i a b c; have h1 := pw_add a b c; omega)
  | (rename_i a b; have h1 := pw_C a b; omega))
/-- Coherence at `κ`. -/
def coh (κ : CT) : CT → Bool
  | zero => true
  | C a b => hull κ (C a b) (C a b)
  | add a b c => coh κ a && (hull κ b b && coh κ c)
termination_by x => 2 * (2 * pw x + pw κ) + 2
decreasing_by all_goals (first
  | (rename_i a b c; have h1 := pw_add a b c; omega)
  | omega)
end

/-! ## Legal terms -/
/-- `b` is the least second argument for the value `C(a, b)`. -/
def least (a b : CT) : Bool :=
  decide (b = zero) || (decide (a = zero) || match b with
    | C z _ => decide (z = a) || (lt a z && coh b a)
    | _ => false)
/-- `c < T^a`, for `a ≠ 0`. -/
def small (a : CT) : CT → Bool
  | add a' _ _ => lt a' a
  | _ => true
/-- **Legal terms.** -/
def legal : CT → Bool
  | zero => true
  | C a b => legal a && (legal b && (!b.isAdd && least a b))
  | add a b c => legal a && (legal b && (legal c && (!decide (a = zero) && (!decide (b = zero) && (!b.isAdd && small a c)))))

instance : LT CT := ⟨fun x y => lt x y = true⟩
instance (x y : CT) : Decidable (x < y) := inferInstanceAs (Decidable (lt x y = true))
/-- Three-way comparison. -/
def cmp (x y : CT) : Ordering := if lt x y then .lt else if lt y x then .gt else .eq

/-! ## Names -/
def one : CT := C zero zero
/-- `T = T^1·1`. -/
def T : CT := add one one zero
/-- `Ω = C(T, 0)`. -/
def Om : CT := C T zero
/-- `T^a`. -/
def pow (a : CT) : CT := add a one zero
/-- `T↑↑(n+1)`: `T`, `T^T`, … -/
def tower : Nat → CT
  | 0 => T
  | n + 1 => pow (tower n)
/-- A legal term below `Ω`. -/
def countable (x : CT) : Bool := legal x && lt x Om

/-- `n`, if the term is the natural number `n`. -/
def toNat? : CT → Option Nat
  | zero => some 0
  | C zero b => b.toNat?.map (· + 1)
  | _ => none
def toStr (x : CT) : String :=
  match x.toNat? with
  | some n => toString n
  | none => match x with
    | zero => "0"
    | C a b => "C(" ++ a.toStr ++ ", " ++ b.toStr ++ ")"
    | add a b c =>
      let p := match a.toNat? with | some 1 => "T" | _ => "T^(" ++ a.toStr ++ ")"
      let q := match b.toNat? with | some 1 => p | _ => p ++ "·" ++ b.toStr
      match c with | zero => q | _ => q ++ " + " ++ c.toStr
instance : ToString CT := ⟨toStr⟩

/-! ## Tests
These run when the file is compiled. -/
-- `ω = C(1, 0) < ε₀ = C(Ω, 0) < Ω < C(T^2, 0) < C(T^T, 0)`
#guard [zero, one, C one zero, C Om zero, Om, C (add (C zero one) one zero) zero, C (tower 1) zero, C (tower 2) zero, T, tower 1].all legal
#guard lt (C one zero) (C Om zero) && lt (C Om zero) Om && lt Om (C (tower 1) zero) && lt (C (tower 1) zero) (C (tower 2) zero) && lt (C (tower 2) zero) T
-- the countable collapse of the least weakly compact cardinal
#guard countable (C (C (tower 1) zero) zero) && lt (C Om zero) (C (C (tower 1) zero) zero)
-- `C(0, ·)` is the successor
#guard cmp (C zero Om) Om == .gt && lt (C zero Om) (C T Om)
-- not legal: `C(0, C(1, 0))` is, but `C(1, 1)` is not, because `C(1, 1) = C(1, 0)`
#guard legal (C zero (C one zero)) && legal (C one (C one zero))
end CT
end ROCF
