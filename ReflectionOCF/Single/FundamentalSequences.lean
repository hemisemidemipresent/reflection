import ReflectionOCF.Single.Notation

/-!
# Fundamental sequences for the Degrees of Reflection OCF (notation system `CT`)

The definition is by recursion on terms, in the style of Buchholz's hydras; there is no search for a "least term such that". Everything can be run with `#eval`.

**The active coefficient** (`act`). Let `a = ρ + T^e·c`, `T^e·c` the last summand. Then `a` changes at one place:

* `c = c₀ + 1`, `e = 0`: `a` is the successor of `ρ + c₀`;
* `c = c₀ + 1`, `e = e₀ + 1`: `a[s] = ρ + T^e·c₀ + T^e₀·s`, where `s` runs through *stages* (below `T`);
* `c = c₀ + 1`, `e` a limit: `a[x] = ρ + T^e·c₀ + T^(e[x])`, so look into `e`;
* `c` a limit: `a[x] = ρ + T^e·c[x]`; `c = C(a', b')` is the active coefficient, and the next node.

So a value `v = C(a, b)` determines a **path** `v = t₀, t₁, …, t_k`: `t_{i+1}` is the active coefficient of the first argument of `t_i`, and the first argument of `t_k` is a successor or depends on a stage.
To replace `t_{i+1}` by `x` in `t_i = C(a, b)` means (`plug`): `C(a[x], m)`, `m = crit t_i` the largest critical part of `t_i` (the second argument, or a component of `a` below `t_i`).

**The rules** (`seq v n`).

1. `t_k = C(a + 1, b)`: replace `t_k` by the iteration `C(a, C(a, … m))`.
2. Otherwise `t_k` is regular. Let `r` be its nearest predecessor in the path with `r < t_k`, and `c` the node after `r`. If there is none, the cofinality of `v` is `t_k`, and `v[x]` replaces `t_k` by `x` (`sub`).
   * `t_k` *collapses* to `r = C(a', b')`, i.e. `crit t_k < r` and `a_k[c] ≤ a'`: iterate `r`. `r₀ = crit r + 1`, and `r_{i+1}` is `r` with `t_k` replaced by `r_i`.
   * Otherwise iterate `c`. `s₀ = 1`, and `s_{i+1}` is `c` with `t_k` replaced by `C(a_k[s_i], m)`.

   (The part of the path from the bad root to `t_k` is copied `n` times, as in the hydra for `ψ₀(Ω_ω)`.)

**Status.** That `seq v n` is legal, increasing in `n`, and has supremum `v`, is *not* proved in Lean. It was tested; see `FUNDAMENTAL_SEQUENCES.md`.
-/
namespace ROCF
namespace CT
/-- The larger term. -/
def max' (x y : CT) : CT := if lt x y then y else x
/-- The largest component of `x` below `θ`. Components `≥ θ` are decomposed. -/
def comp (θ : CT) : CT → CT
  | zero => zero
  | C a b => if a = zero then comp θ b else if lt (C a b) θ then C a b else max' (comp θ a) (comp θ b)
  | add a b c => max' (comp θ a) (max' (comp θ b) (comp θ c))
/-- The largest critical part of a value `C(a, b)`: its second argument, or a component of `a`. -/
def crit : CT → CT
  | C a b => max' b (max' (comp (C a b) a) (comp (C a b) b))
  | _ => zero
theorem max'_sz {x y : CT} {n : Nat} (hx : x.sz ≤ n) (hy : y.sz ≤ n) : (max' x y).sz ≤ n := by unfold max'; split <;> assumption
theorem comp_sz (θ : CT) : ∀ x, (comp θ x).sz ≤ x.sz
  | zero => Nat.le_refl _
  | C a b => by
    have h1 := comp_sz θ a; have h2 := comp_sz θ b
    unfold comp; simp only [sz]
    split
    · omega
    · split
      · simp only [sz]; omega
      · exact max'_sz (by omega) (by omega)
  | add a b c => by
    have h1 := comp_sz θ a; have h2 := comp_sz θ b; have h3 := comp_sz θ c
    unfold comp; simp only [sz]
    exact max'_sz (by omega) (max'_sz (by omega) (by omega))
theorem crit_sz (a b : CT) : (crit (C a b)).sz < (C a b).sz := by
  have h1 := comp_sz (C a b) a; have h2 := comp_sz (C a b) b
  unfold crit; simp only [sz]
  exact Nat.lt_succ_of_le (max'_sz (by omega) (max'_sz (by omega) (by omega)))

/-- The least second argument for the value `C(a, x)`. -/
def fit (a : CT) : CT → CT
  | C z d =>
    if least a (C z d) then C z d
    else if z = zero then fit a d
    else if lt (C z d) (C a (fit a d)) then fit a d
    else fit a (crit (C z d))
  | _ => zero
termination_by x => x.sz
decreasing_by
  all_goals first
    | exact crit_sz _ _
    | (simp only [sz]; omega)
/-- The normal form of `C(a, x)`. -/
def mk (a x : CT) : CT := C a (fit a x)
/-- `T^e·c + r`, where `c` may be `0`. If `e = 0`, then this is `c` (and `r` has to be `0`). -/
def term (e c r : CT) : CT := if c = zero then r else if e = zero then c else add e c r

/-- How a first argument is approximated. -/
inductive Act
  /-- there is nothing to do: the argument is `0` -/
  | none
  /-- the successor of `a` -/
  | succ (a : CT)
  /-- `s ↦ a[s]` for stages `s` -/
  | stage (f : CT → CT)
  /-- the active coefficient `c`, and `x ↦ a[x]` -/
  | coef (c : CT) (f : CT → CT)
/-- The case `T^e·(c₀ + 1)`, `e ≠ 0`; the last argument is the result for `e`. -/
def actPow (e c₀ : CT) : Act → Act
  | .none => .none
  | .succ e₀ => .stage fun s => term e c₀ (term e₀ s zero)
  | .stage f => .stage fun s => term e c₀ (term (f s) one zero)
  | .coef d f => .coef d fun x => term e c₀ (term (f x) one zero)
/-- The case `T^e·c + r`, `r ≠ 0`; the last argument is the result for `r`. -/
def actAdd (e c : CT) : Act → Act
  | .none => .none
  | .succ a => .succ (add e c a)
  | .stage f => .stage fun s => add e c (f s)
  | .coef d f => .coef d fun x => add e c (f x)
/-- **The active coefficient** of a first argument. -/
def act : CT → Act
  | zero => .none
  | C a b => if a = zero then .succ b else .coef (C a b) id
  | add e c r =>
    if r = zero then
      match c with
      | C zero c₀ => actPow e c₀ (act e)
      | c => .coef c fun x => term e x zero
    else actAdd e c (act r)
/-- The first argument. -/
def arg : CT → CT
  | C a _ => a
  | _ => zero
theorem actPow_sz {e c₀ c : CT} {A : Act} {f : CT → CT} (h : actPow e c₀ A = .coef c f) : ∃ g, A = .coef c g := by
  cases A <;> simp [actPow] at h
  exact ⟨_, by rw [h.1]⟩
theorem actAdd_sz {e c₀ c : CT} {A : Act} {f : CT → CT} (h : actAdd e c₀ A = .coef c f) : ∃ g, A = .coef c g := by
  cases A <;> simp [actAdd] at h
  exact ⟨_, by rw [h.1]⟩
theorem act_sz : ∀ a {c f}, act a = .coef c f → c.sz ≤ a.sz
  | zero, c, f, h => by simp [act] at h
  | C a b, c, f, h => by
    unfold act at h; split at h
    · cases h
    · cases h; exact Nat.le_refl _
  | add e c r, d, f, h => by
    unfold act at h; simp only [sz]
    split at h
    · split at h
      · obtain ⟨g, hg⟩ := actPow_sz h
        have := act_sz e hg; omega
      · cases h; omega
    · obtain ⟨g, hg⟩ := actAdd_sz h
      have := act_sz r hg; omega
/-- The path of `v`: its last node, and the nodes before it, the nearest one first. -/
def path (before : List CT) (v : CT) : CT × List CT :=
  match _h : act v.arg with
  | .coef c _ => path (v :: before) c
  | _ => (v, before)
termination_by v.sz
decreasing_by
  have := act_sz _ ‹_›
  cases v <;> simp only [arg, sz] at * <;> first | omega | (simp [act] at *)

/-- `t` with its active coefficient replaced by `x`. -/
def plug (t x : CT) : CT :=
  match act t.arg with
  | .coef _ f => mk (f x) (crit t)
  | _ => t
/-- Replace the active coefficients along a part of a path. -/
def lift (l : List CT) (x : CT) : CT := l.foldl (fun x t => plug t x) x
def iter (f : CT → CT) : Nat → CT → CT
  | 0, x => x
  | n + 1, x => iter f n (f x)
/-- The nodes up to the nearest one below `t`, this one, and the rest. -/
def split (t : CT) : List CT → List CT × Option (CT × List CT)
  | [] => ([], none)
  | r :: l => if lt r t then ([], some (r, l)) else let p := split t l; (r :: p.1, p.2)

/-- **The cofinality**: `0`, `1`, `ω = C(1, 0)`, or a regular value `> ω`. -/
def cof (v : CT) : CT :=
  match v with
  | zero => zero
  | C zero _ => one
  | _ =>
    let p := path [] v
    match act p.1.arg with
    | .stage _ => match (split p.1 p.2).2 with
      | none => p.1
      | some _ => C one zero
    | _ => C one zero
/-- `v[x]`, if the cofinality of `v` is a regular value `π`, and `x < π`. -/
def sub (v x : CT) : CT := lift (path [] v).2 x
/-- **The fundamental sequence** of a value `v` of cofinality `ω`. (For successors it is the predecessor. If the cofinality is a regular value, `v[n]` is `sub v n`.) -/
def seq (v : CT) (n : Nat) : CT :=
  match v with
  | zero => zero
  | C zero b => b
  | _ =>
    let p := path [] v
    let t := p.1
    match act t.arg with
    | .succ a => lift p.2 (iter (mk a) (n + 1) (crit t))
    | .stage f =>
      match split t p.2 with
      | (_, none) => sub v (iter (C zero) n zero)
      | (seg, some (r, l)) =>
        let c := seg.getLast?.getD t
        if lt (crit t) r && !lt r.arg (f c) then
          lift l (iter (fun x => lift (seg ++ [r]) x) (n + 1) (C zero (crit r)))
        else
          let g := fun s => mk (f s) (max' (crit t) (crit r))
          lift (seg ++ r :: l) (g (iter (fun s => lift seg (g s)) n one))
    | _ => v

/-! ## Tests -/
/-- `K = C(T^T, 0)`, the least 2-positive cardinal (under V = L, the least weakly compact cardinal). -/
def K : CT := C (tower 1) zero
-- `ω[n] = n + 1`, `ε₀[n]` is a tower of `ω`s
#guard (List.range 4).map (seq (C one zero)) == [one, C zero one, C zero (C zero one), C zero (C zero (C zero one))]
#guard (List.range 3).map (fun n => toString (seq (C Om zero) n)) == ["C(1, 0)", "C(C(1, 0), 0)", "C(C(C(1, 0), 0), 0)"]
-- `ε₁ = C(Ω, ε₀)`: `ε₁[0] = ε₀·ω = C(ε₀ + 1, 0)` and `ε₁[n + 1] = C(ε₁[n], 0)`, a tower of `ω`s over `ε₀·ω`
#guard (List.range 2).map (seq (C Om (C Om zero))) == [C (C zero (C Om zero)) zero, C (C (C zero (C Om zero)) zero) zero]
-- the countable collapse of `K`: `C(C(1, 0), 0)`, `C(C(T, 0), 0)`, `C(C(T^C(T, 0), 0), 0)`, …
#guard (List.range 3).map (seq (C K zero)) == [C Om zero, C (C (pow Om) zero) zero, C (C (pow (C (pow Om) zero)) zero) zero]
-- cofinalities
#guard cof K == K && cof (C one Om) == C one zero && cof (C Om Om) == Om && cof (C K zero) == C one zero
#guard [C one zero, C Om zero, C Om (C Om zero), C K zero, C (C (add T K zero) zero) zero].all fun v =>
  (List.range 4).all fun n => legal (seq v n) && lt (seq v n) (seq v (n + 1)) && lt (seq v n) v
end CT
end ROCF
