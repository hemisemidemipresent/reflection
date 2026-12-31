# Fundamental sequences for the Degrees of Reflection OCF, `C(α, β)`

Definition: `FundamentalSequences.lean` (`CT.seq`, `CT.sub`, `CT.cof`). A JavaScript version for countable terms, with parser and printer, is in `fundamental_sequences.js`. It is by recursion on terms, like Buchholz's hydras; nothing is defined as "the least term such that".

## 1. The rules

**Approximating a first argument** (`act`). Let `T^e·c` be the last summand of `a = ρ + T^e·c`.

| last summand | `a[·]` | |
|---|---|---|
| `c = c₀+1`, `e = 0` | `ρ + c₀` | `a` is a successor |
| `c = c₀+1`, `e = e₀+1` | `a[s] = ρ + T^e·c₀ + T^e₀·s` | `s` is a *stage*, `s < T` |
| `c = c₀+1`, `e` limit | `a[x] = ρ + T^e·c₀ + T^(e[x])` | look into `e` |
| `c` limit | `a[x] = ρ + T^e·c[x]` | `c` is the *active coefficient* |

**Path.** `v = t₀, t₁, …, t_k`: the active coefficient of the first argument of `t_i` is `t_{i+1}`. The first argument `a_k` of `t_k` is a successor, or depends on a stage.

**Replacing.** If `t_i = C(a, b)`, then `t_{i+1}` is replaced by `x` as follows: `C(a[x], m)`, where `m = crit t_i` is the largest critical part of `t_i`: the maximum of `b` and the components of `a` below `t_i`. (With `b` instead of `m` this is false:
`C(ε₀, 0) = ε₀·2`, but `C(ε₀[n], 0) < ε₀`.) Then the second argument is made least (`fit`).

**Rule 1.** `a_k = a + 1`. Replace `t_k` by the iterations `C(a, m)`, `C(a, C(a, m))`, …

**Rule 2.** `a_k` depends on a stage; then `t_k` is regular. Let `r` be the last node before `t_k` with `r < t_k` (the *bad root*).

* No such node: the cofinality of `v` is `t_k`, and `v[x]`, `x < t_k`, replaces `t_k` by `x`. In particular `t_k[x] = x`.
* Otherwise the cofinality is `ω`. Let `c` be the node after `r` (possibly `c = t_k`), and `r = C(a', b')`.
  * **2a, collapse**: `crit t_k < r` and `a_k[c] ≤ a'`. Then the available elements below `t_k` are below `r`. Let `r₀ = crit r + 1`, `r_{i+1} = r` with `t_k` replaced by `r_i`. In `v[n]`, `r` is replaced by `r_{n+1}`.
  * **2b**: let `s₀ = 1`, `s_{i+1} = c` with `t_k` replaced by `C(a_k[s_i], max(crit t_k, crit r))`. In `v[n]`, `t_k` is replaced by `C(a_k[s_n], max(crit t_k, crit r))`.

For countable `v` there is always a bad root, since `v < t_k`.

Rule 2b is the rule for `ψ₀(Ω_ω)`: the regular node takes its stage from the coefficient above the bad root. Rule 2a is ordinary diagonalization. Both occur because the stage `s` of a hull may be above or below the regular values that are collapsed.

## 2. Examples

`Ω = C(T, 0)`, `K = C(T^T, 0)` (under V = L, the least weakly compact cardinal).

| `v` | `v[0]`, `v[1]`, `v[2]` |
|---|---|
| `ω = C(1, 0)` | `1, 2, 3` |
| `ε₀ = C(Ω, 0)` | `C(1, 0)`, `C(C(1, 0), 0)`, `C(C(C(1, 0), 0), 0)` |
| `C(C(T·2, 0), 0)` | `C(C(T + 1, 0), 0)`, `C(C(T + C(T + 1, 0), 0), 0)`, … |
| `C(C(T^2, 0), 0)` | `C(Ω, 0)`, `C(C(T·Ω, 0), 0)`, `C(C(T·C(T·Ω, 0), 0), 0)` |
| `C(K, 0)` | `C(Ω, 0)`, `C(C(T^Ω, 0), 0)`, `C(C(T^C(T^Ω, 0), 0), 0)` |
| `C(C(T^T^T, 0), 0)` | `C(K, 0)`, `C(C(T^T^K, 0), 0)`, … |

## 3. What is proved, what is tested

**Proved in Lean** (`FundamentalCorrect.lean`, for `Large T`):

* `mk_legal`, `mk_val`: the operation `mk a x`, by which all nodes are built, gives a legal term with value `C(a, x)`, if `a` is legal and `x` is a legal value;
* `crit_max`, `crit_lt`: `crit v` is the largest critical part of `v`, and is below `v`.

**Not proved**, neither in Lean nor on paper: for limits `v` of cofinality `ω`, `v[n]` is legal, `v[n] < v[n+1] < v`, and `sup v[n] = v`; and the analogous statement for `v[x]`.

**Tested** with `check_fundamental_sequences.py`, which has the same rules in Python. It lists all legal values up to some cost, with several sets of large atoms (`K`, the least `κ` that is `K`-Mahlo, `C(T^T^T, 0)`, …), sorts them, and checks for every limit `v`, countable or not,
that `v[n]` is legal and increasing, below `v`, and passes the largest listed term below `v`. Twelve lists had about 175 000 limits of cofinality `ω` and 92 000 of regular cofinality (the lists overlap). No error was found. The Lean programs agree with the Python version on 6 868 values.

The tests are able to find mistakes. Each of these changes of the final rules gives errors:

* the second argument in place of `crit`: `C(ε₀, 0)`;
* `crit t_k` in place of `max(crit t_k, crit r)` in 2b: `C(K, C(T^K, 0))`;
* 2b in place of 2a: `C(T^K·2, 0)`.

The start `s₀ = 1` is not tested in this sense: with `s₀ = 0` no error was found in three lists. An error for larger terms cannot be excluded.
