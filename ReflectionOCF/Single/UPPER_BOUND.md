# `lim T ≤ sup_n |KP + Π_n-reflection|`: the proof on paper

A well-ordering proof for terms of the Degrees of Reflection OCF, `C(α, β)`, inside `KP + Π_N`-reflection. The Modified Arai's OCF, `ψ`, is not used. The proof is formalized in `Single/Upper/`; the names in brackets are the Lean names. The result is `lim_le_PTOω`, and with
`PTOω_le_lim` it gives `limit_claim : Large T → lim T = PTOω`.

## 1. Terms

Terms: `0`, `C(α, β)`; expressions `α`: `0`, `T^α·c + α'`, where the coefficients `c ≠ 0` are terms. *Legal of height `n`* [`Lg T n`]: `α` in normal form and `< T↑↑n`, `β` least for the value `C(α, β)`; the same for all subterms.
Order: order of the values. `V`: the terms `C(α, β)` with `α ≠ 0` (the limits). Successors `C(0, β)` are always decomposed. Legal terms with the same value are equal [`val_inj`].

* `β` is least for `C(α, β)` iff `β = 0`, or `α = 0`, or `β = C(ζ, δ)` with `ζ = α`, or `ζ > α` and `α` is coherent at `β` [`lst_iff`].
* So legality and the order are defined by recursion on subterms [`pr_ok`, `dc_Lg`, `dc_rlt`], and are first-order definable over `V_ω`.

For `v = C(α, β)`: `st v` is the largest coefficient of `α`, `dl v = lx α` the last exponent of `α`. If `α = ρ + T^γ b`, then `α⁺ = ρ + T^(γ+1)` [`sg`] and `v⁺ = C(α⁺, v)`.

For a point `θ`, decompose a term `c` into components as long as they are `≥ θ` [`Nd`]:
`Cr θ c`: the elements of `V` below `θ` that are reached. `Sb θ c`: the elements of `V`, `≥ θ`, that were decomposed. `Hs θ c`: `st d < c` for `d ∈ Sb θ c`, i.e. `c ∈ H_c(θ)`.
`K v = Cr v v`. `Ks v`: the closure of `K v` under `K`.

* `Bl s v`: `s < v` and `lx α_s < lx α_v`.
* `Bt v s`: `s < v`, and (tri) holds for `s` and all `u ∈ V` with `s < u ≤ v`.

**(tri)** `s ≤ δ` for a `δ ∈ K u`, or `st s < st u`, or `st s = st u` and `α_s < α_u`. This is true if `s < u < s⁺` [`tri_of`].
*Proof.* Let `K u < s`. Then `α_s < α_u`: otherwise `u ≤ s`. And `α_u < α_s⁺`: otherwise `u ≥ s⁺`. So the coefficients of `α_s` are bounded by those of `α_u` [`G.of_sg`].

**(nb)** [`nb_tree`] Let `η ≠ 0`. The least `β` with `x < C(η, β)` has a term; the elements of `V` it is built from by successors are those of `x` or in their closures `Ks`.
*Proof.* Induction on the length of `x = C(ζ, δ)`. If `x < C(η, δ)`, pass to `δ`. If `ζ ≥ η`, it is `x`. If `ζ < η` and `x > C(η, δ)`, then `ζ` is not coherent at `C(η, δ)`; pass to the largest element of `K x`.

**(climb)** [`climb`] If `t < v`, then `Bl t v`, or `t ≤ δ` for a `δ ∈ K v`, or there is `τ` with `t ≤ τ`, `Bt v τ`, `K τ ⊆ K v ∪ Ks t`.
*Proof.* Let `K v < t`, `lx α_t ≥ lx α_v`. As before `α_t < α_v`. If `α_v < α_t⁺`, let `τ = t`. Otherwise there is a truncation `μ` of `α_v` with `α_t < μ < α_v < μ⁺` [`trunc`]; let `τ = C(μ, t)`. Then `t < τ < v < τ⁺`.
The coefficients of `μ` are coefficients of `α_v`, and their nodes `< v` are `< t`, so the critical parts are the same. The rest is in `Ks t` by (nb).

## 2. Distinguished sets

For a class `U` and a point `t`: `S(U, t)` is the set of `y` such that, for **some** point `θ`, `Hs θ y` and `Cr θ y ⊆ U ∩ t` [`Cc`]. The base point is not fixed. For `ψ` one can take `θ = t`. For `C` this fails: the coefficients
of the elements below `v` are not bounded by `st v`. With an arbitrary `θ`, `S(U, t)` is monotone in `U` and `t`.

`X` is distinguished [`Ds`] if it is well-founded and, for `t ∈ V` below an element of `X`: `t ∈ X` iff

* `𝒢` [`Gg`]: `K t ⊆ X`, and `s ∈ X` for all `s` with `Bt t s`, `K s ⊆ X`;
* `Vd`: `st t` is in the accessible part of `S(X, t)`;

and all elements have these properties. These sets are comparable; `W` is their union, `W^P` the union of those in `P`.

**(Extension)** Let `X < η`, `η ∈ 𝒢(X)`, `Vd` for `η`, and let every `s` with `Bl s η`, `s ∈ 𝒢(X)`, `Vd` for `s`, be in `X`. Then `X ∪ {η}` is distinguished. *Proof.* Let `s < η`, `s ∈ 𝒢(X)`, `Vd` for `s`. By (climb): in the second case `s` is `≤` an element of `X`; in the third `K τ ⊆ X`, so `τ ∈ X` by `𝒢` for `η`, and `s ≤ τ`. ∎

## 3. Reflection

An *index* is `(j, ξ, b)`: a level `j ≤ n`, an expression `ξ`, and a bound `b` for coefficients. The set `P` reflects on `(j, ξ, b)` if: for all `ζ < ξ` with coefficients `≤ b`, built from `W^P`, and finitely many indices of lower level on which `P` reflects, there is `P' ∈ P` that
reflects on these, and on `(j + m, lx^m ζ, b)` for all `m`; and `P'` keeps a given `ρ ∈ 𝒢(W^P)`, and finitely many given terms built from `W^P`. (This is `A_j(ξ)` with the bound `b`, for sets instead of ordinals.)

**(Universe)** [`all_rv`] The universe reflects on every `(j, ξ, b)` where the coefficients of `ξ` are `≤ b` and built from `W`, if induction holds along such coefficients: induction along the expressions with these coefficients, where each level of towers costs one jump [`ti_ex`]. Each step uses `Π_N`-reflection, `N = n + 3`.

**(Raise)** [`raise`] Let `b ≤ b'`, and let induction hold along the values `≤ b'` built from `W^Q`. If `Q` reflects on the indices of `(j, ξ, b)`, then also on those of `(j, ξ, b')`.

*Proof.* As `Lv.up` in `Existence.lean`: `∈`-induction on `Q`, downwards on `j`, then on `ζ < ξ`. By [`dfi_tree`] there are three cases:

1. `ζ` has coefficients `≤ b`: use the assumption, and the induction hypothesis for the `P'` obtained; or
2. there is `σ`, `ζ < σ < ξ`, whose coefficients are bounded by those of `ξ`, and are finite successors of `0` or of coefficients of `ζ`: get `P₁` for `σ`, raise its bound by induction hypothesis, and reflect again to `P' ∈ P₁`; or
3. `lx ζ < lx ξ`: use the induction on `ζ`, and reflect with level `j + 1`. ∎

**(Use)** [`use`] Let `Q` reflect on the indices of `(1, lx α_η, b)`, where induction holds along the values `≤ b` built from `W^Q`. If `Bl γ η`, `γ ∈ 𝒢(W^Q)` and `Vd` holds for `γ` and `W^Q`, then `γ ∈ W^Q`.

*Proof.* `∈`-induction on `Q`. Raise `b` to `b' ≥ st γ`. As `lx α_γ < lx α_η`, there is `P' ∈ Q` with `γ ∈ 𝒢(W^{P'})` that reflects on the indices of `(1, lx α_γ, b')`. By induction hypothesis for `P'` and `γ`, `W^{P'} ∪ {γ}` is distinguished. It is in `Q`. ∎

## 4. The main step

**All `v ∈ V` are in `W`** [`main`, `all_W`]. Induction on the length, then on `st v` (along the values built from `W` by successors), then on `α_v`. Let the critical parts of `v` be in `W`, `a = st v`.

* If `c ≤ a` is built from `W` over some `θ`, then its nodes `d` are in `W`, by induction hypothesis: `st d < c ≤ a`.
* `v ∈ 𝒢(W)`: by (tri) and the induction hypotheses.
* Suppose `v ∉ W`; then `W < v`. By (Universe) there is a set `Q` with `v ∈ 𝒢(W^Q)` that reflects on the indices of `(1, lx α_v, a)`. By (Use) and (Extension) `W^Q ∪ {v}` is distinguished. Contradiction.

So `KP + Π_{n+3}`-reflection proves transfinite induction for values of height `n` [`Sw.least`]. It uses a finite list of facts about terms [`Fc`]. They are proved with ordinals [`fl_RC`], and transferred to all models as one true sentence about `V_ω` [`sent`].

## 5. The limit

**(No gaps)** [`nogap`] For fixed `n` the values `< Ω = C(T, 0)` of legal terms of height `n` are an initial segment of the ordinals.

*Proof.* Let `κ` be the least gap, `x = C(α, β)` the least value above. As `x < Ω`, `α < T`, so `lx α = 0`. `α` is coherent at `κ`, because its nodes below `x` are values, hence `< κ`. Let `α' < α` be coherent at `κ`. All values of height `n` are `< K_n = C(T↑↑n, 0)` [`lt_K`], so `α' < K_n`.
All elements `< K_n` of `H_{α'}(κ)` are values of height `n` [`va_hull`]: if `η ≥ T↑↑n`, then `C(η, γ) ≥ K_n`. So `C(α', γ)` is a value for `γ < κ`; it is `< x`, hence `< κ`. So `κ ∈ A_0(α)`, and `x ≤ κ`. ∎

(Above `Ω` this fails: if `c = C(T↑↑5, 0)`, then `C(T·c, 0) < C(T^2, 0)`, but `C(T·c, 0)` is not a value of height 3.)

By 4., each value `< Ω` of height `n ≥ 2` is `≤ |KP + Π_{n+3}-reflection|` [`level`, `le_type`]. The least ordinal that is not such a value for any `n` has the closure property that defines `lim T` [`lim_seg`]. ∎
