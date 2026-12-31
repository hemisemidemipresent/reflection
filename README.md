# Lean 4 Formalization of two $\Pi_n$-reflection-level OCFs

> yes this is obviously AI-generated

| | Notation | Large ordinal | Defined in |
|---|---|---|---|
| **Modified Arai's OCF** | $\psi_\pi^\nu(a)$, one function for each $N \ge 3$ | $K$ | `ReflectionOCF/Definition/` |
| **Degrees of Reflection OCF** | $C(\alpha, \beta)$, a single function | $T$ | `ReflectionOCF/Single/` |

Write $\lvert \mathsf{KP} + \Pi_N\text{-reflection} \rvert$ for the proof-theoretic ordinal of $\mathsf{KP} + \Pi_N$-reflection. The main theorems are

$$\psi_\Omega(\varepsilon_{K+1}) = \lvert \mathsf{KP} + \Pi_N\text{-reflection} \rvert \qquad\text{and}\qquad \lim T = \sup_N\ \lvert \mathsf{KP} + \Pi_N\text{-reflection} \rvert .$$

So the strength is the same when all $N$ are taken together: the Modified Arai's OCF reaches the supremum through its family of functions, and the Degrees of Reflection OCF reaches it with one function.

```lean
theorem ROCF.Nt.exact_own (B : Big N) : PTO N = limO B                -- MainTheorem.lean
theorem ROCF.Single.limit_claim (hL : Large T) : LimitClaim T         -- lim T = PTOω, Single/Upper/UpperBound.lean
```

There is no `sorry` and there are no added axioms. Both theorems assume that a suitable large ordinal exists. [What is proved and what is not](#what-is-proved-and-what-is-not) is listed below.

## Positive sets

Both definitions use this notion in place of "stationary" (`Pos` in `Definition/Reflection.lean`). A set $X$ of ordinals is

- $0$-positive in $\pi$ if it is unbounded in $\pi$;
- $(n+1)$-positive in $\pi$ if $\pi$ is a limit and, for every family $(Y_i)_{i \lt \pi}$ where $Y_i$ is $l_i$-positive in $\pi$ for some $l_i \le n$, there is $\kappa \in X$ with $0 \lt \kappa \lt \pi$
  such that $Y_i$ is $l_i$-positive in $\kappa$ for all $i \lt \kappa$.

" $\pi$ is $n$-positive " means that the class of all ordinals is $n$-positive in $\pi$. An ordinal is $1$-positive iff it is regular and uncountable. Every $\Pi^1_n$-indescribable cardinal is $(n+1)$-positive.

## Modified Arai's OCF

It uses the idea of reflection degrees in base- $\Lambda$ form from T. Arai, [arXiv:1907.07611](https://arxiv.org/abs/1907.07611), but it is not a transcription of Arai's definition. In particular, the degree $\nu$ takes part in the stage, which makes collapses injective in all arguments.

Fix $N \ge 3$ and an **$(N-1)$-positive $K$**. Write $\Omega = \omega_1$, $\mathbin{\sharp}$ for the natural sum, $Z = \omega^{K \mathbin{\sharp} K}$, and $x^+$ for the least uncountable cardinal above $x$ (so $0^+ = \Omega$).

**Degrees** (`Definition/Degrees.lean`). Expressions $\varnothing$ and $x + \Lambda^y \cdot c$, where $x, y$ are expressions and $c$ is an ordinal, called a *coefficient*. $\Lambda$ is only a symbol.
A degree of a collapse is a sequence $\nu = (\nu_2, \dots, \nu_{N-1})$.

We write $(\nu_k, \dots, \nu_{N-1}) \lt \xi$ if $\xi$ has a beginning $p + \Lambda^y \cdot c$ with $\nu_k = p + \Lambda^y \cdot c'$, $c' \lt c$, and either $(\nu_{k+1}, \dots) \lt y$ or $\nu_{k+1} = \dots = \nu_{N-1} = \varnothing$.

**Stages** are pairs $(a, \text{code of } \nu)$, ordered lexicographically. The code is an ordinal from which $\nu$ can be read off (`Definition/Codes.lean`).

**Admissible collapses** (`Adm` in `Definition/Codes.lean`). $\psi_\pi^\nu(a)$ is admissible if all coefficients of $\nu$ are in $[Z, a]$ and one of these holds:

1. $\nu = (\varnothing, \dots, \varnothing)$;
2. $\pi = K$ and $\nu = (\varnothing, \dots, \varnothing, a)$;
3. $\pi = \psi_\sigma^\mu(b) \lt \sigma$ is itself an admissible collapse, $\sigma \le K$ is regular, $b \lt a$, and
   * *lower*: $(\nu_2, \dots, \nu_{N-1}) \lt \mu_2$, or
   * *trade*: for some $k \ge 2$, $\mu_{k+1}$ is the last entry of $\mu$ that is not $\varnothing$, and $\nu = (\mu_2, \dots, \mu_{k-1}, \mu_k + \Lambda^{\mu_{k+1}} \cdot a, \varnothing, \dots, \varnothing)$.

**Hulls** (`Definition/Psi.lean`). $H_s(X)$ is the least set containing $X \cup \lbrace 0, K \rbrace$ and closed under

* $x, y \mapsto x \mathbin{\sharp} y$;
* $x \mapsto \omega^x$, for $x \gt K$ only;
* $x \mapsto x^+$, for $x \lt K$;
* $\pi, b, \nu \mapsto \psi_\pi^\nu(b)$, if $\pi \le K$ is regular uncountable, the collapse is admissible, the coefficients of $\nu$ are in the set, and $(b, \text{code of } \nu) \lt s$.

Write $H_a$ for $H_{(a,0)}$, and $H(\kappa)$ when $X$ is the set of ordinals below $\kappa$.

**Classes $\mathrm{Mh}$.** $\pi \in \mathrm{Mh}\_k(\varnothing)$ always holds. For $\xi \ne \varnothing$, $\pi \in \mathrm{Mh}\_k(\xi)$ if $\pi$ is $(k-1)$-positive and, for all $(\nu_k, \dots, \nu_{N-1}) \lt \xi$ whose coefficients $c$ satisfy $c \in H_c(\pi)$, the set

$$\lbrace \kappa \lt \pi : \kappa \in \mathrm{Mh}_i(\nu_i) \text{ for } k \le i \lt N \rbrace$$

is $(k-1)$-positive in $\pi$.

**The collapsing function.** $\psi_\pi^\nu(a)$ is the least $\kappa \lt \pi$ such that

* $\kappa \in \mathrm{Mh}_i(\nu_i)$ for $2 \le i \lt N$;
* $H_{(a, \text{code of } \nu)}(\kappa) \cap \pi \subseteq \kappa$;
* $\pi$, $a$ and all coefficients $c$ of $\nu$ are in $H_a(\kappa)$, and $c \in H_c(\kappa)$.

If there is no such $\kappa$, the value is $\pi$.

**Its limit.** $\psi_\Omega(\varepsilon_{K+1})$ (`limO`) is the supremum of $\psi_\Omega(K+1),\ \psi_\Omega(\omega^{K+1}),\ \psi_\Omega(\omega^{\omega^{K+1}}),\ \dots$ (`limO_eq`).

**Explanation:** [`document/modified-arai-ocf.pdf`](./document/modified-arai-ocf.pdf) starts with $N = 3$, where a degree is a single ordinal, and has examples and exercises.

## Degrees of Reflection OCF

It follows the ideas of Solarzone's Reflection OCF, with a changed definition: there are no fundamental sequences in it and no case distinction on $\alpha$.

Let $T$ be $n$-positive for every $n$. Second arguments are ordinals $\beta \lt T$. First arguments are ordinals $\alpha \lt \varepsilon_{T+1}$ in hereditary base- $T$ normal form

$$\alpha = T^{\gamma_1} c_1 + \cdots + T^{\gamma_k} c_k, \qquad \gamma_1 \gt \cdots \gt \gamma_k, \qquad 0 \lt c_i \lt T .$$

* The *coefficients* of $\alpha$ are $c_1, \dots, c_k$ and, hereditarily, those of $\gamma_1, \dots, \gamma_k$.
* The *last exponent* is $\mathrm{lx}(\alpha) = \gamma_k$, and $\mathrm{lx}(0) = 0$.

**Hulls.** $H_s(X)$ is the least set containing $X \cup \lbrace 0 \rbrace$ and closed under $\eta, \gamma \mapsto C(\eta, \gamma)$ for those $\eta$ whose coefficients are all in the set and below $s$. Again $H_s(\kappa)$ means that $X$ is the set of ordinals below $\kappa$.

**Coherence.** $\alpha$ is *coherent* at $\kappa$ if $c \in H_c(\kappa)$ for every coefficient $c$ of $\alpha$.

**Classes $A_n$.** $\kappa \in A_n(0)$ always holds. For $\alpha \ne 0$, $\kappa \in A_n(\alpha)$ if $\kappa$ is $n$-positive and, for every $\alpha' \lt \alpha$ that is coherent at $\kappa$, the set

$$A_n(\alpha') \cap A_{n+1}(\mathrm{lx}(\alpha')) \cap A_{n+2}(\mathrm{lx}(\mathrm{lx}(\alpha'))) \cap \cdots$$

is $n$-positive in $\kappa$.

**The collapsing function.** $C(\alpha, \beta)$ is the least $\kappa \gt \beta$ such that $\alpha$ is coherent at $\kappa$ and

$$\kappa \in A_0(\alpha) \cap A_1(\mathrm{lx}(\alpha)) \cap A_2(\mathrm{lx}(\mathrm{lx}(\alpha))) \cap \cdots .$$

In `Single/Definition.lean`, $A_n$ also has a bound on the coefficients of $\alpha'$, which the recursion needs. `Lv.up` shows that the bound does not matter.

**Its limit.** $\lim T$ is the least $\kappa$ such that all elements of $H_T(\kappa)$ below $\Omega = C(T, 0)$ are below $\kappa$ (`Single/Limit.lean`). The countable terms name exactly the ordinals below $\lim T$.

**Explanation:** [`document/DoR-ocf.pdf`](./document/DoR-ocf.pdf) explains the definition, the order and the fundamental sequences, and has a table of values, most of them conjectures.

## What is proved and what is not

✅ proved in Lean · 🟡 partly done, or defined and tested without a proof · ❌ not done

Names are in the namespace `ROCF`.

| | Modified Arai's OCF | Degrees of Reflection OCF |
|---|---|---|
| **The function** | | |
| Definition | ✅ `Own.psi` | ✅ `Single.C` |
| Collapses exist | ✅ below $\pi$ if the inputs are available and $\pi$ reflects enough: `Own.psi_lt` | ✅ $C(\alpha,\beta) \lt T$ for all $\alpha \lt \varepsilon_{T+1}$, $\beta \lt T$: `Single.C_lt` |
| Injectivity | ✅ proper values determine $\pi$, $a$, $\nu$: `Own.psi_inj` | ✅ values determine $\alpha$: `Single.C_inj` |
| **Strength** | | |
| Upper bound | ✅ `PTO_le_limO` | ✅ `Single.lim_le_PTOω` |
| Lower bound | ✅ `Nt.lower_own` | ✅ `Single.PTOω_le_lim` |
| Exact strength | ✅ for each $N$: `Nt.exact_own` | ✅ for the supremum over all $N$: `Single.limit_claim` |
| Exact strength of $\mathsf{KP} + \Pi_\omega$-reflection | ✅ as a supremum over $N$, from a measurable cardinal: `Nt.exact_omega` | ✅ `Single.limit_claim` |
| **Terms and ordering** | | |
| Unique normal forms | ✅ `Nt.ev_inj` | ✅ `CT.val_inj` |
| Every countable value has a term, without gaps | ✅ `Nt.den_hull`, `Nt.nogap` | ✅ `CT.exists_iff` |
| Comparison by recursion on terms | ✅ `Nt.cmp_ok` | ✅ `CT.lt_iff` |
| Executable ordering and normal-form check | ❌ | ✅ `CT.lt`, `CT.legal`, usable with `#eval` |
| Ordering proved primitive recursive (or `Computable` in Mathlib's sense) | ❌ | ❌ |
| Well-ordering of the countable terms | ✅ from a large $K$: `Nt.exact_type` gives the order type | ✅ from a large $T$: `CT.wo`, `CT.type_eq` |
| **Fundamental sequences** | | |
| Definition | ❌ | ✅ executable: `CT.seq`, `CT.cof` |
| $v[n]$ is legal, increasing and converges to $v$ | ❌ | 🟡 tested on about 175 000 limits without an error, not proved ([details](ReflectionOCF/Single/FUNDAMENTAL_SEQUENCES.md)) |
| **The large ordinal** | | |
| Sufficient assumption | ✅ $K$ is $\Pi^1_{N-2}$-indescribable: `Nt.exact_indescribable` | ✅ one measurable cardinal: `Single.Large.of_measurable` |
| The limit does not depend on its choice | ✅ `Nt.limO_indep` | ✅ immediate from `Single.limit_claim` |
| No large $K$ / $T$: linearity and well-foundedness of the terms without it | ❌ | ❌ the programs do not mention $T$, but their correctness proofs use it |
| **Values** | | |
| Small values | ✅ $\psi_\Omega(0) = 1$, $\psi_\Omega(1) = \omega$, $\psi_\Omega(\Omega) = \varepsilon_0$, and $\psi_\pi(b)$ for $b \lt \pi = \mu^+$: `Own.psi_zero`, `Own.psi_1`, `Own.psi_Om`, `Own.Loc.val` | ✅ $C(0,\beta) = \beta+1$, $C(\alpha,\beta) = \beta + \omega^\alpha$ for $\alpha \le \beta$, $C(\Omega,0) = \varepsilon_0$: `Single.C_zero`, `Single.C_low`, `Single.C_Om` |
| Large cardinals as values | ❌ no values of $\psi_K$ | ✅ next regular $C(T,\beta)$, next weakly Mahlo $C(T^2,\beta)$, next $n$-positive $C(T \uparrow\uparrow n,\beta)$: `Single.C_T`, `Single.C_sq`, `Single.C_tower` |
| Larger countable values ($\zeta_0$, $\Gamma_0$, Bachmann–Howard, …) | ❌ expected values in `document/ocf.pdf` | ❌ expected values in `document/DoR-ocf.pdf` |

Two conventions matter for reading the strength results. `PTO N` is a supremum over all *arithmetical* well-orderings, not only primitive recursive ones, and "provable" is defined as true in all models. `HANDOFF.md` has the details, the open problems and notes on the proofs.

## Folders

```
├── README.md                    this file
├── HANDOFF.md                   open problems, caveats, notes for the next person
├── document/                    ocf.typ, ocf.pdf: Modified Arai's OCF
│                                DoR-ocf.typ, DoR-ocf.pdf: Degrees of Reflection OCF
├── ReflectionOCF.lean           imports everything
└── ReflectionOCF/
    ├── Audit.lean               prints the axioms used
    ├── Foundations/             formulas, KP + Π_N-reflection and PTO, stationary sets, indescribability
    │
    │   Modified Arai's OCF
    ├── Definition/              Reflection (used by both), Degrees, NaturalSum, Codes, Psi
    ├── Properties/              existence, hulls, powers, values, measurable and indescribable cardinals
    ├── UpperBound/              PTO N ≤ ψ_Ω(ε_{K+1}): operator controlled derivations
    ├── LowerBound/              the notation system and the well-ordering proof
    ├── MainTheorem.lean         exact_own
    ├── Corollaries.lean
    │
    │   Degrees of Reflection OCF
    └── Single/                  Expressions, Definition, Existence, Values, Limit, NormalForm
        ├── LowerBound.lean      PTOω ≤ lim T, by embedding the terms of the Modified Arai's OCF
        ├── Upper/               lim T ≤ PTOω, a well-ordering proof (on paper: UPPER_BOUND.md)
        ├── Notation.lean        computable terms, order and normal forms; NotationCorrect.lean proves them correct
        └── FundamentalSequences.lean, FundamentalCorrect.lean, FUNDAMENTAL_SEQUENCES.md
```

**Where to start reading:** `Definition/Reflection`, then `Degrees`, `Codes`, `Psi` for the Modified Arai's OCF, or `Single/Expressions`, `Single/Definition` for the Degrees of Reflection OCF. `Foundations/ProofTheoreticOrdinal` defines the strength.

## Build

```
lake exe cache get
lake build
lake env lean ReflectionOCF/Audit.lean
```

Lean 4.20.0, Mathlib v4.20.0.
