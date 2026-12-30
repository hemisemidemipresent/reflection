# An ordinal collapsing function for KP + $\Pi_N$-reflection

A Lean 4 formalization of one family of collapsing functions $\psi_\pi^\nu(a)$, one function for each $N \ge 3$, and of its proof-theoretic strength.

> ## Main theorem
>
> For every $N \ge 3$ and every ordinal $K$ satisfying the hypothesis `Pos (N-1) K univ` (see below):
>
> $$\lvert \mathsf{KP} + \Pi_N\text{-reflection} \rvert = \psi_\Omega(\varepsilon_{K+1})$$
>
> ```lean
> theorem ROCF.Nt.exact_own (B : Big N) : PTO N = limO B
> ```
>
> File: `ReflectionOCF/MainTheorem.lean`. No `sorry`, no added axioms.

Here `B : Big N` packages $K$, $N \ge 3$ and the hypothesis on $K$. `PTO N` is the proof-theoretic ordinal of $\mathsf{KP} + \Pi_N$-reflection.
`limO B` is $\psi_\Omega(\varepsilon_{K+1})$, and `limO_eq` shows that it is the supremum of

$$\psi_\Omega(K+1),\quad \psi_\Omega(\omega^{K+1}),\quad \psi_\Omega(\omega^{\omega^{K+1}}),\quad \dots$$

The hypothesis holds if $K$ is $\Pi^1_{N-2}$-indescribable, which is the usual assumption (`Indescribable.pos`, `Nt.exact_indescribable`).

**Read `HANDOFF.md` for what is not proved.**

## Definition

Fix $N \ge 3$ and $K$. Write $\Omega = \omega_1$, $\mathbin{\sharp}$ for the natural sum, $Z = \omega^{K \mathbin{\sharp} K}$, and $x^+$ for the least uncountable cardinal above $x$ (so $0^+ = \Omega$).

**Reflection** (`Definition/Reflection.lean`). A set $X$ of ordinals is

* *$0$-positive* in $\pi$ if it is unbounded in $\pi$;
* *$(n+1)$-positive* in $\pi$ if $\pi$ is a limit and, for every family $(Y_i)_{i \lt \pi}$ where $Y_i$ is $l_i$-positive in $\pi$ for some $l_i \le n$, there is $\kappa \in X$ with $0 \lt \kappa \lt \pi$
  such that $Y_i$ is $l_i$-positive in $\kappa$ for all $i \lt \kappa$.

The hypothesis on $K$ is that the class of all ordinals is $(N-1)$-positive in $K$. "$1$-positive in $\pi$" for the class of all ordinals means that $\pi$ is regular and uncountable.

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

**Classes $\mathrm{Mh}$.** $\pi \in \mathrm{Mh}_k(\xi)$ if, for $\xi \ne \varnothing$, the class of all ordinals is $(k-1)$-positive in $\pi$, and for all $(\nu_k, \dots, \nu_{N-1}) \lt \xi$ whose coefficients $c$ satisfy $c \in H_c(\pi)$,
the set

$$\lbrace \kappa \lt \pi : \kappa \in \mathrm{Mh}_i(\nu_i) \text{ for } k \le i \lt N \rbrace$$

is $(k-1)$-positive in $\pi$.

**The collapsing function.** $\psi_\pi^\nu(a)$ is the least $\kappa \lt \pi$ such that

* $\kappa \in \mathrm{Mh}_i(\nu_i)$ for $2 \le i \lt N$;
* $H_{(a, \text{code of } \nu)}(\kappa) \cap \pi \subseteq \kappa$;
* $\pi$, $a$ and all coefficients $c$ of $\nu$ are in $H_a(\kappa)$, and $c \in H_c(\kappa)$.

If there is no such $\kappa$, the value is $\pi$.

For $N = 3$ a degree is a single ordinal and "$\kappa \in \mathrm{Mh}_2(c)$" says that $\kappa$ is regular and, for all $d \lt c$ with $d \in H_d(\kappa)$, the ordinals of degree $d$ are stationary in $\kappa$.
`document/ocf.pdf` explains this case first, with examples and exercises.

## Other results

| Statement | Lean name | File |
|---|---|---|
| $\le$ : the upper bound | `PTO_le_limO` | `UpperBound/Main.lean` |
| $\ge$ : the lower bound | `Nt.lower_own` | `MainTheorem.lean` |
| the value does not depend on $K$ | `Nt.limO_indep` | `Corollaries.lean` |
| $\Pi^1_n$-indescribable cardinals are $(n+1)$-positive | `Indescribable.pos` | `Properties/Indescribable.lean` |
| the theorem holds for every $\Pi^1_{N-2}$-indescribable $K$ | `Nt.exact_indescribable` | `Corollaries.lean` |
| with one measurable cardinal (normal ultrafilter), the theorem holds for all $N$ | `Nt.exact_measurable` | `Corollaries.lean` |
| $\mathsf{KP} + \Pi_\omega$-reflection has the supremum over all $N$ | `Nt.exact_omega` | `Corollaries.lean` |
| $\psi_\pi^\nu(a) \lt \pi$ determines $\pi$, $a$ and $\nu$ | `Own.psi_inj` | `Definition/Psi.lean` |
| collapses exist | `Own.psi_lt` | `Properties/Existence.lean` |
| equal values only for equal terms | `Nt.ev_inj` | `LowerBound/Terms/Terms.lean` |
| every element of a hull has a term; no gaps below $\Omega$ | `Nt.den_hull`, `Nt.nogap` | `LowerBound/Terms/Values.lean` |
| comparison of terms by recursion | `Nt.cmp_ok` | `LowerBound/Terms/Comparison.lean` |
| powers of $\omega$ below $K$ are values of $\psi$ | `Own.Loc.val`, `Own.h_powK` | `Properties/Powers.lean` |
| $\psi_\Omega(0) = 1$, $\psi_\Omega(1) = \omega$, $\psi_\Omega(\Omega) = \varepsilon_0$ | `Own.psi_zero`, `Own.psi_1`, `Own.psi_Om` | `Properties/Values.lean` |

(All names are in the namespace `ROCF`.)

## Folders

```
ReflectionOCF/
├── README.md                    this file
├── HANDOFF.md                   open problems, caveats, notes for the next person
├── document/                    ocf.tex, ocf.pdf: definition, examples, exercises with answers
├── lakefile.toml, lean-toolchain
├── ReflectionOCF.lean         imports everything
└── ReflectionOCF/
    ├── MainTheorem.lean         exact_own
    ├── Corollaries.lean
    ├── Audit.lean               prints the axioms used
    ├── Foundations/             formulas, KP + Π_N-reflection and PTO, regular and stationary, indescribability
    ├── Definition/              Reflection, Degrees, NaturalSum, Codes, Psi
    ├── Properties/              Existence, Arithmetic, Hulls, Powers, Values, Measurable, Indescribable
    ├── UpperBound/
    │   ├── Abstract/            operator controlled derivations, lowering degrees, collapsing
    │   ├── Models/              from underivable sentences to models of KP + Π_N-reflection
    │   ├── Instance.lean        ψ satisfies the assumptions made in Abstract/
    │   ├── Embedding/           ramified set theory, the axioms are derivable
    │   └── Main.lean            PTO N ≤ ψ_Ω(ε_{K+1})
    └── LowerBound/
        ├── Definability/        Δ₀ relations in models, definability over V_ω
        ├── WellOrdering/        distinguished sets inside a model of KP + Π_N-reflection
        ├── Terms/               the notation system; it has the facts used in WellOrdering/
        └── Levels.lean
```

**Where to start reading:** `Definition/Reflection`, `Degrees`, `Codes`, `Psi` (in this order), then `Foundations/ProofTheoreticOrdinal`, then `MainTheorem`.

## Build

```
lake exe cache get
lake build
lake env lean ReflectionOCF/Audit.lean
```

Lean 4.20.0, Mathlib v4.20.0. See `HANDOFF.md`, section 3, for how the build was checked.
