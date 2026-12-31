# Handoff notes

The project treats two functions: the **Modified Arai's OCF** $\psi_\pi^\nu(a)$ (`Definition/`) and the **Degrees of Reflection OCF** $C(\alpha,\beta)$ (`Single/`). They are called $\psi$ and $C$ below.

State: the main theorems `ROCF.Nt.exact_own` (for $\psi$) and `ROCF.Single.limit_claim` (for $C$) are complete. There is no `sorry`. What follows is what a reader should know before relying on it or continuing.

## 1. Open problems

### 1.1 The hypothesis on $K$ is combinatorial — solved

The theorem assumes `Pos (N-1) K univ`; the literature assumes that $K$ is $\Pi^1_{N-2}$-indescribable. **Lean now proves that the second implies the first**
(`Indescribable.pos`: $\Pi^1_n$-indescribable implies `Pos (n+1) K univ`, for every $n$), so the main theorem holds under the usual hypothesis (`Nt.exact_indescribable`).

* Definition: `Foundations/Indescribable.lean`. Prenex second-order formulas over $(V_\alpha, \in)$ with predicates; `SO true n k` is $\Pi^1_n$ with $k$ free set variables.
  $K$ is $\Pi^1_n$-indescribable if every $\Pi^1_n$ sentence true in $(V_K, \in, R)$, for any $R \subseteq V_K$, is true in $(V_\alpha, \in, R \cap V_\alpha)$ for some $\alpha \lt K$.
* Proof: `Properties/Indescribable.lean`.
  1. A family $(l_i, Y_i)$ is coded by one class $R$ of triples $(i, (l_i, x))$, $x \in Y_i$. "All $Y_i$ are $l_i$-positive in $\pi$, $l_i \le n$" becomes `Gf n π R`.
  2. For $\kappa \lt \alpha$, "$X$ is $n$-positive in $\kappa$" is first-order over $V_\alpha$, $\alpha$ a limit (`posD`), because the families on $\kappa$ are elements of $V_\alpha$.
  3. "$X$ is $n$-positive in $\alpha$" is $\Pi^1_n$ over $V_\alpha$ (`posS`), and so is `Gf n α R` (`GfS`). The quantifier $\forall i$ in front of a $\Pi^1_n$ formula is replaced by one over the classes $\lbrace i \rbrace$,
     so no choice of classes is needed.
  4. Reflect `Gf n K R`, together with "$\alpha$ is a limit", to some $\kappa \lt K$.
* The converse is not claimed. It is not needed.
* The value of $\psi_\Omega(\varepsilon_{K+1})$ is the same for all $K$ that satisfy the hypothesis (`Nt.limO_indep`).

### 1.2 No version without a large $K$

The ordering of terms is defined through their values, so it needs $K$. `Nt.cmp_ok` (comparison) and `Nt.psR_iff` (legality) describe order and legality by recursion on terms, without
ordinals, but only for terms with a given $K$. Still to do: define the order and the legal terms by these recursions alone, and prove linearity and well-foundedness without $K$.
The well-ordering proof (`LowerBound/WellOrdering`) works with abstract relations and a list of facts, and may be reusable; the facts themselves are now proved with ordinals.

### 1.3 The order on terms is not shown to be computable

Lean shows that it is first-order definable over $V_\omega$ (`LowerBound/Terms/AllDefinable.lean`). The recursions in `cmp_ok` and `psR_iff` are clearly computable, but this is not stated in Lean.
See also 2.1. For the terms of $C$ there is a computable order: 1.6.

### 1.4 Values of particular terms

Proved: $\psi_\Omega(0)$, $\psi_\Omega(1)$, $\psi_\Omega(\Omega)$, and $\psi_\pi(b)$ for $b \lt \pi = \mu^+$. Everything else in the table in `document/ocf.pdf` marked $\dagger$ is not in Lean. This covers
$\zeta_0$, $\Gamma_0$, the Bachmann–Howard ordinal, and all values of $\psi_K$. The strengths given for $\mathsf{KPi}$ ( $\psi_\Omega(Z + I^+)$ ) and $\mathsf{KPM}$ ( $\psi_\Omega(Z + M^+)$ ) are conjectures.

### 1.5 Not covered

* Fundamental sequences for $\psi$. For $C$ they are defined and tested, but it is not proved that they converge: `ReflectionOCF/Single/FUNDAMENTAL_SEQUENCES.md`.
* Comparison with other published collapsing functions. This function was designed for this project; it uses the idea of reflection degrees in base-$\Lambda$ form from
  T. Arai, arXiv:1907.07611, but it is not a transcription of Arai's definition.

### 1.6 The limit of the Degrees of Reflection OCF — solved

`limit_claim : Large T → lim T = PTOω` (`Single/Upper/UpperBound.lean`).

**`lim T ≤ PTOω`** (`lim_le_PTOω`). The proof on paper, with the Lean names, is `ReflectionOCF/Single/UPPER_BOUND.md`. It does not use $\psi$. The files in `Single/Upper/`:

* `Relations`, `Facts`: the relations on terms, and the list `Fc` of facts that the well-ordering proof uses. `Tactics`, `Core`, `Distinguished`, `ClassW`, `Universe`, `Tables`, `ExprInduction`, `Reflection`, `Raise`, `Use`, `Main`: the well-ordering proof in a model of $\mathsf{KP}+\Pi_{n+3}$-reflection (`Sw.least`).
* `Successor`, `Terms`, `Climb`, `Exprs`, `Concrete`, `ConcreteFacts`: the facts hold for the terms of $C$ (`fl_RC`).
* `OrderDefinable`, `OrderCorrect`, `RelationsDefinable`: the relations are first-order definable over $V_\omega$.
* `FactsForModels`, `Models`: transfer to models. The facts there are a second copy of `Fc` with bounded quantifiers (`Fl`); a change in one needs the same change in the other (`Fl.fc` connects them).
* `Segments`: the countable values of height $n$ have no gaps. `UpperBound`: the end of the proof.

**Computable order** (`Single/Notation.lean`, `Single/NotationCorrect.lean`). `CT.lt`, `CT.hull`, `CT.coh` are mutually recursive programs with values in `Bool`; `CT.legal` uses them. They are defined without $T$ and without ordinals.
The proof that they are correct (`CT.lt_iff`, `CT.legal_iff_lg`, `CT.exists_iff`, `CT.type_eq`) shows that they satisfy the recursion `Ph` of `Upper/OrderDefinable.lean`, of which `pr_ok` says that it determines the order.

* "Computable" means: executable Lean definitions, by recursion with a termination proof. It is not stated with Mathlib's `Computable`, and there is no proof in Lean that the order is primitive recursive.
* The programs are not efficient. The running time seems to grow exponentially with the nesting (about 0.5 s for the terms with $T\uparrow\uparrow 17$).

Still open here:

* That `CT.lt` is linear and well-founded is proved only from `Large T` (compare 1.2). The statements do not mention $T$, so a proof without it is meaningful.
* `PTO` is a supremum over all arithmetical orders. That the proof-theoretic ordinals are also reached by initial segments of `CT.lt` is not stated in Lean.
* The remaining entries of the value table (below).

**`PTOω ≤ lim T`** (`PTOω_le_lim`). `Nt.exact_type` gives $|\mathsf{KP}+\Pi_N\text{-reflection}|$ as the order type of the countable $\psi$-terms. `dat` (`Single/Map.lean`) sends terms to values of $C$, and is strictly increasing (`mon`).

* $K\mapsto C(T\uparrow\uparrow(N-1),0)=:\hat K$, $\Lambda=C(T,\hat K)$, $m^+\mapsto C(T(\hat m+1),\hat m)$. The coefficient $\hat m$ makes the root of a chain of indices visible in the first argument.
* Codes, all between $\Lambda$ and $T$: a coefficient $c$ of a degree becomes $C(T+\hat c,\Lambda)$ (`Rs`), a stage $(s,d)$ becomes $C(\hat d+1,C(T+\hat s,\Lambda))$ (`SU`), a limit.
* A sequence of degrees becomes one exponent (`Os`): $\hat\nu_k$, or $\hat\nu_k+T^{o_{k+1}+1}$ if a later degree is not $0$. The formation rule lowers it (`Os_rul`).
* If $\hat\pi=C(\rho+T^\gamma,\beta)$ and $u$ is the code of the stage, then $\psi_\pi^\nu(s)\mapsto C(\rho+T^{[\gamma]_u}(u+1)+T^{o(\nu)},\beta)$, with $[\gamma]_u$ (`bd`) a bound below $\gamma$ of all $\delta\lt\gamma$ with coefficients $\le u$.
* `H_close`: elements of $H_u(\kappa)$ below $\hat\pi$ are below such a $\kappa$. `tr`, `rtr`: hulls are transferred in both directions. `mon_step`: the case distinction of `Nt.cmp_ok`.

## 2. How to read the statement

### 2.1 `PTO`

`Foundations/ProofTheoreticOrdinal.lean` defines `PTO N` as the supremum of the order types of well-orderings $\prec$ for which $\mathsf{KP} + \Pi_N$-reflection proves transfinite induction.

* Provable means true in all models in `Type` (completeness and Löwenheim–Skolem; this identification is part of the definition, not a theorem here).
* $\prec$ may be **any arithmetical relation** (first-order definable over $V_\omega$), not only a primitive recursive one. The upper bound therefore also holds for the primitive recursive version.
  The lower bound for that version needs 1.3.
* $\mathrm{TI}(\prec)$ is stated for sets $s \subseteq V_\omega$, not for classes.
* $\mathsf{KP}$ includes infinity and foundation for all formulas.

### 2.2 `limO`

`limO B` is the least $\kappa$ with

$$H_{\varepsilon_{K+1}}(\kappa) \cap \Omega \subseteq \kappa.$$

This is $\psi_\Omega(\varepsilon_{K+1})$ written out, without the condition that the input is available, because $\varepsilon_{K+1}$ is not in the hulls.
`limO_eq` gives it as a supremum of values of $\psi_\Omega$.

### 2.3 Properties that may surprise

* $\psi_\Omega$ is not increasing: $\psi_\Omega(\varepsilon_0) = \varepsilon_0 \cdot \omega$, but $\psi_\Omega(\Omega) = \varepsilon_0$.
* $\psi_\pi^\nu(a) = \pi$ when the inputs are not available. Only values below $\pi$ are proper collapses.
* Nonzero degrees have coefficients $\ge Z = \omega^{K \mathbin{\sharp} K}$. This threshold separates the stages that produce powers of $\omega$ and the predicative part from those that produce regular cardinals.
  It is a choice that makes proofs simpler, not a property of the ordinals.

## 3. Build status

* All modules compile with Lean 4.20.0 against Mathlib v4.20.0. `lake build` succeeds with the prebuilt Mathlib cache (Windows, 2026-12-30).
* The documents are written in Typst: `typst compile document/ocf.typ` and `typst compile document/DoR-ocf.typ`.
* `Audit.lean` was run. Every listed theorem uses at most `propext`, `Classical.choice` and `Quot.sound`.
* `LowerBound/WellOrdering/Core.lean` is the slowest file (over two minutes), then `ClassW.lean` and `TransfiniteInduction.lean`. Some files raise `maxHeartbeats`.
* A few linter warnings (unused tactic, unused variable) remain.
* No licence has been chosen.

## 4. Notes on the code

* **Origin.** This project was cut out of a larger one that also treats other collapsing functions. Shared files were reduced to the declarations used here.
  The larger project also contains, for $N = 3$, a proof that this function has the same limit as two other notation systems (`limO_three`); it was left out.
* **Namespaces** still have the short names of the larger project:

| Namespace | Content |
|---|---|
| `ROCF` | formulas, models, `PTO` |
| `ROCF.Own` | the functions $\psi$ and their properties |
| `ROCF.Upper` | the abstract calculus |
| `ROCF.ON` | embedding into ramified set theory |
| `ROCF.G`, `ROCF.KPc` | formulas with bounded quantifiers; the models obtained from the calculus |
| `ROCF.Lb` | definability tools |
| `ROCF.Ln` | the well-ordering proof, abstractly |
| `ROCF.Nt` | terms, and the lower bound |

* **Names in Lean and on paper.**

| Paper | Lean |
|---|---|
| hypothesis on $K$ | `Big N`, `Pos (N-1) K univ` |
| $H_s(X)$ | `Own.H N K s X` |
| stage $(a, e)$ | `Own.st a e` |
| $\psi_\pi^\nu(a)$ | `Own.psi N K π ν a` |
| $\nu = (\varnothing, \dots, \varnothing)$ | `nl` |
| $\Omega$, $x^+$ | `Om1`, `nxt x` |
| $Z$ | `Zz K`, `B.Z` |
| $\varepsilon_{K+1}$ | `B.th` |
| $K+1$, $\omega^{K+1}$, … | `tow B n` |

* **The shift by $Z$.** The calculus needs hulls closed under all $\omega^x$, which holds for stages $\ge K$. The collapse with argument $a$ in the calculus is therefore $\psi_\pi^\nu(Z \mathbin{\sharp} a)$. See `UpperBound/Instance.lean`.
* **Tactics.** `dq`, `dx`, `un`, `uf` (in `LowerBound/Definability`) prove definability from closure lemmas. `mm`, `mi` (in `UpperBound/Embedding/Derivations.lean`) prove membership in finite sets.

## 5. Suggested order of work

1. State and prove computability of the order (1.3), then the lower bound for primitive recursive orderings.
2. The version without $K$ (1.2).
