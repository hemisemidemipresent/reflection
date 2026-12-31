// Build: typst compile document/DoR-ocf.typ
#import "DoR-ocf-lib.typ": *
#set document(title: "Degrees of Reflection OCF")
#set page(paper: "a4", margin: 2.5cm, numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.8em, below: 0.9em, text(fill: acc, size: 15pt, it))
#show heading.where(level: 2): it => block(above: 1.4em, below: 0.8em, text(size: 12pt, it))
#show link: set text(fill: acc)
#show ref: set text(fill: acc)
#set enum(indent: 0.4em)
#set list(indent: 0.4em)
#set table(stroke: none, inset: (x: 6pt, y: 5pt))
#show table: set par(justify: false)
#show figure.where(kind: table): set block(breakable: true)
#show figure.where(kind: table): set figure.caption(position: top)
#show figure.caption: it => block(sticky: true, it)

#let defn(title, body) = block(width: 100%, stroke: 0.6pt + acc, radius: 3pt, clip: true, breakable: false, {
  block(width: 100%, fill: acc, inset: (x: 9pt, y: 5pt), below: 0pt, sticky: true, text(fill: white, weight: "bold", title))
  block(width: 100%, fill: acc.lighten(96%), inset: 9pt, above: 0pt, body)
})
#let note(body) = block(width: 100%, breakable: false, fill: luma(246), stroke: (left: 2.5pt + acc), inset: 9pt, body)

#let lx = math.op("lx")
#let crit = math.op("crit")
#let comp = math.op("comp")
#let nf = math.op("nf")

#align(center)[
  #text(size: 20pt, weight: "bold", fill: acc)[Degrees of Reflection OCF]

  #text(size: 13pt)[Definition, order, fundamental sequences, values]
]
#v(0.8em)

The Degrees of Reflection OCF, $C(alpha, beta)$, is an ordinal collapsing function with two arguments and no other data. It follows the ideas of _Solarzone's Reflection OCF_, with a changed definition. The countable ordinals that it names are exactly those below
$ lim T = sup_n |KP + Pi_n"-reflection"|. $

#note[
  *What is proved.* These statements are proved in Lean 4, assuming that a suitable large $T$ exists: $C$ is total, the comparison rule is correct, normal forms are unique, and the equation above holds.
  That the fundamental sequences of @sec-fs converge is *tested by computer, not proved*. Most of the values in @sec-values are *conjectures*. The table marks the status of each entry.
]

#outline(depth: 1, indent: auto)

= The idea

To name a large countable ordinal, one names an uncountable ordinal and _collapses_ it. Here both steps are done by the same function.

- $C(alpha, beta)$ is always an ordinal *above $beta$*: the next ordinal of kind $alpha$. The second argument is only a starting point.
- The first argument $alpha$ says *what kind* of ordinal. If $alpha$ is small, this is closure under addition of powers of $omega$. If $alpha$ involves the large ordinal $T$, it is regularity, the Mahlo property, or higher reflection.
- A large ordinal such as $Omega = C(T, 0)$ can be used in a first argument again: $C(Omega, 0) = epsilon_0$. This is the collapse.

The simplest cases:
$ C(0, beta) &= beta + 1, \
  C(1, beta) &= "the least limit ordinal above" beta, \
  C(T, beta) &= "the least regular uncountable cardinal above" beta. $

= Definition <sec-def>

== First arguments

$T$ is a large ordinal; what "large" means is stated below. Second arguments are ordinals $beta < T$. First arguments are ordinals $alpha < epsilon_(T+1)$, written in base $T$:
$ alpha = T^(gamma_1) c_1 + dots.c + T^(gamma_k) c_k, quad gamma_1 > dots.c > gamma_k, quad 0 < c_i < T, $
where the exponents $gamma_i$ are written in the same way.

- The *coefficients* of $alpha$ are $c_1, dots, c_k$ and, hereditarily, the coefficients of $gamma_1, dots, gamma_k$. An ordinal $alpha$ with $0 < alpha < T$ has one coefficient, itself.
- The *last exponent* is $lx(alpha) = gamma_k$, and $lx(0) = 0$. So $lx(alpha) = 0$ if $0 < alpha < T$, and $lx(T) = 1$, $lx(T^2 dot 3 + T dot omega) = 1$, $lx(T^T) = T$.

== Positive sets

This notion replaces "stationary" and its generalizations. Let $pi$ be an ordinal and $X$ a set of ordinals.

#defn[Positive][
  - $X$ is *0-positive* in $pi$ if $X inter pi$ is unbounded in $pi$.
  - $X$ is *$(n+1)$-positive* in $pi$ if $pi$ is a limit and, for every family $(Y_i)_(i < pi)$ where each $Y_i$ is $l_i$-positive in $pi$ for some $l_i <= n$, there is $kappa in X$ with $0 < kappa < pi$ such that $Y_i$ is $l_i$-positive in $kappa$ for all $i < kappa$.
  "$pi$ is $n$-positive" means that the set of all ordinals is $n$-positive in $pi$.
]

So $pi$ is 0-positive iff it is $0$ or a limit, and 1-positive iff it is regular and uncountable. In a regular uncountable $pi$, 1-positive sets are the stationary sets. A 2-positive $pi$ is an analogue of a weakly compact cardinal, and an $(n+1)$-positive $pi$ of a $Pi^1_n$-indescribable cardinal: $Pi^1_n$-indescribability implies it.

#defn[Under $V = L$][
  For every $n >= 1$, *$(n+1)$-positive is the same as $Pi^1_n$-indescribable*. This holds for ordinals $pi$, and also for sets $X$ in a regular uncountable $pi$. In particular, 2-positive is the same as weakly compact.
]

The case $n = 0$ is different: $omega_1$ is 1-positive, but $Pi^1_0$-indescribable means inaccessible.

_Reason._ Call $X$ _0-stationary_ in $pi$ if it is unbounded in $pi$, and _$n$-stationary_ in $pi$ if for all $m < n$ and all $m$-stationary $S$ in $pi$ there is $kappa in X$, $kappa < pi$, such that $S$ is $m$-stationary in $kappa$.
+ $Pi^1_n$-indescribable implies $(n+1)$-positive: the hypothesis on the family $(Y_i)$ is a $Pi^1_n$ statement, so it reflects. (Without $V = L$; proved in Lean for ordinals $pi$.)
+ $n$-positive implies $n$-stationary: by induction on $n$, with constant families $Y_i = S$. (Without $V = L$.)
+ $(n+1)$-stationary implies $Pi^1_n$-indescribable, for $n >= 1$ and regular uncountable $pi$. This is a theorem of Bagaria, Magidor and Sakai (_Reflection and indescribability in the constructible universe_, Israel J. Math. 208, 2015), and needs $V = L$.

The equivalence is not formalized in Lean. It can fail without $V = L$: if $pi$ Cohen reals are added to a weakly compact $pi$, then $pi$ is still 2-positive, but $2^omega >= pi$.

*Assumption on $T$:* $T$ is $n$-positive for every $n >= 1$. One measurable cardinal is enough. Under $V = L$ the assumption says that $T$ is $Pi^1_n$-indescribable for every $n$.

== The definition

#defn[Hulls, coherence, the classes $A_n$, and $C$][
  *Hulls.* $H_s (X)$ is the least set that contains $X union {0}$ and is closed under $eta, gamma |-> C(eta, gamma)$ for those $eta$ whose coefficients are all in the set *and smaller than $s$*. We write $H_s (kappa)$ if $X$ is the set of ordinals below $kappa$.

  *Coherence.* A coefficient $c$ is _coherent_ at $kappa$ if $c in H_c (kappa)$. An ordinal $alpha$ is coherent at $kappa$ if all its coefficients are.

  *The classes $A_n (alpha)$.* $kappa in A_n (alpha)$ if $kappa$ is $n$-positive (for $alpha != 0$), and for every $alpha' < alpha$ that is coherent at $kappa$, the set
  $ A_n (alpha') inter A_(n+1) (lx(alpha')) inter A_(n+2) (lx(lx(alpha'))) inter dots.c $
  is $n$-positive in $kappa$. (Every $kappa$ is in $A_n (0)$.)

  *The function.* $C(alpha, beta)$ is the least $kappa > beta$ such that $alpha$ is coherent at $kappa$ and
  $ kappa in A_0 (alpha) inter A_1 (lx(alpha)) inter A_2 (lx(lx(alpha))) inter dots.c. $
]

*Why this is not circular.* The definition of $C(alpha, beta)$ uses hulls $H_c$ only for coefficients $c$ of $alpha$, and of smaller first arguments with smaller coefficients; and $H_c$ uses $C(eta, gamma)$ only if all coefficients of $eta$ are below $c$. So the recursion is on the largest coefficient. The classes $A_n (alpha)$ at $kappa$ refer to $A_m (alpha')$ only below $kappa$.
In the Lean definition, the coefficients of $alpha'$ also have a bound; it is proved that this bound does not matter.

*Why the values exist.* $C(alpha, beta) < T$ for all $alpha < epsilon_(T+1)$ and $beta < T$. This is where the size of $T$ is needed.

== How to read it

+ *$alpha < T$.* Then only $A_0 (alpha)$ matters: for each coherent $alpha' < alpha$, there are unboundedly many $kappa' < kappa$ of kind $alpha'$. Equivalently, $kappa$ is closed under $C(alpha', dot)$. For $alpha <= beta$ this gives
  $ C(alpha, beta) = beta + omega^alpha. $
+ *$alpha = T$.* $lx(T) = 1$, so $kappa in A_1 (1)$: $kappa$ is 1-positive, that is, regular uncountable.
+ *$alpha = T^2$.* $lx(T^2) = 2$, so $kappa in A_1 (2)$: the set $A_1 (1)$ of regular cardinals is stationary in $kappa$, so $kappa$ is weakly Mahlo.
+ *$alpha = T^T$.* $lx(T^T) = T$ and $lx(T) = 1$, so $kappa in A_2 (1)$: $kappa$ is 2-positive. In general, let #box[$tw(0) = 1$] and #box[$tw((n+1)) = T^(tw(n))$]. Then
  $ C(tw(n), beta) = "the least" kappa > beta "that is" n"-positive". $
  Under $V = L$, for $n >= 2$, this is the least $Pi^1_(n-1)$-indescribable cardinal above $beta$. In particular $K = C(T^T, 0)$ is then the least weakly compact cardinal.

The coherence condition matters only if a coefficient of $alpha$ is a collapse of something larger. For example $epsilon_0 = C(Omega, 0)$ is not in $H_(epsilon_0) (epsilon_0)$, because $Omega$ is not below $epsilon_0$. So $C(epsilon_0, 0)$ has to be above $epsilon_0$; it is $epsilon_0 dot 2$, and not $epsilon_0$.

= Terms and the order <sec-order>

== Terms

A term is $0$, or $C(a, b)$, or $T^e dot c + r$. Terms of the third kind are used only for ordinals $>= T$, so they occur only in first arguments and inside them. $1$ is $C(0, 0)$, and $b + 1$ is $C(0, b)$. $T$ is $T^1 dot 1 + 0$.

== The comparison rule

Everything follows from one theorem (`C_lt_iff`): for $alpha < alpha'$,
$ C(alpha, beta) < C(alpha', beta') quad <==> quad beta < C(alpha', beta') "and" alpha "is coherent at" C(alpha', beta'). $
Coherence is decided by going through the subterms. This gives three procedures that call each other.

#defn[The algorithm][
  *Order, $x < y$.*
  + $0$ is below everything else. Every $C(a, b)$ is below every $T^e c + r$.
  + $T^e c + r < T^(e') c' + r'$: compare $(e, c, r)$ and $(e', c', r')$ lexicographically.
  + $x = C(a, b)$, $y = C(a', b')$:
    - if $a = a'$: $x < y$ iff $b < b'$;
    - if $a < a'$: $x < y$ iff $b < y$ and $a$ is coherent at $y$;
    - if $a > a'$: $x < y$ iff *not* ($b' < x$ and $a'$ is coherent at $x$).

  *Coherence of $x$ at $kappa$.*
  + $0$ is coherent.
  + $C(a, b)$ is coherent iff $C(a, b) in H_(C(a, b)) (kappa)$.
  + $T^e c + r$ is coherent iff $e$ and $r$ are, and $c in H_c (kappa)$.

  *Hulls, $x in H_s (kappa)$.* For $x = T^e c + r$ it means: all coefficients of $x$ are in $H_s (kappa)$ and below $s$. An _admissible_ first argument $a$ is one with $a in H_s (kappa)$ and, if $a$ is of the form $C(dots)$, also $a < s$.
  + $0 in H_s (kappa)$.
  + $C(a, b) in H_s (kappa)$ iff $C(a, b) < kappa$, or $a$ is admissible and $b in H_s (kappa)$.
  + $T^e c + r in H_s (kappa)$ iff $e$ and $r$ are admissible, $c in H_s (kappa)$ and $c < s$.
]

The rule for $a = a'$ is correct for terms in normal form. The procedures end because the calls are for smaller terms. Results should be stored: without this the running time grows exponentially.

== Normal forms

$C(alpha, dot)$ is constant between its values: if $beta <= gamma < C(alpha, beta)$, then $C(alpha, gamma) = C(alpha, beta)$. For example $C(1, 5) = C(1, 0) = omega$. So the second argument is taken least.

#defn[Normal form][
  + $0$ is in normal form.
  + $T^e c + r$ is in normal form if $e, c, r$ are, $e != 0$, $c != 0$, $c < T$, and $r < T^e$. (The last condition means: if $r = T^(e') c' + r'$, then $e' < e$.)
  + $C(a, b)$ is in normal form if $a$, $b$ are, $b < T$, and one of these holds: $b = 0$; or $a = 0$; or $b = C(a, d)$ for some $d$; or $b = C(z, d)$ with $z > a$, and $a$ is coherent at $b$.
]

For terms in normal form: different terms have different values, and the algorithm decides the order of the values. The terms below $Omega$ name exactly the ordinals below $lim T$.

*Finding the normal form of $C(a, x)$.* Let $v = C(z, d)$. The _components_ of a term $x$ below $kappa$ are found by decomposing $x$ and stopping at every $C(dots) < kappa$ whose first argument is not $0$; successors are always decomposed. The *largest critical part* $crit v$ is the maximum of $d$ and the components of $z$ and $d$ below $v$. Then $nf(a, x)$, the normal form of $C(a, x)$, is $C(a, x')$ with the following $x'$.
+ If $C(a, x)$ is in normal form, $x' = x$.
+ Otherwise $x = C(z, d)$. If $z = 0$ or $x < nf(a, d)$, use $d$ in place of $x$ and repeat.
+ Otherwise use $crit x$ in place of $x$ and repeat.

== Worked comparisons

Let $omega = C(1, 0)$, $Omega = C(T, 0)$, $K = C(T^T, 0)$, $epsilon_0 = C(Omega, 0)$.

+ *$C(omega, 0) < C(Omega, 0)$*, that is $omega^omega < epsilon_0$. First arguments: $omega < Omega$, since $1 < T$, $0 < Omega$, and $1$ is coherent everywhere. Now $0 < epsilon_0$, and $omega$ is coherent at $epsilon_0$: its first argument $1$ is below $omega$. So the answer is yes.
+ *$C(T dot K, 0) < K$.* First arguments: $T dot K < T^T$, since $1 < T$ for the exponents. The coefficient $K$ is coherent at $K$: $K in H_K (K)$, since the only coefficient of $T^T$ is $1$, and $1 < K$. So the answer is yes, although $K$ occurs in the smaller term.
+ *$C(Omega, 0) < C(epsilon_0, 0)$.* Here $Omega > epsilon_0$, so we ask whether $0 < epsilon_0$ and $epsilon_0$ is coherent at $epsilon_0$. It is not: $epsilon_0 < epsilon_0$ is false, and $Omega$ is not below $epsilon_0$. So the answer is yes: $epsilon_0 < C(epsilon_0, 0)$.

= Fundamental sequences <sec-fs>

For a limit $v = C(a, b)$ in normal form we define $v[0] < v[1] < dots.c$. The rules are like those of Buchholz's hydra: find the place that changes, find a bad root, and copy.

== The place that changes

Let $T^e dot c$ be the last summand of $a = rho + T^e dot c$ (with $e = 0$ if the last summand is below $T$). Only this summand changes.

#figure(
  table(
    columns: (auto, auto, 1fr), align: left,
    table.hline(stroke: 0.8pt),
    [*Last summand*], [*Approximation of $a$*], [*Meaning*],
    table.hline(stroke: 0.4pt),
    [$c = c_0 + 1$, $e = 0$], [$rho + c_0$], [$a$ is a successor],
    [$c = c_0 + 1$, $e = e_0 + 1$], [$a[s] = rho + T^e c_0 + T^(e_0) s$], [$a$ depends on a _stage_ $s < T$],
    [$c = c_0 + 1$, $e$ a limit], [$a[x] = rho + T^e c_0 + T^(e[x])$], [look into $e$ in the same way],
    [$c$ a limit], [$a[x] = rho + T^e c[x]$], [$c$ is the _active coefficient_],
    table.hline(stroke: 0.8pt),
  ),
  caption: [How a first argument is approximated.],
)

An active coefficient $c$ is itself a value $C(dots)$, so the question repeats for $c$. This gives the *path* of $v$:
$ v = t_0, t_1, dots, t_k, $
where $t_(i+1)$ is the active coefficient of the first argument of $t_i$, and the first argument $a_k$ of $t_k$ is a successor or depends on a stage.

*Replacing.* To replace $t_(i+1)$ by $x$ in $t_i = C(a, b)$ means to form $nf(a[x], crit t_i)$. Changes are carried up the path in this way until $v$ is reached. The use of $crit t_i$ instead of $b$ is necessary: $C(epsilon_0, 0) = epsilon_0 dot 2$, but the ordinals $C(epsilon_0 [n], 0)$ are all below $epsilon_0$.

== The rules

#defn[The sequence $v[n]$][
  *Rule 1: $a_k = a + 1$ is a successor.* Let $x_0 = nf(a, crit t_k)$ and $x_(i+1) = nf(a, x_i)$. In $v[n]$, $t_k$ is replaced by $x_n$.

  *Rule 2: $a_k$ depends on a stage.* Then $t_k$ is a regular cardinal. The *bad root* $r = C(a', b')$ is the last node before $t_k$ in the path with $r < t_k$.

  - *No bad root.* The cofinality of $v$ is $t_k$, and there is no sequence of length $omega$. For $x < t_k$, $v[x]$ is $v$ with $t_k$ replaced by $x$. This does not happen for countable $v$.
  - Otherwise let $c$ be the node after $r$ (it can be $t_k$).
    + *Rule 2a, $t_k$ collapses to $r$*: if $crit t_k < r$ and $a_k [c] <= a'$. Let $r_0 = crit r + 1$, and let $r_(i+1)$ be $r$ with $t_k$ replaced by $r_i$. In $v[n]$, $r$ is replaced by $r_(n+1)$.
    + *Rule 2b*: in all other cases. Let $m = max(crit t_k, crit r)$, $s_0 = 1$, and let $s_(i+1)$ be $c$ with $t_k$ replaced by $nf(a_k [s_i], m)$. In $v[n]$, $t_k$ is replaced by $nf(a_k [s_n], m)$.
]

Rule 2b is the rule for $psi_0 (Omega_omega)$: the part of the path after the bad root is copied, and each copy supplies the stage of the next one. Rule 2a is diagonalization: everything that can be built below $t_k$ is already below $r$, so $r$ itself is iterated.

*The limit of the notation.* $lim T$ has the sequence $C(C(tw(n), 0), 0)$: $omega^omega$, $epsilon_0$, $C(K, 0)$, …

== Worked examples

*Rule 1.* $v = C(C(T dot 2 + omega, 0), 0)$. The path is $v$, $C(T dot 2 + omega, 0)$, $omega$. The first argument of $omega = C(1, 0)$ is $1 = 0 + 1$, so $omega$ is replaced by $1, 2, 3, dots$:
$ v[n] = C(C(T dot 2 + (n + 1), 0), 0). $

*Rule 2a.* $v = C(Omega, 0)$. The path is $v, Omega$. The first argument $T$ of $Omega = C(T, 0)$ depends on a stage: $T[s] = s$. The bad root is $r = v$, and $c = Omega$. Now $crit Omega = 0 < v$, and $T[Omega] = Omega$ is $<=$ the first argument $Omega$ of $v$. So $Omega$ collapses to $v$. We get $r_0 = 1$, $r_(i+1) = C(r_i, 0)$ and $v[n] = r_(n+1)$:
$ v[0] = C(1, 0) = omega, quad v[1] = C(omega, 0) = omega^omega, quad v[2] = C(omega^omega, 0) = omega^(omega^omega). $

*Rule 2b.* $v = C(K, 0)$. The path is $v, K$. The first argument $T^T$ of $K$ depends on a stage: $T^T [s] = T^s$. The bad root is $v$, and $c = K$. Again $crit K = 0 < v$, but $T^T [K] = T^K$ is larger than the first argument $K$ of $v$. So rule 2b applies, with $m = 0$ and $s_0 = 1$:
$ s_1 = C(T, 0) = Omega, quad s_2 = C(T^Omega, 0), quad s_3 = C(T^(C(T^Omega, 0)), 0), quad dots, quad v[n] = C(s_(n+1), 0). $

*Rule 2b with a critical part.* $v = C(Omega_2, 0)$, $Omega_2 = C(T, Omega)$. As for $Omega$, $T[s] = s$, but now $crit Omega_2 = Omega$ is not below $v$. So $m = Omega$, $s_0 = 1$ and $s_(i+1) = C(s_i, Omega)$:
$ v[0] = C(C(1, Omega), 0), quad v[1] = C(C(C(1, Omega), Omega), 0), quad dots $
Here $C(1, Omega) = Omega + omega$, $C(Omega + omega, Omega) = omega^(Omega + omega)$, and so on, with limit $epsilon_(Omega+1)$. This is why $v$ should be the Bachmann–Howard ordinal.

#figure(
  table(
    columns: (auto, 1fr), align: left,
    table.hline(stroke: 0.8pt),
    [*$v$*], [*$v[0]$, $v[1]$, $v[2]$*],
    table.hline(stroke: 0.4pt),
    [$C(1, 0)$], [$1, quad 2, quad 3$],
    [$C(epsilon_0, 0)$], [$C(omega, epsilon_0), quad C(omega^omega, epsilon_0), quad C(omega^(omega^omega), epsilon_0)$],
    [$C(Omega + 1, 0)$], [$C(Omega, 0), quad C(Omega, C(Omega, 0)), quad C(Omega, C(Omega, C(Omega, 0)))$],
    [$C(C(T + 1, 0), 0)$], [$C(Omega, 0), quad C(Omega_2, 0), quad C(Omega_3, 0)$],
    [$C(C(T dot 2, 0), 0)$], [$C(C(T + 1, 0), 0), quad C(C(T + C(T + 1, 0), 0), 0), quad dots$],
    [$C(C(T^2, 0), 0)$], [$C(Omega, 0), quad C(C(T dot Omega, 0), 0), quad C(C(T dot C(T dot Omega, 0), 0), 0)$],
    [$C(C(T^(T^T), 0), 0)$], [$C(K, 0), quad C(C(T^(T^K), 0), 0), quad dots$],
    [$C(T^K dot 2, 0)$], [$C(T^K + T, 0), quad C(T^K + T^(C(T^K + T, 0)), 0), quad dots$ #h(0.6em) (uncountable, rule 2a)],
    table.hline(stroke: 0.8pt),
  ),
  caption: [More fundamental sequences, computed by the program.],
)

#note[
  *Status.* For about 175 000 limits of cofinality $omega$ the program checked that $v[n]$ is in normal form, increasing, below $v$, and passes the largest listed term below $v$. For about 92 000 terms of regular cofinality the same was checked for some $x$. (The lists overlap.) No error was found. There is no proof that $sup_n v[n] = v$.
  Proved is only that $nf(a, x)$ is a normal form with the value $C(a, x)$.
]

= Values <sec-values>

Here $Omega = C(T, 0)$, and $|S|$ is the proof-theoretic ordinal of the theory $S$. The status of an entry is #L (in Lean), #E (a short argument, below) or #Q (conjecture).

#table(
  columns: (auto, 1fr, 1fr, auto), align: left,
  table.hline(stroke: 0.8pt),
  table.header([*Expression*], [*Ordinal*], [*Collapse of …*], [*Status*], table.hline(stroke: 0.4pt)),
  [$C(0, 0)$], [$1$], [$0$], L,
  [$C(1, 0)$], [$omega$], [$1$], L,
  [$C(omega, 0)$], [$omega^omega$], [$omega$], E,
  [$C(Omega, 0)$], [$epsilon_0$], [$Omega$], L,
  [$C(C(Omega, Omega), 0)$], [$zeta_0$], [$Omega dot 2$], Q,
  [$C(C(Omega dot 2, Omega), 0)$], [$Gamma_0$], [$Omega^2$], Q,
  [$C(C(T, Omega), 0)$], [$psi_0(Omega_2)$, $|KP|$\ (Bachmann–Howard Ordinal)], [$Omega_2$], Q,
  [$C(C(T + 1, 0), 0)$], [$psi_0(Omega_omega)$, $|Pi^1_1-sans("CA")_0|$\ (Buchholz Ordinal)], [$Omega_omega$], Q,
  [$C(C(T dot 2, 0), 0)$], [$psi_0(Omega_Omega_dots.down)$, $|Pi^1_1-sans("TR")_0|$\ (Extended Buchholz Ordinal)], [$I$, the least inaccessible], Q,
  [$C(C(T dot omega, 0), 0)$], [], [the least $omega$-inaccessible], Q,
  [$C(C(T^2, 0), 0)$], [], [$M$, the least Mahlo], Q,
  [$C(C(T, C(T^2, 0)), 0)$], [$|sans("KPM")|$\ (Small Rathjen Ordinal)], [the next regular cardinal after $M$], Q,
  [$C(C(T^omega, 0), 0)$], [], [the least $omega$-Mahlo], Q,
  [$C(C(T^T, 0), 0)$], [], [$K$, the least 2-positive cardinal], Q,
  [$C(C(T, C(T^T, 0)), 0)$], [$|KP + Pi_3"-reflection"|$\ (Large Rathjen Ordinal)], [the next regular cardinal after $K$], Q,
  [$C(C(T^(T^T), 0), 0)$], [], [$KK_4$, the least 3-positive cardinal], Q,
  [$C(C(T, C(T^(T^T), 0)), 0)$], [$|KP + Pi_4"-reflection"|$\ (Duchhardt Ordinal)], [the next regular cardinal after $KK_4$], Q,
  [$lim T$], [$sup_n |KP + Pi_n"-reflection"|$\ (Small Stegert Ordinal)], [---], L,
  table.hline(stroke: 0.8pt),
)

- *Status.* It refers to the ordinal in the second column. For the last entry, the equation with the supremum is proved; the traditional name is not covered.
- *Sums and powers.* $C(0, beta) = beta + 1$, and $C(alpha, beta) = beta + omega^alpha$ for $alpha <= beta$ (both proved). So $C(Omega, Omega) = Omega dot 2$.
- *$C(omega, 0) = omega^omega$.* Let $kappa = C(omega, 0)$. It is closed under $C(n, dot)$ for all $n < omega$, so $kappa > omega$. Hence $C(omega, 0) = C(omega, omega) = omega + omega^omega = omega^omega$.
- *Large cardinals.* "Inaccessible" and "Mahlo" are the weak notions. Proved: $C(T, beta)$ is the least regular uncountable cardinal above $beta$, $C(T^2, beta)$ the least regular one in which the regular cardinals are 1-positive (that is, stationary, so it is Mahlo), and $C(tw(n), beta)$ the least $n$-positive ordinal above $beta$. The descriptions with $T dot 2$, $T dot omega$ and $T^omega$ are conjectures.
// - *Differences* That table has the recursive analogues of the cardinals: $omega_1^"CK"$ for $Omega$, recursively Mahlo for Mahlo, $Pi_(n+1)$-reflecting for $n$-positive. $C(T dot omega, 0)$ and $C(T^omega, 0)$ are regular here, as in its "simplified" column. Values with an incoherent first argument are moved up: $C(epsilon_0, 0) = epsilon_0 dot 2$, not $epsilon_0$.

= Where to find it

#table(
  columns: (auto, 1fr), align: left,
  table.hline(stroke: 0.8pt),
  [*File in `ReflectionOCF/Single/`*], [*Content*],
  table.hline(stroke: 0.4pt),
  [`Definition.lean`, `Existence.lean`], [the definition; all values exist; the comparison rule],
  [`Values.lean`], [the values that are proved],
  [`Upper/UpperBound.lean`], [the limit theorem `limit_claim`],
  [`Notation.lean`, `NotationCorrect.lean`], [the algorithm for the order and normal forms; its correctness],
  [`FundamentalSequences.lean`], [the fundamental sequences],
  [`fundamental_sequences.js`], [the same in JavaScript, with a parser for terms],
  table.hline(stroke: 0.8pt),
)

*Open:* a proof that the fundamental sequences converge; proofs of the conjectured values; a proof that the order is well-founded without the assumption that a large $T$ exists.
