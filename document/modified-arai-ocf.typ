// Build: typst compile document/ocf.typ
#import "DoR-ocf-lib.typ": acc, KP
#set document(title: "Modified Arai's OCF")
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

// Boxes
#let defn(title, body) = block(width: 100%, stroke: 0.6pt + acc, radius: 3pt, clip: true, breakable: false, {
  block(width: 100%, fill: acc, inset: (x: 9pt, y: 5pt), below: 0pt, sticky: true, text(fill: white, weight: "bold", title))
  block(width: 100%, fill: acc.lighten(96%), inset: 9pt, above: 0pt, body)
})
#let note(body) = block(width: 100%, breakable: false, fill: luma(246), stroke: (left: 2.5pt + acc), inset: 9pt, body)
#let abc(body) = { set enum(numbering: "(a)"); body }
#let rom(body) = { set enum(numbering: "(i)"); body }

// Exercises: `ex(key)` starts an exercise, `ans(key)` its answer, `exref(key)` refers to it
#let exc = counter("exercise")
#let exnum(key) = context {
  let loc = query(label("ex-" + key)).first().location()
  link(loc, str(exc.at(loc).first()))
}
#let ex(key) = {
  parbreak()
  exc.step()
  [#metadata(key)#label("ex-" + key)]
  text(fill: acc, weight: "bold", context exc.display("1."))
  h(0.4em)
}
#let ans(key) = { parbreak(); strong[#exnum(key)#text(fill: acc)[.]]; h(0.4em) }
#let exref(key) = [Exercise~#exnum(key)]

// Notation
#let ns = math.class("binary", "#")
#let nn = $nothing$
#let Mh = math.op("Mh")
#let hh(s) = $cal(H)_#s$
#let po(a) = $psi_Omega (#a)$
#let pk(a) = $psi_K (#a)$
#let pz(p, a) = $psi_#p (#a)$
#let ps(p, n, a) = $psi_#p^#n (#a)$
#let dg = $dagger$

#align(center)[
  #text(size: 20pt, weight: "bold", fill: acc)[Modified Arai's OCF]

  #text(size: 13pt)[Definition, examples and exercises]
]
#v(0.8em)

This document explains the Modified Arai's OCF, a system of collapsing functions $ps(pi, nu, a)$, one for each $N >= 3$. It uses the idea of reflection degrees from T.~Arai, #link("https://arxiv.org/abs/1907.07611")[arXiv:1907.07611], but is not a transcription of that definition. Its main property is
$ po(epsilon_(K+1)) = |KP + Pi_N"-reflection"|. $
Sections~#ref(<sec-idea>, supplement: none)–#ref(<sec-work>, supplement: none) treat $N = 3$, where everything can be written with single ordinals. @sec-gen gives the general definition. Exercises are in @sec-ex, answers in @sec-ans.

#note[
  *What is proved.* The equation above, uniqueness of terms, the comparison rules and the values of $pz(pi, b)$ for $b < pi = mu^+$ are proved in Lean 4, assuming that a suitable $K$ exists. Statements marked #dg are paper arguments or expectations only.
]

#outline(indent: auto)

= The idea <sec-idea>

To name a large countable ordinal, take uncountable ordinals such as $Omega = omega_1$, build something with them, and _collapse_ the result to a countable ordinal. A collapse $ps(pi, nu, a)$ has three inputs.
- $pi$, the regular cardinal being collapsed. The value is below $pi$.
- $a$, the _stage_. A larger stage allows more material to be used.
- $nu$, the _degree_: how much reflection the value keeps. We write $nu = nn$, or leave $nu$ out, for "no degree".
The value is the first _gap_: the least $kappa < pi$ such that nothing that can be built from ordinals below $kappa$ at stage $a$ lies in the interval $[kappa, pi)$.

= Ingredients

/ Natural sum: $a ns b$ adds Cantor normal forms termwise. When the terms of $b$ are not larger than those of $a$, it is the ordinary sum, and we then write $a + b$.
/ Next cardinal: $x^+$ is the least uncountable cardinal above $x$. So $0^+ = Omega = omega_1$ and $Omega^+ = omega_2$. We also write $Omega_alpha$ for $omega_alpha$.
/ The top cardinal: $K$ is a large regular cardinal. For $N = 3$ the assumption is: for every family $(S_i)_(i < K)$ of subsets of $K$, each unbounded or stationary in $K$, there is one regular uncountable $kappa < K$ such that for every $i < kappa$ the set $S_i inter kappa$ is unbounded, respectively stationary, in $kappa$. This follows from $Pi^1_1$-indescribability (proved in Lean).
/ The threshold: $Z = omega^(K+K)$, which is $K^2$. It is the smallest coefficient allowed in a degree.

= The definition for $N = 3$ <sec-def>

For $N = 3$ a degree is $nn$ or a single ordinal. Stages are pairs $(a, nu)$, ordered by $a$ first and then by $nu$, with $nn$ smallest. The following notions are defined together, by recursion on stages.

#defn[1. Allowed collapses][
  $ps(pi, nu, a)$ is _allowed_ if $pi <= K$ is regular uncountable and one of these holds:
  #abc[
    + $nu = nn$;
    + $pi = K$ and $nu = a >= Z$;
    + $pi = ps(sigma, mu, b)$ is itself an allowed collapse with $mu != nn$, $b < a$ and $Z <= nu < mu$.
  ]
]

#defn[2. Hulls][
  $hh((a, nu)) (X)$ is the least set containing $X union {0, K}$ and closed under
  - $x, y |-> x ns y$,
  - $x |-> omega^x$ _for $x > K$ only_,
  - $x |-> x^+$ for $x < K$,
  - $pi, b, mu |-> ps(pi, mu, b)$, if the collapse is allowed and $(b, mu) < (a, nu)$.
  We write $hh(a)$ for $hh((a, nn))$, and $cal(H)(kappa)$ when $X$ is the set of all ordinals below $kappa$.
]

#defn[3. Degrees][
  Every ordinal has degree $nn$. For an ordinal $c$, _$pi$ has degree $c$_ if $pi$ is regular uncountable and, for every $d < c$ with $d in hh(d) (pi)$, the set of $kappa < pi$ of degree $d$ is stationary in $pi$.
]

#defn[4. The collapsing function][
  $ps(pi, nu, a)$ is the least $kappa < pi$ such that
  #rom[
    + (closed) $hh((a, nu)) (kappa) inter pi subset.eq kappa$;
    + (inputs available) $pi, a in hh(a) (kappa)$, and if $nu != nn$, also $nu in hh(a) (kappa)$ and $nu in hh(nu) (kappa)$;
    + (degree) $kappa$ has degree $nu$.
  ]
  If there is no such $kappa$, the value is $pi$.
]

#note[
  *Reading the degree rule.* Since degrees start at $Z$, read "$Z + b$" as "degree $b$". A collapse of degree $Z$ can only be collapsed without a degree. One of degree $Z + 1$ also has collapses of degree $Z$, and so on. Degrees strictly decrease along a chain of collapses, so every chain is finite.
]

= How to calculate <sec-val>

== Countable powers of $omega$

There is no $omega^x$ below $K$ in the definition, because the collapses supply it. For countable $b$:
$ po(b) = cases(
  omega^(b+1) &"if" b = epsilon + n "with" epsilon "an epsilon number," n < omega",",
  omega^b &"otherwise."
) $
The exception is needed since the input $b$ must be available below the value, so $po(b) > b$. For $pi = Omega^+$ the same rule reads $pz(Omega^+, b) = omega^(Omega + 1 + b)$ for all $b < epsilon_(Omega+1)$. For example $pz(Omega^+, 0) = Omega dot omega$ and $pz(Omega^+, Omega) = Omega^2$.

== Comparing two collapses

Let $kappa = ps(pi, nu, a)$ and $lambda = ps(rho, mu, b)$ be legal terms (@sec-legal).
+ If $(a, nu) < (b, mu)$: $kappa < lambda$ exactly when $kappa < rho$ and $pi, a, nu in hh((b, mu)) (lambda)$.
+ If $(a, nu) = (b, mu)$ and $pi < rho$: $kappa < lambda$ exactly when $pi < lambda$.
+ Otherwise exchange the two terms.
For $pi = rho = Omega$ and $nu = mu = nn$ this becomes very simple. Let $E(a)$ be the largest countable collapse occurring in $a$ (or $0$).
#align(center)[_If $a < b$, then $po(a) < po(b)$ exactly when $E(a) < po(b)$._]
So $psi_Omega$ is *not* increasing: $epsilon_0 < Omega$, but $po(epsilon_0) = epsilon_0 dot omega > epsilon_0 = po(Omega)$.

== Legal terms <sec-legal>

A term $ps(pi, nu, a)$ is _legal_ if it is allowed and its value is really below $pi$, that is, if condition (ii) can be met. In practice:
#pad(x: 2em)[
  all collapses inside $pi$, $a$ and $nu$ must have a stage below $a$, except those that lie below the value; and collapses inside $nu$ must have a stage below $nu$, with the same exception.
]
Every ordinal that is the value of a term has exactly one legal term, once sums are written in non-increasing order.

*Example.* $po(pk(K))$ is not legal: the inner collapse has stage $K$, but the argument $pk(K)$ is smaller than $K$. $po(po(Omega))$ is legal: the inner collapse is countable and lies below the value.

== A table of values

Entries marked #dg are not proved in Lean.
#table(
  columns: (auto, 1fr), align: left,
  table.hline(stroke: 0.8pt),
  table.header([*Term*], [*Value or meaning*], table.hline(stroke: 0.4pt)),
  [$po(0)$, $po(1)$, $po(omega)$], [$1$, $omega$, $omega^omega$],
  [$po(Omega)$], [$epsilon_0$],
  [$po(po(Omega))$], [$epsilon_0 dot omega$],
  [$po(Omega + 1)$, $po(Omega + omega)$], [$epsilon_1$, $epsilon_omega$ #dg],
  [$po(Omega dot 2)$], [$zeta_0$, the first $alpha = epsilon_alpha$ #dg],
  [$po(pz(Omega^+, Omega)) = po(Omega^2)$], [$Gamma_0$ #dg],
  [$po(Omega^+)$], [Bachmann–Howard ordinal #dg],
  [$pk(0)$], [$Omega_omega$ #dg],
  [$pk(b)$, $b$ small], [$Omega_(omega(1+b))$, for $b$ below the first fixed point of $alpha |-> Omega_alpha$ #dg],
  [$pk(K)$], [the first fixed point of $alpha |-> Omega_alpha$ #dg],
  [$po(K)$], [limit of $po(Omega)$, $po(pk(Omega))$, $po(pk(pk(Omega)))$, … #dg],
  [$I = ps(K, Z, Z)$], [the simplest regular collapse; acts like an inaccessible #dg],
  [$po(Z + I^+)$], [conjectured: $|sans("KPi")|$ #dg],
  [$M = ps(K, Z+1, Z+1)$], [acts like a Mahlo cardinal #dg],
  [$po(Z + M^+)$], [conjectured: $|sans("KPM")|$ #dg],
  [$po(epsilon_(K+1))$], [$|KP + Pi_3"-reflection"|$ (the limit of the system, not itself a term)],
  table.hline(stroke: 0.8pt),
)

= Worked examples <sec-work>

*Example A: $po(1) = omega$.* At stage $1$ the hull contains collapses of stage $0$, so it contains $po(0) = 1$. Closing under $ns$ gives all finite numbers. Hence $kappa >= omega$. For $kappa = omega$, everything below $Omega$ in the hull is a finite sum of finite numbers, so it is closed. The value is $omega$.

*Example B: why $po(epsilon_0) != epsilon_0$.* Condition (ii) requires $epsilon_0 in hh(epsilon_0) (kappa)$. The collapse $epsilon_0 = po(Omega)$ has stage $Omega$, too late for stage $epsilon_0$. So $epsilon_0$ has to be put in by hand, that is, $epsilon_0 < kappa$. The next closed ordinal is $epsilon_0 dot omega$.

*Example C: a comparison.* Compare $po(Omega dot 2)$ and $po(Omega + epsilon_1)$. Here $Omega + epsilon_1 < Omega dot 2$ and $E(Omega + epsilon_1) = epsilon_1 < po(Omega dot 2)$. So $po(Omega + epsilon_1) < po(Omega dot 2)$. If we use $zeta_0 = po(Omega dot 2)$ itself as an input, the order turns round: $E(Omega + zeta_0) = zeta_0$ is not below $po(Omega dot 2)$, so $po(Omega + zeta_0) > po(Omega dot 2)$.

*Example D: collapses of collapses.* Take $M = ps(K, Z+1, Z+1)$. It has degree $Z + 1$ and stage $Z + 1$. By rule 1(c), $ps(M, nu, a)$ needs $a > Z + 1$ and $Z <= nu < Z + 1$, so $nu = Z$. Thus $J = ps(M, Z, Z+2)$ is allowed. It is regular, below $M$ and above $I = ps(K, Z, Z)$. From $J$ only collapses without a degree are possible, because no $nu$ satisfies $Z <= nu < Z$.

*Example E: no monotonicity with degrees.* Let $D(a) = ps(K, a, a)$ and $R = D(Z + K) < K$. Then $Z + R < Z + K$, but the input $Z + R$ has to be available, so $D(Z + R) > R = D(Z + K)$.

= The definition for all $N >= 3$ <sec-gen>

For general $N$ a degree is a sequence $nu = (nu_2, dots, nu_(N-1))$, one entry for each level of reflection. The entries are formal expressions.

#defn[Degree expressions][
  $nn$ is an expression, and if $x, y$ are expressions and $c$ is an ordinal, then $x + Lambda^y dot c$ is one. Here $Lambda$ is only a symbol. All ordinals $c$ occurring in an expression, also inside exponents, are its _coefficients_. We write $c$ for $nn + Lambda^nn dot c$.
]

#defn[Lowering][
  $(nu_k, dots, nu_(N-1)) < xi$ holds if $xi$ has a beginning $p + Lambda^y dot c$ such that $nu_k = p + Lambda^y dot c'$ with $c' < c$, and either $(nu_(k+1), dots, nu_(N-1)) < y$, or $nu_(k+1) = dots.c = nu_(N-1) = nn$.
]

#defn[Positive sets][
  Let $X$ be a set of ordinals.
  - $X$ is $0$-positive in $pi$ if it is unbounded in $pi$.
  - $X$ is $(n+1)$-positive in $pi$ if $pi$ is a limit and for every family $(Y_i)_(i < pi)$, where $Y_i$ is $l_i$-positive in $pi$ for some $l_i <= n$, there is $kappa in X$ with $0 < kappa < pi$ such that $Y_i$ is $l_i$-positive in $kappa$ for all $i < kappa$.
  The assumption on $K$ is that the class of all ordinals is $(N-1)$-positive in $K$.
]

#defn[Allowed collapses, hulls, degrees, values][
  $ps(pi, nu, a)$ is allowed if all coefficients of $nu$ lie between $Z$ and $a$, and one of these holds:
  #abc[
    + $nu = (nn, dots, nn)$;
    + $pi = K$ and $nu = (nn, dots, nn, a)$;
    + $pi = ps(sigma, mu, b)$ is an allowed collapse, $b < a$, and either
      - (lower) $(nu_2, dots, nu_(N-1)) < mu_2$, or
      - (trade) $k >= 2$, $mu_(k+1)$ is the last entry of $mu$ that is not $nn$, and
        $ nu = (mu_2, dots, mu_(k-1), mu_k + Lambda^(mu_(k+1)) dot a, nn, dots, nn). $
  ]
  Hulls are defined as before. A stage is now the pair of $a$ and an ordinal coding $nu$.

  An ordinal $pi$ is in $Mh_k (xi)$ if, for $xi != nn$, all ordinals together are $(k-1)$-positive in $pi$, and for all $(nu_k, dots, nu_(N-1)) < xi$ whose coefficients $c$ satisfy $c in hh(c) (pi)$, the set of all $kappa < pi$ that lie in $Mh_i (nu_i)$ for every $i$ with $k <= i < N$ is $(k-1)$-positive in $pi$.

  $ps(pi, nu, a)$ is the least $kappa < pi$ in $Mh_i (nu_i)$ for all $i$ with $hh((a, nu)) (kappa) inter pi subset.eq kappa$, such that $pi, a$ and all coefficients $c$ of $nu$ are in $hh(a) (kappa)$, and also $c in hh(c) (kappa)$. If there is none, it is $pi$.
]
For $N = 3$ there is only $nu_2$, the trade rule never applies, and every expression that occurs is a single coefficient. This gives @sec-def.

= Exercises <sec-ex>

#heading(level: 2, numbering: none, outlined: false)[Warm-up]

#ex("val") Give the values in Cantor normal form: $po(3)$, $po(omega + 1)$, $po(omega^omega)$, $po(epsilon_0 + 2)$, $po(epsilon_0 dot 2)$.

#ex("write") Write as terms of the system: $omega^3 dot 2 + 5$, #h(0.3em) $epsilon_0 + omega$, #h(0.3em) $epsilon_0 dot omega^omega$, #h(0.3em) $epsilon_0^omega$.

#ex("succ") Simplify: $5^+$, #h(0.3em) $(Omega + omega)^+$, #h(0.3em) $(Omega^+ dot 3)^+$, #h(0.3em) $pk(0)^+$.

#ex("unc") Express $Omega dot omega^2$ and $Omega^3$ as collapses of $Omega^+$.

#ex("card") Which of these are cardinals, and which are regular? $pk(0)$, #h(0.3em) $pz(Omega^+, 0)$, #h(0.3em) $ps(K, Z, Z)$, #h(0.3em) $pk(Z)$, #h(0.3em) $Omega^(+++)$.

#heading(level: 2, numbering: none, outlined: false)[Comparison]

#ex("cmp") Decide which is larger.
#abc[
  + $po(Omega + 1)$ or $po(epsilon_0 dot 2)$
  + $po(Omega^+)$ or $po(Omega dot 3)$
  + $po(epsilon_1)$ or $po(Omega + 1)$
  + $pk(Omega)$ or $pk(pk(0))$
  + $po(K)$ or $po(pk(Omega^+))$
  + $ps(K, Z, Z)$ or $pk(Z + 1)$
]

#ex("sort") Sort in increasing order: \
$po(Omega dot 2)$, #h(0.3em) $po(po(Omega + 1))$, #h(0.3em) $po(Omega) + omega$, #h(0.3em) $po(pk(0))$, #h(0.3em) $po(po(Omega))$, #h(0.3em) $po(Omega + 1)$, #h(0.3em) $po(Omega^+)$.

#ex("mono") Find an ordinal $a < K$ with $po(a)$ legal and $po(a) > po(K)$.

#heading(level: 2, numbering: none, outlined: false)[Allowed and legal terms ($N = 3$)]

Here $I = ps(K, Z, Z)$ and $M = ps(K, Z+1, Z+1)$.

#ex("legal") Which terms are legal? Give a reason for those that are not.
#abc[
  + $po(po(Omega dot 2))$
  + $ps(K, K, K)$
  + $ps(K, Z, Z+1)$
  + $po(K + pk(K))$
  + $pz(I, Z)$
  + $ps(I, Z, Z+1)$
  + $po(I)$
  + $po(Z + I)$
  + $pz(pk(0), 1)$
  + $pk(pk(K))$
]

#ex("chain") Start with $pi_0 = ps(K, Z+3, Z+3)$ and choose $pi_(i+1) = ps(pi_i, nu_(i+1), a_(i+1))$ with $nu_(i+1) != nn$ as often as possible. How many steps are possible at most? Write down a longest chain.

#ex("inf") Can chains as in the previous exercise be infinite if the first degree is arbitrary? Is there a bound on their length that holds for all chains starting with $pi_0 = ps(K, Z+omega, Z+omega)$?

#heading(level: 2, numbering: none, outlined: false)[Proofs]

#ex("bigger") Let $po(a)$ be legal. Show that every countable collapse occurring in the term $a$ is below $po(a)$. In other words, $E(a) < po(a)$.

#ex("lemma") Let $kappa = pz(pi, a) < pi$ and $lambda = pz(pi, b) < pi$ with $a < b$. Show: if $a in hh(b) (lambda)$, then $kappa < lambda$.

#ex("rule") Let $po(a)$ and $po(b)$ be legal and $a < b$. Deduce from the two previous exercises that $po(a) < po(b)$ if and only if $E(a) < po(b)$.

#ex("eps") Prove $po(Omega) = epsilon_0$, using $po(b) = omega^b$ for $b < epsilon_0$.

#ex("limit") Let $x_0 = 0$ and $x_(n+1) = po(Omega + x_n)$. Show that $sup_n x_n <= po(Omega dot 2)$.

#heading(level: 2, numbering: none, outlined: false)[General $N$]

#ex("n4") Let $N = 4$, so degrees are pairs $(nu_2, nu_3)$. Let $pi_1 = ps(K, (nn, a), a)$ with $a >= Z$. Which degrees $!= (nn, nn)$ are allowed for $pi_2 = ps(pi_1, nu, b)$, $b > a$?

#ex("n4b") Continue with $pi_2$ from the previous exercise: which degrees $!= (nn, nn)$ are allowed for $ps(pi_2, nu, c)$ with $c > b$?

#pagebreak(weak: true)
= Answers <sec-ans>

#ans("val") $omega^3$; #h(0.3em) $omega^(omega+1)$; #h(0.3em) $omega^(omega^omega)$; #h(0.3em) $omega^(epsilon_0 + 3)$ (here $b = epsilon_0 + 2$ is of the exceptional form); #h(0.3em) $omega^(epsilon_0 dot 2) = epsilon_0^2$ (not exceptional, since $epsilon_0 dot 2$ is not an epsilon number plus a finite number).

#ans("write") $omega^3 dot 2 + 5 = po(3) + po(3) + po(0) + po(0) + po(0) + po(0) + po(0)$, where $3$ stands for $po(0) + po(0) + po(0)$. #h(0.3em) $epsilon_0 + omega = po(Omega) + po(1)$. #h(0.3em) $epsilon_0 dot omega^omega = omega^(epsilon_0 + omega) = po(po(Omega) + po(1))$. #h(0.3em) $epsilon_0^omega = omega^(epsilon_0 dot omega) = po(po(po(Omega)))$.

#ans("succ") $Omega$ (the next cardinal is taken uncountable); #h(0.3em) $Omega^+$; #h(0.3em) $Omega^(++)$; #h(0.3em) $Omega_(omega+1)$.

#ans("unc") $Omega dot omega^2 = omega^(Omega+2) = pz(Omega^+, 1)$. #h(0.3em) $Omega^3 = omega^(Omega dot 3) = pz(Omega^+, Omega dot 2)$, because $Omega + 1 + Omega dot 2 = Omega dot 3$.

#ans("card") $pk(0) = Omega_omega$: a singular cardinal. $pz(Omega^+, 0) = Omega dot omega$: not a cardinal. $ps(K, Z, Z)$: a regular cardinal, as it has a degree. $pk(Z)$: a cardinal, but not regular, as it has no degree. $Omega^(+++) = omega_4$: a regular cardinal.

#ans("cmp")
#abc[
  + $po(Omega + 1)$. We have $epsilon_0 dot 2 < Omega + 1$ and $E(epsilon_0 dot 2) = epsilon_0 < po(Omega + 1)$.
  + $po(Omega^+)$. The smaller argument $Omega dot 3$ contains no countable collapse.
  + $po(epsilon_1)$. The argument is smaller, but $E(epsilon_1) = epsilon_1 = po(Omega + 1)$ is not below $po(Omega + 1)$. In fact $po(epsilon_1) = epsilon_1 dot omega$.
  + $pk(pk(0))$. The stage $Omega$ is smaller than $pk(0)$ and has no parts to check. As cardinals: $Omega_Omega < Omega_(Omega_omega)$.
  + $po(K)$. The argument $pk(Omega^+)$ is below $K$, and its inner collapse has stage $Omega^+ < K$ and no countable parts.
  + $pk(Z + 1)$. The stage $(Z, Z)$ is below $(Z + 1, nn)$, so $ps(K, Z, Z)$ is in the hull defining $pk(Z + 1)$, and it is below $K$.
]

#ans("sort") #set par(justify: false)
$po(Omega) + omega < po(po(Omega)) < po(Omega + 1) < po(po(Omega + 1)) < po(Omega dot 2) < po(Omega^+) < po(pk(0))$. The first four are $epsilon_0 + omega$, $epsilon_0 dot omega$, $epsilon_1$, $epsilon_1 dot omega$.
#set par(justify: true)

#ans("mono") Take $a = po(K)$. It is countable, hence below $K$. The term $po(po(K))$ is legal, because the inner collapse lies below the value. As the input has to be available, $po(a) > a = po(K)$.

#ans("legal")
#abc[
  + Legal. The inner collapse is below the value.
  + Not allowed: the degree must be at least $Z$, and $K < Z$.
  + Not allowed: from $K$ the degree must be equal to the stage.
  + Legal: the inner collapse has stage $K < K + pk(K)$.
  + Not legal: $I$ has stage $Z$, which is not below the stage $Z$ of the new collapse. The least legal stage is $Z + 1$.
  + Not allowed: $nu < mu$ is required, but both are $Z$.
  + Not legal: $I < K$, but $I$ has stage $Z > I$.
  + Legal: $I$ has stage $Z < Z + I$.
  + Not allowed: $pk(0) = Omega_omega$ is not regular.
  + Legal. The inner collapse $pk(K)$ has the larger stage $K$, but it lies below the value. (The value is above the first fixed point of $alpha |-> Omega_alpha$.)
]

#ans("chain") Three steps: the degrees must satisfy $Z + 3 > nu_1 > nu_2 > dots.c >= Z$, so at most $Z + 2, Z + 1, Z$. A longest chain is
$ pi_1 = ps(pi_0, Z+2, Z+4), quad pi_2 = ps(pi_1, Z+1, Z+5), quad pi_3 = ps(pi_2, Z, Z+6). $
After that only collapses without a degree are possible, for example $pz(pi_3, Z+7)$.

#ans("inf") No. The degrees form a strictly decreasing sequence of ordinals, so every chain is finite. For $pi_0 = ps(K, Z+omega, Z+omega)$ there is no common bound: one can choose $nu_1 = Z + n$ for any $n < omega$ and then continue with $n$ further steps.

#ans("bigger") Use induction on the length of the term $a$. Let $kappa = po(a)$. By (ii), $a in hh(a) (kappa)$. Terms are unique, so $a$ is built up as its term shows, starting from $0$, $K$ and subterms below $kappa$. We check that no countable collapse $>= kappa$ enters at any step.
- _A subterm $x < kappa$ is put in by hand._ It is a sum of collapses $po(c) <= x < kappa$. By the induction hypothesis $E(c) < po(c) < kappa$.
- _A collapse of stage below $a$ is formed._ If it is countable, it lies in $hh(a) (kappa) inter Omega subset.eq kappa$ by (i). If not, it adds no new countable collapse.
- _Sums, $omega^x$ and $x^+$_ add no new countable collapse.

#ans("lemma") By (ii), $pi in hh(b) (lambda)$, and $a in hh(b) (lambda)$ by assumption. The collapse $pz(pi, a)$ has no degree, so it is allowed, and its stage $(a, nn)$ is below $(b, nn)$. Hence $kappa = pz(pi, a) in hh(b) (lambda)$. As $kappa < pi$, condition (i) for $lambda$ gives $kappa in hh(b) (lambda) inter pi subset.eq lambda$.

#ans("rule") If $po(a) < po(b)$, then $E(a) < po(a) < po(b)$ by #exref("bigger"). Conversely, let $E(a) < po(b) = lambda$. The countable collapses in $a$ are below $lambda$. The other collapses in $a$, apart from those inside countable ones, have a stage below $a$, because $po(a)$ is legal; so their stage is also below $b$. Hence $a in hh(b) (lambda)$, and #exref("lemma") gives $po(a) < lambda$.

#ans("eps") _$epsilon_0$ is a candidate._ $Omega = 0^+$ is in every hull, so (ii) holds. For (i), consider how elements below $Omega$ arise in $hh(Omega) (epsilon_0)$. Sums of ordinals below $epsilon_0$ stay below $epsilon_0$. A countable collapse is of the form $po(b)$. Its stage must be below $Omega$, so $b$ is countable, and by induction $b < epsilon_0$. Hence $po(b) = omega^b < epsilon_0$. The other operations give values $>= Omega$.

_Nothing smaller works._ Let $kappa$ satisfy (i). Then $0 in hh(Omega) (kappa)$, so $po(0) = 1$, $po(1) = omega$, $po(omega) = omega^omega$, … are all in $hh(Omega) (kappa) inter Omega subset.eq kappa$. Their supremum is $epsilon_0$, so $kappa >= epsilon_0$.

#ans("limit") Let $lambda = po(Omega dot 2)$. By induction $x_n < lambda$: this holds for $x_0 = 0$. If $x_n < lambda$, then $Omega + x_n in hh(Omega dot 2) (lambda)$, and $Omega + x_n < Omega dot 2$ since $x_n$ is countable. By #exref("lemma"), $x_(n+1) = po(Omega + x_n) < lambda$. (Equality of the supremum with $lambda$ also holds, by checking that the supremum satisfies (i) and (ii).)

#ans("n4") Only $nu = (Lambda^a dot b, nn)$. The lowering rule needs $(nu_2, nu_3) < mu_2$, but $mu_2 = nn$ has nothing to lower. In the trade rule, $mu_3 = a$ is the last entry that is not $nn$, so $k = 2$ and $nu_2 = nn + Lambda^a dot b$. One gives up a level-3 degree $a$ and gets a large level-2 degree. The coefficients $a$ and $b$ lie between $Z$ and $b$, as required.

#ans("n4b") The trade rule does not apply, since $mu_3 = nn$ and $k >= 2$ is required. Lowering $mu_2 = Lambda^a dot b$ gives the degrees
$ (Lambda^a dot b', nn) quad "and" quad (Lambda^a dot b', a') quad quad "with" Z <= b' < b, quad Z <= a' < a. $
If $a = Z$, there is no $a'$, and only the first kind remains. (A $b'$ always exists, because $b > a >= Z$.) After choosing $(Lambda^a dot b', a')$, the trade rule applies again and gives $(Lambda^a dot b' + Lambda^(a') dot d, nn)$ at a later stage $d$.
