# A lower bound for distinct circumradii in the plane

How many points in general position force a subset of k points whose triangles all have different circumradii? Write $n_k$ for the least such size. This Lean formalization of [A lower bound for the distinct circumradii problem](https://github.com/Ranbaixin/distinct-circumradii-lower-bound/blob/5fe4bea576d09f87afb7f7a8319f263b048c546f/PAPER.md) proves the following lower bound with explicit constants. All logarithms are natural.

$$
n_k>\frac{k^2\log\log k}{640000000000000\log k}
\qquad (k\ge 64^{32}).
$$

The main construction is `Circumradii.explicit_obstruction`. It gives a finite set in the Euclidean plane with at least k points, no three on a line and no four on a circle. Its size is at least the right-hand side. Every k-point subset contains a parallelogram and two different triangles with equal circumradii. The two triples may share vertices.

In `Circumradii.explicit_lower_bound` the strict inequality holds for every natural number n with the forcing property. This formulation avoids an assumption about the existence of a least such n. The asymptotic statement `Circumradii.asymptotic_lower_bound` uses an absolute positive constant for all sufficiently large k. The exact value and optimal order in [Erdős 827](https://www.erdosproblems.com/827) remain undetermined here.

## Choosing the parameters

Choose the largest even dimension $d=2a$ with $d^a\le k$. Then $d^d\le k^2\le (4d)^d$. The volume $V_d=\pi^a/a!$ of the Euclidean unit ball satisfies
$$
2^d\le d^{d/2}V_d\le5^d.
$$
Take a prime $100^d<p\le2\cdot100^d$ and a radius $R$ with $V_dR^d=pk^2/10^7$. The bounds on the volume keep $R/\sqrt d$ between $10d$ and $400d$. Choose
$$
r=R(1-2/d),\quad t=4R/\sqrt d,\quad \delta=d,\quad
j=10^6d,\quad m=\left\lfloor \frac{k^2}{8\cdot10^{13}d}\right\rfloor.
$$
These parameters satisfy the finite criterion below. The inequalities $d\log\log k\le4\log k$ and $m\ge k$ give the stated bound after allowing for rounding. The constants simplify the proof and have not been optimized.

## The finite criterion

Write $N_d(v)$ for the number of integer vectors of Euclidean norm at most $v$ in dimension $d$. In Circumradii.integer_ball_obstruction, take natural numbers $d,j,k,m$, a prime $p$, real radii parameters $r,R,t$ and a real width $\delta$. Put $u=\sqrt{R^2+t^2}$. Assume $0\le r$, $\delta>0$, $j>0$, $8\le k\le m$, $R^2<r^2+j\delta$, $\sqrt\delta<p$ and $u+R<p$. The four counting conditions are
$$
N_d(R)-N_d(r)\ge 2jpm,\quad N_d(t/2)\ge pk,\quad
64 N_d(u)\le pk^2,\quad 8 N_d(\sqrt\delta)\le p.
$$

There is a set $Q$ of at least $m$ points in the real Euclidean plane with no three collinear and no four on a circle. Every $k$-point subset contains a parallelogram and has two triangles whose unordered vertex sets differ and whose circumradii agree. In particular $m<n$ for every size $n$ at which all sets in general position force a rainbow $k$-subset. The conclusion includes $k\le |Q|$. It applies to actual subsets of the required size.

### A criterion without lattice counts

Circumradii.lattice_point_bounds proves
$$
(v-h)^d V_d\le N_d(v)\le(v+h)^d V_d\qquad (v\ge h),
$$
where $h=\sqrt d/2$ and $V_d$ is the volume of the closed Euclidean unit ball. The proof tiles space by disjoint half-open unit cubes. The theorem Circumradii.volume_obstruction reaches the same planar conclusion directly under the preceding parameter conditions, $h\le r,R,t/2,\sqrt\delta$, and
$$
\begin{aligned}
2jpm+(r+h)^d V_d&\le(R-h)^d V_d,\\
pk&\le(t/2-h)^d V_d,\\
64(u+h)^d V_d&\le pk^2,\\
8(\sqrt\delta+h)^d V_d&\le p.
\end{aligned}
$$
Here the only geometric quantity left in the inputs is $V_d$. The integer-ball and volume formulations give two ways to use the theorem.

## Why the smaller ball matters

A Sidon set has distinct nonzero ordered differences. Consider $b$ such points in the radius-$R$ ball and a symmetric set of $s$ shifts of norm at most $t$. At least half the shifts at each point have nonpositive inner product with it. Their images lie in the ball of radius $u$. The full second moment of the representation counts is at most $bs+s(s-1)$. If $U$ covers the translated points inside the smaller ball, the two estimates give
$$
(bs)^2 \le 4|U|(bs+s(s-1)).
$$
For $s\ge b>0$ this implies $b^2\le8|U|$. This localization avoids counting in a ball of radius $R+t$, a difference that matters in high dimension.

The proof bins points by squared norm. It averages a finite-field linear functional together with an anchor chosen from the shell to obtain a large fiber with few enlarged-ball points and no short nonzero kernel vectors. A second pigeonhole argument supplies symmetric shifts. The localized inequality forces a repeated difference. Separation in the thin shell rules out collinear triples. Two linear forms followed by a shear give a linear map that preserves cardinality on the finite set and puts its image in general position. Parallelograms survive, and a half-turn identifies the equal radii.

The averaging and shear proofs differ from the preprint's random-coset and polynomial arguments. The bound $u+R<p$ ensures that different points in the shell and enlarged ball remain distinct modulo $p$.

## Context and verification

The translation method goes back to [Cilleruelo, Lemma 2.1](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/Sidon%20in%20Nd.pdf#page=4). The [problem wiki](https://erdosproblems.ai/wiki/problems/discrete_geometry/E0827) credits SamKorsky with using repeated differences and projection. That attribution relies on the wiki because the original post was unavailable for direct inspection. The [five-point upper bound](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000109&version=1) and the [finite search approach](https://github.com/lefttosolve2/open-math-agents/pull/261260) address other aspects of the threshold. The intended use here is to turn improved lattice counts into concrete obstructions.

Read [Challenge.lean](Challenge.lean) for statements, [Solution.lean](Solution.lean) for independent proofs and [comparator.json](comparator.json) for the comparison list. The statement module deliberately contains proof holes. Only Solution supplies proofs. The axiom list and proof-hole counts in [formalization.yaml](formalization.yaml) refer to these proofs. The project pins Lean 4.35.0 and Mathlib. Build with `lake build Challenge Solution` and replay with `lake env leanchecker --verbose Solution`. Comparator verification is a separate step.

OpenAI Codex assisted with the source paper, developed the formalization and helped check the proof scope and package. The review is internal and automated. The repository licence applies to this Lean project. Cited works retain their own terms.
