# The mathematical implication and its formalization

## Precise conclusion

Every Borel map
`f : 2^ℕ → 2^ℕ` that preserves Turing equivalence and has countable point fibres
satisfies `x ≤_T f(x)` on a cone. The selected main declaration is
`Martin.countableToOne_partOne` in `Martin/Main.lean`:

```lean
theorem countableToOne_partOne (f : Oracle → Oracle) (hf : Measurable f)
    (hcountable : CountableToOne f) (hinv : TuringInvariant f) :
    AboveIdentityOnCone f
```

Here `Oracle = ℕ → Bool` and reducibility is Mathlib's actual
`TuringReducible`, specialized to total characteristic functions. Turing
invariance is pointwise preservation of Turing equivalence; no computable
uniformity of the witnessing reductions is assumed.

This is the **Borel countable-to-one case of Part I**. It does not establish
Part I for all Borel invariant maps, the unrestricted version under AD, or
Part II. Countable-to-one means literal fibres over reals. Since each Turing
degree is countable, the equivalent degree-fibre formulation agrees in the
usual setting with dependent choice.

The proof follows the quantitative method in Steifer's preprint, constructs
the fibre label using Lusin–Novikov, and proves the coordinate-space range
bound and Fubini cofinality argument. Borel determinacy and an effective
strategy-coding argument give `borelConeTheorem`; supplying that theorem to
the intermediate `countableToOne_partOne_of_borelCone` yields the main result.
Neither Steifer's range lemma nor a determinacy statement is an additional
hypothesis of `countableToOne_partOne`.

The literal standard-`fairCoin` statement called `SteiferLemma` is not
instantiated by this route. The sufficient probability law is described
below. The optional fair-coin almost-everywhere statement, the
pointed-perfect-tree corollary, and the nonuniversality theorem are outside
the selected formalization. This is an ordinary classical Lean/Mathlib
development, using the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`; it makes no formal claim about a sharper ZF+DC foundation.

## Direct proof from the stated lemma

This section explains the original implication from Steifer's stated
Lemma 3.1. Write `λ` for fair-coin measure. The proposed range bound is:

\[
\forall a\quad
\lambda\{w:a\le_T f(a\oplus w)\}>\frac78.
\tag{S}
\]

It already applies to countable-to-one maps. Injectivizing the map and proving
a generalized version of the lemma are unnecessary for this deduction.

Fix an arbitrary real `b`. For independent fair-coin reals `u,v`, put

\[
X=b\oplus(u\oplus v),
\]

and consider the two sets

\[
S_0=\{(u,v):b\oplus u\le_T f(X)\},\qquad
S_1=\{(u,v):b\oplus v\le_T f(X)\}.
\]

Both sets are jointly Borel. The Turing reducibility relation is Borel, the
join maps are continuous, and `f` is Borel. Joint measurability, not merely
measurability of separate sections, is what permits the next step.

For fixed `u`, apply (S) at the base `a=b⊕u`. Associativity of join modulo
Turing equivalence gives

\[
(b\oplus u)\oplus v\equiv_T b\oplus(u\oplus v).
\]

Since `f` preserves equivalence, the `v`-section of `S₀` has measure greater
than `7/8`. Applying the same reasoning with fixed `v`, and also commuting the
two inner joins, proves the corresponding assertion for the `u`-sections of
`S₁`. Fubini therefore gives

\[
(\lambda\times\lambda)(S_0)>\frac78,\qquad
(\lambda\times\lambda)(S_1)>\frac78.
\]

Inclusion-exclusion implies

\[
(\lambda\times\lambda)(S_0\cap S_1)>\frac34.
\]

At every point in this intersection, `f(X)` computes `b`, `u`, and `v`, so

\[
b\oplus(u\oplus v)\le_T f\bigl(b\oplus(u\oplus v)\bigr).
\]

In particular the Borel invariant set

\[
A=\{x:x\le_T f(x)\}
\]

meets the cone above `b`. Since `b` was arbitrary, `A` is cofinal. Martin's
Borel cone theorem says that either `A` or its complement contains a cone.
Cofinality excludes the latter, so `A` contains a cone.

The Lean proof deliberately uses the weaker bounds `≥7/8` and `≥3/4`, since
these already give a nonempty intersection. It proves this product-space
bound and cofinality using actual Turing reductions. The same Fubini proof
works for any probability measure; the selected main theorem uses the
position-space bound proved below and the proved Borel cone theorem.

### The stronger almost-everywhere statement

Interleaving sends two independent fair-coin sequences to one fair-coin
sequence. Consequently the product-space calculation gives

\[
\lambda\{z:b\oplus z\le_T f(b\oplus z)\}>\frac34.
\]

Changing finitely many bits of `z` preserves the degree of `b⊕z`, and therefore
also the degree of its image under `f`. The displayed event is a tail event,
so the zero-one law makes its probability equal to one.

These last two measure steps are outside the selected Lean formalization
path, since they are unnecessary for the cone conclusion. Ordinary measure
one by itself would not justify a cone: the
essential feature here is that the construction works over **every base**.

## Local countability and the exact remaining problem

Suppose `f` is countable-to-one on the cone above `a`. Define

\[
g(z)=f(a\oplus z).
\]

Joining a fixed base is injective, so `g` is globally countable-to-one. It is
also Borel and invariant. Apply the global theorem to `g` and then restrict
to a cone above both `a` and its resulting base. There `a⊕x≡_T x`, so
`x≤_T g(x)≡_T f(x)`. The earlier conditional declaration
`countableToOneOn_cone_partOne_of_steifer` records this local deduction; the
selected final API above states the global countable-to-one result.

Conversely, if `x≤_T f(x)` throughout a set `C`, then for each output `y`,

\[
\{x\in C:f(x)=y\}\subseteq\{x:x\le_T y\}.
\]

The right-hand set is countable. Thus above-identity behaviour forces the
function itself to be countable-to-one on that domain; no auxiliary
degree-equivalent map is necessary. This is also formalized.

Consequently, the countable-to-one result reduces full Borel Part I to the
following remaining dichotomy:

> Every Borel Turing-invariant function is either constant in degree on a
> cone or countable-to-one on a cone.

The earlier declaration `borelPartOne_iff_countableDichotomy` records this
equivalence with explicit `SteiferLemma` and `BorelConeTheorem` inputs. The
dichotomy itself remains open. The forward fibre-countability observation also appears in
[Thomas, Theorem 2.1](https://sites.math.rutgers.edu/~sthomas/MC6.pdf).

A globally countable-to-one map cannot have a constant output degree on a cone:
the inverse image of one degree is a countable union of countable fibres,
whereas the cone contains an injective copy of Cantor space. The Lean
development proves the stronger fact that such a map cannot be bounded by
one fixed degree on a cone.

### Pointed perfect trees

For a pointed perfect tree `T`, the canonical homeomorphism
`π : 2^ℕ → [T]` satisfies `π(x)≡_T x` above the code for `T`. If `f` is
countable-to-one on `[T]`, apply the local theorem to `f∘π`.

[Patrick Lutz's questions page](https://websites.umich.edu/pglutz/questions.html)
asks whether every Borel invariant map is constant or injective on some
pointed perfect tree. Together with the countable-to-one theorem, a positive
answer would prove full Borel Part I: the constant case gives degree constancy on a
cone; the injective case gives above-identity behaviour. This is an inference
from the countable-to-one conclusion, not an assertion that the question is solved.
The pointed-perfect-tree corollary has not yet been formalized in this project.

## The checked shuffle-contraction milestone

For a set `X`, a coloring `color : X → Fin 64`, and injections `σ_s : X → X`,
assume

\[
\operatorname{color}(\sigma_s(x))=s
\iff \operatorname{color}(x)\ne s.
\]

For a finitely supported real coefficient function `φ`, let `Aφ` be the sum
of its pushforwards under the 64 injections. The checked theorem states

\[
\|A\varphi\|_2^2\le252\|\varphi\|_2^2.
\]

It is valid for arbitrary `X`, with finite support required only of `φ`.
Separating the incoming term indexed by the target color from the other 63
terms yields two energy counts: `63‖φ‖²` and `‖φ‖²`. Cauchy–Schwarz then gives
`2·63+126=252`.

### Explicit shuffles

The implementation uses `Position = ℤ × ℚ` and the color
`columnColor(q) = floor(q) mod 64`. This is the paper's column coloring after
rescaling the rational coordinate by 64. For color `s`, put

\[
t=\left\lfloor\frac{q-s}{64}\right\rfloor,
\qquad a=64t+s,\qquad r=q-a\in[0,64).
\]

The column shuffle is

\[
p_s(q)=
\begin{cases}
a+1+63r,&r<1,\\
a+64+(r-1)/63,&r\ge1.
\end{cases}
\]

Thus it expands the interval of color `s` onto the other 63 colors and
compresses those 63 intervals into the next interval of color `s`. Lean checks
its strict monotonicity, an explicit inverse, and the exact color-toggle rule.
The full position permutation is `σ_s(k,q) = (k+1,p_s(q))`.

Now `X` is the collection of nonempty finite sets of positions, colored by
their largest rational column. Since each column shuffle is increasing, the
same color-toggle rule holds on these supports. The declarations
`columnShuffle_color` and `supportShuffle_color` prove both levels of the rule.
Every `shuffleChild s z = z ∘ σ_s` preserves the independent fair-bit measure;
this follows from Mathlib's infinite-product reindexing theorem.

### Finite Walsh expansion and variance

For a finite set of positions `S`, the Walsh character is

\[
\chi_S(z)=\prod_{i\in S}(-1)^{z(i)}.
\]

The new code proves exact orthogonality, zero mean for nonempty supports,
and Parseval's identity for finite expansions. On a finite Boolean cube,
orthogonality gives linear independence, and the cardinality of the family
equals the dimension of the function space. This constructs a basis and
proves that every centered finite-coordinate function has an expansion using
only nonempty supports. No Fourier expansion is assumed as an external input.

Reindexing a character moves its support in the same direction:
`χ_S(z ∘ σ_s) = χ_{σ_s[S]}(z)`. The checked coefficient estimate therefore gives,
for each finite-coordinate event `B`,

\[
\operatorname{Var}(N)\le252q(1-q),
\qquad N(z)=\#\{s:L_s(z)\in B\},\quad q=\lambda(B).
\]

Here `N` is the sum of the 64 event indicators; no independence between the
children is asserted or used. The original centered indicator has squared
integral `q(1-q)`, which is also proved in the development.

### Direct extension of contraction to Borel events

A direct calculation for `q≤1/8` would use the deviation `24` on the event
`N≥32`. To pass to Borel sets economically, the implementation leaves a little
room for approximation: for a cylinder of measure at most `9/64`, that deviation
is at least `23`. Markov's inequality for the centered square gives

\[
\mu\{N\ge32\}\le\frac{252q}{529}.
\]

Given a Borel event `B`, choose a finite-coordinate cylinder `C` with
`δ = μ(B △ C)` arbitrarily small. The two majority events can differ only
when some child lies in `B △ C`. Measure preservation and the union bound
give an error of at most `64δ`; also `|μ(C)-μ(B)|≤δ`. For `μ(B)≤1/8`, take
`δ<1/64` and let `δ` tend to zero. This yields

\[
\mu\bigl\{z:\#\{s:L_s(z)\in B\}\ge32\bigr\}
\le\frac{252}{529}\mu(B)\le\frac12\mu(B).
\]

The theorem `shuffle_majority_contraction` and its extended-nonnegative-real
wrapper are fully checked for the explicit shuffles. Their only hypotheses
are that `B` is measurable and `μ(B)≤1/8`. For the countable coordinate space
`ℤ×ℚ`, the product measurable structure is the usual Borel structure.

This route needs neither an infinite Walsh series nor a general Borel variance
theorem. It also handles `μ(B)=0` directly through the same approximation
argument. The contraction now controls the error through every level of the
checked recursive decoder. Its finite-table predictor is described next.

## The checked finite-table predictor and effective shuffles

### Finite-prefix approximation

`Measure.exists_countableTable_error_lt` proves Steifer's finite-table
approximation lemma, generalized to any countable measurable output space and
any finite Borel measure on Cantor space. A measurable observable `h` can be
predicted by one finite table `t` reading one fixed prefix, with error below any
positive `ε`.

For natural-valued observables, first discard a small-measure tail of values.
Approximate the finitely many remaining fibres by finite-coordinate cylinders,
and enlarge to a common finite prefix. Outside the tail and the union of the
approximation errors, the finite table returns the correct value. Encoding and
decoding gives the countable-output version. The zero-truncation and empty
prefix cases are included in the proof.

If `D : X → 2^ℕ` is an injective Borel observation on a standard Borel space,
Mathlib's Lusin–Souslin theorem makes it a measurable embedding. A countable-valued
Borel `H : X → K` extends measurably along `D`, so the preceding result applies
to the image measure. This proves

\[
\mu\{x:t(D(x)\mathbin{\upharpoonright}N)\ne H(x)\}<\varepsilon.
\]

The declaration is `Measure.exists_observationTable_error_lt`; neither the
extension nor the finite table is an assumed input.

### Borel program selection and actual compilation

For Borel source and target families with `B_i(x)≤_T D(x)`, the correctness set
of a fixed oracle program is Borel. Its definition requires success on every
natural input, using the already-proved Borel evaluation relation. Selecting
the least correct natural index is therefore measurable. A finite tuple of
these indices is one countable-valued observable, which the finite table can
predict all at once.

The table's domain is finite. The code thus compiles a finite family of actual
`OracleCode` values into one fixed program, rather than evaluating arbitrary
runtime syntax through a universal interpreter. The compiler's key statement
has the quantifier order

\[
\exists Q\;\forall u,i,j\qquad
Q^u(i,j)=\Phi^u_{t(u\upharpoonright N)(i)}(j).
\]

The equality is of partial computations. A guarded branch uses a total-zero
base and a Boolean recursion count, so the unused branch is not evaluated.
A diverging program in an unused table entry cannot stall the selected one.
The finite child dispatcher is uniform even for arbitrary partial oracles;
prefix lookup is proved for the total Boolean observations where it is used.

The resulting `exists_finitePredictor` theorem says: for Borel injective `D`,
a finite family of Borel target maps `B_i`, pointwise reductions
`B_i(x)≤_T D(x)`, a finite measure `μ`, and `ε>0`, there are one fixed actual
oracle program `Q` and one Borel set `U` with `μ(U)<ε` such that

\[
Q^{D(x)}(i,j)=B_i(x)(j)
\qquad(x\notin U,\text{ every }i,j).
\]

No uniformity is required of the originally given reductions. The exceptional
event concerns failure to predict the entire tuple of program indices, so its
bound controls all output bits and all children simultaneously.

### Tags and the concrete predictor

Given a measurable label `label` separating points within each fibre of `F`,
define

\[
D(z)=z(0,0)\,0^{\operatorname{label}(z)}1\,F(z).
\]

`Computability/Tagged.lean` proves that this is Borel and injective, has first
bit `z(0,0)`, and satisfies `D(z)≡_T F(z)`. Both directions are actual Turing
reductions: add the fixed finite tag, or skip its fixed length. These reductions
are allowed to depend on the individual point, as the degree equivalence
requires.

For the concrete shuffled outputs, the predictor selects programs directly
from `D(z)` to the entire `D(L_s z)`. Consequently no separate uniform routine
for parsing tags is needed. `exists_tagged_shuffle_predictor` supplies one
program `Q` and one Borel error set of measure less than `1/32`, with correctness
for every child and every bit outside that set. The predictor keeps its
measurable fibre-separating label as an explicit parameter; the main
countable-to-one theorem now supplies this label using the proved
`Descriptive.exists_fibreLabel_of_countable_fibres`.

### Effective coordinates and the sufficient probability law

The canonical numerator/denominator code supplies `Primcodable ℚ`. Rational
arithmetic, comparison, and floor are proved primitive recursive. The actual
column and position shuffles and their inverses are then proved primitive
recursive uniformly in their index.

Let `κ=encodeCoordinates` store a position bit at its canonical natural-number
code and put `false` at unused codes. This map is continuous and injective.
Each shuffle extends to a primitive-recursive permutation of all naturals by
fixing the unused codes. This yields the checked actual degree equivalence

\[
\kappa(L_s z)\equiv_T\kappa(z).
\]

For `F(z)=f(b⊕κ(z))`, invariance of `f` therefore gives `F(L_s z)≡_T F(z)`.
Combining this with finite-tag equivalence discharges all the pointwise
reduction hypotheses of the concrete predictor.

The coded distribution

\[
\nu=\kappa_*\mu
\]

is generally different from the standard fair-coin measure on `2^ℕ`: unused
codes have fixed bits. That causes no difficulty for the cone goal. The
previously proved Fubini deduction works for every probability measure, and
`aboveIdentityOnCone_of_positionBound` formally proves that

\[
\forall b\quad
\mu\{z:b\le_T f(b\oplus\kappa(z))\}\ge\frac78
\]

together with the Borel cone theorem suffices for `AboveIdentityOnCone f`.
The range-bound theorem below establishes this position-space estimate from a
measurable fibre label, now supplied by countable fibres and Lusin–Novikov.
No dense computable enumeration of positions or identification with ordinary
`fairCoin` is needed. The literal `SteiferLemma`
proposition and the original conditional deduction remain in the repository,
but that specific distributional target is not required by this route.

## The checked recursive decoder and range bound

At depth zero, the decoder reads and XORs the first bits of its two parent
observations. At a successor depth it uses `Q` to generate 64 pairs of child
observations and waits for 33 child computations to return the same bit.
The remaining 31 children may return incorrect answers or diverge. A strict
majority cannot certify two different answers.

`Decoder/Ordinary.lean` implements this waiting by bounded simulations and a
search over increasing stages. Iteration of program syntax is primitive
recursive, so the requested depth is an input to one program.
`Decoder/Effective.lean` then uses finite-prefix simulation of the joined
parent oracle. The theorem `decode_reduces` turns correctness at every depth
into an actual Turing reduction, with one program handling all input bits.

For a base real `b`, extend its bits by zero to negative integers and define

\[
R_m(z)(k,q)=z(k,q)\mathbin{\mathrm{xor}}\widetilde b(m+k).
\]

The checked `rowFlip` preserves measure and satisfies
`L_s(R_m z)=R_{m+1}(L_s z)`. Its distinguished-coordinate XOR is `b(m)`.
The zero extension is applied after adding `m`, so the identity also holds
when a shuffle crosses from a negative row to row zero. Effective coding gives
`b⊕κ(R₀z)≡_T b⊕κ(z)`.

Let `U` be the predictor error set, with `δ=μ(U)<1/32`. Define `G_{m,0}=Ω`.
Membership in `G_{m,n+1}` requires `z∉U`, `R_m z∉U`, and fewer than 32 children
outside `G_{m+1,n}`. Thus at least 33 children are good. `Decoder/GoodSets.lean`
proves these sets Borel and decreasing in depth. Writing
`q_{m,n}=μ(Ω∖G_{m,n})`, the induction is

\[
q_{m,n+1}\le 2\delta+\tfrac12q_{m+1,n}\le4\delta.
\]

The two parent failures each cost at most `δ`; the shuffle contraction applies
because the inductive bound gives `q_{m+1,n}≤4δ<1/8`. Nestedness then gives

\[
\mu\Bigl(\bigcap_nG_{0,n}\Bigr)\ge1-4\delta>\frac78.
\]

No independence between children or between parent failures is assumed.
Soundness at depth `n` recovers `b(m+n)` on `G_{m,n}`. On the intersection
with `m=0`, the effective decoder therefore computes all of `b` from
`D(z)⊕D(R₀z)`. Invariance, finite-tag equivalence, and the effective row flip
reduce that join to `f(b⊕κ(z))`.

`position_range_bound_of_label` assembles these proofs into the strict
`>7/8` position-space bound for each fixed base with a measurable separating
label. `aboveIdentityOnCone_of_fibreLabel` uses a single measurable label for
the fibres of `f` and the explicit `BorelConeTheorem` hypothesis to obtain the
cone conclusion. Neither declaration assumes the recursive decoder or its
measure estimate; both are now proved.

## The checked Lusin–Novikov port and Borel fibre labeling

The development now uses a checked port of
[Connor Gordon's source](https://github.com/crgordon0/LusinNovikovLean/blob/0f35b27d7c8f86dc17cc87085e399e9957bf6541/LusinNovikovMathlib.lean),
commit `0f35b27d7c8f86dc17cc87085e399e9957bf6541`. Its Apache-2.0 attribution is
retained. The former single file is split into `LusinNovikov/Basic.lean`,
`Topology.lean`, and `Dichotomy.lean`, with its proof ported to Mathlib 4.36.0.

For a continuous map from a complete separable metric space to a separable
metric space, `LusinNovikov.lusin_novikov` proves a dichotomy: the source has a
countable Borel cover by sets on which the map is injective, or one fibre
contains a continuously injected copy of Cantor space. The map itself is not
assumed injective. Countable fibres rule out the second alternative, using the
uncountability of Cantor space.

`Descriptive/BorelLift.lean` upgrades this to Borel maps between standard
Borel spaces. Mathlib's `Measurable.exists_continuous` supplies a finer Polish
source topology making the map continuous. `borel_eq_borel_of_le` shows that
the comparable Polish topologies have the same Borel sets, so the resulting
cover is measurable in the original structure. `FibreLabel.lean` assigns each
point the least index of a covering piece; Mathlib's `measurable_find` proves
this label measurable. Two points with the same label lie in one injective
piece and therefore cannot have equal images unless they are equal.

Thus `exists_fibreLabel_of_countable_fibres` proves, for every Borel map `f`
between standard Borel spaces with countable fibres,

\[
\exists\ell:X\to\mathbb N\quad
\ell\text{ measurable},\qquad
\ell(x)=\ell(y)\land f(x)=f(y)\Longrightarrow x=y.
\]

`BorelCountableToOne.lean` now combines this with the decoder:

- `countableToOne_position_range_bound` proves the strict `>7/8` estimate
  for each base, from Borelness, countable fibres, and invariance alone.
- `cofinal_aboveIdentity_of_countableToOne` proves that `{x | x ≤_T f(x)}`
  meets every Turing cone, without a determinacy or cone-theorem assumption.
- `countableToOne_partOne_of_borelCone` concludes `AboveIdentityOnCone f`
  with an explicit `BorelConeTheorem` input, supplied by the theorem below
  in the final `Martin.countableToOne_partOne`.

## Borel determinacy and the effective cone theorem

The development includes the proof of `GaleStewartGame.borel_determinacy`
from [Sven Manthe's project](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean),
commit `42bc874b2357ca7e7573b31854a0d09761e11e41`, ported from Lean
`4.28.0-rc1` to the pinned `4.36.0` APIs. The source modules under
`Martin/Determinacy/BorelDet` retain Apache-2.0 attribution. This is an
included proof, rather than an axiom or a call to an external checker.
Manthe's formalization is described in
[arXiv:2502.03432](https://arxiv.org/abs/2502.03432).

For the cone deduction, `BorelGame.lean` applies determinacy to the full
binary tree with Borel payoff `s ⊆ 2^ℕ`. It turns a winning strategy into a
total function `σ : List Bool → Bool`. Values on the other player's turns
are irrelevant; on its own turns, every play following the function lies
in the winning strategy's subtree. Thus either some such `σ` forces
membership in `s`, or some `σ` forces nonmembership.

`EffectivePlay.lean` proves the required computability independently of the
game library. The single oracle `strategyCode σ` stores `σ` at the canonical
codes of all finite bit strings. To form `play σ p z`, use `σ` on player `p`'s
turns and write the successive bits of `z` on the opponent's turns. Finite
histories are computed by relative primitive recursion; there is one program
for all lengths, not a different computational hypothesis at each length.
The chronological-prefix lemma connects those histories to the game-library
notion of following a strategy. The actual Turing reductions are

\[
z\le_T\operatorname{play}(\sigma,p,z)
\le_T\operatorname{strategyCode}(\sigma)\oplus z.
\]

The first reduction simply extracts the opponent's parity of coordinates.
If `strategyCode σ ≤_T z`, the displayed bounds give
`play σ p z ≡_T z`. Consequently, for Turing-invariant `s`, a strategy that
wins the membership game puts every real above its code in `s`; a strategy
for the other player puts that entire cone in the complement. This is
`borelConeTheorem` in `Determinacy/Cone.lean`.

Finally, the above-identity set `{x | x ≤_T f(x)}` is Borel and Turing
invariant. Its previously proved cofinality rules out a cone in its
complement. Hence it contains a cone, which is precisely the conclusion of
`countableToOne_partOne`.

## Completed route and scope

The main import graph contains the shuffle contraction, finite-table
predictor, effective coding, recursive decoder, Borel fibre labeling,
quantitative position-space range bound, Fubini cofinality argument, and
Borel cone theorem. Mathlib remains the only Lake dependency; Gordon's
Lusin–Novikov proof and Manthe's Borel determinacy proof are included as
ported source. The final theorem exposes only Borelness, countable fibres,
and Turing invariance as its hypotheses.

The optional almost-everywhere result and full Martin's Conjecture remain
outside the selected result. A file named `pointed_trees` in the determinacy
port uses a different notion of pointing and does not formalize the
computability-theoretic pointed-perfect-tree corollary discussed above.

### Why not simply invoke Lutz–Siskind?

Range cofinality plus the Borel cone theorem already makes a countable-to-one
Borel invariant map measure-preserving for Martin measure. Lutz–Siskind prove
that such maps are above the identity under determinacy hypotheses. However,
their discussion of Borel functions explains why that proof uses more than
Borel determinacy. The direct Fubini argument above avoids importing this
stronger theorem or its foundational assumptions. See
[Lutz–Siskind, §3.2](https://arxiv.org/html/2305.19646v3#S3.SS2).

The original `countableToOne_partOne_of_steifer` declaration retains its two
explicit inputs as a separate conditional API. The main theorem instead
uses the proved position-space estimate and `borelConeTheorem`; it does not
claim to instantiate the literal standard-`fairCoin` hypothesis.
