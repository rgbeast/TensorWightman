# Finite orders and finite measurements

An order cutoff and a finite measurement budget pose different questions. Exact determination through order $N$ uses an infinite family of rational samples, even for a single scalar. With a common bound on the diagonal quadratic forms, finitely many of those samples approximate any prescribed finite collection of smeared observables. Both results are proved in Lean.

Start with the checked [finite client](examples/Finite.lean). Names are in `TensorWightman.QFT.ComponentData` unless a different namespace is shown. See the [guide](GUIDE.md) for tensor and Fourier conventions, the [limits note](LIMITS.md) for convergence and [the tube construction](TUBES.md) for analytic input.

## What is available at a finite order?

A packet $a=(\mathbf i,f)$ has degree $|a|$, the length of the label tuple. It can use an arbitrary joint Schwartz test. Write $D(a)=D_{\mathbf i}(f)$. The following conditions have deliberately different strengths.

| Lean predicate | Content |
| --- | --- |
| [`SpectralThrough D N`](TensorWightman/TruncatedAxioms.lean) | Common translation invariance and the conserved forward suffix spectrum at orders $0,\ldots,N$. |
| `LawsThrough D N` | Normalization, tensor covariance, adjacent locality and that spectrum through $N$. Covariance implies common translations. |
| `Truncated D N` | The preceding laws and positivity of all finite matrices $(D(a_i^*a_j))$ with $\lvert a_i\rvert\le\lfloor N/2\rfloor$. |
| `Kinematics D` | The same conditions at every order, equivalently every truncation by [`kinematics_iff_truncated`](TensorWightman/GrowingOrders.lean). |
| [`WightmanAxioms D`](TensorWightman/WightmanAxioms.lean) | Kinematics and clustering. |

The arrays have slots at all orders. Above a cutoff the slots may be arbitrary. [`ZeroAbove`](TensorWightman/TruncatedLimits.lean) selects a unique way to store the finite answer by filling the unused slots with zeros. Positivity for the whole infinite array is a separate extension problem.

## One cut per order

For every ordered component tuple choose a nonempty open window in the chamber $0<t_1<\cdots<t_n$. Two tuples may use different windows. A sample records a tuple and a point with rational spacetime coordinates in its window. The empty tuple is included.

Given samples $s,t$ of degrees $n,m$, reverse the labels of the left block and concatenate with the right. Reflect and reverse the left events before joining. The [entry formula](TensorWightman/ReflectionEntry.lean) has the form

$$
 E_D(s,t)=\overline{\omega(s)}\,\omega(t)\,D_{\mathbf i^*\mathbf j}(L_{s,t}).
$$

$L_{s,t}$ is one fixed joint Schwartz test. The Wick factors multiply over the insertions. Every temporal tensor index contributes $i$ before conjugation, so the prefactor never vanishes. A Wightman realization identifies $E_D$ with its sampled Gram matrix. `reflectionEntry` makes sense before any such realization.

For a fixed order $\ell=n+m$, **one pair of block lengths suffices**. All component labels and all rational points in their assigned windows are used. [`Kinematics.determine_cut`](TensorWightman/KinematicGram.lean) applies the underlying [`JointVacuum.reflected_injective`](TensorWightman/ReflectedGerm.lean). At the level of one distribution the latter only needs common translations and forward suffix support.

1. [`VacuumSlice`](TensorWightman/VacuumSlice.lean) removes dependence on the first positive increment. In momentum variables common translations give invariance under all total-momentum characters. This is what justifies evaluation at zero total momentum without normal derivatives.
2. The fusion formula fixes the first increment. Its image in the full increment space need not be open. The proof instead uses `Cut.reflectJoin`, a homeomorphism on the **absolute** event coordinates. Continuity extends rational agreement to a nonempty open set of ordered events.
3. A common shift puts a neighborhood into the positive chamber. Independence of the first increment turns the anchored equality there into equality of the ordinary Laplace transforms. Analytic uniqueness and the joint weak boundary recover the distribution. Empty blocks and order zero are covered.

A relation `CoversOrders R N` supplies such a pair for every $\ell\le N$. The rectangle $0\le n\le a,\ 0\le m\le b$ determines through $a+b$. The choice `Balanced N` keeps only $(\lfloor\ell/2\rfloor,\lceil\ell/2\rceil)$. For $N=4$ this gives

| Total order | Left | Right |
| --- | --- | --- |
| 0 | 0 | 0 |
| 1 | 0 | 1 |
| 2 | 1 | 1 |
| 3 | 1 | 2 |
| 4 | 2 | 2 |

Thus the five degree pairs suffice for the same identification as the full degree-two square. This is a statement about information. It does not test positivity of a matrix from those five positions alone.

## One fixed insertion

[FixedInsertion](TensorWightman/FixedInsertion.lean) proves injectivity on a pair of windows when one event of a nonempty left block is held fixed. Translation invariance and forward spectral support are essential. The remaining insertions range over rational samples in the windows. The proof removes the common translation by fixing an event, then uses uniqueness of the resulting analytic germ. The limit statement also uses uniform product bounds.

[FixedOrders](TensorWightman/FixedOrders.lean) chooses a rational reference configuration in each left window and fixes its first event. The condition is vacuous for the empty block. With cuts covering all required orders, `FixedLimits.recover` produces the unique truncated limit with the specified zero extension under the stated bounds and eventual truncation. For sequences truncated through order `2*d`, `fixed_balanced_iff` equates weak convergence through that order with diagonal bounds through order `d` and convergence on these fixed samples for the balanced cuts. The [degree-two example](examples/Finite.lean) specializes this to order four.

## Positivity without assuming a realization

[`truncated_iff`](TensorWightman/TruncatedAxioms.lean) replaces positivity on all joint packets by positivity of the reflected matrix restricted to the same allowed degrees, under the other finite laws. [`reflection_through_iff`](TensorWightman/ReflectionPositive.lean) uses only the spectral and translation hypotheses through twice the degree. In this statement all cross entries of the restricted matrix are tested.

The proof uses [density modulo spectrally invisible tests](TensorWightman/WindowDensity.lean) for a single window. The cross pairing vanishes on these tests by the suffix constraints. The positive sampled kernel produces vectors. Closing the [graph of the test-to-vector map](TensorWightman/WindowExtension.lean) extends the vectors continuously to joint Schwartz tests. Pairing the extensions recovers the original two-block form, so finite matrix positivity passes to arbitrary packets. No higher-order Hilbert-space extension enters this argument.

## A finite linear estimator

Fix a degree $d$ and a real envelope $B$ on component words. The class [`Capped D d B`](TensorWightman/FiniteEstimator.lean) imposes `Truncated D (2*d)` and

$$
 \operatorname{Re} W_D(w^*w)\le B(w)\qquad(|w|\le d).
$$

Here $w$ is a word of single-event smearings. $B$ is fixed for the whole class and can depend on the word. It need not be a single numerical bound on tests of arbitrary size.

For a fixed packet $a$ of degree at most $2d$ and any $\varepsilon>0$, [`rational_estimate`](TensorWightman/RationalEstimator.lean) supplies a finite set $J$ of readings and coefficients $c_j\in\mathbb Q+i\mathbb Q$ with

$$
 \left|D(a)-\sum_{j\in J} c_j E_D(j)\right|<\varepsilon
 \qquad\text{for every }D\text{ in the class}.
$$

One may use any covering relation contained in total order $2d$. The coefficients may depend on the envelope, packet, windows, degree selection and requested accuracy. They are independent of $D$.

**Proof.** [`JointVacuum.reflected_dense`](TensorWightman/ReflectedSpan.lean) takes the span of the two-window fused tests together with the common null space of invariant forward-spectral distributions. A separating continuous functional would itself be invariant and spectral. It vanishes on the window pair, hence is zero by reflected injectivity. Hahn–Banach gives density. [Cauchy–Schwarz on the truncated form](TensorWightman/TruncatedBounds.lean) gives uniform bounds on products. [Uniform boundedness](TensorWightman/UniformSchwartz.lean) gives a continuous seminorm controlling every member of the class at the specified tuple. Approximate the target test in that seminorm and discard the common null term. Divide out the nonzero phases. Finally the remaining finite set of readings is bounded separately at each entry, so the coefficients can be rounded to Gaussian rationals.

### Noisy data

If $|g_j-E_D(j)|\le\eta$ on $J$, [`robust_estimate`](TensorWightman/RationalEstimator.lean) gives

$$
 \left|D(a)-\sum_{j\in J}c_jg_j\right|
 < \varepsilon+\eta\sum_{j\in J}|c_j|.
$$

`finite_control_many` gives one finite selection and a positive tolerance for any finite list of packets. Two members of the class agreeing to that tolerance on the selection agree to the requested precision on every listed packet. The proof is nonconstructive. It gives neither a sampling algorithm nor a useful prior bound on the number of readings or the amplification factor. It gives no uniform control of unsmeared point values at the real boundary.

## Testing closure by finite experiments

Fix a property $P$ of the witnesses, an envelope $B$ and a target satisfying `SpectralThrough D (2*d)`. [`FiniteAdherence`](TensorWightman/FiniteClosure.lean) requires that for each finite set of readings and each positive tolerance there be a member of the capped class satisfying $P$ and meeting that tolerance. Each experiment can have its own witness.

`finite_adherence_iff` proves equivalence, for balanced cuts, to weak convergence through $2d$ along a net of such witnesses indexed by finite sets and natural numbers. Inclusion increases the requested set and increasing $k$ decreases the error $1/(k+1)$. The proof works for arbitrary species. It also shows that the target satisfies the truncated laws. Closure of a further property $P$ requires a separate proof.

For example, at degree two the conclusion concerns orders zero through four. A claim about all higher orders would require further hypotheses. The envelope and the assumptions on the target are essential.

[Finite scalar feasibility](EXISTENCE.md) addresses a different input. It replaces the admissible witnesses in each experiment by finite arrays of numbers and adds explicit clauses enforcing the distribution laws in the limit. It requires common continuity bounds and a cluster schedule, at all orders.
