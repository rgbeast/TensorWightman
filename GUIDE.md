# From tensor distributions to a field theory

All names below live under `TensorWightman.QFT` unless indicated otherwise. The [standard client](examples/Standard.lean) is the shortest way to check which namespaces to open. For a formal statement, follow the link in its section.

## 1. The main equivalence

Let $S$ be any set of species and $r:S\to\mathbb N$ their tensor ranks. A field index $i=(s,\mu)$ consists of a species and a map $\mu:\{1,\ldots,r(s)\}\to\{0,1,2,3\}$. A rank-zero species has one index. Write $I$ for this disjoint union. An input `D : ComponentData.Kernels r` is a family

$$
 D_{\mathbf i}:\mathcal S((\mathbb R^4)^n;\mathbb C)\longrightarrow\mathbb C,
 \qquad \mathbf i\in I^n,\quad n\ge 0
$$

of continuous complex-linear maps. For a given tuple the input test can be any joint Schwartz function of all events. No completeness or independence of the corresponding physical components is assumed. Relations between components can appear as null vectors.

The following three conditions are equivalent.

1. The family satisfies [`ComponentData.WightmanAxioms`](TensorWightman/WightmanAxioms.lean).
2. A cyclic model over the [canonical tensor label space](TensorWightman/CanonicalTensors.lean) represents $D$ in the sense of `ComponentData.Represents`.
3. There is an [`OperatorTheory.System`](TensorWightman/OperatorFields.lean) whose vacuum expectations of ordered products agree with $D$ on products of single-event tests.

The two existence equivalences are `ComponentData.realization_iff` and [`OperatorTheory.realization_iff`](TensorWightman/OperatorDistributions.lean). In either realization **every joint distribution is recovered exactly**. The [operator reconstruction theorem](TensorWightman/OperatorUniqueness.lean) also supplies a realization on the minimal cyclic polynomial domain and a unique unitary intertwiner with every other realization, in the sense of Section 4. [`OperatorTheory.packet_reconstruction`](TensorWightman/PacketSystem.lean) supplies a common domain stable under all joint packet operators.

### Conventions

* `H4` is a real four-dimensional Euclidean space for topology, differentiability and the Fourier pairing. Position vectors in this representation use time **last**. The Minkowski square is `Last.square p = (p 3)^2 - ‖Last.spatial p‖^2`.
* `Profile.Four`, Euclidean events and the component indices use time **first**, with component 0 timelike. [`Last.pos` and `Last.mom`](TensorWightman/Translation.lean) implement the position and dual momentum conventions. In the latter, spatial signs change. The real pairing is $p^0x^0-\mathbf p\cdot\mathbf x$.
* [`JointVacuum.toMomentum_apply`](TensorWightman/JointFourier.lean) integrates a test against $\exp(i\sum_j p_j\cdot x_j)$ with product Lebesgue measure. `toPosition` is its continuous inverse. The momentum functional of $D$ acts by $F\mapsto D(\mathrm{toPosition}\ F)$.
* The complex inner product is linear in the second argument. Our translation generator satisfies $U(tv)'|_{t=0}=iP_v$ on its derivative domain. The Hamiltonian $H$ is the future unit time generator.
* `Reconstruction.Frame` consists of translations and linear transformations of determinant one preserving the Minkowski square and the future cone. The [component action](TensorWightman/TensorLaw.lean) is the product of the ordinary vector matrices, one factor per index. The [polarization law](TensorWightman/VectorAction.lean) fixes all index conventions.

## 2. Six conditions on component distributions

A packet $a=(n,\mathbf i,F)$ contains a joint test and its ordered index tuple. Write $ab$ for concatenation with the exterior tensor product of tests, $a^*$ for reversal of the tuple and conjugation and reversal of the test, and $D(a)$ for evaluation. These operations are given in [OrderedAxioms](TensorWightman/OrderedAxioms.lean) and [PacketGraph](TensorWightman/PacketGraph.lean).

| Field of `WightmanAxioms` | Mathematical content |
| --- | --- |
| `normalized` | The empty product evaluates to 1. |
| `positivity` | Every finite matrix $[D(a_i^*a_j)]$ is positive semidefinite, including mixtures of different lengths and species. |
| `covariance` | The transformed joint test, summed with the finite tensor coefficients at all insertions, has the original value. See [ComponentSymmetry](TensorWightman/ComponentSymmetry.lean). |
| `locality` | For a compact joint test supported where two adjacent events are spacelike separated, interchanging both events and labels preserves the value. |
| `spectrum` | In individual momenta the total sum is zero and all suffix sums $\sum_{j=k}^n p_j$ belong to the closed forward cone. The support assertion is tested on compact momentum tests. |
| `cluster` | For each fixed spacelike $v$ and each pair of packets, $D(a\,\tau_{tv}b)\to D(a)D(b)$ as $t\to+\infty$. Both blocks are in their original order. |

Temperedness is encoded in the type of $D$. Hermiticity of the hierarchy follows from positivity (`WightmanAxioms.hermitian`). The fields are bosonic with Hermitian component labels. The algebraic span allows complex linear combinations, with conjugation on the coefficients. There are no hypotheses about dynamics, equations of motion, canonical commutators or an energy gap.

### Why the word formulation is equivalent

A word is a finite list of component labels and single-event Schwartz tests. Its vacuum expectation is `ComponentData.read D`. The free complex span of labels has finite support, even if the species set is infinite. [`WightmanAxioms.words`](TensorWightman/WightmanAxioms.lean) derives the word axioms from the hierarchy. The converse recovers the distributions, using the [Schwartz kernel construction](TensorWightman/Kernel.lean), [Fourier equivalence](TensorWightman/JointFourier.lean) and [component basis correspondence](TensorWightman/BasisCorrespondence.lean).

The converse locality proof requires care. Arbitrary global product approximations can lose spacelike separation. [LocalProducts](TensorWightman/LocalProducts.lean) smooths a compact test by shrinking product bumps inside the spacelike open set, proves vanishing there and then extends the result to general Schwartz tests supported in the same open set.

## 3. Reconstruction and choice of domains

The positive vacuum form gives a pre-Hilbert space after taking a null quotient. In the completion the empty word is the vacuum $\Omega$. Left insertion gives the component fields on the cyclic domain. The unitary action comes from covariance. The [joint spectral resolution](TensorWightman/SpectralMeasure.lean) is constructed from translation coefficients. Clustering singles out the invariant line. The resulting Poincaré action is jointly continuous in the group element and the state.

In the opposite direction [`OperatorTheory.System`](TensorWightman/OperatorFields.lean) starts with the following data.

* A Hilbert space, a strongly continuous Poincaré action by unitaries, an invariant unit vacuum and uniqueness of the translation-invariant line.
* The forward spectral condition on diagonal translation coefficients. One may supply nonnegativity of the Hamiltonian on its derivative domain instead, by [`VacuumAction.spectrum_iff`](TensorWightman/HamiltonianAxioms.lean). The operator input does not require a projection-valued measure.
* A common invariant linear domain containing the vacuum, component field actions linear in the smearing and state, continuity of matrix elements between domain vectors, the adjoint rule, covariance, compact spacelike locality and density of the component polynomial states.

The library derives [strong continuity in the test and continuity of products](TensorWightman/DomainProducts.lean). For a vector in the original domain, [`System.joint`](TensorWightman/JointOperators.lean) takes a joint test to a Hilbert-space vector. It agrees with iteration on product tests. The output of a general joint smearing need not have been specified to lie in the original domain.

| Object | Meaning |
| --- | --- |
| `X.domain` | The original common invariant domain. |
| `X.core` | The span of finite products of individually smeared components on the vacuum. |
| `X.borchers` | The span of vacuum vectors for arbitrary joint packets. It is dense and admits a canonical action of packet concatenation. |
| `X.onPackets` | A realization on `X.borchers` with the same vacuum distributions. |

The [packet action](TensorWightman/BorchersAction.lean) is well defined on the quotient. [Locality](TensorWightman/PacketLocality.lean) includes commuting packets in spacelike separated open regions. Both polynomial and packet domains are [graph cores for every translation generator](TensorWightman/TranslationCores.lean). On the packet domain the [translation commutator](TensorWightman/PolynomialGenerators.lean) is

$$
  [P_v,\Phi_i(f)]=i\,\Phi_i(\partial_v f).
$$

## 4. Uniqueness, locality and finite-order information

[`System.Intertwines`](TensorWightman/OperatorUniqueness.lean) asks for preservation of the vacuum, the cyclic polynomial domain and the component action there. The resulting unique unitary intertwines Poincaré transformations, Borel spectral projections, the full graphs of the translation generators and the closures of the polynomial restrictions of smeared fields. [PacketEquivalence](TensorWightman/PacketEquivalence.lean) adds the canonical packet domain, actions and closed restrictions for joint smearings. The uniqueness statement leaves arbitrary extra domain vectors and choices of self-adjoint field extensions unspecified.

[Local determination](TensorWightman/LocalDetermination.lean) permits separate nonempty open test regions for different tuples. For an individual distribution, agreement on the designated small product bumps inside its region implies equality on all joint tests. [Local cyclicity](TensorWightman/LocalCyclicity.lean) and [separation](TensorWightman/PacketSeparating.lean) promote a compactly localized operator identity on the vacuum to an identity with arbitrary spectators. In particular, for $A=\sum_j c_j\Phi(p_j)$ with compactly supported products of degree at most $d$, testing

$$
  \sum_{i,j}\overline{c_i}c_jD(p_i^*p_j)=0
$$

uses correlations through order $2d$. [FiniteIdentities](TensorWightman/FiniteIdentities.lean) proves the exact equivalence with vanishing in all left and right contexts. The [operator version](TensorWightman/OperatorIdentity.lean) permits arbitrary compact joint packets. [LocalExcitation](TensorWightman/LocalExcitation.lean) detects a nontrivial vacuum sector by a single component with nonzero centered variance in any prescribed nonempty open region.

## 5. Euclidean data and the Hamiltonian

The [Schwinger construction](TensorWightman/TensorSchwinger.lean) evaluates a regularized Laplace packet on strictly ordered tuples and continues the result to pairwise distinct Euclidean events. It gives real analyticity there, permutation symmetry, translations, the indicated time–space plane rotations and positive reflection matrices for time and spatial axes. Distinct events may have equal times. In the Wick transformation of tensor polarizations, every time index contributes a factor $i$. [`JointVacuum.joint_boundary`](TensorWightman/JointBoundary.lean) proves the weak boundary limit against every joint Schwartz test in real spacetime.

For each component tuple choose any nonempty open window inside $0<t_1<\cdots<t_n$. Use all rational event coordinates therein, together with the empty sample. Write $G_{ij}=S(\theta F_i+F_j)$ for the reflected Gram matrix in the component basis. The symbol $+$ combines configurations. The reflection $\theta$ includes the tensor transformation. The [vacuum row](TensorWightman/GramDetermination.lean) already determines all Lorentzian distributions among Wightman families. With at most $d$ insertions on each side the [truncated comparison](TensorWightman/FiniteGram.lean) is exact,

$$
 G^{D}_{ij}=G^{B}_{ij}\ \ (|i|,|j|\le d)
 \quad\Longleftrightarrow\quad
 D_{\mathbf i}=B_{\mathbf i}\ \ (|\mathbf i|\le 2d).
$$

One proof propagates equalities in each argument using [Euclidean comparison](TensorWightman/EuclideanComparison.lean), then splits an ordered product into two blocks. A second [direct proof](TensorWightman/ReflectedGerm.lean) works before operator reconstruction. For a given total order only one split is needed. At the level of one joint distribution the argument uses just translation invariance and forward suffix support. Arbitrary nonempty open windows suffice. Agreement at finite order alone gives no general equivalence of the full theories.

[Finite orders and finite measurements](FINITE.md) distinguishes this determination result from the test of positivity, which uses all entries on the permitted degrees. With prior bounds on the diagonal words, the [linear estimate](TensorWightman/RationalEstimator.lean) approximates any specified packet by finitely many rational readings with a bound on propagation of measurement errors.

The [Hilbert space from $G$](TensorWightman/EuclideanHilbert.lean) is the completion of the finite complex span modulo null vectors. Its generators $v_j$ map to a total family in the physical Hilbert space. They even form a [graph core](TensorWightman/EuclideanCore.lean) in the sense that their linear span is dense in the graph norm of $H$. Let $s_k=1/(k+1)$ and let $j_k$ advance all times in sample $j$ by $s_k$. [RationalShifts](TensorWightman/RationalShifts.lean) uses the original sample if the shifted point leaves its window. This can happen only finitely often for fixed $j$. Then

$$
 y_j=\lim_{k\to\infty}\frac{v_j-v_{j_k}}{s_k},\qquad
 \operatorname{graph}(H_G)=\overline{\operatorname{span}}\{(v_j,y_j)\}.
$$

[`energy_reconstruction` and `graph_comparison`](TensorWightman/EuclideanEnergy.lean) prove convergence in Hilbert norm, self-adjointness, nonnegativity and unitary identification with the entire physical energy graph. These results require Wightman origin of the matrix. A general positive matrix always gives the Hilbert completion, but additional conditions would be needed to deduce the physical conclusions from abstract Euclidean input.

## 6. Equivalent gap criteria

For $b>0$, let $P$ be the joint spectral measure of a representing model. Each of the following conditions is equivalent to the others.

* $P\{p\ne0:p^2<b^2\}=0$.
* $P\{0<p^0<b\}=0$.
* $\operatorname{Re}\langle u,Hu\rangle\ge b\|u\|^2$ on the domain of $H$ orthogonal to $\Omega$.
* For a single fixed $s>0$, $\|e^{-sH}u\|\le e^{-sb}\|u\|$ on $\Omega^\perp$.
* The matrix $E-bC$ is positive semidefinite, where $E_{ij}=\lim_k(G_{ij}-G_{i j_k})/s_k$ and $C_{ij}=G_{ij}-G_{i0}G_{0j}$. Here $0$ labels the empty sample.

See [MassBand](TensorWightman/MassBand.lean), [Rayleigh](TensorWightman/Rayleigh.lean), [HeatGap](TensorWightman/HeatGap.lean) and [GramGap](TensorWightman/GramGap.lean). The exclusion includes nonzero lightlike momenta and permits mass at the edge. The vacuum is subtracted. The [matrix test](TensorWightman/CountableMatrices.lean) can use Gaussian rational coefficients. For countably many species this gives countably many tests. The [fixed-shift reflected test](TensorWightman/EuclideanGap.lean) can query events outside the original windows. The energy matrix above uses only entries from those windows.

[Limits and countable testing](LIMITS.md) explains a separate distributional criterion that can derive clustering and the gap together.

## 7. Analytic input and the scalar case

A [family of holomorphic tensor functions](TensorWightman/AnalyticData.lean) on the difference tubes gives a second starting point. Assume polynomial horizontal growth on compact sets of imaginary heights. At small heights require a polynomial inverse bound on one ray. At large heights require polynomial growth on each ray. [TubeReconstruction](TensorWightman/TubeReconstruction.lean) gives a unique family of tempered spectral boundaries and recovers the supplied functions throughout the tubes.

[AnalyticData.Axioms](TensorWightman/AnalyticAxioms.lean) adds normalization, covariance, a weak jump condition at spacelike separation, reflection positivity and spatial clustering. It is equivalent to having a represented hierarchy satisfying all six conditions of Section 2. The [analytic guide](TUBES.md) records the assumptions and their use. The analytic starting point includes the complex domain and the covariance law. Deriving them from Euclidean tensor data lies outside this equivalence.

For one rank-zero species the [scalar comparison](SCALAR.md) proves equivalence to a second formulation in time-first coordinates. It has an integrated basepoint reduction, a Euclidean Fourier transform of the difference variables, positivity on finite Borchers sequences, and clustering at large spatial displacements. The spectral hypothesis gives the forward-tube functions and their Schwartz boundary integrals. The proof checks these conventions within this package. The [optional comparison](comparison/README.md) proves the conversion to and from the scalar Wightman records of OSReconstruction in three spatial dimensions.

## 8. Limits with varying approximation order

At any fixed order $2d$ a positive [truncation](TensorWightman/TruncatedAxioms.lean) only tests packets through degree $d$. For a sequence of such inputs, bounds on the diagonal words up to this degree and limits of the balanced reflected readings characterize existence of a weak limit through $2d$. The same assumptions at all orders, for a sequence of increasing truncations, give a unique kinematic hierarchy. A separate [ordered clustering condition](TensorWightman/GrowingCluster.lean) gives the full operator reconstruction. A common gap plays no role here.

See [the limit theorems](LIMITS.md) for quantifiers and [the analytic version](TensorWightman/AnalyticSystems.lean) for reconstruction directly from growing holomorphic truncations.

## 9. Existence from scalar constraints

When the input consists only of observations, use [the finite feasibility theorem](EXISTENCE.md). One chooses a family of bounds on Schwartz tests and a clustering schedule before taking finite subsets of the constraints. The unknowns in any one trial are finitely many complex numbers. Feasibility at arbitrarily high precision is equivalent to a Wightman realization. With countably many species one can use a sequence of trials with Gaussian rational unknowns. Exact balanced readings at all orders then determine the distributions, holomorphic functions and vacuum realization up to the appropriate notion of equivalence. The [existence examples](examples/Existence.lean) give the Lean statements.

This question differs from approximation by [finite measurements](FINITE.md). There one assumes a class of positive truncations with a uniform diagonal envelope and estimates a finite list of observables. The existence test itself does not assume that any trial is the restriction of such a truncation.

## 10. Local data and many species

The [local data guide](LOCAL.md) treats mixed words on overlapping sets of species, translates of one fixed profile, detection of Borel spectral projections and the distinction between a one-field measurement and a total family. See the [Lean examples](examples/LocalData.lean) for the order of the quantifiers.
