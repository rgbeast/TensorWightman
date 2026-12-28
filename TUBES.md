# From holomorphic tensor functions to quantum fields

[Analytic.lean](examples/Analytic.lean) is a checked client. This guide explains how to tell which of the analytic results applies. The first part treats a single tempered functional or a family of such functionals in `TensorWightman.QFT.Forward`. The second part uses mixed tensor data in `TensorWightman.QFT.AnalyticData`. The last part describes convergence at fixed and increasing orders.

**Scope.** The starting functions are already holomorphic on specified tubes. No boundary distributions, translation spectrum or Hilbert space need be supplied for the converse below. The derivation of these functions and all the required laws from purely Euclidean tensor axioms is open.

## 1. The tube and its spectrum

Use time-first coordinates and write $z=x+i y$ for a tuple of $n$ complex events. Put $y_0=0$ when numbering from 1. For a set $J$ of active indices define

$$
 \Delta y_j=y_j-y_{j-1},\qquad
 m_j(y)=(\Delta y_j)^0-\|(\Delta y_j)_{\rm sp}\|_2,
 \qquad \Gamma_J=\{y:\ m_j(y)>0\ (j\in J)\}.
$$

The [tube](TensorWightman/ForwardCone.lean) consists of $x+i y$ with $y\in\Gamma_J$. With $J$ all indices this is the absolute tube, including a condition on the first event. With `afterFirst n` only successive differences are constrained. The latter tube admits arbitrary complex common translations. When $n=0$ the space has one point.

In the dual coordinates the variables are the lowered suffix momenta. Each belongs to the closed future cone at an active index and equals zero at every other index. `Supported J T` imposes this support condition on the Fourier transform of a joint distribution in the indicated coordinates. For the difference tube it gives the forward suffix condition and zero total momentum. See [SupportCoordinates](TensorWightman/SupportCoordinates.lean) and the [scalar Fourier comparison](SCALAR.md).

### Forward direction

[ForwardKernel](TensorWightman/ForwardKernel.lean) constructs `kernel J T` by applying the transformed distribution to a Schwartz representative of the damped exponential on the spectral cone. Strict positivity of the margins supplies the damping. [ForwardGrowth](TensorWightman/ForwardGrowth.lean) proves a bound with constants $C,N$ such that

$$
 |G(z)|\le C(1+\|z\|+c^{-1})^N
 \qquad(0<c\le1,\ m_j(y)\ge c\text{ for }j\in J).
$$

For a pointwise bounded family of supported distributions the same constants work throughout the family at that order and tuple. Common translation invariance gives [invariance of the kernel](TensorWightman/ForwardTranslation.lean) under common complex shifts on the difference tube. This last step uses more than support on a hyperplane.

The weak real boundary recovers $T$. In the formulas below $T(f)$ includes transport of the time-first test to the tensor convention. Two useful formulations have different hypotheses.

* [WeakTrace.unique](TensorWightman/ForwardUniqueness.lean) needs only holomorphy and matching limits on compactly supported smooth tests along **one** common admissible ray. Smearing reduces the assertion to one-variable uniqueness, then analytic continuation gives equality throughout the tube. No growth bound enters this uniqueness argument. With a given supported $T$, [Supported.extension_iff](TensorWightman/ForwardComparison.lean) recognizes its entire extension this way.
* [BoundaryValue](TensorWightman/FullBoundary.lean) means that $\int G(x+i y)f(x)\,dx$ tends to $T(f)$ for every Schwartz test as $y\to0$ **within** $\Gamma_J$. The approach may be tangential. The canonical extension satisfies this stronger assertion.

### Converse from growth alone

For a fixed $J$ suppose that $G$ is holomorphic throughout the tube. Here are the bounds in [RayData](TensorWightman/TubeReconstruction.lean), stated for a single function.

| Condition | What is required |
| --- | --- |
| [Regular](TensorWightman/ForwardRates.lean) | In addition to holomorphy, $\lvert G(x+i v)\rvert\le C_K(1+\lVert x\rVert)^{N_K}$ for $v$ in each compact $K\subset\Gamma_J$. |
| [RayBound](TensorWightman/RayEstimates.lean) | For **one** $y\in\Gamma_J$, $\lvert G(x+i t y)\rvert\le C t^{-N}(1+\lVert x\rVert)^M$ when $0<t\le1$. |
| [Far](TensorWightman/ForwardSpectrum.lean) | For **each** $v\in\Gamma_J$, $\lvert G(x+i t v)\rvert\le C_v t^{N_v}(1+\lVert x\rVert)^{M_v}$ when $t\ge1$. |

For an indexed family, only the short ray, its constants and its exponents must be common to all members. The other constants and exponents may vary. In a tensor hierarchy this uniformity is required separately for each fixed component tuple to which the family theorem is applied.

[RayData.reconstruct](TensorWightman/TubeReconstruction.lean) gives a unique family of tempered distributions which is bounded on each joint test. Each member has the stated support, has the full boundary value above and reproduces the supplied function on the tube. These three properties form `Forward.Represents`. The converse `ray_data_iff` and the stronger uniform estimate `RayData.estimate` are proved as well.

For a comparison with a classical boundary theorem, Kravchuk, Qiao and Rychkov present a version of Vladimirov's theorem in [Theorem 4.1 and Appendix C](https://arxiv.org/pdf/2104.02090#page=24). They use an ordered complex-time bound and translation and rotation invariance. `RayData.reconstruct` assumes holomorphy on the specified full tube and separates the small- and large-height hypotheses. The two statements have different starting domains and hypotheses. The comparison is mathematical.

**Where the assumptions enter**

1. Cauchy–Riemann equations transfer height derivatives of smeared functions to derivatives of the test. The [power estimate](TensorWightman/BoundaryPowers.lean) reduces the singularity by integration, using a square-root reparametrization to handle the borderline exponent. [RayBound.tempered](TensorWightman/RayBoundary.lean) constructs a continuous functional giving the Schwartz trace on the chosen ray.
2. The bound at large heights [forces support in a half-space](TensorWightman/SpectralHalfspace.lean). Compact momentum tests strictly outside that half-space acquire exponential decay after tilting. [Propagation between slices](TensorWightman/SliceSpectrum.lean) transfers the restriction to the trace on the chosen ray. Intersecting the half-spaces and using [cone duality](TensorWightman/ForwardDual.lean) gives the support condition. Small heights alone would leave this step unjustified.
3. One-ray uniqueness identifies the function with the canonical extension. The full weak boundary and the uniform estimates now follow from spectral support and boundedness.

A separate [bounded-height criterion](TensorWightman/HeightEstimates.lean) replaces the short-ray estimate by $C_R c^{-N_R}(1+\|x\|)^{M_R}$ for $\|y\|\le R$ and all margins at least $c\in(0,1]$. With holomorphy, [HeightBound.tempered](TensorWightman/FullBoundary.lean) gives the full tempered boundary even without any hypothesis at infinity. Spectral support requires a further argument.

For a uniformly controlled family the [uniform boundary theorem](TensorWightman/UniformBoundary.lean) produces a continuous Schwartz seminorm $p$ with

$$
 \left|\int G_a(x+i y)f(x)\,dx-T_a(f)\right|
 \le \|y\|\,p(f)
 \qquad(y\in\Gamma_J,\ \|y\|\le1).
$$

It allows the test, the interior point's imaginary part and the approximation index to vary together when the boundary distributions converge weakly. The seminorm is obtained by uniform boundedness. Its numerical size is unspecified.

## 2. A criterion for the full mixed hierarchy

[AnalyticData.Axioms](TensorWightman/AnalyticAxioms.lean) has six fields. Its arguments are a family $F_{\mathbf i}$ on the **difference** tubes and an assignment $V$ of nonempty open positive-time windows, one for each ordered tuple of components.

1. **Control.** Each function satisfies the three conditions above. The chosen short ray can depend on the tuple.
2. **Normalization.** The zero-point function equals one.
3. **Covariance.** At every complex configuration in the tube the finite tensor contraction of the functions at the transformed points equals the original component. [AnalyticLaws](TensorWightman/AnalyticLaws.lean) uses real proper orthochronous Poincaré frames. [FrameTrace](TensorWightman/FrameTrace.lean) proves equivalence to the boundary covariance law.
4. **Locality.** At each order at least two, choose one admissible direction for all tuples and adjacent transpositions. The difference of the smeared functions before and after exchange tends to zero on that ray. Exchange both the labels and the test variables. Wherever the original test is nonzero the two selected real events must be spacelike separated. This condition concerns a weak boundary jump.
5. **Positivity.** Use the [reflected Wick values](TensorWightman/AnalyticSamples.lean) on the rational window pairs, including the nonzero tensor phases. Require the finite quadratic tests with Gaussian rational coefficients. The [positivity transfer](TensorWightman/ReflectionPositive.lean) reaches arbitrary joint smearings.
6. **Clustering.** For each common label tuple and rational $p,q$ in its window, shift the right block by $k$ steps along one fixed spatial axis. The value on the reflected pair tends to $\overline{F_{\mathbf i}(\mathrm{Wick}(p))}F_{\mathbf i}(\mathrm{Wick}(q))$ as $k\to\infty$. Here the equal-label phases cancel. [WindowCluster](TensorWightman/WindowCluster.lean) proves equivalence to full clustering given the other laws.

[axioms_iff and realization_iff](TensorWightman/AnalyticAxioms.lean) identify these hypotheses with a unique represented Wightman hierarchy and with existence of a matching common-domain operator system. `Axioms.reconstruction` supplies a domain invariant under joint smearings and a unique intertwining unitary on the cyclic construction. `Axioms.change_windows` allows changing all the windows after the criterion has been verified once.

## 3. What convergence on rational windows gives

The following results use the [balanced cuts](FINITE.md), one pair of block sizes at each order. Convergence is pointwise at **all** their rational configurations and for all corresponding component tuples. In the analytic results the entries use the given functions directly.

| Objective | Sufficient conditions and converse |
| --- | --- |
| Locally uniform convergence inside every tube through order $N$ | For holomorphic functions, eventual local boundedness and convergence of the balanced samples. [balanced_limits_iff](TensorWightman/AnalyticConvergence.lean) holds for any nontrivial filter. The first Fréchet derivatives converge locally uniformly too. |
| Construction of a weakly converging sequence of tempered boundaries through $N$ | For a sequence, [weak_recovery_iff](TensorWightman/AnalyticRecovery.lean) needs the three control conditions with a uniform short ray per tuple, and convergence of the balanced samples. The boundary arrays and their limit are set to zero above $N$. |
| Convergence to **specified** represented data through $N$ | Given the representations of the sequence and the target, [weak_target_iff](TensorWightman/AnalyticTarget.lean) requires uniform short rays and convergence to the target's balanced samples. `SampleLimit.simultaneous` treats a joint limit with moving tests and heights. |

For the first row, [windows_unique](TensorWightman/WickIdentity.lean) proves that one reflected pair of rational windows is a uniqueness set for arbitrary holomorphic functions on the difference tube. It uses the full real dimension of the Wick slice. The [normal family theorem](TensorWightman/NormalFamily.lean) then upgrades pointwise convergence on that set to interior convergence. These two arguments do not require translation invariance or a spectral hypothesis. Control near the real boundary and at infinity serves a separate purpose.

### Increasing orders

An [analytic truncation](TensorWightman/AnalyticTruncation.lean) through $N$ has control, normalization, covariance and locality after zero extension. It tests positivity on the full matrix of degrees through $\lfloor N/2\rfloor$. It requires no cluster hypothesis. `truncation_iff` identifies it with a unique represented, zero-extended distributional truncation.

Let $N_a\to\infty$ and supply such a truncation at each index. Zero-extend the input functions at each stage. [Stages.system_iff](TensorWightman/AnalyticSystems.lean) characterizes existence of a common-domain operator limit for a sequence. The following three conditions are jointly necessary and sufficient.

* One uniform short-ray estimate for each tuple.
* Convergence of the balanced readings, now at every order.
* For each pair in the clustering test and every $\varepsilon>0$, for all sufficiently large integer shifts $k$ there are arbitrarily late stages at which the absolute factorization error at that $k$ is less than $\varepsilon$.

`Stages.reconstruction` proves sufficiency along any nontrivial filter and cyclic uniqueness against every system with the same limiting readings. The condition on the factorization error fixes the order of the quantifiers. Pointwise clustering at each stage gives no uniform information in the approximation index. The convergence concerns joint distributions, with no identification of the individual stage Hilbert spaces required. See [LIMITS.md](LIMITS.md) for the corresponding real-time result.

## From prescribed readings

[FiniteTests.continuation](TensorWightman/ReadingConstraints.lean) addresses the existence of the input functions. The [finite feasibility criterion](EXISTENCE.md) first builds tempered Wightman distributions from scalar trials. The forward construction then gives the analytic functions, and the window uniqueness theorem excludes any other holomorphic interpolant. This route imposes the Wightman conditions through the scalar trials.
