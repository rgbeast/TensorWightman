# Scalar comparison in three spatial dimensions

The [scalar client](examples/Scalar.lean) checks an equivalence inside this library. Take one species of rank zero and forget its unique component index. In time-first coordinates, the result satisfies a local scalar formulation of the Wightman conditions. Conversely, a scalar family satisfying those conditions gives an operator realization of the rank-zero components.

The comparison point is the independent [OSReconstruction project](https://github.com/xiyin137/OSreconstruction). Its [public forward theorem](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/Reconstruction/Main.lean#L19-L34) takes scalar Osterwalder–Schrader axioms and a linear growth condition to scalar Wightman functions, for every positive spatial dimension. We compare the **output** in three spatial dimensions. The library builds independently. A [separate proof](comparison/README.md) imports the actual scalar records, converts them in both directions and proves equality of all distribution values after the round trip.

## Statements checked here

Names below are in `TensorWightman.QFT.Scalar.TimeFirst`, except where indicated.

* [`wightman_rank_zero_iff`](TensorWightman/ScalarComparison.lean) identifies `ComponentData.WightmanAxioms D` with `WightmanConditions (toFirst (Scalar.forget D))`.
* [`wightman_components_iff` and `wightman_realization_iff`](TensorWightman/ScalarComparison.lean) go from a scalar family to its component hierarchy and to a cyclic operator system. `Scalar.components` repeats the scalar functional at the unique index tuple of each order.
* [`Axioms`](TensorWightman/TimeFirstAxioms.lean) bundles distributional conditions. `WightmanConditions` adds the forward-tube assertion explicitly. `wightman_iff` proves the two equivalent. In particular, the forward integrals and the compact-height estimates are derived from the spectral support.
* [`ReducedSupport.analyticity`](TensorWightman/ScalarComparison.lean) starts from an unbundled family of maps with separate linearity and continuity hypotheses. It needs only the reduced spectral condition. Positivity, locality and a chosen Hilbert space do not enter this implication.
* [`reduced_tube_iff` and `tube_realization_iff`](TensorWightman/ScalarSpectrum.lean) give another scalar formulation. Its analytic hypothesis includes polynomial control at large heights on each ray. This extra condition matters in the converse.

## What the coordinate change does

The source references below use [the same pinned scalar specification](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification/Wightman.lean#L185-L255) throughout. Each row names a separate local proof obligation. Shared notation or equal-looking formulas alone would not give a conversion theorem.

| Scalar convention | Tensor Wightman implementation |
| --- | --- |
| Full joint tests and a separate continuous linear functional at every order | [TimeFirst](TensorWightman/TimeFirst.lean) uses `SchwartzMap (Fin n → Fin 4 → ℝ) ℂ`. The chart sends $(x_1,x_2,x_3,t)$ to $(t,x_1,x_2,x_3)$ and preserves volume. `bundle` packages the linearity and continuity of each map. |
| [Normalization and pairing on finite Borchers sequences](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification/Wightman.lean#L104-L147) | [TimeFirstForms](TensorWightman/TimeFirstForms.lean) evaluates $W_0(f)=f(0)$ and a finite double sum using the reversed, conjugated first test. [ScalarPositivity](TensorWightman/ScalarPositivity.lean) relates nonnegativity of the real part together with Hermiticity to positivity for arbitrary finite matrices, allowing repetitions and mixed degrees. |
| [Translations and Lorentz transformations](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification/Wightman.lean#L35-L60) | The weak translation equation uses $g(x)=f(x+a)$ at all events. [TimeFirstLorentz](TensorWightman/TimeFirstLorentz.lean) and [TimeOrientation](TensorWightman/TimeOrientation.lean) give the inverse action of a matrix with $A^{\mathsf T}\eta A=\eta$, $\det A=1$, $A_{00}\ge1$ and $\eta=\mathrm{diag}(-1,1,1,1)$. Compare the [scalar group definition](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/Groups/Lorentz.lean#L430-L459). |
| [Adjacent weak exchange](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification/Wightman.lean#L62-L88) | [TimeFirstAxioms](TensorWightman/TimeFirstAxioms.lean) uses spacelike separation wherever the test is nonzero. The tensor labels are swapped with the events before taking rank zero. |
| [Reduced spectrum](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/SpectralCondition.lean#L1104-L1154) | [TimeFirstSpectrum](TensorWightman/TimeFirstSpectrum.lean) transports the reduced functional and its vanishing test for the closed product cone. The reduction and Fourier transform are identified below. |
| [Absolute forward tube](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/SpectralCondition.lean#L1155-L1181) | [ScalarComparison](TensorWightman/ScalarComparison.lean) uses an open future first imaginary point and open future successive increments. The witness satisfies a horizontal polynomial bound on compact sets of heights and recovers every Schwartz pairing on every ray. [ScalarUniqueness](TensorWightman/ScalarUniqueness.lean) proves equality on the tube from the boundary on one ray. |
| [Cluster decomposition](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification/Wightman.lean#L222-L249) | [SpatialCluster](TensorWightman/SpatialCluster.lean) and [TimeFirstAxioms](TensorWightman/TimeFirstAxioms.lean) compare ray clustering with the uniform statement for all sufficiently large purely spatial translations. The second test is shifted by $g_a(x)=g(x-a)$. The comparison uses the remaining axioms. |

## Three places where conventions affect the proof

### 1. Translation invariance and reduction

For $n+1$ events and differences $\xi_j=x_{j+1}-x_j$, the reduced test is

$$
 (R_n f)(\xi)=\int_{\mathbb R^4}
 f(a,a+\xi_1,\ldots,a+\xi_1+\cdots+\xi_n)\,da .
$$

[DifferenceSpectrum](TensorWightman/DifferenceSpectrum.lean) first restricts a Fourier test to zero total momentum and constructs a continuous right inverse. `JointVacuum.shift_iff_reduced` gives a **unique** reduced functional $w_n$ with $W_{n+1}=w_n\circ R_n$ precisely under common translations. [BasepointIntegral](TensorWightman/BasepointIntegral.lean) proves the displayed integral formula. It includes the case of a single event.

Support on the zero-total hyperplane alone could leave normal derivatives of a delta distribution. [VacuumSlice](TensorWightman/VacuumSlice.lean) uses invariance under every common translation to show that the functional only sees the restriction to the hyperplane. This step is also used for [finite identification](FINITE.md).

### 2. Contravariant momentum and Fourier variables

For the scalar coordinate test the [Fourier transform](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/SpectralCondition.lean#L47-L66) uses the Euclidean flattening of the event and coordinate indices. The Mathlib phase is negative, with a factor $2\pi$. For physical momentum $p=(p^0,\mathbf p)$, the corresponding wave number in our time-first comparison is

$$
 q=\frac1{2\pi}(p^0,-\mathbf p).
$$

The sign is a lowering of spatial indices in the phase $p^0t-\mathbf p\cdot\mathbf x$. The scalar metric has the opposite overall sign to the mass-square convention in the tensor core. [`transport_fourier` and `waveNumber_cone`](TensorWightman/TimeFirstFourier.lean) identify the transforms of the tests and the two forward cones. In the reduced form the Fourier test $\phi$ must be zero whenever **all** momenta are future causal. A nonzero test value can occur only if some momentum is outside that cone.

### 3. Pointwise vanishing and closed supports

A smooth test can be zero at every nonspacelike configuration while its closed support meets the light cone. Merely replacing one support condition by the other would skip a step. [FlatSupport](TensorWightman/FlatSupport.lean) proves a cutoff approximation for a set contained in the closure of its interior. All derivatives vanish on that set when the smooth test vanishes there. [PointwiseSupport](TensorWightman/PointwiseSupport.lean) verifies the geometry and applies the result to the nonspacelike set and to the product momentum cone. The resulting identities work on full Schwartz tests.

## Exact scope

The scalar comparison concerns one Hermitian field. Arbitrarily many scalar species are allowed in the tensor theory, including mixtures with nonzero ranks. The one-species comparison does not identify those more general data with a single scalar hierarchy. The [analytic reconstruction](TUBES.md) treats the full mixed theory in $3+1$ dimensions. Its input already includes holomorphic functions, the tensor covariance equation and a weak local jump condition. A derivation of these data from Euclidean tensor axioms remains a separate project.
