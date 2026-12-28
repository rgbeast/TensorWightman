# Local probes and mixed words

Sections 4 and 5 of the [paper](paper.pdf) treat two distinct ways of restricting an experiment. One can restrict the **species** occurring in each subsystem. One can also restrict the **test functions** available in each slot of a product. [LocalData.lean](examples/LocalData.lean) gives examples with the external Wightman axioms as input.

## 1. Overlapping sets of species

Let $S$ be the set of species and $A_i\subset S$. Assume every finite subset of $S$ is contained in some $A_i$. Merely covering $S$ by its singletons would miss mixed words. The stronger covering assumption lets one test any finite positivity matrix in a single subsystem.

Give a Wightman hierarchy on each $A_i$. For each common ordered component word of two subsystems, require equality of the Euclidean values at the rational points of some nonempty open ordered window. The window may depend on the word and the two subsystems. [WickOverlap.Agree.eq](TensorWightman/WickOverlap.lean) gives equality of the two joint distributions by analytic uniqueness. The [extension criterion](TensorWightman/WickOverlap.lean) then gives a unique global Wightman hierarchy. Conversely, a hierarchy restricts to such compatible data.

Let $E$ be its joint energy-momentum spectral measure and $E_i$ the measure reconstructed in subsystem $i$. For **every Borel set** $B$,

$$
E(B)=0 \quad\Longleftrightarrow\quad \forall i,\ E_i(B)=0.
$$

The [finite selection proof](TensorWightman/Species.lean) identifies diagonal measures on the common words and then uses density. [WickOverlap.Extends.spectrum](TensorWightman/WickOverlap.lean) passes to the given cover. This tests atoms as well as open regions. The Hilbert spaces can be different.

## 2. One test shape at every insertion

Write $\tau_x b$ for the translate of a Schwartz test $b$ by $x$. Choose $b$ with nowhere vanishing Fourier response. For a nonempty open set $X$ of centers and a dense subset $Z$ of spacetime, use all products

$$
\tau_{x_1} b \otimes \cdots \otimes \tau_{x_n} b,\qquad x_1,\ldots,x_n\in X\cap Z.
$$

Each center varies independently. Moving every center by the same displacement would give no new information for an invariant distribution.

* [FixedShape.compare](TensorWightman/FixedShape.lean) allows a different shape and window in each slot. The fixed-order assumption [HasSuffixBoundary](TensorWightman/LocalSamples.lean) requires an underlying word functional, continuous and linear in each test, whose translated suffix coefficients have bounded holomorphic extensions on future lines. The [kinematic construction](TensorWightman/KinematicLocal.lean) provides this hypothesis before clustering.
* [FixedShape.complete and unitary](TensorWightman/FixedShape.lean) identify hierarchies and compare operator systems from the same profile at all orders. The argument propagates a vanishing coefficient from a window to all centers, one slot at a time. Fourier division is needed only on compact frequency sets.
* [Reeh.wave_test](TensorWightman/ReehSchlieder.lean) gives a nonnegative smooth normalized profile in any neighborhood of zero with strictly positive real Fourier response. With a smaller center window, all its sampled translates can have support in a prescribed nonempty open region.

## 3. A one-field test and a test for the entire theory

For a label $v$ put $A_v(f)=\Phi(v,f)\Omega$. A wave test $b$ can be chosen before $v$, the Borel set $B$ and the open Euclidean window $V$ in the positive-time half-space. The following three statements are equivalent.

1. The diagonal spectral measure of $A_v(b)$ assigns zero mass to $B$.
2. $E(B) A_v(f)=0$ for every Schwartz test $f$.
3. Every Euclidean vector obtained by smearing this insertion with a nonnegative smooth bump of integral one supported compactly in $V$ has zero spectral mass on $B$.

[OneFieldSpectrum](TensorWightman/OneFieldSpectrum.lean) proves the translation orbit and absolute continuity statements. [OneFieldTests](TensorWightman/OneFieldTests.lean) uses analytic uniqueness from a Wick window. [JointVacuum.Model.Realizes.one_field_window](TensorWightman/LocalProbes.lean) combines them. To check nonvanishing in the Hermitian case, a positive diagonal value of the reflected kernel suffices for a suitable bump. See [ReflectionBump](TensorWightman/ReflectionBump.lean) and the [integrated norm identity](TensorWightman/ReflectedState.lean).

A single field may miss sectors of the theory. For the full spectral measure, use words of all lengths, including the empty word. With a countable spanning set of labels and countable dense $Z$, [local_detector and local_control](TensorWightman/LocalProbes.lean) give a countable family of such localized words and a finite scalar measure $\mu$ with

$$
 \mu(B)=0 \quad\Longleftrightarrow\quad E(B)=0
 \quad\Longleftrightarrow\quad
 \langle w,E(B)w\rangle=0\ \text{for every sampled word vector } w.
$$

This produces a measure class. It does not require that translations of any one vector span the entire Hilbert space.

## 4. Other uses and their hypotheses

* **Limits.** For growing truncations on a nontrivial filter, assume a diagonal bound on a tail at each degree. [ShapeLimits.kinematic](TensorWightman/ShapeLimits.lean) uses convergence on products of local translates. [FixedTails.determination](TensorWightman/FixedTails.lean) uses reflected entries with a fixed insertion and a choice of cuts covering every order. Each criterion is equivalent to a unique weak kinematic limit. The corresponding `reconstruction` theorems include a separate clustering test. See [Limits](LIMITS.md).
* **Time sections.** [TimeSections.identify](TensorWightman/TimeSections.lean) compares a continuous function holomorphic in the ordered complex times at fixed real spatial coordinates with the canonical kernel. It assumes the stated spectral support and the common distributional boundary along the strictly ordered imaginary-time ray. The equality is on the indicated slice. The proof includes the change of variables and volume factors.
* **Compact mixtures.** [SpectralMixture.Family.zero_iff](TensorWightman/SpectralMixture.lean) concerns diagonal translation coefficients depending continuously at each displacement on a compact metric parameter space with a finite full-support Borel measure. Spectral vanishing of the average on an **open** momentum set is equivalent to vanishing in every member. Positivity excludes cancellation, and continuity upgrades almost-everywhere vanishing to everywhere. The open-set restriction matters. A continuously moving atom can disappear at a fixed singleton after averaging.
