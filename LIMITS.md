# Testing and taking limits of Wightman hierarchies

Names below are in `TensorWightman.QFT.ComponentData`. [Limits.lean](examples/Limits.lean) and [Finite.lean](examples/Finite.lean) are checked clients. See the [guide](GUIDE.md) for field conventions, [FINITE.md](FINITE.md) for the samples and [TUBES.md](TUBES.md) for holomorphic inputs.

## Which kind of data is sufficient?

Weak convergence always concerns each fixed joint Schwartz test. The real and complex tests in the table have different roles. Only the subsequence assertion needs a countable set of species.

| Question | Sufficient input | Additional hypotheses |
| --- | --- | --- |
| Is a tempered hierarchy admissible? | [`Testing.check D q`](TensorWightman/CountableAxioms.lean) for every query $q$ | The set of queries is countable for countably many species. Some queries are convergence statements. |
| Is a hierarchy admissible with a particular positive lower bound $b$? | [`Kinematics D` and `Isolation D b`](TensorWightman/GapCriterion.lean) | $b>0$. No cluster assumption. |
| Does an arbitrary sequence of tempered hierarchies converge weakly to a tempered hierarchy? | Convergence on all products of single-variable tests | [`product_limits_iff`](TensorWightman/Compactness.lean) needs no positivity, counting or gap hypothesis. |
| Is there a common weakly convergent subsequence? | Uniform bounds on each product of tests | Countably many species. [`ProductBounds.compactness`](TensorWightman/Compactness.lean) covers all tuples and orders simultaneously. |
| Does the full sequence have a weak limit? | Convergence of rational samples on the Euclidean windows, or of local real-time bumps | [Kinematics and product bounds](TensorWightman/LocalLimits.lean). If the inputs are Wightman, the [vacuum row](TensorWightman/WindowLimits.lean) and diagonal bounds suffice. |
| Do the first $2d$ orders have weak limits? | Only [balanced cuts](FINITE.md) up to order $2d$ and bounds on the diagonal through degree $d$ | Each input satisfies [the finite laws through $2d$](TensorWightman/TruncatedRecovery.lean). No gap or clustering is required. |
| Does the full weak limit satisfy the Wightman axioms? | [FrequentCluster](TensorWightman/GrowingCluster.lean) on the approximants | The first five laws hold eventually at each fixed order. A common positive gap in a Wightman family gives a separate sufficient criterion. |
| Does a common positive gap persist? | Weak convergence, or local or Euclidean convergence with diagonal bounds | The inputs have that bound. See [gapped_local](TensorWightman/LocalLimits.lean) and [gapped_windows](TensorWightman/WindowLimits.lean). |


## Countable admissibility

For fixed tensor ranks define `Query r` as the disjoint union of codes for the following checks.

1. Normalization.
2. Finite positivity inequalities on a dense collection of joint tests with coefficients in $\mathbb Q+i\mathbb Q$.
3. Covariance for dense choices of frames and tests.
4. Adjacent exchange on dense collections within the compact spacelike support conditions.
5. Vanishing on dense collections of compact momentum tests vanishing near every point of the conserved cone.
6. A diagonal cluster limit for each finite list of selected normalized real bumps. Translate by $n e$ with $e=(1,0,0,0)$ in the time-last convention and $n\in\mathbb N$. The limit is the squared modulus of the corresponding vacuum expectation.

The separately chosen subspaces in steps 4 and 5 preserve the required support constraints. [CountableSchwartz](TensorWightman/CountableSchwartz.lean) proves second countability and supplies the dense choices. [CountablePositive](TensorWightman/CountablePositive.lean) and [CountableSymmetry](TensorWightman/CountableSymmetry.lean) pass to arbitrary tests by continuity. [CountableCluster](TensorWightman/CountableCluster.lean) recovers the two-block cluster property along every spacelike ray. The proof uses the other axioms. A diagonal limit along one sequence would not suffice for general functions.

[`Testing.admissible_iff`](TensorWightman/CountableAxioms.lean) is a logical equivalence. `Testing.operator_iff` and `Testing.packet_iff` combine it with the operator reconstruction. The dense families use classical choice. Countability here does not give a decision procedure or a uniform numerical error estimate.

## A positive gap without a separate cluster assumption

The hypothesis `Kinematics D` consists of normalization, positivity, covariance, locality and spectrum. For a list $\ell$ of component bump smearings, write $W(\ell)$ for its vacuum value. Let $f$ be a compactly supported Schwartz function of momentum with $\operatorname{supp}f\subset\{p^0<b\}$. The additional [isolation test](TensorWightman/GapCriterion.lean) is

$$
 D(\operatorname{cutoff}(\ell,\ell,f)) = f(0)|W(\ell)|^2 .
$$

Here [`cutoff`](TensorWightman/FrequencyCutoff.lean) is a fixed joint packet constructed from the list and the test. The equation separates the vacuum contribution, including at zero energy. It constrains the connected translation coefficient below $b$. For $b>0$, `gapped_iff` proves that the first five axioms and these equations are equivalent to the existence of a representing model with no nonzero momentum of invariant mass below $b$. In particular the cluster property follows.

[`WeakLimit A L D`](TensorWightman/WeakLimit.lean) means convergence on each fixed joint test along a filter $L$. For a nonbottom filter, if a weak limit is supplied and a common bound $b>0$ holds eventually, `WeakLimit.reconstruction` recovers the six Wightman conditions and the same bound in **every** representing model. This proof passes fixed-test equations to the limit. It requires neither convergence of Hilbert spaces nor a uniform rate of clustering. `WeakLimit.exclusion` also passes an arbitrary open spectral exclusion to a representing limit when such a representation is supplied.

## Existence of a tempered limit

Write $D_k$ for the input sequence. `ProductBounds` has the order of quantifiers

$$
 \forall n,\mathbf i,f_1,\ldots,f_n\quad \exists C\quad
 \forall k,\qquad |D_{k,\mathbf i}(f_1\otimes\cdots\otimes f_n)|\le C.
$$

The bound may depend on all tests, the order and the labels. [ProductBounds](TensorWightman/ProductBounds.lean) promotes this to boundedness on each joint test by collecting the sequence into a Banach-valued functional and using the tensor product construction. [UniformSchwartz](TensorWightman/UniformSchwartz.lean) gives a common continuous seminorm for each tuple. [SchwartzLimits](TensorWightman/SchwartzLimits.lean) uses closedness of convergent sequences in the sup norm. Consequently convergence on all products supplies both boundedness and a unique continuous limit on joint tests. This step excludes a merely algebraic limit on finite products.

For Wightman families it suffices to assume [`DiagonalBounds`](TensorWightman/GappedLimits.lean),

$$
  \forall \ell\quad\exists C_\ell\quad\forall k,\qquad
  \operatorname{Re}W_k(\ell^*\ell)\le C_\ell .
$$

Vacuum Cauchy–Schwarz implies `ProductBounds`. With countably many species the diagonal selection in [Compactness](TensorWightman/Compactness.lean) extracts one strictly increasing subsequence for the entire hierarchy. For a common $b>0$, `gapped_subsequence` constructs a Wightman limit with the same bound.

The vacuum-only model satisfies the spectral exclusion for every $b$. To prevent collapse to this case, `gapped_nontrivial` assumes a fixed list $\ell$ and a constant $c>0$ with

$$
  \left|W_k(\ell^*\ell)-|W_k(\ell)|^2\right|\ge c
$$

eventually. The conclusion includes a local excitation in every nonempty open real region. [`WeakLimit.identity`](TensorWightman/GappedLimits.lean) passes a fixed compact local polynomial relation to a Wightman limit if its vacuum square norms tend to zero.

## Uniqueness from local observations

For an arbitrary set of species a convergent **subsequence** need not be available. [Ultralimits](TensorWightman/Ultralimits.lean) uses a common ultrafilter for all tuples and tests. The uniform seminorm bounds make each pointwise limit a tempered functional. If all finer ultrafilters give the same values on some set of orders, the original family converges weakly at those orders. No choice of one subsequence from uncountably many separate extractions is needed.

For sequences with `Kinematics` and `ProductBounds` at all orders the following assertions are equivalent.

* There is a weak limit on all joint tests. It is unique and has the five kinematic properties.
* Each ordered component tuple has a nonempty open set of real configurations and a minimum scale index such that the [selected product bumps](TensorWightman/LocalSamples.lean) there all have limits.
* For each tuple the rational sample values in the chosen positive-time window all have limits.

[local_limits_iff and local_iff_windows](TensorWightman/LocalLimits.lean) prove the assertions by uniqueness of the kinematic limits. For Wightman inputs and `DiagonalBounds`, [local_iff_rows](TensorWightman/LocalLimits.lean) uses the vacuum row of the Gram matrix instead. [full_gram_convergence_iff](TensorWightman/GramLimits.lean) compares the whole Gram matrix to a specified Wightman target. These arguments have no common lower mass bound.

## A finite range of orders

Let $E_A(s,t)$ be the reflected entry for two rational samples. A relation $R$ selects allowed pairs of degrees. Assume that $R$ covers every total order through $N$ and uses no larger total order. [EntryLimit and EntryLimits](TensorWightman/ReflectedLimits.lean) distinguish convergence to the entries of a specified target from existence of limits of the selected entries. Each entry is the evaluation on a fixed joint test times a fixed nonzero scalar.

1. **Specified target.** Assume product bounds through $N$, common translation invariance and forward conserved support through $N$ for the target and eventually for the inputs. On any nontrivial filter, [spectral_entry_iff](TensorWightman/TruncatedRecovery.lean) equates entry convergence to that target with weak convergence through $N$. Positivity, covariance under boosts, locality and a Hilbert space play no role in this implication.
2. **Unspecified target.** Under the same input conditions, `EntryLimits.recover` constructs a weak limit through $N$. Setting unused slots to zero makes it unique. The proof extracts a bounded ultralimit, then uses [one-cut identification](FINITE.md) to show that the full filter converges to it. If the inputs satisfy the truncated laws eventually, [weak closure of those laws](TensorWightman/TruncatedLimits.lean) proves them for the limit.
3. **Diagonal criterion.** At $N=2d$, assume each input has the finite laws. [truncated_bounds_iff](TensorWightman/TruncatedBounds.lean) reduces all required product bounds to upper bounds on $\operatorname{Re} W(w^*w)$ for each fixed word of length at most $d$. For a sequence [balanced_recovery_iff](TensorWightman/TruncatedRecovery.lean) makes these bounds and the existence of limits on the balanced entries necessary and sufficient for weak convergence through $2d$. Necessity uses boundedness of a convergent sequence. An arbitrary convergent net need not be bounded on its entire index set.
4. **Full theories.** For a Wightman sequence and a Wightman target, [weak_through_iff](TensorWightman/FiniteConvergence.lean) says

$$
 A_k\rightharpoonup D\text{ through }2d
 \quad\Longleftrightarrow\quad
 \text{diagonal bounds through }d
 \ \text{and}\ G_{A_k}(s,t)\to G_D(s,t)\quad(\deg s,\deg t\le d).
$$

With diagonal bounds at **all** orders, [gram_completion_of_bounds](TensorWightman/GramCompactness.lean) constructs a full kinematic extension of limits of those entries for a Wightman sequence. Only its first $2d$ orders are determined. The older [gram_completion](TensorWightman/GramLimits.lean) gives a Wightman extension under additional common-gap and countability assumptions. A finite truncation supplied without higher-order controls has no general extension theorem here.

## Growing truncations and the cluster test

[Growing](TensorWightman/GrowingOrders.lean) means that for each fixed $N$ the approximations eventually satisfy the truncated laws through $N$. At any one stage higher orders can still be arbitrary. For a sequence, [growing_sequence_iff](TensorWightman/GrowingOrders.lean) equates existence of a unique kinematic weak limit to the conjunction of

* the diagonal word bounds at every degree, and
* convergence of every rational reflected entry with degrees $n\le m\le n+1$.

For a general nontrivial filter it suffices to assume `DiagonalTail` at each $d$. A single set in the filter must work for all words of length at most $d$. The set can depend on $d$ and the bound can depend on the word. [growing_iff](TensorWightman/GrowingOrders.lean) gives the same equivalence with this tail bound fixed.

To recover a Wightman system consider two selected packets $a,b$ for a common label tuple, coming from two rational nodes in its window. Write $e$ for the spatial unit axis and define

$$
 \Delta_{j,k}(a,b)=
 D_j(a^*\tau_{k e} b)-\overline{D_j(a)}D_j(b).
$$

[FrequentCluster](TensorWightman/GrowingCluster.lean) requires for each such pair and every $\varepsilon>0$,

$$
 \text{for all sufficiently large }k,\quad
 \text{frequently in }j,\quad |\Delta_{j,k}(a,b)|<\varepsilon .
$$

For a sequence, “frequently” means at arbitrarily late indices. The choice of indices can depend on $k$. This is an ordered condition on two limits. In the presence of weak convergence, passing first to the limit at fixed $k$ identifies it with the window cluster test of the limit. [window_cluster_iff](TensorWightman/WindowCluster.lean) then gives full clustering under the other laws. [growing_wightman_iff and Growing.reconstruction](TensorWightman/GrowingCluster.lean) establish the criterion and construct the operator realization.

The [finite measurement theorem](FINITE.md) gives a separate error estimate with an a priori diagonal envelope. Neither form of convergence supplies a rate of clustering, a numerical sampling scheme or convergence of unbounded fields on a fixed Hilbert space.
