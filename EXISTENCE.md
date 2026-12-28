# Existence from finite scalar constraints

Suppose the data consist of complex numbers at rational reflected configurations. A table of numbers does not come with a distribution, a Hilbert space or a candidate analytic continuation. When can a tensor Wightman theory realize the table? [ReadingConstraints](TensorWightman/ReadingConstraints.lean) answers this question by a family of finite feasibility tests. The tests encode the Wightman laws. Deducing their feasibility from Euclidean axioms is a further problem.

See [the checked examples](examples/Existence.lean). Names below are in `TensorWightman.QFT.Constraints` or `TensorWightman.QFT.ComponentData.FiniteTests`.

## A criterion for raw readings

Fix one nonempty open window in the ordered positive-time chamber for each component tuple. For each total order $n$, read the reflected pairs of degrees $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$. Use all components and all rational points in their windows. Call this choice `Staircase`. The readings include the tensor phases described in [FINITE.md](FINITE.md). Let $g$ assign arbitrary complex values to these pairs.

For a countable set of species, `balanced_origin` says

```lean
RationalChecks (Exact g) ↔ ∃! D : Kernels r, WightmanAxioms D ∧ reading D = g
```

No gap hypothesis enters this statement. A successful test gives the following consequences.

* `continuation` constructs holomorphic functions on all difference tubes, satisfying the [analytic axioms](TUBES.md). Any other holomorphic interpolant on these tubes agrees with the constructed functions. The competing interpolant needs no growth estimates.
* `reconstruction` constructs a cyclic system with a domain invariant under joint packets. Any other realization of the readings admits a unique unitary intertwiner with the specified vacuum and field action.
* `compatible_disks` allows separate closed error disks about the readings. This gives existence of a compatible hierarchy. The uniqueness statements require exact data and coverage of all orders.

The last three statements use `Consistent`, the version for arbitrary sets of species. Other sets of degree pairs also work for uniqueness if they cover every order. Below a fixed order the [finite identification theorem](FINITE.md) only compares the corresponding part of two admissible hierarchies.

## What goes into a trial?

An atom $p=(\mathbf i,f)$ specifies a tuple of component labels and a joint Schwartz test. The unknown $z_p$ represents the value of a distribution on that test. A [scalar clause](TensorWightman/ScalarConstraints.lean) is one of

$$
 E=0,\qquad E\in[0,\infty),\qquad |E|\le r,
$$

where $E$ is a polynomial in finitely many $z_p$ and $\overline{z_p}$ with complex constants. The errors are respectively $|E|$, $\max(-\operatorname{Re}E,|\operatorname{Im}E|)$ and $|E|-r$. A clause holds when its error is nonpositive. For example, an exact reading requires a particular linear expression to equal the prescribed number.

Choose two sets of bounds **before** varying the trials.

1. For each tuple $\mathbf i$, a [budget](TensorWightman/PacketConstraints.lean) consists of an integer weight $m\ge0$ and finitely many Schwartz seminorms. Write $B_{\mathbf i}(f)$ for $m$ times their maximum, with value zero for the empty family. Every family of tempered component functionals has some such envelope. The choice may depend on the tuple.
2. A [cluster schedule](TensorWightman/ClusterConstraints.lean) specifies $K(w,k)\in\mathbb N$ for each selected word of compact bumps and each accuracy index $k$. For every integer $j\ge K(w,k)$ impose

$$
 \big|z_{w^*\tau_{j e}w}-\overline{z_w}z_w\big|\le \frac{1}{k+1}.
$$

Here a word stands for its product test and $e$ is a fixed spatial unit vector. The schedule may vary with the word and the accuracy. A new schedule for each finite problem would lose the tail condition.

Add the following clauses to the data $P$.

* [Kinematic laws](TensorWightman/KinematicConstraints.lean) impose normalization, positivity of finite quadratic forms, frame covariance, adjacent commutativity at spacelike separation and forward spectral support. The proof uses dense test families and Gaussian rational coefficients for the forms.
* [Compatibility on dense sets](TensorWightman/CountableConstraints.lean) enforces continuity and linearity. For a fixed tuple let $f_a$ run through a dense sequence and put $u_a=z_{(\mathbf i,f_a)}$. Bound each of $u_a-u_b$, $u_a-u_b-u_c$ and $u_a-q u_b$ by $B_{\mathbf i}$ of the corresponding difference of tests, for $q\in\mathbb Q+i\mathbb Q$. For every atom used in a law or an observation also require $|z_{(\mathbf i,f)}-u_a|\le B_{\mathbf i}(f-f_a)$ for every $a$.
* Include all cluster clauses at the chosen schedule.

For **every** finite subfamily $s$ of the resulting clauses and **every** $\varepsilon>0$, assign complex values only to the finitely many atoms occurring in $s$. Require $|z_p|\le B_{\mathbf i}(f)$ and every error in $s$ strictly smaller than $\varepsilon$. No agreement between trials is required.

Existence of an envelope and schedule for which all these problems are feasible is `Consistent P`. [consistent_iff and consistent_system_iff](TensorWightman/ClusterConstraints.lean) prove equivalence to a Wightman hierarchy and to an operator system satisfying $P$, respectively. The data $P$ can be any family of scalar clauses.

## Why there is a simultaneous solution

[Feasible.realize](TensorWightman/ScalarConstraints.lean) works in the product of the closed disks for the atoms. Extend an assignment by zero on unused atoms. Take a limit along an ultrafilter refining inclusion of finite requests and decreasing tolerance. Every clause depends continuously on finitely many coordinates, hence holds in the limit.

[Coherent.extend](TensorWightman/DenseConstraints.lean) extends the dense values to a continuous linear functional at each tuple. The difference inequality gives Cauchy convergence independent of the approximating sequence. The two further inequalities give addition and scalar multiplication by taking limits, using density of the Gaussian rationals. The comparison inequalities recover the assigned values of every atom used by the clauses. The kinematic laws and the scheduled cluster bounds now give all six distribution axioms. Conversely, a Wightman hierarchy provides exact values, budgets by continuity, and a schedule by clustering.

## The countable version

For countably many species, any countable family $P$ yields only countably many clauses at fixed bounds. Exhaust them by an increasing sequence $s_k$ of finite sets. A [rational trial](TensorWightman/RationalTrials.lean) at step $k$ only uses Gaussian rational unknowns. It requires

$$
 |z_p|<B_{\mathbf i}(f)+\frac{1}{k+1},\qquad
 \operatorname{error}(c)<\frac{1}{k+1}\quad(c\in s_k).
$$

The slack in the first inequality permits rational approximation even at a disk boundary. The reverse implication recovers exact bounds in the limit. [rational_checks_iff](TensorWightman/FiniteExistence.lean) proves this version equivalent to `Consistent P`. Exact and noisy sample clauses are countable in this case.

Even for arbitrary $P$, [countable_reduction](TensorWightman/CountableReduction.lean) gives a countable $Q\subseteq P$ with the same solutions **among all tempered hierarchies**. The construction records a budget in a discrete coordinate for each tuple and records the values on dense tests. This augmented space is second countable. Near a point the budget of a given tuple is fixed, so approximation by a dense test gives continuity of evaluation at every packet. Violating a clause is open. Cover the union of violations by countably many of these open sets and forget the budgets. The chosen $Q$ works for all budgets. `rational_system_iff` applies the previous argument to $Q$.

## Limits of the conclusion

For fixed bounds, failure admits a finite obstruction with a positive tolerance by [finite_failure](TensorWightman/FiniteExistence.lean). The example file gives the incompatible observation that the vacuum assigns zero to the empty product. Failure for every choice of bounds need not have a single common obstruction.

The theorem is nonconstructive. The enumeration, budgets and schedule need not be computable. Packet tests and constants in a trial may be arbitrary, even in the rational version. No finite trial certifies solvability of the infinite problem by itself.

If a positive mass bound $b$ is part of the requested conclusion, `rational_gap_iff` gives a separate equivalence using connected low-energy cutoff identities in place of the cluster schedule. This version imposes the gap through those identities. For applications deriving a gap from other observations, use the general criterion with clustering and prove the gap separately.
