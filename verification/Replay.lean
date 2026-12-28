import Lean
import Lean.Replay

/-!
Recheck all safe declarations without preloading any tensor module.
The source list comes from verification/verify.py. The trusted base is
the pinned Lean toolchain and the imported Mathlib environment.
-/
open Lean

def endpoints : List Name := [
  `TensorWightman.QFT.Species.diagonal_test,
  `TensorWightman.QFT.Species.diagonal_select,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.translation_labels,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.translates_one,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.one_field_null,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.one_field_window,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.sample_null,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.local_detector,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.local_control,
  `TensorWightman.QFT.Species.pullback,
  `TensorWightman.QFT.Species.read_select,
  `TensorWightman.QFT.Species.FiniteSelections.positivity,
  `TensorWightman.QFT.Species.finite_iff,
  `TensorWightman.QFT.Species.coefficient_select,
  `TensorWightman.QFT.Species.subsystem_zero,
  `TensorWightman.QFT.Species.null_iff,
  `TensorWightman.QFT.WickOverlap.Agree.eq,
  `TensorWightman.QFT.WickOverlap.Extends.unique,
  `TensorWightman.QFT.WickOverlap.Extends.axioms,
  `TensorWightman.QFT.WickOverlap.assemble,
  `TensorWightman.QFT.WickOverlap.criterion,
  `TensorWightman.QFT.WickOverlap.Extends.spectrum,
  `TensorWightman.QFT.OneFieldSpectrum.commute,
  `TensorWightman.QFT.OneFieldSpectrum.Translates.project,
  `TensorWightman.QFT.OneFieldSpectrum.Translates.null_iff,
  `TensorWightman.QFT.OneFieldSpectrum.Translates.diagonal,
  `TensorWightman.QFT.OneFieldSpectrum.Translates.dominates,
  `TensorWightman.QFT.OneFieldSpectrum.Translates.center,
  `TensorWightman.QFT.OneFieldSpectrum.centered_below,
  `TensorWightman.QFT.OneFieldSpectrum.Translates.orbit,
  `TensorWightman.QFT.FixedShape.factor,
  `TensorWightman.QFT.FixedShape.determine,
  `TensorWightman.QFT.FixedShape.of_suffix,
  `TensorWightman.QFT.FixedShape.Rules.letter,
  `TensorWightman.QFT.FixedShape.Rules.windows,
  `TensorWightman.QFT.FixedShape.compare,
  `TensorWightman.QFT.FixedShape.of_spectrum,
  `TensorWightman.QFT.FixedShape.total,
  `TensorWightman.QFT.FixedShape.local_fit,
  `TensorWightman.QFT.FixedShape.local_family,
  `TensorWightman.QFT.FixedShape.local_total,
  `TensorWightman.QFT.FixedShape.product_countable,
  `TensorWightman.QFT.FixedShape.fixed_arity,
  `TensorWightman.QFT.FixedShape.complete,
  `TensorWightman.QFT.FixedShape.unitary,
  `TensorWightman.QFT.FixedShape.simple,
  `TensorWightman.QFT.FixedShape.clustering,
  `TensorWightman.QFT.TimeSections.drop_volume,
  `TensorWightman.QFT.TimeSections.slice,
  `TensorWightman.QFT.TimeSections.boundary_eq,
  `TensorWightman.QFT.TimeSections.identify,
  `TensorWightman.QFT.TimeSections.chart_wick,
  `TensorWightman.QFT.ReflectionBump.reading,
  `TensorWightman.QFT.ReflectionBump.pair_compat,
  `TensorWightman.QFT.ReflectionBump.continuation,
  `TensorWightman.QFT.ReflectionBump.from_limit,
  `TensorWightman.QFT.ReflectedState.gram,
  `TensorWightman.QFT.ReflectedState.weighted_integrable,
  `TensorWightman.QFT.ReflectedState.perpendicular,
  `TensorWightman.QFT.ReflectedState.identity,
  `TensorWightman.QFT.ReflectedState.nonzero,
  `TensorWightman.QFT.OneFieldTests.point_iff,
  `TensorWightman.QFT.OneFieldTests.separate,
  `TensorWightman.QFT.OneFieldTests.complex_of_zero,
  `TensorWightman.QFT.OneFieldTests.test_iff,
  `TensorWightman.QFT.OneFieldTests.all_iff,
  `TensorWightman.QFT.OneFieldTests.wave_iff,
  `TensorWightman.QFT.FixedTails.on_filter,
  `TensorWightman.QFT.FixedTails.ultra,
  `TensorWightman.QFT.FixedTails.ultra_of_le,
  `TensorWightman.QFT.FixedTails.determination,
  `TensorWightman.QFT.FixedTails.reconstruction,
  `TensorWightman.QFT.FixedTails.sequence_iff,
  `TensorWightman.QFT.FixedTails.clustered,
  `TensorWightman.QFT.ShapeLimits.unique,
  `TensorWightman.QFT.ShapeLimits.kinematic,
  `TensorWightman.QFT.ShapeLimits.reconstruction,
  `TensorWightman.QFT.SpectralMixture.diagonal,
  `TensorWightman.QFT.SpectralMixture.Family.bound,
  `TensorWightman.QFT.SpectralMixture.Family.continuous,
  `TensorWightman.QFT.SpectralMixture.Family.closed,
  `TensorWightman.QFT.SpectralMixture.Family.all_of_dense,
  `TensorWightman.QFT.SpectralMixture.Family.integral_test,
  `TensorWightman.QFT.SpectralMixture.Family.zero_iff,
  `TensorWightman.QFT.SpectralMixture.Family.zero_iff_ae,
  `TensorWightman.QFT.JointVacuum.pin_continuous,
  `TensorWightman.QFT.JointVacuum.pin_eq,
  `TensorWightman.QFT.JointVacuum.pinned_injective,
  `TensorWightman.QFT.JointVacuum.pinned_limit,
  `TensorWightman.QFT.ComponentData.reference_exists,
  `TensorWightman.QFT.ComponentData.weak_of_fixed,
  `TensorWightman.QFT.ComponentData.fixed_determine,
  `TensorWightman.QFT.ComponentData.FixedLimits.recover,
  `TensorWightman.QFT.ComponentData.fixed_balanced_iff,
  `TensorWightman.QFT.JointVacuum.Distributions.standard_iff_conditions,
  `TensorWightman.QFT.JointVacuum.Distributions.standard_iff_realizable,
  `TensorWightman.QFT.JointVacuum.Distributions.standard_reconstruction,
  `TensorWightman.QFT.JointVacuum.Distributions.zero_slice,
  `TensorWightman.QFT.JointVacuum.Distributions.local_iff,
  `TensorWightman.QFT.JointVacuum.unique_extension,
  `TensorWightman.QFT.JointVacuum.extend_standard,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.unitary_projection,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.unitary_generator,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.uniform_cluster,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.joint_poincare,
  `TensorWightman.QFT.TensorLabels.vector_boost,
  `TensorWightman.QFT.TensorLabels.regular,
  `TensorWightman.QFT.ComponentData.extension_unique,
  `TensorWightman.QFT.ComponentData.Data.axioms_iff,
  `TensorWightman.QFT.ComponentData.Data.word_iff,
  `TensorWightman.QFT.ComponentData.Data.realizable_iff,
  `TensorWightman.QFT.ComponentData.Data.reconstruction,
  `TensorWightman.QFT.ComponentData.Data.recovery,
  `TensorWightman.TensorExample.time_positive,
  `TensorWightman.TensorExample.spatial_positive,
  `TensorWightman.TensorExample.analytic,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.reeh_schlieder,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.separable,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.local_excitation,
  `TensorWightman.QFT.ComponentData.Data.Represents.separable,
  `TensorWightman.QFT.ComponentData.Data.separable,
  `TensorWightman.QFT.Wightman.FieldsOn.core_closable,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.closed_covariance,
  `TensorWightman.QFT.Last.Data.vacuum_projection,
  `TensorWightman.QFT.UnitaryLine.self_adjoint,
  `TensorWightman.QFT.Last.Data.generator_graph,
  `TensorWightman.QFT.Last.Data.self_adjoint,
  `TensorWightman.QFT.Last.Data.generator_covariant,
  `TensorWightman.QFT.Last.Data.domain_iff,
  `TensorWightman.QFT.Last.Data.graph_multiplier,
  `TensorWightman.QFT.Last.Data.norm_squared,
  `TensorWightman.QFT.Last.Data.generator_nonnegative,
  `TensorWightman.QFT.Last.Data.generator_kernel,
  `TensorWightman.QFT.Last.Data.energy_nonnegative,
  `TensorWightman.QFT.Last.Data.ground_space,
  `TensorWightman.QFT.Reconstruction.matrix_iff,
  `TensorWightman.QFT.ComponentData.hermiticity,
  `TensorWightman.QFT.ComponentData.fromWords_axioms,
  `TensorWightman.QFT.ComponentData.fromWords_eq,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.hermitian,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.words,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.joint_recovery,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.separable,
  `TensorWightman.QFT.ComponentData.Represents.unique_unitary,
  `TensorWightman.QFT.ComponentData.realization_iff,
  `TensorWightman.QFT.ComponentData.reconstruction,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.amplitude,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.analytic,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.permutation,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.translation,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.rotation,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.time_reflection,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.spatial_reflection,
  `TensorWightman.QFT.JointVacuum.joint_boundary,
  `TensorWightman.QFT.JointVacuum.germ_injective,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.boundary,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.unitary_of_germs,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.open_determination,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.samples_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.unitary_of_samples,
  `TensorWightman.QFT.ComponentData.expand_spectators,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.projection_iff,
  `TensorWightman.QFT.JointVacuum.Model.Realizes.sampled_projection_iff,
  `TensorWightman.QFT.ComponentData.Represents.projection_iff,
  `TensorWightman.QFT.Last.Data.energy_gap_iff,
  `TensorWightman.QFT.TensorLabels.Multiplet.tests_iff,
  `TensorWightman.QFT.TensorLabels.Multiplet.read,
  `TensorWightman.QFT.OperatorTheory.Symmetry.unique_spectral_measure,
  `TensorWightman.QFT.OperatorTheory.projection,
  `TensorWightman.QFT.OperatorTheory.System.matches_kernels,
  `TensorWightman.QFT.OperatorTheory.realization_iff,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.words,
  `TensorWightman.QFT.OperatorTheory.System.equivalent,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.poincare,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.projection,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.closed_field,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.generator,
  `TensorWightman.QFT.OperatorTheory.reconstruction,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.local_component,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.full_support,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.local_relation,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.local_iff_euclidean,
  `TensorWightman.QFT.OperatorTheory.System.local_iff_unitary,
  `TensorWightman.QFT.OperatorTheory.System.euclidean_iff_unitary,
  `TensorWightman.QFT.EuclideanStates.sample_countable,
  `TensorWightman.QFT.Wightman.System.Generators.rational_total,
  `TensorWightman.QFT.Wightman.Multiplet.rational_total,
  `TensorWightman.QFT.Wightman.Multiplet.os_total,
  `TensorWightman.QFT.EuclideanStates.ReflectionData.comparison,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.os_total,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.os_comparison,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.sampled_comparison,
  `TensorWightman.QFT.Last.Data.heat_add,
  `TensorWightman.QFT.Last.Data.heat_gap_iff,
  `TensorWightman.QFT.Last.Data.norm_gap_iff,
  `TensorWightman.QFT.Wightman.Multiplet.os_shift,
  `TensorWightman.QFT.Wightman.Multiplet.os_time,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.os_time,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.os_shift,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.reflected_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.rayleigh_iff,
  `TensorWightman.QFT.PVM.Family.strong,
  `TensorWightman.QFT.Last.Data.heat_generator,
  `TensorWightman.QFT.Last.Data.heat_domain,
  `TensorWightman.QFT.Last.Data.heat_rate,
  `TensorWightman.QFT.Last.Data.heat_core,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.sampled_graph,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.graph_comparison,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.sampled_derivative,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.energy_reconstruction,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.sampled_ground,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_gap_iff,
  `TensorWightman.QFT.Reconstruction.matrix_countable,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.countable_gap_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.vacuum_row_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_iff,
  `TensorWightman.QFT.OperatorTheory.System.gram_iff_unitary,
  `TensorWightman.QFT.Last.Joint.support_iff,
  `TensorWightman.QFT.Last.Joint.supported_iff,
  `TensorWightman.QFT.Last.Data.mass_gap_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_mass_iff,
  `TensorWightman.QFT.Last.Motion.spectrum_iff,
  `TensorWightman.QFT.OperatorTheory.VacuumAction.self_adjoint,
  `TensorWightman.QFT.OperatorTheory.VacuumAction.spectrum_iff,
  `TensorWightman.QFT.OperatorTheory.VacuumAction.same_generator,
  `TensorWightman.QFT.OperatorTheory.System.strong,
  `TensorWightman.QFT.OperatorTheory.System.continuous_product,
  `TensorWightman.QFT.OperatorTheory.System.separated,
  `TensorWightman.QFT.OperatorTheory.System.joint_product,
  `TensorWightman.QFT.OperatorTheory.System.joint_unique,
  `TensorWightman.QFT.OperatorTheory.System.joint_formal,
  `TensorWightman.QFT.OperatorTheory.System.joint_closable,
  `TensorWightman.QFT.OperatorTheory.System.packet_graph,
  `TensorWightman.QFT.OperatorTheory.System.act_pair,
  `TensorWightman.QFT.OperatorTheory.System.action_closure,
  `TensorWightman.QFT.OperatorTheory.System.act_concat,
  `TensorWightman.QFT.OperatorTheory.System.act_one,
  `TensorWightman.QFT.OperatorTheory.System.Matches.packet_inner,
  `TensorWightman.QFT.OperatorTheory.System.joint_covariance,
  `TensorWightman.QFT.OperatorTheory.System.borchers_invariant,
  `TensorWightman.QFT.OperatorTheory.packet_reconstruction,
  `TensorWightman.QFT.OperatorTheory.System.joint_local,
  `TensorWightman.QFT.OperatorTheory.System.act_local,
  `TensorWightman.QFT.OperatorTheory.System.spacelike_packets,
  `TensorWightman.QFT.OperatorTheory.System.local_total,
  `TensorWightman.QFT.OperatorTheory.System.commutant_separating,
  `TensorWightman.QFT.OperatorTheory.System.joint_separating,
  `TensorWightman.QFT.OperatorTheory.System.Matches.identity_iff,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.packet_domain,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.action,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.closed_joint,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.identity_iff,
  `TensorWightman.QFT.ComponentData.SameThrough.identities,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.local_through,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.samples_through_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_identities,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.local_excitation,
  `TensorWightman.QFT.ComponentData.SameThrough.excitation,
  `TensorWightman.QFT.UnitaryLine.invariant_core,
  `TensorWightman.QFT.OperatorTheory.System.generator_stable,
  `TensorWightman.QFT.OperatorTheory.System.packet_core,
  `TensorWightman.QFT.OperatorTheory.System.polynomial_core,
  `TensorWightman.QFT.OperatorTheory.System.energy_core,
  `TensorWightman.QFT.OperatorTheory.System.commutator,
  `TensorWightman.QFT.OperatorTheory.System.commute,
  `TensorWightman.QFT.OperatorTheory.System.field_commutator,
  `TensorWightman.QFT.OperatorTheory.System.polynomial_stable,
  `TensorWightman.QFT.OperatorTheory.System.region_separating,
  `TensorWightman.QFT.OperatorTheory.System.packet_separating,
  `TensorWightman.QFT.OperatorTheory.System.differentiated_graph,
  `TensorWightman.QFT.OperatorTheory.System.generator_packet,
  `TensorWightman.QFT.Wightman.System.point_compare,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.row_iff,
  `TensorWightman.QFT.TensorLabels.Multiplet.axioms,
  `TensorWightman.QFT.OperatorTheory.System.onPackets_stable,
  `TensorWightman.QFT.OperatorTheory.System.Intertwines.same,
  `TensorWightman.QFT.OperatorTheory.System.Matches.recovery,
  `TensorWightman.QFT.ComponentData.Represents.recovery,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.represents,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.local_gram_iff,
  `TensorWightman.QFT.JointVacuum.bumps_determine,
  `TensorWightman.QFT.JointVacuum.bumps_dense,
  `TensorWightman.QFT.JointVacuum.second_countable,
  `TensorWightman.QFT.JointVacuum.momentum_second_countable,
  `TensorWightman.QFT.JointVacuum.product_continuous,
  `TensorWightman.QFT.Reconstruction.Frame.second_countable,
  `TensorWightman.QFT.JointVacuum.cross_continuous,
  `TensorWightman.QFT.ComponentData.Testing.positive_iff,
  `TensorWightman.QFT.ComponentData.Testing.covariant_iff,
  `TensorWightman.QFT.ComponentData.Testing.local_iff,
  `TensorWightman.QFT.ComponentData.Testing.support_iff,
  `TensorWightman.QFT.ComponentData.Testing.diagonal_of_axioms,
  `TensorWightman.QFT.ComponentData.Testing.axioms_of_diagonal,
  `TensorWightman.QFT.ComponentData.Testing.countable_queries,
  `TensorWightman.QFT.ComponentData.Testing.admissible_iff,
  `TensorWightman.QFT.ComponentData.Testing.operator_iff,
  `TensorWightman.QFT.ComponentData.Testing.packet_iff,
  `TensorWightman.QFT.Last.Data.connected_below,
  `TensorWightman.QFT.Cluster.WordSystem.diagonal_limit,
  `TensorWightman.QFT.ComponentData.cutoff_eval,
  `TensorWightman.QFT.ComponentData.cutoff_connected,
  `TensorWightman.QFT.ComponentData.Kinematics.wightman,
  `TensorWightman.QFT.ComponentData.Represents.isolation_iff,
  `TensorWightman.QFT.ComponentData.gapped_iff,
  `TensorWightman.QFT.ComponentData.WeakLimit.kinematics,
  `TensorWightman.QFT.ComponentData.WeakLimit.isolation,
  `TensorWightman.QFT.ComponentData.WeakLimit.mass_bound,
  `TensorWightman.QFT.ComponentData.WeakLimit.reconstruction,
  `TensorWightman.QFT.ComponentData.WeakLimit.exclusion,
  `TensorWightman.QFT.Schwartz.collect,
  `TensorWightman.QFT.Schwartz.test_bound,
  `TensorWightman.QFT.Lists.tensor_bound,
  `TensorWightman.QFT.Lists.simple_bound,
  `TensorWightman.QFT.JointVacuum.product_bound,
  `TensorWightman.QFT.Schwartz.assemble_limit,
  `TensorWightman.QFT.JointVacuum.limit_of_dense,
  `TensorWightman.QFT.JointVacuum.limit_of_products,
  `TensorWightman.QFT.ComponentData.WeakLimit.unique,
  `TensorWightman.QFT.ComponentData.ProductLimits.exists_limit,
  `TensorWightman.QFT.ComponentData.product_limits_iff,
  `TensorWightman.QFT.ComponentData.ProductBounds.seminorm,
  `TensorWightman.QFT.ComponentData.ProductBounds.limit_of_bumps,
  `TensorWightman.QFT.ComponentData.ProductBounds.compactness,
  `TensorWightman.QFT.ComponentData.DiagonalBounds.products,
  `TensorWightman.QFT.ComponentData.WeakLimit.nontrivial,
  `TensorWightman.QFT.ComponentData.WeakLimit.identity,
  `TensorWightman.QFT.ComponentData.gapped_subsequence,
  `TensorWightman.QFT.ComponentData.gapped_nontrivial,
  `TensorWightman.QFT.ComponentData.gapped_limit,
  `TensorWightman.QFT.ComponentData.ProductBounds.unique_limit,
  `TensorWightman.QFT.ComponentData.Kinematics.windows_determine,
  `TensorWightman.QFT.ComponentData.window_limits_iff,
  `TensorWightman.QFT.ComponentData.vacuum_rows_iff,
  `TensorWightman.QFT.ComponentData.gapped_windows,
  `TensorWightman.QFT.ComponentData.gapped_local_iff,
  `TensorWightman.QFT.ComponentData.gapped_local,
  `TensorWightman.QFT.ComponentData.local_iff_vacuum_rows,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace,
  `TensorWightman.QFT.ComponentData.WeakLimit.laplace_values,
  `TensorWightman.QFT.ComponentData.WeakLimit.gram,
  `TensorWightman.QFT.ComponentData.GramConvergence.subsequence,
  `TensorWightman.QFT.ComponentData.WeakThrough.gram,
  `TensorWightman.QFT.ComponentData.gram_convergence_iff,
  `TensorWightman.QFT.ComponentData.full_gram_convergence_iff,
  `TensorWightman.QFT.ComponentData.gram_completion,
  `TensorWightman.QFT.Modulation.invariant_at_zero,
  `TensorWightman.QFT.JointVacuum.ShiftInvariant.pin,
  `TensorWightman.QFT.JointVacuum.ShiftInvariant.zero_slice,
  `TensorWightman.QFT.JointVacuum.ShiftInvariant.first,
  `TensorWightman.QFT.JointVacuum.ShiftInvariant.anchor,
  `TensorWightman.QFT.JointVacuum.anchored_germ_injective,
  `TensorWightman.QFT.JointVacuum.reflected_injective,
  `TensorWightman.QFT.ComponentData.reflected_laplace,
  `TensorWightman.QFT.ComponentData.reflectionPhase_ne,
  `TensorWightman.QFT.ComponentData.reflectionEntry_eq,
  `TensorWightman.QFT.ComponentData.Kinematics.invariant,
  `TensorWightman.QFT.ComponentData.Kinematics.determine_cut,
  `TensorWightman.QFT.ComponentData.Kinematics.determine_entries,
  `TensorWightman.QFT.ComponentData.Kinematics.rectangle_iff,
  `TensorWightman.QFT.ComponentData.Kinematics.balanced_iff,
  `TensorWightman.QFT.ComponentData.Kinematics.gram_through_iff,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_analytic,
  `TensorWightman.QFT.Schwartz.collect_family,
  `TensorWightman.QFT.JointVacuum.ultralimit,
  `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit,
  `TensorWightman.QFT.ComponentData.ProductBounds.cluster_point,
  `TensorWightman.QFT.ComponentData.ProductBounds.unique_cluster,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.unique,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.entries,
  `TensorWightman.QFT.ComponentData.WeakLimit.reflection,
  `TensorWightman.QFT.ComponentData.EntryLimits.realized,
  `TensorWightman.QFT.ComponentData.EntryLimit.identify,
  `TensorWightman.QFT.ComponentData.EntryLimit.weak,
  `TensorWightman.QFT.ComponentData.entry_limit_iff,
  `TensorWightman.QFT.ComponentData.balanced_limit_iff,
  `TensorWightman.QFT.ComponentData.rectangle_limit_iff,
  `TensorWightman.QFT.ComponentData.EntryLimits.completion,
  `TensorWightman.QFT.ComponentData.entry_limits_iff,
  `TensorWightman.QFT.ComponentData.GramConvergence.identify,
  `TensorWightman.QFT.ComponentData.GramConvergence.weak,
  `TensorWightman.QFT.ComponentData.gram_convergence_iff_of_bounds,
  `TensorWightman.QFT.ComponentData.balanced_gram_iff,
  `TensorWightman.QFT.ComponentData.gram_completion_of_bounds,
  `TensorWightman.QFT.ComponentData.gram_through_of_cluster,
  `TensorWightman.QFT.Cluster.Basic.suffix_boundary,
  `TensorWightman.QFT.ComponentData.Kinematics.suffix,
  `TensorWightman.QFT.ComponentData.Kinematics.local_iff,
  `TensorWightman.QFT.ComponentData.ProductBounds.limit_of_unique,
  `TensorWightman.QFT.ComponentData.local_limits_iff,
  `TensorWightman.QFT.ComponentData.local_iff_windows,
  `TensorWightman.QFT.ComponentData.local_iff_rows,
  `TensorWightman.QFT.ComponentData.Data.pair_bound,
  `TensorWightman.QFT.ComponentData.DiagonalThrough.products,
  `TensorWightman.QFT.ComponentData.diagonal_through_iff,
  `TensorWightman.QFT.ComponentData.DiagonalBounds.products_of_kinematics,
  `TensorWightman.QFT.ComponentData.ProductBounds.diagonal,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.squares,
  `TensorWightman.QFT.JointVacuum.reflected_limit,
  `TensorWightman.QFT.ComponentData.EntryLimit.weak_through,
  `TensorWightman.QFT.ComponentData.finite_entry_iff,
  `TensorWightman.QFT.ComponentData.WeakThrough.bounds,
  `TensorWightman.QFT.ComponentData.finite_gram_iff,
  `TensorWightman.QFT.ComponentData.weak_through_iff,
  `TensorWightman.QFT.Scalar.axioms_iff,
  `TensorWightman.QFT.Scalar.rank_zero_iff,
  `TensorWightman.QFT.Scalar.realization_iff,
  `TensorWightman.QFT.Scalar.Axioms.hermitian,
  `TensorWightman.QFT.Scalar.positive_iff,
  `TensorWightman.QFT.Scalar.matrix_of_positive,
  `TensorWightman.QFT.Scalar.positive_of_matrix,
  `TensorWightman.QFT.Scalar.Axioms.positive_definite,
  `TensorWightman.QFT.Scalar.affine_iff,
  `TensorWightman.QFT.Scalar.Axioms.spatial,
  `TensorWightman.QFT.Scalar.kinematics_of,
  `TensorWightman.QFT.Scalar.of_spatial,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.mixed_limit,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.ordered_limit,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.spatial,
  `TensorWightman.QFT.ComponentData.Kinematics.wightman_of_spatial,
  `TensorWightman.QFT.ComponentData.spatial_iff,
  `TensorWightman.Carriers.OnCompact.pointwise,
  `TensorWightman.Carriers.onCompact_iff_pointwise,
  `TensorWightman.Carriers.OnCompact.flat,
  `TensorWightman.QFT.causal_dense_interior,
  `TensorWightman.QFT.nonspacelike_dense_interior,
  `TensorWightman.QFT.ComponentData.Data.pointwise_iff,
  `TensorWightman.QFT.ComponentData.Kinematics.pointwise_local,
  `TensorWightman.QFT.JointVacuum.coneSupport_iff,
  `TensorWightman.QFT.JointVacuum.swap_iff,
  `TensorWightman.QFT.JointVacuum.reduce_lift,
  `TensorWightman.QFT.JointVacuum.reduce_translate,
  `TensorWightman.QFT.JointVacuum.ShiftInvariant.factor,
  `TensorWightman.QFT.JointVacuum.reduced_unique,
  `TensorWightman.QFT.JointVacuum.shift_iff_reduced,
  `TensorWightman.QFT.JointVacuum.TailSupport.reduced_support,
  `TensorWightman.QFT.JointVacuum.ConeSupport.conserved,
  `TensorWightman.QFT.JointVacuum.ShiftInvariant.conserved_iff,
  `TensorWightman.QFT.JointVacuum.differences_volume,
  `TensorWightman.QFT.JointVacuum.path_volume,
  `TensorWightman.QFT.JointVacuum.path_integrable,
  `TensorWightman.QFT.JointVacuum.reduce_integral,
  `TensorWightman.QFT.Scalar.local_iff,
  `TensorWightman.QFT.Scalar.byDifferences_iff,
  `TensorWightman.QFT.Scalar.reducedSpectrum_iff,
  `TensorWightman.QFT.Scalar.ReducedSpectrum.unique,
  `TensorWightman.QFT.Scalar.distributional_iff,
  `TensorWightman.QFT.Scalar.distributional_components,
  `TensorWightman.QFT.Scalar.distributional_realization,
  `TensorWightman.QFT.Scalar.TimeFirst.chart_volume,
  `TensorWightman.QFT.Scalar.TimeFirst.space_large,
  `TensorWightman.QFT.Scalar.TimeFirst.square_front,
  `TensorWightman.QFT.Scalar.TimeFirst.star_apply,
  `TensorWightman.QFT.Scalar.TimeFirst.tensor_apply,
  `TensorWightman.QFT.Scalar.TimeFirst.conj_tensor_apply,
  `TensorWightman.QFT.Scalar.TimeFirst.partialSums_eq,
  `TensorWightman.QFT.Scalar.TimeFirst.diffReduction_apply,
  `TensorWightman.QFT.Scalar.TimeFirst.toLast_toFirst,
  `TensorWightman.QFT.Scalar.TimeFirst.toFirst_toLast,
  `TensorWightman.QFT.Scalar.TimeFirst.matrix_positive_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.quadratic_eq,
  `TensorWightman.QFT.Scalar.TimeFirst.waveNumber_coords,
  `TensorWightman.QFT.Scalar.TimeFirst.waveNumber_cone,
  `TensorWightman.QFT.Scalar.TimeFirst.transport_fourier,
  `TensorWightman.QFT.Scalar.TimeFirst.transport_inverse,
  `TensorWightman.QFT.Scalar.TimeFirst.orientation_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.metric_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.ProperMatrix.inverse_action,
  `TensorWightman.QFT.Scalar.TimeFirst.matrix_proper,
  `TensorWightman.QFT.Scalar.TimeFirst.matrix_inverse_action,
  `TensorWightman.QFT.Scalar.TimeFirst.spectrum_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.unique,
  `TensorWightman.QFT.Scalar.TimeFirst.translation_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.translations,
  `TensorWightman.QFT.Scalar.TimeFirst.lorentz_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.local_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.cluster_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.distributional_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.components_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.rank_zero_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.realization_iff,
  `TensorWightman.Residual.radial_jet,
  `TensorWightman.Residual.scaled_bound,
  `TensorWightman.Residual.scaled_germ,
  `TensorWightman.Residual.compact_damping,
  `TensorWightman.Residual.seminorm_growth,
  `TensorWightman.Residual.packet_growth_of_bound,
  `TensorWightman.Residual.packet_growth,
  `TensorWightman.QFT.Forward.conserved_support,
  `TensorWightman.QFT.Forward.height_interior,
  `TensorWightman.QFT.Forward.phase_interior,
  `TensorWightman.QFT.Forward.kernel_analytic,
  `TensorWightman.QFT.Forward.kernel_holomorphic,
  `TensorWightman.QFT.Forward.Supported.boundary,
  `TensorWightman.QFT.Forward.Supported.growth,
  `TensorWightman.QFT.Forward.family_growth,
  `TensorWightman.QFT.Forward.compact_margin,
  `TensorWightman.QFT.Forward.Supported.compact_growth,
  `TensorWightman.QFT.Forward.Supported.extension,
  `TensorWightman.QFT.Forward.Supported.agree,
  `TensorWightman.QFT.Forward.absolute_tube,
  `TensorWightman.QFT.Forward.difference_tube,
  `TensorWightman.QFT.Forward.tube_agreement,
  `TensorWightman.QFT.ComponentData.Kinematics.tube,
  `TensorWightman.QFT.ComponentData.Kinematics.tube_growth,
  `TensorWightman.QFT.Scalar.TimeFirst.raw_bundle,
  `TensorWightman.QFT.Scalar.TimeFirst.reducedSupport_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.forwardTube_eq,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.difference_tube,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.analyticity,
  `TensorWightman.QFT.Scalar.TimeFirst.ReducedSupport.analyticity,
  `TensorWightman.QFT.Scalar.TimeFirst.wightman_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.wightman_components_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.wightman_rank_zero_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.wightman_realization_iff,
  `TensorWightman.QFT.Forward.shift_domain,
  `TensorWightman.QFT.Forward.kernel_shift,
  `TensorWightman.QFT.ComponentData.Kinematics.tube_shift,
  `TensorWightman.QFT.Forward.Supported.wick_value,
  `TensorWightman.QFT.Forward.wick_anchored,
  `TensorWightman.QFT.Forward.reflected_mem,
  `TensorWightman.QFT.Forward.reflected_value,
  `TensorWightman.QFT.Forward.reflected_unique,
  `TensorWightman.QFT.ComponentData.sample_mem,
  `TensorWightman.QFT.ComponentData.Kinematics.reflection_kernel,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_kernel,
  `TensorWightman.QFT.Schwartz.moving,
  `TensorWightman.QFT.Schwartz.uniform_tests,
  `TensorWightman.QFT.Schwartz.moving_sequence,
  `TensorWightman.QFT.Forward.directions_convex,
  `TensorWightman.QFT.Forward.domain_convex,
  `TensorWightman.QFT.Forward.Extension.boundary_unique,
  `TensorWightman.QFT.Forward.Extension.germ_unique,
  `TensorWightman.QFT.Forward.probe_continuous,
  `TensorWightman.QFT.Forward.locally_uniform,
  `TensorWightman.QFT.Forward.uniform_compact,
  `TensorWightman.QFT.Forward.Supported.of_limit,
  `TensorWightman.QFT.Forward.weak_of_germ,
  `TensorWightman.QFT.Forward.locally_uniform_iff,
  `TensorWightman.QFT.ComponentData.ProductBoundsThrough.tubes,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.tubes,
  `TensorWightman.QFT.ComponentData.TubeLimitThrough.compact,
  `TensorWightman.QFT.ComponentData.TubeGermsThrough.weak,
  `TensorWightman.QFT.ComponentData.finite_tube_iff,
  `TensorWightman.QFT.ComponentData.finite_germs_iff,
  `TensorWightman.QFT.ComponentData.entry_tube_iff,
  `TensorWightman.QFT.ComponentData.EntryLimits.tube_completion,
  `TensorWightman.QFT.ComponentData.WeakThrough.tubes,
  `TensorWightman.QFT.ComponentData.weak_tube_iff,
  `TensorWightman.QFT.ComponentData.gram_tube_iff,
  `TensorWightman.QFT.Reeh.Hol.zero_boundary,
  `TensorWightman.QFT.Reeh.zero_of_upper_limit,
  `TensorWightman.QFT.Forward.holomorphic_smearing,
  `TensorWightman.QFT.Schwartz.compact_moving_zero,
  `TensorWightman.QFT.zero_of_compact_pairings,
  `TensorWightman.QFT.Forward.smearRay_holomorphic,
  `TensorWightman.QFT.Forward.ZeroTrace.smear_limit,
  `TensorWightman.QFT.Forward.ZeroTrace.slice,
  `TensorWightman.QFT.Forward.zero_of_slice,
  `TensorWightman.QFT.Forward.ZeroTrace.unique,
  `TensorWightman.QFT.Forward.WeakTrace.unique,
  `TensorWightman.QFT.Forward.Trace.unique,
  `TensorWightman.QFT.Forward.Extension.unique,
  `TensorWightman.QFT.Forward.Supported.identify,
  `TensorWightman.QFT.Forward.translate_to_absolute,
  `TensorWightman.QFT.Forward.absolute_value,
  `TensorWightman.QFT.Forward.Extension.continuation,
  `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_absolute,
  `TensorWightman.QFT.Forward.Supported.extension_iff,
  `TensorWightman.QFT.Forward.Supported.representative_iff,
  `TensorWightman.QFT.Forward.extension_limit_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.AnalyticWitness.unique,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.ray_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.witness_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.continued_value,
  `TensorWightman.QFT.Schwartz.weighted_bound,
  `TensorWightman.QFT.Schwartz.polynomial_norm,
  `TensorWightman.QFT.Schwartz.weak_functional,
  `TensorWightman.QFT.Forward.holomorphic_integral,
  `TensorWightman.QFT.Forward.Regular.smear,
  `TensorWightman.QFT.Forward.Regular.derivative,
  `TensorWightman.QFT.BoundaryPowers.Growth.bounded,
  `TensorWightman.QFT.BoundaryPowers.Growth.lipschitz,
  `TensorWightman.QFT.BoundaryPowers.Growth.limits,
  `TensorWightman.QFT.BoundaryPowers.Growth.error,
  `TensorWightman.QFT.Forward.ray_of_estimate,
  `TensorWightman.QFT.Forward.RayBound.boundaries,
  `TensorWightman.QFT.Forward.RayBound.tempered,
  `TensorWightman.QFT.Forward.RayBound.uniform_error,
  `TensorWightman.QFT.Forward.family_height,
  `TensorWightman.QFT.Forward.HeightBounds.ray,
  `TensorWightman.QFT.Forward.HeightBounds.lifts,
  `TensorWightman.QFT.Forward.HeightBound.regular,
  `TensorWightman.QFT.Forward.HeightBounds.bounded,
  `TensorWightman.QFT.Forward.HeightBounds.rates,
  `TensorWightman.QFT.Forward.HeightBounds.increment,
  `TensorWightman.QFT.Forward.HeightBounds.comparison,
  `TensorWightman.QFT.Forward.BoundaryValue.unique,
  `TensorWightman.QFT.Forward.HeightBounds.error,
  `TensorWightman.QFT.Forward.HeightBounds.boundary,
  `TensorWightman.QFT.Forward.HeightBound.tempered,
  `TensorWightman.QFT.Forward.Supported.full_boundary,
  `TensorWightman.QFT.Forward.HeightBounds.seminorm,
  `TensorWightman.QFT.Forward.HeightBounds.control,
  `TensorWightman.QFT.Forward.HeightBounds.simultaneous,
  `TensorWightman.QFT.Forward.uniform_error,
  `TensorWightman.QFT.Forward.estimate_iff,
  `TensorWightman.QFT.Forward.ray_iff,
  `TensorWightman.QFT.Forward.simultaneous,
  `TensorWightman.QFT.ComponentData.TubeBoundsThrough.products,
  `TensorWightman.QFT.ComponentData.tube_bounds_iff,
  `TensorWightman.QFT.ComponentData.ray_bounds_iff,
  `TensorWightman.QFT.ComponentData.diagonal_ray_iff,
  `TensorWightman.QFT.ComponentData.weak_interior_iff,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.simultaneous,
  `TensorWightman.QFT.ComponentData.GramConvergence.simultaneous,
  `TensorWightman.QFT.Tilt.Strict.analytic,
  `TensorWightman.QFT.Tilt.Strict.decay,
  `TensorWightman.QFT.Forward.suffix_translate,
  `TensorWightman.QFT.Forward.Regular.strip,
  `TensorWightman.QFT.Forward.Regular.slide,
  `TensorWightman.QFT.Forward.FarBound.vanish,
  `TensorWightman.QFT.Forward.FarBound.halfspace_support,
  `TensorWightman.QFT.Forward.dual_iff,
  `TensorWightman.QFT.Forward.support_of_halfspaces,
  `TensorWightman.QFT.Forward.Far.supported,
  `TensorWightman.QFT.Forward.Estimate.far,
  `TensorWightman.QFT.Forward.supported_iff,
  `TensorWightman.QFT.Forward.HeightBound.reconstruct,
  `TensorWightman.QFT.Forward.Regular.propagate,
  `TensorWightman.QFT.Forward.FarBound.slice,
  `TensorWightman.QFT.Forward.Far.spectral,
  `TensorWightman.QFT.Forward.represents_iff,
  `TensorWightman.QFT.Forward.RayData.reconstruct,
  `TensorWightman.QFT.Forward.ray_data_iff,
  `TensorWightman.QFT.Forward.RayData.estimate,
  `TensorWightman.QFT.Forward.tails_iff,
  `TensorWightman.QFT.Forward.conserved_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.infinity_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.AnalyticWitness.tails,
  `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.tube,
  `TensorWightman.QFT.Scalar.TimeFirst.spectral_tube_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.reduced_tube_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.tube_axioms_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.tube_rank_zero_iff,
  `TensorWightman.QFT.Scalar.TimeFirst.tube_realization_iff,
  `TensorWightman.QFT.JointVacuum.Conserved.cross_zero,
  `TensorWightman.QFT.JointVacuum.ShiftInvariant.fuse,
  `TensorWightman.QFT.EuclideanStates.Window.determine,
  `TensorWightman.QFT.EuclideanStates.Window.dense,
  `TensorWightman.QFT.EuclideanStates.Window.approximate,
  `TensorWightman.QFT.EuclideanStates.Window.inner_graph,
  `TensorWightman.QFT.EuclideanStates.Window.inner_closed,
  `TensorWightman.QFT.EuclideanStates.Window.single_valued,
  `TensorWightman.QFT.EuclideanStates.Window.complete,
  `TensorWightman.QFT.EuclideanStates.Window.extend,
  `TensorWightman.QFT.ComponentData.CrossSpectrum.extend,
  `TensorWightman.QFT.ComponentData.CrossSpectrum.positive_iff,
  `TensorWightman.QFT.ComponentData.reflection_mixed,
  `TensorWightman.QFT.ComponentData.reflection_positive_iff,
  `TensorWightman.QFT.ComponentData.reflection_through_iff,
  `TensorWightman.QFT.ComponentData.full_reflection_iff,
  `TensorWightman.QFT.ComponentData.CovariantAt.invariant,
  `TensorWightman.QFT.ComponentData.LawsThrough.spectral,
  `TensorWightman.QFT.ComponentData.Kinematics.truncated,
  `TensorWightman.QFT.ComponentData.truncated_iff,
  `TensorWightman.QFT.ComponentData.kinematics_reflection_iff,
  `TensorWightman.QFT.ComponentData.wightman_reflection_iff,
  `TensorWightman.QFT.ComponentData.PositiveOn.pair,
  `TensorWightman.QFT.ComponentData.DiagonalThrough.of_positive,
  `TensorWightman.QFT.ComponentData.truncated_bounds_iff,
  `TensorWightman.QFT.Reconstruction.MatrixPositive.limit,
  `TensorWightman.QFT.ComponentData.ZeroAbove.unique,
  `TensorWightman.QFT.ComponentData.ProductBoundsThrough.ultralimit,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.spectral,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.laws,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.positivity,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.truncated,
  `TensorWightman.QFT.ComponentData.EntryLimit.spectral,
  `TensorWightman.QFT.ComponentData.spectral_entry_iff,
  `TensorWightman.QFT.ComponentData.EntryLimits.recover,
  `TensorWightman.QFT.ComponentData.EntryLimits.truncated,
  `TensorWightman.QFT.ComponentData.EntryLimits.diagonal,
  `TensorWightman.QFT.ComponentData.truncated_limits_iff,
  `TensorWightman.QFT.ComponentData.balanced_recovery_iff,
  `TensorWightman.QFT.EuclideanStates.Window.limit,
  `TensorWightman.QFT.ComponentData.Kinematics.common_move,
  `TensorWightman.QFT.ComponentData.Kinematics.mixed_bound,
  `TensorWightman.QFT.ComponentData.Kinematics.row_support,
  `TensorWightman.QFT.ComponentData.Kinematics.factorizes_pair,
  `TensorWightman.QFT.ComponentData.window_cluster_iff,
  `TensorWightman.QFT.ComponentData.Kinematics.shifted_pair,
  `TensorWightman.QFT.JointVacuum.TailSupport.spatial_value,
  `TensorWightman.QFT.Forward.homogeneous_volume,
  `TensorWightman.QFT.Forward.linear_directions,
  `TensorWightman.QFT.Forward.affine_volume,
  `TensorWightman.QFT.Forward.frame_differentiable,
  `TensorWightman.QFT.Forward.frame_domain,
  `TensorWightman.QFT.Forward.Regular.frame_integrable,
  `TensorWightman.QFT.Forward.Represents.frame_limit,
  `TensorWightman.QFT.Forward.frame_limit,
  `TensorWightman.QFT.Forward.frame_iff,
  `TensorWightman.QFT.AnalyticData.controlled_iff,
  `TensorWightman.QFT.AnalyticData.Represents.unique,
  `TensorWightman.QFT.AnalyticData.regular_iff,
  `TensorWightman.QFT.AnalyticData.canonical_represents,
  `TensorWightman.QFT.AnalyticData.regular_through,
  `TensorWightman.QFT.AnalyticData.Represents.wick_value,
  `TensorWightman.QFT.AnalyticData.Represents.entry_eq,
  `TensorWightman.QFT.AnalyticData.Represents.shifted,
  `TensorWightman.QFT.AnalyticData.Represents.spatial_iff,
  `TensorWightman.QFT.AnalyticData.Represents.normalized_iff,
  `TensorWightman.QFT.AnalyticData.Represents.covariant_iff,
  `TensorWightman.QFT.AnalyticData.Represents.local_iff,
  `TensorWightman.QFT.AnalyticData.Represents.laws_iff,
  `TensorWightman.QFT.AnalyticData.Represents.positive_iff,
  `TensorWightman.QFT.AnalyticData.Represents.kinematics_iff,
  `TensorWightman.QFT.AnalyticData.Represents.wightman_iff,
  `TensorWightman.QFT.AnalyticData.Axioms.boundary,
  `TensorWightman.QFT.AnalyticData.Axioms.change_windows,
  `TensorWightman.QFT.AnalyticData.axioms_iff,
  `TensorWightman.QFT.AnalyticData.of_wightman,
  `TensorWightman.QFT.AnalyticData.realization_iff,
  `TensorWightman.QFT.AnalyticData.Axioms.reconstruction,
  `TensorWightman.QFT.Forward.real_form_unique,
  `TensorWightman.QFT.Forward.wick_span,
  `TensorWightman.QFT.Forward.wick_unique,
  `TensorWightman.QFT.Forward.windows_unique,
  `TensorWightman.QFT.Forward.windows_determine,
  `TensorWightman.QFT.Forward.window_limit,
  `TensorWightman.QFT.Forward.window_limit_iff,
  `TensorWightman.QFT.NormalFamily.derivative_bound,
  `TensorWightman.QFT.NormalFamily.distance_bound,
  `TensorWightman.QFT.NormalFamily.derivative_cauchy,
  `TensorWightman.QFT.NormalFamily.derivative_limit,
  `TensorWightman.QFT.NormalFamily.bounds_of_limit,
  `TensorWightman.QFT.NormalFamily.Bounds.locally_uniform,
  `TensorWightman.QFT.NormalFamily.Bounds.ultralimit,
  `TensorWightman.QFT.NormalFamily.Bounds.vitali,
  `TensorWightman.QFT.NormalFamily.vitali_iff,
  `TensorWightman.QFT.AnalyticData.EqualSamples.determine,
  `TensorWightman.QFT.AnalyticData.AgreeThrough.samples,
  `TensorWightman.QFT.AnalyticData.balanced_iff,
  `TensorWightman.QFT.AnalyticData.Represents.agree_iff,
  `TensorWightman.QFT.AnalyticData.Represents.balanced_iff,
  `TensorWightman.QFT.AnalyticData.InteriorLimit.bounds,
  `TensorWightman.QFT.AnalyticData.InteriorLimit.sample,
  `TensorWightman.QFT.AnalyticData.SampleLimits.recover,
  `TensorWightman.QFT.AnalyticData.balanced_limits_iff,
  `TensorWightman.QFT.AnalyticData.InteriorLimit.derivative,
  `TensorWightman.QFT.AnalyticData.balanced_limit_iff,
  `TensorWightman.QFT.ComponentData.kinematics_iff_truncated,
  `TensorWightman.QFT.ComponentData.DiagonalBounds.tail,
  `TensorWightman.QFT.ComponentData.WeakLimit.growing,
  `TensorWightman.QFT.ComponentData.DiagonalTail.restrict,
  `TensorWightman.QFT.ComponentData.EntryLimits.tail,
  `TensorWightman.QFT.ComponentData.WeakLimit.all_entries,
  `TensorWightman.QFT.ComponentData.EntryLimits.growing,
  `TensorWightman.QFT.ComponentData.growing_iff,
  `TensorWightman.QFT.ComponentData.WeakLimit.diagonal,
  `TensorWightman.QFT.ComponentData.growing_sequence_iff,
  `TensorWightman.QFT.ComponentData.WeakLimit.defect,
  `TensorWightman.QFT.ComponentData.factorizes_iff_defect,
  `TensorWightman.QFT.ComponentData.WeakLimit.cluster_iff,
  `TensorWightman.QFT.ComponentData.growing_wightman_iff,
  `TensorWightman.QFT.ComponentData.Growing.reconstruction,
  `TensorWightman.QFT.AnalyticData.UniformThrough.reconstruct,
  `TensorWightman.QFT.AnalyticData.uniform_through_iff,
  `TensorWightman.QFT.AnalyticData.interior_of_weak,
  `TensorWightman.QFT.AnalyticData.canonical_limit,
  `TensorWightman.QFT.AnalyticData.simultaneous,
  `TensorWightman.QFT.AnalyticData.SampleLimits.weak,
  `TensorWightman.QFT.AnalyticData.Recovery.unique,
  `TensorWightman.QFT.AnalyticData.UniformThrough.recover,
  `TensorWightman.QFT.AnalyticData.Recovery.interior,
  `TensorWightman.QFT.AnalyticData.Recovery.represented,
  `TensorWightman.QFT.AnalyticData.Recovery.simultaneous,
  `TensorWightman.QFT.AnalyticData.weak_recovery_iff,
  `TensorWightman.QFT.AnalyticData.truncate_represents_iff,
  `TensorWightman.QFT.AnalyticData.truncate_regular_iff,
  `TensorWightman.QFT.AnalyticData.Represents.finite_positive_iff,
  `TensorWightman.QFT.AnalyticData.Represents.truncation_iff,
  `TensorWightman.QFT.AnalyticData.truncation_iff,
  `TensorWightman.QFT.AnalyticData.Boundaries.bounds,
  `TensorWightman.QFT.AnalyticData.Boundaries.interior,
  `TensorWightman.QFT.AnalyticData.Stages.boundaries,
  `TensorWightman.QFT.AnalyticData.Stages.growing,
  `TensorWightman.QFT.AnalyticData.SampleLimits.all_orders,
  `TensorWightman.QFT.AnalyticData.Stages.recover,
  `TensorWightman.QFT.AnalyticData.Boundaries.rays,
  `TensorWightman.QFT.AnalyticData.Stages.sequence_iff,
  `TensorWightman.QFT.AnalyticData.spatial_limit_iff,
  `TensorWightman.QFT.AnalyticData.Boundaries.wightman_iff,
  `TensorWightman.QFT.AnalyticData.SystemLimit.samples,
  `TensorWightman.QFT.AnalyticData.SampleLimit.unitary,
  `TensorWightman.QFT.AnalyticData.Stages.reconstruction,
  `TensorWightman.QFT.AnalyticData.Stages.system_iff,
  `TensorWightman.QFT.JointVacuum.reflected_dense,
  `TensorWightman.QFT.JointVacuum.reflected_approximation,
  `TensorWightman.QFT.ComponentData.estimate_lift,
  `TensorWightman.QFT.ComponentData.ProductBoundsThrough.estimate,
  `TensorWightman.QFT.ComponentData.capped_bounds,
  `TensorWightman.QFT.ComponentData.capped_estimate,
  `TensorWightman.QFT.ComponentData.probe_error,
  `TensorWightman.QFT.ComponentData.round_estimate,
  `TensorWightman.QFT.ComponentData.ProductBoundsThrough.reading_bound,
  `TensorWightman.QFT.ComponentData.rational_estimate,
  `TensorWightman.QFT.ComponentData.robust_estimate,
  `TensorWightman.QFT.ComponentData.finite_control,
  `TensorWightman.QFT.ComponentData.finite_control_many,
  `TensorWightman.QFT.ComponentData.FiniteAdherence.net,
  `TensorWightman.QFT.ComponentData.WeakLimitThrough.finite_adherence,
  `TensorWightman.QFT.ComponentData.finite_adherence_iff,
  `TensorWightman.QFT.ComponentData.FiniteAdherence.truncated,
  `TensorWightman.QFT.AnalyticData.short_rays_iff,
  `TensorWightman.QFT.AnalyticData.SampleLimit.weak,
  `TensorWightman.QFT.AnalyticData.SampleLimit.simultaneous,
  `TensorWightman.QFT.AnalyticData.weak_target_iff,
  `TensorWightman.QFT.Constraints.Expr.eval_sum,
  `TensorWightman.QFT.Constraints.Expr.eval_congr,
  `TensorWightman.QFT.Constraints.Expr.continuous,
  `TensorWightman.QFT.Constraints.Clause.zero_iff,
  `TensorWightman.QFT.Constraints.Clause.nonnegative_iff,
  `TensorWightman.QFT.Constraints.Clause.disk_iff,
  `TensorWightman.QFT.Constraints.Clause.continuous,
  `TensorWightman.QFT.Constraints.Clause.congr,
  `TensorWightman.QFT.Constraints.models_union,
  `TensorWightman.QFT.Constraints.Models.feasible,
  `TensorWightman.QFT.Constraints.Feasible.realize,
  `TensorWightman.QFT.Constraints.feasible_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.Budget.nonnegative,
  `TensorWightman.QFT.ComponentData.FiniteTests.Budget.continuous,
  `TensorWightman.QFT.ComponentData.FiniteTests.Budget.exists_bound,
  `TensorWightman.QFT.ComponentData.FiniteTests.envelope,
  `TensorWightman.QFT.ComponentData.FiniteTests.equals_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.linear_eval,
  `TensorWightman.QFT.ComponentData.FiniteTests.bundle,
  `TensorWightman.QFT.ComponentData.FiniteTests.distributions_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.eval_pair,
  `TensorWightman.QFT.ComponentData.FiniteTests.positive_form,
  `TensorWightman.QFT.ComponentData.FiniteTests.frame_form,
  `TensorWightman.QFT.ComponentData.FiniteTests.laws_countable,
  `TensorWightman.QFT.ComponentData.FiniteTests.laws_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.trials_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.Budget.bound_zero,
  `TensorWightman.QFT.ComponentData.FiniteTests.Budget.vanish,
  `TensorWightman.QFT.ComponentData.FiniteTests.Coherent.limit,
  `TensorWightman.QFT.ComponentData.FiniteTests.Coherent.extend,
  `TensorWightman.QFT.Constraints.models_range,
  `TensorWightman.QFT.Constraints.Models.congr,
  `TensorWightman.QFT.ComponentData.FiniteTests.presentation_countable,
  `TensorWightman.QFT.ComponentData.FiniteTests.coherent,
  `TensorWightman.QFT.ComponentData.FiniteTests.Bounded.presentation,
  `TensorWightman.QFT.ComponentData.FiniteTests.dense_trials_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.checks_countable,
  `TensorWightman.QFT.ComponentData.FiniteTests.checks_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.checks_iff_trials,
  `TensorWightman.QFT.ComponentData.FiniteTests.eval_word,
  `TensorWightman.QFT.ComponentData.FiniteTests.tolerance_positive,
  `TensorWightman.QFT.ComponentData.FiniteTests.tolerance_zero,
  `TensorWightman.QFT.ComponentData.FiniteTests.clusters_countable,
  `TensorWightman.QFT.ComponentData.FiniteTests.residual_disk,
  `TensorWightman.QFT.ComponentData.FiniteTests.clusters_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.wightman_checks,
  `TensorWightman.QFT.ComponentData.FiniteTests.consistent_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.consistent_system_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.countable,
  `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.budget_code,
  `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.continuous_record,
  `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.fixed,
  `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.difference,
  `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.continuous_packet,
  `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.violation_open,
  `TensorWightman.QFT.ComponentData.FiniteTests.countable_reduction,
  `TensorWightman.QFT.Constraints.Models.rational,
  `TensorWightman.QFT.Constraints.exhaustion,
  `TensorWightman.QFT.Constraints.rational_iff,
  `TensorWightman.QFT.Constraints.sequence_iff,
  `TensorWightman.QFT.Constraints.finite_failure,
  `TensorWightman.QFT.ComponentData.FiniteTests.radius_nonnegative,
  `TensorWightman.QFT.ComponentData.FiniteTests.rational_checks_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.rational_reduction,
  `TensorWightman.QFT.ComponentData.FiniteTests.rational_system_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.below_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.gapped_checks,
  `TensorWightman.QFT.ComponentData.FiniteTests.gapped_existence,
  `TensorWightman.QFT.ComponentData.FiniteTests.rational_gap_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.eval_observation,
  `TensorWightman.QFT.ComponentData.FiniteTests.disks_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.observations_countable,
  `TensorWightman.QFT.ComponentData.FiniteTests.exact_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.compatible_disks,
  `TensorWightman.QFT.ComponentData.FiniteTests.origin_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.determine,
  `TensorWightman.QFT.ComponentData.FiniteTests.unique,
  `TensorWightman.QFT.ComponentData.FiniteTests.unique_origin,
  `TensorWightman.QFT.ComponentData.FiniteTests.interpolates_iff,
  `TensorWightman.QFT.ComponentData.FiniteTests.analytic_origin,
  `TensorWightman.QFT.ComponentData.FiniteTests.continuation,
  `TensorWightman.QFT.ComponentData.FiniteTests.reconstruction,
  `TensorWightman.QFT.ComponentData.FiniteTests.balanced_origin]

/-- An ordinary import exposes only a module's interface. Replay needs the
original declarations with their proof bodies, including private auxiliaries. -/
def readProject (m : Name) : IO ModuleData := do
  let f ← findOLean m
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
    OLeanLevel.private.adjustFileName f]
  let some (data, _) := parts[2]? | throw <| IO.userError s!"Missing private object for {m}"
  unless parts.size == 3 && data.isModule do
    throw <| IO.userError s!"Incomplete module data for {m}"
  return data

structure Dependencies where
  visited : Std.HashSet Name := {}
  axioms : Std.HashSet Name := {}

/-- Traverse the actual types and values in the replayed kernel environment.
For a proof-path check we can stop at the initial environment as none of
its declarations can refer back to a fresh project declaration. The global
axiom pass always traverses the entire dependency graph. -/
def dependencies (env : Kernel.Environment) (roots : Array Name)
    (stopAt : Option Kernel.Environment := none) : IO Dependencies := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some base := stopAt then
      if (base.find? n).isSome then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if ci matches .axiomInfo _ then axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  return ⟨seen, axioms⟩

structure AuditContext where
  kernel : Kernel.Environment
  base : Option Kernel.Environment

def audit (env : AuditContext) (target : Name) (required : List Name)
    (excluded : List Name := []) : IO Unit := do
  let deps ← dependencies env.kernel #[target] env.base
  for n in required do
    unless deps.visited.contains n do throw <| IO.userError s!"Missing dependency {n} of {target}"
  for n in excluded do
    if deps.visited.contains n then throw <| IO.userError s!"Unexpected dependency {n} of {target}"

def auditReconstruction (checked : AuditContext) : IO Unit := do
  audit checked `TensorWightman.QFT.ComponentData.Data.reconstruction [
    `TensorWightman.QFT.ComponentData.Data.word_iff,
    `TensorWightman.QFT.ComponentData.Data.positive_lifted,
    `TensorWightman.QFT.ComponentData.Data.extended_cluster,
    `TensorWightman.QFT.TensorLabels.regular,
    `TensorWightman.QFT.Reconstruction.Cyclic.strong_poincare,
    `TensorWightman.QFT.JointVacuum.Model.Realizes.unique_intertwiner]
  audit checked `TensorWightman.QFT.ComponentData.reconstruction [
    `TensorWightman.QFT.ComponentData.Data.word_iff,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.joint_recovery,
    `TensorWightman.QFT.ComponentData.Represents.unique_unitary,
    `TensorWightman.QFT.ComponentData.Represents.strongly_continuous]
  audit checked `TensorWightman.QFT.OperatorTheory.realization_iff [
    `TensorWightman.QFT.OperatorTheory.System.Matches.axioms,
    `TensorWightman.QFT.ComponentData.Represents.axioms,
    `TensorWightman.QFT.OperatorTheory.onCore_matches]
  audit checked `TensorWightman.QFT.OperatorTheory.packet_reconstruction [
    `TensorWightman.QFT.OperatorTheory.System.onPackets_matches,
    `TensorWightman.QFT.OperatorTheory.System.onPackets_stable,
    `TensorWightman.QFT.OperatorTheory.System.Matches.uniqueness,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.joint_recovery]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.samples_iff [
    `TensorWightman.QFT.JointVacuum.joint_boundary]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.energy_reconstruction [
    `TensorWightman.QFT.ComponentData.WightmanAxioms.sampled_graph,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.graph_comparison,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.column_converges,
    `TensorWightman.QFT.Last.Data.energy_nonnegative,
    `TensorWightman.QFT.Last.Data.heat_generator]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.countable_gap_iff [
    `TensorWightman.QFT.Reconstruction.matrix_countable,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.local_gram_iff,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.sampled_graph,
    `TensorWightman.QFT.Last.Data.heat_core]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_mass_iff [
    `TensorWightman.QFT.Last.Data.mass_gap_iff,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_gap_iff]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_identities [
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_iff,
    `TensorWightman.QFT.Wightman.System.point_compare,
    `TensorWightman.QFT.OperatorTheory.System.region_separating,
    `TensorWightman.QFT.Reeh.Spectrum.sampled_total]
  audit checked `TensorWightman.QFT.OperatorTheory.VacuumAction.spectrum_iff [
    `TensorWightman.QFT.Last.Motion.spectrum_iff]
  audit checked `TensorWightman.QFT.OperatorTheory.System.packet_core [
    `TensorWightman.QFT.UnitaryLine.invariant_core,
    `TensorWightman.QFT.OperatorTheory.System.borchers_invariant,
    `TensorWightman.QFT.OperatorTheory.System.in_generator]
  audit checked `TensorWightman.QFT.OperatorTheory.System.polynomial_stable [
    `TensorWightman.QFT.OperatorTheory.System.field_commutator,
    `TensorWightman.QFT.OperatorTheory.System.commutator,
    `TensorWightman.QFT.OperatorTheory.System.differentiated_graph]
  audit checked `TensorWightman.QFT.ComponentData.Testing.packet_iff [
    `TensorWightman.QFT.ComponentData.Testing.admissible_iff,
    `TensorWightman.QFT.ComponentData.Testing.positive_iff,
    `TensorWightman.QFT.ComponentData.Testing.axioms_of_diagonal,
    `TensorWightman.QFT.ComponentData.Testing.covariant_iff,
    `TensorWightman.QFT.ComponentData.Testing.support_iff,
    `TensorWightman.QFT.ComponentData.Testing.local_iff,
    `TensorWightman.QFT.Cluster.Determines.checks,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction]
  audit checked `TensorWightman.QFT.ComponentData.gapped_nontrivial [
    `TensorWightman.QFT.ComponentData.ProductBounds.compactness,
    `TensorWightman.QFT.Lists.tensor_bound,
    `TensorWightman.QFT.Schwartz.collect,
    `TensorWightman.QFT.ComponentData.WeakLimit.nontrivial,
    `TensorWightman.QFT.ComponentData.WeakLimit.mass_bound,
    `TensorWightman.QFT.ComponentData.cutoff_eval,
    `TensorWightman.QFT.Cluster.WordSystem.diagonal_limit,
    `TensorWightman.QFT.Last.Data.connected_below,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.local_excitation]
  audit checked `TensorWightman.QFT.ComponentData.gapped_windows [
    `TensorWightman.QFT.ComponentData.Kinematics.windows_determine,
    `TensorWightman.QFT.JointVacuum.joint_boundary,
    `TensorWightman.QFT.ComponentData.gapped_limit,
    `TensorWightman.QFT.ComponentData.WeakLimit.kinematics,
    `TensorWightman.QFT.ComponentData.gapped_iff,
    `TensorWightman.QFT.JointVacuum.limit_of_products]
  audit checked `TensorWightman.QFT.ComponentData.local_iff_vacuum_rows [
    `TensorWightman.QFT.ComponentData.Kinematics.local_iff,
    `TensorWightman.QFT.ComponentData.vacuum_rows_iff,
    `TensorWightman.QFT.ComponentData.ProductBounds.limit_of_unique]
  audit checked `TensorWightman.QFT.ComponentData.gram_completion [
    `TensorWightman.QFT.ComponentData.WeakLimit.gram,
    `TensorWightman.QFT.ComponentData.gram_convergence_iff,
    `TensorWightman.QFT.ComponentData.ProductBounds.compactness,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_iff,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace]
  audit checked `TensorWightman.QFT.ComponentData.full_gram_convergence_iff [
    `TensorWightman.QFT.ComponentData.vacuum_rows_iff,
    `TensorWightman.QFT.ComponentData.Kinematics.windows_determine,
    `TensorWightman.QFT.ComponentData.WeakLimit.gram]
  audit checked `TensorWightman.QFT.JointVacuum.reflected_injective [
    `TensorWightman.QFT.JointVacuum.germ_injective,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant.first,
    `TensorWightman.QFT.Modulation.invariant_at_zero,
    `TensorWightman.QFT.JointVacuum.translate_momentum] [
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.WightmanAxioms]
  audit checked `TensorWightman.QFT.ComponentData.Kinematics.gram_through_iff [
    `TensorWightman.QFT.JointVacuum.reflected_injective,
    `TensorWightman.QFT.ComponentData.reflected_laplace,
    `TensorWightman.QFT.ComponentData.reflectionPhase_ne,
    `TensorWightman.QFT.ComponentData.Kinematics.invariant] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.MassBound]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_analytic [
    `TensorWightman.QFT.ComponentData.Kinematics.gram_through_iff,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace]
  audit checked `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit [
    `TensorWightman.QFT.Schwartz.collect_family,
    `TensorWightman.QFT.JointVacuum.product_bound,
    `TensorWightman.QFT.Lists.tensor_bound]
  audit checked `TensorWightman.QFT.ComponentData.EntryLimits.completion [
    `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit,
    `TensorWightman.QFT.ComponentData.WeakLimit.kinematics,
    `TensorWightman.QFT.ComponentData.Kinematics.determine_entries,
    `TensorWightman.QFT.JointVacuum.reflected_injective] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.ProductBounds.compactness]
  audit checked `TensorWightman.QFT.ComponentData.gram_convergence_iff_of_bounds [
    `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit,
    `TensorWightman.QFT.ComponentData.Kinematics.determine_cut,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace,
    `TensorWightman.QFT.ComponentData.WeakThrough.gram] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.gram_convergence_iff,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_iff,
    `TensorWightman.QFT.ComponentData.ProductBounds.compactness]
  audit checked `TensorWightman.QFT.ComponentData.gram_completion_of_bounds [
    `TensorWightman.QFT.ComponentData.EntryLimits.completion,
    `TensorWightman.QFT.ComponentData.WeakLimitThrough.unique,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.gram_completion,
    `TensorWightman.QFT.ComponentData.ProductBounds.compactness]
  audit checked `TensorWightman.QFT.ComponentData.local_iff_windows [
    `TensorWightman.QFT.ComponentData.Kinematics.local_iff,
    `TensorWightman.QFT.ComponentData.Kinematics.windows_determine,
    `TensorWightman.QFT.Cluster.Basic.suffix_boundary,
    `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.ProductBounds.compactness]
  audit checked `TensorWightman.QFT.ComponentData.weak_through_iff [
    `TensorWightman.QFT.JointVacuum.reflected_limit,
    `TensorWightman.QFT.JointVacuum.ultralimit,
    `TensorWightman.QFT.ComponentData.Data.pair_bound,
    `TensorWightman.QFT.ComponentData.WeakThrough.bounds,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.ProductBounds.ultralimit,
    `TensorWightman.QFT.ComponentData.DiagonalBounds,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_through_iff]

def auditScalar (checked : AuditContext) : IO Unit := do
  audit checked `TensorWightman.QFT.Scalar.realization_iff [
    `TensorWightman.QFT.Scalar.axioms_iff,
    `TensorWightman.QFT.OperatorTheory.realization_iff]
  audit checked `TensorWightman.QFT.Scalar.positive_iff [
    `TensorWightman.QFT.Scalar.matrix_of_positive,
    `TensorWightman.QFT.Scalar.positive_of_matrix,
    `TensorWightman.QFT.Scalar.assembled,
    `TensorWightman.QFT.Scalar.real_quadratic]
  audit checked `TensorWightman.QFT.Scalar.of_spatial [
    `TensorWightman.QFT.ComponentData.Kinematics.wightman_of_spatial]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.spatial [
    `TensorWightman.QFT.ComponentData.WightmanAxioms.ordered_limit,
    `TensorWightman.QFT.JointVacuum.Model.Realizes.uniform_cluster]
  audit checked `TensorWightman.QFT.ComponentData.Kinematics.wightman_of_spatial [
    `TensorWightman.QFT.ComponentData.Testing.axioms_of_diagonal,
    `TensorWightman.QFT.ComponentData.SpatialClusters.steps]
  audit checked `TensorWightman.Carriers.OnCompact.pointwise [
    `TensorWightman.Carriers.OnCompact.flat,
    `TensorWightman.Carriers.FlatOn.near_small,
    `TensorWightman.Carriers.flat_of_zero]
  audit checked `TensorWightman.QFT.JointVacuum.reduce_integral [
    `TensorWightman.QFT.JointVacuum.reduce_tensor,
    `TensorWightman.QFT.JointVacuum.path_phase_sum,
    `TensorWightman.QFT.JointVacuum.differences_volume,
    `TensorWightman.QFT.Tests.tensor_ext]
  audit checked `TensorWightman.QFT.JointVacuum.shift_iff_reduced [
    `TensorWightman.QFT.JointVacuum.ShiftInvariant.pin,
    `TensorWightman.QFT.JointVacuum.reduce_lift,
    `TensorWightman.QFT.JointVacuum.reduce_translate]
  audit checked `TensorWightman.QFT.JointVacuum.swap_iff [
    `TensorWightman.Carriers.OnCompact.pointwise,
    `TensorWightman.QFT.nonspacelike_dense_interior]
  audit checked `TensorWightman.QFT.Scalar.distributional_realization [
    `TensorWightman.QFT.Scalar.distributional_iff,
    `TensorWightman.QFT.Scalar.realization_iff,
    `TensorWightman.QFT.JointVacuum.swap_iff,
    `TensorWightman.QFT.JointVacuum.reduce_integral,
    `TensorWightman.QFT.JointVacuum.coneSupport_iff,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant.conserved_iff,
    `TensorWightman.QFT.Scalar.matrix_of_positive,
    `TensorWightman.QFT.Scalar.Axioms.spatial]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.lorentz_iff [
    `TensorWightman.QFT.Scalar.TimeFirst.orientation_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.metric_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.ProperMatrix.inverse_action,
    `TensorWightman.QFT.Scalar.TimeFirst.matrix_inverse_action]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.spectrum_iff [
    `TensorWightman.QFT.Scalar.TimeFirst.transport_fourier,
    `TensorWightman.QFT.Scalar.TimeFirst.waveNumber_cone,
    `TensorWightman.QFT.JointVacuum.reduce_integral,
    `TensorWightman.QFT.JointVacuum.coneSupport_iff]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.diffReduction_apply [
    `TensorWightman.QFT.JointVacuum.reduce_integral,
    `TensorWightman.QFT.Scalar.TimeFirst.front_volume,
    `TensorWightman.QFT.Scalar.TimeFirst.partialSums_eq]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.realization_iff [
    `TensorWightman.QFT.Scalar.TimeFirst.lorentz_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.cluster_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.local_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.spectrum_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.positive_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.hermitian_iff,
    `TensorWightman.QFT.Scalar.distributional_realization]
  audit checked `TensorWightman.Residual.packet_growth [
    `TensorWightman.Residual.scaled_germ,
    `TensorWightman.Residual.seminorm_growth,
    `TensorWightman.Residual.radial_jet,
    `TensorWightman.Residual.Damped.near,
    `TensorWightman.Carriers.mask_jet]
  audit checked `TensorWightman.QFT.Forward.difference_tube [
    `TensorWightman.QFT.Forward.conserved_support,
    `TensorWightman.QFT.Forward.height_interior,
    `TensorWightman.QFT.Forward.kernel_holomorphic,
    `TensorWightman.QFT.Joint.analytic,
    `TensorWightman.QFT.Forward.Supported.boundary,
    `TensorWightman.QFT.Boundary.weak_limit,
    `TensorWightman.QFT.Forward.Supported.compact_growth,
    `TensorWightman.Residual.packet_growth_of_bound]
  audit checked `TensorWightman.QFT.Forward.family_growth [
    `TensorWightman.QFT.Schwartz.test_bound,
    `TensorWightman.Residual.seminorm_growth]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.ReducedSupport.analyticity [
    `TensorWightman.QFT.Scalar.TimeFirst.reducedSupport_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.analyticity,
    `TensorWightman.QFT.Scalar.TimeFirst.spectrum_iff,
    `TensorWightman.QFT.Forward.difference_tube] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.Scalar.TimeFirst.Axioms,
    `TensorWightman.QFT.Scalar.TimeFirst.WightmanConditions,
    `TensorWightman.QFT.Scalar.positive_iff,
    `TensorWightman.QFT.Scalar.realization_iff]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.wightman_realization_iff [
    `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.analyticity,
    `TensorWightman.QFT.Scalar.TimeFirst.realization_iff]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_kernel [
    `TensorWightman.QFT.ComponentData.WightmanAxioms.reflectionEntry_eq,
    `TensorWightman.QFT.ComponentData.Kinematics.reflection_kernel,
    `TensorWightman.QFT.Forward.reflected_value,
    `TensorWightman.QFT.Forward.wick_anchored,
    `TensorWightman.QFT.Forward.Supported.wick_value,
    `TensorWightman.QFT.Forward.kernel_shift,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant.zero_slice]
  audit checked `TensorWightman.QFT.Forward.reflected_unique [
    `TensorWightman.QFT.Forward.reflected_value,
    `TensorWightman.QFT.JointVacuum.reflected_injective]

def auditBoundary (checked : AuditContext) : IO Unit := do
  audit checked `TensorWightman.QFT.Schwartz.uniform_tests [
    `TensorWightman.QFT.Schwartz.moving,
    `TensorWightman.QFT.Schwartz.test_bound]
  audit checked `TensorWightman.QFT.Forward.weak_of_germ [
    `TensorWightman.QFT.JointVacuum.ultralimit,
    `TensorWightman.QFT.Forward.Supported.of_limit,
    `TensorWightman.QFT.Forward.Extension.germ_unique,
    `TensorWightman.QFT.Forward.Extension.boundary_unique,
    `TensorWightman.QFT.Forward.domain_convex]
  audit checked `TensorWightman.QFT.ComponentData.gram_tube_iff [
    `TensorWightman.QFT.ComponentData.finite_gram_iff,
    `TensorWightman.QFT.ComponentData.finite_tube_iff,
    `TensorWightman.QFT.Forward.weak_of_germ,
    `TensorWightman.QFT.Forward.locally_uniform,
    `TensorWightman.QFT.Forward.probe_continuous,
    `TensorWightman.QFT.Schwartz.uniform_tests]
  audit checked `TensorWightman.QFT.ComponentData.EntryLimits.tube_completion [
    `TensorWightman.QFT.ComponentData.EntryLimits.completion,
    `TensorWightman.QFT.Forward.locally_uniform]
  audit checked `TensorWightman.QFT.Forward.WeakTrace.unique [
    `TensorWightman.QFT.Forward.ZeroTrace.unique,
    `TensorWightman.QFT.Forward.ZeroTrace.slice,
    `TensorWightman.QFT.Forward.zero_of_slice,
    `TensorWightman.QFT.zero_of_compact_pairings,
    `TensorWightman.QFT.Reeh.zero_of_upper_limit,
    `TensorWightman.QFT.Reeh.Hol.zero_boundary,
    `TensorWightman.QFT.Forward.holomorphic_smearing,
    `TensorWightman.QFT.Forward.ZeroTrace.smear_limit,
    `TensorWightman.QFT.Schwartz.compact_moving_zero,
    `TensorWightman.QFT.Schwartz.moving_sequence] [
    `TensorWightman.QFT.Forward.Supported,
    `TensorWightman.QFT.Forward.Extension,
    `TensorWightman.QFT.Forward.kernel,
    `TensorWightman.QFT.Forward.Estimate,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.ProductBounds]
  audit checked `TensorWightman.QFT.Forward.Supported.extension_iff [
    `TensorWightman.QFT.Forward.Trace.unique,
    `TensorWightman.QFT.Forward.Supported.extension,
    `TensorWightman.QFT.Forward.Extension.congr]
  audit checked `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_absolute [
    `TensorWightman.QFT.Forward.translate_to_absolute,
    `TensorWightman.QFT.Forward.absolute_value,
    `TensorWightman.QFT.Forward.Trace.unique,
    `TensorWightman.QFT.Forward.kernel_shift,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_kernel]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.continued_value [
    `TensorWightman.QFT.Scalar.TimeFirst.AnalyticWitness.unique,
    `TensorWightman.QFT.Forward.WeakTrace.unique,
    `TensorWightman.QFT.Scalar.TimeFirst.SpectralCondition.difference_tube,
    `TensorWightman.QFT.Forward.kernel_shift]
  audit checked `TensorWightman.QFT.Forward.extension_limit_iff [
    `TensorWightman.QFT.Forward.Extension.unique,
    `TensorWightman.QFT.Forward.locally_uniform_iff]
  audit checked `TensorWightman.QFT.Forward.Regular.derivative [
    `TensorWightman.QFT.Forward.Regular.smear,
    `TensorWightman.QFT.Forward.holomorphic_integral,
    `TensorWightman.QFT.Forward.rate_at_zero,
    `TensorWightman.QFT.JointVacuum.strong_rate,
    `TensorWightman.QFT.Schwartz.weighted_bound]
  audit checked `TensorWightman.QFT.BoundaryPowers.Growth.limits [
    `TensorWightman.QFT.BoundaryPowers.Growth.lipschitz,
    `TensorWightman.QFT.BoundaryPowers.Growth.bounded,
    `TensorWightman.QFT.BoundaryPowers.OddBound.drop,
    `TensorWightman.QFT.BoundaryPowers.barrier]
  audit checked `TensorWightman.QFT.Forward.HeightBound.tempered [
    `TensorWightman.QFT.Forward.RayBound.tempered,
    `TensorWightman.QFT.Forward.Regular.derivative,
    `TensorWightman.QFT.Schwartz.weak_functional,
    `TensorWightman.QFT.Forward.HeightBounds.boundary,
    `TensorWightman.QFT.Forward.HeightBounds.error,
    `TensorWightman.QFT.Forward.HeightBounds.comparison,
    `TensorWightman.QFT.Forward.HeightBounds.increment,
    `TensorWightman.QFT.Forward.HeightBounds.rates,
    `TensorWightman.QFT.Forward.HeightBounds.bounded,
    `TensorWightman.QFT.Forward.HeightBounds.lifts,
    `TensorWightman.QFT.BoundaryPowers.Growth.limits] [
    `TensorWightman.QFT.Forward.Supported,
    `TensorWightman.QFT.Forward.Extension,
    `TensorWightman.QFT.Forward.kernel,
    `TensorWightman.QFT.Forward.Estimate,
    `TensorWightman.QFT.Forward.Supported.boundary,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.JointVacuum.ultralimit,
    `TensorWightman.QFT.Forward.WeakTrace.unique]
  audit checked `TensorWightman.QFT.Forward.Supported.full_boundary [
    `TensorWightman.QFT.Forward.HeightBounds.error,
    `TensorWightman.QFT.Forward.Supported.boundary,
    `TensorWightman.QFT.Forward.Supported.growth,
    `TensorWightman.QFT.Forward.Estimate.height]
  audit checked `TensorWightman.QFT.Forward.uniform_error [
    `TensorWightman.QFT.Forward.family_growth,
    `TensorWightman.QFT.Forward.HeightBounds.seminorm,
    `TensorWightman.QFT.Schwartz.test_bound,
    `TensorWightman.QFT.Forward.Supported.full_boundary]
  audit checked `TensorWightman.QFT.ComponentData.weak_interior_iff [
    `TensorWightman.QFT.ComponentData.ray_bounds_iff,
    `TensorWightman.QFT.Forward.RayBound.boundaries,
    `TensorWightman.QFT.Forward.Regular.derivative,
    `TensorWightman.QFT.Forward.weak_of_germ,
    `TensorWightman.QFT.Forward.locally_uniform]
  audit checked `TensorWightman.QFT.ComponentData.GramConvergence.simultaneous [
    `TensorWightman.QFT.ComponentData.finite_gram_iff,
    `TensorWightman.QFT.ComponentData.ray_bounds_iff,
    `TensorWightman.QFT.ComponentData.WeakLimitThrough.simultaneous,
    `TensorWightman.QFT.Forward.HeightBounds.simultaneous,
    `TensorWightman.QFT.Forward.HeightBounds.seminorm,
    `TensorWightman.QFT.Schwartz.moving]
  audit checked `TensorWightman.QFT.Forward.FarBound.halfspace_support [
    `TensorWightman.QFT.Forward.FarBound.vanish,
    `TensorWightman.QFT.Forward.Regular.strip,
    `TensorWightman.QFT.Forward.suffix_translate,
    `TensorWightman.QFT.Tilt.Strict.decay,
    `TensorWightman.QFT.Tilt.Strict.analytic] [
    `TensorWightman.QFT.Forward.Supported,
    `TensorWightman.QFT.Forward.Extension,
    `TensorWightman.QFT.Forward.kernel,
    `TensorWightman.QFT.Forward.HeightBound,
    `TensorWightman.QFT.ComponentData.Kinematics]
  audit checked `TensorWightman.QFT.Forward.supported_iff [
    `TensorWightman.QFT.Forward.FarBound.halfspace_support,
    `TensorWightman.QFT.Forward.dual_iff,
    `TensorWightman.QFT.Forward.support_of_halfspaces,
    `TensorWightman.QFT.Forward.Supported.growth,
    `TensorWightman.QFT.Forward.Estimate.far]
  audit checked `TensorWightman.QFT.Forward.HeightBound.reconstruct [
    `TensorWightman.QFT.Forward.HeightBound.tempered,
    `TensorWightman.QFT.Forward.Far.supported,
    `TensorWightman.QFT.Forward.dual_iff,
    `TensorWightman.QFT.Forward.Supported.identify]
  audit checked `TensorWightman.QFT.Forward.RayData.reconstruct [
    `TensorWightman.QFT.Forward.represents_iff,
    `TensorWightman.QFT.Forward.RayBound.tempered,
    `TensorWightman.QFT.Forward.Far.spectral,
    `TensorWightman.QFT.Forward.FarBound.slice,
    `TensorWightman.QFT.Forward.Regular.propagate,
    `TensorWightman.QFT.Forward.FarBound.vanish,
    `TensorWightman.QFT.Forward.WeakTrace.unique,
    `TensorWightman.QFT.Forward.Supported.full_boundary] [
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.JointVacuum.ultralimit,
    `TensorWightman.QFT.Forward.HeightBound.tempered]
  audit checked `TensorWightman.QFT.Forward.RayData.estimate [
    `TensorWightman.QFT.Forward.RayData.reconstruct,
    `TensorWightman.QFT.Forward.family_growth]
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.reduced_tube_iff [
    `TensorWightman.QFT.Scalar.TimeFirst.spectral_tube_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.AnalyticWitness.tails,
    `TensorWightman.QFT.Forward.Far.supported,
    `TensorWightman.QFT.Forward.Supported.tails,
    `TensorWightman.QFT.Forward.full_support,
    `TensorWightman.QFT.Forward.Supported.far,
    `TensorWightman.QFT.JointVacuum.TailSupport.reduced_support]

def auditLimits (checked : AuditContext) : IO Unit := do
  audit checked `TensorWightman.QFT.Scalar.TimeFirst.tube_realization_iff [
    `TensorWightman.QFT.Scalar.TimeFirst.tube_axioms_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.realization_iff,
    `TensorWightman.QFT.Scalar.TimeFirst.spectral_tube_iff]
  audit checked `TensorWightman.QFT.EuclideanStates.Window.extend [
    `TensorWightman.QFT.EuclideanStates.Window.inner_closed,
    `TensorWightman.QFT.EuclideanStates.Window.inner_graph,
    `TensorWightman.QFT.EuclideanStates.Window.single_valued,
    `TensorWightman.QFT.EuclideanStates.Window.complete,
    `TensorWightman.QFT.EuclideanStates.Window.approximate,
    `TensorWightman.QFT.EuclideanStates.Window.dense,
    `TensorWightman.QFT.EuclideanStates.Window.determine,
    `TensorWightman.QFT.JointVacuum.open_injective,
    `TensorWightman.QFT.JointVacuum.Conserved.cross_zero,
    `TensorWightman.QFT.Tests.dense_of_zero]
  audit checked `TensorWightman.QFT.ComponentData.reflection_through_iff [
    `TensorWightman.QFT.ComponentData.reflection_positive_iff,
    `TensorWightman.QFT.ComponentData.reflection_mixed,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant.fuse,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant.zero_slice,
    `TensorWightman.QFT.Wightman.System.stitch_germ,
    `TensorWightman.QFT.ComponentData.CrossSpectrum.positive_iff,
    `TensorWightman.QFT.ComponentData.CrossSpectrum.extend,
    `TensorWightman.QFT.EuclideanStates.Window.extend] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.DiagonalBounds]
  audit checked `TensorWightman.QFT.ComponentData.truncated_iff [
    `TensorWightman.QFT.ComponentData.reflection_through_iff,
    `TensorWightman.QFT.ComponentData.CovariantAt.invariant]
  audit checked `TensorWightman.QFT.ComponentData.wightman_reflection_iff [
    `TensorWightman.QFT.ComponentData.kinematics_reflection_iff,
    `TensorWightman.QFT.ComponentData.full_reflection_iff,
    `TensorWightman.QFT.Reconstruction.matrix_countable]
  audit checked `TensorWightman.QFT.ComponentData.EntryLimits.recover [
    `TensorWightman.QFT.ComponentData.ProductBoundsThrough.ultralimit,
    `TensorWightman.QFT.JointVacuum.ultralimit,
    `TensorWightman.QFT.ComponentData.EntryLimit.spectral,
    `TensorWightman.QFT.JointVacuum.reflected_limit,
    `TensorWightman.QFT.JointVacuum.reflected_injective,
    `TensorWightman.QFT.ComponentData.WeakLimitThrough.spectral] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.DiagonalBounds,
    `TensorWightman.QFT.ComponentData.Truncated,
    `TensorWightman.QFT.ComponentData.LawsThrough,
    `TensorWightman.QFT.ComponentData.PositiveOn]
  audit checked `TensorWightman.QFT.ComponentData.balanced_recovery_iff [
    `TensorWightman.QFT.ComponentData.truncated_limits_iff,
    `TensorWightman.QFT.ComponentData.EntryLimits.diagonal,
    `TensorWightman.QFT.ComponentData.truncated_bounds_iff,
    `TensorWightman.QFT.ComponentData.PositiveOn.pair,
    `TensorWightman.QFT.ComponentData.EntryLimits.truncated,
    `TensorWightman.QFT.ComponentData.EntryLimits.recover,
    `TensorWightman.QFT.ComponentData.WeakLimitThrough.truncated,
    `TensorWightman.QFT.Reconstruction.MatrixPositive.limit] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.WightmanAxioms.gram_laplace,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.DiagonalBounds]
  audit checked `TensorWightman.QFT.ComponentData.window_cluster_iff [
    `TensorWightman.QFT.ComponentData.Kinematics.wightman_of_diagonal_steps,
    `TensorWightman.QFT.ComponentData.Kinematics.factorizes_pair,
    `TensorWightman.QFT.ComponentData.Kinematics.factorizes_right,
    `TensorWightman.QFT.ComponentData.Kinematics.row_support,
    `TensorWightman.QFT.ComponentData.Kinematics.mixed_bound,
    `TensorWightman.QFT.EuclideanStates.Window.limit,
    `TensorWightman.QFT.JointVacuum.ultralimit]
  audit checked `TensorWightman.QFT.Forward.frame_iff [
    `TensorWightman.QFT.Forward.frame_limit,
    `TensorWightman.QFT.Forward.Represents.frame_limit,
    `TensorWightman.QFT.Forward.Regular.frame_integrable,
    `TensorWightman.QFT.Forward.homogeneous_volume,
    `TensorWightman.QFT.Forward.linear_directions,
    `TensorWightman.QFT.Forward.frame_domain,
    `TensorWightman.QFT.Forward.Trace.unique]
  audit checked `TensorWightman.QFT.AnalyticData.regular_iff [
    `TensorWightman.QFT.AnalyticData.controlled_iff,
    `TensorWightman.QFT.Forward.RayData.reconstruct] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.OperatorTheory.System]
  audit checked `TensorWightman.QFT.AnalyticData.Represents.laws_iff [
    `TensorWightman.QFT.AnalyticData.Represents.covariant_iff,
    `TensorWightman.QFT.AnalyticData.Represents.local_iff,
    `TensorWightman.QFT.AnalyticData.Represents.normalized_iff,
    `TensorWightman.QFT.Forward.frame_iff,
    `TensorWightman.QFT.JointVacuum.swap_iff,
    `TensorWightman.QFT.Forward.Supported.conserved]
  audit checked `TensorWightman.QFT.AnalyticData.Axioms.reconstruction [
    `TensorWightman.QFT.AnalyticData.Axioms.boundary,
    `TensorWightman.QFT.AnalyticData.Represents.wightman_iff,
    `TensorWightman.QFT.AnalyticData.regular_iff,
    `TensorWightman.QFT.AnalyticData.Represents.laws_iff,
    `TensorWightman.QFT.AnalyticData.Represents.positive_iff,
    `TensorWightman.QFT.AnalyticData.Represents.spatial_iff,
    `TensorWightman.QFT.AnalyticData.Represents.shifted,
    `TensorWightman.QFT.ComponentData.window_cluster_iff,
    `TensorWightman.QFT.ComponentData.kinematics_reflection_iff,
    `TensorWightman.QFT.ComponentData.full_reflection_iff,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction,
    `TensorWightman.QFT.JointVacuum.TailSupport.spatial_value]
  audit checked `TensorWightman.QFT.Forward.windows_unique [
    `TensorWightman.QFT.Forward.wick_unique,
    `TensorWightman.QFT.Forward.real_form_unique,
    `TensorWightman.QFT.Forward.line_of_real_germ,
    `TensorWightman.QFT.Forward.wick_span] [
    `TensorWightman.QFT.AnalyticData.Regular,
    `TensorWightman.QFT.AnalyticData.Axioms,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant,
    `TensorWightman.QFT.Forward.Supported,
    `TensorWightman.QFT.Forward.RayData,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.ProductBounds]
  audit checked `TensorWightman.QFT.NormalFamily.vitali_iff [
    `TensorWightman.QFT.NormalFamily.Bounds.ultralimit,
    `TensorWightman.QFT.NormalFamily.Bounds.vitali,
    `TensorWightman.QFT.NormalFamily.Bounds.locally_uniform,
    `TensorWightman.QFT.NormalFamily.derivative_limit,
    `TensorWightman.QFT.NormalFamily.derivative_cauchy,
    `TensorWightman.QFT.NormalFamily.distance_bound,
    `TensorWightman.QFT.NormalFamily.derivative_bound]
  audit checked `TensorWightman.QFT.AnalyticData.Represents.balanced_iff [
    `TensorWightman.QFT.AnalyticData.balanced_iff,
    `TensorWightman.QFT.AnalyticData.EqualSamples.determine,
    `TensorWightman.QFT.AnalyticData.Represents.agree_iff,
    `TensorWightman.QFT.Forward.windows_unique,
    `TensorWightman.QFT.Forward.Extension.boundary_unique]
  audit checked `TensorWightman.QFT.AnalyticData.balanced_limit_iff [
    `TensorWightman.QFT.AnalyticData.balanced_limits_iff,
    `TensorWightman.QFT.AnalyticData.SampleLimits.recover,
    `TensorWightman.QFT.AnalyticData.balanced_iff,
    `TensorWightman.QFT.Forward.window_limit_iff,
    `TensorWightman.QFT.NormalFamily.vitali_iff,
    `TensorWightman.QFT.Forward.windows_unique] [
    `TensorWightman.QFT.AnalyticData.Regular,
    `TensorWightman.QFT.AnalyticData.Axioms,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant,
    `TensorWightman.QFT.Forward.Supported,
    `TensorWightman.QFT.Forward.RayData,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.ProductBounds]
  audit checked `TensorWightman.QFT.ComponentData.growing_sequence_iff [
    `TensorWightman.QFT.ComponentData.growing_iff,
    `TensorWightman.QFT.ComponentData.EntryLimits.growing,
    `TensorWightman.QFT.ComponentData.EntryLimits.tail,
    `TensorWightman.QFT.ComponentData.EntryLimits.diagonal,
    `TensorWightman.QFT.ComponentData.DiagonalTail.restrict,
    `TensorWightman.QFT.ComponentData.WeakLimit.growing,
    `TensorWightman.QFT.ComponentData.kinematics_iff_truncated,
    `TensorWightman.QFT.ComponentData.WeakLimitThrough.truncated,
    `TensorWightman.QFT.ComponentData.WeakLimit.diagonal] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.gapped_limit,
    `TensorWightman.QFT.ComponentData.gapped_subsequence,
    `TensorWightman.QFT.ComponentData.WightmanAxioms]
  audit checked `TensorWightman.QFT.ComponentData.Growing.reconstruction [
    `TensorWightman.QFT.ComponentData.growing_wightman_iff,
    `TensorWightman.QFT.ComponentData.EntryLimits.growing,
    `TensorWightman.QFT.ComponentData.window_cluster_iff,
    `TensorWightman.QFT.ComponentData.WeakLimit.cluster_iff,
    `TensorWightman.QFT.ComponentData.WeakLimit.defect,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction,
    `TensorWightman.QFT.OperatorTheory.System.equivalent] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.gapped_limit,
    `TensorWightman.QFT.ComponentData.gapped_subsequence]
  audit checked `TensorWightman.QFT.AnalyticData.weak_recovery_iff [
    `TensorWightman.QFT.AnalyticData.UniformThrough.recover,
    `TensorWightman.QFT.AnalyticData.UniformThrough.reconstruct,
    `TensorWightman.QFT.AnalyticData.SampleLimits.weak,
    `TensorWightman.QFT.AnalyticData.SampleLimits.identify,
    `TensorWightman.QFT.AnalyticData.balanced_iff,
    `TensorWightman.QFT.AnalyticData.interior_of_weak,
    `TensorWightman.QFT.ComponentData.ProductBoundsThrough.ultralimit,
    `TensorWightman.QFT.Forward.windows_unique,
    `TensorWightman.QFT.Forward.RayData.reconstruct] [
    `TensorWightman.QFT.AnalyticData.Axioms,
    `TensorWightman.QFT.AnalyticData.Covariant,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.Truncated,
    `TensorWightman.QFT.JointVacuum.ShiftInvariant]
  audit checked `TensorWightman.QFT.AnalyticData.truncation_iff [
    `TensorWightman.QFT.AnalyticData.Represents.truncation_iff,
    `TensorWightman.QFT.AnalyticData.Represents.finite_positive_iff,
    `TensorWightman.QFT.AnalyticData.Represents.laws_iff,
    `TensorWightman.QFT.ComponentData.truncated_iff,
    `TensorWightman.QFT.ComponentData.reflection_through_iff]
  audit checked `TensorWightman.QFT.AnalyticData.Stages.system_iff [
    `TensorWightman.QFT.AnalyticData.Stages.reconstruction,
    `TensorWightman.QFT.AnalyticData.Stages.recover,
    `TensorWightman.QFT.AnalyticData.Stages.boundaries,
    `TensorWightman.QFT.AnalyticData.Stages.growing,
    `TensorWightman.QFT.AnalyticData.SampleLimits.all_orders,
    `TensorWightman.QFT.AnalyticData.SampleLimits.weak,
    `TensorWightman.QFT.AnalyticData.SampleLimit.unitary,
    `TensorWightman.QFT.AnalyticData.Boundaries.wightman_iff,
    `TensorWightman.QFT.AnalyticData.spatial_limit_iff,
    `TensorWightman.QFT.AnalyticData.Represents.spatial_iff,
    `TensorWightman.QFT.AnalyticData.Boundaries.rays,
    `TensorWightman.QFT.ComponentData.window_cluster_iff,
    `TensorWightman.QFT.ComponentData.WeakLimit.growing,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.AnalyticData.Axioms]
  audit checked `TensorWightman.QFT.JointVacuum.reflected_approximation [
    `TensorWightman.QFT.JointVacuum.reflected_dense,
    `TensorWightman.QFT.JointVacuum.reflected_injective,
    `TensorWightman.QFT.Tests.dense_of_zero,
    `TensorWightman.QFT.Schwartz.test_bound]
  audit checked `TensorWightman.QFT.ComponentData.robust_estimate [
    `TensorWightman.QFT.ComponentData.probe_error,
    `TensorWightman.QFT.ComponentData.rational_estimate,
    `TensorWightman.QFT.ComponentData.round_estimate,
    `TensorWightman.QFT.ComponentData.capped_estimate,
    `TensorWightman.QFT.ComponentData.ProductBoundsThrough.estimate,
    `TensorWightman.QFT.ComponentData.estimate_lift,
    `TensorWightman.QFT.ComponentData.truncated_bounds_iff,
    `TensorWightman.QFT.JointVacuum.reflected_approximation] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.DiagonalBounds]
  audit checked `TensorWightman.QFT.ComponentData.finite_control_many [
    `TensorWightman.QFT.ComponentData.finite_control,
    `TensorWightman.QFT.ComponentData.rational_estimate,
    `TensorWightman.QFT.ComponentData.probe_error,
    `TensorWightman.QFT.JointVacuum.reflected_injective]
  audit checked `TensorWightman.QFT.ComponentData.finite_adherence_iff [
    `TensorWightman.QFT.ComponentData.FiniteAdherence.net,
    `TensorWightman.QFT.ComponentData.WeakLimitThrough.finite_adherence,
    `TensorWightman.QFT.ComponentData.EntryLimit.spectral,
    `TensorWightman.QFT.ComponentData.truncated_bounds_iff,
    `TensorWightman.QFT.JointVacuum.reflected_limit] [
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.DiagonalBounds]
  audit checked `TensorWightman.QFT.AnalyticData.weak_target_iff [
    `TensorWightman.QFT.AnalyticData.SampleLimit.weak,
    `TensorWightman.QFT.AnalyticData.SampleLimits.weak,
    `TensorWightman.QFT.AnalyticData.short_rays_iff,
    `TensorWightman.QFT.AnalyticData.RepresentsThrough.boundary_eq,
    `TensorWightman.QFT.ComponentData.WeakThrough.bounds] [
    `TensorWightman.QFT.AnalyticData.Axioms,
    `TensorWightman.QFT.ComponentData.Kinematics,
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.ProductBounds,
    `TensorWightman.QFT.ComponentData.Truncated,
    `TensorWightman.QFT.ComponentData.WightmanAxioms]
  audit checked `TensorWightman.QFT.AnalyticData.SampleLimit.simultaneous [
    `TensorWightman.QFT.AnalyticData.SampleLimit.weak,
    `TensorWightman.QFT.AnalyticData.simultaneous,
    `TensorWightman.QFT.Forward.HeightBounds.simultaneous]

def auditConstraints (checked : AuditContext) : IO Unit := do
  audit checked `TensorWightman.QFT.Constraints.Feasible.realize [
    `TensorWightman.QFT.Constraints.Clause.continuous,
    `TensorWightman.QFT.Constraints.Expr.continuous,
    `TensorWightman.QFT.JointVacuum.ultralimit_scalar]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.checks_iff_trials [
    `TensorWightman.QFT.ComponentData.FiniteTests.dense_trials_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.distributions_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.bundle,
    `TensorWightman.QFT.ComponentData.FiniteTests.Coherent.extend,
    `TensorWightman.QFT.ComponentData.FiniteTests.Coherent.limit,
    `TensorWightman.QFT.ComponentData.FiniteTests.laws_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.Budget.vanish,
    `TensorWightman.QFT.Constraints.Models.congr,
    `TensorWightman.QFT.Constraints.Feasible.realize,
    `TensorWightman.QFT.ComponentData.Testing.positive_iff,
    `TensorWightman.QFT.ComponentData.Testing.covariant_iff,
    `TensorWightman.QFT.ComponentData.Testing.local_iff,
    `TensorWightman.QFT.ComponentData.Testing.support_iff] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.ComponentData.WightmanAxioms,
    `TensorWightman.QFT.ComponentData.Clustering]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.consistent_system_iff [
    `TensorWightman.QFT.ComponentData.FiniteTests.consistent_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.wightman_checks,
    `TensorWightman.QFT.ComponentData.FiniteTests.clusters_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.dense_trials_iff,
    `TensorWightman.QFT.ComponentData.Testing.axioms_of_diagonal,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.countable_reduction [
    `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.violation_open,
    `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.continuous_packet,
    `TensorWightman.QFT.ComponentData.FiniteTests.Reduction.fixed,
    `TensorWightman.QFT.ComponentData.FiniteTests.Budget.exists_bound,
    `TensorWightman.QFT.ComponentData.Testing.tests_approximate]
  audit checked `TensorWightman.QFT.Constraints.sequence_iff [
    `TensorWightman.QFT.Constraints.rational_iff,
    `TensorWightman.QFT.Constraints.exhaustion,
    `TensorWightman.QFT.Constraints.Models.rational,
    `TensorWightman.QFT.JointVacuum.ultralimit_scalar]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.rational_system_iff [
    `TensorWightman.QFT.ComponentData.FiniteTests.consistent_system_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.countable_reduction,
    `TensorWightman.QFT.ComponentData.FiniteTests.rational_checks_iff,
    `TensorWightman.QFT.Constraints.sequence_iff]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.rational_gap_iff [
    `TensorWightman.QFT.ComponentData.FiniteTests.gapped_existence,
    `TensorWightman.QFT.ComponentData.FiniteTests.gapped_checks,
    `TensorWightman.QFT.ComponentData.FiniteTests.below_iff,
    `TensorWightman.QFT.ComponentData.gapped_iff,
    `TensorWightman.QFT.ComponentData.Kinematics.wightman,
    `TensorWightman.QFT.ComponentData.FiniteTests.countable_reduction,
    `TensorWightman.QFT.Constraints.sequence_iff] [
    `TensorWightman.QFT.ComponentData.FiniteTests.Clusters,
    `TensorWightman.QFT.ComponentData.FiniteTests.Schedule]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.balanced_origin [
    `TensorWightman.QFT.ComponentData.FiniteTests.origin_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.unique_origin,
    `TensorWightman.QFT.ComponentData.FiniteTests.rational_checks_iff,
    `TensorWightman.QFT.ComponentData.Kinematics.determine_entries,
    `TensorWightman.QFT.JointVacuum.reflected_injective,
    `TensorWightman.QFT.Constraints.Models.rational,
    `TensorWightman.QFT.ComponentData.FiniteTests.Coherent.extend] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.AnalyticData.Axioms,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.continuation [
    `TensorWightman.QFT.ComponentData.FiniteTests.analytic_origin,
    `TensorWightman.QFT.ComponentData.FiniteTests.origin_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.eval_observation,
    `TensorWightman.QFT.AnalyticData.of_wightman,
    `TensorWightman.QFT.AnalyticData.EqualSamples.determine,
    `TensorWightman.QFT.Forward.windows_unique] [
    `TensorWightman.QFT.ComponentData.MassBound,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction]
  audit checked `TensorWightman.QFT.ComponentData.FiniteTests.reconstruction [
    `TensorWightman.QFT.ComponentData.FiniteTests.origin_iff,
    `TensorWightman.QFT.ComponentData.FiniteTests.unique,
    `TensorWightman.QFT.OperatorTheory.packet_reconstruction,
    `TensorWightman.QFT.OperatorTheory.System.equivalent]

def auditLocal (checked : AuditContext) : IO Unit := do
  audit checked `TensorWightman.QFT.WickOverlap.criterion [
    `TensorWightman.QFT.WickOverlap.assemble,
    `TensorWightman.QFT.WickOverlap.Extends.axioms,
    `TensorWightman.QFT.WickOverlap.Agree.eq,
    `TensorWightman.QFT.Species.finite_iff]
  audit checked `TensorWightman.QFT.WickOverlap.Extends.spectrum [
    `TensorWightman.QFT.Species.null_iff,
    `TensorWightman.QFT.Species.subsystem_zero,
    `TensorWightman.QFT.Species.diagonal_test,
    `TensorWightman.QFT.Species.diagonal_select,
    `TensorWightman.QFT.Species.coefficient_select]
  audit checked `TensorWightman.QFT.FixedShape.unitary [
    `TensorWightman.QFT.FixedShape.complete,
    `TensorWightman.QFT.FixedShape.compare,
    `TensorWightman.QFT.FixedShape.Rules.windows,
    `TensorWightman.QFT.FixedShape.Rules.letter,
    `TensorWightman.QFT.FixedShape.determine,
    `TensorWightman.QFT.FixedShape.factor,
    `TensorWightman.QFT.OperatorTheory.System.equivalent]
  audit checked `TensorWightman.QFT.FixedShape.local_total [
    `TensorWightman.QFT.FixedShape.total,
    `TensorWightman.QFT.FixedShape.local_family,
    `TensorWightman.QFT.FixedShape.local_fit,
    `TensorWightman.QFT.Reeh.wave_test]
  audit checked `TensorWightman.QFT.FixedShape.clustering [
    `TensorWightman.QFT.FixedShape.determine]
  audit checked `TensorWightman.QFT.JointVacuum.Model.Realizes.local_control [
    `TensorWightman.QFT.JointVacuum.Model.Realizes.local_detector,
    `TensorWightman.QFT.JointVacuum.Model.Realizes.sample_null,
    `TensorWightman.QFT.JointVacuum.Model.Realizes.one_field_window,
    `TensorWightman.QFT.JointVacuum.Model.Realizes.translates_one,
    `TensorWightman.QFT.FixedShape.total,
    `TensorWightman.QFT.OneFieldTests.test_iff,
    `TensorWightman.QFT.OneFieldSpectrum.Translates.null_iff,
    `TensorWightman.QFT.Reeh.wave_test]
  audit checked `TensorWightman.QFT.JointVacuum.Model.Realizes.one_field_null [
    `TensorWightman.QFT.OneFieldSpectrum.Translates.diagonal,
    `TensorWightman.QFT.OneFieldSpectrum.Translates.null_iff]
  audit checked `TensorWightman.QFT.OneFieldTests.wave_iff [
    `TensorWightman.QFT.OneFieldTests.all_iff,
    `TensorWightman.QFT.OneFieldTests.test_iff,
    `TensorWightman.QFT.OneFieldTests.point_iff,
    `TensorWightman.QFT.OneFieldTests.separate,
    `TensorWightman.QFT.OneFieldSpectrum.Translates.null_iff,
    `TensorWightman.QFT.OneFieldSpectrum.Translates.project]
  audit checked `TensorWightman.QFT.TimeSections.identify [
    `TensorWightman.QFT.TimeSections.slice,
    `TensorWightman.QFT.TimeSections.drop_volume]
  audit checked `TensorWightman.QFT.ReflectedState.nonzero [
    `TensorWightman.QFT.ReflectedState.identity,
    `TensorWightman.QFT.ReflectedState.weighted_integrable]
  audit checked `TensorWightman.QFT.FixedTails.sequence_iff [
    `TensorWightman.QFT.FixedTails.reconstruction,
    `TensorWightman.QFT.FixedTails.determination,
    `TensorWightman.QFT.FixedTails.on_filter,
    `TensorWightman.QFT.ComponentData.FixedLimits.recover]
  audit checked `TensorWightman.QFT.ShapeLimits.reconstruction [
    `TensorWightman.QFT.ShapeLimits.kinematic,
    `TensorWightman.QFT.ShapeLimits.unique,
    `TensorWightman.QFT.FixedTails.ultra_of_le,
    `TensorWightman.QFT.FixedTails.ultra,
    `TensorWightman.QFT.FixedShape.complete]
  audit checked `TensorWightman.QFT.SpectralMixture.Family.zero_iff_ae [
    `TensorWightman.QFT.SpectralMixture.Family.zero_iff,
    `TensorWightman.QFT.SpectralMixture.Family.all_of_dense,
    `TensorWightman.QFT.SpectralMixture.Family.integral_test]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.contains `TensorWightman && mods.eraseDups.length == mods.length do
    throw <| IO.userError "Missing root module or repeated project module"
  let mut deps : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut skipped : Array Name := #[]
  let mut proofs := 0
  for m in mods do
    unless m.getRoot == `TensorWightman do throw <| IO.userError s!"Unexpected module {m}"
    let data ← readProject m
    for d in data.imports do
      unless mods.contains d.module do
        unless d.module.getRoot == `Mathlib || d.module.getRoot == `Init do
          throw <| IO.userError s!"Unexpected dependency {d.module} of {m}"
        unless deps.any (·.module == d.module) do deps := deps.push d
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped.push ci.name
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Unfinished declaration {ci.name}"
      if let some prior := fresh[ci.name]? then
        -- Compare complete declarations, including opaque theorem bodies.
        unless prior == ci do
          throw <| IO.userError s!"Conflicting definitions of {ci.name}"
        continue
      fresh := fresh.insert ci.name ci
      if ci matches .thmInfo _ then proofs := proofs + 1
  unless endpoints.eraseDups.length == endpoints.length do
    throw <| IO.userError "Duplicate endpoint"
  for n in endpoints do
    unless fresh.contains n do throw <| IO.userError s!"Missing endpoint {n}"
    unless fresh[n]! matches .thmInfo _ do throw <| IO.userError s!"Not a theorem {n}"
  IO.println s!"Project modules including the root {mods.length}"
  IO.println s!"Safe declarations {fresh.size}, theorem declarations {proofs}"
  let base := (← importModules deps {} 0 (level := .private)).toKernelEnv
  for (n,_) in fresh.toList do
    if (base.find? n).isSome then throw <| IO.userError s!"Already in the initial environment {n}"
  let kernel ← base.replay fresh
  let u ← dependencies kernel fresh.keys.toArray
  for (n,_) in fresh.toList do
    unless (kernel.find? n).isSome do throw <| IO.userError s!"Missing after replay {n}"
  let checked : AuditContext := ⟨kernel, some base⟩
  for n in skipped do
    if u.visited.contains n then throw <| IO.userError s!"Unsafe or partial dependency {n}"
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  for n in u.axioms do
    unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
  IO.println s!"Axioms in the full closure {allowed.filter (u.axioms.contains ·)}"
  IO.println s!"Excluded unsafe or partial declarations {skipped.size}, none used by safe declarations"
  auditLocal checked
  auditReconstruction checked
  auditScalar checked
  auditBoundary checked
  auditLimits checked
  auditConstraints checked
  audit checked `TensorWightman.QFT.ComponentData.fixed_balanced_iff [
    `TensorWightman.QFT.ComponentData.FixedLimits.recover,
    `TensorWightman.QFT.ComponentData.weak_of_fixed,
    `TensorWightman.QFT.JointVacuum.pinned_limit,
    `TensorWightman.QFT.JointVacuum.pinned_injective,
    `TensorWightman.QFT.JointVacuum.anchored_germ_injective,
    `TensorWightman.QFT.Multi.shifted_join]
  IO.println s!"Verified {endpoints.length} named theorems and checked dependency paths"
  IO.println "Kernel replay passed"
