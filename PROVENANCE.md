# Source history and attribution

Grigory I. Rubtsov · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID 0000-0002-6106-2673](https://orcid.org/0000-0002-6106-2673) · [rgbeast](https://github.com/rgbeast)

## Origins

TensorWightman grew out of [Physics Commons PC-141](https://openrsi.foundation/openrsi-physics/#commons/p/PC-141). Its starting points were the [public Stage I source tree](https://github.com/rgbeast/ym-spin-two/tree/a6ab2a556c734757a9512c7fa75dfe73c84b50b1), described in [submission 5218](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218), and the author's subsequent work on the Wightman hypotheses of that result. This repository starts with a self-contained release of the general theory. The earlier submission remains at its original revision.

The initial extraction followed the dependencies of the Lean declarations. The proofs were grouped into the 31 modules below, with a common [Foundation](TensorWightman/Foundation.lean) import list. The namespaces `SpinGap` and `SpinGap.Pilot` became `TensorWightman` and `TensorWightman.QFT`. Some of the earlier modules contributed only a single definition or theorem. A source name referring to stress does not introduce a stress hypothesis into reconstruction.

The subsequent development includes reconstruction from arbitrary mixed joint distributions, Fourier reduction, analytic boundary and inverse results, finite and limiting data, local spectral tests, extension across species and comparison with other formulations. [EuclideanShift](TensorWightman/EuclideanShift.lean) adapts time and space translation arguments from the author's earlier multipoint work. [GramLimits](TensorWightman/GramLimits.lean) generalizes convergence arguments first developed for PC-141. The application-specific stress, charge and spin-two assumptions lie outside the library.

## Dependencies and comparison

The [library import graph](TensorWightman.lean) uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The [paper](paper.pdf) gives the mathematical background, comparisons with earlier formalizations and references.

The [OSReconstruction scalar specification](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification/Wightman.lean#L38-L60) and [reconstruction statement](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/Reconstruction/Main.lean#L19-L34) informed the choice of time-first conventions and comparison of axioms in the [internal scalar specialization](SCALAR.md). The operator construction developed independently from the PC-141 proofs.

The [optional comparison](comparison/README.md) imports the actual scalar records and upstream record maps. Its [manifest](comparison/sources.tsv) identifies the files used from OSReconstruction and gaussian-field by URL, commit and SHA-256. These files are retrieved separately. Neither project is a dependency of `import TensorWightman`.

## Assistance

OpenAI Codex assisted with mathematical development, extraction, Lean formalization, verification, literature review, documentation and manuscript preparation.

## Source modules of the initial extraction

| Library module | Source modules, in order |
| --- | --- |
| [Schwartz](TensorWightman/Schwartz.lean) | SchwartzIntegral, WeakCauchy, SpinGap, Continuation, Operator, Profile, Pairing, Spectrum, Reduction |
| [Carriers](TensorWightman/Carriers.lean) | Residual, DampedHolomorphy, OscillatoryTests, Intervals, Vacuum |
| [Fourier](TensorWightman/Fourier.lean) | FourierUniqueness, Flux, Helicity, PilotFourier, PilotBoost, PilotSpectral |
| [Tubes](TensorWightman/Tubes.lean) | Insertion, TubeTotal, ConeWords, DoubleReflection, MomentumWords |
| [Cyclic](TensorWightman/Cyclic.lean) | PilotBridge, PilotCyclic, PilotGram, PilotProjection, PilotMultiplier, PilotCurve |
| [Translation](TensorWightman/Translation.lean) | PilotBoundary, PilotModulation, PilotVector, PilotDirectional, KallenLehmann, PilotStressVector, PilotCriterion, PilotLast, PilotAdapter |
| [Positive](TensorWightman/Positive.lean) | LawWave, LawTransform, LawTests, LawFunctional, LawPositive, LawRegularize, LawContent, LawBounds |
| [Bochner](TensorWightman/Bochner.lean) | LawLayers, LawRepresent, LawComplex, LawWindow, LawAverage, LawFourier, LawCyclic, LawCut, LawRestricted |
| [SpectralMeasure](TensorWightman/SpectralMeasure.lean) | LawSum, LawJoint, LawData, LawBochner, LawSupport, LawTotal, ReconGram, ReconHilbert |
| [Boosts](TensorWightman/Boosts.lean) | PilotSeries, PilotJoint, PilotRapidity, PilotPolarization, PilotRotation |
| [Tests](TensorWightman/Tests.lean) | PilotTube, PilotWedge, PilotLocality, PilotFields, PilotRealLines, PilotGlobal, PilotEuclidean, PilotGrowth, PilotKernel, PilotCovariant, PilotRealTest, PilotPoincare, PilotReflect |
| [Fields](TensorWightman/Fields.lean) | PilotLieGeometry, PilotNullProjection, PilotNullTensor, PilotMassLinear, PilotSpacetime, PilotWightman, ReconWords, PilotComplete, PilotWResult |
| [Poincare](TensorWightman/Poincare.lean) | PilotProducts, ReconTranslation, ReconFrame, ReconAction, ReconDomain |
| [Representation](TensorWightman/Representation.lean) | ReconFields, ReconMotion, LawCluster, LawSpectrum, ReconSpectrum |
| [TensorProduct](TensorWightman/TensorProduct.lean) | PilotTensorTest, PilotBilinear, PilotPanel, PilotLaplacian, PilotShell, PilotKernelSeries |
| [Kernel](TensorWightman/Kernel.lean) | PilotExtension, PilotDensity, PilotElementary, PilotWords, PilotGaps |
| [Support](TensorWightman/Support.lean) | PilotFilter, PilotSuffix, PilotSupport, PilotFamily, PilotOrdered |
| [Polarization](TensorWightman/Polarization.lean) | PilotWordBoost, PilotLabels, PilotOrderedRotation, PilotLeading, PilotFactor, PilotShift, PilotZeroGap, ChargePin |
| [Continuation](TensorWightman/Continuation.lean) | MultiBumps, MultiSteps, MultiLine, MultiPhase, MultiTilt, MultiLocal |
| [Boundary](TensorWightman/Boundary.lean) | MultiContinuation, MultiBoundary, MultiCover |
| [Reflection](TensorWightman/Reflection.lean) | PilotCut, PilotAdjoint, PilotSeam, PilotGramWords |
| [Euclidean](TensorWightman/Euclidean.lean) | MultiMatch, MultiRotation, PilotAgreement, MultiSeam, MultiConfig |
| [Schwinger](TensorWightman/Schwinger.lean) | MultiApprox, MultiState, MultiShift, MultiMirror, MultiDomain, MultiWeak |
| [Reconstruction](TensorWightman/Reconstruction.lean) | MultiCompactStress, MultiProbe, WardMatrix, LawProbe, LawMixed, ReconSystem, ReconStress, ReconExcited |
| [Uniqueness](TensorWightman/Uniqueness.lean) | ReconOriginal, ReconUnique, ReconTransport, ReconAgreement, ReconCanonical |
| [Example](TensorWightman/Example.lean) | TensorSchwinger |
| [Cluster](TensorWightman/Cluster.lean) | ClustFilter, ClustUniform, ClustExchange, ClustFocus, ClustAtom, ClustGeometry, ClustWords, ClustSystem, ClustDensity, ClustAll, ClustUnique |
| [ClusterTests](TensorWightman/ClusterTests.lean) | ClustAverage, ClustTests, ClustInput, ClustBumps, ClustSample, ClustDiagonal, ClustCriteria, ClustOriginal, ClustCompatible, ClustAgreement, ClustMain |
| [LocalSpectrum](TensorWightman/LocalSpectrum.lean) | ReehHalf, ReehPeak, ReehTrace, ReehDecay, ReehVector, ReehBaire, ReehLaplace, ReehSpectrum, ReehMotion, ReehRegion |
| [ReehSchlieder](TensorWightman/ReehSchlieder.lean) | ReehCyclic, ReehTests, ReehSample, ReehExterior, ReehSeparate, ReehResponse, ReehSeries, ReehPieces, ReehWaveTest, ReehDetect, ReehOne |
| [Joint](TensorWightman/Joint.lean) | JointDistributions |
