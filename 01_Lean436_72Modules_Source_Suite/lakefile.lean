import Lake
open Lake DSL

package umou_hd_agsma where
  buildDir := ".lake/build"
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib UmouGoldbach where
  roots := #[
    `Umou,
    `Umou.Umou_FenchelFredholmBooleanVariationalAndPGL2BiInvolutionSpectrum,
    `Umou.Umou_LocalSiegelZeroLocusDichotomyAndCubicHalfSpacePurityInversion,
    `Umou.Umou_QuarterCircleHardAnnihilationAndHyperbolicRankOneOrthogonalSpectrum,
    `Umou.Umou_BilateralConservationClosedFormInversionAndDoubleBezoutFourCycleFolding,
    `Umou.Umou_FixedEndpointSelbergLiouvilleParityProjectorAndHybridFiberSwitching,
    `Umou_KloostermanMomentReduction,
    `Umou_FinalGoldbachAssault,
    `Umou_NonArchimedeanHeckeSieve,
    `Umou_GuthMaynardFourthMoment,
    `Umou_QuarticSingularTrace,
    `Umou_BilinearIncidenceAudit,
    `Umou_ConditionalGoldbachSynthesis,
    `Umou_GoldbachPrimeSpecAudit,
    `Umou_CubicCollarAudit,
    `Umou_HeathBrownParityAudit,
    `Umou_SemiprimeKuznetsovAudit,
    `Umou_ParityWallPhase1Audit,
    `Umou_LockAType2ReciprocityAudit,
    `Umou_LockAQuarticReciprocityClosure,
    `Umou_FlatShellKuznetsovSpectralDecomposition,
    `Umou_ExecutableFiniteCertificate,
    `Umou_LockBPhase2TopSliverAudit,
    `Umou_FareyDispersionAndDualBridgeDecomposition,
    `Umou_ParitySignCalculusToolkit,
    `Umou_Phase2ParitySignAttack,
    `Umou_CoupledPath2B2CMollifiedMeanSquare,
    `Umou_Phase2CompleteClosureSynthesis,
    `Umou_Stage3DiscreteCircleAndPrimePowerDischarge,
    `Umou_Stage3LockASpectralAndIrreducibleCore,
    `Umou_Stage3MajorArcRamanujanSingularSeries,
    `Umou_Stage3ChebyshevBinomialZeroTailClosure,
    `Umou_Bridge1StagedAssaultBlueprint,
    `Umou_Bridge1Stage1SatakeLargeShiftStripping,
    `Umou_Bridge1Stage2VanDerCorputDispersionSmoothing,
    `Umou_Bridge1Stage3MotohashiKuznetsovMicroshellReciprocity,
    `Umou_Bridge1Stage4PascadiVariableModulusBuchstabSieve,
    `Umou_Bridge1Stage5ReducedResidueKloostermanMasterSynthesis,
    `Umou_Bridge1SemanticBindingAndAuditRemediation,
    `Umou_Stage4DiscreteBesselFourthMomentExceptionalSet,
    `Umou_Stage4SmoothRamanujanSiegelEquivalence,
    `Umou_Stage4PiecewiseZeroDensityShortIntervalGoldbach,
    `Umou_Stage4DoubledSquaresPerelliPintzExceptionalSet,
    `Umou_Bridge2Stage1PageDeuringHeilbronnSiegelChannel,
    `Umou_Unified38ModulesCompleteGrandMasterSynthesis,
    `Umou_Bridge2Stage2SingularSeriesTailConvergence,
    `Umou_Bridge2Stage3ExplicitArchimedeanAndSWReduction,
    `Umou_Bridge2Stage4BarbanDavenportHalberstamCoupling,
    `Umou_Bridge2Stage5FareyLargeSieveGallagherAndBridge2MasterTheorem,
    `Umou_Bridge3Stage1UnsignedParsevalBarrierAndSignedDualKernel,
    `Umou_Bridge3Stage2DirichletRationalApproximationAndTypeISmoothing,
    `Umou_Bridge3Stage3MinorArcConcentrationFunctionalAndExceptionalSetUnification,
    `Umou_Bridge3Stage4SignPreservingSelbergDamperAndLogBarrierElimination,
    `Umou_Bridge3Stage5AntiVacuityMetaAuditAndThreeBridgeGrandFinale,
    `Umou_Barrier1StageAGelbartJacquetKimLiftAndInverseKuznetsovReduction,
    `Umou_Barrier1StageBPrimeWindowLargeSieveAndAlmostAllSemiprimeStripping,
    `Umou_Barrier1StageCBezoutReciprocityGL1TwistAndBarrier1Elimination,
    `Umou_Barrier2StageATriplyWellFactorableModuliAndTwistedKloostermanFactorization,
    `Umou_Barrier2StageBSixLayerBuchstabHarmanSieveAndThresholdRelaxation,
    `Umou_Barrier2StageCSubHalfGoldenMajorArcBypassAndTwoBarrierReduction,
    `Umou_Barrier3StageASiegelCharacterParityDichotomyAndLargeConductorDecay,
    `Umou_Barrier3StageBDeuringHeilbronnRepulsionAndSmallConductorBounds,
    `Umou_Barrier3StageCEffectiveThresholdAndSingleBarrierFinale,
    `Umou_Barrier4StageAChangLargeSpectrumAndBohrResonanceExtraction,
    `Umou_Barrier4StageBBourgainGreenRestrictionAndHighMomentCompression,
    `Umou_Barrier4StageCGreenTaoZieglerInverseAndMajorArcExclusion,
    `Umou_Barrier4StageDMediumFareySignedBilinearDecorrelationAndGrandFinale,
    `Umou_UnimodularShiftedDivisorSchurLaplacianAndChamberCollapse,
    `Umou_CubeRootPreSiftedChamberPinchAndSemiprimeDichotomy,
    `Umou_BilateralReflectedPreSiftingAndShiftConjugateHilbertCriterion,
    `Umou_BilateralParityTangencyAndTypeIIBilinearBreakingCriterion,
    `Umou_FourthRootPositiveDenominatorHadamardChowlaAndAtomicTriad,
    `Umou_ReflectionInvolutionParityPlateauAndHybridMinorArcErasure,
    `Umou_FilteredSiegelPositivityAndBezoutCRTPhaseDecoupling
  ]

@[default_target]
lean_lib AxiomAudit where
  roots := #[`AxiomAudit]

@[default_target]
lean_exe umou_verify where
  root := `Main
  supportInterpreter := true
  moreLinkArgs := #["-Wl,-s"]
