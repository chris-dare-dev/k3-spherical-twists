/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Algebra.BigOperators.UnitCorners
import K3Twists.Algebra.Module.Submodule.FlagLift
import K3Twists.AlgebraicGeometry.Surface.K3.HeightArithmetic
import K3Twists.AlgebraicGeometry.Surface.K3.PairingTwoWall
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.AnisotropicWall
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.ChargeSinh
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CutCrossings
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.EulerTwistSystem
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.GeometricCusp
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.HalfTurnOnCover
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.LargeVolume
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.LiuExample
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.PeriodicWitness
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.PhaseSemigroup
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.PunctureNeighborhood
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SignatureTwoOne
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.StableRootVisibility
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Tile
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.TilesOnCover
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.TwistWords
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Visibility
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityOnCover
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.WallArithmetic
import K3Twists.Analysis.Complex.ClosedDisc
import K3Twists.Analysis.Complex.LargeVolumeExpansion
import K3Twists.Analysis.Complex.OrbitMass
import K3Twists.Analysis.Complex.QuadraticModulus
import K3Twists.Analysis.Complex.Sector
import K3Twists.Analysis.Complex.UpperHalfPlane.ProjectiveModel
import K3Twists.Analysis.Convex.ProjectiveJoin
import K3Twists.Analysis.Convex.TwistCountCone
import K3Twists.Analysis.Matrix.SLTwoRate
import K3Twists.Analysis.Subadditive
import K3Twists.CategoryTheory.Abelian.SerreClass.Socle
import K3Twists.CategoryTheory.Abelian.TorsionTheory.CartanDescent
import K3Twists.CategoryTheory.Abelian.TorsionTheory.Splitting
import K3Twists.CategoryTheory.Abelian.Uniserial
import K3Twists.CategoryTheory.MassProfile.AbelianClosure
import K3Twists.CategoryTheory.MassProfile.Basic
import K3Twists.CategoryTheory.MassProfile.ClassInfimum
import K3Twists.CategoryTheory.MassProfile.LineBundleCusp
import K3Twists.CategoryTheory.MassProfile.OrbitDisc
import K3Twists.CategoryTheory.MassProfile.StabilizedFiltration
import K3Twists.CategoryTheory.MassProfile.TwistInvariant
import K3Twists.CategoryTheory.ObjectProperty.CoreflectionShift
import K3Twists.CategoryTheory.Triangulated.ExtComparison.Heart
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.CompositionTrace
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.OneBend
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.PhaseGap
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.StableExt
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.TwoCalabiYau
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData.DegreeSeparation
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData.Units
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget.StableFactors
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget.Truncation
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.IntersectingWalls
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CirclePoint
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Comparison
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Conformal
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.ConjugateLinear
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Directional
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.InteriorProfile
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.RadialLimit
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.RadialPhase
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistCone
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLadder
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLadderExt
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLimit
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLimitLowerBound
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassAdditivity
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.PhaseSemigroup
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.SplitTower
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StabilitySpace
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Slicing.HarderNarasimhan
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Tower
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Visibility
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Wall.MukaiDefect
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallAlgorithm
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallStep
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallStep.RigidLayers
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallStep.SphereCount
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConeHN
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConeHNStrict
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConsecutivePhases
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Evaluation
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Heart
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Insertion
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.RotatedHeart
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WeylTilt
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WeylTilt.Slicing
import K3Twists.CategoryTheory.Triangulated.TStructure.TwistWordRows
import K3Twists.CategoryTheory.Triangulated.TwistTower
import K3Twists.Combinatorics.Quiver.Kronecker.CartanMatrix
import K3Twists.Combinatorics.Quiver.Kronecker.CentralCharge
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots
import K3Twists.GroupTheory.Coxeter.RealRoots
import K3Twists.GroupTheory.FreeGroup.CyclicConjugacy
import K3Twists.GroupTheory.GroupAction.FillingProfile
import K3Twists.GroupTheory.GroupAction.FreeTwistGroup
import K3Twists.GroupTheory.GroupAction.MassComparison
import K3Twists.GroupTheory.GroupAction.TwistSystem
import K3Twists.GroupTheory.GroupAction.TwistSystem.RunBound
import K3Twists.LinearAlgebra.BilinearForm.Eichler
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart.Boundary
import K3Twists.LinearAlgebra.Lattice.Mukai.AffineWeyl
import K3Twists.LinearAlgebra.Lattice.Mukai.AffineWeyl.Coxeter
import K3Twists.LinearAlgebra.Lattice.Mukai.CentralCharge
import K3Twists.LinearAlgebra.Lattice.Mukai.GeometricChamber
import K3Twists.LinearAlgebra.Lattice.Mukai.HalfTurn
import K3Twists.LinearAlgebra.Lattice.Mukai.HalfTurnAbs
import K3Twists.LinearAlgebra.Lattice.Mukai.Hole
import K3Twists.LinearAlgebra.Lattice.Mukai.PeriodRecovery
import K3Twists.LinearAlgebra.Lattice.Mukai.PicardRankOne
import K3Twists.LinearAlgebra.Lattice.Mukai.ProjectiveModel
import K3Twists.LinearAlgebra.Lattice.Mukai.SphericalConfiguration
import K3Twists.LinearAlgebra.Lattice.Mukai.Support
import K3Twists.LinearAlgebra.Lattice.PlainCharge
import K3Twists.LinearAlgebra.Lattice.PlainCharge.Dense
import K3Twists.LinearAlgebra.Lattice.PlainCharge.Segment
import K3Twists.LinearAlgebra.Matrix.Cartan.Determinant
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckRepresentation
import K3Twists.Order.HarderNarasimhan
import K3Twists.Order.HarderNarasimhan.Polytope
import K3Twists.Order.HarderNarasimhan.Vertices
import K3Twists.RepresentationTheory.Quiver.Kronecker.Budget
import K3Twists.RepresentationTheory.Quiver.Kronecker.Ext
import K3Twists.RepresentationTheory.Quiver.Kronecker.HarderNarasimhan
import K3Twists.RepresentationTheory.Quiver.Kronecker.IncomingFlag
import K3Twists.RepresentationTheory.Quiver.Kronecker.IsotropicPoint
import K3Twists.RepresentationTheory.Quiver.Kronecker.PairingOne
import K3Twists.RepresentationTheory.Quiver.Kronecker.RigidRep
import K3Twists.RepresentationTheory.Quiver.Kronecker.ShortExact
import K3Twists.RepresentationTheory.Quiver.Kronecker.TowerCore
import K3Twists.RepresentationTheory.Quiver.Kronecker.TwoExtensions
import K3Twists.RepresentationTheory.Quiver.Kronecker.TwoExtensions.Mass
import K3Twists.RepresentationTheory.Quiver.Preprojective.Basic
import K3Twists.RepresentationTheory.Quiver.Preprojective.Budget
import K3Twists.RepresentationTheory.Quiver.Preprojective.CrawleyBoevey
import K3Twists.RepresentationTheory.Quiver.Preprojective.Kronecker
import K3Twists.RepresentationTheory.Quiver.Preprojective.SingleVertex
import K3Twists.RepresentationTheory.Quiver.Preprojective.WallModel
import K3Twists.Topology.Order.Selection

/-!
# Names cited by an external ledger

An external ledger of results cites these declarations by name. Each `#check` stops elaborating
when its declaration is renamed or removed, so a change which breaks a citation fails the build of
this file instead of leaving the ledger stale. The file is generated from the ledger: a rename
changes the ledger and this file together.
-/

#guard_msgs (drop info) in #check @AbelianMassClosureHypotheses
#guard_msgs (drop info) in #check @AbelianMassClosureHypotheses.closure_range_normalizedMass
#guard_msgs (drop info) in #check @AbelianMassClosureHypotheses.exists_homeomorph_closure_range_normalizedMass
#guard_msgs (drop info) in #check @AbelianMassClosureHypotheses.range_chart
#guard_msgs (drop info) in #check @AddMonoidHom.IsPlain
#guard_msgs (drop info) in #check @AddMonoidHom.crossIm_add_smul
#guard_msgs (drop info) in #check @AddMonoidHom.finite_setOf_crossIm_eq_zero
#guard_msgs (drop info) in #check @AddMonoidHom.finite_setOf_exists_crossIm_eq_zero
#guard_msgs (drop info) in #check @AddMonoidHom.finite_setOf_exists_crossIm_eq_zero_segment
#guard_msgs (drop info) in #check @AddMonoidHom.isMeagre_not_isPlain_piCharge
#guard_msgs (drop info) in #check @AddMonoidHom.isPlain_of_finrank_le_three
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PairingTwoWallHypotheses.hn_P_of_phase_gt
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PairingTwoWallHypotheses.hn_of_phase_lt
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PairingTwoWallHypotheses.subobject_P
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.CuspHypotheses
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.LiuExample.chain
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.LiuExample.liu_example_h1
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.RankOneWall.rigid_layer
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.RankOneWall.three_le_pairing
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.RayClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.SegmentClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.TiledCoverHypotheses
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.TiledCoverHypotheses.foldl_across_eq
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.charge_eq
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.eq_of_stable_of_cl_eq
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.exists_eq_vadd_sphere
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.exists_sees_of_stable
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.exists_stable_sphere
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.isOpen_stable
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.marking
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.marking_eq
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.rayClear_inv_smul_iff
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.segmentClear_of_stable
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_iff_sees_marking
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_iff_segmentClear_and_sees
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_of_semistable_of_segmentClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_smul_point_iff_cuspClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_smul_point_iff_cuspRayClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_sphere_of_sees
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_vadd_sphere_iff
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.WallTowerHypotheses.tower_of_rankOne
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.charge_eq_neg_mul_sub_hole
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.charge_halfTurn
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.charge_point
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.cuspClear_of_lt
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.eq_singleton_of_segmentClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_smul_of_isTile
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.exists_first_obstacle
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.finite_setOf_norm_charge_le
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.halfTurn_eq_div
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.halfTurn_hole
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.im_hole
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.im_modelCharge_mul_conj
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.isCoprime_r_c
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.modelCharge_eq_ofReal_mul_iff
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.modelCharge_eq_zero_iff
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.modelCharge_eq_zero_iff_eq_puncture
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.norm_charge_eq_sinh
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.obstacle_charge_pos_mul
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_charge_S
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_cuspClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_mass_T
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_mass_Tinv
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_mass_Tpow
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_norm_S
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_rayClear_segmentClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.opening_same_class
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.pairing_O_L
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.pairing_kernelVector_root_neg
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.pairing_lineCentre_zero_one
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.pairing_ne_zero_of_isRoot_of_isIsotropic
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.rank_eq_of_slope_eq
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.rayClear_of_one_lt
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.reflectPerm
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.reflect_lineBundle_add
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.reflect_tileOne_rankTwo
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.segmentClear_iff_check
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.segmentClear_of_one_lt
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.sigPos_mukaiForm_eq_two
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.span_roots_anisotropic
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.square_roots_plus_isotropic
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.tendsto_charge_div
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.twoExtensions_numerics
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.wallLine_eq_neg_det
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.SeesawPhaseHypotheses
#guard_msgs (drop info) in #check @BilinearForm.eichler
#guard_msgs (drop info) in #check @BilinearForm.eichler_isometry
#guard_msgs (drop info) in #check @BilinearForm.map_eichlerQ
#guard_msgs (drop info) in #check @CartanMatrix.A_det
#guard_msgs (drop info) in #check @CategoryTheory.Abelian.CartanDescentHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.ObjectProperty.flagLift_eq_inf
#guard_msgs (drop info) in #check @CategoryTheory.ObjectProperty.isCoreflection_biproductDesc_basis
#guard_msgs (drop info) in #check @CategoryTheory.ObjectProperty.socleSeq_socleLayer_bot_eq_rad
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.SphericalTwistData
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.SphericalTwistData.rankDefect_le
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.SphericalTwistData.totalHom_twistPow
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.SphericalTwistData.totalHom_twistPow_self
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.TwistTower
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.TwistTower.a_succ_sub
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.TwistTower.abs_a_add_sub_le
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.TwistTower.convex
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.TwistTower.exists_eq_add_sum_abs
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.TwistTower.ker_comp_le_range
#guard_msgs (drop info) in #check @CategoryTheory.Pretriangulated.TwistUnits.rankDefect_mono
#guard_msgs (drop info) in #check @CategoryTheory.SerreFunctor.SerreFunctorData.finrank_ext_one_eq_neg_euler
#guard_msgs (drop info) in #check @CategoryTheory.SerreFunctor.SerreFunctorData.finrank_hom_shift_eq_neg_euler_of_isStable
#guard_msgs (drop info) in #check @CategoryTheory.SerreFunctor.SerreFunctorData.finrank_hom_shift_eq_zero_of_isStable
#guard_msgs (drop info) in #check @CategoryTheory.ShortComplex.ShortExact.subobject_eq_of_nonsplit
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.AbelianHeartHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.HNFiltration.exists_concat
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.HNFiltration.exists_refinement
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.HNFiltration.phase_le_phase_succ_add_one
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.StableFactorHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.StableFactorHypotheses.e_stableFactor_eq_zero
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.atMostOnce_e
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.card_nonrigid_le_of_even
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.e_factor_eq_zero_or_two
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.e_truncGELE_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.hn_sum_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.rigid_factors
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.MukaiBudget.tower_sum_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.OneBendHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PhaseSemigroupHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PhaseSemigroupHypotheses.exists_isStable_iff_not_isDecomposable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PhaseSemigroupHypotheses.forall_isStable_iff_not_isDecomposable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PhaseSemigroupHypotheses.nonempty
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PhaseSemigroupHypotheses.nonempty_iso_of_isStable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PhaseSemigroupHypotheses.nonempty_iso_of_pairing_neg
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PhaseSemigroupHypotheses.selfExtDim_eq_zero_of_isStable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.HasSemistableRepresentatives
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.IsPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.LadderFamily.inverse_twist_bound
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.LadderFamily.inverse_twist_bound_uniform
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.LadderFamily.mass_ladder
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderExtHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderExtHypotheses.finrank_eq_mass_sub
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderHypotheses.mass_eq_opening
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderHypotheses.mass_of_leProp
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderHypotheses.twist_bound_uniform
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderHypotheses.zero_loss
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.abs_massBy_conformalSeminorm_sub_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.abs_mass_sub_le_of_iso_biproduct_shift
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.abs_mass_twist_word_sub_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.classInf_directionalProfile
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.classInf_massByProfile
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.classInf_massProfile
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.classMass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.classMass_eq_massBy
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.convexOn_massBy_conformalSeminorm
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.exists_chain_one_eq_of_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.exists_hnFiltration_of_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.exists_hnFiltration_semistable_abs_sub_lt_of_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.exists_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.finite_charges_of_hasSupport
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.forall_cutVanishes_iff_mass_eq_add
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.forall_cutVanishes_of_mass_eq_add
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.greedy_rule_of_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.heartWeight_add_sub_eq
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.heartWeight_connectingImage_eq_zero_of_mass_eq
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.heart_eq_of_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.hom_eq_zero_of_isStable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.integral_sinMass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.le_mass_of_near
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.lipschitzWith_massBy_conformalSeminorm
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.massBy
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.massBy_conformalSeminorm_eq
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.massSubadditive
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_add_sub_eq_integral
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_biprod
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_eq_add_of_geProp_leProp
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_eq_add_of_triangle
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_eq_integral_directional
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_le_add_of_distTriang
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_le_norm_charge_div_cos
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mass_le_of_near
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.mono_homMk_of_distTriang
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.norm_charge_le_mass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.not_classInf_eq_mul_norm_of_real
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.rigid_of_rigid_extension
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.rotatedChargeFunction
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.selfExtDim_eq_add_extDefect
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.selfExtDim_eq_add_iff
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.semistable_of_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.tendsto_inv_norm_mul_massBy_conjSeminorm
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.weightedCharge
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RadialPhaseHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RadialPhaseHypotheses.abs_phiPlus_sub_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RadialRayHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RadialRayHypotheses.classInf_radialProfile
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RadialRayHypotheses.monotoneOn_exp_mul_mass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.RadialRayHypotheses.tendsto_radialMass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SliceFields
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SliceFields.atMostOnce
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SliceFields.exists_named_refinement
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.comp_bijective_of_top
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.cut_criterion
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.cut_criterion_gtProp
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.exists_comp_cutMap_iff_gtProp
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.exists_evaluation_step
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.exists_gtProp_pullback
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.exists_iso_top
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.finrank_end_add_finrank_extTangent
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.isStable_iff_imPhase
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.lowerTilt_heartProp
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.ltProp_of_leProp_of_hom_eq_zero
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.re_sum_eq_integral_heartCohomology
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.Slicing.semistable_iff_imPhase
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.SplitTowerHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.abs_log_mass_sub_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.charge_smul
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.classMass_eq_of_isPreconnected
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.exists_hnFiltration_of_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.exists_hnFiltration_semistable_of_isPhaseGap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.isCoveringMap_charge
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.mass_smul
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.slicing_smul
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.StabilitySpaceHypotheses.support
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TowerHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TowerHypotheses.tower
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwistConeHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwistConeHypotheses.abs_mass_twist_sub_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwistConeHypotheses.mass_cell_le
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwistConeHypotheses.mul_sub_le_mass_cell
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwistConeHypotheses.tendsto_ratio_mass_twist
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwistWordRowHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwoCYHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.TwoCYHypotheses.atMostOnce_e
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.VisibilityCore.eq_of_stable_of_cl_eq
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.VisibilityCore.stable_of_semistable_of_segmentClear
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WallStep
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WallStep.card_sphereType_le_two
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WallStep.exists_isotropic_of_lost
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WallStep.linearIndependent_sphereClass
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WallTowerHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.TriEquiv.act_symm_act
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.TriEquiv.exists_iso_of_hnFiltration
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction.TriEquiv.mapHN
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeylGalleryHypotheses
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeylGalleryHypotheses.heartOf_eq_heartProp
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.WeylGalleryHypotheses.isSimpleIn_heartOf
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.exists_iso_biprod_of_phase_gap
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.extTangent
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.sub_phase_le_one_of_indecomposable
#guard_msgs (drop info) in #check @Complex.abs_orbitMass_sub_le
#guard_msgs (drop info) in #check @Complex.convexOn_orbitMass
#guard_msgs (drop info) in #check @Complex.isBigO_sum_sub
#guard_msgs (drop info) in #check @Complex.isClosedEmbedding_discTriple
#guard_msgs (drop info) in #check @Complex.sum_norm_mul_cos_le_phaseProj
#guard_msgs (drop info) in #check @CoxeterMatrix.exists_eq_stdRoot_of_reflect_invariant
#guard_msgs (drop info) in #check @CoxeterMatrix.isSignCoherent_of_posSemidef
#guard_msgs (drop info) in #check @DoublePlaneDeck.cuspU_zpow_conj
#guard_msgs (drop info) in #check @DoublePlaneDeck.slope_rep_mk_mem
#guard_msgs (drop info) in #check @FillingHypotheses
#guard_msgs (drop info) in #check @FreeGroup.commute_conj_basis_iff
#guard_msgs (drop info) in #check @FreeGroup.commute_conj_of_iff
#guard_msgs (drop info) in #check @FreeTwistGroup.twist_eq_conj_of_mark_eq
#guard_msgs (drop info) in #check @HomTwistSystem
#guard_msgs (drop info) in #check @HomTwistSystem₀.theta_le_count
#guard_msgs (drop info) in #check @LineBundleCuspHypotheses.exists_abs_mass_tensor_sub_le
#guard_msgs (drop info) in #check @LineBundleCuspHypotheses.tendsto_mass_tensor_div
#guard_msgs (drop info) in #check @LinearMap.BilinForm.linearIndependent_of_charge
#guard_msgs (drop info) in #check @MassComparisonHypotheses
#guard_msgs (drop info) in #check @MassComparisonHypotheses.hom_G_le_mul_mass
#guard_msgs (drop info) in #check @MassComparisonHypotheses.mass_smul
#guard_msgs (drop info) in #check @MassComparisonHypotheses.spherical_smul
#guard_msgs (drop info) in #check @MassComparisonHypotheses.uniform_estimate
#guard_msgs (drop info) in #check @Matrix.isotropicSphereSum_two_iff
#guard_msgs (drop info) in #check @Matrix.sl2Rate_eq_of_add_inv
#guard_msgs (drop info) in #check @Matrix.twistCountRep_injective
#guard_msgs (drop info) in #check @Mukai.AbelianChart.boundary_cases
#guard_msgs (drop info) in #check @Mukai.AbelianChart.exists_homeomorph_chartClosure
#guard_msgs (drop info) in #check @Mukai.FundamentalCycle.fibreCharge_ne_zero_of_riemannRochMembership
#guard_msgs (drop info) in #check @Mukai.FundamentalCycle.isInFundamentalAlcove_iff
#guard_msgs (drop info) in #check @Mukai.FundamentalCycle.isPositiveRoot_or_neg
#guard_msgs (drop info) in #check @Mukai.FundamentalCycle.linearIndependent_affineRoot
#guard_msgs (drop info) in #check @Mukai.FundamentalCycle.sum_nullMult_smul_affineRoot
#guard_msgs (drop info) in #check @Mukai.SupportProperty.finite_norm_le
#guard_msgs (drop info) in #check @Mukai.charge_halfTurn_of_isometry
#guard_msgs (drop info) in #check @Mukai.doubledLineBundles
#guard_msgs (drop info) in #check @Mukai.exists_ball_ker_subset
#guard_msgs (drop info) in #check @Mukai.exists_punctured_supportBound
#guard_msgs (drop info) in #check @Mukai.exists_supportProperty_realCharge
#guard_msgs (drop info) in #check @Mukai.isPosSemidefPair_cases
#guard_msgs (drop info) in #check @Mukai.isSpherical_doubledLineBundles
#guard_msgs (drop info) in #check @Mukai.isSpherical_lineBundle
#guard_msgs (drop info) in #check @Mukai.negDef_ker_realCharge
#guard_msgs (drop info) in #check @Mukai.pairing_doubledLineBundles_ne_zero
#guard_msgs (drop info) in #check @Mukai.pairing_lineBundle
#guard_msgs (drop info) in #check @Mukai.re_expCharge_eq
#guard_msgs (drop info) in #check @Mukai.span_doubledLineBundles
#guard_msgs (drop info) in #check @MukaiVector.IsRoot.r_ne_zero
#guard_msgs (drop info) in #check @MukaiVector.arcosh_three_halves_le_dist_hole
#guard_msgs (drop info) in #check @MukaiVector.cosh_dist_hole
#guard_msgs (drop info) in #check @MukaiVector.halfTurnChain_isRoot
#guard_msgs (drop info) in #check @MukaiVector.isIsotropic_iff
#guard_msgs (drop info) in #check @MukaiVector.isRoot_iff
#guard_msgs (drop info) in #check @MukaiVector.neg_pairing_of_isRoot
#guard_msgs (drop info) in #check @MukaiVector.pairing_le_neg_three
#guard_msgs (drop info) in #check @MukaiVector.pairing_lineBundle
#guard_msgs (drop info) in #check @MukaiVector.projectiveModel_hole
#guard_msgs (drop info) in #check @MukaiVector.three_le_abs_pairing
#guard_msgs (drop info) in #check @Order.ChargeFunction.HNChain.convexHull_subset
#guard_msgs (drop info) in #check @Order.ChargeFunction.HNChain.exists_exposed_succ
#guard_msgs (drop info) in #check @Order.ChargeFunction.HNChain.weight_le
#guard_msgs (drop info) in #check @Order.SlopeFunction.HNFiltration.eq_chain_of_rk_eq_of_deg_eq
#guard_msgs (drop info) in #check @Order.SlopeFunction.HNFiltration.eq_of_weight_eq
#guard_msgs (drop info) in #check @Order.SlopeFunction.HNFiltration.mem_range_chain_iff
#guard_msgs (drop info) in #check @Order.SlopeFunction.exists_chain_of_exposed
#guard_msgs (drop info) in #check @Order.SlopeFunction.exists_chain_of_exposed_convexHull
#guard_msgs (drop info) in #check @Order.SlopeFunction.mem_range_of_exposed_convexHull
#guard_msgs (drop info) in #check @Polynomial.exists_mul_map_conj_eq_sq
#guard_msgs (drop info) in #check @Polynomial.im_eq_zero_or_eq_sq_of_mul_map_conj_eq_sq
#guard_msgs (drop info) in #check @Profile.apply_equiv_eq_of_apply_eq_zero
#guard_msgs (drop info) in #check @Profile.classInf
#guard_msgs (drop info) in #check @Profile.discMass
#guard_msgs (drop info) in #check @Profile.exists_classInf_eq_natCast
#guard_msgs (drop info) in #check @Profile.le_sq_classInf_of_tendsto
#guard_msgs (drop info) in #check @Profile.normalize
#guard_msgs (drop info) in #check @Profile.tendsto_normalized_of_equivariant
#guard_msgs (drop info) in #check @QuadraticMap.eq_of_eq_add_smul
#guard_msgs (drop info) in #check @QuadraticMap.eq_of_eq_on_roots
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.Iso.map_hnFiltration
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.ShortExact.selfExtDim_eq_add_iff
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.extQuotPushPull_injective
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.finrank_End_eq
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.finrank_Ext1
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.finrank_Ext1_extension
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.hnMass_hnUHigher
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.hnSHigher
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.hnUHigher
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.nonempty_iso_extension
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.nonempty_iso_lineRep_zero_iff
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.nonempty_iso_of_hnFiltration
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.nonempty_iso_pairingOne
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.orbitSpan_eq_top
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.rigid_of_rigid_extension
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.selfExtDim_eq
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.selfExtDim_subquotient_le
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.subsingleton_Ext1_restrict_of_chain
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.sum_selfExtDim_le_of_hnFiltration
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.twoExtensions
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.twoExtensions_table
#guard_msgs (drop info) in #check @Quiver.Kronecker.DoubledRep.wallSlope
#guard_msgs (drop info) in #check @Quiver.Kronecker.OpenOrbitHypotheses
#guard_msgs (drop info) in #check @Quiver.Kronecker.RigidRep.dimVec_mem
#guard_msgs (drop info) in #check @Quiver.Kronecker.RigidRep.hnLower
#guard_msgs (drop info) in #check @Quiver.Kronecker.RigidRep.hnUpper
#guard_msgs (drop info) in #check @Quiver.Kronecker.RigidRep.isStable_lowerCorner_top
#guard_msgs (drop info) in #check @Quiver.Kronecker.RigidRep.isStable_upperCorner
#guard_msgs (drop info) in #check @Quiver.Kronecker.cartanMatrix_two_isotropic_eq_zsmul
#guard_msgs (drop info) in #check @Quiver.Kronecker.det_R_succ
#guard_msgs (drop info) in #check @Quiver.Kronecker.realRoot_classification
#guard_msgs (drop info) in #check @Quiver.Kronecker.rigidRep
#guard_msgs (drop info) in #check @Quiver.Kronecker.subsingleton_Ext1_rigidRep
#guard_msgs (drop info) in #check @Quiver.Kronecker.tendsto_u_div
#guard_msgs (drop info) in #check @Quiver.Kronecker.tendsto_u_div_inv
#guard_msgs (drop info) in #check @Quiver.Kronecker.u
#guard_msgs (drop info) in #check @Quiver.Kronecker.u_div_strictAnti
#guard_msgs (drop info) in #check @Quiver.Kronecker.u_strictMono_nat
#guard_msgs (drop info) in #check @Quiver.Preprojective.DoubledRep.chargeFunction
#guard_msgs (drop info) in #check @Quiver.Preprojective.DoubledRep.finrank_Ext1_eq
#guard_msgs (drop info) in #check @Quiver.Preprojective.DoubledRep.selfExtDim_add_le
#guard_msgs (drop info) in #check @Quiver.Preprojective.DoubledRep.selfExtDim_eq_zero_iff_of_brick
#guard_msgs (drop info) in #check @Quiver.Preprojective.DoubledRep.twoExtensions_of_selfExtDim_eq_two
#guard_msgs (drop info) in #check @Quiver.Preprojective.FormalWallHypotheses
#guard_msgs (drop info) in #check @Quiver.Preprojective.FormalWallHypotheses.nonempty_hnFiltration
#guard_msgs (drop info) in #check @Quiver.Preprojective.RealizationHypotheses
#guard_msgs (drop info) in #check @Quiver.Preprojective.RealizationHypotheses.toFormalWallHypotheses
#guard_msgs (drop info) in #check @Quiver.Preprojective.SingleVertex.formalWallHypotheses
#guard_msgs (drop info) in #check @RunTwistSystem
#guard_msgs (drop info) in #check @StabilizedFiltrationHypotheses
#guard_msgs (drop info) in #check @StabilizedFiltrationHypotheses.isBigO_mass_sub
#guard_msgs (drop info) in #check @StabilizedFiltrationHypotheses.tendsto_mass
#guard_msgs (drop info) in #check @Subadditive.exists_tendsto_div_of_le
#guard_msgs (drop info) in #check @Submodule.flagLift_eq_of_forall_eq_zero
#guard_msgs (drop info) in #check @UnitCorners.exists_eq_add_sum_abs
#guard_msgs (drop info) in #check @UpperHalfPlane.cosh_dist_eq
#guard_msgs (drop info) in #check @UpperHalfPlane.dist_add_dist_eq_iff
#guard_msgs (drop info) in #check @UpperHalfPlane.projectiveModel_injective
#guard_msgs (drop info) in #check @UpperHalfPlane.projectiveModel_snd_eq_iff
#guard_msgs (drop info) in #check @UpperHalfPlane.range_projectiveModel
#guard_msgs (drop info) in #check @abs_log_sub_le_of_selection
#guard_msgs (drop info) in #check @abs_sub_le_of_eq_norm_mul_exp
#guard_msgs (drop info) in #check @exists_tendsto_inv_apply_smul_iff
#guard_msgs (drop info) in #check @monotoneOn_exp_mul_norm_of_hasDerivAt
#guard_msgs (drop info) in #check @monotoneOn_of_continuousOn_of_selection
#guard_msgs (drop info) in #check @tendsto_inv_apply_smul_nhds_projectiveJoin_iff

#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.CuspAtFinite
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.CuspAtInfinity
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.Puncture
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.exists_eq_vadd_deck_sphere
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.exists_stable_root_iff_segmentClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.exists_stable_root_iff_visiblePuncture
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.markingEquiv
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.marking_smul
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.marking_twist_and_inverse
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.segmentClear_iff_no_hole_on_open_geodesic
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_bundle_iff_clear_and_no_crossings
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_bundle_iff_geodesic_misses_cuts
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_objects_of_clear_root
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisibleCuspAtInfinity
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.VisiblePuncture
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.bijective_enlarge_puncture
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.cayley_halfTurnUHP
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.contractibleSpace_slitDomain
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.deck_smul_puncture_eq_of_shift_eq
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_cusp_contains_section
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_cusp_visible_iff_mem_sheet
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_cut_time
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_puncture_contains_slitSection
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_visibleCuspAtFinite
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_visibleCuspAtInfinity_iff
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.existsUnique_visiblePuncture_iff_segmentClear
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.exists_ball_disjoint_other_cuts
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.exists_deckPerm_eq_puncture
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.exists_equiv_sheet_visibleCusp
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.exists_slitCover_sheetProduct
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.finite_cuts_meeting_compact
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.finite_cuts_meeting_geodesic
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.liftedAngle_cayley_halfTurn
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.meridian_smul_puncture_eq_iff
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.pairwise_geodesicCutLabels
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.sightPath_cut_time_unique
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.sightPath_notMem_target_cut_of_start
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.transportCusp
#guard_msgs (drop info) in #check @AlgebraicGeometry.K3.PicardRankOne.visiblePuncture_deckPerm_iff
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.finrank_end_of_isStable
#guard_msgs (drop info) in #check @CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.isSphericalObject_of_isStable_of_euler_self_eq_two
#guard_msgs (drop info) in #check @TileGallery.cuttingWord_smul_eq_iff_nil
#guard_msgs (drop info) in #check @TileGallery.stabilizer_le_zpowers_of_meridian
