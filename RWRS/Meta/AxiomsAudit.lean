module

public import RWRS.MainTheorems
public import RWRS.StationaryTheorems
public import RWRS.Support.RootedClassStationaryTheorems
public import RWRS.Support.MarkedClassPattern

@[expose] public section

/-!
# Axioms audit

Building this module prints the axiom dependencies of the three main theorems
of `RWRS/MainTheorems.lean` and of the stationary zero-one law and phase
result of `RWRS/StationaryTheorems.lean`, which take no ergodic decomposition
hypothesis.  Each must report exactly the three standard foundational axioms of
Mathlib: `propext`, `Classical.choice`, `Quot.sound`.

The results the paper cites without proof are not axioms here: each is a
`Prop` in `RWRS/External/` and is proved in this repository.  The one that
frozen statements carry as a hypothesis, the ergodic decomposition, is
discharged in `RWRS/StationaryTheorems.lean`.

This file is not imported by the library root; the report runs when it is built
explicitly (`lake build RWRS.Meta.AxiomsAudit`), as continuous integration
does on every push.
-/

#print axioms RWRS.optimalStopping
#print axioms RWRS.explosion
#print axioms RWRS.stabilization
#print axioms RWRS.zeroOneStationary
#print axioms RWRS.stationaryPhase

-- Stationary laws on rooted classes
#print axioms RWRS.Support.rootedClassMarkIid
#print axioms RWRS.Support.rootedClassMarkIid_eq_of_lift
#print axioms RWRS.Support.map_markedClassGraph_rootedClassMarkIid
#print axioms RWRS.Support.classLawDefault
#print axioms RWRS.Support.zeroOneStationary_rootedClass
#print axioms RWRS.Support.stationaryPhase_rootedClass
#print axioms RWRS.Support.isTopologicalBasis_rootedBallClass_cylinders
#print axioms RWRS.Support.rootedBallClass_measurableSpace_eq_borel
#print axioms RWRS.Support.exists_goodNetClass_lift
#print axioms RWRS.Support.condExp_markedRootedClassLaw_pullback

-- Dyadic pattern tests on marked rooted classes
#print axioms RWRS.Support.NetMarkedBallMatches
#print axioms RWRS.Support.measurableSet_netMarkedBallMatches
#print axioms RWRS.Support.exists_netMarkedBallMatches
#print axioms RWRS.Support.netMarkedBallMatches_iff_of_netIso
#print axioms RWRS.Support.markedClassBallPattern
#print axioms RWRS.Support.preimage_markedClassBallPattern
#print axioms RWRS.Support.measurableSet_markedClassBallPattern
#print axioms RWRS.Support.exists_markedClassBallPattern
