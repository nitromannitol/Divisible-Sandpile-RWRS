module

public import RWRS.Support.ClassLiftLaw
public import RWRS.Support.MarkedClassCondExp
public import RWRS.StationaryTheorems

@[expose] public section

/-!
Stationary zero–one and phase laws on the realized rooted graph classes.
-/

namespace RWRS.Support

open MeasureTheory ProbabilityTheory

/-- The marked class law with conditionally independent marks of common law ν. -/
noncomputable def rootedClassMarkIid (μ : Measure RootedBallClass) (ν : Measure ℝ) :
    Measure MarkedRootedClass :=
  markedRootedClassLaw (markIid (rootedClassLiftLaw μ) ν)

/-- The i.i.d. marked class law is the same for any connected labelled lift. -/
theorem rootedClassMarkIid_eq_of_lift (μ : Measure RootedBallClass) [IsProbabilityMeasure μ]
    (Q : Measure (Net 0)) [IsProbabilityMeasure Q] (hQ : ∀ᵐ N ∂Q, NetGood N)
    (hclass : goodNetClassLaw Q = μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    rootedClassMarkIid μ ν = markedRootedClassLaw (markIid Q ν) := by
  let := isProbabilityMeasure_rootedClassLiftLaw μ
  apply markedRootedClassLaw_markIid_eq_of_classLaw_eq _ _ (ae_good_rootedClassLiftLaw μ) hQ
  rw [goodNetClassLaw_rootedClassLiftLaw, hclass]

theorem map_markedClassGraph_rootedClassMarkIid (N₀ : GoodNet)
    (μ : Measure RootedBallClass) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (rootedClassMarkIid μ ν).map (markedClassGraph N₀) = μ := by
  let := isProbabilityMeasure_rootedClassLiftLaw μ
  rw [rootedClassMarkIid, map_markedClassGraph_markIid N₀ _ (ae_good_rootedClassLiftLaw μ),
    goodNetClassLaw_rootedClassLiftLaw]

private theorem nonempty_classes_of_probability (μ : Measure RootedBallClass)
    [IsProbabilityMeasure μ] : Nonempty RootedBallClass := by
  obtain ⟨c, _⟩ :=
    (show ∀ᵐ _c ∂μ, True from Filter.Eventually.of_forall fun _ => trivial).exists
  exact ⟨c⟩

/-- A default value for the total graph map on disconnected codes, which have zero
probability under the lifted marked law. -/
noncomputable def classLawDefault (μ : Measure RootedBallClass) [IsProbabilityMeasure μ] :
    GoodNet :=
  classSection (Classical.choice (nonempty_classes_of_probability μ))

/-- The class version of the conditional zero–one law. Its conditioning reads the
underlying graph only, with the same rerooting-invariant events. -/
theorem zeroOneStationary_rootedClass (μ : Measure RootedBallClass) [IsProbabilityMeasure μ]
    (hstat : classRerootKernel ∘ₘ μ = μ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    let P := rootedClassMarkIid μ ν
    let I := markedClassInvariantSigma (classLawDefault μ)
    let p := P[markedClassStabilizes.indicator (fun _ => (1 : ℝ)) | I]
    ∀ᵐ c ∂P, p c = 0 ∨ p c = 1 := by
  let Q := rootedClassLiftLaw μ
  let : IsProbabilityMeasure Q := isProbabilityMeasure_rootedClassLiftLaw μ
  let R := markIid Q ν
  let : IsProbabilityMeasure R := isProbabilityMeasure_markIid Q ν
  let P := markedRootedClassLaw R
  let N₀ := classLawDefault μ
  let p := P[markedClassStabilizes.indicator (fun _ => (1 : ℝ)) |
    markedClassInvariantSigma N₀]
  change ∀ᵐ c ∂P, p c = 0 ∨ p c = 1
  have hgood : ∀ᵐ N ∂Q, NetGood N := ae_good_rootedClassLiftLaw μ
  have hqstat : IsStationaryNet Q := isStationaryNet_rootedClassLiftLaw μ hstat
  have hR : ∀ᵐ M ∂ R, NetGood (forgetMarks M) := ae_good_forgetMarks_markIid Q hgood ν
  have hcond := condExp_markedClassStabilizes_pullback N₀ R hR
  have hzero := RWRS.zeroOneStationary Q inferInstance hgood hqstat ν inferInstance
  have hpm : Measurable p :=
    (stronglyMeasurable_condExp : StronglyMeasurable[markedClassInvariantSigma N₀] p).measurable.mono
      (markedClassInvariantSigma_le N₀) le_rfl
  have hmeas (z : ℝ) : MeasurableSet {c | p c = z} :=
    hpm (measurableSet_singleton z)
  apply (ae_map_iff (μ := R) measurable_markedRootedClass.aemeasurable
    ((hmeas 0).union (hmeas 1))).mpr
  filter_upwards [hcond, hzero] with M hM hz
  change p (markedRootedClass M) = _ at hM
  change p (markedRootedClass M) = 0 ∨ p (markedRootedClass M) = 1
  rw [hM]
  exact hz

/-- The class version of the stationary phase result, with the source weighted
root-mass integrability premise read on marked classes. -/
theorem stationaryPhase_rootedClass (μ : Measure RootedBallClass) [IsProbabilityMeasure μ]
    (hstat : classRerootKernel ∘ₘ μ = μ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hdet : HasExtMean ν)
    (hint : Integrable (fun c => |markedClassWeightedMass c|) (rootedClassMarkIid μ ν)) :
    (1 < extMean ν → rootedClassMarkIid μ ν markedClassStabilizes = 0) ∧
    (extMean ν < 1 → rootedClassMarkIid μ ν markedClassStabilizes = 1) := by
  let Q := rootedClassLiftLaw μ
  let : IsProbabilityMeasure Q := isProbabilityMeasure_rootedClassLiftLaw μ
  have hgood : ∀ᵐ N ∂Q, NetGood N := ae_good_rootedClassLiftLaw μ
  have hqstat : IsStationaryNet Q := isStationaryNet_rootedClassLiftLaw μ hstat
  have hint' : Integrable (fun M => |netWeightedMass M|) (markIid Q ν) :=
    (integrable_markedClassWeightedMass_iff (markIid Q ν)).mp hint
  rw [rootedClassMarkIid, markedRootedClassLaw_stabilizes]
  exact RWRS.stationaryPhase Q inferInstance hgood hqstat ν inferInstance hdet hint'

end RWRS.Support
