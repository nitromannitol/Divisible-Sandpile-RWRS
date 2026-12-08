module

public import RWRS.Support.ClassLiftNetwork
public import RWRS.Support.RootedClassTotalMap
public import RWRS.Support.RootedClassStationarityTransfer

@[expose] public section

/-!
A measurable section of the realized rooted-ball class map and its induced laws.
-/

namespace RWRS.Support

open MeasureTheory ProbabilityTheory

theorem measurable_classBallPrefix (r : ℕ) :
    Measurable fun c : RootedBallClass => classBallPrefix c r := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply (i : ℕ)).comp measurable_subtype_coe

theorem measurable_classLiftNeighbors (i : ℕ) :
    Measurable fun c : RootedBallClass => classLiftNeighbors c i := by
  let f : BallPrefix (i + 1) → List ℕ := fun p =>
    let s := (prefixStage (i + 1) p).stage
    (List.range s.size).filter (stageEdge s i)
  exact (measurable_of_countable f).comp (measurable_classBallPrefix (i + 1))

theorem measurable_classLiftNet : Measurable classLiftNet := by
  exact (Measurable.of_eval measurable_classLiftNeighbors).prodMk
    (measurable_const.prodMk measurable_const)

/-- The Borel section chooses a connected labelled representative of each realized class. -/
noncomputable def classSection (c : RootedBallClass) : GoodNet :=
  ⟨classLiftNet c, classLiftNet_good c⟩

theorem measurable_classSection : Measurable classSection :=
  measurable_classLiftNet.subtype_mk

theorem goodNetClass_classSection (c : RootedBallClass) :
    goodNetClass (classSection c) = c :=
  Subtype.ext (classLiftNet_types c)

/-- Lift a rooted-class law through the measurable choice of labels. -/
noncomputable def rootedClassLiftLaw (μ : Measure RootedBallClass) : Measure (Net 0) :=
  μ.map classLiftNet

theorem isProbabilityMeasure_rootedClassLiftLaw (μ : Measure RootedBallClass)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (rootedClassLiftLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_classLiftNet.aemeasurable).2 inferInstance

theorem ae_good_rootedClassLiftLaw (μ : Measure RootedBallClass) :
    ∀ᵐ N ∂(rootedClassLiftLaw μ), NetGood N :=
  (ae_map_iff measurable_classLiftNet.aemeasurable measurableSet_netGood).mpr
    (Filter.Eventually.of_forall classLiftNet_good)

/-- The class projection of the lift recovers the source law. -/
theorem goodNetClassLaw_rootedClassLiftLaw (μ : Measure RootedBallClass)
    [IsProbabilityMeasure μ] : goodNetClassLaw (rootedClassLiftLaw μ) = μ := by
  have hex : ∃ c : RootedBallClass, True :=
    (show ∀ᵐ _c ∂μ, True from Filter.Eventually.of_forall fun _ => trivial).exists
  obtain ⟨c₀, _⟩ := hex
  let N₀ := classSection c₀
  rw [goodNetClassLaw_eq_map_total N₀ _ (ae_good_rootedClassLiftLaw μ), rootedClassLiftLaw,
    Measure.map_map (measurable_goodNetClassTotal N₀) measurable_classLiftNet]
  have hcomp : goodNetClassTotal N₀ ∘ classLiftNet = id := by
    funext c
    change goodNetClassTotal N₀ (classSection c).1 = c
    rw [goodNetClassTotal_of_good, goodNetClass_classSection]
  rw [hcomp, Measure.map_id]

/-- Every probability law on realized rooted classes has a connected labelled probability lift. -/
theorem exists_goodNetClass_lift (μ : Measure RootedBallClass)
    [IsProbabilityMeasure μ] :
    ∃ Q : Measure (Net 0), IsProbabilityMeasure Q ∧
      (∀ᵐ N ∂Q, NetGood N) ∧ goodNetClassLaw Q = μ :=
  ⟨rootedClassLiftLaw μ, isProbabilityMeasure_rootedClassLiftLaw μ,
    ae_good_rootedClassLiftLaw μ, goodNetClassLaw_rootedClassLiftLaw μ⟩

theorem isStationaryNet_rootedClassLiftLaw (μ : Measure RootedBallClass)
    [IsProbabilityMeasure μ] (h : classRerootKernel ∘ₘ μ = μ) :
    IsStationaryNet (rootedClassLiftLaw μ) := by
  apply isStationaryNet_of_goodNetClassLaw _ (ae_good_rootedClassLiftLaw μ)
  rwa [goodNetClassLaw_rootedClassLiftLaw]

end RWRS.Support
