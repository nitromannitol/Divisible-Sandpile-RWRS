module

public import RWRS.Support.MarkedClassLaw
public import RWRS.Support.ErgCondLaw

@[expose] public section

/-!
The graph, stabilization event, and degree-weighted mass of a marked class.
-/

namespace RWRS.Support

open MeasureTheory
open scoped ENNReal

theorem goodNetClassTotal_of_not_good (N₀ : GoodNet) {N : Net 0} (hN : ¬ NetGood N) :
    goodNetClassTotal N₀ N = goodNetClass N₀ := by
  apply Function.extend_apply' goodNetClass (fun _ => goodNetClass N₀)
  rintro ⟨M, hM⟩
  exact hN (hM ▸ M.property)

theorem goodNetClassTotal_eq_of_netIso (N₀ : GoodNet) {N N' : Net 0} (h : NetIso N N') :
    goodNetClassTotal N₀ N = goodNetClassTotal N₀ N' := by
  by_cases hN : NetGood N
  · have hN' := (netGood_iff_of_netIso h).mp hN
    rw [goodNetClassTotal_of_good N₀ ⟨N, hN⟩, goodNetClassTotal_of_good N₀ ⟨N', hN'⟩]
    exact (goodNetClass_eq_iff_netIso ⟨N, hN⟩ ⟨N', hN'⟩).mpr h
  · have hN' : ¬ NetGood N' := fun hN' => hN ((netGood_iff_of_netIso h).mpr hN')
    rw [goodNetClassTotal_of_not_good N₀ hN, goodNetClassTotal_of_not_good N₀ hN']

/-- Forget the marks of a connected marked class, using a default only off its good carrier. -/
noncomputable def markedClassGraph (N₀ : GoodNet) : MarkedRootedClass → RootedBallClass :=
  Quotient.lift (fun M => goodNetClassTotal N₀ (forgetMarks M))
    (fun _ _ h => goodNetClassTotal_eq_of_netIso N₀ (netIso_forgetMarks h))

theorem markedClassGraph_mk (N₀ : GoodNet) (M : Net 1) :
    markedClassGraph N₀ (markedRootedClass M) = goodNetClassTotal N₀ (forgetMarks M) :=
  rfl

theorem measurable_markedClassGraph (N₀ : GoodNet) : Measurable (markedClassGraph N₀) := by
  intro D hD
  exact ((measurable_goodNetClassTotal N₀).comp measurable_forgetMarks) hD

theorem map_markedClassGraph_markIid (N₀ : GoodNet)
    (Q : Measure (Net 0)) [IsProbabilityMeasure Q] (hQ : ∀ᵐ N ∂Q, NetGood N)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (markedRootedClassLaw (markIid Q ν)).map (markedClassGraph N₀) = goodNetClassLaw Q := by
  calc
    (markedRootedClassLaw (markIid Q ν)).map (markedClassGraph N₀) =
        (markIid Q ν).map (goodNetClassTotal N₀ ∘ forgetMarks) :=
      Measure.map_map (measurable_markedClassGraph N₀) measurable_markedRootedClass
    _ = ((markIid Q ν).map forgetMarks).map (goodNetClassTotal N₀) :=
      (Measure.map_map (measurable_goodNetClassTotal N₀) measurable_forgetMarks).symm
    _ = goodNetClassLaw Q := by
      rw [map_forgetMarks_markIid Q ν, goodNetClassLaw_eq_map_total N₀ Q hQ]

/-- The stabilization event on rooted marked classes. -/
def markedClassStabilizes : Set MarkedRootedClass :=
  markedRootedClass '' {M : Net 1 | Stabilizes (netGraph M) (netConfig M)}

theorem preimage_markedClassStabilizes :
    markedRootedClass ⁻¹' markedClassStabilizes =
      {M : Net 1 | Stabilizes (netGraph M) (netConfig M)} := by
  ext M
  constructor
  · rintro ⟨M', hM', heq⟩
    have hiso : NetIso M' M := Quotient.exact heq
    exact (netInvariantSet_stabilizes M' M hiso).mp hM'
  · intro hM
    exact ⟨M, hM, rfl⟩

theorem measurableSet_markedClassStabilizes : MeasurableSet markedClassStabilizes := by
  change MeasurableSet (markedRootedClass ⁻¹' markedClassStabilizes)
  rw [preimage_markedClassStabilizes]
  exact measurableSet_stabilizesNet

theorem markedRootedClassLaw_stabilizes (R : Measure (Net 1)) :
    markedRootedClassLaw R markedClassStabilizes =
      R {M : Net 1 | Stabilizes (netGraph M) (netConfig M)} := by
  rw [markedRootedClassLaw, Measure.map_apply measurable_markedRootedClass
    measurableSet_markedClassStabilizes, preimage_markedClassStabilizes]

/-- The source degree-weighted root mass, on the marked isomorphism class. -/
noncomputable def markedClassWeightedMass : MarkedRootedClass → ℝ :=
  Quotient.lift netWeightedMass (by
    rintro M M' ⟨e, hadj, hroot, hmark⟩
    have hd : (netGraph M).degree (netRoot M) = (netGraph M').degree (netRoot M') := by
      exact (netIso_degree (φ := e) hadj (netRoot M)).symm.trans
        (congrArg (fun i => (netGraph M').degree i) hroot)
    have hm := congrFun (hmark (netRoot M)) (0 : Fin 1)
    simp only [hroot] at hm
    change netMark M (netRoot M) 0 / ((netGraph M).degree (netRoot M) : ℝ) =
      netMark M' (netRoot M') 0 / ((netGraph M').degree (netRoot M') : ℝ)
    rw [hd, hm])

theorem measurable_markedClassWeightedMass : Measurable markedClassWeightedMass := by
  intro A hA
  have hm : Measurable netWeightedMass := by
    simpa only [netWeightedMassAt_zero] using measurable_netWeightedMassAt 0
  exact hm hA

theorem integrable_markedClassWeightedMass_iff (R : Measure (Net 1)) :
    Integrable (fun c => |markedClassWeightedMass c|) (markedRootedClassLaw R) ↔
      Integrable (fun M => |netWeightedMass M|) R :=
  integrable_map_measure measurable_markedClassWeightedMass.abs.aestronglyMeasurable
    measurable_markedRootedClass.aemeasurable

end RWRS.Support
