module

public import RWRS.Support.MarkedClassObservables
public import RWRS.Support.ClassInvariantPullback

@[expose] public section

/-!
Invariant graph events on marked classes and their pullbacks to labelled networks.
-/

namespace RWRS.Support

open MeasureTheory

/-- The conditioning σ-algebra reads only the underlying rerooting-invariant graph events. -/
@[reducible] noncomputable def markedClassInvariantSigma (N₀ : GoodNet) : MeasurableSpace MarkedRootedClass :=
  MeasurableSpace.comap (markedClassGraph N₀) rootedClassInvariantSigma

theorem markedClassInvariantSigma_le (N₀ : GoodNet) :
    markedClassInvariantSigma N₀ ≤ (inferInstance : MeasurableSpace MarkedRootedClass) :=
  (MeasurableSpace.comap_mono rootedClassInvariantSigma_le).trans
    (measurable_markedClassGraph N₀).comap_le

theorem measurable_goodNetClassTotal_invariant (N₀ : GoodNet) :
    Measurable[invariantSigma 0, rootedClassInvariantSigma] (goodNetClassTotal N₀) := by
  intro D hD
  classical
  by_cases h₀ : goodNetClass N₀ ∈ D
  · have hpre : goodNetClassTotal N₀ ⁻¹' D = (classInvariantLift Dᶜ)ᶜ := by
      ext N
      change goodNetClassTotal N₀ N ∈ D ↔ ¬N ∈ classInvariantLift Dᶜ
      by_cases hN : NetGood N
      · rw [goodNetClassTotal_of_good N₀ ⟨N, hN⟩, mem_classInvariantLift_iff Dᶜ ⟨N, hN⟩]
        exact not_not.symm
      · rw [goodNetClassTotal_of_not_good N₀ hN]
        exact ⟨fun _ ⟨hN', _⟩ => hN hN', fun _ => h₀⟩
    rw [hpre]
    exact (measurableSet_classInvariantLift hD.compl).compl
  · have hpre : goodNetClassTotal N₀ ⁻¹' D = classInvariantLift D := by
      ext N
      change goodNetClassTotal N₀ N ∈ D ↔ N ∈ classInvariantLift D
      by_cases hN : NetGood N
      · rw [goodNetClassTotal_of_good N₀ ⟨N, hN⟩, mem_classInvariantLift_iff D ⟨N, hN⟩]
      · rw [goodNetClassTotal_of_not_good N₀ hN]
        exact ⟨fun h => (h₀ h).elim, fun ⟨hN', _⟩ => (hN hN').elim⟩
    rw [hpre]
    exact measurableSet_classInvariantLift hD

/-- Pullback of a class conditioning event is a labelled graph conditioning event. -/
theorem measurable_markedRootedClass_invariant (N₀ : GoodNet) :
    Measurable[graphInvariantSigma 1, markedClassInvariantSigma N₀] markedRootedClass := by
  apply measurable_comap_iff.mpr
  exact (measurable_goodNetClassTotal_invariant N₀).comp (comap_measurable forgetMarks)

/-- On supported laws, every labelled graph conditioning event is a class event up to null sets. -/
theorem exists_markedClassInvariant_event_ae (N₀ : GoodNet) (R : Measure (Net 1))
    (hR : ∀ᵐ M ∂ R, NetGood (forgetMarks M)) {A : Set (Net 1)}
    (hA : MeasurableSet[graphInvariantSigma 1] A) :
    ∃ D : Set MarkedRootedClass, MeasurableSet[markedClassInvariantSigma N₀] D ∧
      markedRootedClass ⁻¹' D =ᵐ[R] A := by
  obtain ⟨B, hB, rfl⟩ := hA
  obtain ⟨C, hC, hdesc⟩ := exists_classInvariant_event hB
  refine ⟨markedClassGraph N₀ ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
  filter_upwards [hR] with M hM
  apply propext
  change markedClassGraph N₀ (markedRootedClass M) ∈ C ↔ forgetMarks M ∈ B
  rw [markedClassGraph_mk, goodNetClassTotal_of_good N₀ ⟨forgetMarks M, hM⟩]
  exact (hdesc ⟨forgetMarks M, hM⟩).symm

theorem ae_good_forgetMarks_markIid (Q : Measure (Net 0)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ N ∂ Q, NetGood N) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ M ∂ (markIid Q ν), NetGood (forgetMarks M) := by
  have h := hQ
  rw [← map_forgetMarks_markIid Q ν] at h
  exact (ae_map_iff measurable_forgetMarks.aemeasurable measurableSet_netGood).mp h

end RWRS.Support
