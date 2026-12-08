module

public import RWRS.Support.MarkedClassInvariant

@[expose] public section

/-!
Transport of conditional expectations from the labelled graph σ-algebra to rooted classes.
-/

namespace RWRS.Support

open MeasureTheory

/-- Conditional expectation on marked classes pulls back to conditional expectation given
the invariant graph σ-algebra. The two conditioning σ-algebras agree on their events
up to null sets under a law supported on connected networks. -/
theorem condExp_markedRootedClassLaw_pullback (N₀ : GoodNet) (R : Measure (Net 1))
    [IsProbabilityMeasure R] (hR : ∀ᵐ M ∂ R, NetGood (forgetMarks M))
    {f : MarkedRootedClass → ℝ} (hf : Integrable f (markedRootedClassLaw R)) :
    ((markedRootedClassLaw R)[f | markedClassInvariantSigma N₀] ∘ markedRootedClass)
      =ᵐ[R] R[f ∘ markedRootedClass | graphInvariantSigma 1] := by
  let S := markedRootedClassLaw R
  let H := S[f | markedClassInvariantSigma N₀]
  have : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff measurable_markedRootedClass.aemeasurable).2
      inferInstance
  have hm : markedClassInvariantSigma N₀ ≤ (inferInstance : MeasurableSpace MarkedRootedClass) :=
    markedClassInvariantSigma_le N₀
  have hH : Integrable H S := integrable_condExp
  have hHcomp : Integrable (H ∘ markedRootedClass) R :=
    hH.comp_measurable measurable_markedRootedClass
  have hHsm : StronglyMeasurable[markedClassInvariantSigma N₀] H := stronglyMeasurable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq graphInvariantSigma_le_ambient
    (hf.comp_measurable measurable_markedRootedClass)
    (fun _ _ _ => hHcomp.integrableOn) ?_
    (hHsm.comp_measurable (measurable_markedRootedClass_invariant N₀)).aestronglyMeasurable
  intro A hA _
  obtain ⟨D, hD, hDA⟩ := exists_markedClassInvariant_event_ae N₀ R hR hA
  have hD₀ : MeasurableSet D := hm _ hD
  calc
    (∫ M in A, H (markedRootedClass M) ∂ R) =
        ∫ M in markedRootedClass ⁻¹' D, H (markedRootedClass M) ∂ R :=
      setIntegral_congr_set hDA.symm
    _ = ∫ c in D, H c ∂ S :=
      (setIntegral_map hD₀ hH.aestronglyMeasurable measurable_markedRootedClass.aemeasurable).symm
    _ = ∫ c in D, f c ∂ S := setIntegral_condExp hm hf hD
    _ = ∫ M in markedRootedClass ⁻¹' D, f (markedRootedClass M) ∂ R :=
      setIntegral_map hD₀ hf.aestronglyMeasurable measurable_markedRootedClass.aemeasurable
    _ = ∫ M in A, f (markedRootedClass M) ∂ R := setIntegral_congr_set hDA

/-- The pullback identity for the actual stabilization event. -/
theorem condExp_markedClassStabilizes_pullback (N₀ : GoodNet) (R : Measure (Net 1))
    [IsProbabilityMeasure R] (hR : ∀ᵐ M ∂ R, NetGood (forgetMarks M)) :
    ((markedRootedClassLaw R)[markedClassStabilizes.indicator (fun _ => (1 : ℝ)) |
          markedClassInvariantSigma N₀] ∘ markedRootedClass)
      =ᵐ[R] R[{M : Net 1 | Stabilizes (netGraph M) (netConfig M)}.indicator
        (fun _ => (1 : ℝ)) | graphInvariantSigma 1] := by
  have : IsProbabilityMeasure (markedRootedClassLaw R) :=
    (Measure.isProbabilityMeasure_map_iff measurable_markedRootedClass.aemeasurable).2
      inferInstance
  have hf : Integrable (markedClassStabilizes.indicator (fun _ => (1 : ℝ)))
      (markedRootedClassLaw R) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_markedClassStabilizes
  have hcomp : markedClassStabilizes.indicator (fun _ => (1 : ℝ)) ∘ markedRootedClass =
      {M : Net 1 | Stabilizes (netGraph M) (netConfig M)}.indicator (fun _ => (1 : ℝ)) := by
    funext M
    have hmem : markedRootedClass M ∈ markedClassStabilizes ↔
        Stabilizes (netGraph M) (netConfig M) := by
      change M ∈ markedRootedClass ⁻¹' markedClassStabilizes ↔ _
      rw [preimage_markedClassStabilizes]
      rfl
    dsimp only [Function.comp_apply]
    by_cases hM : Stabilizes (netGraph M) (netConfig M)
    · have hset : M ∈ {M : Net 1 | Stabilizes (netGraph M) (netConfig M)} := hM
      rw [Set.indicator_of_mem (hmem.mpr hM), Set.indicator_of_mem hset]
    · have hset : M ∉ {M : Net 1 | Stabilizes (netGraph M) (netConfig M)} := hM
      rw [Set.indicator_of_notMem (fun h => hM (hmem.mp h)), Set.indicator_of_notMem hset]
  have h := condExp_markedRootedClassLaw_pullback N₀ R hR hf
  rw [hcomp] at h
  exact h

end RWRS.Support
