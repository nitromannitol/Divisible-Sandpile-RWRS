module

public import RWRS.Support.RootedClassTotalMap
public import RWRS.Support.RootedGraphClasses
public import RWRS.Support.ErgStab

@[expose] public section

/-!
I.i.d. marking on isomorphism classes of rooted networks.
-/

namespace RWRS.Support

open MeasureTheory
open scoped ENNReal

/-- The rooted marked isomorphism relation on labelled networks. -/
def markedRootedSetoid : Setoid (Net 1) where
  r := NetIso
  iseqv := ⟨fun M => ⟨Equiv.refl ℕ, fun _ _ => Iff.rfl, rfl, fun _ => rfl⟩,
    netIso_symm, by
      rintro M M' M'' ⟨e, he, hr, hm⟩ ⟨f, hf, hs, hn⟩
      refine ⟨e.trans f, fun i j => (he i j).trans (hf (e i) (e j)), ?_, ?_⟩
      · change f (e (netRoot M)) = netRoot M''
        rw [hr, hs]
      · intro i
        exact (hm i).trans (hn (e i))⟩

/-- Rooted isomorphism classes of one-mark networks. -/
def MarkedRootedClass := Quotient markedRootedSetoid

/-- Forget the vertex labels of a marked network. -/
def markedRootedClass (M : Net 1) : MarkedRootedClass := Quotient.mk markedRootedSetoid M

instance : MeasurableSpace MarkedRootedClass :=
  MeasurableSpace.map markedRootedClass inferInstance

theorem measurable_markedRootedClass : Measurable markedRootedClass :=
  fun _ hD => hD

theorem markedRootedClass_eq_of_netIso {M M' : Net 1} (h : NetIso M M') :
    markedRootedClass M = markedRootedClass M' :=
  Quotient.sound h

/-- The marked isomorphism-class law of a labelled marked-network law. -/
noncomputable def markedRootedClassLaw (R : Measure (Net 1)) : Measure MarkedRootedClass :=
  R.map markedRootedClass

/-- A measurable test of the marked class has a measurable mark average on unmarked classes. -/
theorem exists_markedClassAverage (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : MarkedRootedClass → ℝ≥0∞} (hf : Measurable f) :
    ∃ g : RootedBallClass → ℝ≥0∞, Measurable g ∧
      ∀ N : GoodNet, g (goodNetClass N) = markAvg ν (f ∘ markedRootedClass) N.1 := by
  apply exists_measurable_goodNetClass_factor_of_netIso
    (fun N => markAvg ν (f ∘ markedRootedClass) N.1)
  · exact (measurable_markAvg ν (hf.comp measurable_markedRootedClass)).comp
      measurable_subtype_coe
  · intro N N' hNN'
    apply markAvg_invariant ν (hf.comp measurable_markedRootedClass) _ N.1 N'.1 hNN'
    intro M M' h
    exact congrArg f (markedRootedClass_eq_of_netIso h)

/-- A measurable class average computes the integral for any supported labelled lift. -/
theorem lintegral_markedRootedClassLaw (Q : Measure (Net 0)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ N ∂Q, NetGood N) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : MarkedRootedClass → ℝ≥0∞} (hf : Measurable f)
    {g : RootedBallClass → ℝ≥0∞} (hg : Measurable g)
    (hfg : ∀ N : GoodNet, g (goodNetClass N) = markAvg ν (f ∘ markedRootedClass) N.1) :
    (∫⁻ c, f c ∂(markedRootedClassLaw (markIid Q ν))) =
      ∫⁻ c, g c ∂(goodNetClassLaw Q) := by
  obtain ⟨N₀, hN₀⟩ := hQ.exists
  rw [markedRootedClassLaw, lintegral_map hf measurable_markedRootedClass,
    lintegral_markIid Q ν (h := fun M => f (markedRootedClass M))
      (hf.comp measurable_markedRootedClass),
    goodNetClassLaw_eq_map_total ⟨N₀, hN₀⟩ Q hQ,
    lintegral_map hg (measurable_goodNetClassTotal ⟨N₀, hN₀⟩)]
  apply lintegral_congr_ae
  filter_upwards [hQ] with N hN
  rw [goodNetClassTotal_of_good ⟨N₀, hN₀⟩ ⟨N, hN⟩]
  exact (hfg ⟨N, hN⟩).symm

/-- The marked isomorphism-class law depends only on the unmarked class law and mark law. -/
theorem markedRootedClassLaw_markIid_eq_of_classLaw_eq
    (Q Q' : Measure (Net 0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (hQ : ∀ᵐ N ∂Q, NetGood N) (hQ' : ∀ᵐ N ∂Q', NetGood N)
    (hQQ' : goodNetClassLaw Q = goodNetClassLaw Q')
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    markedRootedClassLaw (markIid Q ν) = markedRootedClassLaw (markIid Q' ν) := by
  ext D hD
  have hf : Measurable (D.indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hD
  obtain ⟨g, hg, hfg⟩ := exists_markedClassAverage ν hf
  have hl := lintegral_markedRootedClassLaw Q hQ ν hf hg hfg
  have hr := lintegral_markedRootedClassLaw Q' hQ' ν hf hg hfg
  rw [hQQ'] at hl
  simpa only [lintegral_indicator_const hD, one_mul] using hl.trans hr.symm

end RWRS.Support
