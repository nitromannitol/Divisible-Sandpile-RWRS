module

public import RWRS.Support.RootedBallCode
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# Marked rooted ball patterns

A marked pattern records a finite rooted graph and an integer at each vertex.
Its matching event requires one enumeration witnessing both the graph and the
quantized marks.
-/

namespace RWRS.Support

open MeasureTheory

/-- A finite rooted graph with an integer mark at each vertex. -/
abbrev MarkedBallPattern := Σ c : RootedFiniteGraph, Fin c.1 → ℤ

/-- A rooted ball matches a pattern at the given dyadic precision. -/
def NetMarkedBallMatches (N : Net 1) (r k : ℕ) (p : MarkedBallPattern) : Prop :=
  ∃ e : Fin p.1.1 → ℕ, Function.Injective e ∧
    netRoot N = e p.1.2.1 ∧
    (∀ v : ℕ, v ∈ netBallSet N r ↔ ∃ i, e i = v) ∧
    (∀ i j, (netGraph N).Adj (e i) (e j) ↔ p.1.2.2 i j = true) ∧
    (∀ i, Int.floor ((2 : ℝ) ^ k * netMark N (e i) 0) = p.2 i)

/-- Matching a marked ball pattern is a measurable event. -/
theorem measurableSet_netMarkedBallMatches (r k : ℕ) (p : MarkedBallPattern) :
    MeasurableSet {N : Net 1 | NetMarkedBallMatches N r k p} := by
  classical
  have heq : {N : Net 1 | NetMarkedBallMatches N r k p} =
      ⋃ e : Fin p.1.1 → ℕ, {N : Net 1 | Function.Injective e ∧
        netRoot N = e p.1.2.1 ∧
        (∀ v : ℕ, v ∈ netBallSet N r ↔ ∃ i, e i = v) ∧
        (∀ i j, (netGraph N).Adj (e i) (e j) ↔ p.1.2.2 i j = true) ∧
        (∀ i, Int.floor ((2 : ℝ) ^ k * netMark N (e i) 0) = p.2 i)} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, NetMarkedBallMatches]
  rw [heq]
  refine MeasurableSet.iUnion fun e => ?_
  by_cases hinj : Function.Injective e
  · have hr : MeasurableSet {N : Net 1 | netRoot N = e p.1.2.1} := by
      exact measurable_netRoot (measurableSet_singleton _)
    have hv : MeasurableSet {N : Net 1 |
        ∀ v : ℕ, v ∈ netBallSet N r ↔ ∃ i, e i = v} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun v => ?_
      by_cases h : ∃ i, e i = v
      · simpa only [h, iff_true] using (measurableSet_mem_netBallSet (m := 1) v r)
      · simpa [h, Set.compl_ofPred] using (measurableSet_mem_netBallSet (m := 1) v r).compl
    have ha : MeasurableSet {N : Net 1 |
        ∀ i j, (netGraph N).Adj (e i) (e j) ↔ p.1.2.2 i j = true} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases h : p.1.2.2 i j = true
      · simpa only [h, iff_true] using (measurableSet_adj (m := 1) (e i) (e j))
      · simpa [h, Set.compl_ofPred] using (measurableSet_adj (m := 1) (e i) (e j)).compl
    have hm : MeasurableSet {N : Net 1 |
        ∀ i, Int.floor ((2 : ℝ) ^ k * netMark N (e i) 0) = p.2 i} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      have hmark : Measurable fun N : Net 1 => netMark N (e i) 0 :=
        (measurable_pi_apply (0 : Fin 1)).comp
          ((measurable_pi_apply (e i)).comp (measurable_snd.comp measurable_snd))
      exact ((hmark.const_mul _).floor) (measurableSet_singleton _)
    simpa only [hinj, true_and, Set.ofPred_and] using hr.inter (hv.inter (ha.inter hm))
  · simp only [hinj, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

/-- Every rooted network ball has a marked pattern at any dyadic precision. -/
theorem exists_netMarkedBallMatches (N : Net 1) (r k : ℕ) :
    ∃ p : MarkedBallPattern, NetMarkedBallMatches N r k p := by
  obtain ⟨c, e, hi, hr, hv, ha⟩ := exists_netBallMatches N r
  exact ⟨⟨c, fun i => Int.floor ((2 : ℝ) ^ k * netMark N (e i) 0)⟩,
    e, hi, hr, hv, ha, fun _ => rfl⟩

end RWRS.Support
