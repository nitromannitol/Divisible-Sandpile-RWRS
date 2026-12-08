module

public import RWRS.Support.MarkedBallPattern
public import RWRS.Support.MarkedClassLaw
public import RWRS.Support.RootedBallIsomorphism
public import RWRS.Support.ErgFinal

@[expose] public section

/-!
# Marked ball patterns on rooted classes

Finite marked ball tests descend to measurable events on rooted marked
isomorphism classes.
-/

namespace RWRS.Support

open MeasureTheory

private theorem netMarkedBallMatches_of_netIso {N N' : Net 1} (h : NetIso N N')
    {r k : ℕ} {p : MarkedBallPattern} (hm : NetMarkedBallMatches N r k p) :
    NetMarkedBallMatches N' r k p := by
  obtain ⟨φ, hadj, hroot, hmark⟩ := h
  obtain ⟨e, he, heroot, heball, headj, hemark⟩ := hm
  refine ⟨φ ∘ e, φ.injective.comp he, ?_, ?_, ?_, ?_⟩
  · exact hroot.symm.trans (congrArg φ heroot)
  · intro v
    constructor
    · intro hv
      have hu : φ.symm v ∈ netBallSet N r := by
        apply (mem_netBallSet_iso hadj hroot r (φ.symm v)).2
        simpa only [Equiv.apply_symm_apply] using hv
      obtain ⟨i, hi⟩ := (heball (φ.symm v)).1 hu
      refine ⟨i, ?_⟩
      change φ (e i) = v
      rw [hi, Equiv.apply_symm_apply]
    · rintro ⟨i, hi⟩
      have hu : e i ∈ netBallSet N r := (heball (e i)).2 ⟨i, rfl⟩
      have hv := (mem_netBallSet_iso hadj hroot r (e i)).1 hu
      change φ (e i) = v at hi
      rw [← hi]
      exact hv
  · intro i j
    exact (hadj (e i) (e j)).symm.trans (headj i j)
  · intro i
    change Int.floor ((2 : ℝ) ^ k * netMark N' (φ (e i)) 0) = p.2 i
    rw [← congrFun (hmark (e i)) 0]
    exact hemark i

/-- Rooted marked isomorphisms preserve marked ball patterns. -/
theorem netMarkedBallMatches_iff_of_netIso {N N' : Net 1} (h : NetIso N N')
    (r k : ℕ) (p : MarkedBallPattern) :
    NetMarkedBallMatches N r k p ↔ NetMarkedBallMatches N' r k p :=
  ⟨netMarkedBallMatches_of_netIso h, netMarkedBallMatches_of_netIso (netIso_symm h)⟩

/-- The rooted marked classes whose radius ball matches a given pattern. -/
def markedClassBallPattern (r k : ℕ) (p : MarkedBallPattern) : Set MarkedRootedClass :=
  markedRootedClass '' {N : Net 1 | NetMarkedBallMatches N r k p}

/-- The labelled preimage of a class pattern is exactly the original pattern event. -/
theorem preimage_markedClassBallPattern (r k : ℕ) (p : MarkedBallPattern) :
    markedRootedClass ⁻¹' markedClassBallPattern r k p =
      {N : Net 1 | NetMarkedBallMatches N r k p} := by
  ext N
  constructor
  · rintro ⟨N', hN', heq⟩
    exact (netMarkedBallMatches_iff_of_netIso (Quotient.exact heq) r k p).mp hN'
  · intro hN
    exact ⟨N, hN, rfl⟩

/-- Every marked ball pattern gives a measurable class event. -/
theorem measurableSet_markedClassBallPattern (r k : ℕ) (p : MarkedBallPattern) :
    MeasurableSet (markedClassBallPattern r k p) := by
  change MeasurableSet (markedRootedClass ⁻¹' markedClassBallPattern r k p)
  rw [preimage_markedClassBallPattern]
  exact measurableSet_netMarkedBallMatches r k p

/-- Every marked rooted class matches some pattern at each radius and precision. -/
theorem exists_markedClassBallPattern (C : MarkedRootedClass) (r k : ℕ) :
    ∃ p : MarkedBallPattern, C ∈ markedClassBallPattern r k p := by
  induction C using Quotient.inductionOn with
  | _ N =>
      obtain ⟨p, hp⟩ := exists_netMarkedBallMatches N r k
      exact ⟨p, N, hp, rfl⟩

end RWRS.Support
