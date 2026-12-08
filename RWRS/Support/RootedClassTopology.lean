module

public import RWRS.Support.RootedBallDescent
public import RWRS.Support.RootedBallProjection
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

/-!
# Local topology of rooted ball classes

On realized rooted ball sequences, the type at one radius determines all
smaller types. Single-radius cylinders therefore form a basis for the subtype
product topology, whose Borel structure is the existing measurable structure.
-/

namespace RWRS.Support

open Set TopologicalSpace MeasureTheory

/-- A rooted ball isomorphism transports finite rooted graph codes. -/
theorem RootedBallIso.netBallMatches {m : ℕ} {N N' : Net m} {r : ℕ}
    (φ : RootedBallIso N N' r) {c : RootedFiniteGraph}
    (h : NetBallMatches N r c) : NetBallMatches N' r c := by
  obtain ⟨e, he, heroot, heball, headj⟩ := h
  let f : Fin c.1 → netBallSet N r :=
    fun i => ⟨e i, (heball (e i)).2 ⟨i, rfl⟩⟩
  refine ⟨fun i => (φ.1 (f i) : ℕ), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply he
    exact congrArg Subtype.val (φ.1.injective (Subtype.ext hij))
  · have hroot : f c.2.1 = ⟨netRoot N, netRoot_mem_netBallSet N r⟩ :=
      Subtype.ext heroot.symm
    change netRoot N' = (φ.1 (f c.2.1) : ℕ)
    rw [hroot]
    exact φ.2.1.symm
  · intro v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := (heball (φ.1.symm ⟨v, hv⟩)).1
        (φ.1.symm ⟨v, hv⟩).property
      have hi' : f i = φ.1.symm ⟨v, hv⟩ := Subtype.ext hi
      refine ⟨i, ?_⟩
      change (φ.1 (f i) : ℕ) = v
      rw [hi', Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩
      exact (φ.1 (f i)).property
  · intro i j
    exact (φ.2.2 (f i) (f j)).symm.trans (headj i j)

/-- Isomorphic rooted balls have the same canonical type. -/
theorem RootedBallIso.netBallType_eq {m : ℕ} {N N' : Net m} {r : ℕ}
    (φ : RootedBallIso N N' r) : netBallType N r = netBallType N' r :=
  netBallType_eq_of_matches_iff r fun _ => ⟨φ.netBallMatches, φ.symm.netBallMatches⟩

/-- Equality of types at a radius entails equality at every smaller radius. -/
theorem netBallType_eq_of_le {m : ℕ} {N N' : Net m} {s r : ℕ}
    (hs : s ≤ r) (h : netBallType N r = netBallType N' r) :
    netBallType N s = netBallType N' s := by
  obtain ⟨φ⟩ := nonempty_rootedBallIso_of_netBallType_eq h
  exact (φ.restrict hs).netBallType_eq

/-- On realized sequences, a later coordinate determines every earlier one. -/
theorem rootedBallClass_apply_eq_of_le {c d : RootedBallClass} {s r : ℕ}
    (hs : s ≤ r) (h : c.1 r = d.1 r) : c.1 s = d.1 s := by
  obtain ⟨N, hN⟩ := c.2
  obtain ⟨N', hN'⟩ := d.2
  have h' : netBallType N.1 r = netBallType N'.1 r := by
    change goodNetBallTypes N r = goodNetBallTypes N' r
    rw [hN, hN']
    exact h
  change c.1 s = d.1 s
  rw [← hN, ← hN']
  exact netBallType_eq_of_le hs h'

/-- The single-radius cylinders form a basis of the realized subtype topology. -/
theorem isTopologicalBasis_rootedBallClass_cylinders :
    IsTopologicalBasis (Set.range fun p : ℕ × ℕ =>
      {c : RootedBallClass | c.1 p.1 = p.2}) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro u ⟨⟨r, k⟩, rfl⟩
    change IsOpen ((fun c : RootedBallClass => c.1 r) ⁻¹' ({k} : Set ℕ))
    exact (isOpen_discrete _).preimage ((continuous_apply r).comp continuous_subtype_val)
  · intro a u ha hu
    obtain ⟨v, ⟨w, ⟨x, n, rfl⟩, rfl⟩, hav, hv⟩ :=
      (isTopologicalBasis_subtype
        (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)) _).exists_subset_of_mem_open ha hu
    refine ⟨{b : RootedBallClass | b.1 n = a.1 n}, ⟨(n, a.1 n), rfl⟩, rfl, ?_⟩
    intro b hb
    apply hv
    change b.1 ∈ PiNat.cylinder x n
    intro i hi
    exact (rootedBallClass_apply_eq_of_le (Nat.le_of_lt hi) hb).trans (hav i hi)

/-- The existing subtype measurable structure is the Borel structure of the local topology. -/
theorem rootedBallClass_measurableSpace_eq_borel :
    (inferInstance : MeasurableSpace RootedBallClass) = borel RootedBallClass :=
  BorelSpace.measurable_eq

end RWRS.Support
