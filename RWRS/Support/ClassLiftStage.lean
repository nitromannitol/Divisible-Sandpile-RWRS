module

public import RWRS.Support.RootedBallDescent
public import RWRS.Support.RootedBallProjection
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Finite labelled rooted-ball stages

A labelled finite ball can be transported between networks with the same
rooted-ball type and extended to the next ball without changing old labels.
-/

namespace RWRS.Support

/-- A finite graph with vertices labelled by an initial segment of the naturals. -/
structure FiniteBallStage where
  size : ℕ
  edge : Fin size → Fin size → Bool

/-- The first stage is preserved as an induced labelled subgraph of the second. -/
def StageExt (s t : FiniteBallStage) : Prop :=
  ∃ h : s.size ≤ t.size, ∀ i j : Fin s.size,
    t.edge (Fin.castLE h i) (Fin.castLE h j) = s.edge i j

/-- A stage labels the rooted induced ball, with the root at zero. -/
def StageModels (s : FiniteBallStage) (N : GoodNet) (r : ℕ) : Prop :=
  ∃ e : Fin s.size ≃ netBallSet N.1 r,
    (e.symm ⟨netRoot N.1, netRoot_mem_netBallSet N.1 r⟩).val = 0 ∧
      ∀ i j, s.edge i j = true ↔ (netGraph N.1).Adj (e i) (e j)

/-- The single vertex with no loops. -/
def stageZero : FiniteBallStage := ⟨1, fun _ _ => false⟩

/-- The radius-zero ball is the single root. -/
theorem stageZero_models (N : GoodNet) : StageModels stageZero N 0 := by
  let e : Fin 1 ≃ netBallSet N.1 0 :=
    { toFun := fun _ => ⟨netRoot N.1, netRoot_mem_netBallSet N.1 0⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun x => Subtype.ext x.property.symm }
  refine ⟨e, rfl, ?_⟩
  intro i j
  change false = true ↔ (netGraph N.1).Adj (netRoot N.1) (netRoot N.1)
  constructor
  · intro h
    cases h
  · intro h
    exact ((netGraph N.1).irrefl h).elim

/-- Equal rooted-ball types allow the same labelled stage on either network. -/
theorem StageModels.of_netBallType_eq {s : FiniteBallStage} {N N' : GoodNet} {r : ℕ}
    (hs : StageModels s N r) (h : netBallType N.1 r = netBallType N'.1 r) :
    StageModels s N' r := by
  obtain ⟨e, hroot, hedge⟩ := hs
  obtain ⟨φ⟩ := nonempty_rootedBallIso_of_netBallType_eq h
  have hφroot : φ.1 ⟨netRoot N.1, netRoot_mem_netBallSet N.1 r⟩ =
      ⟨netRoot N'.1, netRoot_mem_netBallSet N'.1 r⟩ := Subtype.ext φ.2.1
  refine ⟨e.trans φ.1, ?_, ?_⟩
  · change (e.symm (φ.1.symm ⟨netRoot N'.1, netRoot_mem_netBallSet N'.1 r⟩)).val = 0
    rw [← hφroot, Equiv.symm_apply_apply]
    exact hroot
  · intro i j
    exact (hedge i j).trans (φ.2.2 (e i) (e j))

/-- Extend a labelled ball by assigning consecutive labels to its new shell. -/
theorem StageModels.exists_succ {s : FiniteBallStage} {N : GoodNet} {r : ℕ}
    (hs : StageModels s N r) :
    ∃ t : FiniteBallStage, StageExt s t ∧ StageModels t N (r + 1) := by
  classical
  obtain ⟨e, hroot, hedge⟩ := hs
  let B := netBallSet N.1 (r + 1)
  let P : B → Prop := fun x => (x : ℕ) ∈ netBallSet N.1 r
  let I := {x : B // P x}
  let S := {x : B // ¬ P x}
  let : Fintype B := (finite_netBallSet N.1 (r + 1)).fintype
  let : Fintype S := Fintype.ofFinite S
  let old : Fin s.size ≃ I :=
    { toFun := fun i => ⟨⟨e i, netBallSet_mono N.1 (Nat.le_succ r) (e i).property⟩,
        (e i).property⟩
      invFun := fun x => e.symm ⟨x.1, x.2⟩
      left_inv := fun i => by
        apply e.injective
        simp only [Equiv.apply_symm_apply]
      right_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        change (e (e.symm ⟨(x.1 : ℕ), x.2⟩) : ℕ) = (x.1 : ℕ)
        exact congrArg (fun y : netBallSet N.1 r => (y : ℕ))
          (e.apply_symm_apply ⟨x.1, x.2⟩) }
  let k := Fintype.card S
  let E : Fin (s.size + k) ≃ B :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr old (Fintype.equivFin S).symm).trans (Equiv.sumCompl P))
  have hle : s.size ≤ s.size + k := Nat.le_add_right s.size k
  have hE (i : Fin s.size) :
      E (Fin.castLE hle i) =
        ⟨e i, netBallSet_mono N.1 (Nat.le_succ r) (e i).property⟩ := by
    have hc : Fin.castLE hle i = Fin.castAdd k i := Fin.ext rfl
    rw [hc]
    change (Equiv.sumCompl P)
      ((Equiv.sumCongr old (Fintype.equivFin S).symm)
        (finSumFinEquiv.symm (Fin.castAdd k i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  let t : FiniteBallStage :=
    ⟨s.size + k, fun i j => decide ((netGraph N.1).Adj (E i) (E j))⟩
  refine ⟨t, ?_, ?_⟩
  · refine ⟨hle, ?_⟩
    intro i j
    rw [Bool.eq_iff_iff]
    change (decide ((netGraph N.1).Adj (E (Fin.castLE hle i))
      (E (Fin.castLE hle j))) = true ↔ s.edge i j = true)
    simpa only [decide_eq_true_eq, hE] using (hedge i j).symm
  · refine ⟨E, ?_, ?_⟩
    · let z := e.symm ⟨netRoot N.1, netRoot_mem_netBallSet N.1 r⟩
      have hz : E (Fin.castLE hle z) =
          ⟨netRoot N.1, netRoot_mem_netBallSet N.1 (r + 1)⟩ := by
        rw [hE]
        exact Subtype.ext (congrArg (fun y : netBallSet N.1 r => (y : ℕ))
          (e.apply_symm_apply ⟨netRoot N.1, netRoot_mem_netBallSet N.1 r⟩))
      have hz' := congrArg E.symm hz
      rw [Equiv.symm_apply_apply] at hz'
      rw [← hz']
      exact hroot
    · intro i j
      change (decide ((netGraph N.1).Adj (E i) (E j)) = true ↔ _)
      simp only [decide_eq_true_eq]

end RWRS.Support
