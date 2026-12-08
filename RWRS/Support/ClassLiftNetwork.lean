module

public import RWRS.Support.RootedClassTopology
public import RWRS.Support.ClassLiftInterior

@[expose] public section

/-!
Reconstruction of a locally finite rooted network from compatible labelled balls.
-/

namespace RWRS.Support

/-- Read the edge from label i after the entire neighborhood of i is present. -/
noncomputable def classLiftEdge (c : RootedBallClass) (i j : ℕ) : Bool :=
  stageEdge (classBallStage c (i + 1)) i j

theorem classLiftEdge_eq_at (c : RootedBallClass) {i j t : ℕ} (ht : i + 1 ≤ t) :
    classLiftEdge c i j = stageEdge (classBallStage c t) i j :=
  (classBallStage_edge_stable c ht (classBallStage_size_ge c i)).symm

theorem classLiftEdge_eq_stage_succ (c : RootedBallClass) {r i j : ℕ}
    (hi : i < (classBallStage c r).size) :
    classLiftEdge c i j = stageEdge (classBallStage c (r + 1)) i j := by
  exact (classLiftEdge_eq_at c (Nat.le_max_left (i + 1) (r + 1))).trans
    (classBallStage_edge_stable c (Nat.le_max_right (i + 1) (r + 1)) hi)

theorem classLiftEdge_eq_stage (c : RootedBallClass) {r i j : ℕ}
    (hi : i < (classBallStage c r).size) (hj : j < (classBallStage c r).size) :
    classLiftEdge c i j = stageEdge (classBallStage c r) i j := by
  exact (classLiftEdge_eq_at c (Nat.le_max_left (i + 1) r)).trans
    ((classBallStage_ext c (Nat.le_max_right (i + 1) r)).stageEdge_eq hi hj)

theorem StageModels.stageEdge_symm {s : FiniteBallStage} {N : GoodNet} {r : ℕ}
    (h : StageModels s N r) {i j : ℕ} (hi : i < s.size) (hj : j < s.size) :
    stageEdge s i j = stageEdge s j i := by
  obtain ⟨e, -, hedge⟩ := h
  rw [stageEdge_of_lt s hi hj, stageEdge_of_lt s hj hi, Bool.eq_iff_iff]
  exact (hedge _ _).trans (((netGraph N.1).adj_comm _ _).trans (hedge _ _).symm)

theorem classLiftEdge_symm (c : RootedBallClass) (i j : ℕ) :
    classLiftEdge c i j = classLiftEdge c j i := by
  let r := max i j
  have hi : i < (classBallStage c r).size :=
    lt_of_le_of_lt (Nat.le_max_left i j) (classBallStage_size_ge c r)
  have hj : j < (classBallStage c r).size :=
    lt_of_le_of_lt (Nat.le_max_right i j) (classBallStage_size_ge c r)
  obtain ⟨N, hN⟩ := goodNetClass_surjective c
  rw [classLiftEdge_eq_stage c hi hj, classLiftEdge_eq_stage c hj hi]
  exact (classBallStage_models c N hN r).stageEdge_symm hi hj

theorem classLiftEdge_self (c : RootedBallClass) (i : ℕ) :
    classLiftEdge c i i = false := by
  obtain ⟨N, hN⟩ := goodNetClass_surjective c
  obtain ⟨e, -, hedge⟩ := classBallStage_models c N hN i
  let hi : i < (classBallStage c i).size := classBallStage_size_ge c i
  rw [classLiftEdge_eq_stage c hi hi, stageEdge_of_lt _ hi hi]
  cases h : (classBallStage c i).edge ⟨i, hi⟩ ⟨i, hi⟩ with
  | false => rfl
  | true => exact ((netGraph N.1).irrefl ((hedge _ _).mp h)).elim

/-- List the stable neighbors of a vertex in increasing order. -/
noncomputable def classLiftNeighbors (c : RootedBallClass) (i : ℕ) : List ℕ :=
  (List.range (classBallStage c (i + 1)).size).filter (classLiftEdge c i)

theorem mem_classLiftNeighbors (c : RootedBallClass) (i j : ℕ) :
    j ∈ classLiftNeighbors c i ↔ classLiftEdge c i j = true := by
  rw [classLiftNeighbors, List.mem_filter, List.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra hj
  change stageEdge (classBallStage c (i + 1)) i j = true at h
  rw [stageEdge_eq_false_of_not_lt_right _ hj] at h
  cases h

/-- The network reconstructed from a realized sequence of rooted-ball types. -/
noncomputable def classLiftNet (c : RootedBallClass) : Net 0 :=
  (classLiftNeighbors c, 0, fun _ j => Fin.elim0 j)

theorem classLiftNet_adj (c : RootedBallClass) (i j : ℕ) :
    (netGraph (classLiftNet c)).Adj i j ↔ classLiftEdge c i j = true := by
  change (i ≠ j ∧ j ∈ classLiftNeighbors c i ∧ i ∈ classLiftNeighbors c j) ↔ _
  rw [mem_classLiftNeighbors, mem_classLiftNeighbors, ← classLiftEdge_symm c i j]
  refine ⟨fun h => h.2.1, fun h => ⟨?_, h, h⟩⟩
  intro hij
  subst j
  rw [classLiftEdge_self] at h
  cases h

theorem netBallSet_classLiftNet (c : RootedBallClass) (r : ℕ) :
    netBallSet (classLiftNet c) r = Set.Iio (classBallStage c r).size := by
  induction r with
  | zero =>
      ext i
      change i = 0 ↔ i < 1
      omega
  | succ r ih =>
      ext j
      rw [mem_netBallSet_succ, ih]
      have h₁ := classBallStage_stageBall c (Nat.le_succ r)
      have h₂ := classBallStage_stageBall c (le_refl (r + 1))
      rw [← h₂]
      change (j ∈ Set.Iio (classBallStage c r).size ∨
        ∃ i, i ∈ Set.Iio (classBallStage c r).size ∧ (netGraph (classLiftNet c)).Adj i j)
        ↔ j < (classBallStage c (r + 1)).size ∧
          (j ∈ stageBall (classBallStage c (r + 1)) r ∨
            ∃ i, i ∈ stageBall (classBallStage c (r + 1)) r ∧
              stageEdge (classBallStage c (r + 1)) i j = true)
      rw [h₁]
      constructor
      · rintro (hj | ⟨i, hi, h⟩)
        · exact ⟨lt_of_lt_of_le hj (classBallStage_ext_succ c r).choose, Or.inl hj⟩
        · have he := (classLiftNet_adj c i j).mp h
          rw [classLiftEdge_eq_stage_succ c hi] at he
          refine ⟨?_, Or.inr ⟨i, hi, he⟩⟩
          by_contra hj
          rw [stageEdge_eq_false_of_not_lt_right _ hj] at he
          cases he
      · rintro ⟨_, hj | ⟨i, hi, h⟩⟩
        · exact Or.inl hj
        · exact Or.inr ⟨i, hi, (classLiftNet_adj c i j).mpr
            ((classLiftEdge_eq_stage_succ c hi).trans h)⟩

theorem classLiftNet_good (c : RootedBallClass) : NetGood (classLiftNet c) := by
  apply (netGood_iff_forall_exists_mem_netBallSet _).mpr
  intro i
  refine ⟨i, ?_⟩
  rw [netBallSet_classLiftNet]
  exact classBallStage_size_ge c i

theorem classLiftNet_types (c : RootedBallClass) : netBallTypes (classLiftNet c) = c.1 := by
  obtain ⟨N, hN⟩ := goodNetClass_surjective c
  funext r
  change netBallType (classLiftNet c) r = c.1 r
  rw [← congrFun (congrArg Subtype.val hN) r]
  obtain ⟨e, hroot, hedge⟩ := classBallStage_models c N hN r
  let E : netBallSet (classLiftNet c) r ≃ Fin (classBallStage c r).size :=
    { toFun := fun x => ⟨x, by
        simpa only [netBallSet_classLiftNet, Set.mem_Iio] using x.property⟩
      invFun := fun i => ⟨i, by
        rw [netBallSet_classLiftNet]
        exact i.isLt⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  let φ : RootedBallIso (classLiftNet c) N.1 r := by
    refine ⟨E.trans e, ?_, ?_⟩
    · let v : netBallSet (classLiftNet c) r :=
        ⟨netRoot (classLiftNet c), netRoot_mem_netBallSet (classLiftNet c) r⟩
      have heq : E v = e.symm ⟨netRoot N.1, netRoot_mem_netBallSet N.1 r⟩ :=
        Fin.ext hroot.symm
      change (e (E v) : ℕ) = netRoot N.1
      rw [heq, Equiv.apply_symm_apply]
    · intro i j
      have hi := (E i).isLt
      have hj := (E j).isLt
      change (netGraph (classLiftNet c)).Adj (E i).val (E j).val ↔
        (netGraph N.1).Adj (e (E i)) (e (E j))
      rw [classLiftNet_adj, classLiftEdge_eq_stage c hi hj, stageEdge_of_lt _ hi hj]
      exact hedge _ _
  exact φ.netBallType_eq

end RWRS.Support
