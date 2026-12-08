module

public import RWRS.Support.ClassLiftPrefix
public import Mathlib.Order.Interval.Set.Nat

@[expose] public section

/-!
# Interior stability of finite labelled balls

The vertices within a smaller radius form the corresponding initial segment of
every later stage. Edges from that segment stabilize at the following stage.
-/

namespace RWRS.Support

/-- Extend the edge matrix by `false` outside the stage. -/
def stageEdge (s : FiniteBallStage) (i j : ℕ) : Bool :=
  if hi : i < s.size then
    if hj : j < s.size then s.edge ⟨i, hi⟩ ⟨j, hj⟩ else false
  else false

theorem stageEdge_of_lt (s : FiniteBallStage) {i j : ℕ}
    (hi : i < s.size) (hj : j < s.size) :
    stageEdge s i j = s.edge ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [stageEdge, hi, hj, dite_true]

theorem stageEdge_eq_false_of_not_lt_left (s : FiniteBallStage) {i j : ℕ}
    (hi : ¬ i < s.size) : stageEdge s i j = false := by
  simp only [stageEdge, hi, dite_false]

theorem stageEdge_eq_false_of_not_lt_right (s : FiniteBallStage) {i j : ℕ}
    (hj : ¬ j < s.size) : stageEdge s i j = false := by
  by_cases hi : i < s.size
  · simp only [stageEdge, hi, hj, dite_true, dite_false]
  · exact stageEdge_eq_false_of_not_lt_left s hi

theorem StageExt.stageEdge_eq {s t : FiniteBallStage} (h : StageExt s t)
    {i j : ℕ} (hi : i < s.size) (hj : j < s.size) :
    stageEdge t i j = stageEdge s i j := by
  obtain ⟨hst, hedge⟩ := h
  rw [stageEdge_of_lt t (lt_of_lt_of_le hi hst) (lt_of_lt_of_le hj hst),
    stageEdge_of_lt s hi hj]
  exact hedge ⟨i, hi⟩ ⟨j, hj⟩

/-- The ball in the finite graph, starting at label zero. -/
def stageBall (s : FiniteBallStage) : ℕ → Set ℕ
  | 0 => {i | i = 0 ∧ i < s.size}
  | k + 1 => {j | j < s.size ∧
      (j ∈ stageBall s k ∨ ∃ i, i ∈ stageBall s k ∧ stageEdge s i j = true)}

theorem mem_stageBall_lt {s : FiniteBallStage} {k i : ℕ}
    (h : i ∈ stageBall s k) : i < s.size := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.1

theorem StageExt.stageBall_subset {s t : FiniteBallStage} (h : StageExt s t)
    (k : ℕ) : stageBall s k ⊆ stageBall t k := by
  have hsize : s.size ≤ t.size := h.choose
  induction k with
  | zero =>
      intro i hi
      exact ⟨hi.1, lt_of_lt_of_le hi.2 hsize⟩
  | succ k ih =>
      intro j hj
      refine ⟨lt_of_lt_of_le hj.1 hsize, ?_⟩
      rcases hj.2 with hj | ⟨i, hi, hij⟩
      · exact Or.inl (ih hj)
      · refine Or.inr ⟨i, ih hi, ?_⟩
        rw [h.stageEdge_eq (mem_stageBall_lt hi) hj.1]
        exact hij

/-- A model identifies each finite-stage ball with the corresponding network ball. -/
theorem stageBall_mem_iff {s : FiniteBallStage} {N : GoodNet} {t : ℕ}
    (e : Fin s.size ≃ netBallSet N.1 t)
    (hroot : (e.symm ⟨netRoot N.1, netRoot_mem_netBallSet N.1 t⟩).val = 0)
    (hedge : ∀ i j, s.edge i j = true ↔ (netGraph N.1).Adj (e i) (e j))
    {k : ℕ} (hkt : k ≤ t) (i : Fin s.size) :
    i.val ∈ stageBall s k ↔ (e i : ℕ) ∈ netBallSet N.1 k := by
  revert hkt i
  induction k with
  | zero =>
      intro _ i
      have hzero : i.val = 0 ↔ (e i : ℕ) = netRoot N.1 := by
        constructor
        · intro hi
          have heq : i = e.symm ⟨netRoot N.1, netRoot_mem_netBallSet N.1 t⟩ :=
            Fin.ext (hi.trans hroot.symm)
          rw [heq, Equiv.apply_symm_apply]
        · intro hi
          have heq : e i = ⟨netRoot N.1, netRoot_mem_netBallSet N.1 t⟩ :=
            Subtype.ext hi
          have := congrArg e.symm heq
          rw [Equiv.symm_apply_apply] at this
          exact (congrArg Fin.val this).trans hroot
      change (i.val = 0 ∧ i.val < s.size) ↔ (e i : ℕ) = netRoot N.1
      exact ⟨fun h => hzero.mp h.1, fun h => ⟨hzero.mpr h, i.isLt⟩⟩
  | succ k ih =>
      intro hkt i
      have hk : k ≤ t := le_trans (Nat.le_succ k) hkt
      rw [mem_netBallSet_succ]
      change (i.val < s.size ∧ (i.val ∈ stageBall s k ∨
        ∃ j, j ∈ stageBall s k ∧ stageEdge s j i.val = true)) ↔ _
      constructor
      · rintro ⟨_, hi | ⟨j, hj, hji⟩⟩
        · exact Or.inl ((ih hk i).mp hi)
        · let j' : Fin s.size := ⟨j, mem_stageBall_lt hj⟩
          have hadj : (netGraph N.1).Adj (e j') (e i) := by
            apply (hedge j' i).mp
            change stageEdge s j'.val i.val = true at hji
            rw [stageEdge_of_lt s j'.isLt i.isLt] at hji
            exact hji
          exact Or.inr ⟨e j', (ih hk j').mp hj, hadj⟩
      · intro hi
        refine ⟨i.isLt, ?_⟩
        rcases hi with hi | ⟨w, hw, hwi⟩
        · exact Or.inl ((ih hk i).mpr hi)
        · let w' : netBallSet N.1 t :=
            ⟨w, netBallSet_mono N.1 hk hw⟩
          let j : Fin s.size := e.symm w'
          have hej : (e j : ℕ) = w := congrArg Subtype.val (e.apply_symm_apply w')
          have hj : j.val ∈ stageBall s k := (ih hk j).mpr (hej.symm ▸ hw)
          have he : stageEdge s j.val i.val = true := by
            rw [stageEdge_of_lt s j.isLt i.isLt]
            apply (hedge j i).mpr
            simpa only [hej] using hwi
          exact Or.inr ⟨j.val, hj, he⟩

theorem StageModels.stageBall_ncard {s : FiniteBallStage} {N : GoodNet} {t k : ℕ}
    (h : StageModels s N t) (hkt : k ≤ t) :
    (stageBall s k).ncard = (netBallSet N.1 k).ncard := by
  obtain ⟨e, hroot, hedge⟩ := h
  apply Set.ncard_congr (fun i hi => (e ⟨i, mem_stageBall_lt hi⟩ : ℕ))
  · intro i hi
    exact (stageBall_mem_iff e hroot hedge hkt ⟨i, mem_stageBall_lt hi⟩).mp hi
  · intro i j hi hj hij
    have heq : (⟨i, mem_stageBall_lt hi⟩ : Fin s.size) =
        ⟨j, mem_stageBall_lt hj⟩ := e.injective (Subtype.ext hij)
    exact congrArg Fin.val heq
  · intro w hw
    let w' : netBallSet N.1 t := ⟨w, netBallSet_mono N.1 hkt hw⟩
    let i : Fin s.size := e.symm w'
    have hi : (e i : ℕ) = w := congrArg Subtype.val (e.apply_symm_apply w')
    have hb : i.val ∈ stageBall s k :=
      (stageBall_mem_iff e hroot hedge hkt i).mpr (hi.symm ▸ hw)
    exact ⟨i.val, hb, hi⟩

/-- In any later stage, the radius-`k` ball is exactly the stage-`k` prefix. -/
theorem classBallStage_stageBall (c : RootedBallClass) {k t : ℕ} (hkt : k ≤ t) :
    stageBall (classBallStage c t) k = Set.Iio (classBallStage c k).size := by
  obtain ⟨N, hN⟩ := goodNetClass_surjective c
  have hsmall := classBallStage_models c N hN k
  have hlarge := classBallStage_models c N hN t
  have hfull : stageBall (classBallStage c k) k =
      Set.Iio (classBallStage c k).size := by
    apply Set.eq_of_subset_of_ncard_le
    · intro i hi
      exact mem_stageBall_lt hi
    · rw [Set.ncard_Iio_nat, hsmall.stageBall_ncard le_rfl, hsmall.size_eq_ncard]
    · exact Set.finite_Iio _
  have hsub : Set.Iio (classBallStage c k).size ⊆
      stageBall (classBallStage c t) k := by
    rw [← hfull]
    exact (classBallStage_ext c hkt).stageBall_subset k
  apply (Set.eq_of_subset_of_ncard_le hsub ?_ ?_).symm
  · rw [hlarge.stageBall_ncard hkt, Set.ncard_Iio_nat, hsmall.size_eq_ncard]
  · apply (Set.finite_Iio (classBallStage c t).size).subset
    intro i hi
    exact mem_stageBall_lt hi

theorem classBallStage_edge_stable (c : RootedBallClass) {r t i j : ℕ}
    (hrt : r + 1 ≤ t) (hi : i < (classBallStage c r).size) :
    stageEdge (classBallStage c t) i j = stageEdge (classBallStage c (r + 1)) i j := by
  have hext := classBallStage_ext c hrt
  by_cases hj : j < (classBallStage c (r + 1)).size
  · exact hext.stageEdge_eq
      (lt_of_lt_of_le hi (classBallStage_ext_succ c r).choose) hj
  · rw [stageEdge_eq_false_of_not_lt_right _ hj]
    cases he : stageEdge (classBallStage c t) i j with
    | false => rfl
    | true =>
        have hir : i ∈ stageBall (classBallStage c t) r := by
          rw [classBallStage_stageBall c (by omega : r ≤ t)]
          exact hi
        have hjt : j < (classBallStage c t).size := by
          by_contra h
          rw [stageEdge_eq_false_of_not_lt_right _ h] at he
          cases he
        have hjball : j ∈ stageBall (classBallStage c t) (r + 1) :=
          ⟨hjt, Or.inr ⟨i, hir, he⟩⟩
        rw [classBallStage_stageBall c hrt] at hjball
        exact (hj hjball).elim

end RWRS.Support
