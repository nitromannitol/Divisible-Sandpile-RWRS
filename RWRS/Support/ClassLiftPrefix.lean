module

public import RWRS.Support.ClassLiftStage
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
Finite-prefix construction of compatible labelled rooted balls.
-/

namespace RWRS.Support

abbrev BallPrefix (r : ℕ) := Fin (r + 1) → ℕ

def BallPrefix.init {r : ℕ} (p : BallPrefix (r + 1)) : BallPrefix r :=
  fun i => p i.castSucc

def BallPrefix.Realizes {r : ℕ} (p : BallPrefix r) (N : GoodNet) : Prop :=
  ∀ i : Fin (r + 1), netBallType N.1 i = p i

theorem BallPrefix.Realizes.init {r : ℕ} {p : BallPrefix (r + 1)} {N : GoodNet}
    (h : p.Realizes N) : p.init.Realizes N :=
  fun i => h i.castSucc

/-- A labelled stage together with its correctness for each realization of a prefix. -/
structure PrefixStage {r : ℕ} (p : BallPrefix r) where
  stage : FiniteBallStage
  models : ∀ N : GoodNet, p.Realizes N → StageModels stage N r

/-- Extend a valid prefix stage, leaving an invalid extension at its previous value. -/
noncomputable def extendPrefixStage {r : ℕ} (p : BallPrefix (r + 1))
    (s : PrefixStage p.init) : {t : PrefixStage p // StageExt s.stage t.stage} := by
  classical
  by_cases h : ∃ N : GoodNet, p.Realizes N
  · let N := Classical.choose h
    have hN : p.Realizes N := Classical.choose_spec h
    have he := (s.models N hN.init).exists_succ
    let t := Classical.choose he
    have ht : StageExt s.stage t ∧ StageModels t N (r + 1) := Classical.choose_spec he
    refine ⟨⟨t, ?_⟩, ht.1⟩
    intro M hM
    have htype : netBallType N.1 (r + 1) = netBallType M.1 (r + 1) :=
      (hN (Fin.last (r + 1))).trans (hM (Fin.last (r + 1))).symm
    exact ht.2.of_netBallType_eq htype
  · refine ⟨⟨s.stage, fun N hN => (h ⟨N, hN⟩).elim⟩, ⟨le_rfl, ?_⟩⟩
    intro i j
    rfl

noncomputable def prefixStage : (r : ℕ) → (p : BallPrefix r) → PrefixStage p
  | 0, _ => ⟨stageZero, fun N _ => stageZero_models N⟩
  | r + 1, p => (extendPrefixStage p (prefixStage r p.init)).1

/-- The finite prefix of a realized type sequence. -/
def classBallPrefix (c : RootedBallClass) (r : ℕ) : BallPrefix r :=
  fun i => c.1 i

/-- Its coherently labelled finite ball. -/
noncomputable def classBallStage (c : RootedBallClass) (r : ℕ) : FiniteBallStage :=
  (prefixStage r (classBallPrefix c r)).stage

theorem classBallStage_models (c : RootedBallClass) (N : GoodNet)
    (hN : goodNetClass N = c) (r : ℕ) : StageModels (classBallStage c r) N r := by
  apply (prefixStage r (classBallPrefix c r)).models N
  intro i
  exact congrFun (congrArg Subtype.val hN) i

theorem classBallStage_ext_succ (c : RootedBallClass) (r : ℕ) :
    StageExt (classBallStage c r) (classBallStage c (r + 1)) :=
  (extendPrefixStage (classBallPrefix c (r + 1))
    (prefixStage r (classBallPrefix c r))).2

theorem StageExt.trans {s t u : FiniteBallStage} (h₁ : StageExt s t) (h₂ : StageExt t u) :
    StageExt s u := by
  obtain ⟨hst, he₁⟩ := h₁
  obtain ⟨htu, he₂⟩ := h₂
  refine ⟨hst.trans htu, ?_⟩
  intro i j
  exact (he₂ (Fin.castLE hst i) (Fin.castLE hst j)).trans (he₁ i j)

theorem classBallStage_ext (c : RootedBallClass) {r t : ℕ} (hrt : r ≤ t) :
    StageExt (classBallStage c r) (classBallStage c t) := by
  induction t, hrt using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ _ => rfl⟩
  | succ t _ ih => exact ih.trans (classBallStage_ext_succ c t)

/-- Each successive ball in a connected network on the infinite label set grows. -/
theorem netBallSet_ssubset_succ (N : GoodNet) (r : ℕ) :
    netBallSet N.1 r ⊂ netBallSet N.1 (r + 1) := by
  refine lt_of_le_of_ne (netBallSet_mono N.1 (Nat.le_succ r)) ?_
  intro heq
  have hclosed {i j : ℕ} (hi : i ∈ netBallSet N.1 r) (hij : (netGraph N.1).Adj i j) :
      j ∈ netBallSet N.1 r := by
    rw [heq]
    exact (mem_netBallSet_succ N.1 r j).2 (Or.inr ⟨i, hi, hij⟩)
  have hall (s : ℕ) : netBallSet N.1 s ⊆ netBallSet N.1 r := by
    induction s with
    | zero => exact netBallSet_mono N.1 (Nat.zero_le r)
    | succ s ih =>
        intro j hj
        rcases (mem_netBallSet_succ N.1 s j).1 hj with hj | ⟨i, hi, hij⟩
        · exact ih hj
        · exact hclosed (ih hi) hij
  have hfin : (Set.univ : Set ℕ).Finite :=
    (finite_netBallSet N.1 r).subset fun i _ => by
      obtain ⟨s, hs⟩ := exists_mem_netBallSet N.2 i
      exact hall s hs
  exact Set.infinite_univ.not_finite hfin

theorem StageModels.size_eq_ncard {s : FiniteBallStage} {N : GoodNet} {r : ℕ}
    (h : StageModels s N r) : s.size = (netBallSet N.1 r).ncard := by
  obtain ⟨e, -, -⟩ := h
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_congr e

theorem classBallStage_size_succ_lt (c : RootedBallClass) (r : ℕ) :
    (classBallStage c r).size < (classBallStage c (r + 1)).size := by
  obtain ⟨N, hN⟩ := goodNetClass_surjective c
  rw [(classBallStage_models c N hN r).size_eq_ncard,
    (classBallStage_models c N hN (r + 1)).size_eq_ncard]
  exact Set.ncard_lt_ncard (netBallSet_ssubset_succ N r) (finite_netBallSet N.1 (r + 1))

theorem classBallStage_size_ge (c : RootedBallClass) (r : ℕ) :
    r + 1 ≤ (classBallStage c r).size := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => have := classBallStage_size_succ_lt c r; omega

theorem classBallStage_size_exhausts (c : RootedBallClass) (i : ℕ) :
    ∃ r, i < (classBallStage c r).size :=
  ⟨i, classBallStage_size_ge c i⟩

end RWRS.Support
