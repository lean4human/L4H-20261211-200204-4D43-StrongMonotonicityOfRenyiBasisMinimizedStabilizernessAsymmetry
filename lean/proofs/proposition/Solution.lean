import Target
import FrozenBridge
import BranchOverlap

open scoped BigOperators
open Classical RenyiBMSA

private theorem frozen_disproof_of_overlap (n : ℕ) (hn : 1 < n + 1)
    (hcap : ∀ u : Operator (n + 1), isClifford (n + 1) u →
      ∀ x : Bits (n + 1), basisProbability (n + 1) (flagBranch n true (magic n)) u x ≤
        (25 / 29 : ℝ) ^ 32) :
    ¬ wishpool_target_prop := by
  let a := vacuum n
  let b := magic n
  let parent := flagged n a b
  have ha : probability n a = 1 := probability_vacuum n
  have hb : probability n b = 1 := magic_prob n
  have hparent : probability (n + 1) parent = 1 := probability_flagged n a b ha hb
  have hbranch0 : probability (n + 1) (flagBranch n false a) = 1 :=
    (flagBranch_false_probability n a).trans ha
  have hbranch1 : probability (n + 1) (flagBranch n true b) = 1 :=
    (flagBranch_true_probability n b).trans hb
  have normalized (ψ : State (n + 1)) (h : probability (n + 1) ψ = 1) (u : Operator (n + 1))
      (hu : isClifford (n + 1) u) : RenyiFlagScalar.Probability (basisProbability (n + 1) ψ u) :=
    ⟨fun x => Complex.normSq_nonneg _, (basisProbability_sum (n + 1) ψ u hu).trans h⟩
  have half :
      basisProbability (n + 1) parent (1 : Matrix (Bits (n + 1)) (Bits (n + 1)) ℂ) (fun _ => false)
        = 1 / 2 := by
    rw [basisProbability_identity]
    change Complex.normSq ((↑(Real.sqrt (1 / 2 : ℝ)) : ℂ) * a (fun _ => false)) = 1 / 2
    simp [a, vacuum]
  have counter := RenyiFlagScalar.balanced_flag_strict
    (isClifford (n + 1)) (basisProbability (n + 1) parent)
    (basisProbability (n + 1) (flagBranch n false a))
    (basisProbability (n + 1) (flagBranch n true b))
    (normalized _ hparent) (normalized _ hbranch0) (normalized _ hbranch1) hcap
    (1 : Matrix (Bits (n + 1)) (Bits (n + 1)) ℂ) (identity_clifford (n + 1)) (fun _ => false) half
  simp only [basisInf_eq] at counter
  intro claim
  unfold wishpool_target_prop at claim
  specialize claim (3 / 2) (Or.inl ⟨by norm_num, by norm_num⟩) (n + 1) 1 hn
    (embedFlag n) parent hparent
  change
    (∑ outcome : Bits 1,
      let proj : State (n + 1) :=
        fun x => if ∀ j : Fin 1, x (embedFlag n j) = outcome j then parent x else 0
      let weight := probability (n + 1) proj
      if 0 < weight then weight * asymmetry (n + 1) (3 / 2)
        (fun x => proj x / (Real.sqrt weight : ℂ))
      else 0) ≤ asymmetry (n + 1) (3 / 2) parent at claim
  let branches := fun outcome : Bits 1 =>
    let proj : State (n + 1) :=
      fun x => if ∀ j : Fin 1, x (embedFlag n j) = outcome j then parent x else 0
    let weight := probability (n + 1) proj
    if 0 < weight then weight * asymmetry (n + 1) (3 / 2)
      (fun x => proj x / (Real.sqrt weight : ℂ))
    else 0
  change (∑ outcome, branches outcome) ≤ _ at claim
  rw [← Fintype.sum_equiv boolOutcome (fun flag => branches (boolOutcome flag)) branches
    (fun _ => rfl), Fintype.sum_bool] at claim
  have branch (flag : Bool) : branches (boolOutcome flag) =
      (1 / 2 : ℝ) * asymmetry (n + 1) (3 / 2) (flagBranch n flag (if flag then b else a)) := by
    dsimp only [branches, parent]
    have pointwise (x : Bits (n + 1)) :
        (if ∀ j : Fin 1, x (embedFlag n j) = boolOutcome flag j then flagged n a b x else 0) =
          projectedFlag n flag (flagged n a b) x :=
      congrFun (measured_at_flag n flag (flagged n a b)) x
    simp only [pointwise]
    obtain ⟨hweight, hstate⟩ := flagProjection_normalized n flag a b ha hb
    rw [hstate, hweight]
    norm_num
  rw [branch, branch] at claim
  exact (not_le_of_gt counter) (by simpa only [Bool.false_eq_true, ite_false, ite_true, add_comm] using claim)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  refine frozen_disproof_of_overlap 32 (by decide) ?_
  intro u hu x
  exact FourD43.magic_branch_probability_le 32 hu x
