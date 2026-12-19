import CliffordProbability
import RenyiScalar

open scoped BigOperators

namespace RenyiBMSA

noncomputable section

open Classical

theorem basisInf_eq (n : ℕ) (ψ : State n) :
    RenyiFlagScalar.basisInf (isClifford n) (basisProbability n ψ) =
      asymmetry n (3 / 2) ψ := by
  simp [RenyiFlagScalar.basisInf, asymmetry, entropy, RenyiFlagScalar.entropy,
    basisProbability]

def boolOutcome : Bool ≃ Bits 1 where
  toFun b := fun _ => b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun j => congrArg x (Subsingleton.elim 0 j)

theorem measured_at_flag (n : ℕ) (b : Bool) (ψ : State (n + 1)) :
    (fun x => if ∀ j : Fin 1, x (embedFlag n j) = boolOutcome b j then ψ x else 0) =
      projectedFlag n b ψ := by
  funext x
  have h : (∀ j : Fin 1, x (embedFlag n j) = boolOutcome b j) ↔ x 0 = b :=
    ⟨fun h => h 0, fun h _ => h⟩
  simp only [projectedFlag, h]

end

end RenyiBMSA
