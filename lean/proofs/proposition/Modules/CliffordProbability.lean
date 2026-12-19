import FlaggedState

open scoped BigOperators Matrix

namespace RenyiBMSA

noncomputable section

open Classical

def basisProbability (n : ℕ) (ψ : State n) (u : Operator n) (x : Bits n) : ℝ :=
  Complex.normSq (act n (fun a b => star (u b a)) ψ x)

theorem act_identity (n : ℕ) (ψ : State n) :
    act n (1 : Matrix (Bits n) (Bits n) ℂ) ψ = ψ := by
  ext x
  simp [act, Matrix.one_apply, ite_mul]

theorem identity_clifford (n : ℕ) : isClifford n (1 : Matrix (Bits n) (Bits n) ℂ) := by
  refine ⟨?_, ?_⟩
  · intro a b
    simp [Matrix.one_apply, apply_ite star, mul_ite, eq_comm]
  · intro flips signs phase
    exact ⟨flips, signs, phase, fun ψ => by rw [act_identity, act_identity]⟩

theorem basisProbability_identity (n : ℕ) (ψ : State n) (x : Bits n) :
    basisProbability n ψ (1 : Matrix (Bits n) (Bits n) ℂ) x = Complex.normSq (ψ x) := by
  unfold basisProbability
  simp [act, Matrix.one_apply, apply_ite star, eq_comm, ite_mul]

theorem basisProbability_sum (n : ℕ) (ψ : State n) (u : Operator n)
    (hu : isClifford n u) : (∑ x, basisProbability n ψ u x) = probability n ψ := by
  let mat : Matrix (Bits n) (Bits n) ℂ := u
  have hleft : matᴴ * mat = 1 := by
    ext a b
    exact (hu.1 a b).trans Matrix.one_apply.symm
  have hright : mat * matᴴ = 1 := mul_eq_one_comm.mp hleft
  have hrow (a b : Bits n) : (∑ x, u a x * (starRingEnd ℂ) (u b x)) =
      if a = b then (1 : ℂ) else 0 := by
    exact congrFun (congrFun hright a) b |>.trans Matrix.one_apply
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, basisProbability, probability, Complex.normSq_eq_conj_mul_self]
  calc
    _ = ∑ x, ∑ y, ∑ z,
        ((starRingEnd ℂ) (ψ z) * ψ y) * (u z x * (starRingEnd ℂ) (u y x)) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [act, map_sum, map_mul, starRingEnd_apply, star_star,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
      ring
    _ = ∑ y, ∑ z, ((starRingEnd ℂ) (ψ z) * ψ y) *
        (∑ x, u z x * (starRingEnd ℂ) (u y x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp [hrow, mul_ite, eq_comm]

end

end RenyiBMSA
