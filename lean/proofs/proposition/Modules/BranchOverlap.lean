import CliffordAffine

open scoped BigOperators

namespace FourD43

open RenyiBMSA (Bits Operator isClifford act amp magic flagBranch)

theorem clifford_product_probability {n : ℕ} {u : Operator n} (hu : isClifford n u)
    (v : Fin n → Bool → ℂ) (bound : Fin n → ℝ)
    (hbound : ∀ i b, ‖v i b‖ ≤ bound i)
    (hbalanced : ∀ i, ‖v i false‖ + ‖v i true‖ ≤ Real.sqrt 2 * bound i) (c : Bits n) :
    Complex.normSq (act n (fun a b => star (u b a)) (fun x => ∏ i, v i (x i)) c) ≤
      (∏ i, bound i)^2 := by
  let e := bitsEquiv n
  let c' := e c
  let v' (i : Fin n) (b : ZMod 2) := v i (bitEquiv.symm b)
  obtain ⟨H,a,hφ⟩ := clifford_column_affine hu c'
  have h := affine_probability_le v' bound (fun i b => hbound i (bitEquiv.symm b))
    (fun i => hbalanced i) H a (fun x => cliffordMatrix u x c') (fun x => (hφ x).le)
  have he :
      (∑ x : BinaryWord n, star (cliffordMatrix u x c') * ∏ i, v' i (x i)) =
        act n (fun a b => star (u b a)) (fun x => ∏ i, v i (x i)) c := by
    have hc : (bitsEquiv n).symm c' = c := e.symm_apply_apply c
    unfold cliffordMatrix
    rw [hc]
    exact e.symm.sum_comp (fun x => star (u x c) * ∏ i, v i (x i))
  rwa [he] at h

private theorem norm_amp (b : Bool) :
    ‖amp b‖ = (if b then 2 else 5 : ℝ) / Real.sqrt 29 := by
  rw [RenyiBMSA.amp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (by cases b <;> norm_num) (Real.sqrt_nonneg _)

private theorem amp_balance : ‖amp false‖ + ‖amp true‖ ≤ Real.sqrt 2 * (5 / Real.sqrt 29) := by
  rw [norm_amp, norm_amp]
  change 5 / Real.sqrt 29 + 2 / Real.sqrt 29 ≤ Real.sqrt 2 * (5 / Real.sqrt 29)
  rw [← add_div, ← mul_div_assoc]
  gcongr
  have hs : 7 / 5 ≤ Real.sqrt 2 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

/-- Every Clifford basis probability for the magic branch has the product-state bound. -/
theorem magic_branch_probability_le (n : ℕ) {u : Operator (n+1)}
    (hu : isClifford (n+1) u) (c : Bits (n+1)) :
    Complex.normSq (act (n+1) (fun a b => star (u b a)) (flagBranch n true (magic n)) c) ≤
      (25 / 29 : ℝ)^n := by
  let v : Fin (n+1) → Bool → ℂ :=
    Fin.cases (fun b => if b then 1 else 0) (fun _ => amp)
  let bound : Fin (n+1) → ℝ := Fin.cases 1 (fun _ => 5 / Real.sqrt 29)
  have hbound (i : Fin (n+1)) (b : Bool) : ‖v i b‖ ≤ bound i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · cases b <;> simp [v,bound]
    · rw [show v j.succ b = amp b from rfl, norm_amp]
      change (if b then 2 else 5 : ℝ) / Real.sqrt 29 ≤ 5 / Real.sqrt 29
      exact div_le_div_of_nonneg_right (by cases b <;> norm_num) (Real.sqrt_nonneg _)
  have hbalanced (i : Fin (n+1)) : ‖v i false‖ + ‖v i true‖ ≤ Real.sqrt 2 * bound i := by
    refine Fin.cases ?_ (fun _ => amp_balance) i
    simp [v,bound]
  have hprod : (fun x : Bits (n+1) => ∏ i, v i (x i)) = flagBranch n true (magic n) := by
    funext x
    rw [Fin.prod_univ_succ]
    cases hx : x 0 <;>
      simp [v,flagBranch,magic,hx,Fin.tail]
  have h := clifford_product_probability hu v bound hbound hbalanced c
  rw [hprod] at h
  have hp : (∏ i, bound i)^2 = (25 / 29 : ℝ)^n := by
    rw [Fin.prod_univ_succ]
    simp only [bound, Fin.cases_zero, Fin.cases_succ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_mul]
    have hsq : (5 / Real.sqrt 29)^2 = (25 / 29 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]
      norm_num
    calc
      _ = ((5 / Real.sqrt 29)^2)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
      _ = _ := by rw [hsq]
  exact h.trans_eq hp

end FourD43
