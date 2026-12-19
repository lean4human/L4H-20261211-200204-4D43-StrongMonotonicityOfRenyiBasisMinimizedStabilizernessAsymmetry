import CliffordMonomial

open Matrix Finset
open scoped BigOperators

namespace FourD43

open RenyiBMSA (Operator isClifford)

private theorem monomial_flip_unique {n : ℕ} {f g : BinaryWord n}
    {p q : BinaryWord n → ℂ} (hp : p 0 ≠ 0)
    (h : monomialPauli f p = monomialPauli g q) : f = g := by
  by_contra! hn
  have he := congrArg (fun A : Matrix (BinaryWord n) (BinaryWord n) ℂ => A 0 f) h
  exact hp (by simpa [monomialPauli,hn] using he)

private theorem column_normSq_sum {n : ℕ} (V : Matrix (BinaryWord n) (BinaryWord n) ℂ)
    (hV : Vᴴ*V = 1) (c : BinaryWord n) : (∑ x, Complex.normSq (V x c)) = 1 := by
  apply Complex.ofReal_injective
  push_cast
  have he := congrArg (fun A : Matrix (BinaryWord n) (BinaryWord n) ℂ => A c c) hV
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.normSq_eq_conj_mul_self, Matrix.one_apply_eq, Complex.ofReal_one] using he

/-- A Clifford column has uniform modulus on a single binary affine coset. -/
theorem clifford_column_affine {n : ℕ} {u : Operator n} (hu : isClifford n u)
    (c : BinaryWord n) :
    ∃ (H : AddSubgroup (BinaryWord n)) (a : BinaryWord n), ∀ x,
      ‖cliffordMatrix u x c‖ =
        if x ∈ cosetWords H a then (Real.sqrt ((cosetWords H a).card : ℝ))⁻¹ else 0 := by
  classical
  let V := cliffordMatrix u
  let D (s : BinaryWord n) := Matrix.diagonal (stabilizerCharacter s)
  have hleft : Vᴴ*V = 1 := cliffordMatrix_left_unitary hu
  have hright : V*Vᴴ = 1 := mul_eq_one_comm.mp hleft
  choose f p hp he using fun s => clifford_conjugates_diagonal hu s
  let P (s : BinaryWord n) := monomialPauli (f s) (p s)
  have hP (s : BinaryWord n) : P s = V * D s * Vᴴ := he s
  have hfzero : f 0 = 0 := by
    apply monomial_flip_unique (p := p 0) (q := fun _ => 1)
      (norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero))
    calc
      _ = V * D 0 * Vᴴ := hP 0
      _ = 1 := by
        have hD : D 0 = 1 := by ext i j; simp [D,stabilizerCharacter_zero,Matrix.one_apply,Matrix.diagonal_apply]
        rw [hD,Matrix.mul_one,hright]
      _ = _ := by ext i j; simp [monomialPauli,Matrix.one_apply,eq_comm]
  have hfmul (s t : BinaryWord n) : f s + f t = f (s+t) := by
    let q (x : BinaryWord n) := p s x * p t (x+f s)
    have hq : q 0 ≠ 0 := by
      apply mul_ne_zero
      · exact norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
      · exact norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
    apply monomial_flip_unique (p := q) (q := p (s+t)) hq
    have hD : D s * D t = D (s+t) := by
      rw [show D s = Matrix.diagonal (stabilizerCharacter s) from rfl,
        show D t = Matrix.diagonal (stabilizerCharacter t) from rfl, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact (stabilizerCharacter_add s t i).symm
    calc
      _ = P s * P t := by
        ext x y
        exact (monomialPauli_mul_apply (f s) (f t) (p s) (p t) x y).symm
      _ = (V * D s * Vᴴ) * (V * D t * Vᴴ) := by rw [hP,hP]
      _ = V * ((D s * (Vᴴ*V)) * D t) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hleft,Matrix.mul_one,hD,← hP]
  let F : BinaryWord n →+ BinaryWord n :=
    ⟨⟨f,hfzero⟩, fun s t => (hfmul s t).symm⟩
  let H := F.range
  have hinvariant (s x : BinaryWord n) : ‖V (x+f s) c‖ = ‖V x c‖ := by
    have hmat : P s * V = V * D s := by rw [hP,Matrix.mul_assoc (V*D s),hleft,Matrix.mul_one]
    have hh := congrArg (fun A : Matrix (BinaryWord n) (BinaryWord n) ℂ => A x c) hmat
    change (monomialPauli (f s) (p s) * V) x c =
      (V * Matrix.diagonal (stabilizerCharacter s)) x c at hh
    rw [monomialPauli_mul_apply_column, Matrix.mul_diagonal] at hh
    have hn := congrArg norm hh
    simpa only [Complex.norm_mul, hp, norm_stabilizerCharacter, one_mul, mul_one] using hn
  have hnorm := column_normSq_sum V hleft c
  have hnonzero : ∃ a, V a c ≠ 0 := by
    by_contra! hn
    simp only [hn, Complex.normSq_zero, Finset.sum_const_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨a,ha⟩ := hnonzero
  have hsum_diag :
      (∑ s : BinaryWord n, stabilizerCharacter s c • D s) =
        Matrix.diagonal (fun y : BinaryWord n =>
          if y=c then (Fintype.card (BinaryWord n) : ℂ) else 0) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, D, Matrix.diagonal_apply_eq]
      simpa only [eq_comm (a := c)] using stabilizerCharacter_orthogonal c x
    · simp [D,Matrix.sum_apply,h]
  have havg (x y : BinaryWord n) :
      (∑ s : BinaryWord n, stabilizerCharacter s c * P s x y) =
        (Fintype.card (BinaryWord n) : ℂ) * (V x c * star (V y c)) := by
    have heq :
        (∑ s : BinaryWord n, stabilizerCharacter s c • P s) =
          V * (∑ s : BinaryWord n, stabilizerCharacter s c • D s) * Vᴴ := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hP]
    have hh := congrArg (fun A : Matrix (BinaryWord n) (BinaryWord n) ℂ => A x y) heq
    rw [hsum_diag] at hh
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hh
    have hcircuit :
        (V * Matrix.diagonal (fun y : BinaryWord n => if y=c then
          (Fintype.card (BinaryWord n) : ℂ) else 0) * Vᴴ) x y =
          (Fintype.card (BinaryWord n) : ℂ) * (V x c * star (V y c)) := by
      rw [Matrix.mul_apply]
      simp [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_ite,ite_mul,mul_assoc,mul_left_comm]
    exact hh.trans hcircuit
  have hregular (x : BinaryWord n) (hx : x ∈ cosetWords H a) : ‖V x c‖ = ‖V a c‖ := by
    have hx' : x-a ∈ F.range := by simpa [cosetWords,H] using hx
    obtain ⟨s,hs⟩ := hx'
    have heq : a+f s=x := by
      change f s = x-a at hs
      rw [hs]
      abel
    simpa only [heq] using hinvariant s a
  have hout (x : BinaryWord n) (hx : x ∉ cosetWords H a) : V x c = 0 := by
    have hz (s : BinaryWord n) : P s a x = 0 := by
      change (if x = a+f s then p s a else 0) = 0
      apply ite_eq_right
      intro h
      apply hx
      simp only [cosetWords,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨s,by change f s = x-a; rw [h]; abel⟩
    have h := havg a x
    simp only [hz,mul_zero,Finset.sum_const_zero] at h
    have hc : (Fintype.card (BinaryWord n) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hu : V a c * star (V x c) = 0 := (mul_eq_zero.mp h.symm).resolve_left hc
    exact star_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left ha)
  let S := cosetWords H a
  have hSa : a ∈ S := by simp [S, cosetWords]
  have hSpos : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨a,hSa⟩
  have hsimp :
      (∑ x : BinaryWord n, Complex.normSq (V x c)) = (S.card : ℝ) * ‖V a c‖^2 := by
    have hx (x : BinaryWord n) :
        Complex.normSq (V x c) = if x ∈ S then ‖V a c‖^2 else 0 := by
      by_cases he : x ∈ S
      · rw [ite_eq_left he, ← Complex.sq_norm, hregular x he]
      · rw [ite_eq_right he,hout x he,Complex.normSq_zero]
    simp_rw [hx]
    rw [← Finset.sum_filter]
    simp
  have hsquare : (S.card : ℝ) * ‖V a c‖^2 = 1 := hsimp.symm.trans hnorm
  have hmod : ‖V a c‖ = (Real.sqrt (S.card : ℝ))⁻¹ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
    rw [inv_pow, Real.sq_sqrt hSpos.le]
    calc
      ‖V a c‖^2 = (S.card : ℝ)⁻¹ * ((S.card : ℝ) * ‖V a c‖^2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]
      _ = _ := by rw [hsquare, mul_one]
  refine ⟨H,a,fun x => ?_⟩
  change ‖V x c‖ = if x ∈ S then (Real.sqrt (S.card : ℝ))⁻¹ else 0
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,hregular x hx,hmod]
  · rw [ite_eq_right hx,hout x hx,norm_zero]

end FourD43
