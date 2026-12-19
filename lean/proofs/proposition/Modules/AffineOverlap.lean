import Mathlib

open Finset
open scoped BigOperators

namespace FourD43

abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2

noncomputable def cosetWords {n : ℕ} (H : AddSubgroup (BinaryWord n)) (a : BinaryWord n) :
    Finset (BinaryWord n) := by
  classical
  exact univ.filter fun x => x-a ∈ H

private def zeroHead (n : ℕ) : BinaryWord n →+ BinaryWord (n+1) where
  toFun x := Fin.cons 0 x
  map_zero' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private def fiber {n : ℕ} (S : Finset (BinaryWord (n+1))) (b : ZMod 2) :
    Finset (BinaryWord n) :=
  univ.filter fun x => Fin.cons b x ∈ S

private theorem fiber_coset {n : ℕ} (H : AddSubgroup (BinaryWord (n+1)))
    (a : BinaryWord (n+1)) (b : ZMod 2) {y : BinaryWord n}
    (hy : y ∈ fiber (cosetWords H a) b) :
    fiber (cosetWords H a) b = cosetWords (H.comap (zeroHead n)) y := by
  classical
  ext x
  simp only [fiber, cosetWords, mem_filter, mem_univ, true_and, AddSubgroup.mem_comap] at hy ⊢
  have hdiff : zeroHead n (x-y) = Fin.cons b x - Fin.cons b y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [zeroHead]
  rw [hdiff]
  constructor
  · intro hx
    convert H.sub_mem hx hy using 1
    abel
  · intro hx
    convert H.add_mem hx hy using 1
    abel

private theorem coset_card_eq {n : ℕ} (H : AddSubgroup (BinaryWord n)) (a b : BinaryWord n) :
    (cosetWords H a).card = (cosetWords H b).card := by
  classical
  apply Finset.card_bij (fun x _ => x-a+b)
  · intro x hx
    simpa [cosetWords, sub_eq_add_neg, add_assoc] using hx
  · intro x _ y _ h
    have h' := add_right_cancel h
    calc
      x = (x-a)+a := (sub_add_cancel x a).symm
      _ = (y-a)+a := congrArg (fun z => z+a) h'
      _ = y := sub_add_cancel y a
  · intro x hx
    refine ⟨x-b+a, ?_, ?_⟩
    · simpa [cosetWords, sub_eq_add_neg, add_assoc] using hx
    · abel

private def headTail (n : ℕ) : ZMod 2 × BinaryWord n ≃ BinaryWord (n+1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by
    ext <;> simp [Fin.tail]
  right_inv := Fin.cons_self_tail

private theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x, f x = f 0 + f 1 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]
  rfl

private theorem sum_fibers {n : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Finset (BinaryWord (n+1))) (f : BinaryWord (n+1) → M) :
    (∑ x ∈ S, f x) =
      (∑ x ∈ fiber S 0, f (Fin.cons 0 x)) + ∑ x ∈ fiber S 1, f (Fin.cons 1 x) := by
  classical
  calc
    _ = ∑ x : BinaryWord (n+1), if x ∈ S then f x else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ p : ZMod 2 × BinaryWord n,
        if (headTail n p) ∈ S then f (headTail n p) else 0 := ((headTail n).sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_zmod_two]
      simp only [headTail, Equiv.coe_fn_mk, fiber, Finset.sum_filter]
      rfl

private theorem card_fibers {n : ℕ} (S : Finset (BinaryWord (n+1))) :
    S.card = (fiber S 0).card + (fiber S 1).card := by
  simpa using sum_fibers S (fun _ => (1 : ℕ))

private theorem amplitude_fibers {n : ℕ} (S : Finset (BinaryWord (n+1)))
    (f : Fin (n+1) → ZMod 2 → ℝ) :
    (∑ x ∈ S, ∏ i, f i (x i)) =
      f 0 0 * (∑ x ∈ fiber S 0, ∏ i : Fin n, f i.succ (x i)) +
      f 0 1 * (∑ x ∈ fiber S 1, ∏ i : Fin n, f i.succ (x i)) := by
  rw [sum_fibers]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.mul_sum]

/-- On an affine set of binary words, the sum of nonnegative product amplitudes
is bounded by the square root of the set size times the product of local bounds. -/
theorem affine_amplitude_le (n : ℕ) (f : Fin n → ZMod 2 → ℝ) (bound : Fin n → ℝ)
    (hf : ∀ i b, 0 ≤ f i b) (hbound : ∀ i b, f i b ≤ bound i)
    (hbalanced : ∀ i, f i 0 + f i 1 ≤ Real.sqrt 2 * bound i)
    (H : AddSubgroup (BinaryWord n)) (a : BinaryWord n) :
    (∑ x ∈ cosetWords H a, ∏ i, f i (x i)) ≤
      Real.sqrt ((cosetWords H a).card : ℝ) * ∏ i, bound i := by
  classical
  induction n with
  | zero =>
      have he : cosetWords H a = {a} := by
        ext x
        have h : x = a := Subsingleton.elim _ _
        subst x
        simp only [cosetWords, mem_filter, mem_univ, true_and, sub_self,
          AddSubgroup.zero_mem, mem_singleton, eq_self]
      simp [he]
  | succ n ih =>
      let S := cosetWords H a
      let A (b : ZMod 2) := ∑ x ∈ fiber S b, ∏ i : Fin n, f i.succ (x i)
      let B := ∏ i : Fin n, bound i.succ
      have hb (i : Fin (n+1)) : 0 ≤ bound i := (hf i 0).trans (hbound i 0)
      have hB : 0 ≤ B := Finset.prod_nonneg fun i _ => hb i.succ
      have hA (b : ZMod 2) : A b ≤ Real.sqrt ((fiber S b).card : ℝ) * B := by
        by_cases hne : (fiber S b).Nonempty
        · obtain ⟨y,hy⟩ := hne
          have he := fiber_coset H a b hy
          change (∑ x ∈ fiber S b, ∏ i : Fin n, f i.succ (x i)) ≤ _
          rw [he]
          exact ih (fun i => f i.succ) (fun i => bound i.succ)
            (fun i => hf i.succ) (fun i => hbound i.succ) (fun i => hbalanced i.succ)
            (H.comap (zeroHead n)) y
        · have he : fiber S b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          simp [A, he]
      have hfib := card_fibers S
      change (∑ x ∈ S, ∏ i, f i (x i)) ≤ _
      rw [amplitude_fibers, Fin.prod_univ_succ (fun i => bound i)]
      change f 0 0 * A 0 + f 0 1 * A 1 ≤ Real.sqrt (S.card : ℝ) * (bound 0 * B)
      by_cases hzero : (fiber S 0).Nonempty
      · by_cases hone : (fiber S 1).Nonempty
        · obtain ⟨y₀,hy₀⟩ := hzero
          obtain ⟨y₁,hy₁⟩ := hone
          have hc : (fiber S 0).card = (fiber S 1).card := by
            rw [fiber_coset H a 0 hy₀, fiber_coset H a 1 hy₁]
            exact coset_card_eq _ _ _
          have hc' : (S.card : ℝ) = 2 * ((fiber S 1).card : ℝ) := by
            rw [hfib, hc, Nat.cast_add, two_mul]
          have hA₀ := hA 0
          rw [hc] at hA₀
          calc
            _ ≤ f 0 0 * (Real.sqrt ((fiber S 1).card : ℝ) * B) +
                f 0 1 * (Real.sqrt ((fiber S 1).card : ℝ) * B) :=
              add_le_add (mul_le_mul_of_nonneg_left hA₀ (hf 0 0))
                (mul_le_mul_of_nonneg_left (hA 1) (hf 0 1))
            _ = (f 0 0 + f 0 1) * (Real.sqrt ((fiber S 1).card : ℝ) * B) := by ring
            _ ≤ (Real.sqrt 2 * bound 0) * (Real.sqrt ((fiber S 1).card : ℝ) * B) :=
              mul_le_mul_of_nonneg_right (hbalanced 0) (mul_nonneg (Real.sqrt_nonneg _) hB)
            _ = _ := by rw [hc', Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]; ring
        · have he := Finset.not_nonempty_iff_eq_empty.mp hone
          have hc : S.card = (fiber S 0).card := by simp [hfib, he]
          have hz : A 1 = 0 := by simp [A, he]
          rw [hz, mul_zero, add_zero, hc]
          exact (mul_le_mul_of_nonneg_left (hA 0) (hf 0 0)).trans (by
            rw [← mul_assoc, mul_comm (f 0 0), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbound 0 0) hB) (Real.sqrt_nonneg _))
      · have he := Finset.not_nonempty_iff_eq_empty.mp hzero
        have hc : S.card = (fiber S 1).card := by simp [hfib, he]
        have hz : A 0 = 0 := by simp [A, he]
        rw [hz, mul_zero, zero_add, hc]
        exact (mul_le_mul_of_nonneg_left (hA 1) (hf 0 1)).trans (by
          rw [← mul_assoc, mul_comm (f 0 1), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbound 0 1) hB) (Real.sqrt_nonneg _))

theorem affine_probability_le {n : ℕ} (v : Fin n → ZMod 2 → ℂ) (bound : Fin n → ℝ)
    (hbound : ∀ i b, ‖v i b‖ ≤ bound i)
    (hbalanced : ∀ i, ‖v i 0‖ + ‖v i 1‖ ≤ Real.sqrt 2 * bound i)
    (H : AddSubgroup (BinaryWord n)) (a : BinaryWord n) (φ : BinaryWord n → ℂ)
    (hφ : ∀ x, ‖φ x‖ ≤ if x ∈ cosetWords H a then
      (Real.sqrt ((cosetWords H a).card : ℝ))⁻¹ else 0) :
    Complex.normSq (∑ x, star (φ x) * ∏ i, v i (x i)) ≤ (∏ i, bound i)^2 := by
  classical
  let S := cosetWords H a
  let R := Real.sqrt (S.card : ℝ)
  have hmem : a ∈ S := by simp [S, cosetWords]
  have hR : 0 < R := Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr ⟨a,hmem⟩)
  have ha := affine_amplitude_le n (fun i b => ‖v i b‖) bound
    (fun _ _ => norm_nonneg _) hbound hbalanced H a
  change (∑ x ∈ S, ∏ i, ‖v i (x i)‖) ≤ R * ∏ i, bound i at ha
  rw [← Complex.sq_norm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖∑ x, star (φ x) * ∏ i, v i (x i)‖ ≤ ∑ x, ‖star (φ x) * ∏ i, v i (x i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ x, if x ∈ S then R⁻¹ * ∏ i, ‖v i (x i)‖ else 0 := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, norm_prod, Complex.star_def, Complex.norm_conj]
      have hx := hφ x
      change ‖φ x‖ ≤ if x ∈ S then R⁻¹ else 0 at hx
      by_cases h : x ∈ S
      · simp only [h, ite_true] at hx ⊢
        exact mul_le_mul_of_nonneg_right hx (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      · simp only [h, ite_false] at hx ⊢
        exact mul_nonpos_of_nonpos_of_nonneg hx (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = R⁻¹ * ∑ x ∈ S, ∏ i, ‖v i (x i)‖ := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      simp
    _ ≤ R⁻¹ * (R * ∏ i, bound i) := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hR.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]

end FourD43
