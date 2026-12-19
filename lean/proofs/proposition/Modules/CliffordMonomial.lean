import AffineOverlap
import FlaggedState

open Matrix Finset
open scoped BigOperators

namespace FourD43

open RenyiBMSA (Bits Operator act pauli isClifford)

def bitEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by
    obtain ⟨i,rfl⟩ := (ZMod.finEquiv 2).surjective x
    fin_cases i <;> decide

def bitsEquiv (n : ℕ) : Bits n ≃ BinaryWord n :=
  Equiv.piCongrRight fun _ => bitEquiv

private theorem bitEquiv_flip (q b : Bool) :
    bitEquiv (if q then !b else b) = bitEquiv b + bitEquiv q := by
  cases q <;> cases b <;> decide

private def localCharacter (s x : ZMod 2) : ℂ :=
  if s = 1 ∧ x = 1 then -1 else 1

def stabilizerCharacter {n : ℕ} (s x : BinaryWord n) : ℂ :=
  ∏ i, localCharacter (s i) (x i)

private theorem binary_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv 2).surjective x
  fin_cases i <;> decide

private theorem localCharacter_add (s t x : ZMod 2) :
    localCharacter (s+t) x = localCharacter s x * localCharacter t x := by
  rcases binary_cases s with rfl | rfl <;> rcases binary_cases t with rfl | rfl <;>
    rcases binary_cases x with rfl | rfl <;>
    norm_num [localCharacter, show (1 : ZMod 2) + 1 = 0 by decide]
  decide

theorem stabilizerCharacter_add {n : ℕ} (s t x : BinaryWord n) :
    stabilizerCharacter (s+t) x = stabilizerCharacter s x * stabilizerCharacter t x := by
  simp only [stabilizerCharacter, Pi.add_apply, localCharacter_add, Finset.prod_mul_distrib]

theorem stabilizerCharacter_zero {n : ℕ} (x : BinaryWord n) :
    stabilizerCharacter 0 x = 1 := by simp [stabilizerCharacter, localCharacter]

theorem norm_stabilizerCharacter {n : ℕ} (s x : BinaryWord n) :
    ‖stabilizerCharacter s x‖ = 1 := by
  rw [stabilizerCharacter, norm_prod]
  simp [localCharacter, apply_ite norm]

private theorem localCharacter_sum (x y : ZMod 2) :
    (∑ s, localCharacter s x * localCharacter s y) = if x = y then 2 else 0 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  change localCharacter 0 x * localCharacter 0 y +
    localCharacter 1 x * localCharacter 1 y = _
  rcases binary_cases x with rfl | rfl <;> rcases binary_cases y with rfl | rfl <;>
    norm_num [localCharacter]

theorem stabilizerCharacter_orthogonal {n : ℕ} (x y : BinaryWord n) :
    (∑ s : BinaryWord n, stabilizerCharacter s x * stabilizerCharacter s y) =
      if x = y then (Fintype.card (BinaryWord n) : ℂ) else 0 := by
  simp only [stabilizerCharacter, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ZMod 2)
    (fun i s => localCharacter s (x i) * localCharacter s (y i))]
  simp only [localCharacter_sum]
  by_cases h : x = y
  · subst y
    simp [ZMod.card]
  · rw [ite_eq_right h]
    have hneq : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := hneq
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem character_from_bool {n : ℕ} (s x : Bits n) :
    stabilizerCharacter (bitsEquiv n s) (bitsEquiv n x) =
      (-1 : ℂ) ^ ∑ i, if s i && x i then (1 : ℕ) else 0 := by
  rw [← Finset.prod_pow_eq_pow_sum]
  unfold stabilizerCharacter
  apply Finset.prod_congr rfl
  intro i _
  change localCharacter (bitEquiv (s i)) (bitEquiv (x i)) = _
  cases hs : s i <;> cases hx : x i <;> simp [localCharacter,bitEquiv]

/-- A matrix with one possibly nonzero entry per row, at translation by f. -/
def monomialPauli {n : ℕ} (f : BinaryWord n) (q : BinaryWord n → ℂ) :
    Matrix (BinaryWord n) (BinaryWord n) ℂ :=
  fun x y => if y = x+f then q x else 0

theorem monomialPauli_mul_apply {n : ℕ} (f g : BinaryWord n)
    (p q : BinaryWord n → ℂ) (x y : BinaryWord n) :
    (monomialPauli f p * monomialPauli g q) x y =
      if y = x+(f+g) then p x * q (x+f) else 0 := by
  rw [Matrix.mul_apply]
  simp only [monomialPauli, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_assoc]
  by_cases h : y = x + (f + g) <;> simp [h]

theorem monomialPauli_mul_apply_column {n : ℕ} (f : BinaryWord n)
    (q : BinaryWord n → ℂ) (U : Matrix (BinaryWord n) (BinaryWord n) ℂ) (x y : BinaryWord n) :
    (monomialPauli f q * U) x y = q x * U (x+f) y := by
  rw [Matrix.mul_apply]
  simp [monomialPauli, ite_mul]

/-- Change from Boolean indexing to the binary field without changing matrix entries. -/
def cliffordMatrix {n : ℕ} (u : Operator n) : Matrix (BinaryWord n) (BinaryWord n) ℂ :=
  fun x y => u ((bitsEquiv n).symm x) ((bitsEquiv n).symm y)

theorem cliffordMatrix_left_unitary {n : ℕ} {u : Operator n} (hu : isClifford n u) :
    (cliffordMatrix u)ᴴ * cliffordMatrix u = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z : BinaryWord n, star (u ((bitsEquiv n).symm z) ((bitsEquiv n).symm x)) *
    u ((bitsEquiv n).symm z) ((bitsEquiv n).symm y)) = _
  rw [(bitsEquiv n).symm.sum_comp (fun z => star (u z ((bitsEquiv n).symm x)) *
    u z ((bitsEquiv n).symm y))]
  have h := hu.1 ((bitsEquiv n).symm x) ((bitsEquiv n).symm y)
  simpa only [(bitsEquiv n).symm.injective.eq_iff] using h

theorem clifford_conjugates_diagonal {n : ℕ} {u : Operator n} (hu : isClifford n u)
    (s : BinaryWord n) :
    ∃ (f : BinaryWord n) (q : BinaryWord n → ℂ), (∀ x, ‖q x‖ = 1) ∧
      monomialPauli f q =
        cliffordMatrix u * Matrix.diagonal (stabilizerCharacter s) * (cliffordMatrix u)ᴴ := by
  let e := bitsEquiv n
  let signs := e.symm s
  obtain ⟨flips, signs', phase, hnormal⟩ := hu.2 (fun _ => false) signs 0
  let f := e flips
  let q (x : BinaryWord n) := Complex.I ^ phase.val * stabilizerCharacter (e signs') x
  refine ⟨f,q, fun x => by simp [q,norm_pow,norm_stabilizerCharacter], ?_⟩
  let V := cliffordMatrix u
  have hleft : Vᴴ * V = 1 := cliffordMatrix_left_unitary hu
  have hright : V * Vᴴ = 1 := mul_eq_one_comm.mp hleft
  have hmul : monomialPauli f q * V = V * Matrix.diagonal (stabilizerCharacter s) := by
    ext x y
    rw [monomialPauli_mul_apply_column, Matrix.mul_diagonal]
    let ψ : RenyiBMSA.State n := fun j => if j = e.symm y then 1 else 0
    have hδ (z : Bits n) : act n u ψ z = u z (e.symm y) := by
      simp [act,ψ,mul_ite]
    have hψ (z : Bits n) : pauli n (fun _ => false) signs 0 ψ z =
        stabilizerCharacter s y * ψ z := by
      by_cases hz : z = e.symm y
      · subst z
        have hchar := character_from_bool signs (e.symm y)
        have heS : bitsEquiv n signs = s := e.apply_symm_apply s
        have heY : bitsEquiv n (e.symm y) = y := e.apply_symm_apply y
        rw [heS,heY] at hchar
        simp [pauli,ψ,hchar]
      · simp [pauli,ψ,hz]
    have he (b : Bits n) :
        e (fun j => if flips j then !(b j) else b j) = e b + f := by
      funext j
      exact bitEquiv_flip (flips j) (b j)
    have ht := congrFun (hnormal ψ) (e.symm x)
    rw [show pauli n (fun _ => false) signs 0 ψ = fun z => stabilizerCharacter s y * ψ z
          from funext hψ] at ht
    have hl : act n u (fun z => stabilizerCharacter s y * ψ z) (e.symm x) =
        V x y * stabilizerCharacter s y := by
      simp [act,ψ,V,cliffordMatrix,mul_ite,e]
    rw [hl] at ht
    have hr : pauli n flips signs' phase (act n u ψ) (e.symm x) = q x * V (x+f) y := by
      unfold pauli
      rw [← character_from_bool signs' (e.symm x)]
      have hex : bitsEquiv n (e.symm x) = x := e.apply_symm_apply x
      rw [hex,hδ]
      congr 2
      change (fun j => if flips j then !((e.symm x) j) else (e.symm x) j) = e.symm (x+f)
      apply e.injective
      rw [he,e.apply_symm_apply,e.apply_symm_apply]
    rw [hr] at ht
    exact ht.symm
  have hr := congrArg (fun A : Matrix (BinaryWord n) (BinaryWord n) ℂ => A * Vᴴ) hmul
  change (monomialPauli f q * V) * Vᴴ = (V * Matrix.diagonal (stabilizerCharacter s)) * Vᴴ at hr
  rwa [Matrix.mul_assoc (monomialPauli f q), hright, Matrix.mul_one] at hr

end FourD43
