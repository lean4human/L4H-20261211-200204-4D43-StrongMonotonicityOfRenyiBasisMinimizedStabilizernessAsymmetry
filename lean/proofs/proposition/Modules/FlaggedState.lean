import Mathlib

open scoped BigOperators

namespace RenyiBMSA

noncomputable section

open Classical

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := Bits n → ℂ
abbrev Operator (n : ℕ) := Bits n → Bits n → ℂ
def act (n : ℕ) (u : Operator n) (ψ : State n) : State n :=
  fun x => Finset.univ.sum (fun y => u x y * ψ y)
def pauli (n : ℕ) (flips signs : Bits n) (phase : Fin 4)
    (ψ : State n) : State n :=
  fun x =>
    Complex.I ^ phase.val *
      (-1 : ℂ) ^ (Finset.univ.sum
        (fun j : Fin n => if signs j && x j then (1 : ℕ) else 0)) *
      ψ (fun j => if flips j then !(x j) else x j)
def isClifford (n : ℕ) (u : Operator n) : Prop :=
  (∀ a b : Bits n,
    Finset.univ.sum (fun x => star (u x a) * u x b) =
      (if a = b then (1 : ℂ) else 0)) ∧
  (∀ (flips signs : Bits n) (phase : Fin 4),
    ∃ (imageFlips imageSigns : Bits n) (imagePhase : Fin 4),
      ∀ ψ : State n,
        act n u (pauli n flips signs phase ψ) =
          pauli n imageFlips imageSigns imagePhase (act n u ψ))
def entropy (n : ℕ) (α : ℝ) (p : Bits n → ℝ) : ℝ :=
  if α = 0 then
    Real.log (((Finset.univ.filter (fun x : Bits n => 0 < p x)).card : ℕ) : ℝ)
  else
    Real.log (Finset.univ.sum (fun x => Real.rpow (p x) α)) / (1 - α)
def asymmetry (n : ℕ) (α : ℝ) (ψ : State n) : ℝ :=
  sInf {h : ℝ | ∃ u : Operator n, isClifford n u ∧
    h = entropy n α
      (fun x => Complex.normSq (act n (fun a b => star (u b a)) ψ x))}

def probability (n : ℕ) (ψ : State n) : ℝ :=
  ∑ x, Complex.normSq (ψ x)

theorem probability_product (n : ℕ) (v : Fin n → Bool → ℂ) :
    probability n (fun x => ∏ j, v j (x j)) =
      ∏ j, ∑ b, Complex.normSq (v j b) := by
  simpa only [probability, map_prod] using
    (Fintype.prod_sum (fun j b => Complex.normSq (v j b))).symm

def embedFlag (n : ℕ) : Fin 1 ↪ Fin (n + 1) :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

def split (n : ℕ) : Bool × Bits n ≃ Bits (n + 1) :=
  Fin.consEquiv (fun _ => Bool)

theorem probability_flag (n : ℕ) (ψ : State (n + 1)) :
    probability (n + 1) ψ =
      ∑ b : Bool, probability n (fun x => ψ (split n (b, x))) := by
  unfold probability
  calc
    _ = ∑ p : Bool × Bits n, Complex.normSq (ψ (split n p)) :=
      (Fintype.sum_equiv (split n) _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

def vacuum (n : ℕ) (x : Bits n) : ℂ :=
  if x = (fun _ => false) then 1 else 0

theorem probability_vacuum (n : ℕ) : probability n (vacuum n) = 1 := by
  simp [probability, vacuum, apply_ite Complex.normSq]

def flagged (n : ℕ) (a b : State n) (x : Bits (n + 1)) : ℂ :=
  (↑(Real.sqrt (1 / 2 : ℝ)) : ℂ) * if x 0 then b (Fin.tail x) else a (Fin.tail x)

theorem norm_half : Complex.normSq (↑(Real.sqrt (1 / 2 : ℝ)) : ℂ) = 1 / 2 := by
  rw [Complex.normSq_ofReal]
  exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem probability_smul (n : ℕ) (c : ℂ) (ψ : State n) :
    probability n (fun x => c * ψ x) = Complex.normSq c * probability n ψ := by
  simp only [probability, Complex.normSq_mul, Finset.mul_sum]

theorem probability_flagged (n : ℕ) (a b : State n)
    (ha : probability n a = 1) (hb : probability n b = 1) :
    probability (n + 1) (flagged n a b) = 1 := by
  rw [probability_flag, Fintype.sum_bool]
  change probability n (fun x => (↑(Real.sqrt (1 / 2 : ℝ)) : ℂ) * b x) +
    probability n (fun x => (↑(Real.sqrt (1 / 2 : ℝ)) : ℂ) * a x) = 1
  rw [probability_smul, probability_smul, norm_half, hb, ha]
  norm_num

def flagBranch (n : ℕ) (b : Bool) (ψ : State n) (x : Bits (n + 1)) : ℂ :=
  if x 0 = b then ψ (Fin.tail x) else 0

def projectedFlag (n : ℕ) (b : Bool) (ψ : State (n + 1)) (x : Bits (n + 1)) : ℂ :=
  if x 0 = b then ψ x else 0

theorem flagBranch_false_probability (n : ℕ) (ψ : State n) :
    probability (n + 1) (flagBranch n false ψ) = probability n ψ := by
  rw [probability_flag, Fintype.sum_bool]
  simp [split, flagBranch, probability, Fin.consEquiv]

theorem flagBranch_true_probability (n : ℕ) (ψ : State n) :
    probability (n + 1) (flagBranch n true ψ) = probability n ψ := by
  rw [probability_flag, Fintype.sum_bool]
  simp [split, flagBranch, probability, Fin.consEquiv]

theorem flagProjection_eq (n : ℕ) (b : Bool) (a c : State n) :
    projectedFlag n b (flagged n a c) =
      fun x => (↑(Real.sqrt (1 / 2 : ℝ)) : ℂ) *
        flagBranch n b (if b then c else a) x := by
  funext x
  cases b <;> cases hx : x 0 <;> simp [projectedFlag, flagged, flagBranch, hx]

theorem flagProjection_normalized (n : ℕ) (b : Bool) (a c : State n)
    (ha : probability n a = 1) (hc : probability n c = 1) :
    let proj := projectedFlag n b (flagged n a c)
    probability (n + 1) proj = 1 / 2 ∧
      (fun x => proj x / (↑(Real.sqrt (probability (n + 1) proj)) : ℂ)) =
        flagBranch n b (if b then c else a) := by
  dsimp only
  rw [flagProjection_eq, probability_smul, norm_half]
  have h : probability (n + 1) (flagBranch n b (if b then c else a)) = 1 := by
    cases b
    · exact (flagBranch_false_probability n a).trans ha
    · exact (flagBranch_true_probability n c).trans hc
  rw [h, mul_one]
  refine ⟨rfl, ?_⟩
  funext x
  have hn : (↑(Real.sqrt (1 / 2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  field_simp

def amp (b : Bool) : ℂ :=
  ↑((if b then 2 else 5 : ℝ) / Real.sqrt 29)

def magic (n : ℕ) (x : Bits n) : ℂ := ∏ j, amp (x j)

theorem amp_prob (b : Bool) :
    Complex.normSq (amp b) = if b then 4 / 29 else 25 / 29 := by
  unfold amp
  rw [Complex.normSq_ofReal, ← sq, div_pow, Real.sq_sqrt (by norm_num)]
  cases b <;> norm_num

theorem magic_prob (n : ℕ) : probability n (magic n) = 1 := by
  unfold magic
  rw [probability_product]
  norm_num [amp_prob]

end

end RenyiBMSA
