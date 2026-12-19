import Mathlib

open scoped BigOperators

namespace RenyiFlagScalar

variable {ι β : Type*} [Fintype ι]

/-- The frozen positive-order entropy specialized to alpha = 3/2. -/
noncomputable def entropy (p : ι → ℝ) : ℝ :=
  Real.log (∑ i, Real.rpow (p i) (3/2)) / (1-(3/2:ℝ))

def Probability (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i)=1

theorem power_sum_pos {p : ι → ℝ} (hp : Probability p) :
    0 < ∑ i, Real.rpow (p i) (3/2) := by
  classical
  obtain ⟨hn,hs⟩ := hp
  have hex : ∃ i, 0 < p i := by
    by_contra! h
    have hsum : (∑ i, p i) ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith only [hs,hsum]
  obtain ⟨i,hi⟩ := hex
  exact (Real.rpow_pos_of_pos hi _).trans_le
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hn j) _) (Finset.mem_univ i))

/-- Every normalized distribution whose entries are bounded by c
has order-3/2 entropy at least the min-entropy bound -log c. -/
theorem entropy_lower_of_cap {p : ι → ℝ} {c : ℝ}
    (hp : Probability p) (hc : 0 < c) (hcap : ∀ i, p i ≤ c) :
    -Real.log c ≤ entropy p := by
  have hsum : (∑ i, Real.rpow (p i) (3/2)) ≤ Real.rpow c (1/2) := by
    calc
      _ ≤ ∑ i, p i * Real.rpow c (1/2) := by
        apply Finset.sum_le_sum
        intro i _
        change (p i) ^ (3/2:ℝ) ≤ p i * c ^ (1/2:ℝ)
        rw [show (3/2:ℝ)=1+1/2 by norm_num,
          Real.rpow_add_of_nonneg (hp.1 i) (by norm_num) (by norm_num),Real.rpow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hp.1 i) (hcap i) (by norm_num)) (hp.1 i)
      _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
  have hlog := Real.log_le_log (power_sum_pos hp) hsum
  change Real.log (∑ i, Real.rpow (p i) (3/2)) ≤ Real.log (c ^ (1/2:ℝ)) at hlog
  rw [Real.log_rpow hc] at hlog
  unfold entropy
  norm_num at hlog ⊢
  linarith only [hlog]

theorem entropy_nonneg {p : ι → ℝ} (hp : Probability p) : 0 ≤ entropy p := by
  classical
  have hc (i : ι) : p i ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  simpa using entropy_lower_of_cap hp (by norm_num : (0:ℝ)<1) hc

/-- A single computational-basis outcome with weight one half gives
the parent entropy upper bound 3 log 2. -/
theorem entropy_upper_of_half {p : ι → ℝ}
    (hp : Probability p) (i : ι) (hi : p i = 1/2) :
    entropy p ≤ 3*Real.log 2 := by
  classical
  have hsum : Real.rpow (1/2:ℝ) (3/2) ≤ ∑ j, Real.rpow (p j) (3/2) := by
    rw [← hi]
    exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp.1 j) _) (Finset.mem_univ i)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) _) hsum
  rw [Real.log_rpow (by norm_num : (0:ℝ)<1/2),Real.log_div (by norm_num) (by norm_num),Real.log_one] at hlog
  unfold entropy
  norm_num at hlog ⊢
  linarith only [hlog]

/-- Exact natural-logarithm separation obtained from (29/25)^16 > 8. -/
theorem numeric_separation : 3*Real.log 2 < 16*Real.log (29/25) := by
  have h : Real.log ((2:ℝ)^3) < Real.log ((29/25:ℝ)^16) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  exact h

theorem entropy_lower_magic32 {p : ι → ℝ} (hp : Probability p)
    (hcap : ∀ i, p i ≤ (25/29:ℝ)^32) :
    32*Real.log (29/25) ≤ entropy p := by
  have h := entropy_lower_of_cap hp (by positivity : 0 < (25/29:ℝ)^32) hcap
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at h
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num at h
  linarith only [h]

/-- This infimum reproduces the frozen target's entropy set with
admissibility and distribution supplied by the Clifford construction. -/
noncomputable def basisInf (good : β → Prop) (p : β → ι → ℝ) : ℝ :=
  sInf {h : ℝ | ∃ b : β, good b ∧ h=entropy (p b)}

theorem basisInf_lower (good : β → Prop) (p : β → ι → ℝ)
    (hne : ∃ b, good b) {a : ℝ}
    (hlow : ∀ b, good b → a ≤ entropy (p b)) :
    a ≤ basisInf good p := by
  unfold basisInf
  apply le_csInf
  · obtain ⟨b,hb⟩ := hne
    exact ⟨entropy (p b), b, hb, rfl⟩
  · intro h hh
    obtain ⟨b,hb,rfl⟩ := hh
    exact hlow b hb

theorem basisInf_nonneg (good : β → Prop) (p : β → ι → ℝ)
    (hne : ∃ b, good b) (hp : ∀ b, good b → Probability (p b)) :
    0 ≤ basisInf good p :=
  basisInf_lower good p hne (fun b hb => entropy_nonneg (hp b hb))

theorem basisInf_upper_of_half (good : β → Prop) (p : β → ι → ℝ)
    (hp : ∀ b, good b → Probability (p b))
    (b : β) (hb : good b) (i : ι) (hi : p b i=1/2) :
    basisInf good p ≤ 3*Real.log 2 := by
  have hbelow : BddBelow {h : ℝ | ∃ b : β, good b ∧ h=entropy (p b)} := by
    refine ⟨0,?_⟩
    intro h hh
    obtain ⟨b,hb,rfl⟩ := hh
    exact entropy_nonneg (hp b hb)
  have hinf : basisInf good p ≤ entropy (p b) :=
    csInf_le hbelow ⟨b,hb,rfl⟩
  exact hinf.trans (entropy_upper_of_half (hp b hb) i hi)

theorem basisInf_lower_magic32 (good : β → Prop) (p : β → ι → ℝ)
    (hne : ∃ b, good b) (hp : ∀ b, good b → Probability (p b))
    (hcap : ∀ b, good b → ∀ i, p b i ≤ (25/29:ℝ)^32) :
    32*Real.log (29/25) ≤ basisInf good p :=
  basisInf_lower good p hne (fun b hb => entropy_lower_magic32 (hp b hb) (hcap b hb))

/-- Strict balanced-flag comparison directly at the frozen sInf level. -/
theorem balanced_flag_strict (good : β → Prop) (parent branch0 branch1 : β → ι → ℝ)
    (hp : ∀ b, good b → Probability (parent b))
    (h0 : ∀ b, good b → Probability (branch0 b))
    (h1 : ∀ b, good b → Probability (branch1 b))
    (hcap : ∀ b, good b → ∀ i, branch1 b i ≤ (25/29:ℝ)^32)
    (b : β) (hb : good b) (i : ι) (hi : parent b i=1/2) :
    basisInf good parent < (1/2)*basisInf good branch0+(1/2)*basisInf good branch1 := by
  have hparent := basisInf_upper_of_half good parent hp b hb i hi
  have hzero := basisInf_nonneg good branch0 ⟨b,hb⟩ h0
  have hone := basisInf_lower_magic32 good branch1 ⟨b,hb⟩ h1 hcap
  linarith only [hparent,hzero,hone,numeric_separation]


end RenyiFlagScalar
