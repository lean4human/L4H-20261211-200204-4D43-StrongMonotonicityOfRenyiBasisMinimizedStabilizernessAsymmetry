import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let Bits (n : ℕ) := Fin n → Bool
    let State (n : ℕ) := Bits n → ℂ
    let Operator (n : ℕ) := Bits n → Bits n → ℂ
    let act (n : ℕ) (u : Operator n) (ψ : State n) : State n :=
      fun x => Finset.univ.sum (fun y => u x y * ψ y)
    let pauli (n : ℕ) (flips signs : Bits n) (phase : Fin 4)
        (ψ : State n) : State n :=
      fun x =>
        Complex.I ^ phase.val *
          (-1 : ℂ) ^ (Finset.univ.sum
            (fun j : Fin n => if signs j && x j then (1 : ℕ) else 0)) *
          ψ (fun j => if flips j then !(x j) else x j)
    let isClifford (n : ℕ) (u : Operator n) : Prop :=
      (∀ a b : Bits n,
        Finset.univ.sum (fun x => star (u x a) * u x b) =
          (if a = b then (1 : ℂ) else 0)) ∧
      (∀ (flips signs : Bits n) (phase : Fin 4),
        ∃ (imageFlips imageSigns : Bits n) (imagePhase : Fin 4),
          ∀ ψ : State n,
            act n u (pauli n flips signs phase ψ) =
              pauli n imageFlips imageSigns imagePhase (act n u ψ))
    let entropy (n : ℕ) (α : ℝ) (p : Bits n → ℝ) : ℝ :=
      if α = 0 then
        Real.log (((Finset.univ.filter (fun x : Bits n => 0 < p x)).card : ℕ) : ℝ)
      else
        Real.log (Finset.univ.sum (fun x => Real.rpow (p x) α)) / (1 - α)
    let asymmetry (n : ℕ) (α : ℝ) (ψ : State n) : ℝ :=
      sInf {h : ℝ | ∃ u : Operator n, isClifford n u ∧
        h = entropy n α
          (fun x => Complex.normSq (act n (fun a b => star (u b a)) ψ x))}
    ∀ α : ℝ,
      ((1 < α ∧ α < 2) ∨ (0 ≤ α ∧ α < 1 ∧ α ≠ (1 / 2 : ℝ))) →
      ∀ n m : ℕ, m < n →
      ∀ (measured : Fin m ↪ Fin n) (ψ : State n),
        Finset.univ.sum (fun x => Complex.normSq (ψ x)) = 1 →
        let projected (outcome : Bits m) : State n :=
          fun x => if ∀ j : Fin m, x (measured j) = outcome j then ψ x else 0
        let weight (outcome : Bits m) : ℝ :=
          Finset.univ.sum (fun x => Complex.normSq (projected outcome x))
        Finset.univ.sum (fun outcome : Bits m =>
          if 0 < weight outcome then
            weight outcome * asymmetry n α
              (fun x => projected outcome x / (Real.sqrt (weight outcome) : ℂ))
          else 0) ≤ asymmetry n α ψ
