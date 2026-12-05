module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Rios, Jie Xu, "Experimental
   Designs for Optimizing Last-Mile Delivery", arXiv:2410.17392 (v1),
   https://arxiv.org/abs/2410.17392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17392.Defs

/-!
# Heuristic Search Algorithms for Optimal Fractional Designs

Formalization of Algorithm 2 (`\label{alg:BB}`, Bubble Sorting Algorithm) and Algorithm 3
(`\label{Alg:SA}`, Simulated Annealing Algorithm) from Section 3.2 of Nicholas Rios and Jie Xu,
*Experimental Designs for Optimizing Last-Mile Delivery* (`arXiv:2410.17392v1`), proved under
standard Lean axioms:

1. **Row position swap (`swapRowPositions`, `isHamiltonianTour_swapRowPositions`)**:
   Exchanging two positions in a row of a fractional design preserves the Hamiltonian tour
   property of every row.
2. **Algorithm 2 — Bubble Sorting Algorithm (`bubbleExchangeStep`, `bubbleSortPass`,
   `bubbleSortDesign`)**:
   Greedy adjacent-position exchanges along a schedule of `(row, position)` pairs preserve the
   Hamiltonian tour property and are monotonically non-decreasing in the optimality criterion
   $\phi$.
3. **Algorithm 3 — Simulated Annealing Algorithm (`saAcceptProb`, `saStep`, `saRun`)**:
   Metropolis-style acceptance threshold with logarithmic cooling schedule, preserving the
   Hamiltonian tour property for both current and best-so-far designs and guaranteeing that the
   returned best-so-far design $D^*$ achieves a criterion value at least that of the initial
   design $D_0$.
-/

public section

namespace Papers.arxiv_2410_17392

/-! ### 1. Row Position Exchange Operator -/

/-- Exchange the vertices at tour positions `j₁` and `j₂` in row `r` of an `n`-run design
`D : Fin n → (Fin m → Fin m)` (Step 3 of Algorithm 2 and Step 4 of Algorithm 3). -/
def swapRowPositions {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (r : Fin n) (j₁ j₂ : Fin m) : Fin n → (Fin m → Fin m) :=
  Function.update D r (D r ∘ Equiv.swap j₁ j₂)

theorem swapRowPositions_def {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (r : Fin n) (j₁ j₂ : Fin m) :
    swapRowPositions D r j₁ j₂ = Function.update D r (D r ∘ Equiv.swap j₁ j₂) := by
  rfl

@[simp]
theorem swapRowPositions_self {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    (r : Fin n) (j₁ j₂ : Fin m) :
    swapRowPositions D r j₁ j₂ r = D r ∘ Equiv.swap j₁ j₂ := by
  exact Function.update_self r (D r ∘ Equiv.swap j₁ j₂) D

@[simp]
theorem swapRowPositions_of_ne {n m : ℕ} (D : Fin n → (Fin m → Fin m))
    {r i : Fin n} (j₁ j₂ : Fin m) (h : i ≠ r) :
    swapRowPositions D r j₁ j₂ i = D i := by
  exact Function.update_of_ne h (D r ∘ Equiv.swap j₁ j₂) D

/-- Exchanging two positions in row `r` preserves the property that every row of the design is a
Hamiltonian tour. -/
theorem isHamiltonianTour_swapRowPositions {n m : ℕ}
    {D : Fin n → (Fin m → Fin m)} (hD : ∀ i : Fin n, IsHamiltonianTour (D i))
    (r : Fin n) (j₁ j₂ : Fin m) (i : Fin n) :
    IsHamiltonianTour (swapRowPositions D r j₁ j₂ i) := by
  by_cases hi : i = r
  · subst hi
    rw [swapRowPositions_self, isHamiltonianTour_iff]
    exact ((isHamiltonianTour_iff _).mp (hD i)).comp (Equiv.swap j₁ j₂).bijective
  · rw [swapRowPositions_of_ne D j₁ j₂ hi]
    exact hD i

/-! ### 2. Algorithm 2: Bubble Sorting Algorithm -/

/-- Single adjacent-position greedy exchange step of Algorithm 2: exchanges position `j` and
`cyclicNext j` in row `r` if doing so strictly increases the design criterion `ϕ`. -/
noncomputable def bubbleExchangeStep {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (D : Fin n → (Fin m → Fin m)) (r : Fin n) (j : Fin m) :
    Fin n → (Fin m → Fin m) :=
  let D₁ := swapRowPositions D r j (cyclicNext j)
  if ϕ D < ϕ D₁ then D₁ else D

theorem bubbleExchangeStep_def {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (D : Fin n → (Fin m → Fin m)) (r : Fin n) (j : Fin m) :
    bubbleExchangeStep ϕ D r j =
      if ϕ D < ϕ (swapRowPositions D r j (cyclicNext j)) then
        swapRowPositions D r j (cyclicNext j)
      else D := by
  rfl

/-- Each greedy exchange step in Algorithm 2 is monotonically non-decreasing in `ϕ`. -/
theorem le_bubbleExchangeStep {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (D : Fin n → (Fin m → Fin m)) (r : Fin n) (j : Fin m) :
    ϕ D ≤ ϕ (bubbleExchangeStep ϕ D r j) := by
  rw [bubbleExchangeStep_def]
  split_ifs with h
  · exact le_of_lt h
  · exact le_rfl

theorem isHamiltonianTour_bubbleExchangeStep {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    {D : Fin n → (Fin m → Fin m)} (hD : ∀ i : Fin n, IsHamiltonianTour (D i))
    (r : Fin n) (j : Fin m) (i : Fin n) :
    IsHamiltonianTour (bubbleExchangeStep ϕ D r j i) := by
  rw [bubbleExchangeStep_def]
  split_ifs
  · exact isHamiltonianTour_swapRowPositions hD r j (cyclicNext j) i
  · exact hD i

/-- One sweep pass of Algorithm 2 over a schedule `steps` of `(row, position)` pairs. -/
noncomputable def bubbleSortPass {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    (D : Fin n → (Fin m → Fin m)) : Fin n → (Fin m → Fin m) :=
  steps.foldl (fun D_cur p ↦ bubbleExchangeStep ϕ D_cur p.1 p.2) D

theorem bubbleSortPass_def {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    (D : Fin n → (Fin m → Fin m)) :
    bubbleSortPass ϕ steps D =
      steps.foldl (fun D_cur p ↦ bubbleExchangeStep ϕ D_cur p.1 p.2) D := by
  rfl

theorem le_bubbleSortPass {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    (D : Fin n → (Fin m → Fin m)) :
    ϕ D ≤ ϕ (bubbleSortPass ϕ steps D) := by
  induction steps generalizing D with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (le_bubbleExchangeStep ϕ D p.1 p.2).trans (ih _)

theorem isHamiltonianTour_bubbleSortPass {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    {D : Fin n → (Fin m → Fin m)} (hD : ∀ i : Fin n, IsHamiltonianTour (D i))
    (i : Fin n) :
    IsHamiltonianTour (bubbleSortPass ϕ steps D i) := by
  induction steps generalizing D with
  | nil => exact hD i
  | cons p ps ih =>
    exact ih (fun k ↦ isHamiltonianTour_bubbleExchangeStep ϕ hD p.1 p.2 k)

/-- **Algorithm 2 (Bubble Sorting Algorithm)**: iterates `bubbleSortPass ϕ steps` for `iterMax`
outer iterations starting from initial design `D`. -/
noncomputable def bubbleSortDesign {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    (iterMax : ℕ)
    (D : Fin n → (Fin m → Fin m)) : Fin n → (Fin m → Fin m) :=
  (bubbleSortPass ϕ steps)^[iterMax] D

theorem bubbleSortDesign_def {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    (iterMax : ℕ)
    (D : Fin n → (Fin m → Fin m)) :
    bubbleSortDesign ϕ steps iterMax D = (bubbleSortPass ϕ steps)^[iterMax] D := by
  rfl

/-- Algorithm 2 monotonically improves or preserves the optimality criterion `ϕ` across any number
of iterations `iterMax`. -/
theorem le_bubbleSortDesign {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    (iterMax : ℕ)
    (D : Fin n → (Fin m → Fin m)) :
    ϕ D ≤ ϕ (bubbleSortDesign ϕ steps iterMax D) := by
  induction iterMax generalizing D with
  | zero => exact le_rfl
  | succ k ih =>
    rw [bubbleSortDesign_def, Function.iterate_succ_apply]
    exact (le_bubbleSortPass ϕ steps D).trans (ih _)

/-- Algorithm 2 preserves the property that every row of the design is a Hamiltonian tour. -/
theorem isHamiltonianTour_bubbleSortDesign {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (steps : List (Fin n × Fin m))
    (iterMax : ℕ)
    {D : Fin n → (Fin m → Fin m)} (hD : ∀ i : Fin n, IsHamiltonianTour (D i))
    (i : Fin n) :
    IsHamiltonianTour (bubbleSortDesign ϕ steps iterMax D i) := by
  induction iterMax generalizing D with
  | zero => exact hD i
  | succ k ih =>
    rw [bubbleSortDesign_def, Function.iterate_succ_apply]
    exact ih (fun r ↦ isHamiltonianTour_bubbleSortPass ϕ steps hD r)

/-! ### 3. Algorithm 3: Simulated Annealing Algorithm -/

/-- Simulated annealing acceptance threshold
$\exp(-(\phi(M^{(t+1)}) - \phi(M^{(t)})) / (1 / \log(t + 1)))
= \exp(-(\phi_{\mathrm{prop}} - \phi_{\mathrm{cur}}) \log(t + 1))$
from Step 5 of Algorithm 3. -/
noncomputable def saAcceptProb (ϕ_cur ϕ_prop : ℝ) (t : ℕ) : ℝ :=
  Real.exp (-((ϕ_prop - ϕ_cur) * Real.log ((t : ℝ) + 1)))

theorem saAcceptProb_def (ϕ_cur ϕ_prop : ℝ) (t : ℕ) :
    saAcceptProb ϕ_cur ϕ_prop t =
      Real.exp (-((ϕ_prop - ϕ_cur) * Real.log ((t : ℝ) + 1))) := by
  rfl

theorem saAcceptProb_pos (ϕ_cur ϕ_prop : ℝ) (t : ℕ) :
    0 < saAcceptProb ϕ_cur ϕ_prop t := by
  exact Real.exp_pos _

@[simp]
theorem saAcceptProb_eq_one_of_zero (ϕ_cur ϕ_prop : ℝ) :
    saAcceptProb ϕ_cur ϕ_prop 0 = 1 := by
  rw [saAcceptProb_def]
  simp

theorem one_le_saAcceptProb_of_le {ϕ_cur ϕ_prop : ℝ} (h : ϕ_prop ≤ ϕ_cur) (t : ℕ) :
    1 ≤ saAcceptProb ϕ_cur ϕ_prop t := by
  rw [saAcceptProb_def, Real.one_le_exp_iff]
  have ht : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    linarith
  have hlog : 0 ≤ Real.log ((t : ℝ) + 1) := Real.log_nonneg ht
  have hsub : 0 ≤ -(ϕ_prop - ϕ_cur) := by linarith
  nlinarith

/-- Single transition step of Algorithm 3 (Simulated Annealing), maintaining the pair
`(D_cur, D_best)` of current design and best-so-far design $D^*$. -/
noncomputable def saStep {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (state : (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m)))
    (t : ℕ) (r : Fin n) (j : Fin m) (u : ℝ) :
    (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m)) :=
  let D_cur := state.1
  let D_best := state.2
  let D_prop := swapRowPositions D_cur r j (cyclicNext j)
  if u < saAcceptProb (ϕ D_cur) (ϕ D_prop) t then
    (D_prop, if ϕ D_best < ϕ D_prop then D_prop else D_best)
  else
    (D_cur, D_best)

theorem saStep_def {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (state : (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m)))
    (t : ℕ) (r : Fin n) (j : Fin m) (u : ℝ) :
    saStep ϕ state t r j u =
      let D_cur := state.1
      let D_best := state.2
      let D_prop := swapRowPositions D_cur r j (cyclicNext j)
      if u < saAcceptProb (ϕ D_cur) (ϕ D_prop) t then
        (D_prop, if ϕ D_best < ϕ D_prop then D_prop else D_best)
      else
        (D_cur, D_best) := by
  rfl

theorem le_saStep_snd {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (state : (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m)))
    (t : ℕ) (r : Fin n) (j : Fin m) (u : ℝ) :
    ϕ state.2 ≤ ϕ (saStep ϕ state t r j u).2 := by
  rw [saStep_def]
  dsimp only
  split_ifs with h1 h2
  · exact le_of_lt h2
  · exact le_rfl
  · exact le_rfl

theorem isHamiltonianTour_saStep_fst {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    {state : (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m))}
    (hcur : ∀ i : Fin n, IsHamiltonianTour (state.1 i))
    (t : ℕ) (r : Fin n) (j : Fin m) (u : ℝ) (i : Fin n) :
    IsHamiltonianTour ((saStep ϕ state t r j u).1 i) := by
  rw [saStep_def]
  dsimp only
  split_ifs <;> dsimp only
  · exact isHamiltonianTour_swapRowPositions hcur r j (cyclicNext j) i
  · exact isHamiltonianTour_swapRowPositions hcur r j (cyclicNext j) i
  · exact hcur i

theorem isHamiltonianTour_saStep_snd {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    {state : (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m))}
    (hcur : ∀ i : Fin n, IsHamiltonianTour (state.1 i))
    (hbest : ∀ i : Fin n, IsHamiltonianTour (state.2 i))
    (t : ℕ) (r : Fin n) (j : Fin m) (u : ℝ) (i : Fin n) :
    IsHamiltonianTour ((saStep ϕ state t r j u).2 i) := by
  rw [saStep_def]
  dsimp only
  split_ifs <;> dsimp only
  · exact isHamiltonianTour_swapRowPositions hcur r j (cyclicNext j) i
  · exact hbest i
  · exact hbest i

/-- **Algorithm 3 (Simulated Annealing Algorithm)**: executes a sequence of simulated annealing
proposal steps `(t, r, j, u)` starting from `(D₀, D₀)` and returns the final `(D_cur, D_best)`
pair. -/
noncomputable def saRun {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (schedule : List (ℕ × Fin n × Fin m × ℝ))
    (D₀ : Fin n → (Fin m → Fin m)) :
    (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m)) :=
  schedule.foldl
    (fun state step ↦ saStep ϕ state step.1 step.2.1 step.2.2.1 step.2.2.2)
    (D₀, D₀)

theorem saRun_def {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (schedule : List (ℕ × Fin n × Fin m × ℝ))
    (D₀ : Fin n → (Fin m → Fin m)) :
    saRun ϕ schedule D₀ =
      schedule.foldl
        (fun state step ↦ saStep ϕ state step.1 step.2.1 step.2.2.1 step.2.2.2)
        (D₀, D₀) := by
  rfl

private lemma le_saRun_foldl_snd {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (schedule : List (ℕ × Fin n × Fin m × ℝ))
    (state : (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m))) :
    ϕ state.2 ≤
      ϕ (schedule.foldl
        (fun s step ↦ saStep ϕ s step.1 step.2.1 step.2.2.1 step.2.2.2) state).2 := by
  induction schedule generalizing state with
  | nil => exact le_rfl
  | cons step rest ih =>
    exact (le_saStep_snd ϕ state step.1 step.2.1 step.2.2.1 step.2.2.2).trans (ih _)

private lemma isHamiltonianTour_saRun_foldl {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (schedule : List (ℕ × Fin n × Fin m × ℝ))
    {state : (Fin n → (Fin m → Fin m)) × (Fin n → (Fin m → Fin m))}
    (hcur : ∀ i : Fin n, IsHamiltonianTour (state.1 i))
    (hbest : ∀ i : Fin n, IsHamiltonianTour (state.2 i)) :
    (∀ i : Fin n,
      IsHamiltonianTour
        ((schedule.foldl
          (fun s step ↦ saStep ϕ s step.1 step.2.1 step.2.2.1 step.2.2.2) state).1 i)) ∧
    (∀ i : Fin n,
      IsHamiltonianTour
        ((schedule.foldl
          (fun s step ↦ saStep ϕ s step.1 step.2.1 step.2.2.1 step.2.2.2) state).2 i)) := by
  induction schedule generalizing state with
  | nil => exact ⟨hcur, hbest⟩
  | cons step rest ih =>
    exact ih
      (fun i ↦ isHamiltonianTour_saStep_fst ϕ hcur step.1 step.2.1 step.2.2.1 step.2.2.2 i)
      (fun i ↦ isHamiltonianTour_saStep_snd ϕ hcur hbest step.1 step.2.1 step.2.2.1 step.2.2.2 i)

/-- The best-so-far design $D^*$ returned by Algorithm 3 (`saRun`) achieves a criterion value at
least that of the initial design `D₀`. -/
theorem le_saRun_snd {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (schedule : List (ℕ × Fin n × Fin m × ℝ))
    (D₀ : Fin n → (Fin m → Fin m)) :
    ϕ D₀ ≤ ϕ (saRun ϕ schedule D₀).2 :=
  le_saRun_foldl_snd ϕ schedule (D₀, D₀)

/-- Every row of the current design and best-so-far design returned by Algorithm 3 (`saRun`) is a
Hamiltonian tour whenever every row of `D₀` is a Hamiltonian tour. -/
theorem isHamiltonianTour_saRun_fst {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (schedule : List (ℕ × Fin n × Fin m × ℝ))
    {D₀ : Fin n → (Fin m → Fin m)} (hD₀ : ∀ i : Fin n, IsHamiltonianTour (D₀ i))
    (i : Fin n) :
    IsHamiltonianTour ((saRun ϕ schedule D₀).1 i) :=
  (isHamiltonianTour_saRun_foldl ϕ schedule hD₀ hD₀).1 i

theorem isHamiltonianTour_saRun_snd {n m : ℕ}
    (ϕ : (Fin n → (Fin m → Fin m)) → ℝ)
    (schedule : List (ℕ × Fin n × Fin m × ℝ))
    {D₀ : Fin n → (Fin m → Fin m)} (hD₀ : ∀ i : Fin n, IsHamiltonianTour (D₀ i))
    (i : Fin n) :
    IsHamiltonianTour ((saRun ϕ schedule D₀).2 i) :=
  (isHamiltonianTour_saRun_foldl ϕ schedule hD₀ hD₀).2 i

end Papers.arxiv_2410_17392
