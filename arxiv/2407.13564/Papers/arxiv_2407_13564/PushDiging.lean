module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.Algorithms

/-!
# Push-DIGing Algorithm, Hybrid Algorithm, and Critical Stepsize $\alpha_{PD}$

Defines the Push-DIGing `(1.20)` recursion, the two-phase hybrid algorithm,
conservation laws for gradient tracking and push-sum weights, and **Definition 2** ($\alpha_{PD}$)
from Section 1.2 of `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- Direct coupled Push-DIGing iterates (`pdX`, `pdY`, `pdZ`, `pdV`, Eq. `(1.20)`) with `@[simp]`
  base and step recurrences, weight conservation (`sum_pdY_eq`), and gradient-tracking conservation
  (`sum_pdV_eq_sum_grad`, `sum_pdX_succ`).
- Two-phase hybrid algorithm (`hybridZ`, `hybridPhase2V`, Algorithm `\label{algo}`) running `kGP`
  steps of gradient-push `(1.2)` at stepsize $\alpha_0$ before handing off
  `(w(kGP), y(kGP), z(kGP), (g_i(z_i(kGP)))_i)` to Push-DIGing `(1.20)` at stepsize $\alpha_1$,
  proving exact gradient-tracking sum conservation across the transition
  (`sum_hybridPhase2V_eq_sum_grad`).
- **Definition 2** (`IsAdmissiblePDStepBound`, `alphaPD`, line 290).

## Main declarations

- `Papers.arxiv_2407_13564.pushDigingIter`
- `Papers.arxiv_2407_13564.pdX`, `Papers.arxiv_2407_13564.pdY`,
  `Papers.arxiv_2407_13564.pdZ`, `Papers.arxiv_2407_13564.pdV`
- `Papers.arxiv_2407_13564.sum_pdY_eq`, `Papers.arxiv_2407_13564.sum_pdV_eq_sum_grad`,
  `Papers.arxiv_2407_13564.sum_pdX_succ`
- `Papers.arxiv_2407_13564.hybridZ`, `Papers.arxiv_2407_13564.hybridPhase2V`,
  `Papers.arxiv_2407_13564.sum_hybridPhase2V_eq_sum_grad`
- `Papers.arxiv_2407_13564.IsAdmissiblePDStepBound`, `Papers.arxiv_2407_13564.alphaPD`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 1.2 (`\label{eq-1-20}`, Definition 2 at line 290, Algorithm `\label{algo}`).

## Formalization Notes

Algorithm `\label{algo}` (line 314) writes $\mathbf{v}_i(0) = \nabla f(z_i(GP_{iterate}))$ instead
of the local gradient $\nabla f_i(z_i(GP_{iterate}))$ from `(1.20)` (line 285), and line 307
prints agent count $m$ instead of $n$; `hybridZ` uses the intended local gradient
`g i (gpZ12 ... i)` so `sum_hybridPhase2V_eq_sum_grad` holds.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section PushDigingAndHybrid

variable {n d : ℕ}

/-- Coupled Push-DIGing `(x, y, z, v)` trajectory. -/
noncomputable def pushDigingIter (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))
  | 0 => (x₀, y₀, z₀, v₀)
  | t + 1 =>
    let cur := pushDigingIter W g α x₀ y₀ z₀ v₀ t
    let x' := fun i ↦ mixOp W cur.1 i - α • cur.2.2.2 i
    let y' := W *ᵥ cur.2.1
    let z' := fun i ↦ (y' i)⁻¹ • x' i
    let v' := fun i ↦ mixOp W cur.2.2.2 i + g i (z' i) - g i (cur.2.2.1 i)
    (x', y', z', v')

/-- Base case for `pushDigingIter`. -/
@[simp, grind =]
theorem pushDigingIter_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    pushDigingIter W g α x₀ y₀ z₀ v₀ 0 = (x₀, y₀, z₀, v₀) := rfl

/-- Primal sequence `x(t)` of the Push-DIGing algorithm. -/
noncomputable def pdX (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  (pushDigingIter W g α x₀ y₀ z₀ v₀ t).1

/-- Push-sum scalar weights `y(t)` of the Push-DIGing algorithm. -/
noncomputable def pdY (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) : Fin n → ℝ :=
  (pushDigingIter W g α x₀ y₀ z₀ v₀ t).2.1

/-- Normalized estimates `z(t) = x(t) / y(t)` of the Push-DIGing algorithm. -/
noncomputable def pdZ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  (pushDigingIter W g α x₀ y₀ z₀ v₀ t).2.2.1

/-- Gradient-tracking variables `v(t)` of the Push-DIGing algorithm. -/
noncomputable def pdV (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  (pushDigingIter W g α x₀ y₀ z₀ v₀ t).2.2.2

/-- Definitional unfolding of `pdX`. -/
theorem pdX_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdX W g α x₀ y₀ z₀ v₀ t = (pushDigingIter W g α x₀ y₀ z₀ v₀ t).1 := rfl

/-- Definitional unfolding of `pdY`. -/
theorem pdY_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdY W g α x₀ y₀ z₀ v₀ t = (pushDigingIter W g α x₀ y₀ z₀ v₀ t).2.1 := rfl

/-- Definitional unfolding of `pdZ`. -/
theorem pdZ_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdZ W g α x₀ y₀ z₀ v₀ t = (pushDigingIter W g α x₀ y₀ z₀ v₀ t).2.2.1 := rfl

/-- Definitional unfolding of `pdV`. -/
theorem pdV_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdV W g α x₀ y₀ z₀ v₀ t = (pushDigingIter W g α x₀ y₀ z₀ v₀ t).2.2.2 := rfl

/-- Base case `pdX ... 0 = x₀`. -/
@[simp, grind =]
theorem pdX_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    pdX W g α x₀ y₀ z₀ v₀ 0 = x₀ := rfl

/-- Base case `pdY ... 0 = y₀`. -/
@[simp, grind =]
theorem pdY_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    pdY W g α x₀ y₀ z₀ v₀ 0 = y₀ := rfl

/-- Base case `pdZ ... 0 = z₀`. -/
@[simp, grind =]
theorem pdZ_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    pdZ W g α x₀ y₀ z₀ v₀ 0 = z₀ := rfl

/-- Base case `pdV ... 0 = v₀`. -/
@[simp, grind =]
theorem pdV_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    pdV W g α x₀ y₀ z₀ v₀ 0 = v₀ := rfl

/-- Step equation for `pdX`. -/
@[simp, grind =]
theorem pdX_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdX W g α x₀ y₀ z₀ v₀ (t + 1) =
      fun i ↦ mixOp W (pdX W g α x₀ y₀ z₀ v₀ t) i - α • pdV W g α x₀ y₀ z₀ v₀ t i := rfl

/-- Step equation for `pdY`. -/
@[simp, grind =]
theorem pdY_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdY W g α x₀ y₀ z₀ v₀ (t + 1) = W *ᵥ pdY W g α x₀ y₀ z₀ v₀ t := rfl

/-- Step equation for `pdZ`. -/
@[simp, grind =]
theorem pdZ_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdZ W g α x₀ y₀ z₀ v₀ (t + 1) =
      fun i ↦ (pdY W g α x₀ y₀ z₀ v₀ (t + 1) i)⁻¹ • pdX W g α x₀ y₀ z₀ v₀ (t + 1) i := rfl

/-- Step equation for `pdV`. -/
@[simp, grind =]
theorem pdV_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    pdV W g α x₀ y₀ z₀ v₀ (t + 1) =
      fun i ↦ mixOp W (pdV W g α x₀ y₀ z₀ v₀ t) i +
        g i (pdZ W g α x₀ y₀ z₀ v₀ (t + 1) i) - g i (pdZ W g α x₀ y₀ z₀ v₀ t i) := rfl

/-- Conservation of Push-DIGing total push-sum weight under column-stochastic `W`. -/
theorem sum_pdY_eq {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∑ i : Fin n, pdY W g α x₀ y₀ z₀ v₀ t i = ∑ i : Fin n, y₀ i := by
  induction t with
  | zero => simp
  | succ t ih => rw [pdY_succ, Matrix.sum_mulVec_of_mem_colStochastic hW, ih]

private lemma sum_mixOp_of_mem_colStochastic {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) (u : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, mixOp W u i = ∑ j : Fin n, u j := by
  simp_rw [mixOp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hW j, one_smul]

/-- Gradient-tracking sum conservation in Push-DIGing: whenever
`∑ i, v₀ i = ∑ i, g i (z₀ i)` (in particular when `v₀ i = g i (z₀ i)`),
`∑ i, pdV ... t i = ∑ i, g i (pdZ ... t i)` for every `t : ℕ`. -/
theorem sum_pdV_eq_sum_grad {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (hv₀ : ∑ i : Fin n, v₀ i = ∑ i : Fin n, g i (z₀ i)) (t : ℕ) :
    ∑ i : Fin n, pdV W g α x₀ y₀ z₀ v₀ t i =
      ∑ i : Fin n, g i (pdZ W g α x₀ y₀ z₀ v₀ t i) := by
  induction t with
  | zero => simpa using hv₀
  | succ t ih =>
    simp only [pdV_succ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_mixOp_of_mem_colStochastic hW, ih]
    abel

/-- Primal sum update in Push-DIGing. -/
theorem sum_pdX_succ {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (y₀ : Fin n → ℝ)
    (z₀ v₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (hv₀ : ∑ i : Fin n, v₀ i = ∑ i : Fin n, g i (z₀ i)) (t : ℕ) :
    ∑ i : Fin n, pdX W g α x₀ y₀ z₀ v₀ (t + 1) i =
      ∑ i : Fin n, pdX W g α x₀ y₀ z₀ v₀ t i -
        α • ∑ i : Fin n, g i (pdZ W g α x₀ y₀ z₀ v₀ t i) := by
  simp only [pdX_succ, Finset.sum_sub_distrib, sum_mixOp_of_mem_colStochastic hW, ← Finset.smul_sum,
    sum_pdV_eq_sum_grad hW g α x₀ y₀ z₀ v₀ hv₀ t]

/-- Hybrid two-phase algorithm: Phase 1 runs `kGP` iterations of gradient-push `gpZ12` with
stepsize `α₀` starting from `x₀`, and Phase 2 hands off `w(kGP)`, `y(kGP)`, `z(kGP)`, and local
gradients `v_i(0) = g_i(z_i(kGP))` to Push-DIGing `pdZ` with stepsize `α₁`. -/
noncomputable def hybridZ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α₀ α₁ : ℝ) (kGP : ℕ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  if t ≤ kGP then
    gpZ12 W g α₀ x₀ t
  else
    pdZ W g α₁ (gpW12 W g α₀ x₀ kGP) (gpY W kGP) (gpZ12 W g α₀ x₀ kGP)
      (fun i ↦ g i (gpZ12 W g α₀ x₀ kGP i)) (t - kGP)

/-- Definitional unfolding of `hybridZ`. -/
theorem hybridZ_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α₀ α₁ : ℝ) (kGP : ℕ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    hybridZ W g α₀ α₁ kGP x₀ t =
      if t ≤ kGP then gpZ12 W g α₀ x₀ t
      else
        pdZ W g α₁ (gpW12 W g α₀ x₀ kGP) (gpY W kGP) (gpZ12 W g α₀ x₀ kGP)
          (fun i ↦ g i (gpZ12 W g α₀ x₀ kGP i)) (t - kGP) := rfl

/-- Phase 1 agreement: `hybridZ` agrees with gradient-push `gpZ12` for `t ≤ kGP`. -/
theorem hybridZ_of_le (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α₀ α₁ : ℝ) (kGP : ℕ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : t ≤ kGP) :
    hybridZ W g α₀ α₁ kGP x₀ t = gpZ12 W g α₀ x₀ t := by
  simp [hybridZ_def, ht]

/-- Phase 2 agreement: for `s : ℕ`, `hybridZ` at `kGP + s` equals the Push-DIGing sequence `pdZ`
initialized at the Phase 1 exit state `(w(kGP), y(kGP), z(kGP), (g_i(z_i(kGP)))_i)`. -/
theorem hybridZ_add (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α₀ α₁ : ℝ) (kGP : ℕ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    hybridZ W g α₀ α₁ kGP x₀ (kGP + s) =
      pdZ W g α₁ (gpW12 W g α₀ x₀ kGP) (gpY W kGP) (gpZ12 W g α₀ x₀ kGP)
        (fun i ↦ g i (gpZ12 W g α₀ x₀ kGP i)) s := by
  by_cases hs : s = 0
  · subst hs; simp [hybridZ_def]
  · have hgt : ¬ kGP + s ≤ kGP := by omega
    simp [hybridZ_def, hgt]

/-- Gradient-tracking variables `v` in Phase 2 of the hybrid algorithm. -/
noncomputable def hybridPhase2V (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α₀ α₁ : ℝ) (kGP : ℕ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  pdV W g α₁ (gpW12 W g α₀ x₀ kGP) (gpY W kGP) (gpZ12 W g α₀ x₀ kGP)
    (fun i ↦ g i (gpZ12 W g α₀ x₀ kGP i)) s

/-- Definitional unfolding of `hybridPhase2V`. -/
theorem hybridPhase2V_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α₀ α₁ : ℝ) (kGP : ℕ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    hybridPhase2V W g α₀ α₁ kGP x₀ s =
      pdV W g α₁ (gpW12 W g α₀ x₀ kGP) (gpY W kGP) (gpZ12 W g α₀ x₀ kGP)
        (fun i ↦ g i (gpZ12 W g α₀ x₀ kGP i)) s := rfl

/-- Gradient-tracking sum invariant throughout Phase 2 of the hybrid algorithm. -/
theorem sum_hybridPhase2V_eq_sum_grad {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α₀ α₁ : ℝ) (kGP : ℕ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    ∑ i : Fin n, hybridPhase2V W g α₀ α₁ kGP x₀ s i =
      ∑ i : Fin n, g i (hybridZ W g α₀ α₁ kGP x₀ (kGP + s) i) := by
  rw [hybridPhase2V_def, hybridZ_add]
  exact sum_pdV_eq_sum_grad hW g α₁ _ _ _ _ rfl s

/-- Admissibility predicate for Push-DIGing stepsize thresholds: `α₀ > 0` is admissible if for
every `α ∈ (0, α₀]` and initial state `x₀`, the Push-DIGing iterates `pdZ` initialized with
`y(0) = 1` and `v(0) = ∇f(z(0))` converge linearly to `xStar`. -/
def IsAdmissiblePDStepBound (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (α₀ : ℝ) : Prop :=
  0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
        ∀ t : ℕ, ∀ k : Fin n,
          ‖pdZ W g α x₀ (fun _ ↦ 1) x₀ (fun i ↦ g i (x₀ i)) t k - xStar‖ ≤ M * q ^ t

/-- Definitional unfolding of `IsAdmissiblePDStepBound`. -/
theorem isAdmissiblePDStepBound_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (α₀ : ℝ) :
    IsAdmissiblePDStepBound W g xStar α₀ =
      (0 < α₀ ∧
        ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
          ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
            ∀ t : ℕ, ∀ k : Fin n,
              ‖pdZ W g α x₀ (fun _ ↦ 1) x₀ (fun i ↦ g i (x₀ i)) t k - xStar‖ ≤ M * q ^ t) := rfl

/-- Critical Push-DIGing stepsize threshold $\alpha_{PD}$: supremum of all admissible stepsize
bounds `α₀ > 0` for linear convergence of `pdZ` to `xStar`. -/
noncomputable def alphaPD (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {α₀ : ℝ | IsAdmissiblePDStepBound W g xStar α₀}

/-- Definitional unfolding of `alphaPD`. -/
theorem alphaPD_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    alphaPD W g xStar = sSup {α₀ : ℝ | IsAdmissiblePDStepBound W g xStar α₀} := rfl

end PushDigingAndHybrid

end Papers.arxiv_2407_13564
