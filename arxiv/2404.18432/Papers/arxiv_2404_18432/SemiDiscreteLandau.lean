module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Jeyakumar, Michael Kraus, Matthew J.
   Hole, David Pfefferlé, "Structure-preserving particle methods for the Landau collision
   operator using the metriplectic framework", arXiv:2404.18432 (v1),
   https://arxiv.org/abs/2404.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18432.SemiDiscreteProjection

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Semi-Discrete Metriplectic Equations, Conservation Laws, and H-Theorem

Formalization of Subsections 3.4–3.6 (`\label{sec:particle-discretisation}`) of S. Jeyakumar,
M. Kraus, M. J. Hole, and D. Pfefferlé, *Structure-preserving particle methods for the Landau
collision operator using the metriplectic framework*, `arXiv:2404.18432v1`.

## Main declarations

- **Semi-discrete equations & gradient matrix (Subsection 3.4)**:
  `discreteEntropyGrad`, `semiDiscreteRhsBracket`, `semiDiscreteRhsSplit`, `semiDiscreteRhs`,
  `semiDiscreteRhsBracket_eq_line1`, `semiDiscreteRhsBracket_eq_split`,
  `semiDiscreteRhsSplit_eq_semiDiscreteRhs`, `semiDiscreteBlockG`, `semiDiscreteMatrixG`,
  `semiDiscreteRhs_eq_blockG_mulVec`, `semiDiscreteG_quadForm_eq`,
  `neg_semiDiscreteMatrixG_posSemidef`.
- **Conservation of mass, momentum, and energy (Subsection 3.5)**:
  `discreteMass`, `discreteMomentum`, `discreteKineticEnergy`,
  `semiDiscrete_momentum_rate_eq_zero`, `semiDiscrete_momentum_const`,
  `semiDiscrete_energy_rate_eq_zero`, `semiDiscrete_energy_const`.
- **Semi-discrete H-theorem, equilibrium, and witness (Subsection 3.6)**:
  `semiDiscrete_entropy_rate_eq_neg_bracket`, `semiDiscrete_entropy_rate_nonpos`,
  `semiDiscrete_entropy_hasDerivAt`, `semiDiscrete_entropy_deriv_nonpos`,
  `semiDiscrete_energyCasimirEquilibrium_iff`, `exists_semiDiscrete_witness`.

## Source correspondence

- `body.tex`:
  - Subsection 3.4 (`\eqref{eq:discrete-collisional-dynamics}`–`\eqref{eq:semi-def_G_expansion_3}`,
    lines 253–307): `semiDiscreteRhsBracket`, `semiDiscreteRhsSplit`, `semiDiscreteRhs`,
    `semiDiscreteBlockG`, `semiDiscreteMatrixG`, `semiDiscreteRhs_eq_blockG_mulVec`,
    `semiDiscreteG_quadForm_eq`, `neg_semiDiscreteMatrixG_posSemidef`.
  - Subsection 3.5 (lines 308–335): `discreteMass`, `discreteMomentum`, `discreteKineticEnergy`,
    `semiDiscrete_momentum_rate_eq_zero`, `semiDiscrete_energy_rate_eq_zero`.
  - Subsection 3.6 (lines 336–366): `semiDiscrete_entropy_rate_eq_neg_bracket`,
    `semiDiscrete_entropy_rate_nonpos`, `semiDiscrete_energyCasimirEquilibrium_iff`.
-/

public section

namespace Papers.arxiv_2404_18432

open MeasureTheory
open scoped Matrix Topology ContDiff

/-! ### Semi-Discrete Equations of Motion, Gradient Matrix, Conservation, H-Theorem, Equilibrium -/

section SemiDiscreteDynamics

/-- Discrete entropy gradient vector `\partial S_h / \partial v_\alpha`
(`\eqref{eq:entropy_derivative}`). -/
noncomputable def discreteEntropyGrad {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (α : Fin N) : Fin d → ℝ :=
  -∑ k : Fin M, (w α * entropyDualCoeff φ w V k) • grad (φ k) (V α)

theorem discreteEntropyGrad_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    discreteEntropyGrad φ w V =
      fun α ↦ -∑ k : Fin M, (w α * entropyDualCoeff φ w V k) • grad (φ k) (V α) := by
  rfl

@[simp]
theorem discreteEntropyGrad_apply {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (α : Fin N) :
    discreteEntropyGrad φ w V α =
      -∑ k : Fin M, (w α * entropyDualCoeff φ w V k) • grad (φ k) (V α) := by rfl

/-- Metriplectic bracket form `-(v_\gamma, S_h)_h`
(`\eqref{eq:discrete-collisional-dynamics}`–`\eqref{eq:eom_line1}`). -/
noncomputable def semiDiscreteRhsBracket {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) : Fin d → ℝ :=
  fun m ↦ -discreteLandauBracket w V
    (fun α ↦ if α = γ then Pi.single m (1 : ℝ) else 0) (discreteEntropyGrad φ w V)

theorem semiDiscreteRhsBracket_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhsBracket φ w V γ = fun m ↦ -discreteLandauBracket w V
      (fun α ↦ if α = γ then Pi.single m (1 : ℝ) else 0)
      (discreteEntropyGrad φ w V) := by rfl

theorem semiDiscreteRhsBracket_apply {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) (m : Fin d) :
    semiDiscreteRhsBracket φ w V γ m = -discreteLandauBracket w V
      (fun α ↦ if α = γ then Pi.single m (1 : ℝ) else 0)
      (discreteEntropyGrad φ w V) := by rfl

/-- Split double-sum form of the semi-discrete RHS (`\eqref{eq:eom_line2}`). -/
noncomputable def semiDiscreteRhsSplit {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) : Fin d → ℝ :=
  (2⁻¹ : ℝ) •
    ((∑ β : Fin N, w β • (landauTensor (V γ - V β)).mulVec
      (∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V γ) - grad (φ k) (V β)))) -
     (∑ α : Fin N, w α • (landauTensor (V α - V γ)).mulVec
      (∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V α) - grad (φ k) (V γ)))))

theorem semiDiscreteRhsSplit_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhsSplit φ w V γ = (1 / 2 : ℝ) •
      ((∑ β : Fin N, w β • (landauTensor (V γ - V β)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V β)))) -
       (∑ α : Fin N, w α • (landauTensor (V α - V γ)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V α) - grad (φ k) (V γ))))) := by
  rw [one_div]; rfl

@[simp]
theorem semiDiscreteRhsSplit_apply {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhsSplit φ w V γ = (2⁻¹ : ℝ) •
      ((∑ β : Fin N, w β • (landauTensor (V γ - V β)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V β)))) -
       (∑ α : Fin N, w α • (landauTensor (V α - V γ)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V α) - grad (φ k) (V γ))))) := by rfl

/-- Final semi-discrete Landau RHS `\dot{v}_\gamma` (`\eqref{eq:eom_line3}`). -/
noncomputable def semiDiscreteRhs {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) : Fin d → ℝ :=
  ∑ α : Fin N, w α • (landauTensor (V γ - V α)).mulVec
    (∑ k : Fin M, entropyDualCoeff φ w V k •
      (grad (φ k) (V γ) - grad (φ k) (V α)))

theorem semiDiscreteRhs_def {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhs φ w V γ =
      ∑ α : Fin N, w α • (landauTensor (V γ - V α)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V α))) := by rfl

@[simp]
theorem semiDiscreteRhs_apply {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhs φ w V γ =
      ∑ α : Fin N, w α • (landauTensor (V γ - V α)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V α))) := by rfl

private lemma dualGrad_diff_eq {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    {w : Fin N → ℝ} (hw : ∀ α, w α ≠ 0) (V : Fin N → Fin d → ℝ) (α β : Fin N) :
    -((w α)⁻¹ • discreteEntropyGrad φ w V α - (w β)⁻¹ • discreteEntropyGrad φ w V β) =
      ∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V α) - grad (φ k) (V β)) := by
  have hs : ∀ η : Fin N, (w η)⁻¹ • discreteEntropyGrad φ w V η =
      -∑ k : Fin M, entropyDualCoeff φ w V k • grad (φ k) (V η) := fun η ↦ by
    rw [discreteEntropyGrad_apply, smul_neg, Finset.smul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_smul, inv_mul_cancel_left₀ (hw η)])
  rw [hs α, hs β, neg_sub_neg, neg_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm

private lemma landauTensor_mulVec_dualGrad_antisymm {d M N : ℕ}
    (φ : Fin M → (Fin d → ℝ) → ℝ) (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (α γ : Fin N) :
    (landauTensor (V α - V γ)).mulVec
      (∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V α) - grad (φ k) (V γ))) =
    -(landauTensor (V γ - V α)).mulVec
      (∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V γ) - grad (φ k) (V α))) := by
  have hU : landauTensor (V α - V γ) = landauTensor (V γ - V α) := by
    rw [← neg_sub (V γ) (V α), landauTensor_neg]
  have hg : (∑ k : Fin M, entropyDualCoeff φ w V k •
      (grad (φ k) (V α) - grad (φ k) (V γ))) =
      -(∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V γ) - grad (φ k) (V α))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_neg, neg_sub]
  rw [hU, hg, Matrix.mulVec_neg]

/-- Explicit Kronecker-delta form `\eqref{eq:eom_line1}` of `semiDiscreteRhsBracket`. -/
theorem semiDiscreteRhsBracket_eq_line1 {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    {w : Fin N → ℝ} (hw : ∀ α, w α ≠ 0) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhsBracket φ w V γ =
      (2⁻¹ : ℝ) • ∑ α : Fin N, ∑ β : Fin N,
        (w α * w β) • ((if α = γ then (w α)⁻¹ else 0) - (if β = γ then (w β)⁻¹ else 0)) •
          (landauTensor (V α - V β)).mulVec
            (∑ k : Fin M, entropyDualCoeff φ w V k •
              (grad (φ k) (V α) - grad (φ k) (V β))) := by
  ext m
  simp only [semiDiscreteRhsBracket_apply, discreteLandauBracket_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply]
  rw [← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hd : (w α)⁻¹ • discreteEntropyGrad φ w V α - (w β)⁻¹ • discreteEntropyGrad φ w V β =
      -∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V α) - grad (φ k) (V β)) := by
    rw [← dualGrad_diff_eq φ hw V α β, neg_neg]
  have hsingle : (w α)⁻¹ • (if α = γ then Pi.single m (1 : ℝ) else 0) -
      (w β)⁻¹ • (if β = γ then Pi.single m (1 : ℝ) else 0) =
      ((if α = γ then (w α)⁻¹ else 0) - (if β = γ then (w β)⁻¹ else 0)) •
        Pi.single m (1 : ℝ) := by
    rw [sub_smul]; congr 1 <;> split_ifs <;> simp
  rw [hd, Matrix.mulVec_neg, dotProduct_neg, mul_neg, neg_neg, hsingle, smul_dotProduct,
    smul_eq_mul, single_dotProduct, one_mul, mul_assoc]

/-- Equivalence between `\eqref{eq:eom_line1}` and `\eqref{eq:eom_line2}`. -/
theorem semiDiscreteRhsBracket_eq_split {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    {w : Fin N → ℝ} (hw : ∀ α, w α ≠ 0) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhsBracket φ w V γ = semiDiscreteRhsSplit φ w V γ := by
  rw [semiDiscreteRhsBracket_eq_line1 φ hw V γ, semiDiscreteRhsSplit_apply]
  congr 1
  have hsplit : ∀ α β : Fin N,
      (w α * w β) • ((if α = γ then (w α)⁻¹ else 0) - (if β = γ then (w β)⁻¹ else 0)) •
        (landauTensor (V α - V β)).mulVec
          (∑ k : Fin M, entropyDualCoeff φ w V k •
            (grad (φ k) (V α) - grad (φ k) (V β))) =
      (if α = γ then w β • (landauTensor (V γ - V β)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V β))) else 0) -
      (if β = γ then w α • (landauTensor (V α - V γ)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V α) - grad (φ k) (V γ))) else 0) := by
    intro α β; rw [sub_smul, smul_sub]; congr 1
    · by_cases hαγ : α = γ
      · subst hαγ; simp only [↓reduceIte, smul_smul]
        rw [mul_assoc, mul_comm (w β) (w α)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hw α), one_mul]
      · simp [hαγ]
    · by_cases hβγ : β = γ
      · subst hβγ; simp only [↓reduceIte, smul_smul]
        rw [mul_assoc, mul_inv_cancel₀ (hw β), mul_one]
      · simp [hβγ]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  · trans ∑ α : Fin N, if α = γ then ∑ β : Fin N, w β • (landauTensor (V γ - V β)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V β))) else 0
    · exact Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp
    · simp
  · rw [Finset.sum_comm]
    trans ∑ β : Fin N, if β = γ then ∑ α : Fin N, w α • (landauTensor (V α - V γ)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V α) - grad (φ k) (V γ))) else 0
    · exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp
    · simp

/-- Equivalence between `\eqref{eq:eom_line2}` and `\eqref{eq:eom_line3}` by symmetry of `U`. -/
theorem semiDiscreteRhsSplit_eq_semiDiscreteRhs {d M N : ℕ}
    (φ : Fin M → (Fin d → ℝ) → ℝ) (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (γ : Fin N) :
    semiDiscreteRhsSplit φ w V γ = semiDiscreteRhs φ w V γ := by
  rw [semiDiscreteRhsSplit_apply, semiDiscreteRhs_apply]
  have hflip : (∑ α : Fin N, w α • (landauTensor (V α - V γ)).mulVec
      (∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V α) - grad (φ k) (V γ)))) =
      -(∑ α : Fin N, w α • (landauTensor (V γ - V α)).mulVec
        (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V α)))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [landauTensor_mulVec_dualGrad_antisymm, smul_neg]
  rw [hflip, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

/-- `(γ, σ)` block `d × d` matrix `\mathbb{G}_{\gamma\sigma}` (`\eqref{eq:G_semi-disc}`). -/
noncomputable def semiDiscreteBlockG {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (γ σ : Fin N) : Matrix (Fin d) (Fin d) ℝ :=
  if γ = σ then
    -(∑ β ∈ Finset.univ.erase γ, (w β / w γ) • landauTensor (V γ - V β))
  else
    landauTensor (V γ - V σ)

theorem semiDiscreteBlockG_def {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (γ σ : Fin N) :
    semiDiscreteBlockG w V γ σ =
      if γ = σ then
        -(∑ β ∈ Finset.univ.erase γ, (w β / w γ) • landauTensor (V γ - V β))
      else
        landauTensor (V γ - V σ) := by rfl

theorem semiDiscreteBlockG_apply {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (γ σ : Fin N) (i j : Fin d) :
    semiDiscreteBlockG w V γ σ i j =
      (if γ = σ then
        -(∑ β ∈ Finset.univ.erase γ, (w β / w γ) • landauTensor (V γ - V β))
      else
        landauTensor (V γ - V σ)) i j := by rfl

/-- Flattened `Nd × Nd` symmetric semi-discrete gradient matrix `\mathbb{G}`. -/
noncomputable def semiDiscreteMatrixG {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun p q ↦ semiDiscreteBlockG w V p.1 q.1 p.2 q.2

theorem semiDiscreteMatrixG_def {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    semiDiscreteMatrixG w V =
      Matrix.of fun p q ↦ semiDiscreteBlockG w V p.1 q.1 p.2 q.2 := by rfl

@[simp]
theorem semiDiscreteMatrixG_apply {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (p q : Fin N × Fin d) :
    semiDiscreteMatrixG w V p q = semiDiscreteBlockG w V p.1 q.1 p.2 q.2 := by rfl

/-- Block transpose symmetry `\mathbb{G}_{\gamma\sigma}^T = \mathbb{G}_{\sigma\gamma}`. -/
theorem semiDiscreteBlockG_transpose {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (γ σ : Fin N) :
    (semiDiscreteBlockG w V γ σ).transpose = semiDiscreteBlockG w V σ γ := by
  ext i j
  simp only [Matrix.transpose_apply, semiDiscreteBlockG_apply]
  by_cases hγσ : γ = σ
  · subst hγσ
    simp only [↓reduceIte, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
    have ht := congrFun (congrFun (landauTensor_transpose (V γ - V β)) i) j
    simp only [Matrix.transpose_apply] at ht; rw [ht]
  · rw [ite_eq_right hγσ, ite_eq_right (Ne.symm hγσ)]
    have ht := congrFun (congrFun (landauTensor_transpose (V γ - V σ)) i) j
    have hn := congrFun (congrFun (landauTensor_neg (V σ - V γ)) i) j
    simp only [Matrix.transpose_apply] at ht
    rw [ht, ← neg_sub (V σ) (V γ), hn]

private lemma semiDiscreteBlockG_block_transpose {d N : ℕ} (w : Fin N → ℝ)
    (V : Fin N → Fin d → ℝ) (γ σ : Fin N) :
    (semiDiscreteBlockG w V γ σ).transpose = semiDiscreteBlockG w V γ σ := by
  rw [semiDiscreteBlockG_transpose]
  ext i j; simp only [semiDiscreteBlockG_apply]
  by_cases h : σ = γ
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub (V γ) (V σ), landauTensor_neg]

/-- Hermiticity of the flattened `Nd × Nd` operator matrix `\mathbb{G}`. -/
theorem semiDiscreteMatrixG_isHermitian {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    (semiDiscreteMatrixG w V).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext p q; simp only [Matrix.transpose_apply, semiDiscreteMatrixG_apply]
  have ht := congrFun (congrFun (semiDiscreteBlockG_transpose w V q.1 p.1) p.2) q.2
  simpa only [Matrix.transpose_apply] using ht

/-- Gradient system equivalence (`\eqref{eq:landau_sd_gradient_form}`):
`\dot{v}_\gamma = \sum_\sigma \mathbb{G}_{\gamma\sigma} (\partial S_h / \partial v_\sigma)`. -/
theorem semiDiscreteRhs_eq_blockG_mulVec {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    {w : Fin N → ℝ} (V : Fin N → Fin d → ℝ) (γ : Fin N) (hwγ : w γ ≠ 0) :
    semiDiscreteRhs φ w V γ =
      ∑ σ : Fin N, (semiDiscreteBlockG w V γ σ).mulVec (discreteEntropyGrad φ w V σ) := by
  let g : Fin N → Fin d → ℝ := fun α ↦
    ∑ k : Fin M, entropyDualCoeff φ w V k • grad (φ k) (V α)
  have hdS : ∀ α : Fin N, discreteEntropyGrad φ w V α = -(w α • g α) := fun α ↦ by
    rw [discreteEntropyGrad_apply, Finset.smul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul])
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ)]
  have hdiag : (semiDiscreteBlockG w V γ γ).mulVec (discreteEntropyGrad φ w V γ) =
      ∑ β ∈ Finset.univ.erase γ, w β • (landauTensor (V γ - V β)).mulVec (g γ) := by
    rw [semiDiscreteBlockG_def, ite_eq_left rfl, Matrix.neg_mulVec, hdS γ, Matrix.mulVec_neg,
      neg_neg, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ _ hwγ]
  have hoff : (∑ σ ∈ Finset.univ.erase γ,
      (semiDiscreteBlockG w V γ σ).mulVec (discreteEntropyGrad φ w V σ)) =
      ∑ β ∈ Finset.univ.erase γ, -(w β • (landauTensor (V γ - V β)).mulVec (g β)) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [semiDiscreteBlockG_def, ite_eq_right (Finset.mem_erase.mp hσ).1.symm,
      hdS σ, Matrix.mulVec_neg, Matrix.mulVec_smul]
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  have hsub : (∑ β ∈ Finset.univ.erase γ,
      (w β • (landauTensor (V γ - V β)).mulVec (g γ) +
        -(w β • (landauTensor (V γ - V β)).mulVec (g β)))) =
      ∑ β ∈ Finset.univ.erase γ, w β • (landauTensor (V γ - V β)).mulVec (g γ - g β) :=
    Finset.sum_congr rfl fun β _ ↦ by rw [← sub_eq_add_neg, ← smul_sub, ← Matrix.mulVec_sub]
  rw [hsub, semiDiscreteRhs_apply]
  have hfull : (∑ α : Fin N, w α • (landauTensor (V γ - V α)).mulVec
      (∑ k : Fin M, entropyDualCoeff φ w V k •
        (grad (φ k) (V γ) - grad (φ k) (V α)))) =
      ∑ β : Fin N, w β • (landauTensor (V γ - V β)).mulVec (g γ - g β) :=
    Finset.sum_congr rfl fun β _ ↦ by
      simp only [g, ← Finset.sum_sub_distrib, ← smul_sub]
  rw [hfull, ← Finset.add_sum_erase Finset.univ
    (fun β : Fin N ↦ w β • (landauTensor (V γ - V β)).mulVec (g γ - g β)) (Finset.mem_univ γ)]
  simp

/-- Block action identity for `semiDiscreteMatrixG`. -/
theorem semiDiscreteMatrixG_mulVec {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (p : Fin N → Fin d → ℝ) (γ : Fin N) (i : Fin d) :
    ((semiDiscreteMatrixG w V).mulVec (Function.uncurry p)) (γ, i) =
      (∑ σ : Fin N, (semiDiscreteBlockG w V γ σ).mulVec (p σ)) i := by
  simp only [Matrix.mulVec, dotProduct, semiDiscreteMatrixG_apply, Function.uncurry_apply_pair,
    Fintype.sum_prod_type, Finset.sum_apply]

/-- Quadratic form of `semiDiscreteMatrixG` equals the block double sum. -/
theorem dotProduct_semiDiscreteMatrixG_mulVec {d N : ℕ} (w : Fin N → ℝ)
    (V p : Fin N → Fin d → ℝ) :
    dotProduct (Function.uncurry p) ((semiDiscreteMatrixG w V).mulVec (Function.uncurry p)) =
      ∑ γ : Fin N, ∑ σ : Fin N,
        dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hrow : ∀ i : Fin d, ((semiDiscreteMatrixG w V).mulVec (Function.uncurry p)) (γ, i) =
      ∑ σ : Fin N, ((semiDiscreteBlockG w V γ σ).mulVec (p σ)) i := fun i ↦ by
    simpa only [Finset.sum_apply] using semiDiscreteMatrixG_mulVec w V p γ i
  simp_rw [hrow, Finset.mul_sum]; exact Finset.sum_comm

/-- Quadratic form identity
(`\eqref{eq:semi-def_G_expansion}`–`\eqref{eq:semi-def_G_expansion_3}`). -/
theorem semiDiscreteG_quadForm_eq {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0)
    (V p : Fin N → Fin d → ℝ) :
    (∑ γ : Fin N, ∑ σ : Fin N, dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ))) =
      -(2⁻¹ : ℝ) * ∑ σ : Fin N, ∑ β : Fin N, (w σ * w β)⁻¹ *
        dotProduct (w β • p σ - w σ • p β)
          ((landauTensor (V σ - V β)).mulVec (w β • p σ - w σ • p β)) := by
  have hL : (∑ γ : Fin N, ∑ σ : Fin N,
      dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ))) =
      -(∑ σ : Fin N, ∑ β : Fin N, (w β / w σ) *
        dotProduct (p σ) ((landauTensor (V σ - V β)).mulVec (p σ))) +
      ∑ σ : Fin N, ∑ β : Fin N,
        dotProduct (p σ) ((landauTensor (V σ - V β)).mulVec (p β)) := by
    have hsplit : ∀ γ : Fin N,
        (∑ σ : Fin N, dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ))) =
          -(∑ β : Fin N, (w β / w γ) *
            dotProduct (p γ) ((landauTensor (V γ - V β)).mulVec (p γ))) +
          ∑ β : Fin N, dotProduct (p γ) ((landauTensor (V γ - V β)).mulVec (p β)) := by
      intro γ
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ)]
      have hd : dotProduct (p γ) ((semiDiscreteBlockG w V γ γ).mulVec (p γ)) =
          -(∑ β : Fin N, (w β / w γ) *
            dotProduct (p γ) ((landauTensor (V γ - V β)).mulVec (p γ))) := by
        rw [semiDiscreteBlockG_def, ite_eq_left rfl, Matrix.neg_mulVec, dotProduct_neg,
          Matrix.sum_mulVec, dotProduct_sum]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ)]
        have hself : (w γ / w γ) *
            dotProduct (p γ) ((landauTensor (V γ - V γ)).mulVec (p γ)) = 0 := by
          rw [sub_self, landauTensor_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
        rw [hself, zero_add]
        exact Finset.sum_congr rfl fun β _ ↦ by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have ho : (∑ σ ∈ Finset.univ.erase γ,
          dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ))) =
          ∑ β : Fin N, dotProduct (p γ) ((landauTensor (V γ - V β)).mulVec (p β)) := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun β ↦ dotProduct (p γ) ((landauTensor (V γ - V β)).mulVec (p β))) (Finset.mem_univ γ)]
        have hself : dotProduct (p γ) ((landauTensor (V γ - V γ)).mulVec (p γ)) = 0 := by
          rw [sub_self, landauTensor_zero, Matrix.zero_mulVec, dotProduct_zero]
        rw [hself, zero_add]
        exact Finset.sum_congr rfl fun σ hσ ↦ by
          rw [semiDiscreteBlockG_def, ite_eq_right (Finset.mem_erase.mp hσ).1.symm]
      rw [hd, ho]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hsymm : ∀ σ β : Fin N,
      dotProduct (p β) ((landauTensor (V σ - V β)).mulVec (p σ)) =
        dotProduct (p σ) ((landauTensor (V σ - V β)).mulVec (p β)) := fun σ β ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      landauTensor_transpose, dotProduct_comm]
  have hR_term : ∀ σ β : Fin N,
      (w σ * w β)⁻¹ * dotProduct (w β • p σ - w σ • p β)
        ((landauTensor (V σ - V β)).mulVec (w β • p σ - w σ • p β)) =
      (w β / w σ) * dotProduct (p σ) ((landauTensor (V σ - V β)).mulVec (p σ)) -
        2 * dotProduct (p σ) ((landauTensor (V σ - V β)).mulVec (p β)) +
      (w σ / w β) * dotProduct (p β) ((landauTensor (V σ - V β)).mulVec (p β)) := by
    intro σ β
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hsymm σ β]
    have hσ := hw σ; have hβ := hw β
    field_simp; ring
  have hswap : (∑ σ : Fin N, ∑ β : Fin N,
      (w σ / w β) * dotProduct (p β) ((landauTensor (V σ - V β)).mulVec (p β))) =
      ∑ σ : Fin N, ∑ β : Fin N,
        (w β / w σ) * dotProduct (p σ) ((landauTensor (V σ - V β)).mulVec (p σ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← neg_sub (V β) (V σ), landauTensor_neg]
  rw [hL]
  simp_rw [hR_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hswap]
  ring

/-- Negative semi-definiteness of the quadratic form of `\mathbb{G}` for `w > 0`. -/
theorem semiDiscreteG_quadForm_nonpos {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ)
    (V p : Fin N → Fin d → ℝ) :
    (∑ γ : Fin N, ∑ σ : Fin N,
      dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ))) ≤ 0 := by
  rw [semiDiscreteG_quadForm_eq (fun γ ↦ (hw γ).ne') V p]
  have hsum_nonneg : 0 ≤ ∑ σ : Fin N, ∑ β : Fin N, (w σ * w β)⁻¹ *
      dotProduct (w β • p σ - w σ • p β)
        ((landauTensor (V σ - V β)).mulVec (w β • p σ - w σ • p β)) :=
    Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun β _ ↦
      mul_nonneg (inv_nonneg.mpr (mul_nonneg (hw σ).le (hw β).le))
        (dotProduct_landauTensor_mulVec_nonneg (V σ - V β) (w β • p σ - w σ • p β))
  nlinarith

/-- Positive semi-definiteness of `-semiDiscreteMatrixG w V` (`Matrix.PosSemidef`) for `w > 0`. -/
theorem neg_semiDiscreteMatrixG_posSemidef {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ)
    (V : Fin N → Fin d → ℝ) :
    (-semiDiscreteMatrixG w V).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(semiDiscreteMatrixG_isHermitian w V).neg, fun x ↦ ?_⟩
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg]
  have hx : x = Function.uncurry (Function.curry x) := rfl
  rw [hx, dotProduct_semiDiscreteMatrixG_mulVec]
  exact semiDiscreteG_quadForm_nonpos hw V (Function.curry x)

/-- Total particle mass `M_h = \sum_\alpha w_\alpha`. -/
def discreteMass {N : ℕ} (w : Fin N → ℝ) : ℝ := ∑ α : Fin N, w α

@[simp]
theorem discreteMass_def {N : ℕ} (w : Fin N → ℝ) :
    discreteMass w = ∑ α : Fin N, w α := by rfl

/-- Total particle momentum `P_h = \sum_\alpha w_\alpha v_\alpha`. -/
def discreteMomentum {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  ∑ α : Fin N, w α • V α

theorem discreteMomentum_def {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    discreteMomentum w V = ∑ α : Fin N, w α • V α := by rfl

@[simp]
theorem discreteMomentum_apply {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) (m : Fin d) :
    discreteMomentum w V m = ∑ α : Fin N, w α * V α m := by
  rw [discreteMomentum_def, Finset.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by simp

/-- Total particle kinetic energy `E_h = \frac{1}{2} \sum_\alpha w_\alpha |v_\alpha|^2`. -/
noncomputable def discreteKineticEnergy {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * ∑ α : Fin N, w α * dotProduct (V α) (V α)

theorem discreteKineticEnergy_def {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    discreteKineticEnergy w V = (1 / 2 : ℝ) * ∑ α : Fin N, w α * dotProduct (V α) (V α) := by
  rw [one_div]; rfl

@[simp]
theorem discreteKineticEnergy_apply {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    discreteKineticEnergy w V = (2⁻¹ : ℝ) * ∑ α : Fin N, w α * dotProduct (V α) (V α) := by rfl

/-- Weighted row-sum cancellation `\sum_\gamma w_\gamma \mathbb{G}_{\gamma\sigma} x = 0`. -/
theorem semiDiscreteBlockG_weighted_row_sum {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0)
    (V : Fin N → Fin d → ℝ) (σ : Fin N) (x : Fin d → ℝ) :
    ∑ γ : Fin N, w γ • (semiDiscreteBlockG w V γ σ).mulVec x = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ)]
  have hdiag : w σ • (semiDiscreteBlockG w V σ σ).mulVec x =
      -∑ β ∈ Finset.univ.erase σ, w β • (landauTensor (V σ - V β)).mulVec x := by
    rw [semiDiscreteBlockG_def, ite_eq_left rfl, Matrix.neg_mulVec, smul_neg, Matrix.sum_mulVec,
      Finset.smul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun β _ ↦ by
      rw [Matrix.smul_mulVec, smul_smul, mul_div_cancel₀ _ (hw σ)])
  have hoff : (∑ γ ∈ Finset.univ.erase σ, w γ • (semiDiscreteBlockG w V γ σ).mulVec x) =
      ∑ γ ∈ Finset.univ.erase σ, w γ • (landauTensor (V σ - V γ)).mulVec x :=
    Finset.sum_congr rfl fun γ hγ ↦ by
      rw [semiDiscreteBlockG_def, ite_eq_right (Finset.mem_erase.mp hγ).1,
        ← neg_sub (V σ) (V γ), landauTensor_neg]
  rw [hdiag, hoff, neg_add_cancel]

/-- Momentum rate vanishes for any gradient vector `dS` under `\mathbb{G}` when `w ≠ 0`. -/
theorem semiDiscrete_blockG_momentum_rate_eq_zero {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0)
    (V dS : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, w γ • (∑ σ : Fin N, (semiDiscreteBlockG w V γ σ).mulVec (dS σ)) = 0 := by
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun σ _ ↦ semiDiscreteBlockG_weighted_row_sum hw V σ (dS σ)

/-- Semi-discrete conservation of total momentum `\sum_\gamma w_\gamma \dot{v}_\gamma = 0`. -/
theorem semiDiscrete_momentum_rate_eq_zero {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, w γ • semiDiscreteRhs φ w V γ = 0 := by
  have h2 : 2 • ∑ γ : Fin N, w γ • semiDiscreteRhs φ w V γ = 0 := by
    rw [two_smul]
    conv_lhs =>
      arg 2; simp only [semiDiscreteRhs_apply, Finset.smul_sum]; rw [Finset.sum_comm]
    simp only [semiDiscreteRhs_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    rw [landauTensor_mulVec_dualGrad_antisymm, smul_neg, smul_neg, smul_smul, smul_smul,
      mul_comm (w α) (w γ), neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Weighted velocity contraction
`\sum_\gamma w_\gamma \mathbb{G}_{\gamma\sigma} v_\gamma = 0`. -/
theorem semiDiscreteBlockG_weighted_vel_sum {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0)
    (V : Fin N → Fin d → ℝ) (σ : Fin N) :
    ∑ γ : Fin N, w γ • (semiDiscreteBlockG w V γ σ).mulVec (V γ) = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ)]
  have hdiag : w σ • (semiDiscreteBlockG w V σ σ).mulVec (V σ) =
      -∑ β ∈ Finset.univ.erase σ, w β • (landauTensor (V σ - V β)).mulVec (V σ) := by
    rw [semiDiscreteBlockG_def, ite_eq_left rfl, Matrix.neg_mulVec, smul_neg, Matrix.sum_mulVec,
      Finset.smul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun β _ ↦ by
      rw [Matrix.smul_mulVec, smul_smul, mul_div_cancel₀ _ (hw σ)])
  have hoff : (∑ γ ∈ Finset.univ.erase σ, w γ • (semiDiscreteBlockG w V γ σ).mulVec (V γ)) =
      ∑ γ ∈ Finset.univ.erase σ, w γ • (landauTensor (V σ - V γ)).mulVec (V γ) :=
    Finset.sum_congr rfl fun γ hγ ↦ by
      rw [semiDiscreteBlockG_def, ite_eq_right (Finset.mem_erase.mp hγ).1,
        ← neg_sub (V σ) (V γ), landauTensor_neg]
  rw [hdiag, hoff, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [← smul_sub, ← Matrix.mulVec_sub, ← neg_sub (V σ) (V β), Matrix.mulVec_neg,
    landauTensor_mulVec_self, neg_zero, smul_zero]

/-- Kinetic energy rate vanishes for any gradient vector `dS` under `\mathbb{G}` when `w ≠ 0`. -/
theorem semiDiscrete_blockG_energy_rate_eq_zero {d N : ℕ} {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0)
    (V dS : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, w γ * dotProduct (V γ)
      (∑ σ : Fin N, (semiDiscreteBlockG w V γ σ).mulVec (dS σ)) = 0 := by
  have hswap : (∑ γ : Fin N, w γ * dotProduct (V γ)
      (∑ σ : Fin N, (semiDiscreteBlockG w V γ σ).mulVec (dS σ))) =
      ∑ σ : Fin N, dotProduct (∑ γ : Fin N, w γ • (semiDiscreteBlockG w V γ σ).mulVec (V γ))
        (dS σ) := by
    simp_rw [dotProduct_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      semiDiscreteBlockG_block_transpose]
  rw [hswap]
  exact Finset.sum_eq_zero fun σ _ ↦ by
    rw [semiDiscreteBlockG_weighted_vel_sum hw V σ, zero_dotProduct]

/-- Semi-discrete conservation of total kinetic energy
`\sum_\gamma w_\gamma v_\gamma \cdot \dot{v}_\gamma = 0`. -/
theorem semiDiscrete_energy_rate_eq_zero {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, w γ * dotProduct (V γ) (semiDiscreteRhs φ w V γ) = 0 := by
  have h2 : 2 * ∑ γ : Fin N, w γ * dotProduct (V γ) (semiDiscreteRhs φ w V γ) = 0 := by
    rw [two_mul]
    conv_lhs =>
      arg 2; simp only [semiDiscreteRhs_apply, dotProduct_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [semiDiscreteRhs_apply, dotProduct_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsub : w γ * (w α * dotProduct (V γ)
        ((landauTensor (V γ - V α)).mulVec (∑ k : Fin M, entropyDualCoeff φ w V k •
          (grad (φ k) (V γ) - grad (φ k) (V α))))) +
        w α * (w γ * dotProduct (V α)
          ((landauTensor (V α - V γ)).mulVec (∑ k : Fin M, entropyDualCoeff φ w V k •
            (grad (φ k) (V α) - grad (φ k) (V γ))))) =
        w γ * w α * dotProduct (V γ - V α)
          ((landauTensor (V γ - V α)).mulVec (∑ k : Fin M, entropyDualCoeff φ w V k •
            (grad (φ k) (V γ) - grad (φ k) (V α)))) := by
      rw [landauTensor_mulVec_dualGrad_antisymm φ w V α γ, dotProduct_neg, mul_neg, sub_dotProduct]
      ring
    rw [hsub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      landauTensor_transpose, landauTensor_mulVec_self, zero_dotProduct, mul_zero]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma hasDerivAt_pi_iff {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → ∀ i, E i} {f' : ∀ i, E i} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  have := Fintype.ofFinite ι
  constructor
  · intro h i
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (hasFDerivAt_apply (𝕜 := ℝ) i (f t)).comp_hasDerivAt t h
  · intro h
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt using 1
    ext z
    simp

private lemma hasDerivAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  have h := HasDerivAt.sum hf
  convert h using 1
  ext x
  simp [Finset.sum_apply]

/-- Instantaneous time-derivative of total momentum along a `C^1` solution equals `0`. -/
theorem semiDiscrete_momentum_hasDerivAt_zero {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : ℝ → Fin N → Fin d → ℝ) (t : ℝ)
    (hV : ∀ γ, HasDerivAt (fun s ↦ V s γ) (semiDiscreteRhs φ w (V t) γ) t) :
    HasDerivAt (fun s ↦ discreteMomentum w (V s)) 0 t := by
  rw [hasDerivAt_pi_iff]
  intro m
  have hsum : HasDerivAt (fun s ↦ ∑ α : Fin N, w α * V s α m)
      (∑ α : Fin N, w α * semiDiscreteRhs φ w (V t) α m) t :=
    hasDerivAt_finset_sum Finset.univ fun α _ ↦ ((hasDerivAt_pi_iff.mp (hV α)) m).const_mul (w α)
  have hrate : (∑ α : Fin N, w α * semiDiscreteRhs φ w (V t) α m) = 0 := by
    have h0 := congrFun (semiDiscrete_momentum_rate_eq_zero φ w (V t)) m
    simpa [Finset.sum_apply] using h0
  rw [hrate] at hsum
  simpa only [discreteMomentum_apply, Pi.zero_apply] using hsum

/-- Trajectory constancy of total momentum along a global `C^1` solution. -/
theorem semiDiscrete_momentum_const {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : ℝ → Fin N → Fin d → ℝ)
    (hV : ∀ s γ, HasDerivAt (fun r ↦ V r γ) (semiDiscreteRhs φ w (V s) γ) s) (t : ℝ) :
    discreteMomentum w (V t) = discreteMomentum w (V 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (semiDiscrete_momentum_hasDerivAt_zero φ w V s (hV s)).differentiableAt)
    (fun s ↦ (semiDiscrete_momentum_hasDerivAt_zero φ w V s (hV s)).deriv) t 0

/-- Instantaneous time-derivative of total kinetic energy along a `C^1` solution equals `0`. -/
theorem semiDiscrete_energy_hasDerivAt_zero {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : ℝ → Fin N → Fin d → ℝ) (t : ℝ)
    (hV : ∀ γ, HasDerivAt (fun s ↦ V s γ) (semiDiscreteRhs φ w (V t) γ) t) :
    HasDerivAt (fun s ↦ discreteKineticEnergy w (V s)) 0 t := by
  have hdot : ∀ γ : Fin N,
      HasDerivAt (fun s ↦ ∑ i : Fin d, V s γ i * V s γ i)
        (2 * dotProduct (V t γ) (semiDiscreteRhs φ w (V t) γ)) t := fun γ ↦ by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin d, V s γ i * V s γ i)
        (∑ i : Fin d, (semiDiscreteRhs φ w (V t) γ i * V t γ i +
          V t γ i * semiDiscreteRhs φ w (V t) γ i)) t :=
      hasDerivAt_finset_sum Finset.univ fun i _ ↦
        ((hasDerivAt_pi_iff.mp (hV γ)) i).mul ((hasDerivAt_pi_iff.mp (hV γ)) i)
    have heq : (∑ i : Fin d, (semiDiscreteRhs φ w (V t) γ i * V t γ i +
        V t γ i * semiDiscreteRhs φ w (V t) γ i)) =
        2 * dotProduct (V t γ) (semiDiscreteRhs φ w (V t) γ) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [heq] at hsum
  have hE : HasDerivAt (fun s ↦ (2⁻¹ : ℝ) * ∑ γ : Fin N, w γ * ∑ i : Fin d, V s γ i * V s γ i)
      ((2⁻¹ : ℝ) * ∑ γ : Fin N, w γ * (2 * dotProduct (V t γ) (semiDiscreteRhs φ w (V t) γ))) t :=
    (hasDerivAt_finset_sum Finset.univ fun γ _ ↦ (hdot γ).const_mul (w γ)).const_mul (2⁻¹ : ℝ)
  have hval : (2⁻¹ : ℝ) *
      ∑ γ : Fin N, w γ * (2 * dotProduct (V t γ) (semiDiscreteRhs φ w (V t) γ)) = 0 := by
    have hmul : (∑ γ : Fin N, w γ * (2 * dotProduct (V t γ) (semiDiscreteRhs φ w (V t) γ))) =
        2 * ∑ γ : Fin N, w γ * dotProduct (V t γ) (semiDiscreteRhs φ w (V t) γ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
    rw [hmul, semiDiscrete_energy_rate_eq_zero φ w (V t), mul_zero, mul_zero]
  rw [hval] at hE
  simpa only [discreteKineticEnergy_apply, dotProduct] using hE

/-- Trajectory constancy of total kinetic energy along a global `C^1` solution. -/
theorem semiDiscrete_energy_const {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    (w : Fin N → ℝ) (V : ℝ → Fin N → Fin d → ℝ)
    (hV : ∀ s γ, HasDerivAt (fun r ↦ V r γ) (semiDiscreteRhs φ w (V s) γ) s) (t : ℝ) :
    discreteKineticEnergy w (V t) = discreteKineticEnergy w (V 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (semiDiscrete_energy_hasDerivAt_zero φ w V s (hV s)).differentiableAt)
    (fun s ↦ (semiDiscrete_energy_hasDerivAt_zero φ w V s (hV s)).deriv) t 0

/-- Semi-discrete H-theorem algebraic identity (Subsection 3.6):
`\sum_\gamma (\partial S_h / \partial v_\gamma) \cdot \dot{v}_\gamma = -(S_h, S_h)_h`. -/
theorem semiDiscrete_entropy_rate_eq_neg_bracket {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0) (V : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, dotProduct (discreteEntropyGrad φ w V γ) (semiDiscreteRhs φ w V γ) =
      -discreteLandauBracket w V (discreteEntropyGrad φ w V) (discreteEntropyGrad φ w V) := by
  have h1 : ∀ γ : Fin N,
      semiDiscreteRhs φ w V γ =
        ∑ σ : Fin N, (semiDiscreteBlockG w V γ σ).mulVec (discreteEntropyGrad φ w V σ) :=
    fun γ ↦ semiDiscreteRhs_eq_blockG_mulVec φ V γ (hw γ)
  simp_rw [h1, dotProduct_sum]
  rw [semiDiscreteG_quadForm_eq hw V (discreteEntropyGrad φ w V), discreteLandauBracket_apply,
    neg_mul]
  congr 2
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hvec : (w σ)⁻¹ • discreteEntropyGrad φ w V σ - (w β)⁻¹ • discreteEntropyGrad φ w V β =
      (w σ * w β)⁻¹ • (w β • discreteEntropyGrad φ w V σ - w σ • discreteEntropyGrad φ w V β) := by
    rw [smul_sub, smul_smul, smul_smul]
    have hσ := hw σ; have hβ := hw β
    congr 1 <;> congr 1 <;> field_simp
  rw [hvec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hσ := hw σ; have hβ := hw β; field_simp

/-- Bracket-form semi-discrete H-theorem identity (`semiDiscreteRhsBracket`). -/
theorem semiDiscrete_entropy_rate_bracket_eq_neg_bracket {d M N : ℕ}
    (φ : Fin M → (Fin d → ℝ) → ℝ) {w : Fin N → ℝ} (hw : ∀ γ, w γ ≠ 0) (V : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, dotProduct (discreteEntropyGrad φ w V γ) (semiDiscreteRhsBracket φ w V γ) =
      -discreteLandauBracket w V (discreteEntropyGrad φ w V) (discreteEntropyGrad φ w V) := by
  simp_rw [semiDiscreteRhsBracket_eq_split φ hw V, semiDiscreteRhsSplit_eq_semiDiscreteRhs]
  exact semiDiscrete_entropy_rate_eq_neg_bracket φ hw V

/-- Monotonic dissipation of discrete entropy: `\dot{S}_h = -(S_h, S_h)_h ≤ 0` when `w > 0`. -/
theorem semiDiscrete_entropy_rate_nonpos {d M N : ℕ} (φ : Fin M → (Fin d → ℝ) → ℝ)
    {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ) (V : Fin N → Fin d → ℝ) :
    ∑ γ : Fin N, dotProduct (discreteEntropyGrad φ w V γ) (semiDiscreteRhs φ w V γ) ≤ 0 := by
  rw [semiDiscrete_entropy_rate_eq_neg_bracket φ (fun γ ↦ (hw γ).ne') V]
  exact neg_nonpos.mpr (discreteLandauBracket_self_nonneg (fun γ ↦ (hw γ).le) V _)

/-- Trajectory semi-discrete H-theorem: time derivative of `discreteEntropy φ w (V s)` equals
`-(S_h, S_h)_h`. -/
theorem semiDiscrete_entropy_hasDerivAt {d M N : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ) (V : ℝ → Fin N → Fin d → ℝ) (t : ℝ)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v)
    (hf_pos : ∀ i, 0 < projectedBasisCoeff φ w (V t) i)
    (hV : ∀ γ, HasDerivAt (fun s ↦ V s γ) (semiDiscreteRhs φ w (V t) γ) t) :
    HasDerivAt (fun s ↦ discreteEntropy φ w (V s))
      (-discreteLandauBracket w (V t)
        (discreteEntropyGrad φ w (V t)) (discreteEntropyGrad φ w (V t)))
      t := by
  have hS := hasFDerivAt_discreteEntropy w (V t) hφ_c1 hφ_supp hφ_nonneg hf_pos
  have hcomp := hS.comp_hasDerivAt t (hasDerivAt_pi_iff.mpr hV)
  have hval : (-∑ α : Fin N, ∑ k : Fin M,
      (w α * entropyDualCoeff φ w (V t) k) •
        (fderiv ℝ (φ k) (V t α)).comp (ContinuousLinearMap.proj α))
      (fun γ ↦ semiDiscreteRhs φ w (V t) γ) =
      -discreteLandauBracket w (V t)
        (discreteEntropyGrad φ w (V t)) (discreteEntropyGrad φ w (V t)) := by
    rw [← semiDiscrete_entropy_rate_eq_neg_bracket φ (fun γ ↦ (hw γ).ne') (V t)]
    simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [discreteEntropyGrad_apply, neg_dotProduct]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [fderiv_apply_eq_dotProduct_grad, dotProduct, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simpa only [Function.comp_def, hval] using hcomp

/-- Trajectory entropy dissipation inequality
`deriv (fun s ↦ discreteEntropy φ w (V s)) t ≤ 0`. -/
theorem semiDiscrete_entropy_deriv_nonpos {d M N : ℕ} {φ : Fin M → (Fin d → ℝ) → ℝ}
    {w : Fin N → ℝ} (hw : ∀ γ, 0 < w γ) (V : ℝ → Fin N → Fin d → ℝ) (t : ℝ)
    (hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i))
    (hφ_supp : ∀ i, HasCompactSupport (φ i))
    (hφ_nonneg : ∀ i v, 0 ≤ φ i v)
    (hf_pos : ∀ i, 0 < projectedBasisCoeff φ w (V t) i)
    (hV : ∀ γ, HasDerivAt (fun s ↦ V s γ) (semiDiscreteRhs φ w (V t) γ) t) :
    deriv (fun s ↦ discreteEntropy φ w (V s)) t ≤ 0 := by
  rw [(semiDiscrete_entropy_hasDerivAt hw V t hφ_c1 hφ_supp hφ_nonneg hf_pos hV).deriv]
  exact neg_nonpos.mpr (discreteLandauBracket_self_nonneg (fun γ ↦ (hw γ).le) (V t) _)

/-- Exact velocity gradient of `discreteMass` is `0`. -/
theorem hasFDerivAt_discreteMass {d N : ℕ} (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ) :
    HasFDerivAt (fun _ : Fin N → Fin d → ℝ ↦ discreteMass w)
      (0 : (Fin N → Fin d → ℝ) →L[ℝ] ℝ) V :=
  hasFDerivAt_const (discreteMass w) V

private lemma hasFDerivAt_coord {d N : ℕ} (V : Fin N → Fin d → ℝ) (α : Fin N) (m : Fin d) :
    HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ V' α m)
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) m).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α)) V := by
  have h1 : HasFDerivAt (fun U : Fin d → ℝ ↦ U m)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) m) (V α) :=
    hasFDerivAt_apply (𝕜 := ℝ) m (V α)
  have h2 : HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ V' α)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α) V :=
    hasFDerivAt_apply (𝕜 := ℝ) α V
  exact h1.comp V h2

/-- Exact velocity gradient of the `m`-th component of `discreteMomentum`. -/
theorem hasFDerivAt_discreteMomentum_coord {d N : ℕ} (w : Fin N → ℝ)
    (V : Fin N → Fin d → ℝ) (m : Fin d) :
    HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ discreteMomentum w V' m)
      (∑ α : Fin N, w α •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) m).comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α)))
      V := by
  simpa only [discreteMomentum_apply] using
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun α _ ↦
      (hasFDerivAt_coord V α m).const_mul (w α)

/-- Exact velocity gradient of `discreteKineticEnergy`. -/
theorem hasFDerivAt_discreteKineticEnergy {d N : ℕ} (w : Fin N → ℝ)
    (V : Fin N → Fin d → ℝ) :
    HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ discreteKineticEnergy w V')
      (∑ α : Fin N, ∑ m : Fin d, (w α * V α m) •
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) m).comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α)))
      V := by
  have hterm : ∀ (α : Fin N) (m : Fin d),
      HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ V' α m * V' α m)
        ((2 * V α m) •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) m).comp
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α)))
        V := by
    intro α m
    have hp := hasFDerivAt_coord V α m
    convert hp.mul hp using 1
    ext H; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  have hinner : ∀ α : Fin N,
      HasFDerivAt (fun V' : Fin N → Fin d → ℝ ↦ w α * ∑ m : Fin d, V' α m * V' α m)
        (w α • ∑ m : Fin d, (2 * V α m) •
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) m).comp
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ Fin d → ℝ) α)))
        V := fun α ↦
    (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun m _ ↦
      hterm α m).const_mul (w α)
  have hE := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun α _ ↦
    hinner α).const_mul (2⁻¹ : ℝ)
  convert hE using 1
  · ext V'; simp [discreteKineticEnergy_apply, dotProduct]
  · ext H
    simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Discrete energy-Casimir equilibrium characterization (Subsection 3.6, lines 349–365). -/
theorem semiDiscrete_energyCasimirEquilibrium_iff {d M N : ℕ}
    (φ : Fin M → (Fin d → ℝ) → ℝ) (w : Fin N → ℝ) (V : Fin N → Fin d → ℝ)
    (lamM : ℝ) (lamP : Fin d → ℝ) (lamE : ℝ) :
    IsEnergyCasimirEquilibrium (discreteEntropyGrad φ w V)
      (Sum.elim (fun _ : Unit ↦ (0 : Fin N → Fin d → ℝ))
        (Sum.elim (fun (m : Fin d) (α : Fin N) ↦ w α • Pi.single m (1 : ℝ))
          (fun _ : Unit ↦ fun α : Fin N ↦ w α • V α)))
      (Sum.elim (fun _ : Unit ↦ lamM) (Sum.elim lamP (fun _ : Unit ↦ lamE))) ↔
      ∀ α : Fin N,
        discreteEntropyGrad φ w V α + w α • lamP + lamE • (w α • V α) = 0 := by
  rw [isEnergyCasimirEquilibrium_def]
  have hsum : (∑ i : Unit ⊕ Fin d ⊕ Unit,
      Sum.elim (fun _ : Unit ↦ lamM) (Sum.elim lamP (fun _ : Unit ↦ lamE)) i •
        Sum.elim (fun _ : Unit ↦ (0 : Fin N → Fin d → ℝ))
          (Sum.elim (fun (m : Fin d) (α : Fin N) ↦ w α • Pi.single m (1 : ℝ))
            (fun _ : Unit ↦ fun α : Fin N ↦ w α • V α)) i) =
      (fun α : Fin N ↦ w α • lamP + lamE • (w α • V α)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), Sum.elim_inl, Sum.elim_inl,
      smul_zero, zero_add, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    ext α m
    simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    have hfin : (∑ x : Fin d, if m = x then lamP x * w α else 0) = lamP m * w α := by simp
    rw [hfin]; ring
  rw [hsum, funext_iff]
  refine forall_congr' fun α ↦ ?_
  simp only [Pi.add_apply, Pi.zero_apply, add_assoc]

end SemiDiscreteDynamics

/-! ### Non-Degenerate Concrete Witness -/

section Witness

/-- Non-degenerate joint witness in dimension `d = 2` with `M = 2` smooth compactly supported
nonnegative bump basis functions (`ContDiffBump`) and `N = 2` distinct particles with positive
weights, jointly satisfying `(basisMassMatrix φ).PosDef`, `0 < projectedBasisCoeff φ w V i`,
`weakL2Projection_eq_of_posDef`, `semiDiscreteMatrixG w V ≠ 0`,
`(-semiDiscreteMatrixG w V).PosSemidef`, and strict negativity on a non-radial perturbation. -/
theorem exists_semiDiscrete_witness :
    ∃ (φ : Fin 2 → (Fin 2 → ℝ) → ℝ) (w : Fin 2 → ℝ) (V : Fin 2 → Fin 2 → ℝ),
      (∀ i, ContDiff ℝ 1 (φ i)) ∧
      (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i v, 0 ≤ φ i v) ∧
      (∀ γ, 0 < w γ) ∧
      (basisMassMatrix φ).PosDef ∧
      (∀ i, 0 < projectedBasisCoeff φ w V i) ∧
      (∀ j, ∫ v : Fin 2 → ℝ, projectedDist φ w V v * φ j v = ∑ α : Fin 2, w α * φ j (V α)) ∧
      semiDiscreteMatrixG w V ≠ 0 ∧
      (-semiDiscreteMatrixG w V).PosSemidef ∧
      (∃ p : Fin 2 → Fin 2 → ℝ,
        ∑ γ : Fin 2, ∑ σ : Fin 2,
          dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ)) < 0) := by
  let c₀ : Fin 2 → ℝ := ![0, 0]
  let c₁ : Fin 2 → ℝ := ![2, 0]
  let b₀ : ContDiffBump c₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let b₁ : ContDiffBump c₁ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ↦ if i = 0 then (b₀ : (Fin 2 → ℝ) → ℝ) else b₁
  let w : Fin 2 → ℝ := ![1, 1]
  let V : Fin 2 → Fin 2 → ℝ := ![c₀, c₁]
  have hφ_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (φ i) := fun i ↦ by
    fin_cases i <;> [exact b₀.contDiff; exact b₁.contDiff]
  have hφ_supp : ∀ i : Fin 2, HasCompactSupport (φ i) := fun i ↦ by
    fin_cases i <;> [exact b₀.hasCompactSupport; exact b₁.hasCompactSupport]
  have hφ_nonneg : ∀ i v, 0 ≤ φ i v := fun i v ↦ by
    fin_cases i <;> [exact b₀.nonneg; exact b₁.nonneg]
  have hw_pos : ∀ γ : Fin 2, 0 < w γ := fun γ ↦ by fin_cases γ <;> simp [w]
  have hdist_ge : 2 ≤ dist c₀ c₁ := by
    rw [dist_eq_norm]
    have h0c : ‖(c₀ - c₁) 0‖ ≤ ‖c₀ - c₁‖ := norm_le_pi_norm (c₀ - c₁) 0
    have hval : (c₀ - c₁) 0 = -2 := by simp [c₀, c₁]
    rw [hval, Real.norm_eq_abs] at h0c; norm_num at h0c; exact h0c
  have hb0_out : ∀ {v : Fin 2 → ℝ}, v ∉ Metric.ball c₀ (1 / 2) → b₀ v = 0 := fun hv ↦
    Function.notMem_support.mp (by rw [b₀.support_eq]; exact hv)
  have hb1_out : ∀ {v : Fin 2 → ℝ}, v ∉ Metric.ball c₁ (1 / 2) → b₁ v = 0 := fun hv ↦
    Function.notMem_support.mp (by rw [b₁.support_eq]; exact hv)
  have hdisj : ∀ v : Fin 2 → ℝ, b₀ v * b₁ v = 0 := fun v ↦ by
    by_cases h0 : v ∈ Metric.ball c₀ (1 / 2)
    · have hv1 : v ∉ Metric.ball c₁ (1 / 2) := fun h1 ↦ by
        rw [Metric.mem_ball, dist_comm] at h0; rw [Metric.mem_ball] at h1
        linarith [dist_triangle c₀ v c₁]
      rw [hb1_out hv1, mul_zero]
    · rw [hb0_out h0, zero_mul]
  let d : Fin 2 → ℝ := fun i ↦ basisMassMatrix φ i i
  have hdiag_mat : basisMassMatrix φ = Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, d, φ, basisMassMatrix_apply,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, ↓reduceIte]
    · simp_rw [hdisj, integral_zero]
    · have hdisj' : ∀ v : Fin 2 → ℝ, b₁ v * b₀ v = 0 := fun v ↦ by rw [mul_comm, hdisj v]
      simp_rw [hdisj', integral_zero]
  have h_int : ∀ i j : Fin 2, Integrable (fun v : Fin 2 → ℝ ↦ φ i v * φ j v) := fun i j ↦
    ((hφ_c1 i).continuous.mul (hφ_c1 j).continuous).integrable_of_hasCompactSupport
      (hφ_supp j).mul_left
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun i ↦ by
    dsimp only [d]
    rw [basisMassMatrix_apply, integral_pos_iff_support_of_nonneg (fun _ ↦ mul_self_nonneg _)
      (h_int i i)]
    have hsub : Metric.ball (if i = 0 then c₀ else c₁) (1 / 2) ⊆
        Function.support (fun v ↦ φ i v * φ i v) := fun v hv ↦ by
      rw [Function.mem_support]
      fin_cases i <;> simp only [Fin.isValue] at hv ⊢
      · exact (mul_pos (b₀.pos_of_mem_ball hv) (b₀.pos_of_mem_ball hv)).ne'
      · exact (mul_pos (b₁.pos_of_mem_ball hv) (b₁.pos_of_mem_ball hv)).ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num)) (measure_mono hsub)
  have hM_posdef : (basisMassMatrix φ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨basisMassMatrix_isHermitian φ, fun x hx ↦ ?_⟩
    rw [star_trivial, hdiag_mat]
    have hsum_eq : dotProduct x ((Matrix.diagonal d).mulVec x) =
        ∑ i : Fin 2, d i * (x i * x i) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd_pos i).le (mul_self_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd_pos i₀) (mul_self_pos.mpr hi₀)⟩
  have hinv : (basisMassMatrix φ)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hdiag_mat, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [(hd_pos _).ne']
  have hV01 : b₀ c₁ = 0 := hb0_out fun h ↦ by rw [Metric.mem_ball, dist_comm] at h; linarith
  have hV10 : b₁ c₀ = 0 := hb1_out fun h ↦ by rw [Metric.mem_ball] at h; linarith
  have hb00 : b₀ c₀ = 1 := b₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hb11 : b₁ c₁ = 1 := b₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hf_pos : ∀ i : Fin 2, 0 < projectedBasisCoeff φ w V i := by
    have hf0 : projectedBasisCoeff φ w V 0 = (d 0)⁻¹ := by
      rw [projectedBasisCoeff_apply, hinv]
      simp [Fin.sum_univ_two, φ, w, V, hb00, hV01]
    have hf1 : projectedBasisCoeff φ w V 1 = (d 1)⁻¹ := by
      rw [projectedBasisCoeff_apply, hinv]
      simp [Fin.sum_univ_two, φ, w, V, hV10, hb11]
    intro i
    fin_cases i
    · simpa only [Fin.isValue] using hf0 ▸ inv_pos.mpr (hd_pos 0)
    · simpa only [Fin.isValue] using hf1 ▸ inv_pos.mpr (hd_pos 1)
  have hweak : ∀ j : Fin 2,
      ∫ v : Fin 2 → ℝ, projectedDist φ w V v * φ j v = ∑ α : Fin 2, w α * φ j (V α) :=
    fun j ↦ weakL2Projection_eq_of_posDef h_int hM_posdef w V j
  have hv01 : V 0 - V 1 = (![-2, 0] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp [V, c₀, c₁]
  have hdot4 : dotProduct (![-2, 0] : Fin 2 → ℝ) ![-2, 0] = 4 := by
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hG_ne : semiDiscreteMatrixG w V ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 (0, 1)) (1, 1)
    simp only [semiDiscreteMatrixG_apply, semiDiscreteBlockG_apply, Fin.isValue, zero_ne_one,
      ↓reduceIte, Matrix.zero_apply, landauTensor_apply, hv01, hdot4, hsq4] at h01
    have hcomp : (![-2, 0] : Fin 2 → ℝ) 1 = 0 := by simp
    rw [hcomp] at h01; norm_num at h01
  have hG_psd := neg_semiDiscreteMatrixG_posSemidef hw_pos V
  have hquad_neg : ∃ p : Fin 2 → Fin 2 → ℝ,
      ∑ γ : Fin 2, ∑ σ : Fin 2,
        dotProduct (p γ) ((semiDiscreteBlockG w V γ σ).mulVec (p σ)) < 0 := by
    let p : Fin 2 → Fin 2 → ℝ := ![ ![0, 1], ![0, 0] ]
    refine ⟨p, ?_⟩
    rw [semiDiscreteG_quadForm_eq (fun γ ↦ (hw_pos γ).ne') V p]
    have hterm : dotProduct (w 1 • p 0 - w 0 • p 1)
        ((landauTensor (V 0 - V 1)).mulVec (w 1 • p 0 - w 0 • p 1)) = 1 / 8 := by
      have hvec : w 1 • p 0 - w 0 • p 1 = (![0, 1] : Fin 2 → ℝ) := by
        ext i; fin_cases i <;> simp [w, p]
      have hne : (![-2, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0; norm_num at h0
      rw [hv01, hvec, dotProduct_landauTensor_mulVec_eq hne, hdot4, hsq4]
      have hpp : dotProduct (![0, 1] : Fin 2 → ℝ) ![0, 1] = 1 := by
        simp [dotProduct, Fin.sum_univ_two]
      have hpn : dotProduct (![0, 1] : Fin 2 → ℝ) ![-2, 0] = 0 := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [hpp, hpn]; norm_num
    have hnonneg : ∀ σ β : Fin 2, 0 ≤ (w σ * w β)⁻¹ *
        dotProduct (w β • p σ - w σ • p β)
          ((landauTensor (V σ - V β)).mulVec (w β • p σ - w σ • p β)) := fun σ β ↦
      mul_nonneg (inv_nonneg.mpr (mul_nonneg (hw_pos σ).le (hw_pos β).le))
        (dotProduct_landauTensor_mulVec_nonneg (V σ - V β) (w β • p σ - w σ • p β))
    have hpos01 : 0 < (w 0 * w 1)⁻¹ *
        dotProduct (w 1 • p 0 - w 0 • p 1)
          ((landauTensor (V 0 - V 1)).mulVec (w 1 • p 0 - w 0 • p 1)) := by
      rw [hterm]; simp [w]
    have hsum_pos : 0 < ∑ σ : Fin 2, ∑ β : Fin 2, (w σ * w β)⁻¹ *
        dotProduct (w β • p σ - w σ • p β)
          ((landauTensor (V σ - V β)).mulVec (w β • p σ - w σ • p β)) :=
      Finset.sum_pos' (fun σ _ ↦ Finset.sum_nonneg fun β _ ↦ hnonneg σ β)
        ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun β _ ↦ hnonneg 0 β)
          ⟨1, Finset.mem_univ 1, hpos01⟩⟩
    linarith
  exact ⟨φ, w, V, hφ_c1, hφ_supp, hφ_nonneg, hw_pos, hM_posdef, hf_pos, hweak,
    hG_ne, hG_psd, hquad_neg⟩

end Witness

end Papers.arxiv_2404_18432
