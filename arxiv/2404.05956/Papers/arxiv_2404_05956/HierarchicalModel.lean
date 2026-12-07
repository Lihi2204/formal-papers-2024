module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian
   perspective", arXiv:2404.05956, https://arxiv.org/abs/2404.05956v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hierarchical Conditionally Gaussian Prior Model and Distributed Tikhonov Regularization

Formalization of Sections 1 and 2 of D. Calvetti and E. Somersalo,
"Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective"
(`arXiv:2404.05956`):

1. **Standard and generalized Tikhonov regularization**: unique variational characterization of
   minimizers of `‖A x - b‖₂² + α ‖L x‖₂²` under `HasJointTrivialKernel A L` via
   `Matrix.genTikhonovSol`, and orthogonality `x_α ⊥ ker(A)` in the standard case `L = 1`.
2. **Row-partitioned distributed Tikhonov objective**: block restriction `blockRestrict` induced by
   a row-partition map `p : k → L`, block-size counting, Pythagorean block-norm decomposition, and
   the distributed Tikhonov objective `distributedTikhonovObj`.
3. **Generalized gamma hyperprior density**: `genGammaPDF β ϑ r θ`, strict positivity on `(0, ∞)`,
   unit normalization `∫ θ in Ioi 0, genGammaPDF β ϑ r θ = 1`, and marginal expectation
   `∫ θ in Ioi 0, θ * genGammaPDF β ϑ r θ = ϑ * Γ(β + 1 / r) / Γ(β)` for both `r > 0` and `r < 0`.
4. **Posterior MAP objective and special cases**: hyperprior log-barrier potential `priorPenalty`,
   noise precision whitening equivalence (`Σ⁻¹ = Sᵀ S`), joint MAP functional `mapObjective` on
   `range(L) × (0, ∞)^L`, reduced `x`-space objective `reducedMapObjective` via `L.pinv`, and exact
   identities for singleton partitions, single-block Tikhonov partitions, and block-diagonal
   precision priors.

## Main declarations

- `tikhonovGenObj`, `existsUnique_isMinOn_tikhonovGenObj`,
  `dotProduct_tikhonovStdSol_eq_zero_of_mulVec_eq_zero`: generalized and standard Tikhonov
  variational uniqueness and null-space orthogonality.
- `blockRestrict`, `blockCard`, `sum_vecL2NormSq_blockRestrict`, `distributedTikhonovObj`:
  row-partitioned distributed Tikhonov objective.
- `genGammaPDF`, `genGammaPDF_pos`, `genGammaPDF_nonneg`, `setIntegral_genGammaPDF_Ioi`,
  `setIntegral_mul_genGammaPDF_Ioi`: generalized gamma density, normalization, and mean.
- `priorPenalty`, `mapObjective`, `reducedMapObjective`, `mapObjective_mulVec_eq_reduced`,
  `reducedMapObjective_singleton`, `reducedMapObjective_singleBlock`, `blockDiagMatrix`,
  `reducedMapObjective_blockDiag`: hierarchical MAP functional and special-case reductions.

## Source correspondence

- `Napoli_2024_Article_4.tex`, Section 1 (`Eq. (1)`,
  `Eq. (4)`) and Section 2 (`Eq. (5)`, `Eq. (6)`,
  `Eq. (7)`, `Eq. (8)`).

## Formalization Notes

- In `Eq. (5)` (line 249), the summation index is printed as `\sum_{\ell=1}^k` with
  summands `\|z_j\|^2 / \theta_j` where `L` is the number of partition blocks
  (`\ell = 1, \dots, L`).
- In `Eq. (8)` (lines 267–273), the text defines `L = diag(\Gamma_1, \dots, \Gamma_k)` while
  writing `\|\Gamma_\ell^{1/2} x^{(\ell)}\|^2 / \theta_\ell` in the objective;
  `reducedMapObjective_blockDiag` yields `\|\Gamma_\ell x^{(\ell)}\|_2^2 / \theta_\ell` for
  `M = blockDiagMatrix \Gamma`, matching `L = diag(\Gamma_\ell)` and recovering `Eq. (8)` upon
  substituting `\Gamma_\ell^{1/2}`.
-/

public section

open Filter MeasureTheory PaperLib Real Set
open scoped Matrix

namespace Papers.arxiv_2404_05956

/-! ### 1. Standard and Generalized Tikhonov Regularization (Section 1) -/

section SectionOneTikhonov

variable {m k n : Type*} [Fintype m] [Fintype n]

/-- Generalized Tikhonov objective `‖A x - b‖₂² + α ‖L x‖₂²` from Section 1. -/
@[expose] noncomputable def tikhonovGenObj [Fintype k] (A : Matrix m n ℝ) (b : m → ℝ)
    (L : Matrix k n ℝ) (α : ℝ) (x : n → ℝ) : ℝ :=
  Matrix.vecL2NormSq (A *ᵥ x - b) + α * Matrix.vecL2NormSq (L *ᵥ x)

/-- Definitional expansion of `tikhonovGenObj`. -/
theorem tikhonovGenObj_def [Fintype k] (A : Matrix m n ℝ) (b : m → ℝ) (L : Matrix k n ℝ) (α : ℝ)
    (x : n → ℝ) :
    tikhonovGenObj A b L α x =
      Matrix.vecL2NormSq (A *ᵥ x - b) + α * Matrix.vecL2NormSq (L *ᵥ x) := rfl

/-- Bridge between `tikhonovGenObj` and `Matrix.genTikhonovObj` from
`PaperLib.Analysis.InnerProductSpace.GeneralTikhonov`. -/
theorem tikhonovGenObj_eq_two_mul_genTikhonovObj [Fintype k] (A : Matrix m n ℝ) (b : m → ℝ)
    (L : Matrix k n ℝ) {α : ℝ} (hα : α ≠ 0) (x : n → ℝ) :
    tikhonovGenObj A b L α x = 2 * α * Matrix.genTikhonovObj A L b 0 α⁻¹ x := by
  rw [tikhonovGenObj_def, Matrix.genTikhonovObj_def, sub_zero]
  field_simp [hα]

/-- Existence and uniqueness of the generalized Tikhonov minimizer `x_{L,α}` when `α > 0` and
`ker(A) ∩ ker(L) = {0}` (`Matrix.HasJointTrivialKernel A L`). -/
theorem existsUnique_isMinOn_tikhonovGenObj [Finite k] (A : Matrix m n ℝ) (b : m → ℝ)
    (L : Matrix k n ℝ) {α : ℝ} (hα : 0 < α) (hker : Matrix.HasJointTrivialKernel A L) :
    let _ : Fintype k := Fintype.ofFinite k
    ∃! x : n → ℝ, IsMinOn (tikhonovGenObj A b L α) Set.univ x := by
  let _ : Fintype k := Fintype.ofFinite k
  have hα_ne : α ≠ 0 := hα.ne'
  have hiff : ∀ x : n → ℝ,
      IsMinOn (tikhonovGenObj A b L α) Set.univ x ↔
        IsMinOn (Matrix.genTikhonovObj A L b 0 α⁻¹) Set.univ x := by
    intro x
    simp only [isMinOn_univ_iff, tikhonovGenObj_eq_two_mul_genTikhonovObj A b L hα_ne]
    constructor
    · intro h y
      exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * α)).mp (h y)
    · intro h y
      exact mul_le_mul_of_nonneg_left (h y) (by positivity)
  obtain ⟨xStar, hxStar, huniq⟩ :=
    Matrix.existsUnique_isMinOn_genTikhonovObj (b := b) (v := 0) hker (inv_pos.mpr hα)
  exact ⟨xStar, (hiff xStar).mpr hxStar, fun y hy ↦ huniq y ((hiff y).mp hy)⟩

/-- In standard Tikhonov regularization (`L = 1`, `α > 0`), any minimizer `x_α` is orthogonal to
the null space `ker(A)`. -/
theorem dotProduct_tikhonovStdSol_eq_zero_of_mulVec_eq_zero [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) {α : ℝ} (hα : 0 < α) {x v : n → ℝ}
    (hx : IsMinOn (tikhonovGenObj A b (1 : Matrix n n ℝ) α) Set.univ x)
    (hv : A *ᵥ v = 0) :
    dotProduct x v = 0 := by
  have hα_ne : α ≠ 0 := hα.ne'
  have hx' : IsMinOn (Matrix.genTikhonovObj A (1 : Matrix n n ℝ) b 0 α⁻¹) Set.univ x := by
    simp only [isMinOn_univ_iff, tikhonovGenObj_eq_two_mul_genTikhonovObj A b 1 hα_ne] at hx ⊢
    intro y
    exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * α)).mp (hx y)
  have hnorm : Matrix.genTikhonovNormal A (1 : Matrix n n ℝ) α⁻¹ *ᵥ x =
      Matrix.genTikhonovRHS A (1 : Matrix n n ℝ) b 0 α⁻¹ :=
    (Matrix.isMinOn_genTikhonovObj_iff_normal_eq A (1 : Matrix n n ℝ) b 0
      (inv_nonneg.mpr hα.le) x).mp hx'
  rw [Matrix.genTikhonovNormal_def, Matrix.genTikhonovRHS_def, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mulVec_zero, add_zero, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hnorm
  have hdot : dotProduct (α⁻¹ • ((Aᵀ * A) *ᵥ x) + x) v =
      dotProduct (α⁻¹ • (Aᵀ *ᵥ b)) v := congrArg (fun u ↦ dotProduct u v) hnorm
  have htrans : ∀ w : m → ℝ, dotProduct (Aᵀ *ᵥ w) v = 0 := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hvi : ∑ j : n, A i j * v j = 0 := congrFun hv i
    calc
      ∑ j : n, A i j * w i * v j = w i * ∑ j : n, A i j * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hvi, mul_zero]
  have hAv : dotProduct ((Aᵀ * A) *ᵥ x) v = 0 := by
    rw [← Matrix.mulVec_mulVec]
    exact htrans (A *ᵥ x)
  have hbv : dotProduct (Aᵀ *ᵥ b) v = 0 := htrans b
  rw [add_dotProduct, smul_dotProduct, hAv, smul_eq_mul, mul_zero, zero_add,
    smul_dotProduct, hbv, smul_eq_mul, mul_zero] at hdot
  exact hdot

end SectionOneTikhonov

/-! ### 2. Row-Partitioned Distributed Tikhonov Objective (Sections 1 & 2) -/

section DistributedPartitionBase

variable {k L : Type*}

/-- Restriction of a vector `z : k → ℝ` to the `ℓ`-th partition block `{i : k | p i = ℓ}`. -/
@[expose]
def blockRestrict (p : k → L) (ℓ : L) (z : k → ℝ) : {i : k // p i = ℓ} → ℝ :=
  fun i ↦ z i.1

/-- Definitional expansion of `blockRestrict`. -/
theorem blockRestrict_def (p : k → L) (ℓ : L) (z : k → ℝ) :
    blockRestrict p ℓ z = fun i : {i : k // p i = ℓ} ↦ z i.1 := rfl

@[simp, grind =] theorem blockRestrict_apply (p : k → L) (ℓ : L) (z : k → ℝ)
    (i : {i : k // p i = ℓ}) :
    blockRestrict p ℓ z i = z i.1 := rfl

/-- Cardinality `k_ℓ = #I_ℓ` of the `ℓ`-th partition block `{i : k | p i = ℓ}`. -/
@[expose]
def blockCard [Fintype k] [DecidableEq L] (p : k → L) (ℓ : L) : ℕ :=
  Fintype.card {i : k // p i = ℓ}

/-- Definitional expansion of `blockCard`. -/
theorem blockCard_def [Fintype k] [DecidableEq L] (p : k → L) (ℓ : L) :
    blockCard p ℓ = Fintype.card {i : k // p i = ℓ} := rfl

/-- Block-diagonal matrix with heterogeneous block dimensions `d : L → Type*`. -/
@[expose]
def blockDiagMatrix [DecidableEq L] {d : L → Type*} (Γ : ∀ ℓ : L, Matrix (d ℓ) (d ℓ) ℝ) :
    Matrix (Σ ℓ : L, d ℓ) (Σ ℓ : L, d ℓ) ℝ :=
  Matrix.of fun ⟨ℓ, i⟩ ⟨ℓ', j⟩ ↦ if h : ℓ = ℓ' then Γ ℓ i (h ▸ j) else 0

/-- Definitional expansion of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def [DecidableEq L] {d : L → Type*} (Γ : ∀ ℓ : L, Matrix (d ℓ) (d ℓ) ℝ) :
    blockDiagMatrix Γ =
      Matrix.of fun ⟨ℓ, i⟩ ⟨ℓ', j⟩ ↦ if h : ℓ = ℓ' then Γ ℓ i (h ▸ j) else 0 := rfl

end DistributedPartitionBase

section DistributedPartitionFintype

variable {k L n : Type*} [Fintype k] [Fintype L] [DecidableEq L]

/-- The block cardinalities sum to the total dimension `k_1 + … + k_L = k`. -/
theorem sum_blockCard (p : k → L) :
    ∑ ℓ : L, blockCard p ℓ = Fintype.card k := by
  simp only [blockCard_def]
  exact Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv p))

/-- Pythagorean decomposition of squared Euclidean norm across partition blocks:
`∑ ℓ, ‖z_ℓ‖₂² = ‖z‖₂²`. -/
theorem sum_vecL2NormSq_blockRestrict (p : k → L) (z : k → ℝ) :
    ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ z) = Matrix.vecL2NormSq z := by
  simp only [Matrix.vecL2NormSq_def, blockRestrict_apply]
  have hfib : (∑ ℓ : L, ∑ i : {i : k // p i = ℓ}, (z i.1) ^ 2) =
      ∑ s : Σ ℓ : L, {i : k // p i = ℓ}, (z s.2.1) ^ 2 :=
    (Fintype.sum_sigma fun s : Σ ℓ : L, {i : k // p i = ℓ} ↦ (z s.2.1) ^ 2).symm
  rw [hfib]
  exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv p) _ (fun i ↦ (z i) ^ 2) fun _ ↦ rfl

/-- Distributed Tikhonov objective (`Eq. (4)`) with row partition `p : k → L` and
block variance parameters `θ : L → ℝ`. -/
@[expose]
noncomputable def distributedTikhonovObj {m : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) (x : n → ℝ) : ℝ :=
  Matrix.vecL2NormSq (A *ᵥ x - b) +
    ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ (M *ᵥ x)) / θ ℓ

/-- Definitional expansion of `distributedTikhonovObj`. -/
theorem distributedTikhonovObj_def {m : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (M : Matrix k n ℝ) (p : k → L) (θ : L → ℝ) (x : n → ℝ) :
    distributedTikhonovObj A b M p θ x =
      Matrix.vecL2NormSq (A *ᵥ x - b) +
        ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ (M *ᵥ x)) / θ ℓ := rfl

end DistributedPartitionFintype

/-! ### 3. Generalized Gamma Hyperprior Density, Normalization, and Mean (Section 2) -/

section GeneralizedGamma

/-- Generalized gamma probability density function on `(0, ∞)` with shape `β > 0`, scale `ϑ > 0`,
and exponent `r ≠ 0`: `π(θ) = |r| / (Γ(β) * ϑ) * (θ / ϑ) ^ (r * β - 1) * exp (-(θ / ϑ) ^ r)`. -/
@[expose]
noncomputable def genGammaPDF (β ϑ r θ : ℝ) : ℝ :=
  if 0 < θ then
    |r| / (Real.Gamma β * ϑ) * (θ / ϑ) ^ (r * β - 1) * Real.exp (-((θ / ϑ) ^ r))
  else 0

/-- Definitional expansion of `genGammaPDF`. -/
theorem genGammaPDF_def (β ϑ r θ : ℝ) :
    genGammaPDF β ϑ r θ =
      if 0 < θ then
        |r| / (Real.Gamma β * ϑ) * (θ / ϑ) ^ (r * β - 1) * Real.exp (-((θ / ϑ) ^ r))
      else 0 := rfl

@[simp, grind =] theorem genGammaPDF_of_pos {β ϑ r θ : ℝ} (hθ : 0 < θ) :
    genGammaPDF β ϑ r θ =
      |r| / (Real.Gamma β * ϑ) * (θ / ϑ) ^ (r * β - 1) * Real.exp (-((θ / ϑ) ^ r)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hθ h

@[simp, grind =] theorem genGammaPDF_of_nonpos {β ϑ r θ : ℝ} (hθ : θ ≤ 0) :
    genGammaPDF β ϑ r θ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hθ.not_gt

/-- Strict positivity of `genGammaPDF` on `(0, ∞)` for `β > 0`, `ϑ > 0`, and `r ≠ 0`. -/
theorem genGammaPDF_pos {β ϑ r θ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (hr : r ≠ 0) (hθ : 0 < θ) :
    0 < genGammaPDF β ϑ r θ := by
  rw [genGammaPDF_of_pos hθ]
  have hΓ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hr_abs : 0 < |r| := abs_pos.mpr hr
  positivity

/-- Nonnegativity of `genGammaPDF` everywhere on `ℝ` for `β > 0`, `ϑ > 0`, and `r ≠ 0`. -/
theorem genGammaPDF_nonneg {β ϑ r : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (hr : r ≠ 0) (θ : ℝ) :
    0 ≤ genGammaPDF β ϑ r θ := by
  by_cases hθ : 0 < θ
  · exact (genGammaPDF_pos hβ hϑ hr hθ).le
  · rw [genGammaPDF_of_nonpos (not_lt.mp hθ)]

private lemma integral_rpow_mul_exp_neg_rpow_of_neg {r q : ℝ} (hr : r < 0) (hq : q < -1) :
    ∫ u in Ioi (0 : ℝ), u ^ q * Real.exp (-u ^ r) = (1 / |r|) * Real.Gamma ((q + 1) / r) := by
  have hp : 0 < -r := neg_pos.mpr hr
  have h1 : ∫ u in Ioi (0 : ℝ), u ^ q * Real.exp (-u ^ r) =
      ∫ u in Ioi (0 : ℝ), (|-1| * u ^ ((-1 : ℝ) - 1)) •
        ((u ^ (-1 : ℝ)) ^ q * Real.exp (-((u ^ (-1 : ℝ)) ^ r))) := by
    rw [← integral_comp_rpow_Ioi
      (fun u : ℝ ↦ u ^ q * Real.exp (-u ^ r)) (by norm_num : (-1 : ℝ) ≠ 0)]
  have h2 : ∫ u in Ioi (0 : ℝ), (|-1| * u ^ ((-1 : ℝ) - 1)) •
      ((u ^ (-1 : ℝ)) ^ q * Real.exp (-((u ^ (-1 : ℝ)) ^ r))) =
      ∫ u in Ioi (0 : ℝ), u ^ (-q - 2) * Real.exp (-u ^ (-r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [mem_Ioi] at hu
    rw [abs_neg, abs_one, one_mul, smul_eq_mul, ← rpow_mul hu.le, ← rpow_mul hu.le,
      neg_one_mul, neg_one_mul, ← mul_assoc, ← rpow_add hu]
    congr 2
    ring
  rw [h1, h2, integral_rpow_mul_exp_neg_rpow hp (by linarith), abs_of_neg hr]
  congr 2
  field_simp [hr.ne]
  ring

/-- Unit normalization of the generalized gamma density on `(0, ∞)` for all `β > 0`, `ϑ > 0`, and
`r ≠ 0`. -/
theorem setIntegral_genGammaPDF_Ioi {β ϑ r : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (hr : r ≠ 0) :
    ∫ θ in Ioi (0 : ℝ), genGammaPDF β ϑ r θ = 1 := by
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hscale : ∫ θ in Ioi (0 : ℝ), genGammaPDF β ϑ r θ =
      (|r| / Real.Gamma β) * ∫ u in Ioi (0 : ℝ), u ^ (r * β - 1) * Real.exp (-u ^ r) := by
    have hcongr : ∫ θ in Ioi (0 : ℝ), genGammaPDF β ϑ r θ =
        ∫ θ in Ioi (0 : ℝ), (|r| / (Real.Gamma β * ϑ)) *
          ((ϑ⁻¹ * θ) ^ (r * β - 1) * Real.exp (-((ϑ⁻¹ * θ) ^ r))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
      rw [mem_Ioi] at hθ
      rw [genGammaPDF_of_pos hθ, div_eq_inv_mul]
      ring_nf
    rw [hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (r * β - 1) * Real.exp (-u ^ r)) 0
        (inv_pos.mpr hϑ),
      mul_zero, smul_eq_mul]
    have hcoeff : (|r| / (Real.Gamma β * ϑ)) * ϑ⁻¹⁻¹ = |r| / Real.Gamma β := by
      rw [inv_inv]
      field_simp [hΓ, hϑ.ne']
    rw [← mul_assoc, hcoeff]
  rw [hscale]
  have harg : (r * β - 1 + 1) / r = β := by
    field_simp [hr]
    ring
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hq : r * β - 1 < -1 := by nlinarith
    rw [integral_rpow_mul_exp_neg_rpow_of_neg hr_neg hq, harg, abs_of_neg hr_neg]
    field_simp [hΓ, hr_neg.ne]
  · have hq : -1 < r * β - 1 := by nlinarith
    rw [integral_rpow_mul_exp_neg_rpow hr_pos hq, harg, abs_of_pos hr_pos]
    field_simp [hΓ, hr_pos.ne]

/-- Marginal expectation `∫ θ in Ioi 0, θ * genGammaPDF β ϑ r θ = ϑ * Γ(β + 1 / r) / Γ(β)`
used in the hybrid compatibility condition (`Eq. (13)`) and SNR calculation
(`Eq. (23)`). -/
theorem setIntegral_mul_genGammaPDF_Ioi {β ϑ r : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (hr : r ≠ 0)
    (hβr : 0 < β + 1 / r) :
    ∫ θ in Ioi (0 : ℝ), θ * genGammaPDF β ϑ r θ =
      ϑ * Real.Gamma (β + 1 / r) / Real.Gamma β := by
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hscale : ∫ θ in Ioi (0 : ℝ), θ * genGammaPDF β ϑ r θ =
      (ϑ * |r| / Real.Gamma β) * ∫ u in Ioi (0 : ℝ), u ^ (r * β) * Real.exp (-u ^ r) := by
    have hcongr : ∫ θ in Ioi (0 : ℝ), θ * genGammaPDF β ϑ r θ =
        ∫ θ in Ioi (0 : ℝ), (|r| / Real.Gamma β) *
          ((ϑ⁻¹ * θ) ^ (r * β) * Real.exp (-((ϑ⁻¹ * θ) ^ r))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
      rw [mem_Ioi] at hθ
      rw [genGammaPDF_of_pos hθ]
      have hpos : 0 < ϑ⁻¹ * θ := by positivity
      have hrpow : (ϑ⁻¹ * θ) ^ (r * β) = (ϑ⁻¹ * θ) ^ (r * β - 1) * (ϑ⁻¹ * θ) := by
        rw [← rpow_add_one hpos.ne', sub_add_cancel]
      rw [div_eq_inv_mul, hrpow]
      ring_nf
    rw [hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (r * β) * Real.exp (-u ^ r)) 0
        (inv_pos.mpr hϑ),
      mul_zero, smul_eq_mul]
    have hcoeff : (|r| / Real.Gamma β) * ϑ⁻¹⁻¹ = ϑ * |r| / Real.Gamma β := by
      rw [inv_inv]
      field_simp [hΓ, hϑ.ne']
    rw [← mul_assoc, hcoeff]
  rw [hscale]
  have harg : (r * β + 1) / r = β + 1 / r := by
    field_simp [hr]
  rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hq : r * β < -1 := by
      have : r * (β + 1 / r) < 0 := mul_neg_of_neg_of_pos hr_neg hβr
      have hr1 : r * (1 / r) = 1 := mul_one_div_cancel hr_neg.ne
      linarith [show r * (β + 1 / r) = r * β + r * (1 / r) by ring]
    rw [integral_rpow_mul_exp_neg_rpow_of_neg hr_neg hq, harg, abs_of_neg hr_neg]
    field_simp [hΓ, hr_neg.ne]
  · have hq : -1 < r * β := by nlinarith
    rw [integral_rpow_mul_exp_neg_rpow hr_pos hq, harg, abs_of_pos hr_pos]
    field_simp [hΓ, hr_pos.ne]

end GeneralizedGamma

/-! ### 4. Posterior MAP Functional, Whitening, and Special Cases (Section 2) -/

section PosteriorMAP

variable {m k L n : Type*} [Fintype m] [Fintype k] [Fintype L] [Fintype n] [DecidableEq L]

/-- Hyperprior log-barrier potential `Φ_r(θ, β, ϑ)` from Section 2 (`Eq. (5)`). -/
@[expose]
noncomputable def priorPenalty (p : k → L) (r : ℝ) (β ϑ θ : L → ℝ) : ℝ :=
  ∑ ℓ : L, ((θ ℓ / ϑ ℓ) ^ r -
    (r * β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2) * Real.log (θ ℓ / ϑ ℓ))

/-- Definitional expansion of `priorPenalty`. -/
theorem priorPenalty_def (p : k → L) (r : ℝ) (β ϑ θ : L → ℝ) :
    priorPenalty p r β ϑ θ =
      ∑ ℓ : L, ((θ ℓ / ϑ ℓ) ^ r -
        (r * β ℓ - ((blockCard p ℓ : ℝ) + 2) / 2) * Real.log (θ ℓ / ϑ ℓ)) := rfl

private lemma vecL2NormSq_sub_comm_local {J : Type*} [Fintype J] (u v : J → ℝ) :
    Matrix.vecL2NormSq (u - v) = Matrix.vecL2NormSq (v - u) := by
  simp only [Matrix.vecL2NormSq_def, Pi.sub_apply]
  exact Finset.sum_congr rfl fun j _ ↦ sub_sq (u j) (v j) ▸ (sub_sq (v j) (u j)).symm ▸ by ring

/-- Whitening equivalence: if `Σ⁻¹ = Sᵀ S`, the precision-weighted data misfit equals the
Euclidean misfit for the whitened operator `S * A` and whitened data `S *ᵥ b`. -/
theorem dotProduct_precision_sub_eq_vecL2NormSq_whitened {m' : Type*} [Fintype m']
    (S : Matrix m' m ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    dotProduct (b - A *ᵥ x) ((Sᵀ * S) *ᵥ (b - A *ᵥ x)) =
      Matrix.vecL2NormSq ((S * A) *ᵥ x - S *ᵥ b) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecL2NormSq_eq_dotProduct,
    Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, vecL2NormSq_sub_comm_local]

/-- Joint posterior MAP objective (`Eq. (5)`) on `(z, θ)`. -/
@[expose]
noncomputable def mapObjective (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ)
    (p : k → L) (r : ℝ) (β ϑ : L → ℝ) (z : k → ℝ) (θ : L → ℝ) : ℝ :=
  (1 / 2) * Matrix.vecL2NormSq (b - (A * M.pinv) *ᵥ z) +
    (1 / 2) * ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ z) / θ ℓ +
    priorPenalty p r β ϑ θ

/-- Definitional expansion of `mapObjective`. -/
theorem mapObjective_def (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ)
    (p : k → L) (r : ℝ) (β ϑ : L → ℝ) (z : k → ℝ) (θ : L → ℝ) :
    mapObjective A b M p r β ϑ z θ =
      (1 / 2) * Matrix.vecL2NormSq (b - (A * M.pinv) *ᵥ z) +
        (1 / 2) * ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ z) / θ ℓ +
        priorPenalty p r β ϑ θ := rfl

/-- Reduced `x`-space MAP objective `G(x, θ)` on `ℝ^n × (0, ∞)^L`. -/
@[expose]
noncomputable def reducedMapObjective (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ)
    (p : k → L) (r : ℝ) (β ϑ : L → ℝ) (x : n → ℝ) (θ : L → ℝ) : ℝ :=
  (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x) +
    (1 / 2) * ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ (M *ᵥ x)) / θ ℓ +
    priorPenalty p r β ϑ θ

/-- Definitional expansion of `reducedMapObjective`. -/
theorem reducedMapObjective_def (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ)
    (p : k → L) (r : ℝ) (β ϑ : L → ℝ) (x : n → ℝ) (θ : L → ℝ) :
    reducedMapObjective A b M p r β ϑ x θ =
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x) +
        (1 / 2) * ∑ ℓ : L, Matrix.vecL2NormSq (blockRestrict p ℓ (M *ᵥ x)) / θ ℓ +
        priorPenalty p r β ϑ θ := rfl

/-- When `M` has full column rank (`Function.Injective M.mulVec`), `M.pinv * M = 1`, so
evaluating `mapObjective` at `z = M *ᵥ x` equals `reducedMapObjective A b M p r β ϑ x θ`. -/
theorem mapObjective_mulVec_eq_reduced (A : Matrix m n ℝ) (b : m → ℝ)
    {M : Matrix k n ℝ} (hM : Function.Injective M.mulVec) (p : k → L) (r : ℝ) (β ϑ : L → ℝ)
    (x : n → ℝ) (θ : L → ℝ) :
    mapObjective A b M p r β ϑ (M *ᵥ x) θ = reducedMapObjective A b M p r β ϑ x θ := by
  classical
  have hdet : IsUnit (Mᵀ * M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM)
  have hpinv : M.pinv * M = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hM, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  rw [mapObjective_def, reducedMapObjective_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hpinv, Matrix.mul_one]

/-- Special Case 1 (`Eq. (6)`): singleton partition `p = id` (`I_ℓ = {ℓ}`) yields
component-wise weighted penalty `∑ ℓ, ((M *ᵥ x) ℓ) ^ 2 / θ ℓ`. -/
theorem reducedMapObjective_singleton [DecidableEq k] (A : Matrix m n ℝ) (b : m → ℝ)
    (M : Matrix k n ℝ) (r : ℝ) (β ϑ θ : k → ℝ) (x : n → ℝ) :
    reducedMapObjective A b M (id : k → k) r β ϑ x θ =
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x) +
        (1 / 2) * ∑ ℓ : k, ((M *ᵥ x) ℓ) ^ 2 / θ ℓ +
        priorPenalty (id : k → k) r β ϑ θ := by
  dsimp only [reducedMapObjective]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ ?_)) rfl
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.vecL2NormSq_def]
  have hsum : (∑ i : {i : k // (id : k → k) i = ℓ},
      (blockRestrict (id : k → k) ℓ (M *ᵥ x) i) ^ 2) = ((M *ᵥ x) ℓ) ^ 2 :=
    Finset.sum_eq_single (⟨ℓ, rfl⟩ : {i : k // (id : k → k) i = ℓ})
      (fun i _ hne ↦ absurd (Subtype.ext i.2) hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]

/-- Special Case 2 (`Eq. (7)`): trivial single-block partition `p = fun _ ↦ ()` yields
standard generalized Tikhonov regularization with parameter `α = 1 / θ ()`. -/
theorem reducedMapObjective_singleBlock (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix k n ℝ)
    (r : ℝ) (β ϑ θ : Unit → ℝ) (x : n → ℝ) :
    reducedMapObjective A b M (fun _ : k ↦ ()) r β ϑ x θ =
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x) +
        (1 / 2) * (Matrix.vecL2NormSq (M *ᵥ x) / θ ()) +
        priorPenalty (fun _ : k ↦ ()) r β ϑ θ := by
  dsimp only [reducedMapObjective]
  have hsum : (∑ ℓ : Unit,
      Matrix.vecL2NormSq (blockRestrict (fun _ : k ↦ ()) ℓ (M *ᵥ x)) / θ ℓ) =
      Matrix.vecL2NormSq (M *ᵥ x) / θ () := by
    rw [Fintype.sum_unique]
    have hnorm : Matrix.vecL2NormSq (blockRestrict (fun _ : k ↦ ()) () (M *ᵥ x)) =
        Matrix.vecL2NormSq (M *ᵥ x) := by
      have hpart := sum_vecL2NormSq_blockRestrict (fun _ : k ↦ ()) (M *ᵥ x)
      rwa [Fintype.sum_unique] at hpart
    rw [hnorm]
  rw [hsum]

/-- Special Case 3 (`Eq. (8)`): for a block-diagonal operator `M = blockDiagMatrix Γ`
indexed by `Σ ℓ : L, d ℓ` with block-coordinate partition `Sigma.fst`, the block penalty reduces
to `∑ ℓ, ‖Γ ℓ *ᵥ (fun j ↦ x ⟨ℓ, j⟩)‖₂² / θ ℓ`. -/
theorem reducedMapObjective_blockDiag {d : L → Type*} [∀ ℓ, Fintype (d ℓ)]
    (A : Matrix m (Σ ℓ : L, d ℓ) ℝ) (b : m → ℝ) (Γ : ∀ ℓ : L, Matrix (d ℓ) (d ℓ) ℝ)
    (r : ℝ) (β ϑ θ : L → ℝ) (x : (Σ ℓ : L, d ℓ) → ℝ) :
    reducedMapObjective A b (blockDiagMatrix Γ)
        (Sigma.fst : (Σ ℓ : L, d ℓ) → L) r β ϑ x θ =
      (1 / 2) * Matrix.vecL2NormSq (b - A *ᵥ x) +
        (1 / 2) * ∑ ℓ : L, Matrix.vecL2NormSq (Γ ℓ *ᵥ fun j ↦ x ⟨ℓ, j⟩) / θ ℓ +
        priorPenalty (Sigma.fst : (Σ ℓ : L, d ℓ) → L) r β ϑ θ := by
  dsimp only [reducedMapObjective]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ ?_)) rfl
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1
  let e : d ℓ ≃ {s : Σ ℓ' : L, d ℓ' // s.1 = ℓ} :=
    { toFun := fun j ↦ ⟨⟨ℓ, j⟩, rfl⟩
      invFun := fun s ↦ s.2 ▸ s.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨ℓ', j⟩, h⟩ ↦ by subst h; rfl }
  simp only [Matrix.vecL2NormSq_def]
  refine (Fintype.sum_equiv e (fun j ↦ ((Γ ℓ *ᵥ fun j' ↦ x ⟨ℓ, j'⟩) j) ^ 2)
    (fun s ↦ (blockRestrict Sigma.fst ℓ (blockDiagMatrix Γ *ᵥ x) s) ^ 2) fun j ↦ ?_).symm
  congr 1
  simp only [e, Equiv.coe_fn_mk, blockRestrict_apply, Matrix.mulVec, dotProduct, blockDiagMatrix,
    Matrix.of_apply]
  rw [Fintype.sum_sigma]
  have hzero : ∀ ℓ' : L, ℓ' ≠ ℓ →
      ∑ j' : d ℓ', (if h : ℓ = ℓ' then Γ ℓ j (h ▸ j') else 0) * x ⟨ℓ', j'⟩ = 0 := by
    intro ℓ' hne
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    simp [Ne.symm hne]
  rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne ↦ hzero ℓ' hne)
    (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
  simp

end PosteriorMAP

end Papers.arxiv_2404_05956
