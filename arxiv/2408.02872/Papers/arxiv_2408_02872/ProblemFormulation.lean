module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Rate-Matching Problem Formulations and Rayleigh-Quotient Reformulation

Formalization of Section II-C (Problem Formulation $\mathscr{P}_1$ and Remark 1 comparing
rate-matching feasibility with QoS-constrained sum-rate maximization) and the first half of
Section III-A (block-diagonal Hermitian positive-definite matrices $\mathbf{A}_k^{\sf c}$,
$\mathbf{B}_k^{\sf c}$, $\mathbf{A}_k^{\sf p}$, $\mathbf{B}_k^{\sf p}$ and Rayleigh-quotient
reformulations $\mathscr{P}_2$ and $\mathscr{P}_3$) of Jaehyup Seong, Juha Park, Dong-Hyun Jung,
Jeonghun Park, and Wonjae Shin, *Rate-Splitting for Joint Unicast and Multicast Transmission in
LEO Satellite Networks with Non-Uniform Traffic Demand* (`arXiv:2408.02872v1`).

## Main declarations

* **Stacked precoding vector representation**:
  * `Papers.arxiv_2408_02872.noumStackPrecoder`,
    `Papers.arxiv_2408_02872.noumUnstackCommon`,
    `Papers.arxiv_2408_02872.noumUnstackPrivate`,
    `Papers.arxiv_2408_02872.sum_norm_sq_noumStackPrecoder`.
* **Problem $\mathscr{P}_1$ and feasibility comparison (Section II-C)**:
  * `Papers.arxiv_2408_02872.noumCommonRateBar`,
    `Papers.arxiv_2408_02872.noumPrivateRateBar`,
    `Papers.arxiv_2408_02872.noumP1Objective`,
    `Papers.arxiv_2408_02872.IsNoumP1Feasible`,
    `Papers.arxiv_2408_02872.exists_isNoumP1Feasible`.
  * `Papers.arxiv_2408_02872.IsNoumQosFeasible`,
    `Papers.arxiv_2408_02872.not_isNoumQosFeasible_of_gt_commonRateBar`,
    `Papers.arxiv_2408_02872.not_isNoumQosFeasible_of_zero_channel`.
* **Block-diagonal positive-definite matrices and Rayleigh-quotient reformulations
  ($\mathscr{P}_2, \mathscr{P}_3$, Section III-A)**:
  * `Papers.arxiv_2408_02872.noumMatrixAc`, `Papers.arxiv_2408_02872.noumMatrixBc`,
    `Papers.arxiv_2408_02872.noumMatrixAp`, `Papers.arxiv_2408_02872.noumMatrixBp`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixAc`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixBc`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixAp`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixBp`.
  * `Papers.arxiv_2408_02872.noumQuadForm`,
    `Papers.arxiv_2408_02872.noumRayleighCommonRate`,
    `Papers.arxiv_2408_02872.noumRayleighPrivateRate`,
    `Papers.arxiv_2408_02872.noumRayleighObjective`,
    `Papers.arxiv_2408_02872.IsNoumP2Feasible`,
    `Papers.arxiv_2408_02872.IsNoumP3Feasible`,
    `Papers.arxiv_2408_02872.isNoumP2Feasible_noumStackPrecoder_iff`,
    `Papers.arxiv_2408_02872.IsNoumP3Feasible.exists_isNoumP2Feasible`.

## Source correspondence

In `arXiv.tex` (Section II-C and Section III-A, lines 779–938):
* ,  (Eqs. (17)–(18)): `noumCommonRateBar`, `noumPrivateRateBar`.
* , , ,  (Eqs. (19)–(20c)):
  `noumP1Objective`, `IsNoumP1Feasible`.
* Section II-C Remark 1 (lines 816–820): `exists_isNoumP1Feasible`, `IsNoumQosFeasible`,
  `not_isNoumQosFeasible_of_gt_commonRateBar`, `not_isNoumQosFeasible_of_zero_channel`.
* , , , , , ,
   (Eqs. (21)–(31)): `noumMatrixAc`, `noumMatrixBc`, `noumMatrixAp`, `noumMatrixBp`,
  `posDef_noumMatrixAc`, `posDef_noumMatrixBc`, `posDef_noumMatrixAp`, `posDef_noumMatrixBp`,
  `noumQuadForm_noumMatrixAc`, `noumQuadForm_noumMatrixBc`, `noumQuadForm_noumMatrixAp`,
  `noumQuadForm_noumMatrixBp`, `noumRayleighCommonRate`, `noumRayleighPrivateRate`,
  `noumRayleighCommonRate_eq_noumCommonRateBar`, `noumRayleighPrivateRate_eq_noumPrivateRateBar`.
* , –, ,
  – (Eqs. (32a)–(33b)): `IsNoumP2Feasible`, `IsNoumP3Feasible`,
  `noumRayleighCommonRate_smul`, `noumRayleighPrivateRate_smul`,
  `isNoumP2Feasible_noumStackPrecoder_iff`, `IsNoumP2Feasible.isNoumP3Feasible`,
  `IsNoumP3Feasible.exists_isNoumP2Feasible`.

## Formalization Notes

In `arXiv:2408.02872v1` equation (22) (, line 842), the intermediate display line
omits $j \neq k$ in the denominator sum (making the fraction equal to $1$ and its binary logarithm
equal to $0$), before line 844 restores the intended interference-plus-noise denominator
$\sum_{j=1, j \neq k}^K \mathbf{f}_j^{\sf H}(\gamma_k \mathbf{a}_k \mathbf{a}_k^{\sf H})\mathbf{f}_j
+ \frac{\sigma_n^2}{P}$. See `noumPrivateRateBar_ne_unfiltered_ratio` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators ComplexOrder

/-! ### Stacked Precoding Vector Representation -/

section StackPrecoder

variable {K Nt : ℕ}

/-- Stacks the common precoding vector $\mathbf{f}_{\sf c} \in \mathbb{C}^{N_{\sf t}}$ (at block
`0 : Fin (K + 1)`) and the $K$ private precoding vectors
$\mathbf{f}_1, \dots, \mathbf{f}_K \in \mathbb{C}^{N_{\sf t}}$ (at block `j.succ`) into
$\bar{\mathbf{f}} = [\mathbf{f}_{\sf c}^{\sf T}, \mathbf{f}_1^{\sf T}, \dots,
\mathbf{f}_K^{\sf T}]^{\sf T}$ indexed by `Fin (K + 1) × Fin Nt`. -/
def noumStackPrecoder (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) :
    Fin (K + 1) × Fin Nt → ℂ :=
  fun p ↦ Fin.cases fc f p.1 p.2

theorem noumStackPrecoder_def (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) :
    noumStackPrecoder fc f = fun p ↦ Fin.cases fc f p.1 p.2 := by rfl

@[simp, grind =]
theorem noumStackPrecoder_apply (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ)
    (p : Fin (K + 1) × Fin Nt) :
    noumStackPrecoder fc f p = Fin.cases fc f p.1 p.2 := by rfl

@[grind =]
theorem noumStackPrecoder_zero (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (i : Fin Nt) :
    noumStackPrecoder fc f (0, i) = fc i := by rfl

@[grind =]
theorem noumStackPrecoder_succ (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ)
    (j : Fin K) (i : Fin Nt) :
    noumStackPrecoder fc f (j.succ, i) = f j i := by simp [noumStackPrecoder]

@[simp]
theorem noumStackPrecoder_zero_zero :
    noumStackPrecoder (0 : Fin Nt → ℂ) (0 : Fin K → Fin Nt → ℂ) = 0 := by
  ext ⟨m, i⟩
  exact Fin.cases rfl (fun _ ↦ rfl) m

/-- Extracts the common precoding block $\mathbf{f}_{\sf c} \in \mathbb{C}^{N_{\sf t}}$ (block `0`)
from a stacked precoding vector $\bar{\mathbf{f}}$. -/
def noumUnstackCommon (fBar : Fin (K + 1) × Fin Nt → ℂ) : Fin Nt → ℂ :=
  fun i ↦ fBar (0, i)

theorem noumUnstackCommon_def (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    noumUnstackCommon fBar = fun i ↦ fBar (0, i) := by rfl

@[simp, grind =]
theorem noumUnstackCommon_apply (fBar : Fin (K + 1) × Fin Nt → ℂ) (i : Fin Nt) :
    noumUnstackCommon fBar i = fBar (0, i) := by rfl

/-- Extracts the $j$-th private precoding block $\mathbf{f}_j \in \mathbb{C}^{N_{\sf t}}$ (block
`j.succ`) from a stacked precoding vector $\bar{\mathbf{f}}$. -/
def noumUnstackPrivate (fBar : Fin (K + 1) × Fin Nt → ℂ) (j : Fin K) : Fin Nt → ℂ :=
  fun i ↦ fBar (j.succ, i)

theorem noumUnstackPrivate_def (fBar : Fin (K + 1) × Fin Nt → ℂ) (j : Fin K) :
    noumUnstackPrivate fBar j = fun i ↦ fBar (j.succ, i) := by rfl

@[simp, grind =]
theorem noumUnstackPrivate_apply (fBar : Fin (K + 1) × Fin Nt → ℂ) (j : Fin K) (i : Fin Nt) :
    noumUnstackPrivate fBar j i = fBar (j.succ, i) := by rfl

@[simp]
theorem noumUnstackCommon_noumStackPrecoder (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) :
    noumUnstackCommon (noumStackPrecoder fc f) = fc := by rfl

@[simp]
theorem noumUnstackPrivate_noumStackPrecoder (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) :
    noumUnstackPrivate (noumStackPrecoder fc f) = f := by
  ext j i; simp

@[simp]
theorem noumStackPrecoder_noumUnstack (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    noumStackPrecoder (noumUnstackCommon fBar) (noumUnstackPrivate fBar) = fBar := by
  ext ⟨m, i⟩
  exact Fin.cases rfl (fun j ↦ by simp) m

/-- The squared Euclidean norm of the stacked precoding vector decomposes as
$\|\bar{\mathbf{f}}\|^2 = \|\mathbf{f}_{\sf c}\|^2 + \sum_{j=1}^K \|\mathbf{f}_j\|^2$. -/
theorem sum_norm_sq_noumStackPrecoder (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) :
    (∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2) =
      (∑ i : Fin Nt, ‖fc i‖ ^ 2) + ∑ j : Fin K, ∑ i : Fin Nt, ‖f j i‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]; simp

/-- For any stacked vector $\bar{\mathbf{f}}$, its total squared norm equals the sum of the squared
norms of its common and private blocks. -/
theorem sum_norm_sq_eq_noumUnstack (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2) =
      (∑ i : Fin Nt, ‖noumUnstackCommon fBar i‖ ^ 2) +
        ∑ j : Fin K, ∑ i : Fin Nt, ‖noumUnstackPrivate fBar j i‖ ^ 2 := by
  conv_lhs => rw [← noumStackPrecoder_noumUnstack fBar]
  exact sum_norm_sq_noumStackPrecoder _ _

end StackPrecoder

/-! ### Problem $\mathscr{P}_1$ and Comparison with QoS-Constrained Formulations -/

section ProblemP1

variable {K Nt : ℕ}

/-- Jensen upper-bound common rate $\bar{R}_{{\sf c}, k}$ at user $k$
(Eq. (17), ). -/
noncomputable def noumCommonRateBar (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + γ k * ‖star (a k) ⬝ᵥ fc‖ ^ 2 /
    ((∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P))

theorem noumCommonRateBar_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumCommonRateBar a γ σnSq P fc f k =
      Real.logb 2 (1 + γ k * ‖star (a k) ⬝ᵥ fc‖ ^ 2 /
        ((∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P)) := by rfl

/-- Jensen upper-bound private rate $\bar{R}_{{\sf p}, k}$ at user $k$
(Eq. (18), ). -/
noncomputable def noumPrivateRateBar (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + γ k * ‖star (a k) ⬝ᵥ f k‖ ^ 2 /
    ((∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P))

theorem noumPrivateRateBar_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumPrivateRateBar a γ σnSq P f k =
      Real.logb 2 (1 + γ k * ‖star (a k) ⬝ᵥ f k‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P)) := by rfl

/-- Counterexample witnessing that the unfiltered first-line ratio in equation (22)
(, line 842), which omits $j \neq k$ in the denominator, collapses identically to
$\log_2(1) = 0$ and disagrees with $\bar{R}_{{\sf p}, k} > 0$ whenever user $k$ receives positive
private signal power. -/
theorem noumPrivateRateBar_ne_unfiltered_ratio :
    let a : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    let σnSq : ℝ := 1
    let P : ℝ := 1
    let f : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    noumPrivateRateBar a γ σnSq P f 0 ≠
      Real.logb 2 (((∑ j : Fin 1, γ 0 * ‖star (a 0) ⬝ᵥ f j‖ ^ 2) + σnSq / P) /
        ((∑ j : Fin 1, γ 0 * ‖star (a 0) ⬝ᵥ f j‖ ^ 2) + σnSq / P)) := by
  dsimp only
  rw [noumPrivateRateBar_def]
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    mul_one, Finset.erase_singleton, Finset.sum_empty, zero_add, div_one]
  norm_num

@[simp]
theorem noumCommonRateBar_zero_common (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumCommonRateBar a γ σnSq P 0 f k = 0 := by simp [noumCommonRateBar]

@[simp]
theorem noumPrivateRateBar_zero_private (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) :
    noumPrivateRateBar a γ σnSq P 0 k = 0 := by simp [noumPrivateRateBar]

@[simp]
theorem noumCommonRateBar_zero_channel (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumCommonRateBar (0 : Fin K → Fin Nt → ℂ) γ σnSq P fc f k = 0 := by
  simp [noumCommonRateBar]

@[simp]
theorem noumPrivateRateBar_zero_channel (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumPrivateRateBar (0 : Fin K → Fin Nt → ℂ) γ σnSq P f k = 0 := by
  simp [noumPrivateRateBar]

/-- The upper-bound common rate $\bar{R}_{{\sf c}, k}$ is non-negative when $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumCommonRateBar_nonneg (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    0 ≤ noumCommonRateBar a γ σnSq P fc f k := by
  unfold noumCommonRateBar
  apply Real.logb_nonneg (by norm_num)
  have hnum : 0 ≤ γ k * ‖star (a k) ⬝ᵥ fc‖ ^ 2 := by positivity
  have hden : 0 < (∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ by positivity) (div_pos hσ hP)
  linarith [div_nonneg hnum hden.le]

/-- The upper-bound private rate $\bar{R}_{{\sf p}, k}$ is non-negative when $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumPrivateRateBar_nonneg (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    0 ≤ noumPrivateRateBar a γ σnSq P f k := by
  unfold noumPrivateRateBar
  apply Real.logb_nonneg (by norm_num)
  have hnum : 0 ≤ γ k * ‖star (a k) ⬝ᵥ f k‖ ^ 2 := by positivity
  have hden : 0 < (∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ by positivity) (div_pos hσ hP)
  linarith [div_nonneg hnum hden.le]

/-- Rate-matching objective function of Problem $\mathscr{P}_1$ (Eq. (19)). -/
def noumP1Objective (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ) (rPriv : Fin K → ℝ)
    (c : Fin K → ℝ) (cMc : ℝ) : ℝ :=
  (∑ j : Fin K, (rTarget j - (c j + rPriv j)) ^ 2) + ηMc * (rTargetMc - cMc) ^ 2

theorem noumP1Objective_def (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ) (rPriv : Fin K → ℝ)
    (c : Fin K → ℝ) (cMc : ℝ) :
    noumP1Objective rTarget rTargetMc ηMc rPriv c cMc =
      (∑ j : Fin K, (rTarget j - (c j + rPriv j)) ^ 2) + ηMc * (rTargetMc - cMc) ^ 2 := by rfl

/-- The rate-matching objective of Problem $\mathscr{P}_1$ is non-negative whenever
$\eta_{\sf mc} \geq 0$. -/
theorem noumP1Objective_nonneg (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ) (rPriv : Fin K → ℝ)
    (c : Fin K → ℝ) (cMc : ℝ) (hη : 0 ≤ ηMc) :
    0 ≤ noumP1Objective rTarget rTargetMc ηMc rPriv c cMc := by
  unfold noumP1Objective
  have hsum : 0 ≤ ∑ j : Fin K, (rTarget j - (c j + rPriv j)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  positivity

/-- Feasibility predicate for Problem $\mathscr{P}_1$
(Eqs. (20a)–(20c), , , ,
). -/
def IsNoumP1Feasible (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) : Prop :=
  (∑ j : Fin K, c j) + cMc = (⨅ k : Fin K, noumCommonRateBar a γ σnSq P fc f k) ∧
    (∀ k : Fin K, 0 ≤ c k) ∧
    0 ≤ cMc ∧
    (∑ i : Fin Nt, ‖fc i‖ ^ 2) + (∑ j : Fin K, ∑ i : Fin Nt, ‖f j i‖ ^ 2) ≤ 1

@[simp, grind =]
theorem isNoumP1Feasible_iff (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) :
    IsNoumP1Feasible a γ σnSq P fc f c cMc ↔
      (∑ j : Fin K, c j) + cMc = (⨅ k : Fin K, noumCommonRateBar a γ σnSq P fc f k) ∧
        (∀ k : Fin K, 0 ≤ c k) ∧
        0 ≤ cMc ∧
        (∑ i : Fin Nt, ‖fc i‖ ^ 2) + (∑ j : Fin K, ∑ i : Fin Nt, ‖f j i‖ ^ 2) ≤ 1 := by rfl

/-- The all-zero configuration $(\mathbf{f}_{\sf c}, \mathbf{f}, \mathbf{c}, C_{\sf mc}) = 0$ is
always feasible for Problem $\mathscr{P}_1$ (Section II-C Remark 1, lines 816–820). -/
theorem isNoumP1Feasible_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) :
    IsNoumP1Feasible a γ σnSq P 0 0 0 0 :=
  ⟨by simp, fun _ ↦ le_rfl, le_rfl, by simp⟩

/-- Any power-feasible precoder pair $(\mathbf{f}_{\sf c}, \mathbf{f})$ admits a feasible
common-rate allocation for Problem $\mathscr{P}_1$ by setting $\mathbf{c} = 0$ and
$C_{\sf mc} = \min_{k \in \mathcal{K}} \bar{R}_{{\sf c}, k}$ when $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem isNoumP1Feasible_of_power_le_one (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (hpow : (∑ i : Fin Nt, ‖fc i‖ ^ 2) + (∑ j : Fin K, ∑ i : Fin Nt, ‖f j i‖ ^ 2) ≤ 1) :
    IsNoumP1Feasible a γ σnSq P fc f 0 (⨅ k : Fin K, noumCommonRateBar a γ σnSq P fc f k) := by
  refine ⟨by simp, fun _ ↦ le_rfl, ?_, hpow⟩
  rcases isEmpty_or_nonempty (Fin K) with hE | hNE
  · simp
  · exact Real.iInf_nonneg fun k ↦ noumCommonRateBar_nonneg a γ σnSq P fc f k (hγ k) hσ hP

/-- Problem $\mathscr{P}_1$ is unconditionally feasible for all system parameters and channel
realizations (Section II-C Remark 1, lines 816–820). -/
theorem exists_isNoumP1Feasible (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) :
    ∃ (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ),
      IsNoumP1Feasible a γ σnSq P fc f c cMc :=
  ⟨0, 0, 0, 0, isNoumP1Feasible_zero a γ σnSq P⟩

/-- Feasibility predicate for a QoS-constrained problem requiring the constraints of
$\mathscr{P}_1$ together with minimum unicast and multicast rate guarantees
$C_k + \bar{R}_{{\sf p}, k} \geq R_{{\sf target}, k}$ and $C_{\sf mc} \geq R_{\sf target, mc}$
(Section II-C Remark 1, lines 816–820). -/
def IsNoumQosFeasible (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) : Prop :=
  IsNoumP1Feasible a γ σnSq P fc f c cMc ∧
    (∀ k : Fin K, rTarget k ≤ c k + noumPrivateRateBar a γ σnSq P f k) ∧
    rTargetMc ≤ cMc

@[simp, grind =]
theorem isNoumQosFeasible_iff (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) :
    IsNoumQosFeasible a γ σnSq P rTarget rTargetMc fc f c cMc ↔
      IsNoumP1Feasible a γ σnSq P fc f c cMc ∧
        (∀ k : Fin K, rTarget k ≤ c k + noumPrivateRateBar a γ σnSq P f k) ∧
        rTargetMc ≤ cMc := by rfl

/-- If the multicast demand $R_{\sf target, mc}$ exceeds the achievable common rate
$\min_{k \in \mathcal{K}} \bar{R}_{{\sf c}, k}$, the QoS-constrained problem has no feasible
common-rate allocation $(c, C_{\sf mc})$ (Section II-C Remark 1, lines 816–820). -/
theorem not_isNoumQosFeasible_of_gt_commonRateBar
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ)
    (hDemand : (⨅ k : Fin K, noumCommonRateBar a γ σnSq P fc f k) < rTargetMc) :
    ¬ IsNoumQosFeasible a γ σnSq P rTarget rTargetMc fc f c cMc := by
  rintro ⟨⟨hsum, hc, _, _⟩, _, hMc⟩
  have hsum_nonneg : 0 ≤ ∑ j : Fin K, c j := Finset.sum_nonneg fun j _ ↦ hc j
  linarith

/-- Under zero channel vectors $\mathbf{a} = 0$, the QoS-constrained problem is globally infeasible
whenever $R_{\sf target, mc} > 0$, whereas Problem $\mathscr{P}_1$ remains feasible
(Section II-C Remark 1, lines 816–820). -/
theorem not_isNoumQosFeasible_of_zero_channel
    (γ : Fin K → ℝ) (σnSq P : ℝ) (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ)
    (hMcPos : 0 < rTargetMc) :
    ¬ IsNoumQosFeasible (0 : Fin K → Fin Nt → ℂ) γ σnSq P rTarget rTargetMc fc f c cMc := by
  apply not_isNoumQosFeasible_of_gt_commonRateBar
  simpa using hMcPos

end ProblemP1

/-! ### Block-Diagonal Matrices and Rayleigh-Quotient Reformulation -/

section RayleighReformulation

variable {K Nt : ℕ}

/-- Block-diagonal Hermitian matrix $\mathbf{A}_k^{\sf c}$ for the common-rate numerator at user $k$
(Eq. (24), ). -/
noncomputable def noumMatrixAc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
      (if p = q then ((σnSq / P : ℝ) : ℂ) else 0)

theorem noumMatrixAc_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    noumMatrixAc a γ σnSq P k =
      Matrix.of fun p q ↦
        (if p.1 = q.1 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
          (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

@[simp, grind =]
theorem noumMatrixAc_apply (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (p q : Fin (K + 1) × Fin Nt) :
    noumMatrixAc a γ σnSq P k p q =
      (if p.1 = q.1 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
        (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

/-- Block-diagonal Hermitian matrix $\mathbf{B}_k^{\sf c}$ for the common-rate denominator at user
$k$ (Eq. (26), ). -/
noncomputable def noumMatrixBc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 ∧ p.1 ≠ 0 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
      (if p = q then ((σnSq / P : ℝ) : ℂ) else 0)

theorem noumMatrixBc_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    noumMatrixBc a γ σnSq P k =
      Matrix.of fun p q ↦
        (if p.1 = q.1 ∧ p.1 ≠ 0 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
          (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

@[simp, grind =]
theorem noumMatrixBc_apply (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (p q : Fin (K + 1) × Fin Nt) :
    noumMatrixBc a γ σnSq P k p q =
      (if p.1 = q.1 ∧ p.1 ≠ 0 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
        (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

/-- Block-diagonal Hermitian matrix $\mathbf{A}_k^{\sf p}$ for the private-rate numerator at user
$k$ (Eq. (28), ). -/
noncomputable def noumMatrixAp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 ∧ p.1 ≠ 0 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
      (if p = q then ((σnSq / P : ℝ) : ℂ) else 0)

theorem noumMatrixAp_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    noumMatrixAp a γ σnSq P k =
      Matrix.of fun p q ↦
        (if p.1 = q.1 ∧ p.1 ≠ 0 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
          (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

@[simp, grind =]
theorem noumMatrixAp_apply (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (p q : Fin (K + 1) × Fin Nt) :
    noumMatrixAp a γ σnSq P k p q =
      (if p.1 = q.1 ∧ p.1 ≠ 0 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
        (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

/-- Block-diagonal Hermitian matrix $\mathbf{B}_k^{\sf p}$ for the private-rate denominator at user
$k$ (Eq. (30), ). -/
noncomputable def noumMatrixBp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 ∧ p.1 ≠ 0 ∧ p.1 ≠ k.succ then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
      (if p = q then ((σnSq / P : ℝ) : ℂ) else 0)

theorem noumMatrixBp_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    noumMatrixBp a γ σnSq P k =
      Matrix.of fun p q ↦
        (if p.1 = q.1 ∧ p.1 ≠ 0 ∧ p.1 ≠ k.succ then
          (γ k : ℂ) * a k p.2 * star (a k q.2)
        else 0) + (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

@[simp, grind =]
theorem noumMatrixBp_apply (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (p q : Fin (K + 1) × Fin Nt) :
    noumMatrixBp a γ σnSq P k p q =
      (if p.1 = q.1 ∧ p.1 ≠ 0 ∧ p.1 ≠ k.succ then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
        (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) := by rfl

/-- The private-rate numerator matrix $\mathbf{A}_k^{\sf p}$ coincides with the common-rate
denominator matrix $\mathbf{B}_k^{\sf c}$ (Eqs. (26) and (28), , ). -/
theorem noumMatrixAp_eq_noumMatrixBc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) :
    noumMatrixAp a γ σnSq P k = noumMatrixBc a γ σnSq P k := by rfl

/-- Subtraction identity for $\mathbf{B}_k^{\sf c}$ (Eq. (26), ):
$\mathbf{B}_k^{\sf c} = \mathbf{A}_k^{\sf c} -
\mathrm{blkdiag}(\gamma_k \mathbf{a}_k \mathbf{a}_k^{\sf H}, 0, \dots, 0)$. -/
theorem noumMatrixBc_eq_sub (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    noumMatrixBc a γ σnSq P k =
      noumMatrixAc a γ σnSq P k -
        Matrix.of fun p q ↦
          if p.1 = 0 ∧ q.1 = 0 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0 := by
  ext p q
  simp only [noumMatrixBc_apply, Matrix.sub_apply, noumMatrixAc_apply, Matrix.of_apply]
  by_cases hpq : p.1 = q.1
  · rw [← hpq]
    by_cases hp0 : p.1 = 0 <;> simp [hp0]
  · have hnot : ¬(p.1 = 0 ∧ q.1 = 0) := fun ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)
    simp [hpq, hnot]

/-- Subtraction identity for $\mathbf{B}_k^{\sf p}$ (Eq. (30), ):
$\mathbf{B}_k^{\sf p} = \mathbf{A}_k^{\sf p} -
\mathrm{blkdiag}(0, \dots, 0, \gamma_k \mathbf{a}_k \mathbf{a}_k^{\sf H}, 0, \dots, 0)$ where the
subtracted block lies at block index $k + 1$ (`k.succ`). -/
theorem noumMatrixBp_eq_sub (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    noumMatrixBp a γ σnSq P k =
      noumMatrixAp a γ σnSq P k -
        Matrix.of fun p q ↦
          if p.1 = k.succ ∧ q.1 = k.succ then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0 := by
  ext p q
  simp only [noumMatrixBp_apply, Matrix.sub_apply, noumMatrixAp_apply, Matrix.of_apply]
  by_cases hpq : p.1 = q.1
  · rw [← hpq]
    by_cases hpk : p.1 = k.succ
    · simp [hpk, Fin.succ_ne_zero]
    · by_cases hp0 : p.1 = 0 <;> simp [hpk, hp0, (Fin.succ_ne_zero k).symm]
  · have hnot : ¬(p.1 = k.succ ∧ q.1 = k.succ) := fun ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)
    simp [hpq, hnot]

private noncomputable def noumBlockMatrix (P_blk : Fin (K + 1) → Prop) [DecidablePred P_blk]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    Matrix (Fin (K + 1) × Fin Nt) (Fin (K + 1) × Fin Nt) ℂ :=
  Matrix.of fun p q ↦
    (if p.1 = q.1 ∧ P_blk p.1 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
      (if p = q then ((σnSq / P : ℝ) : ℂ) else 0)

private theorem noumMatrixAc_eq_noumBlockMatrix (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (k : Fin K) :
    noumMatrixAc a γ σnSq P k = noumBlockMatrix (fun _ ↦ True) a γ σnSq P k := by
  ext p q; simp [noumMatrixAc, noumBlockMatrix]

private theorem isHermitian_noumBlockMatrix (P_blk : Fin (K + 1) → Prop) [DecidablePred P_blk]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K) :
    (noumBlockMatrix P_blk a γ σnSq P k).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, noumBlockMatrix, Matrix.of_apply, star_add]
  congr 1
  · by_cases hqp : q.1 = p.1
    · rw [hqp]
      by_cases hP : P_blk p.1
      · simp only [and_self, hP, ↓reduceIte, star_mul, star_star]
        rw [Complex.star_def, Complex.conj_ofReal]
        ring
      · simp [hP]
    · simp [hqp, Ne.symm hqp]
  · by_cases hpq : q = p
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]

/-- The common-rate numerator matrix $\mathbf{A}_k^{\sf c}$ is Hermitian. -/
theorem isHermitian_noumMatrixAc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) :
    (noumMatrixAc a γ σnSq P k).IsHermitian := by
  rw [noumMatrixAc_eq_noumBlockMatrix]
  exact isHermitian_noumBlockMatrix _ a γ σnSq P k

/-- The common-rate denominator matrix $\mathbf{B}_k^{\sf c}$ is Hermitian. -/
theorem isHermitian_noumMatrixBc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) :
    (noumMatrixBc a γ σnSq P k).IsHermitian :=
  isHermitian_noumBlockMatrix (fun m ↦ m ≠ 0) a γ σnSq P k

/-- The private-rate numerator matrix $\mathbf{A}_k^{\sf p}$ is Hermitian. -/
theorem isHermitian_noumMatrixAp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) :
    (noumMatrixAp a γ σnSq P k).IsHermitian :=
  isHermitian_noumBlockMatrix (fun m ↦ m ≠ 0) a γ σnSq P k

/-- The private-rate denominator matrix $\mathbf{B}_k^{\sf p}$ is Hermitian. -/
theorem isHermitian_noumMatrixBp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) :
    (noumMatrixBp a γ σnSq P k).IsHermitian :=
  isHermitian_noumBlockMatrix (fun m ↦ m ≠ 0 ∧ m ≠ k.succ) a γ σnSq P k

/-- Off-diagonal block vanishing of $\mathbf{A}_k^{\sf c}$: entries with $p_1 \neq q_1$ vanish. -/
theorem noumMatrixAc_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixAc a γ σnSq P k p q = 0 := by
  have hpq' : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
  simp [noumMatrixAc_apply, hpq, hpq']

/-- Off-diagonal block vanishing of $\mathbf{B}_k^{\sf c}$: entries with $p_1 \neq q_1$ vanish. -/
theorem noumMatrixBc_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixBc a γ σnSq P k p q = 0 := by
  have hpq' : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
  simp [noumMatrixBc_apply, hpq, hpq']

/-- Off-diagonal block vanishing of $\mathbf{A}_k^{\sf p}$: entries with $p_1 \neq q_1$ vanish. -/
theorem noumMatrixAp_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixAp a γ σnSq P k p q = 0 :=
  noumMatrixBc_offBlock_eq_zero a γ σnSq P k hpq

/-- Off-diagonal block vanishing of $\mathbf{B}_k^{\sf p}$: entries with $p_1 \neq q_1$ vanish. -/
theorem noumMatrixBp_offBlock_eq_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (k : Fin K) {p q : Fin (K + 1) × Fin Nt} (hpq : p.1 ≠ q.1) :
    noumMatrixBp a γ σnSq P k p q = 0 := by
  have hpq' : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
  simp [noumMatrixBp_apply, hpq, hpq']

/-- Real quadratic form $\mathrm{Re}(\bar{\mathbf{f}}^{\sf H} \mathbf{M} \bar{\mathbf{f}})$
associated with a complex matrix $\mathbf{M}$ and vector $\bar{\mathbf{f}}$. -/
def noumQuadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (fBar : ι → ℂ) : ℝ :=
  (star fBar ⬝ᵥ M.mulVec fBar).re

theorem noumQuadForm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (fBar : ι → ℂ) :
    noumQuadForm M fBar = (star fBar ⬝ᵥ M.mulVec fBar).re := by rfl

@[simp]
theorem noumQuadForm_zero_right {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    noumQuadForm M 0 = 0 := by simp [noumQuadForm]

@[simp]
theorem noumQuadForm_zero_left {ι : Type*} [Fintype ι] (fBar : ι → ℂ) :
    noumQuadForm (0 : Matrix ι ι ℂ) fBar = 0 := by simp [noumQuadForm]

/-- Under scalar multiplication $\bar{\mathbf{f}} \mapsto c \bar{\mathbf{f}}$ by $c \in \mathbb{C}$,
the quadratic form scales by $|c|^2$. -/
theorem noumQuadForm_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (c : ℂ) (fBar : ι → ℂ) :
    noumQuadForm M (c • fBar) = ‖c‖ ^ 2 * noumQuadForm M fBar := by
  unfold noumQuadForm
  have h1 : star (c • fBar) ⬝ᵥ M.mulVec (c • fBar) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (star fBar ⬝ᵥ M.mulVec fBar) := by
    rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- For any Hermitian matrix $\mathbf{M}$, the complex inner product
$\bar{\mathbf{f}}^{\sf H} \mathbf{M} \bar{\mathbf{f}}$ has zero imaginary part. -/
theorem im_dotProduct_mulVec_of_isHermitian {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (fBar : ι → ℂ) :
    (star fBar ⬝ᵥ M.mulVec fBar).im = 0 := by
  have h : star (star fBar ⬝ᵥ M.mulVec fBar) = star fBar ⬝ᵥ M.mulVec fBar := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM.eq]
  exact Complex.conj_eq_iff_im.mp h

/-- For any Hermitian matrix $\mathbf{M}$, the complex quadratic form
$\bar{\mathbf{f}}^{\sf H} \mathbf{M} \bar{\mathbf{f}}$ equals the coercion of
`noumQuadForm M fBar` to $\mathbb{C}$. -/
theorem coe_noumQuadForm_of_isHermitian {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (fBar : ι → ℂ) :
    ((noumQuadForm M fBar : ℝ) : ℂ) = star fBar ⬝ᵥ M.mulVec fBar := by
  apply Complex.ext
  · rfl
  · simp [im_dotProduct_mulVec_of_isHermitian hM fBar]

private theorem re_sum_rankOne_block (c : ℝ) (u v : Fin Nt → ℂ) :
    (∑ i : Fin Nt, star (v i) * ∑ j : Fin Nt, ((c : ℂ) * u i * star (u j)) * v j).re =
      c * ‖star u ⬝ᵥ v‖ ^ 2 := by
  have h1 : (∑ i : Fin Nt, star (v i) * ∑ j : Fin Nt, ((c : ℂ) * u i * star (u j)) * v j) =
      (c : ℂ) * (star (star u ⬝ᵥ v) * (star u ⬝ᵥ v)) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, mul_comm (star (star u ⬝ᵥ v)), Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem re_sum_diag_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℝ) (fBar : ι → ℂ) :
    (∑ p : ι, star (fBar p) * ∑ q : ι, (if p = q then (d : ℂ) else 0) * fBar q).re =
      d * ∑ p : ι, ‖fBar p‖ ^ 2 := by
  have h1 : (∑ p : ι, star (fBar p) * ∑ q : ι, (if p = q then (d : ℂ) else 0) * fBar q) =
      ((d * ∑ p : ι, ‖fBar p‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show star (fBar p) * ((d : ℂ) * fBar p) = (d : ℂ) * (fBar p * star (fBar p)) by ring,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [h1, Complex.ofReal_re]

private theorem noumQuadForm_noumBlockMatrix (P_blk : Fin (K + 1) → Prop) [DecidablePred P_blk]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    noumQuadForm (noumBlockMatrix P_blk a γ σnSq P k) fBar =
      (∑ m : Fin (K + 1),
        if P_blk m then γ k * ‖star (a k) ⬝ᵥ (fun i ↦ fBar (m, i))‖ ^ 2 else 0) +
        (σnSq / P) * ∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2 := by
  unfold noumQuadForm noumBlockMatrix
  have hsplit :
      (star fBar ⬝ᵥ (Matrix.of fun p q : Fin (K + 1) × Fin Nt ↦
        (if p.1 = q.1 ∧ P_blk p.1 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) +
          (if p = q then ((σnSq / P : ℝ) : ℂ) else 0)).mulVec fBar) =
      (∑ p : Fin (K + 1) × Fin Nt, star (fBar p) *
        ∑ q : Fin (K + 1) × Fin Nt,
          (if p.1 = q.1 ∧ P_blk p.1 then (γ k : ℂ) * a k p.2 * star (a k q.2) else 0) * fBar q) +
      (∑ p : Fin (K + 1) × Fin Nt, star (fBar p) *
        ∑ q : Fin (K + 1) × Fin Nt,
          (if p = q then ((σnSq / P : ℝ) : ℂ) else 0) * fBar q) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
  rw [hsplit, Complex.add_re, re_sum_diag_block]
  congr 1
  rw [Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  have hinner :
      (∑ x : Fin Nt, star (fBar (m₁, x)) *
        ∑ q : Fin (K + 1) × Fin Nt,
          (if m₁ = q.1 ∧ P_blk m₁ then (γ k : ℂ) * a k x * star (a k q.2) else 0) * fBar q) =
      if P_blk m₁ then
        ∑ x : Fin Nt, star (fBar (m₁, x)) *
          ∑ y : Fin Nt, ((γ k : ℂ) * a k x * star (a k y)) * fBar (m₁, y)
      else 0 := by
    by_cases hP : P_blk m₁
    · simp only [hP, and_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      rw [Fintype.sum_prod_type]
      simp
    · simp [hP]
  rw [hinner]
  split_ifs with hP
  · exact re_sum_rankOne_block (γ k) (a k) (fun i ↦ fBar (m₁, i))
  · exact Complex.zero_re

/-- Quadratic form of $\mathbf{A}_k^{\sf c}$ evaluated on the stacked precoder (Eq. (23)). -/
theorem noumQuadForm_noumMatrixAc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumQuadForm (noumMatrixAc a γ σnSq P k) (noumStackPrecoder fc f) =
      γ k * ‖star (a k) ⬝ᵥ fc‖ ^ 2 +
        (∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) +
        (σnSq / P) * ∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2 := by
  rw [noumMatrixAc_eq_noumBlockMatrix, noumQuadForm_noumBlockMatrix, Fin.sum_univ_succ]; simp

/-- Quadratic form of $\mathbf{B}_k^{\sf c}$ evaluated on the stacked precoder (Eq. (25)). -/
theorem noumQuadForm_noumMatrixBc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumQuadForm (noumMatrixBc a γ σnSq P k) (noumStackPrecoder fc f) =
      (∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) +
        (σnSq / P) * ∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2 := by
  change noumQuadForm (noumBlockMatrix (fun m ↦ m ≠ 0) a γ σnSq P k) (noumStackPrecoder fc f) = _
  rw [noumQuadForm_noumBlockMatrix, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

/-- Quadratic form of $\mathbf{A}_k^{\sf p}$ evaluated on the stacked precoder (Eq. (27)). -/
theorem noumQuadForm_noumMatrixAp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumQuadForm (noumMatrixAp a γ σnSq P k) (noumStackPrecoder fc f) =
      (∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) +
        (σnSq / P) * ∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2 :=
  noumQuadForm_noumMatrixBc a γ σnSq P fc f k

/-- Quadratic form of $\mathbf{B}_k^{\sf p}$ evaluated on the stacked precoder (Eq. (29)). -/
theorem noumQuadForm_noumMatrixBp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumQuadForm (noumMatrixBp a γ σnSq P k) (noumStackPrecoder fc f) =
      (∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) +
        (σnSq / P) * ∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2 := by
  change noumQuadForm (noumBlockMatrix (fun m ↦ m ≠ 0 ∧ m ≠ k.succ) a γ σnSq P k)
    (noumStackPrecoder fc f) = _
  rw [noumQuadForm_noumBlockMatrix, Fin.sum_univ_succ]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Fin.succ_ne_zero,
    Fin.succ_inj, noumStackPrecoder_succ, zero_add]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [and_comm]

/-- Lower bound $\frac{\sigma_n^2}{P} \|\bar{\mathbf{f}}\|^2 \leq
\bar{\mathbf{f}}^{\sf H} \mathbf{B}_k^{\sf p} \bar{\mathbf{f}}$ when $\gamma_k \geq 0$. -/
theorem le_noumQuadForm_noumMatrixBp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) (hγ : 0 ≤ γ k) :
    (σnSq / P) * (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2) ≤
      noumQuadForm (noumMatrixBp a γ σnSq P k) fBar := by
  conv_rhs => rw [← noumStackPrecoder_noumUnstack fBar]
  rw [noumQuadForm_noumMatrixBp, noumStackPrecoder_noumUnstack]
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k,
      γ k * ‖star (a k) ⬝ᵥ noumUnstackPrivate fBar j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  linarith

/-- Monotonicity $\bar{\mathbf{f}}^{\sf H} \mathbf{B}_k^{\sf p} \bar{\mathbf{f}} \leq
\bar{\mathbf{f}}^{\sf H} \mathbf{A}_k^{\sf p} \bar{\mathbf{f}}$ when $\gamma_k \geq 0$. -/
theorem noumQuadForm_noumMatrixBp_le_noumMatrixAp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) (hγ : 0 ≤ γ k) :
    noumQuadForm (noumMatrixBp a γ σnSq P k) fBar ≤
      noumQuadForm (noumMatrixAp a γ σnSq P k) fBar := by
  conv_lhs => rw [← noumStackPrecoder_noumUnstack fBar]
  conv_rhs => rw [← noumStackPrecoder_noumUnstack fBar]
  rw [noumQuadForm_noumMatrixBp, noumQuadForm_noumMatrixAp]
  have hle : (∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ noumUnstackPrivate fBar j‖ ^ 2) ≤
      ∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ noumUnstackPrivate fBar j‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
  linarith

/-- Monotonicity $\bar{\mathbf{f}}^{\sf H} \mathbf{B}_k^{\sf c} \bar{\mathbf{f}} \leq
\bar{\mathbf{f}}^{\sf H} \mathbf{A}_k^{\sf c} \bar{\mathbf{f}}$ when $\gamma_k \geq 0$. -/
theorem noumQuadForm_noumMatrixBc_le_noumMatrixAc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) (hγ : 0 ≤ γ k) :
    noumQuadForm (noumMatrixBc a γ σnSq P k) fBar ≤
      noumQuadForm (noumMatrixAc a γ σnSq P k) fBar := by
  conv_lhs => rw [← noumStackPrecoder_noumUnstack fBar]
  conv_rhs => rw [← noumStackPrecoder_noumUnstack fBar]
  rw [noumQuadForm_noumMatrixBc, noumQuadForm_noumMatrixAc]
  have hnonneg : 0 ≤ γ k * ‖star (a k) ⬝ᵥ noumUnstackCommon fBar‖ ^ 2 := by positivity
  linarith

private theorem sum_norm_sq_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < ∑ p : ι, ‖v p‖ ^ 2 := by
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun p _ ↦ sq_nonneg ‖v p‖)
    ⟨p₀, Finset.mem_univ p₀, sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩

/-- Positive-definiteness of the quadratic form of $\mathbf{B}_k^{\sf p}$ on nonzero vectors
$\bar{\mathbf{f}} \neq 0$ when $\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumQuadForm_noumMatrixBp_pos (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) (hf : fBar ≠ 0) :
    0 < noumQuadForm (noumMatrixBp a γ σnSq P k) fBar := by
  have hpos : 0 < (σnSq / P) * ∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2 :=
    mul_pos (div_pos hσ hP) (sum_norm_sq_pos_of_ne_zero hf)
  exact hpos.trans_le (le_noumQuadForm_noumMatrixBp a γ σnSq P fBar k hγ)

/-- Positive-definiteness of the quadratic form of $\mathbf{B}_k^{\sf c}$ on nonzero vectors
$\bar{\mathbf{f}} \neq 0$ when $\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumQuadForm_noumMatrixBc_pos (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) (hf : fBar ≠ 0) :
    0 < noumQuadForm (noumMatrixBc a γ σnSq P k) fBar :=
  (noumQuadForm_noumMatrixBp_pos a γ σnSq P k hγ hσ hP hf).trans_le
    (noumQuadForm_noumMatrixBp_le_noumMatrixAp a γ σnSq P fBar k hγ)

/-- Positive-definiteness of the quadratic form of $\mathbf{A}_k^{\sf p}$ on nonzero vectors
$\bar{\mathbf{f}} \neq 0$ when $\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumQuadForm_noumMatrixAp_pos (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) (hf : fBar ≠ 0) :
    0 < noumQuadForm (noumMatrixAp a γ σnSq P k) fBar :=
  noumQuadForm_noumMatrixBc_pos a γ σnSq P k hγ hσ hP hf

/-- Positive-definiteness of the quadratic form of $\mathbf{A}_k^{\sf c}$ on nonzero vectors
$\bar{\mathbf{f}} \neq 0$ when $\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumQuadForm_noumMatrixAc_pos (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) (hf : fBar ≠ 0) :
    0 < noumQuadForm (noumMatrixAc a γ σnSq P k) fBar :=
  (noumQuadForm_noumMatrixBc_pos a γ σnSq P k hγ hσ hP hf).trans_le
    (noumQuadForm_noumMatrixBc_le_noumMatrixAc a γ σnSq P fBar k hγ)

/-- The matrix $\mathbf{B}_k^{\sf p}$ is Hermitian positive definite when $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem posDef_noumMatrixBp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    (noumMatrixBp a γ σnSq P k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_noumMatrixBp a γ σnSq P k)
    fun x hx ↦ ?_
  rw [← coe_noumQuadForm_of_isHermitian (isHermitian_noumMatrixBp a γ σnSq P k) x]
  exact Complex.zero_lt_real.mpr (noumQuadForm_noumMatrixBp_pos a γ σnSq P k hγ hσ hP hx)

/-- The matrix $\mathbf{B}_k^{\sf c}$ is Hermitian positive definite when $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem posDef_noumMatrixBc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    (noumMatrixBc a γ σnSq P k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_noumMatrixBc a γ σnSq P k)
    fun x hx ↦ ?_
  rw [← coe_noumQuadForm_of_isHermitian (isHermitian_noumMatrixBc a γ σnSq P k) x]
  exact Complex.zero_lt_real.mpr (noumQuadForm_noumMatrixBc_pos a γ σnSq P k hγ hσ hP hx)

/-- The matrix $\mathbf{A}_k^{\sf p}$ is Hermitian positive definite when $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem posDef_noumMatrixAp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    (noumMatrixAp a γ σnSq P k).PosDef :=
  posDef_noumMatrixBc a γ σnSq P k hγ hσ hP

/-- The matrix $\mathbf{A}_k^{\sf c}$ is Hermitian positive definite when $\gamma_k \geq 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem posDef_noumMatrixAc (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    (noumMatrixAc a γ σnSq P k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_noumMatrixAc a γ σnSq P k)
    fun x hx ↦ ?_
  rw [← coe_noumQuadForm_of_isHermitian (isHermitian_noumMatrixAc a γ σnSq P k) x]
  exact Complex.zero_lt_real.mpr (noumQuadForm_noumMatrixAc_pos a γ σnSq P k hγ hσ hP hx)

/-- Rayleigh-quotient common rate $\bar{R}_{{\sf c}, k}(\bar{\mathbf{f}})$ at user $k$
(Eq. (31), ). -/
noncomputable def noumRayleighCommonRate (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (noumQuadForm (noumMatrixAc a γ σnSq P k) fBar /
    noumQuadForm (noumMatrixBc a γ σnSq P k) fBar)

theorem noumRayleighCommonRate_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) :
    noumRayleighCommonRate a γ σnSq P fBar k =
      Real.logb 2 (noumQuadForm (noumMatrixAc a γ σnSq P k) fBar /
        noumQuadForm (noumMatrixBc a γ σnSq P k) fBar) := by rfl

/-- Rayleigh-quotient private rate $\bar{R}_{{\sf p}, k}(\bar{\mathbf{f}})$ at user $k$
(Eq. (31), ). -/
noncomputable def noumRayleighPrivateRate (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) : ℝ :=
  Real.logb 2 (noumQuadForm (noumMatrixAp a γ σnSq P k) fBar /
    noumQuadForm (noumMatrixBp a γ σnSq P k) fBar)

theorem noumRayleighPrivateRate_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) :
    noumRayleighPrivateRate a γ σnSq P fBar k =
      Real.logb 2 (noumQuadForm (noumMatrixAp a γ σnSq P k) fBar /
        noumQuadForm (noumMatrixBp a γ σnSq P k) fBar) := by rfl

/-- When $\|\bar{\mathbf{f}}\|^2 = 1$ (Eq. (32c), ), the Rayleigh-quotient common
rate coincides with $\bar{R}_{{\sf c}, k}$ (Eqs. (21) and (31), , ). -/
theorem noumRayleighCommonRate_eq_noumCommonRateBar (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (hnorm : (∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2) = 1) :
    noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k =
      noumCommonRateBar a γ σnSq P fc f k := by
  unfold noumRayleighCommonRate noumCommonRateBar
  rw [noumQuadForm_noumMatrixAc, noumQuadForm_noumMatrixBc, hnorm, mul_one]
  congr 1
  have hden : 0 < (∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ by positivity) (div_pos hσ hP)
  rw [one_add_div hden.ne']
  ring

/-- When $\|\bar{\mathbf{f}}\|^2 = 1$ (Eq. (32c), ), the Rayleigh-quotient private
rate coincides with $\bar{R}_{{\sf p}, k}$ (Eqs. (22) and (31), , ). -/
theorem noumRayleighPrivateRate_eq_noumPrivateRateBar (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (hnorm : (∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2) = 1) :
    noumRayleighPrivateRate a γ σnSq P (noumStackPrecoder fc f) k =
      noumPrivateRateBar a γ σnSq P f k := by
  unfold noumRayleighPrivateRate noumPrivateRateBar
  rw [noumQuadForm_noumMatrixAp, noumQuadForm_noumMatrixBp, hnorm, mul_one]
  congr 1
  have hden : 0 < (∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ by positivity) (div_pos hσ hP)
  have hsplit : (∑ j : Fin K, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) =
      (∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) +
        γ k * ‖star (a k) ⬝ᵥ f k‖ ^ 2 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  rw [one_add_div hden.ne', hsplit]
  ring

/-- The Rayleigh-quotient common rate is non-negative for all $\bar{\mathbf{f}}$ when
$\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumRayleighCommonRate_nonneg (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    0 ≤ noumRayleighCommonRate a γ σnSq P fBar k := by
  by_cases hf : fBar = 0
  · subst hf; simp [noumRayleighCommonRate]
  · unfold noumRayleighCommonRate
    apply Real.logb_nonneg (by norm_num)
    exact (one_le_div (noumQuadForm_noumMatrixBc_pos a γ σnSq P k hγ hσ hP hf)).mpr
      (noumQuadForm_noumMatrixBc_le_noumMatrixAc a γ σnSq P fBar k hγ)

/-- The Rayleigh-quotient private rate is non-negative for all $\bar{\mathbf{f}}$ when
$\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumRayleighPrivateRate_nonneg (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    0 ≤ noumRayleighPrivateRate a γ σnSq P fBar k := by
  by_cases hf : fBar = 0
  · subst hf; simp [noumRayleighPrivateRate]
  · unfold noumRayleighPrivateRate
    apply Real.logb_nonneg (by norm_num)
    exact (one_le_div (noumQuadForm_noumMatrixBp_pos a γ σnSq P k hγ hσ hP hf)).mpr
      (noumQuadForm_noumMatrixBp_le_noumMatrixAp a γ σnSq P fBar k hγ)

/-- Scale invariance of the Rayleigh-quotient common rate (Section III-A, lines 920–921): scaling
$\bar{\mathbf{f}}$ by any nonzero complex scalar $c \neq 0$ leaves
$\bar{R}_{{\sf c}, k}(\bar{\mathbf{f}})$ unchanged. -/
theorem noumRayleighCommonRate_smul (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {c : ℂ} (hc : c ≠ 0) (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) :
    noumRayleighCommonRate a γ σnSq P (c • fBar) k =
      noumRayleighCommonRate a γ σnSq P fBar k := by
  unfold noumRayleighCommonRate
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [noumQuadForm_smul, noumQuadForm_smul, mul_div_mul_left _ _ hc2]

/-- Scale invariance of the Rayleigh-quotient private rate (Section III-A, lines 920–921): scaling
$\bar{\mathbf{f}}$ by any nonzero complex scalar $c \neq 0$ leaves
$\bar{R}_{{\sf p}, k}(\bar{\mathbf{f}})$ unchanged. -/
theorem noumRayleighPrivateRate_smul (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {c : ℂ} (hc : c ≠ 0) (fBar : Fin (K + 1) × Fin Nt → ℂ) (k : Fin K) :
    noumRayleighPrivateRate a γ σnSq P (c • fBar) k =
      noumRayleighPrivateRate a γ σnSq P fBar k := by
  unfold noumRayleighPrivateRate
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [noumQuadForm_smul, noumQuadForm_smul, mul_div_mul_left _ _ hc2]

/-- Objective function of the Rayleigh-quotient reformulated Problems $\mathscr{P}_2$,
$\mathscr{P}_3$, and $\mathscr{P}_4$ (Eqs. (32), (33), (34)). -/
noncomputable def noumRayleighObjective (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) : ℝ :=
  noumP1Objective rTarget rTargetMc ηMc (noumRayleighPrivateRate a γ σnSq P fBar) c cMc

theorem noumRayleighObjective_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) :
    noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc fBar c cMc =
      noumP1Objective rTarget rTargetMc ηMc (noumRayleighPrivateRate a γ σnSq P fBar) c cMc := by
  rfl

/-- Scale invariance of the Rayleigh-quotient rate-matching objective under nonzero scalar
multiplication $\bar{\mathbf{f}} \mapsto z \bar{\mathbf{f}}$ ($z \neq 0$). -/
theorem noumRayleighObjective_smul (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ) {z : ℂ} (hz : z ≠ 0)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) :
    noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc (z • fBar) c cMc =
      noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc fBar c cMc := by
  unfold noumRayleighObjective
  congr 1; ext k
  exact noumRayleighPrivateRate_smul a γ σnSq P hz fBar k

/-- When the stacked precoding vector has unit squared norm $\|\bar{\mathbf{f}}\|^2 = 1$, the
Rayleigh-quotient objective agrees with the objective of Problem $\mathscr{P}_1$. -/
theorem noumRayleighObjective_noumStackPrecoder_eq_noumP1Objective
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (hnorm : (∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2) = 1) :
    noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc (noumStackPrecoder fc f) c cMc =
      noumP1Objective rTarget rTargetMc ηMc (noumPrivateRateBar a γ σnSq P f) c cMc := by
  unfold noumRayleighObjective
  congr 1; ext k
  exact noumRayleighPrivateRate_eq_noumPrivateRateBar a γ σnSq P fc f k (hγ k) hσ hP hnorm

/-- Feasibility predicate for Problem $\mathscr{P}_2$
(Eqs. (32a)–(32c), , , ,
). -/
def IsNoumP2Feasible (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) : Prop :=
  (∑ j : Fin K, c j) + cMc = (⨅ k : Fin K, noumRayleighCommonRate a γ σnSq P fBar k) ∧
    (∀ k : Fin K, 0 ≤ c k) ∧
    0 ≤ cMc ∧
    (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2) = 1

@[simp, grind =]
theorem isNoumP2Feasible_iff (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) :
    IsNoumP2Feasible a γ σnSq P fBar c cMc ↔
      (∑ j : Fin K, c j) + cMc = (⨅ k : Fin K, noumRayleighCommonRate a γ σnSq P fBar k) ∧
        (∀ k : Fin K, 0 ≤ c k) ∧
        0 ≤ cMc ∧
        (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2) = 1 := by rfl

/-- Under the full-power condition $\|\bar{\mathbf{f}}\|^2 = 1$, Problem $\mathscr{P}_2$
feasibility for $\bar{\mathbf{f}} = \mathrm{noumStackPrecoder}\ \mathbf{f}_{\sf c}\ \mathbf{f}$ is
equivalent to Problem $\mathscr{P}_1$ feasibility. -/
theorem isNoumP2Feasible_noumStackPrecoder_iff
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fc : Fin Nt → ℂ) (f : Fin K → Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (hnorm : (∑ p : Fin (K + 1) × Fin Nt, ‖noumStackPrecoder fc f p‖ ^ 2) = 1) :
    IsNoumP2Feasible a γ σnSq P (noumStackPrecoder fc f) c cMc ↔
      IsNoumP1Feasible a γ σnSq P fc f c cMc := by
  simp only [isNoumP2Feasible_iff, isNoumP1Feasible_iff, hnorm, and_true]
  have hpow : (∑ i : Fin Nt, ‖fc i‖ ^ 2) + (∑ j : Fin K, ∑ i : Fin Nt, ‖f j i‖ ^ 2) ≤ 1 := by
    rw [← sum_norm_sq_noumStackPrecoder, hnorm]
  have hrate : (⨅ k : Fin K, noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k) =
      ⨅ k : Fin K, noumCommonRateBar a γ σnSq P fc f k := by
    congr 1; ext k
    exact noumRayleighCommonRate_eq_noumCommonRateBar a γ σnSq P fc f k (hγ k) hσ hP hnorm
  rw [hrate]; tauto

/-- Feasibility predicate for Problem $\mathscr{P}_3$ after dropping the unit-norm constraint via
scale invariance (Eqs. (33a)–(33b), , , ). -/
def IsNoumP3Feasible (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) : Prop :=
  fBar ≠ 0 ∧
    (∑ j : Fin K, c j) + cMc = (⨅ k : Fin K, noumRayleighCommonRate a γ σnSq P fBar k) ∧
    (∀ k : Fin K, 0 ≤ c k) ∧
    0 ≤ cMc

@[simp, grind =]
theorem isNoumP3Feasible_iff (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) :
    IsNoumP3Feasible a γ σnSq P fBar c cMc ↔
      fBar ≠ 0 ∧
        (∑ j : Fin K, c j) + cMc = (⨅ k : Fin K, noumRayleighCommonRate a γ σnSq P fBar k) ∧
        (∀ k : Fin K, 0 ≤ c k) ∧
        0 ≤ cMc := by rfl

/-- Every feasible point of Problem $\mathscr{P}_2$ is feasible for Problem $\mathscr{P}_3$. -/
theorem IsNoumP2Feasible.isNoumP3Feasible {a : Fin K → Fin Nt → ℂ} {γ : Fin K → ℝ} {σnSq P : ℝ}
    {fBar : Fin (K + 1) × Fin Nt → ℂ} {c : Fin K → ℝ} {cMc : ℝ}
    (h : IsNoumP2Feasible a γ σnSq P fBar c cMc) :
    IsNoumP3Feasible a γ σnSq P fBar c cMc := by
  rcases h with ⟨hsum, hc, hcMc, hnorm⟩
  refine ⟨?_, hsum, hc, hcMc⟩
  rintro rfl; simp at hnorm

/-- Conversely, any feasible point $(\bar{\mathbf{f}}, \mathbf{c}, C_{\sf mc})$ of Problem
$\mathscr{P}_3$ can be radially normalized to a feasible point of Problem $\mathscr{P}_2$ achieving
the exact same objective value (Section III-A, lines 920–938). -/
theorem IsNoumP3Feasible.exists_isNoumP2Feasible {a : Fin K → Fin Nt → ℂ} {γ : Fin K → ℝ}
    {σnSq P : ℝ} {fBar : Fin (K + 1) × Fin Nt → ℂ} {c : Fin K → ℝ} {cMc : ℝ}
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (h : IsNoumP3Feasible a γ σnSq P fBar c cMc) :
    ∃ fBarNorm : Fin (K + 1) × Fin Nt → ℂ,
      IsNoumP2Feasible a γ σnSq P fBarNorm c cMc ∧
        noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc fBarNorm c cMc =
          noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc fBar c cMc := by
  rcases h with ⟨hf, hsum, hc, hcMc⟩
  have hS : 0 < ∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hf
  have hsqrt : 0 < Real.sqrt (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2) := Real.sqrt_pos.mpr hS
  let z : ℂ := ((Real.sqrt (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2))⁻¹ : ℝ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hsqrt.ne')
  refine ⟨z • fBar, ⟨?_, hc, hcMc, ?_⟩,
    noumRayleighObjective_smul a γ σnSq P rTarget rTargetMc ηMc hz fBar c cMc⟩
  · rw [hsum]
    congr 1; ext k
    exact (noumRayleighCommonRate_smul a γ σnSq P hz fBar k).symm
  · have hnorm_z : ‖z‖ ^ 2 = (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2)⁻¹ := by
      simp only [z, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le), inv_pow,
        Real.sq_sqrt hS.le]
    have hsum_z : (∑ p : Fin (K + 1) × Fin Nt, ‖(z • fBar) p‖ ^ 2) =
        ‖z‖ ^ 2 * ∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Pi.smul_apply, norm_smul, mul_pow]
    rw [hsum_z, hnorm_z, inv_mul_cancel₀ hS.ne']

end RayleighReformulation

end Papers.arxiv_2408_02872

end
