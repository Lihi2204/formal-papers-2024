module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Aragón-Artacho, Weiwei Cai,
   Yair Censor, Aviv Gibali, Chongyuan Shui, and David Torregrosa-Belén, "Approaches to iterative
   algorithms for solving nonlinear equations with an application in tomographic absorption
   spectroscopy", arXiv:2405.08635 (v1), https://arxiv.org/abs/2405.08635v1. Original paper
   copyright (c) 2024 the author(s) (supplied notice: (c) 2022 Communications in Optimization
   Theory), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2405_08635.DescentPairs
public import Papers.arxiv_2405_08635.FixedPoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Superiorized Descent Pairs Algorithm and Tomographic Reconstruction Priors

This module formalizes the superiorization methodology applied to the Descent Pairs Algorithm
(SUP-DPA), two-dimensional pixel-grid regularization priors (isotropic Total Variation,
$\varepsilon$-smoothed Total Variation, and Tikhonov smoothness), and the experimental
measurement-noise, stopping-residual, and relative-error models for multi-spectral tomographic
absorption spectroscopy.

## Main declarations

* `Papers.arxiv_2405_08635.gridVecEquiv`, `Papers.arxiv_2405_08635.finClampSucc`: linear isometric
  equivalence between flattened pixel vectors `EuclideanSpace ℝ (Fin (n * n))` and two-dimensional
  $n \times n$ pixel grids `EuclideanSpace ℝ (Fin n × Fin n)`, together with clamped forward grid
  indexing $\min(i + 1, n - 1)$ implementing homogeneous Neumann boundary differences.
* `Papers.arxiv_2405_08635.gridTV`, `Papers.arxiv_2405_08635.gridTV_nonneg`,
  `Papers.arxiv_2405_08635.gridTV_const`, `Papers.arxiv_2405_08635.gridTV_eq_zero_iff_const`,
  `Papers.arxiv_2405_08635.gridTV_smul`, `Papers.arxiv_2405_08635.gridTV_add_le`,
  `Papers.arxiv_2405_08635.convexOn_gridTV`: discrete isotropic Total Variation seminorm on
  $n \times n$ grids, characterization of its kernel as constant grids, positive homogeneity,
  subadditivity, and convexity.
* `Papers.arxiv_2405_08635.smoothedGridTV`, `Papers.arxiv_2405_08635.smoothedGridTV_zero_eps`,
  `Papers.arxiv_2405_08635.gridTV_le_smoothedGridTV`,
  `Papers.arxiv_2405_08635.smoothedGridTV_le_gridTV_add`,
  `Papers.arxiv_2405_08635.differentiable_smoothedGridTV`: $\varepsilon$-smoothed Total Variation
  prior, two-sided $O(\sqrt{\varepsilon})$ approximation bounds with respect to `gridTV`, and
  everywhere Fréchet differentiability for $\varepsilon > 0$.
* `Papers.arxiv_2405_08635.gridTikhonov`, `Papers.arxiv_2405_08635.gridTikhonov_nonneg`,
  `Papers.arxiv_2405_08635.gridTikhonov_zero`,
  `Papers.arxiv_2405_08635.differentiable_gridTikhonov`: Tikhonov neighborhood smoothness prior on
  $n \times n$ grids and everywhere Fréchet differentiability.
* `Papers.arxiv_2405_08635.unitNegGrad`, `Papers.arxiv_2405_08635.norm_unitNegGrad`,
  `Papers.arxiv_2405_08635.inner_gradient_unitNegGrad`,
  `Papers.arxiv_2405_08635.isDescentDirection_unitNegGrad`,
  `Papers.arxiv_2405_08635.exists_supBacktrack_le`,
  `Papers.arxiv_2405_08635.supBacktrackCount`, `Papers.arxiv_2405_08635.supAcceptedEta`,
  `Papers.arxiv_2405_08635.supPerturb`, `Papers.arxiv_2405_08635.supPerturb_apply_le`,
  `Papers.arxiv_2405_08635.supPerturb_apply_lt`: normalized negative gradient direction, finite
  termination of geometric step-size backtracking, and target-function reduction guarantees for
  superiorization perturbations.
* `Papers.arxiv_2405_08635.supDpaXInner`, `Papers.arxiv_2405_08635.supDpaXSweep`,
  `Papers.arxiv_2405_08635.supDpaYInner`, `Papers.arxiv_2405_08635.supDpaYSweep`,
  `Papers.arxiv_2405_08635.supDpaStep`, `Papers.arxiv_2405_08635.supDpaIter`,
  `Papers.arxiv_2405_08635.supDpaStep_zero_eta_eq_dpaStep`,
  `Papers.arxiv_2405_08635.supDpaIter_zero_eta_eq_dpaIter`: Superiorized Descent Pairs Algorithm
  (SUP-DPA) tracking the evolving step lengths $(\eta_x, \eta_y)$ across inner equations and outer
  iterations, and exact reduction to unperturbed DPA when $\eta_x = \eta_y = 0$.
* `Papers.arxiv_2405_08635.noisyAbsorbance`, `Papers.arxiv_2405_08635.abs_noisyAbsorbance_sub_le`,
  `Papers.arxiv_2405_08635.stoppingResidual`,
  `Papers.arxiv_2405_08635.stoppingResidual_eq_zero_iff`, `Papers.arxiv_2405_08635.relativeError`,
  `Papers.arxiv_2405_08635.relativeError_eq_zero_iff`, `Papers.arxiv_2405_08635.relativeError_smul`,
  `Papers.arxiv_2405_08635.exists_smoothedGridTV_supPerturb_strict_decrease_fin2`: multiplicative
  absorbance noise model, stopping-criterion residual sum and its equivalence with
  `IsNonlinearSystemSol`, relative $L^2$ reconstruction error, and a concrete $2 \times 2$
  non-vacuity witness exhibiting strict smoothed-TV decrease under `supPerturb`.

## Source correspondence

* Section 4.4 (`COT_tem-_Rev_AFP_110524.tex` lines 927–1035, `arXiv:2405.08635v1`):
  - Two-dimensional $n \times n$ ROI pixel grid $\{(i, j)\}_{i=1, j=1}^{n, n}$ (lines 992–995):
    `Papers.arxiv_2405_08635.gridVecEquiv`, `Papers.arxiv_2405_08635.finClampSucc`.
  - Total Variation prior $\psi_{\mathrm{TV}}(Z)$ (line 984) and positive square-root smoothing
    constant $\varepsilon > 0$ such as $10^{-5}$ (lines 1004–1006):
    `Papers.arxiv_2405_08635.gridTV`, `Papers.arxiv_2405_08635.gridTV_nonneg`,
    `Papers.arxiv_2405_08635.gridTV_const`, `Papers.arxiv_2405_08635.gridTV_eq_zero_iff_const`,
    `Papers.arxiv_2405_08635.gridTV_smul`, `Papers.arxiv_2405_08635.gridTV_add_le`,
    `Papers.arxiv_2405_08635.convexOn_gridTV`, `Papers.arxiv_2405_08635.smoothedGridTV`,
    `Papers.arxiv_2405_08635.smoothedGridTV_zero_eps`,
    `Papers.arxiv_2405_08635.gridTV_le_smoothedGridTV`,
    `Papers.arxiv_2405_08635.smoothedGridTV_le_gridTV_add`,
    `Papers.arxiv_2405_08635.differentiable_smoothedGridTV`.
  - Tikhonov smoothness prior $\psi_{\mathrm{Tik}}(Z)$ (line 990):
    `Papers.arxiv_2405_08635.gridTikhonov`, `Papers.arxiv_2405_08635.gridTikhonov_nonneg`,
    `Papers.arxiv_2405_08635.gridTikhonov_zero`,
    `Papers.arxiv_2405_08635.differentiable_gridTikhonov`.
  - Algorithm 4 (SUP-DPA, lines 1009–1034, modeling the superiorization step lengths
    $\eta_x, \eta_y$, also written $\beta_x, \beta_y$ in the loop guards on lines 1015 and 1020
    and initializations on lines 1086 and 1094):
    `Papers.arxiv_2405_08635.unitNegGrad`, `Papers.arxiv_2405_08635.norm_unitNegGrad`,
    `Papers.arxiv_2405_08635.inner_gradient_unitNegGrad`,
    `Papers.arxiv_2405_08635.isDescentDirection_unitNegGrad`,
    `Papers.arxiv_2405_08635.exists_supBacktrack_le`,
    `Papers.arxiv_2405_08635.supBacktrackCount`, `Papers.arxiv_2405_08635.supAcceptedEta`,
    `Papers.arxiv_2405_08635.supAcceptedEta_nonneg`, `Papers.arxiv_2405_08635.supPerturb`,
    `Papers.arxiv_2405_08635.supPerturb_apply_le`, `Papers.arxiv_2405_08635.supPerturb_apply_lt`,
    `Papers.arxiv_2405_08635.supPerturb_zero_eta`,
    `Papers.arxiv_2405_08635.supPerturb_of_gradient_eq_zero`,
    `Papers.arxiv_2405_08635.supDpaXInner`, `Papers.arxiv_2405_08635.supDpaXSweep`,
    `Papers.arxiv_2405_08635.supDpaYInner`, `Papers.arxiv_2405_08635.supDpaYSweep`,
    `Papers.arxiv_2405_08635.supDpaStep`, `Papers.arxiv_2405_08635.supDpaIter`,
    `Papers.arxiv_2405_08635.supDpaStep_zero_eta_eq_dpaStep`,
    `Papers.arxiv_2405_08635.supDpaIter_zero_eta_eq_dpaIter`.
* Section 4.5 (`COT_tem-_Rev_AFP_110524.tex` lines 1036–1240, `arXiv:2405.08635v1`):
  - Multiplicative absorbance noise $b_{i;\mathrm{mes}}^k = b_{i;\mathrm{ori}}^k (1 + \mathrm{rand}
    \cdot u)$ (line 1066): `Papers.arxiv_2405_08635.noisyAbsorbance`,
    `Papers.arxiv_2405_08635.noisyAbsorbance_zero_noise`,
    `Papers.arxiv_2405_08635.abs_noisyAbsorbance_sub_le`.
  - Stopping-criterion residual $\sum_{k=1}^W \|b^k - \beta_k(x, y)\|$ (lines 1099–1103):
    `Papers.arxiv_2405_08635.stoppingResidual`, `Papers.arxiv_2405_08635.stoppingResidual_nonneg`,
    `Papers.arxiv_2405_08635.stoppingResidual_eq_zero_iff`.
  - Relative reconstruction errors (lines 1106–1114):
    `Papers.arxiv_2405_08635.relativeError`, `Papers.arxiv_2405_08635.relativeError_nonneg`,
    `relativeError_eq_zero_iff`, `relativeError_smul`.
-/

public section

namespace Papers.arxiv_2405_08635

open Filter Set
open scoped Topology

noncomputable section

/-! ### Two-dimensional pixel-grid equivalence and clamped forward indexing -/

/-- Linear isometric equivalence reshaping a flattened pixel vector in
`EuclideanSpace ℝ (Fin (n * n))` into an $n \times n$ pixel grid in
`EuclideanSpace ℝ (Fin n × Fin n)` via `finProdFinEquiv.symm`. -/
@[expose]
def gridVecEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n * n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv.symm

/-- Definitional characterization of `gridVecEquiv`. -/
theorem gridVecEquiv_def (n : ℕ) :
    gridVecEquiv n = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv.symm := rfl

@[simp, grind =]
theorem gridVecEquiv_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * n))) (p : Fin n × Fin n) :
    gridVecEquiv n v p = v (finProdFinEquiv p) := by simp [gridVecEquiv, Equiv.piCongrLeft']

@[simp, grind =]
theorem gridVecEquiv_symm_apply {n : ℕ} (Z : EuclideanSpace ℝ (Fin n × Fin n)) (k : Fin (n * n)) :
    (gridVecEquiv n).symm Z k = Z (finProdFinEquiv.symm k) := by
  simp [gridVecEquiv, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.piCongrLeft']

/-- Clamped forward index $\min(i + 1, n - 1)$ on `Fin n`, implementing homogeneous Neumann
boundary conditions at the upper edge $i = n - 1$. -/
@[expose]
def finClampSucc {n : ℕ} (i : Fin n) : Fin n := ⟨min (i.1 + 1) (n - 1), by omega⟩

/-- Definitional characterization of `finClampSucc`. -/
theorem finClampSucc_def {n : ℕ} (i : Fin n) :
    finClampSucc i = ⟨min (i.1 + 1) (n - 1), by omega⟩ := rfl

@[simp, grind =]
theorem val_finClampSucc {n : ℕ} (i : Fin n) : (finClampSucc i : ℕ) = min (i.1 + 1) (n - 1) := rfl

/-- When $i + 1 < n$, `finClampSucc i` steps strictly forward to $i + 1$. -/
theorem finClampSucc_of_add_one_lt {n : ℕ} {i : Fin n} (hi : i.1 + 1 < n) :
    finClampSucc i = ⟨i.1 + 1, hi⟩ := by ext; simp only [val_finClampSucc]; omega

/-- At the upper boundary $i = n - 1$, `finClampSucc i` equals $i$. -/
theorem finClampSucc_of_eq_sub_one {n : ℕ} {i : Fin n} (hi : i.1 = n - 1) :
    finClampSucc i = i := by ext; simp only [val_finClampSucc]; omega

/-! ### Discrete Total Variation, smoothed Total Variation, and Tikhonov smoothness priors -/

/-- Discrete isotropic Total Variation seminorm on an $n \times n$ pixel grid
`EuclideanSpace ℝ (Fin n × Fin n)` with homogeneous Neumann boundary differences:
$\sum_{i, j} \sqrt{(Z_{i, j} - Z_{\min(i+1, n-1), j})^2 +
(Z_{i, j} - Z_{i, \min(j+1, n-1)})^2}$. -/
@[expose]
def gridTV {n : ℕ} (Z : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  ∑ p : Fin n × Fin n,
    Real.sqrt ((Z p - Z (finClampSucc p.1, p.2)) ^ 2 + (Z p - Z (p.1, finClampSucc p.2)) ^ 2)

/-- Definitional characterization of `gridTV`. -/
theorem gridTV_def {n : ℕ} (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    gridTV Z = ∑ p : Fin n × Fin n,
      Real.sqrt ((Z p - Z (finClampSucc p.1, p.2)) ^ 2 +
        (Z p - Z (p.1, finClampSucc p.2)) ^ 2) := rfl

@[simp, grind =]
theorem gridTV_zero (n : ℕ) : gridTV (0 : EuclideanSpace ℝ (Fin n × Fin n)) = 0 := by simp [gridTV]

/-- `gridTV` is everywhere nonnegative. -/
theorem gridTV_nonneg {n : ℕ} (Z : EuclideanSpace ℝ (Fin n × Fin n)) : 0 ≤ gridTV Z :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Every constant $n \times n$ grid has zero Total Variation. -/
theorem gridTV_const {n : ℕ} {Z : EuclideanSpace ℝ (Fin n × Fin n)}
    (hZ : ∀ p q : Fin n × Fin n, Z p = Z q) : gridTV Z = 0 := by
  rw [gridTV_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [sub_eq_zero.mpr (hZ _ _), sub_eq_zero.mpr (hZ _ _)]
  simp

/-- An $n \times n$ grid has zero Total Variation if and only if all pixel values coincide. -/
theorem gridTV_eq_zero_iff_const {n : ℕ} {Z : EuclideanSpace ℝ (Fin n × Fin n)} :
    gridTV Z = 0 ↔ ∀ p q : Fin n × Fin n, Z p = Z q := by
  refine ⟨fun h0 p q ↦ ?_, gridTV_const⟩
  rw [gridTV_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _] at h0
  have hstep : ∀ r : Fin n × Fin n,
      Z r = Z (finClampSucc r.1, r.2) ∧ Z r = Z (r.1, finClampSucc r.2) := fun r ↦ by
    have hsq := (Real.sqrt_eq_zero (by positivity)).mp (h0 r (Finset.mem_univ r))
    constructor <;> nlinarith [sq_nonneg (Z r - Z (finClampSucc r.1, r.2)),
      sq_nonneg (Z r - Z (r.1, finClampSucc r.2))]
  let o : Fin n := ⟨0, p.1.pos⟩
  have hrow : ∀ (k : ℕ) (hk : k < n) (j : Fin n), Z (⟨k, hk⟩, j) = Z (o, j) := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk j
      have h1 := (hstep (⟨k, by omega⟩, j)).1
      rw [finClampSucc_of_add_one_lt hk] at h1
      exact h1.symm.trans (ih (by omega) j)
  have hcol : ∀ (m : ℕ) (hm : m < n), Z (o, ⟨m, hm⟩) = Z (o, o) := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h2 := (hstep (o, ⟨m, by omega⟩)).2
      rw [finClampSucc_of_add_one_lt hm] at h2
      exact h2.symm.trans (ih (by omega))
  exact ((hrow p.1.1 p.1.2 p.2).trans (hcol p.2.1 p.2.2)).trans
    ((hrow q.1.1 q.1.2 q.2).trans (hcol q.2.1 q.2.2)).symm

/-- Nonnegative homogeneity of `gridTV`: for $c \ge 0$,
$\mathrm{gridTV}(c Z) = c\,\mathrm{gridTV}(Z)$. -/
theorem gridTV_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    gridTV (c • Z) = c * gridTV Z := by
  rw [gridTV_def, gridTV_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfactor :
      ((c • Z) p - (c • Z) (finClampSucc p.1, p.2)) ^ 2 +
        ((c • Z) p - (c • Z) (p.1, finClampSucc p.2)) ^ 2 =
      c ^ 2 * ((Z p - Z (finClampSucc p.1, p.2)) ^ 2 +
        (Z p - Z (p.1, finClampSucc p.2)) ^ 2) := by
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma sqrt_pair_add_le (a₁ b₁ a₂ b₂ : ℝ) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : a₁ * a₂ + b₁ * b₂ ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    by_cases hpos : a₁ * a₂ + b₁ * b₂ ≤ 0
    · exact hpos.trans (Real.sqrt_nonneg _)
    · push Not at hpos
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)])
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + b₁ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ a₂ ^ 2 + b₂ ^ 2)]

/-- Triangle inequality (subadditivity) for `gridTV`:
$\mathrm{gridTV}(Z_1 + Z_2) \le \mathrm{gridTV}(Z_1) + \mathrm{gridTV}(Z_2)$. -/
theorem gridTV_add_le {n : ℕ} (Z₁ Z₂ : EuclideanSpace ℝ (Fin n × Fin n)) :
    gridTV (Z₁ + Z₂) ≤ gridTV Z₁ + gridTV Z₂ := by
  rw [gridTV_def, gridTV_def, gridTV_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1 : (Z₁ + Z₂) p - (Z₁ + Z₂) (finClampSucc p.1, p.2) =
      (Z₁ p - Z₁ (finClampSucc p.1, p.2)) + (Z₂ p - Z₂ (finClampSucc p.1, p.2)) := by
    simp only [PiLp.add_apply]; ring
  have h2 : (Z₁ + Z₂) p - (Z₁ + Z₂) (p.1, finClampSucc p.2) =
      (Z₁ p - Z₁ (p.1, finClampSucc p.2)) + (Z₂ p - Z₂ (p.1, finClampSucc p.2)) := by
    simp only [PiLp.add_apply]; ring
  rw [h1, h2]
  exact sqrt_pair_add_le _ _ _ _

/-- `gridTV` is convex on the entire space `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem convexOn_gridTV (n : ℕ) : ConvexOn ℝ Set.univ (gridTV (n := n)) := by
  refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb _ ↦ ?_⟩
  calc
    gridTV (a • Z₁ + b • Z₂) ≤ gridTV (a • Z₁) + gridTV (b • Z₂) := gridTV_add_le _ _
    _ = a * gridTV Z₁ + b * gridTV Z₂ := by rw [gridTV_smul ha, gridTV_smul hb]

/-- Smoothed discrete isotropic Total Variation prior adding $\varepsilon \in \mathbb{R}$ inside
each square root:
$\sum_{i, j} \sqrt{(Z_{i, j} - Z_{\min(i+1, n-1), j})^2 +
(Z_{i, j} - Z_{i, \min(j+1, n-1)})^2 + \varepsilon}$. -/
@[expose]
def smoothedGridTV {n : ℕ} (ε : ℝ) (Z : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  ∑ p : Fin n × Fin n,
    Real.sqrt ((Z p - Z (finClampSucc p.1, p.2)) ^ 2 + (Z p - Z (p.1, finClampSucc p.2)) ^ 2 + ε)

/-- Definitional characterization of `smoothedGridTV`. -/
theorem smoothedGridTV_def {n : ℕ} (ε : ℝ) (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedGridTV ε Z = ∑ p : Fin n × Fin n,
      Real.sqrt ((Z p - Z (finClampSucc p.1, p.2)) ^ 2 +
        (Z p - Z (p.1, finClampSucc p.2)) ^ 2 + ε) := rfl

/-- At $\varepsilon = 0$, `smoothedGridTV` coincides with `gridTV`. -/
@[simp, grind =]
theorem smoothedGridTV_zero_eps {n : ℕ} (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedGridTV 0 Z = gridTV Z := by simp [smoothedGridTV, gridTV]

/-- Lower approximation bound: for $\varepsilon \ge 0$,
$\mathrm{gridTV}(Z) \le \mathrm{smoothedGridTV}(\varepsilon, Z)$. -/
theorem gridTV_le_smoothedGridTV {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    gridTV Z ≤ smoothedGridTV ε Z := by
  rw [gridTV_def, smoothedGridTV_def]
  exact Finset.sum_le_sum fun _ _ ↦ Real.sqrt_le_sqrt (by linarith)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr
    ⟨by positivity,
      by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- Upper approximation bound: for $\varepsilon \ge 0$,
$\mathrm{smoothedGridTV}(\varepsilon, Z) \le \mathrm{gridTV}(Z) + n^2 \sqrt{\varepsilon}$. -/
theorem smoothedGridTV_le_gridTV_add {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    smoothedGridTV ε Z ≤ gridTV Z + (n ^ 2 : ℝ) * Real.sqrt ε := by
  have hle : smoothedGridTV ε Z ≤ ∑ p : Fin n × Fin n,
      (Real.sqrt ((Z p - Z (finClampSucc p.1, p.2)) ^ 2 +
        (Z p - Z (p.1, finClampSucc p.2)) ^ 2) + Real.sqrt ε) := by
    rw [smoothedGridTV_def]
    exact Finset.sum_le_sum fun p _ ↦ sqrt_add_le_sqrt_add_sqrt (by positivity) hε
  rwa [Finset.sum_add_distrib, ← gridTV_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← sq] at hle

private lemma differentiable_gridCoord {n : ℕ} (p : Fin n × Fin n) :
    Differentiable ℝ (fun Z : EuclideanSpace ℝ (Fin n × Fin n) ↦ Z p) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n × Fin n ↦ ℝ) p).differentiable

/-- When $\varepsilon > 0$, `smoothedGridTV ε` is Fréchet differentiable everywhere on
`EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem differentiable_smoothedGridTV {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Differentiable ℝ (smoothedGridTV (n := n) ε) := by
  have hfn : smoothedGridTV (n := n) ε = fun Z ↦ ∑ p : Fin n × Fin n,
      Real.sqrt ((Z p - Z (finClampSucc p.1, p.2)) ^ 2 +
        (Z p - Z (p.1, finClampSucc p.2)) ^ 2 + ε) := rfl
  rw [hfn]
  refine Differentiable.fun_sum fun p _ ↦ ?_
  have hd₁ :=
    ((differentiable_gridCoord p).sub (differentiable_gridCoord (finClampSucc p.1, p.2))).pow 2
  have hd₂ :=
    ((differentiable_gridCoord p).sub (differentiable_gridCoord (p.1, finClampSucc p.2))).pow 2
  exact ((hd₁.add hd₂).add_const ε).sqrt fun Z ↦
    (by positivity : 0 < (Z p - Z (finClampSucc p.1, p.2)) ^ 2 +
      (Z p - Z (p.1, finClampSucc p.2)) ^ 2 + ε).ne'

/-- Tikhonov neighborhood smoothness prior on an $n \times n$ grid associated with a surrounding
pixel-neighborhood map `nbrs : Fin n × Fin n → Finset (Fin n × Fin n)`:
$\sum_{p} \left(Z_p - |N(p)|^{-1} \sum_{q \in N(p)} (Z_q - Z_p)\right)^2$. -/
@[expose]
def gridTikhonov {n : ℕ} (nbrs : Fin n × Fin n → Finset (Fin n × Fin n))
    (Z : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  ∑ p : Fin n × Fin n, (Z p - ((nbrs p).card : ℝ)⁻¹ * ∑ q ∈ nbrs p, (Z q - Z p)) ^ 2

/-- Definitional characterization of `gridTikhonov`. -/
theorem gridTikhonov_def {n : ℕ} (nbrs : Fin n × Fin n → Finset (Fin n × Fin n))
    (Z : EuclideanSpace ℝ (Fin n × Fin n)) :
    gridTikhonov nbrs Z =
      ∑ p : Fin n × Fin n, (Z p - ((nbrs p).card : ℝ)⁻¹ * ∑ q ∈ nbrs p, (Z q - Z p)) ^ 2 := rfl

/-- `gridTikhonov` vanishes at the zero grid. -/
@[simp, grind =]
theorem gridTikhonov_zero {n : ℕ} (nbrs : Fin n × Fin n → Finset (Fin n × Fin n)) :
    gridTikhonov nbrs 0 = 0 := by simp [gridTikhonov]

/-- `gridTikhonov` is everywhere nonnegative. -/
theorem gridTikhonov_nonneg {n : ℕ} (nbrs : Fin n × Fin n → Finset (Fin n × Fin n))
    (Z : EuclideanSpace ℝ (Fin n × Fin n)) : 0 ≤ gridTikhonov nbrs Z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `gridTikhonov nbrs` is Fréchet differentiable everywhere on
`EuclideanSpace ℝ (Fin n × Fin n)` for every neighborhood map `nbrs`. -/
theorem differentiable_gridTikhonov {n : ℕ}
    (nbrs : Fin n × Fin n → Finset (Fin n × Fin n)) :
    Differentiable ℝ (gridTikhonov nbrs) := by
  have hfn : gridTikhonov nbrs = fun Z ↦
      ∑ p : Fin n × Fin n, (Z p - ((nbrs p).card : ℝ)⁻¹ * ∑ q ∈ nbrs p, (Z q - Z p)) ^ 2 := rfl
  rw [hfn]
  refine Differentiable.fun_sum fun p _ ↦ ?_
  have hsum : Differentiable ℝ (fun Z : EuclideanSpace ℝ (Fin n × Fin n) ↦
      ∑ q ∈ nbrs p, (Z q - Z p)) :=
    Differentiable.fun_sum fun q _ ↦ (differentiable_gridCoord q).sub (differentiable_gridCoord p)
  exact ((differentiable_gridCoord p).sub (hsum.const_mul ((nbrs p).card : ℝ)⁻¹)).pow 2

/-! ### Normalized negative gradient and finite superiorization backtracking -/

section SuperiorizationPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normalized negative gradient direction $-\|\nabla \varphi(z)\|^{-1} \nabla \varphi(z)$ on a
real Hilbert space $E$, evaluating to $0$ when $\nabla \varphi(z) = 0$. -/
@[expose]
def unitNegGrad (φ : E → ℝ) (z : E) : E := -(‖gradient φ z‖⁻¹ • gradient φ z)

/-- Definitional characterization of `unitNegGrad`. -/
theorem unitNegGrad_def (φ : E → ℝ) (z : E) :
    unitNegGrad φ z = -(‖gradient φ z‖⁻¹ • gradient φ z) := rfl

/-- Whenever $\nabla \varphi(z) = 0$, `unitNegGrad φ z` equals $0$. -/
theorem unitNegGrad_of_gradient_eq_zero {φ : E → ℝ} {z : E} (hg : gradient φ z = 0) :
    unitNegGrad φ z = 0 := by simp [unitNegGrad_def, hg]

/-- Whenever $\nabla \varphi(z) \neq 0$, `unitNegGrad φ z` has unit norm. -/
theorem norm_unitNegGrad {φ : E → ℝ} {z : E} (hg : gradient φ z ≠ 0) :
    ‖unitNegGrad φ z‖ = 1 := by
  rw [unitNegGrad_def, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]

/-- The inner product of $\nabla \varphi(z)$ with `unitNegGrad φ z` equals $-\|\nabla \varphi(z)\|$
at every point $z \in E$. -/
@[grind =]
theorem inner_gradient_unitNegGrad (φ : E → ℝ) (z : E) :
    inner ℝ (gradient φ z) (unitNegGrad φ z) = -‖gradient φ z‖ := by
  rw [unitNegGrad_def, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hg : ‖gradient φ z‖ = 0
  · simp [hg]
  · rw [sq, inv_mul_cancel_left₀ hg]

private lemma eventually_lt_along_unitNegGrad {φ : E → ℝ} {z : E}
    (hφ : DifferentiableAt ℝ φ z) (hg : gradient φ z ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, φ (z + s • unitNegGrad φ z) < φ z := by
  have hneg : inner ℝ (gradient φ z) (unitNegGrad φ z) < 0 := by
    rw [inner_gradient_unitNegGrad]; exact neg_lt_zero.mpr (norm_pos_iff.mpr hg)
  have h := (hφ.hasFDerivAt.hasLineDerivAt (unitNegGrad φ z)).tendsto_slope_zero
  rw [← inner_gradient_left] at h
  have h' : Tendsto (fun s : ℝ ↦ (φ (z + s • unitNegGrad φ z) - φ z) / s) (𝓝[≠] 0)
      (𝓝 (inner ℝ (gradient φ z) (unitNegGrad φ z))) := by
    simpa only [smul_eq_mul, inv_mul_eq_div] using h
  have hev := (h'.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds hneg)
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hspos
  have hmul := mul_lt_mul_of_pos_right hs hspos
  rw [div_mul_cancel₀ _ hspos.ne', zero_mul] at hmul
  linarith

private lemma exists_supBacktrack_lt_aux {φ : E → ℝ} {z : E} {η γ : ℝ}
    (hφ : DifferentiableAt ℝ φ z) (hg : gradient φ z ≠ 0)
    (hη : 0 < η) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ m : ℕ, φ (z + (η * γ ^ m) • unitNegGrad φ z) < φ z := by
  have hev := eventually_lt_along_unitNegGrad hφ hg
  have htend₀ : Tendsto (fun m : ℕ ↦ η * γ ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).const_mul η
  have htend_gt : Tendsto (fun m : ℕ ↦ η * γ ^ m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend₀
      (Eventually.of_forall fun m ↦ Set.mem_Ioi.mpr (mul_pos hη (pow_pos hγ₀ m)))
  exact (htend_gt.eventually hev).exists

/-- Finite termination of geometric backtracking along `unitNegGrad φ z`: whenever $\varphi$ is
Fréchet differentiable at $z$, $\eta \ge 0$, and $0 < \gamma < 1$, there exists $m \in \mathbb{N}$
such that $\varphi(z + (\eta \gamma^m)\, v) \le \varphi(z)$. -/
theorem exists_supBacktrack_le {φ : E → ℝ} {z : E} {η γ : ℝ}
    (hφ : DifferentiableAt ℝ φ z) (hη : 0 ≤ η) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ m : ℕ, φ (z + (η * γ ^ m) • unitNegGrad φ z) ≤ φ z := by
  by_cases hg : gradient φ z = 0
  · exact ⟨0, by rw [unitNegGrad_of_gradient_eq_zero hg, smul_zero, add_zero]⟩
  · rcases hη.eq_or_lt with rfl | hη_pos
    · exact ⟨0, by simp⟩
    · obtain ⟨m, hm⟩ := exists_supBacktrack_lt_aux hφ hg hη_pos hγ₀ hγ₁
      exact ⟨m, hm.le⟩

/-- Least backtracking count $m \in \mathbb{N}$ satisfying the target non-increase condition
$\varphi(z + (\eta \gamma^m)\, \mathrm{unitNegGrad}\,\varphi\,z) \le \varphi(z)$ (defaulting to $0$
via `sInf ∅ = 0` on `ℕ` if no such $m$ exists). -/
@[expose]
def supBacktrackCount (φ : E → ℝ) (η γ : ℝ) (z : E) : ℕ :=
  sInf {m : ℕ | φ (z + (η * γ ^ m) • unitNegGrad φ z) ≤ φ z}

/-- Definitional characterization of `supBacktrackCount`. -/
theorem supBacktrackCount_def (φ : E → ℝ) (η γ : ℝ) (z : E) :
    supBacktrackCount φ η γ z =
      sInf {m : ℕ | φ (z + (η * γ ^ m) • unitNegGrad φ z) ≤ φ z} := rfl

/-- Minimality of `supBacktrackCount`: if step $m$ achieves $\varphi(z + (\eta \gamma^m) v) \le
\varphi(z)$, then `supBacktrackCount φ η γ z ≤ m`. -/
theorem supBacktrackCount_le_of_le {φ : E → ℝ} {η γ : ℝ} {z : E} {m : ℕ}
    (hm : φ (z + (η * γ ^ m) • unitNegGrad φ z) ≤ φ z) :
    supBacktrackCount φ η γ z ≤ m := Nat.sInf_le hm

/-- Every step index $k$ strictly preceding `supBacktrackCount φ η γ z` satisfies the strict
backtracking loop guard $\varphi(z) < \varphi(z + (\eta \gamma^k) v)$. -/
theorem lt_of_lt_supBacktrackCount {φ : E → ℝ} {η γ : ℝ} {z : E} {k : ℕ}
    (hk : k < supBacktrackCount φ η γ z) :
    φ z < φ (z + (η * γ ^ k) • unitNegGrad φ z) :=
  not_le.mp fun hle ↦ not_le_of_gt hk (supBacktrackCount_le_of_le hle)

@[simp, grind =]
theorem supBacktrackCount_zero_eta (φ : E → ℝ) (γ : ℝ) (z : E) : supBacktrackCount φ 0 γ z = 0 :=
  Nat.eq_zero_of_le_zero (supBacktrackCount_le_of_le (m := 0) (by simp))

/-- When $\nabla \varphi(z) = 0$, zero contractions are performed. -/
theorem supBacktrackCount_of_gradient_eq_zero {φ : E → ℝ} {z : E} (η γ : ℝ)
    (hg : gradient φ z = 0) : supBacktrackCount φ η γ z = 0 :=
  Nat.eq_zero_of_le_zero (supBacktrackCount_le_of_le (m := 0)
    (by rw [unitNegGrad_of_gradient_eq_zero hg, smul_zero, add_zero]))

/-- Accepted superiorization step length
$\eta \gamma^{\mathrm{supBacktrackCount}(\varphi, \eta, \gamma, z)}$ upon termination of the
backtracking loop at $z$. -/
@[expose]
def supAcceptedEta (φ : E → ℝ) (η γ : ℝ) (z : E) : ℝ := η * γ ^ supBacktrackCount φ η γ z

/-- Definitional characterization of `supAcceptedEta`. -/
theorem supAcceptedEta_def (φ : E → ℝ) (η γ : ℝ) (z : E) :
    supAcceptedEta φ η γ z = η * γ ^ supBacktrackCount φ η γ z := rfl

@[simp, grind =]
theorem supAcceptedEta_zero_eta (φ : E → ℝ) (γ : ℝ) (z : E) : supAcceptedEta φ 0 γ z = 0 := by
  simp [supAcceptedEta]

/-- When $\nabla \varphi(z) = 0$, the accepted step length equals $\eta$ without contraction. -/
theorem supAcceptedEta_of_gradient_eq_zero {φ : E → ℝ} {z : E} (η γ : ℝ)
    (hg : gradient φ z = 0) : supAcceptedEta φ η γ z = η := by
  rw [supAcceptedEta_def, supBacktrackCount_of_gradient_eq_zero η γ hg, pow_zero, mul_one]

/-- Nonnegativity preservation for `supAcceptedEta`: if $\eta \ge 0$ and $\gamma \ge 0$, then
`0 ≤ supAcceptedEta φ η γ z`. -/
theorem supAcceptedEta_nonneg {φ : E → ℝ} {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) (z : E) :
    0 ≤ supAcceptedEta φ η γ z := mul_nonneg hη (pow_nonneg hγ _)

/-- Monotone contraction bound for `supAcceptedEta`: if $\eta \ge 0$ and $0 \le \gamma \le 1$, then
`supAcceptedEta φ η γ z ≤ η`. -/
theorem supAcceptedEta_le {φ : E → ℝ} {η γ : ℝ} (hη : 0 ≤ η) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (z : E) :
    supAcceptedEta φ η γ z ≤ η := mul_le_of_le_one_right hη (pow_le_one₀ hγ₀ hγ₁)

/-- Superiorization perturbation $z \mapsto z + \eta_{\mathrm{acc}} v$ along the normalized negative
gradient `unitNegGrad φ z` with accepted step length `supAcceptedEta φ η γ z`. -/
@[expose]
def supPerturb (φ : E → ℝ) (η γ : ℝ) (z : E) : E :=
  z + supAcceptedEta φ η γ z • unitNegGrad φ z

/-- Definitional characterization of `supPerturb`. -/
theorem supPerturb_def (φ : E → ℝ) (η γ : ℝ) (z : E) :
    supPerturb φ η γ z = z + supAcceptedEta φ η γ z • unitNegGrad φ z := rfl

/-- With zero step length $\eta = 0$, `supPerturb` acts as the identity. -/
@[simp, grind =]
theorem supPerturb_zero_eta (φ : E → ℝ) (γ : ℝ) (z : E) : supPerturb φ 0 γ z = z := by
  simp [supPerturb]

/-- At any stationary point $\nabla \varphi(z) = 0$, `supPerturb` acts as the identity. -/
theorem supPerturb_of_gradient_eq_zero {φ : E → ℝ} {z : E} (η γ : ℝ) (hg : gradient φ z = 0) :
    supPerturb φ η γ z = z := by
  rw [supPerturb_def, unitNegGrad_of_gradient_eq_zero hg, smul_zero, add_zero]

/-- Target-function non-increase guarantee: whenever $\varphi$ is Fréchet differentiable at $z$,
$\eta \ge 0$, and $0 < \gamma < 1$, the perturbed point satisfies
$\varphi(\mathrm{supPerturb}(\varphi, \eta, \gamma, z)) \le \varphi(z)$. -/
theorem supPerturb_apply_le {φ : E → ℝ} {z : E} {η γ : ℝ} (hφ : DifferentiableAt ℝ φ z)
    (hη : 0 ≤ η) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) : φ (supPerturb φ η γ z) ≤ φ z := by
  have hex : ({m : ℕ | φ (z + (η * γ ^ m) • unitNegGrad φ z) ≤ φ z}).Nonempty :=
    exists_supBacktrack_le hφ hη hγ₀ hγ₁
  exact Nat.sInf_mem hex

/-- When $\varphi$ is Fréchet differentiable at $z$ with $\nabla \varphi(z) \neq 0$, $\eta > 0$,
and $0 < \gamma < 1$, `supPerturb` never increases $\varphi$ and a finite contraction count $m$
strictly reduces $\varphi$. -/
theorem supPerturb_apply_lt {φ : E → ℝ} {z : E} {η γ : ℝ} (hφ : DifferentiableAt ℝ φ z)
    (hg : gradient φ z ≠ 0) (hη : 0 < η) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    φ (supPerturb φ η γ z) ≤ φ z ∧ ∃ m : ℕ, φ (z + (η * γ ^ m) • unitNegGrad φ z) < φ z :=
  ⟨supPerturb_apply_le hφ hη.le hγ₀ hγ₁, exists_supBacktrack_lt_aux hφ hg hη hγ₀ hγ₁⟩

end SuperiorizationPerturbation

@[simp, grind =]
theorem unitNegGrad_apply {M : ℕ} (φ : EuclideanSpace ℝ (Fin M) → ℝ)
    (z : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    unitNegGrad φ z j = -(‖gradient φ z‖⁻¹ * gradient φ z j) := by simp [unitNegGrad]

@[simp, grind =]
theorem supPerturb_apply {M : ℕ} (φ : EuclideanSpace ℝ (Fin M) → ℝ) (η γ : ℝ)
    (z : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    supPerturb φ η γ z j = z j + supAcceptedEta φ η γ z * unitNegGrad φ z j := by simp [supPerturb]

/-- Whenever $\varphi : \mathbb{R}^M \to \mathbb{R}$ is Fréchet differentiable at $z$ and
$\nabla \varphi(z) \neq 0$, `unitNegGrad φ z` is a strict descent direction for $\varphi$ at $z$. -/
theorem isDescentDirection_unitNegGrad {M : ℕ} {φ : EuclideanSpace ℝ (Fin M) → ℝ}
    {z : EuclideanSpace ℝ (Fin M)} (hφ : DifferentiableAt ℝ φ z) (hg : gradient φ z ≠ 0) :
    IsDescentDirection φ z (unitNegGrad φ z) := by
  rw [isDescentDirection_iff, inner_gradient_unitNegGrad]
  exact ⟨hφ, neg_lt_zero.mpr (norm_pos_iff.mpr hg)⟩

/-! ### Superiorized Descent Pairs Algorithm (SUP-DPA) -/

private lemma fin_foldl_prod_zero {α : Type*} :
    ∀ (W : ℕ) (f : α → Fin W → α) (g : α × ℝ → Fin W → α × ℝ) (x : α),
      (∀ z q, g (z, 0) q = (f z q, 0)) → Fin.foldl W g (x, 0) = (Fin.foldl W f x, 0)
  | 0, _, _, x, _ => by simp
  | W + 1, f, g, x, hg => by
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
      fin_foldl_prod_zero W (fun z q ↦ f z q.castSucc) (fun s q ↦ g s q.castSucc) x
        (fun z q ↦ hg z q.castSucc), hg _ (Fin.last W)]

private lemma fin_foldl_snd_nonneg {α : Type*} :
    ∀ (W : ℕ) (g : α × ℝ → Fin W → α × ℝ) (s : α × ℝ),
      0 ≤ s.2 → (∀ acc q, 0 ≤ acc.2 → 0 ≤ (g acc q).2) → 0 ≤ (Fin.foldl W g s).2
  | 0, _, s, hs, _ => by simpa using hs
  | W + 1, g, s, hs, hg => by
    rw [Fin.foldl_succ_last]
    exact hg _ (Fin.last W)
      (fin_foldl_snd_nonneg W (fun acc q ↦ g acc q.castSucc) s hs fun acc q hacc ↦
        hg acc q.castSucc hacc)

section SupDpaX

variable {M W : ℕ}
  (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
  (a : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX : ℝ)
  (φX : EuclideanSpace ℝ (Fin M) → ℝ)

/-- Single inner $x$-step of SUP-DPA at equation index $q \in \mathrm{Fin}\,W$, updating the pair
$(x, \eta_x)$ by applying `supPerturb φX ηX γ` followed by `dpaXInnerStep βTilde a t lamX q` and
carrying forward the accepted step length `supAcceptedEta φX ηX γ x`. -/
@[expose]
def supDpaXInner (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    EuclideanSpace ℝ (Fin M) × ℝ :=
  (dpaXInnerStep βTilde a t lamX q (supPerturb φX s.2 γ s.1), supAcceptedEta φX s.2 γ s.1)

/-- Definitional characterization of `supDpaXInner`. -/
theorem supDpaXInner_def (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    supDpaXInner βTilde a t lamX φX γ q s =
      (dpaXInnerStep βTilde a t lamX q (supPerturb φX s.2 γ s.1),
        supAcceptedEta φX s.2 γ s.1) := rfl

@[simp, grind =]
theorem supDpaXInner_fst (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    (supDpaXInner βTilde a t lamX φX γ q s).1 =
      dpaXInnerStep βTilde a t lamX q (supPerturb φX s.2 γ s.1) := rfl

@[simp, grind =]
theorem supDpaXInner_snd (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    (supDpaXInner βTilde a t lamX φX γ q s).2 = supAcceptedEta φX s.2 γ s.1 := rfl

/-- Full sequential inner $x$-sweep of SUP-DPA over $q = 0, \dots, W - 1$, returning
$(x^{\ell + 1}, \eta_x')$. -/
@[expose]
def supDpaXSweep (γ : ℝ) (s : EuclideanSpace ℝ (Fin M) × ℝ) : EuclideanSpace ℝ (Fin M) × ℝ :=
  Fin.foldl W (fun acc q ↦ supDpaXInner βTilde a t lamX φX γ q acc) s

/-- Definitional characterization of `supDpaXSweep`. -/
theorem supDpaXSweep_def (γ : ℝ) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    supDpaXSweep βTilde a t lamX φX γ s =
      Fin.foldl W (fun acc q ↦ supDpaXInner βTilde a t lamX φX γ q acc) s := rfl

/-- `supDpaXSweep` preserves nonnegativity of $\eta_x$ when $\gamma \ge 0$. -/
theorem supDpaXSweep_snd_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {s : EuclideanSpace ℝ (Fin M) × ℝ}
    (hη : 0 ≤ s.2) : 0 ≤ (supDpaXSweep βTilde a t lamX φX γ s).2 :=
  fin_foldl_snd_nonneg W _ s hη fun acc _ hacc ↦ supAcceptedEta_nonneg hacc hγ acc.1

/-- With $\eta_x = 0$, `supDpaXSweep` coincides with `dpaXSweep` and keeps $\eta_x = 0$. -/
theorem supDpaXSweep_zero_eta (γ : ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    supDpaXSweep βTilde a t lamX φX γ (x, 0) = (dpaXSweep βTilde a t lamX x, 0) := by
  rw [supDpaXSweep_def, dpaXSweep_def]
  exact fin_foldl_prod_zero W _ _ x fun z q ↦ by simp [supDpaXInner_def]

end SupDpaX

section SupDpaY

variable {M W : ℕ}
  (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
  (xNext : EuclideanSpace ℝ (Fin M)) (a : Fin W → EuclideanSpace ℝ (Fin M)) (lamY : ℝ)
  (φY : EuclideanSpace ℝ (Fin M) → ℝ)

/-- Single inner $y$-step of SUP-DPA at equation index $q \in \mathrm{Fin}\,W$ given $x^{\ell + 1}$,
updating $(y, \eta_y)$ via `supPerturb φY ηY γ` followed by `dpaYInnerStep β xNext a lamY q`. -/
@[expose]
def supDpaYInner (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    EuclideanSpace ℝ (Fin M) × ℝ :=
  (dpaYInnerStep β xNext a lamY q (supPerturb φY s.2 γ s.1), supAcceptedEta φY s.2 γ s.1)

/-- Definitional characterization of `supDpaYInner`. -/
theorem supDpaYInner_def (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    supDpaYInner β xNext a lamY φY γ q s =
      (dpaYInnerStep β xNext a lamY q (supPerturb φY s.2 γ s.1),
        supAcceptedEta φY s.2 γ s.1) := rfl

@[simp, grind =]
theorem supDpaYInner_fst (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    (supDpaYInner β xNext a lamY φY γ q s).1 =
      dpaYInnerStep β xNext a lamY q (supPerturb φY s.2 γ s.1) := rfl

@[simp, grind =]
theorem supDpaYInner_snd (γ : ℝ) (q : Fin W) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    (supDpaYInner β xNext a lamY φY γ q s).2 = supAcceptedEta φY s.2 γ s.1 := rfl

/-- Full sequential inner $y$-sweep of SUP-DPA over $q = 0, \dots, W - 1$ given $x^{\ell + 1}$,
returning $(y^{\ell + 1}, \eta_y')$. -/
@[expose]
def supDpaYSweep (γ : ℝ) (s : EuclideanSpace ℝ (Fin M) × ℝ) : EuclideanSpace ℝ (Fin M) × ℝ :=
  Fin.foldl W (fun acc q ↦ supDpaYInner β xNext a lamY φY γ q acc) s

/-- Definitional characterization of `supDpaYSweep`. -/
theorem supDpaYSweep_def (γ : ℝ) (s : EuclideanSpace ℝ (Fin M) × ℝ) :
    supDpaYSweep β xNext a lamY φY γ s =
      Fin.foldl W (fun acc q ↦ supDpaYInner β xNext a lamY φY γ q acc) s := rfl

/-- `supDpaYSweep` preserves nonnegativity of $\eta_y$ when $\gamma \ge 0$. -/
theorem supDpaYSweep_snd_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {s : EuclideanSpace ℝ (Fin M) × ℝ}
    (hη : 0 ≤ s.2) : 0 ≤ (supDpaYSweep β xNext a lamY φY γ s).2 :=
  fin_foldl_snd_nonneg W _ s hη fun acc _ hacc ↦ supAcceptedEta_nonneg hacc hγ acc.1

/-- With $\eta_y = 0$, `supDpaYSweep` coincides with `dpaYSweep` and keeps $\eta_y = 0$. -/
theorem supDpaYSweep_zero_eta (γ : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    supDpaYSweep β xNext a lamY φY γ (y, 0) = (dpaYSweep β xNext a lamY y, 0) := by
  rw [supDpaYSweep_def, dpaYSweep_def]
  exact fin_foldl_prod_zero W _ _ y fun z q ↦ by simp [supDpaYInner_def]

end SupDpaY

section SupDpaOuter

variable {M W : ℕ}
  (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
  (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
  (a : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
  (φX φY : EuclideanSpace ℝ (Fin M) → ℝ)

/-- One full outer iteration of SUP-DPA updating the joint state
$((x^\ell, y^\ell), (\eta_x^\ell, \eta_y^\ell))$ to
$((x^{\ell + 1}, y^{\ell + 1}), (\eta_x^{\ell + 1}, \eta_y^{\ell + 1}))$. -/
@[expose]
def supDpaStep (γ : ℝ)
    (s : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) :
    (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ) :=
  let xRes := supDpaXSweep βTilde a t lamX φX γ (s.1.1, s.2.1)
  let yRes := supDpaYSweep β xRes.1 a lamY φY γ (s.1.2, s.2.2)
  ((xRes.1, yRes.1), (xRes.2, yRes.2))

/-- Definitional characterization of `supDpaStep`. -/
theorem supDpaStep_def (γ : ℝ)
    (s : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) :
    supDpaStep β βTilde a t lamX lamY φX φY γ s =
      let xRes := supDpaXSweep βTilde a t lamX φX γ (s.1.1, s.2.1)
      let yRes := supDpaYSweep β xRes.1 a lamY φY γ (s.1.2, s.2.2)
      ((xRes.1, yRes.1), (xRes.2, yRes.2)) := rfl

@[simp, grind =]
theorem supDpaStep_fst (γ : ℝ)
    (s : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) :
    (supDpaStep β βTilde a t lamX lamY φX φY γ s).1 =
      let xRes := supDpaXSweep βTilde a t lamX φX γ (s.1.1, s.2.1)
      (xRes.1, (supDpaYSweep β xRes.1 a lamY φY γ (s.1.2, s.2.2)).1) := rfl

@[simp, grind =]
theorem supDpaStep_snd (γ : ℝ)
    (s : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) :
    (supDpaStep β βTilde a t lamX lamY φX φY γ s).2 =
      let xRes := supDpaXSweep βTilde a t lamX φX γ (s.1.1, s.2.1)
      (xRes.2, (supDpaYSweep β xRes.1 a lamY φY γ (s.1.2, s.2.2)).2) := rfl

/-- Sequence of outer states $((x^\ell, y^\ell), (\eta_x^\ell, \eta_y^\ell))_{\ell \in \mathbb{N}}$
generated by SUP-DPA starting from $s_0 = ((x^0, y^0), (\eta_x^0, \eta_y^0))$. -/
@[expose]
def supDpaIter (γ : ℝ)
    (s₀ : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) :
    ℕ → (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)
  | 0 => s₀
  | ℓ + 1 => supDpaStep β βTilde a t lamX lamY φX φY γ
      (supDpaIter γ s₀ ℓ)

@[simp, grind =]
theorem supDpaIter_zero (γ : ℝ)
    (s₀ : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) :
    supDpaIter β βTilde a t lamX lamY φX φY γ s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem supDpaIter_succ (γ : ℝ)
    (s₀ : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) (ℓ : ℕ) :
    supDpaIter β βTilde a t lamX lamY φX φY γ s₀ (ℓ + 1) =
      supDpaStep β βTilde a t lamX lamY φX φY γ
        (supDpaIter β βTilde a t lamX lamY φX φY γ s₀ ℓ) := rfl

/-- Equivalence between `supDpaIter` and `Function.iterate` of `supDpaStep`. -/
theorem supDpaIter_def (γ : ℝ)
    (s₀ : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)) (ℓ : ℕ) :
    supDpaIter β βTilde a t lamX lamY φX φY γ s₀ ℓ =
      (supDpaStep β βTilde a t lamX lamY φX φY γ)^[ℓ] s₀ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [supDpaIter_succ, ih, Function.iterate_succ_apply']

/-- `supDpaIter` preserves nonnegativity of both step lengths $(\eta_x^\ell, \eta_y^\ell)$ across
all outer iterations $\ell \in \mathbb{N}$ when $\gamma \ge 0$. -/
theorem supDpaIter_eta_nonneg {γ : ℝ} (hγ : 0 ≤ γ)
    {s₀ : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) × (ℝ × ℝ)}
    (hηX : 0 ≤ s₀.2.1) (hηY : 0 ≤ s₀.2.2) (ℓ : ℕ) :
    0 ≤ (supDpaIter β βTilde a t lamX lamY φX φY γ s₀ ℓ).2.1 ∧
      0 ≤ (supDpaIter β βTilde a t lamX lamY φX φY γ s₀ ℓ).2.2 := by
  induction ℓ with
  | zero => exact ⟨hηX, hηY⟩
  | succ ℓ ih =>
    rw [supDpaIter_succ, supDpaStep_snd]
    exact ⟨supDpaXSweep_snd_nonneg βTilde a t lamX φX hγ ih.1,
      supDpaYSweep_snd_nonneg β _ a lamY φY hγ ih.2⟩

/-- When initialized with zero superiorization step lengths $(\eta_x, \eta_y) = (0, 0)$, one outer
step of SUP-DPA produces the exact unperturbed `dpaStep` iterate and leaves $(\eta_x, \eta_y) =
(0, 0)$. -/
theorem supDpaStep_zero_eta_eq_dpaStep (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    supDpaStep β βTilde a t lamX lamY φX φY γ (p, (0, 0)) =
      (dpaStep β βTilde a t lamX lamY p, (0, 0)) := by
  simp only [supDpaStep_def, supDpaXSweep_zero_eta, supDpaYSweep_zero_eta, dpaStep_def]

/-- With initial superiorization step lengths $(\eta_x^0, \eta_y^0) = (0, 0)$, the entire SUP-DPA
trajectory coincides at every outer iteration $\ell \in \mathbb{N}$ with the unperturbed `dpaIter`
trajectory while keeping $(\eta_x^\ell, \eta_y^\ell) = (0, 0)$. -/
theorem supDpaIter_zero_eta_eq_dpaIter (γ : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (ℓ : ℕ) :
    supDpaIter β βTilde a t lamX lamY φX φY γ (p₀, (0, 0)) ℓ =
      (dpaIter β βTilde a t lamX lamY p₀ ℓ, (0, 0)) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [supDpaIter_succ, ih, supDpaStep_zero_eta_eq_dpaStep, dpaIter_succ]

end SupDpaOuter

/-! ### Multiplicative absorbance noise, stopping residual, and relative reconstruction error -/

/-- Multiplicative absorbance measurement noise model $b_{\mathrm{mes}} = b_{\mathrm{ori}}
(1 + \mathrm{randVal} \cdot u)$ for noise level $u \in \mathbb{R}$ and random perturbation sample
$\mathrm{randVal} \in \mathbb{R}$. -/
@[expose]
def noisyAbsorbance (bOri randVal u : ℝ) : ℝ := bOri * (1 + randVal * u)

/-- Definitional characterization of `noisyAbsorbance`. -/
theorem noisyAbsorbance_def (bOri randVal u : ℝ) :
    noisyAbsorbance bOri randVal u = bOri * (1 + randVal * u) := rfl

/-- At zero noise level $u = 0$, `noisyAbsorbance` equals the unperturbed absorbance `bOri`. -/
@[simp, grind =]
theorem noisyAbsorbance_zero_noise (bOri randVal : ℝ) :
    noisyAbsorbance bOri randVal 0 = bOri := by simp [noisyAbsorbance]

/-- Whenever $|\mathrm{randVal}| \le 1$ and $u \ge 0$, the absolute measurement perturbation is
bounded by $|b_{\mathrm{ori}}| u$. -/
theorem abs_noisyAbsorbance_sub_le {bOri randVal u : ℝ} (hrand : |randVal| ≤ 1) (hu : 0 ≤ u) :
    |noisyAbsorbance bOri randVal u - bOri| ≤ |bOri| * u := by
  have hsub : noisyAbsorbance bOri randVal u - bOri = bOri * (randVal * u) := by
    rw [noisyAbsorbance_def]; ring
  rw [hsub, abs_mul, abs_mul, abs_of_nonneg hu]
  nlinarith [mul_le_mul_of_nonneg_right hrand (by positivity : 0 ≤ |bOri| * u)]

/-- Summed norm residual $\sum_{k=1}^W \|b^k - \beta_k(x, y)\|$ used as the algorithmic stopping
criterion for DPA and SUP-DPA. -/
@[expose]
def stoppingResidual {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (x y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ k, ‖b k - β k (x, y)‖

/-- Definitional characterization of `stoppingResidual`. -/
theorem stoppingResidual_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (x y : EuclideanSpace ℝ (Fin M)) :
    stoppingResidual β b x y = ∑ k, ‖b k - β k (x, y)‖ := rfl

/-- `stoppingResidual` is everywhere nonnegative. -/
theorem stoppingResidual_nonneg {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (x y : EuclideanSpace ℝ (Fin M)) :
    0 ≤ stoppingResidual β b x y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The stopping-criterion residual vanishes at $(x, y)$ if and only if $(x, y)$ solves the coupled
nonlinear system (`IsNonlinearSystemSol β b x y`). -/
@[simp, grind =]
theorem stoppingResidual_eq_zero_iff {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {x y : EuclideanSpace ℝ (Fin M)} :
    stoppingResidual β b x y = 0 ↔ IsNonlinearSystemSol β b x y := by
  rw [stoppingResidual_def, isNonlinearSystemSol_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [Finset.mem_univ, norm_eq_zero, sub_eq_zero, forall_true_left]
  exact forall_congr' fun _ ↦ eq_comm

/-- Relative Euclidean reconstruction error $\|x_{\mathrm{rec}} - x_{\mathrm{act}}\|_2 /
\|x_{\mathrm{act}}\|_2$ on `EuclideanSpace ℝ (Fin M)`. -/
@[expose]
def relativeError {M : ℕ} (xRec xAct : EuclideanSpace ℝ (Fin M)) : ℝ := ‖xRec - xAct‖ / ‖xAct‖

/-- Definitional characterization of `relativeError`. -/
theorem relativeError_def {M : ℕ} (xRec xAct : EuclideanSpace ℝ (Fin M)) :
    relativeError xRec xAct = ‖xRec - xAct‖ / ‖xAct‖ := rfl

@[simp, grind =]
theorem relativeError_self {M : ℕ} (xAct : EuclideanSpace ℝ (Fin M)) :
    relativeError xAct xAct = 0 := by simp [relativeError]

/-- `relativeError` is everywhere nonnegative. -/
theorem relativeError_nonneg {M : ℕ} (xRec xAct : EuclideanSpace ℝ (Fin M)) :
    0 ≤ relativeError xRec xAct := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For any nonzero ground-truth vector $x_{\mathrm{act}} \neq 0$, `relativeError xRec xAct = 0`
if and only if $x_{\mathrm{rec}} = x_{\mathrm{act}}$. -/
theorem relativeError_eq_zero_iff {M : ℕ} {xRec xAct : EuclideanSpace ℝ (Fin M)}
    (hxAct : xAct ≠ 0) : relativeError xRec xAct = 0 ↔ xRec = xAct := by
  rw [relativeError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact or_iff_left hxAct

/-- Scale invariance of `relativeError`: multiplying both reconstructed and actual vectors by any
nonzero scalar $c \neq 0$ leaves the relative error unchanged. -/
theorem relativeError_smul {M : ℕ} {c : ℝ} (hc : c ≠ 0) (xRec xAct : EuclideanSpace ℝ (Fin M)) :
    relativeError (c • xRec) (c • xAct) = relativeError xRec xAct := by
  rw [relativeError_def, relativeError_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-! ### Non-vacuity witness on a $2 \times 2$ pixel grid -/

private lemma sum_fin2_prod (F : Fin 2 × Fin 2 → ℝ) :
    (∑ p : Fin 2 × Fin 2, F p) = F (0, 0) + F (0, 1) + F (1, 0) + F (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

private lemma finClampSucc_fin2_zero : finClampSucc (0 : Fin 2) = 1 := by ext; decide
private lemma finClampSucc_fin2_one : finClampSucc (1 : Fin 2) = 1 := by ext; decide

private lemma smoothedGridTV_fin2_eq (ε : ℝ) (W : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    smoothedGridTV ε W =
      Real.sqrt ((W (0, 0) - W (1, 0)) ^ 2 + (W (0, 0) - W (0, 1)) ^ 2 + ε) +
      Real.sqrt ((W (0, 1) - W (1, 1)) ^ 2 + ε) +
      Real.sqrt ((W (1, 0) - W (1, 1)) ^ 2 + ε) + Real.sqrt ε := by
  rw [smoothedGridTV_def, sum_fin2_prod]
  simp only [finClampSucc_fin2_zero, finClampSucc_fin2_one, sub_self]; norm_num

private lemma hasFDerivAt_fin2_diff_sq (p q : Fin 2 × Fin 2)
    (Z : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    HasFDerivAt (fun W : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ (W p - W q) ^ 2)
      ((Z p - Z q) • (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 × Fin 2 ↦ ℝ) p -
          PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 × Fin 2 ↦ ℝ) q) +
        (Z p - Z q) • (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 × Fin 2 ↦ ℝ) p -
          PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 × Fin 2 ↦ ℝ) q)) Z := by
  have hL :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 × Fin 2 ↦ ℝ) p).hasFDerivAt (x := Z)).sub
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 × Fin 2 ↦ ℝ) q).hasFDerivAt (x := Z))
  have hfn : (fun W : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ (W p - W q) ^ 2) =
      fun W ↦ (W p - W q) * (W p - W q) := funext fun W ↦ sq (W p - W q)
  rw [hfn]; exact hL.mul hL

/-- Concrete $2 \times 2$ pixel-grid witness exhibiting a non-constant image $Z$ with strictly
positive Total Variation, Fréchet differentiability and nonzero gradient of the smoothed TV prior at
$\varepsilon = 10^{-5}$, and strict target-function reduction under one superiorization perturbation
step with initial step length $\eta = 1$ and contraction factor $\gamma = 999 / 1000$. -/
theorem exists_smoothedGridTV_supPerturb_strict_decrease_fin2 :
    ∃ Z : EuclideanSpace ℝ (Fin 2 × Fin 2), (∃ p q : Fin 2 × Fin 2, Z p ≠ Z q) ∧
      0 < gridTV Z ∧ DifferentiableAt ℝ (smoothedGridTV (10⁻¹ ^ 5)) Z ∧
      gradient (smoothedGridTV (10⁻¹ ^ 5)) Z ≠ 0 ∧
      smoothedGridTV (10⁻¹ ^ 5) (supPerturb (smoothedGridTV (10⁻¹ ^ 5)) 1 (999 / 1000) Z) <
        smoothedGridTV (10⁻¹ ^ 5) Z := by
  let ε : ℝ := 10⁻¹ ^ 5
  have hε : 0 < ε := by positivity
  let Z : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ if p.1.1 = 0 then (2 : ℝ) else 0)
  let S : ℝ := Real.sqrt (4 + ε)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let g : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ if p.1.1 = 0 then 2 / S else -(2 / S))
  have hgrad : gradient (smoothedGridTV ε) Z = g := by
    apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
    rw [funext (smoothedGridTV_fin2_eq ε)]
    have ht1 := (((hasFDerivAt_fin2_diff_sq (0, 0) (1, 0) Z).add
      (hasFDerivAt_fin2_diff_sq (0, 0) (0, 1) Z)).add_const ε).sqrt
        (by dsimp only [Pi.add_apply, Z]; norm_num [ε])
    have ht2 := ((hasFDerivAt_fin2_diff_sq (0, 1) (1, 1) Z).add_const ε).sqrt
      (by dsimp only [Z]; norm_num [ε])
    have ht3 := ((hasFDerivAt_fin2_diff_sq (1, 0) (1, 1) Z).add_const ε).sqrt
      (by dsimp only [Z]; norm_num [ε])
    have ht4 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ Real.sqrt ε)
        (0 : EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] ℝ) Z := hasFDerivAt_const (Real.sqrt ε) Z
    convert ((ht1.add ht2).add ht3).add ht4 using 1; ext W
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_fin2_prod]
    simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul, PiLp.proj_apply,
      RCLike.inner_apply, conj_trivial, Pi.add_apply, Z, g, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero]
    have h4ε : (2 - (0 : ℝ)) ^ 2 + (2 - 2) ^ 2 + ε = 4 + ε := by ring
    have h4ε' : (2 - (0 : ℝ)) ^ 2 + ε = 4 + ε := by ring
    rw [h4ε, h4ε']
    have hSeq : Real.sqrt (4 + ε) = S := rfl
    rw [hSeq]; field_simp [hS.ne']; ring
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hc : g (0, 0) = 0 := by rw [hg0]; rfl
    change 2 / S = 0 at hc; linarith [div_pos (zero_lt_two' ℝ) hS]
  have hgnorm : ‖g‖ = 4 / S := by
    have hsq : ‖g‖ ^ 2 = (4 / S) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, sum_fin2_prod]
      simp only [RCLike.inner_apply, conj_trivial, g, Fin.val_zero, Fin.val_one, ↓reduceIte,
        one_ne_zero]; ring
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq, norm_nonneg g,
      div_pos (by norm_num : (0 : ℝ) < 4) hS]
  let Z₁ : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    Z + (1 * (999 / 1000 : ℝ) ^ (0 : ℕ)) • unitNegGrad (smoothedGridTV ε) Z
  have hZ₁_coord : ∀ p : Fin 2 × Fin 2,
      Z₁ p = if p.1.1 = 0 then (3 / 2 : ℝ) else (1 / 2 : ℝ) := fun p ↦ by
    change Z p + (1 * (999 / 1000 : ℝ) ^ (0 : ℕ)) * (-(‖gradient (smoothedGridTV ε) Z‖⁻¹ *
      gradient (smoothedGridTV ε) Z p)) = _
    rw [hgrad, hgnorm]
    change (if p.1.1 = 0 then (2 : ℝ) else 0) +
      1 * 1 * (-((4 / S)⁻¹ * (if p.1.1 = 0 then 2 / S else -(2 / S)))) = _
    split_ifs <;> field_simp [hS.ne'] <;> ring
  have hdec₀ : smoothedGridTV ε Z₁ < smoothedGridTV ε Z := by
    rw [smoothedGridTV_fin2_eq, smoothedGridTV_fin2_eq,
      hZ₁_coord (0, 0), hZ₁_coord (0, 1), hZ₁_coord (1, 0), hZ₁_coord (1, 1)]
    simp only [Z, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]; ring_nf
    linarith [Real.sqrt_lt_sqrt (by positivity : 0 ≤ 1 + ε) (by linarith : 1 + ε < 4 + ε)]
  have hcnt : supBacktrackCount (smoothedGridTV ε) 1 (999 / 1000) Z = 0 :=
    Nat.eq_zero_of_le_zero (supBacktrackCount_le_of_le (m := 0) hdec₀.le)
  have hpert : supPerturb (smoothedGridTV ε) 1 (999 / 1000) Z = Z₁ := by
    rw [supPerturb_def, supAcceptedEta_def, hcnt]
  refine ⟨Z, ⟨(0, 0), (1, 0), by simp [Z]⟩, ?_,
    (differentiable_smoothedGridTV hε).differentiableAt, hgrad ▸ hg_ne, hpert ▸ hdec₀⟩
  rw [← smoothedGridTV_zero_eps, smoothedGridTV_fin2_eq]
  simp only [Z, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (2 - 0) ^ 2 + (2 - 2) ^ 2 + 0),
    Real.sqrt_nonneg ((2 - (0 : ℝ)) ^ 2 + 0), Real.sqrt_nonneg (((0 : ℝ) - 0) ^ 2 + 0),
    Real.sqrt_nonneg (0 : ℝ)]

end

end Papers.arxiv_2405_08635
