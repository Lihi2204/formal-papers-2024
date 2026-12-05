module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14108.MainTheorem
public import Papers.arxiv_2409_14108.TwoDimLowerBound

/-!
# $(L^p, L^q)$ Stability Constants and Minimal Constant for $2 \times 2$ Complex Systems

This module completes the formalization of Section 4 of `arXiv:2409.14108`,
combining the $2 \times 2$ Jordan normal form exponential-expansion bounds with the main
$(L^p, L^q)$ Hyers–Ulam stability theorem and the lower bound theorem to establish explicit HUS
constants for $2 \times 2$ complex autonomous linear systems $x' = A x$ on $[0, \infty)$ and
sharpness for diagonal systems.

## Main declarations

- `Papers.arxiv_2409_14108.cor2_diag`: Corollary 2 (`\label{Lpqlinear2}`, item (i)), showing that
  when $M^{-1} A M = \mathrm{diag}(\mu_1, \mu_2)$ and $x' = A x$ admits an exponential expansion,
  $\Re(\mu_1) > 0$, $\Re(\mu_2) > 0$, and
  $L = \|M\|_\infty \|M^{-1}\|_\infty (r \min\{\Re(\mu_1), \Re(\mu_2)\})^{-1/r}$ is an
  $(L^p, L^q)$ HUS constant.
- `Papers.arxiv_2409_14108.cor2_jordan`: Corollary 2 (`\label{Lpqlinear2}`, item (ii)), showing
  that when $M^{-1} A M = \begin{pmatrix} \nu & 1 \\ 0 & \nu \end{pmatrix}$ and $x' = A x$ admits
  an exponential expansion, $\Re(\nu) > 0$ and for every $0 < \delta < \min\{1, \Re(\nu)\}$,
  $L = \|M\|_\infty \|M^{-1}\|_\infty \frac{e^{\delta - 1}}{\delta} (r(\Re(\nu) - \delta))^{-1/r}$
  is an $(L^p, L^q)$ HUS constant.
- `Papers.arxiv_2409_14108.cor2_twoDim_linear`: existential $(L^p, L^q)$ Hyers–Ulam stability
  from Corollary 2 for any invertible $A \in \mathbb{C}^{2 \times 2}$
  admitting an exponential expansion on $[0, \infty)$.
- `Papers.arxiv_2409_14108.example4_upper_hus_constant` and
  `Papers.arxiv_2409_14108.example4_minimal_hus_constant`: Example 4, proving
  that $L = 1 / \min\{\mu_1, \mu_2\}$ is the minimal $(L^p, L^p)$ HUS constant for the diagonal
  system $x' = \mathrm{diag}(\mu_1, \mu_2) x$ with $\mu_1, \mu_2 > 0$ and $p \in [1, \infty]$.
- `Papers.arxiv_2409_14108.example4_eq_opNorm_inv` and
  `Papers.arxiv_2409_14108.example4_minimal_hus_constant_opNorm_inv`: Remark 6, identifying the
  minimal HUS constant $1 / \min\{\mu_1, \mu_2\}$ with $\|A^{-1}\|_\infty$.

## Source correspondence

Corresponds to Section 4, Corollary 2 (`\label{Lpqlinear2}`, lines 596–620), Example 4
(`\label{ex3}`, lines 712–742), and Remark 6 (lines 744–749) of `arXiv:2409.14108`, proved under
standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_14108

/-! ### 1. Corollary 2: Explicit $(L^p, L^q)$ HUS constants for $2 \times 2$ systems -/

section CorollaryTwo

/-- **Corollary 2** (`\label{Lpqlinear2}`, item (i)) of `arXiv:2409.14108`: if
$1 \le q \le p \le \infty$, $x' = A x$ ($A \in \mathbb{C}^{2 \times 2}$) admits an
exponential expansion on $[0, \infty)$, and $M^{-1} A M = \mathrm{diag}(\mu_1, \mu_2)$ for an
invertible $M \in \mathbb{C}^{2 \times 2}$, then $\Re(\mu_1) > 0$, $\Re(\mu_2) > 0$, and
$$L = \|M\|_\infty \|M^{-1}\|_\infty (r \min\{\Re(\mu_1), \Re(\mu_2)\})^{-1/r}$$
is an $(L^p, L^q)$ Hyers–Ulam stability constant for $x' = A x$ on $[0, \infty)$. -/
theorem cor2_diag {A M : Mat2C} {p q : ℝ≥0∞} {μ₁ μ₂ : ℂ}
    (hq : 1 ≤ q) (hqp : q ≤ p)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    (hM : IsUnit M) (hconj : M⁻¹ * A * M = diagMat2 μ₁ μ₂) :
    0 < μ₁.re ∧ 0 < μ₂.re ∧
      IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 A) (fun _ _ ↦ 0) p q
        (matInfNorm M * matInfNorm M⁻¹ * expKernelNorm (min μ₁.re μ₂.re) (youngExp p q)) := by
  obtain ⟨hμ₁, hμ₂, hExpWith⟩ := hasExpExpansionWith_of_conj_diagMat2 hM hconj hexp
  exact ⟨hμ₁, hμ₂,
    (linear_expansion_husConstant hq hqp continuousOn_const hExpWith).toIsHUSConstant⟩

/-- **Corollary 2** (`\label{Lpqlinear2}`, item (ii)) of `arXiv:2409.14108`: if
$1 \le q \le p \le \infty$, $x' = A x$ ($A \in \mathbb{C}^{2 \times 2}$) admits an
exponential expansion on $[0, \infty)$, and
$M^{-1} A M = \begin{pmatrix} \nu & 1 \\ 0 & \nu \end{pmatrix}$ for an invertible
$M \in \mathbb{C}^{2 \times 2}$, then $\Re(\nu) > 0$, and for every
$0 < \delta < \min\{1, \Re(\nu)\}$,
$$L = \|M\|_\infty \|M^{-1}\|_\infty \frac{e^{\delta - 1}}{\delta}
  (r (\Re(\nu) - \delta))^{-1/r}$$
is an $(L^p, L^q)$ Hyers–Ulam stability constant for $x' = A x$ on $[0, \infty)$. -/
theorem cor2_jordan {A M : Mat2C} {p q : ℝ≥0∞} {ν : ℂ}
    (hq : 1 ≤ q) (hqp : q ≤ p)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    (hM : IsUnit M) (hconj : M⁻¹ * A * M = jordanMat2 ν) :
    0 < ν.re ∧ ∀ δ : ℝ, 0 < δ → δ < min 1 ν.re →
      IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 A) (fun _ _ ↦ 0) p q
        (matInfNorm M * matInfNorm M⁻¹ * (Real.exp (δ - 1) / δ) *
          expKernelNorm (ν.re - δ) (youngExp p q)) := by
  obtain ⟨hν, hExpWith⟩ := hasExpExpansionWith_of_conj_jordanMat2 hM hconj hexp
  refine ⟨hν, fun δ hδ0 hδ_min ↦ ?_⟩
  exact (linear_expansion_husConstant hq hqp continuousOn_const
    (hExpWith δ hδ0 hδ_min)).toIsHUSConstant

/-- **Corollary 2** (`\label{Lpqlinear2}`, existence) of `arXiv:2409.14108`: if
$1 \le q \le p \le \infty$, $A \in \mathbb{C}^{2 \times 2}$ is invertible, and $x' = A x$ admits
an exponential expansion on $[0, \infty)$, then $x' = A x$ admits $(L^p, L^q)$ Hyers–Ulam
stability on $[0, \infty)$. -/
theorem cor2_twoDim_linear {A : Mat2C} {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hA : IsUnit A)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A)) :
    HasLpqHyersUlamStability (fun _ : ℝ ↦ toRealCLM2 A) (fun _ _ ↦ 0) p q := by
  obtain ⟨M, hM, hform⟩ := exists_conj_eq_diag_or_jordan_of_isUnit hA
  rcases hform with ⟨μ₁, μ₂, _, _, hconj⟩ | ⟨ν, _, hconj⟩
  · obtain ⟨_, _, hL⟩ := cor2_diag hq hqp hexp hM hconj
    exact ⟨_, hL⟩
  · obtain ⟨hν, hL⟩ := cor2_jordan hq hqp hexp hM hconj
    have hmin_pos : 0 < min 1 ν.re := lt_min zero_lt_one hν
    exact ⟨_, hL (min 1 ν.re / 2) (half_pos hmin_pos) (half_lt_self hmin_pos)⟩

/-- Existential $(L^p, L^q)$ Hyers–Ulam stability from **Corollary 2** (`\label{Lpqlinear2}`,
item (i)) in the diagonalizable case $M^{-1} A M = \mathrm{diag}(\mu_1, \mu_2)$. -/
theorem cor2_diag_hasLpqHyersUlamStability {A M : Mat2C} {p q : ℝ≥0∞} {μ₁ μ₂ : ℂ}
    (hq : 1 ≤ q) (hqp : q ≤ p)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    (hM : IsUnit M) (hconj : M⁻¹ * A * M = diagMat2 μ₁ μ₂) :
    HasLpqHyersUlamStability (fun _ : ℝ ↦ toRealCLM2 A) (fun _ _ ↦ 0) p q :=
  ⟨_, (cor2_diag hq hqp hexp hM hconj).2.2⟩

/-- Existential $(L^p, L^q)$ Hyers–Ulam stability from **Corollary 2** (`\label{Lpqlinear2}`,
item (ii)) in the Jordan-block case
$M^{-1} A M = \begin{pmatrix} \nu & 1 \\ 0 & \nu \end{pmatrix}$. -/
theorem cor2_jordan_hasLpqHyersUlamStability {A M : Mat2C} {p q : ℝ≥0∞} {ν : ℂ}
    (hq : 1 ≤ q) (hqp : q ≤ p)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    (hM : IsUnit M) (hconj : M⁻¹ * A * M = jordanMat2 ν) :
    HasLpqHyersUlamStability (fun _ : ℝ ↦ toRealCLM2 A) (fun _ _ ↦ 0) p q := by
  obtain ⟨hν, hL⟩ := cor2_jordan hq hqp hexp hM hconj
  have hmin_pos : 0 < min 1 ν.re := lt_min zero_lt_one hν
  exact ⟨_, hL (min 1 ν.re / 2) (half_pos hmin_pos) (half_lt_self hmin_pos)⟩

end CorollaryTwo

/-! ### 2. Example 4 and Remark 6: Minimal HUS constant for diagonal systems -/

section ExampleFourAndRemarkSix

private lemma matInfNorm_one : matInfNorm (1 : Mat2C) = 1 := by
  simp [matInfNorm_def]

private lemma youngExp_eq_one {p : ℝ≥0∞} (hp : 1 ≤ p) : youngExp p p = 1 := by
  rw [youngExp_def, ENNReal.add_sub_cancel_right
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne'), inv_one]

/-- Explicit $(L^p, L^q)$ HUS constant $(r \min\{\mu_1, \mu_2\})^{-1/r}$ for the diagonal system
$x' = \mathrm{diag}(\mu_1, \mu_2) x$ with $\mu_1, \mu_2 > 0$ and $1 \le q \le p \le \infty$,
obtained from **Corollary 2** (`\label{Lpqlinear2}`, item (i)) with $M = I_2$. -/
theorem example4_hus_constant_lpq {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) :
    IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
      (fun _ _ ↦ 0) p q (expKernelNorm (min μ₁ μ₂) (youngExp p q)) := by
  let A : Mat2C := diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)
  have hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A) := hasExpExpansion_diagMat2_of_pos hμ₁ hμ₂
  have hconj : (1 : Mat2C)⁻¹ * A * (1 : Mat2C) = diagMat2 (μ₁ : ℂ) (μ₂ : ℂ) := by
    simp [A]
  obtain ⟨_, _, hL⟩ := cor2_diag hq hqp hexp isUnit_one hconj
  have hconst :
      matInfNorm (1 : Mat2C) * matInfNorm ((1 : Mat2C)⁻¹) *
        expKernelNorm (min (μ₁ : ℂ).re (μ₂ : ℂ).re) (youngExp p q) =
      expKernelNorm (min μ₁ μ₂) (youngExp p q) := by
    rw [inv_one, matInfNorm_one, one_mul, one_mul, Complex.ofReal_re, Complex.ofReal_re]
  rwa [hconst] at hL

/-- Upper bound in **Example 4** of `arXiv:2409.14108`: for the diagonal system
$x' = \mathrm{diag}(\mu_1, \mu_2) x$ with $\mu_1, \mu_2 > 0$ and any $p \in [1, \infty]$,
$L = 1 / \min\{\mu_1, \mu_2\}$ is an $(L^p, L^p)$ Hyers–Ulam stability constant on $[0, \infty)$. -/
theorem example4_upper_hus_constant {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
      (fun _ _ ↦ 0) p p (1 / min μ₁ μ₂) := by
  have hL := example4_hus_constant_lpq hμ₁ hμ₂ hp le_rfl
  rwa [youngExp_eq_one hp, expKernelNorm_one] at hL

/-- **Example 4** of `arXiv:2409.14108`: for the diagonal system
$x' = \mathrm{diag}(\mu_1, \mu_2) x$ with $\mu_1, \mu_2 > 0$ and any $p \in [1, \infty]$,
$L = 1 / \min\{\mu_1, \mu_2\}$ is the minimal $(L^p, L^p)$ Hyers–Ulam stability constant on
$[0, \infty)$. -/
theorem example4_minimal_hus_constant {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
      (fun _ _ ↦ 0) p p (1 / min μ₁ μ₂) ∧
    ∀ L' : ℝ,
      IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
        (fun _ _ ↦ 0) p p L' →
      1 / min μ₁ μ₂ ≤ L' :=
  ⟨example4_upper_hus_constant hμ₁ hμ₂ hp, fun _ hL ↦ example4_hus_constant_ge hμ₁ hμ₂ hp hL⟩

/-- **Remark 6** of `arXiv:2409.14108`: for $A = \mathrm{diag}(\mu_1, \mu_2)$ with
$\mu_1, \mu_2 > 0$, the minimal HUS constant $1 / \min\{\mu_1, \mu_2\}$ in Example 4 coincides
with the operator $\infty$-norm $\|A^{-1}\|_\infty$. -/
theorem example4_eq_opNorm_inv {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    1 / min μ₁ μ₂ = ‖toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ))⁻¹‖ := by
  rw [opNorm_toRealCLM2_eq, matInfNorm_inv_diagMat2_of_pos hμ₁ hμ₂]

/-- Combined form of **Example 4** and **Remark 6** of `arXiv:2409.14108`:
$\|A^{-1}\|_\infty$ is the minimal $(L^p, L^p)$ Hyers–Ulam stability constant for
$x' = \mathrm{diag}(\mu_1, \mu_2) x$ when $\mu_1, \mu_2 > 0$ and $p \in [1, \infty]$. -/
theorem example4_minimal_hus_constant_opNorm_inv {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
      (fun _ _ ↦ 0) p p ‖toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ))⁻¹‖ ∧
    ∀ L' : ℝ,
      IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
        (fun _ _ ↦ 0) p p L' →
      ‖toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ))⁻¹‖ ≤ L' := by
  rw [← example4_eq_opNorm_inv hμ₁ hμ₂]
  exact example4_minimal_hus_constant hμ₁ hμ₂ hp

end ExampleFourAndRemarkSix

end Papers.arxiv_2409_14108
