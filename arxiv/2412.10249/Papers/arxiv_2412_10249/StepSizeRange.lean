module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Step-Size Reparameterization and Admissible Contraction Range

This module formalizes the step-size reparameterizations and admissible contraction ranges for the
normalized primal-dual SAGA convergence factor in `namespace Papers.arxiv_2412_10249`.

Given operator norm constants $L, \bar{L}_p, \bar{L} \in \mathbb{R}$ and discrete sampling
probabilities $p = (p_i)_{i=1}^n$, reparameterizing the primal-dual step size $\sigma > 0$ via
$\eta = \sigma / (1 + \sigma) \in (0, 1)$ expresses the one-step Lyapunov contraction factor as
$\theta_{a,b}(\eta) = \max(\phi_{a,b}(\eta), \psi_{a,b}(\eta))$ and, after the $(c, \rho)$ change
of variables, as $\theta_{c,\rho}(\eta) = \max(\phi_{c,\rho}(\eta), \psi_{c,\rho}(\eta))$. We prove
the necessary bound $b\bar{L}^2 < c$ for $\phi_{a,b}(\eta) < 1$ and the exact open interval of
admissible step sizes $\theta_{c,\rho}(\eta) < 1$.

## Main declarations

* `stepEta`, `stepSigma`: mutually inverse step-size reparameterizations
  $\eta = \sigma / (1 + \sigma) \in (0, 1)$ and $\sigma = \eta / (1 - \eta) > 0$.
* `minProb`: minimum entry $\min_i p_i$ of a nonempty finite probability vector, with
  `minProb_pos` and `sqrt_minProb`.
* `cBar`, `cParam`, `convPhiAB`, `convPsiAB`, `convThetaAB`: $(a, b)$-parameterized convergence
  factor components, equivalence with the $\sigma$-formulation (`convThetaAB_stepEta`), and
  necessary condition on $b$ (`one_le_convPhiAB_of_cParam_le`, `exists_convPhiAB_lt_one_iff`).
* `bFromCRho`, `aFromC`, `alphaInv`, `alphaParam`, `convPhiCRho`, `convPsiCRho`, `convThetaCRho`:
  $(c, \rho)$-reparameterization and admissible step-size range characterizations
  (`convPhiCRho_lt_one_iff`, `convPsiCRho_lt_one_iff`, `convThetaCRho_lt_one_iff`).

## Source correspondence

`arXiv:2412.10249v1` (`Sec3_Convergence_Analysis.tex`, Section 3.5):

* Section 3.5:
  `stepEta`, `stepSigma`, `cBar`, `cParam`, `convPhiAB`, `convPsiAB`, `convThetaAB`,
  `convPhiAB_stepEta`, `convPsiAB_stepEta`, `convThetaAB_stepEta`.
* Lemma 3.7: `one_le_convPhiAB_of_cParam_le`,
  `exists_convPhiAB_lt_one_of_lt_cParam`, `exists_convPhiAB_lt_one_iff`.
* Section 3.5 $(c, \rho)$-reparameterization:
  `bFromCRho`, `aFromC`, `alphaInv`, `alphaParam`, `convPhiCRho`, `convPsiCRho`,
  `convThetaCRho`, `convThetaAB_aFromC_bFromCRho`.
* Lemma 3.8: `convPhiCRho_lt_one_iff`.
* Lemma 3.9: `convPsiCRho_lt_one_iff`.
* Proposition 3.10 (`Sec3_Convergence_Analysis.tex`, lines 349--354):
  `convThetaCRho_lt_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10249

/-! ### Step-size reparameterization and minimum sampling probability -/

/-- Reparameterized step size $\eta = \sigma / (1 + \sigma)$ mapping $(0, \infty)$ onto
$(0, 1)$. -/
noncomputable def stepEta (σ : ℝ) : ℝ :=
  σ / (1 + σ)

theorem stepEta_def (σ : ℝ) : stepEta σ = σ / (1 + σ) := by
  rfl

@[simp]
theorem stepEta_zero : stepEta 0 = 0 := by
  simp [stepEta]

/-- For $\sigma \ge 0$, the reparameterized step size $\eta = \sigma / (1 + \sigma)$ is
nonnegative. -/
theorem stepEta_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ stepEta σ := by
  rw [stepEta]
  positivity

/-- For $\sigma > 0$, the reparameterized step size $\eta = \sigma / (1 + \sigma)$ is strictly
positive. -/
theorem stepEta_pos {σ : ℝ} (hσ : 0 < σ) : 0 < stepEta σ := by
  rw [stepEta]
  positivity

/-- For $\sigma > 0$, the reparameterized step size $\eta = \sigma / (1 + \sigma)$ is strictly
less than $1$. -/
theorem stepEta_lt_one {σ : ℝ} (hσ : 0 < σ) : stepEta σ < 1 := by
  rw [stepEta, div_lt_one (by linarith)]
  linarith

/-- For $\sigma > 0$, the reparameterized step size $\eta = \sigma / (1 + \sigma)$ lies in
$(0, 1)$. -/
theorem stepEta_mem_Ioo {σ : ℝ} (hσ : 0 < σ) : stepEta σ ∈ Set.Ioo 0 1 :=
  ⟨stepEta_pos hσ, stepEta_lt_one hσ⟩

/-- For $\sigma > 0$, $1 - \eta = (1 + \sigma)^{-1}$ where $\eta = \sigma / (1 + \sigma)$. -/
theorem one_sub_stepEta {σ : ℝ} (hσ : 0 < σ) : 1 - stepEta σ = (1 + σ)⁻¹ := by
  rw [stepEta]
  have hden : 1 + σ ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Inverse step-size map $\sigma = \eta / (1 - \eta)$ mapping $(0, 1)$ onto $(0, \infty)$. -/
noncomputable def stepSigma (η : ℝ) : ℝ :=
  η / (1 - η)

theorem stepSigma_def (η : ℝ) : stepSigma η = η / (1 - η) := by
  rfl

@[simp]
theorem stepSigma_zero : stepSigma 0 = 0 := by
  simp [stepSigma]

/-- For $\eta \in (0, 1)$, the inverse step size $\sigma = \eta / (1 - \eta)$ is strictly
positive. -/
theorem stepSigma_pos {η : ℝ} (hη : η ∈ Set.Ioo 0 1) : 0 < stepSigma η :=
  div_pos hη.1 (sub_pos.mpr hη.2)

/-- `stepEta` is a left inverse to `stepSigma` on $(0, 1)$. -/
theorem stepEta_stepSigma {η : ℝ} (hη : η ∈ Set.Ioo 0 1) : stepEta (stepSigma η) = η := by
  rw [stepEta, stepSigma]
  have hden : 1 - η ≠ 0 := sub_ne_zero.mpr (ne_of_gt hη.2)
  field_simp [hden]
  ring

/-- `stepSigma` is a left inverse to `stepEta` on $(0, \infty)$. -/
theorem stepSigma_stepEta {σ : ℝ} (hσ : 0 < σ) : stepSigma (stepEta σ) = σ := by
  rw [stepSigma, one_sub_stepEta hσ, stepEta]
  have hden : 1 + σ ≠ 0 := by linarith
  field_simp [hden]

/-- Minimum entry $\min_i p_i$ of a vector $p : \mathrm{Fin}\,n \to \mathbb{R}$ for $n \neq 0$. -/
noncomputable def minProb {n : ℕ} [NeZero n] (p : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p

theorem minProb_def {n : ℕ} [NeZero n] (p : Fin n → ℝ) :
    minProb p = Finset.univ.inf' Finset.univ_nonempty p := by
  rfl

/-- Every coordinate $p_i$ bounds `minProb p` from above. -/
theorem minProb_le {n : ℕ} [NeZero n] (p : Fin n → ℝ) (i : Fin n) : minProb p ≤ p i :=
  Finset.inf'_le p (Finset.mem_univ i)

@[simp]
theorem le_minProb_iff {n : ℕ} [NeZero n] {c : ℝ} {p : Fin n → ℝ} :
    c ≤ minProb p ↔ ∀ i, c ≤ p i := by
  simp [minProb]

theorem lt_minProb_iff {n : ℕ} [NeZero n] {c : ℝ} {p : Fin n → ℝ} :
    c < minProb p ↔ ∀ i, c < p i := by
  simp [minProb]

/-- There exists an index attaining `minProb p`. -/
theorem exists_eq_minProb {n : ℕ} [NeZero n] (p : Fin n → ℝ) : ∃ i, p i = minProb p := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  exact ⟨i, hi.symm⟩

/-- If every entry $p_i$ is nonnegative, then $\min_i p_i \ge 0$. -/
theorem minProb_nonneg {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ minProb p :=
  le_minProb_iff.mpr hp

/-- If every entry $p_i$ is strictly positive, then $\min_i p_i > 0$. -/
theorem minProb_pos {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    0 < minProb p :=
  lt_minProb_iff.mpr hp

@[simp]
theorem minProb_const {n : ℕ} [NeZero n] (c : ℝ) : minProb (fun _ : Fin n ↦ c) = c :=
  le_antisymm (minProb_le _ ⟨0, NeZero.pos n⟩) (le_minProb_iff.mpr fun _ ↦ le_rfl)

/-- Square root commutes with taking the minimum over a finite family of nonnegative reals:
$\sqrt{\min_i p_i} = \min_i \sqrt{p_i}$. -/
theorem sqrt_minProb {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    Real.sqrt (minProb p) = minProb (fun i ↦ Real.sqrt (p i)) := by
  apply le_antisymm
  · refine le_minProb_iff.mpr fun i ↦ (Real.le_sqrt (Real.sqrt_nonneg _) (hp i)).mpr ?_
    rw [Real.sq_sqrt (minProb_nonneg hp)]
    exact minProb_le p i
  · obtain ⟨i₀, hi₀⟩ := exists_eq_minProb p
    rw [← hi₀]
    exact minProb_le (fun i ↦ Real.sqrt (p i)) i₀

/-! ### $(a, b)$-parameterized convergence factor and necessary condition on $b$ -/

/-- Upper limit $\bar{c} = (1 + L^2 + \bar{L}_p^2)^{-1}$ of the auxiliary parameter $c$. -/
noncomputable def cBar (L LbarP : ℝ) : ℝ :=
  (1 + L ^ 2 + LbarP ^ 2)⁻¹

theorem cBar_def (L LbarP : ℝ) : cBar L LbarP = (1 + L ^ 2 + LbarP ^ 2)⁻¹ := by
  rfl

private lemma one_add_sq_add_sq_pos (L LbarP : ℝ) : 0 < 1 + L ^ 2 + LbarP ^ 2 := by
  positivity

/-- For all $L, \bar{L}_p \in \mathbb{R}$, $\bar{c} = (1 + L^2 + \bar{L}_p^2)^{-1} > 0$. -/
theorem cBar_pos (L LbarP : ℝ) : 0 < cBar L LbarP :=
  inv_pos.mpr (one_add_sq_add_sq_pos L LbarP)

/-- For all $L, \bar{L}_p \in \mathbb{R}$, $\bar{c} = (1 + L^2 + \bar{L}_p^2)^{-1} \le 1$. -/
theorem cBar_le_one (L LbarP : ℝ) : cBar L LbarP ≤ 1 := by
  rw [cBar]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg L, sq_nonneg LbarP])

/-- For all $L, \bar{L}_p \in \mathbb{R}$, $\bar{c} \in (0, 1]$. -/
theorem cBar_mem_Ioc (L LbarP : ℝ) : cBar L LbarP ∈ Set.Ioc 0 1 :=
  ⟨cBar_pos L LbarP, cBar_le_one L LbarP⟩

/-- Auxiliary parameter $c = (1 + L^2 + (1 + a)\bar{L}_p^2)^{-1}$ associated with $a > 0$. -/
noncomputable def cParam (L LbarP a : ℝ) : ℝ :=
  (1 + L ^ 2 + (1 + a) * LbarP ^ 2)⁻¹

theorem cParam_def (L LbarP a : ℝ) :
    cParam L LbarP a = (1 + L ^ 2 + (1 + a) * LbarP ^ 2)⁻¹ := by
  rfl

private lemma one_add_sq_add_mul_sq_pos {a : ℝ} (L LbarP : ℝ) (ha : 0 < a) :
    0 < 1 + L ^ 2 + (1 + a) * LbarP ^ 2 := by
  positivity

/-- For $a > 0$, $c = (1 + L^2 + (1 + a)\bar{L}_p^2)^{-1} > 0$. -/
theorem cParam_pos {L LbarP a : ℝ} (ha : 0 < a) : 0 < cParam L LbarP a :=
  inv_pos.mpr (one_add_sq_add_mul_sq_pos L LbarP ha)

/-- For $a \ge 0$, $c = (1 + L^2 + (1 + a)\bar{L}_p^2)^{-1} \le \bar{c}$. -/
theorem cParam_le_cBar {L LbarP a : ℝ} (ha : 0 ≤ a) : cParam L LbarP a ≤ cBar L LbarP := by
  rw [cParam, cBar]
  exact inv_anti₀ (one_add_sq_add_sq_pos L LbarP) (by nlinarith [sq_nonneg LbarP])

/-- For $a > 0$ and $\bar{L}_p > 0$, $c = (1 + L^2 + (1 + a)\bar{L}_p^2)^{-1} < \bar{c}$. -/
theorem cParam_lt_cBar {L LbarP a : ℝ} (ha : 0 < a) (hLbarP : 0 < LbarP) :
    cParam L LbarP a < cBar L LbarP := by
  rw [cParam, cBar]
  exact inv_strictAnti₀ (one_add_sq_add_sq_pos L LbarP)
    (by nlinarith [mul_pos ha (sq_pos_of_pos hLbarP)])

/-- For $a > 0$ and $\bar{L}_p > 0$, $c = (1 + L^2 + (1 + a)\bar{L}_p^2)^{-1}$ lies in
$(0, \bar{c})$. -/
theorem cParam_mem_Ioo {L LbarP a : ℝ} (ha : 0 < a) (hLbarP : 0 < LbarP) :
    cParam L LbarP a ∈ Set.Ioo 0 (cBar L LbarP) :=
  ⟨cParam_pos ha, cParam_lt_cBar ha hLbarP⟩

/-- First quadratic branch $\phi_{a,b}(\eta) = c^{-1}(\eta - c)^2 + 1 + b\bar{L}^2 - c$ of the
$(a, b)$-parameterized convergence factor, with $c = (1 + L^2 + (1 + a)\bar{L}_p^2)^{-1}$. -/
noncomputable def convPhiAB (L LbarP Lbar a b η : ℝ) : ℝ :=
  (cParam L LbarP a)⁻¹ * (η - cParam L LbarP a) ^ 2 + 1 + b * Lbar ^ 2 - cParam L LbarP a

theorem convPhiAB_def (L LbarP Lbar a b η : ℝ) :
    convPhiAB L LbarP Lbar a b η =
      (cParam L LbarP a)⁻¹ * (η - cParam L LbarP a) ^ 2 + 1 + b * Lbar ^ 2 -
        cParam L LbarP a := by
  rfl

@[simp]
theorem convPhiAB_cParam (L LbarP Lbar a b : ℝ) :
    convPhiAB L LbarP Lbar a b (cParam L LbarP a) = 1 + b * Lbar ^ 2 - cParam L LbarP a := by
  simp [convPhiAB]

/-- Second quadratic branch $\psi_{a,b}(\eta) = \frac{1 + a^{-1}}{b}\eta^2 + 1 - p_{\min}$ of the
$(a, b)$-parameterized convergence factor. -/
noncomputable def convPsiAB (pMin a b η : ℝ) : ℝ :=
  (1 + a⁻¹) / b * η ^ 2 + 1 - pMin

theorem convPsiAB_def (pMin a b η : ℝ) :
    convPsiAB pMin a b η = (1 + a⁻¹) / b * η ^ 2 + 1 - pMin := by
  rfl

@[simp]
theorem convPsiAB_zero (pMin a b : ℝ) : convPsiAB pMin a b 0 = 1 - pMin := by
  simp [convPsiAB]

/-- Combined $(a, b)$-parameterized convergence factor
$\theta_{a,b}(\eta) = \max(\phi_{a,b}(\eta), \psi_{a,b}(\eta))$. -/
noncomputable def convThetaAB (L LbarP Lbar pMin a b η : ℝ) : ℝ :=
  max (convPhiAB L LbarP Lbar a b η) (convPsiAB pMin a b η)

theorem convThetaAB_def (L LbarP Lbar pMin a b η : ℝ) :
    convThetaAB L LbarP Lbar pMin a b η =
      max (convPhiAB L LbarP Lbar a b η) (convPsiAB pMin a b η) := by
  rfl

/-- Under $\eta = \sigma / (1 + \sigma)$ with $\sigma > 0$ and $a > 0$, $\phi_{a,b}(\eta)$ equals
the iterate-error contraction coefficient
$\frac{1 + \sigma^2(L^2 + (1 + a)\bar{L}_p^2)}{(1 + \sigma)^2} + b\bar{L}^2$. -/
theorem convPhiAB_stepEta {L LbarP Lbar a b σ : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    convPhiAB L LbarP Lbar a b (stepEta σ) =
      (1 + σ ^ 2 * (L ^ 2 + (1 + a) * LbarP ^ 2)) / (1 + σ) ^ 2 + b * Lbar ^ 2 := by
  have hc_ne : cParam L LbarP a ≠ 0 := ne_of_gt (cParam_pos ha)
  have hden : 1 + σ ≠ 0 := by linarith
  have hquad :
      (cParam L LbarP a)⁻¹ * (stepEta σ - cParam L LbarP a) ^ 2 - cParam L LbarP a =
        (cParam L LbarP a)⁻¹ * (stepEta σ) ^ 2 - 2 * stepEta σ := by
    calc
      (cParam L LbarP a)⁻¹ * (stepEta σ - cParam L LbarP a) ^ 2 - cParam L LbarP a =
          (cParam L LbarP a)⁻¹ * (stepEta σ) ^ 2 -
            2 * ((cParam L LbarP a)⁻¹ * cParam L LbarP a) * stepEta σ +
            ((cParam L LbarP a)⁻¹ * cParam L LbarP a) * cParam L LbarP a -
            cParam L LbarP a := by ring
      _ = (cParam L LbarP a)⁻¹ * (stepEta σ) ^ 2 - 2 * stepEta σ := by
        rw [inv_mul_cancel₀ hc_ne]
        ring
  calc
    convPhiAB L LbarP Lbar a b (stepEta σ) =
        ((cParam L LbarP a)⁻¹ * (stepEta σ - cParam L LbarP a) ^ 2 - cParam L LbarP a) +
          1 + b * Lbar ^ 2 := by
      rw [convPhiAB]
      ring
    _ = (1 + L ^ 2 + (1 + a) * LbarP ^ 2) * (σ / (1 + σ)) ^ 2 - 2 * (σ / (1 + σ)) +
          1 + b * Lbar ^ 2 := by
      rw [hquad, cParam, inv_inv, stepEta]
    _ = (1 + σ ^ 2 * (L ^ 2 + (1 + a) * LbarP ^ 2)) / (1 + σ) ^ 2 + b * Lbar ^ 2 := by
      field_simp [hden]
      ring

/-- Under $\eta = \sigma / (1 + \sigma)$, $\psi_{a,b}(\eta)$ equals the gradient-memory contraction
coefficient $\frac{(1 + a^{-1})\sigma^2}{b(1 + \sigma)^2} + 1 - p_{\min}$. -/
theorem convPsiAB_stepEta (pMin a b σ : ℝ) :
    convPsiAB pMin a b (stepEta σ) =
      (1 + a⁻¹) * σ ^ 2 / (b * (1 + σ) ^ 2) + 1 - pMin := by
  rw [convPsiAB, stepEta]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

/-- Under $\eta = \sigma / (1 + \sigma)$ with $\sigma > 0$ and $a > 0$, $\theta_{a,b}(\eta)$
recovers the Lyapunov convergence factor in terms of $\sigma$. -/
theorem convThetaAB_stepEta {L LbarP Lbar pMin a b σ : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    convThetaAB L LbarP Lbar pMin a b (stepEta σ) =
      max ((1 + σ ^ 2 * (L ^ 2 + (1 + a) * LbarP ^ 2)) / (1 + σ) ^ 2 + b * Lbar ^ 2)
        ((1 + a⁻¹) * σ ^ 2 / (b * (1 + σ) ^ 2) + 1 - pMin) := by
  rw [convThetaAB, convPhiAB_stepEta hσ ha, convPsiAB_stepEta]

/-- If $b\bar{L}^2 \ge c$ with $a > 0$, then $\phi_{a,b}(\eta) \ge 1$ for all $\eta \ge 0$. -/
theorem one_le_convPhiAB_of_cParam_le {L LbarP Lbar a b : ℝ} (ha : 0 < a)
    (hb : cParam L LbarP a ≤ b * Lbar ^ 2) :
    ∀ η ≥ 0, 1 ≤ convPhiAB L LbarP Lbar a b η := by
  intro η _
  have hcinv : 0 ≤ (cParam L LbarP a)⁻¹ := (inv_pos.mpr (cParam_pos ha)).le
  have hsq : 0 ≤ (cParam L LbarP a)⁻¹ * (η - cParam L LbarP a) ^ 2 :=
    mul_nonneg hcinv (sq_nonneg _)
  rw [convPhiAB]
  linarith

/-- If $b\bar{L}^2 < c$ with $a > 0$, then there exists $\eta \ge 0$ such that
$\phi_{a,b}(\eta) < 1$. -/
theorem exists_convPhiAB_lt_one_of_lt_cParam {L LbarP Lbar a b : ℝ} (ha : 0 < a)
    (hb : b * Lbar ^ 2 < cParam L LbarP a) :
    ∃ η ≥ 0, convPhiAB L LbarP Lbar a b η < 1 :=
  ⟨cParam L LbarP a, (cParam_pos ha).le, by rw [convPhiAB_cParam]; linarith⟩

/-- For $a > 0$, there exists $\eta \ge 0$ with $\phi_{a,b}(\eta) < 1$ if and only if
$b\bar{L}^2 < c$. -/
theorem exists_convPhiAB_lt_one_iff {L LbarP Lbar a b : ℝ} (ha : 0 < a) :
    (∃ η ≥ 0, convPhiAB L LbarP Lbar a b η < 1) ↔ b * Lbar ^ 2 < cParam L LbarP a := by
  constructor
  · rintro ⟨η, hη, hlt⟩
    by_contra hge
    linarith [one_le_convPhiAB_of_cParam_le ha (not_lt.mp hge) η hη]
  · exact exists_convPhiAB_lt_one_of_lt_cParam ha

/-! ### $(c, \rho)$-reparameterization -/

/-- Reparameterized Lyapunov weight $b = \rho c / \bar{L}^2$. -/
noncomputable def bFromCRho (Lbar c ρ : ℝ) : ℝ :=
  ρ * c / Lbar ^ 2

theorem bFromCRho_def (Lbar c ρ : ℝ) : bFromCRho Lbar c ρ = ρ * c / Lbar ^ 2 := by
  rfl

/-- For $c > 0$, $\rho > 0$, and $\bar{L} > 0$, the Lyapunov weight $b = \rho c / \bar{L}^2$ is
strictly positive. -/
theorem bFromCRho_pos {Lbar c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hLbar : 0 < Lbar) :
    0 < bFromCRho Lbar c ρ := by
  rw [bFromCRho]
  positivity

/-- For $\bar{L} > 0$, $b\bar{L}^2 = \rho c$ where $b = \rho c / \bar{L}^2$. -/
theorem bFromCRho_mul_sq {Lbar c ρ : ℝ} (hLbar : 0 < Lbar) :
    bFromCRho Lbar c ρ * Lbar ^ 2 = ρ * c := by
  rw [bFromCRho, div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hLbar))]

/-- Reparameterized Young parameter $a = \frac{1 - (1 + L^2 + \bar{L}_p^2)c}{\bar{L}_p^2 c}$
expressed in terms of $c \in (0, \bar{c})$. -/
noncomputable def aFromC (L LbarP c : ℝ) : ℝ :=
  (1 - (1 + L ^ 2 + LbarP ^ 2) * c) / (LbarP ^ 2 * c)

theorem aFromC_def (L LbarP c : ℝ) :
    aFromC L LbarP c = (1 - (1 + L ^ 2 + LbarP ^ 2) * c) / (LbarP ^ 2 * c) := by
  rfl

/-- Reciprocal formula $a^{-1} = \frac{\bar{L}_p^2 c}{1 - (1 + L^2 + \bar{L}_p^2)c}$. -/
theorem inv_aFromC (L LbarP c : ℝ) :
    (aFromC L LbarP c)⁻¹ = LbarP ^ 2 * c / (1 - (1 + L ^ 2 + LbarP ^ 2) * c) := by
  rw [aFromC, inv_div]

private lemma one_sub_cBar_inv_mul_pos {L LbarP c : ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) :
    0 < 1 - (1 + L ^ 2 + LbarP ^ 2) * c := by
  have hpos : 0 < 1 + L ^ 2 + LbarP ^ 2 := one_add_sq_add_sq_pos L LbarP
  have hmul : (1 + L ^ 2 + LbarP ^ 2) * c < (1 + L ^ 2 + LbarP ^ 2) * cBar L LbarP :=
    mul_lt_mul_of_pos_left hc.2 hpos
  rw [cBar, mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
  linarith

private lemma one_sub_one_add_sq_mul_pos {L LbarP c : ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) :
    0 < 1 - (1 + L ^ 2) * c := by
  have hsub : 0 < 1 - (1 + L ^ 2 + LbarP ^ 2) * c := one_sub_cBar_inv_mul_pos hc
  nlinarith [hc.1, sq_nonneg LbarP]

/-- For $c \in (0, \bar{c})$ and $\bar{L}_p > 0$, $a(c) > 0$. -/
theorem aFromC_pos {L LbarP c : ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hLbarP : 0 < LbarP) :
    0 < aFromC L LbarP c :=
  div_pos (one_sub_cBar_inv_mul_pos hc) (mul_pos (sq_pos_of_pos hLbarP) hc.1)

/-- Evaluating `cParam` at `aFromC L LbarP c` recovers $c$ whenever $c > 0$ and $\bar{L}_p > 0$. -/
theorem cParam_aFromC {L LbarP c : ℝ} (hc : 0 < c) (hLbarP : 0 < LbarP) :
    cParam L LbarP (aFromC L LbarP c) = c := by
  rw [cParam, aFromC]
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hLp_ne : LbarP ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hLbarP)
  have hinner :
      1 + L ^ 2 + (1 + (1 - (1 + L ^ 2 + LbarP ^ 2) * c) / (LbarP ^ 2 * c)) * LbarP ^ 2 = c⁻¹ := by
    field_simp [hc_ne, hLp_ne]
    ring
  rw [hinner, inv_inv]

/-- Reciprocal coefficient
$\alpha^{-1} = \frac{\bar{L}^2}{\rho c}\frac{1 - (1 + L^2)c}{1 - (1 + L^2 + \bar{L}_p^2)c}$ in
$\psi_{c,\rho}(\eta)$. -/
noncomputable def alphaInv (L LbarP Lbar c ρ : ℝ) : ℝ :=
  Lbar ^ 2 / (ρ * c) * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c))

theorem alphaInv_def (L LbarP Lbar c ρ : ℝ) :
    alphaInv L LbarP Lbar c ρ =
      Lbar ^ 2 / (ρ * c) * ((1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c)) := by
  rfl

/-- Parameter $\alpha = (\alpha^{-1})^{-1}$ governing the admissible upper bound for
$\psi_{c,\rho}$. -/
noncomputable def alphaParam (L LbarP Lbar c ρ : ℝ) : ℝ :=
  (alphaInv L LbarP Lbar c ρ)⁻¹

theorem alphaParam_def (L LbarP Lbar c ρ : ℝ) :
    alphaParam L LbarP Lbar c ρ = (alphaInv L LbarP Lbar c ρ)⁻¹ := by
  rfl

/-- For $c \in (0, \bar{c})$, $\rho \in (0, 1)$, and $\bar{L} > 0$, $\alpha^{-1} > 0$. -/
theorem alphaInv_pos {L LbarP Lbar c ρ : ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP))
    (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar) :
    0 < alphaInv L LbarP Lbar c ρ := by
  rw [alphaInv]
  exact mul_pos (div_pos (sq_pos_of_pos hLbar) (mul_pos hρ.1 hc.1))
    (div_pos (one_sub_one_add_sq_mul_pos hc) (one_sub_cBar_inv_mul_pos hc))

/-- For $c \in (0, \bar{c})$, $\rho \in (0, 1)$, and $\bar{L} > 0$, $\alpha > 0$. -/
theorem alphaParam_pos {L LbarP Lbar c ρ : ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP))
    (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar) :
    0 < alphaParam L LbarP Lbar c ρ :=
  inv_pos.mpr (alphaInv_pos hc hρ hLbar)

/-- Algebraic identity $(1 + a^{-1}) / b = \alpha^{-1}$ under the $(c, \rho)$ change of
variables. -/
theorem one_add_inv_aFromC_div_bFromCRho {L LbarP Lbar c ρ : ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) :
    (1 + (aFromC L LbarP c)⁻¹) / bFromCRho Lbar c ρ = alphaInv L LbarP Lbar c ρ := by
  have hden : 1 - (1 + L ^ 2 + LbarP ^ 2) * c ≠ 0 := ne_of_gt (one_sub_cBar_inv_mul_pos hc)
  have hnum :
      1 + (aFromC L LbarP c)⁻¹ =
        (1 - (1 + L ^ 2) * c) / (1 - (1 + L ^ 2 + LbarP ^ 2) * c) := by
    rw [inv_aFromC, one_add_div hden]
    congr 1
    ring
  rw [hnum, bFromCRho, alphaInv]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- First quadratic branch $\phi_{c,\rho}(\eta) = c^{-1}(\eta - c)^2 + 1 - (1 - \rho)c$ in the
$(c, \rho)$-parameterization. -/
noncomputable def convPhiCRho (c ρ η : ℝ) : ℝ :=
  c⁻¹ * (η - c) ^ 2 + 1 - (1 - ρ) * c

theorem convPhiCRho_def (c ρ η : ℝ) :
    convPhiCRho c ρ η = c⁻¹ * (η - c) ^ 2 + 1 - (1 - ρ) * c := by
  rfl

@[simp]
theorem convPhiCRho_self (c ρ : ℝ) : convPhiCRho c ρ c = 1 - (1 - ρ) * c := by
  simp [convPhiCRho]

/-- Second quadratic branch $\psi_{c,\rho}(\eta) = \alpha^{-1}\eta^2 + 1 - p_{\min}$ in the
$(c, \rho)$-parameterization. -/
noncomputable def convPsiCRho (L LbarP Lbar pMin c ρ η : ℝ) : ℝ :=
  alphaInv L LbarP Lbar c ρ * η ^ 2 + 1 - pMin

theorem convPsiCRho_def (L LbarP Lbar pMin c ρ η : ℝ) :
    convPsiCRho L LbarP Lbar pMin c ρ η = alphaInv L LbarP Lbar c ρ * η ^ 2 + 1 - pMin := by
  rfl

@[simp]
theorem convPsiCRho_zero (L LbarP Lbar pMin c ρ : ℝ) :
    convPsiCRho L LbarP Lbar pMin c ρ 0 = 1 - pMin := by
  simp [convPsiCRho]

/-- Combined convergence factor
$\theta_{c,\rho}(\eta) = \max(\phi_{c,\rho}(\eta), \psi_{c,\rho}(\eta))$ in the
$(c, \rho)$-parameterization. -/
noncomputable def convThetaCRho (L LbarP Lbar pMin c ρ η : ℝ) : ℝ :=
  max (convPhiCRho c ρ η) (convPsiCRho L LbarP Lbar pMin c ρ η)

theorem convThetaCRho_def (L LbarP Lbar pMin c ρ η : ℝ) :
    convThetaCRho L LbarP Lbar pMin c ρ η =
      max (convPhiCRho c ρ η) (convPsiCRho L LbarP Lbar pMin c ρ η) := by
  rfl

/-- Substituting $a = a(c)$ and $b = \rho c / \bar{L}^2$ transforms $\phi_{a,b}$ into
$\phi_{c,\rho}$. -/
theorem convPhiAB_aFromC_bFromCRho {L LbarP Lbar c ρ η : ℝ} (hc : 0 < c) (hLbar : 0 < Lbar)
    (hLbarP : 0 < LbarP) :
    convPhiAB L LbarP Lbar (aFromC L LbarP c) (bFromCRho Lbar c ρ) η = convPhiCRho c ρ η := by
  rw [convPhiAB, cParam_aFromC hc hLbarP, bFromCRho_mul_sq hLbar, convPhiCRho]
  ring

/-- Substituting $a = a(c)$ and $b = \rho c / \bar{L}^2$ transforms $\psi_{a,b}$ into
$\psi_{c,\rho}$. -/
theorem convPsiAB_aFromC_bFromCRho {L LbarP Lbar pMin c ρ η : ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) :
    convPsiAB pMin (aFromC L LbarP c) (bFromCRho Lbar c ρ) η =
      convPsiCRho L LbarP Lbar pMin c ρ η := by
  rw [convPsiAB, one_add_inv_aFromC_div_bFromCRho hc, convPsiCRho]

/-- Substituting $a = a(c)$ and $b = \rho c / \bar{L}^2$ transforms $\theta_{a,b}$ into
$\theta_{c,\rho}$. -/
theorem convThetaAB_aFromC_bFromCRho {L LbarP Lbar pMin c ρ η : ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hLbar : 0 < Lbar) (hLbarP : 0 < LbarP) :
    convThetaAB L LbarP Lbar pMin (aFromC L LbarP c) (bFromCRho Lbar c ρ) η =
      convThetaCRho L LbarP Lbar pMin c ρ η := by
  rw [convThetaAB, convPhiAB_aFromC_bFromCRho hc.1 hLbar hLbarP,
    convPsiAB_aFromC_bFromCRho hc, convThetaCRho]

/-! ### Admissible step-size range -/

/-- For $c > 0$ and $\rho \in (0, 1)$, the lower endpoint $c - c\sqrt{1 - \rho}$ of the admissible
interval for $\phi_{c,\rho}$ is strictly positive. -/
theorem sub_mul_sqrt_one_sub_pos {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo 0 1) :
    0 < c - c * Real.sqrt (1 - ρ) := by
  have hsqrt_lt : Real.sqrt (1 - ρ) < 1 := by
    calc
      Real.sqrt (1 - ρ) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (sub_nonneg.mpr hρ.2.le) (by linarith [hρ.1])
      _ = 1 := Real.sqrt_one
  nlinarith

/-- For $c > 0$ and $\rho \in (0, 1)$, $\phi_{c,\rho}(\eta) < 1$ if and only if
$\eta \in (c - c\sqrt{1 - \rho}, c + c\sqrt{1 - \rho})$. -/
theorem convPhiCRho_lt_one_iff {c ρ η : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Ioo 0 1) :
    convPhiCRho c ρ η < 1 ↔
      η ∈ Set.Ioo (c - c * Real.sqrt (1 - ρ)) (c + c * Real.sqrt (1 - ρ)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hr_pos : 0 < c * Real.sqrt (1 - ρ) := mul_pos hc (Real.sqrt_pos.mpr h1ρ)
  have hr_sq : (c * Real.sqrt (1 - ρ)) ^ 2 = (1 - ρ) * c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1ρ.le, mul_comm]
  have hmul :
      convPhiCRho c ρ η < 1 ↔ (η - c) ^ 2 < (c * Real.sqrt (1 - ρ)) ^ 2 := by
    rw [convPhiCRho, hr_sq]
    constructor <;> intro h
    · have hlt : c⁻¹ * (η - c) ^ 2 < (1 - ρ) * c := by linarith
      have hlt2 := mul_lt_mul_of_pos_left hlt hc
      have hcancel : c * (c⁻¹ * (η - c) ^ 2) = (η - c) ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
      linarith
    · have hlt2 := mul_lt_mul_of_pos_left h (inv_pos.mpr hc)
      have hcancel : c⁻¹ * ((1 - ρ) * c ^ 2) = (1 - ρ) * c := by
        calc
          c⁻¹ * ((1 - ρ) * c ^ 2) = (1 - ρ) * (c⁻¹ * c) * c := by ring
          _ = (1 - ρ) * c := by rw [inv_mul_cancel₀ (ne_of_gt hc)]; ring
      linarith
  rw [hmul, sq_lt_sq, abs_of_pos hr_pos, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For $c \in (0, \bar{c})$, $\rho \in (0, 1)$, $\bar{L} > 0$, and $\eta \ge 0$,
$\psi_{c,\rho}(\eta) < 1$ if and only if $\eta < \sqrt{\alpha p_{\min}}$. -/
theorem convPsiCRho_lt_one_iff {L LbarP Lbar pMin c ρ η : ℝ}
    (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1) (hLbar : 0 < Lbar)
    (hη : 0 ≤ η) :
    convPsiCRho L LbarP Lbar pMin c ρ η < 1 ↔
      η < Real.sqrt (alphaParam L LbarP Lbar c ρ * pMin) := by
  have hαInv : 0 < alphaInv L LbarP Lbar c ρ := alphaInv_pos hc hρ hLbar
  rw [convPsiCRho, Real.lt_sqrt hη, alphaParam]
  have hiff :
      alphaInv L LbarP Lbar c ρ * η ^ 2 + 1 - pMin < 1 ↔
        alphaInv L LbarP Lbar c ρ * η ^ 2 < pMin := by
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hαInv)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hαInv), one_mul] at hmul
  · have hmul := mul_lt_mul_of_pos_left h hαInv
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hαInv), one_mul] at hmul

/-- For $c \in (0, \bar{c})$, $\rho \in (0, 1)$, $\bar{L} > 0$, and nonnegative probabilities
$p_i \ge 0$, $\theta_{c,\rho}(\eta) < 1$ if and only if
$\eta \in (c - c\sqrt{1 - \rho}, c + c\sqrt{1 - \rho}) \cap (0, \sqrt{\alpha}\min_i \sqrt{p_i})$. -/
theorem convThetaCRho_lt_one_iff {n : ℕ} [NeZero n] {L LbarP Lbar c ρ η : ℝ}
    {p : Fin n → ℝ} (hc : c ∈ Set.Ioo 0 (cBar L LbarP)) (hρ : ρ ∈ Set.Ioo 0 1)
    (hLbar : 0 < Lbar) (hp : ∀ i, 0 ≤ p i) :
    convThetaCRho L LbarP Lbar (minProb p) c ρ η < 1 ↔
      η ∈ Set.Ioo (c - c * Real.sqrt (1 - ρ)) (c + c * Real.sqrt (1 - ρ)) ∩
        Set.Ioo 0
          (Real.sqrt (alphaParam L LbarP Lbar c ρ) * minProb (fun i ↦ Real.sqrt (p i))) := by
  have hα_nonneg : 0 ≤ alphaParam L LbarP Lbar c ρ := (alphaParam_pos hc hρ hLbar).le
  have hsqrt_eq :
      Real.sqrt (alphaParam L LbarP Lbar c ρ * minProb p) =
        Real.sqrt (alphaParam L LbarP Lbar c ρ) * minProb (fun i ↦ Real.sqrt (p i)) := by
    rw [Real.sqrt_mul hα_nonneg, sqrt_minProb hp]
  rw [convThetaCRho, max_lt_iff, convPhiCRho_lt_one_iff hc.1 hρ, Set.mem_inter_iff]
  constructor
  · rintro ⟨hphi, hpsi⟩
    have hη_pos : 0 < η := lt_trans (sub_mul_sqrt_one_sub_pos hc.1 hρ) hphi.1
    rw [convPsiCRho_lt_one_iff hc hρ hLbar hη_pos.le, hsqrt_eq] at hpsi
    exact ⟨hphi, hη_pos, hpsi⟩
  · rintro ⟨hphi, hη_pos, hpsi⟩
    refine ⟨hphi, ?_⟩
    rw [convPsiCRho_lt_one_iff hc hρ hLbar hη_pos.le, hsqrt_eq]
    exact hpsi

end Papers.arxiv_2412_10249

end
