module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Xiaodan Shao,
   Bingli Jiao, Rui Zhang, "Movable Antenna-Aided Near-Field Integrated Sensing and
   Communication", arXiv:2412.19470 (v1), https://arxiv.org/abs/2412.19470, DOI:
   https://doi.org/10.1109/TWC.2025.3584833. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19470.DCDecomposition
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Successive Convex Approximation Gradients, Taylor Bounds, and Surrogates

This module formalizes the second part of Section III-A2 (`MA_ISAC.tex:222-276`) of
`arXiv:2412.19470v1`: matrix and scalar gradients of the logarithmic denominator components, exact
$\mathbb{R}$-Fréchet derivatives on `SCAVars N K J L`, first-order Taylor global overestimates on
`scaCone`, and concave successive convex approximation (SCA) lower-bound surrogates for the
weighted sum-rate objective under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19470.gradBeta1Cov`, `gradBeta1P`, `gradBeta2Cov`, `gradBeta2P`,
  `gradBeta3S`, `gradBeta3W`, `printedGradBeta3W`, `coherentGradBeta1Cov`, `coherentGradBeta1P`,
  `coherentGradBeta2Cov`, `coherentGradBeta2P`: printed, repaired, and coherent gradients, with
  `printedGradBeta3W_eq_gradBeta3W_of_const`, `gradBeta3S_sub_gradBeta3W`, and `IsHermitian` API.
- `Papers.arxiv_2412_19470.hasFDerivAt_beta1`, `hasFDerivAt_beta2`, `hasFDerivAt_beta3`,
  `hasFDerivAt_coherentBeta1`, `hasFDerivAt_coherentBeta2`: exact $\mathbb{R}$-Fréchet derivatives.
- `Papers.arxiv_2412_19470.hatBeta1`, `hatBeta2`, `hatBeta3`, `printedHatBeta3`,
  `coherentHatBeta1`, `coherentHatBeta2`, `beta1_le_hatBeta1`--`coherentBeta2_le_coherentHatBeta2`:
  first-order Taylor linearizations, exact tightness at `x_c`, and global upper bounds on `scaCone`.
- `Papers.arxiv_2412_19470.hatWSR`, `printedHatWSR`, `coherentHatWSR`, `hatWSR_le_tildeWSR`,
  `coherentHatWSR_le_coherentTildeWSR`, `coherentHatWSR_le_weightedSumRateMat`,
  `concaveOn_hatWSR`, `concaveOn_coherentHatWSR`, `continuousOn_hatWSR`,
  `continuousOn_coherentHatWSR`: concave continuous SCA lower-bound surrogates.

## Source correspondence

- Section III-A2, `MA_ISAC.tex:222-276`,
  `\label{grad_23_begin}`--`\label{grad_23_end}`, `\label{max_sca3}`.

## Formalization Notes

In `MA_ISAC.tex:262`, the $t$-th summand ($t \in \mathcal{K} \setminus
\{k\}$) of $\nabla_{\mathbf{W}_k}\beta_3$ prints $+\sigma_k^2$ in the denominator instead of
$+\sigma_t^2$ from `MA_ISAC.tex:217`. Both the literal `printedGradBeta3W`
(`printedHatBeta3`, `printedHatWSR`) and repaired `gradBeta3W` (`hatBeta3`, `hatWSR`) are
formalized and proved equal when $\sigma_t^2$ is constant
(`printedGradBeta3W_eq_gradBeta3W_of_const`).
-/

public section

namespace Papers.arxiv_2412_19470

open Matrix Complex BigOperators
open scoped ComplexOrder ComplexInnerProductSpace Matrix.Norms.Elementwise

noncomputable section

section SCASurrogateModel

variable {N M K J L : ℕ}

/-! ### Part 1: Printed, Repaired, and Coherent Component Gradients -/

/-- Incoherent covariance gradient $\nabla_{\mathbf{S}_l}\beta_1 =
\nabla_{\mathbf{W}_k}\beta_1$ at `x_c`. -/
def gradBeta1Cov (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ l, ((wS l / Real.log 2 / beta1Denom f G H_SI sigmaBS_sq u x_c l : ℝ) : ℂ) •
    ((∑ i ∈ Finset.univ.erase l, pullOuterProd (G i) (u l)) + pullOuterProd H_SI (u l))

/-- Unfolded formula for `gradBeta1Cov`. -/
theorem gradBeta1Cov_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c =
      ∑ l, ((wS l / Real.log 2 / beta1Denom f G H_SI sigmaBS_sq u x_c l : ℝ) : ℂ) •
        ((∑ i ∈ Finset.univ.erase l, pullOuterProd (G i) (u l)) + pullOuterProd H_SI (u l)) := by
  rfl

/-- Uplink power gradient $\nabla_{p_j}\beta_1$ at `x_c`. -/
def gradBeta1P (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) (j : Fin J) : ℝ :=
  ∑ l, (wS l / Real.log 2 / beta1Denom f G H_SI sigmaBS_sq u x_c l) * ‖inner ℂ (u l) (f j)‖ ^ 2

/-- Unfolded formula for `gradBeta1P`. -/
theorem gradBeta1P_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) (j : Fin J) :
    gradBeta1P wS f G H_SI sigmaBS_sq u x_c j =
      ∑ l, (wS l / Real.log 2 / beta1Denom f G H_SI sigmaBS_sq u x_c l) *
        ‖inner ℂ (u l) (f j)‖ ^ 2 := by
  rfl

/-- Incoherent covariance gradient $\nabla_{\mathbf{S}_l}\beta_2 =
\nabla_{\mathbf{W}_k}\beta_2$ at `x_c`. -/
def gradBeta2Cov (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j, ((wU j / Real.log 2 / beta2Denom f G H_SI sigmaBS_sq b x_c j : ℝ) : ℂ) •
    ((∑ l, pullOuterProd (G l) (b j)) + pullOuterProd H_SI (b j))

/-- Unfolded formula for `gradBeta2Cov`. -/
theorem gradBeta2Cov_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c =
      ∑ j, ((wU j / Real.log 2 / beta2Denom f G H_SI sigmaBS_sq b x_c j : ℝ) : ℂ) •
        ((∑ l, pullOuterProd (G l) (b j)) + pullOuterProd H_SI (b j)) := by
  rfl

/-- Uplink power gradient $\nabla_{p_j}\beta_2$ at `x_c`. -/
def gradBeta2P (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) (j : Fin J) : ℝ :=
  ∑ t ∈ Finset.univ.erase j,
    (wU t / Real.log 2 / beta2Denom f G H_SI sigmaBS_sq b x_c t) * ‖inner ℂ (b t) (f j)‖ ^ 2

/-- Unfolded formula for `gradBeta2P`. -/
theorem gradBeta2P_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) (j : Fin J) :
    gradBeta2P wU f G H_SI sigmaBS_sq b x_c j =
      ∑ t ∈ Finset.univ.erase j,
        (wU t / Real.log 2 / beta2Denom f G H_SI sigmaBS_sq b x_c t) *
          ‖inner ℂ (b t) (f j)‖ ^ 2 := by
  rfl

/-- Sensing covariance gradient $\nabla_{\mathbf{S}_l}\beta_3$ at `x_c`. -/
def gradBeta3S (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k, ((wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k : ℝ) : ℂ) • outerProd (h k) (h k)

/-- Unfolded formula for `gradBeta3S`. -/
theorem gradBeta3S_def (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) :
    gradBeta3S wD h sigmaD_sq x_c =
      ∑ k, ((wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k : ℝ) : ℂ) •
        outerProd (h k) (h k) := by
  rfl

/-- Exact downlink covariance gradient $\nabla_{\mathbf{W}_k}\beta_3$ using $+\sigma_t^2$ in
the $t$-th summand denominator. -/
def gradBeta3W (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ t ∈ Finset.univ.erase k,
    ((wD t / Real.log 2 / beta3Denom h sigmaD_sq x_c t : ℝ) : ℂ) • outerProd (h t) (h t)

/-- Unfolded formula for `gradBeta3W`. -/
theorem gradBeta3W_def (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) (k : Fin K) :
    gradBeta3W wD h sigmaD_sq x_c k =
      ∑ t ∈ Finset.univ.erase k,
        ((wD t / Real.log 2 / beta3Denom h sigmaD_sq x_c t : ℝ) : ℂ) • outerProd (h t) (h t) := by
  rfl

/-- Downlink covariance expression substituting $+\sigma_k^2$ into the $t$-th summand denominator.
-/
def printedGradBeta3W (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ t ∈ Finset.univ.erase k,
    ((wD t / Real.log 2 /
      (RCLike.re (((∑ l, x_c.1 l) + ∑ i ∈ Finset.univ.erase t, x_c.2.1 i) *
        outerProd (h t) (h t)).trace + sigmaD_sq k) : ℝ) : ℂ) • outerProd (h t) (h t)

/-- Unfolded formula for `printedGradBeta3W`. -/
theorem printedGradBeta3W_def (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) (k : Fin K) :
    printedGradBeta3W wD h sigmaD_sq x_c k =
      ∑ t ∈ Finset.univ.erase k,
        ((wD t / Real.log 2 /
          (RCLike.re (((∑ l, x_c.1 l) + ∑ i ∈ Finset.univ.erase t, x_c.2.1 i) *
            outerProd (h t) (h t)).trace + sigmaD_sq k) : ℝ) : ℂ) • outerProd (h t) (h t) := by
  rfl

private lemma beta3Denom_eq (h : Fin K → EuclideanSpace ℂ (Fin N)) (sigmaD_sq : Fin K → ℝ)
    (x : SCAVars N K J L) (k : Fin K) :
    beta3Denom h sigmaD_sq x k =
      RCLike.re (((∑ l, x.1 l) + ∑ i ∈ Finset.univ.erase k, x.2.1 i) *
        outerProd (h k) (h k)).trace + sigmaD_sq k := by
  rfl

/-- Under uniform downlink noise variances $\sigma_t^2 = \sigma^2$, `printedGradBeta3W` coincides
with `gradBeta3W`. -/
theorem printedGradBeta3W_eq_gradBeta3W_of_const (wD : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {sigmaD_sq : Fin K → ℝ} {sigma_sq : ℝ}
    (hconst : ∀ t, sigmaD_sq t = sigma_sq) (x_c : SCAVars N K J L) :
    printedGradBeta3W wD h sigmaD_sq x_c = gradBeta3W wD h sigmaD_sq x_c := by
  ext k m n; simp only [printedGradBeta3W_def, gradBeta3W_def, beta3Denom_eq, hconst]

/-- Rank-one difference identity between `gradBeta3S` and `gradBeta3W`. -/
theorem gradBeta3S_sub_gradBeta3W (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) (k : Fin K) :
    gradBeta3S wD h sigmaD_sq x_c - gradBeta3W wD h sigmaD_sq x_c k =
      ((wD k / Real.log 2 / beta3Denom h sigmaD_sq x_c k : ℝ) : ℂ) • outerProd (h k) (h k) := by
  rw [gradBeta3S_def, gradBeta3W_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    add_sub_cancel_right]

/-- Coherent covariance gradient $\nabla_{\mathbf{S}_l}\beta_1^{\mathrm{coh}} =
\nabla_{\mathbf{W}_k}\beta_1^{\mathrm{coh}}$ at `x_c`. -/
def coherentGradBeta1Cov (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ l, ((wS l / Real.log 2 / coherentBeta1Denom f G H_SI sigmaBS_sq u x_c l : ℝ) : ℂ) •
    pullOuterProd (sensingInterfChannel G H_SI l) (u l)

/-- Unfolded formula for `coherentGradBeta1Cov`. -/
theorem coherentGradBeta1Cov_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c =
      ∑ l, ((wS l / Real.log 2 / coherentBeta1Denom f G H_SI sigmaBS_sq u x_c l : ℝ) : ℂ) •
        pullOuterProd (sensingInterfChannel G H_SI l) (u l) := by
  rfl

/-- Coherent uplink power gradient $\nabla_{p_j}\beta_1^{\mathrm{coh}}$ at `x_c`. -/
def coherentGradBeta1P (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) (j : Fin J) : ℝ :=
  ∑ l, (wS l / Real.log 2 / coherentBeta1Denom f G H_SI sigmaBS_sq u x_c l) *
    ‖inner ℂ (u l) (f j)‖ ^ 2

/-- Unfolded formula for `coherentGradBeta1P`. -/
theorem coherentGradBeta1P_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) (j : Fin J) :
    coherentGradBeta1P wS f G H_SI sigmaBS_sq u x_c j =
      ∑ l, (wS l / Real.log 2 / coherentBeta1Denom f G H_SI sigmaBS_sq u x_c l) *
        ‖inner ℂ (u l) (f j)‖ ^ 2 := by
  rfl

/-- Coherent covariance gradient $\nabla_{\mathbf{S}_l}\beta_2^{\mathrm{coh}} =
\nabla_{\mathbf{W}_k}\beta_2^{\mathrm{coh}}$ at `x_c`. -/
def coherentGradBeta2Cov (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j, ((wU j / Real.log 2 / coherentBeta2Denom f G H_SI sigmaBS_sq b x_c j : ℝ) : ℂ) •
    pullOuterProd (totalEchoChannel G H_SI) (b j)

/-- Unfolded formula for `coherentGradBeta2Cov`. -/
theorem coherentGradBeta2Cov_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c =
      ∑ j, ((wU j / Real.log 2 / coherentBeta2Denom f G H_SI sigmaBS_sq b x_c j : ℝ) : ℂ) •
        pullOuterProd (totalEchoChannel G H_SI) (b j) := by
  rfl

/-- Coherent uplink power gradient $\nabla_{p_j}\beta_2^{\mathrm{coh}}$ at `x_c`. -/
def coherentGradBeta2P (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) (j : Fin J) : ℝ :=
  ∑ t ∈ Finset.univ.erase j,
    (wU t / Real.log 2 / coherentBeta2Denom f G H_SI sigmaBS_sq b x_c t) * ‖inner ℂ (b t) (f j)‖ ^ 2

/-- Unfolded formula for `coherentGradBeta2P`. -/
theorem coherentGradBeta2P_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) (j : Fin J) :
    coherentGradBeta2P wU f G H_SI sigmaBS_sq b x_c j =
      ∑ t ∈ Finset.univ.erase j,
        (wU t / Real.log 2 / coherentBeta2Denom f G H_SI sigmaBS_sq b x_c t) *
          ‖inner ℂ (b t) (f j)‖ ^ 2 := by
  rfl

private lemma isHermitian_sum {ι m : Type*} (s : Finset ι) (A : ι → Matrix m m ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

private lemma isHermitian_real_coe_smul {m : Type*} (c : ℝ) {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : (((c : ℝ) : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- `gradBeta1Cov` is Hermitian. -/
theorem isHermitian_gradBeta1Cov (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    (gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c).IsHermitian :=
  isHermitian_sum _ _ fun _ _ => isHermitian_real_coe_smul _
    ((isHermitian_sum _ _ fun _ _ => isHermitian_pullOuterProd _ _).add
      (isHermitian_pullOuterProd _ _))

/-- `gradBeta2Cov` is Hermitian. -/
theorem isHermitian_gradBeta2Cov (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    (gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c).IsHermitian :=
  isHermitian_sum _ _ fun _ _ => isHermitian_real_coe_smul _
    ((isHermitian_sum _ _ fun _ _ => isHermitian_pullOuterProd _ _).add
      (isHermitian_pullOuterProd _ _))

/-- `gradBeta3S` is Hermitian. -/
theorem isHermitian_gradBeta3S (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) :
    (gradBeta3S wD h sigmaD_sq x_c).IsHermitian :=
  isHermitian_sum _ _ fun k _ =>
    isHermitian_real_coe_smul _ (posSemidef_outerProd_self (h k)).isHermitian

/-- `gradBeta3W` is Hermitian. -/
theorem isHermitian_gradBeta3W (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) (k : Fin K) :
    (gradBeta3W wD h sigmaD_sq x_c k).IsHermitian :=
  isHermitian_sum _ _ fun t _ =>
    isHermitian_real_coe_smul _ (posSemidef_outerProd_self (h t)).isHermitian

/-- `printedGradBeta3W` is Hermitian. -/
theorem isHermitian_printedGradBeta3W (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) (k : Fin K) :
    (printedGradBeta3W wD h sigmaD_sq x_c k).IsHermitian :=
  isHermitian_sum _ _ fun t _ =>
    isHermitian_real_coe_smul _ (posSemidef_outerProd_self (h t)).isHermitian

/-- `coherentGradBeta1Cov` is Hermitian. -/
theorem isHermitian_coherentGradBeta1Cov (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    (coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c).IsHermitian :=
  isHermitian_sum _ _ fun _ _ => isHermitian_real_coe_smul _ (isHermitian_pullOuterProd _ _)

/-- `coherentGradBeta2Cov` is Hermitian. -/
theorem isHermitian_coherentGradBeta2Cov (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ) (sigmaBS_sq : ℝ)
    (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    (coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c).IsHermitian :=
  isHermitian_sum _ _ fun _ _ => isHermitian_real_coe_smul _ (isHermitian_pullOuterProd _ _)

/-! ### Part 2: Exact ℝ-Fréchet Derivatives on `SCAVars` -/

private lemma sum_smul_scaGradCLM {ι : Type*} [Fintype ι] (coef : ι → ℝ)
    (G_S : ι → Fin L → Matrix (Fin N) (Fin N) ℂ) (G_W : ι → Fin K → Matrix (Fin N) (Fin N) ℂ)
    (g_P : ι → Fin J → ℝ) :
    (∑ i, coef i • scaGradCLM (G_S i) (G_W i) (g_P i)) =
      scaGradCLM (fun l => ∑ i, ((coef i : ℝ) : ℂ) • G_S i l)
        (fun k => ∑ i, ((coef i : ℝ) : ℂ) • G_W i k) (fun j => ∑ i, coef i * g_P i j) := by
  refine ContinuousLinearMap.ext fun d => ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, scaGradCLM_apply, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum,
    Matrix.trace_smul, map_sum, RCLike.re_eq_complex_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private lemma hasFDerivAt_sum_logb_clm {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (L_fam : ι → SCAVars N K J L →L[ℝ] ℝ) (c : ι → ℝ) (x_c : SCAVars N K J L)
    (hpos : ∀ i, 0 < L_fam i x_c + c i) :
    HasFDerivAt (fun x => ∑ i, w i * Real.logb 2 (L_fam i x + c i))
      (∑ i, (w i / Real.log 2 / (L_fam i x_c + c i)) • L_fam i) x_c := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun x => w i * Real.logb 2 (L_fam i x + c i))
        ((w i / Real.log 2 / (L_fam i x_c + c i)) • L_fam i) x_c := fun i _ => by
    have h1 := (Real.hasDerivAt_log (hpos i).ne').const_mul (w i / Real.log 2)
    rw [← div_eq_mul_inv] at h1
    have hcomp := HasDerivAt.comp_hasFDerivAt x_c h1 ((L_fam i).hasFDerivAt.add_const (c i))
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.logb, Function.comp_apply]
    ring
  exact (HasFDerivAt.sum (u := Finset.univ) hterm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [Finset.sum_apply])

private lemma nonneg_trace_txCov_pullOuterProd {x : SCAVars N K J L} (hx : x ∈ scaCone N K J L)
    (A : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M)) :
    0 ≤ RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd A v).trace := by
  rcases (mem_scaCone_iff x).mp hx with ⟨hS, hW, _⟩
  rw [re_trace_mul_pullOuterProd]
  exact quadForm_nonneg_of_posSemidef
    ((posSemidef_txCovarianceMat hS hW).mul_mul_conjTranspose_same A) v

private def echoPullMat (s : Finset (Fin L)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M)) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ i ∈ s, pullOuterProd (G i) v) + pullOuterProd H_SI v

private lemma isHermitian_echoPullMat (s : Finset (Fin L)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M)) :
    (echoPullMat s G H_SI v).IsHermitian :=
  (isHermitian_sum _ _ fun _ _ => isHermitian_pullOuterProd _ _).add (isHermitian_pullOuterProd _ _)

private lemma trace_echoPullMat (s : Finset (Fin L)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M)) (x : SCAVars N K J L) :
    RCLike.re (txCovarianceMat x.1 x.2.1 * echoPullMat s G H_SI v).trace =
      (∑ i ∈ s, RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd (G i) v).trace) +
        RCLike.re (txCovarianceMat x.1 x.2.1 * pullOuterProd H_SI v).trace := by
  dsimp only [echoPullMat]
  rw [mul_add, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum, map_add, map_sum]

private lemma nonneg_trace_echoPullMat (s : Finset (Fin L)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M))
    {x : SCAVars N K J L} (hx : x ∈ scaCone N K J L) :
    0 ≤ RCLike.re (txCovarianceMat x.1 x.2.1 * echoPullMat s G H_SI v).trace := by
  rw [trace_echoPullMat]
  exact add_nonneg (Finset.sum_nonneg fun i _ => nonneg_trace_txCov_pullOuterProd hx (G i) v)
    (nonneg_trace_txCov_pullOuterProd hx H_SI v)

private lemma sum_ite_mem_erase {J : ℕ} (g : Fin J → Fin J → ℝ) (j : Fin J) :
    (∑ t, if j ∈ Finset.univ.erase t then g t j else 0) = ∑ t ∈ Finset.univ.erase j, g t j := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext t; simp [ne_comm]) fun _ _ => rfl

private lemma hasFDerivAt_txCov_logb {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (M_fam : ι → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ i, (M_fam i).IsHermitian)
    (s : ι → Finset (Fin J)) (a : ι → Fin J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L)
    (hM : ∀ i, 0 ≤ RCLike.re (txCovarianceMat x_c.1 x_c.2.1 * M_fam i).trace) :
    let d := fun i => RCLike.re (txCovarianceMat x_c.1 x_c.2.1 * M_fam i).trace +
      (∑ j ∈ s i, x_c.2.2 j * a i j) + c i
    HasFDerivAt
      (fun x => ∑ i, w i * Real.logb 2 (RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace +
        (∑ j ∈ s i, x.2.2 j * a i j) + c i))
      (scaGradCLM (fun _ => ∑ i, ((w i / Real.log 2 / d i : ℝ) : ℂ) • M_fam i)
        (fun _ => ∑ i, ((w i / Real.log 2 / d i : ℝ) : ℂ) • M_fam i)
        (fun j => ∑ i, (w i / Real.log 2 / d i) * (if j ∈ s i then a i j else 0))) x_c := by
  intro d
  rcases (mem_scaCone_iff x_c).mp hx_c with ⟨_, _, hp_c⟩
  let L_fam : ι → SCAVars N K J L →L[ℝ] ℝ := fun i =>
    scaGradCLM (fun _ => M_fam i) (fun _ => M_fam i) (fun j => if j ∈ s i then a i j else 0)
  have heq : ∀ i x, L_fam i x + c i = RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace +
      (∑ j ∈ s i, x.2.2 j * a i j) + c i := fun i x => by
    rw [scaGradCLM_txCov_finset (hH i) (s i) (a i) x]
  have hpos : ∀ i, 0 < L_fam i x_c + c i := fun i => by
    rw [heq]
    have hs : 0 ≤ ∑ j ∈ s i, x_c.2.2 j * a i j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hp_c j) (ha i j)
    linarith [hM i, hc i]
  have hd := hasFDerivAt_sum_logb_clm w L_fam c x_c hpos
  rw [sum_smul_scaGradCLM] at hd
  simpa only [heq] using hd

/-- Exact $\mathbb{R}$-Fréchet derivative of `beta1` at any `x_c ∈ scaCone`. -/
theorem hasFDerivAt_beta1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq) (u : Fin L → EuclideanSpace ℂ (Fin M))
    {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) :
    HasFDerivAt (beta1 wS f G H_SI sigmaBS_sq u)
      (scaGradCLM (fun _ => gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (fun _ => gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (gradBeta1P wS f G H_SI sigmaBS_sq u x_c)) x_c := by
  rw [funext (beta1_def wS f G H_SI sigmaBS_sq u)]
  have hd := hasFDerivAt_txCov_logb wS (fun l => echoPullMat (Finset.univ.erase l) G H_SI (u l))
    (fun l => isHermitian_echoPullMat _ G H_SI (u l)) (fun _ => Finset.univ)
    (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c (fun l => nonneg_trace_echoPullMat _ G H_SI (u l) hx_c)
  simp only [trace_echoPullMat, Finset.mem_univ, ↓reduceIte] at hd
  exact hd

/-- Exact $\mathbb{R}$-Fréchet derivative of `beta2` at any `x_c ∈ scaCone`. -/
theorem hasFDerivAt_beta2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) :
    HasFDerivAt (beta2 wU f G H_SI sigmaBS_sq b)
      (scaGradCLM (fun _ => gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (fun _ => gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (gradBeta2P wU f G H_SI sigmaBS_sq b x_c)) x_c := by
  rw [funext (beta2_def wU f G H_SI sigmaBS_sq b)]
  have hd := hasFDerivAt_txCov_logb wU (fun j => echoPullMat Finset.univ G H_SI (b j))
    (fun j => isHermitian_echoPullMat _ G H_SI (b j)) (fun j => Finset.univ.erase j)
    (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c (fun j => nonneg_trace_echoPullMat _ G H_SI (b j) hx_c)
  simp only [trace_echoPullMat, mul_ite, mul_zero] at hd
  rwa [show (fun j => ∑ t, if j ∈ Finset.univ.erase t then
      (wU t / Real.log 2 / beta2Denom f G H_SI sigmaBS_sq b x_c t) * ‖inner ℂ (b t) (f j)‖ ^ 2
      else 0) = gradBeta2P wU f G H_SI sigmaBS_sq b x_c from funext (sum_ite_mem_erase _)] at hd

private lemma beta3_clm_eq (h : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K)
    (x : SCAVars N K J L) :
    scaGradCLM (fun _ : Fin L => outerProd (h k) (h k))
        (fun i : Fin K => if i = k then 0 else outerProd (h k) (h k)) (fun _ : Fin J => 0) x =
      RCLike.re (((∑ l, x.1 l) + ∑ i ∈ Finset.univ.erase k, x.2.1 i) *
        outerProd (h k) (h k)).trace := by
  have htr : ∀ X : Matrix (Fin N) (Fin N) ℂ,
      ((outerProd (h k) (h k))ᴴ * X).trace = (X * outerProd (h k) (h k)).trace := fun X => by
    rw [conjTranspose_outerProd, Matrix.trace_mul_comm]
  have hW : (∑ i, RCLike.re ((if i = k then (0 : Matrix (Fin N) (Fin N) ℂ) else
        outerProd (h k) (h k))ᴴ * x.2.1 i).trace) =
      ∑ i ∈ Finset.univ.erase k, RCLike.re (x.2.1 i * outerProd (h k) (h k)).trace := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, conjTranspose_zero, zero_mul, Matrix.trace_zero, map_zero, zero_add]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
      rw [htr]
  simp only [scaGradCLM_apply, htr, hW, zero_mul, Finset.sum_const_zero, add_zero, add_mul,
    Finset.sum_mul, Matrix.trace_add, Matrix.trace_sum, map_add, map_sum]

private lemma beta3Denom_pos (h : Fin K → EuclideanSpace ℂ (Fin N)) {sigmaD_sq : Fin K → ℝ}
    (hD : ∀ k, 0 < sigmaD_sq k) {x : SCAVars N K J L} (hx : x ∈ scaCone N K J L) (k : Fin K) :
    0 < beta3Denom h sigmaD_sq x k := by
  rcases (mem_scaCone_iff x).mp hx with ⟨hS, hW, _⟩
  rw [beta3Denom_eq, re_trace_mul_outerProd, quadForm_add_left, quadForm_sum_left,
    quadForm_sum_left]
  have h1 : 0 ≤ ∑ l : Fin L, quadForm (x.1 l) (h k) :=
    Finset.sum_nonneg fun l _ => quadForm_nonneg_of_posSemidef (hS l) (h k)
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k, quadForm (x.2.1 i) (h k) :=
    Finset.sum_nonneg fun i _ => quadForm_nonneg_of_posSemidef (hW i) (h k)
  linarith [hD k]

private lemma sum_ite_gradBeta3W (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) :
    (fun k => ∑ t, if k = t then (0 : Matrix (Fin N) (Fin N) ℂ) else
      ((wD t / Real.log 2 / beta3Denom h sigmaD_sq x_c t : ℝ) : ℂ) • outerProd (h t) (h t)) =
      gradBeta3W wD h sigmaD_sq x_c := by
  ext k m n
  rw [gradBeta3W_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, zero_add]
  refine congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M m n)
    (Finset.sum_congr rfl fun t ht => ?_)
  have hne : k ≠ t := (Finset.ne_of_mem_erase ht).symm
  simp [hne]

/-- Exact $\mathbb{R}$-Fréchet derivative of `beta3` at any `x_c ∈ scaCone`, given by `gradBeta3S`
and `gradBeta3W`. -/
theorem hasFDerivAt_beta3 (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    {sigmaD_sq : Fin K → ℝ} (hD : ∀ k, 0 < sigmaD_sq k)
    {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) :
    HasFDerivAt (beta3 wD h sigmaD_sq)
      (scaGradCLM (fun _ => gradBeta3S wD h sigmaD_sq x_c)
        (gradBeta3W wD h sigmaD_sq x_c) (fun _ => 0)) x_c := by
  rw [funext (beta3_def wD h sigmaD_sq)]
  let L_fam : Fin K → SCAVars N K J L →L[ℝ] ℝ := fun t =>
    scaGradCLM (fun _ => outerProd (h t) (h t))
      (fun k => if k = t then 0 else outerProd (h t) (h t)) (fun _ => 0)
  have heq : ∀ t x, L_fam t x + sigmaD_sq t = beta3Denom h sigmaD_sq x t := fun t x => by
    rw [beta3Denom_eq, ← beta3_clm_eq]
  have hd := hasFDerivAt_sum_logb_clm wD L_fam sigmaD_sq x_c fun t => by
    rw [heq]; exact beta3Denom_pos h hD hx_c t
  rw [sum_smul_scaGradCLM] at hd
  simp only [heq, smul_ite, smul_zero, mul_zero, Finset.sum_const_zero, sum_ite_gradBeta3W] at hd
  exact hd

/-- Exact $\mathbb{R}$-Fréchet derivative of `coherentBeta1` at any `x_c ∈ scaCone`. -/
theorem hasFDerivAt_coherentBeta1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq) (u : Fin L → EuclideanSpace ℂ (Fin M))
    {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) :
    HasFDerivAt (coherentBeta1 wS f G H_SI sigmaBS_sq u)
      (scaGradCLM (fun _ => coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (fun _ => coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (coherentGradBeta1P wS f G H_SI sigmaBS_sq u x_c)) x_c := by
  rw [funext (coherentBeta1_def wS f G H_SI sigmaBS_sq u)]
  have hd := hasFDerivAt_txCov_logb wS
    (fun l => pullOuterProd (sensingInterfChannel G H_SI l) (u l))
    (fun _ => isHermitian_pullOuterProd _ _) (fun _ => Finset.univ)
    (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c (fun l => nonneg_trace_txCov_pullOuterProd hx_c _ (u l))
  simp only [Finset.mem_univ, ↓reduceIte] at hd
  exact hd

/-- Exact $\mathbb{R}$-Fréchet derivative of `coherentBeta2` at any `x_c ∈ scaCone`. -/
theorem hasFDerivAt_coherentBeta2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) :
    HasFDerivAt (coherentBeta2 wU f G H_SI sigmaBS_sq b)
      (scaGradCLM (fun _ => coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (fun _ => coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (coherentGradBeta2P wU f G H_SI sigmaBS_sq b x_c)) x_c := by
  rw [funext (coherentBeta2_def wU f G H_SI sigmaBS_sq b)]
  have hd := hasFDerivAt_txCov_logb wU (fun j => pullOuterProd (totalEchoChannel G H_SI) (b j))
    (fun _ => isHermitian_pullOuterProd _ _) (fun j => Finset.univ.erase j)
    (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c (fun j => nonneg_trace_txCov_pullOuterProd hx_c _ (b j))
  simp only [mul_ite, mul_zero] at hd
  rwa [show (fun j => ∑ t, if j ∈ Finset.univ.erase t then
      (wU t / Real.log 2 / coherentBeta2Denom f G H_SI sigmaBS_sq b x_c t) *
        ‖inner ℂ (b t) (f j)‖ ^ 2
      else 0) = coherentGradBeta2P wU f G H_SI sigmaBS_sq b x_c from
      funext (sum_ite_mem_erase _)] at hd

/-! ### Part 3: First-Order Taylor Global Overestimates -/

/-- First-order Taylor linearization $\hat{\beta}_1$ around `x_c`. -/
def hatBeta1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) : ℝ :=
  beta1 wS f G H_SI sigmaBS_sq u x_c +
    scaGradCLM (fun _ => gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
      (fun _ => gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
      (gradBeta1P wS f G H_SI sigmaBS_sq u x_c) (x - x_c)

/-- Unfolded formula for `hatBeta1`. -/
theorem hatBeta1_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) :
    hatBeta1 wS f G H_SI sigmaBS_sq u x_c x = beta1 wS f G H_SI sigmaBS_sq u x_c +
      scaGradCLM (fun _ => gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (fun _ => gradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (gradBeta1P wS f G H_SI sigmaBS_sq u x_c) (x - x_c) := by
  rfl

/-- First-order Taylor linearization $\hat{\beta}_2$ around `x_c`. -/
def hatBeta2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) : ℝ :=
  beta2 wU f G H_SI sigmaBS_sq b x_c +
    scaGradCLM (fun _ => gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
      (fun _ => gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
      (gradBeta2P wU f G H_SI sigmaBS_sq b x_c) (x - x_c)

/-- Unfolded formula for `hatBeta2`. -/
theorem hatBeta2_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) :
    hatBeta2 wU f G H_SI sigmaBS_sq b x_c x = beta2 wU f G H_SI sigmaBS_sq b x_c +
      scaGradCLM (fun _ => gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (fun _ => gradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (gradBeta2P wU f G H_SI sigmaBS_sq b x_c) (x - x_c) := by
  rfl

/-- First-order Taylor linearization $\hat{\beta}_3$ around `x_c` using `gradBeta3W`. -/
def hatBeta3 (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c x : SCAVars N K J L) : ℝ :=
  beta3 wD h sigmaD_sq x_c +
    scaGradCLM (fun _ => gradBeta3S wD h sigmaD_sq x_c)
      (gradBeta3W wD h sigmaD_sq x_c) (fun _ => 0) (x - x_c)

/-- Unfolded formula for `hatBeta3`. -/
theorem hatBeta3_def (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c x : SCAVars N K J L) :
    hatBeta3 wD h sigmaD_sq x_c x = beta3 wD h sigmaD_sq x_c +
      scaGradCLM (fun _ => gradBeta3S wD h sigmaD_sq x_c)
        (gradBeta3W wD h sigmaD_sq x_c) (fun _ => 0) (x - x_c) := by
  rfl

/-- First-order Taylor linearization $\hat{\beta}_3$ using `printedGradBeta3W`. -/
def printedHatBeta3 (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c x : SCAVars N K J L) : ℝ :=
  beta3 wD h sigmaD_sq x_c +
    scaGradCLM (fun _ => gradBeta3S wD h sigmaD_sq x_c)
      (printedGradBeta3W wD h sigmaD_sq x_c) (fun _ => 0) (x - x_c)

/-- Unfolded formula for `printedHatBeta3`. -/
theorem printedHatBeta3_def (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c x : SCAVars N K J L) :
    printedHatBeta3 wD h sigmaD_sq x_c x = beta3 wD h sigmaD_sq x_c +
      scaGradCLM (fun _ => gradBeta3S wD h sigmaD_sq x_c)
        (printedGradBeta3W wD h sigmaD_sq x_c) (fun _ => 0) (x - x_c) := by
  rfl

/-- Coherent first-order Taylor linearization $\hat{\beta}_1^{\mathrm{coh}}$ around `x_c`. -/
def coherentHatBeta1 (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) : ℝ :=
  coherentBeta1 wS f G H_SI sigmaBS_sq u x_c +
    scaGradCLM (fun _ => coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
      (fun _ => coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
      (coherentGradBeta1P wS f G H_SI sigmaBS_sq u x_c) (x - x_c)

/-- Unfolded formula for `coherentHatBeta1`. -/
theorem coherentHatBeta1_def (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) :
    coherentHatBeta1 wS f G H_SI sigmaBS_sq u x_c x = coherentBeta1 wS f G H_SI sigmaBS_sq u x_c +
      scaGradCLM (fun _ => coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (fun _ => coherentGradBeta1Cov wS f G H_SI sigmaBS_sq u x_c)
        (coherentGradBeta1P wS f G H_SI sigmaBS_sq u x_c) (x - x_c) := by
  rfl

/-- Coherent first-order Taylor linearization $\hat{\beta}_2^{\mathrm{coh}}$ around `x_c`. -/
def coherentHatBeta2 (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) : ℝ :=
  coherentBeta2 wU f G H_SI sigmaBS_sq b x_c +
    scaGradCLM (fun _ => coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
      (fun _ => coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
      (coherentGradBeta2P wU f G H_SI sigmaBS_sq b x_c) (x - x_c)

/-- Unfolded formula for `coherentHatBeta2`. -/
theorem coherentHatBeta2_def (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c x : SCAVars N K J L) :
    coherentHatBeta2 wU f G H_SI sigmaBS_sq b x_c x = coherentBeta2 wU f G H_SI sigmaBS_sq b x_c +
      scaGradCLM (fun _ => coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (fun _ => coherentGradBeta2Cov wU f G H_SI sigmaBS_sq b x_c)
        (coherentGradBeta2P wU f G H_SI sigmaBS_sq b x_c) (x - x_c) := by
  rfl

/-- Tightness of `hatBeta1` at `x_c`. -/
@[simp]
theorem hatBeta1_self (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    hatBeta1 wS f G H_SI sigmaBS_sq u x_c x_c = beta1 wS f G H_SI sigmaBS_sq u x_c := by
  simp [hatBeta1_def]

/-- Tightness of `hatBeta2` at `x_c`. -/
@[simp]
theorem hatBeta2_self (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    hatBeta2 wU f G H_SI sigmaBS_sq b x_c x_c = beta2 wU f G H_SI sigmaBS_sq b x_c := by
  simp [hatBeta2_def]

/-- Tightness of `hatBeta3` at `x_c`. -/
@[simp]
theorem hatBeta3_self (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) :
    hatBeta3 wD h sigmaD_sq x_c x_c = beta3 wD h sigmaD_sq x_c := by simp [hatBeta3_def]

/-- Tightness of `printedHatBeta3` at `x_c`. -/
@[simp]
theorem printedHatBeta3_self (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (sigmaD_sq : Fin K → ℝ) (x_c : SCAVars N K J L) :
    printedHatBeta3 wD h sigmaD_sq x_c x_c = beta3 wD h sigmaD_sq x_c := by
  simp [printedHatBeta3_def]

/-- Tightness of `coherentHatBeta1` at `x_c`. -/
@[simp]
theorem coherentHatBeta1_self (wS : Fin L → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (u : Fin L → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    coherentHatBeta1 wS f G H_SI sigmaBS_sq u x_c x_c =
      coherentBeta1 wS f G H_SI sigmaBS_sq u x_c := by simp [coherentHatBeta1_def]

/-- Tightness of `coherentHatBeta2` at `x_c`. -/
@[simp]
theorem coherentHatBeta2_self (wU : Fin J → ℝ) (f : Fin J → EuclideanSpace ℂ (Fin M))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (b : Fin J → EuclideanSpace ℂ (Fin M)) (x_c : SCAVars N K J L) :
    coherentHatBeta2 wU f G H_SI sigmaBS_sq b x_c x_c =
      coherentBeta2 wU f G H_SI sigmaBS_sq b x_c := by simp [coherentHatBeta2_def]

private lemma sum_logb_clm_le_taylor {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (L_fam : ι → SCAVars N K J L →L[ℝ] ℝ) (c : ι → ℝ) {x_c x : SCAVars N K J L}
    (hc_pos : ∀ i, 0 < L_fam i x_c + c i) (hx_pos : ∀ i, 0 < L_fam i x + c i) :
    (∑ i, w i * Real.logb 2 (L_fam i x + c i)) ≤
      (∑ i, w i * Real.logb 2 (L_fam i x_c + c i)) +
        (∑ i, (w i / Real.log 2 / (L_fam i x_c + c i)) • L_fam i) (x - x_c) := by
  rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.logb]
  have hcoef : 0 ≤ w i / Real.log 2 := div_nonneg (hw i) (Real.log_pos one_lt_two).le
  have hbound := Real.log_le_sub_one_of_pos (div_pos (hx_pos i) (hc_pos i))
  rw [Real.log_div (hx_pos i).ne' (hc_pos i).ne', div_sub_one (hc_pos i).ne',
    show (L_fam i x + c i) - (L_fam i x_c + c i) = L_fam i (x - x_c) by
      rw [map_sub]; ring] at hbound
  have hmul := mul_le_mul_of_nonneg_left (le_add_of_sub_left_le hbound) hcoef
  linarith [show w i * (Real.log (L_fam i x + c i) / Real.log 2) =
      (w i / Real.log 2) * Real.log (L_fam i x + c i) by ring,
    show (w i / Real.log 2) *
        (Real.log (L_fam i x_c + c i) + L_fam i (x - x_c) / (L_fam i x_c + c i)) =
      w i * (Real.log (L_fam i x_c + c i) / Real.log 2) +
        w i / Real.log 2 / (L_fam i x_c + c i) * L_fam i (x - x_c) by ring]

private lemma txCov_logb_le_taylor {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (M_fam : ι → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ i, (M_fam i).IsHermitian)
    (s : ι → Finset (Fin J)) (a : ι → Fin J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) {x_c x : SCAVars N K J L}
    (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L)
    (hM : ∀ y ∈ scaCone N K J L, ∀ i,
      0 ≤ RCLike.re (txCovarianceMat y.1 y.2.1 * M_fam i).trace) :
    let d := fun y i => RCLike.re (txCovarianceMat y.1 y.2.1 * M_fam i).trace +
      (∑ j ∈ s i, y.2.2 j * a i j) + c i
    (∑ i, w i * Real.logb 2 (d x i)) ≤ (∑ i, w i * Real.logb 2 (d x_c i)) +
      scaGradCLM (fun _ => ∑ i, ((w i / Real.log 2 / d x_c i : ℝ) : ℂ) • M_fam i)
        (fun _ => ∑ i, ((w i / Real.log 2 / d x_c i : ℝ) : ℂ) • M_fam i)
        (fun j => ∑ i, (w i / Real.log 2 / d x_c i) *
          (if j ∈ s i then a i j else 0)) (x - x_c) := by
  intro d
  let L_fam : ι → SCAVars N K J L →L[ℝ] ℝ := fun i =>
    scaGradCLM (fun _ => M_fam i) (fun _ => M_fam i) (fun j => if j ∈ s i then a i j else 0)
  have heq : ∀ y i, L_fam i y + c i = d y i := fun y i => by
    dsimp only [L_fam, d]; rw [scaGradCLM_txCov_finset (hH i) (s i) (a i) y]
  have hpos : ∀ y ∈ scaCone N K J L, ∀ i, 0 < L_fam i y + c i := fun y hy i => by
    rcases (mem_scaCone_iff y).mp hy with ⟨_, _, hp_y⟩
    rw [heq]
    have hs : 0 ≤ ∑ j ∈ s i, y.2.2 j * a i j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hp_y j) (ha i j)
    linarith [hM y hy i, hc i]
  have hle := sum_logb_clm_le_taylor hw L_fam c (hpos x_c hx_c) (hpos x hx)
  rw [sum_smul_scaGradCLM] at hle
  simpa only [heq] using hle

/-- Global Taylor overestimate `beta1 x ≤ hatBeta1 x_c x` on `scaCone`. -/
theorem beta1_le_hatBeta1 {wS : Fin L → ℝ} (hwS : ∀ l, 0 ≤ wS l)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (u : Fin L → EuclideanSpace ℂ (Fin M))
    {x_c x : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L) :
    beta1 wS f G H_SI sigmaBS_sq u x ≤ hatBeta1 wS f G H_SI sigmaBS_sq u x_c x := by
  rw [beta1_def, hatBeta1_def, beta1_def]
  have hle := txCov_logb_le_taylor hwS (fun l => echoPullMat (Finset.univ.erase l) G H_SI (u l))
    (fun l => isHermitian_echoPullMat _ G H_SI (u l)) (fun _ => Finset.univ)
    (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c hx (fun _ hy l => nonneg_trace_echoPullMat _ G H_SI (u l) hy)
  simp only [trace_echoPullMat, Finset.mem_univ, ↓reduceIte] at hle
  exact hle

/-- Global Taylor overestimate `beta2 x ≤ hatBeta2 x_c x` on `scaCone`. -/
theorem beta2_le_hatBeta2 {wU : Fin J → ℝ} (hwU : ∀ j, 0 ≤ wU j)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (b : Fin J → EuclideanSpace ℂ (Fin M))
    {x_c x : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L) :
    beta2 wU f G H_SI sigmaBS_sq b x ≤ hatBeta2 wU f G H_SI sigmaBS_sq b x_c x := by
  rw [beta2_def, hatBeta2_def, beta2_def]
  have hle := txCov_logb_le_taylor hwU (fun j => echoPullMat Finset.univ G H_SI (b j))
    (fun j => isHermitian_echoPullMat _ G H_SI (b j)) (fun j => Finset.univ.erase j)
    (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c hx (fun _ hy j => nonneg_trace_echoPullMat _ G H_SI (b j) hy)
  simp only [trace_echoPullMat, mul_ite, mul_zero] at hle
  rwa [show (fun j => ∑ t, if j ∈ Finset.univ.erase t then
      (wU t / Real.log 2 / beta2Denom f G H_SI sigmaBS_sq b x_c t) * ‖inner ℂ (b t) (f j)‖ ^ 2
      else 0) = gradBeta2P wU f G H_SI sigmaBS_sq b x_c from funext (sum_ite_mem_erase _)] at hle

/-- Global Taylor overestimate `beta3 x ≤ hatBeta3 x_c x` on `scaCone`. -/
theorem beta3_le_hatBeta3 {wD : Fin K → ℝ} (hwD : ∀ k, 0 ≤ wD k)
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {sigmaD_sq : Fin K → ℝ} (hD : ∀ k, 0 < sigmaD_sq k)
    {x_c x : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L) :
    beta3 wD h sigmaD_sq x ≤ hatBeta3 wD h sigmaD_sq x_c x := by
  rw [beta3_def, hatBeta3_def, beta3_def]
  let L_fam : Fin K → SCAVars N K J L →L[ℝ] ℝ := fun t =>
    scaGradCLM (fun _ => outerProd (h t) (h t))
      (fun k => if k = t then 0 else outerProd (h t) (h t)) (fun _ => 0)
  have heq : ∀ y t, L_fam t y + sigmaD_sq t = beta3Denom h sigmaD_sq y t := fun y t => by
    rw [beta3Denom_eq, ← beta3_clm_eq]
  have hle := sum_logb_clm_le_taylor hwD L_fam sigmaD_sq
    (fun t => by rw [heq]; exact beta3Denom_pos h hD hx_c t)
    (fun t => by rw [heq]; exact beta3Denom_pos h hD hx t)
  rw [sum_smul_scaGradCLM] at hle
  simp only [heq, smul_ite, smul_zero, mul_zero, Finset.sum_const_zero, sum_ite_gradBeta3W] at hle
  exact hle

/-- Global Taylor overestimate `coherentBeta1 x ≤ coherentHatBeta1 x_c x` on `scaCone`. -/
theorem coherentBeta1_le_coherentHatBeta1 {wS : Fin L → ℝ} (hwS : ∀ l, 0 ≤ wS l)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (u : Fin L → EuclideanSpace ℂ (Fin M))
    {x_c x : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L) :
    coherentBeta1 wS f G H_SI sigmaBS_sq u x ≤
      coherentHatBeta1 wS f G H_SI sigmaBS_sq u x_c x := by
  rw [coherentBeta1_def, coherentHatBeta1_def, coherentBeta1_def]
  have hle := txCov_logb_le_taylor hwS
    (fun l => pullOuterProd (sensingInterfChannel G H_SI l) (u l))
    (fun _ => isHermitian_pullOuterProd _ _) (fun _ => Finset.univ)
    (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c hx (fun _ hy l => nonneg_trace_txCov_pullOuterProd hy _ (u l))
  simp only [Finset.mem_univ, ↓reduceIte] at hle
  exact hle

/-- Global Taylor overestimate `coherentBeta2 x ≤ coherentHatBeta2 x_c x` on `scaCone`. -/
theorem coherentBeta2_le_coherentHatBeta2 {wU : Fin J → ℝ} (hwU : ∀ j, 0 ≤ wU j)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (G : Fin L → Matrix (Fin M) (Fin N) ℂ)
    (H_SI : Matrix (Fin M) (Fin N) ℂ) {sigmaBS_sq : ℝ} (hBS : 0 < sigmaBS_sq)
    (b : Fin J → EuclideanSpace ℂ (Fin M))
    {x_c x : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L) :
    coherentBeta2 wU f G H_SI sigmaBS_sq b x ≤
      coherentHatBeta2 wU f G H_SI sigmaBS_sq b x_c x := by
  rw [coherentBeta2_def, coherentHatBeta2_def, coherentBeta2_def]
  have hle := txCov_logb_le_taylor hwU (fun j => pullOuterProd (totalEchoChannel G H_SI) (b j))
    (fun _ => isHermitian_pullOuterProd _ _) (fun j => Finset.univ.erase j)
    (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
    (fun _ => hBS) hx_c hx (fun _ hy j => nonneg_trace_txCov_pullOuterProd hy _ (b j))
  simp only [mul_ite, mul_zero] at hle
  rwa [show (fun j => ∑ t, if j ∈ Finset.univ.erase t then
      (wU t / Real.log 2 / coherentBeta2Denom f G H_SI sigmaBS_sq b x_c t) *
        ‖inner ℂ (b t) (f j)‖ ^ 2
      else 0) = coherentGradBeta2P wU f G H_SI sigmaBS_sq b x_c from
      funext (sum_ite_mem_erase _)] at hle

/-! ### Part 4: Concave SCA Lower-Bound Surrogates -/

/-- Concave SCA lower-bound surrogate $\widehat{\mathrm{WSR}}$ constructed around `x_c` using
`hatBeta3`. -/
def hatWSR (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c x : SCAVars N K J L) : ℝ :=
  alpha1 wS f G H_SI sigmaBS_sq u x + alpha2 wU f G H_SI sigmaBS_sq b x +
    alpha3 wD h sigmaD_sq x - hatBeta1 wS f G H_SI sigmaBS_sq u x_c x -
    hatBeta2 wU f G H_SI sigmaBS_sq b x_c x - hatBeta3 wD h sigmaD_sq x_c x

/-- Unfolded formula for `hatWSR`. -/
theorem hatWSR_def (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c x : SCAVars N K J L) :
    hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x =
      alpha1 wS f G H_SI sigmaBS_sq u x + alpha2 wU f G H_SI sigmaBS_sq b x +
        alpha3 wD h sigmaD_sq x - hatBeta1 wS f G H_SI sigmaBS_sq u x_c x -
        hatBeta2 wU f G H_SI sigmaBS_sq b x_c x - hatBeta3 wD h sigmaD_sq x_c x := by
  rfl

/-- Surrogate objective $\widehat{\mathrm{WSR}}$ constructed around `x_c` using `printedHatBeta3`.
-/
def printedHatWSR (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c x : SCAVars N K J L) : ℝ :=
  alpha1 wS f G H_SI sigmaBS_sq u x + alpha2 wU f G H_SI sigmaBS_sq b x +
    alpha3 wD h sigmaD_sq x - hatBeta1 wS f G H_SI sigmaBS_sq u x_c x -
    hatBeta2 wU f G H_SI sigmaBS_sq b x_c x - printedHatBeta3 wD h sigmaD_sq x_c x

/-- Unfolded formula for `printedHatWSR`. -/
theorem printedHatWSR_def (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c x : SCAVars N K J L) :
    printedHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x =
      alpha1 wS f G H_SI sigmaBS_sq u x + alpha2 wU f G H_SI sigmaBS_sq b x +
        alpha3 wD h sigmaD_sq x - hatBeta1 wS f G H_SI sigmaBS_sq u x_c x -
        hatBeta2 wU f G H_SI sigmaBS_sq b x_c x - printedHatBeta3 wD h sigmaD_sq x_c x := by
  rfl

/-- Coherent concave SCA lower-bound surrogate $\widehat{\mathrm{WSR}}^{\mathrm{coh}}$. -/
def coherentHatWSR (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c x : SCAVars N K J L) : ℝ :=
  coherentAlpha1 wS f G H_SI sigmaBS_sq u x + coherentAlpha2 wU f G H_SI sigmaBS_sq b x +
    alpha3 wD h sigmaD_sq x - coherentHatBeta1 wS f G H_SI sigmaBS_sq u x_c x -
    coherentHatBeta2 wU f G H_SI sigmaBS_sq b x_c x - hatBeta3 wD h sigmaD_sq x_c x

/-- Unfolded formula for `coherentHatWSR`. -/
theorem coherentHatWSR_def (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c x : SCAVars N K J L) :
    coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x =
      coherentAlpha1 wS f G H_SI sigmaBS_sq u x + coherentAlpha2 wU f G H_SI sigmaBS_sq b x +
        alpha3 wD h sigmaD_sq x - coherentHatBeta1 wS f G H_SI sigmaBS_sq u x_c x -
        coherentHatBeta2 wU f G H_SI sigmaBS_sq b x_c x - hatBeta3 wD h sigmaD_sq x_c x := by
  rfl

/-- Exact tightness of `hatWSR` at `x_c`. -/
@[simp]
theorem hatWSR_self (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) :
    hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x_c =
      tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c := by
  simp [hatWSR_def, tildeWSR_def]

/-- Exact tightness of `printedHatWSR` at `x_c`. -/
@[simp]
theorem printedHatWSR_self (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) :
    printedHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x_c =
      tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c := by
  simp [printedHatWSR_def, tildeWSR_def]

/-- Exact tightness of `coherentHatWSR` at `x_c`. -/
@[simp]
theorem coherentHatWSR_self (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    (sigmaBS_sq : ℝ) (sigmaD_sq : Fin K → ℝ)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) :
    coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x_c =
      coherentTildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c := by
  simp [coherentHatWSR_def, coherentTildeWSR_def]

/-- Exact agreement of `coherentHatWSR` at `x_c` with `weightedSumRateMat`. -/
theorem coherentHatWSR_self_eq_weightedSumRateMat
    (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ}
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    (hu : IsUnitNormFamily u) (hb : IsUnitNormFamily b)
    {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L)
    (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k) :
    coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x_c =
      weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c.1 x_c.2.1 x_c.2.2 := by
  rcases (mem_scaCone_iff x_c).mp hx_c with ⟨hS, hW, hp⟩
  rw [coherentHatWSR_self,
    weightedSumRateMat_eq_coherent_dc wS wU wD f h G H_SI hu hb hS hW hp hBS hD]

/-- Global lower-bound property `hatWSR x_c x ≤ tildeWSR x` on `scaCone`. -/
theorem hatWSR_le_tildeWSR {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {x_c x : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L) :
    hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x ≤
      tildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x := by
  rw [hatWSR_def, tildeWSR_def]
  linarith [beta1_le_hatBeta1 hwS f G H_SI hBS u hx_c hx,
    beta2_le_hatBeta2 hwU f G H_SI hBS b hx_c hx, beta3_le_hatBeta3 hwD h hD hx_c hx]

/-- Global lower-bound property `coherentHatWSR x_c x ≤ coherentTildeWSR x` on `scaCone`. -/
theorem coherentHatWSR_le_coherentTildeWSR {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    {x_c x : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L) (hx : x ∈ scaCone N K J L) :
    coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c x ≤
      coherentTildeWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x := by
  rw [coherentHatWSR_def, coherentTildeWSR_def]
  linarith [coherentBeta1_le_coherentHatBeta1 hwS f G H_SI hBS u hx_c hx,
    coherentBeta2_le_coherentHatBeta2 hwU f G H_SI hBS b hx_c hx,
    beta3_le_hatBeta3 hwD h hD hx_c hx]

/-- Global lower-bound property of `coherentHatWSR` below `weightedSumRateMat` on `scaCone`. -/
theorem coherentHatWSR_le_weightedSumRateMat {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    {u : Fin L → EuclideanSpace ℂ (Fin M)} {b : Fin J → EuclideanSpace ℂ (Fin M)}
    (hu : IsUnitNormFamily u) (hb : IsUnitNormFamily b)
    {x_c : SCAVars N K J L} (hx_c : x_c ∈ scaCone N K J L)
    {S : Fin L → Matrix (Fin N) (Fin N) ℂ} {W : Fin K → Matrix (Fin N) (Fin N) ℂ}
    {p : Fin J → ℝ} (hx : (S, W, p) ∈ scaCone N K J L) :
    coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c (S, W, p) ≤
      weightedSumRateMat wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b S W p := by
  rcases (mem_scaCone_iff (S, W, p)).mp hx with ⟨hS, hW, hp⟩
  rw [weightedSumRateMat_eq_coherent_dc wS wU wD f h G H_SI hu hb hS hW hp hBS hD]
  exact coherentHatWSR_le_coherentTildeWSR hwS hwU hwD f h G H_SI hBS hD u b hx_c hx

private lemma concaveOn_sub_affine {g : SCAVars N K J L → ℝ}
    (hg : ConcaveOn ℝ (scaCone N K J L) g) (c : ℝ) (L_clm : SCAVars N K J L →L[ℝ] ℝ)
    (x_c : SCAVars N K J L) :
    ConcaveOn ℝ (scaCone N K J L) (fun x => g x - (c + L_clm (x - x_c))) := by
  have hneg : ConcaveOn ℝ (scaCone N K J L) (fun x => -(c + L_clm (x - x_c))) := by
    refine ⟨convex_scaCone, fun x _ y _ a b _ _ hab => ?_⟩
    have hsub : (a • x + b • y) - x_c = a • (x - x_c) + b • (y - x_c) := by
      calc (a • x + b • y) - x_c
        _ = (a • x + b • y) - (a + b) • x_c := by rw [hab, one_smul]
        _ = a • (x - x_c) + b • (y - x_c) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [hsub, map_add, map_smul, smul_eq_mul]
    have hc : (a + b) * c = c := by rw [hab, one_mul]
    linarith [show a * -(c + L_clm (x - x_c)) + b * -(c + L_clm (y - x_c)) =
      -((a + b) * c + (a * L_clm (x - x_c) + b * L_clm (y - x_c))) by ring]
  exact (hg.add hneg).congr fun x _ => sub_eq_add_neg _ _

/-- Concavity of `hatWSR` on `scaCone`. -/
theorem concaveOn_hatWSR {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) :
    ConcaveOn ℝ (scaCone N K J L) (hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c) := by
  rw [funext (hatWSR_def wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)]
  simp only [hatBeta1_def, hatBeta2_def, hatBeta3_def]
  refine concaveOn_sub_affine (concaveOn_sub_affine (concaveOn_sub_affine ?_ _ _ x_c) _ _ x_c)
    _ _ x_c
  exact ((concaveOn_alpha1 hwS f G H_SI hBS u).add (concaveOn_alpha2 hwU f G H_SI hBS b)).add
    (concaveOn_alpha3 hwD h hD)

/-- Concavity of `coherentHatWSR` on `scaCone`. -/
theorem concaveOn_coherentHatWSR {wS : Fin L → ℝ} {wU : Fin J → ℝ} {wD : Fin K → ℝ}
    (hwS : ∀ l, 0 ≤ wS l) (hwU : ∀ j, 0 ≤ wU j) (hwD : ∀ k, 0 ≤ wD k)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) :
    ConcaveOn ℝ (scaCone N K J L)
      (coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c) := by
  rw [funext (coherentHatWSR_def wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)]
  simp only [coherentHatBeta1_def, coherentHatBeta2_def, hatBeta3_def]
  refine concaveOn_sub_affine (concaveOn_sub_affine (concaveOn_sub_affine ?_ _ _ x_c) _ _ x_c)
    _ _ x_c
  exact ((concaveOn_coherentAlpha1 hwS f G H_SI hBS u).add
    (concaveOn_coherentAlpha2 hwU f G H_SI hBS b)).add (concaveOn_alpha3 hwD h hD)

private lemma contOn_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → SCAVars N K J L → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) (scaCone N K J L)) :
    ContinuousOn (fun x => ∑ i ∈ s, g i x) (scaCone N K J L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    refine ((hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))).congr fun x _ => ?_
    simp [Finset.sum_insert hi]

private lemma continuousOn_txCov_logb {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (M_fam : ι → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ i, (M_fam i).IsHermitian)
    (hM : ∀ i, ∀ x ∈ scaCone N K J L, 0 ≤ RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace)
    (s : ι → Finset (Fin J)) (a : ι → Fin J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ContinuousOn (fun x => ∑ i, w i * Real.logb 2
      (RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace +
        (∑ j ∈ s i, x.2.2 j * a i j) + c i)) (scaCone N K J L) := by
  let L_fam : ι → SCAVars N K J L →L[ℝ] ℝ := fun i =>
    scaGradCLM (fun _ => M_fam i) (fun _ => M_fam i) (fun j => if j ∈ s i then a i j else 0)
  have heq : ∀ i x, L_fam i x + c i = RCLike.re (txCovarianceMat x.1 x.2.1 * M_fam i).trace +
      (∑ j ∈ s i, x.2.2 j * a i j) + c i := fun i x => by
    rw [scaGradCLM_txCov_finset (hH i) (s i) (a i) x]
  refine (contOn_finset_sum Finset.univ fun i _ => ?_).congr fun x _ =>
    Finset.sum_congr rfl fun i _ => congrArg (fun t => w i * Real.logb 2 t) (heq i x).symm
  have hcont_arg : ContinuousOn (fun x => L_fam i x + c i) (scaCone N K J L) :=
    ((L_fam i).continuous.add continuous_const).continuousOn
  have hne : ∀ x ∈ scaCone N K J L, L_fam i x + c i ≠ 0 := fun x hx => by
    rcases (mem_scaCone_iff x).mp hx with ⟨_, _, hp⟩
    rw [heq]
    have hs : 0 ≤ ∑ j ∈ s i, x.2.2 j * a i j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (ha i j)
    linarith [hM i x hx, hc i]
  exact continuousOn_const.mul ((hcont_arg.log hne).div_const _)

private lemma continuousOn_alpha3 (wD : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin N))
    {sigmaD_sq : Fin K → ℝ} (hD : ∀ k, 0 < sigmaD_sq k) :
    ContinuousOn (alpha3 wD h sigmaD_sq) (scaCone N K J L) := by
  rw [funext (alpha3_def wD h sigmaD_sq)]
  refine (continuousOn_txCov_logb wD (fun k => outerProd (h k) (h k))
    (fun k => (posSemidef_outerProd_self (h k)).isHermitian)
    (fun k x hx => by
      rcases (mem_scaCone_iff x).mp hx with ⟨hS, hW, _⟩
      rw [re_trace_mul_outerProd]
      exact quadForm_nonneg_of_posSemidef (posSemidef_txCovarianceMat hS hW) (h k))
    (fun _ => ∅) (fun _ _ => 0) (fun _ _ => le_rfl) sigmaD_sq hD).congr fun x _ =>
      Finset.sum_congr rfl fun k _ => by simp

private lemma continuous_affine_clm (c : ℝ) (L_clm : SCAVars N K J L →L[ℝ] ℝ)
    (x_c : SCAVars N K J L) : Continuous (fun x => c + L_clm (x - x_c)) :=
  continuous_const.add (L_clm.continuous.comp (continuous_id.sub continuous_const))

/-- Continuity of `hatWSR` on `scaCone` under positive AWGN variances. -/
theorem continuousOn_hatWSR (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) :
    ContinuousOn (hatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c) (scaCone N K J L) := by
  rw [funext (hatWSR_def wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)]
  simp only [hatBeta1_def, hatBeta2_def, hatBeta3_def]
  have ha1 : ContinuousOn (alpha1 wS f G H_SI sigmaBS_sq u) (scaCone N K J L) := by
    rw [funext (alpha1_def wS f G H_SI sigmaBS_sq u)]
    exact (continuousOn_txCov_logb wS (fun l => echoPullMat Finset.univ G H_SI (u l))
      (fun l => isHermitian_echoPullMat _ G H_SI (u l))
      (fun l _ hx => nonneg_trace_echoPullMat _ G H_SI (u l) hx) (fun _ => Finset.univ)
      (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
      (fun _ => hBS)).congr fun x _ => Finset.sum_congr rfl fun l _ => by rw [trace_echoPullMat]
  have ha2 : ContinuousOn (alpha2 wU f G H_SI sigmaBS_sq b) (scaCone N K J L) := by
    rw [funext (alpha2_def wU f G H_SI sigmaBS_sq b)]
    exact (continuousOn_txCov_logb wU (fun j => echoPullMat Finset.univ G H_SI (b j))
      (fun j => isHermitian_echoPullMat _ G H_SI (b j))
      (fun j _ hx => nonneg_trace_echoPullMat _ G H_SI (b j) hx) (fun _ => Finset.univ)
      (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
      (fun _ => hBS)).congr fun x _ => Finset.sum_congr rfl fun j _ => by rw [trace_echoPullMat]
  exact (((((ha1.add ha2).add (continuousOn_alpha3 wD h hD)).sub
    (continuous_affine_clm _ _ x_c).continuousOn).sub
    (continuous_affine_clm _ _ x_c).continuousOn).sub
    (continuous_affine_clm _ _ x_c).continuousOn)

/-- Continuity of `coherentHatWSR` on `scaCone` under positive AWGN variances. -/
theorem continuousOn_coherentHatWSR (wS : Fin L → ℝ) (wU : Fin J → ℝ) (wD : Fin K → ℝ)
    (f : Fin J → EuclideanSpace ℂ (Fin M)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (G : Fin L → Matrix (Fin M) (Fin N) ℂ) (H_SI : Matrix (Fin M) (Fin N) ℂ)
    {sigmaBS_sq : ℝ} {sigmaD_sq : Fin K → ℝ} (hBS : 0 < sigmaBS_sq) (hD : ∀ k, 0 < sigmaD_sq k)
    (u : Fin L → EuclideanSpace ℂ (Fin M)) (b : Fin J → EuclideanSpace ℂ (Fin M))
    (x_c : SCAVars N K J L) :
    ContinuousOn (coherentHatWSR wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)
      (scaCone N K J L) := by
  rw [funext (coherentHatWSR_def wS wU wD f h G H_SI sigmaBS_sq sigmaD_sq u b x_c)]
  simp only [coherentHatBeta1_def, coherentHatBeta2_def, hatBeta3_def]
  have ha1 : ContinuousOn (coherentAlpha1 wS f G H_SI sigmaBS_sq u) (scaCone N K J L) := by
    rw [funext (coherentAlpha1_def wS f G H_SI sigmaBS_sq u)]
    exact continuousOn_txCov_logb wS
      (fun l => pullOuterProd (G l) (u l) + pullOuterProd (sensingInterfChannel G H_SI l) (u l))
      (fun _ => (isHermitian_pullOuterProd _ _).add (isHermitian_pullOuterProd _ _))
      (fun l x hx => by
        rw [mul_add, Matrix.trace_add, map_add]
        exact add_nonneg (nonneg_trace_txCov_pullOuterProd hx (G l) (u l))
          (nonneg_trace_txCov_pullOuterProd hx (sensingInterfChannel G H_SI l) (u l)))
      (fun _ => Finset.univ) (fun l j => ‖inner ℂ (u l) (f j)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (fun _ => sigmaBS_sq) (fun _ => hBS)
  have ha2 : ContinuousOn (coherentAlpha2 wU f G H_SI sigmaBS_sq b) (scaCone N K J L) := by
    rw [funext (coherentAlpha2_def wU f G H_SI sigmaBS_sq b)]
    exact continuousOn_txCov_logb wU (fun j => pullOuterProd (totalEchoChannel G H_SI) (b j))
      (fun _ => isHermitian_pullOuterProd _ _)
      (fun j _ hx => nonneg_trace_txCov_pullOuterProd hx _ (b j)) (fun _ => Finset.univ)
      (fun j i => ‖inner ℂ (b j) (f i)‖ ^ 2) (fun _ _ => sq_nonneg _) (fun _ => sigmaBS_sq)
      (fun _ => hBS)
  exact (((((ha1.add ha2).add (continuousOn_alpha3 wD h hD)).sub
    (continuous_affine_clm _ _ x_c).continuousOn).sub
    (continuous_affine_clm _ _ x_c).continuousOn).sub
    (continuous_affine_clm _ _ x_c).continuousOn)

end SCASurrogateModel

end

end Papers.arxiv_2412_19470
