module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julyan Arbel, Stéphane Girard, Hadrien
   Lorenzo, "Shrinkage for Extreme Partial Least-Squares", arXiv:2403.09503 (v1),
   https://arxiv.org/abs/2403.09503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Core Definitions for Shrinkage Extreme Partial Least-Squares (SEPaLS)

This module formalizes the foundational definitions, estimators, variational characterizations,
and diagnostic functionals from `arXiv:2403.09503v1`:

1. **Euclidean geometry, $\ell_1$ norm, real sign, and orthogonal hyperplane projection**:
   the $\ell_1$ norm `l1Norm` on `EuclideanSpace ℝ (Fin p)`, the real sign function `realSign`,
   and the orthogonal projection $P_b^\perp(x) = x - \langle b, x \rangle b$ (`orthoProj`,
   `orthoProjCLM`) onto the hyperplane orthogonal to a unit direction $b \in S^{p-1}$.
2. **Probabilistic asymptotic relations**: equivalence in probability
   $A_n \stackrel{\mathbb{P}}{\sim} B_n$ (`EquivInProb`), little-$o$ in probability
   $A_n = o_{\mathbb{P}}(B_n)$ (`IsLittleOInProb`), and big-$O$ in probability
   $A_n = \mathcal{O}_{\mathbb{P}}(B_n)$ (`IsBigOInProb`).
3. **Single-index inverse regression model $(A_0)$ and the EPLS estimator**:
   the inverse regression model $X = g(Y)\beta + \varepsilon$ (`IsInverseRegressionModel`),
   empirical survival function $\hat{\bar F}(y_n)$ (`empSurvival`), empirical first-order tail
   moment $\hat m_Y(y_n)$ (`empTailMoment`), observation weights $\Phi_i(y_n, Y_{1:n})$
   (`eplsWeight`), empirical tail cross-covariance vector $\hat v(y_n)$ (`eplsVec`), and the EPLS
   estimator $\hat\beta(y_n) = \hat\beta_{\mathrm{ml}}(y_n) = \hat v(y_n) / \|\hat v(y_n)\|_2$
   (`eplsEstimator`), together with its unique maximization of
   $\beta \mapsto \langle \beta, \hat v(y_n) \rangle$ on the unit sphere $S^{p-1}$.
4. **SEPaLS conjugate and sparse MAP estimators**: the likelihood scale
   $K_n = \theta_n \|\hat v(y_n)\|_2$ (`sepalsScale`), conjugate von Mises–Fisher posterior
   parameters and MAP estimator $\hat\beta_{\mathrm{map}}^{\mathrm{c}}(y_n)$ (`conjPostParam`,
   `conjPostConc`, `conjMapVec`, `conjMapEstimator`), the soft-thresholding shrinkage operator
   $S_\lambda(x) = \mathrm{sign}(x)(|x| - \lambda)\mathbf{1}\{|x| > \lambda\}$ (`shrinkageOp`),
   and the sparse Laplace MAP estimator $\hat\beta_{\mathrm{map}}^{\mathrm{s}}(y_n)$
   (`sparseUnnormVec`, `sparseMapVec`, `sparseMapEstimator`).
5. **Simulation and real-data diagnostics**: the Clayton copula $C_\theta(u, v)$ and its rotated
   counterpart $\tilde C_\theta(u, v)$ with Kendall's $\tau(\theta) = \theta / (\theta + 2)$
   (`claytonCopula`, `rotatedClaytonCopula`, `claytonKendallTau`, `rotatedClaytonKendallTau`),
   the replication similarity measure $R(y) \in [0, 1]$ (`similarityMeasure`), the Hill tail-index
   estimator $\hat\gamma_Y(k)$ (`hillEstimator`), and the conditional tail correlation measures
   (`empTailCov`, `empTailVar`, `empTailStd`, `empTailCorr`).

## Main declarations

- `Papers.arxiv_2403_09503.l1Norm`, `Papers.arxiv_2403_09503.realSign`,
  `Papers.arxiv_2403_09503.orthoProj`, `Papers.arxiv_2403_09503.orthoProjCLM`
- `Papers.arxiv_2403_09503.EquivInProb`, `Papers.arxiv_2403_09503.IsLittleOInProb`,
  `Papers.arxiv_2403_09503.IsBigOInProb`
- `Papers.arxiv_2403_09503.IsInverseRegressionModel`,
  `Papers.arxiv_2403_09503.empSurvival`, `Papers.arxiv_2403_09503.empTailMoment`,
  `Papers.arxiv_2403_09503.eplsWeight`, `Papers.arxiv_2403_09503.eplsVec`,
  `Papers.arxiv_2403_09503.eplsEstimator`,
  `Papers.arxiv_2403_09503.inner_le_inner_eplsEstimator`,
  `Papers.arxiv_2403_09503.inner_eplsVec_eq_norm_iff`
- `Papers.arxiv_2403_09503.sepalsScale`, `Papers.arxiv_2403_09503.conjPostParam`,
  `Papers.arxiv_2403_09503.conjPostConc`, `Papers.arxiv_2403_09503.conjMapVec`,
  `Papers.arxiv_2403_09503.conjMapEstimator`, `Papers.arxiv_2403_09503.shrinkageOp`,
  `Papers.arxiv_2403_09503.sparseUnnormVec`, `Papers.arxiv_2403_09503.sparseMapVec`,
  `Papers.arxiv_2403_09503.sparseMapEstimator`
- `Papers.arxiv_2403_09503.claytonCopula`, `Papers.arxiv_2403_09503.rotatedClaytonCopula`,
  `Papers.arxiv_2403_09503.claytonKendallTau`,
  `Papers.arxiv_2403_09503.rotatedClaytonKendallTau`,
  `Papers.arxiv_2403_09503.similarityMeasure`, `Papers.arxiv_2403_09503.hillEstimator`,
  `Papers.arxiv_2403_09503.empTailCorr`

## Source correspondence

- `content.tex` lines 90–93: `EquivInProb`, `IsLittleOInProb`,
  `IsBigOInProb`.
- `\label{MM}` (line 106): `IsInverseRegressionModel`,
  `IsInverseRegressionModel.norm_le_abs_add_norm`.
- `\label{def:EPLS}`, `\label{eq-vhat}` (Definition 1, lines 114–135):
  `empSurvival`, `empTailMoment`, `eplsWeight`, `eplsVec`, `eplsEstimator`,
  `inner_le_inner_eplsEstimator`, `inner_eplsVec_eq_norm_iff`.
- `\label{prop:conj}` (Proposition 4, lines 280–293) & `\label{prop-asymp-conj}` (line 316):
  `sepalsScale`, `conjPostParam`, `conjPostConc`, `conjMapVec`, `conjMapEstimator`, `orthoProj`.
- `\label{prop:sparse}` (Proposition 6, lines 368–378): `shrinkageOp`, `sparseUnnormVec`,
  `sparseMapVec`, `sparseMapEstimator`.
- `\label{sub-design}` (Section 4.1–4.2, lines 423–467) & `\label{sec-appBEPLS}`,
  `\label{eqcorX}` (Section 5, lines 545–588): `claytonCopula`,
  `rotatedClaytonCopula`, `claytonKendallTau`, `rotatedClaytonKendallTau`, `similarityMeasure`,
  `hillEstimator`, `empTailCorr`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2403_09503

/-! ### 1. Euclidean Geometry, $\ell_1$ Norm, Real Sign, and Orthogonal Hyperplane Projection -/

/-- The $\ell_1$ norm $\|\beta\|_1 = \sum_{j=1}^p |\beta_j|$ of a vector in
`EuclideanSpace ℝ (Fin p)`. -/
def l1Norm {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin p, |x j|

/-- Definitional expansion of `l1Norm`. -/
theorem l1Norm_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    l1Norm x = ∑ j : Fin p, |x j| := rfl

@[simp, grind =]
theorem l1Norm_zero (p : ℕ) : l1Norm (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  simp [l1Norm_def]

@[simp, grind =]
theorem l1Norm_neg {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm_def]

theorem l1Norm_smul {p : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- The $\ell_1$ norm is nonnegative. -/
theorem l1Norm_nonneg {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)

@[simp, grind =]
theorem l1Norm_eq_zero_iff {p : ℕ} {x : EuclideanSpace ℝ (Fin p)} :
    l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (x j)]
  refine ⟨fun h ↦ ?_, fun h j _ ↦ by simp [h]⟩
  ext j
  exact abs_eq_zero.mp (h j (Finset.mem_univ j))

/-- The real sign function $\mathrm{sign}(x) \in \{-1, 0, 1\}$. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional expansion of `realSign`. -/
theorem realSign_def (x : ℝ) :
    realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

@[simp, grind =]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign_def]

theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign_def, hx]

theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnot : ¬(0 < x) := not_lt.mpr hx.le
  simp [realSign_def, hnot, hx]

@[simp, grind =]
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [realSign_of_pos hx, realSign_of_neg (neg_lt_zero.mpr hx)]

@[simp, grind =]
theorem realSign_mul_abs (x : ℝ) : realSign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx, one_mul]

@[simp, grind =]
theorem realSign_mul_self (x : ℝ) : realSign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [realSign_of_pos hx, abs_of_pos hx, one_mul]

theorem abs_realSign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |realSign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [realSign_of_neg h, abs_neg, abs_one]
  · rw [realSign_of_pos h, abs_one]

theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_realSign_of_ne_zero hx]

theorem realSign_mul_of_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    realSign (c * x) = realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_of_neg hx, realSign_of_neg (mul_neg_of_pos_of_neg hc hx)]
  · simp
  · rw [realSign_of_pos hx, realSign_of_pos (mul_pos hc hx)]

/-- Orthogonal projection $P_b^\perp(x) = x - \langle b, x \rangle b$ onto the hyperplane
orthogonal to $b$. -/
def orthoProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b x : E) : E :=
  x - ⟪b, x⟫ • b

/-- Definitional expansion of `orthoProj`. -/
theorem orthoProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b x : E) :
    orthoProj b x = x - ⟪b, x⟫ • b := rfl

section OrthoProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp, grind =]
theorem orthoProj_zero (b : E) : orthoProj b 0 = 0 := by
  simp [orthoProj_def]

theorem orthoProj_add (b x y : E) :
    orthoProj b (x + y) = orthoProj b x + orthoProj b y := by
  simp only [orthoProj_def, inner_add_right, add_smul]
  abel

theorem orthoProj_sub (b x y : E) :
    orthoProj b (x - y) = orthoProj b x - orthoProj b y := by
  simp only [orthoProj_def, inner_sub_right, sub_smul]
  abel

theorem orthoProj_smul (b : E) (c : ℝ) (x : E) :
    orthoProj b (c • x) = c • orthoProj b x := by
  simp only [orthoProj_def, real_inner_smul_right, smul_sub, smul_smul]

theorem orthoProj_self {b : E} (hb : ‖b‖ = 1) : orthoProj b b = 0 := by
  rw [orthoProj_def, real_inner_self_eq_norm_sq, hb, one_pow, one_smul, sub_self]

theorem orthoProj_smul_self {b : E} (hb : ‖b‖ = 1) (c : ℝ) : orthoProj b (c • b) = 0 := by
  rw [orthoProj_smul, orthoProj_self hb, smul_zero]

theorem inner_orthoProj_left {b : E} (hb : ‖b‖ = 1) (x : E) :
    ⟪b, orthoProj b x⟫ = 0 := by
  rw [orthoProj_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb,
    one_pow, mul_one, sub_self]

theorem inner_orthoProj_right {b : E} (hb : ‖b‖ = 1) (x : E) :
    ⟪orthoProj b x, b⟫ = 0 := by
  rw [real_inner_comm, inner_orthoProj_left hb]

theorem orthoProj_idem {b : E} (hb : ‖b‖ = 1) (x : E) :
    orthoProj b (orthoProj b x) = orthoProj b x := by
  rw [orthoProj_def, inner_orthoProj_left hb, zero_smul, sub_zero]

theorem norm_orthoProj_sq {b : E} (hb : ‖b‖ = 1) (x : E) :
    ‖orthoProj b x‖ ^ 2 = ‖x‖ ^ 2 - ⟪b, x⟫ ^ 2 := by
  rw [orthoProj_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hb, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm x b]
  ring

theorem norm_orthoProj_le {b : E} (hb : ‖b‖ = 1) (x : E) :
    ‖orthoProj b x‖ ≤ ‖x‖ := by
  rw [← abs_of_nonneg (norm_nonneg (orthoProj b x)), ← abs_of_nonneg (norm_nonneg x),
    ← sq_le_sq, norm_orthoProj_sq hb]
  linarith [sq_nonneg ⟪b, x⟫]

/-- Continuous linear map $P_b^\perp : E \to_L E$ sending $x \mapsto x - \langle b, x \rangle b$. -/
def orthoProjCLM (b : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ b).smulRight b

@[simp, grind =]
theorem orthoProjCLM_apply (b x : E) : orthoProjCLM b x = orthoProj b x := rfl

end OrthoProj

/-! ### 2. Probabilistic Asymptotic Relations -/

/-- Two sequences of real random variables $(A_n)$ and $(B_n)$ are equivalent in probability
($A_n \stackrel{\mathbb{P}}{\sim} B_n$) if $B_n$ is almost surely non-zero for every $n$ and
$A_n / B_n \stackrel{\mathbb{P}}{\longrightarrow} 1$. -/
def EquivInProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A B : ℕ → Ω → ℝ) : Prop :=
  (∀ n, ∀ᵐ ω ∂P, B n ω ≠ 0) ∧
    TendstoInMeasure P (fun n ω ↦ A n ω / B n ω) atTop (fun _ ↦ (1 : ℝ))

/-- Definitional expansion of `EquivInProb`. -/
theorem equivInProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A B : ℕ → Ω → ℝ) :
    EquivInProb P A B =
      ((∀ n, ∀ᵐ ω ∂P, B n ω ≠ 0) ∧
        TendstoInMeasure P (fun n ω ↦ A n ω / B n ω) atTop (fun _ ↦ (1 : ℝ))) := rfl

@[simp, grind =]
theorem equivInProb_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : ℕ → Ω → ℝ} :
    EquivInProb P A B ↔
      (∀ n, ∀ᵐ ω ∂P, B n ω ≠ 0) ∧
        TendstoInMeasure P (fun n ω ↦ A n ω / B n ω) atTop (fun _ ↦ (1 : ℝ)) := Iff.rfl

/-- Little-$o$ in probability $A_n = o_{\mathbb{P}}(B_n)$:
$B_n^{-1} A_n \stackrel{\mathbb{P}}{\longrightarrow} 0$. -/
def IsLittleOInProb {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (A : ℕ → Ω → E) (B : ℕ → Ω → ℝ) : Prop :=
  TendstoInMeasure P (fun n ω ↦ (B n ω)⁻¹ • A n ω) atTop (fun _ ↦ (0 : E))

/-- Definitional expansion of `IsLittleOInProb`. -/
theorem isLittleOInProb_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (A : ℕ → Ω → E) (B : ℕ → Ω → ℝ) :
    IsLittleOInProb P A B =
      TendstoInMeasure P (fun n ω ↦ (B n ω)⁻¹ • A n ω) atTop (fun _ ↦ (0 : E)) := rfl

@[simp, grind =]
theorem isLittleOInProb_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {A : ℕ → Ω → E} {B : ℕ → Ω → ℝ} :
    IsLittleOInProb P A B ↔
      TendstoInMeasure P (fun n ω ↦ (B n ω)⁻¹ • A n ω) atTop (fun _ ↦ (0 : E)) := Iff.rfl

/-- Big-$O$ in probability $A_n = \mathcal{O}_{\mathbb{P}}(B_n)$: for every $\eta > 0$ there exists
$M > 0$ such that $\mathbb{P}(\|A_n\| > M |B_n|) < \eta$ eventually as $n \to \infty$. -/
def IsBigOInProb {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (A : ℕ → Ω → E) (B : ℕ → Ω → ℝ) : Prop :=
  ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, P.real {ω | M * |B n ω| < ‖A n ω‖} < η

/-- Definitional expansion of `IsBigOInProb`. -/
theorem isBigOInProb_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (A : ℕ → Ω → E) (B : ℕ → Ω → ℝ) :
    IsBigOInProb P A B =
      (∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, P.real {ω | M * |B n ω| < ‖A n ω‖} < η) := rfl

@[simp, grind =]
theorem isBigOInProb_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {A : ℕ → Ω → E} {B : ℕ → Ω → ℝ} :
    IsBigOInProb P A B ↔
      ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, P.real {ω | M * |B n ω| < ‖A n ω‖} < η := Iff.rfl

/-! ### 3. Single-Index Inverse Regression Model $(A_0)$ and the EPLS Estimator -/

/-- The single-index inverse regression model $(A_0)$:
$X = g(Y)\beta + \varepsilon$ with $\beta \in S^{p-1}$. -/
def IsInverseRegressionModel {Ω : Type*} {p : ℕ}
    (X ε : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (g : ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : Prop :=
  ‖β‖ = 1 ∧ ∀ ω, X ω = g (Y ω) • β + ε ω

/-- Definitional expansion of `IsInverseRegressionModel`. -/
theorem isInverseRegressionModel_def {Ω : Type*} {p : ℕ}
    (X ε : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (g : ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    IsInverseRegressionModel X ε Y g β =
      (‖β‖ = 1 ∧ ∀ ω, X ω = g (Y ω) • β + ε ω) := rfl

@[simp, grind =]
theorem isInverseRegressionModel_iff {Ω : Type*} {p : ℕ}
    {X ε : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → ℝ} {g : ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} :
    IsInverseRegressionModel X ε Y g β ↔
      ‖β‖ = 1 ∧ ∀ ω, X ω = g (Y ω) • β + ε ω := Iff.rfl

/-- Under the inverse regression model $(A_0)$, the triangle inequality yields
$\|X(\omega)\|_2 \le |g(Y(\omega))| + \|\varepsilon(\omega)\|_2$ for every $\omega$. -/
theorem IsInverseRegressionModel.norm_le_abs_add_norm {Ω : Type*} {p : ℕ}
    {X ε : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → ℝ} {g : ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} (h : IsInverseRegressionModel X ε Y g β) (ω : Ω) :
    ‖X ω‖ ≤ |g (Y ω)| + ‖ε ω‖ := by
  rw [h.2 ω]
  calc ‖g (Y ω) • β + ε ω‖
      ≤ ‖g (Y ω) • β‖ + ‖ε ω‖ := norm_add_le _ _
    _ = |g (Y ω)| + ‖ε ω‖ := by rw [norm_smul, Real.norm_eq_abs, h.1, mul_one]

/-- Empirical survival function
$\hat{\bar F}(y_n) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}\{Y_i \ge y_n\}$. -/
def empSurvival {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if y ≤ Y i then (1 : ℝ) else 0

/-- Definitional expansion of `empSurvival`. -/
theorem empSurvival_def {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) :
    empSurvival Y y = (n : ℝ)⁻¹ * ∑ i : Fin n, if y ≤ Y i then (1 : ℝ) else 0 := rfl

theorem empSurvival_nonneg {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) : 0 ≤ empSurvival Y y := by
  rw [empSurvival_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

theorem empSurvival_le_one {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) : empSurvival Y y ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empSurvival_def]
  · rw [empSurvival_def]
    have hsum : (∑ i : Fin n, if y ≤ Y i then (1 : ℝ) else 0) ≤ n := by
      calc (∑ i : Fin n, if y ≤ Y i then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = n := by simp
    exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa using hsum)

/-- First-order empirical tail moment
$\hat m_Y(y_n) = \frac{1}{n} \sum_{i=1}^n Y_i \mathbf{1}\{Y_i \ge y_n\}$. -/
def empTailMoment {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if y ≤ Y i then Y i else 0

/-- Definitional expansion of `empTailMoment`. -/
theorem empTailMoment_def {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) :
    empTailMoment Y y = (n : ℝ)⁻¹ * ∑ i : Fin n, if y ≤ Y i then Y i else 0 := rfl

/-- EPLS observation weight
$\Phi_i(y_n, Y_{1:n}) =
\frac{1}{n}(\hat{\bar F}(y_n) Y_i - \hat m_Y(y_n))\mathbf{1}\{Y_i \ge y_n\}$. -/
def eplsWeight {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) (i : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * (empSurvival Y y * Y i - empTailMoment Y y) * if y ≤ Y i then 1 else 0

/-- Definitional expansion of `eplsWeight`. -/
theorem eplsWeight_def {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) (i : Fin n) :
    eplsWeight Y y i =
      (n : ℝ)⁻¹ * (empSurvival Y y * Y i - empTailMoment Y y) * if y ≤ Y i then 1 else 0 := rfl

theorem eplsWeight_of_lt {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) (i : Fin n) (h : Y i < y) :
    eplsWeight Y y i = 0 := by
  simp [eplsWeight_def, not_le.mpr h]

theorem eplsWeight_of_le {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) (i : Fin n) (h : y ≤ Y i) :
    eplsWeight Y y i = (n : ℝ)⁻¹ * (empSurvival Y y * Y i - empTailMoment Y y) := by
  simp [eplsWeight_def, h]

/-- The EPLS observation weights sum to zero: $\sum_{i=1}^n \Phi_i(y_n, Y_{1:n}) = 0$. -/
@[simp, grind =]
theorem sum_eplsWeight {n : ℕ} (Y : Fin n → ℝ) (y : ℝ) :
    ∑ i : Fin n, eplsWeight Y y i = 0 := by
  have h1 : (∑ i : Fin n, if y ≤ Y i then Y i else 0) = (n : ℝ) * empTailMoment Y y := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empTailMoment_def]
    · rw [empTailMoment_def, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have h2 : (∑ i : Fin n, if y ≤ Y i then (1 : ℝ) else 0) = (n : ℝ) * empSurvival Y y := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empSurvival_def]
    · rw [empSurvival_def, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hterm (i : Fin n) :
      eplsWeight Y y i =
        (n : ℝ)⁻¹ * empSurvival Y y * (if y ≤ Y i then Y i else 0) -
          (n : ℝ)⁻¹ * empTailMoment Y y * (if y ≤ Y i then (1 : ℝ) else 0) := by
    rw [eplsWeight_def]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-- Empirical tail cross-covariance vector
$\hat v(y_n) = \sum_{i=1}^n X_i \Phi_i(y_n, Y_{1:n})$. -/
def eplsVec {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (y : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin n, eplsWeight Y y i • X i

/-- Definitional expansion of `eplsVec`. -/
theorem eplsVec_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (y : ℝ) :
    eplsVec X Y y = ∑ i : Fin n, eplsWeight Y y i • X i := rfl

theorem inner_eplsVec {n p : ℕ} (b : EuclideanSpace ℝ (Fin p))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (y : ℝ) :
    ⟪b, eplsVec X Y y⟫ = ∑ i : Fin n, eplsWeight Y y i * ⟪b, X i⟫ := by
  rw [eplsVec_def, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right b (X i) (eplsWeight Y y i)

/-- Under the inverse regression model $X_i = g(Y_i)\beta + \varepsilon_i$, the empirical tail
cross-covariance vector decomposes into a signal multiple of $\beta$ and a noise term:
$\hat v(y_n) = \left(\sum_{i=1}^n g(Y_i) \Phi_i(y_n, Y_{1:n})\right) \beta +
\sum_{i=1}^n \Phi_i(y_n, Y_{1:n}) \varepsilon_i$. -/
theorem eplsVec_eq_signal_add_noise {n p : ℕ}
    (X ε : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (g : ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (hX : ∀ i, X i = g (Y i) • β + ε i) (y : ℝ) :
    eplsVec X Y y =
      (∑ i : Fin n, eplsWeight Y y i * g (Y i)) • β + ∑ i : Fin n, eplsWeight Y y i • ε i := by
  simp_rw [eplsVec_def, hX, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]

/-- The Extreme Partial Least-Squares (EPLS) estimator
$\hat\beta(y_n) = \hat\beta_{\mathrm{ml}}(y_n) = \hat v(y_n) / \|\hat v(y_n)\|_2$. -/
def eplsEstimator {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (y : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  ‖eplsVec X Y y‖⁻¹ • eplsVec X Y y

/-- Definitional expansion of `eplsEstimator`. -/
theorem eplsEstimator_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (y : ℝ) : eplsEstimator X Y y = ‖eplsVec X Y y‖⁻¹ • eplsVec X Y y := rfl

@[simp, grind =]
theorem norm_eplsEstimator {n p : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin p)} {Y : Fin n → ℝ}
    {y : ℝ} (hv : eplsVec X Y y ≠ 0) : ‖eplsEstimator X Y y‖ = 1 := by
  rw [eplsEstimator_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem eplsEstimator_mem_sphere {n p : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin p)} {Y : Fin n → ℝ}
    {y : ℝ} (hv : eplsVec X Y y ≠ 0) :
    eplsEstimator X Y y ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eplsEstimator hv]

@[simp, grind =]
theorem norm_smul_eplsEstimator {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (y : ℝ) : ‖eplsVec X Y y‖ • eplsEstimator X Y y = eplsVec X Y y := by
  rcases eq_or_ne (eplsVec X Y y) 0 with h0 | hv
  · simp [eplsEstimator_def, h0]
  · rw [eplsEstimator_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

@[simp, grind =]
theorem inner_eplsEstimator_eplsVec {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (y : ℝ) :
    ⟪eplsEstimator X Y y, eplsVec X Y y⟫ = ‖eplsVec X Y y‖ := by
  rcases eq_or_ne (eplsVec X Y y) 0 with h0 | hv
  · simp [eplsEstimator_def, h0]
  · rw [eplsEstimator_def, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]

/-- Cauchy–Schwarz upper bound on the EPLS objective: for every unit vector $b \in S^{p-1}$,
$\langle b, \hat v(y_n) \rangle \le \|\hat v(y_n)\|_2 =
\langle \hat\beta(y_n), \hat v(y_n) \rangle$. -/
theorem inner_le_inner_eplsEstimator {n p : ℕ} {b : EuclideanSpace ℝ (Fin p)} (hb : ‖b‖ = 1)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (y : ℝ) :
    ⟪b, eplsVec X Y y⟫ ≤ ⟪eplsEstimator X Y y, eplsVec X Y y⟫ := by
  rw [inner_eplsEstimator_eplsVec]
  calc ⟪b, eplsVec X Y y⟫
      ≤ ‖b‖ * ‖eplsVec X Y y‖ := real_inner_le_norm b (eplsVec X Y y)
    _ = ‖eplsVec X Y y‖ := by rw [hb, one_mul]

/-- Unique maximization characterization of the EPLS estimator on the unit sphere $S^{p-1}$:
when $\hat v(y_n) \ne 0$ and $\|b\|_2 = 1$, $\langle b, \hat v(y_n) \rangle = \|\hat v(y_n)\|_2$
holds if and only if $b = \hat\beta(y_n)$. -/
theorem inner_eplsVec_eq_norm_iff {n p : ℕ} {b : EuclideanSpace ℝ (Fin p)} (hb : ‖b‖ = 1)
    {X : Fin n → EuclideanSpace ℝ (Fin p)} {Y : Fin n → ℝ} {y : ℝ}
    (hv : eplsVec X Y y ≠ 0) :
    ⟪b, eplsVec X Y y⟫ = ‖eplsVec X Y y‖ ↔ b = eplsEstimator X Y y := by
  constructor
  · intro h
    have hdiff : ‖b - eplsEstimator X Y y‖ ^ 2 = 0 := by
      have hnorm : ‖eplsEstimator X Y y‖ = 1 := norm_eplsEstimator hv
      have hinner : ⟪b, eplsEstimator X Y y⟫ = 1 := by
        rw [eplsEstimator_def, real_inner_smul_right, h,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      rw [norm_sub_sq_real, hb, hnorm, hinner]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  · rintro rfl
    exact inner_eplsEstimator_eplsVec X Y y

/-! ### 4. SEPaLS Scale $K_n$, Conjugate MAP, Shrinkage Operator $S_\lambda$, and Sparse MAP -/

/-- The SEPaLS likelihood concentration scale $K_n := \theta_n \|\hat v(y_n)\|_2$. -/
def sepalsScale {n p : ℕ} (θ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (y : ℝ) : ℝ :=
  θ * ‖eplsVec X Y y‖

/-- Definitional expansion of `sepalsScale`. -/
theorem sepalsScale_def {n p : ℕ} (θ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (y : ℝ) : sepalsScale θ X Y y = θ * ‖eplsVec X Y y‖ := rfl

@[simp, grind =]
theorem sepalsScale_smul_eplsEstimator {n p : ℕ} (θ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) (y : ℝ) :
    sepalsScale θ X Y y • eplsEstimator X Y y = θ • eplsVec X Y y := by
  rw [sepalsScale_def, mul_smul, norm_smul_eplsEstimator]

/-- The conjugate posterior natural parameter vector
$K_n \hat\beta_{\mathrm{ml}}(y_n) + \kappa_0 \mu_0$. -/
def conjPostParam {p : ℕ} (K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  K • βml + κ₀ • μ₀

/-- Definitional expansion of `conjPostParam`. -/
theorem conjPostParam_def {p : ℕ} (K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) :
    conjPostParam K βml κ₀ μ₀ = K • βml + κ₀ • μ₀ := rfl

/-- The conjugate posterior concentration parameter
$\kappa_n = \|K_n \hat\beta_{\mathrm{ml}}(y_n) + \kappa_0 \mu_0\|_2$. -/
def conjPostConc {p : ℕ} (K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖conjPostParam K βml κ₀ μ₀‖

/-- Definitional expansion of `conjPostConc`. -/
theorem conjPostConc_def {p : ℕ} (K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) :
    conjPostConc K βml κ₀ μ₀ = ‖conjPostParam K βml κ₀ μ₀‖ := rfl

/-- The conjugate MAP vector
$\mu_n = (K_n \hat\beta_{\mathrm{ml}}(y_n) + \kappa_0 \mu_0) /
\|K_n \hat\beta_{\mathrm{ml}}(y_n) + \kappa_0 \mu_0\|_2$
as a function of $(K_n, \hat\beta_{\mathrm{ml}}, \kappa_0, \mu_0)$. -/
def conjMapVec {p : ℕ} (K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (conjPostConc K βml κ₀ μ₀)⁻¹ • conjPostParam K βml κ₀ μ₀

/-- Definitional expansion of `conjMapVec`. -/
theorem conjMapVec_def {p : ℕ} (K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) (κ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin p)) :
    conjMapVec K βml κ₀ μ₀ = (conjPostConc K βml κ₀ μ₀)⁻¹ • conjPostParam K βml κ₀ μ₀ := rfl

@[simp, grind =]
theorem norm_conjMapVec {p : ℕ} {K : ℝ} {βml : EuclideanSpace ℝ (Fin p)} {κ₀ : ℝ}
    {μ₀ : EuclideanSpace ℝ (Fin p)} (h : conjPostParam K βml κ₀ μ₀ ≠ 0) :
    ‖conjMapVec K βml κ₀ μ₀‖ = 1 := by
  rw [conjMapVec_def, conjPostConc_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The conjugate-prior SEPaLS MAP estimator
$\hat\beta_{\mathrm{map}}^{\mathrm{c}}(y_n) =
(K_n \hat\beta_{\mathrm{ml}}(y_n) + \kappa_0 \mu_0) /
\|K_n \hat\beta_{\mathrm{ml}}(y_n) + \kappa_0 \mu_0\|_2$
on an $n$-sample $(X_{1:n}, Y_{1:n})$. -/
def conjMapEstimator {n p : ℕ} (θ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (y : ℝ) (κ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  conjMapVec (sepalsScale θ X Y y) (eplsEstimator X Y y) κ₀ μ₀

/-- Definitional expansion of `conjMapEstimator`. -/
theorem conjMapEstimator_def {n p : ℕ} (θ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (y : ℝ) (κ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin p)) :
    conjMapEstimator θ X Y y κ₀ μ₀ =
      conjMapVec (sepalsScale θ X Y y) (eplsEstimator X Y y) κ₀ μ₀ := rfl

/-- The soft-thresholding shrinkage operator
$S_\lambda(x) = \mathrm{sign}(x)(|x| - \lambda)\mathbf{1}\{|x| > \lambda\}$. -/
def shrinkageOp (lam x : ℝ) : ℝ :=
  if lam < |x| then realSign x * (|x| - lam) else 0

/-- Definitional expansion of `shrinkageOp`. -/
theorem shrinkageOp_def (lam x : ℝ) :
    shrinkageOp lam x = if lam < |x| then realSign x * (|x| - lam) else 0 := rfl

@[simp, grind =]
theorem shrinkageOp_zero_right {lam : ℝ} (hlam : 0 ≤ lam) : shrinkageOp lam 0 = 0 := by
  simp [shrinkageOp_def, not_lt.mpr hlam]

@[simp, grind =]
theorem shrinkageOp_zero_left (x : ℝ) : shrinkageOp 0 x = x := by
  rw [shrinkageOp_def, sub_zero, realSign_mul_abs]
  split_ifs with h
  · rfl
  · exact (abs_eq_zero.mp (le_antisymm (not_lt.mp h) (abs_nonneg x))).symm

theorem shrinkageOp_of_abs_le {lam x : ℝ} (h : |x| ≤ lam) : shrinkageOp lam x = 0 := by
  simp [shrinkageOp_def, not_lt.mpr h]

theorem shrinkageOp_of_lt_abs {lam x : ℝ} (h : lam < |x|) :
    shrinkageOp lam x = realSign x * (|x| - lam) := by
  simp [shrinkageOp_def, h]

theorem shrinkageOp_of_pos {lam x : ℝ} (hlam : 0 ≤ lam) (hx : lam < x) :
    shrinkageOp lam x = x - lam := by
  have hx_pos : 0 < x := hlam.trans_lt hx
  rw [shrinkageOp_of_lt_abs (by rwa [abs_of_pos hx_pos]), realSign_of_pos hx_pos,
    abs_of_pos hx_pos, one_mul]

theorem shrinkageOp_of_neg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : x < -lam) :
    shrinkageOp lam x = x + lam := by
  have hx_neg : x < 0 := hx.trans_le (neg_nonpos.mpr hlam)
  have habs : lam < |x| := by rw [abs_of_neg hx_neg]; linarith
  rw [shrinkageOp_of_lt_abs habs, realSign_of_neg hx_neg, abs_of_neg hx_neg]
  ring

@[simp, grind =]
theorem shrinkageOp_neg (lam x : ℝ) : shrinkageOp lam (-x) = -shrinkageOp lam x := by
  simp only [shrinkageOp_def, abs_neg, realSign_neg, neg_mul]
  split_ifs <;> ring

theorem abs_shrinkageOp {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    |shrinkageOp lam x| = max (|x| - lam) 0 := by
  by_cases h : lam < |x|
  · have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h; linarith
    rw [shrinkageOp_of_lt_abs h, abs_mul, abs_realSign_of_ne_zero hx0, one_mul,
      abs_of_pos (sub_pos.mpr h), max_eq_left (sub_nonneg.mpr h.le)]
  · rw [shrinkageOp_of_abs_le (not_lt.mp h), abs_zero,
      max_eq_right (sub_nonpos.mpr (not_lt.mp h))]

theorem realSign_mul_shrinkageOp {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    realSign x * shrinkageOp lam x = |shrinkageOp lam x| := by
  by_cases h : lam < |x|
  · have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h; linarith
    have hsq : realSign x * realSign x = 1 := by
      have habs := abs_realSign_of_ne_zero hx0
      nlinarith [sq_abs (realSign x)]
    rw [abs_shrinkageOp hlam, max_eq_left (sub_nonneg.mpr h.le), shrinkageOp_of_lt_abs h,
      ← mul_assoc, hsq, one_mul]
  · rw [shrinkageOp_of_abs_le (not_lt.mp h), mul_zero, abs_zero]

theorem shrinkageOp_eq_zero_iff {lam x : ℝ} (hlam : 0 ≤ lam) :
    shrinkageOp lam x = 0 ↔ |x| ≤ lam := by
  constructor
  · intro h
    have habs : |shrinkageOp lam x| = 0 := by rw [h, abs_zero]
    rw [abs_shrinkageOp hlam, max_eq_right_iff, sub_nonpos] at habs
    exact habs
  · exact shrinkageOp_of_abs_le

/-- The unnormalized sparse vector $\tilde\beta(y_n) \in \mathbb{R}^p$ with coordinates
$\tilde\beta_j(y_n) = S_\lambda(K_n \hat\beta_{\mathrm{ml},j}(y_n))$. -/
def sparseUnnormVec {p : ℕ} (lam K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦ shrinkageOp lam (K * βml j)

/-- Definitional expansion of `sparseUnnormVec`. -/
theorem sparseUnnormVec_def {p : ℕ} (lam K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) :
    sparseUnnormVec lam K βml = WithLp.toLp 2 fun j : Fin p ↦ shrinkageOp lam (K * βml j) := rfl

@[simp, grind =]
theorem sparseUnnormVec_apply {p : ℕ} (lam K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    sparseUnnormVec lam K βml j = shrinkageOp lam (K * βml j) := rfl

/-- The sparse MAP vector
$\hat\beta_{\mathrm{map}}^{\mathrm{s}} = \tilde\beta / \|\tilde\beta\|_2$ as a function of
$(\lambda, K_n, \hat\beta_{\mathrm{ml}})$. -/
def sparseMapVec {p : ℕ} (lam K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  ‖sparseUnnormVec lam K βml‖⁻¹ • sparseUnnormVec lam K βml

/-- Definitional expansion of `sparseMapVec`. -/
theorem sparseMapVec_def {p : ℕ} (lam K : ℝ) (βml : EuclideanSpace ℝ (Fin p)) :
    sparseMapVec lam K βml = ‖sparseUnnormVec lam K βml‖⁻¹ • sparseUnnormVec lam K βml := rfl

@[simp, grind =]
theorem norm_sparseMapVec {p : ℕ} {lam K : ℝ} {βml : EuclideanSpace ℝ (Fin p)}
    (h : sparseUnnormVec lam K βml ≠ 0) : ‖sparseMapVec lam K βml‖ = 1 := by
  rw [sparseMapVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The sparse-prior SEPaLS MAP estimator
$\hat\beta_{\mathrm{map}}^{\mathrm{s}}(y_n) = \tilde\beta(y_n) / \|\tilde\beta(y_n)\|_2$
on an $n$-sample $(X_{1:n}, Y_{1:n})$. -/
def sparseMapEstimator {n p : ℕ} (θ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (y : ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin p) :=
  sparseMapVec lam (sepalsScale θ X Y y) (eplsEstimator X Y y)

/-- Definitional expansion of `sparseMapEstimator`. -/
theorem sparseMapEstimator_def {n p : ℕ} (θ : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → ℝ) (y : ℝ) (lam : ℝ) :
    sparseMapEstimator θ X Y y lam =
      sparseMapVec lam (sepalsScale θ X Y y) (eplsEstimator X Y y) := rfl

/-! ### 5. Simulation & Real-Data Diagnostics -/

/-- The Clayton copula $C_\theta(u, v) = (u^{-\theta} + v^{-\theta} - 1)^{-1/\theta}$ for
$\theta > 0$, with the independence limit $C_0(u, v) = u v$ at $\theta = 0$. -/
def claytonCopula (θ u v : ℝ) : ℝ :=
  if θ = 0 then u * v else (u ^ (-θ) + v ^ (-θ) - 1) ^ (-1 / θ)

/-- Definitional expansion of `claytonCopula`. -/
theorem claytonCopula_def (θ u v : ℝ) :
    claytonCopula θ u v = if θ = 0 then u * v else (u ^ (-θ) + v ^ (-θ) - 1) ^ (-1 / θ) := rfl

@[simp, grind =]
theorem claytonCopula_zero (u v : ℝ) : claytonCopula 0 u v = u * v := by
  simp [claytonCopula_def]

theorem claytonCopula_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (u v : ℝ) :
    claytonCopula θ u v = (u ^ (-θ) + v ^ (-θ) - 1) ^ (-1 / θ) := by
  simp [claytonCopula_def, hθ]

theorem claytonCopula_comm (θ u v : ℝ) : claytonCopula θ u v = claytonCopula θ v u := by
  simp only [claytonCopula_def]
  split_ifs <;> ring_nf

@[simp, grind =]
theorem claytonCopula_one_left {θ u : ℝ} (hu : 0 < u) : claytonCopula θ 1 u = u := by
  by_cases hθ : θ = 0
  · simp [hθ]
  · have hexp : -θ * (-1 / θ) = 1 := by field_simp [hθ]
    rw [claytonCopula_of_ne_zero hθ, one_rpow, add_sub_cancel_left, ← rpow_mul hu.le,
      hexp, rpow_one]

@[simp, grind =]
theorem claytonCopula_one_right {θ u : ℝ} (hu : 0 < u) : claytonCopula θ u 1 = u := by
  rw [claytonCopula_comm, claytonCopula_one_left hu]

/-- The rotated Clayton copula $\tilde C_\theta(u, v) = v - C_\theta(1 - u, v)$. -/
def rotatedClaytonCopula (θ u v : ℝ) : ℝ :=
  v - claytonCopula θ (1 - u) v

/-- Definitional expansion of `rotatedClaytonCopula`. -/
theorem rotatedClaytonCopula_def (θ u v : ℝ) :
    rotatedClaytonCopula θ u v = v - claytonCopula θ (1 - u) v := rfl

@[simp, grind =]
theorem rotatedClaytonCopula_zero (u v : ℝ) : rotatedClaytonCopula 0 u v = u * v := by
  rw [rotatedClaytonCopula_def, claytonCopula_zero]
  ring

/-- Kendall's tau $\tau(\theta) = \theta / (\theta + 2)$ of the Clayton copula $C_\theta$. -/
def claytonKendallTau (θ : ℝ) : ℝ :=
  θ / (θ + 2)

/-- Definitional expansion of `claytonKendallTau`. -/
theorem claytonKendallTau_def (θ : ℝ) : claytonKendallTau θ = θ / (θ + 2) := rfl

/-- Kendall's tau $\tilde\tau(\theta) = -\tau(\theta)$ of the rotated Clayton copula
$\tilde C_\theta$. -/
def rotatedClaytonKendallTau (θ : ℝ) : ℝ :=
  -claytonKendallTau θ

/-- Definitional expansion of `rotatedClaytonKendallTau`. -/
theorem rotatedClaytonKendallTau_def (θ : ℝ) :
    rotatedClaytonKendallTau θ = -claytonKendallTau θ := rfl

theorem claytonKendallTau_mem_Ico {θ : ℝ} (hθ : 0 ≤ θ) :
    claytonKendallTau θ ∈ Ico (0 : ℝ) 1 := by
  rw [claytonKendallTau_def, mem_Ico]
  have hpos : 0 < θ + 2 := by linarith
  exact ⟨div_nonneg hθ hpos.le, (div_lt_one hpos).mpr (by linarith)⟩

theorem rotatedClaytonKendallTau_mem_Ioc {θ : ℝ} (hθ : 0 ≤ θ) :
    rotatedClaytonKendallTau θ ∈ Ioc (-1 : ℝ) 0 := by
  obtain ⟨h0, h1⟩ := claytonKendallTau_mem_Ico hθ
  rw [rotatedClaytonKendallTau_def, mem_Ioc]
  exact ⟨by linarith, by linarith⟩

/-- Evaluation of Kendall's tau at the simulation parameters $\theta \in \{1/2, 8\}$, yielding
$\tau \in \{1/5, 4/5\} = \{0.2, 0.8\}$ and $\tilde\tau \in \{-1/5, -4/5\} = \{-0.2, -0.8\}$. -/
theorem claytonKendallTau_simulation_values :
    claytonKendallTau (1 / 2) = 1 / 5 ∧
      claytonKendallTau 8 = 4 / 5 ∧
      rotatedClaytonKendallTau (1 / 2) = -1 / 5 ∧
      rotatedClaytonKendallTau 8 = -4 / 5 := by
  simp only [claytonKendallTau_def, rotatedClaytonKendallTau_def]
  norm_num

/-- Replication similarity measure
$R(y) = \frac{1}{N} \sum_{r=1}^N \langle \hat\beta_{\mathrm{map}}^{(r)}(y), \beta \rangle^2$. -/
def similarityMeasure {N p : ℕ} (βmap : Fin N → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ r : Fin N, ⟪βmap r, β⟫ ^ 2

/-- Definitional expansion of `similarityMeasure`. -/
theorem similarityMeasure_def {N p : ℕ} (βmap : Fin N → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) :
    similarityMeasure βmap β = (N : ℝ)⁻¹ * ∑ r : Fin N, ⟪βmap r, β⟫ ^ 2 := rfl

/-- When the true direction $\beta$ and all replication estimates $\hat\beta_{\mathrm{map}}^{(r)}$
lie on the unit sphere $S^{p-1}$, the similarity measure satisfies $R \in [0, 1]$. -/
theorem similarityMeasure_mem_Icc {N p : ℕ} (βmap : Fin N → EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin p)) (hmap : ∀ r, ‖βmap r‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    similarityMeasure βmap β ∈ Icc (0 : ℝ) 1 := by
  rw [similarityMeasure_def, mem_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun r _ ↦ sq_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hterm (r : Fin N) : ⟪βmap r, β⟫ ^ 2 ≤ 1 := by
      have hprod : ‖βmap r‖ * ‖β‖ ≤ 1 := by
        nlinarith [hmap r, hβ, norm_nonneg (βmap r), norm_nonneg β]
      have hcs : |⟪βmap r, β⟫| ≤ 1 := (abs_real_inner_le_norm (βmap r) β).trans hprod
      nlinarith [sq_abs ⟪βmap r, β⟫, abs_nonneg ⟪βmap r, β⟫]
    have hsum : (∑ r : Fin N, ⟪βmap r, β⟫ ^ 2) ≤ N := by
      calc (∑ r : Fin N, ⟪βmap r, β⟫ ^ 2)
          ≤ ∑ _r : Fin N, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hterm r
        _ = N := by simp
    exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa using hsum)

/-- The Hill tail-index estimator
$\hat\gamma_Y(k) = \frac{1}{k} \sum_{i=1}^k \log(Y_{n-i+1,n} / Y_{n-k,n})$,
expressed on the $k$ top order statistics $Y_{\mathrm{top}} : \mathrm{Fin}\ k \to \mathbb{R}$
relative to the threshold order statistic $Y_{n-k,n}$. -/
def hillEstimator {k : ℕ} (Ytop : Fin k → ℝ) (Ythresh : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (Ytop i / Ythresh)

/-- Definitional expansion of `hillEstimator`. -/
theorem hillEstimator_def {k : ℕ} (Ytop : Fin k → ℝ) (Ythresh : ℝ) :
    hillEstimator Ytop Ythresh = (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (Ytop i / Ythresh) := rfl

theorem hillEstimator_nonneg {k : ℕ} {Ytop : Fin k → ℝ} {Ythresh : ℝ} (hth : 0 < Ythresh)
    (hle : ∀ i, Ythresh ≤ Ytop i) : 0 ≤ hillEstimator Ytop Ythresh := by
  rw [hillEstimator_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact Real.log_nonneg ((one_le_div hth).mpr (hle i))

/-- Conditional tail covariance $\mathrm{cov}(U, V \mid Y \ge y)$ of two real random variables
$U, V$ under the probability measure `ProbabilityTheory.cond P {ω | y ≤ Y ω}` conditioned on the
exceedance event $\{Y \ge y\}$. -/
def empTailCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ)
    (U V : Ω → ℝ) : ℝ :=
  let Py := cond P {ω | y ≤ Y ω}
  ∫ ω, (U ω - ∫ ω', U ω' ∂Py) * (V ω - ∫ ω', V ω' ∂Py) ∂Py

/-- Conditional tail variance $\sigma^2(U \mid Y \ge y)$ on $\{Y \ge y\}$. -/
def empTailVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ)
    (U : Ω → ℝ) : ℝ :=
  empTailCov P Y y U U

/-- Conditional tail standard deviation
$\sigma(U \mid Y \ge y) = \sqrt{\sigma^2(U \mid Y \ge y)}$. -/
def empTailStd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ)
    (U : Ω → ℝ) : ℝ :=
  Real.sqrt (empTailVar P Y y U)

/-- Conditional tail correlation
$\rho(U, V \mid Y \ge y) =
\frac{\mathrm{cov}(U, V \mid Y \ge y)}{\sigma(U \mid Y \ge y)\sigma(V \mid Y \ge y)}$,
used in Equations (7) and (8) for $U = \langle X, \hat\beta_{\mathrm{map}}^{\mathrm{s}}(y) \rangle$
and $V = Y$ or $V = X^{(j)}$. -/
def empTailCorr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ)
    (U V : Ω → ℝ) : ℝ :=
  empTailCov P Y y U V / (empTailStd P Y y U * empTailStd P Y y V)

/-- Definitional expansion of `empTailCorr`. -/
theorem empTailCorr_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ)
    (U V : Ω → ℝ) :
    empTailCorr P Y y U V =
      empTailCov P Y y U V / (empTailStd P Y y U * empTailStd P Y y V) := rfl

theorem empTailVar_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ)
    (U : Ω → ℝ) : 0 ≤ empTailVar P Y y U := by
  unfold empTailVar empTailCov
  exact integral_nonneg fun ω ↦ mul_self_nonneg _

end Papers.arxiv_2403_09503
