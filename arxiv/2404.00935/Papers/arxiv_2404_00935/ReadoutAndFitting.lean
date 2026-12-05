module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Yosef Rinott, Tomer Shoham,
   "Random Circuit Sampling: Fourier Expansion and Statistics", arXiv:2404.00935 (v1),
   https://arxiv.org/abs/2404.00935. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00935.FourierEstimators
public import Papers.arxiv_2404_00935.FidelityEstimators

/-!
# Asymmetric Readout Noise, Parameter Fitting, and Joint Non-Vacuity

Formalizes paper-level Walsh–Fourier identities (Section 2.1, Appendix B), asymmetric bit-flip
readout noise (Sections 3, 4.4.5), multinomial Fisher-score cancellation and secondary-signal
expectation, two-parameter $(s, q)$ MLE concavity in $s$ and level-weighted $L^2$ fitting
(Sections 4.4, 5.1, 5.2), device readout parameter identities, and joint $2$-qubit Born-rule
non-vacuity for Kalai, Rinott, and Shoham (`arXiv:2404.00935v1`).

## Main declarations

- `Papers.arxiv_2404_00935.walshChar_orthonormal`,
  `Papers.arxiv_2404_00935.fourier_inversion_fin`, `Papers.arxiv_2404_00935.parseval_fin`,
  `Papers.arxiv_2404_00935.cubeLpNorm_two_sq_fin`,
  `Papers.arxiv_2404_00935.fourierCoeff_cubeConv_fin`,
  `Papers.arxiv_2404_00935.cubeConv_self_fin`, `Papers.arxiv_2404_00935.fourierCoeff_mul_fin`,
  `Papers.arxiv_2404_00935.fxebCounts_eq_estimatorU`,
  `Papers.arxiv_2404_00935.estimatorT_sq_eq_of_nonneg`,
  `Papers.arxiv_2404_00935.estimatorT_eq_zero_of_nonpos`: Walsh–Fourier and Appendix B facts.
- `Papers.arxiv_2404_00935.asymBitKernel`, `Papers.arxiv_2404_00935.asymReadoutDist`,
  `Papers.arxiv_2404_00935.asymReadoutSimplex`,
  `Papers.arxiv_2404_00935.asymReadoutDist_eq_noiseOp_of_eq`,
  `Papers.arxiv_2404_00935.fourierCoeff_asymReadoutDist`,
  `Papers.arxiv_2404_00935.asymReadoutDist_uniform_fourierCoeff`,
  `Papers.arxiv_2404_00935.asymGateMixture`,
  `Papers.arxiv_2404_00935.fourierCoeff_asymGateMixture_of_nonempty`: asymmetric readout channel.
- `Papers.arxiv_2404_00935.integral_mleScore_multinomialMeasure`,
  `Papers.arxiv_2404_00935.integral_sampleMean_condReadoutDist_twoParamNoise`,
  `Papers.arxiv_2404_00935.twoParamLogLikelihood`,
  `Papers.arxiv_2404_00935.twoParamMleScoreS`,
  `Papers.arxiv_2404_00935.hasDerivAt_twoParamLogLikelihood`,
  `Papers.arxiv_2404_00935.twoParamMleScoreS_strictAntiOn`,
  `Papers.arxiv_2404_00935.twoParamMleScoreS_eq_zero_unique`,
  `Papers.arxiv_2404_00935.integral_twoParamMleScoreS_term_categorical`,
  `Papers.arxiv_2404_00935.cubeLpNorm_two_sq_sub_twoParamNoiseDist`,
  `Papers.arxiv_2404_00935.cubeLpNorm_two_sq_fourierLevelModel_sub_twoParamNoiseDist`:
  multinomial expectations, $(s, q)$ MLE, and level-weighted $L^2$ fit.
- `Papers.arxiv_2404_00935.google_symm_readout_multiplier`,
  `Papers.arxiv_2404_00935.google_asym_readout_avg`,
  `Papers.arxiv_2404_00935.ibm_guadalupe_phiRo_ratio_bounds`,
  `Papers.arxiv_2404_00935.twoQubitAmpEx`, `Papers.arxiv_2404_00935.twoQubitBornSimplexEx`,
  `Papers.arxiv_2404_00935.joint_nonvacuity_twoQubit_bornRule`: device readout parameter
  identities and joint $2$-qubit Born-rule non-vacuity.

## Source correspondence

- `main.tex` (`arXiv:2404.00935v1`):
  - Section 2.1 `\label{s:fourier}` (lines 275–320) & Appendix B `\label{app:est}` (2681–2701):
    `walshChar_orthonormal`, `fourier_inversion_fin`, `parseval_fin`, `cubeLpNorm_two_sq_fin`,
    `fourierCoeff_cubeConv_fin`, `cubeConv_self_fin`, `fourierCoeff_mul_fin`,
    `fxebCounts_eq_estimatorU`, `estimatorT_sq_eq_of_nonneg`, `estimatorT_eq_zero_of_nonpos`.
  - Section 3 (597–622) & Section 4.4.5 (1003–1012): `asymBitKernel`, `asymReadoutDist`,
    `asymReadoutSimplex`, `asymReadoutDist_eq_noiseOp_of_eq`, `fourierCoeff_asymReadoutDist`,
    `asymReadoutDist_uniform_fourierCoeff`, `asymGateMixture`,
    `fourierCoeff_asymGateMixture_of_nonempty`, `google_symm_readout_multiplier`,
    `google_asym_readout_avg`.
  - Section 4.4 `\label{e:V-phiro}` (955–992), Section 5.1 Remark 3 (1216), & Section 6.2
    `\label{e:phiro-ibm}` (2017): `integral_mleScore_multinomialMeasure`,
    `integral_sampleMean_condReadoutDist_twoParamNoise`, `twoParamLogLikelihood`,
    `twoParamMleScoreS`, `hasDerivAt_twoParamLogLikelihood`, `twoParamMleScoreS_strictAntiOn`,
    `twoParamMleScoreS_eq_zero_unique`, `integral_twoParamMleScoreS_term_categorical`,
    `cubeLpNorm_two_sq_sub_twoParamNoiseDist`,
    `cubeLpNorm_two_sq_fourierLevelModel_sub_twoParamNoiseDist`, `ibm_guadalupe_phiRo_ratio_bounds`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_00935

open scoped BigOperators NNReal
open BooleanFunction Convexity MeasureTheory TauCeti.Probability
open CommunicationComplexity (boolSign_false boolSign_true)

private lemma univ_boolCube_eq_rf (n : ℕ) :
    (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) := by
  ext x; simp [@Finset.mem_univ _ Pi.instFintype]

private lemma cubeInner_fin_eq_rf {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    cubeInner f g = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x * g x := by
  rw [cubeInner_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq_rf, div_eq_inv_mul]

private lemma card_boolCube_fin_rf (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-! ### Section 2.1 & Appendix B: Explicit Walsh–Fourier and Estimator Identities -/

section Section2ExplicitWalsh

/-- Orthonormality of Walsh–Fourier characters $\langle W_S, W_T \rangle = \mathbf{1}_{S=T}$. -/
theorem walshChar_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    cubeInner (walshChar S) (walshChar T) = if S = T then 1 else 0 := cubeInner_walshChar S T

/-- Walsh–Fourier inversion $f(x) = \sum_{S \subseteq [n]} \widehat{f}(S)\,W_S(x)$. -/
theorem fourier_inversion_fin {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x := fourier_inversion f x

/-- Parseval / Plancherel identity $\langle f, g \rangle = \sum_S \widehat{f}(S)\,\widehat{g}(S)$.
-/
theorem parseval_fin {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    cubeInner f g = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := plancherel f g

/-- Squared $L^2$ norm identity $\|f\|_2^2 = \sum_{S \subseteq [n]} \widehat{f}(S)^2$. -/
theorem cubeLpNorm_two_sq_fin {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    cubeLpNorm 2 f ^ 2 = ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
  rw [cubeLpNorm_two_sq, parseval]

/-- Walsh–Fourier convolution theorem $\widehat{f * g}(S) = \widehat{f}(S)\,\widehat{g}(S)$. -/
theorem fourierCoeff_cubeConv_fin {n : ℕ} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (cubeConv f g) S = fourierCoeff f S * fourierCoeff g S :=
  fourierCoeff_cubeConv f g S

/-- Autocorrelation expansion $(f * f)(x) = \sum_{S \subseteq [n]} \widehat{f}(S)^2\,W_S(x)$. -/
theorem cubeConv_self_fin {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    cubeConv f f x = ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 * walshChar S x :=
  cubeConv_self_eq_sum_fourierCoeff_sq f x

/-- Pointwise-product spectral convolution
$\widehat{f \cdot g}(S) = \sum_T \widehat{f}(T)\,\widehat{g}(S \triangle T)$. -/
theorem fourierCoeff_mul_fin {n : ℕ} (f g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ f x * g x) S =
      ∑ T : Finset (Fin n), fourierCoeff f T * fourierCoeff g (symmDiff S T) :=
  fourierCoeff_mul f g S

/-- Agreement of `fxebCounts` and `estimatorU` on count vectors. -/
theorem fxebCounts_eq_estimatorU {n : ℕ} (P : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) : fxebCounts P N counts = estimatorU P N counts := by
  rw [fxebCounts_def, estimatorU_def]

/-- When $T^2 \ge 0$, the nonnegative collision estimator $T = \max(0, \sqrt{T^2})$ squares to
$T^2$. -/
theorem estimatorT_sq_eq_of_nonneg {n N : ℕ} {counts : (Fin n → Bool) → ℕ}
    (h : 0 ≤ estimatorTSq n N counts) : estimatorT n N counts ^ 2 = estimatorTSq n N counts := by
  rw [estimatorT_apply, max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt h]

/-- When $T^2 \le 0$, the nonnegative collision estimator $T = \max(0, \sqrt{T^2})$ vanishes. -/
theorem estimatorT_eq_zero_of_nonpos {n N : ℕ} {counts : (Fin n → Bool) → ℕ}
    (h : estimatorTSq n N counts ≤ 0) : estimatorT n N counts = 0 := by
  rw [estimatorT_apply, Real.sqrt_eq_zero_of_nonpos h, max_self]

end Section2ExplicitWalsh

/-! ### Sections 3 & 4.4.5: Asymmetric Bit-Flip Readout Noise and Walsh–Fourier Spectrum -/

section Section3AsymmetricReadout

/-- Single-qubit asymmetric readout kernel from true bit $y$ to observed bit $b$, where $q_1$ is
the $1 \to 0$ flip probability and $q_2$ is the $0 \to 1$ flip probability. -/
def asymBitKernel (q₁ q₂ : ℝ) (y b : Bool) : ℝ :=
  if y then (if b then 1 - q₁ else q₁) else (if b then q₂ else 1 - q₂)

lemma asymBitKernel_def (q₁ q₂ : ℝ) (y b : Bool) :
    asymBitKernel q₁ q₂ y b =
      if y then (if b then 1 - q₁ else q₁) else (if b then q₂ else 1 - q₂) := by rfl

@[simp, grind =] lemma asymBitKernel_false_false (q₁ q₂ : ℝ) :
    asymBitKernel q₁ q₂ false false = 1 - q₂ := by rfl
@[simp, grind =] lemma asymBitKernel_false_true (q₁ q₂ : ℝ) :
    asymBitKernel q₁ q₂ false true = q₂ := by rfl
@[simp, grind =] lemma asymBitKernel_true_false (q₁ q₂ : ℝ) :
    asymBitKernel q₁ q₂ true false = q₁ := by rfl
@[simp, grind =] lemma asymBitKernel_true_true (q₁ q₂ : ℝ) :
    asymBitKernel q₁ q₂ true true = 1 - q₁ := by rfl

/-- Nonnegativity of `asymBitKernel` when $q_1, q_2 \in [0, 1]$. -/
theorem asymBitKernel_nonneg {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (y b : Bool) : 0 ≤ asymBitKernel q₁ q₂ y b := by
  cases y <;> cases b <;> simp <;> linarith

/-- Normalization of `asymBitKernel` over observed bits $b \in \{\mathrm{false}, \mathrm{true}\}$.
-/
@[simp, grind =] theorem asymBitKernel_sum (q₁ q₂ : ℝ) (y : Bool) :
    asymBitKernel q₁ q₂ y false + asymBitKernel q₁ q₂ y true = 1 := by cases y <;> simp

/-- Multi-qubit asymmetric bit-flip readout distribution
$N_{q_1, q_2}(P)(x) = \sum_{y \in \Omega_n} P(y) \prod_{i=1}^n K_{q_1, q_2}(y_i, x_i)$. -/
def asymReadoutDist {n : ℕ} (q₁ q₂ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, P y * ∏ i : Fin n, asymBitKernel q₁ q₂ (y i) (x i)

lemma asymReadoutDist_def {n : ℕ} (q₁ q₂ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    asymReadoutDist q₁ q₂ P x =
      ∑ y : Fin n → Bool, P y * ∏ i : Fin n, asymBitKernel q₁ q₂ (y i) (x i) := by rfl

@[simp, grind =]
lemma asymReadoutDist_apply {n : ℕ} (q₁ q₂ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    asymReadoutDist q₁ q₂ P x =
      ∑ y : Fin n → Bool, P y * ∏ i : Fin n, asymBitKernel q₁ q₂ (y i) (x i) := by rfl

/-- Nonnegativity of `asymReadoutDist` for $q_1, q_2 \in [0, 1]$ and $P \ge 0$. -/
theorem asymReadoutDist_nonneg {n : ℕ} {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) {P : (Fin n → Bool) → ℝ} (hP : ∀ y, 0 ≤ P y)
    (x : Fin n → Bool) : 0 ≤ asymReadoutDist q₁ q₂ P x := by
  rw [asymReadoutDist_apply]
  exact Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hP y) (Finset.prod_nonneg fun i _ ↦ asymBitKernel_nonneg hq₁0 hq₁1 hq₂0 hq₂1 _ _)

/-- Total mass preservation $\sum_{x \in \Omega_n} N_{q_1, q_2}(P)(x) = 1$ when $\sum_y P(y) = 1$.
-/
theorem sum_asymReadoutDist {n : ℕ} (q₁ q₂ : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ y : Fin n → Bool, P y = 1) : ∑ x : Fin n → Bool, asymReadoutDist q₁ q₂ P x = 1 := by
  simp_rw [asymReadoutDist_apply]; rw [Finset.sum_comm]
  have hrow : ∀ y : Fin n → Bool,
      (∑ x : Fin n → Bool, P y * ∏ i : Fin n, asymBitKernel q₁ q₂ (y i) (x i)) = P y := fun y ↦ by
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i b ↦ asymBitKernel q₁ q₂ (y i) b),
      Finset.prod_eq_one (fun i _ ↦ by rw [Fintype.sum_bool, add_comm, asymBitKernel_sum]), mul_one]
  simp_rw [hrow, hP]

/-- Bundled `StdSimplex ℝ≥0` probability distribution for `asymReadoutDist` when
$q_1, q_2 \in [0, 1]$. -/
def asymReadoutSimplex {n : ℕ} (q₁ q₂ : ℝ) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    StdSimplex ℝ≥0 (Fin n → Bool) :=
  mkSimplexOfReal (asymReadoutDist q₁ q₂ (fun y ↦ (w.weights y : ℝ)))
    (asymReadoutDist_nonneg hq₁0 hq₁1 hq₂0 hq₂1 (fun _ ↦ NNReal.coe_nonneg _))
    (sum_asymReadoutDist q₁ q₂ w.sum_coe_weights)

lemma asymReadoutSimplex_def {n : ℕ} (q₁ q₂ : ℝ) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    asymReadoutSimplex q₁ q₂ hq₁0 hq₁1 hq₂0 hq₂1 w =
      mkSimplexOfReal (asymReadoutDist q₁ q₂ (fun y ↦ (w.weights y : ℝ)))
        (asymReadoutDist_nonneg hq₁0 hq₁1 hq₂0 hq₂1 (fun _ ↦ NNReal.coe_nonneg _))
        (sum_asymReadoutDist q₁ q₂ w.sum_coe_weights) := by rfl

@[simp, grind =]
lemma asymReadoutSimplex_weights_coe {n : ℕ} (q₁ q₂ : ℝ) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) (x : Fin n → Bool) :
    ((asymReadoutSimplex q₁ q₂ hq₁0 hq₁1 hq₂0 hq₂1 w).weights x : ℝ) =
      asymReadoutDist q₁ q₂ (fun y ↦ (w.weights y : ℝ)) x := by
  rw [asymReadoutSimplex_def, mkSimplexOfReal_weights_coe]

/-- Reduction to the symmetric readout channel: `asymReadoutDist q q P = noiseOp (1 - 2*q) P`. -/
theorem asymReadoutDist_eq_noiseOp_of_eq {n : ℕ} (q : ℝ) (P : (Fin n → Bool) → ℝ) :
    asymReadoutDist q q P = noiseOp (1 - 2 * q) P := by
  classical
  ext x
  rw [asymReadoutDist_apply, ← symmReadout_eq_noiseOp, ← (boolXorEquiv x).sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [boolXorEquiv_apply]; congr 1
  let D : Finset (Fin n) := Finset.univ.filter fun i ↦ z i = true
  have hcardD : D.card = hammingDist z (fun _ ↦ false) := by simp [D, hammingDist]
  have hcardDc : (Finset.univ \ D).card = n - hammingDist z (fun _ ↦ false) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
      hcardD]
  rw [← Finset.prod_sdiff (Finset.subset_univ D)]
  have hsame : ∀ i ∈ Finset.univ \ D,
      asymBitKernel q q (boolXor x z i) (x i) = 1 - q := fun i hi ↦ by
    have hz : z i = false := by
      have hnot : ¬ (z i = true) := by simpa [D] using (Finset.mem_sdiff.mp hi).2
      cases hzi : z i <;> simp [hzi] at hnot ⊢
    rw [boolXor_apply, hz]; cases hxi : x i <;> simp
  have hdiff : ∀ i ∈ D, asymBitKernel q q (boolXor x z i) (x i) = q := fun i hi ↦ by
    rw [boolXor_apply, (Finset.mem_filter.mp hi).2]; cases hxi : x i <;> simp
  rw [Finset.prod_congr rfl hsame, Finset.prod_congr rfl hdiff, Finset.prod_const,
    Finset.prod_const, hcardDc, hcardD, mul_comm]

/-- Exact Walsh–Fourier expansion of the asymmetric bit-flip readout channel:
$\widehat{N_{q_1, q_2}(P)}(S) = \sum_{T \subseteq S} (1 - q_1 - q_2)^{|T|}\,
(q_1 - q_2)^{|S \setminus T|}\,\widehat{P}(T)$. -/
theorem fourierCoeff_asymReadoutDist {n : ℕ} (q₁ q₂ : ℝ) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (asymReadoutDist q₁ q₂ P) S = ∑ T ∈ S.powerset,
      (1 - q₁ - q₂) ^ T.card * (q₁ - q₂) ^ (S \ T).card * fourierCoeff P T := by
  classical
  rw [fourierCoeff_def, cubeInner_fin_eq_rf]; simp_rw [asymReadoutDist_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      (∑ x : Fin n → Bool,
        (P y * ∏ i : Fin n, asymBitKernel q₁ q₂ (y i) (x i)) * walshChar S x) =
        P y * ∑ T ∈ S.powerset,
          (1 - q₁ - q₂) ^ T.card * (q₁ - q₂) ^ (S \ T).card * walshChar T y := fun y ↦ by
    have hrewrite : ∀ x : Fin n → Bool,
        (P y * ∏ i : Fin n, asymBitKernel q₁ q₂ (y i) (x i)) * walshChar S x =
          P y * ∏ i : Fin n, (asymBitKernel q₁ q₂ (y i) (x i) *
            if i ∈ S then CommunicationComplexity.boolSign (x i) else 1) := fun x ↦ by
      rw [walshChar_def, mul_assoc]; congr 1
      rw [show (∏ i ∈ S, CommunicationComplexity.boolSign (x i)) =
          ∏ i : Fin n, (if i ∈ S then CommunicationComplexity.boolSign (x i) else 1) from by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter],
        ← Finset.prod_mul_distrib]
    simp_rw [hrewrite, ← Finset.mul_sum, ← Fintype.prod_sum (fun i b ↦
      asymBitKernel q₁ q₂ (y i) b * if i ∈ S then CommunicationComplexity.boolSign b else 1)]
    congr 1
    have hout : ∀ i ∈ (Finset.univ : Finset (Fin n)) \ S,
        (∑ b : Bool, asymBitKernel q₁ q₂ (y i) b *
          if i ∈ S then CommunicationComplexity.boolSign b else 1) = 1 := fun i hi ↦ by
      simp [(Finset.mem_sdiff.mp hi).2, add_comm]
    have hin : ∀ i ∈ S,
        (∑ b : Bool, asymBitKernel q₁ q₂ (y i) b *
          if i ∈ S then CommunicationComplexity.boolSign b else 1) =
          (1 - q₁ - q₂) * CommunicationComplexity.boolSign (y i) + (q₁ - q₂) := fun i hi ↦ by
      cases h : y i <;> simp [hi, boolSign_false, boolSign_true] <;> ring
    rw [← Finset.prod_sdiff (Finset.subset_univ S), Finset.prod_congr rfl hout,
      Finset.prod_congr rfl hin, Finset.prod_const_one, one_mul, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ← walshChar_def]; ring
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [fourierCoeff_def, cubeInner_fin_eq_rf]
  simp_rw [show ∀ y : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * (P y * ((1 - q₁ - q₂) ^ T.card *
      (q₁ - q₂) ^ (S \ T).card * walshChar T y)) =
      (1 - q₁ - q₂) ^ T.card * (q₁ - q₂) ^ (S \ T).card *
        (((2 : ℝ) ^ n)⁻¹ * (P y * walshChar T y)) from fun _ ↦ by ring, ← Finset.mul_sum]

/-- Asymmetric readout bias on the uniform distribution:
$\widehat{N_{q_1, q_2}(2^{-n})}(S) = 2^{-n} (q_1 - q_2)^{|S|}$. -/
theorem asymReadoutDist_uniform_fourierCoeff {n : ℕ} (q₁ q₂ : ℝ) (S : Finset (Fin n)) :
    fourierCoeff (asymReadoutDist q₁ q₂ (fun _ ↦ ((2 : ℝ) ^ n)⁻¹)) S =
      ((2 : ℝ) ^ n)⁻¹ * (q₁ - q₂) ^ S.card := by
  rw [fourierCoeff_asymReadoutDist]
  have hzero : ∀ T ∈ S.powerset, T ≠ ∅ →
      (1 - q₁ - q₂) ^ T.card * (q₁ - q₂) ^ (S \ T).card *
        fourierCoeff (fun _ : Fin n → Bool ↦ ((2 : ℝ) ^ n)⁻¹) T = 0 := fun T _ hT ↦ by
    simp [fourierCoeff_const, Finset.nonempty_iff_ne_empty.mpr hT]
  rw [Finset.sum_eq_single (∅ : Finset (Fin n)) hzero
    (fun hm ↦ absurd (Finset.empty_mem_powerset S) hm)]
  simp; ring

/-- Three-parameter asymmetric gate-and-readout mixture
$\phi_g\,N_{q_1, q_2}(P)(x) + (1 - \phi_g)\,2^{-n}$. -/
def asymGateMixture {n : ℕ} (φg q₁ q₂ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  φg * asymReadoutDist q₁ q₂ P x + (1 - φg) * ((2 : ℝ) ^ n)⁻¹

lemma asymGateMixture_def {n : ℕ} (φg q₁ q₂ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    asymGateMixture φg q₁ q₂ P x =
      φg * asymReadoutDist q₁ q₂ P x + (1 - φg) * ((2 : ℝ) ^ n)⁻¹ := by rfl

@[simp, grind =]
lemma asymGateMixture_apply {n : ℕ} (φg q₁ q₂ : ℝ) (P : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    asymGateMixture φg q₁ q₂ P x =
      φg * asymReadoutDist q₁ q₂ P x + (1 - φg) * ((2 : ℝ) ^ n)⁻¹ := by rfl

/-- Leading-diagonal Walsh–Fourier expansion of `asymGateMixture` for $S \ne \emptyset$,
isolating the $T = S$ multiplier $\phi_g (1 - q_1 - q_2)^{|S|}\,\widehat{P}(S)$. -/
theorem fourierCoeff_asymGateMixture_of_nonempty {n : ℕ} (φg q₁ q₂ : ℝ)
    (P : (Fin n → Bool) → ℝ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    fourierCoeff (asymGateMixture φg q₁ q₂ P) S =
      φg * (1 - q₁ - q₂) ^ S.card * fourierCoeff P S +
        φg * ∑ T ∈ S.powerset.erase S,
          (1 - q₁ - q₂) ^ T.card * (q₁ - q₂) ^ (S \ T).card * fourierCoeff P T := by
  classical
  have hexp : asymGateMixture φg q₁ q₂ P =
      fun x ↦ φg * asymReadoutDist q₁ q₂ P x + (1 - φg) * ((2 : ℝ) ^ n)⁻¹ :=
    funext (asymGateMixture_def φg q₁ q₂ P)
  rw [hexp, fourierCoeff_add, fourierCoeff_smul, fourierCoeff_const]
  simp only [hS, ↓reduceIte, add_zero]
  rw [fourierCoeff_asymReadoutDist,
    ← Finset.add_sum_erase S.powerset _ (Finset.mem_powerset.mpr Finset.Subset.rfl)]
  simp only [Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]; ring

end Section3AsymmetricReadout

/-! ### Sections 4.4, 5.1 & 5.2: Multinomial Expectations, Two-Parameter MLE, and $L^2$ Fit -/

section Section5FittingAndMle

private lemma integral_finset_sum_multinomial_rf {n : ℕ} {α : Type*} (s : Finset α)
    (g : α → ((Fin n → Bool) → ℕ) → ℝ) (N : ℕ) (Q : StdSimplex ℝ≥0 (Fin n → Bool)) :
    (∫ counts, (∑ a ∈ s, g a counts) ∂multinomialMeasure N Q) =
      ∑ a ∈ s, ∫ counts, g a counts ∂multinomialMeasure N Q :=
  integral_finsetSum s fun a _ ↦ integrable_multinomialMeasure (g a) N Q

/-- Multinomial sample-count Fisher-score cancellation under Google's basic noise model for
$\phi \in (0, 1)$. -/
theorem integral_mleScore_multinomialMeasure {n N : ℕ} {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ counts, (∑ x : Fin n → Bool, (counts x : ℝ) * (((w.weights x : ℝ) - ((2 : ℝ) ^ n)⁻¹) /
        googleNoiseDist φ (fun y ↦ (w.weights y : ℝ)) x))
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ.1.le hφ.2.le w) = 0 := by
  let μ := multinomialMeasure N (googleNoiseSimplex φ hφ.1.le hφ.2.le w)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure N _
  rw [integral_finset_sum_multinomial_rf]
  have hterm : ∀ x : Fin n → Bool,
      (∫ counts : (Fin n → Bool) → ℕ, (counts x : ℝ) * (((w.weights x : ℝ) - ((2 : ℝ) ^ n)⁻¹) /
        googleNoiseDist φ (fun y ↦ (w.weights y : ℝ)) x) ∂μ) =
        (N : ℝ) * (((googleNoiseSimplex φ hφ.1.le hφ.2.le w).weights x : ℝ) *
          (((w.weights x : ℝ) - ((2 : ℝ) ^ n)⁻¹) /
            googleNoiseDist φ (fun y ↦ (w.weights y : ℝ)) x)) := fun x ↦ by
    rw [integral_mul_const, integral_cast_apply_multinomialMeasure, mul_assoc]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum]
  have hcat := integral_mleScore_term_categorical hφ w
  rw [integral_categoricalMeasure] at hcat; simp_rw [smul_eq_mul] at hcat; rw [hcat, mul_zero]

/-- Exact multinomial expectation of the empirical mean of `condReadoutDist` under
`twoParamNoiseSimplex` for $n \ge 1$, $N \ne 0$, and $q \in (0, 1]$. -/
theorem integral_sampleMean_condReadoutDist_twoParamNoise {n N : ℕ} (hn : 1 ≤ n)
    (hN : N ≠ 0) {φg q : ℝ} (hφg0 : 0 ≤ φg) (hφg1 : φg ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ counts, (N : ℝ)⁻¹ * (∑ x : Fin n → Bool, (counts x : ℝ) *
        condReadoutDist q (fun y ↦ (w.weights y : ℝ)) x)
        ∂multinomialMeasure N (twoParamNoiseSimplex φg q hφg0 hφg1 hq0.le hq1 w) =
      ((2 : ℝ) ^ n)⁻¹ + ((2 : ℝ) ^ n * φg / (1 - (1 - q) ^ n)) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (1 - 2 * q) ^ S.card * ((1 - 2 * q) ^ S.card - (1 - q) ^ n) *
            fourierCoeff (fun y ↦ (w.weights y : ℝ)) S ^ 2 := by
  let W : (Fin n → Bool) → ℝ := fun y ↦ (w.weights y : ℝ)
  let p := twoParamNoiseSimplex φg q hφg0 hφg1 hq0.le hq1 w
  let μ := multinomialMeasure N p
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure N p
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [integral_const_mul, integral_finset_sum_multinomial_rf]
  have hterm : ∀ x : Fin n → Bool,
      (∫ counts : (Fin n → Bool) → ℕ, (counts x : ℝ) * condReadoutDist q W x ∂μ) =
        (N : ℝ) * (twoParamNoiseDist φg q W x * condReadoutDist q W x) := fun x ↦ by
    rw [integral_mul_const, integral_cast_apply_multinomialMeasure,
      twoParamNoiseSimplex_weights_coe, twoParamNoiseDist_apply, mul_assoc]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]
  have hpl : ∑ x : Fin n → Bool, twoParamNoiseDist φg q W x * condReadoutDist q W x =
      (2 : ℝ) ^ n * ∑ S : Finset (Fin n),
        fourierCoeff (twoParamNoiseDist φg q W) S * fourierCoeff (condReadoutDist q W) S := by
    rw [← plancherel, cubeInner_fin_eq_rf, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  rw [hpl, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))), mul_add]
  have hzero : (2 : ℝ) ^ n *
      (fourierCoeff (twoParamNoiseDist φg q W) ∅ * fourierCoeff (condReadoutDist q W) ∅) =
      ((2 : ℝ) ^ n)⁻¹ := by
    rw [fourierCoeff_twoParamNoiseDist_empty φg q w.sum_coe_weights,
      fourierCoeff_prob_empty (sum_condReadoutDist hn hq0 hq1 w.sum_coe_weights),
      ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hnonempty : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      fourierCoeff (twoParamNoiseDist φg q W) S * fourierCoeff (condReadoutDist q W) S =
        (φg / (1 - (1 - q) ^ n)) * ((1 - 2 * q) ^ S.card *
          ((1 - 2 * q) ^ S.card - (1 - q) ^ n) * fourierCoeff W S ^ 2) := fun S hS ↦ by
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    have hcond_eq : condReadoutDist q W =
        fun x ↦ (1 - (1 - q) ^ n)⁻¹ * unnormReadoutSignal q W x :=
      funext fun x ↦ by rw [condReadoutDist_def, div_eq_inv_mul]
    rw [fourierCoeff_twoParamNoiseDist_of_nonempty φg q W hSne, hcond_eq, fourierCoeff_smul,
      fourierCoeff_unnormReadoutSignal]; ring
  rw [hzero, Finset.sum_congr rfl hnonempty, ← Finset.mul_sum]; ring

/-- Log-likelihood $\ell_q(s) = \sum_{j=1}^N \log(s\,T_{1-2q}(w)(z_j) + (1 - s)\,2^{-n})$
for the two-parameter noise model as a function of $s$ at fixed readout rate $q$. -/
def twoParamLogLikelihood {n N : ℕ} (w : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool))
    (q s : ℝ) : ℝ := ∑ j : Fin N, Real.log (twoParamNoiseDist s q w (z j))

lemma twoParamLogLikelihood_def {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (q s : ℝ) : twoParamLogLikelihood w z q s =
      ∑ j : Fin N, Real.log (twoParamNoiseDist s q w (z j)) := by rfl

@[simp, grind =] lemma twoParamLogLikelihood_apply {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (q s : ℝ) : twoParamLogLikelihood w z q s =
      ∑ j : Fin N, Real.log (twoParamNoiseDist s q w (z j)) := by rfl

/-- Score function $\frac{\partial}{\partial s} \ell_q(s)$ for the two-parameter noise model
with respect to $s$ at fixed readout error $q$. -/
def twoParamMleScoreS {n N : ℕ} (w : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool))
    (q s : ℝ) : ℝ :=
  ∑ j : Fin N, (noiseOp (1 - 2 * q) w (z j) - ((2 : ℝ) ^ n)⁻¹) / twoParamNoiseDist s q w (z j)

lemma twoParamMleScoreS_def {n N : ℕ} (w : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool))
    (q s : ℝ) : twoParamMleScoreS w z q s = ∑ j : Fin N,
      (noiseOp (1 - 2 * q) w (z j) - ((2 : ℝ) ^ n)⁻¹) / twoParamNoiseDist s q w (z j) := by rfl

@[simp, grind =] lemma twoParamMleScoreS_apply {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (q s : ℝ) : twoParamMleScoreS w z q s = ∑ j : Fin N,
      (noiseOp (1 - 2 * q) w (z j) - ((2 : ℝ) ^ n)⁻¹) / twoParamNoiseDist s q w (z j) := by rfl

private lemma twoParamNoiseDist_eq_google {n : ℕ} (s q : ℝ) (w : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    twoParamNoiseDist s q w x = googleNoiseDist s (noiseOp (1 - 2 * q) w) x := by
  rw [twoParamNoiseDist_apply, googleNoiseDist_apply]

private lemma twoParamMleScoreS_eq_mleScore {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (q s : ℝ) :
    twoParamMleScoreS w z q s = mleScore (noiseOp (1 - 2 * q) w) z s := by
  simp_rw [twoParamMleScoreS_apply, mleScore_apply, twoParamNoiseDist_eq_google]

/-- Derivative of `twoParamLogLikelihood` with respect to $s$ equals `twoParamMleScoreS`. -/
theorem hasDerivAt_twoParamLogLikelihood {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (q : ℝ) {s : ℝ}
    (hpos : ∀ j : Fin N, 0 < twoParamNoiseDist s q w (z j)) :
    HasDerivAt (twoParamLogLikelihood w z q) (twoParamMleScoreS w z q s) s := by
  have hfn : twoParamLogLikelihood w z q = googleLogLikelihood (noiseOp (1 - 2 * q) w) z :=
    funext fun t ↦ by
      simp_rw [twoParamLogLikelihood_apply, googleLogLikelihood_apply, twoParamNoiseDist_eq_google]
  rw [hfn, twoParamMleScoreS_eq_mleScore]
  exact hasDerivAt_googleLogLikelihood (noiseOp (1 - 2 * q) w) z
    (fun j ↦ (twoParamNoiseDist_eq_google s q w (z j)) ▸ hpos j)

/-- Strict concavity of $\ell_q(s)$ on $(0, 1)$ at fixed $q \in [0, 1]$: when some
$T_{1 - 2q}(w)(z_j) \ne 2^{-n}$, `twoParamMleScoreS` is strictly decreasing on $(0, 1)$. -/
theorem twoParamMleScoreS_strictAntiOn {n N : ℕ} {w : (Fin n → Bool) → ℝ}
    (hw : ∀ x, 0 ≤ w x) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {z : Fin N → (Fin n → Bool)}
    (hne : ∃ j : Fin N, noiseOp (1 - 2 * q) w (z j) ≠ ((2 : ℝ) ^ n)⁻¹) :
    StrictAntiOn (twoParamMleScoreS w z q) (Set.Ioo 0 1) := by
  rw [show twoParamMleScoreS w z q = mleScore (noiseOp (1 - 2 * q) w) z from
    funext (twoParamMleScoreS_eq_mleScore w z q)]
  exact mleScore_strictAntiOn (noiseOp_nonneg (abs_le.mpr ⟨by linarith, by linarith⟩) hw) hne

/-- Uniqueness of the MLE root in $s \in (0, 1)$ at fixed $q \in [0, 1]$. -/
theorem twoParamMleScoreS_eq_zero_unique {n N : ℕ} {w : (Fin n → Bool) → ℝ}
    (hw : ∀ x, 0 ≤ w x) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {z : Fin N → (Fin n → Bool)}
    (hne : ∃ j : Fin N, noiseOp (1 - 2 * q) w (z j) ≠ ((2 : ℝ) ^ n)⁻¹)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ ∈ Set.Ioo 0 1)
    (hz₁ : twoParamMleScoreS w z q s₁ = 0) (hz₂ : twoParamMleScoreS w z q s₂ = 0) : s₁ = s₂ := by
  have hfn : twoParamMleScoreS w z q = mleScore (noiseOp (1 - 2 * q) w) z :=
    funext (twoParamMleScoreS_eq_mleScore w z q)
  rw [hfn] at hz₁ hz₂
  exact mleScore_eq_zero_unique (noiseOp_nonneg (abs_le.mpr ⟨by linarith, by linarith⟩) hw)
    hne hs₁ hs₂ hz₁ hz₂

/-- Population zero-mean property of the $s$-score under `twoParamNoiseSimplex` for $s \in (0, 1)$
and $q \in [0, 1]$. -/
theorem integral_twoParamMleScoreS_term_categorical {n : ℕ} {s q : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ x, (noiseOp (1 - 2 * q) (fun y ↦ (w.weights y : ℝ)) x - ((2 : ℝ) ^ n)⁻¹) /
        twoParamNoiseDist s q (fun y ↦ (w.weights y : ℝ)) x
        ∂categoricalMeasure (twoParamNoiseSimplex s q hs.1.le hs.2.le hq0 hq1 w) = 0 := by
  let W : (Fin n → Bool) → ℝ := fun y ↦ (w.weights y : ℝ)
  have hW : ∀ y, 0 ≤ noiseOp (1 - 2 * q) W y :=
    noiseOp_nonneg (abs_le.mpr ⟨by linarith, by linarith⟩) (fun _ ↦ NNReal.coe_nonneg _)
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [integral_categoricalMeasure]
  have hcancel : ∀ x : Fin n → Bool,
      ((twoParamNoiseSimplex s q hs.1.le hs.2.le hq0 hq1 w).weights x : ℝ) •
        ((noiseOp (1 - 2 * q) W x - ((2 : ℝ) ^ n)⁻¹) / twoParamNoiseDist s q W x) =
        noiseOp (1 - 2 * q) W x - ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
    have hpos : 0 < twoParamNoiseDist s q W x :=
      twoParamNoiseDist_eq_google s q W x ▸ googleNoiseDist_pos_of_mem_Ioo hs hW x
    rw [smul_eq_mul, twoParamNoiseSimplex_weights_coe, ← twoParamNoiseDist_apply]
    exact mul_div_cancel₀ _ hpos.ne'
  have hsum_noise : ∑ x : Fin n → Bool, noiseOp (1 - 2 * q) W x = 1 := by
    have hexp := cubeExpect_noiseOp (1 - 2 * q) W
    rw [cubeExpect_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq_rf,
      w.sum_coe_weights] at hexp
    exact (div_left_inj₀ h2).mp hexp
  rw [Finset.sum_congr rfl fun x _ ↦ hcancel x, Finset.sum_sub_distrib, hsum_noise,
    Finset.sum_const, Finset.card_univ, card_boolCube_fin_rf, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_inv_cancel₀ h2, sub_self]

/-- Level-by-level $L^2$ discrepancy between an empirical/target distribution $Q$ and
`twoParamNoiseDist s q P` on $\Omega_n$. -/
theorem cubeLpNorm_two_sq_sub_twoParamNoiseDist {n : ℕ} (s q : ℝ) {Q P : (Fin n → Bool) → ℝ}
    (hQ : ∑ x : Fin n → Bool, Q x = 1) (hP : ∑ x : Fin n → Bool, P x = 1) :
    cubeLpNorm 2 (fun x ↦ Q x - twoParamNoiseDist s q P x) ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (fourierCoeff Q S - s * (1 - 2 * q) ^ k * fourierCoeff P S) ^ 2 := by
  let f : (Fin n → Bool) → ℝ := fun x ↦ Q x - twoParamNoiseDist s q P x
  rw [cubeLpNorm_two_sq_fin]
  have hfib : (∑ S : Finset (Fin n), fourierCoeff f S ^ 2) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, fourierCoeff f S ^ 2 := by
    simp_rw [← Finset.univ_filter_card_eq]
    exact (Finset.sum_fiberwise_of_maps_to (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin n)))) _).symm
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hfib, hsplit, Finset.sum_insert (by simp)]
  have hf0 : fourierCoeff f ∅ = 0 := by
    simp only [f, fourierCoeff_sub, fourierCoeff_prob_empty hQ,
      fourierCoeff_twoParamNoiseDist_empty s q hP, sub_self]
  rw [Finset.powersetCard_zero, Finset.sum_singleton, hf0, zero_pow two_ne_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hSne : S.Nonempty := Finset.card_pos.mp (hcard ▸ (Finset.mem_Icc.mp hk).1)
  rw [show f = fun x ↦ Q x - twoParamNoiseDist s q P x from rfl, fourierCoeff_sub,
    fourierCoeff_twoParamNoiseDist_of_nonempty s q P hSne, hcard]

/-- Level-weighted $L^2$ fit identity: when $Q = \sum_{k=0}^n \alpha_k\,P_k$ with $\alpha_0 = 1$,
$\|Q - M_{s, q}(P)\|_2^2 = \sum_{k=1}^n \gamma_k(P)\,\bigl(\alpha_k - s (1 - 2q)^k\bigr)^2$. -/
theorem cubeLpNorm_two_sq_fourierLevelModel_sub_twoParamNoiseDist {n : ℕ} (s q : ℝ)
    {α : ℕ → ℝ} (hα0 : α 0 = 1) {P : (Fin n → Bool) → ℝ} (hP : ∑ x : Fin n → Bool, P x = 1) :
    cubeLpNorm 2 (fun x ↦ fourierLevelModel α P x - twoParamNoiseDist s q P x) ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, gammaLevel k P * (α k - s * (1 - 2 * q) ^ k) ^ 2 := by
  rw [cubeLpNorm_two_sq_sub_twoParamNoiseDist s q ((sum_fourierLevelModel α hP).trans hα0) hP]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (fourierCoeff (fourierLevelModel α P) S - s * (1 - 2 * q) ^ k * fourierCoeff P S) ^ 2 =
        fourierCoeff P S ^ 2 * (α k - s * (1 - 2 * q) ^ k) ^ 2 := fun S hS ↦ by
    rw [fourierCoeff_fourierLevelModel, (Finset.mem_powersetCard.mp hS).2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← fourierWeight_def,
    gammaLevel_eq_fourierWeight]

/-- Under the Google physical symmetric readout error rate $q = 0.038$, every nonempty
Walsh–Fourier coefficient of `twoParamNoiseDist φg (38 / 1000) P` is attenuated by
$\phi_g \cdot 0.924^{|S|}$. -/
theorem google_symm_readout_multiplier {n : ℕ} (φg : ℝ) (P : (Fin n → Bool) → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    fourierCoeff (twoParamNoiseDist φg (38 / 1000) P) S =
      (φg * (924 / 1000 : ℝ) ^ S.card) * fourierCoeff P S := by
  rw [fourierCoeff_twoParamNoiseDist_of_nonempty φg (38 / 1000) P hS]
  norm_num

/-- Under Google's asymmetric readout probabilities $q_1 = 0.055$ and $q_2 = 0.023$ (mean
$0.039$), every nonempty Walsh–Fourier coefficient of `asymGateMixture φg (55 / 1000) (23 / 1000) P`
splits into the symmetric mean-readout term `fourierCoeff (twoParamNoiseDist φg (39 / 1000) P) S`
(multiplier $\phi_g \cdot 0.922^{|S|}$) plus the parity-mixing sum over $T \subsetneq S$. -/
theorem google_asym_readout_avg {n : ℕ} (φg : ℝ) (P : (Fin n → Bool) → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    fourierCoeff (asymGateMixture φg (55 / 1000) (23 / 1000) P) S =
      fourierCoeff (twoParamNoiseDist φg (39 / 1000) P) S +
        φg * ∑ T ∈ S.powerset.erase S,
          (922 / 1000 : ℝ) ^ T.card * (32 / 1000 : ℝ) ^ (S \ T).card * fourierCoeff P T := by
  rw [fourierCoeff_asymGateMixture_of_nonempty φg (55 / 1000) (23 / 1000) P hS,
    fourierCoeff_twoParamNoiseDist_of_nonempty φg (39 / 1000) P hS]
  norm_num [mul_assoc]

/-- For the IBM Fake Guadalupe parameters $n = 12$ and $q = 0.022$, whenever $\phi_g > 0$,
setting $\phi = \phi_g (1 - q)^{12}$ and $\phi_{\mathrm{ro}} = \phi_g - \phi$ gives
$0.305\,\phi < \phi_{\mathrm{ro}} < 0.307\,\phi$ via `phiRo_eq_phi_mul_inv_pow_sub_one`. -/
theorem ibm_guadalupe_phiRo_ratio_bounds {φg : ℝ} (hφg : 0 < φg) :
    let φ := φg * (1 - (22 / 1000 : ℝ)) ^ 12
    let φro := φg - φ
    (305 / 1000 : ℝ) * φ < φro ∧ φro < (307 / 1000 : ℝ) * φ := by
  intro φ φro
  have hφ : 0 < φ := mul_pos hφg (by norm_num)
  have hrel : φro = φ * (((1 - (22 / 1000 : ℝ)) ^ 12)⁻¹ - 1) :=
    phiRo_eq_phi_mul_inv_pow_sub_one (n := 12) (by norm_num) φg
  have hb₁ : (305 / 1000 : ℝ) < ((1 - (22 / 1000 : ℝ)) ^ 12)⁻¹ - 1 := by norm_num
  have hb₂ : ((1 - (22 / 1000 : ℝ)) ^ 12)⁻¹ - 1 < (307 / 1000 : ℝ) := by norm_num
  rw [hrel, mul_comm φ]
  exact ⟨mul_lt_mul_of_pos_right hb₁ hφ, mul_lt_mul_of_pos_right hb₂ hφ⟩

end Section5FittingAndMle

/-! ### Joint Non-Vacuity on a Concrete 2-Qubit Born-Rule State -/

section Section6JointNonVacuity

/-- Explicit non-uniform $2$-qubit complex amplitude vector with bitstring amplitudes
$(4/5,\, 2i/5,\, 2/5,\, i/5)$ and squared norms $(16/25,\, 4/25,\, 4/25,\, 1/25)$. -/
def twoQubitAmpEx (x : Fin 2 → Bool) : ℂ :=
  match x 0, x 1 with
  | false, false => (4 / 5 : ℂ)
  | false, true => (2 / 5 : ℂ) * Complex.I
  | true, false => (2 / 5 : ℂ)
  | true, true => (1 / 5 : ℂ) * Complex.I

lemma twoQubitAmpEx_def (x : Fin 2 → Bool) :
    twoQubitAmpEx x = match x 0, x 1 with
      | false, false => (4 / 5 : ℂ)
      | false, true => (2 / 5 : ℂ) * Complex.I
      | true, false => (2 / 5 : ℂ)
      | true, true => (1 / 5 : ℂ) * Complex.I := by rfl

private lemma twoQubitAmpEx_pair (b₀ b₁ : Bool) :
    twoQubitAmpEx (fun i ↦ if i = 0 then b₀ else b₁) = match b₀, b₁ with
      | false, false => (4 / 5 : ℂ)
      | false, true => (2 / 5 : ℂ) * Complex.I
      | true, false => (2 / 5 : ℂ)
      | true, true => (1 / 5 : ℂ) * Complex.I := by
  rw [twoQubitAmpEx_def]; rfl

private lemma sum_fin_two_bool (g : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, g x) =
      g (fun i ↦ if i = 0 then false else false) + g (fun i ↦ if i = 0 then false else true) +
        g (fun i ↦ if i = 0 then true else false) + g (fun i ↦ if i = 0 then true else true) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun p ↦ by cases p; rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have he : ∀ a b : Bool, e (a, b) = fun i ↦ if i = 0 then a else b := fun _ _ ↦ rfl
  simp_rw [he]; ring

/-- Unit normalization $\sum_{x \in \Omega_2} \|z(x)\|^2 = 1$ of `twoQubitAmpEx`. -/
theorem twoQubitAmpEx_norm_sq : ∑ x : Fin 2 → Bool, ‖twoQubitAmpEx x‖ ^ 2 = 1 := by
  rw [sum_fin_two_bool]; simp only [twoQubitAmpEx_pair, Complex.norm_mul, Complex.norm_I, mul_one]
  norm_num

/-- Concrete `StdSimplex ℝ≥0 (Fin 2 → Bool)` Born-rule distribution of `twoQubitAmpEx`. -/
def twoQubitBornSimplexEx : StdSimplex ℝ≥0 (Fin 2 → Bool) :=
  bornRuleSimplex twoQubitAmpEx twoQubitAmpEx_norm_sq

lemma twoQubitBornSimplexEx_def :
    twoQubitBornSimplexEx = bornRuleSimplex twoQubitAmpEx twoQubitAmpEx_norm_sq := by rfl

@[simp, grind =] lemma twoQubitBornSimplexEx_weights_coe (x : Fin 2 → Bool) :
    (twoQubitBornSimplexEx.weights x : ℝ) = ‖twoQubitAmpEx x‖ ^ 2 := by
  rw [twoQubitBornSimplexEx_def, bornRuleSimplex_weights_coe]

private lemma fourierCoeff_twoQubit_univ :
    fourierCoeff (fun x ↦ (twoQubitBornSimplexEx.weights x : ℝ)) Finset.univ = (9 / 100 : ℝ) := by
  rw [fourierCoeff_def, cubeInner_fin_eq_rf, sum_fin_two_bool]
  have hchar : ∀ b₀ b₁ : Bool,
      walshChar (Finset.univ : Finset (Fin 2)) (fun i ↦ if i = 0 then b₀ else b₁) =
        CommunicationComplexity.boolSign b₀ * CommunicationComplexity.boolSign b₁ := fun b₀ b₁ ↦ by
    rw [walshChar_def, Fin.prod_univ_two]; rfl
  simp only [twoQubitBornSimplexEx_weights_coe, twoQubitAmpEx_pair, hchar, Complex.norm_mul,
    Complex.norm_I, mul_one, boolSign_false, boolSign_true]
  norm_num

private lemma fourierCoeff_twoQubit_singleton (i : Fin 2) :
    fourierCoeff (fun x ↦ (twoQubitBornSimplexEx.weights x : ℝ)) {i} = (3 / 20 : ℝ) := by
  rw [fourierCoeff_def, cubeInner_fin_eq_rf, sum_fin_two_bool]
  fin_cases i <;>
    simp only [twoQubitBornSimplexEx_weights_coe, twoQubitAmpEx_pair, walshChar_singleton,
      Complex.norm_mul, Complex.norm_I, mul_one] <;> norm_num

/-- Joint non-vacuity on `twoQubitAmpEx` with $n = 2$, $N = 4$, $\phi = 1/2$, $\phi_g = 3/4$,
$q = 1/8$, $q_1 = 0.055$, and $q_2 = 0.023$: verifies non-uniformity, positive Fourier energy at
every degree $k \in \{1, 2\}$, and simultaneous applicability of all main estimator,
decomposition, MLE, and asymmetric readout theorems. -/
theorem joint_nonvacuity_twoQubit_bornRule :
    let W : (Fin 2 → Bool) → ℝ := fun x ↦ (twoQubitBornSimplexEx.weights x : ℝ)
    let z : Fin 4 → (Fin 2 → Bool) := fun _ _ ↦ false
    let c : (Fin 2 → Bool) → ℕ := sampleCounts z
    (∃ x : Fin 2 → Bool, W x ≠ ((2 : ℝ) ^ 2)⁻¹) ∧ gammaLevel 1 W ≠ 0 ∧ gammaLevel 2 W ≠ 0 ∧
      fourierCoeff W Finset.univ ≠ 0 ∧
      (∫ counts, estimatorV W 4 counts ∂multinomialMeasure 4
        (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num) twoQubitBornSimplexEx) =
        (1 / 2 : ℝ)) ∧
      (∫ counts, estimatorSSq W 4 counts ∂multinomialMeasure 4
        (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num) twoQubitBornSimplexEx) =
        (1 / 2 : ℝ) ^ 2) ∧
      (∫ counts, estimatorTSq 2 4 counts ∂multinomialMeasure 4
        (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num) twoQubitBornSimplexEx) =
        (1 / 2 : ℝ) ^ 2 * (((2 : ℝ) ^ 2 + 1) / ((2 : ℝ) ^ 2 - 1)) *
          ((2 : ℝ) ^ 2 * probPowerSum W 2 - 1)) ∧
      StrictAntiOn (mleScore W z) (Set.Ioo 0 1) ∧
      (∀ k ∈ Finset.Icc 1 2, ∫ counts, normLambdaEstimator k W 4 counts ∂multinomialMeasure 4
        (twoParamNoiseSimplex (3 / 4) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) twoQubitBornSimplexEx) = (3 / 4 : ℝ) * (1 - 2 * (1 / 8 : ℝ)) ^ k) ∧
      (normLambdaEstimator 2 W 4 c = (4 : ℝ)⁻¹ *
        (fourierCoeff (fun x ↦ (c x : ℝ)) Finset.univ / fourierCoeff W Finset.univ)) ∧
      (∀ x : Fin 2 → Bool, ((3 / 4 : ℝ) * (1 - (1 / 8 : ℝ)) ^ 2) * W x +
        ((3 / 4 : ℝ) - (3 / 4 : ℝ) * (1 - (1 / 8 : ℝ)) ^ 2) * condReadoutDist (1 / 8) W x +
        (1 - (3 / 4 : ℝ)) * ((2 : ℝ) ^ 2)⁻¹ = twoParamNoiseDist (3 / 4) (1 / 8) W x) ∧
      StrictAntiOn (twoParamMleScoreS W z (1 / 8)) (Set.Ioo 0 1) ∧
      (∑ x : Fin 2 → Bool, ((asymReadoutSimplex (55 / 1000) (23 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) twoQubitBornSimplexEx).weights x : ℝ) = 1) := by
  intro W z c
  have h0 : (fun _ : Fin 2 ↦ false) = (fun i : Fin 2 ↦ if i = 0 then false else false) := by
    ext i; fin_cases i <;> rfl
  have hW_ne : ∃ x : Fin 2 → Bool, W x ≠ ((2 : ℝ) ^ 2)⁻¹ :=
    ⟨fun _ ↦ false, by
      simp only [W, twoQubitBornSimplexEx_weights_coe, h0, twoQubitAmpEx_pair]; norm_num⟩
  have hWz : ∃ j : Fin 4, W (z j) ≠ ((2 : ℝ) ^ 2)⁻¹ :=
    ⟨0, by simp only [W, z, twoQubitBornSimplexEx_weights_coe, h0, twoQubitAmpEx_pair]; norm_num⟩
  have hfc_univ : fourierCoeff W Finset.univ ≠ 0 := by
    dsimp only [W]; rw [fourierCoeff_twoQubit_univ]; norm_num
  have hγ1 : gammaLevel 1 W ≠ 0 := by
    rw [gammaLevel_eq_fourierWeight, fourierWeight_def,
      show (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} from by decide,
      Finset.sum_pair (by decide)]
    dsimp only [W]; rw [fourierCoeff_twoQubit_singleton 0, fourierCoeff_twoQubit_singleton 1]
    norm_num
  have hγ2 : gammaLevel 2 W ≠ 0 := by
    rw [gammaLevel_eq_fourierWeight, fourierWeight_def,
      show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} from by decide,
      Finset.sum_singleton]
    exact pow_ne_zero 2 hfc_univ
  have hno_z : ∃ j : Fin 4, noiseOp (1 - 2 * (1 / 8 : ℝ)) W (z j) ≠ ((2 : ℝ) ^ 2)⁻¹ := by
    refine ⟨0, ?_⟩
    have hval : noiseOp (1 - 2 * (1 / 8 : ℝ)) W (fun _ ↦ false) =
        ∑ S : Finset (Fin 2), (1 - 2 * (1 / 8 : ℝ)) ^ S.card * fourierCoeff W S := by
      rw [fourier_inversion (noiseOp (1 - 2 * (1 / 8 : ℝ)) W) (fun _ ↦ false)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [prop_fourierCoeff_noiseOp, show walshChar S (fun _ : Fin 2 ↦ false) = 1 from by
        simp [walshChar_def, boolSign_false], mul_one]
    rw [show z 0 = fun _ ↦ false from rfl, hval,
      show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hW0 : fourierCoeff W ∅ = ((2 : ℝ) ^ 2)⁻¹ :=
      fourierCoeff_prob_empty twoQubitBornSimplexEx.sum_coe_weights
    rw [hW0]; dsimp only [W]
    rw [fourierCoeff_twoQubit_singleton 0, fourierCoeff_twoQubit_singleton 1,
      fourierCoeff_twoQubit_univ]; norm_num
  refine ⟨hW_ne, hγ1, hγ2, hfc_univ,
    integral_estimatorV_googleNoise (by omega) (by norm_num) (by norm_num)
      twoQubitBornSimplexEx hW_ne,
    integral_estimatorSSq_googleNoise (by omega) (by norm_num) (by norm_num)
      twoQubitBornSimplexEx hW_ne,
    integral_estimatorTSq_googleNoise (by omega) (by omega) (by norm_num) (by norm_num)
      twoQubitBornSimplexEx,
    mleScore_strictAntiOn (fun _ ↦ NNReal.coe_nonneg _) hWz,
    fun k hk ↦ ?_, normLambdaEstimator_top W (by omega) c hfc_univ,
    fun x ↦ symmReadout_primary_secondary_decomp (by omega) (by norm_num) (by norm_num)
      (3 / 4) W x,
    twoParamMleScoreS_strictAntiOn (fun _ ↦ NNReal.coe_nonneg _) (by norm_num) (by norm_num) hno_z,
    (asymReadoutSimplex (55 / 1000) (23 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) twoQubitBornSimplexEx).sum_coe_weights⟩
  rcases (by have h := Finset.mem_Icc.mp hk; omega : k = 1 ∨ k = 2) with rfl | rfl
  · exact integral_normLambdaEstimator_twoParamNoise (by omega) (by omega) (3 / 4) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) twoQubitBornSimplexEx hγ1
  · exact integral_normLambdaEstimator_twoParamNoise (by omega) (by omega) (3 / 4) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) twoQubitBornSimplexEx hγ2

end Section6JointNonVacuity

end Papers.arxiv_2404_00935
