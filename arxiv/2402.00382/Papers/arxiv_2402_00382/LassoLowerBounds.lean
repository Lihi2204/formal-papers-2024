module

public import PaperLib.Statistics.HighDimensional.SoftThresholdRisk
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2402_00382.Defs

import PaperLib.Probability.Distributions.BinomialTail.MeanExceedance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Tail Anticoncentration and Binomial Bounds for Lasso Lower Bounds

Standard Gaussian tail probability bounds ($3 / 25 \le \mathbb{P}_{u \sim \mathsf{N}(0, 1)}(|u| \ge
3 / 2) \le 1 / 4$) via Komatsu's lower bound and Mills' ratio upper bound, together with the
auxiliary empirical count random variables $Z, W_i$, coordinate independence under the
condition-$\alpha$ block design $X_\alpha$, and Greenberg–Mohri binomial anticoncentration.

## Main declarations

- **Lower-bound signal $\theta^\star(\eta)$, threshold $\bar{\lambda}$, and auxiliary bounds**:
  `Papers.«arxiv-2402.00382».lassoLowerDesign`, `Papers.«arxiv-2402.00382».lassoLowerDesign_apply`,
  `Papers.«arxiv-2402.00382».lassoLowerDesign_transpose_mul_self`,
  `Papers.«arxiv-2402.00382».one_div_smul_lassoLowerDesign_gram`,
  `Papers.«arxiv-2402.00382».lassoLowerDesign_mem_designClass`,
  `Papers.«arxiv-2402.00382».posDef_gram_lassoLowerDesign`,
  `Papers.«arxiv-2402.00382».lassoLowerParam`, `Papers.«arxiv-2402.00382».lassoLowerThresh`,
  `Papers.«arxiv-2402.00382».lassoTermOne`, `Papers.«arxiv-2402.00382».lassoTermTwo`,
  `Papers.«arxiv-2402.00382».lassoAuxZ`, `Papers.«arxiv-2402.00382».lassoAuxW`.
- **Gaussian tail anticoncentration & binomial constant lower bound**:
  `Papers.«arxiv-2402.00382».lassoTailProb`, `Papers.«arxiv-2402.00382».lassoTailProb_mem_Icc`,
  `Papers.«arxiv-2402.00382».hasLaw_lassoAuxZ`, `Papers.«arxiv-2402.00382».hasLaw_lassoAuxW`,
  `Papers.«arxiv-2402.00382».lassoConstC1`, `Papers.«arxiv-2402.00382».lassoConstC2`,
  `Papers.«arxiv-2402.00382».one_half_le_lassoConstC1`,
  `Papers.«arxiv-2402.00382».lassoTailProb_le_lassoConstC2`,
  `Papers.«arxiv-2402.00382».lasso_lower_constant_ge`.

## Source correspondence

Adapted from Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso*
(`arXiv:2402.00382v1`, `https://arxiv.org/abs/2402.00382`, CC0 1.0 Universal public-domain
dedication `https://creativecommons.org/publicdomain/zero/1.0/`), file
`lasso_suboptimality.tex`:
- Section 2, Theorem 3 (block-diagonal design $X_\alpha$):
  `lassoLowerDesign`, `one_div_smul_lassoLowerDesign_gram`,
  `lassoLowerDesign_mem_designClass`.
- Section 3.3, Eq. (14): `lassoLowerParam`, `lassoLowerThresh`, `lassoTermOne`,
  `lassoTermTwo`.
- Section 3.3, Lemmas 4–5: `lassoAuxZ`, `lassoAuxW`.
- Section 3.3, Lemma 6: `lassoTailProb`, `lassoTailProb_mem_Icc`,
  `hasLaw_lassoAuxZ`, `hasLaw_lassoAuxW`, `lassoConstC1`, `lassoConstC2`,
  `one_half_le_lassoConstC1`, `lassoTailProb_le_lassoConstC2`, `lasso_lower_constant_ge`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2402_00382

/-! ### 1. Block-Diagonal Condition-$\alpha$ Design Matrix $X_\alpha$ -/

section LowerDesign

/-- Rectangular block-diagonal design matrix $X_\alpha \in \mathbb{R}^{n \times d}$ whose first
$\lfloor d / 2 \rfloor$ diagonal entries equal $\sqrt{n \alpha / B}$ and whose remaining diagonal
entries equal $\sqrt{n / B}$. -/
noncomputable def lassoLowerDesign (n d : ℕ) (B α : ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then
    (if j.1 < d / 2 then Real.sqrt ((n : ℝ) * α / B) else Real.sqrt ((n : ℝ) / B)) else 0

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoLowerDesign`. -/
lemma lassoLowerDesign_def (n d : ℕ) (B α : ℝ) :
    lassoLowerDesign n d B α = Matrix.of fun i j ↦ if i.1 = j.1 then
      (if j.1 < d / 2 then Real.sqrt ((n : ℝ) * α / B) else Real.sqrt ((n : ℝ) / B)) else 0 := by
  rfl

/-- Entrywise evaluation of `Papers.«arxiv-2402.00382».lassoLowerDesign`. -/
@[simp, grind =]
lemma lassoLowerDesign_apply (n d : ℕ) (B α : ℝ) (i : Fin n) (j : Fin d) :
    lassoLowerDesign n d B α i j = if i.1 = j.1 then
      (if j.1 < d / 2 then Real.sqrt ((n : ℝ) * α / B) else Real.sqrt ((n : ℝ) / B)) else 0 := by
  rfl

/-- For $d \le n$, $0 < B$, and $0 \le \alpha$, the Gram matrix $X_\alpha^{\mathsf{T}} X_\alpha$ is
diagonal with entries $n \alpha / B$ on $\{0, \dots, \lfloor d / 2 \rfloor - 1\}$ and $n / B$ on
$\{\lfloor d / 2 \rfloor, \dots, d - 1\}$. -/
theorem lassoLowerDesign_transpose_mul_self {n d : ℕ} {B α : ℝ} (hdn : d ≤ n) (hB : 0 < B)
    (hα : 0 ≤ α) :
    (lassoLowerDesign n d B α)ᵀ * lassoLowerDesign n d B α =
      Matrix.diagonal fun j : Fin d ↦
        if j.1 < d / 2 then (n : ℝ) * α / B else (n : ℝ) / B := by
  ext j k; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; let i₀ : Fin n := ⟨j.1, j.2.trans_le hdn⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [Matrix.transpose_apply, lassoLowerDesign_apply, i₀, ↓reduceIte]; split_ifs
      · rw [← sq, Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hα) hB.le)]
      · rw [← sq, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hB.le)]
    · intro i _ hi; simp [lassoLowerDesign_apply, show i.1 ≠ j.1 from fun hv ↦ hi (Fin.ext hv)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
  · simp only [hjk, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i.1 = j.1
    · simp [Matrix.transpose_apply, lassoLowerDesign_apply,
        show i.1 ≠ k.1 from fun hik ↦ hjk (Fin.ext (hij.symm.trans hik))]
    · simp [Matrix.transpose_apply, lassoLowerDesign_apply, hij]

/-- For $d \le n$, $0 < B$, and $0 \le \alpha$, the normalized empirical Gram matrix
$\frac{1}{n} X_\alpha^{\mathsf{T}} X_\alpha$ equals $\mathrm{diag}(\alpha / B \, I_k,
1 / B \, I_{d - k})$ with $k = \lfloor d / 2 \rfloor$. -/
theorem one_div_smul_lassoLowerDesign_gram {n d : ℕ} {B α : ℝ} (hdn : d ≤ n) (hB : 0 < B)
    (hα : 0 ≤ α) :
    (1 / (n : ℝ)) • ((lassoLowerDesign n d B α)ᵀ * lassoLowerDesign n d B α) =
      Matrix.diagonal fun j : Fin d ↦ if j.1 < d / 2 then α / B else 1 / B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := Nat.eq_zero_of_le_zero hdn; subst hd0; ext i; exact i.elim0
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [lassoLowerDesign_transpose_mul_self hdn hB hα]; ext j k
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [mul_div_assoc', hn_ne]

/-- For $d \le n$, $0 < B$, and $1 \le \alpha$, `lassoLowerDesign n d B α` belongs to
`designClass n d B`. -/
theorem lassoLowerDesign_mem_designClass {n d : ℕ} {B α : ℝ} (hdn : d ≤ n) (hB : 0 < B)
    (hα : 1 ≤ α) : lassoLowerDesign n d B α ∈ designClass n d B := by
  rw [mem_designClass_iff, one_div_smul_lassoLowerDesign_gram hdn hB (by linarith)]
  rw [show (Matrix.diagonal fun j : Fin d ↦ if j.1 < d / 2 then α / B else 1 / B) -
      (1 / B) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal fun j : Fin d ↦ if j.1 < d / 2 then (α - 1) / B else 0 by
    ext j k
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring, Matrix.posSemidef_diagonal_iff]
  intro j; split_ifs; · exact div_nonneg (by linarith) hB.le
  · exact le_rfl

/-- For $1 \le n$, $d \le n$, $0 < B$, and $1 \le \alpha$, the Gram matrix of
`lassoLowerDesign n d B α` is positive definite. -/
theorem posDef_gram_lassoLowerDesign {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) {B α : ℝ}
    (hB : 0 < B) (hα : 1 ≤ α) :
    ((lassoLowerDesign n d B α)ᵀ * lassoLowerDesign n d B α).PosDef :=
  posDef_gram_of_mem_designClass hn hB (lassoLowerDesign_mem_designClass hdn hB hα)

/-- Inverse Gram matrix of `lassoLowerDesign n d B α` when $1 \le n$, $d \le n$, $0 < B$, and
$1 \le \alpha$. -/
lemma inv_gram_lassoLowerDesign {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) {B α : ℝ}
    (hB : 0 < B) (hα : 1 ≤ α) :
    ((lassoLowerDesign n d B α)ᵀ * lassoLowerDesign n d B α)⁻¹ =
      Matrix.diagonal fun j : Fin d ↦
        if j.1 < d / 2 then B / ((n : ℝ) * α) else B / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hα_pos : 0 < α := by linarith
  rw [lassoLowerDesign_transpose_mul_self hdn hB hα_pos.le]; refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]; ext j k; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs; · field_simp [hn_pos.ne', hB.ne', hα_pos.ne']
  · field_simp [hn_pos.ne', hB.ne']
  · rfl

end LowerDesign

/-! ### 2. Lower-Bound Signal $\theta^\star(\eta)$, Threshold $\bar{\lambda}$, and Auxiliary Terms
-/

section LowerBoundTerms

/-- Lower-bound parameter vector $\theta^\star(\eta) = (0_k, \eta, 0_{d - 2k}) \in \mathbb{R}^d$
with $k = \lfloor d / 2 \rfloor$, placing $\eta \in \mathbb{R}^k$ on coordinates
$\{k, \dots, 2k - 1\}$ and zeros elsewhere. -/
noncomputable def lassoLowerParam {d : ℕ}
    (η : EuclideanSpace ℝ (Fin (d / 2))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if h : d / 2 ≤ i.1 ∧ i.1 < 2 * (d / 2) then η ⟨i.1 - d / 2, by omega⟩ else 0

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoLowerParam`. -/
lemma lassoLowerParam_def {d : ℕ} (η : EuclideanSpace ℝ (Fin (d / 2))) :
    lassoLowerParam η = WithLp.toLp 2 fun i : Fin d ↦
      if h : d / 2 ≤ i.1 ∧ i.1 < 2 * (d / 2) then η ⟨i.1 - d / 2, by omega⟩ else 0 := by rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2402.00382».lassoLowerParam`. -/
lemma lassoLowerParam_apply {d : ℕ} (η : EuclideanSpace ℝ (Fin (d / 2))) (i : Fin d) :
    lassoLowerParam η i =
      if h : d / 2 ≤ i.1 ∧ i.1 < 2 * (d / 2) then η ⟨i.1 - d / 2, by omega⟩ else 0 := by rfl

@[simp, grind =]
lemma lassoLowerParam_apply_of_lt {d : ℕ} (η : EuclideanSpace ℝ (Fin (d / 2))) {i : Fin d}
    (hi : i.1 < d / 2) : lassoLowerParam η i = 0 := by
  rw [lassoLowerParam_apply, dite_eq_right_of_eq_false (eq_false fun h ↦ by omega)]

@[simp, grind =]
lemma lassoLowerParam_apply_of_bounds {d : ℕ} (η : EuclideanSpace ℝ (Fin (d / 2))) {i : Fin d}
    (hlo : d / 2 ≤ i.1) (hhi : i.1 < 2 * (d / 2)) :
    lassoLowerParam η i = η ⟨i.1 - d / 2, by omega⟩ := by
  rw [lassoLowerParam_apply, dite_eq_left_of_eq_true (eq_true ⟨hlo, hhi⟩)]

@[simp, grind =]
lemma lassoLowerParam_apply_add {d : ℕ} (η : EuclideanSpace ℝ (Fin (d / 2))) (j : Fin (d / 2)) :
    lassoLowerParam η ⟨d / 2 + j.1, by omega⟩ = η j := by
  rw [lassoLowerParam_apply_of_bounds η (by dsimp; omega) (by dsimp; omega)]
  exact congrArg (η ·) (Fin.ext (by dsimp; omega))

@[simp, grind =]
lemma lassoLowerParam_apply_of_ge {d : ℕ} (η : EuclideanSpace ℝ (Fin (d / 2))) {i : Fin d}
    (hi : 2 * (d / 2) ≤ i.1) : lassoLowerParam η i = 0 := by
  rw [lassoLowerParam_apply, dite_eq_right_of_eq_false (eq_false fun h ↦ by omega)]

private def firstHalfEmb {k m : ℕ} (h : k ≤ m) : Fin k ↪ Fin m :=
  ⟨fun j ↦ ⟨j.1, j.2.trans_le h⟩, fun _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)⟩

private def secondHalfEmb (d : ℕ) : Fin (d / 2) ↪ Fin d :=
  ⟨fun j ↦ ⟨d / 2 + j.1, by omega⟩, fun _ _ heq ↦ Fin.ext (by
    have hv : _ = _ := congrArg Fin.val heq; dsimp at hv; omega)⟩

private lemma filter_lt_eq_map_prefix {k m : ℕ} (h : k ≤ m) :
    Finset.univ.filter (fun i : Fin m ↦ i.1 < k) = Finset.univ.map (firstHalfEmb h) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, firstHalfEmb]
  exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩

/-- Cardinality of the prefix index set `{i : Fin k | i.1 < ℓ}` when `ℓ ≤ k`. -/
lemma card_filter_lt_eq {k ℓ : ℕ} (hℓ : ℓ ≤ k) :
    (Finset.univ.filter (fun i : Fin k ↦ i.1 < ℓ)).card = ℓ := by
  have h1 := (Finset.univ : Finset (Fin ℓ)).card_map (firstHalfEmb hℓ)
  rw [← filter_lt_eq_map_prefix hℓ] at h1
  simpa using h1.trans (Fintype.card_fin ℓ)

/-- Exact preservation of the Euclidean $\ell_p$ quasi-norm under `lassoLowerParam`. -/
lemma lpQuasiNorm_lassoLowerParam {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (η : EuclideanSpace ℝ (Fin (d / 2))) :
    EuclideanSpace.lpQuasiNorm p (lassoLowerParam η) = EuclideanSpace.lpQuasiNorm p η := by
  have hemb_sub : ∀ {i : Fin d} (hlo : d / 2 ≤ i.1) (hhi : i.1 < 2 * (d / 2)),
      secondHalfEmb d ⟨i.1 - d / 2, by omega⟩ = i := fun {i} hlo hhi ↦ by
    apply Fin.ext; change d / 2 + (i.1 - d / 2) = i.1; omega
  rcases hp.eq_or_lt with rfl | hp_pos
  · classical
    rw [EuclideanSpace.lpQuasiNorm_zero_eq_card_filter,
      EuclideanSpace.lpQuasiNorm_zero_eq_card_filter]; congr 1
    have hmap : Finset.univ.filter (fun i : Fin d ↦ lassoLowerParam η i ≠ 0) =
        (Finset.univ.filter (fun j : Fin (d / 2) ↦ η j ≠ 0)).map (secondHalfEmb d) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hne ↦ ?_, ?_⟩
      · by_cases h1 : i.1 < d / 2
        · exact False.elim (hne (lassoLowerParam_apply_of_lt η h1))
        · by_cases h2 : i.1 < 2 * (d / 2)
          · refine ⟨⟨i.1 - d / 2, by omega⟩, ?_, hemb_sub (by omega) h2⟩
            rwa [lassoLowerParam_apply_of_bounds η (by omega) h2] at hne
          · exact False.elim (hne (lassoLowerParam_apply_of_ge η (by omega)))
      · rintro ⟨j, hj, rfl⟩
        change lassoLowerParam η ⟨d / 2 + j.1, by omega⟩ ≠ 0; rwa [lassoLowerParam_apply_add]
    rw [hmap, Finset.card_map]
  · rw [EuclideanSpace.lpQuasiNorm_of_ne_zero hp_pos.ne',
      EuclideanSpace.lpQuasiNorm_of_ne_zero hp_pos.ne']; congr 1
    have hsub : (∑ i : Fin d, |lassoLowerParam η i| ^ p) =
        ∑ i ∈ Finset.univ.map (secondHalfEmb d), |lassoLowerParam η i| ^ p := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hzero : lassoLowerParam η i = 0 := by
        by_cases h1 : i.1 < d / 2
        · exact lassoLowerParam_apply_of_lt η h1
        · by_cases h2 : i.1 < 2 * (d / 2)
          · exact False.elim (hi (Finset.mem_map.mpr
              ⟨⟨i.1 - d / 2, by omega⟩, Finset.mem_univ _, hemb_sub (by omega) h2⟩))
          · exact lassoLowerParam_apply_of_ge η (by omega)
      rw [hzero, abs_zero, Real.zero_rpow hp_pos.ne']
    rw [hsub, Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change |lassoLowerParam η ⟨d / 2 + j.1, by omega⟩| ^ p = |η j| ^ p
    rw [lassoLowerParam_apply_add]

/-- Critical regularization threshold $\bar{\lambda} = \sqrt{\frac{\sigma^2}{n} \frac{\alpha}{B}}$
splitting the small-penalty false-positive regime and the large-penalty overshrinkage regime. -/
noncomputable def lassoLowerThresh (n : ℕ) (σ B α : ℝ) : ℝ :=
  Real.sqrt (σ ^ 2 / n * (α / B))

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoLowerThresh`. -/
lemma lassoLowerThresh_def (n : ℕ) (σ B α : ℝ) :
    lassoLowerThresh n σ B α = Real.sqrt (σ ^ 2 / n * (α / B)) := by rfl

/-- Small-regularization false-positive error term
$T_1 = \inf_{0 < \lambda \le \bar{\lambda}} \sum_{i = 0}^{\lfloor d / 2 \rfloor - 1}
(S_{\lambda B / \alpha}(z_i))^2$. -/
noncomputable def lassoTermOne (n d : ℕ) (σ B α : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ lam : Set.Ioc 0 (lassoLowerThresh n σ B α),
    ∑ i : Fin (d / 2),
      (Real.softThreshold (lam.1 * B / α)
        (olsEstimate (lassoLowerDesign n d B α) y ⟨i.1, by omega⟩)) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoTermOne`. -/
lemma lassoTermOne_def (n d : ℕ) (σ B α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lassoTermOne n d σ B α y =
      ⨅ lam : Set.Ioc 0 (lassoLowerThresh n σ B α),
        ∑ i : Fin (d / 2),
          (Real.softThreshold (lam.1 * B / α)
            (olsEstimate (lassoLowerDesign n d B α) y ⟨i.1, by omega⟩)) ^ 2 := by rfl

/-- Large-regularization overshrinkage error term
$T_2(\eta) = \inf_{\lambda \ge \bar{\lambda}} \sum_{i = 0}^{\lfloor d / 2 \rfloor - 1}
(S_{\lambda B}(z_{\lfloor d / 2 \rfloor + i}) - \eta_i)^2$. -/
noncomputable def lassoTermTwo (n d : ℕ) (σ B α : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⨅ lam : Set.Ici (lassoLowerThresh n σ B α),
    ∑ i : Fin (d / 2),
      (Real.softThreshold (lam.1 * B)
        (olsEstimate (lassoLowerDesign n d B α) y ⟨d / 2 + i.1, by omega⟩) - η i) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoTermTwo`. -/
lemma lassoTermTwo_def (n d : ℕ) (σ B α : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (y : EuclideanSpace ℝ (Fin n)) :
    lassoTermTwo n d σ B α η y =
      ⨅ lam : Set.Ici (lassoLowerThresh n σ B α),
        ∑ i : Fin (d / 2),
          (Real.softThreshold (lam.1 * B)
            (olsEstimate (lassoLowerDesign n d B α) y ⟨d / 2 + i.1, by omega⟩) - η i) ^ 2 := by
  rfl

/-- Auxiliary high-SNR noise-exceedance count
$Z = \sum_{i = 0}^{\lfloor d / 2 \rfloor - 1} \mathbf{1}\{|z_i| / \sqrt{\sigma^2 B / (n \alpha)}
\ge 3 / 2\}$. -/
noncomputable def lassoAuxZ (n d : ℕ) (σ B α : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℕ :=
  ∑ i : Fin (d / 2),
    Set.indicator {u : ℝ | 3 / 2 ≤ |u| / Real.sqrt (σ ^ 2 * B / ((n : ℝ) * α))} (1 : ℝ → ℕ)
      (olsEstimate (lassoLowerDesign n d B α) y ⟨i.1, by omega⟩)

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoAuxZ`. -/
lemma lassoAuxZ_def (n d : ℕ) (σ B α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lassoAuxZ n d σ B α y =
      ∑ i : Fin (d / 2),
        Set.indicator {u : ℝ | 3 / 2 ≤ |u| / Real.sqrt (σ ^ 2 * B / ((n : ℝ) * α))} (1 : ℝ → ℕ)
          (olsEstimate (lassoLowerDesign n d B α) y ⟨i.1, by omega⟩) := by rfl

/-- Auxiliary low-SNR sub-mean indicator
$W_i = \mathbf{1}\{z_{\lfloor d / 2 \rfloor + i} \le \eta_i\}$ for $i \in \{0, \dots,
\lfloor d / 2 \rfloor - 1\}$. -/
noncomputable def lassoAuxW (n d : ℕ) (B α : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin (d / 2)) : ℕ :=
  Set.indicator (Set.Iic (η i)) (1 : ℝ → ℕ)
    (olsEstimate (lassoLowerDesign n d B α) y ⟨d / 2 + i.1, by omega⟩)

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoAuxW`. -/
lemma lassoAuxW_def (n d : ℕ) (B α : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin (d / 2)) :
    lassoAuxW n d B α η y i =
      Set.indicator (Set.Iic (η i)) (1 : ℝ → ℕ)
        (olsEstimate (lassoLowerDesign n d B α) y ⟨d / 2 + i.1, by omega⟩) := by rfl

end LowerBoundTerms

/-! ### 3. Gaussian Tail Bounds, Coordinate Independence, and Binomial Anticoncentration -/

section GaussianAndBinomialBounds

/-- Two-sided standard Gaussian exceedance probability
$p = \mathbb{P}_{u \sim \mathsf{N}(0, 1)}(|u| \ge 3 / 2)$. -/
noncomputable def lassoTailProb : ℝ :=
  (gaussianReal 0 1).real {u : ℝ | 3 / 2 ≤ |u|}

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoTailProb`. -/
lemma lassoTailProb_def :
    lassoTailProb = (gaussianReal 0 1).real {u : ℝ | 3 / 2 ≤ |u|} := by rfl

/-- Exact symmetric-CDF identity $p = 2 (1 - \Phi(3 / 2))$ for `lassoTailProb`. -/
lemma lassoTailProb_eq_two_mul_one_sub_cdf :
    lassoTailProb = 2 * (1 - cdf (gaussianReal 0 1) (3 / 2)) := by
  have hset : {u : ℝ | 3 / 2 ≤ |u|} = (Set.Ioo (-3 / 2 : ℝ) (3 / 2))ᶜ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo]
    rw [show -3 / 2 < u ∧ u < 3 / 2 ↔ |u| < 3 / 2 by rw [abs_lt]; ring_nf]; exact not_lt.symm
  rw [lassoTailProb_def, hset, probReal_compl_eq_one_sub measurableSet_Ioo,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by norm_num)
      Subset.rfl Ioo_subset_Icc_self]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
    show (-3 : ℝ) / 2 = -(3 / 2) by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

private lemma komatsu_lower_bound_three_halves :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 8) ≤ lassoTailProb := by
  let g : ℝ → ℝ := fun x ↦ (Real.sqrt (x ^ 2 + 4) - x) / 2
  let F : ℝ → ℝ := fun x ↦ g x * Real.exp (-x ^ 2 / 2)
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let H : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x + c * F x
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let H' : ℝ → ℝ := fun x ↦ c * Real.exp (-x ^ 2 / 2) +
    c * (((x / Real.sqrt (x ^ 2 + 4) - 1) / 2 - x * g x) * Real.exp (-x ^ 2 / 2))
  have hH_deriv : ∀ x : ℝ, HasDerivAt H (H' x) x := fun x ↦ by
    set s : ℝ := Real.sqrt (x ^ 2 + 4); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hsq_d : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 4) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const 4
    have hs_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 4)) (x / s) x := by
      convert HasDerivAt.sqrt hsq_d (by positivity : x ^ 2 + 4 ≠ 0) using 1
      dsimp [s]; field_simp [hs_pos.ne']
    have hg_d : HasDerivAt g ((x / s - 1) / 2) x := (hs_d.sub (hasDerivAt_id x)).div_const 2
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x :=
      by simpa [mul_comm] using (by convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring :
        HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x).exp
    have hF_d : HasDerivAt F (((x / s - 1) / 2 - x * g x) * Real.exp (-x ^ 2 / 2)) x := by
      convert hg_d.mul hexp_d using 1; ring
    have hcdf_d := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
      at hcdf_d
    exact hcdf_d.add (hF_d.const_mul c)
  have hH'_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ H' x := fun x hx ↦ by
    set s : ℝ := Real.sqrt (x ^ 2 + 4); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hpoly : x ^ 3 + 3 * x ≤ (x ^ 2 + 1) * s := by
      have hsq_diff : ((x ^ 2 + 1) * s) ^ 2 - (x ^ 3 + 3 * x) ^ 2 = 4 := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + 4)]; ring
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp (by linarith)
    have hident : 1 + ((x / s - 1) / 2 - x * g x) =
        ((x ^ 2 + 1) * s - (x ^ 3 + 3 * x)) / (2 * s) := by
      have hs2 : s ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
      dsimp only [g]; field_simp [hs_pos.ne']; nlinarith [hs2]
    rw [show H' x = c * Real.exp (-x ^ 2 / 2) * (1 + ((x / s - 1) / 2 - x * g x)) by
      dsimp [H', s]; ring, hident]
    exact mul_nonneg (mul_nonneg hc_nn (Real.exp_pos _).le)
      (div_nonneg (by linarith) (by positivity))
  have hmono : MonotoneOn H (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x ↦ (hH_deriv x).continuousAt).continuousOn
      (fun x _ ↦ (hH_deriv x).hasDerivWithinAt) (fun x hx ↦ hH'_nn x (interior_subset hx))
  have h2inv_lim : Tendsto (fun x : ℝ ↦ 2 * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun x _ ↦
        mul_nonneg (div_nonneg (by linarith [Real.le_sqrt_of_sq_le (show x ^ 2 ≤ x ^ 2 + 4 by
          linarith)]) zero_le_two) (Real.exp_pos _).le)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_) h2inv_lim
    have hconj : (Real.sqrt (x ^ 2 + 4) - x) * (Real.sqrt (x ^ 2 + 4) + x) = 4 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + 4)]
    have hsum_pos : 0 < Real.sqrt (x ^ 2 + 4) + x := by positivity
    have hg_le : g x ≤ 2 * x⁻¹ := by
      dsimp only [g]
      rw [show (Real.sqrt (x ^ 2 + 4) - x) / 2 = 2 / (Real.sqrt (x ^ 2 + 4) + x) by
        field_simp [hsum_pos.ne']; linarith, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity)
        (by linarith [Real.sqrt_nonneg (x ^ 2 + 4)])
    exact (mul_le_mul hg_le (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le
      (by positivity)).trans_eq (mul_one _)
  have hH_le : H (3 / 2) ≤ 1 := ge_of_tendsto (by
    simpa [H] using (tendsto_cdf_atTop (gaussianReal 0 1)).add (hF_lim.const_mul c))
    (eventually_ge_atTop (3 / 2 : ℝ) |>.mono fun x hx ↦
      hmono (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hx)
  have hF_eval : F (3 / 2) = (1 / 2) * Real.exp (-9 / 8) := by
    dsimp only [F, g]
    rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show -(3 / 2 : ℝ) ^ 2 / 2 = -9 / 8 by norm_num]; ring
  dsimp only [H, c] at hH_le; rw [hF_eval] at hH_le
  rw [lassoTailProb_eq_two_mul_one_sub_cdf]; linarith

private lemma mills_upper_bound_three_halves :
    lassoTailProb ≤ (4 / 3 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 8) := by
  let U : ℝ → ℝ := fun x ↦ x⁻¹ * Real.exp (-x ^ 2 / 2)
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let K : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x + c * U x
  let K' : ℝ → ℝ := fun x ↦
    c * Real.exp (-x ^ 2 / 2) + c * ((-(x ^ 2)⁻¹ - 1) * Real.exp (-x ^ 2 / 2))
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hK_deriv : ∀ x : ℝ, 0 < x → HasDerivAt K (K' x) x := fun x hx ↦ by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x :=
      by simpa [mul_comm] using (by convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring :
        HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x).exp
    have hU_d : HasDerivAt U ((-(x ^ 2)⁻¹ - 1) * Real.exp (-x ^ 2 / 2)) x := by
      convert (hasDerivAt_inv hx.ne').mul hexp_d using 1; field_simp [hx.ne']; ring
    have hcdf_d := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
      at hcdf_d
    exact hcdf_d.add (hU_d.const_mul c)
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hanti : AntitoneOn K (Set.Ici (3 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (3 / 2)) ?_
      (fun x hx ↦ (hK_deriv x (by
        have hx' : (3 / 2 : ℝ) ≤ x := interior_subset hx; linarith)).hasDerivWithinAt)
      (fun x _ ↦ ?_)
    · exact hcdf_cont.continuousOn.add ((continuousOn_inv₀.mono fun x hx ↦ by
        have hx' : (3 / 2 : ℝ) ≤ x := hx
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith).mul
          (Continuous.continuousOn (by fun_prop)) |>.const_mul c)
    · rw [show K' x = -(c * (x ^ 2)⁻¹ * Real.exp (-x ^ 2 / 2)) by dsimp [K']; ring]
      exact neg_nonpos.mpr (by positivity)
  have hU_lim : Tendsto U atTop (𝓝 0) :=
    squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun x _ ↦ by dsimp [U]; positivity)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦
        mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))
      tendsto_inv_atTop_zero
  have hone_le : 1 ≤ K (3 / 2) := le_of_tendsto (by
    simpa [K] using (tendsto_cdf_atTop (gaussianReal 0 1)).add (hU_lim.const_mul c))
    (eventually_ge_atTop (3 / 2 : ℝ) |>.mono fun x hx ↦
      hanti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr hx) hx)
  dsimp only [K, U, c] at hone_le
  rw [show -(3 / 2 : ℝ) ^ 2 / 2 = -9 / 8 by norm_num, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
    at hone_le
  rw [lassoTailProb_eq_two_mul_one_sub_cdf]; linarith

/-- Explicit rational enclosure $\frac{3}{25} \le p \le \frac{1}{4}$ for the standard Gaussian
exceedance probability $p = \mathbb{P}_{u \sim \mathsf{N}(0, 1)}(|u| \ge 3 / 2)$. -/
theorem lassoTailProb_mem_Icc : lassoTailProb ∈ Set.Icc (3 / 25) (1 / 4) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨le_trans ?_ komatsu_lower_bound_three_halves, mills_upper_bound_three_halves.trans ?_⟩
  · have hpi : Real.sqrt (2 * Real.pi) ≤ 251 / 100 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
    have hinv_pi : (100 / 251 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hsqrt_pos, inv_div]; exact hpi
    have hexp98_le : Real.exp (9 / 8) ≤ 78 / 25 := by
      have hpow : (Real.exp (9 / 8)) ^ 8 ≤ (78 / 25 : ℝ) ^ 8 := by
        rw [← Real.exp_nat_mul, show (8 : ℕ) * (9 / 8 : ℝ) = (9 : ℕ) * (1 : ℝ) by norm_num,
          Real.exp_nat_mul]
        simpa only [mul_one] using (pow_le_pow_left₀ (Real.exp_pos 1).le
          (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 272 / 100) 9).trans (by norm_num)
      by_contra hgt; push Not at hgt
      linarith [pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 8 ≠ 0)]
    have hexp_ge : (25 / 78 : ℝ) ≤ Real.exp (-9 / 8) := by
      rw [show (-9 / 8 : ℝ) = -(9 / 8) by ring, Real.exp_neg,
        le_inv_comm₀ (by norm_num) (Real.exp_pos _), inv_div]
      exact hexp98_le
    exact (by norm_num : (3 / 25 : ℝ) ≤ (100 / 251) * (25 / 78)).trans
      (mul_le_mul hinv_pi hexp_ge (by norm_num) (inv_nonneg.mpr hsqrt_pos.le))
  · have hpi : (12 / 5 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have hinv_pi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 5 / 12 := by
      rw [inv_le_comm₀ hsqrt_pos (by norm_num), inv_div]; exact hpi
    have hexp_le : Real.exp (-9 / 8) ≤ 2 / 5 := by
      have hge : (5 / 2 : ℝ) ≤ Real.exp (9 / 8) :=
        (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (by norm_num))
      rw [show (-9 / 8 : ℝ) = -(9 / 8) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num), inv_div]
      exact hge
    exact (by gcongr : (4 / 3 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-9 / 8) ≤
      (4 / 3) * (5 / 12) * (2 / 5)).trans (by norm_num)

private lemma cov_olsEstimate_lassoLowerDesign {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    {B α : ℝ} (hB : 0 < B) (hα : 1 ≤ α) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    cov[fun y ↦ olsEstimate (lassoLowerDesign n d B α) y i,
        fun y ↦ olsEstimate (lassoLowerDesign n d B α) y j;
        linearRegMeasure (lassoLowerDesign n d B α) θstar σ] = 0 := by
  set X := lassoLowerDesign n d B α
  have hPos : (Xᵀ * X).PosDef := posDef_gram_lassoLowerDesign hn hdn hB hα
  have hS : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef := by
    rw [inv_gram_lassoLowerDesign hn hdn hB hα, show σ ^ 2 • (Matrix.diagonal fun k : Fin d ↦
        if k.1 < d / 2 then B / ((n : ℝ) * α) else B / (n : ℝ)) =
        Matrix.diagonal fun k : Fin d ↦
          σ ^ 2 * (if k.1 < d / 2 then B / ((n : ℝ) * α) else B / (n : ℝ)) by
      ext a b; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> ring, Matrix.posSemidef_diagonal_iff]
    intro k; split_ifs <;> positivity
  have hcov :
      cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z i, fun z : EuclideanSpace ℝ (Fin d) ↦ z j;
          (linearRegMeasure X θstar σ).map (olsEstimate X)] =
      cov[fun y ↦ olsEstimate X y i, fun y ↦ olsEstimate X y j;
          linearRegMeasure X θstar σ] :=
    covariance_map (by fun_prop) (by fun_prop) (measurable_olsEstimate X).aemeasurable
  rw [← hcov, map_olsEstimate_linearRegMeasure hPos θstar σ,
    covariance_eval_multivariateGaussian hS, inv_gram_lassoLowerDesign hn hdn hB hα,
    Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]

private lemma iIndepFun_olsEstimate_lassoLowerDesign {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    {B α : ℝ} (hB : 0 < B) (hα : 1 ≤ α) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    iIndepFun (fun i : Fin d ↦ fun y ↦ olsEstimate (lassoLowerDesign n d B α) y i)
      (linearRegMeasure (lassoLowerDesign n d B α) θstar σ) := by
  set X := lassoLowerDesign n d B α
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin d → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap.comp (olsCLM X)
  have hG_id : HasGaussianLaw id (linearRegMeasure X θstar σ) := IsGaussian.hasGaussianLaw_id
  have hG : HasGaussianLaw (fun y i ↦ olsEstimate X y i) (linearRegMeasure X θstar σ) := by
    convert hG_id.map L using 1; ext y i; simp [L, olsCLM_apply]
  exact hG.iIndepFun_of_covariance_eq_zero fun _ _ hij ↦
    cov_olsEstimate_lassoLowerDesign hn hdn hB hα θstar σ hij

private lemma indepFun_blocks_olsEstimate_lassoLowerDesign {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    {B α : ℝ} (hB : 0 < B) (hα : 1 ≤ α) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IndepFun
      (fun y (i : Fin (d / 2)) ↦ olsEstimate (lassoLowerDesign n d B α) y ⟨i.1, by omega⟩)
      (fun y (j : Fin (d / 2)) ↦ olsEstimate (lassoLowerDesign n d B α) y ⟨d / 2 + j.1, by omega⟩)
      (linearRegMeasure (lassoLowerDesign n d B α) θstar σ) := by
  set X := lassoLowerDesign n d B α
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin (d / 2) → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin (d / 2) ↦
      (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin d)).comp (olsCLM X)
  let L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin (d / 2) → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin (d / 2) ↦
      (EuclideanSpace.proj (⟨d / 2 + j.1, by omega⟩ : Fin d)).comp (olsCLM X)
  have hG_id : HasGaussianLaw id (linearRegMeasure X θstar σ) := IsGaussian.hasGaussianLaw_id
  have hG : HasGaussianLaw (fun y ↦
      (fun i : Fin (d / 2) ↦ olsEstimate X y ⟨i.1, by omega⟩,
       fun j : Fin (d / 2) ↦ olsEstimate X y ⟨d / 2 + j.1, by omega⟩))
      (linearRegMeasure X θstar σ) := by
    convert hG_id.map (L₁.prod L₂) using 1
    ext y i <;> simp [L₁, L₂, olsCLM_apply]
  refine hG.indepFun_of_covariance_eval fun i j ↦
    cov_olsEstimate_lassoLowerDesign hn hdn hB hα θstar σ fun h ↦ ?_
  have hv : i.1 = d / 2 + j.1 := congrArg Fin.val h; omega

/-- Under `linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ` ($1 \le n$,
$d \le n$, $0 < \sigma$, $0 < B$, $1 \le \alpha$), `lassoAuxZ n d σ B α` follows the binomial law
$\mathrm{Bin}(\lfloor d / 2 \rfloor, p)$ with $p = \mathbb{P}(|\mathsf{N}(0, 1)| \ge 3 / 2)$. -/
theorem hasLaw_lassoAuxZ {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (η : EuclideanSpace ℝ (Fin (d / 2))) :
    HasLaw (lassoAuxZ n d σ B α)
      Bin(d / 2, ⟨lassoTailProb,
        (by norm_num : (0 : ℝ) ≤ 3 / 25).trans lassoTailProb_mem_Icc.1,
        lassoTailProb_mem_Icc.2.trans (by norm_num)⟩)
      (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ) := by
  set X := lassoLowerDesign n d B α; set θstar := lassoLowerParam η
  set P := linearRegMeasure X θstar σ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hα_pos : 0 < α := by linarith
  have hPos : (Xᵀ * X).PosDef := posDef_gram_lassoLowerDesign hn hdn hB hα
  set v₁ : ℝ := σ ^ 2 * B / ((n : ℝ) * α)
  have hv₁_pos : 0 < v₁ := by dsimp [v₁]; positivity
  let v₁NN : ℝ≥0 := ⟨v₁, hv₁_pos.le⟩
  set s₁ : ℝ := Real.sqrt v₁; have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hv₁_pos
  let E : Set ℝ := {u : ℝ | 3 / 2 ≤ |u| / s₁}
  have hE_meas : MeasurableSet E :=
    measurableSet_Ici.preimage ((continuous_abs.div_const s₁).measurable)
  let Z_coord : Fin (d / 2) → EuclideanSpace ℝ (Fin n) → ℕ :=
    fun i y ↦ Set.indicator E (1 : ℝ → ℕ) (olsEstimate X y ⟨i.1, by omega⟩)
  have hindep_Z : iIndepFun Z_coord P :=
    ((iIndepFun_olsEstimate_lassoLowerDesign hn hdn hB hα θstar σ).precomp
      (firstHalfEmb (Nat.div_le_self d 2)).injective).comp
      (fun _ ↦ Set.indicator E (1 : ℝ → ℕ)) (fun _ ↦ measurable_const.indicator hE_meas)
  let qUnit : unitInterval :=
    ⟨lassoTailProb, (by norm_num : (0 : ℝ) ≤ 3 / 25).trans lassoTailProb_mem_Icc.1,
      lassoTailProb_mem_Icc.2.trans (by norm_num)⟩
  have hlaw_coord : ∀ i : Fin (d / 2), HasLaw (Z_coord i) Ber(1, 0, qUnit) P := fun i ↦ by
    let i' : Fin d := ⟨i.1, by omega⟩
    have hmeas_i : Measurable (fun y ↦ olsEstimate X y i') :=
      ((continuous_apply i').comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_olsEstimate X))).measurable
    have hmap_i := map_olsEstimate_apply_linearRegMeasure hPos θstar σ i'
    have hinv_i : (Xᵀ * X)⁻¹ i' i' = B / ((n : ℝ) * α) := by
      rw [inv_gram_lassoLowerDesign hn hdn hB hα, Matrix.diagonal_apply_eq]; simp [i', i.2]
    have hv_eq : (⟨σ ^ 2 * (Xᵀ * X)⁻¹ i' i',
        mul_nonneg (sq_nonneg σ) (Matrix.posDef_inv_iff.mpr hPos).posSemidef.diag_nonneg⟩ :
          ℝ≥0) = v₁NN := by ext; simp [hinv_i, v₁NN, v₁, mul_div_assoc]
    rw [lassoLowerParam_apply_of_lt η i.2, hv_eq] at hmap_i
    have hscale : (gaussianReal 0 v₁NN).map (fun u : ℝ ↦ s₁⁻¹ * u) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul]; congr 1; · simp
      · ext; change (s₁⁻¹) ^ 2 * (v₁NN : ℝ) = 1
        rw [inv_pow, Real.sq_sqrt hv₁_pos.le]; exact inv_mul_cancel₀ hv₁_pos.ne'
    have hpre : (fun u : ℝ ↦ s₁⁻¹ * u) ⁻¹' {w : ℝ | 3 / 2 ≤ |w|} = E := by
      ext u; simp [E, abs_mul, abs_inv, abs_of_pos hs₁_pos, div_eq_inv_mul]
    have hmeas_abs : MeasurableSet {w : ℝ | 3 / 2 ≤ |w|} :=
      measurableSet_Ici.preimage continuous_abs.measurable
    have hprob_eq : P.real ((fun y ↦ olsEstimate X y i') ⁻¹' E) = lassoTailProb := by
      rw [← map_measureReal_apply hmeas_i hE_meas, hmap_i, lassoTailProb_def, ← hscale,
        map_measureReal_apply (by fun_prop) hmeas_abs, hpre]
    have hber := hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℕ)
      (s := (fun y ↦ olsEstimate X y i') ⁻¹' E) (hE_meas.preimage hmeas_i).nullMeasurableSet
    have hfun : ((fun y ↦ olsEstimate X y i') ⁻¹' E).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℕ) = Z_coord i := by
      ext y; change ((fun y ↦ olsEstimate X y i') ⁻¹' E).indicator (fun _ ↦ 1) y =
        E.indicator (fun _ ↦ 1) (olsEstimate X y i')
      by_cases hy : olsEstimate X y i' ∈ E
      · rw [Set.indicator_of_mem (show y ∈ (fun y ↦ olsEstimate X y i') ⁻¹' E from hy),
          Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show y ∉ (fun y ↦ olsEstimate X y i') ⁻¹' E from hy),
          Set.indicator_of_notMem hy]
    rw [hfun] at hber
    have hunit : (⟨P.real ((fun y ↦ olsEstimate X y i') ⁻¹' E),
        by simp⟩ : unitInterval) = qUnit := Subtype.ext hprob_eq
    rwa [hunit] at hber
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep_Z hlaw_coord
  rw [Fintype.card_fin] at hsum
  convert hsum using 1; ext y; simp only [lassoAuxZ_def, Z_coord, E, s₁, v₁, X]

/-- Under `linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ` ($1 \le n$,
$d \le n$, $0 < \sigma$, $0 < B$, $1 \le \alpha$), each sub-mean indicator
`lassoAuxW n d B α η · i` follows the symmetric Bernoulli law $\mathrm{Ber}(1 / 2)$. -/
theorem hasLaw_lassoAuxW {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (i : Fin (d / 2)) :
    HasLaw (fun y ↦ lassoAuxW n d B α η y i) Ber(1, 0, ⟨1 / 2, by norm_num⟩)
      (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ) := by
  set X := lassoLowerDesign n d B α; set θstar := lassoLowerParam η
  set P := linearRegMeasure X θstar σ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPos : (Xᵀ * X).PosDef := posDef_gram_lassoLowerDesign hn hdn hB hα
  let j' : Fin d := ⟨d / 2 + i.1, by omega⟩
  have hmeas_j : Measurable (fun y ↦ olsEstimate X y j') :=
    ((continuous_apply j').comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_olsEstimate X))).measurable
  have hmap_j := map_olsEstimate_apply_linearRegMeasure hPos θstar σ j'
  have hinv_j : (Xᵀ * X)⁻¹ j' j' = B / (n : ℝ) := by
    rw [inv_gram_lassoLowerDesign hn hdn hB hα, Matrix.diagonal_apply_eq]
    simp [show ¬ j'.1 < d / 2 by dsimp [j']; omega]
  let v₂ : ℝ≥0 := ⟨σ ^ 2 * (B / (n : ℝ)), by positivity⟩
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
    have hpos : (0 : ℝ) < σ ^ 2 * (B / (n : ℝ)) := by positivity
    have hz : (v₂ : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    exact hpos.ne' hz
  have hv_eq : (⟨σ ^ 2 * (Xᵀ * X)⁻¹ j' j',
      mul_nonneg (sq_nonneg σ) (Matrix.posDef_inv_iff.mpr hPos).posSemidef.diag_nonneg⟩ : ℝ≥0) =
      v₂ := by ext; simp [hinv_j, v₂]
  rw [show θstar j' = η i from lassoLowerParam_apply_add η i, hv_eq] at hmap_j
  have hprob_eq : P.real ((fun y ↦ olsEstimate X y j') ⁻¹' Set.Iic (η i)) = 1 / 2 := by
    rw [← map_measureReal_apply hmeas_j measurableSet_Iic, hmap_j, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self (η i) hv₂_ne]
  have hber := hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℕ)
    (s := (fun y ↦ olsEstimate X y j') ⁻¹' Set.Iic (η i))
    (measurableSet_Iic.preimage hmeas_j).nullMeasurableSet
  have hfun : ((fun y ↦ olsEstimate X y j') ⁻¹' Set.Iic (η i)).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℕ) = fun y ↦ lassoAuxW n d B α η y i := by
    ext y; change ((fun y ↦ olsEstimate X y j') ⁻¹' Set.Iic (η i)).indicator (fun _ ↦ 1) y =
      (Set.Iic (η i)).indicator (fun _ ↦ 1) (olsEstimate X y j')
    by_cases hy : olsEstimate X y j' ∈ Set.Iic (η i)
    · rw [Set.indicator_of_mem (show y ∈ (fun y ↦ olsEstimate X y j') ⁻¹' Set.Iic (η i) from hy),
        Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem
          (show y ∉ (fun y ↦ olsEstimate X y j') ⁻¹' Set.Iic (η i) from hy),
        Set.indicator_of_notMem hy]
  rw [hfun] at hber
  have hunit : (⟨P.real ((fun y ↦ olsEstimate X y j') ⁻¹' Set.Iic (η i)),
      by simp⟩ : unitInterval) = ⟨1 / 2, by norm_num⟩ := Subtype.ext hprob_eq
  rwa [hunit] at hber

private lemma hasLaw_sum_lassoAuxW_subset {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (S : Finset (Fin (d / 2))) :
    HasLaw (fun y ↦ ∑ i ∈ S, lassoAuxW n d B α η y i)
      Bin(S.card, ⟨1 / 2, by norm_num⟩)
      (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ) := by
  let emb : S ↪ Fin d := ⟨fun i ↦ ⟨d / 2 + i.1.1, by omega⟩, fun _ _ heq ↦ by
    apply Subtype.ext; apply Fin.ext
    have hv : _ = _ := congrArg Fin.val heq; dsimp at hv; omega⟩
  have hindep_W : iIndepFun (fun i : S ↦ fun y ↦ lassoAuxW n d B α η y i.1)
      (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ) :=
    ((iIndepFun_olsEstimate_lassoLowerDesign hn hdn hB hα (lassoLowerParam η) σ).precomp
      emb.injective).comp (fun i ↦ Set.indicator (Set.Iic (η i.1)) (1 : ℝ → ℕ))
      (fun _ ↦ measurable_const.indicator measurableSet_Iic)
  have hlaw := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep_W
    (fun i : S ↦ hasLaw_lassoAuxW hn hdn hσ hB hα η i.1)
  rwa [Fintype.card_coe, show (fun y ↦ ∑ i : S, lassoAuxW n d B α η y i.1) =
    fun y ↦ ∑ i ∈ S, lassoAuxW n d B α η y i by
      ext y; exact Finset.sum_coe_sort S (fun i ↦ lassoAuxW n d B α η y i)] at hlaw

/-- Mutual independence of the high-SNR exceedance count `lassoAuxZ` and any low-SNR subset sum
of `lassoAuxW` under `linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ`. -/
lemma indepFun_lassoAuxZ_sum_lassoAuxW {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    {B α : ℝ} (hB : 0 < B) (hα : 1 ≤ α) (σ : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (S : Finset (Fin (d / 2))) :
    IndepFun (lassoAuxZ n d σ B α) (fun y ↦ ∑ i ∈ S, lassoAuxW n d B α η y i)
      (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ) := by
  let s₁ : ℝ := Real.sqrt (σ ^ 2 * B / ((n : ℝ) * α))
  let fZ : (Fin (d / 2) → ℝ) → ℕ := fun u ↦
    ∑ i : Fin (d / 2), Set.indicator {t : ℝ | 3 / 2 ≤ |t| / s₁} (1 : ℝ → ℕ) (u i)
  let fW : (Fin (d / 2) → ℝ) → ℕ := fun v ↦
    ∑ i ∈ S, Set.indicator (Set.Iic (η i)) (1 : ℝ → ℕ) (v i)
  have hfZ : Measurable fZ := Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.indicator
      (measurableSet_Ici.preimage (continuous_abs.div_const s₁).measurable)).comp
      (measurable_pi_apply i)
  have hfW : Measurable fW := Finset.measurable_sum S fun i _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)
  have hcomp :=
    (indepFun_blocks_olsEstimate_lassoLowerDesign hn hdn hB hα (lassoLowerParam η) σ).comp hfZ hfW
  convert hcomp using 1
  · ext y; simp [lassoAuxZ_def, fZ, s₁]
  · ext y; simp [lassoAuxW_def, fW]

/-- Minimum prefix sub-mean exceedance probability
$c_1 = \min_{1 \le \ell \le \lfloor d / 2 \rfloor} \mathbb{P}(\overline{W_\ell} \ge 1 / 2)$
under `linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ`. -/
noncomputable def lassoConstC1 (n d : ℕ) (σ B α : ℝ)
    (η : EuclideanSpace ℝ (Fin (d / 2))) : ℝ :=
  ⨅ ℓ : Finset.Icc 1 (d / 2),
    (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ).real
      {y | (ℓ.1 : ℝ) / 2 ≤ ∑ i : Fin (d / 2) with i.1 < ℓ.1, (lassoAuxW n d B α η y i : ℝ)}

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoConstC1`. -/
lemma lassoConstC1_def (n d : ℕ) (σ B α : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2))) :
    lassoConstC1 n d σ B α η =
      ⨅ ℓ : Finset.Icc 1 (d / 2),
        (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ).real
          {y | (ℓ.1 : ℝ) / 2 ≤
            ∑ i : Fin (d / 2) with i.1 < ℓ.1, (lassoAuxW n d B α η y i : ℝ)} := by rfl

/-- First-block binomial mean-exceedance probability
$c_2 = \mathbb{P}(Z \ge \lfloor d / 2 \rfloor p)$ under
`linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ`. -/
noncomputable def lassoConstC2 (n d : ℕ) (σ B α : ℝ)
    (η : EuclideanSpace ℝ (Fin (d / 2))) : ℝ :=
  (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ).real
    {y | ((d / 2 : ℕ) : ℝ) * lassoTailProb ≤ (lassoAuxZ n d σ B α y : ℝ)}

/-- Definitional unfolding of `Papers.«arxiv-2402.00382».lassoConstC2`. -/
lemma lassoConstC2_def (n d : ℕ) (σ B α : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2))) :
    lassoConstC2 n d σ B α η =
      (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ).real
        {y | ((d / 2 : ℕ) : ℝ) * lassoTailProb ≤ (lassoAuxZ n d σ B α y : ℝ)} := by rfl

/-- Symmetric binomial median bound $1 / 2 \le c_1$ for $2 \le d \le n$, $0 < \sigma$, $0 < B$,
and $1 \le \alpha$. -/
theorem one_half_le_lassoConstC1 {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (η : EuclideanSpace ℝ (Fin (d / 2))) :
    (1 / 2 : ℝ) ≤ lassoConstC1 n d σ B α η := by
  have _ : Nonempty (Finset.Icc 1 (d / 2)) := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  rw [lassoConstC1_def]; refine le_ciInf fun ℓ ↦ ?_
  let S : Finset (Fin (d / 2)) := Finset.univ.filter (fun i : Fin (d / 2) ↦ i.1 < ℓ.1)
  have hlaw := hasLaw_sum_lassoAuxW_subset (by omega) hdn hσ hB hα η S
  rw [card_filter_lt_eq (Finset.mem_Icc.mp ℓ.2).2] at hlaw
  have hme := hlaw.measureReal_eq (p := fun k : ℕ ↦ (ℓ.1 : ℝ) / 2 ≤ (k : ℝ)) .of_discrete
  simp only [Nat.cast_sum] at hme
  change (1 / 2 : ℝ) ≤ (linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ).real
    {y | (ℓ.1 : ℝ) / 2 ≤ ∑ i ∈ S, (lassoAuxW n d B α η y i : ℝ)}
  rw [hme]; exact one_half_le_binomial_real_half_ge_half ℓ.1

/-- Greenberg–Mohri binomial anticoncentration bound $p \le c_2$ for $2 \le d \le n$,
$0 < \sigma$, $0 < B$, and $1 \le \alpha$. -/
theorem lassoTailProb_le_lassoConstC2 {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (η : EuclideanSpace ℝ (Fin (d / 2))) :
    lassoTailProb ≤ lassoConstC2 n d σ B α η := by
  have hk : 1 ≤ d / 2 := by omega
  have hlaw := hasLaw_lassoAuxZ (by omega) hdn hσ hB hα η
  rw [lassoConstC2_def, hlaw.measureReal_eq
    (p := fun m : ℕ ↦ ((d / 2 : ℕ) : ℝ) * lassoTailProb ≤ (m : ℝ)) .of_discrete]
  exact le_binomial_real_ge_mean_of_le_one_fourth hk
    (show (⟨lassoTailProb, (by norm_num : (0 : ℝ) ≤ 3 / 25).trans lassoTailProb_mem_Icc.1,
      lassoTailProb_mem_Icc.2.trans (by norm_num)⟩ : unitInterval).1 ≤ 1 / 4 from
      lassoTailProb_mem_Icc.2)

/-- Quantitative constant lower bound $\frac{9}{20000} \le \frac{c_1 c_2 p}{16}$ for
$2 \le d \le n$, $0 < \sigma$, $0 < B$, and $1 \le \alpha$. -/
theorem lasso_lower_constant_ge {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (η : EuclideanSpace ℝ (Fin (d / 2))) :
    (9 / 20000 : ℝ) ≤ lassoConstC1 n d σ B α η * lassoConstC2 n d σ B α η * lassoTailProb / 16 := by
  have hc1 := one_half_le_lassoConstC1 hd hdn hσ hB hα η
  have hc2 := lassoTailProb_le_lassoConstC2 hd hdn hσ hB hα η
  have hp := lassoTailProb_mem_Icc.1
  have hprod1 : (1 / 2 : ℝ) * (3 / 25) ≤ lassoConstC1 n d σ B α η * lassoConstC2 n d σ B α η :=
    mul_le_mul hc1 (hp.trans hc2) (by norm_num) (by linarith)
  linarith [mul_le_mul hprod1 hp (by norm_num) (by linarith)]

end GaussianAndBinomialBounds

end Papers.arxiv_2402_00382

