module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Weingarten, Zohar Yakhini, Moshe
   Butman, Ran Gilad-Bachrach, "Tighter Bounds on the Information Bottleneck with Application to
   Deep Learning", arXiv:2402.07639 (v1), https://arxiv.org/abs/2402.07639. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2402_07639.VariationalBounds

import Mathlib.Tactic

/-!
# Empirical VUB Estimator, Diagonal Gaussian KL, and Non-Vacuity Benchmark

Monte Carlo / empirical finite-sample VUB objective $\hat{L}_{\mathrm{VUB}}$ (`eq:l_vub_empirical`),
unconditional and strict empirical tightness $\hat{L}_{\mathrm{VUB}} \le \hat{L}_{\mathrm{VIB}}$,
Jensen upper-bound relation $L_{\mathrm{IB}}(\hat{P}_S) \le L_{\mathrm{VUB}}(\hat{P}_S) \le
\hat{L}_{\mathrm{VUB}}$, closed-form diagonal Gaussian KL divergence against $\mathcal{N}(0, I)$,
and a concrete correlated binary benchmark witness satisfying
$L_{\mathrm{IB}} < L_{\mathrm{VUB}} < L_{\mathrm{VIB}}$.

## Main declarations

- `Papers.«arxiv-2402.07639».empiricalJointPMF`,
  `Papers.«arxiv-2402.07639».empiricalLabelPMF`,
  `Papers.«arxiv-2402.07639».sampleDecoderEntropy`,
  `Papers.«arxiv-2402.07639».empiricalVIB`,
  `Papers.«arxiv-2402.07639».empiricalVUB`.
- `Papers.«arxiv-2402.07639».empiricalVUB_le_empiricalVIB`,
  `Papers.«arxiv-2402.07639».empiricalVUB_lt_empiricalVIB`,
  `Papers.«arxiv-2402.07639».empiricalVIB_eq_vibObjective_empiricalJointPMF`,
  `Papers.«arxiv-2402.07639».vubObjective_empiricalJointPMF_le_empiricalVUB`,
  `Papers.«arxiv-2402.07639».ibObjective_empiricalJointPMF_le_empiricalVUB`.
- `Papers.«arxiv-2402.07639».diagGaussianPriorKL`,
  `Papers.«arxiv-2402.07639».diagGaussianPriorKL_eq_sum`,
  `Papers.«arxiv-2402.07639».diagGaussianPriorKL_nonneg`.
- `Papers.«arxiv-2402.07639».exists_nondegenerate_vub_strict_sandwich`.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2402.07639v1`):
- Section 3.3, equation `eq:l_vub_empirical` (`arxiv_version.tex:489-494`): `empiricalJointPMF`,
  `empiricalLabelPMF`, `empiricalVIB`, `empiricalVUB`,
  `empiricalVIB_eq_vibObjective_empiricalJointPMF`,
  `vubObjective_empiricalJointPMF_le_empiricalVUB`,
  `ibObjective_empiricalJointPMF_le_empiricalVUB`.
- Section 3.3 (`arxiv_version.tex:496-500`): `diagGaussianPriorKL`,
  `diagGaussianPriorKL_eq_sum`, `diagGaussianPriorKL_nonneg`.
- Section 3.4 (`arxiv_version.tex:511`): `empiricalVUB_le_empiricalVIB`,
  `empiricalVUB_lt_empiricalVIB`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2402_07639

section EmpiricalDefinitions

variable {X Y Z : Type*}

/-- Empirical joint probability mass function $\hat{P}_S$ induced by a nonempty dataset
$S = \{(x_0, y_0), \dots, (x_{N-1}, y_{N-1})\}$. -/
def empiricalJointPMF {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y) : PMF (X × Y) :=
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  (PMF.uniformFintype (Fin N)).map S

/-- Definitional unfolding of `empiricalJointPMF`. -/
lemma empiricalJointPMF_def {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y) :
    empiricalJointPMF hN S =
      have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
      (PMF.uniformFintype (Fin N)).map S := rfl

/-- Empirical target label distribution $\hat{Y}$ induced by the second coordinates of `S`. -/
def empiricalLabelPMF {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y) : PMF Y :=
  ibTargetY (empiricalJointPMF hN S)

/-- Definitional unfolding of `empiricalLabelPMF`. -/
lemma empiricalLabelPMF_def {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y) :
    empiricalLabelPMF hN S = ibTargetY (empiricalJointPMF hN S) := rfl

/-- Sample-averaged decoder conditional entropy $\sum_{z} e(z \mid x_n) H(c(\cdot \mid z))$
at sample point $x_n$. -/
def sampleDecoderEntropy [Fintype Y] [Fintype Z] (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (x : X) : ℝ :=
  ∑ z : Z, (e x z).toReal * pmfShannonEntropyReal (c z)

/-- Definitional unfolding of `sampleDecoderEntropy`. -/
lemma sampleDecoderEntropy_def [Fintype Y] [Fintype Z] (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (x : X) :
    sampleDecoderEntropy e c x = ∑ z : Z, (e x z).toReal * pmfShannonEntropyReal (c z) := rfl

/-- `sampleDecoderEntropy` is always nonnegative. -/
theorem sampleDecoderEntropy_nonneg [Fintype Y] [Fintype Z] (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (x : X) :
    0 ≤ sampleDecoderEntropy e c x := by
  rw [sampleDecoderEntropy_def]
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg (c z))

/-- Empirical VIB objective $\hat{L}_{\mathrm{VIB}}(\beta)$ over a dataset $S$ of size $N > 0$. -/
def empiricalVIB [Fintype Z] (β : ℝ) {N : ℕ} (S : Fin N → X × Y) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N,
    (β * discreteKLDiv (fun z ↦ (e (S n).1 z).toReal) (fun z ↦ (r z).toReal) -
      ∑ z : Z, (e (S n).1 z).toReal * Real.log (c z (S n).2).toReal)

/-- Definitional unfolding of `empiricalVIB`. -/
lemma empiricalVIB_def [Fintype Z] (β : ℝ) {N : ℕ} (S : Fin N → X × Y) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) :
    empiricalVIB β S e c r =
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        (β * discreteKLDiv (fun z ↦ (e (S n).1 z).toReal) (fun z ↦ (r z).toReal) -
          ∑ z : Z, (e (S n).1 z).toReal * Real.log (c z (S n).2).toReal) := rfl

/-- Empirical VUB objective $\hat{L}_{\mathrm{VUB}}(\beta)$ (`eq:l_vub_empirical`,
`arxiv_version.tex:489-494`) over a dataset $S$ of size $N > 0$. -/
def empiricalVUB [Fintype Y] [Fintype Z] (β : ℝ) {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y)
    (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N,
    (β * discreteKLDiv (fun z ↦ (e (S n).1 z).toReal) (fun z ↦ (r z).toReal) -
      ∑ z : Z, (e (S n).1 z).toReal * Real.log (c z (S n).2).toReal -
      min (pmfShannonEntropyReal (empiricalLabelPMF hN S)) (sampleDecoderEntropy e c (S n).1))

/-- Definitional unfolding of `empiricalVUB`. -/
lemma empiricalVUB_def [Fintype Y] [Fintype Z] (β : ℝ) {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y)
    (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z) :
    empiricalVUB β hN S e c r =
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        (β * discreteKLDiv (fun z ↦ (e (S n).1 z).toReal) (fun z ↦ (r z).toReal) -
          ∑ z : Z, (e (S n).1 z).toReal * Real.log (c z (S n).2).toReal -
          min (pmfShannonEntropyReal (empiricalLabelPMF hN S))
            (sampleDecoderEntropy e c (S n).1)) := rfl

end EmpiricalDefinitions

section EmpiricalTheorems

variable {X Y Z : Type*}

/-- **Unconditional empirical tightness (Section 3.4, `arxiv_version.tex:511`)**: for every
nonempty dataset $S$ (including single-class datasets where $H(\hat{Y}) = 0$),
$\hat{L}_{\mathrm{VUB}} \le \hat{L}_{\mathrm{VIB}}$. -/
theorem empiricalVUB_le_empiricalVIB [Fintype Y] [Fintype Z] (β : ℝ) {N : ℕ} (hN : 0 < N)
    (S : Fin N → X × Y) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z) :
    empiricalVUB β hN S e c r ≤ empiricalVIB β S e c r := by
  rw [empiricalVUB_def, empiricalVIB_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hmin : 0 ≤ min (pmfShannonEntropyReal (empiricalLabelPMF hN S))
      (sampleDecoderEntropy e c (S n).1) :=
    le_min (pmfShannonEntropyReal_nonneg _) (sampleDecoderEntropy_nonneg e c (S n).1)
  linarith

/-- **Strict empirical tightness (Section 3.4, `arxiv_version.tex:511`)**: whenever
$H(\hat{Y}) > 0$ and at least one sample has positive decoder conditional entropy,
$\hat{L}_{\mathrm{VUB}} < \hat{L}_{\mathrm{VIB}}$. -/
theorem empiricalVUB_lt_empiricalVIB [Fintype Y] [Fintype Z] (β : ℝ) {N : ℕ} (hN : 0 < N)
    (S : Fin N → X × Y) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z)
    (hY : 0 < pmfShannonEntropyReal (empiricalLabelPMF hN S))
    (hC : ∃ n : Fin N, 0 < sampleDecoderEntropy e c (S n).1) :
    empiricalVUB β hN S e c r < empiricalVIB β S e c r := by
  rw [empiricalVUB_def, empiricalVIB_def]
  have hN_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  refine mul_lt_mul_of_pos_left ?_ hN_pos
  obtain ⟨n₀, hn₀⟩ := hC
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨n₀, Finset.mem_univ n₀, ?_⟩
  · have hmin : 0 ≤ min (pmfShannonEntropyReal (empiricalLabelPMF hN S))
        (sampleDecoderEntropy e c (S n).1) :=
      le_min (pmfShannonEntropyReal_nonneg _) (sampleDecoderEntropy_nonneg e c (S n).1)
    linarith
  · have hmin : 0 < min (pmfShannonEntropyReal (empiricalLabelPMF hN S))
        (sampleDecoderEntropy e c (S n₀).1) := lt_min hY hn₀
    linarith

private lemma toReal_empiricalJointPMF_apply [DecidableEq X] [DecidableEq Y] {N : ℕ} (hN : 0 < N)
    (S : Fin N → X × Y) (xy : X × Y) :
    (empiricalJointPMF hN S xy).toReal =
      (N : ℝ)⁻¹ * ∑ n : Fin N, if xy = S n then (1 : ℝ) else 0 := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [empiricalJointPMF_def, PMF.map_apply,
    tsum_eq_sum (s := Finset.univ) fun n hn ↦ absurd (Finset.mem_univ n) hn,
    ENNReal.toReal_sum (fun n _ ↦ by split_ifs <;> simp [hN.ne'])]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : xy = S n <;> simp [h]

private lemma toReal_ibSourceX_empiricalJointPMF [DecidableEq X] [Finite Y]
    {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y) (x : X) :
    (ibSourceX (empiricalJointPMF hN S) x).toReal =
      (N : ℝ)⁻¹ * ∑ n : Fin N, if x = (S n).1 then (1 : ℝ) else 0 := by
  have _ : Fintype Y := Fintype.ofFinite Y
  classical
  rw [ibSourceX_apply,
    ENNReal.toReal_sum (fun y _ ↦ (empiricalJointPMF hN S).apply_ne_top (x, y))]
  simp_rw [toReal_empiricalJointPMF_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hx : x = (S n).1
  · subst hx
    rw [Finset.sum_eq_single (S n).2]
    · simp
    · intro y _ hy
      have hne : ((S n).1, y) ≠ S n := fun h ↦ hy (congrArg Prod.snd h)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : (x, y) ≠ S n := fun h ↦ hx (congrArg Prod.fst h)
    simp [hne]

/-- Exact identity between `empiricalVIB` and population `vibObjective` evaluated at the
empirical joint law `empiricalJointPMF hN S`. -/
theorem empiricalVIB_eq_vibObjective_empiricalJointPMF [Fintype X] [Fintype Y] [Fintype Z]
    (β : ℝ) {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) :
    empiricalVIB β S e c r = vibObjective β (empiricalJointPMF hN S) e c r := by
  classical
  rw [empiricalVIB_def, vibObjective_def, priorKLExpectation_def, decoderCrossEntropy_def]
  simp_rw [toReal_ibSourceX_empiricalJointPMF, toReal_empiricalJointPMF_apply]
  have hkl :
      (N : ℝ)⁻¹ * ∑ n : Fin N,
          β * discreteKLDiv (fun z ↦ (e (S n).1 z).toReal) (fun z ↦ (r z).toReal) =
        β * ∑ x : X, ((N : ℝ)⁻¹ * ∑ n : Fin N, if x = (S n).1 then (1 : ℝ) else 0) *
          discreteKLDiv (fun z ↦ (e x z).toReal) (fun z ↦ (r z).toReal) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_eq_single (S n).1]
    · simp only [↓reduceIte, mul_one]
      ring
    · intro x _ hx
      simp [hx]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hce :
      (N : ℝ)⁻¹ * ∑ n : Fin N,
          -(∑ z : Z, (e (S n).1 z).toReal * Real.log (c z (S n).2).toReal) =
        -∑ x : X, ∑ y : Y, ∑ z : Z,
          ((N : ℝ)⁻¹ * ∑ n : Fin N, if (x, y) = S n then (1 : ℝ) else 0) *
            (e x z).toReal * Real.log (c z y).toReal := by
    conv_lhs => rw [Finset.sum_neg_distrib, mul_neg]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => arg 2; intro x; arg 2; intro y; rw [Finset.sum_comm]
    conv_rhs => arg 2; intro x; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    conv_rhs => arg 2; intro x; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Fintype.sum_prod_type (f := fun xy : X × Y ↦
      ((N : ℝ)⁻¹ * if xy = S n then (1 : ℝ) else 0) *
        (e xy.1 z).toReal * Real.log (c z xy.2).toReal), Finset.sum_eq_single (S n)]
    · simp only [↓reduceIte, mul_one]
      ring
    · intro xy _ hxy
      simp [hxy]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, mul_add]
  rw [hkl, hce]

/-- **Jensen bridge (`eq:l_vub_empirical` vs `eq:l_vub`)**: because $t \mapsto \min(H(\hat{Y}), t)$
is concave, the sample-averaged empirical VUB objective upper-bounds the population VUB objective
at the empirical distribution: $L_{\mathrm{VUB}}(\beta, \hat{P}_S) \le
\hat{L}_{\mathrm{VUB}}(\beta, S)$. -/
theorem vubObjective_empiricalJointPMF_le_empiricalVUB [Fintype X] [Fintype Y] [Fintype Z]
    (β : ℝ) {N : ℕ} (hN : 0 < N) (S : Fin N → X × Y) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) :
    vubObjective β (empiricalJointPMF hN S) e c r ≤ empiricalVUB β hN S e c r := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [vubObjective_def, ← empiricalVIB_eq_vibObjective_empiricalJointPMF, empiricalVUB_def,
    empiricalVIB_def, ← empiricalLabelPMF_def]
  have hmin :
      (N : ℝ)⁻¹ * ∑ n : Fin N,
          min (pmfShannonEntropyReal (empiricalLabelPMF hN S))
            (sampleDecoderEntropy e c (S n).1) ≤
        min (pmfShannonEntropyReal (empiricalLabelPMF hN S))
          (decoderCondEntropy (empiricalJointPMF hN S) e c) := by
    refine le_min ?_ ?_
    · calc
        (N : ℝ)⁻¹ * ∑ n : Fin N,
            min (pmfShannonEntropyReal (empiricalLabelPMF hN S))
              (sampleDecoderEntropy e c (S n).1)
          ≤ (N : ℝ)⁻¹ * ∑ _n : Fin N, pmfShannonEntropyReal (empiricalLabelPMF hN S) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ min_le_left _ _)
              (inv_nonneg.mpr hN_pos.le)
        _ = pmfShannonEntropyReal (empiricalLabelPMF hN S) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    · have havg :
          decoderCondEntropy (empiricalJointPMF hN S) e c =
            (N : ℝ)⁻¹ * ∑ n : Fin N, sampleDecoderEntropy e c (S n).1 := by
        rw [decoderCondEntropy_def]
        simp_rw [toReal_ibSourceX_empiricalJointPMF, mul_assoc, ← Finset.mul_sum,
          ← sampleDecoderEntropy_def]
        simp_rw [Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_eq_single (S n).1]
        · simp
        · intro x _ hx
          simp [hx]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [havg]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ min_le_right _ _)
        (inv_nonneg.mpr hN_pos.le)
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, mul_add, Finset.sum_neg_distrib, mul_neg]
  linarith

/-- **Empirical VUB upper-bounds empirical IB (`eq:l_vub_empirical`, `arxiv_version.tex:489-494`)**:
for every $\beta \ge 0$ and nonempty dataset $S$,
$L_{\mathrm{IB}}(\beta, \hat{P}_S, e) \le \hat{L}_{\mathrm{VUB}}(\beta, S, e, c, r) \le
\hat{L}_{\mathrm{VIB}}(\beta, S, e, c, r)$. -/
theorem ibObjective_empiricalJointPMF_le_empiricalVUB [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (S : Fin N → X × Y) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z)
    (hsuppR : (ibMarginalZ (empiricalJointPMF hN S) e).support ⊆ r.support)
    (hsuppC : ∀ (x : X) (y : Y) (z : Z),
      empiricalJointPMF hN S (x, y) ≠ 0 → e x z ≠ 0 → c z y ≠ 0) :
    ibObjective β (empiricalJointPMF hN S) e ≤ empiricalVUB β hN S e c r :=
  (ibObjective_le_vubObjective hβ (empiricalJointPMF hN S) e c r hsuppR hsuppC).trans
    (vubObjective_empiricalJointPMF_le_empiricalVUB β hN S e c r)

end EmpiricalTheorems

section GaussianSpecialization

/-- Real-valued KL divergence $D_{\mathrm{KL}}(\mathcal{N}(\mu, \mathrm{diag}(v)) \Vert
\mathcal{N}(0, I))$ between a $d$-dimensional diagonal Gaussian variational posterior and the
standard normal prior (`arxiv_version.tex:496-500`). -/
def diagGaussianPriorKL {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) : ℝ :=
  (klDiv (Measure.pi fun i ↦ gaussianReal (μ i) (v i))
    (Measure.pi fun _ ↦ gaussianReal 0 1)).toReal

/-- Definitional unfolding of `diagGaussianPriorKL`. -/
lemma diagGaussianPriorKL_def {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) :
    diagGaussianPriorKL μ v =
      (klDiv (Measure.pi fun i ↦ gaussianReal (μ i) (v i))
        (Measure.pi fun _ ↦ gaussianReal 0 1)).toReal := rfl

/-- **Closed-form diagonal Gaussian KL (`arxiv_version.tex:496-500`)**: for coordinatewise
nonzero variances $v_i > 0$,
$D_{\mathrm{KL}}(\mathcal{N}(\mu, \mathrm{diag}(v)) \Vert \mathcal{N}(0, I)) =
\frac{1}{2} \sum_{i} (\mu_i^2 + v_i - 1 - \log v_i)$. -/
theorem diagGaussianPriorKL_eq_sum {ι : Type*} [Fintype ι] (μ : ι → ℝ) {v : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) :
    diagGaussianPriorKL μ v =
      2⁻¹ * ∑ i : ι, ((μ i) ^ 2 + (v i : ℝ) - 1 - Real.log (v i : ℝ)) := by
  rw [diagGaussianPriorKL_def,
    toReal_klDiv_pi_gaussianReal μ (fun _ ↦ 0) hv (fun _ ↦ one_ne_zero)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : (v i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hv i)
  simp only [NNReal.coe_one, div_one, sub_zero]
  rw [Real.log_div one_ne_zero hvi, Real.log_one, zero_sub]
  ring

/-- `diagGaussianPriorKL` is always nonnegative. -/
theorem diagGaussianPriorKL_nonneg {ι : Type*} [Fintype ι] (μ : ι → ℝ) (v : ι → ℝ≥0) :
    0 ≤ diagGaussianPriorKL μ v := by
  rw [diagGaussianPriorKL_def]
  exact ENNReal.toReal_nonneg

end GaussianSpecialization

section NonVacuityBenchmark

private lemma inv_four_add_inv_four_ennreal : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

private lemma ibTargetY_uniformBoolProd :
    ibTargetY (PMF.uniformFintype (Bool × Bool)) = PMF.uniformFintype Bool := by
  ext y
  rw [ibTargetY_apply, Fintype.sum_bool]
  simp only [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool]
  norm_num
  exact inv_four_add_inv_four_ennreal

private lemma pmfShannonEntropyReal_uniformBool_pos :
    0 < pmfShannonEntropyReal (PMF.uniformFintype Bool) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
  simp only [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
    Real.negMulLog, Real.log_inv]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num
  linarith

private lemma bsc_one_fifth_ne_zero (z y : Bool) :
    binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num) z y ≠ 0 := by
  rw [binarySymmetricChannel_apply]
  by_cases hyz : y = z <;> simp [hyz]; norm_num

private lemma pmfShannonEntropyReal_bsc_one_fifth_pos (z : Bool) :
    0 < pmfShannonEntropyReal (binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num) z) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
    toReal_binarySymmetricChannel_apply, toReal_binarySymmetricChannel_apply]
  have h1 : Real.log (1 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h4 : Real.log (4 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  cases z <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Real.negMulLog] <;>
    norm_num <;>
    nlinarith

private lemma ibMarginalZ_bsc_one_fourth_pos (z : Bool) :
    0 < (ibMarginalZ (PMF.uniformFintype (Bool × Bool))
      (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)) z).toReal := by
  rw [ibMarginalZ_def, channelOutputPMF_apply_fintype, Fintype.sum_bool]
  simp only [ibSourceX_apply, Fintype.sum_bool, PMF.uniformFintype_apply,
    Fintype.card_prod, Fintype.card_bool]
  norm_num
  rw [inv_four_add_inv_four_ennreal]
  cases z <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] <;>
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)] <;>
    norm_num

/-- **Intended-domain non-vacuity witness**: for a uniform binary source with noisy binary
symmetric encoder `binarySymmetricChannel (1/4)`, noisy binary symmetric classifier
`binarySymmetricChannel (1/5)`, uniform prior, and $\beta = 1/2$, all support and positivity
hypotheses hold jointly and $L_{\mathrm{VUB}} < L_{\mathrm{VIB}}$ strictly. -/
theorem exists_nondegenerate_vub_strict_sandwich :
    ∃ (pXY : PMF (Bool × Bool)) (e c : DiscreteChannel Bool Bool) (r : PMF Bool) (β : ℝ),
      0 < β ∧
      (ibMarginalZ pXY e).support ⊆ r.support ∧
      (∀ x y z, pXY (x, y) ≠ 0 → e x z ≠ 0 → c z y ≠ 0) ∧
      0 < pmfShannonEntropyReal (ibTargetY pXY) ∧
      0 < decoderCondEntropy pXY e c ∧
      ibObjective β pXY e ≤ vubObjective β pXY e c r ∧
      vubObjective β pXY e c r < vibObjective β pXY e c r := by
  let e : DiscreteChannel Bool Bool := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
  let c : DiscreteChannel Bool Bool := binarySymmetricChannel (1 / 5) (by norm_num) (by norm_num)
  have hY : 0 < pmfShannonEntropyReal (ibTargetY (PMF.uniformFintype (Bool × Bool))) := by
    rw [ibTargetY_uniformBoolProd]
    exact pmfShannonEntropyReal_uniformBool_pos
  have hC : 0 < decoderCondEntropy (PMF.uniformFintype (Bool × Bool)) e c := by
    rw [decoderCondEntropy_eq_sum_marginalZ, Fintype.sum_bool]
    exact add_pos
      (mul_pos (ibMarginalZ_bsc_one_fourth_pos true) (pmfShannonEntropyReal_bsc_one_fifth_pos true))
      (mul_pos (ibMarginalZ_bsc_one_fourth_pos false)
        (pmfShannonEntropyReal_bsc_one_fifth_pos false))
  have hsuppR : (ibMarginalZ (PMF.uniformFintype (Bool × Bool)) e).support ⊆
      (PMF.uniformFintype Bool).support := fun z _ ↦ by
    rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
    simp
  have hsuppC : ∀ (x y z : Bool),
      (PMF.uniformFintype (Bool × Bool)) (x, y) ≠ 0 → e x z ≠ 0 → c z y ≠ 0 :=
    fun _ y z _ _ ↦ bsc_one_fifth_ne_zero z y
  refine ⟨PMF.uniformFintype (Bool × Bool), e, c, PMF.uniformFintype Bool, 1 / 2,
    by norm_num, hsuppR, hsuppC, hY, hC,
    ibObjective_le_vubObjective (by norm_num) _ _ _ _ hsuppR hsuppC,
    vubObjective_lt_vibObjective _ _ _ _ _ hY hC⟩

end NonVacuityBenchmark

end Papers.arxiv_2402_07639

end
