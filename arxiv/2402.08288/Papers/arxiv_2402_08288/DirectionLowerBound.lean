module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.GaussianMeanAux
public import Papers.arxiv_2402_08288.GaussianMeanGeneral
public import Papers.arxiv_2402_08288.LowerBoundMinimax

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_08288.LowerBoundAux
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Mixed-Term Lower Bound

Formalizes Proposition `prop_lowerbound_mixedterm` (`main.tex:493-589`) of Abdalla &
Mendelson (`arXiv:2402.08288`):

* `lower_bound_mixed_term`: Theorem `prop_lowerbound_mixedterm` establishing the mixed-term
  lower bound `γ σ(u) √(Tr(Σ_{E^⊥})/N)` on `covClassMixed`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2402_08288

/-! ### 1. Mixed-Term Lower Bound (`prop_lowerbound_mixedterm`) -/

private noncomputable def rademacherMeasure : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1))

private instance : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  simp only [rademacherMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_rademacher_id : ∫ ε : ℝ, ε ∂rademacherMeasure = 0 := by
  rw [rademacherMeasure, integral_add_measure
    ((integrable_dirac (by norm_num)).smul_measure (by simp))
    ((integrable_dirac (by norm_num)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  norm_num

private lemma integral_rademacher_sq : ∫ ε : ℝ, ε ^ 2 ∂rademacherMeasure = 1 := by
  rw [rademacherMeasure, integral_add_measure
    ((integrable_dirac (by norm_num)).smul_measure (by simp))
    ((integrable_dirac (by norm_num)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  norm_num

private lemma lintegral_pi_rademacher_prod : ∀ {N : ℕ} (f : Fin N → ℝ → ℝ≥0∞),
    (∀ i, Measurable (f i)) →
    ∫⁻ eps : Fin N → ℝ, (∏ i : Fin N, f i (eps i))
      ∂(Measure.pi fun _ : Fin N ↦ rademacherMeasure) =
      ∏ i : Fin N, ∫⁻ ε : ℝ, f i ε ∂rademacherMeasure
  | 0, _, _ => by simp
  | N + 1, f, hf => by
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (N + 1) ↦ rademacherMeasure) 0).symm
      have hprod_meas : Measurable fun eps : Fin (N + 1) → ℝ ↦ ∏ i : Fin (N + 1), f i (eps i) :=
        Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      rw [← hmp.lintegral_comp hprod_meas]
      have heq : (fun p : ℝ × (Fin N → ℝ) ↦
          ∏ i : Fin (N + 1),
            f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm p i)) =
          fun p : ℝ × (Fin N → ℝ) ↦ f 0 p.1 * ∏ j : Fin N, f j.succ (p.2 j) := by
        ext p
        rw [Fin.prod_univ_succ]
        simp [MeasurableEquiv.piFinSuccAbove]
      rw [heq]
      have hmul := MeasureTheory.lintegral_prod_mul (μ := rademacherMeasure)
        (ν := Measure.pi fun _ : Fin N ↦ rademacherMeasure)
        (f := f 0) (g := fun y : Fin N → ℝ ↦ ∏ j : Fin N, f j.succ (y j))
        (hf 0).aemeasurable
        (Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
      rw [hmul, lintegral_pi_rademacher_prod (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
        Fin.prod_univ_succ]

private lemma continuous_eval_toEuclideanLin {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.toEuclideanLin v := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  change Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ ∑ j : Fin d, M i j * v.ofLp j
  fun_prop

private lemma isClosed_setOf_exists_quadForm {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (c : ℝ) :
    IsClosed {M : Matrix (Fin d) (Fin d) ℝ | ∃ v ∈ K, c ≤ |quadForm M v|} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous fun p : Matrix (Fin d) (Fin d) ℝ × K ↦ |quadForm p.1 p.2.1| := by
    have hq : (fun p : Matrix (Fin d) (Fin d) ℝ × K ↦ |quadForm p.1 p.2.1|) =
        fun p ↦ |∑ i : Fin d, ∑ j : Fin d, p.2.1.ofLp i * (p.1 i j * p.2.1.ofLp j)| := by
      ext ⟨M, v⟩
      rw [quadForm_eq_dotProduct]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hq]
    fun_prop
  have hcl : IsClosed {p : Matrix (Fin d) (Fin d) ℝ × K | c ≤ |quadForm p.1 p.2.1|} :=
    isClosed_le continuous_const hcont
  have heq : {M : Matrix (Fin d) (Fin d) ℝ | ∃ v ∈ K, c ≤ |quadForm M v|} =
      Prod.fst '' {p : Matrix (Fin d) (Fin d) ℝ × K | c ≤ |quadForm p.1 p.2.1|} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨v, hvK, hvc⟩; exact ⟨M, v, hvK, hvc, rfl⟩
    · rintro ⟨M', v, hvK, hvc, rfl⟩; exact ⟨v, hvK, hvc⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hcl

private lemma isClosed_setOf_exists_quadForm_shift {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (c : ℝ) :
    IsClosed {M : Matrix (Fin d) (Fin d) ℝ | ∃ v ∈ K, c ≤ |quadForm M (u + v)|} := by
  have hK' : IsCompact ((fun v ↦ u + v) '' K) :=
    hK.image (continuous_const.add continuous_id)
  have heq : {M : Matrix (Fin d) (Fin d) ℝ | ∃ v ∈ K, c ≤ |quadForm M (u + v)|} =
      {M : Matrix (Fin d) (Fin d) ℝ | ∃ w ∈ (fun v ↦ u + v) '' K, c ≤ |quadForm M w|} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨v, hv, h⟩; exact ⟨u + v, ⟨v, hv, rfl⟩, h⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩; exact ⟨v, hv, h⟩
  rw [heq]
  exact isClosed_setOf_exists_quadForm hK' c

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hinter : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by ext ⟨a, b⟩; simp
  have h1 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  have h2 : (Prod.snd : α × β → β) ⁻¹' t = Set.univ ×ˢ t := by ext ⟨a, b⟩; simp
  rw [hinter, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    measure_univ, mul_one, one_mul]

private lemma memLp_smul_const_real {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → ℝ} (hf : MemLp f 2 μ) (c : E) :
    MemLp (fun x ↦ f x • c) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.smul_const c)).mpr ?_
  have heq : (fun x ↦ ‖f x • c‖ ^ 2) = fun x ↦ ‖c‖ ^ 2 * f x ^ 2 := by
    ext x
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  rw [heq]
  exact hf.integrable_sq.const_mul (‖c‖ ^ 2)

private lemma integral_comp_fst_prod {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure ν] {g : α → E} (hg : AEStronglyMeasurable g μ) :
    ∫ p : α × β, g p.1 ∂(μ.prod ν) = ∫ a : α, g a ∂μ := by
  have hmap : (μ.prod ν).map Prod.fst = μ :=
    (measurePreserving_fst (μ := μ) (ν := ν)).map_eq
  calc ∫ p : α × β, g p.1 ∂(μ.prod ν)
      = ∫ a : α, g a ∂((μ.prod ν).map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable (hmap.symm ▸ hg)).symm
    _ = ∫ a : α, g a ∂μ := by rw [hmap]

private lemma integral_comp_snd_prod {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [SFinite ν] {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ p : α × β, g p.2 ∂(μ.prod ν) = ∫ b : β, g b ∂ν := by
  have hmap : (μ.prod ν).map Prod.snd = ν :=
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq
  calc ∫ p : α × β, g p.2 ∂(μ.prod ν)
      = ∫ b : β, g b ∂((μ.prod ν).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable (hmap.symm ▸ hg)).symm
    _ = ∫ b : β, g b ∂ν := by rw [hmap]

private lemma toEuclideanLin_smul_apply {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (c • M).toEuclideanLin v = c • M.toEuclideanLin v := by
  ext i
  change ∑ j : Fin d, (c * M i j) * v.ofLp j = c * ∑ j : Fin d, M i j * v.ofLp j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadForm_single_eq_diag {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    quadForm M (EuclideanSpace.single i 1) = M i i := by
  rw [quadForm_def, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  change ∑ j : Fin d, M i j * (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp j = M i i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma integrable_sum_finset_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cfc_sqrt_posSemidef {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)

private lemma cfc_sqrt_mul_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS)

private lemma integral_norm_sq_multivariateGaussian_zero {d : ℕ}
    {S_tilde : Matrix (Fin d) (Fin d) ℝ} (hS_tilde_psd : S_tilde.PosSemidef) :
    ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 2 ∂(multivariateGaussian 0 S_tilde) = S_tilde.trace := by
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S_tilde
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hAA : A * A = S_tilde := cfc_sqrt_mul_self hS_tilde_psd
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (cfc_sqrt_posSemidef S_tilde).isHermitian)
  have hnorm_sq : (fun g : EuclideanSpace ℝ (Fin d) ↦
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A) g‖ ^ 2) = fun g ↦ quadForm S_tilde g := by
    ext g
    change ‖A.toEuclideanLin g‖ ^ 2 = quadForm S_tilde g
    rw [quadForm_def, ← real_inner_self_eq_norm_sq]
    calc ⟪A.toEuclideanLin g, A.toEuclideanLin g⟫
        = ⟪g, A.toEuclideanLin (A.toEuclideanLin g)⟫ := hsym _ _
      _ = ⟪g, (A * A).toEuclideanLin g⟫ := by rw [toEuclideanLin_mul_apply]
      _ = ⟪g, S_tilde.toEuclideanLin g⟫ := by rw [hAA]
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S_tilde]
  have hmap_int := integral_map
    (μ := γ) (φ := Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.aemeasurable
    (continuous_norm.pow 2).aestronglyMeasurable
  change ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(γ.map (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) =
    S_tilde.trace
  rw [hmap_int, hnorm_sq]
  let b := eigenBasisSorted hS_tilde_psd
  let Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ ∑ i, x i • b i
  have hΦ_meas : Measurable Φ := by fun_prop
  have hq_meas : Measurable (quadForm S_tilde) := by
    have heq_q : quadForm S_tilde = fun u ↦ ⟪u, S_tilde.toEuclideanLin u⟫ :=
      funext fun u ↦ quadForm_def S_tilde u
    rw [heq_q]
    exact (continuous_id.inner (S_tilde.toEuclideanLin.continuous_of_finiteDimensional)).measurable
  have hchg_γ : ∫ g, quadForm S_tilde g ∂γ =
      ∫ y, quadForm S_tilde (Φ y) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    dsimp only [γ]
    rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
      integral_map hΦ_meas.aemeasurable hq_meas.aestronglyMeasurable]
  rw [hchg_γ]
  have hq_coord : ∀ y : Fin d → ℝ,
      quadForm S_tilde (Φ y) = ∑ i : Fin d, orderedEigenvalue S_tilde (i.val + 1) * y i ^ 2 := by
    intro y
    rw [quadForm_def]
    have hSg : S_tilde.toEuclideanLin (Φ y) =
        ∑ i : Fin d, (orderedEigenvalue S_tilde (i.val + 1) * y i) • b i := by
      dsimp only [Φ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, eigenBasisSorted_apply hS_tilde_psd i, smul_smul, mul_comm]
    rw [hSg, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm]
    have hcoord : ⟪b i, Φ y⟫ = y i := by
      simp only [Φ, inner_sum, inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hcoord]
    ring
  simp_rw [hq_coord]
  let π := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
  have hlaw_i : ∀ i : Fin d, π.map (fun y : Fin d → ℝ ↦ y i) = gaussianReal 0 1 := fun i ↦
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq
  have h2mom : ∀ i : Fin d, ∫ y, y i ^ 2 ∂π = 1 := by
    intro i
    have h1 : ∫ y, y i ^ 2 ∂π = ∫ r : ℝ, r ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hlaw_i i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [h1, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hi_sq_int : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ ↦ y i ^ 2) π := by
    intro i
    have hbase : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
    rw [← hlaw_i i] at hbase
    exact (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hbase
  rw [integral_sum_finset_real Finset.univ fun i _ ↦ (hi_sq_int i).const_mul _]
  simp_rw [integral_const_mul, h2mom, mul_one]
  exact sum_orderedEigenvalue_eq_trace hS_tilde_psd.isHermitian

private lemma ae_orthProjMatrix_multivariateGaussian {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᵐ g ∂(multivariateGaussian 0 (c • (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ))),
      (orthProjMatrix Eᗮ).toEuclideanLin g = g := by
  set P_Ep := orthProjMatrix Eᗮ
  have hPEp_idem : ∀ z : EuclideanSpace ℝ (Fin d),
      P_Ep.toEuclideanLin (P_Ep.toEuclideanLin z) = P_Ep.toEuclideanLin z := fun z ↦ by
    rw [← toEuclideanLin_mul_apply, orthProjMatrix_mul_self Eᗮ]
  have hlaw_eq : multivariateGaussian 0 (c • (P_Ep * S * P_Epᵀ)) =
      (multivariateGaussian 0 (c • S)).map P_Ep.toEuclideanLin := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) (hS.smul hc) P_Ep 0
    simp only [map_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul] at haff
    exact haff.symm
  have hmeas_eq : MeasurableSet {g : EuclideanSpace ℝ (Fin d) | P_Ep.toEuclideanLin g = g} :=
    (isClosed_eq (P_Ep.toEuclideanLin.continuous_of_finiteDimensional) continuous_id).measurableSet
  rw [ae_iff, hlaw_eq]
  change ((multivariateGaussian 0 (c • S)).map P_Ep.toEuclideanLin)
    {g : EuclideanSpace ℝ (Fin d) | P_Ep.toEuclideanLin g = g}ᶜ = 0
  rw [Measure.map_apply
    (P_Ep.toEuclideanLin.continuous_of_finiteDimensional).measurable hmeas_eq.compl]
  have hpre : P_Ep.toEuclideanLin ⁻¹' {g | P_Ep.toEuclideanLin g = g}ᶜ = ∅ := by
    ext z; simp [hPEp_idem]
  rw [hpre, measure_empty]

private lemma mixed_law_coupling {d N : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (u : EuclideanSpace ℝ (Fin d)) {σ_u c_fac : ℝ} (hσ_pos : 0 < σ_u) (hc_pos : 0 < c_fac)
    (μ : EuclideanSpace ℝ (Fin d)) :
    let P_Ep := orthProjMatrix Eᗮ
    let S_tilde := c_fac • (P_Ep * S * P_Epᵀ)
    let S_ball := (σ_u ^ 2) • S_tilde
    let mkLaw : Measure (EuclideanSpace ℝ (Fin d)) :=
      (rademacherMeasure.prod (multivariateGaussian 0 S_tilde)).map
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          p.1 • (σ_u • u) + p.2 + (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ)))
    let ψ_coord : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ p.1 • (σ_u • u) + (p.1 / σ_u) • (P_Ep.toEuclideanLin p.2)
    let Φ_pair : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) →
        (Fin N → EuclideanSpace ℝ (Fin d)) := fun q i ↦ ψ_coord (q.1 i, q.2 i)
    ((Measure.pi fun _ : Fin N ↦ rademacherMeasure).prod
      (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S_ball)).map Φ_pair =
      Measure.pi fun _ : Fin N ↦ mkLaw := by
  intro P_Ep S_tilde S_ball mkLaw ψ_coord Φ_pair
  have hS_Ep_psd : (P_Ep * S * P_Epᵀ).PosSemidef := by
    have : P_Ep * S * P_Epᵀ = P_Ep * S * P_Epᴴ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [this]
    exact hS.mul_mul_conjTranspose_same P_Ep
  have hS_tilde_psd : S_tilde.PosSemidef := hS_Ep_psd.smul hc_pos.le
  have hS_ball_psd : S_ball.PosSemidef := hS_tilde_psd.smul (sq_nonneg _)
  have hψ_coord_cont : Continuous ψ_coord :=
    (continuous_fst.smul continuous_const).add
      ((continuous_fst.div_const σ_u).smul
        ((P_Ep.toEuclideanLin.continuous_of_finiteDimensional).comp continuous_snd))
  have hΦ_meas : Measurable Φ_pair :=
    Measurable.of_eval fun i ↦ hψ_coord_cont.measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have h_coord_law : (rademacherMeasure.prod (multivariateGaussian μ S_ball)).map ψ_coord =
      mkLaw := by
    refine Measure.ext fun A hA ↦ ?_
    let f_μ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p ↦
      p.1 • (σ_u • u) + p.2 + (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ))
    have hf_cont : Continuous f_μ := by fun_prop
    rw [Measure.map_apply hψ_coord_cont.measurable hA, Measure.prod_apply
      (hψ_coord_cont.measurable hA)]
    dsimp only [mkLaw]
    rw [Measure.map_apply hf_cont.measurable hA, Measure.prod_apply (hf_cont.measurable hA)]
    simp only [rademacherMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    have h_slice : ∀ ε : ℝ, ε ^ 2 = 1 →
        (multivariateGaussian μ S_ball) (Prod.mk ε ⁻¹' (ψ_coord ⁻¹' A)) =
          (multivariateGaussian 0 S_tilde) (Prod.mk ε ⁻¹' (f_μ ⁻¹' A)) := by
      intro ε hε2
      let M_ε : Matrix (Fin d) (Fin d) ℝ := (ε / σ_u) • P_Ep
      have haff1 := TauCeti.Probability.map_affine_multivariateGaussian μ hS_ball_psd M_ε
        (ε • (σ_u • u))
      have haff2 := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) hS_tilde_psd (1 : Matrix (Fin d) (Fin d) ℝ)
        (ε • (σ_u • u) + (1 / σ_u) • (ε • (P_Ep.toEuclideanLin μ)))
      have hmean_eq : M_ε.toEuclideanLin μ + ε • (σ_u • u) =
          (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin 0 +
            (ε • (σ_u • u) + (1 / σ_u) • (ε • (P_Ep.toEuclideanLin μ))) := by
        simp only [M_ε, toEuclideanLin_smul_apply, map_zero, zero_add, smul_smul, div_eq_mul_inv,
          mul_comm]
        rw [add_comm]
        congr 2
        ring
      have hcov_eq : M_ε * S_ball * M_εᵀ =
          (1 : Matrix (Fin d) (Fin d) ℝ) * S_tilde * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        simp only [M_ε, S_ball, S_tilde, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, smul_smul]
        have hfac : (ε / σ_u) * (σ_u ^ 2 * c_fac * (ε / σ_u)) = c_fac := by
          calc (ε / σ_u) * (σ_u ^ 2 * c_fac * (ε / σ_u))
              = (ε ^ 2) * (σ_u ^ 2 / σ_u ^ 2) * c_fac := by ring
            _ = 1 * 1 * c_fac := by rw [hε2, div_self (pow_ne_zero 2 hσ_pos.ne')]
            _ = c_fac := by ring
        have hP3 : P_Ep * (P_Ep * S * P_Epᵀ) * P_Epᵀ = P_Ep * S * P_Epᵀ := by
          calc P_Ep * (P_Ep * S * P_Epᵀ) * P_Epᵀ
              = (P_Ep * P_Ep) * S * (P_Ep * P_Ep)ᵀ := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = P_Ep * S * P_Epᵀ := by rw [orthProjMatrix_mul_self Eᗮ]
        rw [hfac, hP3]
      have hlaw_eq : (multivariateGaussian μ S_ball).map (fun y ↦ ψ_coord (ε, y)) =
          (multivariateGaussian 0 S_tilde).map (fun g ↦ f_μ (ε, g)) := by
        have h1 : (fun y ↦ ψ_coord (ε, y)) = fun y ↦ M_ε.toEuclideanLin y + ε • (σ_u • u) := by
          ext y
          simp only [ψ_coord, M_ε, toEuclideanLin_smul_apply]
          abel_nf
        have h2 : (fun g ↦ f_μ (ε, g)) =
            fun g ↦ (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin g +
              (ε • (σ_u • u) + (1 / σ_u) • (ε • (P_Ep.toEuclideanLin μ))) := by
          ext g
          simp only [f_μ, toEuclideanLin_one_apply]
          abel_nf
        rw [h1, h2, haff1, haff2, hmean_eq, hcov_eq]
      have h1_pre : Prod.mk ε ⁻¹' (ψ_coord ⁻¹' A) = (fun y ↦ ψ_coord (ε, y)) ⁻¹' A := rfl
      have h2_pre : Prod.mk ε ⁻¹' (f_μ ⁻¹' A) = (fun g ↦ f_μ (ε, g)) ⁻¹' A := rfl
      have hm1 : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ψ_coord (ε, y) :=
        hψ_coord_cont.measurable.comp (measurable_const.prodMk measurable_id)
      have hm2 : Measurable fun g : EuclideanSpace ℝ (Fin d) ↦ f_μ (ε, g) :=
        hf_cont.measurable.comp (measurable_const.prodMk measurable_id)
      rw [h1_pre, h2_pre, ← Measure.map_apply hm1 hA, ← Measure.map_apply hm2 hA, hlaw_eq]
    rw [h_slice 1 (by norm_num), h_slice (-1) (by norm_num)]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  let P_Y := Measure.pi (fun _ : Fin N ↦ multivariateGaussian μ S_ball)
  rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hΦ_meas (MeasurableSet.univ_pi hs))]
  have h_inner : ∀ eps : Fin N → ℝ,
      P_Y (Prod.mk eps ⁻¹' (Φ_pair ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin N, (multivariateGaussian μ S_ball) {y_i | ψ_coord (eps i, y_i) ∈ s i} := by
    intro eps
    have hpre : Prod.mk eps ⁻¹' (Φ_pair ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ {y_i | ψ_coord (eps i, y_i) ∈ s i} := by
      ext y; simp [Φ_pair]
    rw [hpre, Measure.pi_pi]
  have hinner_eq : (fun eps : Fin N → ℝ ↦
      P_Y (Prod.mk eps ⁻¹' (Φ_pair ⁻¹' Set.univ.pi s))) =
      fun eps ↦ ∏ i : Fin N, (multivariateGaussian μ S_ball) {y_i | ψ_coord (eps i, y_i) ∈ s i} :=
    funext h_inner
  rw [hinner_eq]
  have hprod_int := lintegral_pi_rademacher_prod
    (fun (i : Fin N) (ε : ℝ) ↦ (multivariateGaussian μ S_ball) {y_i | ψ_coord (ε, y_i) ∈ s i})
    fun i ↦ measurable_measure_prodMk_left (hψ_coord_cont.measurable (hs i))
  rw [hprod_int]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← h_coord_law, Measure.map_apply hψ_coord_cont.measurable (hs i),
    Measure.prod_apply (hψ_coord_cont.measurable (hs i))]
  rfl

private lemma ae_proj_sub_multivariateGaussian {d : ℕ}
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (μ : EuclideanSpace ℝ (Fin d)) :
    let P_Ep := orthProjMatrix Eᗮ
    let S_ball := c • (P_Ep * S * P_Epᵀ)
    ∀ᵐ y0 ∂(multivariateGaussian μ S_ball),
      P_Ep.toEuclideanLin y0 - y0 = P_Ep.toEuclideanLin μ - μ := by
  intro P_Ep S_ball
  have hS_Ep_psd : (P_Ep * S * P_Epᵀ).PosSemidef := by
    have : P_Ep * S * P_Epᵀ = P_Ep * S * P_Epᴴ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [this]
    exact hS.mul_mul_conjTranspose_same P_Ep
  have hS_ball_psd : S_ball.PosSemidef := hS_Ep_psd.smul hc
  have hlaw_shift : multivariateGaussian μ S_ball =
      (multivariateGaussian 0 S_ball).map (fun g ↦ g + μ) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) hS_ball_psd (1 : Matrix (Fin d) (Fin d) ℝ) μ
    simpa using haff.symm
  have hPEp_Sball : ∀ᵐ g ∂(multivariateGaussian 0 S_ball), P_Ep.toEuclideanLin g = g :=
    ae_orthProjMatrix_multivariateGaussian E hS hc
  rw [hlaw_shift]
  have hmeas_p : MeasurableSet {y0 : EuclideanSpace ℝ (Fin d) |
      P_Ep.toEuclideanLin y0 - y0 = P_Ep.toEuclideanLin μ - μ} :=
    (isClosed_eq ((P_Ep.toEuclideanLin.continuous_of_finiteDimensional).sub continuous_id)
      continuous_const).measurableSet
  have hshift_meas : AEMeasurable (fun g : EuclideanSpace ℝ (Fin d) ↦ g + μ)
      (multivariateGaussian 0 S_ball) :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  rw [ae_map_iff hshift_meas hmeas_p]
  filter_upwards [hPEp_Sball] with g hg
  simp only [map_add, hg]
  abel_nf

private lemma mixed_law_mem_covClassMixed {d N : ℕ} (hN : 18 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d)} (hu_sphere : u ∈ unitSphere d) (hu_mem : u ∈ E)
    (hu_var : 0 < quadForm S u)
    (μ : EuclideanSpace ℝ (Fin d))
    (hμ_norm : ‖μ‖ ≤ 3 * Real.sqrt
      (((Real.sqrt (quadForm S u) ^ 2) • ((1 - 9 / (N : ℝ)) •
        (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ))).trace / (N : ℝ))) :
    let P_Ep := orthProjMatrix Eᗮ
    let σ_u := Real.sqrt (quadForm S u)
    let S_tilde := (1 - 9 / (N : ℝ)) • (P_Ep * S * P_Epᵀ)
    let mkLaw : Measure (EuclideanSpace ℝ (Fin d)) :=
      (rademacherMeasure.prod (multivariateGaussian 0 S_tilde)).map
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          p.1 • (σ_u • u) + p.2 + (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ)))
    mkLaw ∈ covClassMixed S E u ∧
      (∀ v : EuclideanSpace ℝ (Fin d), v ∈ Eᗮ →
        ⟪(TauCeti.covMatrix mkLaw).toEuclideanLin u, v⟫ = ⟪P_Ep.toEuclideanLin μ, v⟫) := by
  intro P_Ep σ_u S_tilde mkLaw
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge18 : (18 : ℝ) ≤ N := by exact_mod_cast hN
  set S_Ep : Matrix (Fin d) (Fin d) ℝ := P_Ep * S * P_Epᵀ
  have hS_Ep_psd : S_Ep.PosSemidef := by
    have : S_Ep = P_Ep * S * P_Epᴴ := by simp [S_Ep, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [this]
    exact hS.mul_mul_conjTranspose_same P_Ep
  have hσ_pos : 0 < σ_u := Real.sqrt_pos.mpr hu_var
  have hσ_sq : σ_u ^ 2 = quadForm S u := Real.sq_sqrt hu_var.le
  set c_fac : ℝ := 1 - 9 / (N : ℝ)
  have hc_pos : 0 < c_fac := by
    simp only [c_fac]
    have h9 : 9 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hN_pos]; linarith
    linarith
  have hS_tilde_psd : S_tilde.PosSemidef := hS_Ep_psd.smul hc_pos.le
  set S_ball : Matrix (Fin d) (Fin d) ℝ := (σ_u ^ 2) • S_tilde
  have hS_ball_psd : S_ball.PosSemidef := hS_tilde_psd.smul (sq_nonneg _)
  have hS_ball_trace : S_ball.trace = (σ_u ^ 2) * c_fac * S_Ep.trace := by
    simp only [S_ball, S_tilde, c_fac, Matrix.trace_smul, smul_eq_mul]
    ring
  have hPEp_u : P_Ep.toEuclideanLin u = 0 := by
    rw [orthProjMatrix_toEuclideanLin]
    exact (Submodule.starProjection_apply_eq_zero_iff Eᗮ).mpr
      ((Submodule.orthogonal_orthogonal E).ge hu_mem)
  have hPEp_idem : ∀ z : EuclideanSpace ℝ (Fin d),
      P_Ep.toEuclideanLin (P_Ep.toEuclideanLin z) = P_Ep.toEuclideanLin z := fun z ↦ by
    rw [← toEuclideanLin_mul_apply, orthProjMatrix_mul_self Eᗮ]
  have hPEp_gauss_ae : ∀ᵐ g ∂(multivariateGaussian 0 S_tilde), P_Ep.toEuclideanLin g = g :=
    ae_orthProjMatrix_multivariateGaussian E hS hc_pos.le
  let Q_prod := rademacherMeasure.prod (multivariateGaussian 0 S_tilde)
  have hrad_memLp2 : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1) 2 Q_prod := by
    have hrad_sq : Integrable (fun ε : ℝ ↦ ε ^ 2) rademacherMeasure := by
      rw [rademacherMeasure]
      exact ((integrable_dirac (by norm_num)).smul_measure (by simp)).add_measure
        ((integrable_dirac (by norm_num)).smul_measure (by simp))
    have hrad_lp2 : MemLp (id : ℝ → ℝ) 2 rademacherMeasure :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hrad_sq
    exact hrad_lp2.comp_measurePreserving
      (measurePreserving_fst (μ := rademacherMeasure) (ν := multivariateGaussian 0 S_tilde))
  have hg_memLp2 : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) 2 Q_prod :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S_tilde)).comp_measurePreserving
      (measurePreserving_snd (μ := rademacherMeasure) (ν := multivariateGaussian 0 S_tilde))
  have hQ_rad_id : ∫ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ∂Q_prod = 0 := by
    rw [integral_comp_fst_prod rademacherMeasure (multivariateGaussian 0 S_tilde)
      (g := fun ε : ℝ ↦ ε) aestronglyMeasurable_id, integral_rademacher_id]
  have hQ_rad_sq : ∫ p : ℝ × EuclideanSpace ℝ (Fin d), p.1 ^ 2 ∂Q_prod = 1 := by
    rw [integral_comp_fst_prod rademacherMeasure (multivariateGaussian 0 S_tilde)
      (g := fun ε : ℝ ↦ ε ^ 2) (continuous_id.pow 2).aestronglyMeasurable, integral_rademacher_sq]
  have hQ_snd_id : ∫ p : ℝ × EuclideanSpace ℝ (Fin d), p.2 ∂Q_prod = 0 := by
    rw [integral_comp_snd_prod rademacherMeasure (multivariateGaussian 0 S_tilde)
      (g := fun g : EuclideanSpace ℝ (Fin d) ↦ g) aestronglyMeasurable_id,
      integral_id_multivariateGaussian]
  let f_μ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun p ↦
    p.1 • (σ_u • u) + p.2 + (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ))
  have hf_cont : Continuous f_μ := by fun_prop
  have hf_memLp2 : MemLp f_μ 2 Q_prod :=
    ((memLp_smul_const_real hrad_memLp2 (σ_u • u)).add hg_memLp2).add
      ((memLp_smul_const_real hrad_memLp2 (P_Ep.toEuclideanLin μ)).const_smul (1 / σ_u))
  have hprob_mk : IsProbabilityMeasure mkLaw :=
    (Measure.isProbabilityMeasure_map_iff hf_cont.measurable.aemeasurable).mpr inferInstance
  have hmem2_mk : MemLp id 2 mkLaw :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf_cont.measurable.aemeasurable).mpr hf_memLp2
  have hmean_mk : ∫ x, x ∂mkLaw = 0 := by
    change ∫ x, id x ∂(Q_prod.map f_μ) = 0
    rw [integral_map hf_cont.measurable.aemeasurable aestronglyMeasurable_id]
    have h1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 • (σ_u • u)) Q_prod :=
      (memLp_smul_const_real hrad_memLp2 (σ_u • u)).integrable one_le_two
    have h2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) Q_prod :=
      hg_memLp2.integrable one_le_two
    have h3 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ))) Q_prod :=
      ((memLp_smul_const_real hrad_memLp2 (P_Ep.toEuclideanLin μ)).const_smul
        (1 / σ_u)).integrable one_le_two
    have h12 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 • (σ_u • u) + p.2) Q_prod :=
      h1.add h2
    simp only [f_μ, id_eq]
    rw [integral_add h12 h3, integral_add h1 h2,
      integral_smul_const, hQ_rad_id, zero_smul, zero_add, hQ_snd_id, zero_add,
      integral_smul, integral_smul_const, hQ_rad_id, zero_smul, smul_zero]
  have hinner_u : ∀ᵐ p ∂Q_prod, ⟪f_μ p, u⟫ = p.1 * σ_u := by
    have hae : ∀ᵐ p ∂Q_prod, P_Ep.toEuclideanLin p.2 = p.2 :=
      (measurePreserving_snd (μ := rademacherMeasure)
        (ν := multivariateGaussian 0 S_tilde)).quasiMeasurePreserving.ae hPEp_gauss_ae
    filter_upwards [hae] with p hp2
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthProjMatrix_isHermitian Eᗮ)
    have hp2_orth : ⟪p.2, u⟫ = 0 := by
      calc ⟪p.2, u⟫ = ⟪P_Ep.toEuclideanLin p.2, u⟫ := by rw [hp2]
        _ = ⟪p.2, P_Ep.toEuclideanLin u⟫ := hsym p.2 u
        _ = 0 := by rw [hPEp_u, inner_zero_right]
    have hPμ_orth : ⟪P_Ep.toEuclideanLin μ, u⟫ = 0 := by
      calc ⟪P_Ep.toEuclideanLin μ, u⟫ = ⟪μ, P_Ep.toEuclideanLin u⟫ := hsym μ u
        _ = 0 := by rw [hPEp_u, inner_zero_right]
    have hu_norm : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.mp hu_sphere, one_pow]
    simp only [f_μ, inner_add_left, inner_smul_left, RCLike.conj_to_real, hp2_orth, hPμ_orth,
      hu_norm]
    ring
  have hquad_u : quadForm (TauCeti.covMatrix mkLaw) u = quadForm S u := by
    rw [← marginalVar_eq_quadForm_covMatrix hmem2_mk hmean_mk u, marginalVar_def,
      integral_map hf_cont.measurable.aemeasurable
        ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
    have hcongr : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪f_μ p, u⟫ ^ 2) =ᵐ[Q_prod]
        fun p ↦ p.1 ^ 2 * σ_u ^ 2 := by
      filter_upwards [hinner_u] with p hp
      rw [hp]; ring
    rw [integral_congr_ae hcongr, integral_mul_const, hQ_rad_sq, one_mul, hσ_sq]
  have htr_perp : (P_Ep * TauCeti.covMatrix mkLaw * P_Epᵀ).trace ≤ S_Ep.trace := by
    have hlaw_perp : mkLaw.map P_Ep.toEuclideanLin =
        Q_prod.map (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          p.2 + (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ))) := by
      rw [Measure.map_map (P_Ep.toEuclideanLin.continuous_of_finiteDimensional).measurable
        hf_cont.measurable]
      refine Measure.map_congr ?_
      have hae : ∀ᵐ p ∂Q_prod, P_Ep.toEuclideanLin p.2 = p.2 :=
        (measurePreserving_snd (μ := rademacherMeasure)
          (ν := multivariateGaussian 0 S_tilde)).quasiMeasurePreserving.ae hPEp_gauss_ae
      filter_upwards [hae] with p hp2
      simp only [Function.comp_apply, f_μ, map_add, map_smul, hPEp_u, smul_zero, zero_add,
        hp2, hPEp_idem]
    rw [(covMatrix_map_toEuclideanLin hmem2_mk hmean_mk P_Ep).symm, hlaw_perp]
    let g_perp : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ p.2 + (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ))
    have hg_perp_cont : Continuous g_perp := by fun_prop
    have hg_perp_memLp2 : MemLp g_perp 2 Q_prod :=
      hg_memLp2.add
        ((memLp_smul_const_real hrad_memLp2 (P_Ep.toEuclideanLin μ)).const_smul (1 / σ_u))
    have hg_perp_mean : ∫ p, g_perp p ∂Q_prod = 0 := by
      have h2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2) Q_prod :=
        hg_memLp2.integrable one_le_two
      have h3 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ))) Q_prod :=
        ((memLp_smul_const_real hrad_memLp2 (P_Ep.toEuclideanLin μ)).const_smul
          (1 / σ_u)).integrable one_le_two
      simp only [g_perp]
      rw [integral_add h2 h3, hQ_snd_id, zero_add,
        integral_smul, integral_smul_const, hQ_rad_id, zero_smul, smul_zero]
    have htr_cov_eq : (TauCeti.covMatrix (Q_prod.map g_perp)).trace =
        ∫ p, ‖g_perp p‖ ^ 2 ∂Q_prod := by
      have hdiag : ∀ i : Fin d,
          TauCeti.covMatrix (Q_prod.map g_perp) i i =
            ∫ p, ⟪g_perp p, EuclideanSpace.single i 1⟫ ^ 2 ∂Q_prod := by
        intro i
        have hmem2_g : MemLp id 2 (Q_prod.map g_perp) :=
          (memLp_map_measure_iff aestronglyMeasurable_id
            hg_perp_cont.measurable.aemeasurable).mpr hg_perp_memLp2
        have hmean_g : ∫ x, x ∂(Q_prod.map g_perp) = 0 := by
          change ∫ x, id x ∂(Q_prod.map g_perp) = 0
          rw [integral_map hg_perp_cont.measurable.aemeasurable aestronglyMeasurable_id]
          exact hg_perp_mean
        have hq := marginalVar_eq_quadForm_covMatrix hmem2_g hmean_g (EuclideanSpace.single i 1)
        rw [quadForm_single_eq_diag] at hq
        rw [← hq, marginalVar_def, integral_map hg_perp_cont.measurable.aemeasurable
          ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
      change ∑ i : Fin d, TauCeti.covMatrix (Q_prod.map g_perp) i i = _
      simp_rw [hdiag]
      rw [← integral_sum_finset_real Finset.univ fun i _ ↦
        (hg_perp_memLp2.inner_const (EuclideanSpace.single i 1)).integrable_sq]
      congr 1; ext p
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.inner_single_right]
      simp only [conj_trivial, one_mul, Real.norm_eq_abs, sq_abs]
    have hnorm_sq_int : ∫ p, ‖g_perp p‖ ^ 2 ∂Q_prod =
        S_tilde.trace + (1 / σ_u ^ 2) * ‖P_Ep.toEuclideanLin μ‖ ^ 2 := by
      have hsq_exp : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
          ‖g_perp p‖ ^ 2 = (‖p.2‖ ^ 2 +
            2 * ((1 / σ_u) * p.1 * ⟪p.2, P_Ep.toEuclideanLin μ⟫)) +
            (1 / σ_u ^ 2) * (p.1 ^ 2 * ‖P_Ep.toEuclideanLin μ‖ ^ 2) := by
        intro p
        simp only [g_perp, norm_add_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / σ_u), Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp_rw [hsq_exp]
      have hi_p2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ ^ 2) Q_prod :=
        hg_memLp2.norm.integrable_sq
      have hind_cross : IndepFun (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1)
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, P_Ep.toEuclideanLin μ⟫) Q_prod :=
        (indepFun_fst_snd_prod rademacherMeasure (multivariateGaussian 0 S_tilde)).comp
          measurable_id (continuous_id.inner continuous_const).measurable
      have h1_c : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1) Q_prod :=
        hrad_memLp2.integrable one_le_two
      have h2_c : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ⟪p.2, P_Ep.toEuclideanLin μ⟫) Q_prod :=
        (hg_memLp2.inner_const (P_Ep.toEuclideanLin μ)).integrable one_le_two
      have hi_cross : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          2 * ((1 / σ_u) * p.1 * ⟪p.2, P_Ep.toEuclideanLin μ⟫)) Q_prod := by
        simpa [mul_assoc] using (hind_cross.integrable_mul h1_c h2_c).const_mul (2 * (1 / σ_u))
      have hi_mu : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (1 / σ_u ^ 2) * (p.1 ^ 2 * ‖P_Ep.toEuclideanLin μ‖ ^ 2)) Q_prod :=
        (hrad_memLp2.integrable_sq.mul_const _).const_mul _
      have hi_sum12 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖p.2‖ ^ 2 + 2 * ((1 / σ_u) * p.1 * ⟪p.2, P_Ep.toEuclideanLin μ⟫)) Q_prod :=
        hi_p2.add hi_cross
      rw [integral_add hi_sum12 hi_mu, integral_add hi_p2 hi_cross]
      have hcross_zero : ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          2 * ((1 / σ_u) * p.1 * ⟪p.2, P_Ep.toEuclideanLin μ⟫) ∂Q_prod = 0 := by
        have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            2 * ((1 / σ_u) * p.1 * ⟪p.2, P_Ep.toEuclideanLin μ⟫)) =
            fun p ↦ (2 * (1 / σ_u)) * (p.1 * ⟪p.2, P_Ep.toEuclideanLin μ⟫) := by ext p; ring
        have hmul_zero := hind_cross.integral_mul_eq_mul_integral h1_c.aestronglyMeasurable
          h2_c.aestronglyMeasurable
        dsimp only [Pi.mul_apply] at hmul_zero
        rw [heq, integral_const_mul, hmul_zero, hQ_rad_id, zero_mul, mul_zero]
      have hmu_val : ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          (1 / σ_u ^ 2) * (p.1 ^ 2 * ‖P_Ep.toEuclideanLin μ‖ ^ 2) ∂Q_prod =
          (1 / σ_u ^ 2) * ‖P_Ep.toEuclideanLin μ‖ ^ 2 := by
        rw [integral_const_mul, integral_mul_const, hQ_rad_sq, one_mul]
      have hp2_val : ∫ p : ℝ × EuclideanSpace ℝ (Fin d), ‖p.2‖ ^ 2 ∂Q_prod = S_tilde.trace := by
        rw [integral_comp_snd_prod rademacherMeasure (multivariateGaussian 0 S_tilde)
          (g := fun g : EuclideanSpace ℝ (Fin d) ↦ ‖g‖ ^ 2)
          (continuous_norm.pow 2).aestronglyMeasurable,
          integral_norm_sq_multivariateGaussian_zero hS_tilde_psd]
      rw [hp2_val, hcross_zero, hmu_val, add_zero]
    rw [htr_cov_eq, hnorm_sq_int]
    have hproj_le : ‖P_Ep.toEuclideanLin μ‖ ≤ ‖μ‖ := by
      rw [orthProjMatrix_toEuclideanLin]
      exact Eᗮ.norm_starProjection_apply_le μ
    have hSball_tr_nn : 0 ≤ S_ball.trace := hS_ball_psd.trace_nonneg
    have hμ_sq : ‖P_Ep.toEuclideanLin μ‖ ^ 2 ≤ 9 * (S_ball.trace / (N : ℝ)) := by
      calc ‖P_Ep.toEuclideanLin μ‖ ^ 2 ≤ ‖μ‖ ^ 2 := by gcongr
        _ ≤ (3 * Real.sqrt (S_ball.trace / (N : ℝ))) ^ 2 := by gcongr
        _ = 9 * (S_ball.trace / (N : ℝ)) := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hSball_tr_nn hN_pos.le)]; ring
    have htr_calc : S_tilde.trace + (1 / σ_u ^ 2) * (9 * (S_ball.trace / (N : ℝ))) ≤
        S_Ep.trace := by
      rw [hS_ball_trace]
      simp only [S_tilde, Matrix.trace_smul, smul_eq_mul, c_fac]
      have hle1 : 1 - 9 / (N : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 9 / (N : ℝ) by positivity]
      have hS_Ep_tr_nn : 0 ≤ S_Ep.trace := hS_Ep_psd.trace_nonneg
      have h1 : (1 / σ_u ^ 2) * (9 * (σ_u ^ 2 * (1 - 9 / (N : ℝ)) * S_Ep.trace / (N : ℝ))) ≤
          (9 / (N : ℝ)) * S_Ep.trace := by
        calc (1 / σ_u ^ 2) * (9 * (σ_u ^ 2 * (1 - 9 / (N : ℝ)) * S_Ep.trace / (N : ℝ)))
            ≤ (1 / σ_u ^ 2) * (9 * (σ_u ^ 2 * 1 * S_Ep.trace / (N : ℝ))) := by gcongr
          _ = (9 / (N : ℝ)) * S_Ep.trace := by field_simp [hσ_pos.ne']
      linarith
    have h1 : (1 / σ_u ^ 2) * ‖P_Ep.toEuclideanLin μ‖ ^ 2 ≤
        (1 / σ_u ^ 2) * (9 * (S_ball.trace / (N : ℝ))) := by gcongr
    linarith
  refine ⟨⟨hprob_mk, hmem2_mk, hmean_mk, hquad_u, htr_perp⟩, ?_⟩
  intro v hv_orth
  let M_μ := TauCeti.covMatrix mkLaw
  have hM_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (TauCeti.posSemidef_covMatrix mkLaw hmem2_mk).isHermitian
  have hpol_M : quadForm M_μ (u + v) - quadForm M_μ (u - v) =
      4 * ⟪M_μ.toEuclideanLin u, v⟫ := by
    simp only [quadForm_def, map_add, map_sub, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    have h1 : ⟪u, M_μ.toEuclideanLin v⟫ = ⟪M_μ.toEuclideanLin u, v⟫ := (hM_sym u v).symm
    have h2 : ⟪v, M_μ.toEuclideanLin u⟫ = ⟪M_μ.toEuclideanLin u, v⟫ :=
      real_inner_comm (M_μ.toEuclideanLin u) v
    linarith
  have hquad_int : ∀ w : EuclideanSpace ℝ (Fin d),
      quadForm M_μ w = ∫ p, ⟪f_μ p, w⟫ ^ 2 ∂Q_prod := by
    intro w
    rw [← marginalVar_eq_quadForm_covMatrix hmem2_mk hmean_mk w, marginalVar_def,
      integral_map hf_cont.measurable.aemeasurable
        ((continuous_id.inner continuous_const).pow 2).aestronglyMeasurable]
  have h_int_w : ∀ w, Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪f_μ p, w⟫ ^ 2) Q_prod :=
    fun w ↦ (hf_memLp2.inner_const w).integrable_sq
  rw [hquad_int (u + v), hquad_int (u - v), ← integral_sub (h_int_w (u + v)) (h_int_w (u - v))]
    at hpol_M
  have huv_zero : ⟪u, v⟫ = 0 := (Submodule.mem_orthogonal E v).mp hv_orth u hu_mem
  have hcongr_uv : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ⟪f_μ p, u + v⟫ ^ 2 - ⟪f_μ p, u - v⟫ ^ 2) =ᵐ[Q_prod]
      fun p ↦ 4 * σ_u * (p.1 * ⟪p.2, v⟫) + 4 * (p.1 ^ 2 * ⟪P_Ep.toEuclideanLin μ, v⟫) := by
    filter_upwards [hinner_u] with p hp_u
    have hp_v : ⟪f_μ p, v⟫ = ⟪p.2, v⟫ + (1 / σ_u) * p.1 * ⟪P_Ep.toEuclideanLin μ, v⟫ := by
      simp only [f_μ, inner_add_left, inner_smul_left, RCLike.conj_to_real, huv_zero,
        mul_zero, zero_add]
      ring
    have hpol_r : ⟪f_μ p, u + v⟫ ^ 2 - ⟪f_μ p, u - v⟫ ^ 2 = 4 * (⟪f_μ p, u⟫ * ⟪f_μ p, v⟫) := by
      simp only [inner_add_right, inner_sub_right]
      ring
    rw [hpol_r, hp_u, hp_v]
    field_simp [hσ_pos.ne']
  rw [integral_congr_ae hcongr_uv] at hpol_M
  have hind : IndepFun (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1)
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, v⟫) Q_prod :=
    (indepFun_fst_snd_prod rademacherMeasure (multivariateGaussian 0 S_tilde)).comp
      measurable_id (continuous_id.inner continuous_const).measurable
  have hi1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1) Q_prod :=
    hrad_memLp2.integrable one_le_two
  have hi2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, v⟫) Q_prod :=
    (hg_memLp2.inner_const v).integrable one_le_two
  have h_int1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      4 * σ_u * (p.1 * ⟪p.2, v⟫)) Q_prod :=
    (hind.integrable_mul hi1 hi2).const_mul (4 * σ_u)
  have h_int2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      4 * (p.1 ^ 2 * ⟪P_Ep.toEuclideanLin μ, v⟫)) Q_prod :=
    (hrad_memLp2.integrable_sq.mul_const _).const_mul 4
  have hmul_zero := hind.integral_mul_eq_mul_integral hi1.aestronglyMeasurable
    hi2.aestronglyMeasurable
  dsimp only [Pi.mul_apply] at hmul_zero
  rw [integral_add h_int1 h_int2, integral_const_mul, hmul_zero,
    hQ_rad_id, zero_mul, mul_zero, zero_add,
    integral_const_mul, integral_mul_const, hQ_rad_sq, one_mul] at hpol_M
  linarith

/-- Theorem `prop_lowerbound_mixedterm` (`main.tex:493-589`): if `N ≥ 18`, `γ < κ₂' / 3`,
and a covariance estimator estimates `vᵀ Σ_X v` uniformly over `v ∈ E^⊥ ∩ S^{d-1}` within
`γ σ(u) √(Tr(Σ_{E^⊥})/N)` with probability `≥ 1 - δ` for every `X ∈ covClassMixed S E u` and
`δ ∈ (0, 1/8)`, then there exists `X ∈ covClassMixed S E u` and `δ ∈ (0, 1/8)` for which the
quadratic-form error on `{u + v : v ∈ (E^⊥ ∩ S^{d-1}) ∪ {0}}` exceeds
`γ σ(u) √(Tr(Σ_{E^⊥})/N)` with probability strictly greater than `δ`. -/
theorem lower_bound_mixed_term {d N : ℕ} (hN : 18 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d)} (hu_sphere : u ∈ unitSphere d) (hu_mem : u ∈ E)
    (hu_var : 0 < quadForm S u)
    (htr_pos : 0 < (orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace)
    {γ : ℝ} (hγ_lt : γ < gaussianMeanBallConst / 3)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hφ_est : IsCovEstimator φ)
    (hφ : ∀ δ, 0 < δ → δ < 1 / 8 → Measurable fun x ↦ φ x δ)
    (h_perp : ∀ μ ∈ covClassMixed S E u, ∀ δ, 0 < δ → δ < 1 / 8 →
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ v ∈ subspaceUnitSphere Eᗮ,
          γ * Real.sqrt (quadForm S u) *
            Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
          |quadForm (φ x δ - TauCeti.covMatrix μ) v|} ≤ δ) :
    ∃ μ ∈ covClassMixed S E u, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      δ < (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ v ∈ subspaceUnitSphere Eᗮ ∪ {0},
          γ * Real.sqrt (quadForm S u) *
            Real.sqrt ((orthProjMatrix Eᗮ * S * (orthProjMatrix Eᗮ)ᵀ).trace / (N : ℝ)) ≤
          |quadForm (φ x δ - TauCeti.covMatrix μ) (u + v)|} := by
  by_contra hnot
  push Not at hnot
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge18 : (18 : ℝ) ≤ N := by exact_mod_cast hN
  set P_Ep : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix Eᗮ
  set S_Ep : Matrix (Fin d) (Fin d) ℝ := P_Ep * S * P_Epᵀ
  have hS_Ep_psd : S_Ep.PosSemidef := by
    have : S_Ep = P_Ep * S * P_Epᴴ := by simp [S_Ep, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [this]
    exact hS.mul_mul_conjTranspose_same P_Ep
  set σ_u : ℝ := Real.sqrt (quadForm S u)
  have hσ_pos : 0 < σ_u := Real.sqrt_pos.mpr hu_var
  have hσ_sq : σ_u ^ 2 = quadForm S u := Real.sq_sqrt hu_var.le
  set c_fac : ℝ := 1 - 9 / (N : ℝ)
  have hc_ge_half : 1 / 2 ≤ c_fac := by
    simp only [c_fac]
    have h9 : 9 / (N : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hN_pos]
      linarith
    linarith
  have hc_pos : 0 < c_fac := by linarith
  set S_tilde : Matrix (Fin d) (Fin d) ℝ := c_fac • S_Ep
  have hS_tilde_psd : S_tilde.PosSemidef := hS_Ep_psd.smul hc_pos.le
  set S_ball : Matrix (Fin d) (Fin d) ℝ := (σ_u ^ 2) • S_tilde
  have hS_ball_psd : S_ball.PosSemidef := hS_tilde_psd.smul (sq_nonneg _)
  have hS_ball_trace : S_ball.trace = (σ_u ^ 2) * c_fac * S_Ep.trace := by
    simp only [S_ball, S_tilde, Matrix.trace_smul, smul_eq_mul]
    ring
  set rstar : ℝ := (1 / 2) * gaussianMeanBallConst * σ_u *
    Real.sqrt (S_Ep.trace / (N : ℝ))
  -- Construct X_μ for any μ : EuclideanSpace ℝ (Fin d)
  let mkLaw : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) := fun μ ↦
    (rademacherMeasure.prod (multivariateGaussian 0 S_tilde)).map
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1 • (σ_u • u) + p.2 + (1 / σ_u) • (p.1 • (P_Ep.toEuclideanLin μ)))
  have hX_prop : ∀ μ : EuclideanSpace ℝ (Fin d),
      ‖μ‖ ≤ 3 * Real.sqrt (S_ball.trace / (N : ℝ)) →
      mkLaw μ ∈ covClassMixed S E u ∧
        (∀ v : EuclideanSpace ℝ (Fin d), v ∈ Eᗮ →
          ⟪(TauCeti.covMatrix (mkLaw μ)).toEuclideanLin u, v⟫ = ⟪P_Ep.toEuclideanLin μ, v⟫) :=
    fun μ hμ_norm ↦ mixed_law_mem_covClassMixed hN hS E hu_sphere hu_mem hu_var μ hμ_norm
  have hX_mem : ∀ μ : EuclideanSpace ℝ (Fin d),
      ‖μ‖ ≤ 3 * Real.sqrt (S_ball.trace / (N : ℝ)) →
      mkLaw μ ∈ covClassMixed S E u := fun μ h ↦ (hX_prop μ h).1
  -- Error-event implication: outside `A_perp ∪ A_union`, `‖P_Ep (φ x δ₀ u) - P_Ep μ‖ ≤ rstar`
  set δ₀ : ℝ := Real.exp (-2) / 3
  have hexp2_gt : 7 < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hexp_neg2_lt : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    norm_num at hexp2_gt ⊢
    linarith
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt8 : δ₀ < 1 / 8 := by simp only [δ₀]; linarith
  have hδ₀_lt1 : δ₀ < 1 := by linarith
  set δ₁ : ℝ := (5 / 3) * Real.exp (-2)
  have hδ₁_lt4 : δ₁ < 1 / 4 := by simp only [δ₁]; linarith
  let A_perp : EuclideanSpace ℝ (Fin d) → Set (Fin N → EuclideanSpace ℝ (Fin d)) := fun μ ↦
    {x | ∃ v ∈ subspaceUnitSphere Eᗮ,
      γ * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)) ≤
        |quadForm (φ x δ₀ - TauCeti.covMatrix (mkLaw μ)) v|}
  let A_union : EuclideanSpace ℝ (Fin d) → Set (Fin N → EuclideanSpace ℝ (Fin d)) := fun μ ↦
    {x | ∃ v ∈ subspaceUnitSphere Eᗮ ∪ {0},
      γ * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)) ≤
        |quadForm (φ x δ₀ - TauCeti.covMatrix (mkLaw μ)) (u + v)|}
  have hr_pos : 0 < rstar := by
    have hκ := gaussianMeanBallConst_pos
    simp only [rstar]
    positivity
  have h_out_err : ∀ (μ : EuclideanSpace ℝ (Fin d)),
      ‖μ‖ ≤ 3 * Real.sqrt (S_ball.trace / (N : ℝ)) →
      ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)),
      x ∉ A_perp μ ∪ A_union μ →
      ‖P_Ep.toEuclideanLin ((φ x δ₀).toEuclideanLin u) - P_Ep.toEuclideanLin μ‖ < rstar := by
    intro μ hμ_norm x hx_not
    have hmem_μ : mkLaw μ ∈ covClassMixed S E u := (hX_prop μ hμ_norm).1
    have hcov_uv : ∀ v : EuclideanSpace ℝ (Fin d), v ∈ Eᗮ →
        ⟪(TauCeti.covMatrix (mkLaw μ)).toEuclideanLin u, v⟫ = ⟪P_Ep.toEuclideanLin μ, v⟫ :=
      (hX_prop μ hμ_norm).2
    simp only [Set.mem_union, not_or, A_perp, A_union, Set.mem_ofPred_eq, not_exists,
      not_and, not_le] at hx_not
    obtain ⟨hx_perp, hx_union⟩ := hx_not
    let M := φ x δ₀ - TauCeti.covMatrix (mkLaw μ)
    have hM_herm : M.IsHermitian :=
      (hφ_est x δ₀ hδ₀_pos hδ₀_lt1).isHermitian.sub
        (TauCeti.posSemidef_covMatrix (mkLaw μ) hmem_μ.2.1).isHermitian
    have hM_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM_herm
    have hquad_u_lt : |quadForm M u| < γ * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)) := by
      have h0 := hx_union 0 (Or.inr (Set.mem_singleton 0))
      rwa [add_zero] at h0
    have hinner_bound : ∀ v ∈ subspaceUnitSphere Eᗮ,
        |⟪P_Ep.toEuclideanLin ((φ x δ₀).toEuclideanLin u) - P_Ep.toEuclideanLin μ, v⟫| < rstar := by
      intro v hv
      have hv_orth : v ∈ Eᗮ := (mem_subspaceUnitSphere_iff.mp hv).2
      have hPEp_v : P_Ep.toEuclideanLin v = v := by
        rw [orthProjMatrix_toEuclideanLin]
        exact Eᗮ.starProjection_eq_self_iff.mpr hv_orth
      have hsym_P := Matrix.isSymmetric_toEuclideanLin_iff.mpr (orthProjMatrix_isHermitian Eᗮ)
      have hinner_eq :
          ⟪P_Ep.toEuclideanLin ((φ x δ₀).toEuclideanLin u) - P_Ep.toEuclideanLin μ, v⟫ =
          ⟪M.toEuclideanLin u, v⟫ := by
        rw [inner_sub_left, hsym_P, hPEp_v, ← hcov_uv v hv_orth, ← inner_sub_left]
        congr 1
        exact (map_sub Matrix.toEuclideanLin (φ x δ₀) (TauCeti.covMatrix (mkLaw μ))).symm ▸ rfl
      rw [hinner_eq]
      have hpol : 2 * ⟪M.toEuclideanLin u, v⟫ =
          quadForm M (u + v) - quadForm M u - quadForm M v := by
        simp only [quadForm_def, map_add, inner_add_left, inner_add_right]
        have h1 : ⟪u, M.toEuclideanLin v⟫ = ⟪M.toEuclideanLin u, v⟫ := (hM_sym u v).symm
        have h2 : ⟪v, M.toEuclideanLin u⟫ = ⟪M.toEuclideanLin u, v⟫ :=
          real_inner_comm (M.toEuclideanLin u) v
        linarith
      have huv_lt := hx_union v (Or.inl hv)
      have hv_lt := hx_perp v hv
      have h2abs : 2 * |⟪M.toEuclideanLin u, v⟫| ≤
          |quadForm M (u + v)| + |quadForm M u| + |quadForm M v| := by
        calc 2 * |⟪M.toEuclideanLin u, v⟫| = |2 * ⟪M.toEuclideanLin u, v⟫| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ = |quadForm M (u + v) - quadForm M u - quadForm M v| := by rw [hpol]
          _ ≤ |quadForm M (u + v) - quadForm M u| + |quadForm M v| := abs_sub _ _
          _ ≤ |quadForm M (u + v)| + |quadForm M u| + |quadForm M v| := by
              gcongr; exact abs_sub _ _
      have hsqrt_pos : 0 < σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)) := by positivity
      have h3γ : 3 * γ < gaussianMeanBallConst := by linarith
      calc |⟪M.toEuclideanLin u, v⟫|
          ≤ (|quadForm M (u + v)| + |quadForm M u| + |quadForm M v|) / 2 := by linarith
        _ < (3 * γ * (σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)))) / 2 := by linarith
        _ < (gaussianMeanBallConst * (σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)))) / 2 := by
              gcongr
        _ = rstar := by simp only [rstar]; ring
    set z₀ := P_Ep.toEuclideanLin ((φ x δ₀).toEuclideanLin u) - P_Ep.toEuclideanLin μ
    have hz₀_mem : z₀ ∈ Eᗮ := by
      refine Eᗮ.sub_mem ?_ ?_
      · rw [orthProjMatrix_toEuclideanLin]; exact Submodule.starProjection_apply_mem _ _
      · rw [orthProjMatrix_toEuclideanLin]; exact Submodule.starProjection_apply_mem _ _
    by_cases hz₀ : z₀ = 0
    · rw [hz₀, norm_zero]
      exact hr_pos
    · have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
      let v₀ : EuclideanSpace ℝ (Fin d) := ‖z₀‖⁻¹ • z₀
      have hv₀_mem : v₀ ∈ subspaceUnitSphere Eᗮ := by
        rw [mem_subspaceUnitSphere_iff]
        refine ⟨?_, Eᗮ.smul_mem _ hz₀_mem⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_pos.le), inv_mul_cancel₀ hz₀_pos.ne']
      have hb := hinner_bound v₀ hv₀_mem
      have hinner_z₀ : ⟪z₀, v₀⟫ = ‖z₀‖ := by
        simp only [v₀, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hz₀_pos.ne']
      rw [hinner_z₀, abs_of_pos hz₀_pos] at hb
      exact hb
  -- Coupling of `(eps, Y)` with `X`
  let ψ_coord : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 • (σ_u • u) + (p.1 / σ_u) • (P_Ep.toEuclideanLin p.2)
  have hψ_coord_cont : Continuous ψ_coord :=
    (continuous_fst.smul continuous_const).add
      ((continuous_fst.div_const σ_u).smul
        ((P_Ep.toEuclideanLin.continuous_of_finiteDimensional).comp continuous_snd))
  let Φ_pair : (Fin N → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) →
      (Fin N → EuclideanSpace ℝ (Fin d)) := fun eps y i ↦ ψ_coord (eps i, y i)
  have hΦ_meas : Measurable fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      Φ_pair q.1 q.2 :=
    Measurable.of_eval fun i ↦ hψ_coord_cont.measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  let P_eps := Measure.pi (fun _ : Fin N ↦ rademacherMeasure)
  have h_couple : ∀ μ : EuclideanSpace ℝ (Fin d),
      (P_eps.prod (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S_ball)).map
        (fun q ↦ Φ_pair q.1 q.2) = Measure.pi (fun _ : Fin N ↦ mkLaw μ) :=
    fun μ ↦ mixed_law_coupling (N := N) E hS u hσ_pos hc_pos μ
  -- Induced estimator for fixed sign vector `eps`
  let i₀ : Fin N := ⟨0, hN1⟩
  let ψ_est : (Fin N → ℝ) → (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun eps y ↦ P_Ep.toEuclideanLin ((φ (Φ_pair eps y) δ₀).toEuclideanLin u) +
      (y i₀ - P_Ep.toEuclideanLin (y i₀))
  have hψ_meas : ∀ eps : Fin N → ℝ, Measurable (ψ_est eps) := by
    intro eps
    have hΦ_y : Measurable fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦ Φ_pair eps y :=
      Measurable.of_eval fun i ↦ hψ_coord_cont.measurable.comp
        (measurable_const.prodMk (measurable_pi_apply i))
    have h1 : Measurable fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦
        P_Ep.toEuclideanLin ((φ (Φ_pair eps y) δ₀).toEuclideanLin u) := by
      have heval : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
          P_Ep.toEuclideanLin (M.toEuclideanLin u) :=
        (P_Ep.toEuclideanLin.continuous_of_finiteDimensional).comp
          (continuous_eval_toEuclideanLin u)
      exact heval.measurable.comp ((hφ δ₀ hδ₀_pos hδ₀_lt8).comp hΦ_y)
    have h2 : Measurable fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦
        y i₀ - P_Ep.toEuclideanLin (y i₀) :=
      (measurable_pi_apply i₀).sub
        ((P_Ep.toEuclideanLin.continuous_of_finiteDimensional).measurable.comp
          (measurable_pi_apply i₀))
    exact h1.add h2
  have hK_sub_compact : IsCompact (subspaceUnitSphere Eᗮ) := by
    have heq : subspaceUnitSphere Eᗮ = (Eᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩ unitSphere d := by
      ext v
      simp only [mem_subspaceUnitSphere_iff, Set.mem_inter_iff, SetLike.mem_coe, mem_unitSphere_iff]
      tauto
    rw [heq]
    exact (isCompact_sphere 0 1).inter_left Eᗮ.isClosed_of_finiteDimensional
  have hA_meas : ∀ μ : EuclideanSpace ℝ (Fin d), MeasurableSet (A_perp μ ∪ A_union μ) := by
    intro μ
    have hsub_meas : Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
        φ x δ₀ - TauCeti.covMatrix (mkLaw μ) :=
      (continuous_id.sub continuous_const).measurable.comp (hφ δ₀ hδ₀_pos hδ₀_lt8)
    have h1 : MeasurableSet (A_perp μ) := by
      have hcl := isClosed_setOf_exists_quadForm hK_sub_compact
        (γ * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)))
      exact hsub_meas hcl.measurableSet
    have h2 : MeasurableSet (A_union μ) := by
      have hcl := isClosed_setOf_exists_quadForm_shift u
        (hK_sub_compact.union (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin d)))))
        (γ * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)))
      exact hsub_meas hcl.measurableSet
    exact h1.union h2
  -- For each `μ` in the ball, expected risk over `eps` is at most `2 * δ₀`
  have h_avg_ball : ∀ μ : EuclideanSpace ℝ (Fin d),
      ‖μ‖ ≤ 3 * Real.sqrt (S_ball.trace / (N : ℝ)) →
      ∫ eps : Fin N → ℝ,
        (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S_ball).real
          {y | rstar ≤ ‖ψ_est eps y - μ‖} ∂P_eps ≤ 2 * δ₀ := by
    intro μ hμ_norm
    let P_Y := Measure.pi (fun _ : Fin N ↦ multivariateGaussian μ S_ball)
    have h_ae_proj : ∀ᵐ y ∂P_Y,
        y i₀ - P_Ep.toEuclideanLin (y i₀) = μ - P_Ep.toEuclideanLin μ := by
      have hSball_eq : S_ball = (σ_u ^ 2 * c_fac) • (P_Ep * S * P_Epᵀ) := by
        simp only [S_ball, S_tilde, S_Ep, smul_smul]
      have hae0 : ∀ᵐ y0 ∂(multivariateGaussian μ S_ball),
          P_Ep.toEuclideanLin y0 - y0 = P_Ep.toEuclideanLin μ - μ := by
        rw [hSball_eq]
        exact ae_proj_sub_multivariateGaussian E hS (by positivity) μ
      have hae_coord := (measurePreserving_eval
        (fun _ : Fin N ↦ multivariateGaussian μ S_ball) i₀).quasiMeasurePreserving.ae hae0
      filter_upwards [hae_coord] with y hy
      calc y i₀ - P_Ep.toEuclideanLin (y i₀)
          = -(P_Ep.toEuclideanLin (y i₀) - y i₀) := by abel
        _ = -(P_Ep.toEuclideanLin μ - μ) := by rw [hy]
        _ = μ - P_Ep.toEuclideanLin μ := by abel
    have h_eps_le : ∀ eps : Fin N → ℝ,
        P_Y.real {y | rstar ≤ ‖ψ_est eps y - μ‖} ≤
          P_Y.real {y | Φ_pair eps y ∈ A_perp μ ∪ A_union μ} := by
      intro eps
      rw [measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [h_ae_proj] with y hy hy_err
      by_contra hnot_mem
      have hb := h_out_err μ hμ_norm (Φ_pair eps y) hnot_mem
      have hdiff : ψ_est eps y - μ =
          P_Ep.toEuclideanLin ((φ (Φ_pair eps y) δ₀).toEuclideanLin u) - P_Ep.toEuclideanLin μ := by
        simp only [ψ_est, hy]
        abel
      rw [hdiff] at hy_err
      linarith
    have hmeas_g : Measurable fun eps : Fin N → ℝ ↦
        P_Y.real {y | Φ_pair eps y ∈ A_perp μ ∪ A_union μ} := by
      have heq : (fun eps : Fin N → ℝ ↦ P_Y.real {y | Φ_pair eps y ∈ A_perp μ ∪ A_union μ}) =
          fun eps ↦ (P_Y (Prod.mk eps ⁻¹' ((fun q ↦ Φ_pair q.1 q.2) ⁻¹'
            (A_perp μ ∪ A_union μ)))).toReal := rfl
      rw [heq]
      exact (measurable_measure_prodMk_left (hΦ_meas (hA_meas μ))).ennreal_toReal
    have hmeas_f : Measurable fun eps : Fin N → ℝ ↦ P_Y.real {y | rstar ≤ ‖ψ_est eps y - μ‖} := by
      let E_err : Set ((Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d))) :=
        {q | rstar ≤ ‖ψ_est q.1 q.2 - μ‖}
      have hE_meas : MeasurableSet E_err := by
        have h1 : Measurable fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
            ψ_est q.1 q.2 - μ := by
          have hΦ_q : Measurable fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
              Φ_pair q.1 q.2 := hΦ_meas
          have ha : Measurable fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
              P_Ep.toEuclideanLin ((φ (Φ_pair q.1 q.2) δ₀).toEuclideanLin u) := by
            have heval : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
                P_Ep.toEuclideanLin (M.toEuclideanLin u) :=
              (P_Ep.toEuclideanLin.continuous_of_finiteDimensional).comp
                (continuous_eval_toEuclideanLin u)
            exact heval.measurable.comp ((hφ δ₀ hδ₀_pos hδ₀_lt8).comp hΦ_q)
          have hb : Measurable fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
              q.2 i₀ - P_Ep.toEuclideanLin (q.2 i₀) :=
            ((measurable_pi_apply i₀).comp measurable_snd).sub
              ((P_Ep.toEuclideanLin.continuous_of_finiteDimensional).measurable.comp
                ((measurable_pi_apply i₀).comp measurable_snd))
          exact (ha.add hb).sub measurable_const
        exact measurableSet_le measurable_const (continuous_norm.measurable.comp h1)
      have heq : (fun eps : Fin N → ℝ ↦ P_Y.real {y | rstar ≤ ‖ψ_est eps y - μ‖}) =
          fun eps ↦ (P_Y (Prod.mk eps ⁻¹' E_err)).toReal := rfl
      rw [heq]
      exact (measurable_measure_prodMk_left hE_meas).ennreal_toReal
    have hint_f : Integrable (fun eps : Fin N → ℝ ↦ P_Y.real {y | rstar ≤ ‖ψ_est eps y - μ‖})
        P_eps :=
      Integrable.of_bound hmeas_f.aestronglyMeasurable 1
        (.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hint_g : Integrable
        (fun eps : Fin N → ℝ ↦ P_Y.real {y | Φ_pair eps y ∈ A_perp μ ∪ A_union μ}) P_eps :=
      Integrable.of_bound hmeas_g.aestronglyMeasurable 1
        (.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    have hprod_eq : ∫ eps : Fin N → ℝ,
        P_Y.real {y | Φ_pair eps y ∈ A_perp μ ∪ A_union μ} ∂P_eps =
        (Measure.pi fun _ : Fin N ↦ mkLaw μ).real (A_perp μ ∪ A_union μ) := by
      have hset_meas : MeasurableSet ((fun q : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
          Φ_pair q.1 q.2) ⁻¹' (A_perp μ ∪ A_union μ)) := hΦ_meas (hA_meas μ)
      have hfin : ∀ᵐ eps ∂P_eps, P_Y (Prod.mk eps ⁻¹' ((fun q ↦ Φ_pair q.1 q.2) ⁻¹'
          (A_perp μ ∪ A_union μ))) < ⊤ :=
        .of_forall fun _ ↦ measure_lt_top _ _
      rw [measureReal_def, ← h_couple μ, Measure.map_apply hΦ_meas (hA_meas μ),
        Measure.prod_apply hset_meas,
        ← integral_toReal (measurable_measure_prodMk_left hset_meas).aemeasurable hfin]
      rfl
    calc ∫ eps : Fin N → ℝ, P_Y.real {y | rstar ≤ ‖ψ_est eps y - μ‖} ∂P_eps
        ≤ ∫ eps : Fin N → ℝ, P_Y.real {y | Φ_pair eps y ∈ A_perp μ ∪ A_union μ} ∂P_eps :=
          integral_mono hint_f hint_g h_eps_le
      _ = (Measure.pi fun _ : Fin N ↦ mkLaw μ).real (A_perp μ ∪ A_union μ) := hprod_eq
      _ ≤ (Measure.pi fun _ : Fin N ↦ mkLaw μ).real (A_perp μ) +
            (Measure.pi fun _ : Fin N ↦ mkLaw μ).real (A_union μ) := measureReal_union_le _ _
      _ ≤ δ₀ + δ₀ := add_le_add (h_perp (mkLaw μ) (hX_mem μ hμ_norm) δ₀ hδ₀_pos hδ₀_lt8)
            (hnot (mkLaw μ) (hX_mem μ hμ_norm) δ₀ hδ₀_pos hδ₀_lt8)
      _ = 2 * δ₀ := by ring
  -- Integrate over the Gaussian prior `γ_μ = N(0, N⁻¹ S_ball)` and swap with `P_eps`
  let γ_μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    multivariateGaussian 0 ((1 / (N : ℝ)) • S_ball)
  let risk2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun eps μ ↦
    (Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S_ball).real
      {y | rstar ≤ ‖ψ_est eps y - μ‖}
  have hrisk2_meas : Measurable (Function.uncurry risk2) := by
    let πN := Measure.pi (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S_ball
    have hA_meas : Measurable A.toEuclideanLin :=
      (A.toEuclideanLin.continuous_of_finiteDimensional).measurable
    let E' : Set (((Fin N → ℝ) × EuclideanSpace ℝ (Fin d)) ×
        (Fin N → EuclideanSpace ℝ (Fin d))) :=
      {q | rstar ≤ ‖ψ_est q.1.1 (fun i ↦ A.toEuclideanLin (q.2 i) + q.1.2) - q.1.2‖}
    have hE'_meas : MeasurableSet E' := by
      have h1 : Measurable fun q : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin d)) ×
          (Fin N → EuclideanSpace ℝ (Fin d)) ↦
          ψ_est q.1.1 (fun i ↦ A.toEuclideanLin (q.2 i) + q.1.2) - q.1.2 := by
        have harg : Measurable fun q : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin d)) ×
            (Fin N → EuclideanSpace ℝ (Fin d)) ↦
            Φ_pair q.1.1 (fun i ↦ A.toEuclideanLin (q.2 i) + q.1.2) :=
          Measurable.of_eval fun i ↦ hψ_coord_cont.measurable.comp
            (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
              ((hA_meas.comp ((measurable_pi_apply i).comp measurable_snd)).add
                (measurable_snd.comp measurable_fst)))
        have ha : Measurable fun q : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin d)) ×
            (Fin N → EuclideanSpace ℝ (Fin d)) ↦
            P_Ep.toEuclideanLin ((φ (Φ_pair q.1.1
              (fun i ↦ A.toEuclideanLin (q.2 i) + q.1.2)) δ₀).toEuclideanLin u) := by
          have heval : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
              P_Ep.toEuclideanLin (M.toEuclideanLin u) :=
            (P_Ep.toEuclideanLin.continuous_of_finiteDimensional).comp
              (continuous_eval_toEuclideanLin u)
          exact heval.measurable.comp ((hφ δ₀ hδ₀_pos hδ₀_lt8).comp harg)
        have hb : Measurable fun q : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin d)) ×
            (Fin N → EuclideanSpace ℝ (Fin d)) ↦
            (A.toEuclideanLin (q.2 i₀) + q.1.2) -
              P_Ep.toEuclideanLin (A.toEuclideanLin (q.2 i₀) + q.1.2) := by
          have hcoord : Measurable fun q : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin d)) ×
              (Fin N → EuclideanSpace ℝ (Fin d)) ↦
              A.toEuclideanLin (q.2 i₀) + q.1.2 :=
            (hA_meas.comp ((measurable_pi_apply i₀).comp measurable_snd)).add
              (measurable_snd.comp measurable_fst)
          exact hcoord.sub ((P_Ep.toEuclideanLin.continuous_of_finiteDimensional).measurable.comp
            hcoord)
        exact (ha.add hb).sub (measurable_snd.comp measurable_fst)
      exact measurableSet_le measurable_const (continuous_norm.measurable.comp h1)
    have heq : Function.uncurry risk2 =
        fun p : (Fin N → ℝ) × EuclideanSpace ℝ (Fin d) ↦ (πN {g_rest |
          (p, g_rest) ∈ E'}).toReal := by
      ext ⟨eps, μ⟩
      simp only [Function.uncurry_apply_pair, risk2, E', Set.mem_ofPred_eq]
      have hmap_pi : πN.map (fun g_rest : Fin N → EuclideanSpace ℝ (Fin d) ↦
          fun i ↦ A.toEuclideanLin (g_rest i) + μ) =
          Measure.pi fun _ : Fin N ↦ multivariateGaussian μ S_ball := by
        refine (Measure.pi_map_pi (f := fun _ : Fin N ↦ fun x ↦ A.toEuclideanLin x + μ)
          fun _ ↦ (hA_meas.add measurable_const).aemeasurable).trans ?_
        congr 1; funext i
        have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
            multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
          simp [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
        have haff := TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosDef.one.posSemidef A μ
        simp only [map_zero, zero_add, Matrix.mul_one] at haff
        have hAAT : A * Aᵀ = S_ball := by
          have hAh := (cfc_sqrt_posSemidef S_ball).isHermitian
          calc A * Aᵀ = A * Aᴴ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
            _ = A * A := by rw [hAh.eq]
            _ = S_ball := cfc_sqrt_mul_self hS_ball_psd
        rw [hAAT] at haff
        rw [hstd, haff]
      have hmeas_y : MeasurableSet {y | rstar ≤ ‖ψ_est eps y - μ‖} :=
        measurableSet_le measurable_const
          (continuous_norm.measurable.comp ((hψ_meas eps).sub measurable_const))
      have hmeas_g : Measurable fun g_rest : Fin N → EuclideanSpace ℝ (Fin d) ↦
          fun i ↦ A.toEuclideanLin (g_rest i) + μ :=
        Measurable.of_eval fun i ↦ (hA_meas.comp (measurable_pi_apply i)).add measurable_const
      rw [measureReal_def, ← hmap_pi, Measure.map_apply hmeas_g hmeas_y]
      rfl
    rw [heq]
    exact (measurable_measure_prodMk_left hE'_meas).ennreal_toReal
  have hrisk2_int : Integrable (Function.uncurry risk2) (P_eps.prod γ_μ) :=
    Integrable.of_bound hrisk2_meas.aestronglyMeasurable 1
      (.of_forall fun p ↦ by
        change ‖risk2 p.1 p.2‖ ≤ 1
        dsimp only [risk2]
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have h_double_le : ∫ μ, (∫ eps, risk2 eps μ ∂P_eps) ∂γ_μ ≤ δ₁ := by
    let g_avg : EuclideanSpace ℝ (Fin d) → ℝ := fun μ ↦ ∫ eps, risk2 eps μ ∂P_eps
    have hg_int : Integrable g_avg γ_μ := hrisk2_int.swap.integral_prod_left
    set R := 3 * Real.sqrt (S_ball.trace / (N : ℝ))
    let B_R : Set (EuclideanSpace ℝ (Fin d)) := {μ | ‖μ‖ ≤ R}
    have hBR_meas : MeasurableSet B_R :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hg_le1 : ∀ μ, g_avg μ ≤ 1 := by
      intro μ
      have hmeas_eps : Measurable fun eps : Fin N → ℝ ↦ risk2 eps μ :=
        hrisk2_meas.comp (measurable_id.prodMk measurable_const)
      have hint_eps : Integrable (fun eps : Fin N → ℝ ↦ risk2 eps μ) P_eps :=
        Integrable.of_bound hmeas_eps.aestronglyMeasurable 1
          (.of_forall fun _ ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      calc ∫ eps, risk2 eps μ ∂P_eps ≤ ∫ _eps, (1 : ℝ) ∂P_eps :=
            integral_mono hint_eps (integrable_const 1) fun _ ↦
              (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        _ = 1 := by simp
    have hsplit : ∫ μ, g_avg μ ∂γ_μ =
        (∫ μ in B_R, g_avg μ ∂γ_μ) + (∫ μ in B_Rᶜ, g_avg μ ∂γ_μ) :=
      (integral_add_compl hBR_meas hg_int).symm
    have hin : ∫ μ in B_R, g_avg μ ∂γ_μ ≤ 2 * δ₀ := by
      calc ∫ μ in B_R, g_avg μ ∂γ_μ ≤ ∫ _μ in B_R, (2 * δ₀) ∂γ_μ :=
            setIntegral_mono_on hg_int.integrableOn
              (integrableOn_const (hs := measure_ne_top γ_μ B_R)) hBR_meas
              fun μ hμ ↦ h_avg_ball μ hμ
        _ = (2 * δ₀) * γ_μ.real B_R := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (2 * δ₀) * 1 := mul_le_mul_of_nonneg_left
            ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (by positivity)
        _ = 2 * δ₀ := mul_one _
    have hout : ∫ μ in B_Rᶜ, g_avg μ ∂γ_μ ≤ Real.exp (-2) := by
      have hcompl_eq : B_Rᶜ = {μ | 3 * Real.sqrt (((1 / (N : ℝ)) • S_ball).trace) < ‖μ‖} := by
        ext μ
        simp only [B_R, R, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Matrix.trace_smul,
          smul_eq_mul, one_div, inv_mul_eq_div]
      calc ∫ μ in B_Rᶜ, g_avg μ ∂γ_μ ≤ ∫ _μ in B_Rᶜ, (1 : ℝ) ∂γ_μ :=
            setIntegral_mono_on hg_int.integrableOn
              (integrableOn_const (hs := measure_ne_top γ_μ B_Rᶜ)) hBR_meas.compl
              fun μ _ ↦ hg_le1 μ
        _ = γ_μ.real B_Rᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ Real.exp (-2) := by
            rw [hcompl_eq]
            exact measureReal_multivariateGaussian_norm_gt_le (hS_ball_psd.smul (by positivity))
    have hsum_eq : 2 * δ₀ + Real.exp (-2) = δ₁ := by simp only [δ₀, δ₁]; ring
    linarith
  have h_swap_le : ∫ eps, (∫ μ, risk2 eps μ ∂γ_μ) ∂P_eps ≤ δ₁ := by
    rw [integral_integral_swap hrisk2_int]
    exact h_double_le
  have hex_eps : ∃ eps₀ : Fin N → ℝ, ∫ μ, risk2 eps₀ μ ∂γ_μ ≤ δ₁ := by
    by_contra hall
    push Not at hall
    let h_eps : (Fin N → ℝ) → ℝ := fun eps ↦ ∫ μ, risk2 eps μ ∂γ_μ
    have hh_int : Integrable h_eps P_eps := hrisk2_int.integral_prod_left
    let diff : (Fin N → ℝ) → ℝ := fun eps ↦ h_eps eps - δ₁
    have hdiff_int : Integrable diff P_eps := hh_int.sub (integrable_const δ₁)
    have hsupp : Function.support diff = Set.univ := by
      ext eps
      simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true, diff, sub_eq_zero]
      exact (hall eps).ne'
    have hpos : 0 < ∫ eps, diff eps ∂P_eps := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (.of_forall fun eps ↦ sub_nonneg.mpr (hall eps).le) hdiff_int, hsupp, measure_univ]
      exact zero_lt_one
    have hsub_eq : ∫ eps, diff eps ∂P_eps = (∫ eps, h_eps eps ∂P_eps) - δ₁ := by
      simp only [diff]
      rw [integral_sub hh_int (integrable_const δ₁), integral_const, probReal_univ, one_smul]
    linarith
  obtain ⟨eps₀, heps₀⟩ := hex_eps
  have hball := lower_bound_gaussian_mean_ball_of_prior_risk hN1 hS_ball_psd (ψ_est eps₀)
    hδ₁_lt4 hr_pos.le (hψ_meas eps₀) heps₀
  have hsqrt_ge : σ_u * Real.sqrt ((1 / 2) * (S_Ep.trace / (N : ℝ))) ≤
      Real.sqrt (S_ball.trace / (N : ℝ)) := by
    rw [hS_ball_trace, show (σ_u ^ 2 * c_fac * S_Ep.trace) / (N : ℝ) =
      σ_u ^ 2 * (c_fac * (S_Ep.trace / (N : ℝ))) by ring,
      Real.sqrt_mul (sq_nonneg σ_u), Real.sqrt_sq hσ_pos.le]
    gcongr
  have hκ_pos : 0 < gaussianMeanBallConst := gaussianMeanBallConst_pos
  have hlow : gaussianMeanBallConst * (σ_u * Real.sqrt ((1 / 2) * (S_Ep.trace / (N : ℝ)))) ≤
      (1 / 2) * gaussianMeanBallConst * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)) := by
    calc gaussianMeanBallConst * (σ_u * Real.sqrt ((1 / 2) * (S_Ep.trace / (N : ℝ))))
        ≤ gaussianMeanBallConst * Real.sqrt (S_ball.trace / (N : ℝ)) := by gcongr
      _ ≤ rstar := hball
      _ = (1 / 2) * gaussianMeanBallConst * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)) := rfl
  have hsqrt_half : Real.sqrt (1 / 2) ≤ 1 / 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hlow
    have hfac_pos : 0 < gaussianMeanBallConst * σ_u * Real.sqrt (S_Ep.trace / (N : ℝ)) := by
      positivity
    nlinarith
  have hsq_half : (Real.sqrt (1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  rw [Real.sq_sqrt (by norm_num)] at hsq_half
  norm_num at hsq_half

end Papers.arxiv_2402_08288
