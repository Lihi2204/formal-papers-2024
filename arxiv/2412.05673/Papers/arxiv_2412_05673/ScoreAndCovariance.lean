module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v1),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.MixingAndSpectral

import Mathlib.Algebra.Ring.GeomSum
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.Herbst
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Score and Sample Covariance Concentration Bounds

Subvector score concentration, sample covariance `empCov`, and row-norm concentration bounds for
`arXiv:2412.05673v1`:

1. Subvector and full-space score concentration (`measureReal_subVec_score_gt_le`,
   `measureReal_score_gt_le`, `uniform_sparse_score_bound`).
2. Row-norm concentration (`measureReal_sum_norm_sq_subVec_gt_le`, `measureReal_sum_norm_sq_gt_le`,
   `tendsto_sum_norm_sq_gt`, `uniform_sparse_sum_norm_sq_tendsto`).
3. Sample covariance concentration (`empCov`, `measureReal_subMatrix_empCov_sub_gt_le`,
   `measureReal_empCov_sub_gt_le`, `uniform_sparse_empCov_concentration`).

## Main declarations

* `Papers.arxiv_2412_05673.empCov`
* `Papers.arxiv_2412_05673.measureReal_subVec_score_gt_le`,
  `Papers.arxiv_2412_05673.measureReal_score_gt_le`,
  `Papers.arxiv_2412_05673.uniform_sparse_score_bound`
* `Papers.arxiv_2412_05673.measureReal_sum_norm_sq_subVec_gt_le`,
  `Papers.arxiv_2412_05673.measureReal_sum_norm_sq_gt_le`,
  `Papers.arxiv_2412_05673.tendsto_sum_norm_sq_gt`,
  `Papers.arxiv_2412_05673.uniform_sparse_sum_norm_sq_tendsto`
* `Papers.arxiv_2412_05673.measureReal_subMatrix_empCov_sub_gt_le`,
  `Papers.arxiv_2412_05673.measureReal_empCov_sub_gt_le`,
  `Papers.arxiv_2412_05673.uniform_sparse_empCov_concentration`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v1`):
  Supplement Section S.3 `\label{mibd}`, `\label{lterm:ss}` (lines 1164–1262, 1455–1468, 1566–1596,
  1850–1919).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Shared helper lemmas (also used in `CurvatureConcentration`) -/

/-- Monotonicity helper for `Measure.real` on finite measures. -/
theorem measureReal_mono_fin {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s t : Set α} (h : s ⊆ t) : μ.real s ≤ μ.real t :=
  measureReal_mono h (measure_ne_top _ _)

/-- Inner product identity `⟪subVec s x, u⟫ = ⟪x, fillVec s u⟫`. -/
theorem inner_subVec_eq_inner_fillVec {p : ℕ} (s : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ s) :
    ⟪subVec s x, u⟫ = ⟪x, fillVec s u⟫ := by
  classical
  simp only [PiLp.inner_apply, subVec_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_sum_compl s (fun j ↦ fillVec s u j * x j),
    Finset.sum_eq_zero (s := sᶜ) (fun j hj ↦ by simp [Finset.mem_compl.mp hj]), add_zero,
    ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

/-- Norm invariance `‖fillVec s u‖ = ‖u‖`. -/
theorem norm_fillVec_eq {p : ℕ} (s : Finset (Fin p)) (u : EuclideanSpace ℝ s) :
    ‖fillVec s u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← inner_subVec_eq_inner_fillVec, subVec_fillVec,
      real_inner_self_eq_norm_sq]

/-- Full-subset identity `fillVec Finset.univ (subVec Finset.univ u) = u`. -/
theorem fillVec_subVec_univ {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    fillVec (Finset.univ : Finset (Fin p)) (subVec Finset.univ u) = u := by ext j; simp

/-- Full-subset norm invariance `‖subVec Finset.univ u‖ = ‖u‖`. -/
theorem norm_subVec_univ {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    ‖subVec (Finset.univ : Finset (Fin p)) u‖ = ‖u‖ := by
  rw [← norm_fillVec_eq, fillVec_subVec_univ]

/-- Conditioning tail helper via `IndepFun` when each `g`-section has `P₀.map f`-measure ≤ `c`. -/
theorem measureReal_indepFun_le_of_forall_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g P₀)
    {E : Set (α × β)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hsec : ∀ b : β, (P₀.map f).real {a : α | (a, b) ∈ E} ≤ c) :
    P₀.real {ω | (f ω, g ω) ∈ E} ≤ c := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind
  have hle : P₀ ((fun ω ↦ (f ω, g ω)) ⁻¹' E) ≤ ENNReal.ofReal c := by
    rw [← Measure.map_apply (hf.prodMk hg) hE, hmap, Measure.prod_apply_symm hE]
    have : IsProbabilityMeasure (P₀.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    refine (lintegral_mono fun b ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P₀.map f) _)]
    exact ENNReal.ofReal_le_ofReal (hsec b)
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hc)

/-- Log-Sobolev Herbst concentration along a projected Gaussian direction under `AssumptionA2`. -/
theorem projTimeCov_herbst_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin (p n))} (hv : ‖v‖ = 1) {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hL : 0 < L) (hG : LipschitzWith (L / sqrt n).toNNReal G) {t : ℝ} (ht : 0 ≤ t) :
    (P₀.map fun ω i ↦ X n i ω).real {x | t ≤
        |G (WithLp.toLp 2 fun i : Fin n ↦ ⟪x i, v⟫) -
          ∫ y, G y ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)|} ≤
      2 * exp (-(n : ℝ) * t ^ 2 / (4 * L ^ 2 * max κ₂ 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hX_m := ((assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2).2.2.1 n
  have : IsProbabilityMeasure (P₀.map fun ω i ↦ X n i ω) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.mpr hX_m).aemeasurable).mpr
      inferInstance
  rcases hasLaw_and_norm_projTimeCov hA2 hn v with ⟨hY_law, hQ_psd, hQ_norm⟩
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  have hLSI : (multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)).LogSobolevInequality
      ((2 * K₂).toNNReal : ℝ) :=
    (logSobolevInequality_multivariateGaussian 0 hQ_psd).mono <| by
      rw [Real.coe_toNNReal _ (by positivity)]; rw [hv, one_pow, mul_one] at hQ_norm
      exact hQ_norm.trans (by linarith [le_max_left κ₂ 1])
  have hp_m : Measurable fun x : Fin n → EuclideanSpace ℝ (Fin (p n)) ↦
      WithLp.toLp 2 (fun i : Fin n ↦ ⟪x i, v⟫) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      Continuous.inner (continuous_apply i) continuous_const)).measurable
  have hmap_eq : (P₀.map fun ω i ↦ X n i ω).map (fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪x i, v⟫))
      = multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v) := by
    rw [Measure.map_map hp_m (measurable_pi_iff.mpr hX_m)]; exact hY_law.map_eq
  have hA_m : MeasurableSet {y : EuclideanSpace ℝ (Fin n) |
      t ≤ |G y - ∫ y', G y' ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (hG.continuous.sub continuous_const)).measurable
  rw [show {x : Fin n → EuclideanSpace ℝ (Fin (p n)) | t ≤ |G (WithLp.toLp 2 fun i ↦ ⟪x i, v⟫) -
      ∫ y, G y ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)|} =
    (fun x ↦ WithLp.toLp 2 fun i ↦ ⟪x i, v⟫) ⁻¹' {y | t ≤ |G y -
      ∫ y', G y' ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)|} from rfl,
    Measure.real, ← Measure.map_apply hp_m hA_m, ← Measure.real, hmap_eq]
  refine (hLSI.measureReal_abs_sub_integral_ge_le_of_lipschitzWith hG ht).trans_eq ?_
  congr 2
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), div_pow,
    sq_sqrt hn_pos.le]
  field_simp [hn_pos.ne', hK₂.ne']; ring

/-- Geometric-sum union bound over nonempty subsets of `Fin p` of size at most `m`. -/
theorem measureReal_exists_nonempty_finset_le {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    {E : Finset (Fin p) → Set Ω}
    (hE : ∀ k ∈ Finset.Icc 1 m, ∀ s ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
      (p : ℝ) ^ k * P₀.real (E s) ≤ 2 * r ^ k) :
    P₀.real {ω | ∃ s : Finset (Fin p), s.Nonempty ∧ s.card ≤ m ∧ ω ∈ E s} ≤ 4 * r := by
  have hsub : {ω | ∃ s : Finset (Fin p), s.Nonempty ∧ s.card ≤ m ∧ ω ∈ E s} ⊆
      ⋃ k ∈ Finset.Icc 1 m, ⋃ s ∈ (Finset.univ : Finset (Fin p)).powersetCard k, E s :=
    fun ω ⟨s, hs, hsm, hω⟩ ↦ mem_iUnion₂.mpr ⟨s.card, Finset.mem_Icc.mpr ⟨hs.card_pos, hsm⟩,
      mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard_univ.mpr rfl, hω⟩⟩
  refine (measureReal_mono_fin hsub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hk_bd (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      P₀.real (⋃ s ∈ (Finset.univ : Finset (Fin p)).powersetCard k, E s) ≤ 2 * r ^ k := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rcases eq_or_ne p 0 with rfl | hp0
    · rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
      rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]; positivity
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    refine (Finset.sum_le_card_nsmul _ _ (2 * r ^ k / (p : ℝ) ^ k) fun s hs ↦
      (le_div_iff₀ (pow_pos hp_pos k)).mpr (by rw [mul_comm]; exact hE k hk s hs)).trans ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hch : ((p.choose k : ℕ) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow p k
    exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans_eq (by field_simp [hp_pos.ne'])
  refine (Finset.sum_le_sum hk_bd).trans ?_
  rw [← Finset.mul_sum]
  have hbij : ∑ k ∈ Finset.Icc 1 m, r ^ k = ∑ j ∈ Finset.range m, r * r ^ j :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦
        ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩, by simp⟩)
      (fun k hk ↦ by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
  rw [hbij, ← Finset.mul_sum]
  have hgeom := geom_sum_mul_neg r m
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, r ^ j := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _
  nlinarith [pow_nonneg hr0 m, mul_nonneg hr0 hsum_nn]

/-! ### 2. Uniform subvector score concentration -/

private lemma inner_toEuclideanLin_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ ι) :
    ⟪y, A.toEuclideanLin x⟫ = ∑ i : ι, ∑ j : κ, y i * A i j * x j := by
  have hx := Matrix.ofLp_toLpLin (p := 2) (q := 2) A x
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hx]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma l2_opNorm_le_of_isHermitian_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ u : EuclideanSpace ℝ ι, |⟪u, B.toEuclideanLin u⟫| ≤ C * ‖u‖ ^ 2) :
    ‖B‖ ≤ C := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hB]
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_
  let e := hB.eigenvectorBasis i
  have he_norm : ‖(e : EuclideanSpace ℝ ι)‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  have he_eig : ⟪(e : EuclideanSpace ℝ ι), B.toEuclideanLin e⟫ = hB.eigenvalues i := by
    rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hB, inner_smul_right,
      real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]; simp
  rw [Real.norm_eq_abs, ← he_eig]; simpa [he_norm] using hq e

private lemma inner_subMatrix_toEuclideanLin {p : ℕ} (s : Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) (u : EuclideanSpace ℝ s) :
    ⟪u, (subMatrix s A).toEuclideanLin u⟫ = ⟪fillVec s u, A.toEuclideanLin (fillVec s u)⟫ := by
  classical
  have hsub : subVec s (A.toEuclideanLin (fillVec s u)) = (subMatrix s A).toEuclideanLin u := by
    ext j
    have h1 := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) A (fillVec s u)) j.1
    have h2 := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (subMatrix s A) u) j
    change (subVec s (A.toEuclideanLin (fillVec s u))).ofLp j =
      ((subMatrix s A).toEuclideanLin u).ofLp j
    rw [subVec_apply, h1, h2]; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      subMatrix_apply]
    rw [← Finset.sum_add_sum_compl s (fun k ↦ A j.1 k * fillVec s u k),
      Finset.sum_eq_zero (s := sᶜ) (fun k hk ↦ by simp [Finset.mem_compl.mp hk]), add_zero,
      ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  rw [← hsub, real_inner_comm, inner_subVec_eq_inner_fillVec, real_inner_comm]

private lemma sphere_cover_one_tenth {ι : Type*} [Fintype ι] :
    ∃ N : Finset (EuclideanSpace ℝ ι),
      (N : Set (EuclideanSpace ℝ ι)) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover (1 / 10 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) N ∧
      (N.card : ℝ) ≤ (21 : ℝ) ^ Fintype.card ι := by
  rcases TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ ι)
    (η := (1 / 10 : ℝ≥0)) (by norm_num) with ⟨N, h1, h2, h3⟩
  rw [finrank_euclideanSpace] at h3
  exact ⟨N, h1, h2, h3.trans_eq (by push_cast; norm_num)⟩

private lemma abs_sphLossDeriv_le' {α_val : ℝ} (hα : 0 < α_val) (t : ℝ) :
    |sphLossDeriv α_val t| ≤ α_val * Real.sqrt (1 + α_val⁻¹ ^ 2) := by
  rw [sphLossDeriv_def, abs_div, abs_mul, abs_of_nonneg (sqrt_nonneg _),
    abs_of_pos (sqrt_pos.mpr (by positivity)), div_le_iff₀ (sqrt_pos.mpr (by positivity))]
  have hsq : |t / α_val| ≤ sqrt (1 + (t / α_val) ^ 2) := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith)
  rw [abs_div, abs_of_pos hα, div_le_iff₀ hα] at hsq
  nlinarith [sqrt_nonneg (1 + α_val⁻¹ ^ 2)]

/-- Subvector score concentration bound over unit vectors in `EuclideanSpace ℝ s`. -/
theorem measureReal_subVec_score_gt_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) {α_val : ℝ} (hα : 0 < α_val)
    (s : Finset (Fin (p n))) {R : ℝ} (hR : 0 < R) :
    P₀.real {ω | ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
        R < |(1 / ((n : ℝ) * α_val * Real.sqrt (1 + α_val⁻¹ ^ 2))) *
          ∑ i : Fin n, sphLossDeriv α_val (ε n i ω) * ⟪subVec s (X n i ω), u⟫|} ≤
      2 * (21 : ℝ) ^ s.card * Real.exp (-(81 * (n : ℝ) * R ^ 2) / (400 * max κ₂ 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with ⟨_, _, hX_m, hε_m, hind_all, _, _, _, _⟩
  set M_α : ℝ := α_val * sqrt (1 + α_val⁻¹ ^ 2)
  have hM_α : 0 < M_α := mul_pos hα (sqrt_pos.mpr (by positivity))
  set V_fn : (Fin n → EuclideanSpace ℝ (Fin (p n))) × (Fin n → ℝ) → EuclideanSpace ℝ s :=
    fun xe ↦ ∑ i : Fin n, (((n : ℝ) * M_α)⁻¹ * sphLossDeriv α_val (xe.2 i)) • subVec s (xe.1 i)
  have hsub : {ω | ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
        R < |(1 / ((n : ℝ) * α_val * sqrt (1 + α_val⁻¹ ^ 2))) *
          ∑ i : Fin n, sphLossDeriv α_val (ε n i ω) * ⟪subVec s (X n i ω), u⟫|} ⊆
      {ω | R < ‖V_fn (fun i ↦ X n i ω, fun i ↦ ε n i ω)‖} := fun ω ⟨u, hu, hRu⟩ ↦ by
    have heq : (1 / ((n : ℝ) * α_val * sqrt (1 + α_val⁻¹ ^ 2))) *
        ∑ i : Fin n, sphLossDeriv α_val (ε n i ω) * ⟪subVec s (X n i ω), u⟫ =
        ⟪V_fn (fun i ↦ X n i ω, fun i ↦ ε n i ω), u⟫ := by
      simp only [V_fn, M_α, sum_inner, real_inner_smul_left, one_div, Finset.mul_sum, mul_assoc]
    rw [heq] at hRu
    exact hRu.trans_le ((abs_real_inner_le_norm _ u).trans_eq (by rw [hu, mul_one]))
  have hcont_deriv : Continuous (sphLossDeriv α_val) := by
    rw [show sphLossDeriv α_val = fun t ↦ sqrt (1 + α_val⁻¹ ^ 2) * t / sqrt (1 + (t / α_val) ^ 2) by
      ext t; rw [sphLossDeriv_def]]
    exact (continuous_const.mul continuous_id).div (continuous_sqrt.comp (by fun_prop))
      fun _ ↦ (sqrt_pos.mpr (by positivity)).ne'
  have hcont_subVec : Continuous (subVec s) := by
    rw [show subVec s = fun a : EuclideanSpace ℝ (Fin (p n)) ↦ WithLp.toLp 2 fun j : s ↦ a j.1 by
      ext a j; simp]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_apply j.1).comp (PiLp.continuous_ofLp 2 _))
  have hcont_V : Continuous V_fn := by dsimp [V_fn]; fun_prop
  refine (measureReal_mono_fin hsub).trans (measureReal_indepFun_le_of_forall_right
    (measurable_pi_iff.mpr (hX_m n)) (measurable_pi_iff.mpr (hε_m n)) (hind_all n hn)
    (measurableSet_lt measurable_const hcont_V.norm.measurable) (by positivity) fun e ↦ ?_)
  rcases sphere_cover_one_tenth (ι := s) with ⟨N, hN_sph, hN_cov, hN_card⟩
  rw [Fintype.card_coe] at hN_card
  set d : Fin n → ℝ := fun i ↦ sphLossDeriv α_val (e i) / M_α
  have hd_le (i : Fin n) : |d i| ≤ 1 := by
    rw [abs_div, abs_of_pos hM_α]; exact (div_le_one hM_α).mpr (abs_sphLossDeriv_le' hα (e i))
  have hcover_sub : {x : Fin n → EuclideanSpace ℝ (Fin (p n)) | R < ‖V_fn (x, e)‖} ⊆
      ⋃ w ∈ N, {x | (9 / 10 : ℝ) * R ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, d i * ⟪x i, fillVec s w⟫|} :=
    fun x (hx : R < ‖V_fn (x, e)‖) ↦ by
      have hV_pos : 0 < ‖V_fn (x, e)‖ := hR.trans hx
      let u₀ : EuclideanSpace ℝ s := ‖V_fn (x, e)‖⁻¹ • V_fn (x, e)
      rcases hN_cov.exists_norm_sub_le (by simp [u₀, norm_smul, inv_mul_cancel₀ hV_pos.ne'] :
        u₀ ∈ Metric.sphere 0 1) with ⟨w, hwN, hwu⟩
      have hnorm_eq : ⟪V_fn (x, e), u₀⟫ = ‖V_fn (x, e)‖ := by
        simp only [u₀, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hV_pos.ne']
      have hcs1 : ⟪V_fn (x, e), u₀ - w⟫ ≤ (1 / 10 : ℝ) * ‖V_fn (x, e)‖ :=
        ((le_abs_self _).trans ((abs_real_inner_le_norm (V_fn (x, e)) (u₀ - w)).trans
          (mul_le_mul_of_nonneg_left (by simpa using hwu) hV_pos.le))).trans_eq (by ring)
      have hVw : ⟪V_fn (x, e), w⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, d i * ⟪x i, fillVec s w⟫ := by
        simp only [V_fn, d, sum_inner, real_inner_smul_left, Finset.mul_sum,
          inner_subVec_eq_inner_fillVec]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hn_pos.ne', hM_α.ne']
      have hlow : (9 / 10 : ℝ) * R ≤ ⟪V_fn (x, e), w⟫ := by
        linarith [show ⟪V_fn (x, e), u₀⟫ = ⟪V_fn (x, e), w⟫ + ⟪V_fn (x, e), u₀ - w⟫ by
          rw [← inner_add_right, add_sub_cancel]]
      rw [hVw] at hlow
      exact mem_iUnion₂.mpr ⟨w, hwN, hlow.trans (le_abs_self _)⟩
  have hw_tail (w : EuclideanSpace ℝ s) (hwN : w ∈ N) :
      (P₀.map fun ω i ↦ X n i ω).real {x | (9 / 10 : ℝ) * R ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, d i * ⟪x i, fillVec s w⟫|} ≤
        2 * exp (-(81 * (n : ℝ) * R ^ 2) / (400 * max κ₂ 1)) := by
    set v := fillVec s w; have hv1 : ‖v‖ = 1 := by rw [norm_fillVec_eq]; simpa using hN_sph hwN
    set d_vec : EuclideanSpace ℝ (Fin n) := (n : ℝ)⁻¹ • WithLp.toLp 2 d
    have hd_norm : ‖d_vec‖ ≤ 1 / sqrt n := by
      have hsq : ‖WithLp.toLp 2 d‖ ^ 2 ≤ n := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_le_card_nsmul Finset.univ _ (1 : ℝ) fun i _ ↦ by
          simpa [Real.norm_eq_abs, sq_le_one_iff_abs_le_one] using hd_le i).trans_eq (by simp)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((sqrt_sq (norm_nonneg _)).symm.trans_le (sqrt_le_sqrt hsq))
        (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
      have hsn : 0 < sqrt n := sqrt_pos.mpr hn_pos
      rw [eq_div_iff hsn.ne', mul_assoc, inv_mul_eq_one₀ hn_pos.ne', mul_self_sqrt hn_pos.le]
    set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ⟪d_vec, y⟫
    have hφ_lip : LipschitzWith (1 / sqrt n).toNNReal φ :=
      lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
        rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← inner_sub_right, dist_eq_norm]
        exact (abs_real_inner_le_norm d_vec (y₁ - y₂)).trans
          (mul_le_mul_of_nonneg_right hd_norm (norm_nonneg _))
    have hφ_mean : ∫ y, φ y ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v) = 0 := by
      simp only [φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [integral_finsetSum _ fun i _ ↦ by
        have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
            (multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)) := by
          simpa using TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0
            (projTimeCov n (p n) (Γ n) v) (fun j ↦ if j = i then 1 else 0)
        simpa [mul_comm] using hint.const_mul (d_vec.ofLp i)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := TauCeti.Probability.integral_eval_multivariateGaussian 0
        (projTimeCov n (p n) (Γ n) v) i
      simp only [PiLp.zero_apply] at hi
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i * d_vec.ofLp i) =
        fun x ↦ d_vec.ofLp i * x i by ext x; exact mul_comm _ _, integral_const_mul, hi, mul_zero]
    have hpre : {x : Fin n → EuclideanSpace ℝ (Fin (p n)) | (9 / 10 : ℝ) * R ≤
        |(n : ℝ)⁻¹ * ∑ i : Fin n, d i * ⟪x i, v⟫|} =
        {x | (9 / 10 : ℝ) * R ≤ |φ (WithLp.toLp 2 fun i ↦ ⟪x i, v⟫) -
          ∫ y, φ y ∂multivariateGaussian 0 (projTimeCov n (p n) (Γ n) v)|} := by
      ext x
      have hφx : φ (WithLp.toLp 2 fun i ↦ ⟪x i, v⟫) = (n : ℝ)⁻¹ * ∑ i, d i * ⟪x i, v⟫ := by
        simp only [φ, d_vec, inner_smul_left, PiLp.inner_apply, conj_trivial]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [Set.mem_ofPred_eq, hφ_mean, sub_zero, hφx]
    rw [hpre]
    exact (projTimeCov_herbst_le hA2 hn hv1 one_pos hφ_lip (by positivity)).trans_eq
      (by congr 2; ring)
  refine (measureReal_mono_fin hcover_sub).trans ((measureReal_biUnion_finset_le N _).trans ?_)
  refine (Finset.sum_le_card_nsmul N _ _ hw_tail).trans ?_
  rw [nsmul_eq_mul]; nlinarith [exp_pos (-(81 * (n : ℝ) * R ^ 2) / (400 * max κ₂ 1))]

/-- Full-space score concentration bound ($s = \mathrm{Finset.univ}$). -/
theorem measureReal_score_gt_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) {α_val : ℝ} (hα : 0 < α_val)
    {R : ℝ} (hR : 0 < R) :
    P₀.real {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)), ‖u‖ = 1 ∧
        R < |(1 / ((n : ℝ) * α_val * Real.sqrt (1 + α_val⁻¹ ^ 2))) *
          ∑ i : Fin n, sphLossDeriv α_val (ε n i ω) * ⟪X n i ω, u⟫|} ≤
      2 * (21 : ℝ) ^ p n * Real.exp (-(81 * (n : ℝ) * R ^ 2) / (400 * max κ₂ 1)) := by
  have h := measureReal_subVec_score_gt_le hA2 hn hα (Finset.univ : Finset (Fin (p n))) hR
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine (measureReal_mono_fin (s := {ω | ∃ u : EuclideanSpace ℝ (Fin (p n)), ‖u‖ = 1 ∧
      R < |(1 / ((n : ℝ) * α_val * sqrt (1 + α_val⁻¹ ^ 2))) *
        ∑ i : Fin n, sphLossDeriv α_val (ε n i ω) * ⟪X n i ω, u⟫|})
    fun ω hω ↦ ?_).trans h
  rcases hω with ⟨u, hu, hRu⟩
  refine ⟨subVec Finset.univ u, (norm_subVec_univ u).trans hu, ?_⟩
  simpa only [inner_subVec_eq_inner_fillVec, fillVec_subVec_univ] using hRu

private lemma sparse_tail_pow_le {q : ℝ} (hq : 21 ≤ q) (k : ℕ) :
    q ^ k * (2 * (21 : ℝ) ^ k * exp (-(7 * (k : ℝ) * log q))) ≤ 2 * ((q ^ 2)⁻¹) ^ k := by
  have hq_pos : 0 < q := by linarith
  have hexp : exp (-(7 * (k : ℝ) * log q)) = ((q ^ 7)⁻¹) ^ k := by
    rw [show -(7 * (k : ℝ) * log q) = (k : ℝ) * log ((q ^ 7)⁻¹) by rw [log_inv, log_pow]; ring,
      exp_nat_mul, exp_log (by positivity)]
  calc q ^ k * (2 * (21 : ℝ) ^ k * exp (-(7 * (k : ℝ) * log q)))
      ≤ q ^ k * (2 * q ^ k * ((q ^ 7)⁻¹) ^ k) := by
        rw [hexp]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq k) zero_le_two)
          (by positivity)) (by positivity)
    _ = 2 * ((q ^ 5)⁻¹) ^ k := by
        rw [show q ^ k * (2 * q ^ k * ((q ^ 7)⁻¹) ^ k) =
          2 * (q ^ k * (q ^ k * ((q ^ 7)⁻¹) ^ k)) by ring, ← mul_pow, ← mul_pow]
        congr 2; field_simp [hq_pos.ne']
    _ ≤ 2 * ((q ^ 2)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))) k) zero_le_two

/-- Uniform high-dimensional sparse score concentration bound simultaneously across all nonempty
subsets $s \subseteq \mathrm{Fin}\,p_n$. -/
theorem uniform_sparse_score_bound {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hp : Tendsto p atTop atTop)
    (hα : ∀ᶠ n : ℕ in atTop, 0 < α n) :
    ∃ K₁ > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧
        ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
          K₁ * Real.sqrt ((s.card : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) <
            |(1 / ((n : ℝ) * α n * Real.sqrt (1 + (α n)⁻¹ ^ 2))) *
              ∑ i : Fin n, sphLossDeriv (α n) (ε n i ω) * ⟪subVec s (X n i ω), u⟫|})
      atTop (𝓝 0) := by
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  set K₁ : ℝ := 6 * sqrt K₂
  refine ⟨K₁, by positivity, squeeze_zero_norm' (a := fun n : ℕ ↦ 4 / ((p n : ℝ) ^ 2)) ?_
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hp)))⟩
  filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 21, hα] with n hn hp21 hαn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h21 : (21 : ℝ) ≤ p n := by exact_mod_cast hp21
  have hlogp : 0 < log (p n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < p n))
  set E_s : Finset (Fin (p n)) → Set Ω := fun s ↦ {ω | ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
    K₁ * sqrt ((s.card : ℝ) * log (p n : ℝ) / (n : ℝ)) <
      |(1 / ((n : ℝ) * α n * sqrt (1 + (α n)⁻¹ ^ 2))) *
        ∑ i : Fin n, sphLossDeriv (α n) (ε n i ω) * ⟪subVec s (X n i ω), u⟫|}
  refine (measureReal_mono_fin (s := {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧ ω ∈ E_s s})
    (t := {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧ s.card ≤ p n ∧ ω ∈ E_s s})
    fun ω ⟨s, hs, hu⟩ ↦ ⟨s, hs, s.card_le_univ.trans_eq (Fintype.card_fin _), hu⟩).trans ?_
  refine (measureReal_exists_nonempty_finset_le (P₀ := P₀) (p := p n) (m := p n)
    (r := ((p n : ℝ) ^ 2)⁻¹) (E := E_s) (by positivity)
    (by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith) fun k hk s hs ↦ ?_).trans_eq
    (by rw [div_eq_mul_inv])
  have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hR_pos : 0 < K₁ * sqrt ((s.card : ℝ) * log (p n : ℝ) / (n : ℝ)) := by rw [hsc]; positivity
  have hexp :
      -(81 * (n : ℝ) * (K₁ * sqrt ((k : ℝ) * log (p n : ℝ) / (n : ℝ))) ^ 2) / (400 * K₂) ≤
        -(7 * (k : ℝ) * log (p n : ℝ)) := by
    rw [mul_pow, sq_sqrt (by positivity), show K₁ ^ 2 = 36 * K₂ by
        dsimp [K₁]; rw [mul_pow, sq_sqrt hK₂.le]; ring,
      show -(81 * (n : ℝ) * (36 * K₂ * ((k : ℝ) * log (p n : ℝ) / (n : ℝ)))) / (400 * K₂) =
        -(729 / 100 : ℝ) * ((k : ℝ) * log (p n : ℝ)) by field_simp [hn_pos.ne', hK₂.ne']; ring]
    linarith [show 0 ≤ (k : ℝ) * log (p n : ℝ) by positivity]
  refine (mul_le_mul_of_nonneg_left ((measureReal_subVec_score_gt_le hA2 hn hαn s hR_pos).trans
    (by rw [hsc]; exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by positivity)))
    (by positivity)).trans (sparse_tail_pow_le h21 k)

/-! ### 3. Sample covariance and row-norm concentration -/

/-- Sample covariance matrix $n^{-1} \sum_{i=1}^n x_i x_i^\top \in \mathbb{R}^{p \times p}$. -/
def empCov {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.of fun j k : Fin p ↦ X i j * X i k

theorem empCov_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    empCov X = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.of fun j k : Fin p ↦ X i j * X i k := by rfl

@[simp, grind =]
theorem empCov_apply {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) (j k : Fin p) :
    empCov X j k = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k := by
  simp [empCov, Matrix.sum_apply]

private lemma inner_empCov_toEuclideanLin {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (v : EuclideanSpace ℝ (Fin p)) :
    ⟪v, (empCov X).toEuclideanLin v⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, v⟫ ^ 2 := by
  rw [inner_toEuclideanLin_sum (empCov X) v v]
  simp only [empCov_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h1 :
      ∑ j : Fin p, ∑ k : Fin p, v.ofLp j * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * X i k) * v.ofLp k =
        ∑ j : Fin p, ∑ i : Fin n, ∑ k : Fin p,
          (n : ℝ)⁻¹ * (v.ofLp j * X i j) * (v.ofLp k * X i k) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma empCov_sub_isHermitian {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (empCov (fun i ↦ X n i ω) - Γ n 0).IsHermitian := by
  have hPSD0 := (((assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2).2.2.2.2.2.1 n hn).isHermitian
  ext j k
  have hΓ_sym : Γ n 0 k j = Γ n 0 j k := by
    simpa [Matrix.conjTranspose_apply] using
      (congr_fun (congr_fun hPSD0.eq (⟨0, hn⟩, k)) (⟨0, hn⟩, j)).symm
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial, Matrix.sub_apply,
    empCov_apply, hΓ_sym]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma l2_opNorm_le_of_isHermitian_cover {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {N : Finset (EuclideanSpace ℝ ι)}
    (hN_sph : (N : Set (EuclideanSpace ℝ ι)) ⊆ Metric.sphere 0 1)
    (hN_cov : Metric.IsCover (1 / 10 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) N)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ w ∈ N, |⟪w, B.toEuclideanLin w⟫| ≤ M) :
    ‖B‖ ≤ (5 / 4 : ℝ) * M := by
  suffices h5 : ‖B‖ ≤ M + (1 / 5 : ℝ) * ‖B‖ by linarith
  conv_lhs => rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hB]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  let e : EuclideanSpace ℝ ι := hB.eigenvectorBasis i
  have he_norm : ‖e‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  rcases hN_cov.exists_norm_sub_le (by simp [he_norm] : e ∈ Metric.sphere 0 1) with ⟨w, hwN, hew⟩
  have hw_norm : ‖w‖ = 1 := by simpa using hN_sph hwN
  have he_eig : ⟪e, B.toEuclideanLin e⟫ = hB.eigenvalues i := by
    rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hB, inner_smul_right,
      real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]; simp
  have hsym (x y : EuclideanSpace ℝ ι) : ⟪x, B.toEuclideanLin y⟫ = ⟪y, B.toEuclideanLin x⟫ := by
    conv_lhs => rw [← hB.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, real_inner_comm]
  have hdecomp : ⟪e, B.toEuclideanLin e⟫ =
      ⟪w, B.toEuclideanLin w⟫ + ⟪e - w, B.toEuclideanLin e⟫ + ⟪w, B.toEuclideanLin (e - w)⟫ := by
    simp only [inner_sub_left, map_sub, inner_sub_right, hsym w e]; ring
  have hop (x : EuclideanSpace ℝ ι) : ‖B.toEuclideanLin x‖ ≤ ‖B‖ * ‖x‖ := by
    have := (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm x
    rwa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at this
  have hew' : ‖e - w‖ ≤ (1 / 10 : ℝ) := by simpa using hew
  have h1 : |⟪e - w, B.toEuclideanLin e⟫| ≤ (1 / 10 : ℝ) * ‖B‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hop e) (norm_nonneg _)).trans
      (by rw [he_norm, mul_one]; exact mul_le_mul_of_nonneg_right hew' (norm_nonneg B)))
  have h2 : |⟪w, B.toEuclideanLin (e - w)⟫| ≤ (1 / 10 : ℝ) * ‖B‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hop (e - w)) (norm_nonneg _)).trans ?_
    rw [hw_norm, one_mul, mul_comm ‖B‖]
    exact mul_le_mul_of_nonneg_right hew' (norm_nonneg B)
  rw [Real.norm_eq_abs, ← he_eig, hdecomp]
  linarith [abs_add_le (⟪w, B.toEuclideanLin w⟫ + ⟪e - w, B.toEuclideanLin e⟫)
    ⟪w, B.toEuclideanLin (e - w)⟫, abs_add_le ⟪w, B.toEuclideanLin w⟫
    ⟪e - w, B.toEuclideanLin e⟫, hbd w hwN]

/-- Subvector row-norm concentration bound ($C_{n,s}$). -/
theorem measureReal_sum_norm_sq_subVec_gt_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (s : Finset (Fin (p n))) :
    P₀.real {ω | 4 * max κ₂ 1 * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2}
      ≤ Real.exp (-(n : ℝ) * (s.card : ℝ) / 8) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with
    ⟨_, hκ₂, _, _, _, hPSD_all, hLaw_all, _, hsum_all⟩
  have hΘ_psd := hPSD_all n hn
  have hΘ_norm := (norm_blockToeplitzCov_le hn hκ₂ hΘ_psd (hsum_all n hn)).2
  let f_idx : Fin n × s → Fin n × Fin (p n) := fun ij ↦ (ij.1, ij.2.1)
  set S_sub := (blockToeplitzCov n (p n) (Γ n)).submatrix f_idx f_idx
  have hS_psd : S_sub.PosSemidef := hΘ_psd.submatrix f_idx
  have hpush := TauCeti.Probability.map_comp_multivariateGaussian 0 hΘ_psd f_idx
  have hzero_sub :
      (WithLp.toLp 2 fun k : Fin n × s ↦
        (0 : EuclideanSpace ℝ (Fin n × Fin (p n))) (f_idx k)) = 0 := by ext; rfl
  rw [hzero_sub] at hpush
  have hmap_law : HasLaw (fun x : EuclideanSpace ℝ (Fin n × Fin (p n)) ↦
      WithLp.toLp 2 fun ij : Fin n × s ↦ x (f_idx ij)) (multivariateGaussian 0 S_sub)
      (multivariateGaussian 0 (blockToeplitzCov n (p n) (Γ n))) := by
    refine ⟨Measurable.aemeasurable ?_, hpush⟩
    exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun ij ↦
      ((continuous_apply (f_idx ij)).comp (PiLp.continuous_ofLp 2 _)).measurable)
  have hY_law : HasLaw (fun ω ↦ WithLp.toLp 2 fun ij : Fin n × s ↦ X n ij.1 ω ij.2.1)
      (multivariateGaussian 0 S_sub) P₀ :=
    (hmap_law.fun_comp (hLaw_all n hn)).congr (.of_forall fun ω ↦ by
      ext ij; simp [stackPredictors_apply, f_idx])
  set K₂ : ℝ := max κ₂ 1
  have hΓ0_norm : ‖Γ n 0‖ ≤ K₂ :=
    (Finset.single_le_sum (f := fun k : ℕ ↦ ‖Γ n (k : ℤ)‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hn)).trans ((hsum_all n hn).trans (le_max_left κ₂ 1))
  have hS_tr : S_sub.trace ≤ (n : ℝ) * (s.card : ℝ) * K₂ := by
    simp only [Matrix.trace, Matrix.diag_apply, S_sub, Matrix.submatrix_apply, f_idx,
      blockToeplitzCov_apply, sub_self, Fintype.sum_prod_type]
    have hdiag (j : Fin (p n)) : Γ n 0 j j ≤ K₂ := by
      let ej : EuclideanSpace ℝ (Fin (p n)) := EuclideanSpace.single j 1
      have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ n 0)).le_opNorm ej
      rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
      rw [show Γ n 0 j j = ⟪ej, (Γ n 0).toEuclideanLin ej⟫ by
        rw [inner_toEuclideanLin_sum]; simp [ej, PiLp.single_apply]]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hop (norm_nonneg _)).trans
          (by rw [show ‖ej‖ = 1 by simp [ej], one_mul, mul_one]; exact hΓ0_norm)))
    exact (Finset.sum_le_card_nsmul Finset.univ _ ((s.card : ℝ) * K₂) fun _ _ ↦ by
      simpa [Fintype.card_coe] using
        Finset.sum_le_card_nsmul (Finset.univ : Finset s) _ K₂ fun (j : s) _ ↦ hdiag j.1).trans_eq
      (by simp [nsmul_eq_mul, mul_assoc])
  have hS_norm : ‖S_sub‖ ≤ 2 * K₂ := by
    refine l2_opNorm_le_of_isHermitian_quad hS_psd.isHermitian (by positivity) fun u ↦ ?_
    let u_ext : EuclideanSpace ℝ (Fin n × Fin (p n)) :=
      WithLp.toLp 2 fun ik ↦ fillVec s (WithLp.toLp 2 fun j : s ↦ u (ik.1, j)) ik.2
    have hu_norm : ‖u_ext‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, u_ext]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnf := congrArg (· ^ 2) (norm_fillVec_eq s (WithLp.toLp 2 fun j : s ↦ u (i, j)))
      simpa only [EuclideanSpace.norm_sq_eq] using hnf
    have hu_quad : ⟪u, S_sub.toEuclideanLin u⟫ =
        ⟪u_ext, (blockToeplitzCov n (p n) (Γ n)).toEuclideanLin u_ext⟫ := by
      classical
      rw [inner_toEuclideanLin_sum S_sub u u,
        inner_toEuclideanLin_sum (blockToeplitzCov n (p n) (Γ n)) u_ext u_ext]
      simp only [Fintype.sum_prod_type, S_sub, Matrix.submatrix_apply, f_idx,
        blockToeplitzCov_apply, u_ext]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_sum_compl s, Finset.sum_eq_zero (s := sᶜ) (fun k hk ↦ by
        simp [Finset.mem_compl.mp hk]), add_zero, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← Finset.sum_add_sum_compl s, Finset.sum_eq_zero (s := sᶜ) (fun k hk ↦ by
        simp [Finset.mem_compl.mp hk]), add_zero, ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun j' _ ↦ by simp [j.2, j'.2]
    have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (blockToeplitzCov n (p n) (Γ n))).le_opNorm u_ext
    rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
    rw [hu_quad]
    calc |⟪u_ext, (blockToeplitzCov n (p n) (Γ n)).toEuclideanLin u_ext⟫|
        ≤ ‖blockToeplitzCov n (p n) (Γ n)‖ * ‖u‖ ^ 2 := by
          have h1 := (abs_real_inner_le_norm u_ext _).trans
            (mul_le_mul_of_nonneg_left hop (norm_nonneg u_ext))
          exact h1.trans_eq (by rw [← mul_assoc, mul_comm ‖u_ext‖, mul_assoc, ← sq, hu_norm])
      _ ≤ 2 * K₂ * ‖u‖ ^ 2 := by
          have hK : ‖blockToeplitzCov n (p n) (Γ n)‖ ≤ 2 * K₂ :=
            hΘ_norm.trans (by linarith [le_max_left κ₂ 1])
          exact mul_le_mul_of_nonneg_right hK (sq_nonneg ‖u‖)
  have hS_tr2 : (S_sub * S_sub).trace ≤ 4 * (n : ℝ) * (s.card : ℝ) * K₂ ^ 2 := by
    rw [hS_psd.isHermitian.trace_mul_self_eq_sum_eigenvalues_sq]
    exact (Finset.sum_le_card_nsmul Finset.univ _ ((2 * K₂) ^ 2) fun ij _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        ((hS_psd.isHermitian.abs_eigenvalues_le_l2_opNorm ij).trans hS_norm) 2).trans_eq
      (by simp [Fintype.card_prod, Fintype.card_coe, nsmul_eq_mul]; ring)
  set t : ℝ := (n : ℝ) * (s.card : ℝ) / 8
  have hhkz := hY_law.measureReal_inner_toEuclideanLin_gt_multivariateGaussian_le hS_psd
    Matrix.PosSemidef.one (by positivity : 0 ≤ t)
  simp only [Matrix.one_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self S_sub hS_psd.nonneg] at hhkz
  have hsub_ev :
      {ω | 4 * max κ₂ 1 * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2} ⊆
        {ω | S_sub.trace + 2 * sqrt ((S_sub * S_sub).trace * t) + 2 * ‖S_sub‖ * t <
          ⟪WithLp.toLp 2 (fun ij : Fin n × s ↦ X n ij.1 ω ij.2.1),
            (1 : Matrix (Fin n × s) (Fin n × s) ℝ).toEuclideanLin
              (WithLp.toLp 2 fun ij : Fin n × s ↦ X n ij.1 ω ij.2.1)⟫} := by
    intro ω (hω : 4 * K₂ * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2)
    have hsum_eq : ⟪WithLp.toLp 2 (fun ij : Fin n × s ↦ X n ij.1 ω ij.2.1),
        (1 : Matrix (Fin n × s) (Fin n × s) ℝ).toEuclideanLin
          (WithLp.toLp 2 fun ij : Fin n × s ↦ X n ij.1 ω ij.2.1)⟫ =
        ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2 := by
      rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.norm_sq_eq, subVec_apply, Fintype.sum_prod_type]
    have hsqrt : 2 * sqrt ((S_sub * S_sub).trace * t) ≤ 2 * ((n : ℝ) * (s.card : ℝ) * K₂) := by
      have hmul : (S_sub * S_sub).trace * t ≤ ((n : ℝ) * (s.card : ℝ) * K₂) ^ 2 :=
        (mul_le_mul_of_nonneg_right hS_tr2 (by positivity)).trans
          (by dsimp [t]; nlinarith [sq_nonneg ((n : ℝ) * s.card * K₂)])
      rw [← sqrt_sq (by positivity : 0 ≤ (n : ℝ) * (s.card : ℝ) * K₂)]
      linarith [sqrt_le_sqrt hmul]
    have hlin_t : 2 * ‖S_sub‖ * t ≤ (n : ℝ) * (s.card : ℝ) * K₂ := by
      have ht0 : 0 ≤ t := by positivity
      have h1 : 2 * ‖S_sub‖ * t ≤ 4 * K₂ * t := by
        nlinarith [mul_le_mul_of_nonneg_right hS_norm ht0]
      have h2 : 4 * K₂ * t = (1 / 2 : ℝ) * ((n : ℝ) * (s.card : ℝ) * K₂) := by dsimp [t]; ring
      linarith [show 0 ≤ (n : ℝ) * (s.card : ℝ) * K₂ by positivity]
    have htot := (lt_inv_mul_iff₀ hn_pos).mp hω
    change S_sub.trace + 2 * sqrt ((S_sub * S_sub).trace * t) + 2 * ‖S_sub‖ * t < _
    rw [hsum_eq]; nlinarith
  exact (measureReal_mono_fin hsub_ev).trans (hhkz.trans_eq (by dsimp [t]; congr 1; ring))

/-- Full-space row-norm concentration bound ($C_n$). -/
theorem measureReal_sum_norm_sq_gt_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) :
    P₀.real {ω | 4 * max κ₂ 1 * (p n : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X n i ω‖ ^ 2} ≤
      Real.exp (-(n : ℝ) * (p n : ℝ) / 8) := by
  have h := measureReal_sum_norm_sq_subVec_gt_le hA2 hn (Finset.univ : Finset (Fin (p n)))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine (measureReal_mono_fin
    (s := {ω | 4 * max κ₂ 1 * (p n : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X n i ω‖ ^ 2})
    fun ω hω ↦ ?_).trans h
  simpa only [mem_ofPred_eq, norm_subVec_univ] using hω

/-- Full-space row-norm concentration limit $P_0(C_n^c) \to 0$. -/
theorem tendsto_sum_norm_sq_gt {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hp : Tendsto p atTop atTop) :
    Tendsto (fun n : ℕ ↦
        P₀.real {ω | 4 * max κ₂ 1 * (p n : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖X n i ω‖ ^ 2})
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ exp (-(n : ℝ) / 8)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1] with n hn hp1
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hp_ge : (1 : ℝ) ≤ p n := by exact_mod_cast hp1
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact (measureReal_sum_norm_sq_gt_le hA2 hn).trans (exp_le_exp.mpr (by nlinarith))
  · simpa [Function.comp_def, neg_div] using tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop)

/-- Uniform sparse row-norm concentration limit under `m n * log (p n) = o(n)`. -/
theorem uniform_sparse_sum_norm_sq_tendsto {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p m : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hp : Tendsto p atTop atTop)
    (hm : (fun n : ℕ ↦ (m n : ℝ) * log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧ s.card ≤ m n ∧
        4 * max κ₂ 1 * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2})
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ 4 * exp (-(n : ℝ) / 16)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 16, hp.eventually_ge_atTop 1,
      hm.bound (by norm_num : (0 : ℝ) < 1 / 16)] with n hn16 hp1 hbd
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rcases Nat.eq_zero_or_pos (m n) with hm0 | hm_pos
    · have hemp : {ω | ∃ s : Finset (Fin (p n)), s.Nonempty ∧ s.card ≤ m n ∧
          4 * max κ₂ 1 * (s.card : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro s hs hsm; exact absurd (Nat.lt_of_lt_of_le hs.card_pos hsm) (by simp [hm0])
      rw [hemp, measureReal_empty]; positivity
    · have hp_pos : (0 : ℝ) < p n := by exact_mod_cast hp1
      have hmlog : (m n : ℝ) * log (p n : ℝ) ≤ (n : ℝ) / 16 := by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hp1))),
          Real.norm_of_nonneg hn_pos.le] at hbd; linarith
      have hlog_nn : 0 ≤ log (p n : ℝ) := log_nonneg (by exact_mod_cast hp1)
      have hm_ge1 : (1 : ℝ) ≤ m n := by exact_mod_cast hm_pos
      have hlog_le : log (p n : ℝ) ≤ (n : ℝ) / 16 :=
        (le_mul_of_one_le_left hlog_nn hm_ge1).trans hmlog
      have hn16_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hr12 : exp (-(n : ℝ) / 16) ≤ 1 / 2 := by
        rw [neg_div, exp_neg, ← one_div, one_div_le_one_div (exp_pos _) two_pos]
        exact (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1).trans
          (exp_le_exp.mpr (by linarith))
      refine measureReal_exists_nonempty_finset_le (P₀ := P₀) (p := p n) (m := m n)
        (r := exp (-(n : ℝ) / 16))
        (E := fun s ↦ {ω | 4 * max κ₂ 1 * (s.card : ℝ) <
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖subVec s (X n i ω)‖ ^ 2})
        (exp_nonneg _) hr12 fun k hk s hs ↦ ?_
      have hsc : s.card = k := Finset.mem_powersetCard_univ.mp hs
      have hsub := (measureReal_sum_norm_sq_subVec_gt_le hA2 hn s).trans_eq (by rw [hsc])
      have hp_exp : (p n : ℝ) ≤ exp ((n : ℝ) / 16) := by
        rw [← exp_log hp_pos]; exact exp_le_exp.mpr hlog_le
      calc (p n : ℝ) ^ k * P₀.real _
          ≤ (exp ((n : ℝ) / 16)) ^ k * exp (-(n : ℝ) * (k : ℝ) / 8) :=
            mul_le_mul (pow_le_pow_left₀ hp_pos.le hp_exp k) hsub measureReal_nonneg (by positivity)
        _ = (exp (-(n : ℝ) / 16)) ^ k := by
            rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; ring
        _ ≤ 2 * (exp (-(n : ℝ) / 16)) ^ k := by linarith [pow_nonneg (exp_nonneg (-(n : ℝ) / 16)) k]
  · simpa [Function.comp_def, neg_div] using tendsto_const_nhds.mul
      (tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_div_const (by norm_num)
        tendsto_natCast_atTop_atTop))

/-- Submatrix sample covariance concentration bound (`\eqref{covboundsubset}`). -/
theorem measureReal_subMatrix_empCov_sub_gt_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (s : Finset (Fin (p n)))
    {t : ℝ} (ht : 0 ≤ t) :
    P₀.real {ω | 5 * max κ₂ 1 * (Real.sqrt (t / (n : ℝ)) + t / (n : ℝ)) <
        ‖subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)‖} ≤
      2 * (21 : ℝ) ^ s.card * Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  rcases sphere_cover_one_tenth (ι := s) with ⟨N, hN_sph, hN_cov, hN_card⟩
  rw [Fintype.card_coe] at hN_card
  set M_t : ℝ := 4 * K₂ * (sqrt (t / (n : ℝ)) + t / (n : ℝ))
  have hB_herm (ω : Ω) : (subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)).IsHermitian := by
    ext j k; simpa [Matrix.conjTranspose_apply, subMatrix_apply] using
      congr_fun (congr_fun (empCov_sub_isHermitian hA2 hn ω).eq j.1) k.1
  have hcover_sub : {ω | 5 * K₂ * (sqrt (t / (n : ℝ)) + t / (n : ℝ)) <
        ‖subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)‖} ⊆
      ⋃ w ∈ N,
        {ω | M_t < |⟪w, (subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)).toEuclideanLin w⟫|} := by
    intro ω hω; by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    have hle := l2_opNorm_le_of_isHermitian_cover (hB_herm ω) hN_sph hN_cov (by positivity) hnot
    dsimp [M_t] at hle; linarith [mem_ofPred.mp hω]
  have hw_tail (w : EuclideanSpace ℝ s) (hwN : w ∈ N) :
      P₀.real {ω | M_t < |⟪w, (subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)).toEuclideanLin w⟫|} ≤
        2 * exp (-t) := by
    set v := fillVec s w; have hv1 : ‖v‖ = 1 := by rw [norm_fillVec_eq]; simpa using hN_sph hwN
    rcases hasLaw_and_norm_projTimeCov hA2 hn v with ⟨hY_law, hQ_psd, hQ_norm⟩
    rw [hv1, one_pow, mul_one] at hQ_norm
    set Q := projTimeCov n (p n) (Γ n) v
    have hQ_le : ‖Q‖ ≤ 2 * K₂ := hQ_norm.trans (by linarith [le_max_left κ₂ 1])
    have hQ_tr2 : (Q * Q).trace ≤ 4 * (n : ℝ) * K₂ ^ 2 := by
      rw [hQ_psd.isHermitian.trace_mul_self_eq_sum_eigenvalues_sq]
      exact (Finset.sum_le_card_nsmul Finset.univ _ ((2 * K₂) ^ 2) fun i _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          ((hQ_psd.isHermitian.abs_eigenvalues_le_l2_opNorm i).trans hQ_le) 2).trans_eq
        (by simp [nsmul_eq_mul]; ring)
    set v_par : ℝ≥0 := (8 * (n : ℝ) * K₂ ^ 2).toNNReal
    set c_par : ℝ≥0 := (4 * K₂).toNNReal
    have hv_mono : 2 * Real.toNNReal (Q * Q).trace ≤ v_par := by
      rw [← NNReal.coe_le_coe]; push_cast
      rw [Real.coe_toNNReal _ hQ_psd.isHermitian.trace_mul_self_nonneg,
        Real.coe_toNNReal _ (by positivity)]; linarith
    have hc_mono : 2 * ‖Q‖₊ ≤ c_par := by
      rw [← NNReal.coe_le_coe]; push_cast; change 2 * ‖Q‖ ≤ (c_par : ℝ)
      dsimp [c_par]; rw [max_eq_left (by positivity)]; linarith
    have hsg_up := hY_law.hasSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian
      hQ_psd Matrix.PosSemidef.one
    have hsg_lo := hY_law.hasSubGammaMGF_trace_sub_inner_toEuclideanLin_multivariateGaussian
      hQ_psd Matrix.PosSemidef.one
    simp only [Matrix.one_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self Q hQ_psd.nonneg] at hsg_up
    simp only [Matrix.one_mul, Matrix.mul_one] at hsg_lo
    have h2sg : HasTwoSidedSubGammaMGF
        (fun ω ↦ ⟪WithLp.toLp 2 (fun i : Fin n ↦ ⟪X n i ω, v⟫),
          (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
            (WithLp.toLp 2 fun i : Fin n ↦ ⟪X n i ω, v⟫)⟫ - Q.trace) v_par c_par P₀ :=
      hasTwoSidedSubGammaMGF_iff.mpr ⟨hsg_up.mono hv_mono hc_mono,
        (hsg_lo.mono hv_mono (by positivity)).congr (.of_forall fun _ ↦ by simp)⟩
    have hsub_t :
        {ω | M_t < |⟪w, (subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)).toEuclideanLin w⟫|} ⊆
          {ω | sqrt (2 * (v_par : ℝ) * t) + (c_par : ℝ) * t <
            |⟪WithLp.toLp 2 (fun i : Fin n ↦ ⟪X n i ω, v⟫),
              (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
                (WithLp.toLp 2 fun i : Fin n ↦ ⟪X n i ω, v⟫)⟫ - Q.trace|} :=
      fun ω (hω : M_t < _) ↦ by
      have hquad_eq : ⟪w, (subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)).toEuclideanLin w⟫ =
          (n : ℝ)⁻¹ * (⟪WithLp.toLp 2 (fun i : Fin n ↦ ⟪X n i ω, v⟫),
            (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
              (WithLp.toLp 2 fun i : Fin n ↦ ⟪X n i ω, v⟫)⟫ - Q.trace) := by
        rw [inner_subMatrix_toEuclideanLin, map_sub (Matrix.toEuclideanLin (𝕜 := ℝ)),
          LinearMap.sub_apply, inner_sub_right, inner_empCov_toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag_apply, Q, projTimeCov_apply,
          sub_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [v]; field_simp [hn_pos.ne']
      rw [hquad_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hω
      have hmul := (lt_inv_mul_iff₀ hn_pos).mp hω
      have hquant_eq : sqrt (2 * (v_par : ℝ) * t) + (c_par : ℝ) * t = (n : ℝ) * M_t := by
        dsimp [v_par, c_par, M_t]
        rw [max_eq_left (by positivity), max_eq_left (by positivity),
          show 2 * (8 * (n : ℝ) * K₂ ^ 2) * t = (4 * K₂) ^ 2 * ((n : ℝ) * t) by ring,
          sqrt_mul (by positivity), sqrt_sq (by positivity),
          show t / (n : ℝ) = ((n : ℝ) * t) / (n : ℝ) ^ 2 by field_simp [hn_pos.ne'],
          sqrt_div (by positivity), sqrt_sq hn_pos.le]
        field_simp [hn_pos.ne']
      change sqrt (2 * (v_par : ℝ) * t) + (c_par : ℝ) * t < _; linarith
    exact (measureReal_mono_fin hsub_t).trans (h2sg.measureReal_abs_gt_quantile_le ht)
  refine (measureReal_mono_fin hcover_sub).trans ((measureReal_biUnion_finset_le N _).trans ?_)
  refine (Finset.sum_le_card_nsmul N _ _ hw_tail).trans ?_
  rw [nsmul_eq_mul, mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left hN_card (mul_nonneg zero_le_two (exp_pos (-t)).le)]

/-- Full-space sample covariance concentration bound (`\eqref{covbound}`). -/
theorem measureReal_empCov_sub_gt_le {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) :
    ∃ C_cov > 0, ∀ n : ℕ, 1 ≤ n → p n ≤ n →
      P₀.real {ω | C_cov * Real.sqrt ((p n : ℝ) / (n : ℝ)) <
          ‖empCov (fun i ↦ X n i ω) - Γ n 0‖} ≤ 2 * Real.exp (-(p n : ℝ)) := by
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  refine ⟨45 * K₂, by positivity, fun n hn hpn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (p n) with hp0 | hp_pos
  · have hemp :
        {ω | 45 * K₂ * sqrt ((p n : ℝ) / (n : ℝ)) < ‖empCov (fun i ↦ X n i ω) - Γ n 0‖} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have h0 : ‖empCov (fun i ↦ X n i ω) - Γ n 0‖ = 0 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun u ↦ ?_) (norm_nonneg _)
        have hu : u = 0 := by ext j; exact absurd j.2 (by omega)
        simp [hu]
      rw [h0, hp0]; simp
    rw [hemp, measureReal_empty, hp0]; simp
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h :=
      measureReal_subMatrix_empCov_sub_gt_le hA2 hn Finset.univ (by positivity : 0 ≤ 6 * (p n : ℝ))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hsub_norm (ω : Ω) :
        ‖empCov (fun i ↦ X n i ω) - Γ n 0‖ ≤
          ‖subMatrix Finset.univ (empCov (fun i ↦ X n i ω) - Γ n 0)‖ := by
      refine l2_opNorm_le_of_isHermitian_quad (empCov_sub_isHermitian hA2 hn ω) (norm_nonneg _) ?_
      intro u
      have hquad := inner_subMatrix_toEuclideanLin Finset.univ (empCov (fun i ↦ X n i ω) - Γ n 0)
        (subVec Finset.univ u)
      rw [fillVec_subVec_univ] at hquad; rw [← hquad]
      have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (subMatrix Finset.univ (empCov (fun i ↦ X n i ω) - Γ n 0))).le_opNorm (subVec Finset.univ u)
      rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hop (norm_nonneg _)).trans_eq (by rw [norm_subVec_univ]; ring))
    set r : ℝ := (p n : ℝ) / (n : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hpn)
    have hr_sq : r ≤ sqrt r := by rw [le_sqrt hr0 hr0]; nlinarith
    have hs6 : sqrt (6 * r) ≤ 3 * sqrt r := by
      rw [sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (by rw [sqrt_le_iff]; norm_num) (sqrt_nonneg r)
    have hthresh : 5 * K₂ * (sqrt (6 * (p n : ℝ) / (n : ℝ)) + 6 * (p n : ℝ) / (n : ℝ)) ≤
        45 * K₂ * sqrt ((p n : ℝ) / (n : ℝ)) := by
      rw [show 6 * (p n : ℝ) / (n : ℝ) = 6 * r by dsimp [r]; ring]; nlinarith
    have hsub_ev :
        {ω | 45 * K₂ * sqrt ((p n : ℝ) / (n : ℝ)) < ‖empCov (fun i ↦ X n i ω) - Γ n 0‖} ⊆
          {ω | 5 * max κ₂ 1 * (sqrt (6 * (p n : ℝ) / (n : ℝ)) + 6 * (p n : ℝ) / (n : ℝ)) <
            ‖subMatrix Finset.univ (empCov (fun i ↦ X n i ω) - Γ n 0)‖} :=
      fun ω (hω : 45 * K₂ * _ < _) ↦ hthresh.trans_lt (hω.trans_le (hsub_norm ω))
    refine (measureReal_mono_fin hsub_ev).trans (h.trans ?_)
    have h21_eq : (21 : ℝ) ^ p n * exp (-(6 * (p n : ℝ))) = (21 * exp (-6)) ^ p n := by
      rw [mul_pow, ← exp_nat_mul]; congr 2; ring
    have h21_le : 21 * exp (-6) ≤ exp (-1) := by
      rw [exp_neg 6, exp_neg 1, mul_inv_le_iff₀ (exp_pos 6), inv_mul_eq_div,
        le_div_iff₀ (exp_pos 1), show (6 : ℝ) = 1 + 5 by norm_num, exp_add]
      have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h5 : (2 : ℝ) ^ 5 ≤ exp 5 :=
        (pow_le_pow_left₀ zero_le_two h1 5).trans_eq ((exp_nat_mul 1 5).symm.trans (by norm_num))
      nlinarith [exp_pos 1]
    rw [mul_assoc, h21_eq]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h21_le _) zero_le_two).trans_eq ?_
    rw [← exp_nat_mul]; congr 2; ring

/-- Uniform sparse sample covariance concentration (`D_n`). -/
theorem uniform_sparse_empCov_concentration {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p m : ℕ → ℕ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    (hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂) (hp : Tendsto p atTop atTop)
    (hm : (fun n : ℕ ↦ (m n : ℝ) * Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    ∃ C_cov > 0, Tendsto (fun n : ℕ ↦ P₀.real {ω | ∃ s : Finset (Fin (p n)),
        s.Nonempty ∧ s.card ≤ m n ∧
          C_cov * Real.sqrt ((s.card : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) <
            ‖subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)‖}) atTop (𝓝 0) := by
  set K₂ : ℝ := max κ₂ 1; have hK₂ : 0 < K₂ := lt_of_lt_of_le one_pos (le_max_right κ₂ 1)
  refine ⟨30 * K₂, by positivity, squeeze_zero_norm' (a := fun n : ℕ ↦ 4 / ((p n : ℝ) ^ 2)) ?_
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hp)))⟩
  filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 21,
    hm.bound (by norm_num : (0 : ℝ) < 1 / 7)] with n hn hp21 hbd
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h21 : (21 : ℝ) ≤ p n := by exact_mod_cast hp21
  have hlogp : 0 < log (p n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < p n))
  have hmlog : (m n : ℝ) * log (p n : ℝ) ≤ (n : ℝ) / 7 := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hn_pos.le] at hbd; linarith
  refine (measureReal_exists_nonempty_finset_le (P₀ := P₀) (p := p n) (m := m n)
    (r := ((p n : ℝ) ^ 2)⁻¹)
    (E := fun s ↦ {ω | 30 * K₂ * sqrt ((s.card : ℝ) * log (p n : ℝ) / (n : ℝ)) <
      ‖subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)‖})
    (by positivity) (by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith)
    fun k hk s hs ↦ ?_).trans_eq (by rw [div_eq_mul_inv])
  have hsc : s.card = k := Finset.mem_powersetCard_univ.mp hs
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  set r_s : ℝ := (k : ℝ) * log (p n : ℝ) / (n : ℝ)
  have hr_s1 : 7 * r_s ≤ 1 := by
    dsimp [r_s]; rw [mul_div_assoc', div_le_one hn_pos]
    have hk_le : (k : ℝ) ≤ m n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    nlinarith [mul_le_mul_of_nonneg_right hk_le hlogp.le]
  have hr_le_sqrt : 7 * r_s ≤ sqrt (7 * r_s) := by
    rw [le_sqrt (by positivity) (by positivity)]; nlinarith [show 0 ≤ r_s by positivity]
  have hs7 : sqrt (7 * r_s) ≤ 3 * sqrt r_s := by
    rw [sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by rw [sqrt_le_iff]; norm_num) (sqrt_nonneg r_s)
  have hthresh : 5 * K₂ * (sqrt (7 * r_s) + 7 * r_s) ≤ 30 * K₂ * sqrt r_s := by nlinarith
  have hsub := measureReal_subMatrix_empCov_sub_gt_le hA2 hn s
    (by positivity : 0 ≤ 7 * (k : ℝ) * log (p n : ℝ))
  have hset : {ω | 30 * K₂ * sqrt ((s.card : ℝ) * log (p n : ℝ) / (n : ℝ)) <
        ‖subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)‖} ⊆
      {ω | 5 * max κ₂ 1 * (sqrt (7 * (k : ℝ) * log (p n : ℝ) / (n : ℝ)) +
          7 * (k : ℝ) * log (p n : ℝ) / (n : ℝ)) <
        ‖subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)‖} := fun ω hω ↦ by
    have hlt := hthresh.trans_lt (by simpa [hsc, r_s] using hω); dsimp [r_s, K₂] at hlt
    rw [show 7 * ((k : ℝ) * log (p n : ℝ) / (n : ℝ)) =
      7 * (k : ℝ) * log (p n : ℝ) / (n : ℝ) by ring] at hlt
    exact hlt
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono_fin hset).trans (hsub.trans (by rw [hsc])))
    (by positivity)).trans (sparse_tail_pow_le h21 k)

end Papers.arxiv_2412_05673
