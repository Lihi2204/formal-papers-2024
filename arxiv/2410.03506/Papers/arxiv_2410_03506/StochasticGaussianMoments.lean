module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.StochasticEstimation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Gaussian Linear Combinations and Bilinear Moment Engine

Gaussian law and moment infrastructure supporting the Section II-B Use-and-Then-Forget (UatF)
downlink derivation for `arXiv:2410.03506v1`:

1. **Proper complex Gaussian laws for real linear combinations**: exact identification of the
   distribution of real linear combinations of independent $\mathcal{CN}(0, \mathbf{I}_L)$ vectors
   via `complexToRealEuclidean` and `IsGaussian.ext_iff`, yielding the exact laws of MMSE channel
   estimates and estimation residuals on `CFMIMOOutcome`.
2. **Unified bilinear inner-product second- and fourth-moment engine**: exact expectation and
   variance of $\mathbf{y}^T \mathbf{x}^* - \alpha L v$ for $\mathbf{y} = \alpha \mathbf{x} +
   \mathbf{e}$ with independent $\mathbf{x} \sim \mathcal{CN}(0, v \mathbf{I}_L)$ and
   $\mathbf{e} \sim \mathcal{CN}(0, w \mathbf{I}_L)$ via
   `TauCeti.Probability.integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure`.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section LinearCombinationGaussian

private lemma posSemidef_realSmul_one {L : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef := by
  let A : Matrix (Fin L) (Fin L) ℂ := (Real.sqrt v : ℂ) • 1
  have hA : A * 1 * Aᴴ = (v : ℂ) • 1 := by simp [A, smul_smul, Real.mul_self_sqrt hv]
  rw [← hA]; exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same A

private lemma complexGaussianRealCovariance_realSmul_one {L : ℕ} (v : ℝ) (a b : Fin L ⊕ Fin L) :
    complexGaussianRealCovariance ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) a b =
      v * complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ) a b := by
  cases a <;> cases b <;> simp [Matrix.one_apply] <;> split_ifs <;> simp <;> ring

private lemma dotProduct_mulVec_complexGaussianRealCovariance_realSmul_one {L : ℕ} (v : ℝ)
    (x y : EuclideanSpace ℝ (Fin L ⊕ Fin L)) :
    x ⬝ᵥ complexGaussianRealCovariance ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) *ᵥ y =
      v * (x ⬝ᵥ complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ y) := by
  have hmat : complexGaussianRealCovariance ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      v • complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext a b; exact complexGaussianRealCovariance_realSmul_one v a b
  rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A real linear combination $\sum_i c_i \mathbf{Z}_i$ of mutually independent standard proper
complex Gaussian random vectors $\mathbf{Z}_i \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_L)$
has law $\mathcal{CN}(\mathbf{0}, (\sum_i c_i^2) \mathbf{I}_L)$. -/
theorem hasLaw_linearComb_properComplexGaussianMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] {L : ℕ} {Z : ι → Ω → Fin L → ℂ}
    (hlZ : ∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P)
    (hiZ : iIndepFun Z P) (c : ι → ℝ) :
    HasLaw (fun ω l ↦ ∑ i : ι, (c i : ℂ) * Z i ω l)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        (((∑ i : ι, c i ^ 2 : ℝ) : ℂ) • 1)) P := by
  classical
  have : IsProbabilityMeasure P := hiZ.isProbabilityMeasure
  let v : ℝ := ∑ i : ι, c i ^ 2
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let S_fun : Ω → Fin L → ℂ := fun ω l ↦ ∑ i : ι, (c i : ℂ) * Z i ω l
  let T : (ι → Fin L → ℂ) →L[ℝ] Fin L → ℂ := ∑ i : ι, c i • ContinuousLinearMap.proj i
  have hT (ω : Ω) : T (fun i ↦ Z i ω) = S_fun ω := by
    ext l; simp [T, S_fun, Complex.real_smul]
  have hS_gauss : HasGaussianLaw S_fun P := by
    simpa only [hT] using (hiZ.hasGaussianLaw fun i ↦ (hlZ i).hasGaussianLaw).map_fun T
  refine ⟨hS_gauss.aemeasurable, ?_⟩
  let e := TauCeti.complexToRealEuclidean (Fin L)
  apply e.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective
  change (P.map S_fun).map e =
    (properComplexGaussianMeasure (0 : Fin L → ℂ) ((v : ℂ) • 1)).map e
  rw [AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable
      hS_gauss.aemeasurable,
    map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have he_gauss : HasGaussianLaw (⇑e ∘ S_fun) P := hS_gauss.map_equiv e
  have : IsGaussian (P.map (⇑e ∘ S_fun)) := he_gauss.isGaussian_map
  have he_sum (ω : Ω) : e (S_fun ω) = ∑ i : ι, c i • e (Z i ω) := by
    have hS_eq : S_fun ω = ∑ i : ι, c i • Z i ω := by ext l; simp [S_fun, Complex.real_smul]
    rw [hS_eq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul e (c i) (Z i ω)
  have hZ_gauss (i : ι) : HasGaussianLaw (fun ω ↦ e (Z i ω)) P :=
    (hlZ i).hasGaussianLaw.map_equiv e
  have hZ_int (i : ι) : ∫ ω, e (Z i ω) ∂P = 0 := by
    have hlaw := (hlZ i).complexToRealEuclidean_properComplexGaussianMeasure
    rw [map_zero] at hlaw; exact integral_of_hasLaw_multivariateGaussian hlaw
  refine IsGaussian.ext_iff.mpr ⟨?_, ?_⟩
  · simp_rw [id_eq]
    rw [integral_id_multivariateGaussian, integral_map he_gauss.aemeasurable (by fun_prop)]
    simp_rw [Function.comp_def, he_sum]
    have hci (i : ι) : Integrable (fun ω ↦ c i • e (Z i ω)) P :=
      (hZ_gauss i).integrable.smul (c i)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hci i]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_smul, hZ_int i, smul_zero]
  · ext x y
    have hC_psd : ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef :=
      posSemidef_realSmul_one hv
    have hS_psd : (complexGaussianRealCovariance ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
        ).PosSemidef := (posSemidef_complexGaussianRealCovariance_iff _).mpr hC_psd
    rw [covarianceBilin_multivariateGaussian hS_psd,
      covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
      covariance_map (by fun_prop) (by fun_prop) he_gauss.aemeasurable]
    have hinner (ω : Ω) (w : EuclideanSpace ℝ (Fin L ⊕ Fin L)) :
        ⟪w, e (S_fun ω)⟫ = ∑ i : ι, c i * ⟪w, e (Z i ω)⟫ := by
      rw [he_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right w (e (Z i ω)) (c i)
    have hmem (i : ι) (w : EuclideanSpace ℝ (Fin L ⊕ Fin L)) :
        MemLp (fun ω ↦ c i * ⟪w, e (Z i ω)⟫) 2 P :=
      ((hZ_gauss i).map_fun (innerSL ℝ w)).memLp_two.const_mul (c i)
    simp_rw [Function.comp_def, hinner]
    rw [covariance_fun_sum_fun_sum (fun i ↦ hmem i x) (fun j ↦ hmem j y)]
    have hcov_pair (i j : ι) :
        cov[fun ω ↦ c i * ⟪x, e (Z i ω)⟫, fun ω ↦ c j * ⟪y, e (Z j ω)⟫; P] =
          if i = j then
            c i * c j * (x ⬝ᵥ complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ) *ᵥ y)
          else 0 := by
      rw [covariance_const_mul_left, covariance_const_mul_right]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hlaw := (hlZ i).complexToRealEuclidean_properComplexGaussianMeasure
        rw [map_zero] at hlaw
        have h1_psd : (complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef :=
          (posSemidef_complexGaussianRealCovariance_iff _).mpr Matrix.PosSemidef.one
        have heq : cov[fun ω ↦ ⟪x, e (Z i ω)⟫, fun ω ↦ ⟪y, e (Z i ω)⟫; P] =
            cov[fun z ↦ ⟪x, z⟫, fun z ↦ ⟪y, z⟫;
              multivariateGaussian 0 (complexGaussianRealCovariance 1)] := by
          rw [← hlaw.map_eq, covariance_map (by fun_prop) (by fun_prop) hlaw.aemeasurable]; rfl
        rw [heq, ← covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
          covarianceBilin_multivariateGaussian h1_psd]
        ring
      · simp only [hij, ↓reduceIte]
        have hind : (fun ω ↦ ⟪x, e (Z i ω)⟫) ⟂ᵢ[P] (fun ω ↦ ⟪y, e (Z j ω)⟫) := by
          have hfx : Measurable (fun z : Fin L → ℂ ↦ ⟪x, e z⟫) :=
            (innerSL ℝ x).continuous.measurable.comp e.continuous.measurable
          have hfy : Measurable (fun z : Fin L → ℂ ↦ ⟪y, e z⟫) :=
            (innerSL ℝ y).continuous.measurable.comp e.continuous.measurable
          exact (hiZ.indepFun hij).comp₀ (hlZ i).aemeasurable (hlZ j).aemeasurable
            hfx.aemeasurable hfy.aemeasurable
        rw [hind.covariance_eq_zero ((hZ_gauss i).map_fun (innerSL ℝ x)).memLp_two
          ((hZ_gauss j).map_fun (innerSL ℝ y)).memLp_two, mul_zero, mul_zero]
    simp_rw [hcov_pair]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq, ← Finset.sum_mul]
    exact (dotProduct_mulVec_complexGaussianRealCovariance_realSmul_one v x y).symm

end LinearCombinationGaussian

section DerivedMarginals

private noncomputable def pilotCoeffY {κ : Type*} (τ : ℕ) (p_ul : ℝ) (w : κ → ℝ) :
    Option κ → ℝ
  | none => 1
  | some k => Real.sqrt ((τ : ℝ) * p_ul) * Real.sqrt (w k)

private noncomputable def pilotCoeffC {κ : Type*} [DecidableEq κ] (w : κ → ℝ) (k : κ) :
    Option κ → ℝ
  | none => 0
  | some k' => if k' = k then Real.sqrt (w k) else 0

private noncomputable def pilotCoeffMMSE {κ : Type*} [Fintype κ] (τ : ℕ) (p_ul : ℝ)
    (w : κ → ℝ) (k : κ) : ℝ :=
  Real.sqrt ((τ : ℝ) * p_ul) * w k / ((τ : ℝ) * p_ul * (∑ t : κ, w t) + 1)

private def pilotFadingFamily {N U M : Type*} {K : M → Type*} {L τ : ℕ} (n : N) (v : Fin τ → ℂ)
    {κ : Type*} (fading : κ → CFMIMOOutcome N U M K L τ → Fin L → ℂ) :
    Option κ → CFMIMOOutcome N U M K L τ → Fin L → ℂ
  | none, ω => projectPilot (fun l s ↦ outcomePilotNoise ω n l s) v
  | some k, ω => fading k ω

private lemma pilotFadingFamily_pkg {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U]
    [Fintype M] [∀ m, Fintype (K m)] {L τ : ℕ} {μ_q : U → Measure ℂ} {μ_qmc : M → Measure ℂ}
    {μ_w : U → Measure ℂ} {μ_wmc : (Σ m : M, K m) → Measure ℂ}
    [∀ u, IsProbabilityMeasure (μ_q u)] [∀ m, IsProbabilityMeasure (μ_qmc m)]
    [∀ u, IsProbabilityMeasure (μ_w u)] [∀ mk, IsProbabilityMeasure (μ_wmc mk)]
    (n : N) (v : Fin τ → ℂ) (hv : pilotInner v v = 1)
    {κ : Type*} {idx : κ → CFMIMOPrimIndex N U M K} (hidx_inj : Function.Injective idx)
    (hidx_ne : ∀ k, idx k ≠ .inl (.inr (.inr n)))
    {fading : κ → CFMIMOOutcome N U M K L τ → Fin L → ℂ}
    (hlf : ∀ k, HasLaw (fading k) (properComplexGaussianMeasure 0 1)
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc))
    (hef : ∀ k ω, fading k ω = Sum.elim id (fun _ ↦ 0) (cfMIMOPrimRV (idx k) ω)) :
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∀ i, HasLaw (pilotFadingFamily n v fading i) (properComplexGaussianMeasure 0 1) P) ∧
    iIndepFun (pilotFadingFamily n v fading) P := by
  have hproj : Measurable (fun W : Matrix (Fin L) (Fin τ) ℂ ↦
      projectPilot (fun l s ↦ W l s) v) := by
    rw [show (fun W : Matrix (Fin L) (Fin τ) ℂ ↦ projectPilot (fun l s ↦ W l s) v) =
        fun W l ↦ ∑ s : Fin τ, W l s * v s by ext W l; exact projectPilot_apply _ _ l]
    exact Measurable.of_eval fun l ↦
      Finset.measurable_sum Finset.univ fun s _ ↦ Matrix.measurable_apply.mul_const _
  refine ⟨Option.rec
    (hasLaw_projectPilot_outcomePilotNoise_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc n v hv)
    hlf, ?_⟩
  let g : Option κ → CFMIMOPrimIndex N U M K
    | none => .inl (.inr (.inr n))
    | some k => idx k
  have hg : Function.Injective g := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (hidx_ne _ h.symm).elim
    · exact (hidx_ne _ h).elim
    · exact congrArg some (hidx_inj h)
  let hmap : Option κ → CFMIMOPrimVal L τ → (Fin L → ℂ)
    | none => Sum.elim (fun _ ↦ 0)
        (Sum.elim (fun W ↦ projectPilot (fun l s ↦ W l s) v) (fun _ ↦ 0))
    | some _ => Sum.elim id (fun _ ↦ 0)
  have hh : ∀ i, Measurable (hmap i) :=
    Option.rec (measurable_const.sumElim (hproj.sumElim measurable_const))
      fun _ ↦ measurable_id.sumElim measurable_const
  convert ((iIndepFun_allPrimitives_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc).precomp hg).comp
    hmap hh using 1
  funext i ω
  cases i with
  | none => simp [pilotFadingFamily, hmap, g]
  | some k => exact hef k ω

private lemma pilot_sum_sq_identities {κ : Type*} [Fintype κ] [DecidableEq κ] (τ : ℕ) (p_ul : ℝ)
    (w : κ → ℝ) (k : κ) (hp : 0 ≤ p_ul) (hw : ∀ t, 0 ≤ w t) :
    let d := (τ : ℝ) * p_ul * (∑ t : κ, w t) + 1
    let μ := pilotCoeffMMSE τ p_ul w k
    (∑ i : Option κ, (pilotCoeffY τ p_ul w i) ^ 2 = d) ∧
    (∑ i : Option κ, (μ * pilotCoeffY τ p_ul w i) ^ 2 = (τ : ℝ) * p_ul * w k ^ 2 / d) ∧
    (∑ i : Option κ, (pilotCoeffC w k i - μ * pilotCoeffY τ p_ul w i) ^ 2 =
      w k - (τ : ℝ) * p_ul * w k ^ 2 / d) := by
  intro d μ
  have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp
  have hsum_nn : 0 ≤ ∑ t : κ, w t := Finset.sum_nonneg fun t _ ↦ hw t
  have hy_sq : ∑ i : Option κ, (pilotCoeffY τ p_ul w i) ^ 2 = d := by
    rw [Fintype.sum_option]
    simp only [pilotCoeffY, one_pow, mul_pow, Real.sq_sqrt htp]
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [Real.sq_sqrt (hw t)], ← Finset.mul_sum, add_comm]
  have hcy : ∑ i : Option κ, pilotCoeffC w k i * pilotCoeffY τ p_ul w i =
      Real.sqrt ((τ : ℝ) * p_ul) * w k := by
    rw [Fintype.sum_option]
    simp only [pilotCoeffC, pilotCoeffY, zero_mul, zero_add, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [mul_left_comm, Real.mul_self_sqrt (hw k)]
  have horth : ∑ i : Option κ,
      (pilotCoeffC w k i - μ * pilotCoeffY τ p_ul w i) * pilotCoeffY τ p_ul w i = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← sq]
    dsimp only [μ, d]
    rw [hcy, hy_sq, pilotCoeffMMSE, div_mul_cancel₀ _ (ne_of_gt (by positivity)), sub_self]
  have hc_sq : ∑ i : Option κ, (pilotCoeffC w k i) ^ 2 = w k := by
    rw [Fintype.sum_option]; simp [pilotCoeffC, Real.sq_sqrt (hw k)]
  have hs2 : ∑ i : Option κ, (μ * pilotCoeffY τ p_ul w i) ^ 2 = (τ : ℝ) * p_ul * w k ^ 2 / d := by
    simp_rw [mul_pow, ← Finset.mul_sum, hy_sq]; dsimp only [μ, d]
    rw [pilotCoeffMMSE, div_pow, mul_pow, Real.sq_sqrt htp]
    field_simp [ne_of_gt (by positivity : 0 < (τ : ℝ) * p_ul * ∑ t, w t + 1)]
  refine ⟨hy_sq, hs2, ?_⟩
  have hsq : ∑ i : Option κ, (pilotCoeffC w k i - μ * pilotCoeffY τ p_ul w i) ^ 2 =
      ∑ i, (pilotCoeffC w k i ^ 2 - (μ * pilotCoeffY τ p_ul w i) ^ 2) -
        2 * μ * ∑ i, (pilotCoeffC w k i - μ * pilotCoeffY τ p_ul w i) * pilotCoeffY τ p_ul w i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq, horth, mul_zero, sub_zero, Finset.sum_sub_distrib, hc_sq, hs2]

section OutcomeMarginals

variable {N U M : Type*} {K : M → Type*} [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
  {L τ : ℕ} (μ_q : U → Measure ℂ) (μ_qmc : M → Measure ℂ) (μ_w : U → Measure ℂ)
  (μ_wmc : (Σ m : M, K m) → Measure ℂ) [∀ u, IsProbabilityMeasure (μ_q u)]
  [∀ m, IsProbabilityMeasure (μ_qmc m)] [∀ u, IsProbabilityMeasure (μ_w u)]
  [∀ mk, IsProbabilityMeasure (μ_wmc mk)] (p_ul : ℝ) (β : N → U → ℝ)
  (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (φ : U → Fin τ → ℂ) (φ_mc : M → Fin τ → ℂ)

private lemma unicast_pilot_lin [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) (u : U) :
    let Z := pilotFadingFamily n (φ u) fun (_ : Unit) ω ↦ outcomeUnicastFading ω n u
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) ∧ iIndepFun Z P ∧
    (∀ ω l, outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l =
      ∑ i, ((pilotCoeffMMSE τ p_ul (fun _ ↦ β n u) () * pilotCoeffY τ p_ul (fun _ ↦ β n u) i : ℝ)
        : ℂ) * Z i ω l) ∧
    (∀ ω l, outcomeUnicastChannel β ω n u l - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l
      = ∑ i, ((pilotCoeffC (fun _ ↦ β n u) () i -
        pilotCoeffMMSE τ p_ul (fun _ ↦ β n u) () * pilotCoeffY τ p_ul (fun _ ↦ β n u) i : ℝ) : ℂ)
        * Z i ω l) := by
  obtain ⟨hlZ, hiZ⟩ := pilotFadingFamily_pkg (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w)
    (μ_wmc := μ_wmc) n (φ u) (by simpa using h_orth.unicast_orth u u)
    (idx := fun _ : Unit ↦ .inl (.inl (n, u))) (fun _ _ _ ↦ rfl) (fun _ h ↦ by cases h)
    (fun _ ↦ hasLaw_outcomeUnicastFading_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc n u)
    (fun _ _ ↦ by simp)
  refine ⟨hlZ, hiZ, ?_, ?_⟩
  · intro ω l
    rw [outcomeUnicastChannelEst_def, unicastChannelEst_apply, outcomeUnicastPilotProj_def,
      outcomeReceivedPilot_def, projectPilot_unicast_eq p_ul _ _ φ φ_mc _ h_orth u l,
      Fintype.sum_option, add_comm]
    simp [pilotCoeffMMSE, pilotCoeffY, pilotFadingFamily, unicastMMSECoeff_def,
      outcomeUnicastChannel_def, Complex.ofReal_mul, mul_add, mul_assoc]
  · intro ω l
    rw [outcomeUnicastChannelEst_def, unicastChannelEst_apply, outcomeUnicastPilotProj_def,
      outcomeReceivedPilot_def, projectPilot_unicast_eq p_ul _ _ φ φ_mc _ h_orth u l,
      Fintype.sum_option]
    simp [pilotCoeffC, pilotCoeffMMSE, pilotCoeffY, pilotFadingFamily, unicastMMSECoeff_def,
      outcomeUnicastChannel_def, Complex.ofReal_sub, Complex.ofReal_mul]; ring

private lemma multicast_pilot_lin [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (n : N) (m : M) [DecidableEq (K m)] :
    let Z := pilotFadingFamily n (φ_mc m) fun k' ω ↦ outcomeMulticastFading ω m n k'
    let P := cfMIMOProbMeasure (N := N) (U := U) (M := M) (K := K) L τ μ_q μ_qmc μ_w μ_wmc
    (∀ i, HasLaw (Z i) (properComplexGaussianMeasure 0 1) P) ∧ iIndepFun Z P ∧
    (∀ ω l, outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m l =
      ∑ i, ((multicastGroupMMSECoeff (τ : ℝ) p_ul (lam_mc n m) *
        pilotCoeffY τ p_ul (lam_mc n m) i : ℝ) : ℂ) * Z i ω l) ∧
    (∀ k ω l, outcomeMulticastChannel lam_mc ω n m k l -
        outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l =
      ∑ i, ((pilotCoeffC (lam_mc n m) k i -
        pilotCoeffMMSE τ p_ul (lam_mc n m) k * pilotCoeffY τ p_ul (lam_mc n m) i : ℝ) : ℂ) *
        Z i ω l) := by
  obtain ⟨hlZ, hiZ⟩ := pilotFadingFamily_pkg (μ_q := μ_q) (μ_qmc := μ_qmc) (μ_w := μ_w)
    (μ_wmc := μ_wmc) n (φ_mc m) (by simpa using h_orth.multicast_orth m m)
    (idx := fun k' : K m ↦ .inl (.inr (.inl ⟨m, (n, k')⟩))) (fun a b h ↦ by cases h; rfl)
    (fun _ h ↦ by cases h)
    (fun k' ↦ hasLaw_outcomeMulticastFading_cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc m n k')
    (fun _ _ ↦ by simp)
  refine ⟨hlZ, hiZ, ?_, ?_⟩
  · intro ω l
    rw [outcomeMulticastGroupChannelEst_def, multicastGroupChannelEst_apply,
      outcomeMulticastPilotProj_def, outcomeReceivedPilot_def,
      projectPilot_multicast_eq p_ul _ _ φ φ_mc _ h_orth m l, Fintype.sum_option, add_comm]
    simp only [pilotCoeffY, pilotFadingFamily, Complex.ofReal_mul, mul_one,
      outcomeMulticastChannel_def, multicastChannelVec_apply]
    simp_rw [mul_add, Finset.mul_sum, mul_assoc]
  · intro k ω l
    rw [outcomeMulticastUserChannelEst_def, multicastUserChannelEst_apply,
      outcomeMulticastPilotProj_def, outcomeReceivedPilot_def,
      projectPilot_multicast_eq p_ul _ _ φ φ_mc _ h_orth m l, Fintype.sum_option]
    simp only [pilotCoeffC, pilotCoeffMMSE, pilotCoeffY, pilotFadingFamily,
      multicastUserMMSECoeff_def, outcomeMulticastChannel_def, multicastChannelVec_apply,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero, zero_mul, mul_one,
      apply_ite ((↑) : ℝ → ℂ), ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul,
      Finset.sum_sub_distrib]
    simp_rw [mul_add, Finset.mul_sum, mul_assoc]; ring

/-- Under `cfMIMOProbMeasure`, the unicast MMSE estimate $\mathbf{\hat{c}}_{n,u}$ has law
$\mathcal{CN}(\mathbf{0}, \gamma_{n,u} \mathbf{I}_L)$. -/
theorem hasLaw_outcomeUnicastChannelEst_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (n : N) (u : U) (hβ : 0 ≤ β n u) :
    HasLaw (fun ω : CFMIMOOutcome N U M K L τ ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((unicastEstVar (τ : ℝ) p_ul (β n u) : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  let Z := pilotFadingFamily (N := N) (U := U) (M := M) (K := K) (L := L) n (φ u)
    fun (_ : Unit) ω ↦ outcomeUnicastFading ω n u
  obtain ⟨hlZ, hiZ, hrep, _⟩ := unicast_pilot_lin (L := L) μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ
    φ_mc h_orth n u
  let c : Option Unit → ℝ := fun i ↦
    pilotCoeffMMSE τ p_ul (fun _ ↦ β n u) () * pilotCoeffY τ p_ul (fun _ ↦ β n u) i
  have hsum : ∑ i : Option Unit, c i ^ 2 = unicastEstVar (τ : ℝ) p_ul (β n u) := by
    have h := (pilot_sum_sq_identities τ p_ul (fun _ : Unit ↦ β n u) () hp (fun _ ↦ hβ)).2.1
    simpa [c, unicastEstVar_def] using h
  rw [show (fun ω ↦ outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u) =
      fun ω l ↦ ∑ i : Option Unit, (c i : ℂ) * Z i ω l from funext fun ω ↦ funext (hrep ω), ← hsum]
  exact hasLaw_linearComb_properComplexGaussianMeasure hlZ hiZ c

/-- Under `cfMIMOProbMeasure`, the unicast MMSE estimation residual
$\mathbf{\tilde{c}}_{n,u} = \mathbf{c}_{n,u} - \mathbf{\hat{c}}_{n,u}$ has law
$\mathcal{CN}(\mathbf{0}, (\beta_{n,u} - \gamma_{n,u}) \mathbf{I}_L)$. -/
theorem hasLaw_outcomeUnicastEstResidual_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (n : N) (u : U) (hβ : 0 ≤ β n u) :
    HasLaw (fun (ω : CFMIMOOutcome N U M K L τ) (l : Fin L) ↦
        outcomeUnicastChannel β ω n u l - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        (((β n u - unicastEstVar (τ : ℝ) p_ul (β n u) : ℝ) : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  let Z := pilotFadingFamily (N := N) (U := U) (M := M) (K := K) (L := L) n (φ u)
    fun (_ : Unit) ω ↦ outcomeUnicastFading ω n u
  obtain ⟨hlZ, hiZ, _, hrep⟩ := unicast_pilot_lin (L := L) μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ
    φ_mc h_orth n u
  let c : Option Unit → ℝ := fun i ↦
    pilotCoeffC (fun _ ↦ β n u) () i -
      pilotCoeffMMSE τ p_ul (fun _ ↦ β n u) () * pilotCoeffY τ p_ul (fun _ ↦ β n u) i
  have hsum : ∑ i : Option Unit, c i ^ 2 = β n u - unicastEstVar (τ : ℝ) p_ul (β n u) := by
    have h := (pilot_sum_sq_identities τ p_ul (fun _ : Unit ↦ β n u) () hp (fun _ ↦ hβ)).2.2
    simpa [c, unicastEstVar_def] using h
  rw [show (fun (ω : CFMIMOOutcome N U M K L τ) (l : Fin L) ↦
      outcomeUnicastChannel β ω n u l - outcomeUnicastChannelEst p_ul β lam_mc φ φ_mc ω n u l) =
      fun ω l ↦ ∑ i : Option Unit, (c i : ℂ) * Z i ω l from funext fun ω ↦ funext (hrep ω), ← hsum]
  exact hasLaw_linearComb_properComplexGaussianMeasure hlZ hiZ c

/-- Under `cfMIMOProbMeasure`, the aggregate multicast group MMSE estimate $\mathbf{\hat{t}}_{n,m}$
has law $\mathcal{CN}(\mathbf{0}, \zeta_{n,m} \mathbf{I}_L)$. -/
theorem hasLaw_outcomeMulticastGroupChannelEst_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (n : N) (m : M)
    (hlam : ∀ k, 0 ≤ lam_mc n m k) :
    HasLaw (fun ω : CFMIMOOutcome N U M K L τ ↦
        outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m) : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  classical
  let Z := pilotFadingFamily (N := N) (U := U) (M := M) (K := K) (L := L) n (φ_mc m)
    fun k' ω ↦ outcomeMulticastFading ω m n k'
  obtain ⟨hlZ, hiZ, hrep, _⟩ := multicast_pilot_lin (L := L) μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ
    φ_mc h_orth n m
  let c : Option (K m) → ℝ := fun i ↦
    multicastGroupMMSECoeff (τ : ℝ) p_ul (lam_mc n m) * pilotCoeffY τ p_ul (lam_mc n m) i
  have hsum :
      ∑ i : Option (K m), c i ^ 2 = multicastGroupEstVar (τ : ℝ) p_ul (lam_mc n m) := by
    have htp : 0 ≤ (τ : ℝ) * p_ul := mul_nonneg (Nat.cast_nonneg τ) hp
    have hsum_nn : 0 ≤ ∑ k : K m, lam_mc n m k := Finset.sum_nonneg fun t _ ↦ hlam t
    have hy_sq : ∑ i : Option (K m), (pilotCoeffY τ p_ul (lam_mc n m) i) ^ 2 =
        (τ : ℝ) * p_ul * (∑ k : K m, lam_mc n m k) + 1 := by
      rw [Fintype.sum_option, add_comm]
      simp only [pilotCoeffY, one_pow, mul_pow, Real.sq_sqrt htp]
      rw [Finset.sum_congr rfl fun t _ ↦ by rw [Real.sq_sqrt (hlam t)], ← Finset.mul_sum]
    simp_rw [c, mul_pow, ← Finset.mul_sum, hy_sq, multicastGroupMMSECoeff_def,
      multicastGroupEstVar_def]
    field_simp [ne_of_gt (by positivity : 0 < (τ : ℝ) * p_ul * (∑ t : K m, lam_mc n m t) + 1)]
  rw [show (fun ω ↦ outcomeMulticastGroupChannelEst p_ul β lam_mc φ φ_mc ω n m) =
      fun ω l ↦ ∑ i : Option (K m), (c i : ℂ) * Z i ω l from funext fun ω ↦ funext (hrep ω),
    ← hsum]
  exact hasLaw_linearComb_properComplexGaussianMeasure hlZ hiZ c

/-- Under `cfMIMOProbMeasure`, the individual multicast MMSE estimation residual
$\mathbf{\tilde{t}}_{n,m,k} = \mathbf{t}_{n,m,k} - \mathbf{\hat{t}}_{n,m,k}$ has law
$\mathcal{CN}(\mathbf{0}, (\lambda_{n,m,k} - \xi_{n,m,k}) \mathbf{I}_L)$. -/
theorem hasLaw_outcomeMulticastEstResidual_cfMIMOProbMeasure [DecidableEq U] [DecidableEq M]
    (h_orth : IsOrthonormalPilotBook φ φ_mc) (hp : 0 ≤ p_ul) (n : N) (m : M)
    (hlam : ∀ t, 0 ≤ lam_mc n m t) (k : K m) :
    HasLaw (fun (ω : CFMIMOOutcome N U M K L τ) (l : Fin L) ↦
        outcomeMulticastChannel lam_mc ω n m k l -
          outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        (((lam_mc n m k - multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k : ℝ) : ℂ) • 1))
      (cfMIMOProbMeasure L τ μ_q μ_qmc μ_w μ_wmc) := by
  classical
  let Z := pilotFadingFamily (N := N) (U := U) (M := M) (K := K) (L := L) n (φ_mc m)
    fun k' ω ↦ outcomeMulticastFading ω m n k'
  obtain ⟨hlZ, hiZ, _, hrep⟩ := multicast_pilot_lin (L := L) μ_q μ_qmc μ_w μ_wmc p_ul β lam_mc φ
    φ_mc h_orth n m
  let c : Option (K m) → ℝ := fun i ↦
    pilotCoeffC (lam_mc n m) k i -
      pilotCoeffMMSE τ p_ul (lam_mc n m) k * pilotCoeffY τ p_ul (lam_mc n m) i
  have hsum :
      ∑ i : Option (K m), c i ^ 2 =
        lam_mc n m k - multicastUserEstVar (τ : ℝ) p_ul (lam_mc n m) k := by
    have h := (pilot_sum_sq_identities τ p_ul (lam_mc n m) k hp hlam).2.2
    simpa [c, multicastUserEstVar_def] using h
  rw [show (fun (ω : CFMIMOOutcome N U M K L τ) (l : Fin L) ↦
      outcomeMulticastChannel lam_mc ω n m k l -
        outcomeMulticastUserChannelEst p_ul β lam_mc φ φ_mc ω n m k l) =
      fun ω l ↦ ∑ i : Option (K m), (c i : ℂ) * Z i ω l from funext fun ω ↦ funext (hrep k ω),
    ← hsum]
  exact hasLaw_linearComb_properComplexGaussianMeasure hlZ hiZ c

end OutcomeMarginals

end DerivedMarginals

section BilinearMomentEngine

/-- Every coordinate of a proper complex Gaussian random vector lies in $L^p(P)$ for $p < \infty$.
-/
theorem memLp_apply_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X : Ω → Fin L → ℂ} {m : Fin L → ℂ} {C : Matrix (Fin L) (Fin L) ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure m C) P) (l : Fin L) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ X ω l) p P := by
  have hm := memLp_apply_properComplexGaussianMeasure m C l p hp
  rwa [← hX.map_eq,
    memLp_map_measure_iff (measurable_pi_apply l).aestronglyMeasurable hX.aemeasurable] at hm

/-- Every coordinate of a centered proper complex Gaussian random vector has zero expectation. -/
theorem integral_apply_eq_zero_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℕ} {X : Ω → Fin L → ℂ} {C : Matrix (Fin L) (Fin L) ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure 0 C) P) (l : Fin L) :
    ∫ ω, X ω l ∂P = 0 := by
  change ∫ ω, ContinuousLinearMap.proj (R := ℝ) l (X ω) ∂P = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hX.hasGaussianLaw.integrable,
    ← integral_map (f := fun z : Fin L → ℂ ↦ z) hX.aemeasurable (by fun_prop),
    hX.map_eq, integral_id_properComplexGaussianMeasure, map_zero]

/-- The transpose inner product $\mathbf{Y}^T \mathbf{X}^*$ of two centered proper complex Gaussian
vectors lies in $L^2(P)$. -/
theorem memLp_vecTransposeMul_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℕ} {X Y : Ω → Fin L → ℂ} {C_X C_Y : Matrix (Fin L) (Fin L) ℂ}
    (hX : HasLaw X (properComplexGaussianMeasure 0 C_X) P)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 C_Y) P) :
    MemLp (fun ω ↦ vecTransposeMul (Y ω) (fun l ↦ star (X ω l))) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simp_rw [vecTransposeMul_def]
  refine memLp_finsetSum Finset.univ fun l _ ↦ ?_
  have hYl := memLp_apply_of_hasLaw_properComplexGaussian hY l 4 (by simp)
  have hXl := (memLp_apply_of_hasLaw_properComplexGaussian hX l 4 (by simp)).star
  exact hYl.fun_mul hXl

private lemma integral_mul_conj_self_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X : Ω → Fin L → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P) (l m : Fin L) :
    ∫ ω, X ω l * star (X ω m) ∂P = if l = m then (v : ℂ) else 0 := by
  have hm :
      AEStronglyMeasurable (fun z : Fin L → ℂ ↦ z l * star (z m)) (Measure.map X P) :=
    ((measurable_pi_apply l).mul
      (continuous_star.measurable.comp (measurable_pi_apply m))).aestronglyMeasurable
  rw [← integral_map hX.aemeasurable hm, hX.map_eq]
  simpa [Matrix.one_apply] using
    integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin L → ℂ)
      (posSemidef_realSmul_one hv) l m

/-- Mean of $\mathbf{y}^T \mathbf{x}^*$ when $\mathbf{y} = \alpha \mathbf{x} + \mathbf{e}$ with
independent $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, v\mathbf{I}_L)$ and
$\mathbf{e} \sim \mathcal{CN}(\mathbf{0}, w\mathbf{I}_L)$. -/
theorem integral_vecTransposeMul_add_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ}
    {X E : Ω → Fin L → ℂ} {v w : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P)
    (hE : HasLaw E (properComplexGaussianMeasure 0 ((w : ℂ) • 1)) P)
    (hXE : X ⟂ᵢ[P] E) (α : ℝ) :
    ∫ ω, vecTransposeMul (fun l ↦ (α : ℂ) * X ω l + E ω l) (fun l ↦ star (X ω l)) ∂P =
      (α * (L : ℝ) * v : ℂ) := by
  have hint_XX (l : Fin L) : Integrable (fun ω ↦ X ω l * star (X ω l)) P :=
    (memLp_apply_of_hasLaw_properComplexGaussian hX l 2 (by simp)).integrable_mul
      (memLp_apply_of_hasLaw_properComplexGaussian hX l 2 (by simp)).star
  have hint_EX (l : Fin L) : Integrable (fun ω ↦ E ω l * star (X ω l)) P :=
    (memLp_apply_of_hasLaw_properComplexGaussian hE l 2 (by simp)).integrable_mul
      (memLp_apply_of_hasLaw_properComplexGaussian hX l 2 (by simp)).star
  have hEX (l : Fin L) : ∫ ω, E ω l * star (X ω l) ∂P = 0 := by
    have hind : (fun ω ↦ E ω l) ⟂ᵢ[P] (fun ω ↦ star (X ω l)) :=
      hXE.symm.comp₀ hE.aemeasurable hX.aemeasurable (measurable_pi_apply l).aemeasurable
        (continuous_star.measurable.comp (measurable_pi_apply l)).aemeasurable
    rw [hind.integral_fun_mul_eq_mul_integral
      (memLp_apply_of_hasLaw_properComplexGaussian hE l 1 (by simp)).aestronglyMeasurable
      (memLp_apply_of_hasLaw_properComplexGaussian hX l 1 (by simp)).star.aestronglyMeasurable,
      integral_apply_eq_zero_of_hasLaw_properComplexGaussian hE l, zero_mul]
  have hint_sum (l : Fin L) :
      Integrable (fun ω ↦ (α : ℂ) * (X ω l * star (X ω l)) + E ω l * star (X ω l)) P :=
    ((hint_XX l).const_mul (α : ℂ)).add (hint_EX l)
  simp_rw [vecTransposeMul_def, add_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint_sum l]
  have hterm (l : Fin L) :
      ∫ ω, ((α : ℂ) * (X ω l * star (X ω l)) + E ω l * star (X ω l)) ∂P =
        ((α * v : ℝ) : ℂ) := by
    rw [integral_add ((hint_XX l).const_mul _) (hint_EX l), integral_const_mul,
      integral_mul_conj_self_of_hasLaw hv hX l l, hEX l]
    simp [Complex.ofReal_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Complex.ofReal_mul]
  push_cast; ring

private lemma integral_self_centered_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X : Ω → Fin L → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P) :
    let U : Ω → ℂ := fun ω ↦ vecTransposeMul (X ω) (fun l ↦ star (X ω l)) - ((L : ℝ) * v : ℂ)
    ∫ ω, U ω * star (U ω) ∂P = ((L : ℝ) * v ^ 2 : ℂ) := by
  intro U
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let S : Ω → ℂ := fun ω ↦ vecTransposeMul (X ω) (fun l ↦ star (X ω l))
  have hS_star (ω : Ω) : star (S ω) = S ω := by
    simp only [S, vecTransposeMul_def, star_sum, star_mul, star_star]
  have hU_star (ω : Ω) : star (U ω) = U ω := by
    dsimp only [U]
    rw [star_sub, show star (vecTransposeMul (X ω) fun l ↦ star (X ω l)) = S ω from hS_star ω]
    simp [S, Complex.conj_ofReal]
  have hS_mem : MemLp S 2 P := memLp_vecTransposeMul_of_hasLaw_properComplexGaussian hX hX
  have hS_int : Integrable S P := hS_mem.integrable one_le_two
  have hS_sq_int : Integrable (fun ω ↦ S ω * S ω) P := by
    simpa only [Pi.mul_def] using hS_mem.integrable_mul hS_mem
  have hint_XX (l : Fin L) : Integrable (fun ω ↦ X ω l * star (X ω l)) P :=
    (memLp_apply_of_hasLaw_properComplexGaussian hX l 2 (by simp)).integrable_mul
      (memLp_apply_of_hasLaw_properComplexGaussian hX l 2 (by simp)).star
  have hS_mean : ∫ ω, S ω ∂P = ((L : ℝ) * v : ℂ) := by
    simp_rw [S, vecTransposeMul_def]; rw [integral_finsetSum Finset.univ fun l _ ↦ hint_XX l]
    simp only [integral_mul_conj_self_of_hasLaw hv hX, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have hS_sq_mean : ∫ ω, S ω * S ω ∂P = (((L : ℝ) ^ 2 * v ^ 2 + (L : ℝ) * v ^ 2 : ℝ) : ℂ) := by
    have hprod (ω : Ω) : S ω * S ω =
        ∑ l : Fin L, ∑ m : Fin L, X ω l * star (X ω l) * X ω m * star (X ω m) := by
      simp only [S, vecTransposeMul_def]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have hx2 (k : Fin L) : MemLp (fun ω ↦ X ω k * star (X ω k)) 2 P :=
      (memLp_apply_of_hasLaw_properComplexGaussian hX k 4 (by simp)).fun_mul
        (memLp_apply_of_hasLaw_properComplexGaussian hX k 4 (by simp)).star
    have hterm_int (l m : Fin L) :
        Integrable (fun ω ↦ X ω l * star (X ω l) * X ω m * star (X ω m)) P := by
      simpa only [Pi.mul_def, mul_assoc] using (hx2 l).integrable_mul (hx2 m)
    have hterm_val (l m : Fin L) :
        ∫ ω, X ω l * star (X ω l) * X ω m * star (X ω m) ∂P =
          (v : ℂ) ^ 2 + (if l = m then (v : ℂ) ^ 2 else 0) := by
      have hm : AEStronglyMeasurable
          (fun z : Fin L → ℂ ↦ z l * star (z l) * z m * star (z m)) (Measure.map X P) :=
        (((measurable_pi_apply l).mul (continuous_star.measurable.comp (measurable_pi_apply l))).mul
          (measurable_pi_apply m)).mul
          (continuous_star.measurable.comp (measurable_pi_apply m)) |>.aestronglyMeasurable
      rw [← integral_map hX.aemeasurable hm, hX.map_eq]
      have hraw := TauCeti.Probability.integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure
        (0 : Fin L → ℂ) (posSemidef_realSmul_one hv)
        (![l, m] : Fin 2 → Fin L) (![l, m] : Fin 2 → Fin L)
      simp only [Pi.zero_apply, sub_zero] at hraw
      have hlhs :
          (fun z : Fin L → ℂ ↦
            (∏ i : Fin 2, z (![l, m] i)) * ∏ j : Fin 2, star (z (![l, m] j))) =
            fun z : Fin L → ℂ ↦ z l * star (z l) * z m * star (z m) := by
        ext z
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      let eqv : Bool ≃ (Fin 2 ≃ Fin 2) :=
        { toFun := fun b ↦ if b then Equiv.refl (Fin 2) else Equiv.swap 0 1
          invFun := fun e ↦ decide (e 0 = 0)
          left_inv := fun b ↦ by cases b <;> rfl
          right_inv := fun e ↦ by
            ext i
            have hne : (e 0).val ≠ (e 1).val := fun h ↦
              absurd (Fin.ext h) (e.injective.ne (by decide))
            by_cases h0 : e 0 = 0
            · have h0v : (e 0).val = 0 := congrArg Fin.val h0
              have h1 : e 1 = 1 := Fin.ext (by omega)
              fin_cases i <;> simp [h0, h1]
            · have h0v : (e 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
              have h0' : e 0 = 1 := Fin.ext (by omega)
              have h0v' : (e 0).val = 1 := congrArg Fin.val h0'
              have h1 : e 1 = 0 := Fin.ext (by omega)
              fin_cases i <;> simp [h0', h1] }
      have hrhs :
          ∑ e : Fin 2 ≃ Fin 2,
            ∏ i : Fin 2, ((v : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) (![l, m] i) (![l, m] (e i)) =
            (v : ℂ) ^ 2 + (if l = m then (v : ℂ) ^ 2 else 0) := by
        rw [← eqv.sum_comp, Fintype.sum_bool]
        dsimp only [eqv, Equiv.coe_fn_mk]
        simp only [↓reduceIte, Fin.prod_univ_two, Equiv.refl_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
        by_cases hlm : l = m <;> simp [hlm, Ne.symm, sq]
      rw [hlhs, hrhs] at hraw
      exact hraw
    simp_rw [hprod]
    rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ hterm_int l m]
    simp_rw [integral_finsetSum Finset.univ fun m _ ↦ hterm_int _ m, hterm_val]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hU_sq (ω : Ω) :
      U ω * star (U ω) = S ω * S ω - (2 * ((L : ℝ) * v : ℂ)) * S ω + ((L : ℝ) * v : ℂ) ^ 2 := by
    rw [hU_star]; dsimp only [U, S]; ring
  have hS_cmul_int : Integrable (fun ω ↦ (2 * ((L : ℝ) * v : ℂ)) * S ω) P := hS_int.const_mul _
  have hS_sub_int : Integrable (fun ω ↦ S ω * S ω - (2 * ((L : ℝ) * v : ℂ)) * S ω) P := by
    simpa only [Pi.sub_def] using hS_sq_int.sub hS_cmul_int
  simp_rw [hU_sq]
  rw [integral_add hS_sub_int (integrable_const _),
    integral_sub hS_sq_int hS_cmul_int, integral_const_mul, hS_sq_mean, hS_mean,
    integral_const, probReal_univ, one_smul]
  push_cast; ring

private lemma integral_indep_vecTransposeMul_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X E : Ω → Fin L → ℂ} {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P)
    (hE : HasLaw E (properComplexGaussianMeasure 0 ((w : ℂ) • 1)) P) (hXE : X ⟂ᵢ[P] E) :
    let V : Ω → ℂ := fun ω ↦ vecTransposeMul (E ω) (fun l ↦ star (X ω l))
    ∫ ω, V ω * star (V ω) ∂P = ((L : ℝ) * w * v : ℂ) := by
  intro V
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hexp (ω : Ω) :
      V ω * star (V ω) =
        ∑ l : Fin L, ∑ m : Fin L, (X ω m * star (X ω l)) * (E ω l * star (E ω m)) := by
    simp only [V, vecTransposeMul_def, star_sum, star_mul, star_star]; rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun m _ ↦ by ring
  have hXX_mem2 (l m : Fin L) : MemLp (fun ω ↦ X ω m * star (X ω l)) 2 P :=
    (memLp_apply_of_hasLaw_properComplexGaussian hX m 4 (by simp)).fun_mul
      (memLp_apply_of_hasLaw_properComplexGaussian hX l 4 (by simp)).star
  have hEE_mem2 (l m : Fin L) : MemLp (fun ω ↦ E ω l * star (E ω m)) 2 P :=
    (memLp_apply_of_hasLaw_properComplexGaussian hE l 4 (by simp)).fun_mul
      (memLp_apply_of_hasLaw_properComplexGaussian hE m 4 (by simp)).star
  have hterm_int (l m : Fin L) :
      Integrable (fun ω ↦ (X ω m * star (X ω l)) * (E ω l * star (E ω m))) P := by
    simpa only [Pi.mul_def] using (hXX_mem2 l m).integrable_mul (hEE_mem2 l m)
  have hterm_val (l m : Fin L) :
      ∫ ω, (X ω m * star (X ω l)) * (E ω l * star (E ω m)) ∂P =
        if l = m then ((w * v : ℝ) : ℂ) else 0 := by
    have hind : ((fun z : Fin L → ℂ ↦ z m * star (z l)) ∘ X) ⟂ᵢ[P]
        ((fun z : Fin L → ℂ ↦ z l * star (z m)) ∘ E) :=
      hXE.comp₀ hX.aemeasurable hE.aemeasurable
        ((measurable_pi_apply m).mul (continuous_star.measurable.comp
          (measurable_pi_apply l))).aemeasurable
        ((measurable_pi_apply l).mul (continuous_star.measurable.comp
          (measurable_pi_apply m))).aemeasurable
    change (fun ω ↦ X ω m * star (X ω l)) ⟂ᵢ[P] (fun ω ↦ E ω l * star (E ω m)) at hind
    rw [hind.integral_fun_mul_eq_mul_integral (hXX_mem2 l m).aestronglyMeasurable
      (hEE_mem2 l m).aestronglyMeasurable, integral_mul_conj_self_of_hasLaw hv hX m l,
      integral_mul_conj_self_of_hasLaw hw hE l m]
    by_cases hlm : l = m
    · subst hlm; simp [Complex.ofReal_mul, mul_comm]
    · simp [hlm, Ne.symm hlm]
  simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun l _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ hterm_int l m]
  simp_rw [integral_finsetSum Finset.univ fun m _ ↦ hterm_int _ m, hterm_val]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_mul]; push_cast; ring

/-- Unified second/fourth-moment inner-product variance identity: for independent
$\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, v\mathbf{I}_L)$ and
$\mathbf{e} \sim \mathcal{CN}(\mathbf{0}, w\mathbf{I}_L)$ and any $\alpha \in \mathbb{R}$,
$\mathbb{E}[|(\alpha \mathbf{x} + \mathbf{e})^T \mathbf{x}^* - \alpha L v|^2] =
L (\alpha^2 v + w) v$. -/
theorem integral_normSq_vecTransposeMul_add_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X E : Ω → Fin L → ℂ} {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P)
    (hE : HasLaw E (properComplexGaussianMeasure 0 ((w : ℂ) • 1)) P)
    (hXE : X ⟂ᵢ[P] E) (α : ℝ) :
    ∫ ω, Complex.normSq
        (vecTransposeMul (fun l ↦ (α : ℂ) * X ω l + E ω l) (fun l ↦ star (X ω l)) -
          (α * (L : ℝ) * v : ℂ)) ∂P =
      (L : ℝ) * (α ^ 2 * v + w) * v := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let U : Ω → ℂ := fun ω ↦ vecTransposeMul (X ω) (fun l ↦ star (X ω l)) - ((L : ℝ) * v : ℂ)
  let V : Ω → ℂ := fun ω ↦ vecTransposeMul (E ω) (fun l ↦ star (X ω l))
  have hU_mem4 : MemLp U 4 P := by
    simp_rw [U, vecTransposeMul_def]
    exact MemLp.sub (memLp_finsetSum Finset.univ fun l _ ↦
      (memLp_apply_of_hasLaw_properComplexGaussian hX l 8 (by simp)).fun_mul
        (memLp_apply_of_hasLaw_properComplexGaussian hX l 8 (by simp)).star) (memLp_const _)
  have hU_mem2 : MemLp U 2 P := hU_mem4.mono_exponent (by norm_num)
  have hV_mem2 : MemLp V 2 P := memLp_vecTransposeMul_of_hasLaw_properComplexGaussian hX hE
  have hsplit (ω : Ω) :
      vecTransposeMul (fun l ↦ (α : ℂ) * X ω l + E ω l) (fun l ↦ star (X ω l)) -
          (α * (L : ℝ) * v : ℂ) = (α : ℂ) * U ω + V ω := by
    simp only [U, V, vecTransposeMul_def, add_mul, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
    push_cast; ring_nf
  have hnormSq_eq (ω : Ω) :
      Complex.normSq ((α : ℂ) * U ω + V ω) =
        RCLike.re (((α ^ 2 : ℝ) : ℂ) * (U ω * star (U ω)) + (α : ℂ) * (U ω * star (V ω)) +
          (α : ℂ) * (V ω * star (U ω)) + V ω * star (V ω)) := by
    rw [RCLike.re_eq_complex_re, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    congr 1; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_pow, Complex.star_def]
    ring
  have hUU : ∫ ω, U ω * star (U ω) ∂P = ((L : ℝ) * v ^ 2 : ℂ) :=
    integral_self_centered_normSq hv hX
  have hUV : ∫ ω, U ω * star (V ω) ∂P = 0 := by
    have hexp (ω : Ω) : U ω * star (V ω) = ∑ l : Fin L, (U ω * X ω l) * star (E ω l) := by
      simp only [V, vecTransposeMul_def, star_sum, star_mul, star_star, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hUX_meas (l : Fin L) : Measurable (fun z : Fin L → ℂ ↦
        (vecTransposeMul z (fun j ↦ star (z j)) - ((L : ℝ) * v : ℂ)) * z l) := by
      simp_rw [vecTransposeMul_def]
      exact ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).mul (continuous_star.measurable.comp (measurable_pi_apply j))).sub
        measurable_const).mul (measurable_pi_apply l)
    have hUX_mem2 (l : Fin L) : MemLp (fun ω ↦ U ω * X ω l) 2 P :=
      hU_mem4.fun_mul (memLp_apply_of_hasLaw_properComplexGaussian hX l 4 (by simp))
    have hE_mem2 (l : Fin L) : MemLp (fun ω ↦ star (E ω l)) 2 P :=
      (memLp_apply_of_hasLaw_properComplexGaussian hE l 2 (by simp)).star
    have hterm_zero (l : Fin L) : ∫ ω, (U ω * X ω l) * star (E ω l) ∂P = 0 := by
      have hind : ((fun z : Fin L → ℂ ↦
            (vecTransposeMul z (fun j ↦ star (z j)) - ((L : ℝ) * v : ℂ)) * z l) ∘ X) ⟂ᵢ[P]
            ((fun z : Fin L → ℂ ↦ star (z l)) ∘ E) :=
        hXE.comp₀ hX.aemeasurable hE.aemeasurable (hUX_meas l).aemeasurable
          (continuous_star.measurable.comp (measurable_pi_apply l)).aemeasurable
      change (fun ω ↦ U ω * X ω l) ⟂ᵢ[P] (fun ω ↦ star (E ω l)) at hind
      rw [hind.integral_fun_mul_eq_mul_integral (hUX_mem2 l).aestronglyMeasurable
        (hE_mem2 l).aestronglyMeasurable]
      simp_rw [Complex.star_def]
      rw [integral_conj, integral_apply_eq_zero_of_hasLaw_properComplexGaussian hE l,
        map_zero, mul_zero]
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun l _ ↦ by
      simpa only [Pi.mul_def] using (hUX_mem2 l).integrable_mul (hE_mem2 l)]
    exact Finset.sum_eq_zero fun l _ ↦ hterm_zero l
  have hVU : ∫ ω, V ω * star (U ω) ∂P = 0 := by
    have hconj : (fun ω ↦ V ω * star (U ω)) = fun ω ↦ star (U ω * star (V ω)) := by
      ext ω; simp [star_mul, mul_comm]
    have hUV' : ∫ ω, U ω * (starRingEnd ℂ) (V ω) ∂P = 0 := by
      simpa only [Complex.star_def] using hUV
    rw [hconj]; simp_rw [Complex.star_def]; rw [integral_conj, hUV', map_zero]
  have hVV : ∫ ω, V ω * star (V ω) ∂P = ((L : ℝ) * w * v : ℂ) :=
    integral_indep_vecTransposeMul_normSq hv hw hX hE hXE
  simp_rw [hsplit, hnormSq_eq]
  have mul_conj_int {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
      Integrable (fun ω ↦ f ω * star (g ω)) P := by
    simpa only [Pi.mul_def, Pi.star_apply] using hf.integrable_mul hg.star
  have add_int {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P) :
      Integrable (fun ω ↦ f ω + g ω) P := hf.add hg
  have h1 := (mul_conj_int hU_mem2 hU_mem2).const_mul ((α ^ 2 : ℝ) : ℂ)
  have h2 := (mul_conj_int hU_mem2 hV_mem2).const_mul (α : ℂ)
  have h3 := (mul_conj_int hV_mem2 hU_mem2).const_mul (α : ℂ)
  have hVV_int := mul_conj_int hV_mem2 hV_mem2
  have h12 := add_int h1 h2
  have h123 := add_int h12 h3
  have hint_all := add_int h123 hVV_int
  rw [integral_re hint_all, integral_add h123 hVV_int, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, hUU, hUV, hVU, hVV]
  rw [show ((α ^ 2 : ℝ) : ℂ) * ((L : ℝ) * v ^ 2 : ℂ) + (α : ℂ) * 0 + (α : ℂ) * 0 +
      ((L : ℝ) * w * v : ℂ) = (((L : ℝ) * (α ^ 2 * v + w) * v : ℝ) : ℂ) by push_cast; ring,
    RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- Independent special case ($\alpha = 0$) of `integral_vecTransposeMul_add_eq`:
$\mathbb{E}[\mathbf{e}^T \mathbf{x}^*] = 0$. -/
theorem integral_vecTransposeMul_indep_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X E : Ω → Fin L → ℂ} {v w : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P)
    (hE : HasLaw E (properComplexGaussianMeasure 0 ((w : ℂ) • 1)) P)
    (hXE : X ⟂ᵢ[P] E) :
    ∫ ω, vecTransposeMul (E ω) (fun l ↦ star (X ω l)) ∂P = 0 := by
  simpa using integral_vecTransposeMul_add_eq hv hX hE hXE 0

/-- Independent special case ($\alpha = 0$) of `integral_normSq_vecTransposeMul_add_sub_eq`:
$\mathbb{E}[|\mathbf{e}^T \mathbf{x}^*|^2] = L w v$. -/
theorem integral_normSq_vecTransposeMul_indep_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {X E : Ω → Fin L → ℂ} {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hX : HasLaw X (properComplexGaussianMeasure 0 ((v : ℂ) • 1)) P)
    (hE : HasLaw E (properComplexGaussianMeasure 0 ((w : ℂ) • 1)) P)
    (hXE : X ⟂ᵢ[P] E) :
    ∫ ω, Complex.normSq (vecTransposeMul (E ω) (fun l ↦ star (X ω l))) ∂P = (L : ℝ) * w * v := by
  simpa using integral_normSq_vecTransposeMul_add_sub_eq hv hw hX hE hXE 0

end BilinearMomentEngine

end Papers.arxiv_2410_03506

end
