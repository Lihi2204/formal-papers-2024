module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_15678.ErrorBounds
public import Papers.arxiv_2403_15678.SyntheticBenchmark

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bias-Gain $L^2(\mu_\rho)$ Norms and Sharpness of the Biased GPR Error Bound

Regime analysis of the GPR bias-gain norm $\|V \circ \widehat{W}_1^\top\|_{2,\rho}$ in Section 3.1
(`\label{thm:errbound2}`) of `arXiv:2403.15678v1`, formalized in Lean under standard Lean axioms:

1. **Single-point unit-gain regime ($s = 1$)**: for any probability density $\rho \ge 0$ with
   $\int \rho = 1$ and `ActiveSubspace.squaredExpKernel` ($\theta \ge 0$),
   $\|V \circ \widehat{W}_1^\top\|_{2,\rho} \le 1$, so the unscaled $+\,\beta$ bound holds via
   `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_gain_le_one`.
2. **Two-point supercritical-gain regime ($s = 2$) and genuine-carrier counterexample**: on
   `ActiveSubspace.luneauSynDomain` ($[-1, 1]^2$, $D = 2$, $d = 1$, $N = 1$, $s = 2$,
   $y_{\mathrm{tr}} = \{-1, 1\}$, $\theta = \log(4 / 3) > 0$), precision row-sum nonnegativity
   (`ActiveSubspace.HasNonnegPrecisionRowSums`) holds for all $\sigma \in \mathbb{R}$, yet
   $\|V \circ W_1^\top\|_{2,\rho} \ge 512 / 507 > 1$ whenever $\sigma^2 \le 1 / 256$, so the
   unscaled $+\,\beta$ bound fails for sufficiently large $\beta > 0$ at both $\sigma = 0$ and
   $\sigma = 1 / 16$.

## Main declarations

* `ActiveSubspace.normL2Rho_gprBiasGain_fin_one_le_one`.
* `ActiveSubspace.exists_counterexample_biasedGpr_errbound_without_gain_norm`.

## Source correspondence

* Section 3.1 (`\label{thm:errbound2}`, `draft.tex:272-294` of `arXiv:2403.15678v1`):
  `ActiveSubspace.normL2Rho_gprBiasGain_fin_one_le_one`,
  `ActiveSubspace.exists_counterexample_biasedGpr_errbound_without_gain_norm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Matrix Real Topology ENNReal

namespace Papers.arxiv_2403_15678
namespace ActiveSubspace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Orth[" D "]" => Matrix.orthogonalGroup (Fin D) ℝ
local notation "eSing" => EuclideanSpace.single
local notation "evAll" => Eventually.of_forall
local notation "rMeas" => rhoMeasure
local notation "nL2" => normL2Rho
local notation "gCov" => gradCovMatrix
local notation "mDens" => marginalActiveDensity
local notation "cDens" => condInactiveDensity
local notation "jDens" => jointDensity
local notation "aProj" => activeProj
local notation "recX" => reconstruct
local notation "sExp" => squaredExpKernel
local notation "kMat" => kernelMatrix
local notation "nPrec" => ngprPrecision
local notation "bGain" => gprBiasGain
local notation "bMean" => biasedGprMean
local notation "uDens" => uniformDensityOn
local notation "uDens_nn" => uniformDensityOn_nonneg
local notation "uDens_int" => integrable_uniformDensityOn
local notation "uDens_one" => integral_uniformDensityOn
local notation "cMeas" => condInactiveMeasure
local notation "rL2" => rmseRho
local notation "synDom" => luneauSynDomain
local notation "synRho" => luneauSynDensity

/-! ### 1. Unit Bias-Gain Norm for $s = 1$ -/

section UnitGainFinOne
variable {d D : ℕ}

/-- **Unit bias-gain bound for $s = 1$ with `ActiveSubspace.squaredExpKernel`** (`0 ≤ θ`). -/
theorem normL2Rho_gprBiasGain_fin_one_le_one (hd : d ≤ D) (What : Matrix (Fin D) (Fin D) ℝ)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x = 1)
    (yTr : Fin 1 → EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 ≤ θ) (σ : ℝ) :
    normL2Rho ρ (fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd What x)) ≤ 1 := by
  have hρ_i : Integrable ρ volume := by by_contra hni; linarith [integral_undef hni]
  let A : Matrix (Fin 1) (Fin 1) ℝ := kMat (sExp θ) yTr + (σ ^ 2) • 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 + σ ^ 2)⁻¹
  have hpos : 0 < 1 + σ ^ 2 := by positivity
  have hAB : A * B = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [A, B, Matrix.mul_apply, mul_inv_cancel₀ hpos.ne']
  have hle : ∀ x, 0 ≤ bGain (sExp θ) yTr σ (aProj hd What x) ∧
      bGain (sExp θ) yTr σ (aProj hd What x) ≤ 1 := fun x ↦ by
    rw [gprBiasGain_eq_sum_rowSums, Fin.sum_univ_one, Fin.sum_univ_one, ngprPrecision_def]
    change 0 ≤ sExp θ _ _ * A⁻¹ 0 0 ∧ sExp θ _ _ * A⁻¹ 0 0 ≤ 1
    rw [Matrix.inv_eq_right_inv hAB]; simp only [B, Matrix.of_apply]
    exact ⟨mul_nonneg (squaredExpKernel_pos θ _ _).le (inv_nonneg.mpr hpos.le),
      (mul_le_mul (squaredExpKernel_le_one hθ _ _)
        (inv_le_one_of_one_le₀ (by linarith [sq_nonneg σ]))
        (inv_nonneg.mpr hpos.le) zero_le_one).trans_eq (one_mul 1)⟩
  have hcont := ((continuous_gprBiasGain_squaredExpKernel θ yTr σ).comp
    (aProj hd What).continuous).pow 2
  have hint := hρ_i.bdd_mul (c := 1) hcont.aestronglyMeasurable (evAll fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ (hle x).1 (hle x).2 2)
  rw [normL2Rho_def, Real.sqrt_le_one]
  exact (integral_mono hint hρ_i fun x ↦ mul_le_of_le_one_left (hρ_nn x)
    (by simpa using pow_le_pow_left₀ (hle x).1 (hle x).2 2)).trans_eq hρ_int

end UnitGainFinOne

/-! ### 2. Intended-Domain Instantiation and Counterexample Without Gain Norm -/

section Counterexample

private theorem ae_mem_of_rho_eq_zero {m : ℕ} {q : Euc[m] → ℝ} {S : Set Euc[m]}
    (hS : MeasurableSet S) (h0 : ∀ x ∉ S, q x = 0) : ∀ᵐ x ∂(rMeas q), x ∈ S := by
  rw [ae_iff, show {a | a ∉ S} = Sᶜ from rfl, rhoMeasure_def, withDensity_apply _ hS.compl,
    lintegral_congr_ae (g := 0) ((ae_restrict_mem hS.compl).mono fun x hx ↦ by simp [h0 x hx])]
  simp

private theorem exists_bound_of_continuous {D : ℕ} {X : Set Euc[D]} (hX_bdd : Bornology.IsBounded X)
    {g : Euc[D] → ℝ} (hg : Continuous g) : ∃ C ≥ 0, ∀ x ∈ X, |g x| ≤ C := by
  obtain ⟨M, hM⟩ := hX_bdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max 0 M, le_max_left 0 M, fun x hx ↦
    (Real.norm_eq_abs (g x) ▸ hM x (subset_closure hx)).trans (le_max_right 0 M)⟩

private theorem memLp_rhoMeasure_of_continuous {D : ℕ} {X : Set Euc[D]} (hX_meas : MeasurableSet X)
    (hX_bdd : Bornology.IsBounded X) (hX_pos : 0 < volume X) {g : Euc[D] → ℝ} (hg : Continuous g) :
    MemLp g 2 (rMeas (uDens X)) := by
  have : IsProbabilityMeasure (rMeas (uDens X)) :=
    isProbabilityMeasure_rhoMeasure (uDens_nn X) (uDens_one hX_meas hX_bdd hX_pos)
  obtain ⟨C, _, hgC⟩ := exists_bound_of_continuous hX_bdd hg
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_mem_of_rho_eq_zero hX_meas fun x hx ↦ by simp [uniformDensityOn_def, hx]).mono
      fun x hx ↦ Real.norm_eq_abs (g x) ▸ hgC x hx)

private theorem memLp_const_omega_of_continuous {Ω : Type*} [MeasurableSpace Ω] {D : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Set Euc[D]} (hX_meas : MeasurableSet X)
    (hX_bdd : Bornology.IsBounded X) (hX_pos : 0 < volume X) {g : Euc[D] → ℝ} (hg : Continuous g) :
    MemLp (uncurry fun (_ : Ω) x ↦ g x) 2 (P.prod (rMeas (uDens X))) := by
  have : IsProbabilityMeasure (rMeas (uDens X)) :=
    isProbabilityMeasure_rhoMeasure (uDens_nn X) (uDens_one hX_meas hX_bdd hX_pos)
  exact (memLp_rhoMeasure_of_continuous hX_meas hX_bdd hX_pos hg).comp_snd P

private theorem synDom_geom_and_sep :
    Convex ℝ synDom ∧ MeasurableSet synDom ∧ Bornology.IsBounded synDom ∧ volume synDom = 4 ∧
      synRho = uDens synDom ∧ ∀ g h : ℝ → ℝ, (∫ x, g (x 0) * h (x 1) * synRho x) =
        (1 / 4 : ℝ) * ((∫ a in (-1 : ℝ)..1, g a) * ∫ b in (-1 : ℝ)..1, h b) := by
  classical
  have hconv : Convex ℝ synDom := fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_Icc (-1) 1 hx.1 hy.1 ha hb hab, convex_Icc (-1) 1 hx.2 hy.2 ha hb hab⟩
  have hclosed : IsClosed synDom := (isClosed_Icc.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have hbdd : Bornology.IsBounded synDom := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by
      rw [← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2])
  let e : Euc[2] ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) = synDom := by
    ext x; simp [e, mem_luneauSynDomain_iff]; tauto
  have hvol : volume synDom = 4 := by
    rw [← hpre, he.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Icc, show (1 - (-1) : ℝ) = 2 by norm_num]; norm_num
  refine ⟨hconv, hclosed.measurableSet, hbdd, hvol,
    by ext x; simp [luneauSynDensity_def, uniformDensityOn_def, Measure.real, hvol], fun g h ↦ ?_⟩
  rw [show (fun x : Euc[2] ↦ g (x 0) * h (x 1) * synRho x) =
      fun x ↦ (1 / 4 : ℝ) * Set.indicator synDom (fun y ↦ g (y 0) * h (y 1)) x by
    ext x; by_cases hx : x ∈ synDom <;> simp [luneauSynDensity_def, hx]; ring,
    integral_const_mul, integral_indicator hclosed.measurableSet, ← hpre]
  change (1 / 4 : ℝ) * (∫ x in e ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1),
    g (e x).1 * h (e x).2) = _
  rw [he.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ ↦ g p.1 * h p.2) _,
    setIntegral_prod_mul]
  simp only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem synDom_rec_and_cond (hd : 1 ≤ 2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1; let ρ₀ := uDens synDom
    let P : Measure (Fin 1 → Euc[2 - 1]) := Measure.pi fun _ : Fin 1 ↦ cMeas hd W ρ₀ 0
    (∀ y z, recX hd W y z 0 = y 0) ∧ (∀ y z, recX hd W y z 1 = z (0 : Fin (2 - 1))) ∧
      (∀ x, aProj hd W x 0 = x 0) ∧ IsProbabilityMeasure (cMeas hd W ρ₀ 0) ∧
      ∀ y, 0 < mDens hd W ρ₀ y →
        Measure.map (fun ω ↦ ω) P = Measure.pi fun _ : Fin 1 ↦ cMeas hd W ρ₀ y := by
  intro W ρ₀ P; obtain ⟨_, hmeas, hbdd, hvol, _, _⟩ := synDom_geom_and_sep
  have hvol_pos : 0 < volume synDom := by rw [hvol]; norm_num
  have hW : W ∈ Orth[2] := one_mem _
  have hrec0 : ∀ y z, recX hd W y z 0 = y 0 := fun y z ↦ by
    simp [reconstruct_def, W, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fin.ext_iff]
  have hrec1 : ∀ y z, recX hd W y z 1 = z (0 : Fin (2 - 1)) := fun y z ↦ by
    simp [reconstruct_def, W, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fin.ext_iff]
  have hproj0 : ∀ x, aProj hd W x 0 = x 0 := fun x ↦
    (hrec0 _ _).symm.trans (congrArg (fun v : Euc[2] ↦ v 0) (reconstruct_proj_eq hd hW x))
  have h0_mem : (0 : Euc[1]) 0 ∈ Set.Icc (-1 : ℝ) 1 := by change (0 : ℝ) ∈ _; norm_num
  have hmem_rec : ∀ (y : Euc[1]) z, recX hd W y z ∈ synDom ↔
      y 0 ∈ Set.Icc (-1) 1 ∧ z (0 : Fin (2 - 1)) ∈ Set.Icc (-1) 1 :=
    fun y z ↦ by simp [mem_luneauSynDomain_iff, hrec0, hrec1]
  have hJ_in : ∀ {y}, y 0 ∈ Set.Icc (-1) 1 → jDens hd W ρ₀ y = jDens hd W ρ₀ 0 := fun hy_in ↦ by
    ext z; dsimp only [jointDensity_def, ρ₀, uniformDensityOn_def]
    by_cases hz : z (0 : Fin (2 - 1)) ∈ Set.Icc (-1) 1
    · rw [Set.indicator_of_mem ((hmem_rec _ z).mpr ⟨hy_in, hz⟩),
        Set.indicator_of_mem ((hmem_rec 0 z).mpr ⟨h0_mem, hz⟩)]
    · rw [Set.indicator_of_notMem fun h ↦ hz ((hmem_rec _ z).mp h).2,
        Set.indicator_of_notMem fun h ↦ hz ((hmem_rec 0 z).mp h).2]
  have hJ_out : ∀ {y}, y 0 ∉ Set.Icc (-1) 1 → jDens hd W ρ₀ y = 0 := fun hy_out ↦ by
    ext z; dsimp only [jointDensity_def, ρ₀, uniformDensityOn_def, Pi.zero_apply]
    rw [Set.indicator_of_notMem fun h ↦ hy_out ((hmem_rec _ z).mp h).1, mul_zero]
  have hm0 : 0 < mDens hd W ρ₀ 0 := by
    by_contra hnp
    have hm_zero := le_antisymm (not_lt.mp hnp) (integral_nonneg fun _ ↦ uDens_nn _ _)
    have hall : ∀ y, mDens hd W ρ₀ y = 0 := fun y ↦ by
      by_cases hy : y 0 ∈ Set.Icc (-1) 1
      · rw [marginalActiveDensity_def, hJ_in hy, ← marginalActiveDensity_def, hm_zero]
      · simp [marginalActiveDensity_def, hJ_out hy]
    have h1 := (integral_marginalActiveDensity hd hW (ρ := ρ₀) (uDens_nn _)
      (uDens_int hmeas hbdd)).trans (uDens_one hmeas hbdd hvol_pos)
    simp_rw [hall, integral_zero] at h1; norm_num at h1
  refine ⟨hrec0, hrec1, hproj0, isProbabilityMeasure_condInactiveMeasure hd W (uDens_nn _) hm0,
    fun y hy ↦ ?_⟩
  have hy_in : y 0 ∈ Set.Icc (-1) 1 := by
    by_contra hnm; simp [marginalActiveDensity_def, hJ_out hnm] at hy
  have hce : cMeas hd W ρ₀ y = cMeas hd W ρ₀ 0 := by
    simp [condInactiveMeasure_def, condInactiveDensity_def, marginalActiveDensity_def, hJ_in hy_in]
  simp [P, hce]

private theorem synDom_quad_cov :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : Euc[2] → ℝ := fun x ↦ (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2
    ContDiff ℝ 1 f ∧ gCov synRho f = W * Matrix.diagonal ![4 / 3, 1 / 12] * Wᵀ := by
  intro W f; obtain ⟨_, _, _, _, _, hsep⟩ := synDom_geom_and_sep
  let L₀ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 0; let L₁ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf_cd : ContDiff ℝ 1 f := (L₀.contDiff.pow 2).add (contDiff_const.mul (L₁.contDiff.pow 2))
  have hf_fd : ∀ x, HasFDerivAt f ((2 * x 0) • L₀ + ((1 / 2) * x 1) • L₁) x := fun x ↦
    ((L₀.hasFDerivAt.pow 2).add ((L₁.hasFDerivAt.pow 2).const_mul (1 / 4))).congr_fderiv
      (by ext v; simp [L₀, L₁]; ring)
  refine ⟨hf_cd, ?_⟩
  have hd0 : ∀ x, fderiv ℝ f x (eSing 0 1) = 2 * x 0 :=
    fun x ↦ by rw [(hf_fd x).fderiv]; simp [L₀, L₁]
  have hd1 : ∀ x, fderiv ℝ f x (eSing 1 1) = (1 / 2) * x 1 :=
    fun x ↦ by rw [(hf_fd x).fderiv]; simp [L₀, L₁]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [gradCovMatrix_apply, W, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
      (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd1]
  · rw [show (fun x : Euc[2] ↦ 2 * x 0 * (2 * x 0) * synRho x) =
        fun x ↦ (4 * (x 0) ^ 2) * (1 : ℝ) * synRho x by ext; ring,
      hsep (fun a ↦ 4 * a ^ 2) (fun _ ↦ 1), intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]; norm_num
  · rw [hsep (fun a ↦ 2 * a) (fun b ↦ 1 / 2 * b), intervalIntegral.integral_const_mul,
      integral_id]; norm_num
  · rw [show (∫ x, 1 / 2 * x 1 * (2 * x 0) * synRho x) =
        ∫ x, (2 * x 0) * (1 / 2 * x 1) * synRho x by congr 1; ext; ring,
      hsep (fun a ↦ 2 * a) (fun b ↦ 1 / 2 * b), intervalIntegral.integral_const_mul,
      integral_id]; norm_num
  · rw [show (fun x : Euc[2] ↦ 1 / 2 * x 1 * (1 / 2 * x 1) * synRho x) =
        fun x ↦ (1 : ℝ) * (1 / 4 * (x 1) ^ 2) * synRho x by ext; ring,
      hsep (fun _ ↦ 1) (fun b ↦ 1 / 4 * b ^ 2), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]; norm_num

private theorem synDom_gain_pt_le (hd : 1 ≤ 2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1; let θ : ℝ := Real.log (4 / 3)
    let yTr : Fin 2 → Euc[1] := ![eSing 0 (-1), eSing 0 1]
    0 < θ ∧ Function.Injective yTr ∧ (∀ σ : ℝ, HasNonnegPrecisionRowSums (sExp θ) yTr σ) ∧
      ∀ σ : ℝ, σ ^ 2 ≤ 1 / 256 → ∀ x,
        (128 / 169) * (3 / 2 - (1 / 2) * (x 0) ^ 2) ≤ bGain (sExp θ) yTr σ (aProj hd W x) := by
  intro W θ yTr; let k := squaredExpKernel (d := 1) θ; let P₁ := aProj hd W
  have hproj0 := (synDom_rec_and_cond hd).2.2.1
  have hθ_pos : 0 < θ := Real.log_pos (by norm_num)
  have hθ_le : θ ≤ 1 / 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [Real.add_one_le_exp (1 / 3 : ℝ)])
  have hyTr_inj : Function.Injective yTr := fun i j hij ↦ by
    have h0 := congrArg (fun v : Euc[1] ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [yTr] at h0 ⊢ <;> norm_num at h0
  refine ⟨hθ_pos, hyTr_inj, fun σ ↦ hasNonnegPrecisionRowSums_fin_two_squaredExpKernel hθ_pos.le
    (Or.inr ⟨hθ_pos, fun h ↦ absurd (hyTr_inj h) (by decide)⟩), fun σ hσ_sq x ↦ ?_⟩
  have hk01 : sExp θ (eSing (0 : Fin 1) (-1)) (eSing 0 1) = 81 / 256 := by
    have hn : ‖eSing (0 : Fin 1) (-1 : ℝ) - eSing 0 1‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp; norm_num
    dsimp only [θ]; rw [squaredExpKernel_def, hn,
      show -(Real.log (4 / 3) * 4) = (4 : ℕ) * (-Real.log (4 / 3)) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hk10 : sExp θ (eSing (0 : Fin 1) 1) (eSing 0 (-1)) = 81 / 256 := by
    rw [squaredExpKernel_symm]; exact hk01
  let A : Matrix (Fin 2) (Fin 2) ℝ := kMat k yTr + (σ ^ 2) • 1
  have hA_det : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]; simp [A, k, yTr, hk01, hk10]; nlinarith [sq_nonneg σ])
  have hd_pos : 0 < 1 + σ ^ 2 + 81 / 256 := by positivity
  let w : Fin 2 → ℝ := fun _ ↦ (1 + σ ^ 2 + 81 / 256)⁻¹
  have hAw : A *ᵥ w = fun _ ↦ 1 := by
    ext i; fin_cases i <;>
      simp [A, k, yTr, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hk01, hk10] <;>
      field_simp [hd_pos.ne']; ring
  have hinv_w : nPrec k yTr σ *ᵥ (fun _ ↦ 1) = w := by
    change A⁻¹ *ᵥ (fun _ ↦ 1) = w
    rw [← hAw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
  rw [gprBiasGain_def, hinv_w, dotProduct, Fin.sum_univ_two]; simp only [w]
  have hexp_lb : ∀ u : ℝ, (3 / 4) * (1 - θ * (u - 1)) ≤ Real.exp (-(θ * u)) := fun u ↦ by
    dsimp only [θ]; rw [show -(Real.log (4 / 3) * u) = -Real.log (4 / 3) +
      (-Real.log (4 / 3) * (u - 1)) by ring, Real.exp_add, Real.exp_neg,
      Real.exp_log (by norm_num)]; nlinarith [Real.add_one_le_exp (-Real.log (4 / 3) * (u - 1))]
  have hn0 : ‖P₁ x - yTr 0‖ ^ 2 = (x 0 + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [yTr, P₁, W, hproj0]
  have hn1 : ‖P₁ x - yTr 1‖ ^ 2 = (x 0 - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [yTr, P₁, W, hproj0]
  have hnum : 3 / 2 - (1 / 2) * (x 0) ^ 2 ≤ k (P₁ x) (yTr 0) + k (P₁ x) (yTr 1) := by
    dsimp only [k]; rw [squaredExpKernel_def, squaredExpKernel_def, hn0, hn1]
    nlinarith [hexp_lb ((x 0 + 1) ^ 2), hexp_lb ((x 0 - 1) ^ 2),
      mul_le_mul_of_nonneg_right hθ_le (sq_nonneg (x 0))]
  have hpos_num := add_pos (squaredExpKernel_pos θ (P₁ x) (yTr 0))
    (squaredExpKernel_pos θ (P₁ x) (yTr 1))
  have hinv_ge : (128 / 169 : ℝ) ≤ (1 + σ ^ 2 + 81 / 256)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hd_pos]; linarith
  calc (128 / 169) * (3 / 2 - (1 / 2) * (x 0) ^ 2) ≤ (128 / 169) * _ :=
        mul_le_mul_of_nonneg_left hnum (by norm_num)
    _ ≤ (1 + σ ^ 2 + 81 / 256)⁻¹ * _ := mul_le_mul_of_nonneg_right hinv_ge hpos_num.le
    _ = _ := by ring

private theorem sq_le_integral_sq_of_isProbabilityMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] {g : Ω₀ → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let m : ℝ := ∫ x, g x ∂μ
  have h1 : Integrable g μ := hg.integrable one_le_two
  have hint_lhs : Integrable (fun x ↦ (2 * m) * g x - m ^ 2) μ :=
    (h1.const_mul (2 * m)).sub (integrable_const (m ^ 2))
  have hcs : ∫ x, ((2 * m) * g x - m ^ 2) ∂μ ≤ ∫ x, g x ^ 2 ∂μ :=
    integral_mono hint_lhs hg.integrable_sq fun x ↦ by
      nlinarith [sq_nonneg (g x - m)]
  have hsub_eq : ∫ x, ((2 * m) * g x - m ^ 2) ∂μ = m ^ 2 := by
    have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [integral_sub (h1.const_mul (2 * m)) (integrable_const (m ^ 2)), integral_const_mul,
      integral_const, huniv, one_smul]
    change (2 * m) * m - m ^ 2 = m ^ 2
    ring
  exact hsub_eq ▸ hcs

private theorem integral_le_normL2Rho {ρ g : Euc[2] → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ_int : Integrable ρ volume) (hρ_one : ∫ x, ρ x = 1) (hg : MemLp g 2 (rMeas ρ))
    (h_nn : 0 ≤ ∫ x, g x * ρ x) : ∫ x, g x * ρ x ≤ nL2 ρ g := by
  have : IsProbabilityMeasure (rMeas ρ) := isProbabilityMeasure_rhoMeasure hρ_nn hρ_one
  have hm_eq : ∫ x, g x * ρ x = ∫ x, g x ∂(rMeas ρ) :=
    (integral_rhoMeasure_eq hρ_nn hρ_int.aestronglyMeasurable g).symm
  rw [normL2Rho_eq_sqrt_integral_rhoMeasure hρ_nn hρ_int.aestronglyMeasurable,
    Real.le_sqrt h_nn (integral_nonneg fun _ ↦ sq_nonneg _), hm_eq]
  exact sq_le_integral_sq_of_isProbabilityMeasure (rMeas ρ) hg

private theorem synDom_gain_ge (hd : 1 ≤ 2) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1; let ρ₀ := uDens synDom; let θ : ℝ := Real.log (4 / 3)
    let yTr : Fin 2 → Euc[1] := ![eSing 0 (-1), eSing 0 1]
    0 < θ ∧ Function.Injective yTr ∧ (∀ σ : ℝ, HasNonnegPrecisionRowSums (sExp θ) yTr σ) ∧
      ∀ σ : ℝ, σ ^ 2 ≤ 1 / 256 →
        512 / 507 ≤ nL2 ρ₀ (fun x ↦ bGain (sExp θ) yTr σ (aProj hd W x)) := by
  intro W ρ₀ θ yTr; obtain ⟨hθ_pos, hyTr_inj, hrow, hpt⟩ := synDom_gain_pt_le hd
  refine ⟨hθ_pos, hyTr_inj, hrow, fun σ hσ_sq ↦ ?_⟩
  obtain ⟨_, hmeas, hbdd, hvol, hdens, hsep⟩ := synDom_geom_and_sep
  have hvol_pos : 0 < volume synDom := by rw [hvol]; norm_num
  have hlb_int : ∫ x, (128 / 169) * (3 / 2 - (1 / 2) * (x 0) ^ 2) * ρ₀ x = 512 / 507 := by
    have hp2 : IntervalIntegrable (fun a : ℝ ↦ a ^ 2) volume (-1) 1 :=
      (continuous_pow 2).intervalIntegrable _ _
    dsimp only [ρ₀]; rw [← hdens, show (fun x : Euc[2] ↦
        (128 / 169) * (3 / 2 - (1 / 2) * (x 0) ^ 2) * synRho x) =
      fun x ↦ ((192 / 169 - (64 / 169) * (x 0) ^ 2) * (1 : ℝ)) * synRho x by ext; ring,
      hsep (fun a ↦ 192 / 169 - (64 / 169) * a ^ 2) (fun _ ↦ 1),
      intervalIntegral.integral_sub intervalIntegrable_const (hp2.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]; norm_num
  have hρ₀_nn := uDens_nn synDom; have hρ₀_int := uDens_int hmeas hbdd
  have hρ₀_one := uDens_one hmeas hbdd hvol_pos
  have : IsProbabilityMeasure (rMeas ρ₀) := isProbabilityMeasure_rhoMeasure hρ₀_nn hρ₀_one
  have hGain_lp : MemLp (fun x ↦ bGain (sExp θ) yTr σ (aProj hd W x)) 2 (rMeas ρ₀) :=
    memLp_rhoMeasure_of_continuous hmeas hbdd hvol_pos
      ((continuous_gprBiasGain_squaredExpKernel θ yTr σ).comp (aProj hd W).continuous)
  have hlb_cont : Continuous (fun x : Euc[2] ↦ (128 / 169) * (3 / 2 - (1 / 2) * (x 0) ^ 2)) :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow 2)))
  have hm_ge : 512 / 507 ≤ ∫ x, bGain (sExp θ) yTr σ (aProj hd W x) * ρ₀ x := by
    rw [← hlb_int, ← integral_rhoMeasure_eq hρ₀_nn hρ₀_int.aestronglyMeasurable,
      ← integral_rhoMeasure_eq hρ₀_nn hρ₀_int.aestronglyMeasurable]
    exact integral_mono ((memLp_rhoMeasure_of_continuous hmeas hbdd hvol_pos hlb_cont).integrable
      one_le_two) (hGain_lp.integrable one_le_two) (hpt σ hσ_sq)
  exact hm_ge.trans (integral_le_normL2Rho hρ₀_nn hρ₀_int hρ₀_one hGain_lp
    ((by norm_num : (0 : ℝ) ≤ 512 / 507).trans hm_ge))

/-- **Joint intended-domain instantiation and counterexample to the unscaled $+\,\beta$ bound** on
`ActiveSubspace.luneauSynDomain` (`[-1, 1]^2`, `D = 2`, `d = 1`, `N = 1`, `s = 2`,
`θ = log(4 / 3)`) for both noiseless (`σ = 0`) and noisy (`σ = 1 / 16`) GPR surrogates. -/
theorem exists_counterexample_biasedGpr_errbound_without_gain_norm :
    let hd : 1 ≤ 2 := by decide
    let ρ := luneauSynDensity; let ρ₀ := uniformDensityOn luneauSynDomain
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2
    let θ : ℝ := Real.log (4 / 3)
    let yTr : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 1]
    let P : Measure (Fin 1 → EuclideanSpace ℝ (Fin (2 - 1))) :=
      Measure.pi fun _ : Fin 1 ↦ condInactiveMeasure hd W ρ₀ 0
    let Z : (Fin 1 → EuclideanSpace ℝ (Fin (2 - 1))) → EuclideanSpace ℝ (Fin 1) →
      Fin 1 → EuclideanSpace ℝ (Fin (2 - 1)) := fun ω _ ↦ ω
    let fTr : (Fin 1 → EuclideanSpace ℝ (Fin (2 - 1))) → Fin 2 → ℝ :=
      fun ω i ↦ mcEstimator hd W f (yTr i) (Z ω (yTr i))
    Convex ℝ luneauSynDomain ∧ MeasurableSet luneauSynDomain ∧
      Bornology.IsBounded luneauSynDomain ∧ 0 < volume luneauSynDomain ∧ ρ = ρ₀ ∧ ContDiff ℝ 1 f ∧
      gradCovMatrix ρ f = W * Matrix.diagonal ![4 / 3, 1 / 12] * Wᵀ ∧
      0 < θ ∧ Function.Injective yTr ∧
      (∀ σ : ℝ, HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) ∧
      IsProbabilityMeasure P ∧ Measurable (uncurry Z) ∧
      (∀ y, 0 < marginalActiveDensity hd W ρ₀ y →
        Measure.map (fun ω ↦ Z ω y) P = Measure.pi fun _ : Fin 1 ↦ condInactiveMeasure hd W ρ₀ y) ∧
      (∀ σ : ℝ, MemLp (uncurry fun ω x ↦
          gprMean (squaredExpKernel θ) yTr σ (fTr ω) (activeProj hd W x))
        2 (P.prod (rhoMeasure ρ₀))) ∧
      (∀ σ : ℝ, σ ^ 2 ≤ 1 / 256 →
        512 / 507 ≤ normL2Rho ρ
          (fun x ↦ gprBiasGain (squaredExpKernel θ) yTr σ (activeProj hd W x))) ∧
      ∀ {C₁ δ₁ C₂ δ₂ : ℝ}, 0 ≤ C₁ → 0 ≤ δ₁ → 0 ≤ C₂ → 0 ≤ δ₂ →
        (∀ σ ∈ ({0, 1 / 16} : Set ℝ), rmseRho P ρ₀
          (fun ω x ↦ mcEstimator hd W f (activeProj hd W x) (Z ω (activeProj hd W x)) -
            gprMean (squaredExpKernel θ) yTr σ (fTr ω) (activeProj hd W x)) ≤ C₂ * δ₂) →
        ∃ β > 0, ∀ σ ∈ ({0, 1 / 16} : Set ℝ),
          C₁ * (1 + 1 / √(1 : ℝ)) * (δ₁ * √(4 / 3) + √(1 / 12)) + C₂ * δ₂ + β <
            rmseRho P ρ (fun ω x ↦
              f x - biasedGprMean (squaredExpKernel θ) yTr σ (fTr ω) β (activeProj hd W x)) := by
  intro hd ρ ρ₀ W f θ yTr P Z fTr; let k := squaredExpKernel (d := 1) θ; let P₁ := aProj hd W
  obtain ⟨hconv, hmeas, hbdd, hvol, hdens, _⟩ := synDom_geom_and_sep
  have hρ_eq : ρ = ρ₀ := hdens; have hvol_pos : 0 < volume synDom := by rw [hvol]; norm_num
  obtain ⟨hrec0, hrec1, _, hc_prob, hZ_law⟩ := synDom_rec_and_cond hd
  have hP_prob : IsProbabilityMeasure P := inferInstance
  obtain ⟨hf_cd, hcov⟩ := synDom_quad_cov
  obtain ⟨hθ_pos, hyTr_inj, hrow, hgain_ge⟩ := synDom_gain_ge hd
  have hρ₀_nn := uDens_nn synDom; have hρ₀_int := uDens_int hmeas hbdd
  have : IsProbabilityMeasure (rMeas ρ₀) :=
    isProbabilityMeasure_rhoMeasure hρ₀_nn (uDens_one hmeas hbdd hvol_pos)
  have hae_X : ∀ᵐ x ∂(rMeas ρ₀), x ∈ synDom :=
    ae_mem_of_rho_eq_zero hmeas fun x hx ↦ by simp [ρ₀, uniformDensityOn_def, hx]
  let V (σ : ℝ) (x : Euc[2]) := bGain k yTr σ (P₁ x)
  have hV_cont : ∀ σ, Continuous (V σ) :=
    fun σ ↦ (continuous_gprBiasGain_squaredExpKernel θ yTr σ).comp P₁.continuous
  have hGain_lp : ∀ σ, MemLp (V σ) 2 (rMeas ρ₀) :=
    fun σ ↦ memLp_rhoMeasure_of_continuous hmeas hbdd hvol_pos (hV_cont σ)
  have hgpr_lp : ∀ σ, MemLp (uncurry fun ω x ↦ gprMean k yTr σ (fTr ω) (P₁ x))
      2 (P.prod (rMeas ρ₀)) := fun σ ↦ by
    have hfTr_eq : ∀ ω, fTr ω =
        (1 + (1 / 4) * ((ω (0 : Fin 1)) (0 : Fin (2 - 1))) ^ 2) • (fun _ : Fin 2 ↦ (1 : ℝ)) :=
      fun ω ↦ by
        ext i; fin_cases i <;> simp [fTr, Z, W, mcEstimator_def, f, hrec0, hrec1, yTr]
    have hgpr_eq : uncurry (fun ω x ↦ gprMean k yTr σ (fTr ω) (P₁ x)) =
        fun p ↦ (1 + (1 / 4) * ((p.1 (0 : Fin 1)) (0 : Fin (2 - 1))) ^ 2) * V σ p.2 := by
      ext ⟨ω, _⟩; dsimp only [uncurry, V]
      rw [gprMean_def, hfTr_eq ω, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, gprBiasGain_def]
    obtain ⟨M, _, hM⟩ := exists_bound_of_continuous hbdd (hV_cont σ)
    have hc_cont : Continuous (fun p : (Fin 1 → Euc[2 - 1]) × _ ↦
        (1 + (1 / 4) * ((p.1 (0 : Fin 1)) (0 : Fin (2 - 1))) ^ 2) * V σ p.2) :=
      (continuous_const.add (continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 - 1))).continuous.comp
          ((continuous_apply (0 : Fin 1)).comp continuous_fst)).pow 2))).mul
        ((hV_cont σ).comp continuous_snd)
    have hae_μ0 : ∀ᵐ z ∂(cMeas hd W ρ₀ 0), z (0 : Fin (2 - 1)) ∈ Set.Icc (-1) 1 :=
      ae_mem_of_rho_eq_zero (measurableSet_Icc.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 - 1))).measurable) fun z hz ↦ by
        have hnm : recX hd W 0 z ∉ synDom := fun h ↦
          hz (by dsimp only [W] at h; simpa [mem_luneauSynDomain_iff, hrec1 0 z] using h.2)
        simp [condInactiveDensity_def, jointDensity_def, ρ₀, uniformDensityOn_def, hnm]
    rw [hgpr_eq]; refine MemLp.of_bound hc_cont.aestronglyMeasurable (2 * M) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := rMeas ρ₀)).ae
      ((measurePreserving_eval (fun _ : Fin 1 ↦ cMeas hd W ρ₀ 0)
        (0 : Fin 1)).quasiMeasurePreserving.ae hae_μ0),
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := rMeas ρ₀)).ae hae_X] with ⟨ω, x⟩ hω hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by nlinarith [hω.1, hω.2]) (hM x hx) (abs_nonneg _) zero_le_two
  refine ⟨hconv, hmeas, hbdd, hvol_pos, hρ_eq, hf_cd, hcov, hθ_pos, hyTr_inj, hrow, hP_prob,
    measurable_fst, hZ_law, hgpr_lp, fun σ hσ ↦ hρ_eq ▸ hgain_ge σ hσ, ?_⟩
  rw [hρ_eq]; intro C₁ δ₁ C₂ δ₂ _ _ _ _ _
  let E₀ : ℝ → ℝ := fun σ ↦ rL2 P ρ₀ (fun ω x ↦ f x - gprMean k yTr σ (fTr ω) (P₁ x))
  let R : ℝ := C₁ * (1 + 1 / √(1 : ℝ)) * (δ₁ * √(4 / 3) + √(1 / 12)) + C₂ * δ₂
  let β : ℝ := (507 / 5) * (max 0 (R + max (E₀ 0) (E₀ (1 / 16))) + 1)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  refine ⟨β, hβ_pos, fun σ hσ_mem ↦ ?_⟩
  have hσ_sq : σ ^ 2 ≤ 1 / 256 := by rcases hσ_mem with rfl | rfl <;> norm_num
  have hE_le : E₀ σ ≤ max (E₀ 0) (E₀ (1 / 16)) := by
    rcases hσ_mem with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have h0_lp : MemLp (uncurry fun ω x ↦ f x - gprMean k yTr σ (fTr ω) (P₁ x))
      2 (P.prod (rMeas ρ₀)) :=
    (memLp_const_omega_of_continuous P hmeas hbdd hvol_pos hf_cd.continuous).sub (hgpr_lp σ)
  have hb_lp : MemLp (uncurry fun ω x ↦ f x - bMean k yTr σ (fTr ω) β (P₁ x))
      2 (P.prod (rMeas ρ₀)) := by
    rw [show uncurry (fun ω x ↦ f x - bMean k yTr σ (fTr ω) β (P₁ x)) =
      (uncurry fun ω x ↦ f x - gprMean k yTr σ (fTr ω) (P₁ x)) - uncurry fun _ x ↦ β * V σ x by
      ext; dsimp [uncurry, V]; rw [biasedGprMean_eq_add_mul_gprBiasGain]; ring]
    exact h0_lp.sub (((hGain_lp σ).const_mul β).comp_snd P)
  have hrev : β * nL2 ρ₀ (V σ) ≤ E₀ σ +
      rL2 P ρ₀ (fun ω x ↦ f x - bMean k yTr σ (fTr ω) β (P₁ x)) := by
    have htri := rmseRho_sub_le P hρ₀_nn hρ₀_int h0_lp hb_lp
    rw [show (fun ω x ↦ (f x - gprMean k yTr σ (fTr ω) (P₁ x)) -
        (f x - bMean k yTr σ (fTr ω) β (P₁ x))) = fun _ x ↦ β * V σ x by
      ext; dsimp [V]; rw [biasedGprMean_eq_add_mul_gprBiasGain]; ring,
      rmseRho_const_omega, normL2Rho_const_mul hβ_pos.le] at htri
    exact htri
  have h512 := mul_le_mul_of_nonneg_left (hgain_ge σ hσ_sq) hβ_pos.le
  have hmax_ge : R + E₀ σ ≤ max 0 (R + max (E₀ 0) (E₀ (1 / 16))) :=
    (add_le_add_right hE_le R).trans (le_max_right 0 _)
  dsimp only [β, R] at h512 hrev hmax_ge ⊢; linarith
end Counterexample

end ActiveSubspace
end Papers.arxiv_2403_15678
