module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2404_00864/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2404_00864.CharFunInversion
public import Papers.arxiv_2404_00864.MarginalMoments
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.Moments.Central
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.HalfStudentT.Moments
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Moments.Fractional

/-! # General Moments, Kawata Formulas, and Characteristic Function Derivatives
Formalizes Section 2.2.1 (`Convolt.tex` lines 551–560) and Supplemental Material Section
`subsec:Moments-of-Convol-t` (`Convolt.tex` lines 2985–3026) of Hansen and Tong (2024,
`arXiv:2404.00864v1`) under standard Lean axioms. -/

public section
noncomputable section
open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Nat NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2404_00864

section Helpers
variable {κ : Type*} [Fintype κ]
private lemma inner_eq_sum_eBlock_km [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] (β x : EuclideanSpace ℝ ((k : κ) × ι k)) : ⟪β, x⟫ = ∑ k : κ,
      ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_transpose_eBlock]
  exact Fintype.sum_sigma fun p : (k : κ) × ι k => x.ofLp p * β.ofLp p
private lemma map_inner_convTMeasure_eq_convTBase_km {α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) (ν : κ → WithTop ℝ) :
    (convTMeasure ι μ₀ Ξ ν).map (fun y => ⟪v, y⟫) =
      (convTBaseMeasure ι ν).map (fun x => ⟪v, μ₀⟫ + ⟪Ξᵀ.toEuclideanLin v, x⟫) := by
  have hm : Measurable fun x : EuclideanSpace ℝ ((k : κ) × ι k) => μ₀ + Ξ.toEuclideanLin x :=
    measurable_const.add Ξ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  rw [convTMeasure_def, Measure.map_map (by fun_prop) hm]; congr 1; funext x
  simp only [Function.comp_apply, inner_add_right]; congr 1; symm
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial Ξ,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
private lemma map_cluster_inner_convTBaseMeasure_km [DecidableEq κ] (ι : κ → Type*)
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (β : EuclideanSpace ℝ ((k : κ) × ι k))
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) (k : κ) :
    (convTBaseMeasure ι ν).map (fun x => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β,
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫) = (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k))
        1 (ν k)).map (fun y => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫) := by
  rw [← map_cluster_convTBaseMeasure ι hν k, Measure.map_map (by fun_prop)
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable]; rfl
private lemma isProb_map_const_add_inner_km (ι : κ → Type*) [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] (μ : ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k))
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    IsProbabilityMeasure ((convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)) := by
  have := isProbabilityMeasure_convTBaseMeasure ι hν; exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun x => μ + ⟪β, x⟫).aemeasurable).mpr inferInstance
private lemma integrable_abs_add_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ}
    (hr : 0 ≤ r) {f g : Ω → ℝ} (hf : Integrable (fun ω => |f ω| ^ r) P)
    (hg : Integrable (fun ω => |g ω| ^ r) P) (hf_m : AEStronglyMeasurable f P)
    (hg_m : AEStronglyMeasurable g P) : Integrable (fun ω => |f ω + g ω| ^ r) P := by
  refine ((hf.add hg).const_mul ((2 : ℝ) ^ r)).mono' ((((Real.continuous_rpow_const hr).comp
    continuous_abs).measurable).comp_aemeasurable (hf_m.add hg_m).aemeasurable
    ).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
  have hab : |f ω + g ω| ≤ 2 * max |f ω| |g ω| := by
    linarith [abs_add_le (f ω) (g ω), le_max_left |f ω| |g ω|, le_max_right |f ω| |g ω|]
  have hmax : (max |f ω| |g ω|) ^ r ≤ |f ω| ^ r + |g ω| ^ r := by
    rcases le_total |f ω| |g ω| with h | h <;> simp [h, Real.rpow_nonneg (abs_nonneg _) r]
  exact (Real.rpow_le_rpow (abs_nonneg _) hab hr).trans ((Real.mul_rpow zero_le_two
    ((abs_nonneg _).trans (le_max_left _ _))).trans_le
      (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg zero_le_two r)))
private lemma integrable_abs_add_const_rpow_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) (c : ℝ) : Integrable (fun y : ℝ => |y + c| ^ r) μ ↔
      Integrable (fun y : ℝ => |y| ^ r) μ := by
  have hc (a : ℝ) : AEStronglyMeasurable (fun _ => a) μ := aemeasurable_const.aestronglyMeasurable
  refine ⟨fun h => ?_, fun h => integrable_abs_add_rpow hr h (integrable_const (|c| ^ r))
    aestronglyMeasurable_id (hc c)⟩
  simpa [add_assoc] using integrable_abs_add_rpow hr h (integrable_const (|-c| ^ r))
    (aestronglyMeasurable_id.add aestronglyMeasurable_const) (hc (-c))
end Helpers

/-! ### 1. Negation Symmetry & Vanishing Odd Central Moments (L551–552, L2988–2991) -/
section SymmetryAndOddMoments
/-- Negation invariance of the centered unified $t$/Gaussian law $t_{n,\nu}(0, S)$. -/
theorem map_neg_tOrGaussianMeasure {α : Type*} [Fintype α] [DecidableEq α] (S : Matrix α α ℝ)
    (ν : WithTop ℝ) : (tOrGaussianMeasure (0 : EuclideanSpace ℝ α) S ν).map Neg.neg =
      tOrGaussianMeasure (0 : EuclideanSpace ℝ α) S ν := by
  by_cases hS : S.PosSemidef
  · rw [show (Neg.neg : EuclideanSpace ℝ α → _) = fun x => (-1 : Matrix α α ℝ).toEuclideanLin x +
      0 by ext x i; simp, map_affine_tOrGaussianMeasure 0 hS ν (-1) 0]; simp
  · simp [tOrGaussianMeasure_of_not_posSemidef _ hS ν]
/-- Any probability measure on `ℝ` symmetric around `μ` with integrable `(2 * m + 1)`-th
centered moment has vanishing `(2 * m + 1)`-th centered and central moments. -/
theorem centralMoment_odd_eq_zero_of_reflect {μY : Measure ℝ} [IsProbabilityMeasure μY] (μ : ℝ)
    (href : μY.map (fun y => 2 * μ - y) = μY) (m : ℕ)
    (hint : Integrable (fun y : ℝ => (y - μ) ^ (2 * m + 1)) μY) :
    (∫ y : ℝ, (y - μ) ^ (2 * m + 1) ∂μY = 0) ∧ centralMoment id (2 * m + 1) μY = 0 := by
  have hsymm : IdentDistrib (fun y : ℝ => y - μ) (-(fun y : ℝ => y - μ)) μY μY := by
    refine ⟨by fun_prop, by fun_prop, ?_⟩; conv_rhs => rw [← href]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext y; simp; ring
  have hsub : Integrable (fun y : ℝ => y - μ) μY := ((integrable_const (1 : ℝ)).add
    hint.abs).mono' (by fun_prop) (Eventually.of_forall fun y => by
      dsimp only [Pi.add_apply]; rw [abs_pow, Real.norm_eq_abs]
      rcases le_total |y - μ| 1 with hle | hgt
      · linarith [pow_nonneg (abs_nonneg (y - μ)) (2 * m + 1)]
      · linarith [le_self_pow₀ hgt (by omega : 2 * m + 1 ≠ 0)])
  have hid : Integrable (id : ℝ → ℝ) μY :=
    (by ext y; simp only [sub_add_cancel, id_eq] : (fun y : ℝ => (y - μ) + μ) = id) ▸
      hsub.add (integrable_const μ)
  have h0 : ∫ y : ℝ, (y - μ) ^ (2 * m + 1) ∂μY = 0 := by
    simpa only [moment, Pi.pow_apply] using moment_two_mul_add_one_eq_zero_of_symm hsymm m
  have hmean : ∫ y : ℝ, y ∂μY = μ := by
    have hsub0 : ∫ y : ℝ, (y - μ) ∂μY = 0 := by
      simpa only [moment, Pi.pow_apply, mul_zero, zero_add, pow_one] using
        moment_two_mul_add_one_eq_zero_of_symm hsymm 0
    have hsub_eq : ∫ y : ℝ, (y - μ) ∂μY = (∫ y : ℝ, y ∂μY) - μ := by
      rw [show (fun y : ℝ => y - μ) = fun y => id y - μ from rfl,
        integral_sub hid (integrable_const μ)]
      simp only [id_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  refine ⟨h0, ?_⟩
  rw [centralMoment]
  simp only [Pi.pow_apply, Pi.sub_apply, id_eq, hmean]
  exact h0
variable {κ : Type*} [Fintype κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
/-- Negation invariance (`-X =ᵈ X`) of `convTBaseMeasure` whenever `0 < ν k` for all `k`. -/
theorem map_neg_convTBaseMeasure {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    (convTBaseMeasure ι ν).map Neg.neg = convTBaseMeasure ι ν := by
  have (k : κ) := isProbabilityMeasure_tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (hν k)
    Matrix.PosSemidef.one
  rw [convTBaseMeasure_def, Measure.map_map measurable_neg
    (sigmaPackCLE (ι := ι)).continuous.measurable, show ((Neg.neg : EuclideanSpace ℝ
      ((k : κ) × ι k) → _) ∘ sigmaPackCLE (ι := ι)) = (sigmaPackCLE (ι := ι)) ∘
        fun z : Π k : κ, EuclideanSpace ℝ (ι k) => fun k => -z k by
      funext z; ext ⟨k, i⟩; simp [sigmaPackCLE_apply],
    ← Measure.map_map (sigmaPackCLE (ι := ι)).continuous.measurable (by fun_prop),
    Measure.pi_map_pi fun _ => measurable_neg.aemeasurable]
  exact congrArg _ (congrArg Measure.pi (funext fun k => map_neg_tOrGaussianMeasure 1 (ν k)))
/-- Reflection symmetry around $\mu$ for $Y_1 = \mu + \beta' X$ under `convTBaseMeasure`. -/
theorem map_reflect_const_add_inner_convTBaseMeasure (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    let μY := (convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)
    μY.map (fun y => 2 * μ - y) = μY := by
  intro μY; have hm : Measurable fun x : EuclideanSpace ℝ ((k : κ) × ι k) => μ + ⟪β, x⟫ := by
    fun_prop
  dsimp only [μY]; rw [Measure.map_map (by fun_prop) hm,
    show ((fun y : ℝ => 2 * μ - y) ∘ fun x => μ + ⟪β, x⟫) = (fun x => μ + ⟪β, x⟫) ∘ Neg.neg by
      funext x; simp only [Function.comp_apply, inner_neg_right]; ring,
    ← Measure.map_map hm measurable_neg, map_neg_convTBaseMeasure ι hν]
/-- Reflection symmetry around $v' \mu_0$ for $Y_1 = v' Y$ under `convTMeasure`. -/
theorem map_reflect_inner_convTMeasure {α : Type*} [Fintype α] [DecidableEq κ]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → WithTop ℝ}
    (hν : ∀ k, 0 < ν k) : let μY := (convTMeasure ι μ₀ Ξ ν).map (fun y => ⟪v, y⟫)
    μY.map (fun y => 2 * ⟪v, μ₀⟫ - y) = μY := by
  classical
  rw [map_inner_convTMeasure_eq_convTBase_km]
  exact map_reflect_const_add_inner_convTBaseMeasure ι ⟪v, μ₀⟫ (Ξᵀ.toEuclideanLin v) hν
end SymmetryAndOddMoments

/-! ### 2. Sharp $r$-th Moment Existence Threshold ($r < \nu_{\min}$, L2987–2996) -/
section MomentExistenceThreshold
private lemma integrable_rpow_abs_map_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ => |y| ^ r) (P.map f) ↔ Integrable (fun x : Ω => |f x| ^ r) P :=
  integrable_map_measure ((Real.continuous_rpow_const hr.le).comp
    continuous_abs).measurable.aestronglyMeasurable hf.aemeasurable
private lemma integrable_rpow_abs_cluster_inner_iff {α : Type*} [Fintype α] [DecidableEq α]
    (b : EuclideanSpace ℝ α) {ν : WithTop ℝ} (hν : 0 < ν) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : EuclideanSpace ℝ α => |⟪b, x⟫| ^ r)
      (tOrGaussianMeasure (0 : EuclideanSpace ℝ α) 1 ν) ↔ b = 0 ∨ (r : WithTop ℝ) < ν := by
  rcases eq_or_ne b 0 with rfl | hb0; · simp [Real.zero_rpow hr.ne']
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  rw [show (b = 0 ∨ (r : WithTop ℝ) < ν) ↔ (r : WithTop ℝ) < ν by simp [hb0]]; cases ν with
  | top =>
    have hm := TauCeti.Probability.map_inner_multivariateGaussian 0 b Matrix.PosSemidef.one
    simp only [inner_zero_right, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, WithTop.coe_lt_top, iff_true,
      tOrGaussianMeasure_top_of_posSemidef 0 Matrix.PosSemidef.one] at hm ⊢
    rw [← integrable_rpow_abs_map_iff (by fun_prop) hr, hm]
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs, id_eq] using
      (memLp_id_gaussianReal' (μ := 0) (v := (‖b‖ ^ 2).toNNReal) (ENNReal.ofReal r)
        ENNReal.ofReal_ne_top).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top
  | coe νr =>
    have hm := TauCeti.Probability.map_inner_multivariateTMeasure 0 b Matrix.PosSemidef.one νr
    simp only [inner_zero_right, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg b), WithTop.coe_lt_coe,
      tOrGaussianMeasure_coe] at hm ⊢
    rw [← integrable_rpow_abs_map_iff (by fun_prop) hr, hm,
      integrable_rpow_abs_map_iff (by fun_prop) hr,
      show (fun t : ℝ => |0 + ‖b‖ * t| ^ r) = fun t : ℝ => ‖b‖ ^ r * |t| ^ r by
        funext t; rw [zero_add, abs_mul, abs_of_pos hb, Real.mul_rpow hb.le (abs_nonneg t)],
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hb r).ne')]
    have hhalf := TauCeti.Probability.integrable_rpow_halfStudentTMeasure_iff
      (WithTop.coe_pos.mp hν) zero_lt_one r
    rw [TauCeti.Probability.halfStudentTMeasure_of_pos zero_lt_one, integrable_map_measure
      (Real.continuous_rpow_const hr.le).measurable.aestronglyMeasurable (by fun_prop)] at hhalf
    simp only [one_mul] at hhalf
    exact ⟨fun h => (hhalf.mp h).2, fun h => hhalf.mpr ⟨by linarith, h⟩⟩
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)]
/-- **Sharp $r$-th moment existence threshold (`Convolt.tex` L2987–2988, L2995–2996)**:
$\mathbb{E}|Y_1|^r < \infty$ iff every active cluster ($\beta_k \ne 0$) has $r < \nu_k$. -/
theorem integrable_rpow_abs_map_const_add_inner_convTBaseMeasure_iff (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) {r : ℝ}
    (hr : 0 < r) : Integrable (fun y : ℝ => |y| ^ r)
      ((convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)) ↔
      ∀ k : κ, (eBlock (ι := ι) k)ᵀ.toEuclideanLin β ≠ 0 → (r : WithTop ℝ) < ν k := by
  classical
  have := isProbabilityMeasure_convTBaseMeasure ι hν; let P := convTBaseMeasure ι ν
  let Z : κ → EuclideanSpace ℝ ((j : κ) × ι j) → ℝ := fun k x =>
    ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫
  have hZm (k) : Measurable (Z k) := (continuous_const.inner
    (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hZ_iff (k : κ) : Integrable (fun x => |Z k x| ^ r) P ↔
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin β = 0 ∨ (r : WithTop ℝ) < ν k := by
    rw [← integrable_rpow_abs_map_iff (hZm k) hr, map_cluster_inner_convTBaseMeasure_km ι β hν k,
      integrable_rpow_abs_map_iff (by fun_prop) hr]
    exact integrable_rpow_abs_cluster_inner_iff _ (hν k) hr
  refine ⟨fun hint k hβk => ?_, fun hall => ?_⟩
  · have hint_X := (integrable_rpow_abs_map_iff (by fun_prop) hr).mp hint
    let R : EuclideanSpace ℝ ((j : κ) × ι j) → ℝ := fun x => μ + ∑ j ∈ Finset.univ.erase k, Z j x
    have hRm : Measurable R := measurable_const.add (Finset.measurable_sum _ fun j _ => hZm j)
    have hdecomp (x) : μ + ⟪β, x⟫ = Z k x + R x := by
      dsimp only [R]; rw [inner_eq_sum_eBlock_km,
        ← Finset.add_sum_erase Finset.univ (fun j => Z j x) (Finset.mem_univ k)]; ring
    have hind_ZR : Z k ⟂ᵢ[P] R := by
      have hZi : iIndepFun Z P := (iIndepFun_cluster_convTBaseMeasure ι hν).comp
        (fun j y => ⟪(eBlock (ι := ι) j)ᵀ.toEuclideanLin β, y⟫)
        fun _ => (continuous_const.inner continuous_id).measurable
      have h1 : Z k ⟂ᵢ[P] (fun y : ℝ => μ + y) ∘ (∑ j ∈ Finset.univ.erase k, Z j) :=
        ((hZi.indepFun_finsetSum_of_notMem hZm (Finset.notMem_erase k Finset.univ)).symm).comp
          measurable_id (measurable_const.add measurable_id)
      convert h1 using 1; ext x; simp [R]
    have hint_prod :
        Integrable (fun p : ℝ × ℝ => |p.1 + p.2| ^ r) ((P.map (Z k)).prod (P.map R)) := by
      rw [← (indepFun_iff_map_prod_eq_prod_map_map (hZm k).aemeasurable
        hRm.aemeasurable).mp hind_ZR]
      exact (integrable_map_measure (((Real.continuous_rpow_const hr.le).comp
          continuous_abs).measurable.comp (continuous_fst.add continuous_snd).measurable
        ).aestronglyMeasurable ((hZm k).prodMk hRm).aemeasurable).mpr
        (hint_X.congr (Eventually.of_forall fun x => by simp [hdecomp]))
    have : IsProbabilityMeasure (P.map (Z k)) :=
      (Measure.isProbabilityMeasure_map_iff (hZm k).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map R) :=
      (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).mpr inferInstance
    obtain ⟨w₀, hw₀⟩ := hint_prod.prod_left_ae.exists
    exact ((hZ_iff k).mp ((integrable_rpow_abs_map_iff (hZm k) hr).mp
      ((integrable_abs_add_const_rpow_iff hr.le w₀).mp hw₀))).resolve_left hβk
  · have hsum_m (s : Finset κ) : AEStronglyMeasurable (fun x => ∑ k ∈ s, Z k x) P :=
      (Finset.measurable_sum _ fun j _ => hZm j).aestronglyMeasurable
    have hsum (s : Finset κ) : Integrable (fun x => |∑ k ∈ s, Z k x| ^ r) P := by
      induction s using Finset.induction_on with
      | empty => simp [Real.zero_rpow hr.ne']
      | @insert a s ha ih =>
        have hZa := (hZ_iff a).mpr (if h : (eBlock (ι := ι) a)ᵀ.toEuclideanLin β = 0 then Or.inl h
          else Or.inr (hall a h))
        simpa [Finset.sum_insert ha] using
          integrable_abs_add_rpow hr.le hZa ih (hZm a).aestronglyMeasurable (hsum_m s)
    exact (integrable_rpow_abs_map_iff (by fun_prop) hr).mpr (by
      simpa only [inner_eq_sum_eBlock_km] using integrable_abs_add_rpow hr.le (integrable_const _)
        (hsum Finset.univ) aemeasurable_const.aestronglyMeasurable (hsum_m Finset.univ))
/-- Centered $r$-th moment existence `iff` ($\mathbb{E}|Y_1 - \mu|^r < \infty$). -/
theorem integrable_rpow_abs_sub_map_const_add_inner_convTBaseMeasure_iff (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) {r : ℝ}
    (hr : 0 < r) : Integrable (fun y : ℝ => |y - μ| ^ r)
      ((convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)) ↔
      ∀ k : κ, (eBlock (ι := ι) k)ᵀ.toEuclideanLin β ≠ 0 → (r : WithTop ℝ) < ν k := by
  have := isProb_map_const_add_inner_km ι μ β hν
  rw [show (fun y : ℝ => |y - μ| ^ r) = fun y : ℝ => |y + (-μ)| ^ r by ext y; ring_nf,
    integrable_abs_add_const_rpow_iff hr.le (-μ),
    integrable_rpow_abs_map_const_add_inner_convTBaseMeasure_iff ι μ β hν hr]
/-- Sharp $r$-th moment `iff` when all cluster loadings are non-zero ($\beta_k \ne 0$). -/
theorem integrable_rpow_abs_map_const_add_inner_convTBaseMeasure_iff_of_ne_zero (μ : ℝ)
    {β : EuclideanSpace ℝ ((k : κ) × ι k)}
    (hβ : ∀ k : κ, (eBlock (ι := ι) k)ᵀ.toEuclideanLin β ≠ 0) {ν : κ → WithTop ℝ}
    (hν : ∀ k, 0 < ν k) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ => |y| ^ r) ((convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)) ↔
      ∀ k : κ, (r : WithTop ℝ) < ν k := by
  rw [integrable_rpow_abs_map_const_add_inner_convTBaseMeasure_iff ι μ β hν hr]
  exact ⟨fun h k => h k (hβ k), fun h k _ => h k⟩
/-- Divergence when $r \ge \nu_k$ for at least one active cluster $k$ ($\beta_k \ne 0$). -/
theorem not_integrable_rpow_abs_map_const_add_inner_convTBaseMeasure (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) {r : ℝ}
    (hr : 0 < r) {k₀ : κ} (hβk : (eBlock (ι := ι) k₀)ᵀ.toEuclideanLin β ≠ 0)
    (hrν : ν k₀ ≤ (r : WithTop ℝ)) : ¬ Integrable (fun y : ℝ => |y| ^ r)
      ((convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)) := by
  rw [integrable_rpow_abs_map_const_add_inner_convTBaseMeasure_iff ι μ β hν hr]
  exact fun h => not_lt_of_ge hrν (h k₀ hβk)
end MomentExistenceThreshold

/-! #### Vanishing Odd Central Moments ($2m + 1 < \nu_{\min}$, L551–552, L2988–2991) -/
section OddMomentsOfConvT
variable {κ : Type*} [Fintype κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
/-- Vanishing odd central moments when $2m + 1 < \nu_{\min}$
(`Convolt.tex` L551–552, L2988–2991). -/
theorem centralMoment_odd_map_const_add_inner_convTBaseMeasure (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (m : ℕ)
    (hν : ∀ k, ((2 * m + 1 : ℕ) : WithTop ℝ) < ν k) :
    let μY := (convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)
    (∫ y : ℝ, (y - μ) ^ (2 * m + 1) ∂μY = 0) ∧ centralMoment id (2 * m + 1) μY = 0 := by
  classical
  intro μY
  have hm_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hν0 : ∀ k, 0 < ν k := fun k => lt_trans (WithTop.coe_pos.mpr hm_pos) (hν k)
  have : IsProbabilityMeasure μY := isProb_map_const_add_inner_km ι μ β hν0
  have habs_int : Integrable (fun y : ℝ => |y - μ| ^ ((2 * m + 1 : ℕ) : ℝ)) μY :=
    (integrable_rpow_abs_sub_map_const_add_inner_convTBaseMeasure_iff ι μ β hν0 hm_pos).mpr
      fun k _ => hν k
  have hint : Integrable (fun y : ℝ => (y - μ) ^ (2 * m + 1)) μY :=
    habs_int.mono' (by fun_prop) (Eventually.of_forall fun y =>
      le_of_eq (by rw [Real.norm_eq_abs, abs_pow, Real.rpow_natCast]))
  exact centralMoment_odd_eq_zero_of_reflect μ
    (map_reflect_const_add_inner_convTBaseMeasure ι μ β hν0) m hint
/-- Vanishing odd central moments for $Y_1 = v' Y$ under `convTMeasure` when
$2m + 1 < \nu_{\min}$. -/
theorem centralMoment_odd_map_inner_convTMeasure {α : Type*} [Fintype α] [DecidableEq κ]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → WithTop ℝ}
    (m : ℕ) (hν : ∀ k, ((2 * m + 1 : ℕ) : WithTop ℝ) < ν k) :
    let μY := (convTMeasure ι μ₀ Ξ ν).map (fun y => ⟪v, y⟫)
    (∫ y : ℝ, (y - ⟪v, μ₀⟫) ^ (2 * m + 1) ∂μY = 0) ∧ centralMoment id (2 * m + 1) μY = 0 := by
  classical
  rw [map_inner_convTMeasure_eq_convTBase_km]
  exact centralMoment_odd_map_const_add_inner_convTBaseMeasure ι ⟪v, μ₀⟫
    (Ξᵀ.toEuclideanLin v) m hν
end OddMomentsOfConvT

/-! ### 3. Small-Order Kawata Formula ($0 < r < 2$, L557–559, L3011–3014) -/
section SmallOrderKawata
/-- Small-order Kawata prefactor $\delta(r)$ (`Convolt.tex` L557–559, L3011–3014). -/
def kawataSmallConst (r : ℝ) : ℝ := if r = 1 then 2 / π
  else (r * (1 - r) / Real.Gamma (2 - r)) * (1 / Real.sin ((1 - r) * π / 2))
@[simp] theorem kawataSmallConst_one : kawataSmallConst 1 = 2 / π := by simp [kawataSmallConst]
/-- Euler-reflection identity equating `kawataSmallConst r` on `(0, 2)` to
$\left(\frac{\pi}{2 \Gamma(r + 1) \sin(\pi r / 2)}\right)^{-1}$. -/
theorem kawataSmallConst_eq_inv {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    kawataSmallConst r = (π / (2 * Real.Gamma (r + 1) * Real.sin (π * r / 2)))⁻¹ := by
  by_cases hr1 : r = 1
  · subst hr1; simp [kawataSmallConst_one, one_add_one_eq_two, Real.sin_pi_div_two]
  · rw [kawataSmallConst, ite_eq_right_iff.mpr fun h => absurd h hr1]
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have hsin_h : 0 < Real.sin (π * r / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hsin_pi : Real.sin (π * r) = 2 * Real.sin (π * r / 2) * Real.cos (π * r / 2) := by
      conv_lhs => rw [show π * r = 2 * (π * r / 2) by ring, Real.sin_two_mul]
    have hsin_ne : Real.sin (π * r) ≠ 0 := by
      rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
      · have hp := Real.sin_pos_of_pos_of_lt_pi (x := π * r - π)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rw [Real.sin_sub_pi] at hp; linarith
    have hcos_ne : Real.cos (π * r / 2) ≠ 0 := fun h0 => hsin_ne (by rw [hsin_pi, h0, mul_zero])
    have hcos_ne' : Real.cos (r * π / 2) ≠ 0 := by rwa [mul_comm r π]
    have hG_ne : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr0).ne'
    rw [show (1 - r) * π / 2 = π / 2 - π * r / 2 by ring, Real.sin_pi_div_two_sub,
      show 2 - r = (1 - r) + 1 by ring, Real.Gamma_add_one h1r,
      show Real.Gamma (1 - r) = π / (Real.sin (π * r) * Real.Gamma r) by
        rw [div_mul_eq_div_div, ← Real.Gamma_mul_Gamma_one_sub r, mul_div_cancel_left₀ _ hG_ne],
      Real.Gamma_add_one hr0.ne', hsin_pi]
    field_simp [h1r, hr0.ne', hsin_h.ne', hcos_ne, hcos_ne', hG_ne, Real.pi_pos.ne']
theorem kawataSmallConst_pos {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) : 0 < kawataSmallConst r := by
  rw [kawataSmallConst_eq_inv hr0 hr2]
  have := Real.sin_pos_of_pos_of_lt_pi (x := π * r / 2) (by positivity)
    (by nlinarith [Real.pi_pos])
  have := Real.Gamma_pos_of_pos (by linarith : 0 < r + 1)
  exact inv_pos.mpr (div_pos Real.pi_pos (by positivity))
/-- Continuity of `kawataSmallConst` on `(0, 2)`, resolving the removable singularity at `1`. -/
theorem continuousOn_kawataSmallConst : ContinuousOn kawataSmallConst (Ioo (0 : ℝ) 2) := by
  refine ContinuousOn.congr (fun r hr => ?_) fun r hr => kawataSmallConst_eq_inv hr.1 hr.2
  have hG : ContinuousAt (fun x : ℝ => Real.Gamma (x + 1)) r := (Real.differentiableAt_Gamma
    fun m => by linarith [hr.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
      (f := fun x : ℝ => x + 1) (by fun_prop)
  have hden : 2 * Real.Gamma (r + 1) * Real.sin (π * r / 2) ≠ 0 := by
    have := Real.Gamma_pos_of_pos (by linarith [hr.1] : 0 < r + 1)
    have := Real.sin_pos_of_pos_of_lt_pi (x := π * r / 2) (by nlinarith [hr.1, Real.pi_pos])
      (by nlinarith [hr.2, Real.pi_pos]); positivity
  exact ((continuousAt_const.div ((continuousAt_const.mul hG).mul (by fun_prop))
    hden).inv₀ (div_ne_zero Real.pi_pos.ne' hden)).continuousWithinAt
/-- Limit at `r = 1` equals `2 / π` (`Convolt.tex` line 559 & lines 3013–3014). -/
theorem tendsto_kawataSmallConst_one : Tendsto kawataSmallConst (𝓝 (1 : ℝ)) (𝓝 (2 / π)) := by
  simpa [kawataSmallConst_one] using
    (continuousOn_kawataSmallConst.continuousAt (Ioo_mem_nhds zero_lt_one one_lt_two)).tendsto
/-- **Small-order Kawata fractional moment formula (`0 < r < 2`)**. -/
theorem kawataSmall_eq_integral_charFun {μY : Measure ℝ} [IsProbabilityMeasure μY]
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (hint : Integrable (fun y : ℝ => |y| ^ r) μY) :
    ∫ y : ℝ, |y| ^ r ∂μY =
      kawataSmallConst r * ∫ s in Ioi (0 : ℝ), (1 - (charFun μY s).re) / s ^ (1 + r) := by
  have htau := TauCeti.integral_rpow_mul_sub_re_charFun (μ := μY) hr0 hr2 hint
  simp only [probReal_univ] at htau
  rw [setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => by
      rw [Real.rpow_neg hs.le, inv_mul_eq_div, add_comm r 1]] at htau
  have hpos := kawataSmallConst_pos hr0 hr2; rw [kawataSmallConst_eq_inv hr0 hr2] at hpos ⊢
  rw [htau, ← mul_assoc, inv_mul_cancel₀ (inv_pos.mp hpos).ne', one_mul]
/-- Small-order Kawata formula (`0 < r < 2`, `r < ν_min`) under `convTBaseMeasure`. -/
theorem kawataSmall_convTBaseMeasure {κ : Type*} [Fintype κ] (ι : κ → Type*)
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) (hrν : ∀ k, (r : WithTop ℝ) < ν k) :
    let μY := (convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫); ∫ y : ℝ, |y| ^ r ∂μY =
      kawataSmallConst r * ∫ s in Ioi (0 : ℝ), (1 - (charFun μY s).re) / s ^ (1 + r) := by
  classical
  intro μY; have := isProb_map_const_add_inner_km ι μ β hν
  exact kawataSmall_eq_integral_charFun hr0 hr2
    ((integrable_rpow_abs_map_const_add_inner_convTBaseMeasure_iff ι μ β hν hr0).mpr
      fun k _ => hrν k)
end SmallOrderKawata

/-! ### 4. General-Order Kawata Formula ($2p < r < 2p + 2$, L3002–3008) -/
section GeneralOrderKawata
/-- Alternating cosine-Taylor kernel $L_p(x)$ (`Convolt.tex` line 3007). -/
def kawataKernel (p : ℕ) (x : ℝ) : ℝ :=
  -Real.cos x + ∑ k ∈ Finset.range (p + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)
@[simp] theorem kawataKernel_zero_order (x : ℝ) : kawataKernel 0 x = 1 - Real.cos x := by
  simp [kawataKernel]; ring
@[simp] theorem kawataKernel_one_order (x : ℝ) :
    kawataKernel 1 x = -Real.cos x + 1 - x ^ 2 / 2 := by
  simp [kawataKernel, Finset.sum_range_succ, Nat.factorial]; ring
theorem kawataKernel_neg (p : ℕ) (x : ℝ) : kawataKernel p (-x) = kawataKernel p x := by
  simp only [kawataKernel, Real.cos_neg]; congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [pow_mul, neg_sq, ← pow_mul]
theorem kawataKernel_abs (p : ℕ) (x : ℝ) : kawataKernel p |x| = kawataKernel p x := by
  rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx, kawataKernel_neg]
@[simp] theorem kawataKernel_zero (p : ℕ) : kawataKernel p 0 = 0 := by
  simp [kawataKernel, Finset.sum_range_succ']
/-- Non-negative signed Kawata kernel $G_p(x) = (-1)^p L_p(x) \ge 0$. -/
def kawataPosKernel (p : ℕ) (x : ℝ) : ℝ := (-1 : ℝ) ^ p * kawataKernel p x
@[simp] theorem kawataPosKernel_zero (p : ℕ) : kawataPosKernel p 0 = 0 := by
  simp [kawataPosKernel]
theorem kawataPosKernel_neg (p : ℕ) (x : ℝ) : kawataPosKernel p (-x) = kawataPosKernel p x := by
  simp [kawataPosKernel, kawataKernel_neg]
theorem kawataPosKernel_abs (p : ℕ) (x : ℝ) : kawataPosKernel p |x| = kawataPosKernel p x := by
  simp [kawataPosKernel, kawataKernel_abs]
/-- Source paper constant $C_{p,r}^{\text{paper}}$ (`Convolt.tex` line 3007). -/
def kawataPaperConst (p : ℕ) (r : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), kawataKernel p x / x ^ (1 + r)
private lemma neg_one_pow_mul_self (p : ℕ) : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
  rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨p, two_mul p⟩
private lemma continuous_kawataPosKernel (p : ℕ) : Continuous (kawataPosKernel p) := by
  unfold kawataPosKernel kawataKernel; fun_prop
private lemma kawataPaperConst_eq (p : ℕ) (r : ℝ) : kawataPaperConst p r =
    (-1 : ℝ) ^ p * ∫ x in Ioi (0 : ℝ), kawataPosKernel p x / x ^ (1 + r) := by
  rw [kawataPaperConst, ← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi
    fun x _ => ?_; rw [kawataPosKernel, ← mul_div_assoc, ← mul_assoc, neg_one_pow_mul_self, one_mul]
private lemma pow_div_rpow_eq {x r : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ n / x ^ (1 + r) = x ^ ((n : ℝ) - 1 - r) := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_sub hx]; congr 1; ring
private lemma hasDerivAt_pow_div_fac (m : ℕ) (x : ℝ) : HasDerivAt
    (fun t : ℝ => t ^ (m + 1) / ((m + 1).factorial : ℝ)) (x ^ m / (m.factorial : ℝ)) x := by
  refine ((hasDerivAt_pow (m + 1) x).div_const _).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
/-- Recurrence $G_p(x) + G_{p+1}(x) = \frac{x^{2p+2}}{(2p+2)!}$ for $G_p(x) = (-1)^p L_p(x)$. -/
theorem kawataPosKernel_add_succ (p : ℕ) (x : ℝ) : kawataPosKernel p x +
    kawataPosKernel (p + 1) x = x ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ) := by
  simp only [kawataPosKernel, kawataKernel, Finset.sum_range_succ, mul_add]
  rw [show (-1 : ℝ) ^ (p + 1) = -((-1 : ℝ) ^ p) by ring, show 2 * p + 2 * 1 = 2 * p + 2 by ring]
  linear_combination (x ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) * neg_one_pow_mul_self p
private def kawataOddKernel (q : ℕ) (t : ℝ) : ℝ := (-1 : ℝ) ^ q * (-Real.sin t +
  ∑ k ∈ Finset.range (q + 1), (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
private lemma hasDerivAt_kawataPosKernel_succ (q : ℕ) (x : ℝ) :
    HasDerivAt (kawataPosKernel (q + 1)) (kawataOddKernel q x) x := by
  have hsum : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (q + 1), (-1 : ℝ) ^ k *
      t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) (∑ k ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) x :=
    HasDerivAt.fun_sum fun k _ => (((hasDerivAt_pow_div_fac (2 * k + 1) x).const_mul
      ((-1 : ℝ) ^ k)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by dsimp only; ring)
  refine ((((Real.hasDerivAt_cos x).sub_const 1).add hsum).const_mul
      ((-1 : ℝ) ^ q)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only; rw [kawataPosKernel, kawataKernel, Finset.sum_range_succ',
    show (∑ k ∈ Finset.range (q + 1), (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) /
      ((2 * (k + 1)).factorial : ℝ)) = -(∑ k ∈ Finset.range (q + 1),
        (-1 : ℝ) ^ k * t ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]; ring]; norm_num; ring
/-- Global non-negativity $G_p(x) = (-1)^p L_p(x) \ge 0$. -/
theorem kawataPosKernel_nonneg (p : ℕ) (x : ℝ) : 0 ≤ kawataPosKernel p x := by
  induction p generalizing x with
  | zero => simp only [kawataPosKernel, pow_zero, one_mul, kawataKernel_zero_order]
            linarith [Real.cos_le_one x]
  | succ q ih =>
    suffices hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ kawataPosKernel (q + 1) t by
      rcases le_total 0 x with hx | hx; · exact hnn x hx
      rw [← kawataPosKernel_neg]; exact hnn (-x) (neg_nonneg.mpr hx)
    have hH0 : kawataOddKernel q 0 = 0 := by simp [kawataOddKernel]
    have hH_d (t : ℝ) : HasDerivAt (kawataOddKernel q) (kawataPosKernel q t) t :=
      ((Real.hasDerivAt_sin t).neg.add (HasDerivAt.fun_sum fun k _ =>
        (((hasDerivAt_pow_div_fac (2 * k) t).const_mul ((-1 : ℝ) ^ k)).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by dsimp only; ring)
      )).const_mul ((-1 : ℝ) ^ q)
    have hH_mono := monotone_of_deriv_nonneg (fun t => (hH_d t).differentiableAt)
      fun t => by rw [(hH_d t).deriv]; exact ih t
    have hG_mono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hasDerivAt_kawataPosKernel_succ q t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_kawataPosKernel_succ q t).differentiableAt.differentiableWithinAt)
      fun t ht => by rw [(hasDerivAt_kawataPosKernel_succ q t).deriv, ← hH0]
                     exact hH_mono (by simpa [interior_Ici] using ht : (0 : ℝ) < t).le
    intro t ht; rw [← kawataPosKernel_zero (q + 1)]; exact hG_mono le_rfl ht ht
theorem kawataPosKernel_le_pow (p : ℕ) (x : ℝ) :
    kawataPosKernel p x ≤ x ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ) := by
  linarith [kawataPosKernel_add_succ p x, kawataPosKernel_nonneg (p + 1) x]
theorem kawataPosKernel_ge_half_of_abs_le_one (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    x ^ (2 * p + 2) / (2 * ((2 * p + 2).factorial : ℝ)) ≤ kawataPosKernel p x := by
  have hnn : 0 ≤ x ^ (2 * p + 2) := Even.pow_nonneg (n := 2 * p + 2) ⟨p + 1, by ring⟩ x
  have hpow : x ^ (2 * (p + 1) + 2) ≤ x ^ (2 * p + 2) := by
    rw [show 2 * (p + 1) + 2 = (2 * p + 2) + 2 by ring, pow_add]
    nlinarith [show x ^ 2 ≤ 1 by nlinarith [abs_le.mp hx]]
  have hfac_nat : 2 * (2 * p + 2).factorial ≤ (2 * (p + 1) + 2).factorial := by
    have h1 : 2 * (2 * p + 2).factorial ≤ (2 * p + 3) * (2 * p + 2).factorial :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 * p + 3) * (2 * p + 2).factorial = (2 * p + 3).factorial :=
      (Nat.factorial_succ (2 * p + 2)).symm
    exact (h1.trans_eq h2).trans (Nat.factorial_le (by omega))
  have hfac : 2 * ((2 * p + 2).factorial : ℝ) ≤ ((2 * (p + 1) + 2).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hpos_f : (0 : ℝ) < 2 * ((2 * p + 2).factorial : ℝ) := by positivity
  linarith [kawataPosKernel_add_succ p x, kawataPosKernel_le_pow (p + 1) x, div_le_div₀ hnn hpow
    hpos_f hfac, show x ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ) - x ^ (2 * p + 2) /
      (2 * ((2 * p + 2).factorial : ℝ)) = x ^ (2 * p + 2) / (2 * ((2 * p + 2).factorial : ℝ))
      by ring]
private lemma kawataPosKernel_div_rpow_ge_of_Ioc (p : ℕ) (r : ℝ)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : (2 * ((2 * p + 2).factorial : ℝ))⁻¹ *
      x ^ (2 * (p : ℝ) + 1 - r) ≤ kawataPosKernel p x / x ^ (1 + r) := by
  refine Eq.trans_le ?_ (div_le_div_of_nonneg_right (kawataPosKernel_ge_half_of_abs_le_one p
    (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)) (Real.rpow_nonneg hx.1.le (1 + r)))
  rw [div_right_comm, pow_div_rpow_eq (r := r) hx.1 (2 * p + 2)]; push_cast; ring_nf
private lemma exists_kawataPosKernel_le_const_mul_pow (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → kawataPosKernel p x ≤ C * x ^ (2 * p) := by
  refine ⟨(p + 2 : ℝ), by positivity, fun x hx => ?_⟩; have hx0 : 0 ≤ x := by linarith
  calc kawataPosKernel p x ≤ |kawataKernel p x| := (le_abs_self _).trans_eq (by
          rw [kawataPosKernel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
    _ ≤ |-Real.cos x| + |∑ k ∈ Finset.range (p + 1), (-1 : ℝ) ^ k * x ^ (2 * k) /
          ((2 * k).factorial : ℝ)| := abs_add_le _ _
    _ ≤ x ^ (2 * p) + ∑ k ∈ Finset.range (p + 1), x ^ (2 * p) := by
        rw [abs_neg]; refine add_le_add ((Real.abs_cos_le_one x).trans (one_le_pow₀ hx))
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_))
        have hk_le : 2 * k ≤ 2 * p := by have := Finset.mem_range.mp hk; omega
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (pow_nonneg hx0 _), abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        exact (div_le_self (pow_nonneg hx0 _)
          (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans (pow_le_pow_right₀ hx hk_le)
    _ = ((p : ℝ) + 2) * x ^ (2 * p) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
private lemma exists_kawataPosKernel_ge_const_mul_pow {p : ℕ} (hp : 1 ≤ p) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ x : ℝ, R ≤ x → C * x ^ (2 * p) ≤ kawataPosKernel p x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨C₀, _, hle⟩ := exists_kawataPosKernel_le_const_mul_pow q
  let F : ℝ := ((2 * q + 2).factorial : ℝ)
  have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨max 1 (2 * F * C₀), (2 * F)⁻¹, le_max_left _ _, by positivity, fun x hx => ?_⟩
  have hpow_ge : 2 * C₀ * x ^ (2 * q) ≤ x ^ (2 * q + 2) / F := by
    rw [le_div_iff₀ hF, pow_add]
    have hx2 : 2 * F * C₀ ≤ x ^ 2 := by
      nlinarith [(le_max_left 1 (2 * F * C₀)).trans hx, (le_max_right 1 (2 * F * C₀)).trans hx]
    nlinarith [pow_nonneg (by linarith [(le_max_left 1 (2 * F * C₀)).trans hx] : 0 ≤ x) (2 * q)]
  rw [show 2 * (q + 1) = 2 * q + 2 by ring]
  linarith [kawataPosKernel_add_succ q x, hle x ((le_max_left _ _).trans hx), show (2 * F)⁻¹ *
    x ^ (2 * q + 2) = x ^ (2 * q + 2) / F - (2 * F)⁻¹ * x ^ (2 * q + 2) by
      field_simp [hF.ne']; ring]
/-- Exact integrability characterization: $\int_0^\infty G_p(x) x^{-(1+r)} < \infty \iff
2p < r < 2p + 2$. -/
theorem integrableOn_kawataPosKernel_div_rpow_iff (p : ℕ) (r : ℝ) :
    IntegrableOn (fun x : ℝ => kawataPosKernel p x / x ^ (1 + r)) (Ioi 0) ↔
      2 * (p : ℝ) < r ∧ r < 2 * (p : ℝ) + 2 := by
  let g : ℝ → ℝ := fun x => kawataPosKernel p x / x ^ (1 + r)
  have hmeas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := ((continuous_kawataPosKernel
    p).measurable.div (measurable_id.pow_const (1 + r))).aestronglyMeasurable
  have hIoc : IntegrableOn g (Ioc 0 1) ↔ r < 2 * (p : ℝ) + 2 := by
    let F : ℝ := ((2 * p + 2).factorial : ℝ)
    have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine ⟨fun hint => ?_, fun hr_lt => ?_⟩
    · have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
        ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : (2 * F)⁻¹ ≠ 0)) _).mp
          ((hint.mono_set Ioo_subset_Ioc_self).mono'
            (f := fun x : ℝ => (2 * F)⁻¹ * x ^ (2 * (p : ℝ) + 1 - r)) (by fun_prop)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _))]
              exact kawataPosKernel_div_rpow_ge_of_Ioc p r ⟨hx.1, hx.2.le⟩))); linarith
    · rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
      refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith : -1 < 2 * (p : ℝ) + 1 - r)).const_mul F⁻¹).mono' (hmeas.mono_set
            Ioo_subset_Ioi_self) (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
      rw [Real.norm_of_nonneg
        (div_nonneg (kawataPosKernel_nonneg p x) (Real.rpow_nonneg hx.1.le _))]
      exact (div_le_div_of_nonneg_right (kawataPosKernel_le_pow p x)
        (Real.rpow_nonneg hx.1.le (1 + r))).trans_eq
        (by dsimp only [F]; rw [div_right_comm, pow_div_rpow_eq (r := r) hx.1 (2 * p + 2)]
            push_cast; ring_nf)
  have hIoi : IntegrableOn g (Ioi 1) ↔ 2 * (p : ℝ) < r := by
    refine ⟨fun hint => ?_, fun hr_gt => ?_⟩
    · by_contra hle; push Not at hle; rcases p with _ | q
      · simp only [Nat.cast_zero, mul_zero] at hle
        have hpre : (fun x : ℝ => x + π) ⁻¹' Ioi (1 + π) = Ioi 1 := by ext x; simp
        have htr (f : ℝ → ℝ) := (measurePreserving_add_right volume π).integrableOn_comp_preimage
          (f := f) (s := Ioi (1 + π)) (Homeomorph.addRight π).measurableEmbedding
        have hlower : IntegrableOn (fun x : ℝ => 2 * (x + π) ^ (-1 : ℝ)) (Ioi 1) :=
          (hint.add ((hpre ▸ htr g).mpr (hint.mono_set (Ioi_subset_Ioi
              (by linarith [Real.pi_pos]))))).mono' (measurable_const.mul
                ((measurable_id.add measurable_const).pow_const _)).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 1 < x) => by
              have hx0 : 0 < x + π := by linarith [Real.pi_pos]
              have hg_lb (t : ℝ) (ht : 1 ≤ t) : kawataPosKernel 0 t / t ≤ g t :=
                div_le_div_of_nonneg_left (kawataPosKernel_nonneg 0 t)
                  (Real.rpow_pos_of_pos (by linarith) _) ((Real.rpow_le_rpow_of_exponent_le ht
                    (by linarith : 1 + r ≤ 1)).trans_eq (Real.rpow_one t))
              have hg1 : (1 - Real.cos x) / (x + π) ≤ g x :=
                (div_le_div_of_nonneg_left (by linarith [Real.cos_le_one x]) (by linarith)
                  (by linarith [Real.pi_pos])).trans ((by simp [kawataPosKernel] :
                    (1 - Real.cos x) / x = kawataPosKernel 0 x / x).trans_le (hg_lb x hx.le))
              have hg2 : (1 + Real.cos x) / (x + π) ≤ g (x + π) := by
                simpa [kawataPosKernel, Real.cos_add_pi, sub_neg_eq_add] using
                  hg_lb (x + π) (by linarith [Real.pi_pos])
              dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity),
                Real.rpow_neg_one, ← div_eq_mul_inv]
              exact (show (1 - Real.cos x) / (x + π) + (1 + Real.cos x) / (x + π) = 2 / (x + π)
                by ring) ▸ add_le_add hg1 hg2)
        exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1 + π) (s := -1) le_rfl
          ((hpre ▸ htr fun y : ℝ => y ^ (-1 : ℝ)).mp
            ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr two_ne_zero) _).mp hlower))
      · obtain ⟨R, C, hR1, hC, hge⟩ := exists_kawataPosKernel_ge_const_mul_pow (p := q + 1)
          (Nat.succ_pos q)
        refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := R)
          (s := 2 * ((q + 1 : ℕ) : ℝ) - 1 - r) (by linarith)
          ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp
            ((hint.mono_set (Ioi_subset_Ioi hR1)).mono' (by fun_prop)
              (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : R < x) => ?_)))
        have hx0 : 0 < x := by linarith
        rw [Real.norm_of_nonneg (by positivity)]
        refine Eq.trans_le ?_ (div_le_div_of_nonneg_right (hge x hx.le)
          (Real.rpow_nonneg hx0.le (1 + r)))
        rw [mul_div_assoc, pow_div_rpow_eq (r := r) hx0 (2 * (q + 1))]; push_cast; rfl
    · obtain ⟨C, _, hle⟩ := exists_kawataPosKernel_le_const_mul_pow p
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : 2 * (p : ℝ) - 1 - r < -1) zero_lt_one
        ).const_mul C).mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 1 < x) => ?_)
      have hx0 : 0 < x := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (kawataPosKernel_nonneg p x)
        (Real.rpow_nonneg hx0.le _))]
      refine (div_le_div_of_nonneg_right (hle x hx.le) (Real.rpow_nonneg hx0.le (1 + r))).trans_eq
        (by rw [mul_div_assoc, pow_div_rpow_eq (r := r) hx0 (2 * p)]; push_cast; rfl)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union, hIoc, hIoi]; exact and_comm
/-- Exact integrability characterization for `kawataKernel p x / x ^ (1 + r)` on `(0, ∞)`. -/
theorem integrableOn_kawataKernel_div_rpow_iff (p : ℕ) (r : ℝ) :
    IntegrableOn (fun x : ℝ => kawataKernel p x / x ^ (1 + r)) (Ioi 0) ↔
      2 * (p : ℝ) < r ∧ r < 2 * (p : ℝ) + 2 := by
  rw [IntegrableOn, show (fun x : ℝ => kawataKernel p x / x ^ (1 + r)) =
      fun x => (-1 : ℝ) ^ p * (kawataPosKernel p x / x ^ (1 + r)) by
        ext x; rw [kawataPosKernel, ← mul_div_assoc, ← mul_assoc, neg_one_pow_mul_self, one_mul],
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero p (by norm_num))) _,
    ← IntegrableOn, integrableOn_kawataPosKernel_div_rpow_iff]
/-- Strict positivity of `(-1)^p * kawataPaperConst p r > 0` for `2p < r < 2p + 2`. -/
theorem mul_kawataPaperConst_pos (p : ℕ) {r : ℝ}
    (hr1 : 2 * (p : ℝ) < r) (hr2 : r < 2 * (p : ℝ) + 2) :
    0 < (-1 : ℝ) ^ p * kawataPaperConst p r := by
  rw [kawataPaperConst_eq, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hint := (integrableOn_kawataPosKernel_div_rpow_iff p r).mpr ⟨hr1, hr2⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hlow := setIntegral_mono_on ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _))
    (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    fun x hx => kawataPosKernel_div_rpow_ge_of_Ioc p r hx
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
    show 2 * (p : ℝ) + 1 - r + 1 = 2 * (p : ℝ) + 2 - r by ring] at hlow
  have htail : 0 ≤ ∫ x in Ioi (1 : ℝ), kawataPosKernel p x / x ^ (1 + r) :=
    setIntegral_nonneg measurableSet_Ioi fun x (hx : 1 < x) =>
      div_nonneg (kawataPosKernel_nonneg p x) (Real.rpow_nonneg (by linarith) _)
  linarith [show (0 : ℝ) < (2 * ((2 * p + 2).factorial : ℝ))⁻¹ *
      ((1 - 0) / (2 * (p : ℝ) + 2 - r)) by positivity]
theorem kawataPaperConst_ne_zero (p : ℕ) {r : ℝ}
    (hr1 : 2 * (p : ℝ) < r) (hr2 : r < 2 * (p : ℝ) + 2) : kawataPaperConst p r ≠ 0 :=
  fun h0 => (mul_kawataPaperConst_pos p hr1 hr2).ne' (by simp [h0])
private def kawataTaylorDiff (μY : Measure ℝ) (p : ℕ) (s : ℝ) : ℝ :=
  -(charFun μY s).re + ∑ k ∈ Finset.range (p + 1),
    s ^ (2 * k) / ((2 * k).factorial : ℝ) * (iteratedDeriv (2 * k) (charFun μY) 0).re
private lemma integral_kawataKernel_mul {μY : Measure ℝ} [IsProbabilityMeasure μY] {p : ℕ}
    {r : ℝ} (hr1 : 2 * (p : ℝ) < r) (hint : Integrable (fun y : ℝ => |y| ^ r) μY) (s : ℝ) :
    Integrable (fun y : ℝ => kawataKernel p (s * y)) μY ∧
      ∫ y : ℝ, kawataKernel p (s * y) ∂μY = kawataTaylorDiff μY p s := by
  have hcos_neg : Integrable (fun y : ℝ => -Real.cos (s * y)) μY :=
    ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun y => by simpa using Real.abs_cos_le_one (s * y))).neg
  have hcos_val : ∫ y : ℝ, Real.cos (s * y) ∂μY = (charFun μY s).re := by
    simpa [charFun_apply_real, Complex.exp_re] using integral_re ((integrable_const (1 : ℝ)).mono'
      (f := fun y : ℝ => Complex.exp (s * y * Complex.I)) (by fun_prop) (Eventually.of_forall
        fun y => by rw [show (s : ℂ) * y * Complex.I = ((s * y : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]))
  have hpow_int (k : ℕ) (hk : k ≤ p) : Integrable (fun y : ℝ => y ^ (2 * k)) μY :=
    ((integrable_const (1 : ℝ)).add hint).mono' (by fun_prop) (Eventually.of_forall fun y => by
      have h2k : ((2 * k : ℕ) : ℝ) ≤ r := by
        push_cast; linarith [show (k : ℝ) ≤ p by exact_mod_cast hk]
      dsimp only [Pi.add_apply]; simp only [Real.norm_eq_abs, abs_pow]
      rcases le_total |y| 1 with hle | hgt
      · linarith [pow_le_one₀ (abs_nonneg y) hle (n := 2 * k), Real.rpow_nonneg (abs_nonneg y) r]
      · linarith [Real.rpow_natCast |y| (2 * k) ▸ Real.rpow_le_rpow_of_exponent_le hgt h2k])
  have hderiv_re (k : ℕ) (hk : k ≤ p) :
      (iteratedDeriv (2 * k) (charFun μY) 0).re = (-1 : ℝ) ^ k * ∫ y : ℝ, y ^ (2 * k) ∂μY := by
    have hmem : MemLp (id : ℝ → ℝ) ((2 * k : ℕ) : ℝ≥0∞) μY := by
      rcases Nat.eq_zero_or_pos (2 * k) with h0 | hpos
      · rw [h0, Nat.cast_zero]
        exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
      · rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (Nat.cast_ne_zero.mpr hpos.ne')
          (ENNReal.natCast_ne_top (2 * k))]
        simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, id_eq, ← abs_pow]
          using (hpow_int k hk).abs
    rw [MeasureTheory.iteratedDeriv_charFun_zero hmem, show Complex.I ^ (2 * k) =
        (((-1 : ℝ) ^ k : ℝ) : ℂ) by rw [pow_mul, Complex.I_sq, ← Complex.ofReal_one,
          ← Complex.ofReal_neg, Complex.ofReal_pow], ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have hterm (k : ℕ) : (fun y : ℝ => (-1 : ℝ) ^ k * (s * y) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
      fun y : ℝ => ((-1 : ℝ) ^ k * s ^ (2 * k) / ((2 * k).factorial : ℝ)) * y ^ (2 * k) := by
    ext y; rw [mul_pow]; ring
  have hg_int (k : ℕ) (hk : k ∈ Finset.range (p + 1)) : Integrable
      (fun y : ℝ => (-1 : ℝ) ^ k * (s * y) ^ (2 * k) / ((2 * k).factorial : ℝ)) μY :=
    (hterm k).symm ▸ (hpow_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _
  have hsum_i := integrable_finsetSum (Finset.range (p + 1)) hg_int
  refine ⟨hcos_neg.add hsum_i, ?_⟩; simp only [kawataKernel, kawataTaylorDiff]
  rw [integral_add hcos_neg hsum_i, integral_neg, hcos_val, integral_finsetSum _ hg_int]; congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [hterm k, integral_const_mul,
    hderiv_re k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
/-- **Repaired general-order Kawata formula (`2p < r < 2p + 2`, `Convolt.tex` L3002–3008)**. -/
theorem kawataGeneral_repaired {μY : Measure ℝ} [IsProbabilityMeasure μY] {p : ℕ} {r : ℝ}
    (hr1 : 2 * (p : ℝ) < r) (hr2 : r < 2 * (p : ℝ) + 2)
    (hint : Integrable (fun y : ℝ => |y| ^ r) μY) :
    ∫ y : ℝ, |y| ^ r ∂μY = (kawataPaperConst p r)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-(1 + r)) *
      (-(charFun μY s).re + ∑ k ∈ Finset.range (p + 1),
        s ^ (2 * k) / ((2 * k).factorial : ℝ) * (iteratedDeriv (2 * k) (charFun μY) 0).re) := by
  have hint_pos_ker := (integrableOn_kawataPosKernel_div_rpow_iff p r).mpr ⟨hr1, hr2⟩
  have hr_pos : 0 < r := by linarith [show (0 : ℝ) ≤ 2 * (p : ℝ) by positivity]
  let νIoi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Ipos : ℝ := ∫ x in Ioi (0 : ℝ), kawataPosKernel p x / x ^ (1 + r)
  have hI_pos : 0 < Ipos := by
    simpa only [kawataPaperConst_eq, ← mul_assoc, neg_one_pow_mul_self, one_mul] using
      mul_kawataPaperConst_pos p hr1 hr2
  let N := kawataTaylorDiff μY p
  have hinner_val (s : ℝ) : ∫ y : ℝ, kawataPosKernel p (s * y) ∂μY = (-1 : ℝ) ^ p * N s := by
    simp only [kawataPosKernel, integral_const_mul, (integral_kawataKernel_mul hr1 hint s).2, N]
  have hker_y (y : ℝ) : ∫⁻ s, ENNReal.ofReal (s ^ (-(1 + r)) * kawataPosKernel p (s * y)) ∂νIoi =
      ENNReal.ofReal (|y| ^ r * Ipos) := by
    rcases eq_or_ne y 0 with rfl | hy; · simp [hr_pos.ne']
    have habs : 0 < |y| := abs_pos.mpr hy
    have hdil := TauCeti.setLIntegral_comp_mul_left_mul_rpow (S := Ioi (0 : ℝ))
      (fun t => ENNReal.ofReal (kawataPosKernel p t)) habs measurableSet_Ioi
      (fun s => ⟨fun hs => mul_pos habs hs, fun hs => pos_of_mul_pos_right hs habs.le⟩)
      (fun _ (hs : 0 < _) => hs.le) (-(1 + r))
    have hI := ofReal_integral_eq_lintegral_ofReal hint_pos_ker
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) =>
        div_nonneg (kawataPosKernel_nonneg p t) (Real.rpow_nonneg ht.le _))
    rw [setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => by
        rw [show kawataPosKernel p (s * y) = kawataPosKernel p (|y| * s) by
            rw [← kawataPosKernel_abs, abs_mul, mul_comm |s| |y|, abs_of_pos hs],
          mul_comm, ENNReal.ofReal_mul (kawataPosKernel_nonneg p _)], hdil,
      (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
        rw [← ENNReal.ofReal_mul (kawataPosKernel_nonneg p t), Real.rpow_neg ht.le,
          div_eq_mul_inv]).trans hI.symm, show -(-(1 + r) + 1) = r by ring,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg habs.le r)]
  have htonelli : ∫⁻ s, ENNReal.ofReal (s ^ (-(1 + r)) * ((-1 : ℝ) ^ p * N s)) ∂νIoi =
      ENNReal.ofReal (Ipos * ∫ y : ℝ, |y| ^ r ∂μY) := by
    calc _ = ∫⁻ s, ∫⁻ y, ENNReal.ofReal (s ^ (-(1 + r)) * kawataPosKernel p (s * y)) ∂μY ∂νIoi :=
            lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
              dsimp only
              have hi : Integrable (fun y => s ^ (-(1 + r)) * kawataPosKernel p (s * y)) μY := by
                simp_rw [kawataPosKernel]
                exact (((integral_kawataKernel_mul hr1 hint s).1).const_mul _).const_mul _
              rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => mul_nonneg
                (Real.rpow_nonneg hs.le _) (kawataPosKernel_nonneg p _)), integral_const_mul,
                hinner_val s])
      _ = ∫⁻ y, ∫⁻ s, ENNReal.ofReal (s ^ (-(1 + r)) * kawataPosKernel p (s * y)) ∂νIoi ∂μY :=
            lintegral_lintegral_swap (μ := νIoi) (ν := μY)
              (((measurable_fst.pow_const _).mul ((continuous_kawataPosKernel p).measurable.comp
                (measurable_fst.mul measurable_snd))).ennreal_ofReal).aemeasurable
      _ = ENNReal.ofReal (Ipos * ∫ y : ℝ, |y| ^ r ∂μY) := by
            rw [lintegral_congr hker_y]
            simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) r)]
            rw [lintegral_mul_const _ (by fun_prop), mul_comm,
              ← ofReal_integral_eq_lintegral_ofReal hint
                (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg y) r),
              ENNReal.ofReal_mul hI_pos.le]
  have hnn_s : ∀ᵐ s ∂νIoi, 0 ≤ s ^ (-(1 + r)) * ((-1 : ℝ) ^ p * N s) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => mul_nonneg (Real.rpow_nonneg hs.le _)
      (hinner_val s ▸ integral_nonneg fun y => kawataPosKernel_nonneg p (s * y))
  have hcont_N : Continuous N := by
    have : Continuous fun s : ℝ => (charFun μY s).re :=
      Complex.continuous_re.comp continuous_charFun
    unfold N kawataTaylorDiff; fun_prop
  have houter_int : IntegrableOn (fun s => s ^ (-(1 + r)) * ((-1 : ℝ) ^ p * N s)) (Ioi 0) :=
    ⟨((measurable_id.pow_const _).mul
        (measurable_const.mul hcont_N.measurable)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn_s).mpr (htonelli.trans_lt ENNReal.ofReal_lt_top)⟩
  have hreal_eq : (-1 : ℝ) ^ p * ∫ s in Ioi (0 : ℝ), s ^ (-(1 + r)) * N s =
      Ipos * ∫ y : ℝ, |y| ^ r ∂μY := by
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi fun s _ => show
        (-1 : ℝ) ^ p * (s ^ (-(1 + r)) * N s) = s ^ (-(1 + r)) * ((-1 : ℝ) ^ p * N s) by ring]
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun s hs =>
        mul_nonneg (Real.rpow_nonneg hs.le _) (hinner_val s ▸ integral_nonneg fun y =>
          kawataPosKernel_nonneg p (s * y)))
      (mul_nonneg hI_pos.le (integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg y) r))).mp
      ((ofReal_integral_eq_lintegral_ofReal houter_int hnn_s).trans htonelli)
  have hI_eq : ∫ s in Ioi (0 : ℝ), s ^ (-(1 + r)) * N s =
      kawataPaperConst p r * ∫ y : ℝ, |y| ^ r ∂μY := by
    rw [kawataPaperConst_eq]; linear_combination (-1 : ℝ) ^ p * hreal_eq -
      (∫ s in Ioi (0 : ℝ), s ^ (-(1 + r)) * N s) * neg_one_pow_mul_self p
  change ∫ y : ℝ, |y| ^ r ∂μY = (kawataPaperConst p r)⁻¹ * ∫ s in Ioi 0, s ^ (-(1 + r)) * N s
  rw [hI_eq, ← mul_assoc, inv_mul_cancel₀ (kawataPaperConst_ne_zero p hr1 hr2), one_mul]
/-- Repaired general-order Kawata formula specialized to $Y_1 = \mu + \beta' X$. -/
theorem kawataGeneral_convTBaseMeasure {κ : Type*} [Fintype κ] (ι : κ → Type*)
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (μ : ℝ)
    (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) {p : ℕ}
    {r : ℝ} (hr1 : 2 * (p : ℝ) < r) (hr2 : r < 2 * (p : ℝ) + 2)
    (hrν : ∀ k, (r : WithTop ℝ) < ν k) :
    let μY := (convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)
    ∫ y : ℝ, |y| ^ r ∂μY = (kawataPaperConst p r)⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-(1 + r)) *
      (-(charFun μY s).re + ∑ k ∈ Finset.range (p + 1),
        s ^ (2 * k) / ((2 * k).factorial : ℝ) * (iteratedDeriv (2 * k) (charFun μY) 0).re) := by
  classical
  intro μY; have := isProb_map_const_add_inner_km ι μ β hν
  exact kawataGeneral_repaired hr1 hr2
    ((integrable_rpow_abs_map_const_add_inner_convTBaseMeasure_iff ι μ β hν
      (by linarith [show (0 : ℝ) ≤ 2 * (p : ℝ) by positivity])).mpr fun k _ => hrν k)
private abbrev t5ConvTMeasure : Measure ℝ :=
  (convTBaseMeasure (fun _ : Unit => Unit) (fun _ => (5 : WithTop ℝ))).map
    (fun x => (0 : ℝ) + ⟪WithLp.toLp 2 (fun _ : (_ : Unit) × Unit => (1 : ℝ)), x⟫)
private lemma studentT5_kawata_data {p : ℕ} {r : ℝ} (hr1 : 2 * (p : ℝ) < r)
    (hr2 : r < 2 * (p : ℝ) + 2) (hr5 : r < 5) : (0 < ∫ y : ℝ, |y| ^ r ∂t5ConvTMeasure) ∧
      (∫ s in Ioi (0 : ℝ), s ^ (-(1 + r)) * kawataTaylorDiff t5ConvTMeasure p s) =
        kawataPaperConst p r * ∫ y : ℝ, |y| ^ r ∂t5ConvTMeasure := by
  let ι : Unit → Type := fun _ => Unit
  have hr0 : 0 < r := by linarith [show (0 : ℝ) ≤ 2 * (p : ℝ) by positivity]
  have hν : ∀ _ : Unit, (0 : WithTop ℝ) < (5 : WithTop ℝ) := fun _ => by norm_num
  let β₁ : EuclideanSpace ℝ ((_ : Unit) × Unit) := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hnorm : ‖(eBlock (ι := ι) ())ᵀ.toEuclideanLin β₁‖ = 1 := by
    have hsq : ‖(eBlock (ι := ι) ())ᵀ.toEuclideanLin β₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, toEuclideanLin_transpose_eBlock]
      simp [β₁]
    nlinarith [norm_nonneg ((eBlock (ι := ι) ())ᵀ.toEuclideanLin β₁)]
  have hmap_t : t5ConvTMeasure = TauCeti.Probability.studentTMeasure 5 := by
    dsimp only [t5ConvTMeasure]; rw [show (fun x : EuclideanSpace ℝ ((_ : Unit) × Unit) =>
        (0 : ℝ) + ⟪β₁, x⟫) = fun x => ⟪(eBlock (ι := ι) ())ᵀ.toEuclideanLin β₁,
          (eBlock (ι := ι) ())ᵀ.toEuclideanLin x⟫ by
      ext x; simp only [zero_add, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        toEuclideanLin_transpose_eBlock, Fintype.sum_sigma, Fintype.sum_unique],
      map_cluster_inner_convTBaseMeasure_km ι β₁ hν (),
      show (5 : WithTop ℝ) = ((5 : ℝ) : WithTop ℝ) from rfl, tOrGaussianMeasure_coe,
      TauCeti.Probability.map_inner_multivariateTMeasure 0 _ Matrix.PosSemidef.one 5,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, hnorm]; simp
  have hmom_pos : 0 < ∫ y : ℝ, |y| ^ r ∂t5ConvTMeasure := by
    rw [hmap_t, show (∫ t : ℝ, |t| ^ r ∂TauCeti.Probability.studentTMeasure 5) =
        ∫ x : ℝ, x ^ r ∂TauCeti.Probability.halfStudentTMeasure 5 1 by
      rw [TauCeti.Probability.halfStudentTMeasure_of_pos zero_lt_one, integral_map
        (by fun_prop : Measurable fun t : ℝ => (1 : ℝ) * |t|).aemeasurable
        (Real.continuous_rpow_const hr0.le).measurable.aestronglyMeasurable]; simp,
      TauCeti.Probability.integral_rpow_halfStudentTMeasure (by norm_num) zero_lt_one
        (by linarith) hr5]; positivity
  have hrep := kawataGeneral_convTBaseMeasure (ν := fun _ => (5 : WithTop ℝ)) (p := p) (r := r)
    ι 0 β₁ hν hr1 hr2 (fun _ => WithTop.coe_lt_coe.mpr hr5)
  refine ⟨hmom_pos, ?_⟩; dsimp only [t5ConvTMeasure] at hrep ⊢; unfold kawataTaylorDiff
  rw [hrep, ← mul_assoc, mul_inv_cancel₀ (kawataPaperConst_ne_zero p hr1 hr2), one_mul]
/-- **Counterexample 1 to `Convolt.tex` line 3002 (`p = 0, r = 1`)** on $Y_1 \sim t_5(0, 1)$. -/
theorem kawataPaper_line3002_counterexample_p0_r1 :
    let μY := (convTBaseMeasure (fun _ : Unit => Unit) (fun _ => (5 : WithTop ℝ))).map
      (fun x => (0 : ℝ) + ⟪WithLp.toLp 2 (fun _ : (_ : Unit) × Unit => (1 : ℝ)), x⟫)
    kawataPaperConst 0 1 = π / 2 ∧
      kawataPaperConst 0 1 * ∫ s in Ioi (0 : ℝ), s ^ (-(1 + (1 : ℝ))) *
        (-(charFun μY s).re + ∑ k ∈ Finset.range 1,
          s ^ (2 * k) / ((2 * k).factorial : ℝ) * (iteratedDeriv (2 * k) (charFun μY) 0).re) ≠
        ∫ y : ℝ, |y| ^ (1 : ℝ) ∂μY := by
  intro μY
  have hC01 : kawataPaperConst 0 1 = π / 2 := by
    have htau := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := 1) zero_lt_one one_lt_two 1
    simp only [abs_one, Real.one_rpow, one_mul, one_add_one_eq_two, Real.Gamma_two, mul_one,
      Real.sin_pi_div_two] at htau
    rw [kawataPaperConst, setIntegral_congr_fun measurableSet_Ioi (g := fun x =>
        x ^ (-((1 : ℝ) + 1)) * (1 - Real.cos x)) fun x (hx : 0 < x) => by
        dsimp only; rw [kawataKernel_zero_order, Real.rpow_neg hx.le, div_eq_mul_inv, mul_comm],
      one_add_one_eq_two, htau]
  obtain ⟨hmom_pos, hI_val⟩ := studentT5_kawata_data (p := 0) (r := 1) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨hC01, fun heq => ?_⟩; unfold kawataTaylorDiff at hI_val; dsimp only [μY] at heq
  rw [hI_val, hC01, ← mul_assoc, ← sq] at heq; exact (by nlinarith [Real.pi_gt_three] :
    (π / 2) ^ 2 ≠ 1) (mul_right_cancel₀ hmom_pos.ne' (heq.trans (one_mul _).symm))
/-- **Counterexample 2 to `Convolt.tex` lines 3004 & 3007 (`p = 1, r = 3`)** on $t_5(0, 1)$. -/
theorem kawataPaper_line3007_line3002_counterexample_p1_r3 :
    let μY := (convTBaseMeasure (fun _ : Unit => Unit) (fun _ => (5 : WithTop ℝ))).map
      (fun x => (0 : ℝ) + ⟪WithLp.toLp 2 (fun _ : (_ : Unit) × Unit => (1 : ℝ)), x⟫)
    kawataPaperConst 1 3 < 0 ∧ kawataPaperConst 1 3 * ∫ s in Ioi (0 : ℝ), s ^ (-(1 + (3 : ℝ))) *
      (-(charFun μY s).re + ∑ k ∈ Finset.range 2,
        s ^ (2 * k) / ((2 * k).factorial : ℝ) * (iteratedDeriv (2 * k) (charFun μY) 0).re) <
      ∫ y : ℝ, |y| ^ (3 : ℝ) ∂μY := by
  intro μY
  have hint_pos := (integrableOn_kawataPosKernel_div_rpow_iff 1 3).mpr ⟨by norm_num, by norm_num⟩
  have hI_pos : 0 < ∫ x in Ioi (0 : ℝ), kawataPosKernel 1 x / x ^ (1 + (3 : ℝ)) := by
    simpa only [kawataPaperConst_eq, ← mul_assoc, neg_one_pow_mul_self, one_mul] using
      mul_kawataPaperConst_pos 1 (r := 3) (by norm_num) (by norm_num)
  have hI_lt : (∫ x in Ioi (0 : ℝ), kawataPosKernel 1 x / x ^ (1 + (3 : ℝ))) < 1 := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint_pos.mono_set Ioc_subset_Ioi_self)
      (hint_pos.mono_set (Ioi_subset_Ioi zero_le_one))]
    have h1 := setIntegral_mono_on (s := Ioc (0 : ℝ) 1) (hint_pos.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (C := (1 / 24 : ℝ)) (by simp)) measurableSet_Ioc fun x hx => by
        have hle := kawataPosKernel_le_pow 1 x; norm_num [Nat.factorial] at hle
        exact (div_le_div_of_nonneg_right hle (Real.rpow_nonneg hx.1.le _)).trans_eq
          (by rw [div_right_comm, pow_div_rpow_eq (r := 3) hx.1 (2 * 1 + 2)]; norm_num)
    have h2 := setIntegral_mono_on (s := Ioi (1 : ℝ))
      (hint_pos.mono_set (Ioi_subset_Ioi zero_le_one))
      ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).div_const 2)
      measurableSet_Ioi fun x (hx : 1 < x) => by
        have hle : kawataPosKernel 1 x ≤ x ^ 2 / 2 := by
          simp only [kawataPosKernel, pow_one, kawataKernel_one_order]
          linarith [Real.cos_le_one x]
        exact (div_le_div_of_nonneg_right hle (Real.rpow_nonneg (by linarith) _)).trans_eq
          (by rw [div_right_comm, pow_div_rpow_eq (r := 3) (by linarith) 2]; norm_num)
    rw [setIntegral_const, Measure.real, Real.volume_Ioc] at h1
    rw [integral_div, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at h2
    norm_num at h1 h2 ⊢; linarith
  have hC_eq : kawataPaperConst 1 3 = -(∫ x in Ioi 0, kawataPosKernel 1 x / x ^ (1 + (3 : ℝ))) :=
    by rw [kawataPaperConst_eq]; ring
  obtain ⟨hmom_pos, hI_val⟩ := studentT5_kawata_data (p := 1) (r := 3) (by norm_num)
    (by norm_num) (by norm_num)
  unfold kawataTaylorDiff at hI_val; refine ⟨by linarith, ?_⟩; dsimp only [μY]; rw [hI_val]
  nlinarith [show kawataPaperConst 1 3 * kawataPaperConst 1 3 < 1 by nlinarith]
/-- **Boundary divergence at even integers (`r = 2, p = 1`)**. -/
theorem kawataPaper_even_r_not_integrable :
    ¬ IntegrableOn (fun x : ℝ => kawataKernel 1 x / x ^ (1 + (2 : ℝ))) (Ioi 0) := by
  rw [integrableOn_kawataKernel_div_rpow_iff]; norm_num
end GeneralOrderKawata

/-! ### 5. Modified Bessel $K_\nu$ Derivative (L3024) & Derivative of `hurstCF` -/
section Derivatives
/-- Order-raising derivative of $K_\nu(z)$ (`Convolt.tex` line 3024) for $z > 0$. -/
theorem besselK_hasDerivAt_orderRaising (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (Real.besselK ν) (ν / z * Real.besselK ν z - Real.besselK (ν + 1) z) z :=
  (Real.hasDerivAt_besselK ν hz).congr_deriv
    (by linear_combination (Real.besselK_add_one_sub_besselK_sub_one ν hz) / 2)
/-- `deriv` form of `Convolt.tex` line 3024. -/
theorem besselK_deriv_orderRaising (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (Real.besselK ν) z = ν / z * Real.besselK ν z - Real.besselK (ν + 1) z :=
  Real.deriv_besselK ν hz
/-- Exact derivative of `hurstCF` $\phi_r(s)$ (`Convolt.tex` L3019–3025, $s \ne 0$). -/
theorem hasDerivAt_hurstCF_of_ne_zero {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (hurstCF (r : WithTop ℝ)) (-(Real.sign s * r * |s| * (√r * |s|) ^ (r / 2 - 1) *
      Real.besselK (r / 2 - 1) (√r * |s|)) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))) s := by
  have hz_pos : 0 < √r * |s| := mul_pos (Real.sqrt_pos.mpr hr) (abs_pos.mpr hs)
  have habs_d : HasDerivAt abs (Real.sign s) s := by
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · rw [Real.sign_of_neg hlt]; exact (hasDerivAt_id s).neg.congr_of_eventuallyEq
        ((eventually_lt_nhds hlt).mono fun _ => abs_of_neg)
    · rw [Real.sign_of_pos hgt]; exact (hasDerivAt_id s).congr_of_eventuallyEq
        ((eventually_gt_nhds hgt).mono fun _ => abs_of_pos)
  let z : ℝ → ℝ := fun t => √r * |t|
  have hz_d : HasDerivAt z (√r * Real.sign s) s := by simpa [z] using habs_d.const_mul √r
  have hq := (((besselK_hasDerivAt_orderRaising (r / 2) hz_pos).comp s hz_d).mul
    (hz_d.rpow_const (p := r / 2) (Or.inl hz_pos.ne'))).div_const
    (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq
    ((eventually_ne_nhds hs).mono fun _ ht => hurstCF_coe_of_ne_zero r ht); congr 1
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (r / 2) hz_pos
  have hK_diff : (r / 2) / (√r * |s|) * Real.besselK (r / 2) (√r * |s|) -
      Real.besselK (r / 2 + 1) (√r * |s|) = -Real.besselK (r / 2 - 1) (√r * |s|) -
        (r / 2) / (√r * |s|) * Real.besselK (r / 2) (√r * |s|) := by
    rw [show 2 * (r / 2) / (√r * |s|) = 2 * ((r / 2) / (√r * |s|)) by ring] at hrec; linarith
  have hz_pow : z s ^ (r / 2) = z s * z s ^ (r / 2 - 1) := by
    conv_lhs => rw [show r / 2 = 1 + (r / 2 - 1) by ring, Real.rpow_add hz_pos, Real.rpow_one]
  dsimp only [Function.comp_apply]; rw [hz_pow, hK_diff]; dsimp only [z]
  linear_combination -(Real.besselK (r / 2) (√r * |s|) * (√r * Real.sign s) *
      (√r * |s|) ^ (r / 2 - 1)) * (div_mul_cancel₀ (r / 2) hz_pos.ne') -
    (Real.sign s * |s| * (√r * |s|) ^ (r / 2 - 1) * Real.besselK (r / 2 - 1) (√r * |s|)) *
      (Real.mul_self_sqrt hr.le)
/-- Derivative at the origin: $\phi_\nu'(0) = 0$ whenever $1 < \nu$. -/
theorem hasDerivAt_hurstCF_zero_of_one_lt {ν : WithTop ℝ} (hν : 1 < ν) :
    HasDerivAt (hurstCF ν) 0 0 := by
  cases ν with
  | top => rw [funext hurstCF_top]; simpa using ((hasDerivAt_pow 2 (0 : ℝ)).neg.div_const 2).exp
  | coe r =>
    have hr1 : 1 < r := WithTop.coe_lt_coe.mp hν; have hr0 : 0 < r := by linarith
    have := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hr0
    have hmem1 : MemLp (id : ℝ → ℝ) (1 : ℕ) (TauCeti.Probability.studentTMeasure r) :=
      (TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff hr0 1).mpr (by exact_mod_cast hr1)
    have hdiff := (MeasureTheory.contDiff_charFun hmem1).differentiable one_ne_zero
    have hderiv0 : deriv (charFun (TauCeti.Probability.studentTMeasure r)) 0 = 0 := by
      simpa [iteratedDeriv_one, TauCeti.Probability.integral_id_studentTMeasure] using
        MeasureTheory.iteratedDeriv_charFun_zero hmem1
    have h1 := (Complex.reCLM.hasFDerivAt.comp (0 : ℝ) (hdiff 0).hasFDerivAt).hasDerivAt
    change HasDerivAt _ (deriv (charFun (TauCeti.Probability.studentTMeasure r)) 0).re 0 at h1
    rw [hderiv0, Complex.zero_re] at h1; rwa [show hurstCF (r : WithTop ℝ) = fun s =>
      (charFun (TauCeti.Probability.studentTMeasure r) s).re by
        funext s; rw [charFun_studentTMeasure_eq_hurstCF hr0 s, Complex.ofReal_re]]
theorem deriv_hurstCF_zero_of_one_lt {ν : WithTop ℝ} (hν : 1 < ν) :
    deriv (hurstCF ν) 0 = 0 := (hasDerivAt_hurstCF_zero_of_one_lt hν).deriv
/-- Global derivative identity for `hurstCF` when $r > 2$ (`Convolt.tex` L3019–3025). -/
theorem hasDerivAt_hurstCF_gt_two {r : ℝ} (hr : 2 < r) (s : ℝ) :
    HasDerivAt (hurstCF (r : WithTop ℝ))
      (-(r * s / (r - 2)) * hurstCF ((r - 2 : ℝ) : WithTop ℝ) (√(r / (r - 2)) * s)) s := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r - 2 := by linarith
  by_cases hs : s = 0
  · subst hs; simpa using hasDerivAt_hurstCF_zero_of_one_lt
      (WithTop.coe_lt_coe.mpr (by linarith : (1 : ℝ) < r))
  · refine (hasDerivAt_hurstCF_of_ne_zero hr0 hs).congr_deriv ?_
    have hsq : 0 < √(r / (r - 2)) := Real.sqrt_pos.mpr (div_pos hr0 hr2)
    rw [hurstCF_coe_of_ne_zero (r - 2) (mul_ne_zero hsq.ne' hs),
      show √(r - 2) * |√(r / (r - 2)) * s| = √r * |s| by
        rw [abs_mul, abs_of_pos hsq, ← mul_assoc, ← Real.sqrt_mul hr2.le,
          mul_div_cancel₀ _ hr2.ne'],
      show Real.Gamma (r / 2) = (r / 2 - 1) * Real.Gamma ((r - 2) / 2) by
        rw [show r / 2 = (r - 2) / 2 + 1 by ring, Real.Gamma_add_one (half_pos hr2).ne']; ring,
      show (2 : ℝ) ^ (r / 2 - 1) = 2 * (2 : ℝ) ^ ((r - 2) / 2 - 1) by
        rw [show r / 2 - 1 = 1 + ((r - 2) / 2 - 1) by ring, Real.rpow_add two_pos, Real.rpow_one],
      show (r - 2) / 2 = r / 2 - 1 by ring, show Real.sign s * r * |s| = r * (Real.sign s * |s|)
        by ring, show Real.sign s * |s| = s by rcases lt_or_gt_of_ne hs with hlt | hgt <;>
        [rw [Real.sign_of_neg hlt, abs_of_neg hlt]; rw [Real.sign_of_pos hgt, abs_of_pos hgt]] <;>
        ring]
    field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < r / 2 - 1)).ne',
      (Real.rpow_pos_of_pos two_pos (r / 2 - 1 - 1)).ne', hr2.ne']
theorem deriv_hurstCF_gt_two {r : ℝ} (hr : 2 < r) (s : ℝ) : deriv (hurstCF (r : WithTop ℝ)) s =
    -(r * s / (r - 2)) * hurstCF ((r - 2 : ℝ) : WithTop ℝ) (√(r / (r - 2)) * s) :=
  (hasDerivAt_hurstCF_gt_two hr s).deriv
end Derivatives
end Papers.arxiv_2404_00864
