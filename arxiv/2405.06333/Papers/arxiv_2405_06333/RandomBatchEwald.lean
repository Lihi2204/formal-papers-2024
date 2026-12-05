module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.FourierForce

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Theorem 2.3: Random Batch Ewald2D Unbiasedness and Variance Bounds

This module proves **Theorem 2.3** (`\label{Thm::1}`, Eq. `\eqref{eq::30}`, `new.tex:396--428`):
- `thm_rbe_unbiased_and_variance`: zero expectation and exact variance formula Eq. (2.21);
- `thm_rbe_variance_le_slab_uniform`: deterministic closed-slab $L_z$-uniform $\mathcal{O}(1/P)$
  variance bound;
- `thm_rbe_variance_le_debye_huckel`: Debye--Hückel screened $(N, L_z)$-uniform $\mathcal{O}(1/P)$
  variance bound;
- `rbe_iid_batch_nonvacuous`: canonical i.i.d. product-measure witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory ProbabilityTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology ENNReal RealInnerProductSpace

/-! ### 5. Proof of Theorem 2.3 (`\label{Thm::1}`, `new.tex:396--402`) -/

/-- General variance identity for an i.i.d. mean-zero batch in `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_norm_sq_sum_iid_zero_mean {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {P : ℕ} {X : Fin P → Ω → EuclideanSpace ℝ (Fin 3)}
    (hindep : iIndepFun X μ) (hint : ∀ l, Integrable (X l) μ)
    (hsq : ∀ l, Integrable (fun ω ↦ ‖X l ω‖ ^ 2) μ)
    (hmean : ∀ l, ∫ ω, X l ω ∂μ = 0) :
    (∫ ω, ‖∑ l : Fin P, X l ω‖ ^ 2 ∂μ) = ∑ l : Fin P, ∫ ω, ‖X l ω‖ ^ 2 ∂μ := by
  -- Decompose via the 3 standard coordinate projections `coordX`, `coordY`, `coordZ`:
  let proj : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun c ↦
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single c (1 : ℝ))
  have hnorm_coord : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = ∑ c : Fin 3, (proj c v) ^ 2 :=
    fun v ↦ by
      simp only [proj, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
        one_mul, RCLike.conj_to_real]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
  have hproj_mean : ∀ c l, ∫ ω, proj c (X l ω) ∂μ = 0 := fun c l ↦ by
    have hm := (proj c).integral_comp_comm (hint l)
    rw [hm, hmean l, map_zero]
  have hproj_sq_int : ∀ c l, Integrable (fun ω ↦ (proj c (X l ω)) ^ 2) μ := fun c l ↦ by
    refine (hsq l).mono'
      (((continuous_pow 2).comp (proj c).continuous).comp_aestronglyMeasurable
        (hint l).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_coord (X l ω)]
    exact Finset.single_le_sum (f := fun d ↦ (proj d (X l ω)) ^ 2)
      (fun d _ ↦ sq_nonneg _) (Finset.mem_univ c)
  have hcross_zero : ∀ c {l₁ l₂ : Fin P}, l₁ ≠ l₂ →
      Integrable (fun ω ↦ proj c (X l₁ ω) * proj c (X l₂ ω)) μ ∧
        (∫ ω, proj c (X l₁ ω) * proj c (X l₂ ω) ∂μ) = 0 := fun c {l₁ l₂} hne ↦ by
    have hi_pair : IndepFun (fun ω ↦ proj c (X l₁ ω)) (fun ω ↦ proj c (X l₂ ω)) μ :=
      (hindep.indepFun hne).comp (proj c).measurable (proj c).measurable
    have ha1 := (proj c).continuous.comp_aestronglyMeasurable (hint l₁).aestronglyMeasurable
    have ha2 := (proj c).continuous.comp_aestronglyMeasurable (hint l₂).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ (proj c (X l₁ ω)) ^ 2 + (proj c (X l₂ ω)) ^ 2) μ :=
      (hproj_sq_int c l₁).add (hproj_sq_int c l₂)
    have hint_mul : Integrable (fun ω ↦ proj c (X l₁ ω) * proj c (X l₂ ω)) μ :=
      hdom.mono' (ha1.mul ha2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|proj c (X l₁ ω)| - |proj c (X l₂ ω)|),
          sq_abs (proj c (X l₁ ω)), sq_abs (proj c (X l₂ ω))])
    refine ⟨hint_mul, ?_⟩
    rw [hi_pair.integral_fun_mul_eq_mul_integral ha1 ha2, hproj_mean c l₁, zero_mul]
  have hcoord_var : ∀ c : Fin 3,
      Integrable (fun ω ↦ (∑ l : Fin P, proj c (X l ω)) ^ 2) μ ∧
        (∫ ω, (∑ l : Fin P, proj c (X l ω)) ^ 2 ∂μ) =
          ∑ l : Fin P, ∫ ω, (proj c (X l ω)) ^ 2 ∂μ := fun c ↦ by
    have hexp : (fun ω ↦ (∑ l : Fin P, proj c (X l ω)) ^ 2) =
        fun ω ↦ ∑ l₁ : Fin P, ∑ l₂ : Fin P, proj c (X l₁ ω) * proj c (X l₂ ω) := by
      ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hpair_int : ∀ l₁ l₂ : Fin P,
        Integrable (fun ω ↦ proj c (X l₁ ω) * proj c (X l₂ ω)) μ := fun l₁ l₂ ↦ by
      rcases eq_or_ne l₁ l₂ with rfl | hne
      · simpa only [sq] using hproj_sq_int c l₁
      · exact (hcross_zero c hne).1
    have hint_sum1 : ∀ l₁ : Fin P,
        Integrable (fun ω ↦ ∑ l₂ : Fin P, proj c (X l₁ ω) * proj c (X l₂ ω)) μ ∧
          (∫ ω, ∑ l₂ : Fin P, proj c (X l₁ ω) * proj c (X l₂ ω) ∂μ) =
            ∑ l₂ : Fin P, ∫ ω, proj c (X l₁ ω) * proj c (X l₂ ω) ∂μ := fun l₁ ↦ by
      classical
      refine ⟨integrable_finsetSum _ fun l₂ _ ↦ hpair_int l₁ l₂, ?_⟩
      exact integral_finsetSum _ fun l₂ _ ↦ hpair_int l₁ l₂
    rw [hexp]
    refine ⟨integrable_finsetSum _ fun l₁ _ ↦ (hint_sum1 l₁).1, ?_⟩
    rw [integral_finsetSum _ fun l₁ _ ↦ (hint_sum1 l₁).1]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [(hint_sum1 l₁).2, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₁)]
    have herase : (∑ l₂ ∈ Finset.univ.erase l₁, ∫ ω, proj c (X l₁ ω) * proj c (X l₂ ω) ∂μ) = 0 :=
      Finset.sum_eq_zero fun l₂ hl₂ ↦ (hcross_zero c (Finset.ne_of_mem_erase hl₂).symm).2
    rw [herase, add_zero]
    simp only [sq]
  have htot_eq : (fun ω ↦ ‖∑ l : Fin P, X l ω‖ ^ 2) =
      fun ω ↦ ∑ c : Fin 3, (∑ l : Fin P, proj c (X l ω)) ^ 2 := by
    ext ω
    rw [hnorm_coord]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_sum]
  rw [htot_eq, integral_finsetSum _ fun c _ ↦ (hcoord_var c).1]
  simp_rw [(hcoord_var _).2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← integral_finsetSum _ fun c _ ↦ hproj_sq_int c l]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ (hnorm_coord (X l ω)).symm)

/-- Any random variable on a probability space whose pushforward equals `rbeWavevectorPMF` is
automatically `AEMeasurable` (since `rbeWavevectorPMF` is non-Dirac). -/
theorem aemeasurable_of_map_eq_rbeWavevectorPMF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hα : 0 < α) {f : Ω → {n : ℤ × ℤ × ℤ // n ≠ 0}}
    (hlaw : Measure.map f μ = (rbeWavevectorPMF hLx hLy hLz hα).toMeasure) :
    AEMeasurable f μ := by
  by_contra hnot
  have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero μ)
  rw [hlaw] at hdir
  have hne_ty : Nonempty {n : ℤ × ℤ × ℤ // n ≠ 0} := Measure.nonempty_of_not_aemeasurable hnot
  let x0 : {n : ℤ × ℤ × ℤ // n ≠ 0} := @Classical.ofNonempty _ hne_ty
  let n1 : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(1, 0, 0), fun h ↦ by
    have : (1 : ℤ) = 0 := congrArg Prod.fst h; omega⟩
  let n2 : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(2, 0, 0), fun h ↦ by
    have : (2 : ℤ) = 0 := congrArg Prod.fst h; omega⟩
  have hn12 : n1 ≠ n2 := fun h ↦ by
    have : (1 : ℤ) = 2 := congrArg (fun p ↦ p.1.1) h; omega
  obtain ⟨x1, hx1⟩ : ∃ x1 : {n : ℤ × ℤ × ℤ // n ≠ 0}, x1 ≠ x0 := by
    by_cases h : n1 = x0
    · exact ⟨n2, fun h2 ↦ hn12 (h.trans h2.symm)⟩
    · exact ⟨n1, h⟩
  have h1 : (rbeWavevectorPMF hLx hLy hLz hα).toMeasure {x1} =
      Measure.dirac x0 {x1} := congrArg (fun ν ↦ ν {x1}) hdir
  rw [Measure.dirac_apply' x0 (measurableSet_singleton x1),
    Set.indicator_of_notMem (by simpa using hx1.symm),
    (rbeWavevectorPMF hLx hLy hLz hα).toMeasure_apply_singleton x1 (measurableSet_singleton x1),
    rbeWavevectorPMF_apply] at h1
  exact (ENNReal.ofReal_pos.mpr (rbeWavevectorProb_pos hLx hLy hLz hα x1)).ne' h1

/-- **Theorem 2.3 (Part 1: Unbiasedness & Exact Variance Eq. 2.21)** (`\label{Thm::1}`,
`new.tex:396--400`): for an i.i.d. batch of size $P \ge 1$ drawn from
$\mathscr{P}(\bm{k})$, the force fluctuation $\bm{\Xi}_{\bm{F}, i}$ has zero expectation and exact
variance Eq. `\eqref{eq::30}`. -/
theorem thm_rbe_unbiased_and_variance {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) {P : ℕ} (hP : 1 ≤ P)
    (batch : Fin P → Ω → {n : ℤ × ℤ × ℤ // n ≠ 0})
    (hindep : iIndepFun batch μ)
    (hlaw : ∀ l : Fin P, Measure.map (batch l) μ = (rbeWavevectorPMF hLx hLy hLz hα).toMeasure)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    Integrable (fun ω ↦ rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i) μ ∧
    Integrable (fun ω ↦ ‖rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i‖ ^ 2) μ ∧
    (∫ ω, rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i ∂μ) = 0 ∧
    (∫ ω, ‖rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i‖ ^ 2 ∂μ) =
      (1 / (P : ℝ)) *
        ((4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
          (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) -
          ‖ewald3DFourierForce Lx Ly Lz α q r i‖ ^ 2) := by
  let g1 : {n : ℤ × ℤ × ℤ // n ≠ 0} → EuclideanSpace ℝ (Fin 3) :=
    rbeSingleSampleForce Lx Ly Lz α q r i
  let F_ex : EuclideanSpace ℝ (Fin 3) := ewald3DFourierForce Lx Ly Lz α q r i
  let hS : 0 < rbeNormConst Lx Ly Lz α := rbeNormConst_pos hLx hLy hLz hα
  let Lmax := max Lx (max Ly Lz)
  have hLmax : 0 < Lmax := lt_max_of_lt_left hLx
  have hk_lb : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0}, 2 * π / Lmax ≤ ‖recipVec3D Lx Ly Lz n.1‖ :=
    fun n ↦ two_pi_div_max_le_recipVec3D_norm hLx hLy hLz n.2
  -- Uniform norm bound on `g1 n` (since `1 / ‖k‖ ≤ Lmax / (2 * π)`):
  let M_g : ℝ := rbeNormConst Lx Ly Lz α * (4 * π * |q i| / (Lx * Ly * Lz)) *
    (∑ j, |q j|) * (Lmax / (2 * π))
  have hg1_norm_le : ∀ n, ‖g1 n‖ ≤ M_g := fun n ↦ by
    dsimp only [g1, M_g]
    rw [rbeSingleSampleForce_def]
    dsimp only
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ge := hk_lb n
    have hk_pos : 0 < ‖k‖ := (by positivity : 0 < 2 * π / Lmax).trans_le hk_ge
    rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hS, abs_div,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos pi_pos,
      abs_of_pos (by positivity : 0 < Lx * Ly * Lz * ‖k‖ ^ 2)]
    have him_le : |(Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im| ≤
        ∑ j, |q j| := by
      have hce : ‖Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ))‖ = 1 := by
        have : -Complex.I * (⟪k, r i⟫ : ℂ) = (((-⟪k, r i⟫ : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      exact ((Complex.abs_im_le_norm _).trans (by rw [norm_mul, hce, one_mul])).trans
        (norm_structureFactor_le k q r)
    have hinv_le : 1 / ‖k‖ ≤ Lmax / (2 * π) := by
      calc
        1 / ‖k‖ ≤ 1 / (2 * π / Lmax) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hk_ge
        _ = Lmax / (2 * π) := by field_simp
    calc
      rbeNormConst Lx Ly Lz α * (4 * π * |q i| / (Lx * Ly * Lz * ‖k‖ ^ 2)) *
          |(Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im| * ‖k‖
          = rbeNormConst Lx Ly Lz α * (4 * π * |q i| / (Lx * Ly * Lz)) *
              |(Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im| *
              (1 / ‖k‖) := by field_simp [hk_pos.ne']
      _ ≤ _ := by gcongr
  -- Single-sample expectation `∫ n, g1 n ∂PMF = F_ex`:
  have hg1_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖g1 n‖) := by
    refine ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right M_g).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦
        mul_le_mul_of_nonneg_left (hg1_norm_le n) (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hg1_exp : (∫ n, g1 n ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) = F_ex := by
    rw [(integral_rbeWavevectorPMF hLx hLy hLz hα g1 hg1_sum).2,
      show F_ex = ewald3DFourierForce Lx Ly Lz α q r i from rfl, ewald3DFourierForce_def]
    have hterm : ∀ n, rbeWavevectorProb Lx Ly Lz α n • g1 n =
        -(let k := recipVec3D Lx Ly Lz n.1
          (4 * π * q i / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
            (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) • k) :=
      fun n ↦ by
        dsimp only [g1]
        rw [rbeWavevectorProb_def, rbeSingleSampleForce_def]
        dsimp only
        rw [neg_smul, smul_neg, smul_smul]
        congr 2
        field_simp [hS.ne']
    simp_rw [hterm, tsum_neg]
  -- Single-sample second moment `∫ n, ‖g1 n - F_ex‖ ^ 2 ∂PMF`:
  let Y : {n : ℤ × ℤ × ℤ // n ≠ 0} → EuclideanSpace ℝ (Fin 3) := fun n ↦ g1 n - F_ex
  have hY_norm_le : ∀ n, ‖Y n‖ ≤ M_g + ‖F_ex‖ := fun n ↦
    (norm_sub_le _ _).trans (add_le_add (hg1_norm_le n) le_rfl)
  have hY_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖Y n‖) :=
    ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right (M_g + ‖F_ex‖)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦
        mul_le_mul_of_nonneg_left (hY_norm_le n) (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hY2_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖(‖Y n‖ ^ 2)‖) :=
    ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right
      ((M_g + ‖F_ex‖) ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le n) 2)
          (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hg1_sq_sum : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖(‖g1 n‖ ^ 2)‖) :=
    ((hasSum_rbeWavevectorProb hLx hLy hLz hα).summable.mul_right (M_g ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le (norm_nonneg _)) fun n ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg1_norm_le n) 2)
          (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hY_mean_pmf : (∫ n, Y n ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) = 0 := by
    have hi1 := (integral_rbeWavevectorPMF hLx hLy hLz hα g1 hg1_sum).1
    have hi2 : Integrable (fun _ ↦ F_ex) (rbeWavevectorPMF hLx hLy hLz hα).toMeasure :=
      integrable_const F_ex
    dsimp [Y]
    rw [integral_sub hi1 hi2, hg1_exp, integral_const, probReal_univ, one_smul, sub_self]
  have hY_var_pmf : (∫ n, ‖Y n‖ ^ 2 ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) =
      (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) -
        ‖F_ex‖ ^ 2 := by
    let p_m := (rbeWavevectorPMF hLx hLy hLz hα).toMeasure
    have hexp_sq : ∀ n, ‖Y n‖ ^ 2 = ‖g1 n‖ ^ 2 - 2 * ⟪F_ex, g1 n⟫ + ‖F_ex‖ ^ 2 := fun n ↦ by
      dsimp [Y]; rw [norm_sub_sq_real, real_inner_comm]
    have hi_g1 := (integral_rbeWavevectorPMF hLx hLy hLz hα g1 hg1_sum).1
    have hi_g1_sq := (integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖g1 n‖ ^ 2) hg1_sq_sum).1
    let innerF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) F_ex
    have hi_in : Integrable (fun n ↦ 2 * ⟪F_ex, g1 n⟫) p_m :=
      (innerF.integrable_comp hi_g1).const_mul 2
    have hint_in : (∫ n, 2 * ⟪F_ex, g1 n⟫ ∂p_m) = 2 * ‖F_ex‖ ^ 2 := by
      rw [integral_const_mul]
      have hm := innerF.integral_comp_comm hi_g1
      simp only [innerF, InnerProductSpace.toDual_apply_apply] at hm
      rw [hm, hg1_exp, real_inner_self_eq_norm_sq]
    simp_rw [hexp_sq]
    have hi_diff : Integrable (fun n ↦ ‖g1 n‖ ^ 2 - 2 * ⟪F_ex, g1 n⟫) p_m := hi_g1_sq.sub hi_in
    rw [integral_add hi_diff (integrable_const _), integral_sub hi_g1_sq hi_in,
      hint_in, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hg1_sq_val : (∫ n, ‖g1 n‖ ^ 2 ∂p_m) =
        (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
          ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2 := by
      rw [(integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖g1 n‖ ^ 2) hg1_sq_sum).2]
      simp_rw [smul_eq_mul]
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [g1]
      rw [rbeWavevectorProb_def, rbeSingleSampleForce_def]
      dsimp only
      let k := recipVec3D Lx Ly Lz n.1
      have hk_ne : ‖k‖ ≠ 0 := (recipVec3D_norm_pos hLx hLy hLz n.2).ne'
      rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hS.ne', hLx.ne', hLy.ne', hLz.ne', hk_ne]
    rw [hg1_sq_val]
    ring
  -- Transfer from `p_m` to `(Ω, μ)` via `batch l` and `integral_norm_sq_sum_iid_zero_mean`:
  let X : Fin P → Ω → EuclideanSpace ℝ (Fin 3) := fun l ω ↦ Y (batch l ω)
  have hbatch_meas : ∀ l, AEMeasurable (batch l) μ :=
    fun l ↦ aemeasurable_of_map_eq_rbeWavevectorPMF hLx hLy hLz hα (hlaw l)
  have hX_indep : iIndepFun X μ := hindep.comp (fun _ ↦ Y) (fun _ ↦ measurable_of_countable Y)
  have hX_int : ∀ l, Integrable (X l) μ := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα Y hY_sum).1
    rw [← hlaw l] at hi
    exact hi.comp_aemeasurable (hbatch_meas l)
  have hX_sq_int : ∀ l, Integrable (fun ω ↦ ‖X l ω‖ ^ 2) μ := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖Y n‖ ^ 2) hY2_sum).1
    rw [← hlaw l] at hi
    exact hi.comp_aemeasurable (hbatch_meas l)
  have hX_mean : ∀ l, ∫ ω, X l ω ∂μ = 0 := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα Y hY_sum).1
    rw [← hlaw l] at hi
    rw [← integral_map (hbatch_meas l) hi.aestronglyMeasurable, hlaw l, hY_mean_pmf]
  have hX_var : ∀ l, (∫ ω, ‖X l ω‖ ^ 2 ∂μ) =
      (∫ n, ‖Y n‖ ^ 2 ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) := fun l ↦ by
    have hi := (integral_rbeWavevectorPMF hLx hLy hLz hα (fun n ↦ ‖Y n‖ ^ 2) hY2_sum).1
    rw [← hlaw l] at hi
    rw [← integral_map (hbatch_meas l) hi.aestronglyMeasurable, hlaw l]
  have hfluct_eq : ∀ ω, rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i =
      (1 / (P : ℝ)) • ∑ l : Fin P, X l ω := fun ω ↦ by
    rw [rbeForceFluctuation_def, rbeForceEstimator_def]
    dsimp [X, Y, g1, F_ex]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ P, smul_smul, one_div_mul_cancel (by positivity : (P : ℝ) ≠ 0),
      one_smul]
  have hsum_int : Integrable (fun ω ↦ ∑ l : Fin P, X l ω) μ :=
    integrable_finsetSum _ fun l _ ↦ hX_int l
  have hfluct_int : Integrable (fun ω ↦ rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i)
      μ := (hsum_int.smul (1 / (P : ℝ))).congr (Eventually.of_forall fun ω ↦ (hfluct_eq ω).symm)
  have hfluct_sq_eq : ∀ ω, ‖rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i‖ ^ 2 =
      (1 / (P : ℝ)) ^ 2 * ‖∑ l : Fin P, X l ω‖ ^ 2 := fun ω ↦ by
    rw [hfluct_eq ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hsum_sq_int : Integrable (fun ω ↦ ‖∑ l : Fin P, X l ω‖ ^ 2) μ := by
    have hle : ∀ ω, ‖∑ l : Fin P, X l ω‖ ^ 2 ≤ (P : ℝ) * ∑ l : Fin P, ‖X l ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖∑ l : Fin P, X l ω‖ ≤ ∑ l : Fin P, ‖X l ω‖ := norm_sum_le _ _
      have h2 : (∑ l : Fin P, ‖X l ω‖) ^ 2 ≤ (P : ℝ) * ∑ l : Fin P, ‖X l ω‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l : Fin P ↦ ‖X l ω‖)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    exact ((integrable_finsetSum _ fun l _ ↦ hX_sq_int l).const_mul (P : ℝ)).mono'
      ((continuous_pow 2).comp continuous_norm |>.comp_aestronglyMeasurable
        hsum_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  have hfluct_sq_int :
      Integrable (fun ω ↦ ‖rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i‖ ^ 2) μ :=
    (hsum_sq_int.const_mul ((1 / (P : ℝ)) ^ 2)).congr
      (Eventually.of_forall fun ω ↦ (hfluct_sq_eq ω).symm)
  refine ⟨hfluct_int, hfluct_sq_int, ?_, ?_⟩
  · simp_rw [hfluct_eq]
    rw [integral_smul, integral_finsetSum _ fun l _ ↦ hX_int l]
    simp [hX_mean]
  · simp_rw [hfluct_sq_eq]
    rw [integral_const_mul, integral_norm_sq_sum_iid_zero_mean hX_indep hX_int hX_sq_int hX_mean]
    simp_rw [hX_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hY_var_pmf]
    have hP0 : (P : ℝ) ≠ 0 := by positivity
    field_simp [hP0]
    ring

/-- **Theorem 2.3 (Part 2: Deterministic Closed-Slab $L_z$-Uniform $\mathcal{O}(1/P)$ Bound)**
(`new.tex:400--402`): for any particle configuration `r` in $[0, H]$ (`0 ≤ H`) and any extended
height $L_z \ge \sqrt{\pi} / \alpha$, the force variance scales as $\mathcal{O}(1/P)$ with an
explicit constant completely independent of $L_z$! -/
theorem thm_rbe_variance_le_slab_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Lx Ly Lz H α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hα : 0 < α) (hαz : √π ≤ α * Lz) {P : ℕ} (hP : 1 ≤ P)
    (batch : Fin P → Ω → {n : ℤ × ℤ × ℤ // n ≠ 0})
    (hindep : iIndepFun batch μ)
    (hlaw : ∀ l : Fin P, Measure.map (batch l) μ =
      (rbeWavevectorPMF hLx hLy (pos_of_mul_pos_right ((Real.sqrt_pos.mpr pi_pos).trans_le hαz)
        hα.le) hα).toMeasure)
    {N : ℕ} (q : Fin N → ℝ) {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : InClosedSlab H r)
    (i : Fin N) :
    (∫ ω, ‖rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i‖ ^ 2 ∂μ) ≤
      ((4 * π * q i) ^ 2 / (Lx * Ly) ^ 2 *
        ((2 * α / √π) * (1 + α * Lx / √π) * (1 + α * Ly / √π)) *
        ((2 * α / √π) * (∑ j, |q j|) ^ 2 *
          (H ^ 2 + ∑' m : {m : ℤ × ℤ // m ≠ 0},
            Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) /
              ‖recipVec2D Lx Ly m.1‖ ^ 2))) *
        (1 / (P : ℝ)) := by
  have hLz : 0 < Lz := pos_of_mul_pos_right ((Real.sqrt_pos.mpr pi_pos).trans_le hαz) hα.le
  have hvar := (thm_rbe_unbiased_and_variance hLx hLy hLz hα hP batch hindep hlaw q r i).2.2.2
  rw [hvar]
  have hspi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  -- 1. Bound `S / Lz` uniformly in `Lz`:
  have hS_div_Lz : rbeNormConst Lx Ly Lz α / Lz ≤
      (2 * α / √π) * (1 + α * Lx / √π) * (1 + α * Ly / √π) := by
    have hz1 : 1 + α * Lz / √π ≤ (2 * α / √π) * Lz := by
      have : 1 ≤ α * Lz / √π := (one_le_div hspi).mpr hαz
      linarith [show 2 * (α * Lz / √π) = (2 * α / √π) * Lz by ring]
    have hS_le : rbeNormConst Lx Ly Lz α ≤
        ((2 * α / √π) * (1 + α * Lx / √π) * (1 + α * Ly / √π)) * Lz := by
      have hp := rbeNormConst_le_prod hLx hLy hLz hα
      have hm := mul_le_mul_of_nonneg_left hz1
        (show 0 ≤ (1 + α * Lx / √π) * (1 + α * Ly / √π) by positivity)
      linarith
    exact (div_le_iff₀ hLz).mpr hS_le
  -- 2. Bound `(1 / Lz) * ∑_{k ≠ 0} exp(-k^2/(4α^2)) / k^2 * Im(...)^2` uniformly in `Lz` by
  --    splitting `(n_x, n_y) = 0` (where `|Im| ≤ (∑ |q_j|) * H * |k_z|`) vs `(n_x, n_y) ≠ 0`:
  let Q1 : ℝ := ∑ j, |q j|
  have hs_2d : Summable (fun m : {m : ℤ × ℤ // m ≠ 0} ↦
      Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) / ‖recipVec2D Lx Ly m.1‖ ^ 2) := by
    have hmax : 0 < max Lx Ly := lt_max_of_lt_left hLx
    let hmin := 2 * π / max Lx Ly
    have hhmin : 0 < hmin := by dsimp [hmin]; positivity
    have hs_dom := (summable_exp_neg_mul_recipVec2D_div_norm hLx hLy
      (show 0 < hmin / (4 * α ^ 2) by positivity)).mul_left (1 / hmin)
    refine hs_dom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hge : hmin ≤ ‖recipVec2D Lx Ly m.1‖ := two_pi_div_max_le_recipVec2D_norm hLx hLy m.2
    have hpos : 0 < ‖recipVec2D Lx Ly m.1‖ := hhmin.trans_le hge
    have hexp_le : Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) ≤
        Real.exp (-(hmin / (4 * α ^ 2)) * ‖recipVec2D Lx Ly m.1‖) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hge
        (show 0 ≤ ‖recipVec2D Lx Ly m.1‖ / (4 * α ^ 2) by positivity)
      linarith [show -‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2) =
          -(‖recipVec2D Lx Ly m.1‖ * (‖recipVec2D Lx Ly m.1‖ / (4 * α ^ 2))) by ring,
        show -(hmin / (4 * α ^ 2)) * ‖recipVec2D Lx Ly m.1‖ =
          -(hmin * (‖recipVec2D Lx Ly m.1‖ / (4 * α ^ 2))) by ring]
    calc
      Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) / ‖recipVec2D Lx Ly m.1‖ ^ 2
          ≤ Real.exp (-(hmin / (4 * α ^ 2)) * ‖recipVec2D Lx Ly m.1‖) /
              (hmin * ‖recipVec2D Lx Ly m.1‖) := by
            refine (div_le_div_of_nonneg_right hexp_le (by positivity)).trans ?_
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
              (by rw [sq]; exact mul_le_mul_of_nonneg_right hge hpos.le)
      _ = (1 / hmin) * (Real.exp (-(hmin / (4 * α ^ 2)) * ‖recipVec2D Lx Ly m.1‖) /
            ‖recipVec2D Lx Ly m.1‖) := by ring
  let g_dom : (ℤ × ℤ) × ℤ → ℝ := fun p ↦
    (if p.1 = 0 then Q1 ^ 2 * H ^ 2
      else Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly p.1‖ ^ 2 / (4 * α ^ 2)) /
        ‖recipVec2D Lx Ly p.1‖ ^ 2)) *
      Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (p.2 : ℝ) ^ 2)
  have hg_xy_sum : Summable (fun m : ℤ × ℤ ↦
      if m = 0 then Q1 ^ 2 * H ^ 2
      else Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * α ^ 2)) /
        ‖recipVec2D Lx Ly m‖ ^ 2)) := by
    let f_nz : ℤ × ℤ → ℝ := fun m ↦
      if m ∈ ({m : ℤ × ℤ | m ≠ 0} : Set (ℤ × ℤ)) then
        Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * α ^ 2)) / ‖recipVec2D Lx Ly m‖ ^ 2)
      else 0
    have hfnz_sum : Summable f_nz := by
      let f0 : ℤ × ℤ → ℝ := fun m ↦
        Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * α ^ 2)) / ‖recipVec2D Lx Ly m‖ ^ 2)
      have hs_ind : Summable (({m : ℤ × ℤ | m ≠ 0} : Set (ℤ × ℤ)).indicator f0) :=
        (summable_subtype_iff_indicator (f := f0)).mp (hs_2d.mul_left (Q1 ^ 2))
      exact hs_ind.congr fun m ↦ by
        by_cases hm : m = 0 <;> simp [f_nz, f0, hm, Set.indicator]
    have h0_sum : Summable (fun m : ℤ × ℤ ↦ if m = 0 then Q1 ^ 2 * H ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]
    refine (h0_sum.add hfnz_sum).congr fun m ↦ ?_
    by_cases hm : m = 0 <;> simp [f_nz, hm]
  have hgz_sum : Summable (fun nz : ℤ ↦ Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2)) :=
    summable_int_exp_neg_sq (by positivity)
  have hg_dom_sum : Summable g_dom :=
    hg_xy_sum.mul_of_nonneg hgz_sum (fun m ↦ by dsimp only; split_ifs <;> positivity)
      (fun _ ↦ (Real.exp_pos _).le)
  have hpt_le : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      (let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
        ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) ≤
      g_dom (((n.1).1, (n.1).2.1), (n.1).2.2) := fun n ↦ by
    rcases n with ⟨⟨nx, ny, nz⟩, hn0⟩
    dsimp only [g_dom]
    let k := recipVec3D Lx Ly Lz (nx, ny, nz)
    have hk_decomp : ‖k‖ ^ 2 = ‖recipVec2D Lx Ly (nx, ny)‖ ^ 2 +
        (2 * π * (nz : ℝ) / Lz) ^ 2 := by
      dsimp only [k]
      rw [recipVec3D_def, recipVec2D_def, norm_sq_vec3, norm_sq_vec3]; ring
    have hexp_decomp : Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) =
        Real.exp (-‖recipVec2D Lx Ly (nx, ny)‖ ^ 2 / (4 * α ^ 2)) *
          Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2) := by
      rw [← Real.exp_add, hk_decomp]; congr 1; field_simp [hLz.ne', hα.ne']; ring
    split_ifs with hxy0
    · have hnx0 : nx = 0 := congrArg Prod.fst hxy0
      have hny0 : ny = 0 := congrArg Prod.snd hxy0
      have hnz_ne : nz ≠ 0 := fun hnz0 ↦ hn0 (Prod.ext hnx0 (Prod.ext hny0 hnz0))
      have hk_xy0 : recipVec2D Lx Ly (nx, ny) = 0 := by
        rw [hxy0]; simp
      have hk_sq : ‖k‖ ^ 2 = (2 * π * (nz : ℝ) / Lz) ^ 2 := by
        rw [hk_decomp, hk_xy0, norm_zero, zero_pow two_ne_zero, zero_add]
      have hk_pos : 0 < ‖k‖ := recipVec3D_norm_pos hLx hLy hLz hn0
      -- On `(n_x, n_y) = 0`, `⟪k, r_j - r_i⟫ = k_z * (z_j - z_i)` so `|Im| ≤ Q1 * H * ‖k‖`:
      have him_sin : (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im =
          ∑ j, q j * Real.sin ((2 * π * (nz : ℝ) / Lz) * (coordZ (r j) - coordZ (r i))) := by
        rw [structureFactor_def, Finset.mul_sum, Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hin : ⟪k, r j⟫ - ⟪k, r i⟫ =
            (2 * π * (nz : ℝ) / Lz) * (coordZ (r j) - coordZ (r i)) := by
          rw [← inner_sub_right]
          dsimp only [k]
          rw [recipVec3D_def, inner_eq_coord, hnx0, hny0]
          simp
        have hmul_c : Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
            ((q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ))) =
            (q j : ℂ) * Complex.exp ((((2 * π * (nz : ℝ) / Lz) *
              (coordZ (r j) - coordZ (r i)) : ℝ) : ℂ) * Complex.I) := by
          rw [← mul_assoc, mul_comm (Complex.exp _) (q j : ℂ), mul_assoc, ← Complex.exp_add]
          congr 2
          rw [← hin]; push_cast; ring
        rw [hmul_c, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im,
          zero_add, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one,
          mul_zero, add_zero]
      have him_abs : |(Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im| ≤
          Q1 * H * ‖k‖ := by
        have hkz_abs : |2 * π * (nz : ℝ) / Lz| = ‖k‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← hk_sq, Real.sqrt_sq hk_pos.le]
        rw [him_sin]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        dsimp [Q1]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hsin_le : |Real.sin ((2 * π * (nz : ℝ) / Lz) * (coordZ (r j) - coordZ (r i)))| ≤
            ‖k‖ * H := by
          refine Real.abs_sin_le_abs.trans ?_
          rw [abs_mul, hkz_abs]
          exact mul_le_mul_of_nonneg_left (abs_coordZ_sub_le hr j i) hk_pos.le
        calc
          |q j| * _ ≤ |q j| * (‖k‖ * H) := mul_le_mul_of_nonneg_left hsin_le (abs_nonneg _)
          _ = |q j| * H * ‖k‖ := by ring
      have him_sq : ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2 ≤
          Q1 ^ 2 * H ^ 2 * ‖k‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) him_abs 2
        rw [sq_abs] at hsq
        linarith [show (Q1 * H * ‖k‖) ^ 2 = Q1 ^ 2 * H ^ 2 * ‖k‖ ^ 2 by ring]
      rw [hexp_decomp, hk_xy0, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
        one_mul]
      calc
        Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2) / ‖k‖ ^ 2 * _
            ≤ Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2) / ‖k‖ ^ 2 *
                (Q1 ^ 2 * H ^ 2 * ‖k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left him_sq (by positivity)
        _ = Q1 ^ 2 * H ^ 2 * Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2) := by
              field_simp [hk_pos.ne']
    · -- On `(n_x, n_y) ≠ 0`, `‖k‖^2 ≥ ‖h‖^2` and `|Im| ≤ Q1`:
      have hh_pos : 0 < ‖recipVec2D Lx Ly (nx, ny)‖ :=
        recipVec2D_norm_pos hLx hLy hxy0
      have hk_ge_h : ‖recipVec2D Lx Ly (nx, ny)‖ ^ 2 ≤ ‖k‖ ^ 2 := by
        rw [hk_decomp]; nlinarith [sq_nonneg (2 * π * (nz : ℝ) / Lz)]
      have him_sq : ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2 ≤
          Q1 ^ 2 := by
        have hce : ‖Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ))‖ = 1 := by
          have : -Complex.I * (⟪k, r i⟫ : ℂ) = (((-⟪k, r i⟫ : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have h1 : |(Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im| ≤ Q1 :=
          ((Complex.abs_im_le_norm _).trans (by rw [norm_mul, hce, one_mul])).trans
            (norm_structureFactor_le k q r)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [hexp_decomp]
      calc
        (Real.exp (-‖recipVec2D Lx Ly (nx, ny)‖ ^ 2 / (4 * α ^ 2)) *
            Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2)) / ‖k‖ ^ 2 * _
            ≤ (Real.exp (-‖recipVec2D Lx Ly (nx, ny)‖ ^ 2 / (4 * α ^ 2)) *
                Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2)) /
                ‖recipVec2D Lx Ly (nx, ny)‖ ^ 2 * Q1 ^ 2 := by
              refine mul_le_mul (div_le_div_of_nonneg_left (by positivity)
                (sq_pos_of_pos hh_pos) hk_ge_h) him_sq (sq_nonneg _) (by positivity)
        _ = Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly (nx, ny)‖ ^ 2 / (4 * α ^ 2)) /
              ‖recipVec2D Lx Ly (nx, ny)‖ ^ 2) *
              Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2) := by ring
  let emb : {n : ℤ × ℤ × ℤ // n ≠ 0} → (ℤ × ℤ) × ℤ := fun n ↦ (((n.1).1, (n.1).2.1), (n.1).2.2)
  have hemb_inj : Function.Injective emb := fun a b h ↦ by
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p ↦ p.1.1) h)
      (Prod.ext (congrArg (fun p ↦ p.1.2) h) (congrArg (fun p ↦ p.2) h))
  have hs_lhs : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
        ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) :=
    (hg_dom_sum.comp_injective hemb_inj).of_nonneg_of_le (fun _ ↦ by positivity) hpt_le
  have htsum_le_dom : (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
        ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) ≤
      ∑' p : (ℤ × ℤ) × ℤ, g_dom p := by
    have h1 : _ ≤ ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0}, g_dom (emb n) :=
      hs_lhs.tsum_le_tsum hpt_le (hg_dom_sum.comp_injective hemb_inj)
    exact h1.trans (tsum_comp_le_tsum_of_inj hg_dom_sum
      (fun p ↦ by dsimp [g_dom]; split_ifs <;> positivity) hemb_inj)
  have hdom_eval : (∑' p : (ℤ × ℤ) × ℤ, g_dom p) ≤
      ((2 * α / √π) * Lz) *
        (Q1 ^ 2 * (H ^ 2 + ∑' m : {m : ℤ × ℤ // m ≠ 0},
          Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) /
            ‖recipVec2D Lx Ly m.1‖ ^ 2)) := by
    dsimp [g_dom]
    rw [← hg_xy_sum.tsum_mul_tsum hgz_sum hg_dom_sum]
    have hxy_val : (∑' m : ℤ × ℤ,
        if m = 0 then Q1 ^ 2 * H ^ 2
        else Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * α ^ 2)) /
          ‖recipVec2D Lx Ly m‖ ^ 2)) =
        Q1 ^ 2 * (H ^ 2 + ∑' m : {m : ℤ × ℤ // m ≠ 0},
          Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) /
            ‖recipVec2D Lx Ly m.1‖ ^ 2) := by
      classical
      rw [hg_xy_sum.tsum_eq_add_tsum_ite 0]
      simp only [↓reduceIte]
      have hsub := tsum_subtype ({m : ℤ × ℤ | m ≠ 0} : Set (ℤ × ℤ)) (fun m ↦
        Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly m‖ ^ 2 / (4 * α ^ 2)) /
          ‖recipVec2D Lx Ly m‖ ^ 2))
      have hite_eq : (∑' x : ℤ × ℤ,
          if x = 0 then 0
          else if x = 0 then Q1 ^ 2 * H ^ 2
            else Q1 ^ 2 * (Real.exp (-‖recipVec2D Lx Ly x‖ ^ 2 / (4 * α ^ 2)) /
              ‖recipVec2D Lx Ly x‖ ^ 2)) =
          Q1 ^ 2 * ∑' m : {m : ℤ × ℤ // m ≠ 0},
            Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) /
              ‖recipVec2D Lx Ly m.1‖ ^ 2 := by
        rw [← tsum_mul_left]
        refine Eq.trans ?_ hsub.symm
        refine tsum_congr fun x ↦ ?_
        by_cases hx : x = 0 <;> simp [hx, Set.indicator]
      rw [hite_eq]; ring
    have hz_val : (∑' nz : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2)) ≤
        (2 * α / √π) * Lz := by
      have hb := tsum_int_exp_neg_sq_le (a := π ^ 2 / (α ^ 2 * Lz ^ 2)) (by positivity)
      have hsq_id : √(π / (π ^ 2 / (α ^ 2 * Lz ^ 2))) = α * Lz / √π := by
        have harg : π / (π ^ 2 / (α ^ 2 * Lz ^ 2)) = (α * Lz / √π) ^ 2 := by
          have hs2 : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
          field_simp [pi_pos.ne', hspi.ne', hα.ne', hLz.ne']
          rw [hs2]
        rw [harg, Real.sqrt_sq (by positivity)]
      rw [hsq_id] at hb
      have h1 : 1 ≤ α * Lz / √π := (one_le_div hspi).mpr hαz
      linarith [show 2 * (α * Lz / √π) = (2 * α / √π) * Lz by ring]
    rw [hxy_val, mul_comm]
    exact mul_le_mul_of_nonneg_right hz_val
      (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity)))
  have hsum_div_Lz : (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
        ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) / Lz ≤
      (2 * α / √π) * Q1 ^ 2 *
        (H ^ 2 + ∑' m : {m : ℤ × ℤ // m ≠ 0},
          Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) /
            ‖recipVec2D Lx Ly m.1‖ ^ 2) := by
    rw [div_le_iff₀ hLz]
    exact htsum_le_dom.trans (by linarith [hdom_eval])
  -- Combine both `Lz`-uniform bounds:
  have hmain_prod :
      (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) ≤
      (4 * π * q i) ^ 2 / (Lx * Ly) ^ 2 *
        ((2 * α / √π) * (1 + α * Lx / √π) * (1 + α * Ly / √π)) *
        ((2 * α / √π) * Q1 ^ 2 *
          (H ^ 2 + ∑' m : {m : ℤ × ℤ // m ≠ 0},
            Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) /
              ‖recipVec2D Lx Ly m.1‖ ^ 2)) := by
    have hrew : (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) =
        ((4 * π * q i) ^ 2 / (Lx * Ly) ^ 2) * (rbeNormConst Lx Ly Lz α / Lz) *
          ((∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
            let k := recipVec3D Lx Ly Lz n.1
            Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) /
            Lz) := by
      field_simp [hLx.ne', hLy.ne', hLz.ne']
    rw [hrew]
    have hm12 := mul_le_mul hS_div_Lz hsum_div_Lz
      (div_nonneg (tsum_nonneg fun _ ↦ by positivity) hLz.le) (by positivity)
    calc
      _ = ((4 * π * q i) ^ 2 / (Lx * Ly) ^ 2) *
            ((rbeNormConst Lx Ly Lz α / Lz) * _) := by ring
      _ ≤ ((4 * π * q i) ^ 2 / (Lx * Ly) ^ 2) * _ :=
            mul_le_mul_of_nonneg_left hm12 (by positivity)
      _ = _ := by ring
  have hsub_le : (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) -
        ‖ewald3DFourierForce Lx Ly Lz α q r i‖ ^ 2 ≤
      (4 * π * q i) ^ 2 / (Lx * Ly) ^ 2 *
        ((2 * α / √π) * (1 + α * Lx / √π) * (1 + α * Ly / √π)) *
        ((2 * α / √π) * Q1 ^ 2 *
          (H ^ 2 + ∑' m : {m : ℤ × ℤ // m ≠ 0},
            Real.exp (-‖recipVec2D Lx Ly m.1‖ ^ 2 / (4 * α ^ 2)) /
              ‖recipVec2D Lx Ly m.1‖ ^ 2)) := by
    linarith [sq_nonneg ‖ewald3DFourierForce Lx Ly Lz α q r i‖, hmain_prod]
  calc
    (1 / (P : ℝ)) * _
        ≤ (1 / (P : ℝ)) * _ := mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = _ := by dsimp [Q1]; ring

/-- **Theorem 2.3 (Part 3: Debye--Hückel Screened $(N, L_z)$-Uniform $\mathcal{O}(1/P)$ Bound)**
(`new.tex:401--427`): under Debye--Hückel long-wavelength screening
$|\mathrm{Im}(e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}\rho(\bm{k}))|^2 \le
C_{\mathrm{DH}} \frac{\|\bm{k}\|^2}{\|\bm{k}\|^2 + \kappa^2}$ ($\kappa > 0$) in the macroscopic
regime $\alpha L_x, \alpha L_y, \alpha L_z \ge \sqrt{\pi}$, the variance is bounded by
$\frac{1024 \, \alpha^6 q_i^2 C_{\mathrm{DH}}}{\pi \kappa^2 P}$, completely independent of both
$N$ and $L_z$! -/
theorem thm_rbe_variance_le_debye_huckel {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Lx Ly Lz α C_DH κ : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hα : 0 < α) (hαx : √π ≤ α * Lx) (hαy : √π ≤ α * Ly) (hαz : √π ≤ α * Lz)
    (hCDH : 0 ≤ C_DH) (hκ : 0 < κ) {P : ℕ} (hP : 1 ≤ P)
    (batch : Fin P → Ω → {n : ℤ × ℤ × ℤ // n ≠ 0})
    (hindep : iIndepFun batch μ)
    (hlaw : ∀ l : Fin P, Measure.map (batch l) μ = (rbeWavevectorPMF hLx hLy hLz hα).toMeasure)
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N)
    (hDH : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2 ≤
        C_DH * (‖k‖ ^ 2 / (‖k‖ ^ 2 + κ ^ 2))) :
    (∫ ω, ‖rbeForceFluctuation Lx Ly Lz α (fun l ↦ batch l ω) q r i‖ ^ 2 ∂μ) ≤
      (1024 * α ^ 6 * q i ^ 2 * C_DH / (π * κ ^ 2)) * (1 / (P : ℝ)) := by
  have hvar := (thm_rbe_unbiased_and_variance hLx hLy hLz hα hP batch hindep hlaw q r i).2.2.2
  rw [hvar]
  have hs_lhs : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
        ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) := by
    refine ((summable_rbeNormConst hLx hLy hLz hα).mul_left (C_DH / κ ^ 2)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    dsimp only
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ne : ‖k‖ ≠ 0 := (recipVec3D_norm_pos hLx hLy hLz n.2).ne'
    calc
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * _
          ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              (C_DH * (‖k‖ ^ 2 / (‖k‖ ^ 2 + κ ^ 2))) :=
            mul_le_mul_of_nonneg_left (hDH n) (by positivity)
      _ = C_DH / (‖k‖ ^ 2 + κ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) := by
            field_simp [hk_ne]
      _ ≤ (C_DH / κ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hCDH (sq_pos_of_pos hκ) (by nlinarith [sq_nonneg ‖k‖]))
              (Real.exp_pos _).le
  have hsum_le : (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      let k := recipVec3D Lx Ly Lz n.1
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
        ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) ≤
      (C_DH / κ ^ 2) * rbeNormConst Lx Ly Lz α := by
    rw [rbeNormConst_def, ← tsum_mul_left]
    refine hs_lhs.tsum_le_tsum (fun n ↦ ?_)
      ((summable_rbeNormConst hLx hLy hLz hα).mul_left (C_DH / κ ^ 2))
    dsimp only
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ne : ‖k‖ ≠ 0 := (recipVec3D_norm_pos hLx hLy hLz n.2).ne'
    calc
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 * _
          ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              (C_DH * (‖k‖ ^ 2 / (‖k‖ ^ 2 + κ ^ 2))) :=
            mul_le_mul_of_nonneg_left (hDH n) (by positivity)
      _ = C_DH / (‖k‖ ^ 2 + κ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) := by
            field_simp [hk_ne]
      _ ≤ (C_DH / κ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hCDH (sq_pos_of_pos hκ) (by nlinarith [sq_nonneg ‖k‖]))
              (Real.exp_pos _).le
  have hS_ub := rbeNormConst_le_eight_mul_vol hLx hLy hLz hα hαx hαy hαz
  have hS_nn := (rbeNormConst_pos hLx hLy hLz hα).le
  have hS2_ub : (rbeNormConst Lx Ly Lz α) ^ 2 ≤
      64 * α ^ 6 * (Lx * Ly * Lz) ^ 2 / π ^ 3 := by
    have hsq := pow_le_pow_left₀ hS_nn hS_ub 2
    have hrhs : (8 * α ^ 3 * (Lx * Ly * Lz) / (π * √π)) ^ 2 =
        64 * α ^ 6 * (Lx * Ly * Lz) ^ 2 / π ^ 3 := by
      have hs2 : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
      field_simp [pi_pos.ne', (Real.sqrt_pos.mpr pi_pos).ne']
      rw [hs2]; ring
    rwa [hrhs] at hsq
  have hterm_ub : (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
      (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
        let k := recipVec3D Lx Ly Lz n.1
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
          ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) -
      ‖ewald3DFourierForce Lx Ly Lz α q r i‖ ^ 2 ≤
      1024 * α ^ 6 * q i ^ 2 * C_DH / (π * κ ^ 2) := by
    have h1 : (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
        (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          let k := recipVec3D Lx Ly Lz n.1
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
            ((Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) ^ 2) ≤
        ((4 * π * q i) ^ 2 * C_DH / ((Lx * Ly * Lz) ^ 2 * κ ^ 2)) *
          (rbeNormConst Lx Ly Lz α) ^ 2 := by
      calc
        _ ≤ (4 * π * q i) ^ 2 * rbeNormConst Lx Ly Lz α / (Lx * Ly * Lz) ^ 2 *
              ((C_DH / κ ^ 2) * rbeNormConst Lx Ly Lz α) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = _ := by ring
    have h2 : ((4 * π * q i) ^ 2 * C_DH / ((Lx * Ly * Lz) ^ 2 * κ ^ 2)) *
        (rbeNormConst Lx Ly Lz α) ^ 2 ≤
        1024 * α ^ 6 * q i ^ 2 * C_DH / (π * κ ^ 2) := by
      calc
        _ ≤ ((4 * π * q i) ^ 2 * C_DH / ((Lx * Ly * Lz) ^ 2 * κ ^ 2)) *
              (64 * α ^ 6 * (Lx * Ly * Lz) ^ 2 / π ^ 3) :=
            mul_le_mul_of_nonneg_left hS2_ub (by positivity)
        _ = 1024 * α ^ 6 * q i ^ 2 * C_DH / (π * κ ^ 2) := by
            field_simp [hLx.ne', hLy.ne', hLz.ne', pi_pos.ne', hκ.ne']; ring
    linarith [sq_nonneg ‖ewald3DFourierForce Lx Ly Lz α q r i‖, h1, h2]
  calc
    (1 / (P : ℝ)) * _
        ≤ (1 / (P : ℝ)) * (1024 * α ^ 6 * q i ^ 2 * C_DH / (π * κ ^ 2)) :=
          mul_le_mul_of_nonneg_left hterm_ub (by positivity)
    _ = _ := mul_comm _ _

/-- **Joint Non-Vacuity Witness for Theorem 2.3**: for any box dimensions $L_x, L_y, L_z, \alpha >
0$ and batch size $P \ge 1$, the canonical product space
`Measure.pi (fun _ : Fin P ↦ (rbeWavevectorPMF hLx hLy hLz hα).toMeasure)` jointly satisfies all
standing probability and independence hypotheses of `thm_rbe_unbiased_and_variance`. -/
theorem rbe_iid_batch_nonvacuous {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) (P : ℕ) :
    let Ω := Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0}
    let μ : Measure Ω := Measure.pi (fun _ : Fin P ↦ (rbeWavevectorPMF hLx hLy hLz hα).toMeasure)
    let batch : Fin P → Ω → {n : ℤ × ℤ × ℤ // n ≠ 0} := fun l ω ↦ ω l
    IsProbabilityMeasure μ ∧ iIndepFun batch μ ∧
      ∀ l : Fin P, Measure.map (batch l) μ = (rbeWavevectorPMF hLx hLy hLz hα).toMeasure := by
  intro Ω μ batch
  refine ⟨inferInstance, ?_, fun l ↦ ?_⟩
  · simpa [batch] using iIndepFun_pi (μ := fun _ : Fin P ↦
      (rbeWavevectorPMF hLx hLy hLz hα).toMeasure) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id.aemeasurable)
  · exact (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin P ↦
      (rbeWavevectorPMF hLx hLy hLz hα).toMeasure) l).map_eq

end Papers.arxiv_2405_06333

end

end
