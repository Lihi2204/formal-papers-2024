module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import Papers.arxiv_2401_04640.Prob
public import Papers.arxiv_2401_04640.SmoothingExamples
public import Papers.arxiv_2401_04640.NesterovSmoothing
public import Papers.arxiv_2401_04640.CoordDescent
public import Papers.arxiv_2401_04640.AccelCoordDescent
public import Papers.arxiv_2401_04640.RelativeSmooth
public import Papers.arxiv_2401_04640.RelativeSmoothKL
public import Papers.arxiv_2401_04640.RelativeSmoothExamples
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

Joint intended-domain non-vacuity witnesses on genuine Euclidean spaces `Euc 2` with
`BlockPartition.scalar 2` and canonical `infinitePi` probability spaces across Sections 2–5:

- `witness_moreau_nonsmooth_norm`: nonsmooth `F(x) = ‖x‖` with Moreau envelope (`γ = 1`),
  jointly instantiating `IsSmoothApprox` (`B ≠ id`), `HasFunctionalQGrowthOn`,
  `HasSmoothQGrowthOn`, and `theorem_alg1_convex_orig`, `theorem_alg2_convex_orig_zero`,
  `theorem_alg1_qgrowth_orig_of_eucl`, and `theorem_restarted_doubling`.
- `witness_nesterov_nonsmooth_norm`: Nesterov smoothing with strictly positive smoothing error
  `D > 0` on `F(x) = (1/2) ‖x‖^2 + ‖x‖` over `Q = closedBall 0 1`, instantiating `IsSmoothApprox`
  and `theorem_alg2_convex_orig_zero`.
- `witness_rrcd_quarticComposite`: nonseparable quartic composite objective
  `quarticComposite (fun z ↦ (1/2) ‖z‖^2) id ([[2,1],[0,1]]) 0 (1/2)` (not globally
  Lipschitz-gradient), jointly instantiating `IsRelSmoothAssump.of_closedBall`,
  `existsUnique_rrcdSubproblemSol_pNormKernel`, `theorem_rrcd_convex`, `lemma_rrcd_kl_limitPts`,
  `theorem_rrcd_kl_egorov_step`, and `theorem_rrcd_kl`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace BigOperators

private lemma hasGradientAt_half_norm_sq_w {n : ℕ} (x : Euc n) :
    HasGradientAt (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h : (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
      quadFun (ContinuousLinearMap.id ℝ (Euc n)) 0 := by
    ext z
    change (1 / 2 : ℝ) * ‖z‖ ^ 2 = (1 / 2 : ℝ) * ⟪z, z⟫ + ⟪(0 : Euc n), z⟫
    rw [real_inner_self_eq_norm_sq, inner_zero_left, add_zero]
  rw [h]
  simpa using hasGradientAt_quadFun (A := ContinuousLinearMap.id ℝ (Euc n))
    (fun _ _ ↦ rfl) (0 : Euc n) x

private lemma convexOn_half_norm_sq_w {n : ℕ} :
    ConvexOn ℝ Set.univ (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri := (norm_add_le (a • x) (b • y)).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have ha' : a = 1 - b := by linarith
  subst ha'; nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, mul_nonneg ha hb,
    sq_nonneg (‖x‖ - ‖y‖)]

private lemma erealMinimizers_eq_singleton_zero_w {n : ℕ} {f : Euc n → ℝ}
    (hf0 : f 0 = 0) (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x, f x ≤ 0 → x = 0) :
    erealMinimizers (fun x ↦ (f x : EReal)) = {0} := by
  ext y; refine ⟨fun hy ↦ ?_, fun hy z ↦ ?_⟩
  · have h0 := hy 0; dsimp only at h0; rw [hf0] at h0
    exact Set.mem_singleton_iff.mpr (hf_zero y (EReal.coe_le_coe_iff.mp h0))
  · rw [Set.mem_singleton_iff.mp hy]; dsimp only; rw [hf0]
    exact EReal.coe_le_coe_iff.mpr (hf_nn z)

private lemma isProj_singleton_zero_w {n N : ℕ} (P : BlockPartition n N) (L : Fin N → ℝ)
    {F : Euc n → EReal} (hmin : erealMinimizers F = {0}) (z : Euc n) :
    IsEuclProj (erealMinimizers F) z 0 ∧ IsWeightedProj P L (erealMinimizers F) z 0 := by
  rw [hmin]
  exact ⟨⟨rfl, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩,
    ⟨rfl, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩⟩

private lemma scalar_proj_norm_sq_w {n : ℕ} (i : Fin n) (x : Euc n) :
    ‖(BlockPartition.scalar n).proj i x‖ ^ 2 = (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  change ∑ j : Fin 1, ⟪(BlockPartition.scalar n).proj i x j,
    (BlockPartition.scalar n).proj i x j⟫ = (x i) ^ 2
  rw [Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial, sq]; rfl

private lemma scalar_weightedNormSq_w {n : ℕ} (L : Fin n → ℝ) (α : ℝ) (x : Euc n) :
    (BlockPartition.scalar n).weightedNormSq L α x = ∑ i : Fin n, (L i) ^ α * (x i) ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ by rw [scalar_proj_norm_sq_w]

private lemma norm_sq_euc2_w (x : Euc 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]

private lemma norm_euc2_e0_w : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by rw [norm_sq_euc2_w]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]

/-- Joint intended-domain non-vacuity witness on `Euc 2` with `BlockPartition.scalar 2` for the
genuinely nonsmooth objective `F(x) = ‖x‖` smoothed by its Moreau envelope (`γ = 1`):
simultaneously verifies nonsmoothness of `F`, `IsSmoothApprox`, `HasFunctionalQGrowthOn`,
`HasSmoothQGrowthOn`, and invokes `theorem_alg1_convex_orig`, `theorem_alg2_convex_orig_zero`,
`theorem_alg1_qgrowth_orig_of_eucl`, and `theorem_restarted_doubling` on canonical
`infinitePi` probability spaces. -/
theorem witness_moreau_nonsmooth_norm :
    ∃ (F : Euc 2 → EReal) (Fγ : Euc 2 → ℝ) (B : Euc 2 → Euc 2) (L : Fin 2 → ℝ)
      (x₀ : Euc 2) (εBar : ℝ) (K : ℕ → ℕ)
      (μ₁ : Measure (ℕ → Fin 2)) (μ₂ : Measure (ℕ × ℕ → Fin 2)),
      let P := BlockPartition.scalar 2
      let idx₁ : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
      let idx₂ : ℕ → ℕ → (ℕ × ℕ → Fin 2) → Fin 2 := fun r k ω ↦ ω (r, k)
      ¬ DifferentiableAt ℝ (fun x : Euc 2 ↦ (F x).toReal) 0 ∧
      IsSmoothApprox P F 0 Fγ 0 1 B id 0 L ∧
      HasFunctionalQGrowthOn F 0 Set.univ 1 1 ∧
      HasSmoothQGrowthOn P L F 0 Fγ (levelSet Fγ x₀) (1 / 2) 2 ∧
      IsCoordSampler μ₁ idx₁ (coordProb L 0) ∧
      IsEpochCoordSampler μ₂ idx₂ (coordProb L 0) ∧
      IsDoublingSchedule K 1 ∧
      (∀ k : ℕ,
        (∫ ω, (F (B (alg1Iter P Fγ L x₀ idx₁ k ω))).toReal ∂μ₁) - 0 ≤
          (2 * weightSum L 0 * (2 : ℝ) ^ 2) / ((k : ℝ) + 4) + (1 : ℝ) * 0) ∧
      (∀ k : ℕ, 0 < k →
        ∫ ω, (F (B (alg2Iter P Fγ L 0 0 x₀ idx₁ k ω).x)).toReal ∂μ₁ - 0 ≤
          2 * (weightSum L (0 / 2)) ^ 2 * P.weightedNormSq L (1 - 0) (x₀ - 0) / (k : ℝ) ^ 2 +
            (1 : ℝ) * 0) ∧
      (∀ k : ℕ,
        (1 / 2 : ℝ) * ∫ ω, P.weightedNormSq L 1 (alg1Iter P Fγ L x₀ idx₁ k ω - 0) ∂μ₁ +
            ∫ ω, ((F (B (alg1Iter P Fγ L x₀ idx₁ k ω))).toReal - 0) ∂μ₁ ≤
          qgrowthRate 2 (1 / 2) 2 (Fγ x₀ - 0 + 2) ^ k *
            ((1 / 2 : ℝ) * P.weightedNormSq L 1 (x₀ - 0) + (Fγ x₀ - 0)) + (1 : ℝ) * 0) ∧
      (let δ₀ := Fγ x₀ - 0
       let KStar := restartPeriod 2 F x₀ 0 (1 / 2) 2 (Real.exp (-2))
       let J := Nat.ceil (max (Real.logb 2 ((KStar : ℝ) / ((1 : ℕ) : ℝ))) 0) +
         Nat.ceil (Real.logb 2 (Real.log (δ₀ / εBar) / 2))
       0 < εBar ∧
       ∫ ω, ((F (B (alg3Iter P Fγ L K x₀ idx₂ (2 ^ J) ω))).toReal - 0) ∂μ₂ ≤
         εBar + (1 : ℝ) * 0) := by
  let F : Euc 2 → EReal := fun x ↦ (‖x‖ : EReal)
  let γ : NNReal := 1
  let Fγ : Euc 2 → ℝ := TauCeti.moreauEnvelope F γ
  let B : Euc 2 → Euc 2 := TauCeti.proximalMap F γ
  let L : Fin 2 → ℝ := fun _ ↦ (γ : ℝ)⁻¹
  let x₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hL_eq : ∀ i : Fin 2, L i = 1 := fun _ ↦ by simp [L, γ]
  have hL_pos : ∀ i : Fin 2, 0 < L i := fun i ↦ by rw [hL_eq i]; exact zero_lt_one
  have hF_prop : TauCeti.IsProper F := TauCeti.isProper_coe (fun x : Euc 2 ↦ ‖x‖)
  have hF_conv : Convex ℝ {p : Euc 2 × ℝ | F p.1 ≤ p.2} := fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦ by
    simp only [Set.mem_ofPred_eq, F, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have htri := (norm_add_le (a • p₁.1) (b • p₂.1)).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  have hF_lsc : LowerSemicontinuous F :=
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
  have hFStar_le : ∀ x : Euc 2, ((0 : ℝ) : EReal) ≤ F x := fun x ↦
    EReal.coe_le_coe_iff.mpr (norm_nonneg x)
  let P := BlockPartition.scalar 2
  have happrox := isSmoothApprox_moreauEnvelope P hF_prop hF_conv hF_lsc (γ := γ) one_pos hFStar_le
  have hnondiff : ¬ DifferentiableAt ℝ (fun x : Euc 2 ↦ (F x).toReal) 0 := fun hdiff ↦ by
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (F (t • x₀)).toReal) 0 :=
      (by rwa [zero_smul] : DifferentiableAt ℝ (fun x : Euc 2 ↦ (F x).toReal) ((0 : ℝ) • x₀)).comp
        (0 : ℝ) (differentiableAt_id.smul_const x₀)
    have habs : (fun t : ℝ ↦ (F (t • x₀)).toReal) = abs := by
      ext t; simp [F, norm_smul, Real.norm_eq_abs, x₀, norm_euc2_e0_w]
    exact not_differentiableAt_abs_zero (habs ▸ hcomp)
  have hmin_eq : erealMinimizers F = {0} :=
    erealMinimizers_eq_singleton_zero_w norm_zero norm_nonneg
      fun y hle ↦ norm_eq_zero.mp (le_antisymm hle (norm_nonneg y))
  have hproj0 := isProj_singleton_zero_w P L hmin_eq
  have hfuncQ : HasFunctionalQGrowthOn F 0 Set.univ 1 1 :=
    ⟨zero_lt_one, ⟨le_rfl, by norm_num⟩, hFStar_le, fun x _ xBar hxBar ↦ by
      have hxBar0 : xBar = 0 := Set.mem_singleton_iff.mp (hmin_eq ▸ hxBar.1)
      rw [hxBar0]; simp [F]⟩
  have hFγ_x0_le : Fγ x₀ ≤ 1 := by
    have hsand := (moreauEnvelope_sandwich hF_prop hF_conv hF_lsc (γ := γ) one_pos x₀).2
    simpa [F, x₀, norm_euc2_e0_w] using EReal.coe_le_coe_iff.mp hsand
  have hnorm_sq_le : ∀ x ∈ levelSet Fγ x₀, ‖x‖ ^ 2 ≤ 4 * Fγ x := fun x hx ↦ by
    have hle1 : Fγ x ≤ 1 := le_trans hx hFγ_x0_le
    set p := TauCeti.proximalMap F γ x
    have heq : Fγ x = ‖p‖ + ‖x - p‖ ^ 2 / 2 := by
      simpa [Fγ, F, γ, p] using
        TauCeti.moreauEnvelope_eq_toReal_add_div hF_prop hF_conv hF_lsc one_pos x
    have hp_sq : ‖p‖ ^ 2 ≤ ‖p‖ := by nlinarith [norm_nonneg p, sq_nonneg ‖x - p‖]
    have htri : ‖x‖ ≤ ‖p‖ + ‖x - p‖ := by simpa [add_sub_cancel] using norm_add_le p (x - p)
    nlinarith [pow_le_pow_left₀ (norm_nonneg x) htri 2, sq_nonneg (‖p‖ - ‖x - p‖)]
  have hwn_eq : ∀ z : Euc 2, P.weightedNormSq L 1 z = ‖z‖ ^ 2 := fun z ↦ by
    rw [scalar_weightedNormSq_w, norm_sq_euc2_w, Fin.sum_univ_two]; simp [hL_eq]
  have hsmoothQ : HasSmoothQGrowthOn P L F 0 Fγ (levelSet Fγ x₀) (1 / 2) 2 := by
    refine ⟨by norm_num, ⟨by norm_num, le_rfl⟩, fun x hx xBar hxBar ↦ ?_⟩
    have hxBar0 : xBar = 0 := Set.mem_singleton_iff.mp (hmin_eq ▸ hxBar.1)
    rw [hxBar0, sub_zero, sub_zero, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      P.weightedNorm_sq hL_pos 1, hwn_eq]
    linarith [hnorm_sq_le x hx]
  have hFγ_x0_pos : 0 < Fγ x₀ := by
    have h := hnorm_sq_le x₀ (show Fγ x₀ ≤ Fγ x₀ from le_rfl)
    rw [show ‖x₀‖ = 1 from norm_euc2_e0_w] at h; linarith
  have hminFγ : (0 : Euc 2) ∈ minimizers Fγ ∧ Fγ 0 = 0 := by
    have hm := moreauEnvelope_eq_min_and_minimizers hF_prop hF_conv hF_lsc (γ := γ) one_pos
      hFStar_le ⟨0, by simp [F]⟩
    have h0mem : (0 : Euc 2) ∈ erealMinimizers F := by rw [hmin_eq]; rfl
    exact ⟨hm.2.1 ▸ h0mem, hm.2.2 0 h0mem⟩
  let εBar : ℝ := Fγ x₀ * Real.exp (-2)
  have hε_pos : 0 < εBar := mul_pos hFγ_x0_pos (Real.exp_pos (-2))
  have hlog_gt : 1 < Real.log ((Fγ x₀ - 0) / εBar) := by
    rw [show (Fγ x₀ - 0) / εBar = Real.exp 2 by
      dsimp only [εBar]; rw [sub_zero, Real.exp_neg]
      field_simp [hFγ_x0_pos.ne', (Real.exp_pos 2).ne'], Real.log_exp]; norm_num
  obtain ⟨K, hK⟩ := exists_isDoublingSchedule 1 one_pos
  obtain ⟨μ₁, hs₁⟩ := exists_coordSampler (coordProb_nonneg hL_pos 0) (sum_coordProb hL_pos 0)
  obtain ⟨μ₂, hs₂⟩ := exists_epochCoordSampler (coordProb_nonneg hL_pos 0) (sum_coordProb hL_pos 0)
  let idx₁ : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  have hR_alg1 : ∀ (k : ℕ) (ω : ℕ → Fin 2),
      (1 / 2 : ℝ) * P.weightedNormSq L 1 (alg1Iter P Fγ L x₀ idx₁ k ω - 0) ≤ 2 := fun k ω ↦ by
    have hmem := alg1Iter_le_init happrox.block_lip x₀ idx₁ k ω
    rw [sub_zero, hwn_eq]; linarith [hnorm_sq_le _ hmem, le_trans hmem hFγ_x0_le]
  have hR_norm : ∀ (k : ℕ) (ω : ℕ → Fin 2), ∃ xStar ∈ minimizers Fγ, Fγ xStar = 0 ∧
      P.weightedNorm L (1 - 0) (alg1Iter P Fγ L x₀ idx₁ k ω - xStar) ≤ 2 :=
    fun k ω ↦ ⟨0, hminFγ.1, hminFγ.2, by
      rw [sub_zero, sub_zero]
      have hsq : (P.weightedNorm L 1 (alg1Iter P Fγ L x₀ idx₁ k ω)) ^ 2 ≤ 2 ^ 2 := by
        rw [P.weightedNorm_sq hL_pos 1]; have h := hR_alg1 k ω; rw [sub_zero] at h; linarith
      nlinarith [P.weightedNorm_nonneg L 1 (alg1Iter P Fγ L x₀ idx₁ k ω)]⟩
  refine ⟨F, Fγ, B, L, x₀, εBar, K, μ₁, μ₂, hnondiff, happrox, hfuncQ, hsmoothQ, hs₁, hs₂, hK,
    fun k ↦ theorem_alg1_convex_orig happrox hs₁ hR_norm k,
    fun k hk ↦ theorem_alg2_convex_orig_zero happrox (by simpa using hs₁) hminFγ.1 hminFγ.2 hk,
    fun k ↦ theorem_alg1_qgrowth_orig_of_eucl (proj := fun _ ↦ 0) happrox hs₁ hsmoothQ
      (fun z _ ↦ ⟨0, (hproj0 z).1⟩) (fun j ω ↦ alg1Iter_le_init happrox.block_lip x₀ _ j ω)
      (fun z _ ↦ ⟨(hproj0 z).2, by simp [F]⟩) hR_alg1 k,
    ⟨hε_pos, (theorem_restarted_doubling happrox hs₂ hsmoothQ (Set.Subset.refl _)
      (fun z _ ↦ ⟨0, (hproj0 z).1, by simp [F]⟩) (EReal.coe_ne_top _) hK hε_pos hlog_gt).2.1⟩⟩

/-- Secondary non-vacuity witness with strictly positive smoothing error `D > 0`:
on `Euc 2` with `BlockPartition.scalar 2`, Nesterov's smoothing of the nonsmooth composite
objective `F(x) = (1/2) ‖x‖^2 + ‖x‖` over the unit Euclidean ball `Q = closedBall 0 1`
satisfies `IsSmoothApprox` with `B = C = id`, `D = sSup (d '' Q) > 0`, and `γ = 1 / 2`, and
satisfies the `O(1 / k^2) + γ D` convergence bound of Theorem 6 (`theo:4`). -/
theorem witness_nesterov_nonsmooth_norm :
    ∃ (F : Euc 2 → EReal) (Fγ : Euc 2 → ℝ) (D : ℝ) (L : Fin 2 → ℝ)
      (x₀ : Euc 2) (μ : Measure (ℕ → Fin 2)),
      let P := BlockPartition.scalar 2
      let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
      0 < D ∧
      IsSmoothApprox P F 0 Fγ 0 (1 / 2) id id D L ∧
      IsCoordSampler μ idx (coordProb L 0) ∧
      (∀ k : ℕ, 0 < k →
        ∫ ω, (F (id (alg2Iter P Fγ L 0 0 x₀ idx k ω).x)).toReal ∂μ - 0 ≤
          2 * (weightSum L (0 / 2)) ^ 2 * P.weightedNormSq L (1 - 0) (x₀ - 0) / (k : ℝ) ^ 2 +
            (1 / 2 : ℝ) * D) := by
  let f : Euc 2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let A : Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.id ℝ (Euc 2)
  let φ : Euc 2 → ℝ := fun _ ↦ 0
  let d : Euc 2 → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let Q : Set (Euc 2) := Metric.closedBall 0 1
  let Lf : Fin 2 → ℝ := fun _ ↦ 1
  have hQ_ne : Q.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hQ_compact : IsCompact Q := isCompact_closedBall (0 : Euc 2) 1
  have hd_cont : ContinuousOn d Q := continuousOn_const.mul (continuous_norm.pow 2).continuousOn
  have hd_sc : StrongConvexOn Q 1 d := by
    rw [strongConvexOn_iff_convex, show (fun u : Euc 2 ↦ d u - (1 / 2 : ℝ) * ‖u‖ ^ 2) = fun _ ↦ 0
      by ext u; dsimp only [d]; ring]
    exact convexOn_const 0 (convex_closedBall (0 : Euc 2) 1)
  have hf_lip : (BlockPartition.scalar 2).HasBlockLipschitzGradOn Set.univ f Lf := by
    refine ⟨fun _ ↦ zero_lt_one, fun x ↦ (hasGradientAt_half_norm_sq_w x).differentiableAt,
      fun i x h _ _ ↦ ?_⟩
    rw [(hasGradientAt_half_norm_sq_w _).gradient, (hasGradientAt_half_norm_sq_w x).gradient,
      add_sub_cancel_left, (BlockPartition.scalar 2).proj_embed_self]; simp [Lf]
  have hf_nn : ∀ x : Euc 2, 0 ≤ f x := fun x ↦ mul_nonneg (by norm_num) (sq_nonneg ‖x‖)
  have hobj_ge : ∀ x : Euc 2, (0 : ℝ) ≤ nesterovObj f A φ Q x := fun x ↦
    add_nonneg (hf_nn x) (le_csSup (hQ_compact.image_of_continuousOn
      ((continuous_const.inner continuous_id).continuousOn.sub continuousOn_const)).bddAbove
      ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [φ]⟩)
  have hobj_zero : nesterovObj f A φ Q 0 = 0 := by
    change f 0 + sSup ((fun u ↦ ⟪A 0, u⟫ - φ u) '' Q) = 0
    have himg : ((fun u : Euc 2 ↦ ⟪A 0, u⟫ - φ u) '' Q) = {0} := by
      ext r; simp only [A, φ, map_zero, inner_zero_left, sub_zero, Set.mem_image,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm,
        fun hr ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, hr.symm⟩⟩
    rw [himg, csSup_singleton]; simp [f]
  have hsm_ge : ∀ x : Euc 2, (0 : ℝ) ≤ nesterovSmooth f A φ d Q (1 / 2) x := fun x ↦
    add_nonneg (hf_nn x) (le_csSup (hQ_compact.image_of_continuousOn
      ((((continuous_const.inner continuous_id).continuousOn).sub continuousOn_const).sub
        (continuousOn_const.mul hd_cont))).bddAbove
      ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [φ, d]⟩)
  have hsm_zero : nesterovSmooth f A φ d Q (1 / 2) 0 = 0 := by
    refine le_antisymm ?_ (hsm_ge 0)
    have hsand := (nesterovSmooth_sandwich f A (φ := φ) hQ_ne hQ_compact continuousOn_const hd_cont
      (fun u _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num : (0 : ℝ) < 1 / 2)).2 0
    linarith [hsand.1, hobj_zero]
  have happrox := isSmoothApprox_nesterovSmooth (BlockPartition.scalar 2) A hQ_ne hQ_compact
    continuousOn_const (convexOn_const 0 (convex_closedBall (0 : Euc 2) 1)) hd_cont hd_sc
    (fun u _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    convexOn_half_norm_sq_w hf_lip hobj_ge ⟨0, hobj_zero⟩ hsm_ge
  let L := fun i : Fin 2 ↦
    Lf i + ‖A.comp ((BlockPartition.scalar 2).embed i).toContinuousLinearMap‖ ^ 2 /
      ((1 / 2 : ℝ) * 1)
  have hD_pos : 0 < sSup (d '' Q) := by
    let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have hmem : d e₀ ∈ d '' Q := ⟨e₀, by simp [Q, Metric.mem_closedBall, e₀, norm_euc2_e0_w], rfl⟩
    have hde0 : d e₀ = 1 / 2 := by simp [d, e₀, norm_euc2_e0_w]
    linarith [le_csSup (hQ_compact.image_of_continuousOn hd_cont).bddAbove hmem]
  have hmin_sm : (0 : Euc 2) ∈ minimizers (nesterovSmooth f A φ d Q (1 / 2)) :=
    fun z _ ↦ by rw [hsm_zero]; exact hsm_ge z
  obtain ⟨μ, hs⟩ := exists_coordSampler (coordProb_nonneg happrox.block_lip.1 0)
    (sum_coordProb happrox.block_lip.1 0)
  exact ⟨fun x ↦ (nesterovObj f A φ Q x : EReal), nesterovSmooth f A φ d Q (1 / 2),
    sSup (d '' Q), L, WithLp.toLp 2 ![(1 : ℝ), 0], μ, hD_pos, happrox, hs,
    fun k hk ↦ theorem_alg2_convex_orig_zero happrox (by simpa using hs) hmin_sm hsm_zero hk⟩

/-- Joint intended-domain non-vacuity witness for Section 5 (Theorems 10–11 and Lemma 4):
on `Euc 2` with `BlockPartition.scalar 2`, the nonseparable quartic composite objective
`F(x) = quarticComposite (fun z ↦ (1/2) ‖z‖^2) id ([[2,1],[0,1]]) 0 (1/2) x` is NOT
globally Lipschitz-gradient yet is block relatively smooth with respect to
`Optimization.quarticKernel`, satisfies `IsRelSmoothAssump.of_closedBall` on the closed ball
covering its sublevel set `levelSet F x₀`, admits unique RRCD subproblem solutions
`stepDir` via `existsUnique_rrcdSubproblemSol_pNormKernel`, and jointly instantiates
`theorem_rrcd_convex`, `lemma_rrcd_kl_limitPts`, `theorem_rrcd_kl_egorov_step`, and
`theorem_rrcd_kl` on a canonical `infinitePi` probability space. -/
theorem witness_rrcd_quarticComposite :
    ∃ (F : Euc 2 → ℝ) (stepDir : Euc 2 → (i : Fin 2) → Euc ((BlockPartition.scalar 2).blockDim i))
      (L H : Fin 2 → ℝ) (R : ℝ) (x₀ : Euc 2) (μ : Measure (ℕ → Fin 2)),
      let P := BlockPartition.scalar 2
      let φ : Euc 2 → ℝ := Optimization.quarticKernel
      let S : Set (Euc 2) := Metric.closedBall 0 (3 * R)
      let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
      (¬ ∃ M : ℝ, ∀ x y : Euc 2, ‖gradient F x - gradient F y‖ ≤ M * ‖x - y‖) ∧
      (∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i)) ∧
      IsRelSmoothAssump P F φ L H x₀ S ∧
      IsCoordSampler μ idx (coordProb L 0) ∧
      (∀ ω, Bornology.IsBounded (Set.range (fun k ↦ rrcdIter P stepDir x₀ idx k ω))) ∧
      (∀ k : ℕ,
        ∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - 0) ∂μ ≤
          (2 * weightSum L 0 * Hmax H * (weightSum L 1 * R ^ 2)) /
            ((k : ℝ) + (2 * weightSum L 0 * Hmax H * (weightSum L 1 * R ^ 2)) / (F x₀ - 0))) ∧
      ((∀ ω, IsCompact (clusterPts (fun k ↦ rrcdIter P stepDir x₀ idx k ω)) ∧
          (clusterPts (fun k ↦ rrcdIter P stepDir x₀ idx k ω)).Nonempty) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k ↦ F (rrcdIter P stepDir x₀ idx k ω)) atTop (𝓝 0))) ∧
      (∀ δ > 0, ∃ (Ωδ : Set (ℕ → Fin 2)) (k₀ : ℕ),
        MeasurableSet Ωδ ∧ 1 - δ ≤ μ.real Ωδ ∧ 0 < k₀ ∧
        (∀ k ≥ k₀,
          ∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - 0) ∂μ ≤
            (1 - rrcdConst L H 0 *
                (dualNormLowerConst L 0 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
                (F x₀ - 0) ^ (2 * ((2 - 1) / 2 : ℝ) - 1)) ^ (k - k₀) *
              ((∫ ω, (F (rrcdIter P stepDir x₀ idx k₀ ω) - 0) ∂μ) +
                rrcdConst L H 0 *
                  (dualNormLowerConst L 0 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
                  (F x₀ - 0) ^ (2 * ((2 - 1) / 2 : ℝ)) * Real.sqrt δ) +
              rrcdConst L H 0 *
                (dualNormLowerConst L 0 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
                (F x₀ - 0) ^ (2 * ((2 - 1) / 2 : ℝ)) * Real.sqrt δ)) := by
  let P := BlockPartition.scalar 2
  let f : Euc 2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let E : Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.id ℝ (Euc 2)
  let A : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      ((Matrix.toLin' ![![(2 : ℝ), 1], ![0, 1]]).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)
  let F : Euc 2 → ℝ := quarticComposite f E A 0 (1 / 2)
  let φ : Euc 2 → ℝ := Optimization.quarticKernel
  let Lf : Fin 2 → ℝ := fun _ ↦ 1
  let L : Fin 2 → ℝ := fun i ↦ Lf i +
    6 * ‖A.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * (‖(0 : Euc 2)‖ + ‖A‖) ^ 2 +
    3 * ‖E.comp (P.embed i).toContinuousLinearMap‖ ^ 2 * ‖E‖ ^ 2
  let x₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hf_lip : P.HasBlockLipschitzGradOn Set.univ f Lf := by
    refine ⟨fun _ ↦ zero_lt_one, fun z ↦ (hasGradientAt_half_norm_sq_w z).differentiableAt,
      fun i z h _ _ ↦ ?_⟩
    rw [(hasGradientAt_half_norm_sq_w _).gradient, (hasGradientAt_half_norm_sq_w z).gradient,
      add_sub_cancel_left, P.proj_embed_self]; simp [Lf]
  have hrel : P.IsBlockRelSmooth F φ L :=
    quarticComposite_isBlockRelSmooth_half P hf_lip E A 0
  have hL_pos : ∀ i, 0 < L i := hrel.1
  have hstrict : P.IsStrictConvexAlongCoord φ := by
    intro x i
    have hsc := (strongConvexOn_pNormKernel (n := 2) (by norm_num : (2 : ℝ) < 4)).strictConvexOn
      (by norm_num : (0 : ℝ) < 1)
    refine ⟨convex_univ, fun d₁ _ d₂ _ hne a b ha hb hab ↦ ?_⟩
    have hinj : x + P.embed i d₁ ≠ x + P.embed i d₂ := fun heq ↦
      hne ((P.embed i).injective (add_left_cancel heq))
    have haff : x + P.embed i (a • d₁ + b • d₂) =
        a • (x + P.embed i d₁) + b • (x + P.embed i d₂) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      have hx : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      calc x + (a • P.embed i d₁ + b • P.embed i d₂)
          = (a • x + b • x) + (a • P.embed i d₁ + b • P.embed i d₂) := by rw [hx]
        _ = a • x + a • P.embed i d₁ + (b • x + b • P.embed i d₂) := by abel
    change φ (x + P.embed i (a • d₁ + b • d₂)) <
      a * φ (x + P.embed i d₁) + b * φ (x + P.embed i d₂)
    rw [haff, show φ = pNormKernel 4 from funext fun z ↦ (pNormKernel_four_eq_quarticKernel z).symm]
    exact hsc.2 (Set.mem_univ _) (Set.mem_univ _) hinj ha hb hab
  have hA_apply : ∀ (z : Euc 2),
      A z 0 = 2 * z 0 + z 1 ∧ A z 1 = z 1 := fun z ↦ by
    change Matrix.mulVec ![![(2 : ℝ), 1], ![0, 1]] z 0 = _ ∧
      Matrix.mulVec ![![(2 : ℝ), 1], ![0, 1]] z 1 = _
    simp [Matrix.mulVec, Fin.sum_univ_two, dotProduct]
  have hF_def_eq : ∀ z : Euc 2,
      F z = (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 4 : ℝ) * ‖z‖ ^ 4 +
        (1 / 2 : ℝ) * ((2 * z 0 + z 1) ^ 4 + (z 1) ^ 4) := fun z ↦ by
    dsimp only [F, f, E]; rw [quarticComposite_def]
    simp only [ContinuousLinearMap.id_apply, sub_zero, Fin.sum_univ_two,
      (hA_apply z).1, (hA_apply z).2]
  have hF_ge : ∀ z : Euc 2, (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ F z := fun z ↦ by
    rw [hF_def_eq z]
    have hnn : 0 ≤ (1 / 4 : ℝ) * ‖z‖ ^ 4 + (1 / 2 : ℝ) * ((2 * z 0 + z 1) ^ 4 + z 1 ^ 4) := by
      positivity
    linarith
  have hF_zero : F 0 = 0 := by rw [hF_def_eq]; simp
  have hF_conv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := convexOn_half_norm_sq_w.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h2 : (1 / 4 : ℝ) * ‖a • x + b • y‖ ^ 4 ≤
        a * ((1 / 4 : ℝ) * ‖x‖ ^ 4) + b * ((1 / 4 : ℝ) * ‖y‖ ^ 4) := by
      have htri := (norm_add_le (a • x) (b • y)).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hconv_r : (a * ‖x‖ + b * ‖y‖) ^ 4 ≤ a * ‖x‖ ^ 4 + b * ‖y‖ ^ 4 := by
        have hc := (convexOn_pow 4).2 (Set.mem_Ici.mpr (norm_nonneg x))
          (Set.mem_Ici.mpr (norm_nonneg y)) ha hb hab
        simpa only [smul_eq_mul] using hc
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 4]
    have hpow4 : ∀ (u v : ℝ), (a * u + b * v) ^ 4 ≤ a * u ^ 4 + b * v ^ 4 := fun u v ↦ by
      have hsq : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
        have : a = 1 - b := by linarith
        subst this; nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
      have hsq2 : ((a * u + b * v) ^ 2) ^ 2 ≤ (a * u ^ 2 + b * v ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have hsq_rhs : (a * u ^ 2 + b * v ^ 2) ^ 2 ≤ a * (u ^ 2) ^ 2 + b * (v ^ 2) ^ 2 := by
        have : a = 1 - b := by linarith
        subst this; nlinarith [mul_nonneg ha hb, sq_nonneg (u ^ 2 - v ^ 2)]
      linarith [show (a * u + b * v) ^ 4 = ((a * u + b * v) ^ 2) ^ 2 by ring,
        show a * u ^ 4 + b * v ^ 4 = a * (u ^ 2) ^ 2 + b * (v ^ 2) ^ 2 by ring]
    have hA0 := hpow4 (2 * x 0 + x 1) (2 * y 0 + y 1)
    have hA1 := hpow4 (x 1) (y 1)
    have hlin0 : a * (2 * x 0 + x 1) + b * (2 * y 0 + y 1) =
        2 * (a • x + b • y) 0 + (a • x + b • y) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hlin1 : a * x 1 + b * y 1 = (a • x + b • y) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlin0] at hA0; rw [hlin1] at hA1
    rw [hF_def_eq (a • x + b • y), hF_def_eq x, hF_def_eq y]
    simp only [smul_eq_mul] at h1 ⊢
    linarith [h1, h2, hA0, hA1]
  have hmin0 : (0 : Euc 2) ∈ minimizers F := fun z _ ↦ by
    rw [hF_zero]; exact (mul_nonneg (by norm_num) (sq_nonneg ‖z‖)).trans (hF_ge z)
  have hmin_eq : minimizers F = {0} := by
    ext z; refine ⟨fun hz ↦ Set.mem_singleton_iff.mpr ?_, fun hz ↦ ?_⟩
    · have hle : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ 0 :=
        (hF_ge z).trans (by rw [← hF_zero]; exact hz (Set.mem_univ 0))
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    · rwa [Set.mem_singleton_iff.mp hz]
  let R : ℝ := Real.sqrt (2 * F x₀)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hFx0_pos : 0 < F x₀ := by
    have hge := hF_ge x₀
    rw [norm_euc2_e0_w] at hge; linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hsub : levelSet F x₀ ⊆ Metric.closedBall (0 : Euc 2) R := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      linarith [hF_ge z, show F z ≤ F x₀ from hz]
    nlinarith [norm_nonneg z, hR_nn]
  let H : Fin 2 → ℝ := fun _ ↦ 1 + 3 * (3 * R) ^ 2
  have hLip_φ : P.HasBlockLipschitzGradOn (Metric.closedBall (0 : Euc 2) (3 * R)) φ H :=
    hasBlockLipschitzGradOn_quarticKernel_closedBall P (by positivity)
  have hAssump : IsRelSmoothAssump P F φ L H x₀ (Metric.closedBall (0 : Euc 2) (3 * R)) :=
    IsRelSmoothAssump.of_closedBall hF_conv hrel hstrict hR_nn hsub hLip_φ ⟨0, hmin0⟩
  have hnot_lip : ¬ ∃ M : ℝ, ∀ x y : Euc 2, ‖gradient F x - gradient F y‖ ≤ M * ‖x - y‖ := by
    rintro ⟨M, hM⟩
    let t : ℝ := max (|M| + 2) 2
    have ht_pos : 0 < t := by positivity
    let xt : Euc 2 := WithLp.toLp 2 ![t, 0]
    have hnorm_xt : ‖xt‖ = t := by
      have hsq : ‖xt‖ ^ 2 = t ^ 2 := by rw [norm_sq_euc2_w]; simp [xt]
      nlinarith [norm_nonneg xt, ht_pos]
    have hF_line : ∀ s : ℝ, F (WithLp.toLp 2 ![s, 0]) =
        (1 / 2 : ℝ) * s ^ 2 + (33 / 4 : ℝ) * s ^ 4 := fun s ↦ by
      have hnsq : ‖(WithLp.toLp 2 ![s, 0] : Euc 2)‖ ^ 2 = s ^ 2 := by
        rw [norm_sq_euc2_w]; simp
      rw [hF_def_eq, show (‖(WithLp.toLp 2 ![s, 0] : Euc 2)‖ ^ 4) =
          (‖(WithLp.toLp 2 ![s, 0] : Euc 2)‖ ^ 2) ^ 2 by ring, hnsq]
      simp; ring
    have hderiv_s : ∀ s : ℝ, HasDerivAt (fun u ↦ F (WithLp.toLp 2 ![u, 0]))
        (s + 33 * s ^ 3) s := fun s ↦ by
      have hfn : (fun u : ℝ ↦ F (WithLp.toLp 2 ![u, 0])) =
          fun u ↦ (1 / 2 : ℝ) * u ^ 2 + (33 / 4 : ℝ) * u ^ 4 := funext hF_line
      rw [hfn]
      have hd1 := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
      have hd2 := (hasDerivAt_pow 4 s).const_mul (33 / 4 : ℝ)
      convert hd1.fun_add hd2 using 1; ring
    have hcomp_s : ∀ s : ℝ, HasDerivAt (fun u ↦ F (WithLp.toLp 2 ![u, 0]))
        ⟪gradient F (WithLp.toLp 2 ![s, 0]), x₀⟫ s := fun s ↦ by
      have hlin : HasFDerivAt (fun u : ℝ ↦ WithLp.toLp 2 ![u, 0])
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x₀) s := by
        have hmap : (fun u : ℝ ↦ WithLp.toLp 2 ![u, 0]) = fun u ↦ u • x₀ := by
          ext u j; fin_cases j <;> simp [x₀]
        rw [hmap]
        exact (hasFDerivAt_id s).smul_const x₀
      have hchain := (hrel.2.1 (WithLp.toLp 2 ![s, 0])).hasGradientAt.hasFDerivAt.comp s hlin
      rw [hasFDerivAt_iff_hasDerivAt] at hchain
      refine hchain.congr_deriv ?_
      simp
    have hg_diff : ∀ s : ℝ, ⟪gradient F (WithLp.toLp 2 ![s, 0]), x₀⟫ = s + 33 * s ^ 3 :=
      fun s ↦ (hcomp_s s).unique (hderiv_s s)
    have h0_eq : (0 : Euc 2) = WithLp.toLp 2 ![0, 0] := by ext j; fin_cases j <;> rfl
    have hbd := hM xt 0
    have hcs : |⟪gradient F xt - gradient F 0, x₀⟫| ≤ ‖gradient F xt - gradient F 0‖ * ‖x₀‖ :=
      abs_real_inner_le_norm _ _
    rw [norm_euc2_e0_w, mul_one, inner_sub_left, hg_diff t, h0_eq, hg_diff 0] at hcs
    have hxt0 : ‖xt - 0‖ = t := by rw [sub_zero, hnorm_xt]
    rw [hxt0, h0_eq] at hbd
    have hval : 33 * t ^ 3 + t ≤ M * t := by
      have := le_trans (le_abs_self (t + 33 * t ^ 3 - (0 + 33 * 0 ^ 3))) (hcs.trans hbd)
      linarith
    have hle_M : 33 * t ^ 2 + 1 ≤ M := by
      have : (33 * t ^ 2 + 1) * t ≤ M * t := by linarith
      exact le_of_mul_le_mul_right this ht_pos
    have ht_ge : |M| + 2 ≤ t := le_max_left _ _
    have h1 : 2 ≤ t := le_max_right _ _
    nlinarith [le_abs_self M]
  let stepDir : Euc 2 → (i : Fin 2) → Euc (P.blockDim i) := fun x i ↦
    Classical.choose (existsUnique_rrcdSubproblemSol_pNormKernel P F L (by norm_num : (2 : ℝ) < 4)
      x i (hL_pos i)).exists
  have hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i) :=
    fun x _ i ↦ by
      have h := Classical.choose_spec
        (existsUnique_rrcdSubproblemSol_pNormKernel P F L (by norm_num : (2 : ℝ) < 4)
          x i (hL_pos i)).exists
      rwa [show φ = pNormKernel 4 from funext fun z ↦ (pNormKernel_four_eq_quarticKernel z).symm]
  obtain ⟨μ, hs⟩ := exists_coordSampler (coordProb_nonneg hL_pos 0) (sum_coordProb hL_pos 0)
  let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
  have hbdd : ∀ ω, Bornology.IsBounded (Set.range (fun k ↦ rrcdIter P stepDir x₀ idx k ω)) :=
    fun ω ↦ Metric.isBounded_iff_subset_closedBall (0 : Euc 2) |>.mpr
      ⟨R, by rintro _ ⟨k, rfl⟩; exact hsub (rrcdIter_mem_levelSet hrel hstrict hsol idx k ω)⟩
  have hR_bound : ∀ k ω, ∃ xStar ∈ minimizers F,
      P.weightedNorm L (1 - 0) (rrcdIter P stepDir x₀ idx k ω - xStar) ≤
        Real.sqrt (weightSum L 1 * R ^ 2) := fun k ω ↦ by
    refine ⟨0, hmin0, ?_⟩
    rw [sub_zero, sub_zero]
    have hmem : rrcdIter P stepDir x₀ idx k ω ∈ Metric.closedBall (0 : Euc 2) R :=
      hsub (rrcdIter_mem_levelSet hrel hstrict hsol idx k ω)
    have hnorm_le : ‖rrcdIter P stepDir x₀ idx k ω‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hsq : P.weightedNorm L 1 (rrcdIter P stepDir x₀ idx k ω) ^ 2 ≤ weightSum L 1 * R ^ 2 := by
      rw [P.weightedNorm_sq hL_pos 1, P.weightedNormSq_def]
      calc ∑ i : Fin 2, (L i) ^ (1 : ℝ) * ‖P.proj i (rrcdIter P stepDir x₀ idx k ω)‖ ^ 2
          ≤ ∑ i : Fin 2, (L i) ^ (1 : ℝ) * ‖rrcdIter P stepDir x₀ idx k ω‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (P.norm_proj_le i _) 2)
              (Real.rpow_nonneg (hL_pos i).le _)
        _ = weightSum L 1 * ‖rrcdIter P stepDir x₀ idx k ω‖ ^ 2 := by
            rw [← Finset.sum_mul]; rfl
        _ ≤ weightSum L 1 * R ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
              (weightSum_pos hL_pos 1).le
    have hnn : 0 ≤ Real.sqrt (weightSum L 1 * R ^ 2) := Real.sqrt_nonneg _
    rw [← Real.sq_sqrt (mul_nonneg (weightSum_pos hL_pos 1).le (sq_nonneg R))] at hsq
    nlinarith [P.weightedNorm_nonneg L 1 (rrcdIter P stepDir x₀ idx k ω)]
  have hq_kl : HasFunctionalQGrowthOn (fun z ↦ (F z : EReal)) 0
      (klBarSet F 0 1 1) 1 2 := by
    refine ⟨zero_lt_one, ⟨by norm_num, le_rfl⟩, fun z ↦ EReal.coe_le_coe_iff.mpr (by
      linarith [hF_ge z, sq_nonneg ‖z‖]), fun z _ xBar hxBar ↦ ?_⟩
    have hxBar0 : xBar = 0 := by
      have : xBar ∈ minimizers F := by
        intro w _; exact EReal.coe_le_coe_iff.mp (hxBar.1 w)
      exact Set.mem_singleton_iff.mp (hmin_eq ▸ this)
    rw [hxBar0, sub_zero, zero_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact EReal.coe_le_coe_iff.mpr (by linarith [hF_ge z])
  have hconv_rate := fun k ↦ theorem_rrcd_convex (R := Real.sqrt (weightSum L 1 * R ^ 2))
    hAssump hsol hs ⟨0, hmin0, hF_zero⟩ hR_bound k
  have hsq_r : (Real.sqrt (weightSum L 1 * R ^ 2)) ^ 2 = weightSum L 1 * R ^ 2 :=
    Real.sq_sqrt (mul_nonneg (weightSum_pos hL_pos 1).le (sq_nonneg R))
  simp_rw [hsq_r] at hconv_rate
  have hlim := lemma_rrcd_kl_limitPts hAssump hsol hs ⟨0, hmin0, hF_zero⟩ hbdd
  refine ⟨F, stepDir, L, H, R, x₀, μ, hnot_lip, hsol, hAssump, hs, hbdd, hconv_rate,
    ⟨hlim.1, hlim.2.mono fun _ hω ↦ hω.1⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨Ωδ, k₀, hΩδ_meas, hΩδ_prob, hk₀_pos, hkl_expect, _⟩ :=
    theorem_rrcd_kl hAssump hsol hs ⟨0, hmin0, hF_zero⟩ hbdd one_pos one_pos hδ hq_kl
  exact ⟨Ωδ, k₀, hΩδ_meas, hΩδ_prob, hk₀_pos, hkl_expect⟩

end Papers.arxiv_2401_04640
