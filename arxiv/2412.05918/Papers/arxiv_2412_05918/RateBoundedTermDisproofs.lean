module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijie Yuan, Ganzhao Yuan, Lei Sun, "Block
   Coordinate Descent Methods for Structured Nonconvex Optimization with Nonseparable
   Constraints: Optimality Conditions and Global Convergence", arXiv:2412.05918,
   https://arxiv.org/abs/2412.05918. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05918.Defs
public import Papers.arxiv_2412_05918.Optimality
public import Papers.arxiv_2412_05918.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spectral and Bounded-Term Rate Counterexamples (`arXiv:2412.05918v2`, Section 6 part 1)

This module formalizes standard-Lean-axioms disproofs of `\label{lemma:iequality}`,
`\label{theo:dec:x:f}` (i), and `\label{theo:dec:x:f2}` (i) from
Section 6 and Appendix B of Yuan–Yuan–Sun (`arXiv:2412.05918v2`, L622–680, L1792–1814), retaining
all Section 1–2 standing and local hypotheses (`1 < k`, convex `Ω`, `IsStructuredProblem`,
`HasGlobalLipGrad`, `IsGloballyRhoEpsBounded`, `0 < β₁`, `IsCWSPoint`, `IsCriticalPoint`, and
global BCD-g / BCD-l-`k` minimizers).

## Main declarations

* Spectral block extrema & weighted norm: `blockSpectralMin`, `blockSpectralMax`, `rWeighted`.
* Disproofs of `\label{lemma:iequality}`: `not_lemma_iequality_pointwise`,
  `not_lemma_iequality_pointwise_two`, `not_lemma_iequality_pointwise_forall`,
  `not_lemma_iequality_expectation_lower`, `not_lemma_iequality_expectation_lower_forall`.
* Disproofs of `\label{lemma:boundedterm}`, `\label{theo:dec:x:f}` (i), and
  `\label{theo:dec:x:f2}` (i): `diag4Vec`, `q4Mat`, `f4Obj`, `x0_4`, `dSel4`, `step4`,
  `setup4_valid`, `not_lemma_boundedterm`, `not_lemma_boundedterm_forall`, `not_theo_dec_x_f_one`,
  `not_theo_dec_x_f2_one`, `not_theo_dec_x_f_one_forall`, `not_theo_dec_x_f2_one_forall`.

## Source correspondence

* Section 6 (`\label{lemma:iequality}`, L622–625): `blockSpectralMin`, `blockSpectralMax`,
  `not_lemma_iequality_pointwise`, `not_lemma_iequality_pointwise_two`,
  `not_lemma_iequality_pointwise_forall`, `not_lemma_iequality_expectation_lower`,
  `not_lemma_iequality_expectation_lower_forall`.
* Appendix B (`\label{lemma:boundedterm}`, L1792–1794): `not_lemma_boundedterm`,
  `not_lemma_boundedterm_forall`.
* Section 6 (`\label{theo:dec:x:f}` (i), L666, L1816–1905): `not_theo_dec_x_f_one`,
  `not_theo_dec_x_f_one_forall`.
* Section 6 (`\label{theo:dec:x:f2}` (i), L680, L1953–2005): `not_theo_dec_x_f2_one`,
  `not_theo_dec_x_f2_one_forall`.

## Formalization Notes

1. `\label{lemma:iequality}`: fails pointwise (both for `n = 2, k = 1` with `101 > 51` and
   `1 < 3/2`, and for `n = 3, k = 2` with `101 > 203/3` and `1 < 203/3`) and fails the lower
   bound even in expectation (`5/3 < 203/3`).
2. `\label{lemma:boundedterm}`: fails (`50 > 20.9...`) on `n = 4, k = 2` because `x^{t+1}`
   depends on `B^t`.
3. `\label{theo:dec:x:f}` (i) & `\label{theo:dec:x:f2}` (i): fail (`62.367... > 51` and `> 50.5`
   relative to expected `r^0`, and `212.36... > 151`, `174.66... > 151` relative to realized `r^0`)
   even with `g = 0`, `ρ = 0`, `ε = 1`.
-/

public section

namespace Papers.arxiv_2412_05918

open Filter Finset Function
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

section Helpers

private lemma hasGradientAt_of_taylor_quad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x : EuclideanSpace ℝ (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ}
    (ht : ∀ z, f z = f x + ⟪g, z - x⟫_ℝ + (1 / 2 : ℝ) * quadForm M (z - x)) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO,
    show (fun z ↦ f z - f x - ⟪g, z - x⟫_ℝ) = fun z ↦ (1 / 2 : ℝ) * quadForm M (z - x) from
      funext fun z ↦ by linarith [ht z],
    Asymptotics.isLittleO_iff]
  intro c hc
  set K := (1 / 2 : ℝ) * euclOpNorm M
  have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ K * ‖z - x‖ := by fun_prop
  have htend : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ K * ‖z - x‖) (𝓝 x) (𝓝 0) := by
    simpa using hc0.tendsto x
  filter_upwards [htend.eventually (gt_mem_nhds hc)] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith [mul_le_mul_of_nonneg_left (abs_quadForm_le_euclOpNorm M (z - x))
      (by positivity : (0 : ℝ) ≤ 1 / 2),
    mul_le_mul_of_nonneg_right hz.le (norm_nonneg (z - x)),
    show (K * ‖z - x‖) * ‖z - x‖ = (1 / 2 : ℝ) * (euclOpNorm M * ‖z - x‖ ^ 2) by
      simp [K]; ring]

private lemma convexOn_of_taylor_psd {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (ht : ∀ x z, f z = f x + ⟪grad x, z - x⟫_ℝ + (1 / 2 : ℝ) * quadForm M (z - x))
    (hpsd : ∀ d, 0 ≤ quadForm M d) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  set u := a • x + b • z
  have hin : a * ⟪grad u, x - u⟫_ℝ + b * ⟪grad u, z - u⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - u) + b • (z - u) = 0 by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self],
      inner_zero_right]
  have h1 := add_le_add
    (mul_le_mul_of_nonneg_left (by linarith [ht u x, hpsd (x - u)] :
      f u + ⟪grad u, x - u⟫_ℝ ≤ f x) ha)
    (mul_le_mul_of_nonneg_left (by linarith [ht u z, hpsd (z - u)] :
      f u + ⟪grad u, z - u⟫_ℝ ≤ f z) hb)
  simp only [smul_eq_mul] at *
  linarith [show a * f u + b * f u = f u by rw [← add_mul, hab, one_mul]]

private lemma convex_feasibleSet_zero {n : ℕ} :
    Convex ℝ (feasibleSet (0 : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  rw [show feasibleSet (0 : EuclideanSpace ℝ (Fin n) → ℝ) = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ by simp [mem_feasibleSet_iff]]
  exact convex_univ

private lemma convex_feasibleSet_linearSumConstraint {n : ℕ} (c : ℝ) :
    Convex ℝ (feasibleSet (linearSumConstraint (n := n) c)) := by
  intro x hx y hy a b _ _ hab
  rw [mem_feasibleSet_linearSumConstraint_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hy, ← add_mul, hab, one_mul]

private lemma blockSubmatrix_diagonal {n k : ℕ} (d : Fin n → ℝ) (B : Finset (Fin n))
    (hB : B.card = k) :
    blockSubmatrix (Matrix.diagonal d) B hB =
      Matrix.diagonal (fun i : Fin k ↦ d (blockIdx B hB i)) := by
  ext a b
  rw [blockSubmatrix_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, (blockIdx_injective B hB).ne hab]

private lemma quadForm_diagonal_eq {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (Matrix.diagonal d) x = ∑ i : Fin n, d i * (x.ofLp i) ^ 2 := by
  rw [quadForm_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by rw [Matrix.diagonal_apply_ne _ hji.symm]; ring)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [sq]; ring

private lemma diagQuadLin_taylor_eq {n : ℕ} (d : Fin n → ℝ) (v x z : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z + ⟪v, z⟫_ℝ =
      ((1 / 2 : ℝ) * quadForm (Matrix.diagonal d) x + ⟪v, x⟫_ℝ) +
        ⟪WithLp.toLp 2 (fun i : Fin n ↦ d i * x.ofLp i) + v, z - x⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) (z - x) := by
  have hq : (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z =
      (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) x +
        ⟪WithLp.toLp 2 (fun i : Fin n ↦ d i * x.ofLp i), z - x⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) (z - x) := by
    simp only [quadForm_diagonal_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hq, inner_add_left,
    show ⟪v, z⟫_ℝ = ⟪v, x⟫_ℝ + ⟪v, z - x⟫_ℝ by rw [← inner_add_right, add_sub_cancel]]
  ring

private lemma gradient_diagQuadLin {n : ℕ} (d : Fin n → ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z + ⟪v, z⟫_ℝ) x =
      WithLp.toLp 2 (fun i : Fin n ↦ d i * x.ofLp i) + v :=
  (hasGradientAt_of_taylor_quad (fun z ↦ diagQuadLin_taylor_eq d v x z)).gradient

private lemma hasGlobalLipGrad_diagQuadLin {n : ℕ} (d : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    HasGlobalLipGrad (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z + ⟪v, z⟫_ℝ) (Matrix.diagonal d) := by
  rw [hasGlobalLipGrad_def]
  intro x y
  rw [gradient_diagQuadLin]
  exact le_of_eq (diagQuadLin_taylor_eq d v x y)

private lemma isStructuredProblem_diagQuadLin {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ i : Fin n, 0 ≤ d i) (v : EuclideanSpace ℝ (Fin n))
    (g u : EuclideanSpace ℝ (Fin n) → ℝ) (hg : ConcaveOn ℝ Set.univ g) :
    IsStructuredProblem (fun z ↦ (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z + ⟪v, z⟫_ℝ)
      (fun _ _ ↦ 0) g u (Matrix.diagonal d) where
  h_ne_bot _ _ := by simp
  f_convex := convexOn_of_taylor_psd (diagQuadLin_taylor_eq d v) fun z ↦ by
    rw [quadForm_diagonal_eq]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)
  f_c1 := by
    let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z + ⟪v, z⟫_ℝ) =
        fun z ↦ (1 / 2 : ℝ) * ⟪z, D z⟫_ℝ + ⟪v, z⟫_ℝ from
      funext fun z ↦ by rw [quadForm_eq_inner]]
    exact (contDiff_const.mul (contDiff_id.inner ℝ D.contDiff)).add
      (contDiff_const.inner ℝ contDiff_id)
  f_lip := (hasGlobalLipGrad_diagQuadLin d v).hasBlockLipGrad _
  h_convex _ _ hp _ hq _ _ ha hb _ := by
    rw [Set.mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  g_concave := hg

private lemma isStructuredProblem_diagQuad {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i : Fin n, 0 ≤ d i)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStructuredProblem (fun z ↦ (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z)
      (fun _ _ ↦ 0) 0 u (Matrix.diagonal d) := by
  simpa using isStructuredProblem_diagQuadLin d hd 0 0 u (concaveOn_const _ convex_univ)

private lemma hasGlobalLipGrad_diagQuad {n : ℕ} (d : Fin n → ℝ) :
    HasGlobalLipGrad (fun z ↦ (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z)
      (Matrix.diagonal d) := by
  simpa using hasGlobalLipGrad_diagQuadLin d 0

private lemma gradient_diagQuad {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z ↦ (1 / 2 : ℝ) * quadForm (Matrix.diagonal d) z) x =
      WithLp.toLp 2 (fun i : Fin n ↦ d i * x.ofLp i) := by
  simpa using gradient_diagQuadLin d 0 x

private lemma mem_innerLimitingNormalCone_linearSumConstraint {n : ℕ} {a c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet (linearSumConstraint a)) :
    (c • onesVec n) ∈
      VariationalAnalysis.innerLimitingNormalCone (feasibleSet (linearSumConstraint a)) x := by
  refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
    (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.2
      ⟨hx, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩)
  have hsum : ∀ z ∈ feasibleSet (linearSumConstraint (n := n) a), ⟪z, onesVec n⟫_ℝ = a :=
    fun z hz ↦ by simpa [mem_feasibleSet_iff, linearSumConstraint_def, sub_eq_zero] using hz
  rw [real_inner_smul_left, real_inner_comm, inner_sub_left, hsum y hy, hsum x hx, sub_self,
    mul_zero]
  exact mul_nonneg hε.le (norm_nonneg _)

private lemma pair_step_ofLp_zero (η : ℝ) :
    (η • (basisVec (0 : Fin 2) - basisVec 1)).ofLp 0 = η := by
  simp [basisVec_apply, (by decide : (0 : Fin 2) ≠ 1)]

private lemma pair_step_ofLp_one (η : ℝ) :
    (η • (basisVec (0 : Fin 2) - basisVec 1)).ofLp 1 = -η := by
  simp [basisVec_apply, (by decide : (1 : Fin 2) ≠ 0)]

private lemma norm_sq_pair_step (η : ℝ) :
    ‖η • (basisVec (0 : Fin 2) - basisVec 1)‖ ^ 2 = 2 * η ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pair_step_ofLp_zero, pair_step_ofLp_one]
  ring

private lemma fin2_of_sum_zero (d : EuclideanSpace ℝ (Fin 2)) (hd : d.ofLp 0 + d.ofLp 1 = 0) :
    d = d.ofLp 0 • (basisVec (0 : Fin 2) - basisVec 1) := by
  ext i
  fin_cases i <;> dsimp
  exacts [(pair_step_ofLp_zero (d.ofLp 0)).symm,
    ((pair_step_ofLp_one (d.ofLp 0)).trans (by linarith)).symm]

private lemma blockLiftVec_pair_step {n : ℕ} (B : Finset (Fin n)) (hB : B.card = 2) (η : ℝ) :
    blockLiftVec B hB (η • (basisVec (0 : Fin 2) - basisVec 1)) =
      η • basisVec (blockIdx B hB 0) - η • basisVec (blockIdx B hB 1) := by
  ext r
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
  by_cases hr : r ∈ B
  · obtain ⟨a, ha⟩ := exists_blockIdx_eq_of_mem hB hr
    rw [← ha, blockLiftVec_apply_blockIdx]
    have h01 : blockIdx B hB 0 ≠ blockIdx B hB 1 := (blockIdx_injective B hB).ne (by decide)
    fin_cases a <;> [simp [h01]; simp [h01.symm]]
  · rw [blockLiftVec_apply_of_notMem B hB _ hr]
    simp [show r ≠ blockIdx B hB 0 from fun h ↦ hr (h ▸ blockIdx_mem B hB 0),
      show r ≠ blockIdx B hB 1 from fun h ↦ hr (h ▸ blockIdx_mem B hB 1)]

private lemma feasible_blockLiftVec_fin2_iff {n : ℕ} (B : Finset (Fin n)) (hB : B.card = 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet (linearSumConstraint 0))
    (d : EuclideanSpace ℝ (Fin 2)) :
    x + blockLiftVec B hB d ∈ feasibleSet (linearSumConstraint 0) ↔
      d.ofLp 0 + d.ofLp 1 = 0 := by
  have hx0 : ⟪x, onesVec n⟫_ℝ = 0 := by
    simpa [linearSumConstraint_def] using mem_feasibleSet_iff.1 hx
  have h1 : blockRestrVec B hB (onesVec n) = onesVec 2 := by
    ext i; simp [blockRestrVec_apply, onesVec_apply]
  rw [mem_feasibleSet_iff, linearSumConstraint_def, sub_zero, inner_add_left, hx0, zero_add,
    inner_blockLiftVec_left, h1, PiLp.inner_apply, Fin.sum_univ_two]
  simp [onesVec_apply]

private lemma quadForm_diag_pair_vec {n : ℕ} (d : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b)
    (c₁ c₂ : ℝ) :
    quadForm (Matrix.diagonal d) (c₁ • basisVec a + c₂ • basisVec b) =
      d a * c₁ ^ 2 + d b * c₂ ^ 2 := by
  rw [quadForm_diagonal_eq,
    show (∑ r : Fin n, d r * ((c₁ • basisVec a + c₂ • basisVec b).ofLp r) ^ 2) =
        ∑ r : Fin n,
          ((if r = a then d a * c₁ ^ 2 else 0) + (if r = b then d b * c₂ ^ 2 else 0)) from
      Finset.sum_congr rfl fun r _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply]
        by_cases hra : r = a
        · simp [hra, hab]
        · by_cases hrb : r = b <;> [simp [hrb, hab.symm]; simp [hra, hrb]],
    Finset.sum_add_distrib]
  simp

private lemma quadForm_blockProjMatrix_diag_pair {n : ℕ} (d : Fin n → ℝ) (θ : ℝ)
    (B : Finset (Fin n)) (hB : B.card = 2) {a b : Fin n} (hab : a ≠ b) (hBeq : B = {a, b})
    (z : EuclideanSpace ℝ (Fin n)) :
    quadForm (blockProjMatrix (Matrix.diagonal d) θ B hB) z =
      d a * (z.ofLp a) ^ 2 + d b * (z.ofLp b) ^ 2 + θ * ‖z‖ ^ 2 := by
  have hl : blockLiftVec B hB (blockRestrVec B hB z) =
      z.ofLp a • basisVec a + z.ofLp b • basisVec b := by
    ext r
    rw [blockLiftVec_blockRestrVec_apply, hBeq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hra : r = a
    · simp [hra, hab]
    · by_cases hrb : r = b <;> [simp [hrb, hab.symm]; simp [hra, hrb]]
  rw [quadForm_blockProjMatrix, quadForm_blockSubmatrix, hl, quadForm_diag_pair_vec d hab]

private lemma blockIdx_pair_of_eq {n : ℕ} {B : Finset (Fin n)} (hB : B.card = 2)
    {a b : Fin n} (hab : a < b) (hBeq : B = {a, b}) :
    blockIdx B hB 0 = a ∧ blockIdx B hB 1 = b := by
  have hlt : blockIdx B hB 0 < blockIdx B hB 1 := by
    rw [blockIdx_def]
    exact (B.orderEmbOfFin hB).strictMono (by decide)
  have hm0 : blockIdx B hB 0 ∈ ({a, b} : Finset (Fin n)) := hBeq ▸ blockIdx_mem B hB 0
  have hm1 : blockIdx B hB 1 ∈ ({a, b} : Finset (Fin n)) := hBeq ▸ blockIdx_mem B hB 1
  rw [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  exacts [absurd (by rw [h0, h1] at hlt; exact hlt) (lt_irrefl _), ⟨h0, h1⟩,
    absurd (by rw [h0, h1] at hlt; exact hlt.trans hab) (lt_irrefl _),
    absurd (by rw [h0, h1] at hlt; exact hlt) (lt_irrefl _)]

end Helpers

section SpectralBoundsAndLemmaInequality

/-- Minimum block spectral norm `Hlow = min_{B ∈ Π_n^k} ‖U_Bᵀ Q U_B‖` over `workingSets n k`,
defaulting to `0` when `workingSets n k` is empty (`k > n`). -/
noncomputable def blockSpectralMin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if h : (workingSets n k).Nonempty then
    (workingSets n k).attach.inf' (Finset.attach_nonempty_iff.2 h)
      fun B ↦ euclOpNorm (blockSubmatrix Q B.1 (mem_workingSets_iff.1 B.2))
  else 0

/-- Definitional unfolding of `blockSpectralMin`. -/
theorem blockSpectralMin_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    blockSpectralMin Q k =
      if h : (workingSets n k).Nonempty then
        (workingSets n k).attach.inf' (Finset.attach_nonempty_iff.2 h)
          fun B ↦ euclOpNorm (blockSubmatrix Q B.1 (mem_workingSets_iff.1 B.2))
      else 0 := by
  rw [blockSpectralMin]

/-- Maximum block spectral norm `Hup = max_{B ∈ Π_n^k} ‖U_Bᵀ Q U_B‖` over `workingSets n k`,
defaulting to `0` when `workingSets n k` is empty (`k > n`). -/
noncomputable def blockSpectralMax {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if h : (workingSets n k).Nonempty then
    (workingSets n k).attach.sup' (Finset.attach_nonempty_iff.2 h)
      fun B ↦ euclOpNorm (blockSubmatrix Q B.1 (mem_workingSets_iff.1 B.2))
  else 0

/-- Definitional unfolding of `blockSpectralMax`. -/
theorem blockSpectralMax_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    blockSpectralMax Q k =
      if h : (workingSets n k).Nonempty then
        (workingSets n k).attach.sup' (Finset.attach_nonempty_iff.2 h)
          fun B ↦ euclOpNorm (blockSubmatrix Q B.1 (mem_workingSets_iff.1 B.2))
      else 0 := by
  rw [blockSpectralMax]

/-- Weighted squared distance `r = (1 / 2) * ‖x - xstar‖_{H_+(B)}^2` used in
`theo:dec:x:f` and `theo:dec:x:f2`. -/
noncomputable def rWeighted {n k : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (x xstar : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) (hB : B.card = k) : ℝ :=
  (1 / 2 : ℝ) * quadForm (blockProjMatrix Q θ B hB) (x - xstar)

/-- Definitional unfolding of `rWeighted`. -/
theorem rWeighted_def {n k : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (x xstar : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) (hB : B.card = k) :
    rWeighted Q θ x xstar B hB =
      (1 / 2 : ℝ) * quadForm (blockProjMatrix Q θ B hB) (x - xstar) := by
  rw [rWeighted]

private lemma pi_norm_eq_of_nonneg_le {k : ℕ} (v : Fin k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i : Fin k, |v i| ≤ M) (hex : ∃ i : Fin k, |v i| = M) : ‖v‖ = M := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hM).2 fun i ↦ by simpa using hle i) ?_
  obtain ⟨i, hi⟩ := hex
  exact (by simpa [Real.norm_eq_abs] using hi.symm : M = ‖v i‖).trans_le (norm_le_pi_norm v i)

private lemma diag_blockSpectralMin_eq {n k : ℕ} {d : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (B : Finset (Fin n)) (hB : B.card = k) (hBhi : ∀ i : Fin k, |d (blockIdx B hB i)| ≤ c)
    (hBex : ∃ i : Fin k, |d (blockIdx B hB i)| = c)
    (hAll : ∀ C : {C : Finset (Fin n) // C ∈ workingSets n k},
      ∃ i : Fin k, c ≤ |d (blockIdx C.1 (mem_workingSets_iff.1 C.2) i)|) :
    blockSpectralMin (Matrix.diagonal d) k = c := by
  have hm := mem_workingSets_iff.2 hB
  rw [blockSpectralMin_def, dite_eq_left ⟨B, hm⟩]
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_attach _ ⟨B, hm⟩)).trans_eq ?_)
    ((Finset.le_inf'_iff _ _).2 fun C _ ↦ ?_)
  · rw [blockSubmatrix_diagonal, euclOpNorm_diagonal]
    exact pi_norm_eq_of_nonneg_le _ c hc hBhi hBex
  · obtain ⟨i, hi⟩ := hAll C
    rw [blockSubmatrix_diagonal, euclOpNorm_diagonal]
    have hpi :=
      norm_le_pi_norm (fun j : Fin k ↦ d (blockIdx C.1 (mem_workingSets_iff.1 C.2) j)) i
    rw [Real.norm_eq_abs] at hpi
    exact hi.trans hpi

private lemma diag_blockSpectralMax_eq {n k : ℕ} {d : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hhi : ∀ i, |d i| ≤ C) (B : Finset (Fin n)) (hB : B.card = k)
    (hBC : ∃ i : Fin k, |d (blockIdx B hB i)| = C) :
    blockSpectralMax (Matrix.diagonal d) k = C := by
  have hm := mem_workingSets_iff.2 hB
  rw [blockSpectralMax_def, dite_eq_left ⟨B, hm⟩]
  refine le_antisymm ((Finset.sup'_le_iff _ _).2 fun D _ ↦ ?_)
    (le_trans (le_of_eq ?_) (Finset.le_sup' (fun D : {D : Finset (Fin n) //
      D ∈ workingSets n k} ↦ euclOpNorm
        (blockSubmatrix (Matrix.diagonal d) D.1 (mem_workingSets_iff.1 D.2)))
      (Finset.mem_attach _ ⟨B, hm⟩)))
  · rw [blockSubmatrix_diagonal, euclOpNorm_diagonal, pi_norm_le_iff_of_nonneg hC]
    intro i
    simpa [Real.norm_eq_abs] using hhi _
  · rw [blockSubmatrix_diagonal, euclOpNorm_diagonal]
    exact (pi_norm_eq_of_nonneg_le _ C hC (fun _ ↦ hhi _) hBC).symm

/-- Pointwise refutation of `\label{lemma:iequality}` (`arxiv.tex` L622–625) for `n = 2`,
`k = 1`, `Q = diag(1, 100)`, `θ = 1`, `B = {1}`: `51 < 101` and `1 < 3/2`. -/
theorem not_lemma_iequality_pointwise :
    let d : Fin 2 → ℝ := ![1, 100]
    let Q := Matrix.diagonal d
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * quadForm Q x
    let B : Finset (Fin 2) := {1}
    have hB : B.card = 1 := by decide
    IsStructuredProblem f (fun _ _ ↦ 0) 0 0 Q ∧ HasGlobalLipGrad f Q ∧
      Convex ℝ (feasibleSet (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      blockSpectralMin Q 1 = 1 ∧ blockSpectralMax Q 1 = 100 ∧
      (((1 : ℝ) / 2 * blockSpectralMax Q 1 + 1) * ‖basisVec (1 : Fin 2)‖ ^ 2 <
        quadForm (blockProjMatrix Q 1 B hB) (basisVec 1)) ∧
      (quadForm (blockProjMatrix Q 1 B hB) (basisVec 0) <
        ((1 : ℝ) / 2 * blockSpectralMin Q 1 + 1) * ‖basisVec (0 : Fin 2)‖ ^ 2) := by
  intro d Q f B hB
  have hd_rng : ∀ i : Fin 2, 1 ≤ |d i| ∧ |d i| ≤ 100 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hB0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have hidx0 : blockIdx ({0} : Finset (Fin 2)) hB0 0 = 0 := by
    simpa using blockIdx_mem ({0} : Finset (Fin 2)) hB0 0
  have hidx1 : blockIdx B hB 0 = 1 := by simpa [B] using blockIdx_mem B hB 0
  have hmin : blockSpectralMin Q 1 = 1 := diag_blockSpectralMin_eq zero_le_one {0} hB0
    (fun i ↦ by fin_cases i; simp [hidx0, d]) ⟨0, by simp [hidx0, d]⟩ fun _ ↦ ⟨0, (hd_rng _).1⟩
  have hmax : blockSpectralMax Q 1 = 100 := diag_blockSpectralMax_eq (by norm_num)
    (fun i ↦ (hd_rng i).2) B hB ⟨0, by simp [hidx1, d]⟩
  have hnb : ∀ i : Fin 2, ‖basisVec i‖ ^ 2 = 1 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; fin_cases i <;> simp
  have hlift : ∀ i : Fin 2, blockLiftVec B hB (blockRestrVec B hB (basisVec i)) =
      if i = 1 then basisVec 1 else 0 := fun i ↦ by
    ext j; rw [blockLiftVec_blockRestrVec_apply]; fin_cases i <;> fin_cases j <;> simp [B]
  have hq1 : quadForm (blockProjMatrix Q 1 B hB) (basisVec 1) = 101 := by
    rw [quadForm_blockProjMatrix, quadForm_blockSubmatrix, hlift 1, ite_eq_left rfl,
      quadForm_diagonal_eq, hnb 1]
    simp [d]; norm_num
  have hq0 : quadForm (blockProjMatrix Q 1 B hB) (basisVec 0) = 1 := by
    rw [quadForm_blockProjMatrix, quadForm_blockSubmatrix, hlift 0, ite_eq_right (by decide),
      quadForm_zero_vec, hnb 0]
    norm_num
  exact ⟨isStructuredProblem_diagQuad d (fun i ↦ by fin_cases i <;> norm_num [d]) 0,
    hasGlobalLipGrad_diagQuad d, convex_feasibleSet_zero, hmin, hmax,
    by rw [hmax, hnb 1, hq1]; norm_num, by rw [hmin, hnb 0, hq0]; norm_num⟩

/-- Pointwise refutation of `\label{lemma:iequality}` (`arxiv.tex` L622–625) with `k = 2 > 1`:
for `n = 3`, `k = 2`, `Q = diag(1, 100, 100)`, `θ = 1`, `c₁ = c₂ = 203 / 3`, yet
`H_+(B = {0, 1})` gives `101 > 203 / 3` at `basisVec 1` and `H_+(B = {1, 2})` gives `1 < 203 / 3`
at `basisVec 0`. -/
theorem not_lemma_iequality_pointwise_two :
    let d : Fin 3 → ℝ := ![1, 100, 100]
    let Q := Matrix.diagonal d
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * quadForm Q x
    let B01 : Finset (Fin 3) := {0, 1}
    let B12 : Finset (Fin 3) := {1, 2}
    have hB01 : B01.card = 2 := by decide
    have hB12 : B12.card = 2 := by decide
    IsStructuredProblem f (fun _ _ ↦ 0) 0 0 Q ∧ HasGlobalLipGrad f Q ∧
      Convex ℝ (feasibleSet (0 : EuclideanSpace ℝ (Fin 3) → ℝ)) ∧
      blockSpectralMin Q 2 = 100 ∧ blockSpectralMax Q 2 = 100 ∧
      (((2 : ℝ) / 3 * blockSpectralMax Q 2 + 1) * ‖basisVec (1 : Fin 3)‖ ^ 2 <
        quadForm (blockProjMatrix Q 1 B01 hB01) (basisVec 1)) ∧
      (quadForm (blockProjMatrix Q 1 B12 hB12) (basisVec 0) <
        ((2 : ℝ) / 3 * blockSpectralMin Q 2 + 1) * ‖basisVec (0 : Fin 3)‖ ^ 2) := by
  intro d Q f B01 B12 hB01 hB12
  obtain ⟨hi01, hj01⟩ := blockIdx_pair_of_eq hB01 (by decide : (0 : Fin 3) < 1) rfl
  have hmin : blockSpectralMin Q 2 = 100 := diag_blockSpectralMin_eq (by norm_num) B01 hB01
    (fun i ↦ by fin_cases i <;> norm_num [hi01, hj01, d]) ⟨1, by simp [hj01, d]⟩ fun C ↦ by
      have hC := mem_workingSets_iff.1 C.2
      by_cases h1 : (1 : Fin 3) ∈ C.1
      · obtain ⟨i, hi⟩ := exists_blockIdx_eq_of_mem hC h1; exact ⟨i, by rw [hi]; norm_num [d]⟩
      · have h2 : (2 : Fin 3) ∈ C.1 := by
          by_contra h2
          have hc := Finset.card_le_card (fun j hj ↦ by fin_cases j <;> simp_all : C.1 ⊆ {0})
          rw [hC] at hc; norm_num at hc
        obtain ⟨i, hi⟩ := exists_blockIdx_eq_of_mem hC h2; exact ⟨i, by rw [hi]; norm_num [d]⟩
  have hmax : blockSpectralMax Q 2 = 100 := diag_blockSpectralMax_eq (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [d]) B01 hB01 ⟨1, by simp [hj01, d]⟩
  have hnb : ∀ i : Fin 3, ‖basisVec i‖ ^ 2 = 1 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; fin_cases i <;> simp
  have hq01 : quadForm (blockProjMatrix Q 1 B01 hB01) (basisVec 1) = 101 := by
    rw [quadForm_blockProjMatrix_diag_pair d 1 B01 hB01 (by decide : (0 : Fin 3) ≠ 1) rfl, hnb 1]
    simp [d]; norm_num
  have hq12 : quadForm (blockProjMatrix Q 1 B12 hB12) (basisVec 0) = 1 := by
    rw [quadForm_blockProjMatrix_diag_pair d 1 B12 hB12 (by decide : (1 : Fin 3) ≠ 2) rfl, hnb 0]
    simp [d]
  exact ⟨isStructuredProblem_diagQuad d (fun i ↦ by fin_cases i <;> norm_num [d]) 0,
    hasGlobalLipGrad_diagQuad d, convex_feasibleSet_zero, hmin, hmax,
    by rw [hmax, hnb 1, hq01]; norm_num, by rw [hmin, hnb 0, hq12]; norm_num⟩

/-- Quantified disproof of the pointwise statement of `\label{lemma:iequality}` retaining all
standing and local hypotheses (`1 < k`, `k ≤ n`, `0 < θ`, `IsStructuredProblem`,
`HasGlobalLipGrad`, and convex `Ω`). -/
theorem not_lemma_iequality_pointwise_forall :
    ¬ ∀ {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
        (g u : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ),
        1 < k → k ≤ n → 0 < θ → IsStructuredProblem f hCoord g u Q → HasGlobalLipGrad f Q →
        Convex ℝ (feasibleSet u) → ∀ (B : Finset (Fin n)) (hB : B.card = k)
        (x : EuclideanSpace ℝ (Fin n)),
          (((k : ℝ) / n) * blockSpectralMin Q k + θ) * ‖x‖ ^ 2 ≤
            quadForm (blockProjMatrix Q θ B hB) x ∧
          quadForm (blockProjMatrix Q θ B hB) x ≤
            (((k : ℝ) / n) * blockSpectralMax Q k + θ) * ‖x‖ ^ 2 := by
  intro h
  obtain ⟨hp, hl, hc, _, _, hgt, _⟩ := not_lemma_iequality_pointwise_two
  have hb := (h 2 _ _ _ _ _ 1 (by norm_num) (by norm_num) zero_lt_one hp hl hc {0, 1}
    (by decide) (basisVec 1)).2
  norm_num at hgt hb
  linarith

/-- Expectation-lower-bound refutation of `\label{lemma:iequality}` (`arxiv.tex` L622–625): for
`n = 3`, `k = 2`, `Q = diag(1, 100, 100)`, `θ = 1`, `blockSpectralMin Q 2 = 100`, `c₁ = 203 / 3`,
yet at `x = basisVec 0` the uniform average is `5 / 3 < 203 / 3`. -/
theorem not_lemma_iequality_expectation_lower :
    let d : Fin 3 → ℝ := ![1, 100, 100]
    let Q := Matrix.diagonal d
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * quadForm Q x
    let x : EuclideanSpace ℝ (Fin 3) := basisVec 0
    IsStructuredProblem f (fun _ _ ↦ 0) 0 0 Q ∧ HasGlobalLipGrad f Q ∧
      Convex ℝ (feasibleSet (0 : EuclideanSpace ℝ (Fin 3) → ℝ)) ∧
      blockSpectralMin Q 2 = 100 ∧ ((2 : ℝ) / 3 * blockSpectralMin Q 2 + 1) = 203 / 3 ∧
      (Nat.choose 3 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 3 2).attach,
        quadForm (blockProjMatrix Q 1 B.1 (mem_workingSets_iff.1 B.2)) x = 5 / 3 ∧
      (Nat.choose 3 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 3 2).attach,
        quadForm (blockProjMatrix Q 1 B.1 (mem_workingSets_iff.1 B.2)) x <
          ((2 : ℝ) / 3 * blockSpectralMin Q 2 + 1) * ‖x‖ ^ 2 := by
  intro d Q f x
  have hB01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  obtain ⟨h001, hi01⟩ := blockIdx_pair_of_eq hB01 (by decide : (0 : Fin 3) < 1) rfl
  have hmin : blockSpectralMin Q 2 = 100 := diag_blockSpectralMin_eq (by norm_num) {0, 1} hB01
    (fun i ↦ by fin_cases i <;> norm_num [h001, hi01, d]) ⟨1, by simp [hi01, d]⟩ fun C ↦ by
    have hC := mem_workingSets_iff.1 C.2
    by_cases h1 : (1 : Fin 3) ∈ C.1
    · obtain ⟨i, hi⟩ := exists_blockIdx_eq_of_mem hC h1; exact ⟨i, by rw [hi]; norm_num [d]⟩
    · have h2 : (2 : Fin 3) ∈ C.1 := by
        by_contra h2
        have hc := Finset.card_le_card (fun j hj ↦ by fin_cases j <;> simp_all : C.1 ⊆ {0})
        rw [hC] at hc; norm_num at hc
      obtain ⟨i, hi⟩ := exists_blockIdx_eq_of_mem hC h2; exact ⟨i, by rw [hi]; norm_num [d]⟩
  have hnx : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [x]
  have hqB : ∀ B : {B : Finset (Fin 3) // B ∈ workingSets 3 2},
      quadForm (blockProjMatrix Q 1 B.1 (mem_workingSets_iff.1 B.2)) x =
        (if (0 : Fin 3) ∈ B.1 then (1 : ℝ) else 0) + 1 := fun B ↦ by
    have hB := mem_workingSets_iff.1 B.2
    have hl : blockLiftVec B.1 hB (blockRestrVec B.1 hB x) =
        if (0 : Fin 3) ∈ B.1 then basisVec 0 else 0 := by
      ext j; rw [blockLiftVec_blockRestrVec_apply]
      by_cases h0 : (0 : Fin 3) ∈ B.1 <;> fin_cases j <;> simp [x, h0]
    rw [quadForm_blockProjMatrix, quadForm_blockSubmatrix, hnx, one_mul, hl]
    congr 1
    split_ifs <;> [rw [quadForm_diagonal_eq, Fin.sum_univ_three]; skip] <;> simp [d]
  have havg : (Nat.choose 3 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 3 2).attach,
      quadForm (blockProjMatrix Q 1 B.1 (mem_workingSets_iff.1 B.2)) x = 5 / 3 := by
    simp_rw [hqB]
    rw [Finset.sum_attach (workingSets 3 2)
        (fun B : Finset (Fin 3) ↦ (if (0 : Fin 3) ∈ B then (1 : ℝ) else 0) + 1),
      Finset.sum_add_distrib, Finset.sum_const, card_workingSets, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_mem_workingSets Nat.zero_lt_two 0]
    norm_num
  exact ⟨isStructuredProblem_diagQuad d (fun i ↦ by fin_cases i <;> norm_num [d]) 0,
    hasGlobalLipGrad_diagQuad d, convex_feasibleSet_zero, hmin, by rw [hmin]; norm_num, havg,
    by rw [havg, hmin, hnx]; norm_num⟩

/-- Quantified disproof of the expectation lower bound in `\label{lemma:iequality}` retaining
all standing and local hypotheses (`1 < k`, `k ≤ n`, `0 < θ`, `IsStructuredProblem`,
`HasGlobalLipGrad`, and convex `Ω`). -/
theorem not_lemma_iequality_expectation_lower_forall :
    ¬ ∀ {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
        (g u : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ),
        1 < k → k ≤ n → 0 < θ → IsStructuredProblem f hCoord g u Q → HasGlobalLipGrad f Q →
        Convex ℝ (feasibleSet u) → ∀ x : EuclideanSpace ℝ (Fin n),
          (((k : ℝ) / n) * blockSpectralMin Q k + θ) * ‖x‖ ^ 2 ≤
            (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
              quadForm (blockProjMatrix Q θ B.1 (mem_workingSets_iff.1 B.2)) x := by
  intro h
  obtain ⟨hp, hl, hc, _, _, _, hlt⟩ := not_lemma_iequality_expectation_lower
  linarith [h 2 _ _ _ _ _ 1 (by norm_num) (by norm_num) zero_lt_one hp hl hc (basisVec 0)]

end SpectralBoundsAndLemmaInequality

section BoundedTermAndPartOneCounterexamples

/-- Diagonal weight vector `![1, 1, 1000, 1000]` for the `n = 4` counterexamples. -/
noncomputable def diag4Vec : Fin 4 → ℝ := ![1, 1, 1000, 1000]

/-- Definitional unfolding of `diag4Vec`. -/
theorem diag4Vec_def : diag4Vec = ![1, 1, 1000, 1000] := by rw [diag4Vec]

/-- Lipschitz Hessian matrix `Q = diag(1, 1, 1000, 1000)` for the `n = 4` counterexamples. -/
noncomputable def q4Mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal diag4Vec

/-- Definitional unfolding of `q4Mat`. -/
theorem q4Mat_def : q4Mat = Matrix.diagonal diag4Vec := by rw [q4Mat]

/-- Smooth quadratic objective `f(x) = (1 / 2) xᵀ Q x` for the `n = 4` counterexamples. -/
noncomputable def f4Obj (x : EuclideanSpace ℝ (Fin 4)) : ℝ := (1 / 2 : ℝ) * quadForm q4Mat x

/-- Definitional unfolding of `f4Obj`. -/
theorem f4Obj_def (x : EuclideanSpace ℝ (Fin 4)) :
    f4Obj x = (1 / 2 : ℝ) * quadForm q4Mat x := by rw [f4Obj]

/-- Initial feasible point `x0 = (10, -10, 0, 0)` for the `n = 4` counterexamples. -/
noncomputable def x0_4 : EuclideanSpace ℝ (Fin 4) :=
  (10 : ℝ) • basisVec 0 - (10 : ℝ) • basisVec 1

/-- Definitional unfolding of `x0_4`. -/
theorem x0_4_def : x0_4 = (10 : ℝ) • basisVec 0 - (10 : ℝ) • basisVec 1 := by rw [x0_4]

/-- Exact feasible block-2 minimizer selector for the `n = 4` counterexample (`θ = 1`,
`Q = diag(1, 1, 1000, 1000)`, `u(x) = ∑ x_i`). -/
noncomputable def dSel4 (x : EuclideanSpace ℝ (Fin 4))
    (B : {B : Finset (Fin 4) // B ∈ workingSets 4 2}) : EuclideanSpace ℝ (Fin 2) :=
  let hB := mem_workingSets_iff.1 B.2
  let i := blockIdx B.1 hB 0
  let j := blockIdx B.1 hB 1
  (-(diag4Vec i * x.ofLp i - diag4Vec j * x.ofLp j) / (diag4Vec i + diag4Vec j + 2)) •
    (basisVec (0 : Fin 2) - basisVec (1 : Fin 2))

/-- Definitional unfolding of `dSel4`. -/
theorem dSel4_def (x : EuclideanSpace ℝ (Fin 4))
    (B : {B : Finset (Fin 4) // B ∈ workingSets 4 2}) :
    dSel4 x B =
      (-(diag4Vec (blockIdx B.1 (mem_workingSets_iff.1 B.2) 0) *
          x.ofLp (blockIdx B.1 (mem_workingSets_iff.1 B.2) 0) -
        diag4Vec (blockIdx B.1 (mem_workingSets_iff.1 B.2) 1) *
          x.ofLp (blockIdx B.1 (mem_workingSets_iff.1 B.2) 1)) /
        (diag4Vec (blockIdx B.1 (mem_workingSets_iff.1 B.2) 0) +
          diag4Vec (blockIdx B.1 (mem_workingSets_iff.1 B.2) 1) + 2)) •
        (basisVec (0 : Fin 2) - basisVec (1 : Fin 2)) := by
  rw [dSel4]

/-- Explicit optimal BCD-g / BCD-l-`k` block step at `x0 = (10, -10, 0, 0)` on `B ∈ Π_4^2`. -/
noncomputable def step4 (B : Finset (Fin 4)) (hB : B.card = 2) : EuclideanSpace ℝ (Fin 2) :=
  dSel4 x0_4 ⟨B, mem_workingSets_iff.2 hB⟩

/-- Definitional unfolding of `step4`. -/
theorem step4_def (B : Finset (Fin 4)) (hB : B.card = 2) :
    step4 B hB = dSel4 x0_4 ⟨B, mem_workingSets_iff.2 hB⟩ := by rw [step4]

private lemma dSel4_min (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ feasibleSet (linearSumConstraint 0))
    (B : {B : Finset (Fin 4) // B ∈ workingSets 4 2}) :
    x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel4 x B) ∈
      feasibleSet (linearSumConstraint 0) ∧
    ∀ d : EuclideanSpace ℝ (Fin 2),
      x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet (linearSumConstraint 0) →
        surrogateM f4Obj (fun _ _ ↦ 0) 0 q4Mat 1 x B.1 (mem_workingSets_iff.1 B.2) (dSel4 x B) ≤
          surrogateM f4Obj (fun _ _ ↦ 0) 0 q4Mat 1 x B.1 (mem_workingSets_iff.1 B.2) d := by
  have hB := mem_workingSets_iff.1 B.2
  set i := blockIdx B.1 hB 0
  set j := blockIdx B.1 hB 1
  set a := diag4Vec i + diag4Vec j + 2
  set b := diag4Vec i * x.ofLp i - diag4Vec j * x.ofLp j
  have hd_lo : ∀ r : Fin 4, 1 ≤ diag4Vec r := fun r ↦ by fin_cases r <;> norm_num [diag4Vec_def]
  have ha_pos : 0 < a := by dsimp [a]; linarith [hd_lo i, hd_lo j]
  have hsel : (dSel4 x B).ofLp 0 + (dSel4 x B).ofLp 1 = 0 := by
    rw [dSel4_def, pair_step_ofLp_zero, pair_step_ofLp_one]; ring
  have heval : ∀ d : EuclideanSpace ℝ (Fin 2), d.ofLp 0 + d.ofLp 1 = 0 →
      surrogateM f4Obj (fun _ _ ↦ 0) 0 q4Mat 1 x B.1 hB d =
        ((f4Obj x + b * d.ofLp 0 + (a / 2 : ℝ) * (d.ofLp 0) ^ 2 : ℝ) : EReal) :=
    fun d hd0 ↦ by
      rw [fin2_of_sum_zero d hd0, pair_step_ofLp_zero, surrogateM_def, surrogateS_def,
        quadForm_blockSubmatrix]
      have hlift := blockLiftVec_pair_step B.1 hB (d.ofLp 0)
      have hgrad : gradient f4Obj x = WithLp.toLp 2 (fun r : Fin 4 ↦ diag4Vec r * x.ofLp r) := by
        rw [show f4Obj = fun z ↦ (1 / 2 : ℝ) * quadForm (Matrix.diagonal diag4Vec) z from
            funext fun z ↦ by rw [f4Obj_def, q4Mat_def],
          gradient_diagQuad]
      have hinner : ⟪blockLiftVec B.1 hB (d.ofLp 0 • (basisVec (0 : Fin 2) - basisVec 1)),
          gradient f4Obj x⟫_ℝ = b * d.ofLp 0 := by
        rw [hlift, hgrad, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          basisVec_inner, basisVec_inner]
        simp [b]; ring
      have hquad : quadForm q4Mat (blockLiftVec B.1 hB
          (d.ofLp 0 • (basisVec (0 : Fin 2) - basisVec 1))) =
            (diag4Vec i + diag4Vec j) * (d.ofLp 0) ^ 2 := by
        rw [hlift, sub_eq_add_neg, ← neg_smul, q4Mat_def,
          quadForm_diag_pair_vec diag4Vec ((blockIdx_injective B.1 hB).ne (by decide))]
        ring
      rw [sepFun_def, hinner, hquad, norm_sq_pair_step]
      simp only [Finset.sum_const_zero, add_zero, Pi.zero_apply, EReal.coe_zero, ← EReal.coe_add]
      congr 1; dsimp [a]; ring
  refine ⟨(feasible_blockLiftVec_fin2_iff B.1 hB hx _).2 hsel, fun d hd ↦ ?_⟩
  rw [heval (dSel4 x B) hsel, heval d ((feasible_blockLiftVec_fin2_iff B.1 hB hx d).1 hd),
    EReal.coe_le_coe_iff, show (dSel4 x B).ofLp 0 = -b / a by rw [dSel4_def, pair_step_ofLp_zero]]
  have hdiff : (f4Obj x + b * d.ofLp 0 + (a / 2 : ℝ) * (d.ofLp 0) ^ 2) -
      (f4Obj x + b * (-b / a) + (a / 2 : ℝ) * (-b / a) ^ 2) =
        (a / 2 : ℝ) * (d.ofLp 0 + b / a) ^ 2 := by
    have hane : a ≠ 0 := ha_pos.ne'
    field_simp; ring
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ a / 2) (sq_nonneg (d.ofLp 0 + b / a))]

/-- Verification of all standing and local assumptions on the `n = 4, k = 2` setup (`Q = diag(1,
1, 1000, 1000)`, `θ = 1`, `hCoord = 0`, `g = 0`, `u = linearSumConstraint 0`, `x0 = (10, -10, 0,
0)`, `xddot = 0`). -/
theorem setup4_valid :
    IsStructuredProblem f4Obj (fun _ _ ↦ 0) 0 (linearSumConstraint 0) q4Mat ∧
    HasGlobalLipGrad f4Obj q4Mat ∧ Convex ℝ (feasibleSet (linearSumConstraint (n := 4) 0)) ∧
    IsGloballyRhoEpsBounded (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 0 1 ∧
    IsCWSPoint f4Obj (fun _ _ ↦ 0) 0 (linearSumConstraint 0) q4Mat 1 2 0 ∧
    IsCriticalPoint f4Obj (fun _ _ ↦ 0) 0 (linearSumConstraint 0) 0 ∧
    blockSpectralMin q4Mat 2 = 1 ∧ blockSpectralMax q4Mat 2 = 1000 ∧
    x0_4 ∈ feasibleSet (linearSumConstraint 0) ∧
    (∀ x ∈ feasibleSet (linearSumConstraint 0),
      ∀ B : {B : Finset (Fin 4) // B ∈ workingSets 4 2},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel4 x B) ∈
          feasibleSet (linearSumConstraint 0) ∧
        (∀ d : EuclideanSpace ℝ (Fin 2),
          x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈
            feasibleSet (linearSumConstraint 0) →
          surrogateM f4Obj (fun _ _ ↦ 0) 0 q4Mat 1 x B.1 (mem_workingSets_iff.1 B.2)
            (dSel4 x B) ≤
          surrogateM f4Obj (fun _ _ ↦ 0) 0 q4Mat 1 x B.1 (mem_workingSets_iff.1 B.2) d) ∧
        (∀ d : EuclideanSpace ℝ (Fin 2),
          x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈
            feasibleSet (linearSumConstraint 0) →
          surrogateN f4Obj (fun _ _ ↦ 0) 0 q4Mat 1 x 0 B.1 (mem_workingSets_iff.1 B.2)
            (dSel4 x B) ≤
          surrogateN f4Obj (fun _ _ ↦ 0) 0 q4Mat 1 x 0 B.1 (mem_workingSets_iff.1 B.2) d)) := by
  have hd_nn : ∀ i : Fin 4, 0 ≤ diag4Vec i := fun i ↦ by fin_cases i <;> norm_num [diag4Vec_def]
  have hd_rng : ∀ i : Fin 4, 1 ≤ |diag4Vec i| ∧ |diag4Vec i| ≤ 1000 := fun i ↦ by
    fin_cases i <;> norm_num [diag4Vec_def]
  have hf_eq : f4Obj = fun z ↦ (1 / 2 : ℝ) * quadForm (Matrix.diagonal diag4Vec) z :=
    funext fun z ↦ by rw [f4Obj_def, q4Mat_def]
  have hprob : IsStructuredProblem f4Obj (fun _ _ ↦ 0) 0 (linearSumConstraint 0) q4Mat :=
    hf_eq ▸ q4Mat_def ▸ isStructuredProblem_diagQuad diag4Vec hd_nn (linearSumConstraint 0)
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 4)) ∈ feasibleSet (linearSumConstraint 0) := by
    rw [mem_feasibleSet_linearSumConstraint_iff]; simp
  have hB01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hB23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  obtain ⟨hi01, hj01⟩ := blockIdx_pair_of_eq hB01 (by decide : (0 : Fin 4) < 1) rfl
  obtain ⟨hi23, _⟩ := blockIdx_pair_of_eq hB23 (by decide : (2 : Fin 4) < 3) rfl
  refine ⟨hprob, hf_eq ▸ q4Mat_def ▸ hasGlobalLipGrad_diagQuad diag4Vec,
    convex_feasibleSet_linearSumConstraint 0, ?_, isCWSPoint_of_isMinOn hprob.f_lip
    zero_le_one h0_feas (by rw [sepFun_def]; simp) fun y _ ↦ ?_, ?_, ?_, ?_,
    by rw [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_four]; simp [x0_4_def],
    fun x hx B ↦ ?_⟩
  · have h := isGloballyRhoEpsBounded_of_lipschitzWith
      (show LipschitzWith 0 (0 : EuclideanSpace ℝ (Fin 4) → ℝ) from
        LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp)
      zero_lt_one
    rwa [show (2 : ℝ) * ((0 : ℝ≥0) : ℝ) ^ 2 / 1 = 0 by norm_num] at h
  · rw [objectiveFun_def, objectiveFun_def, sepFun_def, sepFun_def]
    simp only [Finset.sum_const_zero, add_zero, Pi.zero_apply, EReal.coe_zero, f4Obj_def,
      q4Mat_def, quadForm_zero_vec, mul_zero, quadForm_diagonal_eq]
    exact EReal.coe_le_coe_iff.2 (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd_nn i) (sq_nonneg _)))
  · rw [isCriticalPoint_def]
    refine ⟨h0_feas, by rw [sepFun_def]; simp, hprob.h_ne_bot, 0, ?_, 0,
      mem_concaveSuperdiff_iff.2 fun _ ↦ by simp, 0,
      VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
        (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.2 h0_feas), ?_⟩
    · rw [sepSubdiff_def, TauCeti.mem_subdifferential_iff]
      exact ⟨sepFun_ne_bot hprob.h_ne_bot 0, by rw [sepFun_def]; simp,
        fun _ ↦ by rw [sepFun_def, sepFun_def]; simp⟩
    · rw [show gradient f4Obj 0 = 0 by rw [hf_eq, gradient_diagQuad]; ext i; simp]; simp
  · rw [q4Mat_def]
    exact diag_blockSpectralMin_eq zero_le_one {0, 1} hB01
      (fun a ↦ by fin_cases a <;> simp [hi01, hj01, diag4Vec_def])
      ⟨0, by simp [hi01, diag4Vec_def]⟩ fun _ ↦ ⟨0, (hd_rng _).1⟩
  · rw [q4Mat_def]
    exact diag_blockSpectralMax_eq (by norm_num) (fun i ↦ (hd_rng i).2) {2, 3}
      hB23 ⟨0, by simp [hi23, diag4Vec_def]⟩
  · obtain ⟨hfB, hmB⟩ := dSel4_min x hx B
    refine ⟨hfB, hmB, fun d hd ↦ ?_⟩
    have h := hmB d hd
    simp_rw [surrogateM_def] at h
    simp_rw [surrogateN_def, surrogateG_def]
    simpa using h

private lemma x0_4_apply (r : Fin 4) :
    x0_4.ofLp r = if r = 0 then 10 else if r = 1 then -10 else 0 := by
  fin_cases r <;> simp [x0_4_def]

private lemma f4Obj_x0 : f4Obj x0_4 = 100 := by
  rw [f4Obj_def, q4Mat_def, quadForm_diagonal_eq, Fin.sum_univ_four]
  norm_num [diag4Vec_def, x0_4_apply]

private lemma hcard23_4 : ({(2 : Fin 4), 3} : Finset (Fin 4)).card = 2 := by decide

private lemma workingSets_4_2_sum (φ : {B : Finset (Fin 4) // B ∈ workingSets 4 2} → ℝ) :
    ∑ B ∈ (workingSets 4 2).attach, φ B =
      φ ⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩ +
      φ ⟨{0, 2}, mem_workingSets_iff.2 (by decide)⟩ +
      φ ⟨{0, 3}, mem_workingSets_iff.2 (by decide)⟩ +
      φ ⟨{1, 2}, mem_workingSets_iff.2 (by decide)⟩ +
      φ ⟨{1, 3}, mem_workingSets_iff.2 (by decide)⟩ +
      φ ⟨{2, 3}, mem_workingSets_iff.2 (by decide)⟩ := by
  have h : (workingSets 4 2).attach =
      {⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩,
       ⟨{0, 2}, mem_workingSets_iff.2 (by decide)⟩,
       ⟨{0, 3}, mem_workingSets_iff.2 (by decide)⟩,
       ⟨{1, 2}, mem_workingSets_iff.2 (by decide)⟩,
       ⟨{1, 3}, mem_workingSets_iff.2 (by decide)⟩,
       ⟨{2, 3}, mem_workingSets_iff.2 (by decide)⟩} := by
    ext ⟨B, hB⟩
    simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq]
    simpa [show workingSets 4 2 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} by
      rw [workingSets_def]; decide] using hB
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

private lemma step4_eval_pair (B : {B : Finset (Fin 4) // B ∈ workingSets 4 2}) {a b : Fin 4}
    (hab : a < b) (hBeq : B.1 = {a, b}) :
    let hB := mem_workingSets_iff.1 B.2
    let η : ℝ :=
      -(diag4Vec a * x0_4.ofLp a - diag4Vec b * x0_4.ofLp b) / (diag4Vec a + diag4Vec b + 2)
    let c : Fin 4 → ℝ := fun r ↦ x0_4.ofLp r + (if r = a then η else 0) - (if r = b then η else 0)
    let y := blockStep dSel4 x0_4 B
    f4Obj y = (1 / 2 : ℝ) * (∑ r : Fin 4, diag4Vec r * (c r) ^ 2) ∧
    rWeighted q4Mat 1 y x0_4 B.1 hB = (1 / 2 : ℝ) * (diag4Vec a + diag4Vec b + 2) * η ^ 2 ∧
    rWeighted q4Mat 1 x0_4 0 B.1 hB =
      (1 / 2 : ℝ) * (diag4Vec a * (x0_4.ofLp a) ^ 2 + diag4Vec b * (x0_4.ofLp b) ^ 2 + 200) ∧
    rWeighted q4Mat 1 y 0 B.1 hB =
      (1 / 2 : ℝ) * (diag4Vec a * (c a) ^ 2 + diag4Vec b * (c b) ^ 2 + ∑ r : Fin 4, (c r) ^ 2) ∧
    rWeighted q4Mat 1 y 0 {2, 3} hcard23_4 =
      (1 / 2 : ℝ) * (1000 * ((c 2) ^ 2 + (c 3) ^ 2) + ∑ r : Fin 4, (c r) ^ 2) := by
  intro hB η c y
  obtain ⟨hi, hj⟩ := blockIdx_pair_of_eq hB hab hBeq
  have hstep : dSel4 x0_4 B = η • (basisVec (0 : Fin 2) - basisVec 1) := by
    rw [dSel4_def, hi, hj]
  have hlift : blockLiftVec B.1 hB (dSel4 x0_4 B) = η • basisVec a - η • basisVec b := by
    rw [hstep, blockLiftVec_pair_step, hi, hj]
  have hcoord : ∀ r : Fin 4, y.ofLp r = c r := fun r ↦ by
    dsimp [y]
    rw [blockStep_def, PiLp.add_apply, hlift, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      basisVec_apply, basisVec_apply, smul_eq_mul, smul_eq_mul]
    simp only [c]; split_ifs <;> ring
  have hny : ‖y‖ ^ 2 = ∑ r : Fin 4, (c r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [hcoord]
  have hnx0 : ‖x0_4‖ ^ 2 = 200 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; norm_num [x0_4_apply]
  refine ⟨by rw [f4Obj_def, q4Mat_def, quadForm_diagonal_eq]; simp_rw [hcoord], ?_, ?_, ?_, ?_⟩
  · rw [rWeighted_def, blockStep_sub_self dSel4 x0_4 B, quadForm_blockProjMatrix,
      blockRestrVec_blockLiftVec, quadForm_blockSubmatrix, one_mul, norm_sq_blockLiftVec, hlift,
      sub_eq_add_neg, ← neg_smul, q4Mat_def, quadForm_diag_pair_vec diag4Vec hab.ne, hstep,
      norm_sq_pair_step]
    ring
  · rw [rWeighted_def, sub_zero, q4Mat_def, quadForm_blockProjMatrix_diag_pair diag4Vec 1 B.1 hB
      hab.ne hBeq, hnx0, one_mul]
  · rw [rWeighted_def, sub_zero, q4Mat_def, quadForm_blockProjMatrix_diag_pair diag4Vec 1 B.1 hB
      hab.ne hBeq, hny, one_mul, hcoord a, hcoord b]
  · rw [rWeighted_def, sub_zero, q4Mat_def, quadForm_blockProjMatrix_diag_pair diag4Vec 1 {2, 3}
      hcard23_4 (by decide : (2 : Fin 4) ≠ 3) rfl, hny, one_mul, hcoord 2, hcoord 3]
    norm_num [diag4Vec_def]; ring

private lemma part1_eval :
    let x1 := fun B ↦ blockStep dSel4 x0_4 B
    (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      (rWeighted q4Mat 1 (x1 B) x0_4 B.1 (mem_workingSets_iff.1 B.2) - f4Obj (x1 B)) =
      -(475 / 6 : ℝ) + 401600 / (6 * 1003 ^ 2) ∧
    (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      rWeighted q4Mat 1 x0_4 0 B.1 (mem_workingSets_iff.1 B.2) = 150 ∧
    rWeighted q4Mat 1 x0_4 0 {2, 3} hcard23_4 = 100 ∧
    (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      (rWeighted q4Mat 1 (x1 B) 0 B.1 (mem_workingSets_iff.1 B.2) + f4Obj (x1 B)) =
      1275 / 6 - 133800 / 1003 ^ 2 ∧
    (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      (rWeighted q4Mat 1 (x1 B) 0 {2, 3} hcard23_4 + f4Obj (x1 B)) =
      175 - 400 / (3 * 1003) + 200300 / (3 * 1003 ^ 2) := by
  intro x1
  have hc42 : Nat.choose 4 2 = 6 := by decide
  let p (a b : Fin 4) (hab : a < b) :=
    step4_eval_pair ⟨{a, b}, mem_workingSets_iff.2 (Finset.card_pair hab.ne)⟩ hab rfl
  have h01 := p 0 1 (by decide)
  have h02 := p 0 2 (by decide)
  have h03 := p 0 3 (by decide)
  have h12 := p 1 2 (by decide)
  have h13 := p 1 3 (by decide)
  have h23 := p 2 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [workingSets_4_2_sum, hc42, h01.2.1, h01.1, h02.2.1, h02.1, h03.2.1, h03.1, h12.2.1,
      h12.1, h13.2.1, h13.1, h23.2.1, h23.1]
    simp only [Fin.sum_univ_four]
    norm_num [diag4Vec_def, x0_4_apply]
  · rw [workingSets_4_2_sum, hc42, h01.2.2.1, h02.2.2.1, h03.2.2.1, h12.2.2.1, h13.2.2.1,
      h23.2.2.1]
    norm_num [diag4Vec_def, x0_4_apply]
  · rw [rWeighted_def, sub_zero, q4Mat_def, quadForm_blockProjMatrix_diag_pair diag4Vec 1 {2, 3}
      hcard23_4 (by decide : (2 : Fin 4) ≠ 3) rfl, one_mul, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four]
    norm_num [diag4Vec_def, x0_4_apply]
  · rw [workingSets_4_2_sum, hc42, h01.2.2.2.1, h01.1, h02.2.2.2.1, h02.1, h03.2.2.2.1, h03.1,
      h12.2.2.2.1, h12.1, h13.2.2.2.1, h13.1, h23.2.2.2.1, h23.1]
    simp only [Fin.sum_univ_four]
    norm_num [diag4Vec_def, x0_4_apply]
  · rw [workingSets_4_2_sum, hc42, h01.2.2.2.2, h01.1, h02.2.2.2.2, h02.1, h03.2.2.2.2, h03.1,
      h12.2.2.2.2, h12.1, h13.2.2.2.2, h13.1, h23.2.2.2.2, h23.1]
    simp only [Fin.sum_univ_four]
    norm_num [diag4Vec_def, x0_4_apply]

/-- Concrete refutation of `\label{lemma:boundedterm}` (`arxiv.tex` L1792–1794): for `B0 = {0,
1}`, realized transition `x1 = x0_4 + U_{B0} (step4 B0 hB0)` and `w = x0_4`, `50 > 20.9...`. -/
theorem not_lemma_boundedterm :
    let B0 : Finset (Fin 4) := {0, 1}
    have hB0 : B0.card = 2 := by decide
    let x1 := x0_4 + blockLiftVec B0 hB0 (step4 B0 hB0)
    let w := x0_4
    let x1B := fun B ↦ blockStep dSel4 x0_4 B
    ((2 : ℝ) / 4) * ⟪w - x1, gradient f4Obj x0_4⟫_ℝ = 50 ∧
    ((2 : ℝ) / 4) * f4Obj w + (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      (rWeighted q4Mat 1 (x1B B) x0_4 B.1 (mem_workingSets_iff.1 B.2) - f4Obj (x1B B)) +
      (1 - (2 : ℝ) / 4) * f4Obj x0_4 = 125 / 6 + 401600 / (6 * 1003 ^ 2) ∧
    ((2 : ℝ) / 4) * f4Obj w + (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      (rWeighted q4Mat 1 (x1B B) x0_4 B.1 (mem_workingSets_iff.1 B.2) - f4Obj (x1B B)) +
      (1 - (2 : ℝ) / 4) * f4Obj x0_4 < ((2 : ℝ) / 4) * ⟪w - x1, gradient f4Obj x0_4⟫_ℝ := by
  intro B0 hB0 x1 w x1B
  obtain ⟨hi, hj⟩ := blockIdx_pair_of_eq hB0 (by decide : (0 : Fin 4) < 1) rfl
  have hlhs : ((2 : ℝ) / 4) * ⟪w - x1, gradient f4Obj x0_4⟫_ℝ = 50 := by
    have hstep : step4 B0 hB0 = (-5 : ℝ) • (basisVec (0 : Fin 2) - basisVec 1) := by
      rw [step4_def, dSel4_def, hi, hj]; norm_num [diag4Vec_def, x0_4_apply]
    have hwx : w - x1 = (5 : ℝ) • basisVec 0 - (5 : ℝ) • basisVec 1 := by
      dsimp [w, x1]; rw [hstep, blockLiftVec_pair_step, hi, hj]; module
    have hgrad : gradient f4Obj x0_4 = (10 : ℝ) • basisVec 0 - (10 : ℝ) • basisVec 1 := by
      rw [show f4Obj = fun z ↦ (1 / 2 : ℝ) * quadForm (Matrix.diagonal diag4Vec) z from
          funext fun z ↦ by rw [f4Obj_def, q4Mat_def],
        gradient_diagQuad]
      ext r; fin_cases r <;> simp [diag4Vec_def, x0_4_apply]
    rw [hwx, hgrad]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      basisVec_inner, basisVec_apply]
    norm_num
  obtain ⟨hsum_bt, _, _, _, _⟩ := part1_eval
  have hrhs : ((2 : ℝ) / 4) * f4Obj w + (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      (rWeighted q4Mat 1 (x1B B) x0_4 B.1 (mem_workingSets_iff.1 B.2) - f4Obj (x1B B)) +
      (1 - (2 : ℝ) / 4) * f4Obj x0_4 = 125 / 6 + 401600 / (6 * 1003 ^ 2) := by
    rw [hsum_bt, show f4Obj w = 100 from f4Obj_x0]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Quantified disproof of `\label{lemma:boundedterm}` retaining all standing and local
hypotheses (`1 < k`, `k ≤ n`, `0 < θ`, `IsStructuredProblem`, `HasGlobalLipGrad`, convex `Ω`,
and global BCD-g / BCD-l-`k` minimizer `dSel`). -/
theorem not_lemma_boundedterm_forall :
    ¬ ∀ {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
        (g u : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
        (x0 w : EuclideanSpace ℝ (Fin n))
        (sgSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (dSel : EuclideanSpace ℝ (Fin n) → {B : Finset (Fin n) // B ∈ workingSets n k} →
          EuclideanSpace ℝ (Fin k)),
        1 < k → k ≤ n → 0 < θ → IsStructuredProblem f hCoord g u Q → HasGlobalLipGrad f Q →
        Convex ℝ (feasibleSet u) → x0 ∈ feasibleSet u → sepFun hCoord x0 ≠ ⊤ →
        w ∈ feasibleSet u → sepFun hCoord w ≠ ⊤ →
        (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ → sgSel x ∈ concaveSuperdiff g x) →
        (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
          ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
            (∀ d : EuclideanSpace ℝ (Fin k),
              x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) d) ∧
            (∀ d : EuclideanSpace ℝ (Fin k),
              x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) d)) →
        ∀ B0 : {B : Finset (Fin n) // B ∈ workingSets n k},
          ∀ sh ∈ sepSubdiff hCoord (blockStep dSel x0 B0),
            ((k : ℝ) / n) * ⟪w - blockStep dSel x0 B0, gradient f x0 + sh⟫_ℝ ≤
              ((k : ℝ) / n) * f w + (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
                (rWeighted Q θ (blockStep dSel x0 B) x0 B.1 (mem_workingSets_iff.1 B.2) -
                  f (blockStep dSel x0 B) - (sepFun hCoord (blockStep dSel x0 B)).toReal) +
                (1 - (k : ℝ) / n) * (f x0 + (sepFun hCoord x0).toReal) +
                ((k : ℝ) / n) * (sepFun hCoord w).toReal := by
  intro h
  obtain ⟨hp, hl, hc, _, _, _, _, _, hx0, hm⟩ := setup4_valid
  have hb := h 2 f4Obj (fun _ _ ↦ 0) 0 (linearSumConstraint 0) q4Mat 1 x0_4 x0_4 (fun _ ↦ 0)
    dSel4 (by norm_num) (by norm_num) zero_lt_one hp hl hc hx0 (by rw [sepFun_def]; simp) hx0
    (by rw [sepFun_def]; simp) (fun _ _ _ ↦ mem_concaveSuperdiff_iff.2 fun _ ↦ by simp)
    (fun x hx _ B ↦ hm x hx B) ⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩ 0 (by
      rw [sepSubdiff_def, TauCeti.mem_subdifferential_iff]
      exact ⟨sepFun_ne_bot hp.h_ne_bot _, by rw [sepFun_def]; simp,
        fun _ ↦ by rw [sepFun_def, sepFun_def]; simp⟩)
  simp only [show ∀ z : EuclideanSpace ℝ (Fin 4),
      (sepFun (fun (_ : Fin 4) (_ : ℝ) ↦ (0 : EReal)) z).toReal = 0 from
        fun _ ↦ by rw [sepFun_def]; simp,
    sub_zero, add_zero, mul_zero, blockStep_def] at hb
  obtain ⟨_, _, hlt⟩ := not_lemma_boundedterm
  simp only [blockStep_def, step4_def] at hlt
  linarith

private lemma obj4_toReal (z : EuclideanSpace ℝ (Fin 4)) :
    (objectiveFun f4Obj (fun _ _ ↦ 0) 0 z).toReal = f4Obj z := by
  rw [objectiveFun_def, sepFun_def]; simp

/-- Concrete refutation of `\label{theo:dec:x:f}` (i) (`arxiv.tex` L666) on the `n = 4, k = 2`
setup (`g = 0, ρ = 0, ε = 1, β₁ = β₂ = γ = 1`). -/
theorem not_theo_dec_x_f_one :
    let x1B := fun B ↦ blockStep dSel4 x0_4 B
    let q0 := (objectiveFun f4Obj (fun _ _ ↦ 0) 0 x0_4).toReal -
      (objectiveFun f4Obj (fun _ _ ↦ 0) 0 0).toReal
    let q1Exp := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      ((objectiveFun f4Obj (fun _ _ ↦ 0) 0 (x1B B)).toReal -
        (objectiveFun f4Obj (fun _ _ ↦ 0) 0 0).toReal)
    let r0Exp := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      rWeighted q4Mat 1 x0_4 0 B.1 (mem_workingSets_iff.1 B.2)
    have h23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    let r0Real := rWeighted q4Mat 1 x0_4 0 {2, 3} h23
    let r1Exp := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      rWeighted q4Mat 1 (x1B B) 0 B.1 (mem_workingSets_iff.1 B.2)
    let r1Real := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      rWeighted q4Mat 1 (x1B B) 0 {2, 3} h23
    let beta1 : ℝ := 1 - 0 / ((2 : ℝ) / 4 * blockSpectralMin q4Mat 2 + 1)
    let beta2 : ℝ := 1 - 0 / ((2 : ℝ) / 4 * blockSpectralMax q4Mat 2 + 1) * (1 - (2 : ℝ) / 4)
    let gamma : ℝ := 1 + 2 * 0 / 1
    beta1 = 1 ∧ 0 < beta1 ∧
    beta2 * r0Exp + (gamma - (2 : ℝ) / 4) * q0 + 2 * ((2 : ℝ) / 4) * 1 <
      beta1 * r1Exp + gamma * q1Exp ∧
    beta2 * r0Real + (gamma - (2 : ℝ) / 4) * q0 + 2 * ((2 : ℝ) / 4) * 1 <
      beta1 * r1Exp + gamma * q1Exp ∧
    beta2 * r0Real + (gamma - (2 : ℝ) / 4) * q0 + 2 * ((2 : ℝ) / 4) * 1 <
      beta1 * r1Real + gamma * q1Exp := by
  intro x1B q0 q1Exp r0Exp h23 r0Real r1Exp r1Real beta1 beta2 gamma
  obtain ⟨_, hr0, hr0_real, hr1q, hr23q⟩ := part1_eval
  have hq0 : q0 = 100 := by
    dsimp [q0]; rw [obj4_toReal, obj4_toReal, f4Obj_x0, f4Obj_def, quadForm_zero_vec]; norm_num
  have hs1 : r1Exp + q1Exp = 1275 / 6 - 133800 / 1003 ^ 2 := by
    dsimp [r1Exp, q1Exp]
    simp_rw [obj4_toReal, f4Obj_def, quadForm_zero_vec, mul_zero, sub_zero, ← mul_add,
      ← Finset.sum_add_distrib]
    exact hr1q
  have hs2 : r1Real + q1Exp = 175 - 400 / (3 * 1003) + 200300 / (3 * 1003 ^ 2) := by
    dsimp [r1Real, q1Exp]
    simp_rw [obj4_toReal, f4Obj_def, quadForm_zero_vec, mul_zero, sub_zero, ← mul_add,
      ← Finset.sum_add_distrib]
    exact hr23q
  dsimp only [r0Exp, r0Real]
  rw [show beta1 = 1 by dsimp [beta1]; ring, show beta2 = 1 by dsimp [beta2]; ring,
    show gamma = 1 by dsimp [gamma]; ring]
  exact ⟨rfl, zero_lt_one, by rw [one_mul, one_mul, one_mul, hs1, hr0, hq0]; norm_num,
    by rw [one_mul, one_mul, one_mul, hs1, hr0_real, hq0]; norm_num,
    by rw [one_mul, one_mul, one_mul, hs2, hr0_real, hq0]; norm_num⟩

/-- Concrete refutation of `\label{theo:dec:x:f2}` (i) (`arxiv.tex` L680) on the `n = 4, k = 2`
setup (`g = 0, ρ = 0, ε = 1`). -/
theorem not_theo_dec_x_f2_one :
    let x1B := fun B ↦ blockStep dSel4 x0_4 B
    let q0 := (objectiveFun f4Obj (fun _ _ ↦ 0) 0 x0_4).toReal -
      (objectiveFun f4Obj (fun _ _ ↦ 0) 0 0).toReal
    let q1Exp := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      ((objectiveFun f4Obj (fun _ _ ↦ 0) 0 (x1B B)).toReal -
        (objectiveFun f4Obj (fun _ _ ↦ 0) 0 0).toReal)
    let r0Exp := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      rWeighted q4Mat 1 x0_4 0 B.1 (mem_workingSets_iff.1 B.2)
    have h23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    let r0Real := rWeighted q4Mat 1 x0_4 0 {2, 3} h23
    let r1Exp := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      rWeighted q4Mat 1 (x1B B) 0 B.1 (mem_workingSets_iff.1 B.2)
    let r1Real := (Nat.choose 4 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 4 2).attach,
      rWeighted q4Mat 1 (x1B B) 0 {2, 3} h23
    let c1 : ℝ := (2 : ℝ) / 4 * blockSpectralMin q4Mat 2 + 1
    (1 + ((2 : ℝ) / 4) * 0 / c1) * r0Exp + (1 - (2 : ℝ) / 4) * q0 + ((2 : ℝ) / 4) * 1 <
      r1Exp + q1Exp ∧
    (1 + ((2 : ℝ) / 4) * 0 / c1) * r0Real + (1 - (2 : ℝ) / 4) * q0 + ((2 : ℝ) / 4) * 1 <
      r1Exp + q1Exp ∧
    (1 + ((2 : ℝ) / 4) * 0 / c1) * r0Real + (1 - (2 : ℝ) / 4) * q0 + ((2 : ℝ) / 4) * 1 <
      r1Real + q1Exp := by
  intro x1B q0 q1Exp r0Exp h23 r0Real r1Exp r1Real c1
  obtain ⟨_, _, h1, h2, h3⟩ := not_theo_dec_x_f_one
  dsimp only at h1 h2 h3
  simp only [mul_zero, zero_div, add_zero, one_mul] at h1 h2 h3 ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Quantified disproof of `\label{theo:dec:x:f}` (i) retaining all standing and local hypotheses
(`1 < k`, convex `Ω`, `IsStructuredProblem`, `HasGlobalLipGrad`, `IsGloballyRhoEpsBounded`,
`0 < β₁`, `IsCWSPoint`, and global BCD-g minimizer `dSel`). -/
theorem not_theo_dec_x_f_one_forall :
    ¬ ∀ {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
        (g u : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
        (C : ℝ≥0) (ε : ℝ) (x0 xddot : EuclideanSpace ℝ (Fin n))
        (dSel : EuclideanSpace ℝ (Fin n) → {B : Finset (Fin n) // B ∈ workingSets n k} →
          EuclideanSpace ℝ (Fin k)),
        1 < k → k ≤ n → 0 < θ → 0 < ε → IsStructuredProblem f hCoord g u Q →
        HasGlobalLipGrad f Q → Convex ℝ (feasibleSet u) → LipschitzWith C g →
        let ρ : ℝ := 2 * (C : ℝ) ^ 2 / ε
        IsGloballyRhoEpsBounded g ρ ε →
        let c1 : ℝ := ((k : ℝ) / n) * blockSpectralMin Q k + θ
        let c2 : ℝ := ((k : ℝ) / n) * blockSpectralMax Q k + θ
        let beta1 : ℝ := 1 - ρ / c1
        let beta2 : ℝ := 1 - ρ / c2 * (1 - (k : ℝ) / n)
        let gamma : ℝ := 1 + (k : ℝ) * ρ / θ
        0 < beta1 → IsCWSPoint f hCoord g u Q θ k xddot →
        x0 ∈ feasibleSet u → sepFun hCoord x0 ≠ ⊤ →
        (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
          ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
            ∀ d : EuclideanSpace ℝ (Fin k),
              x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) d) →
        beta1 * ((Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
            rWeighted Q θ (blockStep dSel x0 B) xddot B.1 (mem_workingSets_iff.1 B.2)) +
          gamma * ((Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
            ((objectiveFun f hCoord g (blockStep dSel x0 B)).toReal -
              (objectiveFun f hCoord g xddot).toReal)) ≤
          beta2 * ((Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
              rWeighted Q θ x0 xddot B.1 (mem_workingSets_iff.1 B.2)) +
            (gamma - (k : ℝ) / n) *
              ((objectiveFun f hCoord g x0).toReal - (objectiveFun f hCoord g xddot).toReal) +
            2 * ((k : ℝ) / n) * ε := by
  intro h
  obtain ⟨hp, hl, hc, hbd, hcws, _, _, _, hx0, hm⟩ := setup4_valid
  have hspec := h 2 f4Obj (fun _ _ ↦ 0) 0 (linearSumConstraint 0) q4Mat 1 0 1 x0_4 0 dSel4
    (by norm_num) (by norm_num) zero_lt_one zero_lt_one hp hl hc (LipschitzWith.const 0)
    (by simpa using hbd) (by norm_num) hcws hx0 (by rw [sepFun_def]; simp)
    (fun x hx _ B ↦ ⟨(hm x hx B).1, (hm x hx B).2.1⟩)
  obtain ⟨_, _, hlt, _, _⟩ := not_theo_dec_x_f_one
  dsimp only at hspec hlt
  norm_num at hspec hlt
  linarith

/-- Quantified disproof of `\label{theo:dec:x:f2}` (i) retaining all standing and local hypotheses
(`1 < k`, convex `Ω`, `IsStructuredProblem`, `HasGlobalLipGrad`, `IsGloballyRhoEpsBounded`,
`0 < β₁`, `IsCriticalPoint`, and global BCD-l-`k` minimizer `dSel`). -/
theorem not_theo_dec_x_f2_one_forall :
    ¬ ∀ {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hCoord : Fin n → ℝ → EReal)
        (g u : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
        (C : ℝ≥0) (ε : ℝ) (x0 xbreve : EuclideanSpace ℝ (Fin n))
        (sgSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (dSel : EuclideanSpace ℝ (Fin n) → {B : Finset (Fin n) // B ∈ workingSets n k} →
          EuclideanSpace ℝ (Fin k)),
        1 < k → k ≤ n → 0 < θ → 0 < ε → IsStructuredProblem f hCoord g u Q →
        HasGlobalLipGrad f Q → Convex ℝ (feasibleSet u) → LipschitzWith C g →
        let ρ : ℝ := 2 * (C : ℝ) ^ 2 / ε
        IsGloballyRhoEpsBounded g ρ ε →
        let c1 : ℝ := ((k : ℝ) / n) * blockSpectralMin Q k + θ
        0 < 1 - ρ / c1 → IsCriticalPoint f hCoord g u xbreve →
        x0 ∈ feasibleSet u → sepFun hCoord x0 ≠ ⊤ →
        (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ → sgSel x ∈ concaveSuperdiff g x) →
        (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
          ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
            ∀ d : EuclideanSpace ℝ (Fin k),
              x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
              surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
                surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) d) →
        (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
            rWeighted Q θ (blockStep dSel x0 B) xbreve B.1 (mem_workingSets_iff.1 B.2) +
          (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach,
            ((objectiveFun f hCoord g (blockStep dSel x0 B)).toReal -
              (objectiveFun f hCoord g xbreve).toReal) ≤
          (1 + ((k : ℝ) / n) * ρ / c1) * ((Nat.choose n k : ℝ)⁻¹ *
            ∑ B ∈ (workingSets n k).attach,
              rWeighted Q θ x0 xbreve B.1 (mem_workingSets_iff.1 B.2)) +
            (1 - (k : ℝ) / n) *
              ((objectiveFun f hCoord g x0).toReal - (objectiveFun f hCoord g xbreve).toReal) +
            ((k : ℝ) / n) * ε := by
  intro h
  obtain ⟨hp, hl, hc, hbd, _, hcrit, _, _, hx0, hm⟩ := setup4_valid
  have hspec := h 2 f4Obj (fun _ _ ↦ 0) 0 (linearSumConstraint 0) q4Mat 1 0 1 x0_4 0
    (fun _ ↦ 0) dSel4 (by norm_num) (by norm_num) zero_lt_one zero_lt_one hp hl hc
    (LipschitzWith.const 0) (by simpa using hbd) (by norm_num) hcrit hx0
    (by rw [sepFun_def]; simp) (fun _ _ _ ↦ mem_concaveSuperdiff_iff.2 fun _ ↦ by simp)
    (fun x hx _ B ↦ ⟨(hm x hx B).1, (hm x hx B).2.2⟩)
  obtain ⟨hlt, _, _⟩ := not_theo_dec_x_f2_one
  dsimp only at hspec hlt
  norm_num at hspec hlt
  linarith

end BoundedTermAndPartOneCounterexamples

end Papers.arxiv_2412_05918
