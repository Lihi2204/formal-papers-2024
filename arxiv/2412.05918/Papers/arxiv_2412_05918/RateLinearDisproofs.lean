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
public import Papers.arxiv_2412_05918.RateBoundedTermDisproofs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear-Rate and Complexity Counterexamples (`arXiv:2412.05918v2`, Section 6 part 2)

This module formalizes standard-Lean-axioms disproofs of `\label{theo:dec:x:f}` (ii)–(iii) and
`\label{theo:dec:x:f2}` (ii)–(iii) from Section 6 and Appendix B of Yuan–Yuan–Sun
(`arXiv:2412.05918v2`, L669–687, L1906–2049), retaining all Section 1–2 standing and local
hypotheses (`1 < k`, convex `Ω`, `IsStructuredProblem`, `HasGlobalLipGrad`,
`IsGloballyRhoEpsBounded`, `0 < β₁`, the Luo–Tseng error bound for all `ς` on the block
residual, `IsCWSPoint`, `IsCriticalPoint`, and global BCD-g / BCD-l-`k` minimizers).

## Main declarations

* Counterexample setup and selectors: `f3`, `g3`, `x0_3`, `xddot_3`, `sgSel3`, `gradDiff3`,
  `dSel3N`, `dSel3M`, `residual3M`, `residual3N`.
* Joint assumption & Luo–Tseng verification: `setup3_valid`, `luo_tseng_verified`,
  `literal_k1_residual_zero`, `bcdgSubproblemMin`, `bcdlkSubproblemMin`.
* Concrete and quantified disproofs: `not_theo_dec_x_f_two`, `not_theo_dec_x_f_three`,
  `not_theo_dec_x_f2_two`, `not_theo_dec_x_f2_three`, `not_theo_dec_x_f_two_forall`,
  `not_theo_dec_x_f_three_forall`, `not_theo_dec_x_f2_two_forall`,
  `not_theo_dec_x_f2_three_forall`.

## Source correspondence

* Section 6 (`\label{lemma:luo}`, L658–660): `luo_tseng_verified`, `literal_k1_residual_zero`.
* Section 6 (`\label{theo:dec:x:f}` (ii)–(iii), L669–672, L1906–1946): `not_theo_dec_x_f_two`,
  `not_theo_dec_x_f_three`, `not_theo_dec_x_f_two_forall`, `not_theo_dec_x_f_three_forall`.
* Section 6 (`\label{theo:dec:x:f2}` (ii)–(iii), L683–687, L2006–2049): `not_theo_dec_x_f2_two`,
  `not_theo_dec_x_f2_three`, `not_theo_dec_x_f2_two_forall`, `not_theo_dec_x_f2_three_forall`.

## Formalization Notes

All four asymptotic rate and iteration-complexity claims (`\label{theo:dec:x:f}` (ii)–(iii) and
`\label{theo:dec:x:f2}` (ii)–(iii)) fail for `n = 3, k = 2`, `θ = 200`, `ε = 1/4`, `C = 4`,
`ρ = 128`, `β₁ = 55/151 > 0`, with verified Luo–Tseng error bound (`δ = 1212`, `ϖ = 1/10000`)
for every `ς : ℝ`, starting from the stationary feasible point `x^0 = (3/4, -3/4, 0)` whose
suboptimality `q^0 = 14/3` remains constant along every trajectory. In addition, the literal `k = 1`
definition of `\label{lemma:luo}` makes every feasible step vanish (`literal_k1_residual_zero`)
under `u(x) = xᵀ 1_n - c`.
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

end Helpers

section PartTwoThreeCounterexamples

/-- Smooth convex quadratic objective `f3(x) = ‖x‖^2 + x₀ - (3/2) x₂` on `ℝ^3`. -/
noncomputable def f3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ ^ 2 + x.ofLp 0 - (3 / 2 : ℝ) * x.ofLp 2

/-- Definitional unfolding of `f3`. -/
theorem f3_def (x : EuclideanSpace ℝ (Fin 3)) :
    f3 x = ‖x‖ ^ 2 + x.ofLp 0 - (3 / 2 : ℝ) * x.ofLp 2 := by rw [f3]

/-- Nonsmooth concave Lipschitz penalty `g3(x) = -4 |x₀|` on `ℝ^3` (`C = 4`, `ε = 1/4`,
`ρ = 128`). -/
noncomputable def g3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := -4 * |x.ofLp 0|

/-- Definitional unfolding of `g3`. -/
theorem g3_def (x : EuclideanSpace ℝ (Fin 3)) : g3 x = -4 * |x.ofLp 0| := by rw [g3]

/-- Stationary feasible initial point `x0_3 = (3/4, -3/4, 0)` with `F(x0_3) = -9/8`. -/
noncomputable def x0_3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 4, -(3 / 4 : ℝ), 0]

/-- Definitional unfolding of `x0_3`. -/
theorem x0_3_def : x0_3 = WithLp.toLp 2 ![3 / 4, -(3 / 4 : ℝ), 0] := by rw [x0_3]

/-- Global minimizer `xddot_3 = (-23/12, 7/12, 4/3)` with `F(xddot_3) = -139/24`. -/
noncomputable def xddot_3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(23 / 12 : ℝ), 7 / 12, 4 / 3]

/-- Definitional unfolding of `xddot_3`. -/
theorem xddot_3_def : xddot_3 = WithLp.toLp 2 ![-(23 / 12 : ℝ), 7 / 12, 4 / 3] := by rw [xddot_3]

/-- Concave supergradient selector `sgSel3 x ∈ ∂g3(x)`. -/
noncomputable def sgSel3 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (if 0 ≤ x.ofLp 0 then (-4 : ℝ) else 4) • basisVec 0

/-- Definitional unfolding of `sgSel3`. -/
theorem sgSel3_def (x : EuclideanSpace ℝ (Fin 3)) :
    sgSel3 x = (if 0 ≤ x.ofLp 0 then (-4 : ℝ) else 4) • basisVec 0 := by rw [sgSel3]

/-- Pairwise gradient difference `(∇ f3(x))_{B₀} - (∇ f3(x))_{B₁}` for `B ∈ workingSets 3 2`. -/
noncomputable def gradDiff3 (x : EuclideanSpace ℝ (Fin 3))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) : ℝ :=
  let hB := mem_workingSets_iff.1 B.2
  let i := blockIdx B.1 hB 0
  let j := blockIdx B.1 hB 1
  (2 * x.ofLp i + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) i) -
    (2 * x.ofLp j + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) j)

/-- Definitional unfolding of `gradDiff3`. -/
theorem gradDiff3_def (x : EuclideanSpace ℝ (Fin 3))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) :
    gradDiff3 x B =
      let hB := mem_workingSets_iff.1 B.2
      let i := blockIdx B.1 hB 0
      let j := blockIdx B.1 hB 1
      (2 * x.ofLp i + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) i) -
        (2 * x.ofLp j + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) j) := by
  rw [gradDiff3]

/-- Exact feasible BCD-l-`2` minimizer selector for `(f3, g3)` at `θ = 200`, `Q = 2 I`. -/
noncomputable def dSel3N (x : EuclideanSpace ℝ (Fin 3))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) : EuclideanSpace ℝ (Fin 2) :=
  let hB := mem_workingSets_iff.1 B.2
  let sg0 : ℝ := if blockIdx B.1 hB 0 = 0 then (if 0 ≤ x.ofLp 0 then -4 else 4) else 0
  (-(gradDiff3 x B + sg0) / 404) • (basisVec (0 : Fin 2) - basisVec (1 : Fin 2))

/-- Definitional unfolding of `dSel3N`. -/
theorem dSel3N_def (x : EuclideanSpace ℝ (Fin 3))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) :
    dSel3N x B =
      let hB := mem_workingSets_iff.1 B.2
      let sg0 : ℝ := if blockIdx B.1 hB 0 = 0 then (if 0 ≤ x.ofLp 0 then -4 else 4) else 0
      (-(gradDiff3 x B + sg0) / 404) • (basisVec (0 : Fin 2) - basisVec (1 : Fin 2)) := by
  rw [dSel3N]

/-- Exact feasible BCD-g minimizer selector for `(f3, g3)` at `θ = 200`, `Q = 2 I`. -/
noncomputable def dSel3M (x : EuclideanSpace ℝ (Fin 3))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) : EuclideanSpace ℝ (Fin 2) :=
  let hB := mem_workingSets_iff.1 B.2
  let b := gradDiff3 x B
  if blockIdx B.1 hB 0 = 0 then
    let ηp := max (-x.ofLp 0) (-(b - 4) / 404)
    let ηm := min (-x.ofLp 0) (-(b + 4) / 404)
    let φ (t : ℝ) := b * t + 202 * t ^ 2 - 4 * |x.ofLp 0 + t|
    (if φ ηp ≤ φ ηm then ηp else ηm) • (basisVec (0 : Fin 2) - basisVec (1 : Fin 2))
  else (-b / 404) • (basisVec (0 : Fin 2) - basisVec (1 : Fin 2))

/-- Definitional unfolding of `dSel3M`. -/
theorem dSel3M_def (x : EuclideanSpace ℝ (Fin 3))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) :
    dSel3M x B =
      let hB := mem_workingSets_iff.1 B.2
      let b := gradDiff3 x B
      if blockIdx B.1 hB 0 = 0 then
        let ηp := max (-x.ofLp 0) (-(b - 4) / 404)
        let ηm := min (-x.ofLp 0) (-(b + 4) / 404)
        let φ (t : ℝ) := b * t + 202 * t ^ 2 - 4 * |x.ofLp 0 + t|
        (if φ ηp ≤ φ ηm then ηp else ηm) • (basisVec (0 : Fin 2) - basisVec (1 : Fin 2))
      else (-b / 404) • (basisVec (0 : Fin 2) - basisVec (1 : Fin 2)) := by
  rw [dSel3M]

/-- Averaged BCD-g step-norm residual `residual3M x` over `workingSets 3 2`. -/
noncomputable def residual3M (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Nat.choose 3 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 3 2).attach, ‖dSel3M x B‖

/-- Definitional unfolding of `residual3M`. -/
theorem residual3M_def (x : EuclideanSpace ℝ (Fin 3)) :
    residual3M x =
      (Nat.choose 3 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 3 2).attach, ‖dSel3M x B‖ := by
  rw [residual3M]

/-- Averaged BCD-l-`2` step-norm residual `residual3N x` over `workingSets 3 2`. -/
noncomputable def residual3N (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Nat.choose 3 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 3 2).attach, ‖dSel3N x B‖

/-- Definitional unfolding of `residual3N`. -/
theorem residual3N_def (x : EuclideanSpace ℝ (Fin 3)) :
    residual3N x =
      (Nat.choose 3 2 : ℝ)⁻¹ * ∑ B ∈ (workingSets 3 2).attach, ‖dSel3N x B‖ := by
  rw [residual3N]

private lemma q3_eq_diag : ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
    Matrix.diagonal (fun _ : Fin 3 ↦ (2 : ℝ)) := by
  ext a b; by_cases hab : a = b <;> simp [hab]

private lemma f3_eq_diagQuadLin :
    f3 = fun z : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * quadForm (Matrix.diagonal (fun _ : Fin 3 ↦ (2 : ℝ))) z +
        ⟪WithLp.toLp 2 ![1, 0, -(3 / 2 : ℝ)], z⟫_ℝ := by
  funext z
  rw [f3_def, quadForm_diagonal_eq, EuclideanSpace.real_norm_sq_eq]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private lemma gradient_f3 (x : EuclideanSpace ℝ (Fin 3)) :
    gradient f3 x =
      WithLp.toLp 2 (fun i : Fin 3 ↦ 2 * x.ofLp i + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) i) := by
  rw [f3_eq_diagQuadLin, gradient_diagQuadLin]; ext i; simp

private lemma g3_concave : ConcaveOn ℝ Set.univ g3 :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    have h := abs_add_le (a * x.ofLp 0) (b * y.ofLp 0)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    simp only [g3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith⟩

private lemma g3_lip : LipschitzWith 4 g3 := lipschitzWith_iff_dist_le_mul.2 fun x y ↦ by
  rw [Real.dist_eq, g3_def, g3_def,
    show -4 * |x.ofLp 0| - -4 * |y.ofLp 0| = 4 * (|y.ofLp 0| - |x.ofLp 0|) by ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), abs_sub_comm]
  refine mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) (by positivity)
  rw [dist_eq_norm, ← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  nlinarith [sq_nonneg (x.ofLp 1 - y.ofLp 1), sq_nonneg (x.ofLp 2 - y.ofLp 2)]

private lemma sgSel3_mem (x : EuclideanSpace ℝ (Fin 3)) : sgSel3 x ∈ concaveSuperdiff g3 x := by
  rw [mem_concaveSuperdiff_iff]
  intro y
  rw [sgSel3_def, g3_def, g3_def, real_inner_smul_left, basisVec_inner]
  simp only [PiLp.sub_apply]
  split_ifs with hx
  exacts [by linarith [le_abs_self (y.ofLp 0), abs_of_nonneg hx],
    by linarith [neg_le_abs (y.ofLp 0), abs_of_neg (not_le.1 hx)]]

private lemma workingSets_3_2_sum (φ : {B : Finset (Fin 3) // B ∈ workingSets 3 2} → ℝ) :
    ∑ B ∈ (workingSets 3 2).attach, φ B =
      φ ⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩ +
      φ ⟨{0, 2}, mem_workingSets_iff.2 (by decide)⟩ +
      φ ⟨{1, 2}, mem_workingSets_iff.2 (by decide)⟩ := by
  have h : (workingSets 3 2).attach =
      {⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩,
       ⟨{0, 2}, mem_workingSets_iff.2 (by decide)⟩,
       ⟨{1, 2}, mem_workingSets_iff.2 (by decide)⟩} := by
    ext ⟨B, hB⟩
    simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq]
    simpa [show workingSets 3 2 = {{0, 1}, {0, 2}, {1, 2}} by rw [workingSets_def]; decide] using hB
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

private lemma f3_add_g3_quad_formula (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ feasibleSet (linearSumConstraint 0)) :
    let u := x.ofLp 1 - x.ofLp 2 + 3 / 4
    (0 ≤ x.ofLp 0 →
      f3 x + g3 x = -(9 / 8 : ℝ) + (3 / 2 : ℝ) * (x.ofLp 0 - 3 / 4) ^ 2 + (1 / 2 : ℝ) * u ^ 2) ∧
    (x.ofLp 0 ≤ 0 →
      f3 x + g3 x =
        -(139 / 24 : ℝ) + (3 / 2 : ℝ) * (x.ofLp 0 + 23 / 12) ^ 2 + (1 / 2 : ℝ) * u ^ 2) ∧
    ‖x - x0_3‖ ^ 2 = (3 / 2 : ℝ) * (x.ofLp 0 - 3 / 4) ^ 2 + (1 / 2 : ℝ) * u ^ 2 ∧
    ‖x - xddot_3‖ ^ 2 = (3 / 2 : ℝ) * (x.ofLp 0 + 23 / 12) ^ 2 + (1 / 2 : ℝ) * u ^ 2 := by
  have hx2 : x.ofLp 2 = -(x.ofLp 0 + x.ofLp 1) := by
    have hxsum : x.ofLp 0 + x.ofLp 1 + x.ofLp 2 = 0 := by
      simpa [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_three, add_assoc] using hx
    linarith
  have hn : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  refine ⟨fun hx0 ↦ by rw [f3_def, g3_def, hn, abs_of_nonneg hx0, hx2]; ring,
    fun hx0 ↦ by rw [f3_def, g3_def, hn, abs_of_nonpos hx0, hx2]; ring,
    by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [x0_3_def, hx2]; ring,
    by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [xddot_3_def, hx2]; ring⟩

private lemma surrogate_eval_3 (x : EuclideanSpace ℝ (Fin 3))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) (d : EuclideanSpace ℝ (Fin 2))
    (hd0 : d.ofLp 0 + d.ofLp 1 = 0) :
    let hB := mem_workingSets_iff.1 B.2
    let i := blockIdx B.1 hB 0
    let b := gradDiff3 x B
    let η := d.ofLp 0
    surrogateM f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x B.1 hB d =
      ((f3 x + b * η + 202 * η ^ 2 - 4 * |x.ofLp 0 + (if i = 0 then η else 0)| : ℝ) : EReal) ∧
    surrogateN f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x (sgSel3 x) B.1 hB d =
      ((f3 x + g3 x +
        (b + (if i = 0 then (if 0 ≤ x.ofLp 0 then (-4 : ℝ) else 4) else 0)) * η +
        202 * η ^ 2 : ℝ) : EReal) := by
  intro hB i b η
  set j := blockIdx B.1 hB 1
  have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (by
    dsimp only [j]; rw [blockIdx_def]
    exact (B.1.orderEmbOfFin hB).strictMono (by decide : (0 : Fin 2) < 1)))
  have hlift := blockLiftVec_pair_step B.1 hB η
  have hd_eq := fin2_of_sum_zero d hd0
  have hinner : ⟪blockLiftVec B.1 hB d, gradient f3 x⟫_ℝ = b * η := by
    rw [hd_eq, hlift, gradient_f3, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      basisVec_inner, basisVec_inner]
    simp only [b, gradDiff3_def]; ring
  have hquad : quadForm ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (blockLiftVec B.1 hB d) =
      4 * η ^ 2 := by
    rw [hd_eq, hlift, sub_eq_add_neg, ← neg_smul, q3_eq_diag,
      quadForm_diag_pair_vec _ ((blockIdx_injective B.1 hB).ne (by decide))]
    ring
  have hg_at : g3 (x + blockLiftVec B.1 hB d) = -4 * |x.ofLp 0 + (if i = 0 then η else 0)| := by
    rw [g3_def, PiLp.add_apply, hd_eq, hlift, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      basisVec_apply, basisVec_apply, smul_eq_mul, smul_eq_mul]
    change -4 * |x.ofLp 0 + (η * (if 0 = i then 1 else 0) - η * (if 0 = j then 1 else 0))| = _
    by_cases hi0 : i = 0 <;> [simp [hi0, hj0.symm]; simp [hi0, Ne.symm hi0, hj0.symm]]
  have hsg_in : ⟪blockLiftVec B.1 hB d, sgSel3 x⟫_ℝ =
      (if i = 0 then (if 0 ≤ x.ofLp 0 then (-4 : ℝ) else 4) else 0) * η := by
    rw [hd_eq, hlift, sgSel3_def, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, basisVec_inner, basisVec_inner, basisVec_apply, basisVec_apply]
    change (if 0 ≤ x.ofLp 0 then (-4 : ℝ) else 4) *
      ((η * if i = 0 then 1 else 0) - η * if j = 0 then 1 else 0) = _
    by_cases hi0 : i = 0 <;> simp [hi0, hj0]
  have hnorm : ‖d‖ ^ 2 = 2 * η ^ 2 := by rw [hd_eq, norm_sq_pair_step]
  refine ⟨by
      rw [surrogateM_def, surrogateS_def, quadForm_blockSubmatrix, hinner, hquad, sepFun_def,
        hg_at, hnorm]
      simp only [Finset.sum_const_zero, add_zero, ← EReal.coe_add]
      congr 1; ring,
    by
      rw [surrogateN_def, surrogateS_def, quadForm_blockSubmatrix, hinner, hquad, sepFun_def,
        surrogateG_def, hsg_in, hnorm]
      simp only [Finset.sum_const_zero, add_zero, ← EReal.coe_add]
      congr 1; ring⟩

private lemma dSel3M_phi_min (x0 b : ℝ) :
    let ηp := max (-x0) (-(b - 4) / 404)
    let ηm := min (-x0) (-(b + 4) / 404)
    let φ (t : ℝ) := b * t + 202 * t ^ 2 - 4 * |x0 + t|
    ∀ t : ℝ, φ (if φ ηp ≤ φ ηm then ηp else ηm) ≤ φ t := by
  intro ηp ηm φ t
  have hp : ∀ s : ℝ, 0 ≤ x0 + s → φ ηp ≤ φ s := fun s hs ↦ by
    have hdiff : φ s - φ ηp = 202 * (s - ηp) ^ 2 + (s - ηp) * (404 * ηp + b - 4) := by
      dsimp [φ]
      rw [abs_of_nonneg hs, abs_of_nonneg (by linarith [le_max_left (-x0) (-(b - 4) / 404)])]
      ring
    have hlin : 0 ≤ (s - ηp) * (404 * ηp + b - 4) := by
      rcases le_total (-(b - 4) / 404) (-x0) with h | h
      · have he : ηp = -x0 := max_eq_left h
        exact mul_nonneg (by rw [he]; linarith) (by rw [he]; linarith)
      · rw [show 404 * ηp + b - 4 = 0 by dsimp [ηp]; rw [max_eq_right h]; ring, mul_zero]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 202) (sq_nonneg (s - ηp))]
  have hm : ∀ s : ℝ, x0 + s ≤ 0 → φ ηm ≤ φ s := fun s hs ↦ by
    have hdiff : φ s - φ ηm = 202 * (s - ηm) ^ 2 + (s - ηm) * (404 * ηm + b + 4) := by
      dsimp [φ]
      rw [abs_of_nonpos hs, abs_of_nonpos (by linarith [min_le_left (-x0) (-(b + 4) / 404)])]
      ring
    have hlin : 0 ≤ (s - ηm) * (404 * ηm + b + 4) := by
      rcases le_total (-x0) (-(b + 4) / 404) with h | h
      · have he : ηm = -x0 := min_eq_left h
        exact mul_nonneg_of_nonpos_of_nonpos (by rw [he]; linarith) (by rw [he]; linarith)
      · rw [show 404 * ηm + b + 4 = 0 by dsimp [ηm]; rw [min_eq_right h]; ring, mul_zero]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 202) (sq_nonneg (s - ηm))]
  split_ifs with hle <;> rcases le_total 0 (x0 + t) with ht | ht
  exacts [hp t ht, hle.trans (hm t ht), le_of_lt ((not_le.1 hle).trans_le (hp t ht)), hm t ht]

private lemma dSel3_min (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ feasibleSet (linearSumConstraint 0))
    (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) :
    let hB := mem_workingSets_iff.1 B.2
    x + blockLiftVec B.1 hB (dSel3M x B) ∈ feasibleSet (linearSumConstraint 0) ∧
    (∀ d : EuclideanSpace ℝ (Fin 2),
      x + blockLiftVec B.1 hB d ∈ feasibleSet (linearSumConstraint 0) →
        surrogateM f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x B.1 hB (dSel3M x B) ≤
          surrogateM f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x B.1 hB d) ∧
    x + blockLiftVec B.1 hB (dSel3N x B) ∈ feasibleSet (linearSumConstraint 0) ∧
    (∀ d : EuclideanSpace ℝ (Fin 2),
      x + blockLiftVec B.1 hB d ∈ feasibleSet (linearSumConstraint 0) →
        surrogateN f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x (sgSel3 x) B.1 hB (dSel3N x B) ≤
          surrogateN f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x (sgSel3 x) B.1 hB d) := by
  intro hB
  set i := blockIdx B.1 hB 0
  set b := gradDiff3 x B
  have hsM : (dSel3M x B).ofLp 0 + (dSel3M x B).ofLp 1 = 0 := by
    rw [dSel3M_def]; dsimp only
    split_ifs <;> (rw [pair_step_ofLp_zero, pair_step_ofLp_one]; ring)
  have hsN : (dSel3N x B).ofLp 0 + (dSel3N x B).ofLp 1 = 0 := by
    rw [dSel3N_def, pair_step_ofLp_zero, pair_step_ofLp_one]; ring
  refine ⟨(feasible_blockLiftVec_fin2_iff B.1 hB hx _).2 hsM, fun d hd ↦ ?_,
    (feasible_blockLiftVec_fin2_iff B.1 hB hx _).2 hsN, fun d hd ↦ ?_⟩
  · rw [(surrogate_eval_3 x B (dSel3M x B) hsM).1,
      (surrogate_eval_3 x B d ((feasible_blockLiftVec_fin2_iff B.1 hB hx d).1 hd)).1,
      EReal.coe_le_coe_iff]
    change f3 x + b * (dSel3M x B).ofLp 0 + 202 * (dSel3M x B).ofLp 0 ^ 2 -
        4 * |x.ofLp 0 + if i = 0 then (dSel3M x B).ofLp 0 else 0| ≤
      f3 x + b * d.ofLp 0 + 202 * d.ofLp 0 ^ 2 -
        4 * |x.ofLp 0 + if i = 0 then d.ofLp 0 else 0|
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
      have h0 : (dSel3M x B).ofLp 0 =
          (let ηp := max (-x.ofLp 0) (-(b - 4) / 404)
           let ηm := min (-x.ofLp 0) (-(b + 4) / 404)
           let φ := fun t : ℝ ↦ b * t + 202 * t ^ 2 - 4 * |x.ofLp 0 + t|
           if φ ηp ≤ φ ηm then ηp else ηm) := by
        rw [dSel3M_def]; dsimp only
        rw [ite_eq_left_iff.2 fun h ↦ absurd hi0 h, pair_step_ofLp_zero]
      rw [h0]
      linarith [dSel3M_phi_min (x.ofLp 0) b (d.ofLp 0)]
    · simp only [hi0, ↓reduceIte, add_zero]
      have h0 : (dSel3M x B).ofLp 0 = -b / 404 := by
        rw [dSel3M_def]; dsimp only
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hi0, pair_step_ofLp_zero]
      rw [h0]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 202) (sq_nonneg (d.ofLp 0 + b / 404)),
        show 202 * (d.ofLp 0 + b / 404) ^ 2 =
          (b * d.ofLp 0 + 202 * d.ofLp 0 ^ 2) - (b * (-b / 404) + 202 * (-b / 404) ^ 2) by ring]
  · rw [(surrogate_eval_3 x B (dSel3N x B) hsN).2,
      (surrogate_eval_3 x B d ((feasible_blockLiftVec_fin2_iff B.1 hB hx d).1 hd)).2,
      EReal.coe_le_coe_iff]
    set sg0 : ℝ := if i = 0 then (if 0 ≤ x.ofLp 0 then -4 else 4) else 0
    change f3 x + g3 x + (b + sg0) * (dSel3N x B).ofLp 0 + 202 * (dSel3N x B).ofLp 0 ^ 2 ≤
      f3 x + g3 x + (b + sg0) * d.ofLp 0 + 202 * d.ofLp 0 ^ 2
    rw [show (dSel3N x B).ofLp 0 = -(b + sg0) / 404 by rw [dSel3N_def, pair_step_ofLp_zero]]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 202)
        (sq_nonneg (d.ofLp 0 + (b + sg0) / 404)),
      show 202 * (d.ofLp 0 + (b + sg0) / 404) ^ 2 =
        ((b + sg0) * d.ofLp 0 + 202 * d.ofLp 0 ^ 2) -
          ((b + sg0) * (-(b + sg0) / 404) + 202 * (-(b + sg0) / 404) ^ 2) by ring]

private lemma dSel3_at_x0_zero (B : {B : Finset (Fin 3) // B ∈ workingSets 3 2}) :
    dSel3M x0_3 B = 0 ∧ dSel3N x0_3 B = 0 := by
  have hB := mem_workingSets_iff.1 B.2
  have hlt : blockIdx B.1 hB 0 < blockIdx B.1 hB 1 := by
    rw [blockIdx_def]; exact (B.1.orderEmbOfFin hB).strictMono (by decide)
  have ⟨hx0, hx1, hx2⟩ : x0_3.ofLp 0 = 3 / 4 ∧ x0_3.ofLp 1 = -(3 / 4 : ℝ) ∧ x0_3.ofLp 2 = 0 := by
    simp [x0_3_def]
  have hcase : (blockIdx B.1 hB 0 = 0 ∧ (blockIdx B.1 hB 1 = 1 ∨ blockIdx B.1 hB 1 = 2)) ∨
      (blockIdx B.1 hB 0 = 1 ∧ blockIdx B.1 hB 1 = 2) := by
    revert hlt; generalize blockIdx B.1 hB 0 = a; generalize blockIdx B.1 hB 1 = b
    intro hlt; fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]
  rcases hcase with ⟨hi0, hj12⟩ | ⟨hi1, hj2⟩
  · have hb : (2 * x0_3.ofLp 0 + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) 0) -
        (2 * x0_3.ofLp (blockIdx B.1 hB 1) +
          (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) (blockIdx B.1 hB 1)) = 4 := by
      rcases hj12 with hj | hj <;> rw [hj] <;> [rw [hx0, hx1]; rw [hx0, hx2]] <;> norm_num
    rw [dSel3M_def, dSel3N_def, gradDiff3_def]
    simp only [hi0, hb, ↓reduceIte, show (0 : ℝ) ≤ x0_3.ofLp 0 by rw [hx0]; norm_num,
      show max (-x0_3.ofLp 0) (-(4 - 4) / 404) = 0 by rw [hx0]; norm_num,
      show min (-x0_3.ofLp 0) (-(4 + 4) / 404) = -(3 / 4 : ℝ) by rw [hx0]; norm_num]
    simp [hx0]; norm_num
  · rw [dSel3M_def, dSel3N_def, gradDiff3_def]
    simp only [hi1, hj2,
      show (2 * x0_3.ofLp 1 + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) 1) -
        (2 * x0_3.ofLp 2 + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) 2) = 0 by
        rw [hx1, hx2]; norm_num]
    simp

/-- Verification of all standing and local assumptions on the `n = 3, k = 2` setup (`θ = 200`,
`ε = 1/4`, `C = 4`, `ρ = 128`, `Q = 2 I`). -/
theorem setup3_valid :
    IsStructuredProblem f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1) ∧
    HasGlobalLipGrad f3 ((2 : ℝ) • 1) ∧
    Convex ℝ (feasibleSet (linearSumConstraint (n := 3) 0)) ∧
    LipschitzWith 4 g3 ∧ IsGloballyRhoEpsBounded g3 128 (1 / 4) ∧
    blockSpectralMin ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 = 2 ∧
    blockSpectralMax ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 = 2 ∧
    x0_3 ∈ feasibleSet (linearSumConstraint 0) ∧
    xddot_3 ∈ feasibleSet (linearSumConstraint 0) ∧
    IsCWSPoint f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1) 200 2 x0_3 ∧
    IsCriticalPoint f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) x0_3 ∧
    IsCWSPoint f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1) 200 2 xddot_3 ∧
    IsCriticalPoint f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) xddot_3 ∧
    (∀ x, sgSel3 x ∈ concaveSuperdiff g3 x) ∧
    (∀ x ∈ feasibleSet (linearSumConstraint (n := 3) 0),
      ∀ B : {B : Finset (Fin 3) // B ∈ workingSets 3 2},
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel3M x B) ∈
          feasibleSet (linearSumConstraint 0) ∧
        (∀ d : EuclideanSpace ℝ (Fin 2),
          x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈
            feasibleSet (linearSumConstraint 0) →
          surrogateM f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x B.1 (mem_workingSets_iff.1 B.2)
            (dSel3M x B) ≤
          surrogateM f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x B.1 (mem_workingSets_iff.1 B.2) d) ∧
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel3N x B) ∈
          feasibleSet (linearSumConstraint 0) ∧
        (∀ d : EuclideanSpace ℝ (Fin 2),
          x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈
            feasibleSet (linearSumConstraint 0) →
          surrogateN f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x (sgSel3 x) B.1
            (mem_workingSets_iff.1 B.2) (dSel3N x B) ≤
          surrogateN f3 (fun _ _ ↦ 0) g3 ((2 : ℝ) • 1) 200 x (sgSel3 x) B.1
            (mem_workingSets_iff.1 B.2) d)) ∧
    (∀ B, dSel3M x0_3 B = 0) ∧ (∀ B, dSel3N x0_3 B = 0) ∧
    (objectiveFun f3 (fun _ _ ↦ 0) g3 x0_3).toReal -
      (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal = 14 / 3 := by
  have hprob : IsStructuredProblem f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1) := by
    rw [f3_eq_diagQuadLin, q3_eq_diag]
    exact isStructuredProblem_diagQuadLin _ (fun _ ↦ by norm_num) _ g3 _ g3_concave
  have hB01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hx0_feas : x0_3 ∈ feasibleSet (linearSumConstraint 0) := by
    rw [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_three]; simp [x0_3_def]
  have hxdd_feas : xddot_3 ∈ feasibleSet (linearSumConstraint 0) := by
    rw [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_three]; simp [xddot_3_def]; norm_num
  have hf_x0 : f3 x0_3 + g3 x0_3 = -(9 / 8 : ℝ) := by
    rw [(f3_add_g3_quad_formula x0_3 hx0_feas).1 (by simp [x0_3_def]; norm_num)]
    simp [x0_3_def]
  have hf_xdd : f3 xddot_3 + g3 xddot_3 = -(139 / 24 : ℝ) := by
    rw [(f3_add_g3_quad_formula xddot_3 hxdd_feas).2.1 (by simp [xddot_3_def]; norm_num)]
    simp [xddot_3_def]; norm_num
  have hcrit_of : ∀ z ∈ feasibleSet (linearSumConstraint (n := 3) 0), ∀ c : ℝ,
      gradient f3 z + 0 + sgSel3 z + c • onesVec 3 = 0 →
        IsCriticalPoint f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) z := fun z hz c hsum ↦ by
    rw [isCriticalPoint_def]
    refine ⟨hz, by rw [sepFun_def]; simp, hprob.h_ne_bot, 0, ?_, sgSel3 z, sgSel3_mem _,
      c • onesVec 3, mem_innerLimitingNormalCone_linearSumConstraint hz, hsum⟩
    rw [sepSubdiff_def, TauCeti.mem_subdifferential_iff]
    exact ⟨sepFun_ne_bot hprob.h_ne_bot z, by rw [sepFun_def]; simp,
      fun _ ↦ by rw [sepFun_def, sepFun_def]; simp⟩
  have hlip : HasGlobalLipGrad f3 ((2 : ℝ) • 1) := by
    rw [f3_eq_diagQuadLin, q3_eq_diag]; exact hasGlobalLipGrad_diagQuadLin _ _
  refine ⟨hprob, hlip, convex_feasibleSet_linearSumConstraint 0, g3_lip, ?_, ?_, ?_, hx0_feas,
    hxdd_feas, ?_, hcrit_of x0_3 hx0_feas (3 / 2) ?_, isCWSPoint_of_isMinOn hprob.f_lip
    (by norm_num) hxdd_feas (by rw [sepFun_def]; simp) fun y hy ↦ ?_,
    hcrit_of xddot_3 hxdd_feas (-(7 / 6)) ?_, sgSel3_mem, dSel3_min,
    fun B ↦ (dSel3_at_x0_zero B).1, fun B ↦ (dSel3_at_x0_zero B).2, ?_⟩
  · have h := isGloballyRhoEpsBounded_of_lipschitzWith g3_lip (by positivity : (0 : ℝ) < 1 / 4)
    rwa [show (2 : ℝ) * ((4 : ℝ≥0) : ℝ) ^ 2 / (1 / 4) = 128 by norm_num] at h
  · rw [q3_eq_diag]
    exact diag_blockSpectralMin_eq (by norm_num) {0, 1} hB01
      (fun _ ↦ by norm_num) ⟨0, by norm_num⟩ fun _ ↦ ⟨0, by norm_num⟩
  · rw [q3_eq_diag]
    exact diag_blockSpectralMax_eq (by norm_num)
      (fun _ ↦ by norm_num) {0, 1} hB01 ⟨0, by norm_num⟩
  · rw [isCWSPoint_def]; refine ⟨hx0_feas, by rw [sepFun_def]; simp, fun B hB d hd ↦ ?_⟩
    rw [← (dSel3_at_x0_zero ⟨B, mem_workingSets_iff.2 hB⟩).1]
    exact (dSel3_min x0_3 hx0_feas ⟨B, mem_workingSets_iff.2 hB⟩).2.1 d hd
  · ext r; rw [gradient_f3, sgSel3_def]
    simp only [show (0 : ℝ) ≤ x0_3.ofLp 0 by simp [x0_3_def]; norm_num, ↓reduceIte,
      PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply, onesVec_apply]
    fin_cases r <;> simp [x0_3_def] <;> norm_num
  · rw [objectiveFun_def, objectiveFun_def, sepFun_def, sepFun_def]
    simp only [Finset.sum_const_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, hf_xdd]
    rcases le_total 0 (y.ofLp 0) with hy0 | hy0
    · linarith [(f3_add_g3_quad_formula y hy).1 hy0, sq_nonneg (y.ofLp 0 - 3 / 4),
        sq_nonneg (y.ofLp 1 - y.ofLp 2 + 3 / 4)]
    · linarith [(f3_add_g3_quad_formula y hy).2.1 hy0, sq_nonneg (y.ofLp 0 + 23 / 12),
        sq_nonneg (y.ofLp 1 - y.ofLp 2 + 3 / 4)]
  · ext r; rw [gradient_f3, sgSel3_def]
    simp only [show ¬ (0 : ℝ) ≤ xddot_3.ofLp 0 by simp [xddot_3_def], ↓reduceIte,
      PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply, onesVec_apply]
    fin_cases r <;> simp [xddot_3_def] <;> norm_num
  · simp only [objectiveFun_def, sepFun_def, Finset.sum_const_zero, add_zero, ← EReal.coe_add,
      EReal.toReal_coe, hf_x0, hf_xdd]
    norm_num

private lemma pair_step_abs_le_norm (η : ℝ) :
    |η| ≤ ‖η • (basisVec (0 : Fin 2) - basisVec 1)‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_pair_step]
  nlinarith [sq_nonneg η]

private lemma norm_dSel3_bounds (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ feasibleSet (linearSumConstraint 0)) :
    let u := x.ofLp 1 - x.ofLp 2 + 3 / 4
    let b01 := 3 * x.ofLp 0 + 7 / 4 - u
    let η01M := (dSel3M x ⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩).ofLp 0
    let η01N := (dSel3N x ⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩).ofLp 0
    |u| ≤ 606 * residual3M x ∧ |η01M| ≤ 3 * residual3M x ∧
    |u| ≤ 606 * residual3N x ∧ |η01N| ≤ 3 * residual3N x ∧
    (∀ t : ℝ, b01 * η01M + 202 * η01M ^ 2 - 4 * |x.ofLp 0 + η01M| ≤
      b01 * t + 202 * t ^ 2 - 4 * |x.ofLp 0 + t|) ∧
    η01N = -(b01 + (if 0 ≤ x.ofLp 0 then (-4 : ℝ) else 4)) / 404 := by
  intro u b01 η01M η01N
  have hxsum : x.ofLp 0 + x.ofLp 1 + x.ofLp 2 = 0 := by
    simpa [mem_feasibleSet_linearSumConstraint_iff, Fin.sum_univ_three, add_assoc] using hx
  let B01 : {B : Finset (Fin 3) // B ∈ workingSets 3 2} :=
    ⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩
  let B02 : {B : Finset (Fin 3) // B ∈ workingSets 3 2} :=
    ⟨{0, 2}, mem_workingSets_iff.2 (by decide)⟩
  let B12 : {B : Finset (Fin 3) // B ∈ workingSets 3 2} :=
    ⟨{1, 2}, mem_workingSets_iff.2 (by decide)⟩
  obtain ⟨hi01, hj01⟩ := blockIdx_pair_of_eq (mem_workingSets_iff.1 B01.2)
    (by decide : (0 : Fin 3) < 1) rfl
  obtain ⟨hi12, hj12⟩ := blockIdx_pair_of_eq (mem_workingSets_iff.1 B12.2)
    (by decide : (1 : Fin 3) < 2) rfl
  have hb01 : (2 * x.ofLp 0 + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) 0) -
      (2 * x.ofLp 1 + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) 1) = b01 := by
    dsimp only [b01, u]; simp; linarith
  have hb12 : (2 * x.ofLp 1 + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) 1) -
      (2 * x.ofLp 2 + (![1, 0, -(3 / 2 : ℝ)] : Fin 3 → ℝ) 2) = 2 * u := by
    simp only [u]; norm_num; ring
  have hM01 : |η01M| ≤ ‖dSel3M x B01‖ := by
    dsimp [η01M, B01]; rw [dSel3M_def]; dsimp only; rw [hi01]
    simp only [↓reduceIte, pair_step_ofLp_zero]; exact pair_step_abs_le_norm _
  have hN01 : |η01N| ≤ ‖dSel3N x B01‖ := by
    dsimp [η01N, B01]; rw [dSel3N_def, pair_step_ofLp_zero]; exact pair_step_abs_le_norm _
  have hu_step := pair_step_abs_le_norm (-u / 202)
  rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 202)] at hu_step
  have huM : |u| ≤ 202 * ‖dSel3M x B12‖ := by
    rw [show dSel3M x B12 = (-u / 202) • (basisVec (0 : Fin 2) - basisVec 1) by
      rw [dSel3M_def, gradDiff3_def]
      simp only [hi12, hj12, hb12, (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte]
      ring_nf]
    linarith
  have huN : |u| ≤ 202 * ‖dSel3N x B12‖ := by
    rw [show dSel3N x B12 = (-u / 202) • (basisVec (0 : Fin 2) - basisVec 1) by
      rw [dSel3N_def, gradDiff3_def]
      simp only [hi12, hj12, hb12, (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte]
      ring_nf]
    linarith
  have hRM : residual3M x = (1 / 3 : ℝ) * (‖dSel3M x B01‖ + ‖dSel3M x B02‖ + ‖dSel3M x B12‖) := by
    rw [residual3M_def, show (Nat.choose 3 2 : ℝ) = 3 by norm_num, workingSets_3_2_sum]; ring
  have hRN : residual3N x = (1 / 3 : ℝ) * (‖dSel3N x B01‖ + ‖dSel3N x B02‖ + ‖dSel3N x B12‖) := by
    rw [residual3N_def, show (Nat.choose 3 2 : ℝ) = 3 by norm_num, workingSets_3_2_sum]; ring
  refine ⟨by linarith [norm_nonneg (dSel3M x B01), norm_nonneg (dSel3M x B02)],
    by linarith [norm_nonneg (dSel3M x B02), norm_nonneg (dSel3M x B12)],
    by linarith [norm_nonneg (dSel3N x B01), norm_nonneg (dSel3N x B02)],
    by linarith [norm_nonneg (dSel3N x B02), norm_nonneg (dSel3N x B12)], fun t ↦ ?_,
    by dsimp [η01N, B01]; rw [dSel3N_def, gradDiff3_def]; dsimp only; rw [hi01, hj01, hb01]; simp⟩
  have hη01M : η01M =
      (let ηp := max (-x.ofLp 0) (-(b01 - 4) / 404)
       let ηm := min (-x.ofLp 0) (-(b01 + 4) / 404)
       let φ := fun s : ℝ ↦ b01 * s + 202 * s ^ 2 - 4 * |x.ofLp 0 + s|
       if φ ηp ≤ φ ηm then ηp else ηm) := by
    have hg01 : gradDiff3 x B01 = b01 := by
      rw [gradDiff3_def]; dsimp only; rw [hi01, hj01, hb01]
    have hηeq : η01M = (dSel3M x B01).ofLp 0 := rfl
    rw [hηeq, dSel3M_def]; dsimp only
    rw [ite_eq_left_iff.2 fun h ↦ absurd hi01 h, pair_step_ofLp_zero]
    simp_rw [hg01]
  rw [hη01M]
  exact dSel3M_phi_min (x.ofLp 0) b01 t

private lemma infDist_le_1212_of_eq {x : EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {xstar : EuclideanSpace ℝ (Fin 3)} (hxstar : xstar ∈ S)
    {c u η R : ℝ} (hnorm : ‖x - xstar‖ ^ 2 = (3 / 2 : ℝ) * c ^ 2 + (1 / 2 : ℝ) * u ^ 2)
    (hlin : 3 * c = u - 404 * η) (hu : |u| ≤ 606 * R) (hη : |η| ≤ 3 * R) (hR : 0 ≤ R) :
    Metric.infDist x S ≤ 1212 * R := by
  have hc : |c| ≤ 606 * R := by
    have h2 := abs_add_le u (-(404 * η))
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 404), ← hlin,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h2
    linarith
  have hsq : ‖x - xstar‖ ^ 2 ≤ (1212 * R) ^ 2 := by
    rw [hnorm]
    nlinarith [sq_abs c, sq_abs u, mul_self_le_mul_self (abs_nonneg c) hc,
      mul_self_le_mul_self (abs_nonneg u) hu]
  exact (Metric.infDist_le_dist_of_mem hxstar).trans
    (by rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]; exact hsq)

private lemma luo_sign_eq {x0 u η σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * (x0 + η))
    (hφ : ∀ t : ℝ, (3 * x0 + 7 / 4 - u) * η + 202 * η ^ 2 - 4 * |x0 + η| ≤
      (3 * x0 + 7 / 4 - u) * t + 202 * t ^ 2 - 4 * |x0 + t|) :
    3 * (x0 + (if σ = 1 then -(3 / 4 : ℝ) else 23 / 12)) = u - 404 * η := by
  set b := 3 * x0 + 7 / 4 - u
  set r := 404 * η + (b - 4 * σ)
  set s := min (1 / 404 : ℝ) (σ * (x0 + η) / (|r| + 1))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hpos (by positivity))
  have ht_pos : 0 < σ * (x0 + (η - s * r)) := by
    have hsr : s * |r| ≤ σ * (x0 + η) * (|r| / (|r| + 1)) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg r)).trans_eq (by ring)
    have hσr : σ * r ≤ |r| := by
      rcases hσ with rfl | rfl <;> [simpa using le_abs_self r; simpa using neg_le_abs r]
    have hsr2 : σ * (s * r) ≤ s * |r| :=
      (show σ * (s * r) = s * (σ * r) by ring) ▸ mul_le_mul_of_nonneg_left hσr hs_pos.le
    have hlt2 := mul_lt_mul_of_pos_left
      ((div_lt_one (by positivity)).2 (by linarith) : |r| / (|r| + 1) < 1) hpos
    linarith [show σ * (x0 + (η - s * r)) = σ * (x0 + η) - σ * (s * r) by ring]
  have habs : ∀ t : ℝ, 0 < σ * (x0 + t) → |x0 + t| = σ * (x0 + t) := fun t ht ↦ by
    rcases hσ with rfl | rfl <;> [rw [one_mul, abs_of_pos (by linarith)];
      (rw [abs_of_neg (by linarith)]; ring)]
  have hmin := hφ (η - s * r)
  rw [habs η hpos, habs (η - s * r) ht_pos] at hmin
  change b * η + 202 * η ^ 2 - 4 * (σ * (x0 + η)) ≤
    b * (η - s * r) + 202 * (η - s * r) ^ 2 - 4 * (σ * (x0 + (η - s * r))) at hmin
  have heq : (b * (η - s * r) + 202 * (η - s * r) ^ 2 - 4 * (σ * (x0 + (η - s * r)))) -
      (b * η + 202 * η ^ 2 - 4 * (σ * (x0 + η))) = s * (202 * s - 1) * r ^ 2 := by
    dsimp [r, b]; ring
  have hs_neg : s * (202 * s - 1) < 0 := mul_neg_of_pos_of_neg hs_pos
    (by linarith [min_le_left (1 / 404 : ℝ) (σ * (x0 + η) / (|r| + 1))])
  have hr0 : r = 0 := by
    by_contra hr
    exact absurd (by linarith : 0 ≤ s * (202 * s - 1) * r ^ 2)
      (not_le.2 (mul_neg_of_neg_of_pos hs_neg (sq_pos_of_ne_zero hr)))
  rcases hσ with rfl | rfl <;>
    [simp only [↓reduceIte]; simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]] <;>
    (dsimp [r, b] at hr0; linarith)

/-- Verification of the Luo–Tseng error bound (`\label{lemma:luo}`, `δ = 1212`, `ϖ = 1 / 10000`)
for both `residual3M` (`IsCWSPoint`) and `residual3N` (`IsCriticalPoint`). -/
theorem luo_tseng_verified :
    let Ω := feasibleSet (linearSumConstraint (n := 3) 0)
    let S_cws := {xstar | IsCWSPoint f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0)
      ((2 : ℝ) • 1) 200 2 xstar}
    let S_crit := {xstar | IsCriticalPoint f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) xstar}
    (∀ ς : ℝ, ∀ x ∈ Ω, objectiveFun f3 (fun _ _ ↦ 0) g3 x ≤ (ς : EReal) →
      residual3M x ≤ 1 / 10000 → Metric.infDist x S_cws ≤ 1212 * residual3M x) ∧
    (∀ ς : ℝ, ∀ x ∈ Ω, objectiveFun f3 (fun _ _ ↦ 0) g3 x ≤ (ς : EReal) →
      residual3N x ≤ 1 / 10000 → Metric.infDist x S_crit ≤ 1212 * residual3N x) := by
  intro Ω S_cws S_crit
  obtain ⟨_, _, _, _, _, _, _, _, _, hcws0, hcrit0, hcws1, hcrit1, _⟩ := setup3_valid
  refine ⟨fun _ x hx _ hR ↦ ?_, fun _ x hx _ hR ↦ ?_⟩
  · have hRM : 0 ≤ residual3M x := by
      rw [residual3M_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    obtain ⟨hu, hη, _, _, hφ, _⟩ := norm_dSel3_bounds x hx
    have hq := f3_add_g3_quad_formula x hx
    set u := x.ofLp 1 - x.ofLp 2 + 3 / 4
    set b := 3 * x.ofLp 0 + 7 / 4 - u
    set η := (dSel3M x ⟨{0, 1}, mem_workingSets_iff.2 (by decide)⟩).ofLp 0
    have hη_bd : |η| ≤ 3 / 10000 := by linarith
    rcases le_or_gt (1 / 1000 : ℝ) (x.ofLp 0) with hx_hi | hx_nhi
    · have hlin := luo_sign_eq (Or.inl rfl) (by linarith [(abs_le.1 hη_bd).1]) hφ
      simp only [↓reduceIte] at hlin
      exact infDist_le_1212_of_eq hcws0 hq.2.2.1 (by rwa [← sub_eq_add_neg] at hlin) hu hη hRM
    · rcases le_or_gt (x.ofLp 0) (-(1 / 1000 : ℝ)) with hx_lo | hx_mid
      · have hlin := luo_sign_eq (Or.inr rfl) (by linarith [(abs_le.1 hη_bd).2]) hφ
        simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hlin
        exact infDist_le_1212_of_eq hcws1 hq.2.2.2 hlin hu hη hRM
      · exfalso
        have hu_bd : |u| < 7 / 100 := by linarith
        have hη_abs : |x.ofLp 0 + η| ≤ 13 / 10000 := by
          have := abs_add_le (x.ofLp 0) η; linarith [abs_lt.2 ⟨hx_mid, hx_nhi⟩]
        have hbη : -6 / 10000 ≤ b * η := by
          nlinarith [show 167 / 100 ≤ b by dsimp [b]; linarith [(abs_lt.1 hu_bd).2],
            show b ≤ 2 by dsimp [b]; linarith [(abs_lt.1 hu_bd).1],
            (abs_le.1 hη_bd).1, (abs_le.1 hη_bd).2]
        have hmin70 := hφ (-(1 / 70 : ℝ))
        rw [abs_of_neg (by linarith : x.ofLp 0 + -(1 / 70 : ℝ) < 0)] at hmin70
        change b * η + 202 * η ^ 2 - 4 * |x.ofLp 0 + η| ≤ b * -(1 / 70 : ℝ) +
          202 * (-(1 / 70 : ℝ)) ^ 2 - 4 * -(x.ofLp 0 + -(1 / 70 : ℝ)) at hmin70
        linarith [(abs_le.1 hη_abs).2, sq_nonneg η,
          show 167 / 100 ≤ b by dsimp [b]; linarith [(abs_lt.1 hu_bd).2],
          show b ≤ 2 by dsimp [b]; linarith [(abs_lt.1 hu_bd).1]]
  · have hRN : 0 ≤ residual3N x := by
      rw [residual3N_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    obtain ⟨_, _, hu, hη, _, hη_eq⟩ := norm_dSel3_bounds x hx
    have hq := f3_add_g3_quad_formula x hx
    set u := x.ofLp 1 - x.ofLp 2 + 3 / 4
    set b := 3 * x.ofLp 0 + 7 / 4 - u
    by_cases hx0 : 0 ≤ x.ofLp 0 <;> simp only [hx0, ↓reduceIte] at hη_eq
    · exact infDist_le_1212_of_eq hcrit0 hq.2.2.1 (by dsimp [b] at hη_eq ⊢; linarith) hu hη hRN
    · exact infDist_le_1212_of_eq hcrit1 hq.2.2.2 (by dsimp [b] at hη_eq ⊢; linarith) hu hη hRN

/-- When `k = 1` and `u = linearSumConstraint c`, every feasible block-1 step vanishes
identically (`d = 0`). -/
theorem literal_k1_residual_zero {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ feasibleSet (linearSumConstraint c)) (B : Finset (Fin n)) (hB : B.card = 1)
    (d : EuclideanSpace ℝ (Fin 1))
    (hd : x + blockLiftVec B hB d ∈ feasibleSet (linearSumConstraint c)) : d = 0 := by
  have hx0 : ⟪x, onesVec n⟫_ℝ = c := by
    simpa [mem_feasibleSet_iff, linearSumConstraint_def, sub_eq_zero] using hx
  have hy0 : ⟪x + blockLiftVec B hB d, onesVec n⟫_ℝ = c := by
    simpa [mem_feasibleSet_iff, linearSumConstraint_def, sub_eq_zero] using hd
  have hin : ⟪blockLiftVec B hB d, onesVec n⟫_ℝ = 0 := by
    rw [inner_add_left, hx0] at hy0; linarith
  have hones : blockRestrVec B hB (onesVec n) = onesVec 1 := by
    ext i; simp [blockRestrVec_apply, onesVec_apply]
  rw [inner_blockLiftVec_left, hones, PiLp.inner_apply, Fin.sum_univ_one] at hin
  ext i; fin_cases i; simpa [onesVec_apply] using hin

private lemma const_traj_uniformExp_gap (dSel : EuclideanSpace ℝ (Fin 3) →
      {B : Finset (Fin 3) // B ∈ workingSets 3 2} → EuclideanSpace ℝ (Fin 2))
    (hd0 : ∀ B, dSel x0_3 B = 0) (t : ℕ) :
    uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin 3) // B ∈ workingSets 3 2} ↦
      (objectiveFun f3 (fun _ _ ↦ 0) g3 (trajectory (blockStep dSel) x0_3 ξ (t + 1))).toReal -
      (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal) = 14 / 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq0⟩ := setup3_valid
  have htraj : ∀ (T : ℕ) (ξ : Fin T → {B : Finset (Fin 3) // B ∈ workingSets 3 2}) (s : ℕ),
      trajectory (blockStep dSel) x0_3 ξ s = x0_3 := fun T ξ s ↦ by
    induction s with
    | zero => exact trajectory_zero _ _ _
    | succ s ih =>
      by_cases hs : s < T
      · rw [trajectory_succ_of_lt (ht := hs), ih, blockStep_def, hd0, blockLiftVec_zero, add_zero]
      · rw [trajectory_succ_of_le (ht := not_lt.1 hs), ih]
  simp_rw [htraj _ _ _, hq0, uniformExp_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Fin (t + 1) → {B : Finset (Fin 3) // B ∈ workingSets 3 2}) : ℝ) ≠
      0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨fun _ ↦ ⟨{0, 1}, mem_workingSets_iff.2
      (by decide)⟩⟩).ne'
  field_simp

private lemma exists_nat_rate_gap_ii {κ c : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hc : c ≤ 1 / 2) :
    ∃ t : ℕ, κ ^ (t + 1) * (14 / 3 : ℝ) + c < 14 / 3 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).eventually
      (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / 2)))
  have h := hN (N + 1) (Nat.le_succ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h0.le _)] at h
  exact ⟨N, by linarith⟩

private lemma one_sub_two_thirds_div (d : ℝ) (hd : 1 < d) :
    0 < 1 - (2 / 3 : ℝ) / d ∧ 1 - (2 / 3 : ℝ) / d < 1 :=
  ⟨sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith)),
    sub_lt_self _ (div_pos (by norm_num) (by linarith))⟩

private lemma g3_bounded_expr :
    IsGloballyRhoEpsBounded g3 ((2 : ℝ) * ((4 : ℝ≥0) : ℝ) ^ 2 / (1 / 4)) (1 / 4) := by
  rw [show (2 : ℝ) * ((4 : ℝ≥0) : ℝ) ^ 2 / (1 / 4) = 128 by norm_num]
  exact setup3_valid.2.2.2.2.1

/-- Concrete refutation of `\label{theo:dec:x:f}` (ii) (`arxiv.tex` L669) for every `δ > 0`. -/
theorem not_theo_dec_x_f_two (δ : ℝ) (hδ : 0 < δ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    let c1 : ℝ := (2 / 3 : ℝ) * blockSpectralMin Q 2 + 200
    let c2 : ℝ := (2 / 3 : ℝ) * blockSpectralMax Q 2 + 200
    let beta1 : ℝ := 1 - 128 / c1
    let beta2 : ℝ := 1 - 128 / c2 * (1 - (2 / 3 : ℝ))
    let gamma : ℝ := 1 + 2 * 128 / 200
    let kappa0 : ℝ := c2 * δ ^ 2 / 200
    let kappa1 : ℝ := gamma + beta2 * kappa0
    let kappaDdot : ℝ := 1 - (2 / 3 : ℝ) / kappa1
    let q0 : ℝ := (objectiveFun f3 (fun _ _ ↦ 0) g3 x0_3).toReal -
      (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal
    0 < beta1 ∧ 0 < kappaDdot ∧ kappaDdot < 1 ∧ ∃ t : ℕ,
      kappaDdot ^ (t + 1) * q0 + 2 * (1 / 4 : ℝ) <
        uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin 3) // B ∈ workingSets 3 2} ↦
          (objectiveFun f3 (fun _ _ ↦ 0) g3
            (trajectory (blockStep dSel3M) x0_3 ξ (t + 1))).toReal -
          (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal) := by
  intro Q c1 c2 beta1 beta2 gamma kappa0 kappa1 kappaDdot q0
  obtain ⟨_, _, _, _, _, hmin, hmax, _, _, _, _, _, _, _, _, hd0, _, hq0⟩ := setup3_valid
  have hc : c1 = 604 / 3 ∧ c2 = 604 / 3 := by dsimp [c1, c2]; rw [hmin, hmax]; norm_num
  obtain ⟨hklo, hkhi⟩ := one_sub_two_thirds_div kappa1 (lt_add_of_le_of_pos
    (by dsimp [gamma]; norm_num) (by dsimp [beta2, kappa0]; rw [hc.2]; positivity))
  obtain ⟨t, ht⟩ := exists_nat_rate_gap_ii hklo hkhi (by norm_num : 2 * (1 / 4 : ℝ) ≤ 1 / 2)
  exact ⟨by dsimp [beta1]; rw [hc.1]; norm_num, hklo, hkhi, t,
    by dsimp only [q0]; rw [hq0, const_traj_uniformExp_gap dSel3M hd0 t]; exact ht⟩

/-- Concrete refutation of `\label{theo:dec:x:f}` (iii) (`arxiv.tex` L671) for every `δ > 0`. -/
theorem not_theo_dec_x_f_three (δ : ℝ) (hδ : 0 < δ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    let c1 : ℝ := (2 / 3 : ℝ) * blockSpectralMin Q 2 + 200
    let c2 : ℝ := (2 / 3 : ℝ) * blockSpectralMax Q 2 + 200
    let beta1 : ℝ := 1 - 128 / c1
    let beta3 : ℝ := 1 - 8 * (4 : ℝ) ^ 2 / (c2 * 1) * (1 - (2 / 3 : ℝ))
    let gamma : ℝ := 1 + 2 * 128 / 200
    let kappa0 : ℝ := c2 * δ ^ 2 / 200
    let kappaDdot' : ℝ := 1 - (2 / 3 : ℝ) / (gamma + beta3 * kappa0)
    let q0 : ℝ := (objectiveFun f3 (fun _ _ ↦ 0) g3 x0_3).toReal -
      (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal
    0 < beta1 ∧ (0 : ℝ) < 1 ∧ 4 * (1 / 4 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 * q0 ∧
    0 < kappaDdot' ∧ kappaDdot' < 1 ∧ ∃ t : ℕ,
      Real.logb kappaDdot' (1 / (2 * q0)) ≤ (t + 1 : ℝ) ∧
      (1 : ℝ) < uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin 3) // B ∈ workingSets 3 2} ↦
        (objectiveFun f3 (fun _ _ ↦ 0) g3
          (trajectory (blockStep dSel3M) x0_3 ξ (t + 1))).toReal -
        (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal) := by
  intro Q c1 c2 beta1 beta3 gamma kappa0 kappaDdot' q0
  obtain ⟨_, _, _, _, _, hmin, hmax, _, _, _, _, _, _, _, _, hd0, _, hq0⟩ := setup3_valid
  have hc : c1 = 604 / 3 ∧ c2 = 604 / 3 := by dsimp [c1, c2]; rw [hmin, hmax]; norm_num
  obtain ⟨hklo, hkhi⟩ := one_sub_two_thirds_div (gamma + beta3 * kappa0) (lt_add_of_le_of_pos
    (by dsimp [gamma]; norm_num) (by dsimp [beta3, kappa0]; rw [hc.2]; positivity))
  obtain ⟨t, ht⟩ := exists_nat_ge (Real.logb kappaDdot' (1 / (2 * q0)))
  exact ⟨by dsimp [beta1]; rw [hc.1]; norm_num, zero_lt_one, by norm_num,
    by dsimp only [q0]; rw [hq0]; norm_num, hklo, hkhi, t,
    ht.trans (le_add_of_nonneg_right zero_le_one),
    by rw [const_traj_uniformExp_gap dSel3M hd0 t]; norm_num⟩

/-- Concrete refutation of `\label{theo:dec:x:f2}` (ii) (`arxiv.tex` L683) for every `δ > 0`. -/
theorem not_theo_dec_x_f2_two (δ : ℝ) (hδ : 0 < δ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    let c1 : ℝ := (2 / 3 : ℝ) * blockSpectralMin Q 2 + 200
    let c2 : ℝ := (2 / 3 : ℝ) * blockSpectralMax Q 2 + 200
    let kappa0 : ℝ := c2 * δ ^ 2 / 200
    let kappa2 : ℝ := kappa0 * (1 + (2 / 3 : ℝ) * 128 / c1) + 1
    let kappaBreve : ℝ := 1 - (2 / 3 : ℝ) / kappa2
    let q0 : ℝ := (objectiveFun f3 (fun _ _ ↦ 0) g3 x0_3).toReal -
      (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal
    0 < 1 - 128 / c1 ∧ 0 < kappaBreve ∧ kappaBreve < 1 ∧ ∃ t : ℕ,
      kappaBreve ^ (t + 1) * q0 + (1 / 4 : ℝ) <
        uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin 3) // B ∈ workingSets 3 2} ↦
          (objectiveFun f3 (fun _ _ ↦ 0) g3
            (trajectory (blockStep dSel3N) x0_3 ξ (t + 1))).toReal -
          (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal) := by
  intro Q c1 c2 kappa0 kappa2 kappaBreve q0
  obtain ⟨_, _, _, _, _, hmin, hmax, _, _, _, _, _, _, _, _, _, hd0, hq0⟩ := setup3_valid
  have hc : c1 = 604 / 3 ∧ c2 = 604 / 3 := by dsimp [c1, c2]; rw [hmin, hmax]; norm_num
  obtain ⟨hklo, hkhi⟩ := one_sub_two_thirds_div kappa2 (by
    dsimp [kappa2, kappa0]; rw [hc.1, hc.2]; nlinarith [sq_pos_of_pos hδ])
  obtain ⟨t, ht⟩ := exists_nat_rate_gap_ii hklo hkhi (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  exact ⟨by rw [hc.1]; norm_num, hklo, hkhi, t,
    by dsimp only [q0]; rw [hq0, const_traj_uniformExp_gap dSel3N hd0 t]; exact ht⟩

/-- Concrete refutation of `\label{theo:dec:x:f2}` (iii) (`arxiv.tex` L686) for every `δ > 0`. -/
theorem not_theo_dec_x_f2_three (δ : ℝ) (hδ : 0 < δ) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    let c1 : ℝ := (2 / 3 : ℝ) * blockSpectralMin Q 2 + 200
    let c2 : ℝ := (2 / 3 : ℝ) * blockSpectralMax Q 2 + 200
    let kappa0 : ℝ := c2 * δ ^ 2 / 200
    let kappa3' : ℝ := kappa0 * (1 + 4 * 4 * 2 / (3 * c1 * 1)) + 1
    let kappaBreve' : ℝ := 1 - (2 / 3 : ℝ) / kappa3'
    let q0 : ℝ := (objectiveFun f3 (fun _ _ ↦ 0) g3 x0_3).toReal -
      (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal
    0 < 1 - 128 / c1 ∧ (0 : ℝ) < 1 ∧ 2 * (1 / 4 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 * q0 ∧
    0 < kappaBreve' ∧ kappaBreve' < 1 ∧ ∃ t : ℕ,
      Real.logb kappaBreve' (1 / (2 * q0)) ≤ (t + 1 : ℝ) ∧
      (1 : ℝ) < uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin 3) // B ∈ workingSets 3 2} ↦
        (objectiveFun f3 (fun _ _ ↦ 0) g3
          (trajectory (blockStep dSel3N) x0_3 ξ (t + 1))).toReal -
        (objectiveFun f3 (fun _ _ ↦ 0) g3 xddot_3).toReal) := by
  intro Q c1 c2 kappa0 kappa3' kappaBreve' q0
  obtain ⟨_, _, _, _, _, hmin, hmax, _, _, _, _, _, _, _, _, _, hd0, hq0⟩ := setup3_valid
  have hc : c1 = 604 / 3 ∧ c2 = 604 / 3 := by dsimp [c1, c2]; rw [hmin, hmax]; norm_num
  obtain ⟨hklo, hkhi⟩ := one_sub_two_thirds_div kappa3' (by
    dsimp [kappa3', kappa0]; rw [hc.1, hc.2]; nlinarith [sq_pos_of_pos hδ])
  obtain ⟨t, ht⟩ := exists_nat_ge (Real.logb kappaBreve' (1 / (2 * q0)))
  exact ⟨by rw [hc.1]; norm_num, zero_lt_one, by norm_num,
    by dsimp only [q0]; rw [hq0]; norm_num, hklo, hkhi, t,
    ht.trans (le_add_of_nonneg_right zero_le_one),
    by rw [const_traj_uniformExp_gap dSel3N hd0 t]; norm_num⟩

/-- Exact BCD-g subproblem minimizer property at `(x, B)`: `x + U_B (dSel x B)` lies in
`feasibleSet u` and `dSel x B` minimizes `surrogateM` over all feasible steps. -/
def bcdgSubproblemMin {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (dSel : EuclideanSpace ℝ (Fin n) → {B : Finset (Fin n) // B ∈ workingSets n k} →
      EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
    ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
      x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
      ∀ d : EuclideanSpace ℝ (Fin k),
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
        surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
          surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) d

/-- Definitional unfolding of `bcdgSubproblemMin`. -/
theorem bcdgSubproblemMin_def {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (dSel : EuclideanSpace ℝ (Fin n) → {B : Finset (Fin n) // B ∈ workingSets n k} →
      EuclideanSpace ℝ (Fin k)) :
    bcdgSubproblemMin f hCoord g u Q θ dSel ↔
      ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
        ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
          x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
            surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
              surrogateM f hCoord g Q θ x B.1 (mem_workingSets_iff.1 B.2) d := by
  rw [bcdgSubproblemMin]

/-- Exact BCD-l-`k` subproblem minimizer property at `(x, B)`: `x + U_B (dSel x B)` lies in
`feasibleSet u` and `dSel x B` minimizes `surrogateN` over all feasible steps. -/
def bcdlkSubproblemMin {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (sgSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dSel : EuclideanSpace ℝ (Fin n) → {B : Finset (Fin n) // B ∈ workingSets n k} →
      EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
    ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
      x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
      ∀ d : EuclideanSpace ℝ (Fin k),
        x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
        surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
          surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) d

/-- Definitional unfolding of `bcdlkSubproblemMin`. -/
theorem bcdlkSubproblemMin_def {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hCoord : Fin n → ℝ → EReal) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (sgSel : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (dSel : EuclideanSpace ℝ (Fin n) → {B : Finset (Fin n) // B ∈ workingSets n k} →
      EuclideanSpace ℝ (Fin k)) :
    bcdlkSubproblemMin f hCoord g u Q θ sgSel dSel ↔
      ∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ →
        ∀ B : {B : Finset (Fin n) // B ∈ workingSets n k},
          x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ∈ feasibleSet u ∧
          ∀ d : EuclideanSpace ℝ (Fin k),
            x + blockLiftVec B.1 (mem_workingSets_iff.1 B.2) d ∈ feasibleSet u →
            surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) (dSel x B) ≤
              surrogateN f hCoord g Q θ x (sgSel x) B.1 (mem_workingSets_iff.1 B.2) d := by
  rw [bcdlkSubproblemMin]

/-- Quantified disproof of `\label{theo:dec:x:f}` (ii) retaining all standing and local hypotheses
(`1 < k`, convex `Ω`, `IsStructuredProblem`, `HasGlobalLipGrad`, `IsGloballyRhoEpsBounded`,
`0 < β₁`, Luo–Tseng error bound on the block residual for all `ς`, `IsCWSPoint`, and global BCD-g
minimizer `dSel`). -/
theorem not_theo_dec_x_f_two_forall :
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
        bcdgSubproblemMin f hCoord g u Q θ dSel →
        let res : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach, ‖dSel x B‖
        (∀ ς : ℝ, ∃ δ > 0, ∃ ϖ > 0, ∀ x ∈ feasibleSet u,
          objectiveFun f hCoord g x ≤ (ς : EReal) → res x ≤ ϖ →
            Metric.infDist x {xstar | IsCWSPoint f hCoord g u Q θ k xstar} ≤ δ * res x) →
        ∃ δ > 0,
          (∃ ϖ > 0, ∀ x ∈ feasibleSet u,
            objectiveFun f hCoord g x ≤ ((objectiveFun f hCoord g x0).toReal : EReal) →
            res x ≤ ϖ →
            Metric.infDist x {xstar | IsCWSPoint f hCoord g u Q θ k xstar} ≤ δ * res x) ∧
          ∀ t : ℕ,
            let kappa0 : ℝ := c2 * δ ^ 2 / θ
            let kappa1 : ℝ := gamma + beta2 * kappa0
            let kappaDdot : ℝ := 1 - (k : ℝ) / (n * kappa1)
            let q0 : ℝ := (objectiveFun f hCoord g x0).toReal -
              (objectiveFun f hCoord g xddot).toReal
            uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
              (objectiveFun f hCoord g
                (trajectory (blockStep dSel) x0 ξ (t + 1))).toReal -
              (objectiveFun f hCoord g xddot).toReal) ≤ kappaDdot ^ (t + 1) * q0 + 2 * ε := by
  intro h
  obtain ⟨hp, hl, hc, gl, _, hmin, _, hx0, _, _, _, hcws1, _, _, hm, _⟩ := setup3_valid
  obtain ⟨δ, hδ, _, hrate⟩ := h 2 f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1)
    200 4 (1 / 4) x0_3 xddot_3 dSel3M (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp hl hc gl g3_bounded_expr (by rw [hmin]; norm_num) hcws1 hx0 (by rw [sepFun_def]; simp)
    ((bcdgSubproblemMin_def _ _ _ _ _ _ _).2 fun x hx _ B ↦ ⟨(hm x hx B).1, (hm x hx B).2.1⟩)
    (fun ς ↦ ⟨1212, by norm_num, 1 / 10000, by norm_num, luo_tseng_verified.1 ς⟩)
  obtain ⟨_, _, _, t, hgap⟩ := not_theo_dec_x_f_two δ hδ
  have ht := hrate t
  dsimp only at ht hgap
  norm_num at ht hgap
  rw [← div_div] at ht
  linarith

/-- Quantified disproof of `\label{theo:dec:x:f}` (iii) retaining all standing and local
hypotheses (`1 < k`, convex `Ω`, `IsStructuredProblem`, `HasGlobalLipGrad`,
`IsGloballyRhoEpsBounded`, `0 < β₁`, `4 * ε ≤ σ`, Luo–Tseng error bound on the block residual
for all `ς`, `IsCWSPoint`, and global BCD-g minimizer `dSel`). -/
theorem not_theo_dec_x_f_three_forall :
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
        let gamma : ℝ := 1 + (k : ℝ) * ρ / θ
        0 < beta1 → IsCWSPoint f hCoord g u Q θ k xddot →
        x0 ∈ feasibleSet u → sepFun hCoord x0 ≠ ⊤ →
        bcdgSubproblemMin f hCoord g u Q θ dSel →
        let res : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach, ‖dSel x B‖
        (∀ ς : ℝ, ∃ δ > 0, ∃ ϖ > 0, ∀ x ∈ feasibleSet u,
          objectiveFun f hCoord g x ≤ (ς : EReal) → res x ≤ ϖ →
            Metric.infDist x {xstar | IsCWSPoint f hCoord g u Q θ k xstar} ≤ δ * res x) →
        ∃ δ > 0,
          (∃ ϖ > 0, ∀ x ∈ feasibleSet u,
            objectiveFun f hCoord g x ≤ ((objectiveFun f hCoord g x0).toReal : EReal) →
            res x ≤ ϖ →
            Metric.infDist x {xstar | IsCWSPoint f hCoord g u Q θ k xstar} ≤ δ * res x) ∧
          ∀ (σ : ℝ) (t : ℕ),
            let q0 : ℝ := (objectiveFun f hCoord g x0).toReal -
              (objectiveFun f hCoord g xddot).toReal
            let kappa0 : ℝ := c2 * δ ^ 2 / θ
            let beta3 : ℝ := 1 - 8 * (C : ℝ) ^ 2 / (c2 * σ) * (1 - (k : ℝ) / n)
            let kappaDdot' : ℝ := 1 - (k : ℝ) / (n * (gamma + beta3 * kappa0))
            0 < σ → 4 * ε ≤ σ → σ ≤ 2 * q0 →
            Real.logb kappaDdot' (σ / (2 * q0)) ≤ (t + 1 : ℝ) →
            uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
              (objectiveFun f hCoord g
                (trajectory (blockStep dSel) x0 ξ (t + 1))).toReal -
              (objectiveFun f hCoord g xddot).toReal) ≤ σ := by
  intro h
  obtain ⟨hp, hl, hc, gl, _, hmin, _, hx0, _, _, _, hcws1, _, _, hm, _⟩ := setup3_valid
  obtain ⟨δ, hδ, _, hrate⟩ := h 2 f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1)
    200 4 (1 / 4) x0_3 xddot_3 dSel3M (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp hl hc gl g3_bounded_expr (by rw [hmin]; norm_num) hcws1 hx0 (by rw [sepFun_def]; simp)
    ((bcdgSubproblemMin_def _ _ _ _ _ _ _).2 fun x hx _ B ↦ ⟨(hm x hx B).1, (hm x hx B).2.1⟩)
    (fun ς ↦ ⟨1212, by norm_num, 1 / 10000, by norm_num, luo_tseng_verified.1 ς⟩)
  obtain ⟨_, hσ0, h4ε, hσq, _, _, t, htlog, _⟩ := not_theo_dec_x_f_three δ hδ
  have ht := hrate 1 t hσ0 h4ε hσq
    (by norm_num at htlog ⊢; rw [div_div] at htlog; exact htlog)
  linarith

/-- Quantified disproof of `\label{theo:dec:x:f2}` (ii) retaining all standing and local
hypotheses (`1 < k`, convex `Ω`, `IsStructuredProblem`, `HasGlobalLipGrad`,
`IsGloballyRhoEpsBounded`, `0 < β₁`, Luo–Tseng error bound on the block residual for all `ς`,
`IsCriticalPoint`, and global BCD-l-`k` minimizer `dSel`). -/
theorem not_theo_dec_x_f2_two_forall :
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
        let c2 : ℝ := ((k : ℝ) / n) * blockSpectralMax Q k + θ
        0 < 1 - ρ / c1 → IsCriticalPoint f hCoord g u xbreve →
        x0 ∈ feasibleSet u → sepFun hCoord x0 ≠ ⊤ →
        (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ → sgSel x ∈ concaveSuperdiff g x) →
        bcdlkSubproblemMin f hCoord g u Q θ sgSel dSel →
        let res : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach, ‖dSel x B‖
        (∀ ς : ℝ, ∃ δ > 0, ∃ ϖ > 0, ∀ x ∈ feasibleSet u,
          objectiveFun f hCoord g x ≤ (ς : EReal) → res x ≤ ϖ →
            Metric.infDist x {xstar | IsCriticalPoint f hCoord g u xstar} ≤ δ * res x) →
        ∃ δ > 0,
          (∃ ϖ > 0, ∀ x ∈ feasibleSet u,
            objectiveFun f hCoord g x ≤ ((objectiveFun f hCoord g x0).toReal : EReal) →
            res x ≤ ϖ →
            Metric.infDist x {xstar | IsCriticalPoint f hCoord g u xstar} ≤ δ * res x) ∧
          ∀ t : ℕ,
            let kappa0 : ℝ := c2 * δ ^ 2 / θ
            let kappa2 : ℝ := kappa0 * (1 + ((k : ℝ) / n) * ρ / c1) + 1
            let kappaBreve : ℝ := 1 - (k : ℝ) / (n * kappa2)
            let q0 : ℝ := (objectiveFun f hCoord g x0).toReal -
              (objectiveFun f hCoord g xbreve).toReal
            uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
              (objectiveFun f hCoord g
                (trajectory (blockStep dSel) x0 ξ (t + 1))).toReal -
              (objectiveFun f hCoord g xbreve).toReal) ≤ kappaBreve ^ (t + 1) * q0 + ε := by
  intro h
  obtain ⟨hp, hl, hc, gl, _, hmin, _, hx0, _, _, _, _, hcrit1, hsg, hm, _⟩ := setup3_valid
  obtain ⟨δ, hδ, _, hrate⟩ := h 2 f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1)
    200 4 (1 / 4) x0_3 xddot_3 sgSel3 dSel3N (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hp hl hc gl g3_bounded_expr (by rw [hmin]; norm_num) hcrit1 hx0
    (by rw [sepFun_def]; simp) (fun _ _ _ ↦ hsg _)
    ((bcdlkSubproblemMin_def _ _ _ _ _ _ _ _).2 fun x hx _ B ↦
      ⟨(hm x hx B).2.2.1, (hm x hx B).2.2.2⟩)
    (fun ς ↦ ⟨1212, by norm_num, 1 / 10000, by norm_num, luo_tseng_verified.2 ς⟩)
  obtain ⟨_, _, _, t, hgap⟩ := not_theo_dec_x_f2_two δ hδ
  have ht := hrate t
  dsimp only at ht hgap
  norm_num at ht hgap
  rw [← div_div] at ht
  linarith

/-- Quantified disproof of `\label{theo:dec:x:f2}` (iii) retaining all standing and local
hypotheses (`1 < k`, convex `Ω`, `IsStructuredProblem`, `HasGlobalLipGrad`,
`IsGloballyRhoEpsBounded`, `0 < β₁`, `2 * ε ≤ σ`, Luo–Tseng error bound on the block residual
for all `ς`, `IsCriticalPoint`, and global BCD-l-`k` minimizer `dSel`). -/
theorem not_theo_dec_x_f2_three_forall :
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
        let c2 : ℝ := ((k : ℝ) / n) * blockSpectralMax Q k + θ
        0 < 1 - ρ / c1 → IsCriticalPoint f hCoord g u xbreve →
        x0 ∈ feasibleSet u → sepFun hCoord x0 ≠ ⊤ →
        (∀ x ∈ feasibleSet u, sepFun hCoord x ≠ ⊤ → sgSel x ∈ concaveSuperdiff g x) →
        bcdlkSubproblemMin f hCoord g u Q θ sgSel dSel →
        let res : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ (Nat.choose n k : ℝ)⁻¹ * ∑ B ∈ (workingSets n k).attach, ‖dSel x B‖
        (∀ ς : ℝ, ∃ δ > 0, ∃ ϖ > 0, ∀ x ∈ feasibleSet u,
          objectiveFun f hCoord g x ≤ (ς : EReal) → res x ≤ ϖ →
            Metric.infDist x {xstar | IsCriticalPoint f hCoord g u xstar} ≤ δ * res x) →
        ∃ δ > 0,
          (∃ ϖ > 0, ∀ x ∈ feasibleSet u,
            objectiveFun f hCoord g x ≤ ((objectiveFun f hCoord g x0).toReal : EReal) →
            res x ≤ ϖ →
            Metric.infDist x {xstar | IsCriticalPoint f hCoord g u xstar} ≤ δ * res x) ∧
          ∀ (σ : ℝ) (t : ℕ),
            let q0 : ℝ := (objectiveFun f hCoord g x0).toReal -
              (objectiveFun f hCoord g xbreve).toReal
            let kappa0 : ℝ := c2 * δ ^ 2 / θ
            let kappa3' : ℝ := kappa0 * (1 + 4 * (C : ℝ) * (k : ℝ) / (n * c1 * σ)) + 1
            let kappaBreve' : ℝ := 1 - (k : ℝ) / (n * kappa3')
            0 < σ → 2 * ε ≤ σ → σ ≤ 2 * q0 →
            Real.logb kappaBreve' (σ / (2 * q0)) ≤ (t + 1 : ℝ) →
            uniformExp (fun ξ : Fin (t + 1) → {B : Finset (Fin n) // B ∈ workingSets n k} ↦
              (objectiveFun f hCoord g
                (trajectory (blockStep dSel) x0 ξ (t + 1))).toReal -
              (objectiveFun f hCoord g xbreve).toReal) ≤ σ := by
  intro h
  obtain ⟨hp, hl, hc, gl, _, hmin, _, hx0, _, _, _, _, hcrit1, hsg, hm, _⟩ := setup3_valid
  obtain ⟨δ, hδ, _, hrate⟩ := h 2 f3 (fun _ _ ↦ 0) g3 (linearSumConstraint 0) ((2 : ℝ) • 1)
    200 4 (1 / 4) x0_3 xddot_3 sgSel3 dSel3N (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hp hl hc gl g3_bounded_expr (by rw [hmin]; norm_num) hcrit1 hx0
    (by rw [sepFun_def]; simp) (fun _ _ _ ↦ hsg _)
    ((bcdlkSubproblemMin_def _ _ _ _ _ _ _ _).2 fun x hx _ B ↦
      ⟨(hm x hx B).2.2.1, (hm x hx B).2.2.2⟩)
    (fun ς ↦ ⟨1212, by norm_num, 1 / 10000, by norm_num, luo_tseng_verified.2 ς⟩)
  obtain ⟨_, hσ0, h2ε, hσq, _, _, t, htlog, _⟩ := not_theo_dec_x_f2_three δ hδ
  have ht := hrate 1 t hσ0 h2ε hσq
    (by norm_num at htlog ⊢; rw [div_div] at htlog; exact htlog)
  linarith

end PartTwoThreeCounterexamples

end Papers.arxiv_2412_05918
