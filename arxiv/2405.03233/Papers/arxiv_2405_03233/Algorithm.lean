module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03233.Problem
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothed Augmented Lagrangian, IPDS-ADMM Algorithm, and Critical-Point Criterion

Formalizes the smoothed augmented Lagrangian, Gauss-Seidel cyclic partial gradients and blockwise
Lipschitz smoothness, the step-size parameter formulas under bijective and surjective last-block
operators, the IPDS-ADMM trajectory specification, and the approximate critical-point residual.

## Main declarations

- `Papers.arxiv_2405_03233.Problem.linResidual`,
  `Papers.arxiv_2405_03233.Problem.augSmooth`,
  `Papers.arxiv_2405_03233.Problem.augLag`,
  `Papers.arxiv_2405_03233.Problem.augLagReal`,
  `Papers.arxiv_2405_03233.Problem.blockLip`,
  `Papers.arxiv_2405_03233.Problem.cyclicGrad`,
  `Papers.arxiv_2405_03233.Problem.hasLipschitzGrad_augSmooth_block`: smoothed augmented
  Lagrangian and blockwise smoothness.
- `Papers.arxiv_2405_03233.Problem.stationaritySet`,
  `Papers.arxiv_2405_03233.Problem.critResidual`,
  `Papers.arxiv_2405_03233.Problem.IsEpsCriticalPoint`: stationarity set and approximate
  critical-point residual.
- `Papers.arxiv_2405_03233.StepRule`, `Papers.arxiv_2405_03233.StepRule.IsAdmissible`,
  `Papers.arxiv_2405_03233.choiceBIPow`, `Papers.arxiv_2405_03233.choiceBI`,
  `Papers.arxiv_2405_03233.choiceSUPow`, `Papers.arxiv_2405_03233.choiceSU`: step schedules.
- `Papers.arxiv_2405_03233.IpdsAdmmRun`: IPDS-ADMM trajectory specification and single-step
  optimality properties.

## Source correspondence

Formalizes Section 3.3, Section 3.4, and Section 4.4 (critical-point definition) of
`arXiv:2405.03233` (`arxiv.tex`):
- Smoothed problem `\label{eq:main:1}` and augmented Lagrangian `\label{eq:Lag}` (lines 656–670):
  `Problem.augSmooth`, `Problem.augLag`, `Problem.augLagReal`, `Problem.blockLip`,
  `Problem.cyclicGrad`, `Problem.hasLipschitzGrad_augSmooth_block`.
- Algorithm `\label{alg:main}` (lines 672–707): `IpdsAdmmRun`,
  `IpdsAdmmRun.step_last_properties`.
- Parameter rules `\label{eq:choice:BI}` and `\label{eq:choice:SU}` (lines 758–764): `choiceBIPow`,
  `choiceBI`, `choiceSUPow`, `choiceSU`.
- Critical-point definition (lines 1174–1177): `Problem.stationaritySet`, `Problem.critResidual`,
  `Problem.IsEpsCriticalPoint`.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

/-! ### Augmented Lagrangian, Cyclic Partial Gradients, and Stationarity -/

section AugmentedLagrangian

namespace Problem

variable (P : Problem)

/-- Linear constraint residual `A x - b = (∑_i A_i x_i) - b ∈ ℝ^m`. -/
noncomputable def linResidual (x : PrimalSpace P.n P.d) : EuclideanSpace ℝ (Fin P.m) :=
  (∑ i : Fin P.n, matCLM (P.A i) (x.ofLp i)) - P.b

theorem linResidual_def (x : PrimalSpace P.n P.d) :
    P.linResidual x = (∑ i : Fin P.n, matCLM (P.A i) (x.ofLp i)) - P.b := Eq.symm rfl

/-- Smooth component `G(x, z; β) = ∑_i f_i(x_i) + ⟪A x - b, z⟫ + (β / 2) * ‖A x - b‖ ^ 2` of the
augmented Lagrangian. -/
noncomputable def augSmooth (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m))
    (β : ℝ) : ℝ :=
  (∑ i : Fin P.n, P.f i (x.ofLp i)) + ⟪P.linResidual x, z⟫_ℝ +
    (β / 2) * ‖P.linResidual x‖ ^ 2

theorem augSmooth_def (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m)) (β : ℝ) :
    P.augSmooth x z β = (∑ i : Fin P.n, P.f i (x.ofLp i)) + ⟪P.linResidual x, z⟫_ℝ +
      (β / 2) * ‖P.linResidual x‖ ^ 2 := Eq.symm rfl

/-- Extended-real smoothed augmented Lagrangian
`L(x, z; β, μ) = h_n(x_n; μ) + ∑_{i=1}^{n-1} h_i(x_i) + G(x, z; β)`. -/
noncomputable def augLag (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m))
    (β : ℝ) (μ : ℝ≥0) : EReal :=
  (moreauEnv P.hLast μ (x.ofLp P.lastIdx) : EReal) +
    (∑ i ∈ initBlocks P.n, P.h i (x.ofLp i)) + (P.augSmooth x z β : EReal)

theorem augLag_def (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m)) (β : ℝ)
    (μ : ℝ≥0) :
    P.augLag x z β μ = (moreauEnv P.hLast μ (x.ofLp P.lastIdx) : EReal) +
      (∑ i ∈ initBlocks P.n, P.h i (x.ofLp i)) + (P.augSmooth x z β : EReal) := Eq.symm rfl

/-- Real-valued smoothed augmented Lagrangian evaluated on finite-domain primal iterates. -/
noncomputable def augLagReal (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m))
    (β : ℝ) (μ : ℝ≥0) : ℝ :=
  moreauEnv P.hLast μ (x.ofLp P.lastIdx) +
    (∑ i ∈ initBlocks P.n, (P.h i (x.ofLp i)).toReal) + P.augSmooth x z β

theorem augLagReal_def (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m)) (β : ℝ)
    (μ : ℝ≥0) :
    P.augLagReal x z β μ = moreauEnv P.hLast μ (x.ofLp P.lastIdx) +
      (∑ i ∈ initBlocks P.n, (P.h i (x.ofLp i)).toReal) + P.augSmooth x z β := Eq.symm rfl

private lemma coe_sum_real {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- When `h_i(x_i) < +∞` on all initial blocks `i ∈ initBlocks P.n`, `(augLagReal : EReal)` agrees
with `augLag`. -/
theorem coe_augLagReal_eq_augLag {x : PrimalSpace P.n P.d} (z : EuclideanSpace ℝ (Fin P.m))
    (β : ℝ) (μ : ℝ≥0) (hx : ∀ i ∈ initBlocks P.n, P.h i (x.ofLp i) ≠ ⊤) :
    (P.augLagReal x z β μ : EReal) = P.augLag x z β μ := by
  rw [augLagReal_def, augLag_def, EReal.coe_add, EReal.coe_add, coe_sum_real]
  congr 2
  exact Finset.sum_congr rfl fun i hi ↦ EReal.coe_toReal (hx i hi) (P.h_ne_bot i (x.ofLp i))

/-- Block Lipschitz constant `L_i(β) = L_i + β * ‖A_i‖ ^ 2` of `x_i ↦ G(x, z; β)`. -/
noncomputable def blockLip (β : ℝ) (i : Fin P.n) : ℝ :=
  P.L i + β * ‖matCLM (P.A i)‖ ^ 2

theorem blockLip_def (β : ℝ) (i : Fin P.n) :
    P.blockLip β i = P.L i + β * ‖matCLM (P.A i)‖ ^ 2 := Eq.symm rfl

/-- On the last block, `blockLip β P.lastIdx = L_n + β * λ_up`. -/
theorem blockLip_lastIdx (β : ℝ) :
    P.blockLip β P.lastIdx = P.L P.lastIdx + β * P.lamUp := by
  rw [blockLip_def, P.norm_matCLM_last_sq]

theorem blockLip_nonneg {β : ℝ} (hβ : 0 ≤ β) (i : Fin P.n) : 0 ≤ P.blockLip β i := by
  rw [blockLip_def]
  have hL := P.L_nonneg i
  positivity

theorem blockLip_lastIdx_pos {β : ℝ} (hβ : 0 < β) : 0 < P.blockLip β P.lastIdx := by
  rw [blockLip_lastIdx]
  have hL := P.L_nonneg P.lastIdx
  have hlam := P.lamUp_pos
  nlinarith

/-- Gauss-Seidel intermediate point `(xNext_{[1, i-1]}, xCurr_{[i, n]})` before updating block
`i`. -/
def prefixUpdated (xNext xCurr : PrimalSpace P.n P.d) (i : Fin P.n) : PrimalSpace P.n P.d :=
  WithLp.toLp 2 (fun j : Fin P.n ↦ if j < i then xNext.ofLp j else xCurr.ofLp j)

theorem prefixUpdated_def (xNext xCurr : PrimalSpace P.n P.d) (i : Fin P.n) :
    P.prefixUpdated xNext xCurr i =
      WithLp.toLp 2 (fun j : Fin P.n ↦ if j < i then xNext.ofLp j else xCurr.ofLp j) :=
  Eq.symm rfl

@[simp, grind =]
theorem prefixUpdated_ofLp (xNext xCurr : PrimalSpace P.n P.d) (i j : Fin P.n) :
    (P.prefixUpdated xNext xCurr i).ofLp j =
      if j < i then xNext.ofLp j else xCurr.ofLp j := by
  rw [prefixUpdated_def, WithLp.ofLp_toLp]

/-- Updating coordinate `i` of a `PrimalSpace` vector to `y`. -/
def updateBlock (x : PrimalSpace P.n P.d) (i : Fin P.n)
    (y : EuclideanSpace ℝ (Fin (P.d i))) : PrimalSpace P.n P.d :=
  WithLp.toLp 2 (Function.update x.ofLp i y)

theorem updateBlock_def (x : PrimalSpace P.n P.d) (i : Fin P.n)
    (y : EuclideanSpace ℝ (Fin (P.d i))) :
    P.updateBlock x i y = WithLp.toLp 2 (Function.update x.ofLp i y) := Eq.symm rfl

@[simp, grind =]
theorem updateBlock_ofLp_self (x : PrimalSpace P.n P.d) (i : Fin P.n)
    (y : EuclideanSpace ℝ (Fin (P.d i))) :
    (P.updateBlock x i y).ofLp i = y := by
  rw [updateBlock_def, WithLp.ofLp_toLp, Function.update_self]

theorem updateBlock_ofLp_ne {x : PrimalSpace P.n P.d} {i j : Fin P.n} (hji : j ≠ i)
    {y : EuclideanSpace ℝ (Fin (P.d i))} :
    (P.updateBlock x i y).ofLp j = x.ofLp j := by
  rw [updateBlock_def, WithLp.ofLp_toLp, Function.update_of_ne hji]

@[simp, grind =]
theorem updateBlock_self (x : PrimalSpace P.n P.d) (i : Fin P.n) :
    P.updateBlock x i (x.ofLp i) = x := by
  rw [updateBlock_def, Function.update_eq_self, WithLp.toLp_ofLp]

/-- Partial gradient `∇_{x_i} G(x, z; β) = ∇ f_i(x_i) + A_iᵀ (z + β • (A x - b))`. -/
noncomputable def blockGrad (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m))
    (β : ℝ) (i : Fin P.n) : EuclideanSpace ℝ (Fin (P.d i)) :=
  gradient (P.f i) (x.ofLp i) + matCLM ((P.A i)ᵀ) (z + β • P.linResidual x)

theorem blockGrad_def (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m))
    (β : ℝ) (i : Fin P.n) :
    P.blockGrad x z β i =
      gradient (P.f i) (x.ofLp i) + matCLM ((P.A i)ᵀ) (z + β • P.linResidual x) :=
  Eq.symm rfl

/-- Cyclic partial gradient `g_ddot_i^t = ∇_{x_i} G(xNext_{[1,i-1]}, xCurr_{[i,n]}, z; β)`. -/
noncomputable def cyclicGrad (xNext xCurr : PrimalSpace P.n P.d)
    (z : EuclideanSpace ℝ (Fin P.m)) (β : ℝ) (i : Fin P.n) :
    EuclideanSpace ℝ (Fin (P.d i)) :=
  P.blockGrad (P.prefixUpdated xNext xCurr i) z β i

theorem cyclicGrad_def (xNext xCurr : PrimalSpace P.n P.d)
    (z : EuclideanSpace ℝ (Fin P.m)) (β : ℝ) (i : Fin P.n) :
    P.cyclicGrad xNext xCurr z β i = P.blockGrad (P.prefixUpdated xNext xCurr i) z β i :=
  Eq.symm rfl

/-- Exact single-block `blockLip β i`-smoothness of `y ↦ G(updateBlock x i y, z; β)`. -/
theorem hasLipschitzGrad_augSmooth_block (x : PrimalSpace P.n P.d)
    (z : EuclideanSpace ℝ (Fin P.m)) {β : ℝ} (hβ : 0 ≤ β) (i : Fin P.n) :
    TauCeti.HasLipschitzGrad (P.blockLip β i)
      (fun y ↦ P.augSmooth (P.updateBlock x i y) z β)
      (fun y ↦ P.blockGrad (P.updateBlock x i y) z β i) := by
  have hres : ∀ y : EuclideanSpace ℝ (Fin (P.d i)),
      P.linResidual (P.updateBlock x i y) =
        P.linResidual x + matCLM (P.A i) (y - x.ofLp i) := by
    intro y
    rw [linResidual_def, linResidual_def]
    have hsum : ∑ j : Fin P.n, matCLM (P.A j) ((P.updateBlock x i y).ofLp j) =
        (∑ j : Fin P.n, matCLM (P.A j) (x.ofLp j)) + matCLM (P.A i) (y - x.ofLp i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ matCLM (P.A j) (x.ofLp j)) (Finset.mem_univ i),
        updateBlock_ofLp_self]
      have herase : ∑ j ∈ Finset.univ.erase i, matCLM (P.A j) ((P.updateBlock x i y).ofLp j) =
          ∑ j ∈ Finset.univ.erase i, matCLM (P.A j) (x.ofLp j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [P.updateBlock_ofLp_ne (Finset.ne_of_mem_erase hj)]
      rw [herase, map_sub]
      abel
    rw [hsum]; abel
  have hfsum : ∀ y : EuclideanSpace ℝ (Fin (P.d i)),
      ∑ j : Fin P.n, P.f j ((P.updateBlock x i y).ofLp j) =
        P.f i y + ∑ j ∈ Finset.univ.erase i, P.f j (x.ofLp j) := by
    intro y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), updateBlock_ofLp_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [P.updateBlock_ofLp_ne (Finset.ne_of_mem_erase hj)]
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨P.blockLip_nonneg hβ i, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · set c₀ : EuclideanSpace ℝ (Fin P.m) := P.linResidual x - matCLM (P.A i) (x.ofLp i)
    have hA_fderiv : HasFDerivAt (fun y' ↦ P.linResidual (P.updateBlock x i y'))
        (matCLM (P.A i)) y := by
      have heq : (fun y' ↦ P.linResidual (P.updateBlock x i y')) =
          fun y' ↦ c₀ + matCLM (P.A i) y' := by
        funext y'; dsimp only [c₀]; rw [hres y', map_sub]; abel
      rw [heq]
      simpa using ((matCLM (P.A i)).hasFDerivAt (x := y)).const_add c₀
    have hf_d : HasFDerivAt (fun y' ↦ ∑ j : Fin P.n, P.f j ((P.updateBlock x i y').ofLp j))
        (innerSL ℝ (gradient (P.f i) y)) y := by
      rw [funext hfsum]
      simpa using ((P.f_smooth i).hasFDerivAt y).add_const
        (∑ j ∈ Finset.univ.erase i, P.f j (x.ofLp j))
    have hz_d : HasFDerivAt (fun y' ↦ ⟪P.linResidual (P.updateBlock x i y'), z⟫_ℝ)
        (innerSL ℝ (matCLM ((P.A i)ᵀ) z)) y := by
      have hcomp := (innerSL ℝ z).hasFDerivAt.comp y hA_fderiv
      convert hcomp using 1
      · funext y'; simp [real_inner_comm]
      · ext v
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        rw [real_inner_comm, ← inner_matCLM_transpose, real_inner_comm]
    have hq_d : HasFDerivAt (fun y' ↦ (β / 2) * ‖P.linResidual (P.updateBlock x i y')‖ ^ 2)
        (innerSL ℝ (matCLM ((P.A i)ᵀ) (β • P.linResidual (P.updateBlock x i y)))) y := by
      have hnsq := ((hasStrictFDerivAt_norm_sq
        (P.linResidual (P.updateBlock x i y))).hasFDerivAt.comp y hA_fderiv).const_mul (β / 2)
      convert hnsq using 1
      · funext y'; rfl
      · ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
        rw [map_smul, real_inner_smul_left, real_inner_comm, ← inner_matCLM_transpose,
          real_inner_comm]
        ring
    have htot := (hf_d.add hz_d).add hq_d
    convert htot using 1
    · ext y'; rw [augSmooth_def]; rfl
    · rw [blockGrad_def, updateBlock_ofLp_self, (matCLM ((P.A i)ᵀ)).map_add, ← add_assoc,
        map_add, map_add]
  · rw [blockGrad_def, blockGrad_def, updateBlock_ofLp_self, updateBlock_ofLp_self]
    have hr_diff : P.linResidual (P.updateBlock x i y₁) - P.linResidual (P.updateBlock x i y₂) =
        matCLM (P.A i) (y₁ - y₂) := by
      calc P.linResidual (P.updateBlock x i y₁) - P.linResidual (P.updateBlock x i y₂)
          = matCLM (P.A i) (y₁ - x.ofLp i) - matCLM (P.A i) (y₂ - x.ofLp i) := by
            rw [hres y₁, hres y₂]; abel
        _ = matCLM (P.A i) (y₁ - y₂) := by rw [← map_sub, sub_sub_sub_cancel_right]
    have hsub : (gradient (P.f i) y₁ +
          matCLM ((P.A i)ᵀ) (z + β • P.linResidual (P.updateBlock x i y₁))) -
        (gradient (P.f i) y₂ +
          matCLM ((P.A i)ᵀ) (z + β • P.linResidual (P.updateBlock x i y₂))) =
        (gradient (P.f i) y₁ - gradient (P.f i) y₂) +
          β • matCLM ((P.A i)ᵀ) (matCLM (P.A i) (y₁ - y₂)) := by
      rw [map_add, map_add, map_smul, map_smul]
      calc gradient (P.f i) y₁ + (matCLM ((P.A i)ᵀ) z +
              β • matCLM ((P.A i)ᵀ) (P.linResidual (P.updateBlock x i y₁))) -
            (gradient (P.f i) y₂ + (matCLM ((P.A i)ᵀ) z +
              β • matCLM ((P.A i)ᵀ) (P.linResidual (P.updateBlock x i y₂))))
          = (gradient (P.f i) y₁ - gradient (P.f i) y₂) +
              (β • matCLM ((P.A i)ᵀ) (P.linResidual (P.updateBlock x i y₁)) -
               β • matCLM ((P.A i)ᵀ) (P.linResidual (P.updateBlock x i y₂))) := by abel
        _ = (gradient (P.f i) y₁ - gradient (P.f i) y₂) +
              β • matCLM ((P.A i)ᵀ) (matCLM (P.A i) (y₁ - y₂)) := by
              rw [← smul_sub, ← map_sub, hr_diff]
    rw [hsub]
    calc ‖(gradient (P.f i) y₁ - gradient (P.f i) y₂) +
            β • matCLM ((P.A i)ᵀ) (matCLM (P.A i) (y₁ - y₂))‖
        ≤ ‖gradient (P.f i) y₁ - gradient (P.f i) y₂‖ +
            ‖β • matCLM ((P.A i)ᵀ) (matCLM (P.A i) (y₁ - y₂))‖ := norm_add_le _ _
      _ ≤ P.L i * ‖y₁ - y₂‖ + β * ‖matCLM (P.A i)‖ ^ 2 * ‖y₁ - y₂‖ := by
          refine add_le_add ((P.f_smooth i).lipschitz y₁ y₂) ?_
          rw [norm_smul, Real.norm_of_nonneg hβ]
          have h1 := (matCLM ((P.A i)ᵀ)).le_opNorm (matCLM (P.A i) (y₁ - y₂))
          have h2 := (matCLM (P.A i)).le_opNorm (y₁ - y₂)
          rw [norm_matCLM_transpose] at h1
          have h3 : ‖matCLM ((P.A i)ᵀ) (matCLM (P.A i) (y₁ - y₂))‖ ≤
              ‖matCLM (P.A i)‖ ^ 2 * ‖y₁ - y₂‖ := by
            calc ‖matCLM ((P.A i)ᵀ) (matCLM (P.A i) (y₁ - y₂))‖
                ≤ ‖matCLM (P.A i)‖ * ‖matCLM (P.A i) (y₁ - y₂)‖ := h1
              _ ≤ ‖matCLM (P.A i)‖ * (‖matCLM (P.A i)‖ * ‖y₁ - y₂‖) :=
                  mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
              _ = ‖matCLM (P.A i)‖ ^ 2 * ‖y₁ - y₂‖ := by ring
          exact (mul_le_mul_of_nonneg_left h3 hβ).trans_eq (by ring)
      _ = P.blockLip β i * ‖y₁ - y₂‖ := by rw [blockLip_def]; ring

/-- Blockwise stationarity set `∇ f_i(x_i) + ∂ h_i(x_i) + A_iᵀ z ⊆ ℝ^{d_i}`. -/
def stationaritySet (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m))
    (i : Fin P.n) : Set (EuclideanSpace ℝ (Fin (P.d i))) :=
  {v | ∃ g ∈ VariationalAnalysis.innerLimitingSubdiff (P.h i) (x.ofLp i),
    v = gradient (P.f i) (x.ofLp i) + g + matCLM ((P.A i)ᵀ) z}

theorem stationaritySet_def (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m))
    (i : Fin P.n) :
    P.stationaritySet x z i =
      {v | ∃ g ∈ VariationalAnalysis.innerLimitingSubdiff (P.h i) (x.ofLp i),
        v = gradient (P.f i) (x.ofLp i) + g + matCLM ((P.A i)ᵀ) z} := Eq.symm rfl

/-- Approximate critical-point residual
`Crit(x, z) = ‖A x - b‖ + ∑_{i=1}^n dist(0, ∇ f_i(x_i) + ∂ h_i(x_i) + A_iᵀ z)`. -/
noncomputable def critResidual (x : PrimalSpace P.n P.d)
    (z : EuclideanSpace ℝ (Fin P.m)) : ℝ :=
  ‖P.linResidual x‖ + ∑ i : Fin P.n, Metric.infDist 0 (P.stationaritySet x z i)

theorem critResidual_def (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m)) :
    P.critResidual x z =
      ‖P.linResidual x‖ + ∑ i : Fin P.n, Metric.infDist 0 (P.stationaritySet x z i) :=
  Eq.symm rfl

theorem critResidual_nonneg (x : PrimalSpace P.n P.d) (z : EuclideanSpace ℝ (Fin P.m)) :
    0 ≤ P.critResidual x z := by
  rw [critResidual_def]
  exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg)

/-- Predicate that `(x, z)` is an `ε`-critical point of `P`, guarded by nonemptiness of every
block stationarity set so that `Metric.infDist` never defaults on `∅`. -/
def IsEpsCriticalPoint (ε : ℝ) (x : PrimalSpace P.n P.d)
    (z : EuclideanSpace ℝ (Fin P.m)) : Prop :=
  (∀ i : Fin P.n, (P.stationaritySet x z i).Nonempty) ∧ P.critResidual x z ≤ ε

theorem isEpsCriticalPoint_def (ε : ℝ) (x : PrimalSpace P.n P.d)
    (z : EuclideanSpace ℝ (Fin P.m)) :
    P.IsEpsCriticalPoint ε x z =
      ((∀ i : Fin P.n, (P.stationaritySet x z i).Nonempty) ∧ P.critResidual x z ≤ ε) :=
  Eq.symm rfl

theorem isEpsCriticalPoint_iff {ε : ℝ} {x : PrimalSpace P.n P.d}
    {z : EuclideanSpace ℝ (Fin P.m)} :
    P.IsEpsCriticalPoint ε x z ↔
      (∀ i : Fin P.n, (P.stationaritySet x z i).Nonempty) ∧ P.critResidual x z ≤ ε :=
  Iff.symm Iff.rfl

end Problem

end AugmentedLagrangian

/-! ### Step-Size Parameter Rules and IPDS-ADMM Trajectories -/

section Algorithm

/-- Algorithmic step-size schedule `(p, ξ, δ, σ, θ₁, θ₂)` for IPDS-ADMM. -/
structure StepRule where
  /-- Sublinear penalty growth exponent `p ∈ (0, 1)`. -/
  p : ℝ
  /-- Penalty growth rate `ξ > 0`. -/
  ξ : ℝ
  /-- Smoothing-to-penalty coupling parameter `δ > 0`. -/
  δ : ℝ
  /-- Dual update relaxation step size `σ ∈ (0, 2)`. -/
  σ : ℝ
  /-- Proximal-linearization step-size multiplier `θ₁` for blocks `1, ..., n - 1`. -/
  θ₁ : ℝ
  /-- Proximal-linearization step-size multiplier `θ₂` for block `n`. -/
  θ₂ : ℝ

/-- Domain admissibility of an IPDS-ADMM step-size schedule `rule : StepRule`. -/
def StepRule.IsAdmissible (rule : StepRule) : Prop :=
  rule.p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < rule.ξ ∧ 0 < rule.δ ∧
    rule.σ ∈ Set.Ioo (0 : ℝ) 2 ∧ 0 < rule.θ₁ ∧ 0 < rule.θ₂

theorem StepRule.isAdmissible_def (rule : StepRule) :
    rule.IsAdmissible = (rule.p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < rule.ξ ∧ 0 < rule.δ ∧
      rule.σ ∈ Set.Ioo (0 : ℝ) 2 ∧ 0 < rule.θ₁ ∧ 0 < rule.θ₂) := Eq.symm rfl

theorem StepRule.isAdmissible_iff {rule : StepRule} :
    rule.IsAdmissible ↔ rule.p ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < rule.ξ ∧ 0 < rule.δ ∧
      rule.σ ∈ Set.Ioo (0 : ℝ) 2 ∧ 0 < rule.θ₁ ∧ 0 < rule.θ₂ := Iff.symm Iff.rfl

/-- Dual-penalty coupling factor `ω(ξ, σ) = 1 + ξ / (2 * σ) + σ * ξ`. -/
noncomputable def omegaConst (ξ σ : ℝ) : ℝ := 1 + ξ / (2 * σ) + σ * ξ

theorem omegaConst_def (ξ σ : ℝ) : omegaConst ξ σ = 1 + ξ / (2 * σ) + σ * ξ := Eq.symm rfl

theorem omegaConst_pos {ξ σ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) : 0 < omegaConst ξ σ := by
  rw [omegaConst_def]; positivity

/-- Bijective quadratic weight `ϱ = 6 * ω(ξ, σ) * σ₁(σ) * κ`. -/
noncomputable def biVarpi (P : Problem) (ξ σ : ℝ) : ℝ :=
  6 * omegaConst ξ σ * sigma1 σ * P.condNum

theorem biVarpi_def (P : Problem) (ξ σ : ℝ) :
    biVarpi P ξ σ = 6 * omegaConst ξ σ * sigma1 σ * P.condNum := Eq.symm rfl

theorem biVarpi_pos (P : Problem) {ξ σ : ℝ} (hξ : 0 < ξ) (hσ : σ ∈ Set.Ioo (0 : ℝ) 2) :
    0 < biVarpi P ξ σ := by
  rw [biVarpi_def]
  have hω := omegaConst_pos hξ hσ.1
  have hs1 := sigma1_pos hσ
  have hκ : 0 < P.condNum := lt_of_lt_of_le zero_lt_one P.one_le_condNum
  positivity

/-- Exponent-parameterized step-size schedule for `Condition BI` with general penalty exponent `p`,
`θ₁ = 101 / 100`, and `θ₂ = biThetaBar κ δ ϱ`. -/
noncomputable def choiceBIPow (P : Problem) (p ξ δ σ : ℝ) : StepRule where
  p := p
  ξ := ξ
  δ := δ
  σ := σ
  θ₁ := 101 / 100
  θ₂ := biThetaBar P.condNum δ (biVarpi P ξ σ)

@[simp, grind =] theorem choiceBIPow_p (P : Problem) (p ξ δ σ : ℝ) :
    (choiceBIPow P p ξ δ σ).p = p := Eq.symm rfl
@[simp, grind =] theorem choiceBIPow_ξ (P : Problem) (p ξ δ σ : ℝ) :
    (choiceBIPow P p ξ δ σ).ξ = ξ := Eq.symm rfl
@[simp, grind =] theorem choiceBIPow_δ (P : Problem) (p ξ δ σ : ℝ) :
    (choiceBIPow P p ξ δ σ).δ = δ := Eq.symm rfl
@[simp, grind =] theorem choiceBIPow_σ (P : Problem) (p ξ δ σ : ℝ) :
    (choiceBIPow P p ξ δ σ).σ = σ := Eq.symm rfl
@[simp, grind =] theorem choiceBIPow_θ₁ (P : Problem) (p ξ δ σ : ℝ) :
    (choiceBIPow P p ξ δ σ).θ₁ = 101 / 100 := Eq.symm rfl
@[simp, grind =] theorem choiceBIPow_θ₂ (P : Problem) (p ξ δ σ : ℝ) :
    (choiceBIPow P p ξ δ σ).θ₂ = biThetaBar P.condNum δ (biVarpi P ξ σ) := Eq.symm rfl

theorem choiceBIPow_isAdmissible {P : Problem} (hBI : ConditionBI P) {p ξ δ σ : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hξ : 0 < ξ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2) :
    (choiceBIPow P p ξ δ σ).IsAdmissible := by
  rw [StepRule.isAdmissible_iff]
  simp only [choiceBIPow_p, choiceBIPow_ξ, choiceBIPow_δ, choiceBIPow_σ, choiceBIPow_θ₁,
    choiceBIPow_θ₂]
  have hσ_ioo : σ ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le zero_lt_one hσ.1, hσ.2⟩
  have hϱ := biVarpi_pos P hξ hσ_ioo
  have hratio := (bi_ratio_bounds hBI.condNum_mem_Ico hδ).1
  have hθ₂ : 1 / 2 < biThetaBar P.condNum δ (biVarpi P ξ σ) := by
    rw [biThetaBar_def]
    have h1δ : 0 < 1 + δ := by linarith [hδ.1]
    have hterm : 0 < 1 / (2 * biVarpi P ξ σ * (1 + δ) ^ 2) := by positivity
    linarith
  exact ⟨hp, hξ, hδ.1, hσ_ioo, by norm_num, by linarith⟩

/-- Step-size schedule for `Condition BI` with optimal exponent `p = 1 / 3`, `θ₁ = 101 / 100`, and
`θ₂ = biThetaBar κ δ ϱ`. -/
noncomputable def choiceBI (P : Problem) (ξ δ σ : ℝ) : StepRule :=
  choiceBIPow P (1 / 3) ξ δ σ

theorem choiceBI_eq_choiceBIPow (P : Problem) (ξ δ σ : ℝ) :
    choiceBI P ξ δ σ = choiceBIPow P (1 / 3) ξ δ σ := Eq.symm rfl

@[simp, grind =] theorem choiceBI_p (P : Problem) (ξ δ σ : ℝ) :
    (choiceBI P ξ δ σ).p = 1 / 3 := Eq.symm rfl
@[simp, grind =] theorem choiceBI_ξ (P : Problem) (ξ δ σ : ℝ) :
    (choiceBI P ξ δ σ).ξ = ξ := Eq.symm rfl
@[simp, grind =] theorem choiceBI_δ (P : Problem) (ξ δ σ : ℝ) :
    (choiceBI P ξ δ σ).δ = δ := Eq.symm rfl
@[simp, grind =] theorem choiceBI_σ (P : Problem) (ξ δ σ : ℝ) :
    (choiceBI P ξ δ σ).σ = σ := Eq.symm rfl
@[simp, grind =] theorem choiceBI_θ₁ (P : Problem) (ξ δ σ : ℝ) :
    (choiceBI P ξ δ σ).θ₁ = 101 / 100 := Eq.symm rfl
@[simp, grind =] theorem choiceBI_θ₂ (P : Problem) (ξ δ σ : ℝ) :
    (choiceBI P ξ δ σ).θ₂ = biThetaBar P.condNum δ (biVarpi P ξ σ) := Eq.symm rfl

theorem choiceBI_isAdmissible {P : Problem} (hBI : ConditionBI P) {ξ δ σ : ℝ}
    (hξ : 0 < ξ) (hδ : δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)))
    (hσ : σ ∈ Set.Ico (1 : ℝ) 2) :
    (choiceBI P ξ δ σ).IsAdmissible :=
  choiceBIPow_isAdmissible hBI ⟨by norm_num, by norm_num⟩ hξ hδ hσ

/-- Exponent-parameterized step-size schedule for `Condition SU` with general penalty exponent `p`,
`ξ = δ = σ = (1 / 100) / κ`, `θ₁ = 101 / 100`, and `θ₂ = 3 / 2`. -/
noncomputable def choiceSUPow (P : Problem) (p : ℝ) : StepRule where
  p := p
  ξ := (1 / 100 : ℝ) / P.condNum
  δ := (1 / 100 : ℝ) / P.condNum
  σ := (1 / 100 : ℝ) / P.condNum
  θ₁ := 101 / 100
  θ₂ := 3 / 2

@[simp, grind =] theorem choiceSUPow_p (P : Problem) (p : ℝ) :
    (choiceSUPow P p).p = p := Eq.symm rfl
@[simp, grind =] theorem choiceSUPow_ξ (P : Problem) (p : ℝ) :
    (choiceSUPow P p).ξ = (1 / 100 : ℝ) / P.condNum := Eq.symm rfl
@[simp, grind =] theorem choiceSUPow_δ (P : Problem) (p : ℝ) :
    (choiceSUPow P p).δ = (1 / 100 : ℝ) / P.condNum := Eq.symm rfl
@[simp, grind =] theorem choiceSUPow_σ (P : Problem) (p : ℝ) :
    (choiceSUPow P p).σ = (1 / 100 : ℝ) / P.condNum := Eq.symm rfl
@[simp, grind =] theorem choiceSUPow_θ₁ (P : Problem) (p : ℝ) :
    (choiceSUPow P p).θ₁ = 101 / 100 := Eq.symm rfl
@[simp, grind =] theorem choiceSUPow_θ₂ (P : Problem) (p : ℝ) :
    (choiceSUPow P p).θ₂ = 3 / 2 := Eq.symm rfl

theorem choiceSUPow_isAdmissible (P : Problem) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (choiceSUPow P p).IsAdmissible := by
  rw [StepRule.isAdmissible_iff]
  simp only [choiceSUPow_p, choiceSUPow_ξ, choiceSUPow_δ, choiceSUPow_σ, choiceSUPow_θ₁,
    choiceSUPow_θ₂]
  have hκ1 := P.one_le_condNum
  have hκ_pos : 0 < P.condNum := lt_of_lt_of_le zero_lt_one hκ1
  have hc_pos : 0 < (1 / 100 : ℝ) / P.condNum := by positivity
  have hc_lt : (1 / 100 : ℝ) / P.condNum < 1 := by
    calc (1 / 100 : ℝ) / P.condNum ≤ (1 / 100 : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by norm_num) zero_lt_one hκ1
      _ < 1 := by norm_num
  exact ⟨hp, hc_pos, hc_pos, ⟨hc_pos, by linarith⟩, by norm_num, by norm_num⟩

/-- Step-size schedule for `Condition SU` with optimal exponent `p = 1 / 3`,
`ξ = δ = σ = (1 / 100) / κ`, `θ₁ = 101 / 100`, and `θ₂ = 3 / 2`. -/
noncomputable def choiceSU (P : Problem) : StepRule :=
  choiceSUPow P (1 / 3)

theorem choiceSU_eq_choiceSUPow (P : Problem) : choiceSU P = choiceSUPow P (1 / 3) := Eq.symm rfl

@[simp, grind =] theorem choiceSU_p (P : Problem) : (choiceSU P).p = 1 / 3 := Eq.symm rfl
@[simp, grind =] theorem choiceSU_ξ (P : Problem) :
    (choiceSU P).ξ = (1 / 100 : ℝ) / P.condNum := Eq.symm rfl
@[simp, grind =] theorem choiceSU_δ (P : Problem) :
    (choiceSU P).δ = (1 / 100 : ℝ) / P.condNum := Eq.symm rfl
@[simp, grind =] theorem choiceSU_σ (P : Problem) :
    (choiceSU P).σ = (1 / 100 : ℝ) / P.condNum := Eq.symm rfl
@[simp, grind =] theorem choiceSU_θ₁ (P : Problem) : (choiceSU P).θ₁ = 101 / 100 := Eq.symm rfl
@[simp, grind =] theorem choiceSU_θ₂ (P : Problem) : (choiceSU P).θ₂ = 3 / 2 := Eq.symm rfl

theorem choiceSU_isAdmissible (P : Problem) : (choiceSU P).IsAdmissible :=
  choiceSUPow_isAdmissible P ⟨by norm_num, by norm_num⟩

/-- Trajectory `(x^t, xBreve^t, z^t)_{t ≥ 0}` generated by the IPDS-ADMM algorithm on `P` with
step-size schedule `params`. -/
structure IpdsAdmmRun (P : Problem) (params : StepRule) where
  /-- Initial penalty parameter `β^0 > 0`. -/
  β₀ : ℝ
  /-- Positivity `0 < β₀`. -/
  β₀_pos : 0 < β₀
  /-- Lower bound `L_n / (δ * λ_up) ≤ β₀`. -/
  β₀_ge : P.L P.lastIdx / (params.δ * P.lamUp) ≤ β₀
  /-- Primal iterate sequence `x^t ∈ ∏_i ℝ^{d_i}`. -/
  x : ℕ → PrimalSpace P.n P.d
  /-- Auxiliary proximal sequence `xBreve_n^{t+1} ∈ ℝ^{d_n}` computed in the last-block update. -/
  xBreve : ℕ → EuclideanSpace ℝ (Fin (P.d P.lastIdx))
  /-- Dual multiplier sequence `z^t ∈ ℝ^m`. -/
  z : ℕ → EuclideanSpace ℝ (Fin P.m)
  /-- Cyclic proximal-linearized minimization step on blocks `1, ..., n - 1`. -/
  step_init : ∀ (t : ℕ) (i : Fin P.n), i ∈ initBlocks P.n →
    let βt := penaltySeq β₀ params.ξ params.p t
    let gt := P.cyclicGrad (x (t + 1)) (x t) (z t) βt i
    let ρt := params.θ₁ * P.blockLip βt i
    IsMinOn (fun y ↦ P.h i y + ((⟪y - (x t).ofLp i, gt⟫_ℝ +
      (ρt / 2) * ‖y - (x t).ofLp i‖ ^ 2 : ℝ) : EReal)) Set.univ ((x (t + 1)).ofLp i)
  /-- Auxiliary proximal step `xBreve_n^{t+1} = Prox_{h_n}(c^t; μ^t + 1 / ρ^t)` on block `n`. -/
  step_breve : ∀ t : ℕ,
    let βt := penaltySeq β₀ params.ξ params.p t
    let μt := smoothingSeq P.lamUp params.δ β₀ params.ξ params.p t
    let gt := P.cyclicGrad (x (t + 1)) (x t) (z t) βt P.lastIdx
    let ρt := params.θ₂ * P.blockLip βt P.lastIdx
    let ct := (x t).ofLp P.lastIdx - ρt⁻¹ • gt
    xBreve (t + 1) = VariationalAnalysis.proximalOp (fun v ↦ (P.hLast v : EReal))
      (Real.toNNReal μt + (Real.toNNReal ρt)⁻¹) ct
  /-- Smoothed proximal-linearized update
  `x_n^{t+1} = (1 / (1 + μ^t ρ^t)) (xBreve_n^{t+1} + μ^t ρ^t c^t)`. -/
  step_last : ∀ t : ℕ,
    let βt := penaltySeq β₀ params.ξ params.p t
    let μt := smoothingSeq P.lamUp params.δ β₀ params.ξ params.p t
    let gt := P.cyclicGrad (x (t + 1)) (x t) (z t) βt P.lastIdx
    let ρt := params.θ₂ * P.blockLip βt P.lastIdx
    let ct := (x t).ofLp P.lastIdx - ρt⁻¹ • gt
    (x (t + 1)).ofLp P.lastIdx = (1 / (1 + μt * ρt)) • (xBreve (t + 1) + (μt * ρt) • ct)
  /-- Relaxed dual multiplier update `z^{t+1} = z^t + σ β^t (A x^{t+1} - b)`. -/
  step_dual : ∀ t : ℕ,
    z (t + 1) = z t + (params.σ * penaltySeq β₀ params.ξ params.p t) • P.linResidual (x (t + 1))

namespace IpdsAdmmRun

variable {P : Problem} {params : StepRule} (run : IpdsAdmmRun P params)

/-- Penalty parameter `β^t` at iteration `t`. -/
noncomputable def β (t : ℕ) : ℝ := penaltySeq run.β₀ params.ξ params.p t

/-- Real smoothing parameter `μ^t` at iteration `t`. -/
noncomputable def μ (t : ℕ) : ℝ := smoothingSeq P.lamUp params.δ run.β₀ params.ξ params.p t

/-- `ℝ≥0` smoothing parameter `μ^t` at iteration `t`. -/
noncomputable def μNN (t : ℕ) : ℝ≥0 := Real.toNNReal (run.μ t)

/-- Surrogate primal point `q^t = (x_1^t, ..., x_{n-1}^t, xBreve_n^t)` used in the complexity
theorem. -/
noncomputable def approxPoint (t : ℕ) : PrimalSpace P.n P.d :=
  P.updateBlock (run.x t) P.lastIdx (run.xBreve t)

theorem β_def (t : ℕ) : run.β t = penaltySeq run.β₀ params.ξ params.p t := Eq.symm rfl
theorem μ_def (t : ℕ) :
    run.μ t = smoothingSeq P.lamUp params.δ run.β₀ params.ξ params.p t := Eq.symm rfl
theorem μNN_def (t : ℕ) : run.μNN t = Real.toNNReal (run.μ t) := Eq.symm rfl
theorem approxPoint_def (t : ℕ) :
    run.approxPoint t = P.updateBlock (run.x t) P.lastIdx (run.xBreve t) := Eq.symm rfl

theorem β_pos (hp : params.IsAdmissible) (t : ℕ) : 0 < run.β t := by
  rw [β_def]
  exact penaltySeq_pos run.β₀_pos (StepRule.isAdmissible_iff.mp hp).2.1.le t

theorem μ_pos (hp : params.IsAdmissible) (t : ℕ) : 0 < run.μ t := by
  rw [μ_def]
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, hδ, _⟩
  exact smoothingSeq_pos P.lamUp_pos hδ run.β₀_pos hξ.le params.p t

theorem coe_μNN (hp : params.IsAdmissible) (t : ℕ) : (run.μNN t : ℝ) = run.μ t :=
  Real.coe_toNNReal (run.μ t) (run.μ_pos hp t).le

theorem μNN_pos (hp : params.IsAdmissible) (t : ℕ) : 0 < run.μNN t := by
  exact_mod_cast (run.coe_μNN hp t).symm ▸ run.μ_pos hp t

/-- Every updated primal block `x_i^{t+1}` (`t ≥ 0`) lies in `dom(h_i)` (`h_i(x_i^{t+1}) ≠ ⊤`). -/
theorem h_ne_top_succ (t : ℕ) (i : Fin P.n) : P.h i ((run.x (t + 1)).ofLp i) ≠ ⊤ := by
  by_cases hi : i ∈ initBlocks P.n
  · obtain ⟨u₀, hu₀⟩ := P.h_proper i
    have hmin := run.step_init t i hi (Set.mem_univ u₀)
    dsimp only at hmin
    intro htop
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hmin
    exact EReal.add_ne_top hu₀ (EReal.coe_ne_top _) (top_le_iff.mp hmin)
  · have hilast : i = P.lastIdx := not_not.mp (mt mem_initBlocks_iff.mpr hi)
    rw [hilast, P.h_last]
    exact EReal.coe_ne_top _

/-- Closed-form optimality properties of the last-block update `x_n^{t+1}` and `xBreve_n^{t+1}`:
global minimization of the smoothed quadratic model, zero gradient condition, subgradient inclusion
at `xBreve_n^{t+1}`, and proximity bound `‖x_n^{t+1} - xBreve_n^{t+1}‖ ≤ μ^t * C_h`. -/
theorem step_last_properties (hp : params.IsAdmissible) (t : ℕ) :
    let βt := run.β t
    let gt := P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) βt P.lastIdx
    let ρt := params.θ₂ * P.blockLip βt P.lastIdx
    let ct := (run.x t).ofLp P.lastIdx - ρt⁻¹ • gt
    IsMinOn (fun y ↦ moreauEnv P.hLast (run.μNN t) y +
      ⟪y - (run.x t).ofLp P.lastIdx, gt⟫_ℝ + (ρt / 2) * ‖y - (run.x t).ofLp P.lastIdx‖ ^ 2)
      Set.univ ((run.x (t + 1)).ofLp P.lastIdx) ∧
    gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) + gt +
      ρt • ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx) = 0 ∧
    ρt • (ct - (run.x (t + 1)).ofLp P.lastIdx) ∈
      VariationalAnalysis.innerLimitingSubdiff (P.h P.lastIdx) (run.xBreve (t + 1)) ∧
    ‖(run.x (t + 1)).ofLp P.lastIdx - run.xBreve (t + 1)‖ ≤ run.μ t * P.C_h := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, _, _, _, _, hθ₂⟩
  dsimp only
  set βt := run.β t
  set gt := P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t) βt P.lastIdx
  set ρt := params.θ₂ * P.blockLip βt P.lastIdx
  set ct := (run.x t).ofLp P.lastIdx - ρt⁻¹ • gt
  have hρ_pos : 0 < ρt := mul_pos hθ₂ (P.blockLip_lastIdx_pos (run.β_pos hp t))
  set ρNN : ℝ≥0 := Real.toNNReal ρt
  have hρ_coe : (ρNN : ℝ) = ρt := Real.coe_toNNReal ρt hρ_pos.le
  have hρNN_pos : 0 < ρNN := by exact_mod_cast hρ_coe.symm ▸ hρ_pos
  have hμ_coe : (run.μNN t : ℝ) = run.μ t := run.coe_μNN hp t
  have hsol := moreauEnv_quad_reg_solution P.hLast_convex P.hLast_lip
    (run.μNN_pos hp t) hρNN_pos ct
  dsimp only at hsol
  have hbreve_eq : VariationalAnalysis.proximalOp (fun v ↦ (P.hLast v : EReal))
      (run.μNN t + ρNN⁻¹) ct = run.xBreve (t + 1) := by
    rw [run.μNN_def, run.μ_def]
    exact (run.step_breve t).symm
  have hbar_eq : ((1 : ℝ) / (1 + (run.μNN t : ℝ) * ρNN)) •
      (run.xBreve (t + 1) + ((run.μNN t : ℝ) * ρNN) • ct) =
      (run.x (t + 1)).ofLp P.lastIdx := by
    rw [hμ_coe, hρ_coe, run.μ_def]
    exact (run.step_last t).symm
  rw [hbreve_eq, hbar_eq] at hsol
  rcases hsol with ⟨hmin_c, _, hsub_c, hnorm_c⟩
  have hquad_id : ∀ y : EuclideanSpace ℝ (Fin (P.d P.lastIdx)),
      ⟪y - (run.x t).ofLp P.lastIdx, gt⟫_ℝ + (ρt / 2) * ‖y - (run.x t).ofLp P.lastIdx‖ ^ 2 =
        (ρt / 2) * ‖y - ct‖ ^ 2 - (1 / (2 * ρt)) * ‖gt‖ ^ 2 := by
    intro y
    have hdiff : y - ct = (y - (run.x t).ofLp P.lastIdx) + ρt⁻¹ • gt := by
      dsimp only [ct]; abel
    rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    field_simp [hρ_pos.ne']
    ring
  have hmin : IsMinOn (fun y ↦ moreauEnv P.hLast (run.μNN t) y +
      ⟪y - (run.x t).ofLp P.lastIdx, gt⟫_ℝ + (ρt / 2) * ‖y - (run.x t).ofLp P.lastIdx‖ ^ 2)
      Set.univ ((run.x (t + 1)).ofLp P.lastIdx) := by
    intro y _
    have hc := hmin_c (Set.mem_univ y)
    change moreauEnv P.hLast (run.μNN t) ((run.x (t + 1)).ofLp P.lastIdx) +
        ((ρNN : ℝ) / 2) * ‖(run.x (t + 1)).ofLp P.lastIdx - ct‖ ^ 2 ≤
      moreauEnv P.hLast (run.μNN t) y + ((ρNN : ℝ) / 2) * ‖y - ct‖ ^ 2 at hc
    rw [hρ_coe] at hc
    change moreauEnv P.hLast (run.μNN t) ((run.x (t + 1)).ofLp P.lastIdx) +
        ⟪(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx, gt⟫_ℝ +
        (ρt / 2) * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 ≤
      moreauEnv P.hLast (run.μNN t) y + ⟪y - (run.x t).ofLp P.lastIdx, gt⟫_ℝ +
        (ρt / 2) * ‖y - (run.x t).ofLp P.lastIdx‖ ^ 2
    linarith [hquad_id y, hquad_id ((run.x (t + 1)).ofLp P.lastIdx)]
  have hgrad_zero : gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) +
      gt + ρt • ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx) = 0 := by
    have hsm_h := (moreauEnv_properties P.hLast_convex P.hLast_lip (run.μNN_pos hp t)).2.1.1
    have hmin_e : IsMinOn (fun y ↦ (moreauEnv P.hLast (run.μNN t) y : EReal) +
        ((⟪y - (run.x t).ofLp P.lastIdx, gt⟫_ℝ +
          (ρt / 2) * ‖y - (run.x t).ofLp P.lastIdx‖ ^ 2 : ℝ) : EReal))
        Set.univ ((run.x (t + 1)).ofLp P.lastIdx) := fun y hy ↦ by
      have hm : moreauEnv P.hLast (run.μNN t) ((run.x (t + 1)).ofLp P.lastIdx) +
          ⟪(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx, gt⟫_ℝ +
          (ρt / 2) * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 ≤
        moreauEnv P.hLast (run.μNN t) y + ⟪y - (run.x t).ofLp P.lastIdx, gt⟫_ℝ +
          (ρt / 2) * ‖y - (run.x t).ofLp P.lastIdx‖ ^ 2 := hmin hy
      change (moreauEnv P.hLast (run.μNN t) ((run.x (t + 1)).ofLp P.lastIdx) : EReal) +
          ((⟪(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx, gt⟫_ℝ +
            (ρt / 2) * ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 : ℝ) :
              EReal) ≤
        (moreauEnv P.hLast (run.μNN t) y : EReal) +
          ((⟪y - (run.x t).ofLp P.lastIdx, gt⟫_ℝ +
            (ρt / 2) * ‖y - (run.x t).ofLp P.lastIdx‖ ^ 2 : ℝ) : EReal)
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    have hmem := (neg_mem_innerLimitingSubdiff_of_isMinOn_quad
      (h := fun y ↦ (moreauEnv P.hLast (run.μNN t) y : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hmin_e).1
    rw [(innerSubdiff_coe_eq_singleton_of_hasLipschitzGrad hsm_h _).1,
      Set.mem_singleton_iff] at hmem
    calc gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) + gt +
          ρt • ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx)
        = gradient (moreauEnv P.hLast (run.μNN t)) ((run.x (t + 1)).ofLp P.lastIdx) +
          (gt + ρt • ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx)) :=
          add_assoc _ _ _
      _ = -(gt + ρt • ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx)) +
          (gt + ρt • ((run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx)) := by
          rw [← hmem]
      _ = 0 := neg_add_cancel _
  have hsub_lim : ρt • (ct - (run.x (t + 1)).ofLp P.lastIdx) ∈
      VariationalAnalysis.innerLimitingSubdiff (P.h P.lastIdx) (run.xBreve (t + 1)) := by
    have heq : P.h P.lastIdx = fun v ↦ (P.hLast v : EReal) := funext P.h_last
    rw [heq, innerLimitingSubdiff_coe_eq_convexSubdiff P.hLast_convex, ← hρ_coe]
    exact hsub_c
  rw [hμ_coe] at hnorm_c
  exact ⟨hmin, hgrad_zero, hsub_lim, hnorm_c⟩

/-- Along any IPDS-ADMM run with an admissible step-size schedule, every block stationarity set at
the surrogate iterate `(approxPoint (t + 1), z (t + 1))` is nonempty. -/
theorem stationaritySet_approxPoint_nonempty (hp : params.IsAdmissible) (t : ℕ)
    (i : Fin P.n) :
    (P.stationaritySet (run.approxPoint (t + 1)) (run.z (t + 1)) i).Nonempty := by
  by_cases hi : i ∈ initBlocks P.n
  · have hij : i ≠ P.lastIdx := mem_initBlocks_iff.mp hi
    have hcoord : (run.approxPoint (t + 1)).ofLp i = (run.x (t + 1)).ofLp i := by
      rw [approxPoint_def, P.updateBlock_ofLp_ne hij]
    set gi := -(P.cyclicGrad (run.x (t + 1)) (run.x t) (run.z t)
      (penaltySeq run.β₀ params.ξ params.p t) i +
      (params.θ₁ * P.blockLip (penaltySeq run.β₀ params.ξ params.p t) i) •
        ((run.x (t + 1)).ofLp i - (run.x t).ofLp i))
    have hsub : gi ∈ VariationalAnalysis.innerLimitingSubdiff (P.h i) ((run.x (t + 1)).ofLp i) :=
      (neg_mem_innerLimitingSubdiff_of_isMinOn_quad
        (P.h_ne_bot i _) (run.h_ne_top_succ t i) (run.step_init t i hi)).2
    rw [Problem.stationaritySet_def, hcoord]
    exact ⟨gradient (P.f i) ((run.x (t + 1)).ofLp i) + gi + matCLM ((P.A i)ᵀ) (run.z (t + 1)),
      gi, hsub, rfl⟩
  · have hilast : i = P.lastIdx := not_not.mp (mt mem_initBlocks_iff.mpr hi)
    subst hilast
    have hcoord : (run.approxPoint (t + 1)).ofLp P.lastIdx = run.xBreve (t + 1) := by
      rw [approxPoint_def, P.updateBlock_ofLp_self]
    have hsub := (run.step_last_properties hp t).2.2.1
    rw [Problem.stationaritySet_def, hcoord]
    exact ⟨gradient (P.f P.lastIdx) (run.xBreve (t + 1)) + _ +
      matCLM ((P.A P.lastIdx)ᵀ) (run.z (t + 1)), _, hsub, rfl⟩

end IpdsAdmmRun

end Algorithm

end Papers.arxiv_2405_03233

end
