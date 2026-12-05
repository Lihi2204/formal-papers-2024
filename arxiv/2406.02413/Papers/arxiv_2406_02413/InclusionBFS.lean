module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Variance-Reduced Fast
   Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems", arXiv:2406.02413 (v4),
   https://arxiv.org/abs/2406.02413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.CohypomonotoneResolvent
public import Papers.arxiv_2406_02413.AlmostSure
public import Papers.arxiv_2406_02413.Estimators

/-!
# Backward-Forward Splitting Variance-Reduced Methods for Finite-Sum Inclusions

This module formalizes the application of `(VFKM)` to finite-sum non-monotone inclusions
$0 \in G u + T u$ via the Backward-Forward Splitting (BFS) operator in Quoc Tran-Dinh,
*Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems*
(`arXiv:2406.02413v4`), proving zero-set equivalence, resolvent nonexpansiveness, exact BFS
cocoercivity, pointwise identity between `(VRKM4NI)` with loopless-SVRG and `(VFKM)` on the BFS
summands, and sublinear expectation and almost-sure convergence rates under standard Lean axioms.

## Main declarations

- **Problem assumptions and operators** (`as:A4`, `eq:BFS_operator`,
  `subsec:convergence_of_VRKM4NI`): `HasInclusionAssumptions`, `bfsSummand`, `bfsFiniteSumOp`,
  `bfsLipschitzConst`, `fbsResidualOp`.
- **BFS operator properties** (`le:BFS_oper_properties`):
  `le_BFS_oper_properties_a`, `bfs_zero_of_mem_zeroSet`, `le_BFS_oper_properties_b`,
  `le_BFS_oper_properties_c`, `le_BFS_oper_properties_c_of_two_mul_le`,
  `isCocoercive_bfsFiniteSumOp`, `exists_bfsSummand_not_monotone_below_threshold`.
- **Algorithm `(VRKM4NI)` and loopless-SVRG bridge** (`eq:VRKM4NI`, `L1210`):
  `bfsTransferredEstimator`, `IsVRKM4NI`, `bfsTransferredEstimator_sub_exactSOp_eq`,
  `bfsTransferredEstimator_zero_eq_iff`, `isVRKM4NI_iff`, `svrgRef_comp`,
  `bfsTransferredEstimator_svrgSTilde_eq`, `bfsTransferredEstimator_svrg_eq`,
  `isVarianceReducedEstimator_bfs_svrg`.
- **Convergence theorems** (`th:AVFR4NI_convergence`):
  `th_AVFR4NI_convergence_expectation`, `th_AVFR4NI_convergence_expectation_of_mem_zeroSet`,
  `th_AVFR4NI_convergence_ae`, `th_AVFR4NI_svrg_convergence_expectation`,
  `th_AVFR4NI_svrg_convergence_ae`, `th_AVFR4NI_svrg_convergence`.

## Source correspondence

- `AVFR4NE_MOR2025_R2.tex`, `sec:AVFR4NI`: `as:A4`, `eq:BFS_operator`, `eq:BFS_equation`,
  `le:BFS_oper_properties`, `eq:VRKM4NI`, and `th:AVFR4NI_convergence`.
-/

namespace Papers.arxiv_2406_02413

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

public section

/-! ### Problem Assumptions, BFS Operators, and FBS Residual -/

/-- Problem assumptions for the finite-sum monotone inclusion $0 \in G u + T u$:
nonemptiness of $\mathrm{zer}(G + T)$, component cocoercivity parameter $L_g > 0$, nonnegative
maximal co-hypomonotonicity modulus $\nu \ge 0$ of $T$, and the coupling bound $L_g \nu < 1$. -/
structure HasInclusionAssumptions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (Lg ν : ℝ) (G : Fin n → E → E) (T : E → Set E) : Prop where
  /-- The inclusion zero set $\mathrm{zer}(G + T)$ is nonempty. -/
  zeroSet_nonempty :
    (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T)).Nonempty
  /-- The inverse cocoercivity constant $L_g$ is strictly positive. -/
  lg_pos : 0 < Lg
  /-- The co-hypomonotonicity modulus $\nu$ is nonnegative. -/
  nu_nonneg : 0 ≤ ν
  /-- Each component operator $G_i$ is $L_g^{-1}$-cocoercive. -/
  cocoercive_G : ∀ i : Fin n, IsCocoercive Lg⁻¹ (G i)
  /-- The set-valued operator $T$ is maximally $\nu$-co-hypomonotone. -/
  maximal_T : MonotoneOperator.IsMaximalCohypomonotone ν T
  /-- The cocoercivity and co-hypomonotonicity constants satisfy $L_g \nu < 1$. -/
  lg_mul_nu_lt_one : Lg * ν < 1

theorem HasInclusionAssumptions.isAveragedCocoercive_G {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {Lg ν : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) : IsAveragedCocoercive Lg G :=
  IsAveragedCocoercive.of_isCocoercive hA4.lg_pos hA4.cocoercive_G

/-- Component Backward-Forward Splitting (BFS) operator
$\mathcal{G}_{i,\lambda}(x) := G_i(J_{\lambda T} x) + \lambda^{-1}(x - J_{\lambda T} x)$. -/
noncomputable def bfsSummand {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (i : Fin n) : E → E :=
  MonotoneOperator.bfsOp (G i) (MonotoneOperator.resolvent T lam) lam

theorem bfsSummand_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (i : Fin n) :
    bfsSummand G T lam i = fun x ↦
      G i (MonotoneOperator.resolvent T lam x) +
        lam⁻¹ • (x - MonotoneOperator.resolvent T lam x) := by
  rfl

@[simp]
theorem bfsSummand_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (i : Fin n) (x : E) :
    bfsSummand G T lam i x =
      G i (MonotoneOperator.resolvent T lam x) +
        lam⁻¹ • (x - MonotoneOperator.resolvent T lam x) := by
  rfl

theorem bfsSummand_eq_bfsOp {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (i : Fin n) :
    bfsSummand G T lam i =
      MonotoneOperator.bfsOp (G i) (MonotoneOperator.resolvent T lam) lam := by
  rfl

/-- Finite-sum Backward-Forward Splitting (BFS) operator
$\mathcal{G}_\lambda(x) := \frac{1}{n} \sum_{i=0}^{n-1} \mathcal{G}_{i,\lambda}(x)$. -/
noncomputable def bfsFiniteSumOp {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) : E → E :=
  finiteSumOp (bfsSummand G T lam)

theorem bfsFiniteSumOp_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) :
    bfsFiniteSumOp G T lam = finiteSumOp (bfsSummand G T lam) := by
  rfl

@[simp]
theorem bfsFiniteSumOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (x : E) :
    bfsFiniteSumOp G T lam x =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (G i (MonotoneOperator.resolvent T lam x) +
          lam⁻¹ • (x - MonotoneOperator.resolvent T lam x)) := by
  rw [bfsFiniteSumOp_def, finiteSumOp_apply]
  simp_rw [bfsSummand_apply]

theorem bfsFiniteSumOp_eq_bfsOp {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (hn : 0 < n) (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) :
    bfsFiniteSumOp G T lam =
      MonotoneOperator.bfsOp (finiteSumOp G) (MonotoneOperator.resolvent T lam) lam := by
  funext x
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [bfsFiniteSumOp_apply, MonotoneOperator.bfsOp_apply, finiteSumOp_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel_left₀ hn0]

/-- Effective cocoercivity inverse constant
$L := \frac{4(1 - L_g \nu)}{\lambda(4 - L_g \lambda) - 4\nu}$ for the BFS operator. -/
noncomputable def bfsLipschitzConst (Lg ν lam : ℝ) : ℝ :=
  4 * (1 - Lg * ν) / (lam * (4 - Lg * lam) - 4 * ν)

theorem bfsLipschitzConst_def (Lg ν lam : ℝ) :
    bfsLipschitzConst Lg ν lam = 4 * (1 - Lg * ν) / (lam * (4 - Lg * lam) - 4 * ν) := by
  rfl

theorem bfsLipschitzConst_eq_inv_bfsCocoercivityConst (Lg ν lam : ℝ) :
    bfsLipschitzConst Lg ν lam = (MonotoneOperator.bfsCocoercivityConst Lg ν lam)⁻¹ := by
  rw [bfsLipschitzConst_def, MonotoneOperator.bfsCocoercivityConst_inv_eq]

theorem bfsLipschitzConst_pos {Lg ν lam : ℝ} (hLg : 0 < Lg) (hLgν : Lg * ν < 1)
    (hlo : 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg < lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg) :
    0 < bfsLipschitzConst Lg ν lam := by
  rw [bfsLipschitzConst_eq_inv_bfsCocoercivityConst]
  exact inv_pos.mpr (MonotoneOperator.bfsCocoercivityConst_pos hLg hLgν hlo hhi)

theorem bfsLipschitzConst_pos_of_two_mul_le {Lg ν lam : ℝ} (hν : 0 ≤ ν) (hLg : 0 < Lg)
    (hLgν : Lg * ν < 1) (hlam : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg) :
    0 < bfsLipschitzConst Lg ν lam := by
  rw [bfsLipschitzConst_eq_inv_bfsCocoercivityConst]
  exact inv_pos.mpr
    (MonotoneOperator.bfsCocoercivityConst_pos_of_two_mul_le hν hLg hLgν hlam h2ν hhi)

/-- Forward-Backward Splitting (FBS) residual operator
$\mathcal{F}_\lambda(u) := \lambda^{-1}(u - J_{\lambda T}(u - \lambda G u))$. -/
noncomputable def fbsResidualOp {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) : E → E :=
  MonotoneOperator.fbResidual (finiteSumOp G) (MonotoneOperator.resolvent T lam) lam

theorem fbsResidualOp_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) :
    fbsResidualOp G T lam =
      MonotoneOperator.fbResidual (finiteSumOp G) (MonotoneOperator.resolvent T lam) lam := by
  rfl

@[simp]
theorem fbsResidualOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (u : E) :
    fbsResidualOp G T lam u =
      lam⁻¹ • (u - MonotoneOperator.resolvent T lam (u - lam • finiteSumOp G u)) := by
  rfl

theorem fbsResidualOp_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {Lg ν lam : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (hlam : ν < lam) (u : E) :
    fbsResidualOp G T lam u = 0 ↔
      u ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T) := by
  rw [fbsResidualOp_def]
  exact MonotoneOperator.fbResidual_eq_zero_iff_mem_zeroSet hlam_pos.ne'
    (hA4.maximal_T.hasSingleValuedResolvent hlam) u

theorem norm_fbsResidualOp_le_norm_bfsFiniteSumOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (hn : 0 < n) {Lg ν lam : ℝ}
    {G : Fin n → E → E} {T : E → Set E} (hA4 : HasInclusionAssumptions Lg ν G T)
    (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam) (x : E) :
    ‖fbsResidualOp G T lam (MonotoneOperator.resolvent T lam x)‖ ≤
      ‖bfsFiniteSumOp G T lam x‖ := by
  rw [fbsResidualOp_def, bfsFiniteSumOp_eq_bfsOp hn]
  exact MonotoneOperator.norm_fbResidual_le_norm_bfsOp hlam_pos
    (hA4.maximal_T.lipschitzWith_one_resolvent_of_two_mul_le hlam_pos h2ν) x

theorem continuous_fbsResidualOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : 0 < n) {Lg ν lam : ℝ} {G : Fin n → E → E}
    {T : E → Set E} (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam)
    (h2ν : 2 * ν ≤ lam) :
    Continuous (fbsResidualOp G T lam) := by
  have hG_cont : Continuous (finiteSumOp G) := hA4.isAveragedCocoercive_G.continuous_finiteSumOp hn
  have hJ_cont : Continuous (MonotoneOperator.resolvent T lam) :=
    (hA4.maximal_T.lipschitzWith_one_resolvent_of_two_mul_le hlam_pos h2ν).continuous
  simp_rw [fbsResidualOp_def, MonotoneOperator.fbResidual_def]
  exact (continuous_id.sub
    (hJ_cont.comp (continuous_id.sub (continuous_const.smul hG_cont)))).const_smul lam⁻¹

/-! ### Properties of the BFS Operator (`le:BFS_oper_properties`) -/

/-- Zero-set equivalence and nonemptiness for the BFS equation: for $0 < n$, $\lambda > 0$,
and $\nu < \lambda$, $\mathrm{zer}(G + T) = J_{\lambda T}(\mathrm{zer}(\mathcal{G}_\lambda))$
and $\mathrm{zer}(\mathcal{G}_\lambda)$ is nonempty. -/
theorem le_BFS_oper_properties_a {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : 0 < n) {Lg ν lam : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (hlam : ν < lam) :
    MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T) =
      MonotoneOperator.resolvent T lam '' MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam) ∧
      (MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam)).Nonempty := by
  have heq : bfsFiniteSumOp G T lam =
      MonotoneOperator.bfsOp (finiteSumOp G) (MonotoneOperator.resolvent T lam) lam :=
    bfsFiniteSumOp_eq_bfsOp hn G T lam
  have himg :
      MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T) =
        MonotoneOperator.resolvent T lam '' MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam) := by
    rw [heq, MonotoneEquation.zeroSet_def]
    exact MonotoneOperator.zeroSet_opAdd_eq_image_bfsOp_zero (finiteSumOp G)
      (MonotoneOperator.resolvent T lam) hlam_pos.ne'
      (hA4.maximal_T.hasSingleValuedResolvent hlam)
  refine ⟨himg, ?_⟩
  obtain ⟨uStar, huStar⟩ := hA4.zeroSet_nonempty
  rw [himg] at huStar
  rcases huStar with ⟨xStar, hxStar, _⟩
  exact ⟨xStar, hxStar⟩

/-- Explicit anchor conversion from a solution $u^\star \in \mathrm{zer}(G + T)$ of the inclusion
to the BFS zero $x^\star := u^\star - \lambda G u^\star \in \mathrm{zer}(\mathcal{G}_\lambda)$,
satisfying $J_{\lambda T}(x^\star) = u^\star$. -/
theorem bfs_zero_of_mem_zeroSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : 0 < n) {Lg ν lam : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (hlam : ν < lam) {uStar : E}
    (huStar : uStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T)) :
    uStar - lam • finiteSumOp G uStar ∈ MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam) ∧
      MonotoneOperator.resolvent T lam (uStar - lam • finiteSumOp G uStar) = uStar := by
  have h := MonotoneOperator.bfsOp_sub_smul_eq_zero_of_mem_zeroSet (F := finiteSumOp G)
    hlam_pos.ne' (hA4.maximal_T.hasSingleValuedResolvent hlam) huStar
  rw [← bfsFiniteSumOp_eq_bfsOp hn G T lam] at h
  exact ⟨MonotoneEquation.mem_zeroSet_iff.mpr h.2, h.1⟩

/-- Nonexpansiveness of the resolvent $J_{\lambda T}$ when $\lambda > 0$ and $2\nu \le \lambda$. -/
theorem le_BFS_oper_properties_b {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {Lg ν lam : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam) :
    LipschitzWith 1 (MonotoneOperator.resolvent T lam) ∧
      ∀ x y : E,
        ‖MonotoneOperator.resolvent T lam x - MonotoneOperator.resolvent T lam y‖ ≤ ‖x - y‖ := by
  have hlip := hA4.maximal_T.lipschitzWith_one_resolvent_of_two_mul_le hlam_pos h2ν
  exact ⟨hlip, fun x y ↦ by simpa [dist_eq_norm] using hlip.dist_le_mul x y⟩

/-- Exact BFS cocoercivity on the open positivity interval
$\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} < \lambda < \frac{2(1 + \sqrt{1 - L_g \nu})}{L_g}$
with $\lambda > 0$ and $\nu < \lambda$: each $\mathcal{G}_{i,\lambda}$ is $L^{-1}$-cocoercive
for $L = \frac{4(1 - L_g \nu)}{\lambda(4 - L_g \lambda) - 4\nu} > 0$, so the family
$\{\mathcal{G}_{i,\lambda}\}_{i=0}^{n-1}$ satisfies averaged $L^{-1}$-cocoercivity. -/
theorem le_BFS_oper_properties_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} {Lg ν lam : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (hlam : ν < lam)
    (hlo : 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg < lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg) :
    0 < bfsLipschitzConst Lg ν lam ∧
      (∀ i : Fin n, IsCocoercive (bfsLipschitzConst Lg ν lam)⁻¹ (bfsSummand G T lam i)) ∧
      IsAveragedCocoercive (bfsLipschitzConst Lg ν lam) (bfsSummand G T lam) := by
  have hpos : 0 < bfsLipschitzConst Lg ν lam :=
    bfsLipschitzConst_pos hA4.lg_pos hA4.lg_mul_nu_lt_one hlo hhi
  have hcoc : ∀ i : Fin n, IsCocoercive (bfsLipschitzConst Lg ν lam)⁻¹ (bfsSummand G T lam i) := by
    intro i
    rw [bfsLipschitzConst_eq_inv_bfsCocoercivityConst, inv_inv, bfsSummand_eq_bfsOp]
    exact hA4.maximal_T.isCocoercive_bfsOp_resolvent (hA4.cocoercive_G i) hA4.lg_pos
      hA4.lg_mul_nu_lt_one hlam hlam_pos.ne'
  exact ⟨hpos, hcoc, IsAveragedCocoercive.of_isCocoercive hpos hcoc⟩

/-- Specialization of BFS cocoercivity to the regime $2\nu \le \lambda <
\frac{2(1 + \sqrt{1 - L_g \nu})}{L_g}$ with $\lambda > 0$, where the strict lower root bound
$\frac{2(1 - \sqrt{1 - L_g \nu})}{L_g} < \lambda$ holds automatically. -/
theorem le_BFS_oper_properties_c_of_two_mul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {Lg ν lam : ℝ} {G : Fin n → E → E}
    {T : E → Set E} (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam)
    (h2ν : 2 * ν ≤ lam) (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg) :
    0 < bfsLipschitzConst Lg ν lam ∧
      (∀ i : Fin n, IsCocoercive (bfsLipschitzConst Lg ν lam)⁻¹ (bfsSummand G T lam i)) ∧
      IsAveragedCocoercive (bfsLipschitzConst Lg ν lam) (bfsSummand G T lam) :=
  le_BFS_oper_properties_c hA4 hlam_pos (by linarith [hA4.nu_nonneg, h2ν])
    (MonotoneOperator.two_mul_one_sub_sqrt_div_lt_of_two_mul_le hA4.nu_nonneg hA4.lg_pos
      hA4.lg_mul_nu_lt_one hlam_pos h2ν)
    hhi

/-- Cocoercivity of the empirical BFS finite-sum operator `bfsFiniteSumOp G T lam` for $0 < n$. -/
theorem isCocoercive_bfsFiniteSumOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : 0 < n) {Lg ν lam : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (hlam : ν < lam)
    (hlo : 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg < lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg) :
    IsCocoercive (bfsLipschitzConst Lg ν lam)⁻¹ (bfsFiniteSumOp G T lam) :=
  (le_BFS_oper_properties_c hA4 hlam_pos hlam hlo hhi).2.2.isCocoercive_finiteSumOp hn

private lemma isCocoercive_planarSpiralOp_self (a : ℝ) :
    IsCocoercive (a / (a ^ 2 + a ^ 2)) (MonotoneOperator.planarSpiralOp a a) := by
  intro x y
  rw [← MonotoneOperator.planarSpiralOp_sub, MonotoneOperator.inner_planarSpiralOp_self,
    MonotoneOperator.norm_sq_planarSpiralOp]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hden : 0 < a ^ 2 + a ^ 2 := by positivity
    rw [show a / (a ^ 2 + a ^ 2) * ((a ^ 2 + a ^ 2) * ‖x - y‖ ^ 2) = a * ‖x - y‖ ^ 2 by
      field_simp [hden.ne']]

/-- Sharpness witness for the lower BFS threshold on `EuclideanSpace ℝ (Fin 2)`: there exist a
$1$-component problem satisfying `HasInclusionAssumptions` and a step size $\lambda$ in
$(\nu, \frac{2(1 - \sqrt{1 - L_g \nu})}{L_g})$ such that the BFS summand fails to be monotone or
$\beta$-cocoercive for every $\beta \ge 0$. -/
theorem exists_bfsSummand_not_monotone_below_threshold :
    ∃ (ν Lg lam : ℝ)
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (G : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      HasInclusionAssumptions Lg ν G T ∧
      0 < ν ∧ ν < lam ∧
      lam < 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg ∧
      lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg ∧
      ⟪bfsSummand G T lam 0 x₀ - bfsSummand G T lam 0 0, x₀ - 0⟫_ℝ = -(25 / 202) ∧
      ¬ IsMonotoneOperator (bfsSummand G T lam 0) ∧
      ∀ β : ℝ, 0 ≤ β → ¬ IsCocoercive β (bfsSummand G T lam 0) := by
  let ν : ℝ := 1
  let Lg : ℝ := 1 / 2
  let lam : ℝ := 21 / 20
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    MonotoneOperator.opInv (MonotoneOperator.ofFun
      (MonotoneOperator.planarSpiralOp (-1 : ℝ) (1 / 2 : ℝ)))
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    MonotoneOperator.planarSpiralOp (1 / 4 : ℝ) (1 / 4 : ℝ)
  let G : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ F
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hT : MonotoneOperator.IsMaximalCohypomonotone ν T := by
    simpa only [ν, T, neg_neg] using
      MonotoneOperator.isMaximalCohypomonotone_opInv_planarSpiralOp (-1 : ℝ) (1 / 2 : ℝ)
  have hF : IsCocoercive Lg⁻¹ F := by
    simpa only [Lg, show (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2) = (1 / 2 : ℝ)⁻¹ by
      norm_num] using isCocoercive_planarSpiralOp_self (1 / 4)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T) := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨finiteSumOp G 0, MonotoneOperator.mem_ofFun_iff.mpr rfl, 0, ?_, ?_⟩
    · exact (MonotoneOperator.mem_opInv_iff.trans MonotoneOperator.mem_ofFun_iff).mpr
        (MonotoneOperator.planarSpiralOp_zero _ _).symm
    · simp [finiteSumOp_apply, G, F]
  have hA4 : HasInclusionAssumptions Lg ν G T :=
    { zeroSet_nonempty := ⟨0, hzero⟩
      lg_pos := by norm_num [Lg]
      nu_nonneg := by norm_num [ν]
      cocoercive_G := fun _ ↦ hF
      maximal_T := hT
      lg_mul_nu_lt_one := by norm_num [Lg, ν] }
  have hsqrt_lo : Real.sqrt (1 - (1 / 2 : ℝ) * 1) < 59 / 80 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlo : lam < 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg := by
    dsimp only [lam, Lg, ν]; linarith
  have hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg := by
    have hs : 0 ≤ Real.sqrt (1 - (1 / 2 : ℝ) * 1) := Real.sqrt_nonneg _
    dsimp only [lam, Lg, ν]; linarith
  have hJ0 : MonotoneOperator.resolvent T lam 0 = 0 := by
    symm; rw [hT.eq_resolvent_iff (by norm_num [ν, lam])]
    exact ⟨0, (MonotoneOperator.mem_opInv_iff.trans MonotoneOperator.mem_ofFun_iff).mpr
      (MonotoneOperator.planarSpiralOp_zero _ _).symm, by simp⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![80 / 101, 210 / 101]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20 / 101, -(200 / 101)]
  have hJx : MonotoneOperator.resolvent T lam x₀ = z₀ := by
    symm; rw [hT.eq_resolvent_iff (by norm_num [ν, lam])]
    refine ⟨u₀, (MonotoneOperator.mem_opInv_iff.trans MonotoneOperator.mem_ofFun_iff).mpr ?_, ?_⟩
    · ext i; fin_cases i <;> simp [z₀, u₀] <;> norm_num
    · ext i; fin_cases i <;> simp [z₀, u₀, x₀, lam] <;> norm_num
  have hbfs0 : bfsSummand G T lam 0 0 = 0 := by
    rw [bfsSummand_apply, hJ0, sub_zero, smul_zero, add_zero]
    exact MonotoneOperator.planarSpiralOp_zero _ _
  have hbfsx : bfsSummand G T lam 0 x₀ = WithLp.toLp 2 ![-(25 / 202), -(255 / 202)] := by
    rw [bfsSummand_apply, hJx]
    ext i; fin_cases i <;> simp [G, F, z₀, x₀, lam] <;> norm_num
  have hinner : ⟪bfsSummand G T lam 0 x₀ - bfsSummand G T lam 0 0, x₀ - 0⟫_ℝ = -(25 / 202) := by
    rw [hbfsx, hbfs0, sub_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    have hx0 : x₀ 0 = 1 := rfl
    have hx1 : x₀ 1 = 0 := rfl
    simp only [RCLike.inner_apply, conj_trivial, hx0, hx1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hnot_mono : ¬ IsMonotoneOperator (bfsSummand G T lam 0) := by
    intro hmono
    have hge := hmono x₀ 0
    linarith
  exact ⟨ν, Lg, lam, T, G, x₀, hA4, by norm_num [ν], by norm_num [ν, lam], hlo, hhi, hinner,
    hnot_mono, fun β hβ hcoc ↦ hnot_mono (hcoc.isMonotoneOperator hβ)⟩

/-! ### Algorithm `(VRKM4NI)` and Concrete Loopless-SVRG Bridge (`eq:VRKM4NI`) -/

/-- Transferred BFS stochastic estimator
$\widetilde{\mathcal{S}}_\lambda^k := \widetilde{S}_u^k + \lambda^{-1}(x^k - u^k) -
\frac{\gamma_k}{\lambda}(x^{k-1} - u^{k-1})$. -/
noncomputable def bfsTransferredEstimator {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (γ : ℕ → ℝ) (x u sTildeU : ℕ → Ω → E) (k : ℕ) (ω : Ω) : E :=
  sTildeU k ω + lam⁻¹ • (x k ω - u k ω) - (γ k * lam⁻¹) • (xPrev x k ω - xPrev u k ω)

theorem bfsTransferredEstimator_def {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (γ : ℕ → ℝ) (x u sTildeU : ℕ → Ω → E) :
    bfsTransferredEstimator lam γ x u sTildeU = fun k ω ↦
      sTildeU k ω + lam⁻¹ • (x k ω - u k ω) - (γ k * lam⁻¹) • (xPrev x k ω - xPrev u k ω) := by
  rfl

@[simp]
theorem bfsTransferredEstimator_apply {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (γ : ℕ → ℝ) (x u sTildeU : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    bfsTransferredEstimator lam γ x u sTildeU k ω =
      sTildeU k ω + lam⁻¹ • (x k ω - u k ω) - (γ k * lam⁻¹) • (xPrev x k ω - xPrev u k ω) := by
  rfl

/-- Stochastic sequence generated by the backward-forward splitting variance-reduced method:
$u^k = J_{\lambda T}(x^k)$ for all $k, \omega$, and $\{x^k\}$ satisfies `(VFKM)` for the BFS
operator $\mathcal{G}_\lambda$ driven by the transferred estimator
$\widetilde{\mathcal{S}}_\lambda^k$. -/
structure IsVRKM4NI {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {n : ℕ} (G : Fin n → E → E) (T : E → Set E) (lam : ℝ)
    (θ γ η : ℕ → ℝ) (ℱ : Filtration ℕ mΩ) (x u sTildeU : ℕ → Ω → E) : Prop where
  /-- Resolvent relation $u^k = J_{\lambda T}(x^k)$. -/
  u_eq : ∀ k ω, u k ω = MonotoneOperator.resolvent T lam (x k ω)
  /-- Primal `(VFKM)` recursion for $\mathcal{G}_\lambda$ driven by the transferred estimator. -/
  vfkm_x : IsVFKM (bfsFiniteSumOp G T lam) θ γ η ℱ x (bfsTransferredEstimator lam γ x u sTildeU)

private theorem xPrev_resolvent {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → Set E) (lam : ℝ) {x u : ℕ → Ω → E}
    (hu : ∀ m, u m = fun ω ↦ MonotoneOperator.resolvent T lam (x m ω)) (k : ℕ) (ω : Ω) :
    xPrev u k ω = MonotoneOperator.resolvent T lam (xPrev x k ω) := by
  cases k with
  | zero => simp [hu 0]
  | succ m => simp [hu m]

theorem bfsTransferredEstimator_sub_exactSOp_eq {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (γ : ℕ → ℝ)
    {x u sTildeU : ℕ → Ω → E}
    (hu : ∀ m ω', u m ω' = MonotoneOperator.resolvent T lam (x m ω')) (k : ℕ) (ω : Ω) :
    bfsTransferredEstimator lam γ x u sTildeU k ω -
        exactSOp (bfsFiniteSumOp G T lam) γ (fun m ↦ x m ω) k =
      sTildeU k ω - exactSOp (finiteSumOp G) γ (fun m ↦ u m ω) k := by
  have hu' : ∀ m, u m = fun ω' ↦ MonotoneOperator.resolvent T lam (x m ω') :=
    fun m ↦ funext (hu m)
  have hxp_u : xPrev u k ω = MonotoneOperator.resolvent T lam (xPrev x k ω) :=
    xPrev_resolvent T lam hu' k ω
  rw [bfsTransferredEstimator_apply, exactSOp_apply, bfsFiniteSumOp_eq_bfsOp hn,
    MonotoneOperator.bfsOp_apply, MonotoneOperator.bfsOp_apply, exactSOp_apply,
    ← xPrev_apply (x := x), ← xPrev_apply (x := u), ← hu k ω, ← hxp_u, smul_add, smul_smul]
  abel

theorem bfsTransferredEstimator_zero_eq_iff {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (γ : ℕ → ℝ)
    {x u sTildeU : ℕ → Ω → E}
    (hu : ∀ m ω', u m ω' = MonotoneOperator.resolvent T lam (x m ω')) (ω : Ω) :
    bfsTransferredEstimator lam γ x u sTildeU 0 ω =
        exactSOp (bfsFiniteSumOp G T lam) γ (fun m ↦ x m ω) 0 ↔
      sTildeU 0 ω = exactSOp (finiteSumOp G) γ (fun m ↦ u m ω) 0 := by
  have hsub := bfsTransferredEstimator_sub_exactSOp_eq hn G T lam γ hu (sTildeU := sTildeU) 0 ω
  constructor
  · intro h
    rw [h, sub_self] at hsub
    exact sub_eq_zero.mp hsub.symm
  · intro h
    rw [h, sub_self] at hsub
    exact sub_eq_zero.mp hsub

theorem isVRKM4NI_iff {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {n : ℕ} (hn : 0 < n) {G : Fin n → E → E} {T : E → Set E}
    {lam : ℝ} (hJ_cont : Continuous (MonotoneOperator.resolvent T lam))
    {θ γ η : ℕ → ℝ} {ℱ : Filtration ℕ mΩ} {x u sTildeU : ℕ → Ω → E} :
    IsVRKM4NI G T lam θ γ η ℱ x u sTildeU ↔
      (∀ k ω, u k ω = MonotoneOperator.resolvent T lam (x k ω)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (x k)) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (sTildeU k)) ∧
      (∀ ω, sTildeU 0 ω = exactSOp (finiteSumOp G) γ (fun m ↦ u m ω) 0) ∧
      (∀ k ω, x (k + 1) ω = x k ω + θ k • (x k ω - xPrev x k ω) -
        η k • bfsTransferredEstimator lam γ x u sTildeU k ω) := by
  constructor
  · rintro ⟨hu, hV⟩
    have hu_meas : ∀ k, StronglyMeasurable[ℱ k] (u k) := fun k ↦ by
      rw [show u k = fun ω ↦ MonotoneOperator.resolvent T lam (x k ω) from funext (hu k)]
      exact hJ_cont.comp_stronglyMeasurable (hV.adapted_x k)
    refine ⟨hu, hV.adapted_x, fun k ↦ ?_, fun ω ↦ ?_, hV.step⟩
    · have hs_eq : sTildeU k = fun ω ↦
          bfsTransferredEstimator lam γ x u sTildeU k ω -
            lam⁻¹ • (x k ω - u k ω) +
            (γ k * lam⁻¹) • (xPrev x k ω - xPrev u k ω) := by
        ext ω; rw [bfsTransferredEstimator_apply]; abel
      rw [hs_eq]
      have hx1 : StronglyMeasurable[ℱ (k + 1)] (x k) :=
        (hV.adapted_x k).mono (ℱ.mono (Nat.le_succ k))
      have hu1 : StronglyMeasurable[ℱ (k + 1)] (u k) :=
        (hu_meas k).mono (ℱ.mono (Nat.le_succ k))
      have hxp1 : StronglyMeasurable[ℱ (k + 1)] (xPrev x k) :=
        (stronglyMeasurable_xPrev hV.adapted_x k).mono (ℱ.mono (Nat.le_succ k))
      have hup1 : StronglyMeasurable[ℱ (k + 1)] (xPrev u k) :=
        (stronglyMeasurable_xPrev hu_meas k).mono (ℱ.mono (Nat.le_succ k))
      exact ((hV.adapted_sTilde k).sub ((hx1.sub hu1).const_smul _)).add
        ((hxp1.sub hup1).const_smul _)
    · exact (bfsTransferredEstimator_zero_eq_iff hn G T lam γ hu ω).mp (hV.init_sTilde ω)
  · rintro ⟨hu, hx_meas, hs_meas, hs0, hstep⟩
    have hu_meas : ∀ k, StronglyMeasurable[ℱ k] (u k) := fun k ↦ by
      rw [show u k = fun ω ↦ MonotoneOperator.resolvent T lam (x k ω) from funext (hu k)]
      exact hJ_cont.comp_stronglyMeasurable (hx_meas k)
    refine ⟨hu, ⟨hx_meas, fun k ↦ ?_, fun ω ↦ ?_, hstep⟩⟩
    · have hx1 : StronglyMeasurable[ℱ (k + 1)] (x k) :=
        (hx_meas k).mono (ℱ.mono (Nat.le_succ k))
      have hu1 : StronglyMeasurable[ℱ (k + 1)] (u k) :=
        (hu_meas k).mono (ℱ.mono (Nat.le_succ k))
      have hxp1 : StronglyMeasurable[ℱ (k + 1)] (xPrev x k) :=
        (stronglyMeasurable_xPrev hx_meas k).mono (ℱ.mono (Nat.le_succ k))
      have hup1 : StronglyMeasurable[ℱ (k + 1)] (xPrev u k) :=
        (stronglyMeasurable_xPrev hu_meas k).mono (ℱ.mono (Nat.le_succ k))
      change StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ sTildeU k ω +
        lam⁻¹ • (x k ω - u k ω) - (γ k * lam⁻¹) • (xPrev x k ω - xPrev u k ω))
      exact ((hs_meas k).add ((hx1.sub hu1).const_smul _)).sub ((hxp1.sub hup1).const_smul _)
    · exact (bfsTransferredEstimator_zero_eq_iff hn G T lam γ hu ω).mpr (hs0 ω)

theorem svrgRef_comp {Ω E F : Type*} (J : E → F) (x : ℕ → Ω → E) (c : ℕ → Ω → Bool)
    (k : ℕ) (ω : Ω) :
    svrgRef (fun m ω' ↦ J (x m ω')) c k ω = J (svrgRef x c k ω) := by
  induction k with
  | zero => rw [svrgRef_zero, svrgRef_zero]
  | succ m ih =>
    rw [svrgRef_succ, svrgRef_succ]
    cases c (m + 1) ω <;> simp [ih]

theorem bfsTransferredEstimator_svrgSTilde_eq {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (γ : ℕ → ℝ)
    {x u wX wU : ℕ → Ω → E} {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k ω, (B k ω).Nonempty)
    (hu : ∀ m ω', u m ω' = MonotoneOperator.resolvent T lam (x m ω'))
    (hwu : ∀ m ω', wU m ω' = MonotoneOperator.resolvent T lam (wX m ω'))
    (k : ℕ) (ω : Ω) :
    bfsTransferredEstimator lam γ x u (svrgSTilde G γ u wU B) k ω =
      svrgSTilde (bfsSummand G T lam) γ x wX B k ω := by
  have hu' : ∀ m, u m = fun ω' ↦ MonotoneOperator.resolvent T lam (x m ω') :=
    fun m ↦ funext (hu m)
  have hxp_u : xPrev u k ω = MonotoneOperator.resolvent T lam (xPrev x k ω) :=
    xPrev_resolvent T lam hu' k ω
  have hG_w :
      finiteSumOp (bfsSummand G T lam) (wX k ω) =
        finiteSumOp G (wU k ω) + lam⁻¹ • (wX k ω - wU k ω) := by
    rw [← bfsFiniteSumOp_def, bfsFiniteSumOp_eq_bfsOp hn, MonotoneOperator.bfsOp_apply, hwu k ω]
  have hB_w :
      miniBatchAvg (fun i ↦ bfsSummand G T lam i (wX k ω)) (B k ω) =
        miniBatchAvg (fun i ↦ G i (wU k ω)) (B k ω) + lam⁻¹ • (wX k ω - wU k ω) := by
    simp_rw [bfsSummand_apply, ← hwu k ω]
    rw [miniBatchAvg_add, miniBatchAvg_const (hB k ω)]
  have hB_x :
      miniBatchAvg (fun i ↦ bfsSummand G T lam i (x k ω)) (B k ω) =
        miniBatchAvg (fun i ↦ G i (u k ω)) (B k ω) + lam⁻¹ • (x k ω - u k ω) := by
    simp_rw [bfsSummand_apply, ← hu k ω]
    rw [miniBatchAvg_add, miniBatchAvg_const (hB k ω)]
  have hB_xp :
      miniBatchAvg (fun i ↦ bfsSummand G T lam i (xPrev x k ω)) (B k ω) =
        miniBatchAvg (fun i ↦ G i (xPrev u k ω)) (B k ω) +
          lam⁻¹ • (xPrev x k ω - xPrev u k ω) := by
    simp_rw [bfsSummand_apply, ← hxp_u]
    rw [miniBatchAvg_add, miniBatchAvg_const (hB k ω)]
  rw [bfsTransferredEstimator_apply, svrgSTilde_apply, svrgSTilde_apply, hG_w, hB_w, hB_x, hB_xp,
    add_sub_add_right_eq_sub, smul_add, smul_smul]
  abel

theorem bfsTransferredEstimator_svrg_eq {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (G : Fin n → E → E) (T : E → Set E) (lam : ℝ) (γ : ℕ → ℝ)
    {x u : ℕ → Ω → E} (c : ℕ → Ω → Bool) {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k ω, (B k ω).Nonempty)
    (hu : ∀ m ω', u m ω' = MonotoneOperator.resolvent T lam (x m ω'))
    (k : ℕ) (ω : Ω) :
    bfsTransferredEstimator lam γ x u (svrgSTilde G γ u (svrgRef u c) B) k ω =
      svrgSTilde (bfsSummand G T lam) γ x (svrgRef x c) B k ω := by
  refine bfsTransferredEstimator_svrgSTilde_eq hn G T lam γ hB hu (fun m ω' ↦ ?_) k ω
  have hu_eq : u = fun j ω'' ↦ MonotoneOperator.resolvent T lam (x j ω'') := by
    ext j ω''; exact hu j ω''
  rw [hu_eq, svrgRef_comp]

/-- Concrete `(VRKM4NI)` with the loopless-SVRG estimator on $(G, u)$ induces a valid
`IsVarianceReducedEstimator` for the BFS summands `bfsSummand G T lam` on $x$. -/
theorem isVarianceReducedEstimator_bfs_svrg {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 0 < n)
    {Lg ν lam p : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (hlam : ν < lam)
    (hlo : 2 * (1 - Real.sqrt (1 - Lg * ν)) / Lg < lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    {θ γ η : ℕ → ℝ} (hγ : ∀ k, γ k ≠ 1 ∧ |γ k| ≤ 1)
    {x u : ℕ → Ω → E} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Finset (Fin n)}
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hVRKM : IsVRKM4NI G T lam θ γ η ℱ x u (svrgSTilde G γ u (svrgRef u c) B))
    (hx0 : MemLp (x 0) 2 μ) :
    IsVarianceReducedEstimator (bfsSummand G T lam) γ ℱ μ x
      (svrgSTilde (bfsSummand G T lam) γ x (svrgRef x c) B)
      (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
      (svrgDelta (bfsSummand G T lam) γ x (svrgRef x c) b) := by
  have hBFS : IsAveragedCocoercive (bfsLipschitzConst Lg ν lam) (bfsSummand G T lam) :=
    (le_BFS_oper_properties_c hA4 hlam_pos hlam hlo hhi).2.2
  have hB_ne : ∀ k ω, (B k ω).Nonempty := fun k ω ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (hS.B_mem k ω)).2]; exact hS.hb_pos)
  have hest : bfsTransferredEstimator lam γ x u (svrgSTilde G γ u (svrgRef u c) B) =
      svrgSTilde (bfsSummand G T lam) γ x (svrgRef x c) B := by
    ext k ω
    exact bfsTransferredEstimator_svrg_eq hn G T lam γ c hB_ne hVRKM.u_eq k ω
  have hVFKM : IsVFKM (finiteSumOp (bfsSummand G T lam)) θ γ η ℱ x
      (svrgSTilde (bfsSummand G T lam) γ x (svrgRef x c) B) := by
    rw [← bfsFiniteSumOp_def, ← hest]
    exact hVRKM.vfkm_x
  exact isVarianceReducedEstimator_svrg hBFS hγ hS hVFKM hx0

/-- Specialization of `isVarianceReducedEstimator_bfs_svrg` under $2\nu \le \lambda <
\frac{2(1 + \sqrt{1 - L_g \nu})}{L_g}$ with $\lambda > 0$. -/
theorem isVarianceReducedEstimator_bfs_svrg_of_two_mul_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 0 < n)
    {Lg ν lam p : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    {θ γ η : ℕ → ℝ} (hγ : ∀ k, γ k ≠ 1 ∧ |γ k| ≤ 1)
    {x u : ℕ → Ω → E} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Finset (Fin n)}
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hVRKM : IsVRKM4NI G T lam θ γ η ℱ x u (svrgSTilde G γ u (svrgRef u c) B))
    (hx0 : MemLp (x 0) 2 μ) :
    IsVarianceReducedEstimator (bfsSummand G T lam) γ ℱ μ x
      (svrgSTilde (bfsSummand G T lam) γ x (svrgRef x c) B)
      (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
      (svrgDelta (bfsSummand G T lam) γ x (svrgRef x c) b) :=
  isVarianceReducedEstimator_bfs_svrg hn hA4 hlam_pos (by linarith [hA4.nu_nonneg, h2ν])
    (MonotoneOperator.two_mul_one_sub_sqrt_div_lt_of_two_mul_le hA4.nu_nonneg hA4.lg_pos
      hA4.lg_mul_nu_lt_one hlam_pos h2ν)
    hhi hγ hS hVRKM hx0

/-! ### Sublinear Convergence and Iteration Complexity (`th:AVFR4NI_convergence`) -/

private theorem sublinearGamma_abs_le_one {r : ℝ} (hr : 0 < r) (k : ℕ) :
    |sublinearGamma r k| ≤ 1 := by
  rw [sublinearGamma_apply, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

private theorem integrable_resolvent_step_sq {E Ω : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {J : E → E} (hJ_lip : LipschitzWith 1 J) {x u : ℕ → Ω → E}
    (hu : ∀ m ω, u m ω = J (x m ω)) (hx_L2 : ∀ m, MemLp (x m) 2 μ) (k : ℕ) :
    Integrable (fun ω ↦ ‖u (k + 1) ω - u k ω‖ ^ 2) μ := by
  have hx_int : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ := by
    simpa only [Pi.sub_apply] using
      ((hx_L2 (k + 1)).sub (hx_L2 k)).integrable_norm_pow (by norm_num)
  have hu_meas : ∀ m, AEStronglyMeasurable (u m) μ := fun m ↦ by
    rw [show u m = fun ω ↦ J (x m ω) from funext (hu m)]
    exact hJ_lip.continuous.comp_aestronglyMeasurable (hx_L2 m).aestronglyMeasurable
  have hae : AEStronglyMeasurable (fun ω ↦ ‖u (k + 1) ω - u k ω‖ ^ 2) μ :=
    ((hu_meas (k + 1)).sub (hu_meas k)).norm.pow 2
  refine hx_int.mono' hae (Eventually.of_forall fun ω ↦ ?_)
  have hnorm : ‖u (k + 1) ω - u k ω‖ ≤ ‖x (k + 1) ω - x k ω‖ := by
    rw [hu (k + 1) ω, hu k ω]
    simpa [dist_eq_norm] using hJ_lip.dist_le_mul (x (k + 1) ω) (x k ω)
  have hsq : ‖u (k + 1) ω - u k ω‖ ^ 2 ≤ ‖x (k + 1) ω - x k ω‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hsq

private theorem integrable_fbsResidual_sq {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n) {Lg ν lam : ℝ} {G : Fin n → E → E}
    {T : E → Set E} (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam)
    (h2ν : 2 * ν ≤ lam)
    (hBFS : IsAveragedCocoercive (bfsLipschitzConst Lg ν lam) (bfsSummand G T lam))
    {x u : ℕ → Ω → E} (hu : ∀ m ω, u m ω = MonotoneOperator.resolvent T lam (x m ω))
    (hx_L2 : ∀ m, MemLp (x m) 2 μ) (k : ℕ) :
    Integrable (fun ω ↦ ‖fbsResidualOp G T lam (u k ω)‖ ^ 2) μ := by
  have hJ_lip : LipschitzWith 1 (MonotoneOperator.resolvent T lam) :=
    (le_BFS_oper_properties_b hA4 hlam_pos h2ν).1
  have hF_cont : Continuous (fbsResidualOp G T lam) := continuous_fbsResidualOp hn hA4 hlam_pos h2ν
  have hB_int : Integrable (fun ω ↦ ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2) μ :=
    (hBFS.memLp_finiteSumOp (hx_L2 k)).integrable_norm_pow (by norm_num)
  have hcomp_meas : AEStronglyMeasurable (fun ω ↦ ‖fbsResidualOp G T lam (u k ω)‖ ^ 2) μ := by
    rw [show (fun ω ↦ ‖fbsResidualOp G T lam (u k ω)‖ ^ 2) =
        fun ω ↦ ‖fbsResidualOp G T lam (MonotoneOperator.resolvent T lam (x k ω))‖ ^ 2 from
      funext fun ω ↦ by rw [hu k ω]]
    exact ((hF_cont.comp hJ_lip.continuous).comp_aestronglyMeasurable
      (hx_L2 k).aestronglyMeasurable).norm.pow 2
  refine hB_int.mono' hcomp_meas (Eventually.of_forall fun ω ↦ ?_)
  have hnorm : ‖fbsResidualOp G T lam (u k ω)‖ ≤ ‖bfsFiniteSumOp G T lam (x k ω)‖ := by
    rw [hu k ω]
    exact norm_fbsResidualOp_le_norm_bfsFiniteSumOp hn hA4 hlam_pos h2ν (x k ω)
  have hsq : ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ≤ ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hsq

/-- Expectation sublinear convergence rates, summability bounds, and iteration complexity for the
BFS method solving non-monotone finite-sum inclusions on any Hilbert space, covering all four
metrics $\|x^{k+1} - x^k\|^2$, $\|u^{k+1} - u^k\|^2$, $\|\mathcal{G}_\lambda x^k\|^2$, and
$\|\mathcal{F}_\lambda u^k\|^2$. -/
theorem th_AVFR4NI_convergence_expectation {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n)
    {Lg ν lam beta r rho theta thetaHat : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    {xStar x₀ : E} (hxStar : xStar ∈ MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam))
    (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r rho theta thetaHat (bfsLipschitzConst Lg ν lam))
    {x u sTildeBFS : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hu : ∀ k ω, u k ω = MonotoneOperator.resolvent T lam (x k ω))
    (hVFKM : IsVFKM (bfsFiniteSumOp G T lam) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTildeBFS)
    (hVR : IsVarianceReducedEstimator (bfsSummand G T lam) (sublinearGamma r) ℱ μ x sTildeBFS
      rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    (Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable
        (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2)) ∧
    ((∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2))) ∧
      (∀ k : ℕ, ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)))) ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0)) ∧
    ((∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta) *
            ‖x₀ - xStar‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      (∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta) *
            ‖x₀ - xStar‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤ ε ^ 2)) := by
  have hBFS : IsAveragedCocoercive (bfsLipschitzConst Lg ν lam) (bfsSummand G T lam) :=
    (le_BFS_oper_properties_c_of_two_mul_le hA4 hlam_pos h2ν hhi).2.2
  have hJ_lip : LipschitzWith 1 (MonotoneOperator.resolvent T lam) :=
    (le_BFS_oper_properties_b hA4 hlam_pos h2ν).1
  obtain ⟨⟨hdx_sum, hdx_tsum, hG_sum, hG_tsum⟩, ⟨hdx_bigO, hG_bigO⟩,
      ⟨hdx_tend, hG_tend⟩, hcomplex⟩ :=
    th_AVFR4NE_convergence hn hBFS hxStar hr hβ_pos hβ_lt hx0 hVFKM hVR hΔ0
  have hdu_int_le : ∀ k : ℕ,
      ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ := fun k ↦ by
    have hu_int := integrable_resolvent_step_sq hJ_lip hu hVR.memLp_x k
    have hx_int : Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((hVR.memLp_x (k + 1)).sub (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    refine integral_mono hu_int hx_int fun ω ↦ ?_
    have hnorm : ‖u (k + 1) ω - u k ω‖ ≤ ‖x (k + 1) ω - x k ω‖ := by
      rw [hu (k + 1) ω, hu k ω]
      simpa [dist_eq_norm] using hJ_lip.dist_le_mul (x (k + 1) ω) (x k ω)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hF_int_le : ∀ k : ℕ,
      ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ := fun k ↦ by
    have hF_int := integrable_fbsResidual_sq hn hA4 hlam_pos h2ν hBFS hu hVR.memLp_x k
    have hB_int : Integrable (fun ω ↦ ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2) μ :=
      (hBFS.memLp_finiteSumOp (hVR.memLp_x k)).integrable_norm_pow (by norm_num)
    refine integral_mono hF_int hB_int fun ω ↦ ?_
    have hnorm : ‖fbsResidualOp G T lam (u k ω)‖ ≤ ‖bfsFiniteSumOp G T lam (x k ω)‖ := by
      rw [hu k ω]
      exact norm_fbsResidualOp_le_norm_bfsFiniteSumOp hn hA4 hlam_pos h2ν (x k ω)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdu_w_le : ∀ k : ℕ,
      (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ := fun k ↦
    mul_le_mul_of_nonneg_left (hdu_int_le k) (by positivity)
  have hdu_sum : Summable (fun k : ℕ ↦
      (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) :=
    hdx_sum.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) hdu_w_le
  have hdu_tsum : ∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
      sublinearC0 r (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 :=
    (hdu_sum.tsum_le_tsum hdu_w_le hdx_sum).trans hdx_tsum
  have hF_w_le : ∀ k : ℕ,
      (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ := fun k ↦
    mul_le_mul_of_nonneg_left (hF_int_le k) (by positivity)
  have hF_sum : Summable (fun k : ℕ ↦
      (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ) :=
    hG_sum.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) hF_w_le
  have hF_tsum : ∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
      (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
        (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
          2 * sublinearC1 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
        ‖x₀ - xStar‖ ^ 2 :=
    (hF_sum.tsum_le_tsum hF_w_le hG_sum).trans hG_tsum
  have hdu_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hdu_int_le k) (sq_nonneg _)) hdx_tend
  have hF_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hF_int_le k) (sq_nonneg _)) hG_tend
  exact ⟨⟨hdx_sum, hdx_tsum, hdu_sum, hdu_tsum, hG_sum, hG_tsum, hF_sum, hF_tsum⟩,
    ⟨hdx_bigO, fun k ↦ (hdu_int_le k).trans (hdx_bigO k),
      hG_bigO, fun k ↦ (hF_int_le k).trans (hG_bigO k)⟩,
    ⟨hdx_tend, hdu_tend, hG_tend, hF_tend⟩,
    ⟨hcomplex, fun ε hε k hk ↦ (hF_int_le k).trans (hcomplex ε hε k hk)⟩⟩

/-- Expectation convergence theorem expressed directly in terms of an inclusion solution
$u^\star \in \mathrm{zer}(G + T)$, using the canonical BFS anchor
$x^\star = u^\star - \lambda G u^\star$. -/
theorem th_AVFR4NI_convergence_expectation_of_mem_zeroSet {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n)
    {Lg ν lam beta r rho theta thetaHat : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    {uStar x₀ : E}
    (huStar : uStar ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T))
    (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r rho theta thetaHat (bfsLipschitzConst Lg ν lam))
    {x u sTildeBFS : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hu : ∀ k ω, u k ω = MonotoneOperator.resolvent T lam (x k ω))
    (hVFKM : IsVFKM (bfsFiniteSumOp G T lam) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTildeBFS)
    (hVR : IsVarianceReducedEstimator (bfsSummand G T lam) (sublinearGamma r) ℱ μ x sTildeBFS
      rho theta thetaHat delta)
    (hΔ0 : delta 0 =ᵐ[μ] 0) :
    (Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2) ∧
      Summable
        (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2)) ∧
    ((∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2 / ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2 / ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2))) ∧
      (∀ k : ℕ, ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta *
          ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)))) ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0)) ∧
    ((∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta) *
            ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      (∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r rho theta thetaHat (bfsLipschitzConst Lg ν lam) beta) *
            ‖x₀ - (uStar - lam • finiteSumOp G uStar)‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤ ε ^ 2)) :=
  th_AVFR4NI_convergence_expectation hn hA4 hlam_pos h2ν hhi
    (bfs_zero_of_mem_zeroSet hn hA4 hlam_pos (by linarith [hA4.nu_nonneg, h2ν]) huStar).1
    hr hβ_pos hβ_lt hx0 hu hVFKM hVR hΔ0

/-- Almost-sure convergence rates $o(1/k^2)$ for all four residual and step metrics, together with
almost-sure iterate convergence of $\{x^k\}$ into $\mathrm{zer}(\mathcal{G}_\lambda)$ and
$\{u^k\}$ into $\mathrm{zer}(G + T)$ on proper Borel Hilbert spaces. -/
theorem th_AVFR4NI_convergence_ae {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n : ℕ} (hn : 0 < n)
    {Lg ν lam beta r rho theta thetaHat : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r rho theta thetaHat (bfsLipschitzConst Lg ν lam))
    {x u sTildeBFS : ℕ → Ω → E} {delta : ℕ → Ω → ℝ}
    (hu : ∀ k ω, u k ω = MonotoneOperator.resolvent T lam (x k ω))
    (hVFKM : IsVFKM (bfsFiniteSumOp G T lam) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x sTildeBFS)
    (hVR : IsVarianceReducedEstimator (bfsSummand G T lam) (sublinearGamma r) ℱ μ x sTildeBFS
      rho theta thetaHat delta) :
    (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖u (k + 1) ω - u k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖fbsResidualOp G T lam (u k ω)‖ ^ 2) atTop (𝓝 0)) ∧
      (∃ xLim uLim : Ω → E, Measurable xLim ∧ Measurable uLim ∧
        (∀ ω, xLim ω ∈ MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam)) ∧
        (∀ ω, uLim ω = MonotoneOperator.resolvent T lam (xLim ω)) ∧
        (∀ ω, uLim ω ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T)) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω) atTop (𝓝 (uLim ω)))) := by
  have hlam : ν < lam := by linarith [hA4.nu_nonneg, h2ν]
  have hBFS : IsAveragedCocoercive (bfsLipschitzConst Lg ν lam) (bfsSummand G T lam) :=
    (le_BFS_oper_properties_c_of_two_mul_le hA4 hlam_pos h2ν hhi).2.2
  have hJ_lip : LipschitzWith 1 (MonotoneOperator.resolvent T lam) :=
    (le_BFS_oper_properties_b hA4 hlam_pos h2ν).1
  have hne_bfs : (MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam)).Nonempty :=
    (le_BFS_oper_properties_a hn hA4 hlam_pos hlam).2
  obtain ⟨hdx_tend, hG_tend, ⟨xLim, hxLim_meas, hxLim_zero, hxLim_tend⟩⟩ :=
    th_AVFR4NE_as_convergence hn hBFS hne_bfs hr hβ_pos hβ_lt hVFKM hVR
  have hdu_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖u (k + 1) ω - u k ω‖ ^ 2) atTop (𝓝 0) := by
    refine hdx_tend.mono fun ω hω ↦ squeeze_zero
      (fun _ ↦ by positivity) (fun k ↦ ?_) hω
    have hnorm : ‖u (k + 1) ω - u k ω‖ ≤ ‖x (k + 1) ω - x k ω‖ := by
      rw [hu (k + 1) ω, hu k ω]
      simpa [dist_eq_norm] using hJ_lip.dist_le_mul (x (k + 1) ω) (x k ω)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
  have hF_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖fbsResidualOp G T lam (u k ω)‖ ^ 2) atTop (𝓝 0) := by
    refine hG_tend.mono fun ω hω ↦ squeeze_zero
      (fun _ ↦ by positivity) (fun k ↦ ?_) hω
    have hnorm : ‖fbsResidualOp G T lam (u k ω)‖ ≤ ‖bfsFiniteSumOp G T lam (x k ω)‖ := by
      rw [hu k ω]
      exact norm_fbsResidualOp_le_norm_bfsFiniteSumOp hn hA4 hlam_pos h2ν (x k ω)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
  let uLim : Ω → E := fun ω ↦ MonotoneOperator.resolvent T lam (xLim ω)
  have huLim_meas : Measurable uLim := hJ_lip.continuous.measurable.comp hxLim_meas
  have huLim_zero : ∀ ω, uLim ω ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T) := fun ω ↦ by
    have hx0 : bfsFiniteSumOp G T lam (xLim ω) = 0 :=
      MonotoneEquation.mem_zeroSet_iff.mp (hxLim_zero ω)
    rw [bfsFiniteSumOp_eq_bfsOp hn] at hx0
    exact MonotoneOperator.mem_zeroSet_opAdd_of_bfsOp_eq_zero hlam_pos.ne'
      (hA4.maximal_T.hasSingleValuedResolvent hlam) hx0
  have huLim_tend : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω) atTop (𝓝 (uLim ω)) := by
    refine hxLim_tend.mono fun ω hω ↦ ?_
    have hcomp := (hJ_lip.continuous.tendsto (xLim ω)).comp hω
    simpa only [Function.comp_def, ← hu _ ω] using hcomp
  exact ⟨hdx_tend, hdu_tend, hG_tend, hF_tend,
    ⟨xLim, uLim, hxLim_meas, huLim_meas, hxLim_zero, fun _ ↦ rfl,
      huLim_zero, hxLim_tend, huLim_tend⟩⟩

/-- Expectation convergence corollary for `(VRKM4NI)` driven directly by the loopless-SVRG
estimator on $(G, u)$, discharging the variance-reduction and initial-error hypotheses
automatically. -/
theorem th_AVFR4NI_svrg_convergence_expectation {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 0 < n)
    {Lg ν lam p beta r : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    {xStar x₀ : E} (hxStar : xStar ∈ MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam))
    (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
      (bfsLipschitzConst Lg ν lam))
    {x u : ℕ → Ω → E} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Finset (Fin n)}
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hVRKM : IsVRKM4NI G T lam (sublinearTheta r) (sublinearGamma r) (sublinearEta r beta)
      ℱ x u (svrgSTilde G (sublinearGamma r) u (svrgRef u c) B)) :
    (Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable
        (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
              (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
              (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2)) ∧
    ((∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2))) ∧
      (∀ k : ℕ, ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)))) ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0)) ∧
    ((∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta) * ‖x₀ - xStar‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      (∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta) * ‖x₀ - xStar‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤ ε ^ 2)) := by
  have hr0 : 0 < r := by linarith
  have hγ : ∀ k, sublinearGamma r k ≠ 1 ∧ |sublinearGamma r k| ≤ 1 := fun k ↦
    ⟨sublinearGamma_ne_one hr0 k, sublinearGamma_abs_le_one hr0 k⟩
  have hx0_L2 : MemLp (x 0) 2 μ := by
    rw [show x 0 = fun _ ↦ x₀ from funext hx0]
    exact memLp_const x₀
  have hB_ne : ∀ k ω, (B k ω).Nonempty := fun k ω ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (hS.B_mem k ω)).2]; exact hS.hb_pos)
  have hest : bfsTransferredEstimator lam (sublinearGamma r) x u
        (svrgSTilde G (sublinearGamma r) u (svrgRef u c) B) =
      svrgSTilde (bfsSummand G T lam) (sublinearGamma r) x (svrgRef x c) B := by
    ext k ω
    exact bfsTransferredEstimator_svrg_eq hn G T lam (sublinearGamma r) c hB_ne hVRKM.u_eq k ω
  have hVFKM' : IsVFKM (bfsFiniteSumOp G T lam) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x
      (svrgSTilde (bfsSummand G T lam) (sublinearGamma r) x (svrgRef x c) B) := by
    rw [← hest]
    exact hVRKM.vfkm_x
  have hVR := isVarianceReducedEstimator_bfs_svrg_of_two_mul_le hn hA4 hlam_pos h2ν hhi hγ hS hVRKM
    hx0_L2
  have hΔ0 : svrgDelta (bfsSummand G T lam) (sublinearGamma r) x (svrgRef x c) b 0 =ᵐ[μ] 0 :=
    Eventually.of_forall (svrgDelta_zero _ _ _ _ _)
  exact th_AVFR4NI_convergence_expectation hn hA4 hlam_pos h2ν hhi hxStar hr hβ_pos hβ_lt hx0
    hVRKM.u_eq hVFKM' hVR hΔ0

/-- Almost-sure convergence corollary for `(VRKM4NI)` driven directly by the loopless-SVRG
estimator on $(G, u)$ on proper Borel Hilbert spaces, requiring only `MemLp (x 0) 2 μ`. -/
theorem th_AVFR4NI_svrg_convergence_ae {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {n b : ℕ} (hn : 0 < n) {Lg ν lam p beta r : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
      (bfsLipschitzConst Lg ν lam))
    {x u : ℕ → Ω → E} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Finset (Fin n)}
    (hx0 : MemLp (x 0) 2 μ)
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hVRKM : IsVRKM4NI G T lam (sublinearTheta r) (sublinearGamma r) (sublinearEta r beta)
      ℱ x u (svrgSTilde G (sublinearGamma r) u (svrgRef u c) B)) :
    (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖u (k + 1) ω - u k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖fbsResidualOp G T lam (u k ω)‖ ^ 2) atTop (𝓝 0)) ∧
      (∃ xLim uLim : Ω → E, Measurable xLim ∧ Measurable uLim ∧
        (∀ ω, xLim ω ∈ MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam)) ∧
        (∀ ω, uLim ω = MonotoneOperator.resolvent T lam (xLim ω)) ∧
        (∀ ω, uLim ω ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T)) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω) atTop (𝓝 (uLim ω)))) := by
  have hr0 : 0 < r := by linarith
  have hγ : ∀ k, sublinearGamma r k ≠ 1 ∧ |sublinearGamma r k| ≤ 1 := fun k ↦
    ⟨sublinearGamma_ne_one hr0 k, sublinearGamma_abs_le_one hr0 k⟩
  have hB_ne : ∀ k ω, (B k ω).Nonempty := fun k ω ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (hS.B_mem k ω)).2]; exact hS.hb_pos)
  have hest : bfsTransferredEstimator lam (sublinearGamma r) x u
        (svrgSTilde G (sublinearGamma r) u (svrgRef u c) B) =
      svrgSTilde (bfsSummand G T lam) (sublinearGamma r) x (svrgRef x c) B := by
    ext k ω
    exact bfsTransferredEstimator_svrg_eq hn G T lam (sublinearGamma r) c hB_ne hVRKM.u_eq k ω
  have hVFKM' : IsVFKM (bfsFiniteSumOp G T lam) (sublinearTheta r) (sublinearGamma r)
      (sublinearEta r beta) ℱ x
      (svrgSTilde (bfsSummand G T lam) (sublinearGamma r) x (svrgRef x c) B) := by
    rw [← hest]
    exact hVRKM.vfkm_x
  have hVR := isVarianceReducedEstimator_bfs_svrg_of_two_mul_le hn hA4 hlam_pos h2ν hhi hγ hS hVRKM
    hx0
  exact th_AVFR4NI_convergence_ae hn hA4 hlam_pos h2ν hhi hr hβ_pos hβ_lt hVRKM.u_eq hVFKM' hVR

/-- Combined expectation and almost-sure convergence theorem for `(VRKM4NI)` with the
loopless-SVRG estimator on $(G, u)$ over a proper Borel Hilbert space. -/
theorem th_AVFR4NI_svrg_convergence {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {n b : ℕ} (hn : 0 < n)
    {Lg ν lam p beta r : ℝ} {G : Fin n → E → E} {T : E → Set E}
    (hA4 : HasInclusionAssumptions Lg ν G T) (hlam_pos : 0 < lam) (h2ν : 2 * ν ≤ lam)
    (hhi : lam < 2 * (1 + Real.sqrt (1 - Lg * ν)) / Lg)
    {xStar x₀ : E} (hxStar : xStar ∈ MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam))
    (hr : 2 < r) (hβ_pos : 0 < beta)
    (hβ_lt : beta < betaBarSublinear r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
      (bfsLipschitzConst Lg ν lam))
    {x u : ℕ → Ω → E} {c : ℕ → Ω → Bool} {B : ℕ → Ω → Finset (Fin n)}
    (hx0 : ∀ ω, x 0 ω = x₀)
    (hS : IsLooplessSVRG ℱ μ n b p c B)
    (hVRKM : IsVRKM4NI G T lam (sublinearTheta r) (sublinearGamma r) (sublinearEta r beta)
      ℱ x u (svrgSTilde G (sublinearGamma r) u (svrgRef u c) B)) :
    ((Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC0 r (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2) ∧
      Summable
        (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
              (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ) ∧
      (∑' k : ℕ, (2 * (k : ℝ) + r + 3) * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        (r + 2) ^ 2 / (2 * beta ^ 2 * r ^ 2) *
          (sublinearC0 r (bfsLipschitzConst Lg ν lam) beta +
            2 * sublinearC1 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
              (bfsLipschitzConst Lg ν lam) beta / (r - 2)) *
          ‖x₀ - xStar‖ ^ 2)) ∧
    ((∀ k : ℕ, ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ ≤
        sublinearC2 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + r + 2) ^ 2) ∧
      (∀ k : ℕ, ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2))) ∧
      (∀ k : ℕ, ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤
        sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta * ‖x₀ - xStar‖ ^ 2 /
          (beta ^ 2 * ((k : ℝ) + r - 1) * ((k : ℝ) + r + 2)))) ∧
    (Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖u (k + 1) ω - u k ω‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0)) ∧
    ((∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta) * ‖x₀ - xStar‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2 ∂μ ≤ ε ^ 2) ∧
      (∀ ε > 0, ∀ k : ℕ,
        Real.sqrt (sublinearC3 r (svrgRho p) (svrgTheta b p) (svrgThetaHat b p)
          (bfsLipschitzConst Lg ν lam) beta) * ‖x₀ - xStar‖ / (beta * ε) ≤ (k : ℝ) + r - 1 →
          ∫ ω, ‖fbsResidualOp G T lam (u k ω)‖ ^ 2 ∂μ ≤ ε ^ 2))) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖x (k + 1) ω - x k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖u (k + 1) ω - u k ω‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖bfsFiniteSumOp G T lam (x k ω)‖ ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖fbsResidualOp G T lam (u k ω)‖ ^ 2) atTop (𝓝 0)) ∧
      (∃ xLim uLim : Ω → E, Measurable xLim ∧ Measurable uLim ∧
        (∀ ω, xLim ω ∈ MonotoneEquation.zeroSet (bfsFiniteSumOp G T lam)) ∧
        (∀ ω, uLim ω = MonotoneOperator.resolvent T lam (xLim ω)) ∧
        (∀ ω, uLim ω ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun (finiteSumOp G)) T)) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xLim ω))) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω) atTop (𝓝 (uLim ω))))) := by
  have hx0_L2 : MemLp (x 0) 2 μ := by
    rw [show x 0 = fun _ ↦ x₀ from funext hx0]
    exact memLp_const x₀
  exact ⟨th_AVFR4NI_svrg_convergence_expectation hn hA4 hlam_pos h2ν hhi hxStar hr hβ_pos hβ_lt
      hx0 hS hVRKM,
    th_AVFR4NI_svrg_convergence_ae hn hA4 hlam_pos h2ν hhi hr hβ_pos hβ_lt hx0_L2 hS hVRKM⟩

end

end Papers.arxiv_2406_02413
