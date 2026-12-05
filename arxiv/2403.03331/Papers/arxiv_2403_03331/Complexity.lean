module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Bartolomeo Stellato,
   "Verification of first-order methods for parametric quadratic optimization",
   arXiv:2403.03331, https://arxiv.org/abs/2403.03331, DOI:
   https://doi.org/10.1007/s10107-025-02261-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Computability.Complexity.ZeroOneIP
public import Papers.arxiv_2403_03331.Primitives

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Complexity and Unconditional $\mathrm{NP}$-Hardness of Performance Verification

Formalizes the continuous quadratic maximization reduction and unconditional $\mathrm{NP}$-hardness
of the fixed-point performance verification problem `(VP)` from Ranjan and Stellato,
*Verification of First-Order Methods for Parametric Quadratic Optimization* (`arXiv:2403.03331`):

1. **Continuous box-constrained quadratic maximization**: extreme-point characterization of
   `ipCenteredNormSq` on `Set.boxSet 0 1`, compactness and convexity of `ipBoxFeasibleSet I`,
   unconditional existential and `EReal` supremum equivalences with `I.HasSol` for all
   `I : Computability.ZeroOneIPInstance`, guarded real `sSup` equivalences and strict optimality gap
   under `¬ I.HasSol`, and a `0`-variable sharpness witness for `sSup (∅ : Set ℝ)`.
2. **Exact 1-step verification problem reformulation**: direct `(x⁰, y⁰, y¹, q)` constraints
   (`IsIPVerifyFeasible`) and stacked-state `(VP)` embedding (`ipVPMatA`, `ipVPMatB`, `ipVPOp`,
   `ipVPInitSet`, `ipVPParamSet`) with exact `vpResidualSq`, `vpOptVal`, and `IsVerifiedWithin`
   characterizations.
3. **Unconditional Karp reduction and $\mathrm{NP}$-hardness**: canonical finite-data carrier
   `AffineVPInstance`, language `affineVPLanguage`, injective prefix-free unary encoding
   `encodeAffineVP`, polynomial-time reduction `zeroOneIPToAffineVP`, and unconditional
   `Computability.IsNPHard encodeAffineVP affineVPLanguage`.
4. **Concrete `[Nontrivial]` witnesses**: positive and negative `Fin 2` and `ZeroOneIP` witnesses.

## Main declarations

- `sub_half_sq_le_quarter`, `sub_half_sq_eq_quarter_iff`, `quarter_le_sub_half_sq_iff_of_mem_Icc`,
  `ipCenteredNormSq`, `ipCenteredNormSq_eq_sum`, `ipCenteredNormSq_le_of_mem_boxSet`,
  `ipCenteredNormSq_eq_iff_isBinaryVec`, `le_ipCenteredNormSq_iff_isBinaryVec`, `ipBoxFeasibleSet`,
  `mem_ipBoxFeasibleSet_iff_isPQPFeasible`, `isCompact_ipBoxFeasibleSet`,
  `exists_ipBoxFeasibleSet_eq_iff_hasSol`, `exists_ipBoxFeasibleSet_le_iff_hasSol`,
  `sSup_ereal_ipCenteredNormSq_eq_iff_hasSol`, `le_sSup_ereal_ipCenteredNormSq_iff_hasSol`,
  `sSup_ipCenteredNormSq_lt_of_not_hasSol`, `sSup_ipCenteredNormSq_eq_iff_hasSol`,
  `infeasibleZeroVarIP`, `infeasibleZeroVarIP_sSup_sharpness`.
- `IsIPVerifyFeasible`, `norm_sq_sub_eq_ipCenteredNormSq_of_isIPVerifyFeasible`,
  `exists_isIPVerifyFeasible_le_iff_hasSol`, `ipVPMatA`, `ipVPMatB`, `ipVPOp`, `ipVPInitSet`,
  `ipVPParamSet`, `norm_sq_ipVPOp_sub_eq`, `vpResidualSq_ipVPOp_one_sumElim`,
  `vpOptVal_ipVPOp_eq_sSup`, `vpOptVal_ipVPOp_eq_iff_hasSol`,
  `not_hasSol_iff_exists_lt_isVerifiedWithin`, `not_hasSol_iff_exists_pos_lt_isVerifiedWithin`.
- `AffineVPInstance`, `AffineVPInstance.HasExceedingTrajectory`, `affineVPLanguage`,
  `affineVPTokens`, `encodeAffineVP`, `encodeAffineVP_injective`, `zeroOneIPToAffineVP`,
  `zeroOneIPToAffineVP_mem_iff`, `computableInPolyTime_zeroOneIPToAffineVP`,
  `polyTimeManyOneReducible_zeroOneIP_affineVP`, `polyTimeManyOneReducible_threeSAT_affineVP`,
  `polyTimeManyOneReducible_of_inNP_affineVP`, `affineVPLanguage_isNPHard`,
  `ipCenteredNormSq_witness_fin2`, `feasibleFin2IP_vp_witness`, `fractionalInfeasibleIP_vp_witness`,
  `yesWitnessZeroOneIP_mem_affineVP`, `noWitnessZeroOneIP_not_mem_affineVP`,
  `exists_mem_and_not_mem_affineVPLanguage`.

## Source correspondence

Anchored to `perf_verify_qp.tex`:
- `\label{sec:cvx_relaxation}`, `\label{thm:nphard}` (lines 694–707): `AffineVPInstance`,
  `affineVPLanguage`, `encodeAffineVP`, `encodeAffineVP_injective`, `zeroOneIPToAffineVP`,
  `zeroOneIPToAffineVP_mem_iff`, `computableInPolyTime_zeroOneIPToAffineVP`,
  `polyTimeManyOneReducible_zeroOneIP_affineVP`, `affineVPLanguage_isNPHard`.
- `\label{apx:nphard}`, `\label{prob:IP_QPreduction}` (lines 2244–2268):
  `ipCenteredNormSq`, `ipBoxFeasibleSet`, `exists_ipBoxFeasibleSet_le_iff_hasSol`,
  `sSup_ereal_ipCenteredNormSq_eq_iff_hasSol`, `sSup_ipCenteredNormSq_eq_iff_hasSol`,
  `sSup_ipCenteredNormSq_lt_of_not_hasSol`, `infeasibleZeroVarIP_sSup_sharpness`.
- `\label{prob:QPreduction_verifyprob}` (lines 2269–2281): `IsIPVerifyFeasible`,
  `exists_isIPVerifyFeasible_le_iff_hasSol`, `ipVPOp`, `ipVPInitSet`, `ipVPParamSet`,
  `vpOptVal_ipVPOp_eq_iff_hasSol`, `not_hasSol_iff_exists_pos_lt_isVerifiedWithin`.

## Formalization notes

None.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2403_03331

open Optimization PaperLib

private lemma mem_boxSet_pi_iff {d : Type*} {l u x : d → ℝ} :
    x ∈ Set.boxSet l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := Set.mem_boxSet_iff

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) from this Finset.univ
  intro s; refine Finset.induction_on s continuous_const fun i s hi ih ↦ ?_
  have hfn : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
    funext fun _ ↦ Finset.sum_insert hi
  rw [hfn]; exact (hf i).add ih

/-! ### 1. Continuous Box-Constrained Quadratic Maximization -/

section ContinuousRelaxation

/-- On the unit interval `[0, 1]`, `(t - 1 / 2) ^ 2` is bounded above by `1 / 4`. -/
theorem sub_half_sq_le_quarter {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t - 1 / 2) ^ 2 ≤ 1 / 4 := by rcases ht with ⟨h0, h1⟩; nlinarith

/-- For any real `t`, `(t - 1 / 2) ^ 2 = 1 / 4` holds if and only if `t = 0` or `t = 1`. -/
theorem sub_half_sq_eq_quarter_iff {t : ℝ} : (t - 1 / 2) ^ 2 = 1 / 4 ↔ t = 0 ∨ t = 1 := by
  have hfac : (t - 1 / 2) ^ 2 - 1 / 4 = t * (t - 1) := by ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, sub_eq_zero]

/-- On `Set.Icc (0 : ℝ) 1`, `1 / 4 ≤ (t - 1 / 2) ^ 2` holds if and only if `t = 0` or `t = 1`. -/
theorem quarter_le_sub_half_sq_iff_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 / 4 ≤ (t - 1 / 2) ^ 2 ↔ t = 0 ∨ t = 1 :=
  ⟨fun hle ↦ sub_half_sq_eq_quarter_iff.mp (le_antisymm (sub_half_sq_le_quarter ht) hle),
    fun h ↦ (sub_half_sq_eq_quarter_iff.mpr h).ge⟩

/-- Squared Euclidean distance `‖x - (1 / 2) • 1‖_2^2` from the hypercube center `(1 / 2) • 1`. -/
noncomputable def ipCenteredNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (x - fun _ ↦ (1 / 2 : ℝ))‖ ^ 2
lemma ipCenteredNormSq_def {n : ℕ} (x : Fin n → ℝ) :
    ipCenteredNormSq x = ‖WithLp.toLp 2 (x - fun _ ↦ (1 / 2 : ℝ))‖ ^ 2 := rfl

/-- Coordinate sum-of-squares expansion `∑ i, (x i - 1 / 2) ^ 2` of `ipCenteredNormSq x`. -/
theorem ipCenteredNormSq_eq_sum {n : ℕ} (x : Fin n → ℝ) :
    ipCenteredNormSq x = ∑ i : Fin n, (x i - 1 / 2) ^ 2 := by
  rw [ipCenteredNormSq_def, norm_toLp_two_sq_eq_dotProduct]; simp [dotProduct, sq]

@[simp, grind =] lemma ipCenteredNormSq_zero {n : ℕ} :
    ipCenteredNormSq (0 : Fin n → ℝ) = (n : ℝ) / 4 := by
  rw [ipCenteredNormSq_eq_sum]; norm_num; ring

@[simp, grind =] lemma ipCenteredNormSq_one {n : ℕ} :
    ipCenteredNormSq (1 : Fin n → ℝ) = (n : ℝ) / 4 := by
  rw [ipCenteredNormSq_eq_sum]; norm_num; ring

/-- `ipCenteredNormSq x` is always nonnegative. -/
theorem ipCenteredNormSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ ipCenteredNormSq x := sq_nonneg _

/-- Continuity of `ipCenteredNormSq` on `Fin n → ℝ`. -/
theorem continuous_ipCenteredNormSq {n : ℕ} : Continuous (ipCenteredNormSq (n := n)) := by
  rw [funext ipCenteredNormSq_eq_sum]
  exact continuous_sum_univ _ fun i ↦ ((continuous_apply i).sub continuous_const).pow 2

/-- Every binary vector `x : Fin n → ℝ` achieves `ipCenteredNormSq x = (n : ℝ) / 4`. -/
theorem ipCenteredNormSq_of_isBinaryVec {n : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) : ipCenteredNormSq x = (n : ℝ) / 4 := by
  rw [ipCenteredNormSq_eq_sum]
  have hterm : ∀ i : Fin n, (x i - 1 / 2) ^ 2 = 1 / 4 := fun i ↦
    sub_half_sq_eq_quarter_iff.mpr ((UnitCommitment.isBinaryVec_iff x).mp hx i)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- On the unit hypercube `Set.boxSet 0 1`, `ipCenteredNormSq x` is at most `(n : ℝ) / 4`. -/
theorem ipCenteredNormSq_le_of_mem_boxSet {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.boxSet 0 1) :
    ipCenteredNormSq x ≤ (n : ℝ) / 4 := by
  rw [ipCenteredNormSq_eq_sum]
  simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      sub_half_sq_le_quarter (mem_boxSet_pi_iff.mp hx i))

/-- On `Set.boxSet 0 1`, `ipCenteredNormSq x = (n : ℝ) / 4` holds iff `x` is a `{0, 1}`-vector. -/
theorem ipCenteredNormSq_eq_iff_isBinaryVec {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.boxSet 0 1) :
    ipCenteredNormSq x = (n : ℝ) / 4 ↔ UnitCommitment.IsBinaryVec x := by
  refine ⟨fun heq ↦ (UnitCommitment.isBinaryVec_iff x).mpr fun i ↦ ?_,
    ipCenteredNormSq_of_isBinaryVec⟩
  have hgap : ∑ j : Fin n, (1 / 4 - (x j - 1 / 2) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, ← ipCenteredNormSq_eq_sum, heq]
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ 1 / 4 - (x j - 1 / 2) ^ 2 := fun j _ ↦
    sub_nonneg.mpr (sub_half_sq_le_quarter (mem_boxSet_pi_iff.mp hx j))
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hgap i (Finset.mem_univ i)
  exact sub_half_sq_eq_quarter_iff.mp (by linarith)

/-- On `Set.boxSet 0 1`, `(n : ℝ) / 4 ≤ ipCenteredNormSq x` holds iff `x` is a `{0, 1}`-vector. -/
theorem le_ipCenteredNormSq_iff_isBinaryVec {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.boxSet 0 1) :
    (n : ℝ) / 4 ≤ ipCenteredNormSq x ↔ UnitCommitment.IsBinaryVec x :=
  ⟨fun hle ↦ (ipCenteredNormSq_eq_iff_isBinaryVec hx).mp
      (le_antisymm (ipCenteredNormSq_le_of_mem_boxSet hx) hle),
    fun hbin ↦ (ipCenteredNormSq_of_isBinaryVec hbin).ge⟩

/-- Continuous polyhedral-box relaxation `{x ∈ [0, 1]^n | A x = b}` of a `0`-`1` integer program. -/
def ipBoxFeasibleSet (I : Computability.ZeroOneIPInstance) : Set (Fin I.numVars → ℝ) :=
  {x | x ∈ Set.boxSet 0 1 ∧
    ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (I.rhs i : ℝ)}
lemma ipBoxFeasibleSet_def (I : Computability.ZeroOneIPInstance) : ipBoxFeasibleSet I =
    {x | x ∈ Set.boxSet 0 1 ∧
      ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (I.rhs i : ℝ)} := rfl
@[simp, grind =] lemma mem_ipBoxFeasibleSet_iff {I : Computability.ZeroOneIPInstance}
    {x : Fin I.numVars → ℝ} : x ∈ ipBoxFeasibleSet I ↔ x ∈ Set.boxSet 0 1 ∧
      ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) *ᵥ x = fun i ↦ (I.rhs i : ℝ) := Iff.rfl

/-- Bridge expressing `ipBoxFeasibleSet I` via `IsPQPFeasible` box and equality constraints. -/
theorem mem_ipBoxFeasibleSet_iff_isPQPFeasible (I : Computability.ZeroOneIPInstance)
    (x : Fin I.numVars → ℝ) : x ∈ ipBoxFeasibleSet I ↔
      IsPQPFeasible (1 : Matrix (Fin I.numVars) (Fin I.numVars) ℝ)
        (fun i ↦ ((0 : Fin I.numVars → ℝ) i : EReal))
        (fun i ↦ ((1 : Fin I.numVars → ℝ) i : EReal)) x ∧
      IsPQPFeasible ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ))
        (fun i ↦ ((I.rhs i : ℝ) : EReal)) (fun i ↦ ((I.rhs i : ℝ) : EReal)) x := by
  rw [mem_ipBoxFeasibleSet_iff, isPQPFeasible_coe_coe_iff, one_mulVec, isPQPFeasible_eq_iff]

private lemma continuous_mulVec_const {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    Continuous (fun x : n → ℝ ↦ M *ᵥ x) :=
  continuous_pi fun i ↦ continuous_sum_univ _ fun j ↦
    (continuous_const (y := M i j)).mul (continuous_apply j)

private lemma isCompact_boxSet_real {d : Type*} (l u : d → ℝ) :
    IsCompact (Set.boxSet l u) := by
  have heq : Set.boxSet l u = Set.pi Set.univ fun i : d ↦ Set.Icc (l i) (u i) := by
    ext x; rw [Set.mem_boxSet_iff, Set.mem_univ_pi]
    exact forall_congr' fun _ ↦ (Set.mem_Icc).symm
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The continuous polyhedral-box feasible set `ipBoxFeasibleSet I` is compact in `ℝ^n`. -/
theorem isCompact_ipBoxFeasibleSet (I : Computability.ZeroOneIPInstance) :
    IsCompact (ipBoxFeasibleSet I) :=
  (isCompact_boxSet_real 0 1).inter_right (isClosed_eq (continuous_mulVec_const _) continuous_const)

/-- Convexity of the continuous polyhedral-box feasible set `ipBoxFeasibleSet I`. -/
theorem convex_ipBoxFeasibleSet (I : Computability.ZeroOneIPInstance) :
    Convex ℝ (ipBoxFeasibleSet I) := by
  have heq : ipBoxFeasibleSet I =
      pqpFeasibleSet (1 : Matrix (Fin I.numVars) (Fin I.numVars) ℝ)
        (fun i ↦ ((0 : Fin I.numVars → ℝ) i : EReal))
        (fun i ↦ ((1 : Fin I.numVars → ℝ) i : EReal)) ∩
      pqpFeasibleSet ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ))
        (fun i ↦ ((I.rhs i : ℝ) : EReal)) (fun i ↦ ((I.rhs i : ℝ) : EReal)) := by
    ext x; rw [mem_ipBoxFeasibleSet_iff_isPQPFeasible]; rfl
  rw [heq]; exact (convex_pqpFeasibleSet _ _ _).inter (convex_pqpFeasibleSet _ _ _)

/-- Boundedness above of `ipCenteredNormSq '' ipBoxFeasibleSet I`. -/
theorem bddAbove_image_ipCenteredNormSq (I : Computability.ZeroOneIPInstance) :
    BddAbove (ipCenteredNormSq '' ipBoxFeasibleSet I) :=
  ⟨(I.numVars : ℝ) / 4, by rintro _ ⟨x, hx, rfl⟩; exact ipCenteredNormSq_le_of_mem_boxSet hx.1⟩

/-- Weierstrass attainment of `sSup (ipCenteredNormSq '' ipBoxFeasibleSet I)` when nonempty. -/
theorem exists_isMaxOn_ipBoxFeasibleSet {I : Computability.ZeroOneIPInstance}
    (hne : (ipBoxFeasibleSet I).Nonempty) : ∃ x ∈ ipBoxFeasibleSet I,
      IsMaxOn ipCenteredNormSq (ipBoxFeasibleSet I) x ∧
        sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) = ipCenteredNormSq x := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_ipBoxFeasibleSet I).exists_isMaxOn hne
    continuous_ipCenteredNormSq.continuousOn
  refine ⟨x, hx, hmax, le_antisymm (csSup_le (hne.image _) ?_)
    (le_csSup (bddAbove_image_ipCenteredNormSq I) ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨y, hy, rfl⟩; exact hmax hy

/-- Unconditional existential equality equivalence: `ipBoxFeasibleSet I` contains a point achieving
`ipCenteredNormSq x = (I.numVars : ℝ) / 4` if and only if `I.HasSol` holds. -/
theorem exists_ipBoxFeasibleSet_eq_iff_hasSol (I : Computability.ZeroOneIPInstance) :
    (∃ x ∈ ipBoxFeasibleSet I, ipCenteredNormSq x = (I.numVars : ℝ) / 4) ↔ I.HasSol := by
  rw [I.hasSol_iff_binaryVec]
  exact ⟨fun ⟨x, ⟨hxbox, hxeq⟩, hnorm⟩ ↦
      ⟨x, (ipCenteredNormSq_eq_iff_isBinaryVec hxbox).mp hnorm, hxeq⟩,
    fun ⟨x, hxbin, hxeq⟩ ↦
      ⟨x, ⟨mem_boxSet_pi_iff.mpr hxbin.isUnitBoxVec, hxeq⟩, ipCenteredNormSq_of_isBinaryVec hxbin⟩⟩

/-- Unconditional existential threshold equivalence: `ipBoxFeasibleSet I` contains a point with
`(I.numVars : ℝ) / 4 ≤ ipCenteredNormSq x` if and only if `I.HasSol` holds. -/
theorem exists_ipBoxFeasibleSet_le_iff_hasSol (I : Computability.ZeroOneIPInstance) :
    (∃ x ∈ ipBoxFeasibleSet I, (I.numVars : ℝ) / 4 ≤ ipCenteredNormSq x) ↔ I.HasSol := by
  rw [← exists_ipBoxFeasibleSet_eq_iff_hasSol]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦
    ⟨fun hle ↦ le_antisymm (ipCenteredNormSq_le_of_mem_boxSet hx.1) hle, fun h ↦ h.symm.le⟩

/-- Unconditional extended-real optimal-value equivalence: in `EReal` (where `sSup ∅ = ⊥`), the
supremum of `ipCenteredNormSq` over `ipBoxFeasibleSet I` equals `(I.numVars : ℝ) / 4` iff
`I.HasSol` holds, for all `I : Computability.ZeroOneIPInstance`. -/
theorem sSup_ereal_ipCenteredNormSq_eq_iff_hasSol (I : Computability.ZeroOneIPInstance) :
    sSup ((fun x ↦ ((ipCenteredNormSq x : ℝ) : EReal)) '' ipBoxFeasibleSet I) =
      (((I.numVars : ℝ) / 4 : ℝ) : EReal) ↔ I.HasSol := by
  rcases (ipBoxFeasibleSet I).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, sSup_empty]
    refine ⟨fun hbot ↦ absurd hbot.symm (EReal.coe_ne_bot _), fun hsol ↦ ?_⟩
    obtain ⟨x, hx, _⟩ := (exists_ipBoxFeasibleSet_eq_iff_hasSol I).mpr hsol
    rw [hemp] at hx; exact hx.elim
  · obtain ⟨xm, hxm, hmax, _⟩ := exists_isMaxOn_ipBoxFeasibleSet hne
    have hsup : sSup ((fun x ↦ ((ipCenteredNormSq x : ℝ) : EReal)) '' ipBoxFeasibleSet I) =
        ((ipCenteredNormSq xm : ℝ) : EReal) :=
      le_antisymm (sSup_le fun _ ⟨y, hy, he⟩ ↦ he ▸ EReal.coe_le_coe_iff.mpr (hmax hy))
        (le_sSup ⟨xm, hxm, rfl⟩)
    rw [hsup, EReal.coe_eq_coe_iff, ← exists_ipBoxFeasibleSet_eq_iff_hasSol]
    exact ⟨fun h ↦ ⟨xm, hxm, h⟩, fun ⟨x, hx, heq⟩ ↦
      le_antisymm (ipCenteredNormSq_le_of_mem_boxSet hxm.1) (heq ▸ hmax hx)⟩

/-- Unconditional extended-real threshold equivalence for `sSup` over `ipBoxFeasibleSet I`. -/
theorem le_sSup_ereal_ipCenteredNormSq_iff_hasSol (I : Computability.ZeroOneIPInstance) :
    (((I.numVars : ℝ) / 4 : ℝ) : EReal) ≤
      sSup ((fun x ↦ ((ipCenteredNormSq x : ℝ) : EReal)) '' ipBoxFeasibleSet I) ↔ I.HasSol := by
  have hub : sSup ((fun x ↦ ((ipCenteredNormSq x : ℝ) : EReal)) '' ipBoxFeasibleSet I) ≤
      (((I.numVars : ℝ) / 4 : ℝ) : EReal) :=
    sSup_le fun _ ⟨x, hx, he⟩ ↦
      he ▸ EReal.coe_le_coe_iff.mpr (ipCenteredNormSq_le_of_mem_boxSet hx.1)
  rw [← sSup_ereal_ipCenteredNormSq_eq_iff_hasSol]
  exact ⟨fun hle ↦ le_antisymm hub hle, fun heq ↦ heq.symm.le⟩

/-- Unconditional upper bound `sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) ≤ (I.numVars : ℝ) / 4`
in `ℝ`. -/
theorem sSup_ipCenteredNormSq_le (I : Computability.ZeroOneIPInstance) :
    sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) ≤ (I.numVars : ℝ) / 4 := by
  rcases (ipBoxFeasibleSet I).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]; positivity
  · exact csSup_le (hne.image _) fun _ ⟨x, hx, he⟩ ↦ he ▸ ipCenteredNormSq_le_of_mem_boxSet hx.1

/-- Nonnegativity of `sSup (ipCenteredNormSq '' ipBoxFeasibleSet I)`. -/
theorem sSup_ipCenteredNormSq_nonneg (I : Computability.ZeroOneIPInstance) :
    0 ≤ sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) := by
  rcases (ipBoxFeasibleSet I).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · exact (ipCenteredNormSq_nonneg x).trans
      (le_csSup (bddAbove_image_ipCenteredNormSq I) ⟨x, hx, rfl⟩)

/-- Strict optimality gap: whenever `1 ≤ I.numVars` and `¬ I.HasSol`, compactness forces
`sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) < (I.numVars : ℝ) / 4`. -/
theorem sSup_ipCenteredNormSq_lt_of_not_hasSol {I : Computability.ZeroOneIPInstance}
    (hn : 1 ≤ I.numVars) (hnsol : ¬ I.HasSol) :
    sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) < (I.numVars : ℝ) / 4 := by
  rcases (ipBoxFeasibleSet I).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    have hpos : (1 : ℝ) ≤ (I.numVars : ℝ) := Nat.one_le_cast.mpr hn; linarith
  · obtain ⟨xm, hxm, _, hsup⟩ := exists_isMaxOn_ipBoxFeasibleSet hne
    rw [hsup]; refine lt_of_le_of_ne (ipCenteredNormSq_le_of_mem_boxSet hxm.1) fun heq ↦ hnsol ?_
    exact (exists_ipBoxFeasibleSet_eq_iff_hasSol I).mp ⟨xm, hxm, heq⟩

/-- Real `sSup` optimal-value equivalence when `1 ≤ I.numVars` or `(ipBoxFeasibleSet I).Nonempty`.
-/
theorem sSup_ipCenteredNormSq_eq_iff_hasSol {I : Computability.ZeroOneIPInstance}
    (h : 1 ≤ I.numVars ∨ (ipBoxFeasibleSet I).Nonempty) :
    sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) = (I.numVars : ℝ) / 4 ↔ I.HasSol := by
  refine ⟨fun heq ↦ ?_, fun hsol ↦ ?_⟩
  · by_contra hnsol; rcases h with hn | hne
    · exact (sSup_ipCenteredNormSq_lt_of_not_hasSol hn hnsol).ne heq
    · obtain ⟨xm, hxm, _, hsup⟩ := exists_isMaxOn_ipBoxFeasibleSet hne
      exact hnsol ((exists_ipBoxFeasibleSet_eq_iff_hasSol I).mp ⟨xm, hxm, hsup.symm.trans heq⟩)
  · obtain ⟨x, hx, hval⟩ := (exists_ipBoxFeasibleSet_eq_iff_hasSol I).mpr hsol
    exact le_antisymm (sSup_ipCenteredNormSq_le I)
      (hval ▸ le_csSup (bddAbove_image_ipCenteredNormSq I) ⟨x, hx, rfl⟩)

/-- Infeasible `0`-variable `ZeroOneIPInstance` encoding `0 = 1`. -/
def infeasibleZeroVarIP : Computability.ZeroOneIPInstance := ⟨0, 1, fun _ j ↦ j.elim0, fun _ ↦ 1⟩

/-- Sharpness witness at `I.numVars = 0`: `infeasibleZeroVarIP` has `ipBoxFeasibleSet = ∅` and
`¬ HasSol`, yet real `sSup (∅ : Set ℝ) = 0 = 0 / 4`, whereas `EReal` gives `sSup ∅ = ⊥`. -/
theorem infeasibleZeroVarIP_sSup_sharpness :
    infeasibleZeroVarIP.numVars = 0 ∧ ipBoxFeasibleSet infeasibleZeroVarIP = ∅ ∧
      ¬ infeasibleZeroVarIP.HasSol ∧
      sSup (ipCenteredNormSq '' ipBoxFeasibleSet infeasibleZeroVarIP) =
        (infeasibleZeroVarIP.numVars : ℝ) / 4 ∧
      sSup ((fun x ↦ ((ipCenteredNormSq x : ℝ) : EReal)) ''
        ipBoxFeasibleSet infeasibleZeroVarIP) = ⊥ := by
  have hemp : ipBoxFeasibleSet infeasibleZeroVarIP = ∅ := by
    ext x; simp only [mem_ipBoxFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, heq⟩; have h0 := congrFun heq ⟨0, by decide⟩
    have hempty : (Finset.univ : Finset (Fin infeasibleZeroVarIP.numVars)) = ∅ :=
      Finset.card_eq_zero.mp rfl
    simp only [Matrix.mulVec, dotProduct, hempty, Finset.sum_empty] at h0
    dsimp [infeasibleZeroVarIP] at h0; norm_num at h0
  refine ⟨rfl, hemp, fun hsol ↦ ?_, ?_, by rw [hemp, Set.image_empty, sSup_empty]⟩
  · obtain ⟨x, hx, _⟩ := (exists_ipBoxFeasibleSet_eq_iff_hasSol infeasibleZeroVarIP).mpr hsol
    rw [hemp] at hx; exact hx
  · rw [hemp, Set.image_empty, Real.sSup_empty]; norm_num [infeasibleZeroVarIP]

end ContinuousRelaxation

/-! ### 2. Exact Reformulation as a 1-Step Verification Problem `(VP)` -/

section OneStepVerification

/-- Direct constraint predicate for the 1-step verification problem reformulation:
`y¹ = x⁰ - (1 / 2) • q`, `y⁰ = 0`, `q = 1`, `A x⁰ = b`, and `0 ≤ x⁰ ≤ 1`. -/
def IsIPVerifyFeasible (I : Computability.ZeroOneIPInstance)
    (x₀ y₀ y₁ q : Fin I.numVars → ℝ) : Prop :=
  y₁ = x₀ - (1 / 2 : ℝ) • q ∧ y₀ = 0 ∧ q = 1 ∧
    ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) *ᵥ x₀ = (fun i ↦ (I.rhs i : ℝ)) ∧
    x₀ ∈ Set.boxSet 0 1
lemma isIPVerifyFeasible_def (I : Computability.ZeroOneIPInstance)
    (x₀ y₀ y₁ q : Fin I.numVars → ℝ) : IsIPVerifyFeasible I x₀ y₀ y₁ q =
      (y₁ = x₀ - (1 / 2 : ℝ) • q ∧ y₀ = 0 ∧ q = 1 ∧
        ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) *ᵥ x₀ = (fun i ↦ (I.rhs i : ℝ)) ∧
        x₀ ∈ Set.boxSet 0 1) := rfl
@[simp, grind =] lemma isIPVerifyFeasible_iff {I : Computability.ZeroOneIPInstance}
    {x₀ y₀ y₁ q : Fin I.numVars → ℝ} : IsIPVerifyFeasible I x₀ y₀ y₁ q ↔
      y₁ = x₀ - (1 / 2 : ℝ) • q ∧ y₀ = 0 ∧ q = 1 ∧
        ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) *ᵥ x₀ = (fun i ↦ (I.rhs i : ℝ)) ∧
        x₀ ∈ Set.boxSet 0 1 := Iff.rfl

/-- Every feasible tuple `(x₀, y₀, y₁, q)` satisfies `IsAffineStep 1 1 (-(1 / 2) • 1) q x₀ y₁`. -/
theorem isIPVerifyFeasible_isAffineStep {I : Computability.ZeroOneIPInstance}
    {x₀ y₀ y₁ q : Fin I.numVars → ℝ} (h : IsIPVerifyFeasible I x₀ y₀ y₁ q) :
    IsAffineStep (1 : Matrix (Fin I.numVars) (Fin I.numVars) ℝ) 1 (-(1 / 2 : ℝ) • 1) q x₀ y₁ := by
  rw [isAffineStep_iff, one_mulVec, one_mulVec, smul_mulVec, one_mulVec, neg_smul,
    ← sub_eq_add_neg]; exact h.1

/-- On any `IsIPVerifyFeasible I x₀ y₀ y₁ q` tuple, `‖y¹ - y⁰‖_2^2` equals `ipCenteredNormSq x₀`. -/
theorem norm_sq_sub_eq_ipCenteredNormSq_of_isIPVerifyFeasible
    {I : Computability.ZeroOneIPInstance} {x₀ y₀ y₁ q : Fin I.numVars → ℝ}
    (h : IsIPVerifyFeasible I x₀ y₀ y₁ q) :
    ‖WithLp.toLp 2 (y₁ - y₀)‖ ^ 2 = ipCenteredNormSq x₀ := by
  rcases h with ⟨rfl, rfl, rfl, _, _⟩
  rw [sub_zero, ipCenteredNormSq_def]; congr 2; ext j; simp

/-- Exact identification of the direct 1-step verification objective values with
`ipCenteredNormSq '' ipBoxFeasibleSet I`. -/
theorem image_ipVerifyFeasible_eq_image_ipCenteredNormSq (I : Computability.ZeroOneIPInstance) :
    {r : ℝ | ∃ x₀ y₀ y₁ q : Fin I.numVars → ℝ,
      IsIPVerifyFeasible I x₀ y₀ y₁ q ∧ r = ‖WithLp.toLp 2 (y₁ - y₀)‖ ^ 2} =
      ipCenteredNormSq '' ipBoxFeasibleSet I := by
  ext r; refine ⟨fun ⟨x₀, _, _, _, h, hr⟩ ↦ ⟨x₀, ⟨h.2.2.2.2, h.2.2.2.1⟩,
    (norm_sq_sub_eq_ipCenteredNormSq_of_isIPVerifyFeasible h).symm.trans hr.symm⟩, ?_⟩
  rintro ⟨x₀, ⟨hxbox, hxeq⟩, rfl⟩
  have hf : IsIPVerifyFeasible I x₀ 0 (x₀ - (1 / 2 : ℝ) • 1) 1 := ⟨rfl, rfl, rfl, hxeq, hxbox⟩
  exact ⟨x₀, 0, x₀ - (1 / 2 : ℝ) • 1, 1, hf,
    (norm_sq_sub_eq_ipCenteredNormSq_of_isIPVerifyFeasible hf).symm⟩

/-- Unconditional equivalence between achieving `(I.numVars : ℝ) / 4` in the direct 1-step
verification problem and `I.HasSol`. -/
theorem exists_isIPVerifyFeasible_le_iff_hasSol (I : Computability.ZeroOneIPInstance) :
    (∃ x₀ y₀ y₁ q : Fin I.numVars → ℝ, IsIPVerifyFeasible I x₀ y₀ y₁ q ∧
      (I.numVars : ℝ) / 4 ≤ ‖WithLp.toLp 2 (y₁ - y₀)‖ ^ 2) ↔ I.HasSol := by
  rw [← exists_ipBoxFeasibleSet_le_iff_hasSol]
  refine ⟨fun ⟨x₀, _, _, _, h, hle⟩ ↦ ⟨x₀, ⟨h.2.2.2.2, h.2.2.2.1⟩,
    (norm_sq_sub_eq_ipCenteredNormSq_of_isIPVerifyFeasible h) ▸ hle⟩, ?_⟩
  rintro ⟨x₀, ⟨hxbox, hxeq⟩, hle⟩
  have hf : IsIPVerifyFeasible I x₀ 0 (x₀ - (1 / 2 : ℝ) • 1) 1 := ⟨rfl, rfl, rfl, hxeq, hxbox⟩
  exact ⟨x₀, 0, x₀ - (1 / 2 : ℝ) • 1, 1, hf,
    (norm_sq_sub_eq_ipCenteredNormSq_of_isIPVerifyFeasible hf).symm ▸ hle⟩

/-- Block state-transition matrix `[[1, 0], [1, 0]]` on stacked state `(x, y)`. -/
def ipVPMatA (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 1 0
lemma ipVPMatA_def (n : ℕ) : ipVPMatA n = Matrix.fromBlocks 1 0 1 0 := rfl
@[simp, grind =] lemma ipVPMatA_inl_inl (n : ℕ) (i j : Fin n) :
    ipVPMatA n (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl
@[simp, grind =] lemma ipVPMatA_inl_inr (n : ℕ) (i j : Fin n) :
    ipVPMatA n (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp, grind =] lemma ipVPMatA_inr_inl (n : ℕ) (i j : Fin n) :
    ipVPMatA n (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl
@[simp, grind =] lemma ipVPMatA_inr_inr (n : ℕ) (i j : Fin n) :
    ipVPMatA n (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Stacked parameter-input matrix `[[0], [-(1 / 2) • 1]]` for the `(VP)` embedding. -/
noncomputable def ipVPMatB (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.fromRows 0 (-(1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
lemma ipVPMatB_def (n : ℕ) :
    ipVPMatB n = Matrix.fromRows 0 (-(1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl
@[simp, grind =] lemma ipVPMatB_inl (n : ℕ) (i j : Fin n) : ipVPMatB n (Sum.inl i) j = 0 := rfl
@[simp, grind =] lemma ipVPMatB_inr (n : ℕ) (i j : Fin n) :
    ipVPMatB n (Sum.inr i) j = (-(1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := rfl

/-- Canonical affine-step fixed-point operator `T_θ(x, y) = (x, x - (1 / 2) • θ)`. -/
noncomputable def ipVPOp (I : Computability.ZeroOneIPInstance)
    (θ : Fin I.numVars → ℝ) (z : Fin I.numVars ⊕ Fin I.numVars → ℝ) :
    Fin I.numVars ⊕ Fin I.numVars → ℝ :=
  affineStepOp 1 (ipVPMatA I.numVars) (ipVPMatB I.numVars) θ z
lemma ipVPOp_def (I : Computability.ZeroOneIPInstance)
    (θ : Fin I.numVars → ℝ) (z : Fin I.numVars ⊕ Fin I.numVars → ℝ) :
    ipVPOp I θ z = affineStepOp 1 (ipVPMatA I.numVars) (ipVPMatB I.numVars) θ z := rfl

@[simp, grind =] theorem ipVPOp_sumElim (I : Computability.ZeroOneIPInstance)
    (θ x y : Fin I.numVars → ℝ) :
    ipVPOp I θ (Sum.elim x y) = Sum.elim x (x - (1 / 2 : ℝ) • θ) := by
  rw [ipVPOp_def, affineStepOp_one, ipVPMatA_def, ipVPMatB_def, fromBlocks_mulVec, fromRows_mulVec]
  ext (i | i) <;> simp [neg_mulVec, smul_mulVec, sub_eq_add_neg]

/-- Equivalence between `IsAffineStep 1 (ipVPMatA I.numVars) (ipVPMatB I.numVars) θ z z'` and
`z' = ipVPOp I θ z`. -/
theorem isAffineStep_ipVP_iff (I : Computability.ZeroOneIPInstance)
    (θ : Fin I.numVars → ℝ) (z z' : Fin I.numVars ⊕ Fin I.numVars → ℝ) :
    IsAffineStep 1 (ipVPMatA I.numVars) (ipVPMatB I.numVars) θ z z' ↔ z' = ipVPOp I θ z := by
  rw [ipVPOp_def]; exact isAffineStep_iff_eq_affineStepOp
    (by simp : IsUnit (1 : Matrix (Fin I.numVars ⊕ Fin I.numVars) _ ℝ).det) _ _ θ z z'

/-- Polyhedral-box initial iterate set `Z = {(x⁰, y⁰) | 0 ≤ x⁰ ≤ 1, y⁰ = 0, A x⁰ = b}` on
`Fin I.numVars ⊕ Fin I.numVars → ℝ`. -/
def ipVPInitSet (I : Computability.ZeroOneIPInstance) :
    Set (Fin I.numVars ⊕ Fin I.numVars → ℝ) :=
  {z | z ∈ Set.boxSet 0 (Sum.elim 1 0) ∧
    Matrix.fromCols ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) 0 *ᵥ z = fun i ↦ (I.rhs i : ℝ)}
lemma ipVPInitSet_def (I : Computability.ZeroOneIPInstance) : ipVPInitSet I =
    {z | z ∈ Set.boxSet 0 (Sum.elim 1 0) ∧
      Matrix.fromCols ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) 0 *ᵥ z =
        fun i ↦ (I.rhs i : ℝ)} := rfl
@[simp, grind =] lemma mem_ipVPInitSet_iff {I : Computability.ZeroOneIPInstance}
    {z : Fin I.numVars ⊕ Fin I.numVars → ℝ} : z ∈ ipVPInitSet I ↔
      z ∈ Set.boxSet 0 (Sum.elim 1 0) ∧
        Matrix.fromCols ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) 0 *ᵥ z =
          fun i ↦ (I.rhs i : ℝ) := Iff.rfl

/-- Characterization of `ipVPInitSet I` as `Sum.elim x₀ 0` with `x₀ ∈ ipBoxFeasibleSet I`. -/
theorem mem_ipVPInitSet_iff_exists_sumElim (I : Computability.ZeroOneIPInstance)
    (z : Fin I.numVars ⊕ Fin I.numVars → ℝ) :
    z ∈ ipVPInitSet I ↔ ∃ x₀ ∈ ipBoxFeasibleSet I, z = Sum.elim x₀ 0 := by
  rw [mem_ipVPInitSet_iff]; refine ⟨fun ⟨hbox, heq⟩ ↦ ?_, ?_⟩
  · have hz : z = Sum.elim (z ∘ Sum.inl) 0 := by
      ext (j | j); · rfl
      · have hj := mem_boxSet_pi_iff.mp hbox (Sum.inr j); exact le_antisymm hj.2 hj.1
    refine ⟨z ∘ Sum.inl, ⟨mem_boxSet_pi_iff.mpr fun j ↦ mem_boxSet_pi_iff.mp hbox (Sum.inl j),
      by rw [hz, fromCols_mulVec, zero_mulVec, add_zero] at heq; exact heq⟩, hz⟩
  · rintro ⟨x₀, ⟨hxbox, hxeq⟩, rfl⟩
    refine ⟨mem_boxSet_pi_iff.mpr ?_, by rw [fromCols_mulVec, zero_mulVec, add_zero]; exact hxeq⟩
    rintro (j | j); · exact mem_boxSet_pi_iff.mp hxbox j
    · exact ⟨le_rfl, le_rfl⟩

/-- Singleton hypercube parameter set `Θ = {1}` (`q(θ) = 1`) for the `(VP)` embedding. -/
def ipVPParamSet (I : Computability.ZeroOneIPInstance) : Set (Fin I.numVars → ℝ) := {1}
lemma ipVPParamSet_def (I : Computability.ZeroOneIPInstance) : ipVPParamSet I = {1} := rfl
@[simp, grind =] lemma mem_ipVPParamSet_iff {I : Computability.ZeroOneIPInstance}
    {θ : Fin I.numVars → ℝ} : θ ∈ ipVPParamSet I ↔ θ = 1 := Set.mem_singleton_iff

/-- Squared residual norm preservation `‖ipVPOp I θ (x₀, y₀) - (x₀, y₀)‖_2^2 = ‖x₀ - θ/2 - y₀‖_2^2`.
-/
theorem norm_sq_ipVPOp_sub_eq (I : Computability.ZeroOneIPInstance)
    (x₀ y₀ θ : Fin I.numVars → ℝ) :
    ‖WithLp.toLp 2 (ipVPOp I θ (Sum.elim x₀ y₀) - Sum.elim x₀ y₀)‖ ^ 2 =
      ‖WithLp.toLp 2 ((x₀ - (1 / 2 : ℝ) • θ) - y₀)‖ ^ 2 := by
  rw [ipVPOp_sumElim, norm_toLp_two_sq_eq_dotProduct, norm_toLp_two_sq_eq_dotProduct]
  simp [dotProduct, Fintype.sum_sum_type]

/-- At `K = 1`, `vpResidualSq (ipVPOp I) 1 (Sum.elim x₀ 0, 1)` equals `ipCenteredNormSq x₀`. -/
@[grind =] theorem vpResidualSq_ipVPOp_one_sumElim (I : Computability.ZeroOneIPInstance)
    (x₀ : Fin I.numVars → ℝ) :
    vpResidualSq (ipVPOp I) 1 (Sum.elim x₀ 0, 1) = ipCenteredNormSq x₀ := by
  rw [vpResidualSq_mk, Function.iterate_one, Function.iterate_zero_apply,
    norm_sq_ipVPOp_sub_eq, sub_zero, ipCenteredNormSq_def]; congr 2; ext j; simp

/-- Equality between the `(VP)` 1-step residual image and `ipCenteredNormSq '' ipBoxFeasibleSet I`.
-/
theorem image_vpResidualSq_ipVPOp_eq (I : Computability.ZeroOneIPInstance) :
    vpResidualSq (ipVPOp I) 1 '' (ipVPInitSet I ×ˢ ipVPParamSet I) =
      ipCenteredNormSq '' ipBoxFeasibleSet I := by
  ext r; refine ⟨?_, fun ⟨x₀, hx₀, hr⟩ ↦ ⟨(Sum.elim x₀ 0, 1),
    ⟨(mem_ipVPInitSet_iff_exists_sumElim I _).mpr ⟨x₀, hx₀, rfl⟩, mem_ipVPParamSet_iff.mpr rfl⟩,
    (vpResidualSq_ipVPOp_one_sumElim I x₀).trans hr⟩⟩
  rintro ⟨⟨z₀, θ⟩, ⟨hz₀, hθ⟩, rfl⟩
  dsimp only at hz₀ hθ
  obtain ⟨x₀, hx₀, rfl⟩ := (mem_ipVPInitSet_iff_exists_sumElim I z₀).mp hz₀
  rw [mem_ipVPParamSet_iff.mp hθ, vpResidualSq_ipVPOp_one_sumElim]; exact ⟨x₀, hx₀, rfl⟩

/-- Exact identification `vpOptVal = sSup (ipCenteredNormSq '' ipBoxFeasibleSet I)`. -/
theorem vpOptVal_ipVPOp_eq_sSup (I : Computability.ZeroOneIPInstance) :
    vpOptVal (ipVPOp I) (ipVPInitSet I) (ipVPParamSet I) 1 =
      sSup (ipCenteredNormSq '' ipBoxFeasibleSet I) := by
  rw [vpOptVal_def, image_vpResidualSq_ipVPOp_eq]

/-- When `1 ≤ I.numVars` or `(ipBoxFeasibleSet I).Nonempty`,
`vpOptVal = (I.numVars : ℝ) / 4 ↔ I.HasSol`. -/
theorem vpOptVal_ipVPOp_eq_iff_hasSol {I : Computability.ZeroOneIPInstance}
    (h : 1 ≤ I.numVars ∨ (ipBoxFeasibleSet I).Nonempty) :
    vpOptVal (ipVPOp I) (ipVPInitSet I) (ipVPParamSet I) 1 = (I.numVars : ℝ) / 4 ↔ I.HasSol := by
  rw [vpOptVal_ipVPOp_eq_sSup]; exact sSup_ipCenteredNormSq_eq_iff_hasSol h

/-- Unconditional verification characterization of infeasibility: `¬ I.HasSol` holds iff
`IsVerifiedWithin` holds at `K = 1` for some `ε < (I.numVars : ℝ) / 4`. -/
theorem not_hasSol_iff_exists_lt_isVerifiedWithin (I : Computability.ZeroOneIPInstance) :
    ¬ I.HasSol ↔ ∃ ε < (I.numVars : ℝ) / 4,
      IsVerifiedWithin (ipVPOp I) (ipVPInitSet I) (ipVPParamSet I) 1 ε := by
  refine ⟨fun hnsol ↦ ?_, fun ⟨ε, hε, hver⟩ hsol ↦ ?_⟩
  · by_cases hn : 1 ≤ I.numVars
    · have hlt : vpOptVal (ipVPOp I) (ipVPInitSet I) (ipVPParamSet I) 1 < (I.numVars : ℝ) / 4 := by
        rw [vpOptVal_ipVPOp_eq_sSup]; exact sSup_ipCenteredNormSq_lt_of_not_hasSol hn hnsol
      obtain ⟨ε, hε₁, hε₂⟩ := exists_between hlt
      have hbdd : BddAbove (vpResidualSq (ipVPOp I) 1 '' (ipVPInitSet I ×ˢ ipVPParamSet I)) := by
        rw [image_vpResidualSq_ipVPOp_eq]; exact bddAbove_image_ipCenteredNormSq I
      exact ⟨ε, hε₂, (isVerifiedWithin_of_vpOptVal_lt hbdd hε₁).2⟩
    · have hn0 : I.numVars = 0 := by omega
      refine ⟨-1, by rw [hn0]; norm_num, isVerifiedWithin_iff.mpr fun z₀ hz₀ _ _ ↦ ?_⟩
      obtain ⟨x₀, hx₀, _⟩ := (mem_ipVPInitSet_iff_exists_sumElim I z₀).mp hz₀
      have hempty : (Finset.univ : Finset (Fin I.numVars)) = ∅ :=
        Finset.card_eq_zero.mp (by simp [hn0])
      exact (hnsol ((exists_ipBoxFeasibleSet_eq_iff_hasSol I).mp
        ⟨x₀, hx₀, by rw [ipCenteredNormSq_eq_sum, hempty, Finset.sum_empty, hn0]; norm_num⟩)).elim
  · obtain ⟨x₀, hx₀, hval⟩ := (exists_ipBoxFeasibleSet_eq_iff_hasSol I).mpr hsol
    have hle := isVerifiedWithin_iff.mp hver (Sum.elim x₀ 0)
      ((mem_ipVPInitSet_iff_exists_sumElim I _).mpr ⟨x₀, hx₀, rfl⟩) 1 (mem_ipVPParamSet_iff.mpr rfl)
    have hres := vpResidualSq_ipVPOp_one_sumElim I x₀
    rw [vpResidualSq_mk, hval] at hres; linarith

/-- Positive-tolerance verification characterization when `1 ≤ I.numVars`. -/
theorem not_hasSol_iff_exists_pos_lt_isVerifiedWithin {I : Computability.ZeroOneIPInstance}
    (hn : 1 ≤ I.numVars) : ¬ I.HasSol ↔ ∃ ε, 0 < ε ∧ ε < (I.numVars : ℝ) / 4 ∧
      IsVerifiedWithin (ipVPOp I) (ipVPInitSet I) (ipVPParamSet I) 1 ε := by
  refine ⟨fun hnsol ↦ ?_, fun ⟨ε, _, hε, hver⟩ ↦
    (not_hasSol_iff_exists_lt_isVerifiedWithin I).mpr ⟨ε, hε, hver⟩⟩
  have hlt : vpOptVal (ipVPOp I) (ipVPInitSet I) (ipVPParamSet I) 1 < (I.numVars : ℝ) / 4 := by
    rw [vpOptVal_ipVPOp_eq_sSup]; exact sSup_ipCenteredNormSq_lt_of_not_hasSol hn hnsol
  have hnn : 0 ≤ vpOptVal (ipVPOp I) (ipVPInitSet I) (ipVPParamSet I) 1 := by
    rw [vpOptVal_ipVPOp_eq_sSup]; exact sSup_ipCenteredNormSq_nonneg I
  obtain ⟨ε, hε₁, hε₂⟩ := exists_between hlt
  have hbdd : BddAbove (vpResidualSq (ipVPOp I) 1 '' (ipVPInitSet I ×ˢ ipVPParamSet I)) := by
    rw [image_vpResidualSq_ipVPOp_eq]; exact bddAbove_image_ipCenteredNormSq I
  exact ⟨ε, lt_of_le_of_lt hnn hε₁, hε₂, (isVerifiedWithin_of_vpOptVal_lt hbdd hε₁).2⟩

end OneStepVerification

/-! ### 3. Unconditional Karp Polynomial-Time Reduction and `Computability.IsNPHard` -/

/-- Canonical finite-data instance of the affine-step performance verification decision problem
`(VP)` with polyhedral-box initial iterate set, box parameter set, invertible scaled affine step
`((stepDenomPred + 1) • 1) *ᵥ z^{k+1} = stepMatA *ᵥ z^k + stepMatB *ᵥ θ`, horizon `K`, and
rational squared-residual threshold `threshNum / (threshDenomPred + 1)`. -/
structure AffineVPInstance where
  /-- Dimension `d` of the iterate vectors `z^k : Fin stateDim → ℝ`. -/
  stateDim : ℕ
  /-- Number `m` of linear equality constraints on `z⁰`. -/
  numInitRows : ℕ
  /-- Dimension `p` of the parameter vector `θ : Fin paramDim → ℝ`. -/
  paramDim : ℕ
  /-- Iteration horizon `K` of the first-order method. -/
  horizon : ℕ
  /-- Predecessor `s - 1` of the positive step denominator `s = stepDenomPred + 1`. -/
  stepDenomPred : ℕ
  /-- Integer matrix for initial equality constraints `initMat *ᵥ z⁰ = initRhs`. -/
  initMat : Fin numInitRows → Fin stateDim → ℤ
  /-- Integer right-hand side vector for `initMat *ᵥ z⁰ = initRhs`. -/
  initRhs : Fin numInitRows → ℤ
  /-- Integer coordinatewise lower bounds on `z⁰`. -/
  initLower : Fin stateDim → ℤ
  /-- Integer coordinatewise upper bounds on `z⁰`. -/
  initUpper : Fin stateDim → ℤ
  /-- Integer coordinatewise lower bounds on `θ`. -/
  paramLower : Fin paramDim → ℤ
  /-- Integer coordinatewise upper bounds on `θ`. -/
  paramUpper : Fin paramDim → ℤ
  /-- Integer state-transition matrix `stepMatA` of the affine update. -/
  stepMatA : Fin stateDim → Fin stateDim → ℤ
  /-- Integer parameter-input matrix `stepMatB` of the affine update. -/
  stepMatB : Fin stateDim → Fin paramDim → ℤ
  /-- Integer numerator of the rational squared-residual threshold `τ`. -/
  threshNum : ℤ
  /-- Predecessor of the positive denominator `threshDenomPred + 1` of `τ`. -/
  threshDenomPred : ℕ
  deriving DecidableEq

/-- Extensionality for `AffineVPInstance`. -/
@[ext] theorem AffineVPInstance.ext {V₁ V₂ : AffineVPInstance}
    (hd : V₁.stateDim = V₂.stateDim) (hm : V₁.numInitRows = V₂.numInitRows)
    (hp : V₁.paramDim = V₂.paramDim) (hK : V₁.horizon = V₂.horizon)
    (hs : V₁.stepDenomPred = V₂.stepDenomPred) (hIM : HEq V₁.initMat V₂.initMat)
    (hIR : HEq V₁.initRhs V₂.initRhs) (hIL : HEq V₁.initLower V₂.initLower)
    (hIU : HEq V₁.initUpper V₂.initUpper) (hPL : HEq V₁.paramLower V₂.paramLower)
    (hPU : HEq V₁.paramUpper V₂.paramUpper) (hSA : HEq V₁.stepMatA V₂.stepMatA)
    (hSB : HEq V₁.stepMatB V₂.stepMatB) (htN : V₁.threshNum = V₂.threshNum)
    (htD : V₁.threshDenomPred = V₂.threshDenomPred) : V₁ = V₂ := by
  cases V₁; cases V₂; simp only at *
  subst hd; subst hm; subst hp; subst hK; subst hs; subst htN; subst htD
  cases hIM; cases hIR; cases hIL; cases hIU; cases hPL; cases hPU; cases hSA; cases hSB; rfl

namespace AffineVPInstance

/-- Rational squared-residual threshold `(V.threshNum : ℝ) / ((V.threshDenomPred : ℝ) + 1)`. -/
noncomputable def threshold (V : AffineVPInstance) : ℝ :=
  (V.threshNum : ℝ) / ((V.threshDenomPred : ℝ) + 1)
lemma threshold_def (V : AffineVPInstance) :
    V.threshold = (V.threshNum : ℝ) / ((V.threshDenomPred : ℝ) + 1) := rfl

/-- Initial iterate set `Z ⊆ ℝ^{V.stateDim}` defined by box and linear equality constraints. -/
def initSet (V : AffineVPInstance) : Set (Fin V.stateDim → ℝ) :=
  {z₀ | z₀ ∈ Set.boxSet (fun j ↦ (V.initLower j : ℝ)) (fun j ↦ (V.initUpper j : ℝ)) ∧
    ((Matrix.of V.initMat).map (Int.cast : ℤ → ℝ)) *ᵥ z₀ = fun i ↦ (V.initRhs i : ℝ)}
lemma initSet_def (V : AffineVPInstance) : V.initSet =
    {z₀ | z₀ ∈ Set.boxSet (fun j ↦ (V.initLower j : ℝ)) (fun j ↦ (V.initUpper j : ℝ)) ∧
      ((Matrix.of V.initMat).map (Int.cast : ℤ → ℝ)) *ᵥ z₀ = fun i ↦ (V.initRhs i : ℝ)} := rfl
@[simp, grind =] lemma mem_initSet_iff {V : AffineVPInstance} {z₀ : Fin V.stateDim → ℝ} :
    z₀ ∈ V.initSet ↔ z₀ ∈ Set.boxSet (fun j ↦ (V.initLower j : ℝ)) (fun j ↦ (V.initUpper j : ℝ)) ∧
      ((Matrix.of V.initMat).map (Int.cast : ℤ → ℝ)) *ᵥ z₀ = fun i ↦ (V.initRhs i : ℝ) := Iff.rfl

/-- Parameter hypercube `Θ ⊆ ℝ^{V.paramDim}`. -/
def paramSet (V : AffineVPInstance) : Set (Fin V.paramDim → ℝ) :=
  Set.boxSet (fun j ↦ (V.paramLower j : ℝ)) (fun j ↦ (V.paramUpper j : ℝ))
lemma paramSet_def (V : AffineVPInstance) :
    V.paramSet = Set.boxSet (fun j ↦ (V.paramLower j : ℝ)) (fun j ↦ (V.paramUpper j : ℝ)) := rfl
@[simp, grind =] lemma mem_paramSet_iff {V : AffineVPInstance} {θ : Fin V.paramDim → ℝ} :
    θ ∈ V.paramSet ↔
      θ ∈ Set.boxSet (fun j ↦ (V.paramLower j : ℝ)) (fun j ↦ (V.paramUpper j : ℝ)) := Iff.rfl

/-- Invertible left-hand matrix `((V.stepDenomPred : ℝ) + 1) • 1` of `V`'s affine step. -/
def stepMatD (V : AffineVPInstance) : Matrix (Fin V.stateDim) (Fin V.stateDim) ℝ :=
  ((V.stepDenomPred : ℝ) + 1) • 1
lemma stepMatD_def (V : AffineVPInstance) : V.stepMatD = ((V.stepDenomPred : ℝ) + 1) • 1 := rfl

/-- `V.stepMatD` always has invertible determinant. -/
theorem isUnit_det_stepMatD (V : AffineVPInstance) : IsUnit V.stepMatD.det := by
  rw [stepMatD_def, det_smul, det_one, mul_one]
  exact IsUnit.pow _ (by positivity : (0 : ℝ) < (V.stepDenomPred : ℝ) + 1).ne'.isUnit

/-- Parametric affine-step operator `affineStepOp V.stepMatD A B θ z` of `V`. -/
noncomputable def stepOp (V : AffineVPInstance) (θ : Fin V.paramDim → ℝ)
    (z : Fin V.stateDim → ℝ) : Fin V.stateDim → ℝ :=
  affineStepOp V.stepMatD ((Matrix.of V.stepMatA).map (Int.cast : ℤ → ℝ))
    ((Matrix.of V.stepMatB).map (Int.cast : ℤ → ℝ)) θ z
lemma stepOp_def (V : AffineVPInstance) (θ : Fin V.paramDim → ℝ) (z : Fin V.stateDim → ℝ) :
    V.stepOp θ z = affineStepOp V.stepMatD ((Matrix.of V.stepMatA).map (Int.cast : ℤ → ℝ))
      ((Matrix.of V.stepMatB).map (Int.cast : ℤ → ℝ)) θ z := rfl

/-- Explicit scalar-inverse evaluation of `V.stepOp θ z`. -/
theorem stepOp_eq_inv_smul (V : AffineVPInstance) (θ : Fin V.paramDim → ℝ)
    (z : Fin V.stateDim → ℝ) : V.stepOp θ z = ((V.stepDenomPred : ℝ) + 1)⁻¹ •
      (((Matrix.of V.stepMatA).map (Int.cast : ℤ → ℝ)) *ᵥ z +
        ((Matrix.of V.stepMatB).map (Int.cast : ℤ → ℝ)) *ᵥ θ) := by
  have hpos : (0 : ℝ) < (V.stepDenomPred : ℝ) + 1 := by positivity
  symm; rw [stepOp_def, ← isAffineStep_iff_eq_affineStepOp V.isUnit_det_stepMatD, isAffineStep_iff,
    stepMatD_def, smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Equivalence between `IsAffineStep` and `y = V.stepOp θ x`. -/
theorem isAffineStep_iff_eq_stepOp (V : AffineVPInstance) (θ : Fin V.paramDim → ℝ)
    (x y : Fin V.stateDim → ℝ) :
    IsAffineStep V.stepMatD ((Matrix.of V.stepMatA).map (Int.cast : ℤ → ℝ))
      ((Matrix.of V.stepMatB).map (Int.cast : ℤ → ℝ)) θ x y ↔ y = V.stepOp θ x := by
  rw [stepOp_def]; exact isAffineStep_iff_eq_affineStepOp V.isUnit_det_stepMatD _ _ θ x y

private lemma isCompact_initSet (V : AffineVPInstance) : IsCompact V.initSet :=
  (isCompact_boxSet_real _ _).inter_right (isClosed_eq (continuous_mulVec_const _) continuous_const)

private lemma continuous_iterate_stepOp (V : AffineVPInstance) (k : ℕ) :
    Continuous (fun p : (Fin V.stateDim → ℝ) × (Fin V.paramDim → ℝ) ↦ (V.stepOp p.2)^[k] p.1) := by
  induction k with
  | zero => exact continuous_fst
  | succ k ih =>
    have hstep : (fun p : (Fin V.stateDim → ℝ) × (Fin V.paramDim → ℝ) ↦
        (V.stepOp p.2)^[k + 1] p.1) = fun p ↦ ((V.stepDenomPred : ℝ) + 1)⁻¹ •
          (((Matrix.of V.stepMatA).map (Int.cast : ℤ → ℝ)) *ᵥ ((V.stepOp p.2)^[k] p.1) +
            ((Matrix.of V.stepMatB).map (Int.cast : ℤ → ℝ)) *ᵥ p.2) := by
      ext p i; rw [Function.iterate_succ_apply', V.stepOp_eq_inv_smul]
    rw [hstep]
    exact (((continuous_mulVec_const _).comp ih).add
      ((continuous_mulVec_const _).comp continuous_snd)).const_smul (((V.stepDenomPred : ℝ) + 1)⁻¹)

private lemma continuous_vpResidualSq (V : AffineVPInstance) :
    Continuous (vpResidualSq V.stepOp V.horizon) := by
  have hfun : vpResidualSq V.stepOp V.horizon =
      fun p : (Fin V.stateDim → ℝ) × (Fin V.paramDim → ℝ) ↦ ∑ i : Fin V.stateDim,
        (((V.stepOp p.2)^[V.horizon] p.1 - (V.stepOp p.2)^[V.horizon - 1] p.1) i) ^ 2 := by
    ext p; rw [vpResidualSq_def, norm_toLp_two_sq_eq_dotProduct]; simp [dotProduct, sq]
  rw [hfun]
  have hdiff := (V.continuous_iterate_stepOp V.horizon).sub
    (V.continuous_iterate_stepOp (V.horizon - 1))
  exact continuous_sum_univ _ fun i ↦ ((continuous_apply i).comp hdiff).pow 2

/-- Decision predicate for `(VP)`: existence of a feasible trajectory with squared residual
at least `V.threshold`. -/
def HasExceedingTrajectory (V : AffineVPInstance) : Prop :=
  ∃ z₀ ∈ V.initSet, ∃ θ ∈ V.paramSet, V.threshold ≤ vpResidualSq V.stepOp V.horizon (z₀, θ)
lemma hasExceedingTrajectory_def (V : AffineVPInstance) : V.HasExceedingTrajectory =
    (∃ z₀ ∈ V.initSet, ∃ θ ∈ V.paramSet,
      V.threshold ≤ vpResidualSq V.stepOp V.horizon (z₀, θ)) := rfl
@[simp, grind =] lemma hasExceedingTrajectory_iff {V : AffineVPInstance} :
    V.HasExceedingTrajectory ↔ ∃ z₀ ∈ V.initSet, ∃ θ ∈ V.paramSet,
      V.threshold ≤ vpResidualSq V.stepOp V.horizon (z₀, θ) := Iff.rfl

/-- Trajectory-constrained `(VP)` characterization of `V.HasExceedingTrajectory`. -/
theorem hasExceedingTrajectory_iff_isFOMTrajectory (V : AffineVPInstance) :
    V.HasExceedingTrajectory ↔ ∃ (z : ℕ → Fin V.stateDim → ℝ) (θ : Fin V.paramDim → ℝ),
      z 0 ∈ V.initSet ∧ θ ∈ V.paramSet ∧ IsFOMTrajectory V.stepOp θ V.horizon z ∧
        V.threshold ≤ ‖WithLp.toLp 2 (z V.horizon - z (V.horizon - 1))‖ ^ 2 := by
  rw [hasExceedingTrajectory_iff]; refine ⟨fun ⟨z₀, hz₀, θ, hθ, hle⟩ ↦
    ⟨fun k ↦ (V.stepOp θ)^[k] z₀, θ, hz₀, hθ, isFOMTrajectory_iterate _ θ V.horizon z₀, hle⟩, ?_⟩
  rintro ⟨z, θ, hz₀, hθ, htraj, hle⟩; refine ⟨z 0, hz₀, θ, hθ, ?_⟩
  rwa [vpResidualSq_mk, ← eq_iterate_of_isFOMTrajectory htraj V.horizon le_rfl,
    ← eq_iterate_of_isFOMTrajectory htraj (V.horizon - 1) (Nat.sub_le V.horizon 1)]

/-- Primitive `IsAffineStep` characterization of `V.HasExceedingTrajectory`. -/
theorem hasExceedingTrajectory_iff_isAffineStep (V : AffineVPInstance) :
    V.HasExceedingTrajectory ↔ ∃ (z : ℕ → Fin V.stateDim → ℝ) (θ : Fin V.paramDim → ℝ),
      z 0 ∈ V.initSet ∧ θ ∈ V.paramSet ∧
        (∀ k < V.horizon, IsAffineStep V.stepMatD
          ((Matrix.of V.stepMatA).map (Int.cast : ℤ → ℝ))
          ((Matrix.of V.stepMatB).map (Int.cast : ℤ → ℝ)) θ (z k) (z (k + 1))) ∧
        V.threshold ≤ ‖WithLp.toLp 2 (z V.horizon - z (V.horizon - 1))‖ ^ 2 := by
  rw [hasExceedingTrajectory_iff_isFOMTrajectory]
  exact exists_congr fun z ↦ exists_congr fun θ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ by
      rw [isFOMTrajectory_iff]
      exact forall₂_congr fun k _ ↦ (V.isAffineStep_iff_eq_stepOp θ (z k) (z (k + 1))).symm

/-- Unconditional `EReal` optimal-value equivalence (`OPT(VP) ≥ τ`) for `V.HasExceedingTrajectory`.
-/
theorem hasExceedingTrajectory_iff_le_sSup_ereal (V : AffineVPInstance) :
    V.HasExceedingTrajectory ↔ (V.threshold : EReal) ≤
      sSup ((fun p ↦ ((vpResidualSq V.stepOp V.horizon p : ℝ) : EReal)) ''
        (V.initSet ×ˢ V.paramSet)) := by
  rcases (V.initSet ×ˢ V.paramSet).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, sSup_empty]
    refine ⟨fun ⟨z₀, hz₀, θ, hθ, _⟩ ↦ ?_,
      fun hle ↦ absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)⟩
    have hmem : (z₀, θ) ∈ V.initSet ×ˢ V.paramSet := ⟨hz₀, hθ⟩; rw [hemp] at hmem; exact hmem.elim
  · obtain ⟨⟨zm, θm⟩, ⟨hzm, hθm⟩, hmax⟩ :=
      (V.isCompact_initSet.prod (isCompact_boxSet_real _ _)).exists_isMaxOn hne
        V.continuous_vpResidualSq.continuousOn
    have hsup : sSup ((fun p ↦ ((vpResidualSq V.stepOp V.horizon p : ℝ) : EReal)) ''
        (V.initSet ×ˢ V.paramSet)) = ((vpResidualSq V.stepOp V.horizon (zm, θm) : ℝ) : EReal) :=
      le_antisymm (sSup_le fun _ ⟨p, hp, he⟩ ↦ he ▸ EReal.coe_le_coe_iff.mpr (hmax hp))
        (le_sSup ⟨(zm, θm), ⟨hzm, hθm⟩, rfl⟩)
    rw [hsup, EReal.coe_le_coe_iff, hasExceedingTrajectory_iff]
    exact ⟨fun ⟨z₀, hz₀, θ, hθ, hle⟩ ↦ hle.trans (hmax ⟨hz₀, hθ⟩),
      fun hle ↦ ⟨zm, hzm, θm, hθm, hle⟩⟩

/-- Real `vpOptVal` equivalence when `V.initSet ×ˢ V.paramSet` is nonempty. -/
theorem hasExceedingTrajectory_iff_le_vpOptVal {V : AffineVPInstance}
    (hne : (V.initSet ×ˢ V.paramSet).Nonempty) :
    V.HasExceedingTrajectory ↔ V.threshold ≤ vpOptVal V.stepOp V.initSet V.paramSet V.horizon := by
  have hcomp := V.isCompact_initSet.prod (isCompact_boxSet_real _ _ : IsCompact V.paramSet)
  obtain ⟨⟨zm, θm⟩, ⟨hzm, hθm⟩, hmax⟩ := hcomp.exists_isMaxOn hne
    V.continuous_vpResidualSq.continuousOn
  have hsup : vpOptVal V.stepOp V.initSet V.paramSet V.horizon =
      vpResidualSq V.stepOp V.horizon (zm, θm) := by
    rw [vpOptVal_def]
    exact le_antisymm (csSup_le (hne.image _) fun _ ⟨p, hp, he⟩ ↦ he ▸ hmax hp)
      (le_csSup (hcomp.image V.continuous_vpResidualSq).bddAbove ⟨(zm, θm), ⟨hzm, hθm⟩, rfl⟩)
  rw [hsup, hasExceedingTrajectory_iff]
  exact ⟨fun ⟨z₀, hz₀, θ, hθ, hle⟩ ↦ hle.trans (hmax ⟨hz₀, hθ⟩),
    fun hle ↦ ⟨zm, hzm, θm, hθm, hle⟩⟩

end AffineVPInstance

/-- Decision language `{V : AffineVPInstance | V.HasExceedingTrajectory}`. -/
def affineVPLanguage : Set AffineVPInstance := {V | V.HasExceedingTrajectory}
lemma affineVPLanguage_def :
    affineVPLanguage = {V : AffineVPInstance | V.HasExceedingTrajectory} := rfl
@[simp, grind =] lemma mem_affineVPLanguage_iff {V : AffineVPInstance} :
    V ∈ affineVPLanguage ↔ V.HasExceedingTrajectory := Iff.rfl

/-- Flattened signed-pair token list `[v₀⁺, v₀⁻, ..., v_{n-1}⁺, v_{n-1}⁻]` of `v : Fin n → ℤ`. -/
def encodeIntVec {n : ℕ} (v : Fin n → ℤ) : List ℕ :=
  (List.finRange n).flatMap fun i ↦ [(v i).toNat, (-(v i)).toNat]
lemma encodeIntVec_def {n : ℕ} (v : Fin n → ℤ) :
    encodeIntVec v = (List.finRange n).flatMap fun i ↦ [(v i).toNat, (-(v i)).toNat] := rfl

/-- Row-major signed-pair token list of an integer matrix `M : Fin m → Fin n → ℤ`. -/
def encodeIntMat {m n : ℕ} (M : Fin m → Fin n → ℤ) : List ℕ :=
  (List.finRange m).flatMap fun i ↦ encodeIntVec (M i)
lemma encodeIntMat_def {m n : ℕ} (M : Fin m → Fin n → ℤ) :
    encodeIntMat M = (List.finRange m).flatMap fun i ↦ encodeIntVec (M i) := rfl

/-- Token stream encoding `V : AffineVPInstance` via dimensions and signed-pair integer tokens. -/
def affineVPTokens (V : AffineVPInstance) : List ℕ :=
  [V.stateDim, V.numInitRows, V.paramDim, V.horizon, V.stepDenomPred] ++
    encodeIntMat V.initMat ++ encodeIntVec V.initRhs ++
    encodeIntVec V.initLower ++ encodeIntVec V.initUpper ++
    encodeIntVec V.paramLower ++ encodeIntVec V.paramUpper ++
    encodeIntMat V.stepMatA ++ encodeIntMat V.stepMatB ++
    [V.threshNum.toNat, (-V.threshNum).toNat, V.threshDenomPred]
lemma affineVPTokens_def (V : AffineVPInstance) : affineVPTokens V =
    [V.stateDim, V.numInitRows, V.paramDim, V.horizon, V.stepDenomPred] ++
      encodeIntMat V.initMat ++ encodeIntVec V.initRhs ++
      encodeIntVec V.initLower ++ encodeIntVec V.initUpper ++
      encodeIntVec V.paramLower ++ encodeIntVec V.paramUpper ++
      encodeIntMat V.stepMatA ++ encodeIntMat V.stepMatB ++
      [V.threshNum.toNat, (-V.threshNum).toNat, V.threshDenomPred] := rfl

/-- Canonical prefix-free unary bit-string encoding of `V : AffineVPInstance`. -/
def encodeAffineVP (V : AffineVPInstance) : List Bool :=
  (affineVPTokens V).flatMap Computability.encodeUnaryNat
lemma encodeAffineVP_def (V : AffineVPInstance) :
    encodeAffineVP V = (affineVPTokens V).flatMap Computability.encodeUnaryNat := rfl

section EncodingInjectivity

private lemma length_flatMap_const {α β : Type*} (k : ℕ) (f : α → List β)
    (hf : ∀ a, (f a).length = k) (L : List α) : (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, hf a, ih, Nat.succ_mul, Nat.add_comm]

private lemma encodeIntVec_length {n : ℕ} (v : Fin n → ℤ) : (encodeIntVec v).length = n * 2 := by
  rw [encodeIntVec_def, length_flatMap_const 2 _ (fun _ ↦ rfl), List.length_finRange]

private lemma encodeIntMat_length {m n : ℕ} (M : Fin m → Fin n → ℤ) :
    (encodeIntMat M).length = m * (n * 2) := by
  rw [encodeIntMat_def, length_flatMap_const (n * 2) _ (fun i ↦ encodeIntVec_length (M i)),
    List.length_finRange]

private lemma affineVPTokens_length (V : AffineVPInstance) :
    (affineVPTokens V).length = 5 + V.numInitRows * (V.stateDim * 2) + V.numInitRows * 2 +
      V.stateDim * 2 + V.stateDim * 2 + V.paramDim * 2 + V.paramDim * 2 +
      V.stateDim * (V.stateDim * 2) + V.stateDim * (V.paramDim * 2) + 3 := by
  simp only [affineVPTokens_def, List.length_append, encodeIntMat_length, encodeIntVec_length,
    List.length_cons, List.length_nil]

private lemma flatMap_fixed_inj {α β : Type*} {k : ℕ} {f g : α → List β}
    (hf : ∀ a, (f a).length = k) (hg : ∀ a, (g a).length = k) (L : List α)
    (heq : L.flatMap f = L.flatMap g) : ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => intro _ hmem; cases hmem
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at heq
    obtain ⟨hx, hxs⟩ := List.append_inj heq ((hf x).trans (hg x).symm)
    intro a ha; rcases List.mem_cons.mp ha with rfl | hmem
    · exact hx
    · exact ih hxs a hmem

private lemma encodeIntVec_injective {n : ℕ} {v₁ v₂ : Fin n → ℤ}
    (h : encodeIntVec v₁ = encodeIntVec v₂) : v₁ = v₂ := by
  rw [encodeIntVec_def, encodeIntVec_def] at h; ext i
  have hi := flatMap_fixed_inj (k := 2) (f := fun j : Fin n ↦ [(v₁ j).toNat, (-v₁ j).toNat])
    (g := fun j : Fin n ↦ [(v₂ j).toNat, (-v₂ j).toNat]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (List.finRange n) h i (List.mem_finRange i)
  simp only [List.cons.injEq, and_true] at hi; omega

private lemma encodeIntMat_injective {m n : ℕ} {M₁ M₂ : Fin m → Fin n → ℤ}
    (h : encodeIntMat M₁ = encodeIntMat M₂) : M₁ = M₂ := by
  rw [encodeIntMat_def, encodeIntMat_def] at h; ext i j
  exact congrFun (encodeIntVec_injective (flatMap_fixed_inj (fun r ↦ encodeIntVec_length (M₁ r))
    (fun r ↦ encodeIntVec_length (M₂ r)) (List.finRange m) h i (List.mem_finRange i))) j

private lemma flatMap_encodeUnaryNat_inj_of_length_eq {ts₁ ts₂ : List ℕ}
    (hlen : ts₁.length = ts₂.length)
    (heq : ts₁.flatMap Computability.encodeUnaryNat =
      ts₂.flatMap Computability.encodeUnaryNat) : ts₁ = ts₂ := by
  refine List.ext_getElem hlen fun r hr₁ hr₂ ↦ ?_
  have h := congrArg (fun s ↦ Computability.nthUnaryToken s r) heq
  rwa [Computability.nthUnaryToken_flatMap_encodeUnaryNat,
    Computability.nthUnaryToken_flatMap_encodeUnaryNat,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hr₂] at h

/-- Prefix-free unary-token encoding `encodeAffineVP` is injective on `AffineVPInstance`. -/
theorem encodeAffineVP_injective : Function.Injective encodeAffineVP := by
  intro V₁ V₂ heq; rw [encodeAffineVP_def, encodeAffineVP_def] at heq
  have hhdr (r : ℕ) : (affineVPTokens V₁).getD r 0 = (affineVPTokens V₂).getD r 0 := by
    have h := congrArg (fun s ↦ Computability.nthUnaryToken s r) heq
    rwa [Computability.nthUnaryToken_flatMap_encodeUnaryNat,
      Computability.nthUnaryToken_flatMap_encodeUnaryNat] at h
  have hd : V₁.stateDim = V₂.stateDim := by simpa [affineVPTokens_def] using hhdr 0
  have hm : V₁.numInitRows = V₂.numInitRows := by simpa [affineVPTokens_def] using hhdr 1
  have hp : V₁.paramDim = V₂.paramDim := by simpa [affineVPTokens_def] using hhdr 2
  have hK : V₁.horizon = V₂.horizon := by simpa [affineVPTokens_def] using hhdr 3
  have hs : V₁.stepDenomPred = V₂.stepDenomPred := by simpa [affineVPTokens_def] using hhdr 4
  obtain ⟨d₁, m₁, p₁, K₁, s₁, im₁, ir₁, il₁, iu₁, pl₁, pu₁, sa₁, sb₁, tn₁, td₁⟩ := V₁
  obtain ⟨d₂, m₂, p₂, K₂, s₂, im₂, ir₂, il₂, iu₂, pl₂, pu₂, sa₂, sb₂, tn₂, td₂⟩ := V₂
  dsimp only at hd hm hp hK hs; subst hd; subst hm; subst hp; subst hK; subst hs
  let W₁ : AffineVPInstance :=
    ⟨d₁, m₁, p₁, K₁, s₁, im₁, ir₁, il₁, iu₁, pl₁, pu₁, sa₁, sb₁, tn₁, td₁⟩
  let W₂ : AffineVPInstance :=
    ⟨d₁, m₁, p₁, K₁, s₁, im₂, ir₂, il₂, iu₂, pl₂, pu₂, sa₂, sb₂, tn₂, td₂⟩
  have htok := flatMap_encodeUnaryNat_inj_of_length_eq
    ((affineVPTokens_length W₁).trans (affineVPTokens_length W₂).symm) heq
  dsimp only [W₁, W₂, affineVPTokens] at htok
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at htok
  obtain ⟨him, htok⟩ := List.append_inj htok
    ((encodeIntMat_length im₁).trans (encodeIntMat_length im₂).symm)
  obtain ⟨hir, htok⟩ := List.append_inj htok
    ((encodeIntVec_length ir₁).trans (encodeIntVec_length ir₂).symm)
  obtain ⟨hil, htok⟩ := List.append_inj htok
    ((encodeIntVec_length il₁).trans (encodeIntVec_length il₂).symm)
  obtain ⟨hiu, htok⟩ := List.append_inj htok
    ((encodeIntVec_length iu₁).trans (encodeIntVec_length iu₂).symm)
  obtain ⟨hpl, htok⟩ := List.append_inj htok
    ((encodeIntVec_length pl₁).trans (encodeIntVec_length pl₂).symm)
  obtain ⟨hpu, htok⟩ := List.append_inj htok
    ((encodeIntVec_length pu₁).trans (encodeIntVec_length pu₂).symm)
  obtain ⟨hsa, htok⟩ := List.append_inj htok
    ((encodeIntMat_length sa₁).trans (encodeIntMat_length sa₂).symm)
  obtain ⟨hsb, htail⟩ := List.append_inj htok
    ((encodeIntMat_length sb₁).trans (encodeIntMat_length sb₂).symm)
  simp only [List.cons.injEq, and_true] at htail
  exact AffineVPInstance.ext rfl rfl rfl rfl rfl
    (heq_of_eq (encodeIntMat_injective him)) (heq_of_eq (encodeIntVec_injective hir))
    (heq_of_eq (encodeIntVec_injective hil)) (heq_of_eq (encodeIntVec_injective hiu))
    (heq_of_eq (encodeIntVec_injective hpl)) (heq_of_eq (encodeIntVec_injective hpu))
    (heq_of_eq (encodeIntMat_injective hsa)) (heq_of_eq (encodeIntMat_injective hsb))
    (by dsimp only; omega) htail.2.2

end EncodingInjectivity

/-- Explicit polynomial-time Karp reduction mapping `I : Computability.ZeroOneIPInstance` to the
1-step stacked `(x, y)` affine performance verification instance `zeroOneIPToAffineVP I` with
`2 y¹ = 2 x⁰ - θ`, `2 x¹ = 2 x⁰`, `A x⁰ = b`, `0 ≤ x⁰ ≤ 1`, `y⁰ = 0`, `θ = 1`, and threshold
`I.numVars / 4`. -/
def zeroOneIPToAffineVP (I : Computability.ZeroOneIPInstance) : AffineVPInstance where
  stateDim := I.numVars + I.numVars
  numInitRows := I.numRows
  paramDim := I.numVars
  horizon := 1
  stepDenomPred := 1
  initMat i u := if hu : u.1 < I.numVars then I.matrix i ⟨u.1, hu⟩ else 0
  initRhs i := I.rhs i
  initLower _ := 0
  initUpper u := if u.1 < I.numVars then 1 else 0
  paramLower _ := 1
  paramUpper _ := 1
  stepMatA u v := if v.1 < I.numVars ∧ (v.1 = u.1 ∨ v.1 + I.numVars = u.1) then 2 else 0
  stepMatB u j := if j.1 + I.numVars = u.1 then -1 else 0
  threshNum := I.numVars
  threshDenomPred := 3

section ReductionCorrectness

private abbrev rawZeroOneIPVP (I : Computability.ZeroOneIPInstance) : AffineVPInstance where
  stateDim := I.numVars + I.numVars
  numInitRows := I.numRows
  paramDim := I.numVars
  horizon := 1
  stepDenomPred := 1
  initMat i u := if hu : u.1 < I.numVars then I.matrix i ⟨u.1, hu⟩ else 0
  initRhs i := I.rhs i
  initLower _ := 0
  initUpper u := if u.1 < I.numVars then 1 else 0
  paramLower _ := 1
  paramUpper _ := 1
  stepMatA u v := if v.1 < I.numVars ∧ (v.1 = u.1 ∨ v.1 + I.numVars = u.1) then 2 else 0
  stepMatB u j := if j.1 + I.numVars = u.1 then -1 else 0
  threshNum := I.numVars
  threshDenomPred := 3

private lemma rawZeroOneIPVP_initSet_iff (I : Computability.ZeroOneIPInstance)
    (z₀ : Fin (I.numVars + I.numVars) → ℝ) :
    z₀ ∈ (rawZeroOneIPVP I).initSet ↔
      (fun j : Fin I.numVars ↦ z₀ (Fin.castAdd I.numVars j)) ∈ ipBoxFeasibleSet I ∧
        ∀ j : Fin I.numVars, z₀ (Fin.natAdd I.numVars j) = 0 := by
  rw [AffineVPInstance.mem_initSet_iff, mem_ipBoxFeasibleSet_iff]
  have hmul : (((Matrix.of (rawZeroOneIPVP I).initMat).map (Int.cast : ℤ → ℝ)) *ᵥ z₀) =
      ((Matrix.of I.matrix).map (Int.cast : ℤ → ℝ)) *ᵥ
        (fun j : Fin I.numVars ↦ z₀ (Fin.castAdd I.numVars j)) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, rawZeroOneIPVP]
    rw [Fin.sum_univ_add]
    have h2 : ∑ j : Fin I.numVars, ((if hu : (Fin.natAdd I.numVars j).1 < I.numVars then
        I.matrix i ⟨(Fin.natAdd I.numVars j).1, hu⟩ else 0 : ℤ) : ℝ) *
          z₀ (Fin.natAdd I.numVars j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (Fin.castAdd I.numVars j).1 < I.numVars := j.2
    rw [dite_eq_left hlt]; rfl
  rw [hmul]
  refine ⟨fun ⟨hbox, heq⟩ ↦ ⟨⟨?_, heq⟩, fun j ↦ ?_⟩, fun ⟨⟨hxbox, heq⟩, hy0⟩ ↦ ⟨?_, heq⟩⟩
  · rw [mem_boxSet_pi_iff]; intro j
    have hj := mem_boxSet_pi_iff.mp hbox (Fin.castAdd I.numVars j)
    have hlt : (Fin.castAdd I.numVars j).1 < I.numVars := j.2
    dsimp only [rawZeroOneIPVP] at hj
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Int.cast_zero, Int.cast_one] at hj
  · have hj := mem_boxSet_pi_iff.mp hbox (Fin.natAdd I.numVars j)
    have hge : ¬ (Fin.natAdd I.numVars j).1 < I.numVars := by simp
    dsimp only [rawZeroOneIPVP] at hj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, Int.cast_zero] at hj
    exact le_antisymm hj.2 hj.1
  · rw [mem_boxSet_pi_iff]; intro u; have hu2 : u.1 < I.numVars + I.numVars := u.2
    dsimp only [rawZeroOneIPVP]
    by_cases hu : u.1 < I.numVars
    · have hj := mem_boxSet_pi_iff.mp hxbox ⟨u.1, hu⟩
      have hueq : Fin.castAdd I.numVars ⟨u.1, hu⟩ = u := Fin.ext rfl
      rw [hueq] at hj
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd hu h, Int.cast_zero, Int.cast_one]
    · have hueq : Fin.natAdd I.numVars ⟨u.1 - I.numVars, by omega⟩ = u :=
        Fin.ext (by simp; omega)
      have hz := hy0 ⟨u.1 - I.numVars, by omega⟩; rw [hueq] at hz
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, Int.cast_zero, hz]; exact ⟨le_rfl, le_rfl⟩

private lemma rawZeroOneIPVP_residual_eq (I : Computability.ZeroOneIPInstance)
    (z₀ : Fin (I.numVars + I.numVars) → ℝ)
    (hy0 : ∀ j : Fin I.numVars, z₀ (Fin.natAdd I.numVars j) = 0)
    (θ : Fin I.numVars → ℝ) (hθ : θ = 1) :
    vpResidualSq (rawZeroOneIPVP I).stepOp 1 (z₀, θ) =
      ipCenteredNormSq (fun j : Fin I.numVars ↦ z₀ (Fin.castAdd I.numVars j)) := by
  let n := I.numVars; subst hθ
  have hstep : (rawZeroOneIPVP I).stepOp 1 z₀ - z₀ = fun u : Fin (n + n) ↦
      if hu : u.1 < n then 0 else z₀ (Fin.castAdd n ⟨u.1 - n, by omega⟩) - 1 / 2 := by
    ext u; have hu2 : u.1 < n + n := u.2
    rw [Pi.sub_apply, AffineVPInstance.stepOp_eq_inv_smul]
    let v₀ : Fin (n + n) := if hu : u.1 < n then ⟨u.1, hu2⟩ else Fin.castAdd n ⟨u.1 - n, by omega⟩
    have hA : (((Matrix.of (rawZeroOneIPVP I).stepMatA).map (Int.cast : ℤ → ℝ)) *ᵥ z₀) u =
        2 * z₀ v₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      have hterm (v : Fin (n + n)) :
          (((rawZeroOneIPVP I).stepMatA u v : ℤ) : ℝ) * z₀ v =
            if v = v₀ then 2 * z₀ v₀ else 0 := by
        have hv2 : v.1 < n + n := v.2
        have hv0 : v.1 < I.numVars ∧ (v.1 = u.1 ∨ v.1 + I.numVars = u.1) ↔ v = v₀ := by
          rw [Fin.ext_iff]; dsimp only [v₀, n]
          by_cases hu : u.1 < I.numVars <;> simp [hu] <;> omega
        dsimp only [rawZeroOneIPVP]
        by_cases hvv : v = v₀
        · subst hvv
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hv0.mpr rfl) h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hv0.mp h) hvv,
            ite_eq_right_iff.mpr fun h ↦ absurd h hvv]; norm_num
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hB : (((Matrix.of (rawZeroOneIPVP I).stepMatB).map (Int.cast : ℤ → ℝ)) *ᵥ
        (1 : Fin n → ℝ)) u = if u.1 < n then 0 else -1 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.one_apply,
        mul_one, rawZeroOneIPVP]
      by_cases hu : u.1 < n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + I.numVars ≠ u.1 by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
        let j₀ : Fin n := ⟨u.1 - n, by omega⟩
        have hterm (j : Fin n) : ((if j.1 + I.numVars = u.1 then -1 else 0 : ℤ) : ℝ) =
            if j = j₀ then -1 else 0 := by
          by_cases hjj : j = j₀
          · subst hjj; simp [show j₀.1 + I.numVars = u.1 by dsimp [j₀]; omega]
          · simp [hjj, show j.1 + I.numVars ≠ u.1 from fun h ↦ hjj (Fin.ext (by dsimp [j₀]; omega))]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hA, hB, rawZeroOneIPVP]
    by_cases hu : u.1 < n
    · have hv0_eq : v₀ = u := Fin.ext (by simp [v₀, hu])
      rw [hv0_eq, dite_eq_left hu, ite_eq_left_iff.mpr fun h ↦ absurd hu h]; norm_num; ring
    · have hv0_eq : v₀ = Fin.castAdd n ⟨u.1 - n, by omega⟩ := dite_eq_right hu
      have hueq : Fin.natAdd n ⟨u.1 - n, by omega⟩ = u := Fin.ext (by simp; omega)
      have hzu : z₀ u = 0 := by rw [← hueq]; exact hy0 _
      rw [hv0_eq, dite_eq_right hu, ite_eq_right_iff.mpr fun h ↦ absurd h hu, hzu]
      norm_num; ring
  rw [vpResidualSq_mk, Function.iterate_one, Function.iterate_zero_apply, hstep,
    norm_toLp_two_sq_eq_dotProduct, ipCenteredNormSq_eq_sum]
  change (∑ u : Fin (n + n), _ * _) = _; rw [Fin.sum_univ_add]
  have hleft : ∑ j : Fin n,
      (if hu : (Fin.castAdd n j).1 < n then (0 : ℝ)
       else z₀ (Fin.castAdd n ⟨(Fin.castAdd n j).1 - n, by omega⟩) - 1 / 2) *
      (if hu : (Fin.castAdd n j).1 < n then (0 : ℝ)
       else z₀ (Fin.castAdd n ⟨(Fin.castAdd n j).1 - n, by omega⟩) - 1 / 2) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [j.2]
  rw [hleft, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hge : ¬ (Fin.natAdd n j).1 < n := by simp
  rw [dite_eq_right hge]
  have hjeq : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin n) = j := Fin.ext (by simp)
  rw [hjeq, sq]

/-- Exact soundness and completeness of `zeroOneIPToAffineVP` for **all** `ZeroOneIPInstance`
(including `I.numVars = 0` and infeasible instances): `zeroOneIPToAffineVP I ∈ affineVPLanguage`
holds if and only if `I ∈ Computability.zeroOneIPLanguage`. -/
theorem zeroOneIPToAffineVP_mem_iff (I : Computability.ZeroOneIPInstance) :
    zeroOneIPToAffineVP I ∈ affineVPLanguage ↔ I ∈ Computability.zeroOneIPLanguage := by
  have heqV : zeroOneIPToAffineVP I = rawZeroOneIPVP I := rfl
  rw [heqV, mem_affineVPLanguage_iff, AffineVPInstance.hasExceedingTrajectory_iff,
    Computability.mem_zeroOneIPLanguage_iff, ← exists_ipBoxFeasibleSet_le_iff_hasSol]
  have hthr : (rawZeroOneIPVP I).threshold = (I.numVars : ℝ) / 4 := by
    rw [AffineVPInstance.threshold_def]; norm_num [rawZeroOneIPVP]
  have hparam : ∀ θ : Fin I.numVars → ℝ, θ ∈ (rawZeroOneIPVP I).paramSet ↔ θ = 1 := fun θ ↦ by
    rw [AffineVPInstance.mem_paramSet_iff, mem_boxSet_pi_iff, funext_iff]
    exact forall_congr' fun j ↦ by
      simp only [Int.cast_one, Pi.one_apply]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  rw [hthr]; refine ⟨?_, ?_⟩
  · rintro ⟨z₀, hz₀, θ, hθ, hle⟩
    obtain ⟨hx₀, hy0⟩ := (rawZeroOneIPVP_initSet_iff I z₀).mp hz₀
    rw [rawZeroOneIPVP_residual_eq I z₀ hy0 θ ((hparam θ).mp hθ)] at hle
    exact ⟨fun j ↦ z₀ (Fin.castAdd I.numVars j), hx₀, hle⟩
  · rintro ⟨x₀, hx₀, hle⟩
    let z₀ : Fin (I.numVars + I.numVars) → ℝ :=
      fun u ↦ if hu : u.1 < I.numVars then x₀ ⟨u.1, hu⟩ else 0
    have hcast : (fun j : Fin I.numVars ↦ z₀ (Fin.castAdd I.numVars j)) = x₀ :=
      funext fun j ↦ dite_eq_left j.2
    have hy0 : ∀ j : Fin I.numVars, z₀ (Fin.natAdd I.numVars j) = 0 :=
      fun j ↦ dite_eq_right (by simp)
    refine ⟨z₀, (rawZeroOneIPVP_initSet_iff I z₀).mpr ⟨hcast.symm ▸ hx₀, hy0⟩,
      1, (hparam 1).mpr rfl, ?_⟩
    rw [rawZeroOneIPVP_residual_eq I z₀ hy0 1 rfl, hcast]; exact hle

end ReductionCorrectness

section PolyTimeReduction

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    Computability.ComputableInPolyTime (Computability.encodeProdList ea eb) ea Prod.fst :=
  Computability.computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    Computability.ComputableInPolyTime (Computability.encodeProdList ea eb) eb Prod.snd :=
  Computability.computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : Computability.ComputableInPolyTime ea eb (fun _ ↦ b) :=
  Computability.computableInPolyTime_const ea eb b
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_add_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_lt_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_eq_unary
private lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : Computability.ComputableInPolyTime ea id f)
    (hg : Computability.ComputableInPolyTime ea id g) :
    Computability.ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_list_append

private lemma encodeIntVec_flatMap_eq {n : ℕ} (v : Fin n → ℤ) (g : ℕ → List Bool)
    (hg : ∀ i : Fin n, Computability.encodeUnaryNat (v i).toNat ++
      Computability.encodeUnaryNat (-(v i)).toNat = g i.1) :
    (encodeIntVec v).flatMap Computability.encodeUnaryNat = (List.range n).flatMap g := by
  rw [encodeIntVec_def, List.flatMap_assoc]
  refine flatMap_finRange_eq_range n _ g fun i ↦ ?_
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hg i

private lemma encodeIntMat_flatMap_eq {m n : ℕ} (M : Fin m → Fin n → ℤ) (g : ℕ → ℕ → List Bool)
    (hg : ∀ (i : Fin m) (j : Fin n), Computability.encodeUnaryNat (M i j).toNat ++
      Computability.encodeUnaryNat (-(M i j)).toNat = g i.1 j.1) :
    (encodeIntMat M).flatMap Computability.encodeUnaryNat =
      (List.range m).flatMap fun i ↦ (List.range n).flatMap fun j ↦ g i j := by
  rw [encodeIntMat_def, List.flatMap_assoc]
  exact flatMap_finRange_eq_range m _ _ fun i ↦ encodeIntVec_flatMap_eq (M i) (g i.1) (hg i)

/-- The reduction `zeroOneIPToAffineVP` is computable in polynomial time from
`Computability.encodeZeroOneIP` to `encodeAffineVP`. -/
theorem computableInPolyTime_zeroOneIPToAffineVP :
    Computability.ComputableInPolyTime Computability.encodeZeroOneIP encodeAffineVP
      zeroOneIPToAffineVP := by
  let enc1 := Computability.encodeProdList Computability.encodeZeroOneIP Computability.unaryUnit
  let enc2 := Computability.encodeProdList enc1 Computability.unaryUnit
  let tok00 := Computability.encodeUnaryNat 0 ++ Computability.encodeUnaryNat 0
  let tok10 := Computability.encodeUnaryNat 1 ++ Computability.encodeUnaryNat 0
  let tok20 := Computability.encodeUnaryNat 2 ++ Computability.encodeUnaryNat 0
  let tok01 := Computability.encodeUnaryNat 0 ++ Computability.encodeUnaryNat 1
  have hn := Computability.computableInPolyTime_numVars_zeroOneIP
  have hm := Computability.computableInPolyTime_numRows_zeroOneIP
  have hd := padd hn hn
  have hhdr := papp (papp (papp (papp (hd.comp Computability.computableInPolyTime_encodeUnaryNat)
    (hm.comp Computability.computableInPolyTime_encodeUnaryNat))
    (hn.comp Computability.computableInPolyTime_encodeUnaryNat))
    (pconst (eb := id) (Computability.encodeUnaryNat 1)))
    (pconst (eb := id) (Computability.encodeUnaryNat 1))
  have hn2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit
      (fun q ↦ q.1.1.numVars) := (pfst.comp pfst).comp hn
  have hu2 : Computability.ComputableInPolyTime enc2 Computability.unaryUnit (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have him := hm.build_flatMap_bool ((pfst.comp hd).build_flatMap_bool
    (Computability.ComputableInPolyTime.ite (plt psnd hn2)
      (papp (Computability.computableInPolyTime_matrixPos_zeroOneIP.comp
          Computability.computableInPolyTime_encodeUnaryNat)
        (Computability.computableInPolyTime_matrixNeg_zeroOneIP.comp
          Computability.computableInPolyTime_encodeUnaryNat))
      (pconst (ea := enc2) (eb := id) tok00)))
  have hir := hm.build_flatMap_bool (papp
    (Computability.computableInPolyTime_rhsPos_zeroOneIP.comp
      Computability.computableInPolyTime_encodeUnaryNat)
    (Computability.computableInPolyTime_rhsNeg_zeroOneIP.comp
      Computability.computableInPolyTime_encodeUnaryNat))
  have hil := hd.build_flatMap_bool (pconst (ea := enc1) (eb := id) tok00)
  have hiu := hd.build_flatMap_bool (Computability.ComputableInPolyTime.ite
    (plt psnd (pfst.comp hn)) (pconst (ea := enc1) (eb := id) tok10)
    (pconst (ea := enc1) (eb := id) tok00))
  have hpl := hn.build_flatMap_bool (pconst (ea := enc1) (eb := id) tok10)
  have hsa := hd.build_flatMap_bool ((pfst.comp hd).build_flatMap_bool
    (Computability.ComputableInPolyTime.ite
      ((plt psnd hn2).and ((peq psnd hu2).or (peq (padd psnd hn2) hu2)))
      (pconst (ea := enc2) (eb := id) tok20) (pconst (ea := enc2) (eb := id) tok00)))
  have hsb := hd.build_flatMap_bool ((pfst.comp hn).build_flatMap_bool
    (Computability.ComputableInPolyTime.ite (peq (padd psnd hn2) hu2)
      (pconst (ea := enc2) (eb := id) tok01) (pconst (ea := enc2) (eb := id) tok00)))
  have htail := papp (papp (hn.comp Computability.computableInPolyTime_encodeUnaryNat)
    (pconst (eb := id) (Computability.encodeUnaryNat 0)))
    (pconst (eb := id) (Computability.encodeUnaryNat 3))
  refine (papp (papp (papp (papp (papp (papp (papp (papp (papp hhdr him) hir) hil) hiu)
    hpl) hpl) hsa) hsb) htail).of_encode_eq fun I ↦ ?_
  have heqV : zeroOneIPToAffineVP I = rawZeroOneIPVP I := rfl
  rw [heqV, encodeAffineVP_def, affineVPTokens_def]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Function.comp_apply]
  rw [encodeIntMat_flatMap_eq _ (fun i u ↦ if decide (u < I.numVars) then
      Computability.encodeUnaryNat (I.matrixPos i u) ++
        Computability.encodeUnaryNat (I.matrixNeg i u) else tok00) fun i u ↦ by
      by_cases hu : u.1 < I.numVars
      · rw [I.matrixPos_of_lt i.2 hu, I.matrixNeg_of_lt i.2 hu]; simp [hu]
      · simp [hu, tok00],
    encodeIntVec_flatMap_eq _ (fun i ↦ Computability.encodeUnaryNat (I.rhsPos i) ++
      Computability.encodeUnaryNat (I.rhsNeg i)) fun i ↦ by
        rw [I.rhsPos_of_lt i.2, I.rhsNeg_of_lt i.2],
    encodeIntVec_flatMap_eq _ (fun _ ↦ tok00) fun _ ↦ rfl,
    encodeIntVec_flatMap_eq _ (fun u ↦ if decide (u < I.numVars) then tok10 else tok00) fun u ↦ by
      by_cases hu : u.1 < I.numVars <;> simp [hu, tok10, tok00],
    encodeIntVec_flatMap_eq _ (fun _ ↦ tok10) fun _ ↦ rfl,
    encodeIntMat_flatMap_eq _ (fun u v ↦
      if (decide (v < I.numVars) && (decide (v = u) || decide (v + I.numVars = u))) then tok20
      else tok00) fun u v ↦ by
      by_cases hc : v.1 < I.numVars ∧ (v.1 = u.1 ∨ v.1 + I.numVars = u.1)
      · simp [hc, tok20]
      · have hcond : (decide (v.1 < I.numVars) &&
            (decide (v.1 = u.1) || decide (v.1 + I.numVars = u.1))) = false := by
          simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp [hcond, hc, tok00],
    encodeIntMat_flatMap_eq _ (fun u j ↦ if decide (j + I.numVars = u) then tok01 else tok00)
      fun u j ↦ by
        by_cases hc : j.1 + I.numVars = u.1 <;> simp [hc, tok01, tok00]]
  rw [Int.toNat_natCast, show (-(I.numVars : ℤ)).toNat = 0 by simp]; simp only [List.append_assoc]

/-- Polynomial-time many-one Karp reduction from `Computability.zeroOneIPLanguage` to
`affineVPLanguage`. -/
theorem polyTimeManyOneReducible_zeroOneIP_affineVP :
    Computability.PolyTimeManyOneReducible Computability.encodeZeroOneIP encodeAffineVP
      Computability.zeroOneIPLanguage affineVPLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨zeroOneIPToAffineVP, computableInPolyTime_zeroOneIPToAffineVP,
      fun I ↦ (zeroOneIPToAffineVP_mem_iff I).symm⟩

/-- Polynomial-time many-one Karp reduction from `Computability.threeSATLanguage` to
`affineVPLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_affineVP :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeSAT encodeAffineVP
      Computability.threeSATLanguage affineVPLanguage :=
  Computability.polyTimeManyOneReducible_threeSAT_zeroOneIP.trans
    polyTimeManyOneReducible_zeroOneIP_affineVP

/-- Every `Computability.InNP` language over any finite alphabet polynomial-time many-one reduces
to `affineVPLanguage`. -/
theorem polyTimeManyOneReducible_of_inNP_affineVP {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : Computability.InNP ea L) :
    Computability.PolyTimeManyOneReducible ea encodeAffineVP L affineVPLanguage :=
  (Computability.polyTimeManyOneReducible_of_inNP_threeSAT hL).trans
    polyTimeManyOneReducible_threeSAT_affineVP

/-- Unconditional $\mathrm{NP}$-hardness of `affineVPLanguage` under `encodeAffineVP`. -/
theorem affineVPLanguage_isNPHard : Computability.IsNPHard encodeAffineVP affineVPLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_affineVP

end PolyTimeReduction

/-! ### 4. Concrete `[Nontrivial]` `Fin 2` and `ZeroOneIP` Witnesses -/

section Witnesses

/-- Active positive and negative witnesses on `Fin 2` separating `![1, 0]` from `![1 / 2, 1 / 2]`.
-/
theorem ipCenteredNormSq_witness_fin2 :
    (![1, 0] : Fin 2 → ℝ) ∈ Set.boxSet 0 1 ∧
      UnitCommitment.IsBinaryVec (![1, 0] : Fin 2 → ℝ) ∧
      ipCenteredNormSq (![1, 0] : Fin 2 → ℝ) = 1 / 2 ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ Set.boxSet 0 1 ∧
      ¬ UnitCommitment.IsBinaryVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
      ipCenteredNormSq (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 0 := by
  have hb1 : (![1, 0] : Fin 2 → ℝ) ∈ Set.boxSet 0 1 :=
    mem_boxSet_pi_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hb2 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ Set.boxSet 0 1 :=
    mem_boxSet_pi_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hbin : UnitCommitment.IsBinaryVec (![1, 0] : Fin 2 → ℝ) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp
  refine ⟨hb1, hbin, by rw [ipCenteredNormSq_of_isBinaryVec hbin]; norm_num, hb2, ?_, ?_⟩
  · intro hbad; have h0 := (UnitCommitment.isBinaryVec_iff _).mp hbad 0; norm_num at h0
  · rw [ipCenteredNormSq_eq_sum, Fin.sum_univ_two]; norm_num

/-- Feasible `2`-variable `ZeroOneIPInstance` encoding `x₀ + x₁ = 1`. -/
def feasibleFin2IP : Computability.ZeroOneIPInstance := ⟨2, 1, fun _ _ ↦ 1, fun _ ↦ 1⟩

/-- Feasible `Fin 2` verification witness on `feasibleFin2IP`. -/
theorem feasibleFin2IP_vp_witness :
    feasibleFin2IP.HasSol ∧
      vpOptVal (ipVPOp feasibleFin2IP) (ipVPInitSet feasibleFin2IP)
        (ipVPParamSet feasibleFin2IP) 1 = 1 / 2 ∧
      ¬ IsVerifiedWithin (ipVPOp feasibleFin2IP) (ipVPInitSet feasibleFin2IP)
        (ipVPParamSet feasibleFin2IP) 1 (1 / 4) ∧
      zeroOneIPToAffineVP feasibleFin2IP ∈ affineVPLanguage := by
  have hsol : feasibleFin2IP.HasSol :=
    ⟨fun j ↦ decide (j.1 = 0), fun i ↦ by fin_cases i; decide⟩
  have hopt : vpOptVal (ipVPOp feasibleFin2IP) (ipVPInitSet feasibleFin2IP)
      (ipVPParamSet feasibleFin2IP) 1 = 1 / 2 := by
    have h := (vpOptVal_ipVPOp_eq_iff_hasSol (I := feasibleFin2IP) (Or.inl (by decide))).mpr hsol
    norm_num [feasibleFin2IP] at h; exact h
  refine ⟨hsol, hopt, fun hver ↦ ?_,
    (zeroOneIPToAffineVP_mem_iff _).mpr (Computability.mem_zeroOneIPLanguage_iff.mpr hsol)⟩
  exact ((not_hasSol_iff_exists_lt_isVerifiedWithin feasibleFin2IP).mpr
    ⟨1 / 4, by norm_num [feasibleFin2IP], hver⟩) hsol

/-- Fractionally feasible `2`-variable `ZeroOneIPInstance` encoding `2 x₀ = 1` and `2 x₁ = 1`. -/
abbrev fractionalInfeasibleIP : Computability.ZeroOneIPInstance :=
  ⟨2, 2, fun i j ↦ if i.1 = j.1 then 2 else 0, fun _ ↦ 1⟩

/-- Active positive/negative `Fin 2` witness on `fractionalInfeasibleIP`. -/
theorem fractionalInfeasibleIP_vp_witness :
    IsIPVerifyFeasible fractionalInfeasibleIP ![1 / 2, 1 / 2] 0 0 1 ∧
      ¬ IsIPVerifyFeasible fractionalInfeasibleIP ![1, 0] 0 ![1 / 2, -1 / 2] 1 ∧
      ¬ fractionalInfeasibleIP.HasSol ∧
      vpOptVal (ipVPOp fractionalInfeasibleIP) (ipVPInitSet fractionalInfeasibleIP)
        (ipVPParamSet fractionalInfeasibleIP) 1 = 0 ∧
      IsVerifiedWithin (ipVPOp fractionalInfeasibleIP) (ipVPInitSet fractionalInfeasibleIP)
        (ipVPParamSet fractionalInfeasibleIP) 1 (1 / 4) ∧
      zeroOneIPToAffineVP fractionalInfeasibleIP ∉ affineVPLanguage := by
  let xHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hfeas_half : xHalf ∈ ipBoxFeasibleSet fractionalInfeasibleIP := by
    rw [mem_ipBoxFeasibleSet_iff]; refine ⟨mem_boxSet_pi_iff.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [xHalf] <;> norm_num
    · ext i; simp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]; fin_cases i <;> simp [xHalf]
  have huniq : ∀ x ∈ ipBoxFeasibleSet fractionalInfeasibleIP, x = xHalf := by
    intro x hx; obtain ⟨_, heq⟩ := mem_ipBoxFeasibleSet_iff.mp hx
    ext j; have hj := congrFun heq j
    simp only [Matrix.mulVec, dotProduct] at hj
    rw [Fin.sum_univ_two] at hj
    fin_cases j <;> simp [xHalf] at hj ⊢ <;> linarith
  have hv_pos : IsIPVerifyFeasible fractionalInfeasibleIP xHalf 0 0 1 := by
    rw [isIPVerifyFeasible_iff]; refine ⟨?_, rfl, rfl, hfeas_half.2, hfeas_half.1⟩
    ext j; fin_cases j <;> simp [xHalf]
  have hv_neg : ¬ IsIPVerifyFeasible fractionalInfeasibleIP ![1, 0] 0 ![1 / 2, -1 / 2] 1 := by
    intro hbad; have h1 := congrFun hbad.2.2.2.1 1
    simp only [Matrix.mulVec, dotProduct] at h1
    rw [Fin.sum_univ_two] at h1; simp at h1
  have hnorm_half : ipCenteredNormSq xHalf = 0 := by
    rw [ipCenteredNormSq_eq_sum, Fin.sum_univ_two]; simp [xHalf]
  have himg : ipCenteredNormSq '' ipBoxFeasibleSet fractionalInfeasibleIP = {0} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ hr ▸ (huniq x hx ▸ hnorm_half),
      fun hr ↦ ⟨xHalf, hfeas_half, hr ▸ hnorm_half⟩⟩
  have hopt : vpOptVal (ipVPOp fractionalInfeasibleIP) (ipVPInitSet fractionalInfeasibleIP)
      (ipVPParamSet fractionalInfeasibleIP) 1 = 0 := by
    rw [vpOptVal_ipVPOp_eq_sSup, himg, csSup_singleton]
  have hnsol : ¬ fractionalInfeasibleIP.HasSol := fun hsol ↦ by
    have h := (vpOptVal_ipVPOp_eq_iff_hasSol
      (I := fractionalInfeasibleIP) (Or.inl (by decide))).mpr hsol
    rw [hopt] at h; norm_num [fractionalInfeasibleIP] at h
  have hbdd : BddAbove (vpResidualSq (ipVPOp fractionalInfeasibleIP) 1 ''
      (ipVPInitSet fractionalInfeasibleIP ×ˢ ipVPParamSet fractionalInfeasibleIP)) := by
    rw [image_vpResidualSq_ipVPOp_eq]; exact bddAbove_image_ipCenteredNormSq _
  refine ⟨hv_pos, hv_neg, hnsol, hopt,
    (isVerifiedWithin_of_vpOptVal_lt hbdd (by rw [hopt]; norm_num)).2, fun hmem ↦ hnsol ?_⟩
  exact Computability.mem_zeroOneIPLanguage_iff.mp ((zeroOneIPToAffineVP_mem_iff _).mp hmem)

/-- `Computability.yesWitnessZeroOneIP` maps into `affineVPLanguage`. -/
theorem yesWitnessZeroOneIP_mem_affineVP :
    zeroOneIPToAffineVP Computability.yesWitnessZeroOneIP ∈ affineVPLanguage :=
  (zeroOneIPToAffineVP_mem_iff _).mpr Computability.yesWitnessZeroOneIP_mem

/-- `Computability.noWitnessZeroOneIP` maps outside `affineVPLanguage`. -/
theorem noWitnessZeroOneIP_not_mem_affineVP :
    zeroOneIPToAffineVP Computability.noWitnessZeroOneIP ∉ affineVPLanguage := fun h ↦
  Computability.noWitnessZeroOneIP_not_mem ((zeroOneIPToAffineVP_mem_iff _).mp h)

/-- Non-vacuity of `affineVPLanguage`: exhibits both a yes-instance and a no-instance. -/
theorem exists_mem_and_not_mem_affineVPLanguage :
    ∃ V₁ V₂ : AffineVPInstance, V₁ ∈ affineVPLanguage ∧ V₂ ∉ affineVPLanguage :=
  ⟨zeroOneIPToAffineVP Computability.yesWitnessZeroOneIP,
    zeroOneIPToAffineVP Computability.noWitnessZeroOneIP,
    yesWitnessZeroOneIP_mem_affineVP, noWitnessZeroOneIP_not_mem_affineVP⟩

end Witnesses

end Papers.arxiv_2403_03331
