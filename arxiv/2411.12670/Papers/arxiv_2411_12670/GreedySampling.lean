module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Victor Bailey, Ilya
   Krishtal, Brendan Miller, Armenak Petrosyan, "Reconstructing Graph Signals from Noisy
   Dynamical Samples", arXiv:2411.12670 (v1), https://arxiv.org/abs/2411.12670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2411_12670.OptimalSampling

/-!
# Weighted Frame Operators, Convex Box-Simplex Relaxations, and Greedy Node Selection

Section 3.2 and Section 3.2.1 of Aldroubi, Bailey, Krishtal, Miller, and Petrosyan,
*Reconstructing Graph Signals from Noisy Dynamical Samples* (`arXiv:2411.12670v1`), formalized on
canonical `PiLp 1`, `EuclideanSpace ℝ V`, `ENNReal`, and `ConvexOn` carriers: weighted frame
operators $C_W(x)$, Schur-complement convexity of $\mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1})$,
`BinaryFeasibleSet`, `RelaxedFeasibleSet`, and `L2ConstrainedFeasibleSet`, and the Worst-Out Best-In
greedy algorithm with guarded `extTraceInvObjective` descent and finite termination.

## Main declarations

* `Papers.arxiv_2411_12670.weightedFrameOperator`, `Papers.arxiv_2411_12670.indicatorWeight`,
  `Papers.arxiv_2411_12670.traceInvObjective`, `Papers.arxiv_2411_12670.extTraceInvObjective`:
  Weighted frame operator $C_W(x)$ and real / extended-real trace-inverse objectives.
* `Papers.arxiv_2411_12670.convexOn_traceInvObjective`,
  `Papers.arxiv_2411_12670.convexOn_relaxedFeasibleSet_posDef_traceInvObjective`: Convexity of
  $x \mapsto \mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1})$ via Schur complements.
* `Papers.arxiv_2411_12670.BinaryFeasibleSet`, `Papers.arxiv_2411_12670.RelaxedFeasibleSet`,
  `Papers.arxiv_2411_12670.L2ConstrainedFeasibleSet`,
  `Papers.arxiv_2411_12670.indicatorWeightEquivBinaryFeasibleSet`: Sensor placement feasible sets.
* `Papers.arxiv_2411_12670.argminFinset`, `Papers.arxiv_2411_12670.worstOutNode`,
  `Papers.arxiv_2411_12670.bestInNode`, `Papers.arxiv_2411_12670.wobiStepFinset`,
  `Papers.arxiv_2411_12670.wobiIterFinset`, `Papers.arxiv_2411_12670.wobiStrictIterFinset`,
  `Papers.arxiv_2411_12670.exists_wobiIterFinset_fixedPoint`,
  `Papers.arxiv_2411_12670.exists_wobiStrictIterFinset_fixedPoint`: Greedy Wo-Bi selection.

## Source correspondence

* Section 3.2, Eq. (9) (`\label{eqCW}`, lines 540–547): `weightedFrameOperator`, `indicatorWeight`,
  `weightedFrameOperator_indicatorWeight`, `isHermitian_weightedFrameOperator`,
  `posSemidef_weightedFrameOperator`, `convex_posDef_weightedFrameOperator`, `traceInvObjective`,
  `extTraceInvObjective`, `traceInvObjective_pos`, `traceInvObjective_anti`.
* Section 3.2, Eqs. (10)–(11) (`\label{bin_trinv_problem}`,
  lines 549–563): `BinaryFeasibleSet`, `RelaxedFeasibleSet`, `L2ConstrainedFeasibleSet`,
  `indicatorWeightEquivBinaryFeasibleSet`, `binaryFeasibleSet_eq_relaxed_inter_l2Constrained`,
  `iInf_extTraceInvObjective_finset_eq_iInf_binaryFeasibleSet`,
  `sInf_traceInvObjective_finset_eq_sInf_binaryFeasibleSet`, `convex_relaxedFeasibleSet`,
  `convexOn_traceInvObjective`, `convexOn_relaxedFeasibleSet_posDef_traceInvObjective`.
* Section 3.2.1, Algorithm 2 (`\label{GA}`, lines 567–585): `argminFinset`, `worstOutNode`,
  `bestInNode`, `wobiStepFinset`, `card_wobiStepFinset`, `wobiStepFinset_extTraceInvObjective_le`,
  `posDef_and_traceInvObjective_wobiStepFinset_le`, `norm_toLp_one_sub_pos_iff_ne`,
  `wobiIterFinset`, `exists_wobiIterFinset_fixedPoint`, `wobiStrictStepFinset`,
  `wobiStrictIterFinset`, `strict_descent_length_lt_card_powersetCard`,
  `exists_wobiStrictIterFinset_fixedPoint`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2411_12670
open Finset Matrix
open scoped ComplexOrder ENNReal InnerProductSpace

/-! ## Section 1: Weighted Frame Operator $C_W(x)$ and Guarded Trace-Inverse Objective -/
section WeightedFrameOperator
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted subspace dynamical frame operator $C_W(x) = \sum_{v \in V} x_v C_{(W, \{v\})}$. -/
def weightedFrameOperator {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (x : V → ℝ) : Matrix m m ℂ :=
  ∑ v : V, (x v : ℂ) • subspaceFrameOperator A ιW ({v} : Finset V) L
theorem weightedFrameOperator_def {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (x : V → ℝ) : weightedFrameOperator A ιW L x =
      ∑ v : V, (x v : ℂ) • subspaceFrameOperator A ιW ({v} : Finset V) L := by rfl

/-- Binary indicator weight vector $\mathbf{1}_\Omega$ of $\Omega \subseteq V$. -/
def indicatorWeight (Ω : Finset V) (v : V) : ℝ := if v ∈ Ω then 1 else 0
omit [Fintype V] in
@[simp, grind =]
theorem indicatorWeight_apply (Ω : Finset V) (v : V) :
    indicatorWeight Ω v = if v ∈ Ω then 1 else 0 := by rfl
omit [Fintype V] in
/-- Coordinates of `indicatorWeight Ω` are nonnegative. -/
theorem indicatorWeight_nonneg (Ω : Finset V) (v : V) : 0 ≤ indicatorWeight Ω v := by
  rw [indicatorWeight_apply]; split_ifs <;> norm_num
omit [Fintype V] in
/-- Every coordinate of `indicatorWeight Ω` lies in $[0, 1]$. -/
theorem indicatorWeight_mem_Icc (Ω : Finset V) (v : V) :
    indicatorWeight Ω v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [indicatorWeight_apply]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
omit [Fintype V] in
/-- Every coordinate of `indicatorWeight Ω` is $0$ or $1$. -/
theorem indicatorWeight_eq_zero_or_one (Ω : Finset V) (v : V) :
    indicatorWeight Ω v = 0 ∨ indicatorWeight Ω v = 1 := by
  by_cases h : v ∈ Ω <;> simp [indicatorWeight, h]
omit [Fintype V] in
/-- `indicatorWeight` is injective on `Finset V`. -/
theorem indicatorWeight_injective : Function.Injective (indicatorWeight (V := V)) := by
  intro Ω₁ Ω₂ h; ext v; have hv := congr_fun h v
  by_cases h1 : v ∈ Ω₁ <;> by_cases h2 : v ∈ Ω₂ <;> simp_all [indicatorWeight]
omit [Fintype V] in
/-- Erasing $v \in \Omega$ subtracts `Pi.single v 1` from `indicatorWeight Ω`. -/
theorem indicatorWeight_erase {Ω : Finset V} {v : V} (hv : v ∈ Ω) :
    indicatorWeight (Ω.erase v) = indicatorWeight Ω - Pi.single v 1 := by
  ext w; by_cases hw : w = v <;> simp [indicatorWeight, hw, hv]
omit [Fintype V] in
/-- Inserting $v \notin \Omega$ adds `Pi.single v 1` to `indicatorWeight Ω`. -/
theorem indicatorWeight_insert {Ω : Finset V} {v : V} (hv : v ∉ Ω) :
    indicatorWeight (insert v Ω) = indicatorWeight Ω + Pi.single v 1 := by
  ext w; by_cases hw : w = v <;> simp [indicatorWeight, hw, hv]

/-- Evaluating $C_W(x)$ at $\mathbf{1}_\Omega$ recovers $C_{(W, \Omega)}$. -/
theorem weightedFrameOperator_indicatorWeight {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (L : ℕ) (Ω : Finset V) :
    weightedFrameOperator A ιW L (indicatorWeight Ω) = subspaceFrameOperator A ιW Ω L := by
  rw [weightedFrameOperator_def, subspaceFrameOperator_eq_sum_singleton A ιW Ω L,
    ← Finset.sum_subset (Finset.subset_univ Ω)]
  · exact Finset.sum_congr rfl fun v hv ↦ by simp [indicatorWeight, hv]
  · intro v _ hv; simp [indicatorWeight, hv]
/-- $C_W(0) = 0$. -/
@[simp, grind =]
theorem weightedFrameOperator_zero {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) :
    weightedFrameOperator A ιW L 0 = 0 := by simp [weightedFrameOperator]
/-- Additivity $C_W(x + y) = C_W(x) + C_W(y)$. -/
theorem weightedFrameOperator_add {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (x y : V → ℝ) : weightedFrameOperator A ιW L (x + y) =
      weightedFrameOperator A ιW L x + weightedFrameOperator A ιW L y := by
  simp only [weightedFrameOperator_def, Pi.add_apply, Complex.ofReal_add, add_smul,
    Finset.sum_add_distrib]
/-- $\mathbb{R}$-homogeneity $C_W(c x) = c C_W(x)$. -/
theorem weightedFrameOperator_smul {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (c : ℝ) (x : V → ℝ) :
    weightedFrameOperator A ιW L (c • x) = (c : ℂ) • weightedFrameOperator A ιW L x := by
  simp only [weightedFrameOperator_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Finset.smul_sum, mul_smul]
/-- Subtraction identity $C_W(x - y) = C_W(x) - C_W(y)$. -/
theorem weightedFrameOperator_sub {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (x y : V → ℝ) : weightedFrameOperator A ιW L (x - y) =
      weightedFrameOperator A ιW L x - weightedFrameOperator A ιW L y := by
  simp only [weightedFrameOperator_def, Pi.sub_apply, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib]
/-- Evaluating $C_W$ on `Pi.single v c` yields $c C_{(W, \{v\})}$. -/
theorem weightedFrameOperator_single {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (v : V) (c : ℝ) : weightedFrameOperator A ιW L (Pi.single v c) =
      (c : ℂ) • subspaceFrameOperator A ιW ({v} : Finset V) L := by
  rw [weightedFrameOperator_def, Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [Pi.single_eq_of_ne hw]
  · intro hv; exact (hv (Finset.mem_univ v)).elim
/-- Evaluating $C_W$ on `Pi.single v 1` yields $C_{(W, \{v\})}$. -/
@[simp, grind =]
theorem weightedFrameOperator_single_one {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (L : ℕ) (v : V) : weightedFrameOperator A ιW L (Pi.single v 1) =
      subspaceFrameOperator A ιW ({v} : Finset V) L := by
  rw [weightedFrameOperator_single, Complex.ofReal_one, one_smul]
/-- For every $x : V \to \mathbb{R}$, $C_W(x)$ is Hermitian. -/
theorem isHermitian_weightedFrameOperator {m : Type*} (A : Matrix V V ℂ) (ιW : Matrix V m ℂ)
    (L : ℕ) (x : V → ℝ) : (weightedFrameOperator A ιW L x).IsHermitian := by
  rw [IsHermitian, weightedFrameOperator_def, conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (isHermitian_subspaceFrameOperator A ιW ({v} : Finset V) L).eq]
/-- For $x \ge 0$, $C_W(x)$ is positive semidefinite. -/
theorem posSemidef_weightedFrameOperator {m : Type*} [Finite m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (L : ℕ) {x : V → ℝ} (hx : ∀ v : V, 0 ≤ x v) :
    (weightedFrameOperator A ιW L x).PosSemidef := by
  rw [weightedFrameOperator_def]; refine posSemidef_sum _ fun v _ ↦ ?_
  have hxv : (0 : ℂ) ≤ (x v : ℂ) := by exact_mod_cast hx v
  exact (posSemidef_subspaceFrameOperator A ιW ({v} : Finset V) L).smul hxv
/-- Loewner monotonicity: $x \le y$ implies $C_W(y) - C_W(x) \succeq 0$. -/
theorem posSemidef_weightedFrameOperator_sub_of_le {m : Type*} [Finite m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (L : ℕ) {x y : V → ℝ} (hxy : ∀ v : V, x v ≤ y v) :
    (weightedFrameOperator A ιW L y - weightedFrameOperator A ιW L x).PosSemidef := by
  rw [← weightedFrameOperator_sub]
  exact posSemidef_weightedFrameOperator A ιW L fun v ↦ sub_nonneg.mpr (hxy v)
/-- Coordinatewise dominance preserves positive definiteness of $C_W$. -/
theorem posDef_weightedFrameOperator_of_le {m : Type*} [Finite m] {A : Matrix V V ℂ}
    {ιW : Matrix V m ℂ} {L : ℕ} {x y : V → ℝ}
    (hx : (weightedFrameOperator A ιW L x).PosDef) (hxy : ∀ v : V, x v ≤ y v) :
    (weightedFrameOperator A ιW L y).PosDef := by
  simpa only [add_sub_cancel] using
    hx.add_posSemidef (posSemidef_weightedFrameOperator_sub_of_le A ιW L hxy)
/-- The positive-definite domain $\{x : V \to \mathbb{R} \mid C_W(x) \succ 0\}$ is convex. -/
theorem convex_posDef_weightedFrameOperator {m : Type*} [Finite m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (L : ℕ) :
    Convex ℝ {x : V → ℝ | (weightedFrameOperator A ιW L x).PosDef} := by
  have := Fintype.ofFinite m
  intro x hx y hy a b ha hb hab
  change (weightedFrameOperator A ιW L (a • x + b • y)).PosDef
  rw [weightedFrameOperator_add, weightedFrameOperator_smul, weightedFrameOperator_smul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simpa using hx
    · have hsmul (c : ℝ) (M : Matrix m m ℂ) : (c : ℂ) • M = c • M := by
        ext; simp [Complex.real_smul]
      rw [hsmul, hsmul]; exact (hx.smul ha_pos).add (hy.smul hb_pos)

/-- Real trace-inverse objective $F(x) = \mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1})$. -/
noncomputable def traceInvObjective {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) : ℝ :=
  RCLike.re (weightedFrameOperator A ιW L x)⁻¹.trace
theorem traceInvObjective_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) :
    traceInvObjective A ιW L x = RCLike.re (weightedFrameOperator A ιW L x)⁻¹.trace := by rfl
/-- Extended-real guarded trace-inverse objective taking value `⊤` outside $C_W(x) \succ 0$. -/
noncomputable def extTraceInvObjective {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) : ℝ≥0∞ :=
  by classical exact
    if (weightedFrameOperator A ιW L x).PosDef then ENNReal.ofReal (traceInvObjective A ιW L x)
    else ⊤
theorem extTraceInvObjective_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix V V ℂ)
    (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) : extTraceInvObjective A ιW L x =
      by classical exact
        if (weightedFrameOperator A ιW L x).PosDef then ENNReal.ofReal (traceInvObjective A ιW L x)
        else ⊤ := by rfl
section ImplicitTrace
variable {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {L : ℕ}
  {x y : V → ℝ}
/-- On $C_W(x) \succ 0$, `extTraceInvObjective` equals `ENNReal.ofReal (traceInvObjective ...)`. -/
theorem extTraceInvObjective_of_posDef (hx : (weightedFrameOperator A ιW L x).PosDef) :
    extTraceInvObjective A ιW L x = ENNReal.ofReal (traceInvObjective A ιW L x) := by
  rw [extTraceInvObjective_def]; simp [hx]
/-- Outside $C_W(x) \succ 0$, `extTraceInvObjective` equals `⊤`. -/
theorem extTraceInvObjective_of_not_posDef (hx : ¬(weightedFrameOperator A ιW L x).PosDef) :
    extTraceInvObjective A ιW L x = ⊤ := by rw [extTraceInvObjective_def]; simp [hx]
/-- `extTraceInvObjective A ιW L x < ⊤` iff $C_W(x) \succ 0$. -/
@[simp]
theorem extTraceInvObjective_lt_top_iff (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (x : V → ℝ) : extTraceInvObjective A ιW L x < ⊤ ↔ (weightedFrameOperator A ιW L x).PosDef := by
  by_cases hx : (weightedFrameOperator A ιW L x).PosDef
  · simp [extTraceInvObjective_of_posDef hx, hx]
  · simp [extTraceInvObjective_of_not_posDef hx, hx]
/-- Evaluating `traceInvObjective` at $\mathbf{1}_\Omega$ gives $C_{(W, \Omega)}^{-1}$ trace. -/
theorem traceInvObjective_indicatorWeight_eq (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (Ω : Finset V) : traceInvObjective A ιW L (indicatorWeight Ω) =
      RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace := by
  rw [traceInvObjective_def, weightedFrameOperator_indicatorWeight]
/-- Scaling `traceInvObjective` at $\mathbf{1}_\Omega$ by $\sigma^2$ recovers `subspaceMSE`. -/
theorem traceInvObjective_indicatorWeight (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ)
    (Ω : Finset V) (σ : ℝ) :
    σ ^ 2 * traceInvObjective A ιW L (indicatorWeight Ω) = subspaceMSE A ιW Ω L σ := by
  rw [traceInvObjective_indicatorWeight_eq, subspaceMSE_def]
/-- When $C_W(x) \succ 0$, `traceInvObjective A ιW L x ≥ 0`. -/
theorem traceInvObjective_nonneg (hx : (weightedFrameOperator A ιW L x).PosDef) :
    0 ≤ traceInvObjective A ιW L x := (RCLike.nonneg_iff.mp hx.inv.posSemidef.trace_nonneg).1
/-- When `m` is nonempty and $C_W(x) \succ 0$, `traceInvObjective A ιW L x > 0`. -/
theorem traceInvObjective_pos [Nonempty m] (hx : (weightedFrameOperator A ιW L x).PosDef) :
    0 < traceInvObjective A ιW L x := by
  rw [traceInvObjective_def, re_trace_inv_eq_sum_inv_eigenvalues hx]
  exact Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hx.eigenvalues_pos j)) Finset.univ_nonempty
/-- `extTraceInvObjective` inequality from a `PosDef` point propagates `PosDef` and real bound. -/
theorem posDef_and_traceInvObjective_le_of_extTraceInvObjective_le
    (hx : (weightedFrameOperator A ιW L x).PosDef)
    (hle : extTraceInvObjective A ιW L y ≤ extTraceInvObjective A ιW L x) :
    (weightedFrameOperator A ιW L y).PosDef ∧
      traceInvObjective A ιW L y ≤ traceInvObjective A ιW L x := by
  have hy : (weightedFrameOperator A ιW L y).PosDef := (extTraceInvObjective_lt_top_iff _ _ _ y).mp
    (hle.trans_lt ((extTraceInvObjective_lt_top_iff A ιW L x).mpr hx))
  rw [extTraceInvObjective_of_posDef hy, extTraceInvObjective_of_posDef hx,
    ENNReal.ofReal_le_ofReal_iff (traceInvObjective_nonneg hx)] at hle
  exact ⟨hy, hle⟩
/-- Loewner antitone property of `traceInvObjective` on the positive-definite cone. -/
theorem traceInvObjective_anti (hx : (weightedFrameOperator A ιW L x).PosDef)
    (hxy : ∀ v : V, x v ≤ y v) : traceInvObjective A ιW L y ≤ traceInvObjective A ιW L x :=
  re_trace_inv_le_of_posSemidef_sub hx (posSemidef_weightedFrameOperator_sub_of_le A ιW L hxy)
/-- Loewner operator convexity of matrix inversion via Schur complements. -/
theorem posDef_convex_inv_sub {C₁ C₂ : Matrix m m ℂ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a : ℂ) • C₁⁻¹ + (b : ℂ) • C₂⁻¹ - ((a : ℂ) • C₁ + (b : ℂ) • C₂)⁻¹).PosSemidef := by
  have hsmul (c : ℝ) (M : Matrix m m ℂ) : (c : ℂ) • M = c • M := by ext; simp [Complex.real_smul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp [PosSemidef.zero]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simp [PosSemidef.zero]
    · have hC : ((a : ℂ) • C₁ + (b : ℂ) • C₂).PosDef := by
        rw [hsmul, hsmul]; exact (hC₁.smul ha_pos).add (hC₂.smul hb_pos)
      let _ : Invertible C₁ := hC₁.isUnit.invertible; let _ : Invertible C₂ := hC₂.isUnit.invertible
      let _ : Invertible ((a : ℂ) • C₁ + (b : ℂ) • C₂) := hC.isUnit.invertible
      let Iₘ : Matrix m m ℂ := 1
      have hF₁ : (Matrix.fromBlocks C₁ Iₘ Iₘᴴ C₁⁻¹).PosSemidef := by
        rw [PosDef.fromBlocks₁₁ Iₘ C₁⁻¹ hC₁]; simpa [Iₘ] using PosSemidef.zero
      have hF₂ : (Matrix.fromBlocks C₂ Iₘ Iₘᴴ C₂⁻¹).PosSemidef := by
        rw [PosDef.fromBlocks₁₁ Iₘ C₂⁻¹ hC₂]; simpa [Iₘ] using PosSemidef.zero
      have haC : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
      have hbC : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
      have hsum := (hF₁.smul haC).add (hF₂.smul hbC)
      have hI : (a : ℂ) • Iₘ + (b : ℂ) • Iₘ = Iₘ := by
        rw [← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]
      have hIH : (a : ℂ) • Iₘᴴ + (b : ℂ) • Iₘᴴ = Iₘᴴ := by
        rw [← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]
      rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, hI, hIH] at hsum
      simpa [Iₘ] using (PosDef.fromBlocks₁₁ Iₘ ((a : ℂ) • C₁⁻¹ + (b : ℂ) • C₂⁻¹) hC).mp hsum
/-- Convexity of `traceInvObjective` on $\{x : V \to \mathbb{R} \mid C_W(x) \succ 0\}$. -/
theorem convexOn_traceInvObjective (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) :
    ConvexOn ℝ {x : V → ℝ | (weightedFrameOperator A ιW L x).PosDef}
      (traceInvObjective A ιW L) := by
  refine ⟨convex_posDef_weightedFrameOperator A ιW L, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [traceInvObjective_def, smul_eq_mul, weightedFrameOperator_add,
    weightedFrameOperator_smul]
  have hre := (RCLike.nonneg_iff.mp (posDef_convex_inv_sub hx hy ha hb hab).trace_nonneg).1
  rw [trace_sub, trace_add, trace_smul, trace_smul, map_sub, map_add] at hre
  simp only [RCLike.re_eq_complex_re, smul_eq_mul, Complex.re_ofReal_mul] at hre ⊢
  linarith
end ImplicitTrace
end WeightedFrameOperator

/-! ## Section 2: Canonical $\ell^1$/$\ell^2$ Feasible Sets and Combinatorial Equivalence -/
section FeasibleSets
variable {V : Type*} [Fintype V]

/-- For $x \ge 0$, `‖WithLp.toLp 1 x‖` equals $\sum_{v \in V} x_v$. -/
theorem norm_toLp_one_eq_sum_of_nonneg {x : V → ℝ} (hx : ∀ v : V, 0 ≤ x v) :
    ‖WithLp.toLp 1 x‖ = ∑ v : V, x v := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [WithLp.ofLp_toLp, Real.norm_of_nonneg (hx v)]
/-- For $x : V \to [0, 1]$, `‖WithLp.toLp 1 x‖` equals $\sum_{v \in V} x_v$. -/
theorem norm_toLp_one_eq_sum_of_mem_Icc {x : V → ℝ} (hx : ∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) :
    ‖WithLp.toLp 1 x‖ = ∑ v : V, x v := norm_toLp_one_eq_sum_of_nonneg fun v ↦ (hx v).1
private lemma sq_norm_toLp_two_eq_sum (x : V → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ v : V, (x v) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp
private lemma inner_toLp_two_eq_sum (x y : V → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = ∑ v : V, x v * y v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
/-- Canonical $\ell^1$ stopping criterion `0 < ‖WithLp.toLp 1 (x - y)‖ ↔ x ≠ y`. -/
theorem norm_toLp_one_sub_pos_iff_ne (x y : V → ℝ) :
    0 < ‖WithLp.toLp 1 (x - y)‖ ↔ x ≠ y := by
  rw [norm_pos_iff, Ne, WithLp.toLp_eq_zero, sub_eq_zero]
/-- Subset stopping criterion `0 < ‖WithLp.toLp 1 (1_Ω - 1_{Ω'})‖ ↔ Ω ≠ Ω'`. -/
theorem norm_toLp_one_indicatorWeight_sub_pos_iff_ne [DecidableEq V] (Ω Ω' : Finset V) :
    0 < ‖WithLp.toLp 1 (indicatorWeight Ω - indicatorWeight Ω')‖ ↔ Ω ≠ Ω' := by
  rw [norm_toLp_one_sub_pos_iff_ne, Ne, indicatorWeight_injective.eq_iff]
/-- `‖WithLp.toLp 1 (indicatorWeight Ω)‖ = Ω.card`. -/
@[simp, grind =]
theorem norm_toLp_one_indicatorWeight [DecidableEq V] (Ω : Finset V) :
    ‖WithLp.toLp 1 (indicatorWeight Ω)‖ = (Ω.card : ℝ) := by
  rw [norm_toLp_one_eq_sum_of_nonneg (indicatorWeight_nonneg Ω)]; simp [indicatorWeight]
/-- `‖WithLp.toLp 2 (indicatorWeight Ω)‖ ^ 2 = Ω.card`. -/
@[simp, grind =]
theorem sq_norm_toLp_two_indicatorWeight [DecidableEq V] (Ω : Finset V) :
    ‖WithLp.toLp 2 (indicatorWeight Ω)‖ ^ 2 = (Ω.card : ℝ) := by
  rw [sq_norm_toLp_two_eq_sum]
  have hsq (v : V) : (indicatorWeight Ω v) ^ 2 = indicatorWeight Ω v := by
    by_cases h : v ∈ Ω <;> simp [indicatorWeight, h]
  simp_rw [hsq]; simp [indicatorWeight]
/-- On $[0, 1]^V$, `‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 1 x‖`. -/
theorem sq_norm_toLp_two_le_norm_toLp_one_of_mem_Icc {x : V → ℝ}
    (hx : ∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 1 x‖ := by
  rw [sq_norm_toLp_two_eq_sum, norm_toLp_one_eq_sum_of_mem_Icc hx]
  exact Finset.sum_le_sum fun v _ ↦ by rw [sq]; exact mul_le_of_le_one_right (hx v).1 (hx v).2
/-- For binary $x \in \{0, 1\}^V$, `‖WithLp.toLp 2 x‖ ^ 2 = ‖WithLp.toLp 1 x‖`. -/
theorem sq_norm_toLp_two_eq_norm_toLp_one_of_binary {x : V → ℝ}
    (hx : ∀ v : V, x v = 0 ∨ x v = 1) : ‖WithLp.toLp 2 x‖ ^ 2 = ‖WithLp.toLp 1 x‖ := by
  rw [sq_norm_toLp_two_eq_sum, PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun v _ ↦ by rcases hx v with h | h <;> simp [h]
/-- For $x \in [0, 1]^V$, `‖WithLp.toLp 2 x‖ ^ 2 = ‖WithLp.toLp 1 x‖` iff $x \in \{0, 1\}^V$. -/
theorem sq_norm_toLp_two_eq_norm_toLp_one_iff_binary {x : V → ℝ}
    (hx : ∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ‖WithLp.toLp 1 x‖ ↔ ∀ v : V, x v = 0 ∨ x v = 1 := by
  refine ⟨fun heq v ↦ ?_, sq_norm_toLp_two_eq_norm_toLp_one_of_binary⟩
  have hdiff : ∑ w : V, (x w - (x w) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, ← norm_toLp_one_eq_sum_of_mem_Icc hx, ← sq_norm_toLp_two_eq_sum,
      heq, sub_self]
  have hnn : ∀ w ∈ (Finset.univ : Finset V), 0 ≤ x w - (x w) ^ 2 := fun w _ ↦ by
    rw [sub_nonneg, sq]; exact mul_le_of_le_one_right (hx w).1 (hx w).2
  have hv0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff v (Finset.mem_univ v)
  rcases mul_eq_zero.mp (show x v * (1 - x v) = 0 by linarith [hv0]) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1).symm

/-- Binary feasible set $\{x : V \to \mathbb{R} \mid x \in \{0, 1\}^V \wedge \|x\|_1 = s\}$. -/
def BinaryFeasibleSet (s : ℕ) : Set (V → ℝ) :=
  {x | (∀ v : V, x v = 0 ∨ x v = 1) ∧ ‖WithLp.toLp 1 x‖ = (s : ℝ)}
@[simp, grind =]
theorem mem_binaryFeasibleSet_iff (s : ℕ) (x : V → ℝ) :
    x ∈ BinaryFeasibleSet s ↔ (∀ v : V, x v = 0 ∨ x v = 1) ∧ ‖WithLp.toLp 1 x‖ = (s : ℝ) := Iff.rfl
/-- Convex relaxed feasible set $\{x \in [0, 1]^V \mid \|x\|_1 = s\}$. -/
def RelaxedFeasibleSet (s : ℕ) : Set (V → ℝ) :=
  {x | (∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ‖WithLp.toLp 1 x‖ = (s : ℝ)}
@[simp, grind =]
theorem mem_relaxedFeasibleSet_iff (s : ℕ) (x : V → ℝ) : x ∈ RelaxedFeasibleSet s ↔
    (∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ‖WithLp.toLp 1 x‖ = (s : ℝ) := Iff.rfl
/-- Sum characterization of `RelaxedFeasibleSet s`. -/
theorem mem_relaxedFeasibleSet_iff_sum (s : ℕ) (x : V → ℝ) : x ∈ RelaxedFeasibleSet s ↔
    (∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ v : V, x v = (s : ℝ) :=
  and_congr_right fun hx ↦ by rw [norm_toLp_one_eq_sum_of_mem_Icc hx]
/-- $\ell^2$-constrained feasible set $\{x \in [0, 1]^V \mid \|x\|_2^2 = s\}$. -/
def L2ConstrainedFeasibleSet (s : ℕ) : Set (V → ℝ) :=
  {x | (∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ‖WithLp.toLp 2 x‖ ^ 2 = (s : ℝ)}
@[simp, grind =]
theorem mem_l2ConstrainedFeasibleSet_iff (s : ℕ) (x : V → ℝ) : x ∈ L2ConstrainedFeasibleSet s ↔
    (∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1) ∧ ‖WithLp.toLp 2 x‖ ^ 2 = (s : ℝ) := Iff.rfl

/-- `indicatorWeight Ω ∈ BinaryFeasibleSet s` iff `Ω.card = s`. -/
theorem indicatorWeight_mem_binaryFeasibleSet_iff [DecidableEq V] (Ω : Finset V) (s : ℕ) :
    indicatorWeight Ω ∈ BinaryFeasibleSet s ↔ Ω.card = s := by
  rw [mem_binaryFeasibleSet_iff, norm_toLp_one_indicatorWeight, Nat.cast_inj,
    and_iff_right (indicatorWeight_eq_zero_or_one Ω)]
/-- `x ∈ BinaryFeasibleSet s` iff $x = \mathbf{1}_\Omega$ for some $\Omega$ with $|\Omega| = s$. -/
theorem mem_binaryFeasibleSet_iff_exists_finset [DecidableEq V] (s : ℕ) (x : V → ℝ) :
    x ∈ BinaryFeasibleSet s ↔ ∃ Ω : Finset V, Ω.card = s ∧ x = indicatorWeight Ω := by
  refine ⟨fun ⟨hbin, hnorm⟩ ↦ ?_, fun ⟨Ω, hcard, hx⟩ ↦ hx ▸
    (indicatorWeight_mem_binaryFeasibleSet_iff Ω s).mpr hcard⟩
  let Ω := @Finset.filter V (fun v ↦ x v = 1) (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hxΩ : x = indicatorWeight Ω := by
    ext v; simp only [indicatorWeight_apply, Ω, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbin v with h | h <;> simp [h]
  refine ⟨Ω, ?_, hxΩ⟩; rw [hxΩ, norm_toLp_one_indicatorWeight] at hnorm; exact Nat.cast_inj.mp hnorm
/-- Bijection between `{Ω : Finset V // Ω.card = s}` and `BinaryFeasibleSet s`. -/
noncomputable def indicatorWeightEquivBinaryFeasibleSet [DecidableEq V] (s : ℕ) :
    {Ω : Finset V // Ω.card = s} ≃ BinaryFeasibleSet (V := V) s :=
  Equiv.ofBijective
    (fun Ω ↦ ⟨indicatorWeight Ω.1, (indicatorWeight_mem_binaryFeasibleSet_iff Ω.1 s).mpr Ω.2⟩)
    ⟨fun Ω₁ Ω₂ h ↦ Subtype.ext (indicatorWeight_injective (congrArg Subtype.val h)),
     fun ⟨x, hx⟩ ↦ by
       rcases (mem_binaryFeasibleSet_iff_exists_finset s x).mp hx with ⟨Ω, hcard, rfl⟩
       exact ⟨⟨Ω, hcard⟩, rfl⟩⟩
/-- Membership in `BinaryFeasibleSet s` implies $s \le |V|$. -/
theorem le_card_of_mem_binaryFeasibleSet {s : ℕ} {x : V → ℝ} (hx : x ∈ BinaryFeasibleSet s) :
    s ≤ Fintype.card V := by
  classical
  rcases (mem_binaryFeasibleSet_iff_exists_finset s x).mp hx with ⟨Ω, rfl, _⟩
  exact Ω.card_le_univ
/-- `BinaryFeasibleSet s ⊆ RelaxedFeasibleSet s`. -/
theorem binaryFeasibleSet_subset_relaxedFeasibleSet (s : ℕ) :
    BinaryFeasibleSet (V := V) s ⊆ RelaxedFeasibleSet s := by
  rintro x ⟨hbin, hnorm⟩; refine ⟨fun v ↦ ?_, hnorm⟩; rcases hbin v with h | h <;> simp [h]
/-- `BinaryFeasibleSet s = RelaxedFeasibleSet s ∩ L2ConstrainedFeasibleSet s`. -/
theorem binaryFeasibleSet_eq_relaxed_inter_l2Constrained (s : ℕ) :
    BinaryFeasibleSet (V := V) s = RelaxedFeasibleSet s ∩ L2ConstrainedFeasibleSet s := by
  ext x; simp only [Set.mem_inter_iff, mem_binaryFeasibleSet_iff, mem_relaxedFeasibleSet_iff,
    mem_l2ConstrainedFeasibleSet_iff]
  refine ⟨fun ⟨hbin, h1⟩ ↦ ?_, fun ⟨⟨hIcc, h1⟩, ⟨_, h2⟩⟩ ↦ ?_⟩
  · have hIcc := (binaryFeasibleSet_subset_relaxedFeasibleSet s ⟨hbin, h1⟩).1
    exact ⟨⟨hIcc, h1⟩, ⟨hIcc, by rw [sq_norm_toLp_two_eq_norm_toLp_one_of_binary hbin, h1]⟩⟩
  · exact ⟨(sq_norm_toLp_two_eq_norm_toLp_one_iff_binary hIcc).mp (h2.trans h1.symm), h1⟩
/-- `RelaxedFeasibleSet s` is convex. -/
theorem convex_relaxedFeasibleSet (s : ℕ) : Convex ℝ (RelaxedFeasibleSet (V := V) s) := by
  intro x hx y hy a b ha hb hab
  rw [mem_relaxedFeasibleSet_iff_sum] at hx hy ⊢
  refine ⟨fun v ↦ (convex_Icc (0 : ℝ) 1) (hx.1 v) (hy.1 v) ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, ← add_mul, hab, one_mul]
/-- Convexity of `traceInvObjective` on the positive-definite slice of `RelaxedFeasibleSet s`. -/
theorem convexOn_relaxedFeasibleSet_posDef_traceInvObjective [DecidableEq V] {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) :
    ConvexOn ℝ {x ∈ RelaxedFeasibleSet (V := V) s | (weightedFrameOperator A ιW L x).PosDef}
      (traceInvObjective A ιW L) :=
  (convexOn_traceInvObjective A ιW L).subset (fun _ hx ↦ hx.2)
    ((convex_relaxedFeasibleSet s).inter (convex_posDef_weightedFrameOperator A ιW L))
/-- Extended-real optimal-value equivalence between size-$s$ subsets and `BinaryFeasibleSet s`. -/
theorem iInf_extTraceInvObjective_finset_eq_iInf_binaryFeasibleSet [DecidableEq V] {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) :
    (⨅ (Ω : Finset V) (_ : Ω.card = s), extTraceInvObjective A ιW L (indicatorWeight Ω)) =
      ⨅ x ∈ BinaryFeasibleSet s, extTraceInvObjective A ιW L x := by
  rw [iInf_subtype', iInf_subtype']
  exact (indicatorWeightEquivBinaryFeasibleSet (V := V) s).iInf_congr fun _ ↦ rfl
/-- Guarded real optimal-value equivalence on the positive-definite locus. -/
theorem sInf_traceInvObjective_finset_eq_sInf_binaryFeasibleSet [DecidableEq V] {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) :
    sInf ((fun Ω ↦ RCLike.re (subspaceFrameOperator A ιW Ω L)⁻¹.trace) ''
        {Ω : Finset V | Ω.card = s ∧ (subspaceFrameOperator A ιW Ω L).PosDef}) =
      sInf (traceInvObjective A ιW L ''
        {x ∈ BinaryFeasibleSet s | (weightedFrameOperator A ιW L x).PosDef}) := by
  congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨Ω, ⟨hcard, hpos⟩, rfl⟩
    exact ⟨indicatorWeight Ω, ⟨(indicatorWeight_mem_binaryFeasibleSet_iff Ω s).mpr hcard,
      by rwa [weightedFrameOperator_indicatorWeight]⟩, traceInvObjective_indicatorWeight_eq _ _ _ Ω⟩
  · rintro ⟨x, ⟨hx, hpos⟩, rfl⟩
    rcases (mem_binaryFeasibleSet_iff_exists_finset s x).mp hx with ⟨Ω, hcard, rfl⟩
    rw [weightedFrameOperator_indicatorWeight] at hpos
    exact ⟨Ω, ⟨hcard, hpos⟩, (traceInvObjective_indicatorWeight_eq A ιW L Ω).symm⟩
end FeasibleSets

/-! ## Section 3: Worst-Out Best-In (Wo-Bi) Greedy Node Selection -/
section GreedyArgmin
variable {α β : Type*} [LinearOrder β]
private noncomputable def argminSet (S : Finset α) (g : α → β) : Finset α :=
  @Finset.filter α (fun a ↦ ∀ b ∈ S, g a ≤ g b) (fun _ ↦ Classical.propDecidable _) S
private lemma mem_argminSet_iff (S : Finset α) (g : α → β) (a : α) :
    a ∈ argminSet S g ↔ a ∈ S ∧ ∀ b ∈ S, g a ≤ g b := by simp [argminSet]
private lemma argminSet_nonempty (S : Finset α) (hS : S.Nonempty) (g : α → β) :
    (argminSet S g).Nonempty := by
  rcases S.exists_min_image g hS with ⟨a, haS, hag⟩; exact ⟨a, (mem_argminSet_iff ..).2 ⟨haS, hag⟩⟩
variable [LinearOrder α]
/-- Smallest-index tie-breaking $\argmin$ of `g : α → β` over `S : Finset α`. -/
noncomputable def argminFinset (S : Finset α) (hS : S.Nonempty) (g : α → β) : α :=
  (argminSet S g).min' (argminSet_nonempty S hS g)
/-- `argminFinset S hS g` belongs to `S`. -/
theorem argminFinset_mem (S : Finset α) (hS : S.Nonempty) (g : α → β) :
    argminFinset S hS g ∈ S :=
  ((mem_argminSet_iff S g _).mp (Finset.min'_mem _ (argminSet_nonempty S hS g))).1
/-- `argminFinset S hS g` minimizes `g` over `S`. -/
theorem argminFinset_le (S : Finset α) (hS : S.Nonempty) (g : α → β) :
    ∀ b ∈ S, g (argminFinset S hS g) ≤ g b :=
  ((mem_argminSet_iff S g _).mp (Finset.min'_mem _ (argminSet_nonempty S hS g))).2
/-- Smallest-index tie-breaking property of `argminFinset`. -/
theorem argminFinset_minimal (S : Finset α) (hS : S.Nonempty) (g : α → β) :
    ∀ b ∈ S, g b ≤ g (argminFinset S hS g) → argminFinset S hS g ≤ b := fun b hb hgb ↦
  Finset.min'_le _ b ((mem_argminSet_iff S g b).mpr ⟨hb, fun c hc ↦
    hgb.trans (argminFinset_le S hS g c hc)⟩)
end GreedyArgmin

section WorstOut
variable {V β : Type*} [LinearOrder V] [LinearOrder β]
/-- Worst-out vertex selection minimizing $f(\mathbf{1}_{\Omega \setminus \{v\}})$ over
$v \in \Omega$. -/
noncomputable def worstOutNode (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) : V :=
  argminFinset Ω hΩ fun v ↦ f (indicatorWeight (Ω.erase v))
/-- `worstOutNode f Ω hΩ ∈ Ω`. -/
theorem worstOutNode_mem (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    worstOutNode f Ω hΩ ∈ Ω :=
  argminFinset_mem Ω hΩ fun v ↦ f (indicatorWeight (Ω.erase v))
/-- Optimality of `worstOutNode` among single-node removals from `Ω`. -/
theorem worstOutNode_le (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    ∀ v ∈ Ω, f (indicatorWeight (Ω.erase (worstOutNode f Ω hΩ))) ≤
      f (indicatorWeight (Ω.erase v)) :=
  argminFinset_le Ω hΩ fun v ↦ f (indicatorWeight (Ω.erase v))
/-- Standard-basis formulation of `worstOutNode_le`. -/
theorem worstOutNode_le_sub_single (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    ∀ v ∈ Ω, f (indicatorWeight Ω - Pi.single (worstOutNode f Ω hΩ) 1) ≤
      f (indicatorWeight Ω - Pi.single v 1) := fun v hv ↦ by
  rw [← indicatorWeight_erase (worstOutNode_mem f Ω hΩ), ← indicatorWeight_erase hv]
  exact worstOutNode_le f Ω hΩ v hv
/-- Smallest-index tie-breaking property of `worstOutNode`. -/
theorem worstOutNode_minimal (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    ∀ v ∈ Ω, f (indicatorWeight (Ω.erase v)) ≤
      f (indicatorWeight (Ω.erase (worstOutNode f Ω hΩ))) → worstOutNode f Ω hΩ ≤ v :=
  argminFinset_minimal Ω hΩ fun v ↦ f (indicatorWeight (Ω.erase v))
end WorstOut

section GreedyWoBi
variable {V β : Type*} [Fintype V] [LinearOrder V] [LinearOrder β]
/-- Best-in vertex selection minimizing $f(\mathbf{1}_{\Omega' \cup \{v\}})$ outside $\Omega'$. -/
noncomputable def bestInNode (f : (V → ℝ) → β) (Ω' : Finset V)
    (hΩ' : (Finset.univ \ Ω').Nonempty) : V :=
  argminFinset (Finset.univ \ Ω') hΩ' fun v ↦ f (indicatorWeight (insert v Ω'))
/-- `bestInNode f Ω' hΩ' ∈ Finset.univ \ Ω'`. -/
theorem bestInNode_mem_sdiff (f : (V → ℝ) → β) (Ω' : Finset V)
    (hΩ' : (Finset.univ \ Ω').Nonempty) : bestInNode f Ω' hΩ' ∈ Finset.univ \ Ω' :=
  argminFinset_mem (Finset.univ \ Ω') hΩ' fun v ↦ f (indicatorWeight (insert v Ω'))
/-- `bestInNode f Ω' hΩ' ∉ Ω'`. -/
theorem bestInNode_notMem (f : (V → ℝ) → β) (Ω' : Finset V) (hΩ' : (Finset.univ \ Ω').Nonempty) :
    bestInNode f Ω' hΩ' ∉ Ω' := (Finset.mem_sdiff.mp (bestInNode_mem_sdiff f Ω' hΩ')).2
/-- Optimality of `bestInNode` among single-node additions outside `Ω'`. -/
theorem bestInNode_le (f : (V → ℝ) → β) (Ω' : Finset V) (hΩ' : (Finset.univ \ Ω').Nonempty) :
    ∀ v ∉ Ω', f (indicatorWeight (insert (bestInNode f Ω' hΩ') Ω')) ≤
      f (indicatorWeight (insert v Ω')) := fun v hv ↦
  argminFinset_le (Finset.univ \ Ω') hΩ' (fun u ↦ f (indicatorWeight (insert u Ω'))) v
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
/-- Standard-basis formulation of `bestInNode_le`. -/
theorem bestInNode_le_add_single (f : (V → ℝ) → β) (Ω' : Finset V)
    (hΩ' : (Finset.univ \ Ω').Nonempty) :
    ∀ v ∉ Ω', f (indicatorWeight Ω' + Pi.single (bestInNode f Ω' hΩ') 1) ≤
      f (indicatorWeight Ω' + Pi.single v 1) := fun v hv ↦ by
  rw [← indicatorWeight_insert (bestInNode_notMem f Ω' hΩ'), ← indicatorWeight_insert hv]
  exact bestInNode_le f Ω' hΩ' v hv
/-- Smallest-index tie-breaking property of `bestInNode`. -/
theorem bestInNode_minimal (f : (V → ℝ) → β) (Ω' : Finset V) (hΩ' : (Finset.univ \ Ω').Nonempty) :
    ∀ v ∉ Ω', f (indicatorWeight (insert v Ω')) ≤
      f (indicatorWeight (insert (bestInNode f Ω' hΩ') Ω')) → bestInNode f Ω' hΩ' ≤ v :=
  fun v hv hle ↦ argminFinset_minimal (Finset.univ \ Ω') hΩ'
    (fun u ↦ f (indicatorWeight (insert u Ω'))) v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩) hle
/-- Single Worst-Out Best-In (Wo-Bi) greedy swap step on a nonempty selection $\Omega$. -/
noncomputable def wobiStepFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) : Finset V :=
  let v_out := worstOutNode f Ω hΩ; let Ω' := Ω.erase v_out
  insert (bestInNode f Ω' ⟨v_out, by simp [Ω']⟩) Ω'
theorem wobiStepFinset_def (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    wobiStepFinset f Ω hΩ = let v_out := worstOutNode f Ω hΩ; let Ω' := Ω.erase v_out
      insert (bestInNode f Ω' ⟨v_out, by simp [Ω']⟩) Ω' := by rfl
/-- `wobiStepFinset` preserves vertex-set cardinality. -/
@[simp, grind =]
theorem card_wobiStepFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    (wobiStepFinset f Ω hΩ).card = Ω.card := by
  rw [wobiStepFinset_def]; dsimp only; set v_out := worstOutNode f Ω hΩ; set Ω' := Ω.erase v_out
  rw [Finset.card_insert_of_notMem (bestInNode_notMem f Ω' ⟨v_out, by simp [Ω']⟩),
    Finset.card_erase_add_one (worstOutNode_mem f Ω hΩ)]
/-- `wobiStepFinset` outputs a nonempty vertex set. -/
theorem nonempty_wobiStepFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    (wobiStepFinset f Ω hΩ).Nonempty := by rw [wobiStepFinset_def]; exact Finset.insert_nonempty _ _
/-- `wobiStepFinset` preserves membership in `BinaryFeasibleSet s`. -/
theorem indicatorWeight_wobiStepFinset_mem_binaryFeasibleSet (f : (V → ℝ) → β) (Ω : Finset V)
    (hΩ : Ω.Nonempty) {s : ℕ} (hfeas : indicatorWeight Ω ∈ BinaryFeasibleSet s) :
    indicatorWeight (wobiStepFinset f Ω hΩ) ∈ BinaryFeasibleSet s := by
  rw [indicatorWeight_mem_binaryFeasibleSet_iff] at hfeas ⊢; rw [card_wobiStepFinset, hfeas]
/-- Monotonic objective descent of `wobiStepFinset`. -/
theorem wobiStepFinset_objective_le (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    f (indicatorWeight (wobiStepFinset f Ω hΩ)) ≤ f (indicatorWeight Ω) := by
  rw [wobiStepFinset_def]; dsimp only; set v_out := worstOutNode f Ω hΩ; set Ω' := Ω.erase v_out
  have hle := bestInNode_le f Ω' ⟨v_out, by simp [Ω']⟩ v_out (Finset.notMem_erase v_out Ω)
  rwa [Finset.insert_erase (worstOutNode_mem f Ω hΩ)] at hle
/-- Guarded `extTraceInvObjective` Wo-Bi step never increases the extended objective. -/
theorem wobiStepFinset_extTraceInvObjective_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    extTraceInvObjective A ιW L
        (indicatorWeight (wobiStepFinset (extTraceInvObjective A ιW L) Ω hΩ)) ≤
      extTraceInvObjective A ιW L (indicatorWeight Ω) :=
  wobiStepFinset_objective_le (extTraceInvObjective A ιW L) Ω hΩ
/-- Positive-definiteness preservation and real descent of the `extTraceInvObjective` Wo-Bi step. -/
theorem posDef_and_traceInvObjective_wobiStepFinset_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {Ω : Finset V} (hΩ : Ω.Nonempty)
    (hpos : (subspaceFrameOperator A ιW Ω L).PosDef) :
    let Ω₁ := wobiStepFinset (extTraceInvObjective A ιW L) Ω hΩ
    (subspaceFrameOperator A ιW Ω₁ L).PosDef ∧
      traceInvObjective A ιW L (indicatorWeight Ω₁) ≤
        traceInvObjective A ιW L (indicatorWeight Ω) := by
  dsimp only; have hpos' : (weightedFrameOperator A ιW L (indicatorWeight Ω)).PosDef := by
    rwa [weightedFrameOperator_indicatorWeight]
  have h := posDef_and_traceInvObjective_le_of_extTraceInvObjective_le hpos'
    (wobiStepFinset_extTraceInvObjective_le A ιW L Ω hΩ)
  rwa [weightedFrameOperator_indicatorWeight] at h
/-- $n$-fold iteration of `wobiStepFinset`. -/
noncomputable def wobiIterFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    ℕ → Finset V
  | 0 => Ω
  | n + 1 => let Ωₙ := wobiIterFinset f Ω hΩ n
      if hΩₙ : Ωₙ.Nonempty then wobiStepFinset f Ωₙ hΩₙ else Ω
/-- Every iterate of `wobiIterFinset` is nonempty. -/
theorem nonempty_wobiIterFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) (n : ℕ) :
    (wobiIterFinset f Ω hΩ n).Nonempty := by
  induction n with
  | zero => exact hΩ
  | succ n ih =>
    dsimp only [wobiIterFinset]; rw [dite_eq_left_of_eq_true (eq_true ih)]
    exact nonempty_wobiStepFinset f _ ih
/-- Step recurrence for `wobiIterFinset`. -/
theorem wobiIterFinset_succ (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) (n : ℕ) :
    wobiIterFinset f Ω hΩ (n + 1) =
      wobiStepFinset f (wobiIterFinset f Ω hΩ n) (nonempty_wobiIterFinset f Ω hΩ n) :=
  dite_eq_left_of_eq_true (eq_true (nonempty_wobiIterFinset f Ω hΩ n))
/-- `wobiIterFinset` preserves cardinality at every step. -/
@[simp, grind =]
theorem card_wobiIterFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) (n : ℕ) :
    (wobiIterFinset f Ω hΩ n).card = Ω.card := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wobiIterFinset_succ, card_wobiStepFinset, ih]
/-- `wobiIterFinset` monotonically decreases the objective at every step. -/
theorem wobiIterFinset_objective_le (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) (n : ℕ) :
    f (indicatorWeight (wobiIterFinset f Ω hΩ n)) ≤ f (indicatorWeight Ω) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [wobiIterFinset_succ]; exact (wobiStepFinset_objective_le f _ _).trans ih
/-- Strict-improvement Wo-Bi step halting whenever the objective does not strictly decrease. -/
noncomputable def wobiStrictStepFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    Finset V :=
  let Ω' := wobiStepFinset f Ω hΩ
  if f (indicatorWeight Ω') < f (indicatorWeight Ω) then Ω' else Ω
/-- $n$-fold iteration of `wobiStrictStepFinset`. -/
noncomputable def wobiStrictIterFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    ℕ → Finset V
  | 0 => Ω
  | n + 1 => let Ωₙ := wobiStrictIterFinset f Ω hΩ n
      if hΩₙ : Ωₙ.Nonempty then wobiStrictStepFinset f Ωₙ hΩₙ else Ω
/-- Every iterate of `wobiStrictIterFinset` is nonempty and has cardinality `Ω.card`. -/
theorem nonempty_and_card_wobiStrictIterFinset (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty)
    (n : ℕ) : (wobiStrictIterFinset f Ω hΩ n).Nonempty ∧
      (wobiStrictIterFinset f Ω hΩ n).card = Ω.card := by
  induction n with
  | zero => exact ⟨hΩ, rfl⟩
  | succ n ih =>
    rcases ih with ⟨hne, hcard⟩
    have hstep : wobiStrictIterFinset f Ω hΩ (n + 1) = wobiStrictStepFinset f _ hne :=
      dite_eq_left_of_eq_true (eq_true hne)
    rw [hstep]; dsimp only [wobiStrictStepFinset]; split_ifs
    · exact ⟨nonempty_wobiStepFinset f _ hne, (card_wobiStepFinset f _ hne).trans hcard⟩
    · exact ⟨hne, hcard⟩
omit [LinearOrder V] in
/-- Strictly decreasing trajectories in `powersetCard s` have length `< (powersetCard s).card`. -/
theorem strict_descent_length_lt_card_powersetCard [DecidableEq V] (f : (V → ℝ) → β) {s N : ℕ}
    {seq : ℕ → Finset V} (hcard : ∀ k ≤ N, (seq k).card = s)
    (hstrict : ∀ k, k < N → f (indicatorWeight (seq (k + 1))) < f (indicatorWeight (seq k))) :
    N < ((Finset.univ : Finset V).powersetCard s).card := by
  have hanti : StrictAntiOn (fun k ↦ f (indicatorWeight (seq k))) (Finset.range (N + 1)) := by
    intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_range] at ha hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact hstrict a (by omega)
      · exact (hstrict b (by omega)).trans (ih (by omega) hlt)
  have hinj : Set.InjOn seq (Finset.range (N + 1)) := fun a ha b hb hseq ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd (congrArg (f ∘ indicatorWeight) hseq) (hanti ha hb hlt).ne'
    · rfl
    · exact absurd (congrArg (f ∘ indicatorWeight) hseq) (hanti hb ha hgt).ne
  have hmaps : Set.MapsTo seq (Finset.range (N + 1)) ((Finset.univ : Finset V).powersetCard s) :=
    fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hk
      exact Finset.mem_coe.mpr
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard k (by omega)⟩)
  have hle := Finset.card_le_card_of_injOn seq hmaps hinj
  rw [Finset.card_range] at hle; omega
/-- `wobiStrictIterFinset` halts at a fixed point within at most $\binom{|V|}{|\Omega|}$ steps. -/
theorem exists_wobiStrictIterFinset_fixedPoint (f : (V → ℝ) → β) (Ω : Finset V)
    (hΩ : Ω.Nonempty) : ∃ n ≤ ((Finset.univ : Finset V).powersetCard Ω.card).card,
      wobiStrictIterFinset f Ω hΩ (n + 1) = wobiStrictIterFinset f Ω hΩ n := by
  by_contra! hno
  let N := ((Finset.univ : Finset V).powersetCard Ω.card).card
  have hstrict : ∀ k < N, f (indicatorWeight (wobiStrictIterFinset f Ω hΩ (k + 1))) <
      f (indicatorWeight (wobiStrictIterFinset f Ω hΩ k)) := by
    intro k hk; have hne_step := hno k hk.le
    have hne := (nonempty_and_card_wobiStrictIterFinset f Ω hΩ k).1
    have hstep : wobiStrictIterFinset f Ω hΩ (k + 1) = wobiStrictStepFinset f _ hne :=
      dite_eq_left_of_eq_true (eq_true hne)
    rw [hstep] at hne_step ⊢; dsimp only [wobiStrictStepFinset] at hne_step ⊢
    simp [(ite_ne_right_iff.mp hne_step).1]
  exact lt_irrefl N (strict_descent_length_lt_card_powersetCard f (s := Ω.card) (N := N)
    (fun k _ ↦ (nonempty_and_card_wobiStrictIterFinset f Ω hΩ k).2) hstrict)
/-- The literal Algorithm 2 loop `wobiIterFinset` (`while ‖x - y‖₁ > 0` with smallest-index
tie-breaking) reaches a fixed point within at most $\binom{|V|}{|\Omega|}$ steps. -/
theorem exists_wobiIterFinset_fixedPoint (f : (V → ℝ) → β) (Ω : Finset V) (hΩ : Ω.Nonempty) :
    ∃ n ≤ ((Finset.univ : Finset V).powersetCard Ω.card).card,
      wobiIterFinset f Ω hΩ (n + 1) = wobiIterFinset f Ω hΩ n := by
  classical
  let rank : V → ℕ := fun v ↦ (Finset.univ.filter (fun u : V ↦ u < v)).card
  have hrank : StrictMono rank := fun a b hab ↦ Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hab⟩,
       fun heq ↦ by
         have ha : a ∈ Finset.univ.filter (fun u : V ↦ u < b) :=
           Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
         rw [← heq] at ha
         exact lt_irrefl a (Finset.mem_filter.mp ha).2⟩)
  let g : (V → ℝ) → Lex (β × ℕ) :=
    fun x ↦ toLex (f x, ∑ v ∈ Finset.univ.filter (fun v : V ↦ x v = 1), rank v)
  have hg_ind (S : Finset V) :
      g (indicatorWeight S) = toLex (f (indicatorWeight S), ∑ v ∈ S, rank v) := by
    have hfilt : Finset.univ.filter (fun v : V ↦ indicatorWeight S v = 1) = S := by
      ext v; simp [indicatorWeight]
    simp only [g, hfilt]
  by_contra! hno
  let N := ((Finset.univ : Finset V).powersetCard Ω.card).card
  have hstrict : ∀ k < N,
      g (indicatorWeight (wobiIterFinset f Ω hΩ (k + 1))) <
        g (indicatorWeight (wobiIterFinset f Ω hΩ k)) := by
    intro k hk
    set S := wobiIterFinset f Ω hΩ k
    have hSne : S.Nonempty := nonempty_wobiIterFinset f Ω hΩ k
    have hstep : wobiIterFinset f Ω hΩ (k + 1) = wobiStepFinset f S hSne :=
      wobiIterFinset_succ f Ω hΩ k
    have hne : wobiStepFinset f S hSne ≠ S := hstep ▸ hno k hk.le
    rw [hstep, hg_ind, hg_ind]
    have hle := wobiStepFinset_objective_le f S hSne
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
    · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq, ?_⟩)
      set v_out := worstOutNode f S hSne
      set S' := S.erase v_out
      have hv_out_mem : v_out ∈ S := worstOutNode_mem f S hSne
      have hS'_ne : (Finset.univ \ S').Nonempty := ⟨v_out, by simp [S']⟩
      set v_in := bestInNode f S' hS'_ne
      have hv_in_notMem : v_in ∉ S' := bestInNode_notMem f S' hS'_ne
      have hstep_eq : wobiStepFinset f S hSne = insert v_in S' := rfl
      have hv_ne : v_in ≠ v_out := fun h ↦ hne (by
        rw [hstep_eq, h, Finset.insert_erase hv_out_mem])
      have hv_le : v_in ≤ v_out := by
        refine bestInNode_minimal f S' hS'_ne v_out (Finset.notMem_erase v_out S) ?_
        rw [Finset.insert_erase hv_out_mem, ← hstep_eq, heq]
      have hv_lt : v_in < v_out := lt_of_le_of_ne hv_le hv_ne
      rw [hstep_eq, Finset.sum_insert hv_in_notMem, ← Finset.add_sum_erase S rank hv_out_mem]
      exact Nat.add_lt_add_right (hrank hv_lt) _
  exact lt_irrefl N (strict_descent_length_lt_card_powersetCard g (s := Ω.card) (N := N)
    (fun k _ ↦ card_wobiIterFinset f Ω hΩ k) hstrict)
end GreedyWoBi
end Papers.arxiv_2411_12670
