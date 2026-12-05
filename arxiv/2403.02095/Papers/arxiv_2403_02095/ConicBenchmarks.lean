module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Spectrahedron
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conic Benchmarks, Lifts, and an Unbounded Matrix Homotopy

This module formalizes, under standard Lean axioms, the $p$-norm ball and geometric programming
conic optimization benchmark families together with the unbounded spectrahedral homotopy
counterexample from Klingler and Netzer, *Homotopy Methods for Convex Optimization*
(`arXiv:2403.02095`):

1. **$p$-Norm balls and $p = 8$ lifts and Lagrange system**: `pNormBallFun`, `pNormBall`, concavity,
   non-convexity witness `not_convexOn_pNormBallFun_eight`, convexity, compactness, exact SDP and
   repaired SOCP lifts, unscaled SOCP characterization and counterexample, and the polynomial
   Lagrange multiplier system for `pNormBall 8 r`.
2. **Geometric programming**: `posynomial`, `expPosynomial`, `expConstraintFun`, `gpExpCoord`,
   `gpLogCoord`, logarithmic substitution, convexity, smoothness, and full `m`-constraint and
   single-monomial/single-constraint optimization equivalences (`posynomial_program_equiv_exp`,
   `single_monomial_gp_equiv_concave_max`).
3. **Unbounded matrix homotopy**: `matrixLinearHomotopy`, `example17A`, `example17B`, determinants,
   unit-disk endpoint spectrahedra, and the unbounded strip midpoint spectrahedron at `t = 1 / 2`.

## Main declarations

- `pNormBallFun`, `pNormBall`, `concaveOn_pNormBallFun`, `not_convexOn_pNormBallFun_eight`,
  `convex_pNormBall`, `isCompact_pNormBall`, `arrowEightMatrix`, `posSemidef_arrowEightMatrix_iff`,
  `twoByTwoSchur`, `posSemidef_twoByTwoSchur_iff`, `mem_pNormBall_eight_iff_sdp_lift`,
  `mem_pNormBall_eight_iff_socp_lift`, `mem_unscaled_socp_lift_eight_iff`,
  `unscaled_socp_lift_eight_counterexample`, `lagrange_system_of_isMaxOn_pNormBall_eight`.
- `posynomial`, `expPosynomial`, `expConstraintFun`, `gpExpCoord`, `gpLogCoord`,
  `posynomial_exp_eq`, `convexOn_expPosynomial`, `contDiff_expPosynomial`,
  `concaveOn_expConstraintFun`, `contDiff_expConstraintFun`, `gpFeasible`, `expGpFeasible`,
  `posynomial_program_equiv_exp`, `single_monomial_gp_equiv_concave_max`.
- `matrixLinearHomotopy`, `lmiEval_matrixLinearHomotopy`, `example17A`, `example17B`,
  `det_example17A`, `det_example17B`, `spectrahedron_example17A_eq_disk`,
  `spectrahedron_example17B_eq_disk`, `spectrahedron_example17_half_eq_strip`,
  `not_isBounded_spectrahedron_example17_half`.

## Source correspondence

From `main.tex` (`arXiv:2403.02095`):
- `\label{ssec:pnorm_ball}`, `\label{eq:Bp_optimization}`: `pNormBallFun`, `pNormBall`,
  `concaveOn_pNormBallFun`, `not_convexOn_pNormBallFun_eight`, `convex_pNormBall`,
  `isCompact_pNormBall`, `arrowEightMatrix`, `posSemidef_arrowEightMatrix_iff`, `twoByTwoSchur`,
  `posSemidef_twoByTwoSchur_iff`, `mem_pNormBall_eight_iff_sdp_lift`,
  `mem_pNormBall_eight_iff_socp_lift`, `mem_unscaled_socp_lift_eight_iff`,
  `unscaled_socp_lift_eight_counterexample`, `lagrange_system_of_isMaxOn_pNormBall_eight`.
- `\label{ssec:geometricProgramming}`: `posynomial`, `expPosynomial`, `expConstraintFun`,
  `gpExpCoord`, `gpLogCoord`, `posynomial_exp_eq`, `convexOn_expPosynomial`,
  `contDiff_expPosynomial`, `concaveOn_expConstraintFun`, `contDiff_expConstraintFun`,
  `gpFeasible`, `expGpFeasible`, `posynomial_program_equiv_exp`,
  `single_monomial_gp_equiv_concave_max`.
- `\label{sec:candidateHomotopy}`, `\label{ex:unbounded_homotopy}`: `matrixLinearHomotopy`,
  `lmiEval_matrixLinearHomotopy`, `example17A`, `example17B`, `det_example17A`, `det_example17B`,
  `spectrahedron_example17A_eq_disk`, `spectrahedron_example17B_eq_disk`,
  `spectrahedron_example17_half_eq_strip`, `not_isBounded_spectrahedron_example17_half`.
-/

public section

namespace Papers.arxiv_2403_02095

/-! ### $p$-Norm Balls and $p = 8$ Conic Lifts -/

section PNormBall

/-- Concave defining function $s_p(x) = r^p - \sum_{i=1}^n |x_i|^p$ of the $p$-norm ball of
radius `r` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def pNormBallFun {n : ℕ} (p r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  r ^ p - ∑ i : Fin n, |x.ofLp i| ^ p

lemma pNormBallFun_def {n : ℕ} (p r : ℝ) :
    pNormBallFun (n := n) p r = fun x ↦ r ^ p - ∑ i : Fin n, |x.ofLp i| ^ p := by rfl

@[simp, grind =] lemma pNormBallFun_apply {n : ℕ} (p r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pNormBallFun p r x = r ^ p - ∑ i : Fin n, |x.ofLp i| ^ p := by rfl

/-- The closed $p$-norm ball $\{x \in \mathbb{R}^n \mid r^p - \sum_{i=1}^n |x_i|^p \ge 0\}$ of
radius `r` in `EuclideanSpace ℝ (Fin n)`. -/
def pNormBall {n : ℕ} (p r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ pNormBallFun p r x}

lemma pNormBall_def {n : ℕ} (p r : ℝ) :
    pNormBall (n := n) p r = {x | 0 ≤ pNormBallFun p r x} := by rfl

@[simp, grind =] lemma mem_pNormBall_iff {n : ℕ} {p r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ pNormBall p r ↔ ∑ i : Fin n, |x.ofLp i| ^ p ≤ r ^ p := by
  rw [pNormBall_def, Set.mem_ofPred_eq, pNormBallFun_apply, sub_nonneg]

/-- For `1 ≤ p`, the defining function `pNormBallFun p r` is concave on `Set.univ`. -/
theorem concaveOn_pNormBallFun {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    ConcaveOn ℝ Set.univ (pNormBallFun (n := n) p r) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hterm : ∀ i : Fin n,
      |(a • x + b • y).ofLp i| ^ p ≤ a * |x.ofLp i| ^ p + b * |y.ofLp i| ^ p := fun i ↦ by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have habs : |a * x.ofLp i + b * y.ofLp i| ≤ a * |x.ofLp i| + b * |y.ofLp i| := by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x.ofLp i) (b * y.ofLp i)
    simpa only [smul_eq_mul] using (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)).trans
      ((convexOn_rpow hp).2 (abs_nonneg (x.ofLp i)) (abs_nonneg (y.ofLp i)) ha hb hab)
  have hsum : ∑ i : Fin n, |(a • x + b • y).ofLp i| ^ p ≤
      a * (∑ i : Fin n, |x.ofLp i| ^ p) + b * (∑ i : Fin n, |y.ofLp i| ^ p) := by
    simpa only [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum fun i _ ↦ hterm i
  simp only [pNormBallFun_apply, smul_eq_mul]
  have hr : (a + b) * r ^ p = r ^ p := by rw [hab, one_mul]
  linarith

/-- For `p = 8`, `r = 1`, and `n = 1`, the defining function `pNormBallFun (n := 1) 8 1` is not
convex on `Set.univ` (it vanishes at the boundary points `±1` and equals `1` at their midpoint
`0`). -/
theorem not_convexOn_pNormBallFun_eight :
    ¬ ConvexOn ℝ Set.univ (pNormBallFun (n := 1) 8 1) := by
  intro hc
  have h := hc.2 (Set.mem_univ (WithLp.toLp 2 ![-1])) (Set.mem_univ (WithLp.toLp 2 ![1]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [pNormBallFun_apply, Fin.sum_univ_one, Fin.isValue, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h
  norm_num at h

/-- For `1 ≤ p`, the $p$-norm ball `pNormBall p r` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_pNormBall {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    Convex ℝ (pNormBall (n := n) p r) := fun x hx y hy a b ha hb hab ↦ by
  rw [pNormBall_def, Set.mem_ofPred_eq] at hx hy ⊢
  have hc := (concaveOn_pNormBallFun (n := n) hp r).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hc
  exact (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)).trans hc

/-- For `1 ≤ p` and `0 ≤ r`, the $p$-norm ball `pNormBall p r` is compact in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_pNormBall {n : ℕ} {p r : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r) :
    IsCompact (pNormBall (n := n) p r) := by
  have hp0 : 0 < p := by linarith
  have hterm : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ |x.ofLp i| ^ p :=
    fun i ↦ (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).rpow_const
      fun _ ↦ Or.inr hp0.le
  have hcont : Continuous (pNormBallFun (n := n) p r) := by rw [pNormBallFun_def]; fun_prop
  have hclosed : IsClosed (pNormBall (n := n) p r) := by
    rw [pNormBall_def]; exact isClosed_Ici.preimage hcont
  refine (isCompact_closedBall 0 ((n : ℝ) * r)).of_isClosed_subset hclosed fun x hx ↦ ?_
  rw [mem_pNormBall_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin n, |x.ofLp i| ≤ r := fun i ↦
    (Real.rpow_le_rpow_iff (abs_nonneg _) hr hp0).mp <|
      (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Finset.mem_univ i)).trans hx
  refine (sq_le_sq₀ (norm_nonneg x) (mul_nonneg (Nat.cast_nonneg n) hr)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hle : ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := by
    simpa [Real.norm_eq_abs] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (sq_le_sq₀ (abs_nonneg _) hr).mpr (hcoord i)
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self n
  nlinarith [sq_nonneg r]

/-- The `(n + 1) × (n + 1)` arrow matrix `[[r ^ 8, uᵀ], [u, Iₙ]]` used in the semidefinite lift
of the `8`-norm ball. -/
def arrowEightMatrix {n : ℕ} (r : ℝ) (u : Fin n → ℝ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | none, none => r ^ 8 | none, some k => u k | some k, none => u k
    | some k, some l => if k = l then 1 else 0

lemma arrowEightMatrix_def {n : ℕ} (r : ℝ) (u : Fin n → ℝ) :
    arrowEightMatrix r u = Matrix.of fun i j ↦ match i, j with
      | none, none => r ^ 8 | none, some k => u k | some k, none => u k
      | some k, some l => if k = l then 1 else 0 := by rfl

@[simp, grind =] lemma arrowEightMatrix_none_none {n : ℕ} (r : ℝ) (u : Fin n → ℝ) :
    arrowEightMatrix r u none none = r ^ 8 := by rfl
@[simp, grind =] lemma arrowEightMatrix_none_some {n : ℕ} (r : ℝ) (u : Fin n → ℝ) (k : Fin n) :
    arrowEightMatrix r u none (some k) = u k := by rfl
@[simp, grind =] lemma arrowEightMatrix_some_none {n : ℕ} (r : ℝ) (u : Fin n → ℝ) (k : Fin n) :
    arrowEightMatrix r u (some k) none = u k := by rfl
@[simp, grind =] lemma arrowEightMatrix_some_some {n : ℕ} (r : ℝ) (u : Fin n → ℝ) (k l : Fin n) :
    arrowEightMatrix r u (some k) (some l) = if k = l then 1 else 0 := by rfl

private lemma arrowEightMatrix_quad {n : ℕ} (r : ℝ) (u : Fin n → ℝ) (v : Option (Fin n) → ℝ) :
    star v ⬝ᵥ (arrowEightMatrix r u).mulVec v =
      (r ^ 8 - ∑ k : Fin n, u k ^ 2) * v none ^ 2 +
        ∑ k : Fin n, (v (some k) + v none * u k) ^ 2 := by
  have hn : ((arrowEightMatrix r u).mulVec v) none =
      r ^ 8 * v none + ∑ k : Fin n, u k * v (some k) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option]
  have hs : ∀ k : Fin n, ((arrowEightMatrix r u).mulVec v) (some k) =
      u k * v none + v (some k) := fun k ↦ by simp [Matrix.mulVec, dotProduct, Fintype.sum_option]
  simp only [star_trivial, dotProduct, Fintype.sum_option, hn, hs]
  have h1 : ∑ k : Fin n, v (some k) * (u k * v none + v (some k)) =
      v none * (∑ k : Fin n, u k * v (some k)) + ∑ k : Fin n, v (some k) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ k : Fin n, (v (some k) + v none * u k) ^ 2 = ∑ k : Fin n, v (some k) ^ 2 +
      2 * v none * (∑ k : Fin n, u k * v (some k)) + v none ^ 2 * ∑ k : Fin n, u k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Schur-complement characterization: `arrowEightMatrix r u` is positive semidefinite if and only
if `∑ i, u i ^ 2 ≤ r ^ 8`. -/
theorem posSemidef_arrowEightMatrix_iff {n : ℕ} (r : ℝ) (u : Fin n → ℝ) :
    (arrowEightMatrix r u).PosSemidef ↔ ∑ i : Fin n, u i ^ 2 ≤ r ^ 8 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun hle ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · have hv := hq (fun o ↦ match o with | none => 1 | some k => -u k)
    rw [arrowEightMatrix_quad] at hv; simp at hv; linarith
  · ext i j; cases i <;> cases j <;> simp [arrowEightMatrix_def, eq_comm]
  · rw [arrowEightMatrix_quad]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The `2 × 2` symmetric Schur-complement matrix `[[a, b], [b, 1]]`, positive semidefinite if and
only if `b ^ 2 ≤ a`. -/
def twoByTwoSchur (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => b | 1, 1 => 1

lemma twoByTwoSchur_def (a b : ℝ) : twoByTwoSchur a b = Matrix.of fun i j ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => b | 1, 1 => 1 := by rfl

@[simp, grind =] lemma twoByTwoSchur_zero_zero (a b : ℝ) : twoByTwoSchur a b 0 0 = a := by rfl
@[simp, grind =] lemma twoByTwoSchur_zero_one (a b : ℝ) : twoByTwoSchur a b 0 1 = b := by rfl
@[simp, grind =] lemma twoByTwoSchur_one_zero (a b : ℝ) : twoByTwoSchur a b 1 0 = b := by rfl
@[simp, grind =] lemma twoByTwoSchur_one_one (a b : ℝ) : twoByTwoSchur a b 1 1 = 1 := by rfl

private lemma twoByTwoSchur_quad (a b : ℝ) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (twoByTwoSchur a b).mulVec v = (a - b ^ 2) * v 0 ^ 2 + (v 1 + b * v 0) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoByTwoSchur_zero_zero,
    twoByTwoSchur_zero_one, twoByTwoSchur_one_zero, twoByTwoSchur_one_one]; ring

/-- Schur-complement characterization: `twoByTwoSchur a b` is positive semidefinite if and only if
`b ^ 2 ≤ a`. -/
theorem posSemidef_twoByTwoSchur_iff (a b : ℝ) :
    (twoByTwoSchur a b).PosSemidef ↔ b ^ 2 ≤ a := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun hle ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · have hv := hq ![1, -b]; rw [twoByTwoSchur_quad] at hv; simp at hv; linarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [twoByTwoSchur_quad]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)

private lemma mem_pNormBall_eight_iff_sum_pow {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ pNormBall 8 r ↔ ∑ i : Fin n, x.ofLp i ^ 8 ≤ r ^ 8 := by
  rw [mem_pNormBall_iff, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsum : ∑ i : Fin n, |x.ofLp i| ^ ((8 : ℕ) : ℝ) = ∑ i : Fin n, x.ofLp i ^ 8 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.rpow_natCast, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hsum]

private lemma pow_eight_le_of_sq_chain {c x w u s : ℝ} (hc : 0 ≤ c)
    (hw : x ^ 2 ≤ c * w) (hu : w ^ 2 ≤ c * u) (hs : u ^ 2 ≤ c * s) :
    x ^ 8 ≤ c ^ 7 * s := by
  have hx4 : x ^ 4 ≤ c ^ 3 * u := by
    have hsq := (sq_le_sq₀ (sq_nonneg x) ((sq_nonneg x).trans hw)).mpr hw
    nlinarith [sq_nonneg c]
  have hx8 := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ x ^ 4)
    ((by positivity : (0 : ℝ) ≤ x ^ 4).trans hx4)).mpr hx4
  nlinarith [pow_nonneg hc 6]

/-- Exact semidefinite lift of the `8`-norm ball `pNormBall 8 r`: `x ∈ pNormBall 8 r` if and only
if there exist `w, u : Fin n → ℝ` such that `arrowEightMatrix r u ≽ 0`,
`twoByTwoSchur (w i) (x.ofLp i) ≽ 0`, and `twoByTwoSchur (u i) (w i) ≽ 0` for all `i : Fin n`. -/
theorem mem_pNormBall_eight_iff_sdp_lift {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ pNormBall 8 r ↔
      ∃ w u : Fin n → ℝ,
        (arrowEightMatrix r u).PosSemidef ∧
        (∀ i : Fin n, (twoByTwoSchur (w i) (x.ofLp i)).PosSemidef) ∧
        (∀ i : Fin n, (twoByTwoSchur (u i) (w i)).PosSemidef) := by
  rw [mem_pNormBall_eight_iff_sum_pow]
  refine ⟨fun hx ↦ ⟨fun i ↦ x.ofLp i ^ 2, fun i ↦ x.ofLp i ^ 4, ?_, ?_, ?_⟩, ?_⟩
  · rw [posSemidef_arrowEightMatrix_iff]; simpa only [← pow_mul] using hx
  · exact fun i ↦ (posSemidef_twoByTwoSchur_iff _ _).mpr le_rfl
  · exact fun i ↦ (posSemidef_twoByTwoSchur_iff _ _).mpr (by ring_nf; exact le_rfl)
  · rintro ⟨w, u, harr, hw, hu⟩
    rw [posSemidef_arrowEightMatrix_iff] at harr
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans harr
    have h := pow_eight_le_of_sq_chain (c := 1) zero_le_one
      (by simpa using (posSemidef_twoByTwoSchur_iff _ _).mp (hw i))
      (by simpa using (posSemidef_twoByTwoSchur_iff _ _).mp (hu i))
      (by simp : u i ^ 2 ≤ 1 * u i ^ 2)
    simpa only [one_pow, one_mul] using h

private lemma norm_toLp_two_le_add_one_iff (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ b + 1 ↔ a ^ 2 ≤ 4 * b := by
  have hsq :
      ‖(WithLp.toLp 2 ![a, b - 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + (b - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hsqle := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hle)).mpr hle
    rw [hsq] at hsqle; nlinarith
  · refine (sq_le_sq₀ (norm_nonneg _) (by nlinarith [sq_nonneg a])).mp ?_
    rw [hsq]; nlinarith

/-- Exact repaired second-order cone lift of the `8`-norm ball `pNormBall 8 r`, with factor `2` in
the first coordinate of each quadratic second-order cone constraint so that
`‖(2 * a, b - 1)‖₂ ≤ b + 1 ↔ a ^ 2 ≤ b`. -/
theorem mem_pNormBall_eight_iff_socp_lift {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ pNormBall 8 r ↔
      ∃ w u s : Fin n → ℝ,
        (∑ i : Fin n, s i ≤ r ^ 8) ∧
        (∀ i : Fin n, ‖(WithLp.toLp 2 ![2 * x.ofLp i, w i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
          w i + 1) ∧
        (∀ i : Fin n, ‖(WithLp.toLp 2 ![2 * w i, u i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
          u i + 1) ∧
        (∀ i : Fin n, ‖(WithLp.toLp 2 ![2 * u i, s i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
          s i + 1) := by
  rw [mem_pNormBall_eight_iff_sum_pow]
  refine ⟨fun hx ↦ ⟨fun i ↦ x.ofLp i ^ 2, fun i ↦ x.ofLp i ^ 4, fun i ↦ x.ofLp i ^ 8,
    hx, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i ↦ (norm_toLp_two_le_add_one_iff _ _).mpr (by linarith)
  · exact fun i ↦ (norm_toLp_two_le_add_one_iff _ _).mpr (by ring_nf; exact le_rfl)
  · exact fun i ↦ (norm_toLp_two_le_add_one_iff _ _).mpr (by ring_nf; exact le_rfl)
  · rintro ⟨w, u, s, hsum, hw, hu, hs⟩
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum
    have hwi : x.ofLp i ^ 2 ≤ 1 * w i := by
      have h := (norm_toLp_two_le_add_one_iff _ _).mp (hw i); nlinarith
    have hui : w i ^ 2 ≤ 1 * u i := by
      have h := (norm_toLp_two_le_add_one_iff _ _).mp (hu i); nlinarith
    have hsi : u i ^ 2 ≤ 1 * s i := by
      have h := (norm_toLp_two_le_add_one_iff _ _).mp (hs i); nlinarith
    simpa only [one_pow, one_mul] using pow_eight_le_of_sq_chain zero_le_one hwi hui hsi

/-- Exact characterization of the unscaled second-order cone lift (without the factor `2` in the
first coordinate of each constraint): because `‖(a, b - 1)‖₂ ≤ b + 1 ↔ a ^ 2 ≤ 4 * b`, the
three-level lift cuts out `{x | ∑ i, |x.ofLp i| ^ 8 ≤ 4 ^ 7 * r ^ 8}` rather than
`pNormBall 8 r`. -/
theorem mem_unscaled_socp_lift_eight_iff {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ w u s : Fin n → ℝ,
      (∑ i : Fin n, s i ≤ r ^ 8) ∧
      (∀ i : Fin n, ‖(WithLp.toLp 2 ![x.ofLp i, w i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
        w i + 1) ∧
      (∀ i : Fin n, ‖(WithLp.toLp 2 ![w i, u i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
        u i + 1) ∧
      (∀ i : Fin n, ‖(WithLp.toLp 2 ![u i, s i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
        s i + 1)) ↔
    ∑ i : Fin n, |x.ofLp i| ^ 8 ≤ 4 ^ 7 * r ^ 8 := by
  have habs8 : ∑ i : Fin n, |x.ofLp i| ^ 8 = ∑ i : Fin n, x.ofLp i ^ 8 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [habs8]
  refine ⟨fun ⟨w, u, s, hsum, hw, hu, hs⟩ ↦ ?_, fun hx ↦ ?_⟩
  · calc ∑ i : Fin n, x.ofLp i ^ 8
      _ ≤ ∑ i : Fin n, 4 ^ 7 * s i := Finset.sum_le_sum fun i _ ↦
          pow_eight_le_of_sq_chain (c := 4) (by norm_num)
            ((norm_toLp_two_le_add_one_iff _ _).mp (hw i))
            ((norm_toLp_two_le_add_one_iff _ _).mp (hu i))
            ((norm_toLp_two_le_add_one_iff _ _).mp (hs i))
      _ = 4 ^ 7 * ∑ i : Fin n, s i := by rw [Finset.mul_sum]
      _ ≤ 4 ^ 7 * r ^ 8 := mul_le_mul_of_nonneg_left hsum (by positivity)
  · refine ⟨fun i ↦ x.ofLp i ^ 2 / 4, fun i ↦ x.ofLp i ^ 4 / 4 ^ 3, fun i ↦ x.ofLp i ^ 8 / 4 ^ 7,
      ?_, ?_, ?_, ?_⟩
    · rw [← Finset.sum_div]; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    · exact fun i ↦ (norm_toLp_two_le_add_one_iff _ _).mpr (by ring_nf; exact le_rfl)
    · exact fun i ↦ (norm_toLp_two_le_add_one_iff _ _).mpr (by ring_nf; exact le_rfl)
    · exact fun i ↦ (norm_toLp_two_le_add_one_iff _ _).mpr (by ring_nf; exact le_rfl)

/-- Concrete discrepancy witness showing that the unscaled second-order cone lift does not equal
`pNormBall 8 1`: for `n = 1` and `r = 1`, the point `x = (2)` satisfies all unscaled second-order
cone constraints with `(w, u, s) = (1, 1/4, 1/64)`, yet `x ∉ pNormBall 8 1`. -/
theorem unscaled_socp_lift_eight_counterexample :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let w : Fin 1 → ℝ := ![1]
    let u : Fin 1 → ℝ := ![1 / 4]
    let s : Fin 1 → ℝ := ![1 / 64]
    (∑ i : Fin 1, s i ≤ (1 : ℝ) ^ 8) ∧
    (∀ i : Fin 1, ‖(WithLp.toLp 2 ![x.ofLp i, w i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ w i + 1) ∧
    (∀ i : Fin 1, ‖(WithLp.toLp 2 ![w i, u i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ u i + 1) ∧
    (∀ i : Fin 1, ‖(WithLp.toLp 2 ![u i, s i - 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ s i + 1) ∧
    x ∉ pNormBall 8 1 := by
  intro x w u s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [s]
  · intro i; fin_cases i; rw [norm_toLp_two_le_add_one_iff]; norm_num [x, w]
  · intro i; fin_cases i; rw [norm_toLp_two_le_add_one_iff]; norm_num [w, u]
  · intro i; fin_cases i; rw [norm_toLp_two_le_add_one_iff]; norm_num [u, s]
  · rw [mem_pNormBall_eight_iff_sum_pow]; norm_num [x]

private lemma add_mul_pow_eight_rem (a b t : ℝ) :
    (a + t * b) ^ 8 = a ^ 8 + t * (8 * a ^ 7 * b + t * (28 * a ^ 6 * b ^ 2 +
      56 * a ^ 5 * b ^ 3 * t + 70 * a ^ 4 * b ^ 4 * t ^ 2 + 56 * a ^ 3 * b ^ 5 * t ^ 3 +
      28 * a ^ 2 * b ^ 6 * t ^ 4 + 8 * a * b ^ 7 * t ^ 5 + b ^ 8 * t ^ 6)) := by ring

/-- **Polynomial Lagrange multiplier system for `pNormBall 8 r`**: if `0 < r`,
`f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ` is nonzero, and `x ∈ pNormBall 8 r` maximizes `f` on
`pNormBall 8 r`, then `r ^ 8 = ∑ i, x.ofLp i ^ 8` and there exists `μ : ℝ` such that
`f (EuclideanSpace.single i 1) = -8 * μ * x.ofLp i ^ 7` for all `i : Fin n`. -/
theorem lagrange_system_of_isMaxOn_pNormBall_eight {n : ℕ} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : f ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ pNormBall 8 r)
    (hmax : IsMaxOn f (pNormBall 8 r) x) :
    r ^ 8 = ∑ i : Fin n, x.ofLp i ^ 8 ∧
      ∃ μ : ℝ, ∀ i : Fin n, f (EuclideanSpace.single i 1) = -8 * μ * x.ofLp i ^ 7 := by
  have hex_pos : ∀ {φ : ℝ → ℝ} {c : ℝ}, Continuous φ → φ 0 < c → ∃ t > 0, φ t < c :=
    fun hcont h0 ↦ by
      obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_Iio.preimage hcont).mem_nhds h0)
      exact ⟨δ / 2, half_pos hδ, hb (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))⟩
  have hbdry : r ^ 8 = ∑ i : Fin n, x.ofLp i ^ 8 := by
    by_contra hne
    have hlt := lt_of_le_of_ne ((mem_pNormBall_eight_iff_sum_pow r x).mp hx) (Ne.symm hne)
    obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin n), f y ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (ContinuousLinearMap.ext hall)
    let v : EuclideanSpace ℝ (Fin n) := if 0 < f y then y else -y
    have hfv : 0 < f v := by
      dsimp [v]; split_ifs with hp
      · exact hp
      · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hy)
    obtain ⟨t, ht, hlt'⟩ := hex_pos
      (by fun_prop : Continuous fun t ↦ ∑ i : Fin n, (x.ofLp i + t * v.ofLp i) ^ 8)
      (by simpa using hlt)
    have hle : f (x + t • v) ≤ f x :=
      hmax ((mem_pNormBall_eight_iff_sum_pow r (x + t • v)).mpr (le_of_lt hlt'))
    rw [map_add, map_smul, smul_eq_mul] at hle
    nlinarith
  have hdir : ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ j : Fin n, x.ofLp j ^ 7 * v.ofLp j < 0 → f v ≤ 0 := fun v hv ↦ by
    let ψ : ℝ → ℝ := fun t ↦ ∑ j : Fin n, (8 * x.ofLp j ^ 7 * v.ofLp j +
      t * (28 * x.ofLp j ^ 6 * v.ofLp j ^ 2 + 56 * x.ofLp j ^ 5 * v.ofLp j ^ 3 * t +
        70 * x.ofLp j ^ 4 * v.ofLp j ^ 4 * t ^ 2 + 56 * x.ofLp j ^ 3 * v.ofLp j ^ 5 * t ^ 3 +
        28 * x.ofLp j ^ 2 * v.ofLp j ^ 6 * t ^ 4 + 8 * x.ofLp j * v.ofLp j ^ 7 * t ^ 5 +
        v.ofLp j ^ 8 * t ^ 6))
    have hψ0 : ψ 0 < 0 := by
      have h0 : ψ 0 = 8 * ∑ j : Fin n, x.ofLp j ^ 7 * v.ofLp j := by
        simp only [ψ, zero_mul, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    obtain ⟨t, ht, hψt⟩ := hex_pos (by fun_prop : Continuous ψ) hψ0
    have hmem : x + t • v ∈ pNormBall 8 r := by
      rw [mem_pNormBall_eight_iff_sum_pow]
      have hexp : ∑ j : Fin n, (x + t • v).ofLp j ^ 8 = r ^ 8 + t * ψ t := by
        rw [hbdry, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ add_mul_pow_eight_rem (x.ofLp j) (v.ofLp j) t
      rw [hexp]; nlinarith
    have hle : f (x + t • v) ≤ f x := hmax hmem
    rw [map_add, map_smul, smul_eq_mul] at hle
    nlinarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x.ofLp i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hr0 : r ^ 8 = 0 := by rw [hbdry]; simp [hall]
    linarith [pow_pos hr 8]
  have hx7_ne : x.ofLp i₀ ^ 7 ≠ 0 := pow_ne_zero 7 hi₀
  have hx8_pos : 0 < x.ofLp i₀ ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hi₀) 4
  have hsingle : ∀ (i : Fin n) (c : ℝ),
      ∑ j : Fin n, x.ofLp j ^ 7 * (c • EuclideanSpace.single i (1 : ℝ)).ofLp j =
        c * x.ofLp i ^ 7 := fun i c ↦ by simp [mul_ite]; ring
  let u₀ : EuclideanSpace ℝ (Fin n) := (-x.ofLp i₀) • EuclideanSpace.single i₀ 1
  have hu₀ : ∑ j : Fin n, x.ofLp j ^ 7 * u₀.ofLp j = -x.ofLp i₀ ^ 8 := by
    rw [hsingle]; ring
  have hle_zero : ∀ w : EuclideanSpace ℝ (Fin n),
      ∑ j : Fin n, x.ofLp j ^ 7 * w.ofLp j = 0 → f w ≤ 0 := fun w hw ↦ by
    by_contra hpos
    have hfw : 0 < f w := lt_of_not_ge hpos
    let ε : ℝ := f w / (2 * (|f u₀| + 1))
    have hden : 0 < 2 * (|f u₀| + 1) := by positivity
    have hε : 0 < ε := div_pos hfw hden
    have hneg : ∑ j : Fin n, x.ofLp j ^ 7 * (w + ε • u₀).ofLp j < 0 := by
      have hsp : ∑ j : Fin n, x.ofLp j ^ 7 * (w + ε • u₀).ofLp j =
          (∑ j : Fin n, x.ofLp j ^ 7 * w.ofLp j) + ε * ∑ j : Fin n, x.ofLp j ^ 7 * u₀.ofLp j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      rw [hsp, hw, zero_add, hu₀]; nlinarith
    have hfle := hdir (w + ε • u₀) hneg
    rw [map_add, map_smul, smul_eq_mul] at hfle
    have h1 : ε * (2 * (|f u₀| + 1)) = f w := div_mul_cancel₀ (f w) (ne_of_gt hden)
    nlinarith [abs_nonneg (f u₀), neg_abs_le (f u₀),
      mul_le_mul_of_nonneg_left (neg_abs_le (f u₀)) hε.le]
  refine ⟨hbdry, ⟨-f (EuclideanSpace.single i₀ 1) / (8 * x.ofLp i₀ ^ 7), fun i ↦ ?_⟩⟩
  let w : EuclideanSpace ℝ (Fin n) :=
    (x.ofLp i₀ ^ 7) • EuclideanSpace.single i 1 - (x.ofLp i ^ 7) • EuclideanSpace.single i₀ 1
  have hw0 : ∑ j : Fin n, x.ofLp j ^ 7 * w.ofLp j = 0 := by
    have hsub : ∑ j : Fin n, x.ofLp j ^ 7 * w.ofLp j =
        (∑ j : Fin n, x.ofLp j ^ 7 * ((x.ofLp i₀ ^ 7) • EuclideanSpace.single i (1 : ℝ)).ofLp j) -
        ∑ j : Fin n, x.ofLp j ^ 7 * ((x.ofLp i ^ 7) • EuclideanSpace.single i₀ (1 : ℝ)).ofLp j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [w, WithLp.ofLp_sub, Pi.sub_apply]; ring
    rw [hsub, hsingle, hsingle]; ring
  have hw_neg0 : ∑ j : Fin n, x.ofLp j ^ 7 * (-w).ofLp j = 0 := by
    have hn : ∑ j : Fin n, x.ofLp j ^ 7 * (-w).ofLp j = -∑ j : Fin n, x.ofLp j ^ 7 * w.ofLp j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hn, hw0, neg_zero]
  have hfw : f w = 0 := le_antisymm (hle_zero w hw0) (by simpa using hle_zero (-w) hw_neg0)
  simp only [w, map_sub, map_smul, smul_eq_mul] at hfw
  apply mul_left_cancel₀ hx7_ne
  have hc : x.ofLp i₀ ^ 7 *
      (-8 * (-f (EuclideanSpace.single i₀ 1) / (8 * x.ofLp i₀ ^ 7)) * x.ofLp i ^ 7) =
      x.ofLp i ^ 7 * f (EuclideanSpace.single i₀ 1) := by field_simp
  linarith

end PNormBall

/-! ### Geometric Programming Exponential Reduction -/

section GeometricProgramming

/-- A posynomial function $y \mapsto \sum_{k=1}^r c_k \prod_{j=1}^n y_j^{b_{k,j}}$ on
`EuclideanSpace ℝ (Fin n)` with coefficients `c : Fin r → ℝ` and exponent vectors
`b : Fin r → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def posynomial {r n : ℕ} (c : Fin r → ℝ)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin r, c k * ∏ j : Fin n, y.ofLp j ^ (b k).ofLp j

lemma posynomial_def {r n : ℕ} (c : Fin r → ℝ) (b : Fin r → EuclideanSpace ℝ (Fin n)) :
    posynomial c b = fun y ↦ ∑ k : Fin r, c k * ∏ j : Fin n, y.ofLp j ^ (b k).ofLp j := by rfl

@[simp, grind =] lemma posynomial_apply {r n : ℕ} (c : Fin r → ℝ)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    posynomial c b y = ∑ k : Fin r, c k * ∏ j : Fin n, y.ofLp j ^ (b k).ofLp j := by rfl

/-- Exponential-substitution posynomial function
$x \mapsto \sum_{k=1}^r c_k \exp(\langle b_k, x \rangle)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def expPosynomial {r n : ℕ} (c : Fin r → ℝ)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin r, c k * Real.exp (inner ℝ (b k) x)

lemma expPosynomial_def {r n : ℕ} (c : Fin r → ℝ) (b : Fin r → EuclideanSpace ℝ (Fin n)) :
    expPosynomial c b = fun x ↦ ∑ k : Fin r, c k * Real.exp (inner ℝ (b k) x) := by rfl

@[simp, grind =] lemma expPosynomial_apply {r n : ℕ} (c : Fin r → ℝ)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    expPosynomial c b x = ∑ k : Fin r, c k * Real.exp (inner ℝ (b k) x) := by rfl

/-- The geometric-programming constraint function
$p(x) = 1 - \sum_{k=1}^r \exp(\langle b_k, x \rangle + a_k)$ obtained from a single-constraint
geometric program via the logarithmic substitution $y_j = \exp(x_j)$. -/
noncomputable def expConstraintFun {r n : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n))
    (a : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ∑ k : Fin r, Real.exp (inner ℝ (b k) x + a k)

lemma expConstraintFun_def {r n : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n)) (a : Fin r → ℝ) :
    expConstraintFun b a = fun x ↦ 1 - ∑ k : Fin r, Real.exp (inner ℝ (b k) x + a k) := by rfl

@[simp, grind =] lemma expConstraintFun_apply {r n : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n))
    (a : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    expConstraintFun b a x = 1 - ∑ k : Fin r, Real.exp (inner ℝ (b k) x + a k) := by rfl

/-- Coordinatewise exponential map $x \mapsto (\exp(x_j))_{j=1}^n$ into the positive orthant
of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gpExpCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ Real.exp (x.ofLp j)

lemma gpExpCoord_def {n : ℕ} :
    (gpExpCoord : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ WithLp.toLp 2 fun j ↦ Real.exp (x.ofLp j) := by rfl

@[simp, grind =] lemma gpExpCoord_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (gpExpCoord x).ofLp j = Real.exp (x.ofLp j) := by rfl

/-- Coordinatewise logarithmic inverse map $y \mapsto (\log(y_j))_{j=1}^n$ on the positive
orthant of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gpLogCoord {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ Real.log (y.ofLp j)

lemma gpLogCoord_def {n : ℕ} :
    (gpLogCoord : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ WithLp.toLp 2 fun j ↦ Real.log (y.ofLp j) := by rfl

@[simp, grind =] lemma gpLogCoord_ofLp {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (gpLogCoord y).ofLp j = Real.log (y.ofLp j) := by rfl

/-- Every coordinate of `gpExpCoord x` is strictly positive. -/
theorem gpExpCoord_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    0 < (gpExpCoord x).ofLp j :=
  Real.exp_pos (x.ofLp j)

/-- Left-inverse identity `gpLogCoord (gpExpCoord x) = x`. -/
@[simp]
theorem gpLogCoord_gpExpCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gpLogCoord (gpExpCoord x) = x := by
  ext j; simp [Real.log_exp]

/-- Right-inverse identity `gpExpCoord (gpLogCoord y) = y` on the positive orthant. -/
theorem gpExpCoord_gpLogCoord {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ j : Fin n, 0 < y.ofLp j) :
    gpExpCoord (gpLogCoord y) = y := by
  ext j; simp [Real.exp_log (hy j)]

/-- Logarithmic change-of-variables identity: evaluating `posynomial c b` at
$y_j = \exp(x_j)$ produces `expPosynomial c b x`. -/
theorem posynomial_exp_eq {r n : ℕ} (c : Fin r → ℝ)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    posynomial c b (gpExpCoord x) = expPosynomial c b x := by
  rw [posynomial_apply, expPosynomial_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k * ·) ?_
  have hprod : ∏ j : Fin n, Real.exp (x.ofLp j) ^ (b k).ofLp j =
      Real.exp (∑ j : Fin n, x.ofLp j * (b k).ofLp j) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_mul _ _).symm
  have hinner : inner ℝ (b k) x = ∑ j : Fin n, x.ofLp j * (b k).ofLp j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
  simpa only [gpExpCoord_ofLp, hinner] using hprod

/-- Whenever all coefficients satisfy `0 ≤ c k`, `expPosynomial c b` is convex on `Set.univ`. -/
theorem convexOn_expPosynomial {r n : ℕ} {c : Fin r → ℝ} (hc : ∀ k : Fin r, 0 ≤ c k)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (expPosynomial c b) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [expPosynomial_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have haff : inner ℝ (b k) (t₁ • x + t₂ • y) =
      t₁ * inner ℝ (b k) x + t₂ * inner ℝ (b k) y := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hexp : Real.exp (inner ℝ (b k) (t₁ • x + t₂ • y)) ≤
      t₁ * Real.exp (inner ℝ (b k) x) + t₂ * Real.exp (inner ℝ (b k) y) := by
    rw [haff]
    simpa only [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ht₁ ht₂ ht
  nlinarith [hc k]

/-- The exponential-substitution posynomial `expPosynomial c b` is `ContDiff ℝ m` for every
smoothness order `m : WithTop ℕ∞`. -/
theorem contDiff_expPosynomial {r n : ℕ} (m : WithTop ℕ∞) (c : Fin r → ℝ)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (expPosynomial c b) := by
  rw [expPosynomial_def]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul ((innerSL ℝ (b k)).contDiff.exp)

/-- The geometric-programming constraint function `expConstraintFun b a` is concave on
`Set.univ`. -/
theorem concaveOn_expConstraintFun {r n : ℕ} (b : Fin r → EuclideanSpace ℝ (Fin n))
    (a : Fin r → ℝ) : ConcaveOn ℝ Set.univ (expConstraintFun b a) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hterm : ∀ k : Fin r, Real.exp (inner ℝ (b k) (t₁ • x + t₂ • y) + a k) ≤
      t₁ * Real.exp (inner ℝ (b k) x + a k) + t₂ * Real.exp (inner ℝ (b k) y + a k) := fun k ↦ by
    have haff : inner ℝ (b k) (t₁ • x + t₂ • y) + a k =
        t₁ * (inner ℝ (b k) x + a k) + t₂ * (inner ℝ (b k) y + a k) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have ha : (t₁ + t₂) * a k = a k := by rw [ht, one_mul]
      linarith
    rw [haff]
    simpa only [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ht₁ ht₂ ht
  have hsum : ∑ k : Fin r, Real.exp (inner ℝ (b k) (t₁ • x + t₂ • y) + a k) ≤
      t₁ * (∑ k : Fin r, Real.exp (inner ℝ (b k) x + a k)) +
        t₂ * (∑ k : Fin r, Real.exp (inner ℝ (b k) y + a k)) := by
    simpa only [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum fun k _ ↦ hterm k
  simp only [expConstraintFun_apply, smul_eq_mul]; linarith

/-- The geometric-programming constraint function `expConstraintFun b a` is `ContDiff ℝ m` for
every smoothness order `m : WithTop ℕ∞` (including `C^∞` and real-analytic `C^ω`). -/
theorem contDiff_expConstraintFun {r n : ℕ} (m : WithTop ℕ∞)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) (a : Fin r → ℝ) :
    ContDiff ℝ m (expConstraintFun b a) := by
  rw [expConstraintFun_def]
  exact contDiff_const.sub <| ContDiff.sum fun k _ ↦
    ((innerSL ℝ (b k)).contDiff.add contDiff_const).exp

/-- Feasible set of an `m`-constraint geometric program on `EuclideanSpace ℝ (Fin n)`:
`y_j > 0` for all `j` and `posynomial (c i) (b i) y ≤ 1` for all `i : Fin m`. -/
def gpFeasible {m r n : ℕ} (c : Fin m → Fin r → ℝ)
    (b : Fin m → Fin r → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | (∀ j : Fin n, 0 < y.ofLp j) ∧ ∀ i : Fin m, posynomial (c i) (b i) y ≤ 1}

lemma gpFeasible_def {m r n : ℕ} (c : Fin m → Fin r → ℝ)
    (b : Fin m → Fin r → EuclideanSpace ℝ (Fin n)) :
    gpFeasible c b =
      {y | (∀ j : Fin n, 0 < y.ofLp j) ∧ ∀ i : Fin m, posynomial (c i) (b i) y ≤ 1} := by rfl

@[simp, grind =] lemma mem_gpFeasible_iff {m r n : ℕ} (c : Fin m → Fin r → ℝ)
    (b : Fin m → Fin r → EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ gpFeasible c b ↔
      (∀ j : Fin n, 0 < y.ofLp j) ∧ ∀ i : Fin m, posynomial (c i) (b i) y ≤ 1 := by rfl

/-- Feasible set of the exponential-substitution convex program on `EuclideanSpace ℝ (Fin n)`:
`expPosynomial (c i) (b i) x ≤ 1` for all `i : Fin m`. -/
def expGpFeasible {m r n : ℕ} (c : Fin m → Fin r → ℝ)
    (b : Fin m → Fin r → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, expPosynomial (c i) (b i) x ≤ 1}

lemma expGpFeasible_def {m r n : ℕ} (c : Fin m → Fin r → ℝ)
    (b : Fin m → Fin r → EuclideanSpace ℝ (Fin n)) :
    expGpFeasible c b = {x | ∀ i : Fin m, expPosynomial (c i) (b i) x ≤ 1} := by rfl

@[simp, grind =] lemma mem_expGpFeasible_iff {m r n : ℕ} (c : Fin m → Fin r → ℝ)
    (b : Fin m → Fin r → EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ expGpFeasible c b ↔ ∀ i : Fin m, expPosynomial (c i) (b i) x ≤ 1 := by rfl

/-- General `m`-constraint geometric programming equivalence: under $y_j = \exp(x_j)$, the
`m`-constraint posynomial program $\min \{f_0(y) \mid f_i(y) \le 1,\, y_j > 0\}$ is equivalent
to the convex exponential program $\min \{g_0(x) \mid g_i(x) \le 1\}$ with
`g_i = expPosynomial (c i) (b i)`. -/
theorem posynomial_program_equiv_exp {m r n : ℕ} (c₀ : Fin r → ℝ)
    (b₀ : Fin r → EuclideanSpace ℝ (Fin n)) (c : Fin m → Fin r → ℝ)
    (b : Fin m → Fin r → EuclideanSpace ℝ (Fin n))
    (hc₀ : ∀ k : Fin r, 0 ≤ c₀ k) (hc : ∀ i : Fin m, ∀ k : Fin r, 0 ≤ c i k) :
    ConvexOn ℝ Set.univ (expPosynomial c₀ b₀) ∧
      (∀ i : Fin m, ConvexOn ℝ Set.univ (expPosynomial (c i) (b i))) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        x ∈ expGpFeasible c b ↔ gpExpCoord x ∈ gpFeasible c b) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        IsMinOn (expPosynomial c₀ b₀) (expGpFeasible c b) x ↔
          IsMinOn (posynomial c₀ b₀) (gpFeasible c b) (gpExpCoord x)) ∧
      ((∃ x ∈ expGpFeasible c b, IsMinOn (expPosynomial c₀ b₀) (expGpFeasible c b) x) ↔
        (∃ y ∈ gpFeasible c b, IsMinOn (posynomial c₀ b₀) (gpFeasible c b) y)) := by
  have hfeas : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ expGpFeasible c b ↔ gpExpCoord x ∈ gpFeasible c b := fun x ↦ by
    simp only [mem_expGpFeasible_iff, mem_gpFeasible_iff, posynomial_exp_eq]
    exact ⟨fun h ↦ ⟨gpExpCoord_pos x, h⟩, fun h ↦ h.2⟩
  have hmin : ∀ x : EuclideanSpace ℝ (Fin n),
      IsMinOn (expPosynomial c₀ b₀) (expGpFeasible c b) x ↔
        IsMinOn (posynomial c₀ b₀) (gpFeasible c b) (gpExpCoord x) := fun x ↦ by
    rw [isMinOn_iff, isMinOn_iff]
    constructor
    · intro hx y hy
      rw [← gpExpCoord_gpLogCoord hy.1, posynomial_exp_eq, posynomial_exp_eq]
      refine hx (gpLogCoord y) ((hfeas (gpLogCoord y)).mpr ?_)
      rwa [gpExpCoord_gpLogCoord hy.1]
    · intro hx z hz
      rw [← posynomial_exp_eq c₀ b₀ x, ← posynomial_exp_eq c₀ b₀ z]
      exact hx (gpExpCoord z) ((hfeas z).mp hz)
  refine ⟨convexOn_expPosynomial hc₀ b₀, fun i ↦ convexOn_expPosynomial (hc i) (b i),
    hfeas, hmin, ?_⟩
  constructor
  · rintro ⟨x, hx_mem, hx_min⟩
    exact ⟨gpExpCoord x, (hfeas x).mp hx_mem, (hmin x).mp hx_min⟩
  · rintro ⟨y, hy_mem, hy_min⟩
    refine ⟨gpLogCoord y, (hfeas (gpLogCoord y)).mpr ?_, (hmin (gpLogCoord y)).mpr ?_⟩
    · rwa [gpExpCoord_gpLogCoord hy_mem.1]
    · rwa [gpExpCoord_gpLogCoord hy_mem.1]

/-- Single-monomial, single-constraint (`m = 1`, positive coefficients `0 < c₀` and `0 < c k`)
geometric programming reduction: minimizing $f_0(y) = c_0 \prod_{j=1}^n y_j^{w_j}$ subject to
`posynomial c b y ≤ 1` and `∀ j, 0 < y_j` is equivalent to maximizing the linear functional
`f = innerSL ℝ (-w)` subject to `0 ≤ expConstraintFun b (fun k ↦ Real.log (c k)) x`. -/
theorem single_monomial_gp_equiv_concave_max {r n : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (w : EuclideanSpace ℝ (Fin n)) {c : Fin r → ℝ} (hc : ∀ k : Fin r, 0 < c k)
    (b : Fin r → EuclideanSpace ℝ (Fin n)) :
    let a : Fin r → ℝ := fun k ↦ Real.log (c k)
    let f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (-w)
    let S_gp : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | (∀ j : Fin n, 0 < y.ofLp j) ∧ posynomial c b y ≤ 1}
    let S_conc : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ expConstraintFun b a x}
    ConcaveOn ℝ Set.univ (expConstraintFun b a) ∧
      (∀ y, posynomial (fun _ : Fin 1 ↦ c₀) (fun _ ↦ w) y =
        c₀ * ∏ j : Fin n, y.ofLp j ^ w.ofLp j) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ∈ S_conc ↔ gpExpCoord x ∈ S_gp) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        IsMaxOn f S_conc x ↔
          IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ c₀ * ∏ j : Fin n, y.ofLp j ^ w.ofLp j)
            S_gp (gpExpCoord x)) ∧
      ((∃ x ∈ S_conc, IsMaxOn f S_conc x) ↔
        (∃ y ∈ S_gp,
          IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ c₀ * ∏ j : Fin n, y.ofLp j ^ w.ofLp j)
            S_gp y)) := by
  intro a f S_gp S_conc
  have hmono_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      c₀ * ∏ j : Fin n, (gpExpCoord x).ofLp j ^ w.ofLp j = c₀ * Real.exp (inner ℝ w x) :=
    fun x ↦ by
      have h1 := posynomial_exp_eq (fun _ : Fin 1 ↦ c₀) (fun _ ↦ w) x
      simpa [posynomial_apply, expPosynomial_apply] using h1
  have hcon_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      posynomial c b (gpExpCoord x) = 1 - expConstraintFun b a x := fun x ↦ by
    rw [posynomial_exp_eq, expPosynomial_apply, expConstraintFun_apply]
    have hsum : ∑ k : Fin r, c k * Real.exp (inner ℝ (b k) x) =
        ∑ k : Fin r, Real.exp (inner ℝ (b k) x + a k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.exp_add, ← Real.exp_log (hc k)]
      exact mul_comm _ _
    linarith
  have hfeas : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ S_conc ↔ gpExpCoord x ∈ S_gp := fun x ↦ by
    simp only [S_conc, S_gp, Set.mem_ofPred_eq, hcon_eq x]
    exact ⟨fun h ↦ ⟨gpExpCoord_pos x, by linarith⟩, fun h ↦ by linarith [h.2]⟩
  have hopt : ∀ x : EuclideanSpace ℝ (Fin n),
      IsMaxOn f S_conc x ↔
        IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ c₀ * ∏ j : Fin n, y.ofLp j ^ w.ofLp j)
          S_gp (gpExpCoord x) := fun x ↦ by
    rw [isMaxOn_iff, isMinOn_iff]
    have hfev : ∀ u : EuclideanSpace ℝ (Fin n), f u = -inner ℝ w u := fun u ↦ inner_neg_left w u
    simp_rw [hfev]
    constructor
    · intro hx y hy
      rw [← gpExpCoord_gpLogCoord hy.1, hmono_eq, hmono_eq]
      have hle := hx (gpLogCoord y)
        ((hfeas (gpLogCoord y)).mpr (by rwa [gpExpCoord_gpLogCoord hy.1]))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc₀.le
    · intro hx z hz
      have hle := hx (gpExpCoord z) ((hfeas z).mp hz)
      rw [hmono_eq, hmono_eq] at hle
      have hexp : Real.exp (inner ℝ w x) ≤ Real.exp (inner ℝ w z) := le_of_mul_le_mul_left hle hc₀
      linarith [Real.exp_le_exp.mp hexp]
  refine ⟨concaveOn_expConstraintFun b a, fun y ↦ by simp [posynomial_apply], hfeas, hopt, ?_⟩
  constructor
  · rintro ⟨x, hx_mem, hx_max⟩
    exact ⟨gpExpCoord x, (hfeas x).mp hx_mem, (hopt x).mp hx_max⟩
  · rintro ⟨y, hy_mem, hy_min⟩
    refine ⟨gpLogCoord y, (hfeas (gpLogCoord y)).mpr ?_, (hopt (gpLogCoord y)).mpr ?_⟩
    · rwa [gpExpCoord_gpLogCoord hy_mem.1]
    · rwa [gpExpCoord_gpLogCoord hy_mem.1]

end GeometricProgramming

/-! ### Unbounded Linear Homotopy Within Spectrahedra -/

section UnboundedHomotopy

/-- Linear interpolation `l ↦ (1 - t) • A l + t • B l` between two tuples of matrices
`A, B : ι → Matrix m m ℝ`. -/
def matrixLinearHomotopy {m ι : Type*} (A B : ι → Matrix m m ℝ) (t : ℝ) : ι → Matrix m m ℝ :=
  fun l ↦ (1 - t) • A l + t • B l

lemma matrixLinearHomotopy_def {m ι : Type*} (A B : ι → Matrix m m ℝ) (t : ℝ) :
    matrixLinearHomotopy A B t = fun l ↦ (1 - t) • A l + t • B l := by rfl

@[simp, grind =] lemma matrixLinearHomotopy_apply {m ι : Type*} (A B : ι → Matrix m m ℝ)
    (t : ℝ) (l : ι) : matrixLinearHomotopy A B t l = (1 - t) • A l + t • B l := by rfl

@[simp] lemma matrixLinearHomotopy_zero {m ι : Type*} (A B : ι → Matrix m m ℝ) :
    matrixLinearHomotopy A B 0 = A := by ext l i j; simp

@[simp] lemma matrixLinearHomotopy_one {m ι : Type*} (A B : ι → Matrix m m ℝ) :
    matrixLinearHomotopy A B 1 = B := by ext l i j; simp

/-- Evaluating `Matrix.lmiEval H₀ (matrixLinearHomotopy A B t)` produces the affine interpolation
`(1 - t) • Matrix.lmiEval H₀ A x + t • Matrix.lmiEval H₀ B x`. -/
theorem lmiEval_matrixLinearHomotopy {m ι : Type*} [Fintype ι]
    (H₀ : Matrix m m ℝ) (A B : ι → Matrix m m ℝ) (t : ℝ) (x : ι → ℝ) :
    Matrix.lmiEval H₀ (matrixLinearHomotopy A B t) x =
      (1 - t) • Matrix.lmiEval H₀ A x + t • Matrix.lmiEval H₀ B x := by
  ext i j
  simp only [Matrix.lmiEval_apply, matrixLinearHomotopy_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ l : ι, x l * ((1 - t) * A l i j + t * B l i j) =
      (1 - t) * ∑ l : ι, x l * A l i j + t * ∑ l : ι, x l * B l i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- First `2 × 2` symmetric linear matrix pencil tuple `A = ([[-1, 0], [0, 1]], [[0, 1], [1, 0]])`,
giving `Matrix.lmiEval 1 example17A x = [[1 - x 0, x 1], [x 1, 1 + x 0]]`. -/
def example17A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0
  | 1 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

lemma example17A_def : example17A = fun
    | 0 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0
    | 1 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0 := by rfl

@[simp, grind =] lemma example17A_zero :
    example17A 0 = Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0 := by
  rfl
@[simp, grind =] lemma example17A_one :
    example17A 1 = Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0 := by
  rfl

/-- Second `2 × 2` symmetric linear matrix pencil tuple `B = ([[0, 1], [1, 0]], [[-1, 0], [0, 1]])`,
giving `Matrix.lmiEval 1 example17B x = [[1 - x 1, x 0], [x 0, 1 + x 1]]`. -/
def example17B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
  | 1 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0

lemma example17B_def : example17B = fun
    | 0 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
    | 1 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0 := by rfl

@[simp, grind =] lemma example17B_zero :
    example17B 0 = Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0 := by
  rfl
@[simp, grind =] lemma example17B_one :
    example17B 1 = Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0 := by
  rfl

private def pauliMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 - a | 0, 1 => b | 1, 0 => b | 1, 1 => 1 + a

private lemma posSemidef_pauliMatrix_iff (a b : ℝ) :
    (pauliMatrix a b).PosSemidef ↔ a ^ 2 + b ^ 2 ≤ 1 := by
  have hq : ∀ v : Fin 2 → ℝ, star v ⬝ᵥ (pauliMatrix a b).mulVec v =
      (1 - a) * v 0 ^ 2 + 2 * b * v 0 * v 1 + (1 + a) * v 1 ^ 2 := fun v ↦ by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, pauliMatrix,
      Matrix.of_apply]; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hle ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · have h1a : 0 ≤ 1 + a := by have hv := h ![0, 1]; rw [hq] at hv; simpa using hv
    rcases eq_or_lt_of_le h1a with h0 | hpos
    · have ha : a = -1 := by linarith
      have hb : b = 0 := by
        by_contra hbne
        have hv := h ![1, -(2 / b)]; rw [hq] at hv
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ha] at hv
        have hc : b * (2 / b) = 2 := by field_simp
        nlinarith
      nlinarith
    · have hv := h ![1 + a, -b]; rw [hq] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
      have hfac : (1 - a) * (1 + a) ^ 2 + 2 * b * (1 + a) * (-b) + (1 + a) * (-b) ^ 2 =
          (1 + a) * (1 - (a ^ 2 + b ^ 2)) := by ring
      nlinarith
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix]
  · rw [hq]
    rcases eq_or_lt_of_le (by nlinarith : 0 ≤ 1 + a) with h0 | hpos
    · rw [show a = -1 by linarith, show b = 0 by nlinarith]; nlinarith [sq_nonneg (v 0)]
    · have hfac : (1 + a) * ((1 - a) * v 0 ^ 2 + 2 * b * v 0 * v 1 + (1 + a) * v 1 ^ 2) =
          (b * v 0 + (1 + a) * v 1) ^ 2 + (1 - (a ^ 2 + b ^ 2)) * v 0 ^ 2 := by ring
      nlinarith [add_nonneg (sq_nonneg (b * v 0 + (1 + a) * v 1))
        (mul_nonneg (by linarith : 0 ≤ 1 - (a ^ 2 + b ^ 2)) (sq_nonneg (v 0)))]

private lemma lmiEval_example17A_eq (x : Fin 2 → ℝ) :
    Matrix.lmiEval 1 example17A x = pauliMatrix (x 0) (x 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lmiEval_apply, Fin.sum_univ_two, pauliMatrix]; ring

private lemma lmiEval_example17B_eq (x : Fin 2 → ℝ) :
    Matrix.lmiEval 1 example17B x = pauliMatrix (x 1) (x 0) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.lmiEval_apply, Fin.sum_univ_two, pauliMatrix]; ring

private lemma lmiEval_example17_half_eq (x : Fin 2 → ℝ) :
    Matrix.lmiEval 1 (matrixLinearHomotopy example17A example17B (1 / 2)) x =
      pauliMatrix ((x 0 + x 1) / 2) ((x 0 + x 1) / 2) := by
  rw [lmiEval_matrixLinearHomotopy, lmiEval_example17A_eq, lmiEval_example17B_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, pauliMatrix, Matrix.of_apply, Fin.isValue] <;> ring

/-- Determinant of the first linear matrix pencil:
`det (Matrix.lmiEval 1 example17A x) = 1 - x 0 ^ 2 - x 1 ^ 2`. -/
theorem det_example17A (x : Fin 2 → ℝ) :
    (Matrix.lmiEval 1 example17A x).det = 1 - x 0 ^ 2 - x 1 ^ 2 := by
  rw [lmiEval_example17A_eq, Matrix.det_fin_two]; simp only [pauliMatrix, Matrix.of_apply]; ring

/-- Determinant of the second linear matrix pencil:
`det (Matrix.lmiEval 1 example17B x) = 1 - x 0 ^ 2 - x 1 ^ 2`. -/
theorem det_example17B (x : Fin 2 → ℝ) :
    (Matrix.lmiEval 1 example17B x).det = 1 - x 0 ^ 2 - x 1 ^ 2 := by
  rw [lmiEval_example17B_eq, Matrix.det_fin_two]; simp only [pauliMatrix, Matrix.of_apply]; ring

/-- The spectrahedron `Matrix.spectrahedron 1 example17A` equals the closed Euclidean unit disk
`{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1}`. -/
theorem spectrahedron_example17A_eq_disk :
    Matrix.spectrahedron 1 example17A = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  ext x; rw [Matrix.mem_spectrahedron_iff, lmiEval_example17A_eq, posSemidef_pauliMatrix_iff,
    Set.mem_ofPred_eq]

/-- The spectrahedron `Matrix.spectrahedron 1 example17B` equals the closed Euclidean unit disk
`{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1}`. -/
theorem spectrahedron_example17B_eq_disk :
    Matrix.spectrahedron 1 example17B = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  ext x; rw [Matrix.mem_spectrahedron_iff, lmiEval_example17B_eq, posSemidef_pauliMatrix_iff,
    Set.mem_ofPred_eq, add_comm]

/-- At `t = 1 / 2`, the linearly interpolated spectrahedron
`Matrix.spectrahedron 1 (matrixLinearHomotopy example17A example17B (1 / 2))` equals the diagonal
strip `{x : Fin 2 → ℝ | |x 0 + x 1| ≤ Real.sqrt 2}`. -/
theorem spectrahedron_example17_half_eq_strip :
    Matrix.spectrahedron 1 (matrixLinearHomotopy example17A example17B (1 / 2)) =
      {x : Fin 2 → ℝ | |x 0 + x 1| ≤ Real.sqrt 2} := by
  ext x
  rw [Matrix.mem_spectrahedron_iff, lmiEval_example17_half_eq, posSemidef_pauliMatrix_iff,
    Set.mem_ofPred_eq, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg 2), sq_abs,
    Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Although both endpoint spectrahedra `Matrix.spectrahedron 1 example17A` and
`Matrix.spectrahedron 1 example17B` equal the compact unit disk, the midpoint spectrahedron at
`t = 1 / 2` is unbounded (containing the entire antidiagonal line `t ↦ ![t, -t]`). -/
theorem not_isBounded_spectrahedron_example17_half :
    ¬ Bornology.IsBounded
        (Matrix.spectrahedron 1 (matrixLinearHomotopy example17A example17B (1 / 2))) := by
  rw [spectrahedron_example17_half_eq_strip]
  intro hbdd; obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : Fin 2 → ℝ)
  let x : Fin 2 → ℝ := ![|C| + 1, -(|C| + 1)]
  have hnorm : ‖x‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (by simp [x, Real.sqrt_nonneg])
  have hx0 : ‖x 0‖ = |C| + 1 := by
    simp only [x, Matrix.cons_val_zero, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith [abs_nonneg C])
  linarith [norm_le_pi_norm x 0, le_abs_self C]

end UnboundedHomotopy

end Papers.arxiv_2403_02095
