/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ouyang, Jane Ye, Binbin Zhang, "New
   Second-Order Optimality Conditions for Directional Optimality of a General Set-Constrained
   Optimization Problem", arXiv:2404.17696, https://arxiv.org/abs/2404.17696, DOI:
   https://doi.org/10.1137/24m1657493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_17696.Defs

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2404_17696.ClarkeDuality
import Papers.arxiv_2404_17696.NecessaryConditions
import Papers.arxiv_2404_17696.SecondOrderGeometry

/-!
# Set-Constrained Optimization Examples

Formalizes the remaining set-constrained optimization examples of Ouyang, Ye, and Zhang
(`arXiv:2404.17696`), using standard Lean axioms only:
- Example 4.3 (`\label{fg3a}`, `main.tex:746-760`): strict inclusion
  $\Omega \subsetneq T_K^2(g(\bar x); \nabla g(\bar x) d)$ under directional MSCQ ($\kappa = 1$)
  on a convex disk constraint, verifying Theorem 4.2 and showing $\sigma_\Omega$
  cannot be replaced by $\sigma_{T_K^2(g(\bar x); \nabla g(\bar x) d)}$.
- Example 4.12 (`\label{ssa}`, `main.tex:956-966`): cusp-graph constraint
  $K = \{(y_1, y_2) \mid y_2 = |y_1|^{3/2}\}$ satisfying directional nondegeneracy with
  $T_K^2(0; e_1) = \emptyset$, $T_K''(0; e_1) = \mathbb{R} \times \mathbb{R}_+$, unique
  multiplier $\lambda = (0, -2)$, and $\sigma_{T_K''(0; e_1)}(\lambda) = 0$ illustrating
  Corollary 4.11.

## Formalization Notes

In Example 4.3 (`\label{fg3a}`, `main.tex:751`), $C = [-1, 1]$ contains $\bar x = 0$ in its
interior, so $T_C(0) = \mathbb{R}$ rather than the misprinted $\mathbb{R}_+$; this is proved
explicitly in `posTangentConeAt_example43`, while all remaining calculations hold verbatim.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2404_17696

section Helpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma e2_ext {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma e2_coord_tendsto {u : ℕ → E2} {v : E2} (h : Tendsto u atTop (𝓝 v)) (i : Fin 2) :
    Tendsto (fun k ↦ u k i) atTop (𝓝 (v i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).tendsto v).comp h

private lemma e2_tendsto_of_coords {u : ℕ → E2} {v : E2}
    (h0 : Tendsto (fun k ↦ u k 0) atTop (𝓝 (v 0)))
    (h1 : Tendsto (fun k ↦ u k 1) atTop (𝓝 (v 1))) :
    Tendsto u atTop (𝓝 v) := by
  have heq : ∀ x : E2, x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun x ↦
    e2_ext (by simp) (by simp)
  rw [heq v]
  exact ((h0.smul_const _).add (h1.smul_const _)).congr fun k ↦ (heq (u k)).symm

private lemma e2_inner (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma e2_coord_abs_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma inner_eq_zero_of_mem_innerFrechetNormalCone_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {x v u : E} {γ : ℝ → E}
    (hv : v ∈ VariationalAnalysis.innerFrechetNormalCone S x) (hγ0 : γ 0 = x)
    (hγS : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ S) (hderiv : HasDerivAt γ u 0) :
    ⟪v, u⟫_ℝ = 0 := by
  have hle_zero : ∀ c : ℝ, c = 1 ∨ c = -1 → ⟪v, c • u⟫_ℝ ≤ 0 := by
    intro c hc
    have hc_abs : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' : 0 < ε / (‖u‖ + 1) := by positivity
    obtain ⟨_, hball⟩ := VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 hv
    obtain ⟨δ, hδ, hδ_ball⟩ := hball (ε / (‖u‖ + 1)) hε'
    have hcont : ContinuousAt γ 0 := hderiv.continuousAt
    have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ (c * s) ∈ S ∧ ‖γ (c * s) - x‖ < δ := by
      have hcs : Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hcont_cs : Continuous (fun s : ℝ ↦ c * s) := by fun_prop
        simpa only [mul_zero] using
          (hcont_cs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ (c * s) ∈ S := hcs.eventually hγS
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖γ (c * s) - x‖ < δ := by
        have hlim : Tendsto (fun s : ℝ ↦ ‖γ (c * s) - x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [hγ0] using (((hcont.tendsto.comp hcs).sub_const x).norm)
        exact hlim.eventually (Iio_mem_nhds hδ)
      exact h1.and h2
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (γ (c * s) - x)) (𝓝[>] (0 : ℝ)) (𝓝 (c • u)) := by
      have hcomp : HasDerivAt (fun s : ℝ ↦ γ (c * s)) (c • u) 0 := by
        have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
        have hderiv0 : HasDerivAt γ u (c * 0) := by rwa [mul_zero]
        simpa [Function.comp_def] using hderiv0.scomp (0 : ℝ) h1
      have hq := (hasDerivAt_iff_tendsto.1 hcomp).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
      have heq : s⁻¹ • (γ (c * s) - x) - c • u = s⁻¹ • (γ (c * s) - x - s • (c • u)) := by
        rw [smul_sub (s⁻¹) (γ (c * s) - x) (s • (c • u)), smul_smul,
          inv_mul_cancel₀ hs.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), sub_zero, Real.norm_eq_abs,
        abs_of_pos hs, mul_zero, hγ0]
    have hlim_in : Tendsto (fun s : ℝ ↦ ⟪v, s⁻¹ • (γ (c * s) - x)⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, c • u⟫_ℝ) :=
      (tendsto_const_nhds (x := v)).inner hslope
    have hlim_nm : Tendsto (fun s : ℝ ↦ (ε / (‖u‖ + 1)) * ‖s⁻¹ • (γ (c * s) - x)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ((ε / (‖u‖ + 1)) * ‖c • u‖)) :=
      tendsto_const_nhds.mul hslope.norm
    have hineq : ⟪v, c • u⟫_ℝ ≤ (ε / (‖u‖ + 1)) * ‖c • u‖ := by
      refine le_of_tendsto_of_tendsto hlim_in hlim_nm ?_
      filter_upwards [hnear, self_mem_nhdsWithin] with s hs hspos
      have hs_pos : (0 : ℝ) < s := hspos
      have h0 := hδ_ball (γ (c * s)) hs.1 hs.2
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le)]
      have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hs_pos.le)
      linarith
    have hbd : (ε / (‖u‖ + 1)) * ‖c • u‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, hc_abs, one_mul]
      have hle : ‖u‖ ≤ ‖u‖ + 1 := by linarith
      calc (ε / (‖u‖ + 1)) * ‖u‖ ≤ (ε / (‖u‖ + 1)) * (‖u‖ + 1) := by gcongr
        _ = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hpos := hle_zero 1 (Or.inl rfl)
  have hneg := hle_zero (-1) (Or.inr rfl)
  rw [one_smul] at hpos
  rw [neg_one_smul, inner_neg_right] at hneg
  linarith

end Helpers

/-! ### Example 4.3: Strict Inclusion
$\Omega \subsetneq T_K^2(g(\bar x); \nabla g(\bar x) d)$ -/

section Example43

/-- Objective function $f(x) = x^2 / 2$ on $\mathbb{R}$. -/
noncomputable def example43Obj (x : ℝ) : ℝ :=
  x ^ 2 / 2

/-- Definitional unfolding of `example43Obj`. -/
theorem example43Obj_def : example43Obj = fun x : ℝ ↦ x ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `example43Obj`. -/
@[simp]
theorem example43Obj_apply (x : ℝ) : example43Obj x = x ^ 2 / 2 := by rfl

/-- Constraint map $g(x) = (x^2, x)$ from $\mathbb{R}$ to $\mathbb{R}^2$. -/
noncomputable def example43Map (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (x ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `example43Map`. -/
theorem example43Map_def :
    example43Map = fun x : ℝ ↦
      (x ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Pointwise evaluation of `example43Map`. -/
@[simp]
theorem example43Map_apply (x : ℝ) :
    example43Map x = (x ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Disk constraint set $K = \{(u, v) \in \mathbb{R}^2 \mid (u - 1)^2 + v^2 \le 1\}$. -/
def example43Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | (y 0 - 1) ^ 2 + (y 1) ^ 2 ≤ 1}

/-- Definitional unfolding of `example43Set`. -/
theorem example43Set_def :
    example43Set = {y : EuclideanSpace ℝ (Fin 2) | (y 0 - 1) ^ 2 + (y 1) ^ 2 ≤ 1} := by rfl

/-- Membership characterization for `example43Set`. -/
@[simp]
theorem mem_example43Set_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ example43Set ↔ (y 0 - 1) ^ 2 + (y 1) ^ 2 ≤ 1 := by
  rw [example43Set_def, mem_ofPred_eq]

private lemma example43Set_eq_closedBall :
    example43Set = Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 := by
  ext y
  rw [mem_example43Set_iff, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, e2_norm_sq]
  simp [EuclideanSpace.single]

/-- The disk constraint set $K$ of Example 4.3 is closed. -/
theorem isClosed_example43Set : IsClosed example43Set := by
  rw [example43Set_eq_closedBall]; exact Metric.isClosed_closedBall

/-- The feasible set $C = g^{-1}(K)$ of Example 4.3 equals $[-1, 1]$. -/
theorem preimage_example43Set : example43Map ⁻¹' example43Set = Set.Icc (-1 : ℝ) 1 := by
  ext x
  rw [Set.mem_preimage, mem_example43Set_iff, Set.mem_Icc]
  have h0 : example43Map x 0 = x ^ 2 := by simp [EuclideanSpace.single]
  have h1 : example43Map x 1 = x := by simp [EuclideanSpace.single]
  have heq : (x ^ 2 - 1) ^ 2 + x ^ 2 = x ^ 2 * (x ^ 2 - 1) + 1 := by ring
  rw [h0, h1, heq]
  constructor
  · intro hx
    have hx' : x ^ 2 * (x ^ 2 - 1) ≤ 0 := by linarith
    by_cases hx0 : x = 0
    · subst hx0; norm_num
    · have hle : x ^ 2 ≤ 1 := by nlinarith [sq_pos_of_ne_zero hx0]
      exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x]

/-- The origin $\bar x = 0$ is a directional local minimizer of $f(x) = x^2 / 2$ over $g^{-1}(K)$
in direction $d = 1$. -/
theorem isDirLocalMinOn_example43 :
    IsDirLocalMinOn example43Obj (example43Map ⁻¹' example43Set) 0 1 := by
  refine isDirLocalMinOn_iff.2 ⟨by rw [preimage_example43Set]; norm_num, 1, zero_lt_one,
    1, zero_lt_one, fun x _ _ ↦ ?_⟩
  simp only [example43Obj_apply]
  norm_num; positivity

private lemma infDist_closedBall_eq {y : E2}
    (hy : 1 < dist y (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :
    Metric.infDist y example43Set = dist y (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - 1 := by
  let c : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hc_mem : c ∈ example43Set := by
    rw [example43Set_eq_closedBall]; exact Metric.mem_closedBall_self zero_le_one
  refine le_antisymm ?_ ?_
  · let z : E2 := c + (dist y c)⁻¹ • (y - c)
    have hdist_pos : 0 < dist y c := by linarith
    have hz_mem : z ∈ example43Set := by
      rw [example43Set_eq_closedBall, Metric.mem_closedBall, dist_eq_norm]
      simp only [z, c, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hdist_pos.le)]
      rw [← dist_eq_norm, inv_mul_cancel₀ hdist_pos.ne']
    have hdist_yz : dist y z = dist y c - 1 := by
      rw [dist_eq_norm]
      have heq : y - z = (1 - (dist y c)⁻¹) • (y - c) := by
        dsimp [z]; rw [sub_smul, one_smul]; abel
      have hcoef : 0 ≤ 1 - (dist y c)⁻¹ := by
        rw [sub_nonneg]
        exact inv_le_one_of_one_le₀ (hy.le : 1 ≤ dist y c)
      rw [heq, norm_smul, Real.norm_of_nonneg hcoef, ← dist_eq_norm, sub_mul, one_mul,
        inv_mul_cancel₀ hdist_pos.ne']
    exact (Metric.infDist_le_dist_of_mem hz_mem).trans_eq hdist_yz
  · refine (Metric.le_infDist ⟨c, hc_mem⟩).2 fun z hz ↦ ?_
    rw [example43Set_eq_closedBall, Metric.mem_closedBall] at hz
    linarith [dist_triangle y z c]

private lemma infDist_Icc_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    Metric.infDist x (Set.Icc (-1 : ℝ) 1) = |x| - 1 := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  refine le_antisymm ?_ ?_
  · rcases lt_or_gt_of_ne (show x ≠ 0 from fun h ↦ by subst h; norm_num at hx) with hlt | hgt
    · have hx_lt : x < -1 := by
        rw [abs_of_neg hlt] at hx; linarith
      have hmem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      have hdist : dist x (-1 : ℝ) = |x| - 1 := by
        rw [Real.dist_eq, abs_of_neg hlt, abs_of_neg (by linarith)]; ring
      exact (Metric.infDist_le_dist_of_mem hmem).trans_eq hdist
    · have hx_gt : 1 < x := by
        rw [abs_of_pos hgt] at hx; exact hx
      have hmem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      have hdist : dist x (1 : ℝ) = |x| - 1 := by
        rw [Real.dist_eq, abs_of_pos hgt, abs_of_pos (by linarith)]
      exact (Metric.infDist_le_dist_of_mem hmem).trans_eq hdist
  · refine (Metric.le_infDist hne).2 fun z hz ↦ ?_
    rw [Real.dist_eq]
    have hz1 : |z| ≤ 1 := abs_le.2 hz
    linarith [abs_sub_abs_le_abs_sub x z]

/-- Globally, $d(x, g^{-1}(K)) \le d(g(x), K)$ holds for all $x \in \mathbb{R}$. -/
theorem infDist_preimage_le_example43 (x : ℝ) :
    Metric.infDist x (example43Map ⁻¹' example43Set) ≤
      1 * Metric.infDist (example43Map x) example43Set := by
  rw [preimage_example43Set, one_mul]
  by_cases hx : |x| ≤ 1
  · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hx
    rw [Metric.infDist_zero_of_mem hmem]
    exact Metric.infDist_nonneg
  · have hx_gt : 1 < |x| := lt_of_not_ge hx
    let c : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hsq : |x| ^ 2 ≤ dist (example43Map x) c ^ 2 := by
      rw [dist_eq_norm, e2_norm_sq, sq_abs]
      have h0 : (example43Map x - c) 0 = x ^ 2 - 1 := by simp [c, EuclideanSpace.single]
      have h1 : (example43Map x - c) 1 = x := by simp [c, EuclideanSpace.single]
      rw [h0, h1]
      nlinarith [sq_nonneg (x ^ 2 - 1)]
    have habs_le : |x| ≤ dist (example43Map x) c :=
      (sq_le_sq₀ (abs_nonneg x) dist_nonneg).1 hsq
    rw [infDist_Icc_of_one_lt_abs hx_gt, infDist_closedBall_eq (hx_gt.trans_le habs_le)]
    linarith

/-- On $0 + V_{1, 1}(1)$ (and throughout $[-1, 1]$), $d(x, g^{-1}(K)) = d(g(x), K)$ holds with
equality. -/
theorem infDist_preimage_eq_on_dirNbhd_example43 {x : ℝ} (hx : x - 0 ∈ dirNbhd (1 : ℝ) 1 1) :
    Metric.infDist x (example43Map ⁻¹' example43Set) =
      1 * Metric.infDist (example43Map x) example43Set := by
  have hx_norm : |x| ≤ 1 := by
    have h := (mem_dirNbhd_iff.1 hx).1
    simpa [Real.norm_eq_abs] using h
  have hmem : x ∈ example43Map ⁻¹' example43Set := by
    rw [preimage_example43Set]; exact abs_le.1 hx_norm
  rw [Metric.infDist_zero_of_mem hmem,
    Metric.infDist_zero_of_mem (Set.mem_preimage.1 hmem), mul_zero]

/-- Directional MSCQ holds at $\bar x = 0$ in direction $d = 1$ with constant $\kappa = 1$. -/
theorem hasDirMSCQWith_example43 :
    HasDirMSCQWith example43Map example43Set 0 1 1 :=
  hasDirMSCQWith_of_exists_dist_bound (by simp) zero_lt_one 1 zero_lt_one 1 zero_lt_one
    fun x _ ↦ infDist_preimage_le_example43 x

/-- Exact contingent cone and Erratum verification for Example 4.3: since
$0 \in \mathrm{int}([-1, 1])$, $T_C(0) = \mathbb{R}$ (not the misprinted $\mathbb{R}_+$ in
`main.tex:751`). -/
theorem posTangentConeAt_example43 :
    posTangentConeAt (example43Map ⁻¹' example43Set) 0 = Set.univ ∧
      posTangentConeAt (example43Map ⁻¹' example43Set) 0 ≠ {d : ℝ | 0 ≤ d} := by
  have hEq : posTangentConeAt (example43Map ⁻¹' example43Set) 0 = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro d
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1 + |d|)
    refine ⟨t, fun _ ↦ d, fun k ↦ by dsimp [t]; have := abs_nonneg d; positivity, ?_,
      tendsto_const_nhds, fun k ↦ ?_⟩
    · refine squeeze_zero (fun k ↦ by dsimp [t]; have := abs_nonneg d; positivity) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      dsimp [t]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [abs_nonneg d])
    · rw [preimage_example43Set, Set.mem_Icc, zero_add, smul_eq_mul]
      have hbd : |t k * d| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by dsimp [t]; have := abs_nonneg d; positivity)]
        have hdiv : t k * |d| = |d| / ((k : ℝ) + 1 + |d|) := by dsimp [t]; ring
        rw [hdiv, div_le_one (by have := abs_nonneg d; positivity)]
        linarith
      exact abs_le.1 hbd
  refine ⟨hEq, fun hne ↦ ?_⟩
  have hm : (-1 : ℝ) ∈ ({d : ℝ | 0 ≤ d} : Set ℝ) := by rw [← hne, hEq]; trivial
  norm_num at hm

/-- Both $T_C^2(0; 1)$ and $T_C''(0; 1)$ equal $\mathbb{R}$ for $C = [-1, 1]$. -/
theorem secondOrderTangents_example43 :
    VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1 = Set.univ ∧
      asympSecondOrderTangentCone (example43Map ⁻¹' example43Set) 0 1 = Set.univ := by
  have h2 : VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1 =
      Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro w
    rw [VariationalAnalysis.mem_secondOrderTangentSet_iff_eventually]
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨t, fun _ ↦ w, ht_pos, ht₀, tendsto_const_nhds, ?_⟩
    have hlim : Tendsto (fun k ↦ |t k + (1 / 2 : ℝ) * t k ^ 2 * w|) atTop (𝓝 0) := by
      simpa using (ht₀.add (((ht₀.pow 2).const_mul (1 / 2 : ℝ)).mul_const w)).abs
    filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one)] with k hk
    rw [preimage_example43Set, Set.mem_Icc, zero_add, smul_eq_mul, smul_eq_mul, mul_one]
    exact abs_le.1 hk.le
  have hA : asympSecondOrderTangentCone (example43Map ⁻¹' example43Set) 0 1 = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro w
    rw [mem_asympSecondOrderTangentCone_iff]
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
    let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have hr_pos : ∀ k, 0 < r k := fun k ↦ by dsimp [r]; positivity
    have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht₀ : Tendsto t atTop (𝓝 0) := by simpa [t, r, inv_pow] using hr₀.pow 2
    have htr : Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) := by
      refine hr₀.congr fun k ↦ ?_
      dsimp [t, r]; field_simp
    have hlim : Tendsto (fun k ↦ |t k + (1 / 2 : ℝ) * t k * r k * w|) atTop (𝓝 0) := by
      simpa [mul_assoc] using
        (ht₀.add (((ht₀.mul hr₀).const_mul (1 / 2 : ℝ)).mul_const w)).abs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds zero_lt_one))
    refine ⟨fun k ↦ t (k + N), fun k ↦ r (k + N), fun _ ↦ w,
      fun k ↦ ht_pos (k + N), fun k ↦ hr_pos (k + N),
      ht₀.comp (tendsto_add_atTop_nat N), hr₀.comp (tendsto_add_atTop_nat N),
      htr.comp (tendsto_add_atTop_nat N), tendsto_const_nhds, fun k ↦ ?_⟩
    rw [preimage_example43Set, Set.mem_Icc, zero_add, smul_eq_mul, smul_eq_mul, mul_one]
    exact abs_le.1 (hN (k + N) (Nat.le_add_left N k)).le
  exact ⟨h2, hA⟩

private lemma hasFDerivAt_example43Obj (x : ℝ) :
    HasFDerivAt example43Obj (x • ContinuousLinearMap.id ℝ ℝ) x := by
  have h1 : HasDerivAt example43Obj x x := by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((↑(2 : ℕ) * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    have heq : (↑(2 : ℕ) * x ^ (2 - 1)) / 2 = x := by norm_num
    rw [heq] at hp
    simpa [example43Obj_def] using hp
  have hfd := h1.hasFDerivAt
  refine hfd.congr_fderiv ?_
  ext; simp [mul_comm]

private lemma contDiffAt_example43Obj : ContDiffAt ℝ 2 example43Obj 0 := by
  have hcd : ContDiff ℝ 2 example43Obj := by
    change ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2)
    fun_prop
  exact hcd.contDiffAt

private lemma fderiv_example43Obj :
    fderiv ℝ example43Obj = fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ := by
  funext x; exact (hasFDerivAt_example43Obj x).fderiv

private lemma fderiv_fderiv_example43Obj_zero :
    fderiv ℝ (fderiv ℝ example43Obj) 0 1 1 = 1 := by
  rw [fderiv_example43Obj]
  have hL : HasFDerivAt (fun x : ℝ ↦ x • ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ)) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const (ContinuousLinearMap.id ℝ ℝ)
  rw [hL.fderiv]
  simp

private lemma hasFDerivAt_example43Map (x : ℝ) :
    HasFDerivAt example43Map
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        ((2 * x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x := by
  have h1 : HasDerivAt example43Map
      ((2 * x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    rw [example43Map_def]
    have hp := ((hasDerivAt_pow 2 x).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      ((hasDerivAt_id x).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    exact hp.congr_deriv (by simp [mul_comm])
  refine h1.hasFDerivAt.congr_fderiv ?_
  ext v; simp [smul_add, smul_smul, mul_comm]

private lemma fderiv_example43Map :
    fderiv ℝ example43Map = fun x : ℝ ↦
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        ((2 * x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  ext x v; rw [(hasFDerivAt_example43Map x).fderiv]

/-- First and second directional derivatives of $g(x) = (x^2, x)$ at $\bar x = 0$ in direction
$d = 1$ are $\nabla g(0) 1 = (0, 1)$ and $\nabla^2 g(0)(1, 1) = (2, 0)$. -/
theorem derivs_example43Map_zero :
    fderiv ℝ example43Map 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      fderiv ℝ (fderiv ℝ example43Map) 0 1 1 =
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have h1 : fderiv ℝ example43Map 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [fderiv_example43Map]; simp
  have h2 : fderiv ℝ (fderiv ℝ example43Map) 0 1 1 =
      (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [fderiv_example43Map]
    let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let A : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
    let B : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₁
    have hEq : (fun x : ℝ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        ((2 * x) • e₀ + e₁)) = fun x : ℝ ↦ (2 * x) • A + B := by
      ext x v; simp [A, B, smul_add, smul_smul]
    have hL : HasFDerivAt (fun x : ℝ ↦ (2 * x) • A + B)
        (ContinuousLinearMap.smulRight ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) A) 0 :=
      (((hasFDerivAt_id (0 : ℝ)).const_mul 2).smul_const A).add_const B
    rw [hEq, hL.fderiv]
    simp [A, e₀]
  exact ⟨h1, h2⟩

/-- The image $\Omega = \nabla g(0)(T_C^2(0; 1)) + \nabla^2 g(0)(1, 1)$ equals
$\{2\} \times \mathbb{R}$. -/
theorem omega_example43 :
    (fun w ↦ fderiv ℝ example43Map 0 w + fderiv ℝ (fderiv ℝ example43Map) 0 1 1) ''
      VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1 =
      {w : EuclideanSpace ℝ (Fin 2) | w 0 = 2} := by
  rw [(secondOrderTangents_example43).1, Set.image_univ, derivs_example43Map_zero.2]
  ext w; constructor
  · rintro ⟨t, rfl⟩
    rw [fderiv_example43Map]
    simp [EuclideanSpace.single]
  · intro hw0
    refine ⟨w 1, ?_⟩
    rw [fderiv_example43Map]
    exact e2_ext (by simp [show w 0 = 2 from hw0, EuclideanSpace.single])
      (by simp [EuclideanSpace.single])

/-- The outer second-order tangent set $T_K^2(g(0); \nabla g(0) 1)$ equals
$\{(w_1, w_2) \in \mathbb{R}^2 \mid w_1 \ge 1\}$. -/
theorem secondOrderTangentSet_example43Set :
    VariationalAnalysis.secondOrderTangentSet example43Set (example43Map 0)
      (fderiv ℝ example43Map 0 1) =
      {w : EuclideanSpace ℝ (Fin 2) | 1 ≤ w 0} := by
  have hg0 : example43Map 0 = 0 := by simp
  rw [hg0, derivs_example43Map_zero.1]
  ext w; constructor
  · intro hw
    obtain ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩ :=
      VariationalAnalysis.mem_secondOrderTangentSet_iff.1 hw
    have hq_nonneg : ∀ k, (0 : ℝ) ≤
        wk k 0 - 1 - t k * wk k 1 - (1 / 4 : ℝ) * t k ^ 2 * ((wk k 0) ^ 2 + (wk k 1) ^ 2) :=
      fun k ↦ by
        have hk := mem_example43Set_iff.1 (hmem k)
        have hc0 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
            ((1 / 2 : ℝ) * t k ^ 2) • wk k) 0 = (1 / 2 : ℝ) * t k ^ 2 * wk k 0 := by
          simp [EuclideanSpace.single]
        have hc1 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
            ((1 / 2 : ℝ) * t k ^ 2) • wk k) 1 = t k + (1 / 2 : ℝ) * t k ^ 2 * wk k 1 := by
          simp [EuclideanSpace.single]
        rw [hc0, hc1] at hk
        have hpow : (t k) ^ 2 * (wk k 0 - 1 - t k * wk k 1 -
            (1 / 4 : ℝ) * t k ^ 2 * ((wk k 0) ^ 2 + (wk k 1) ^ 2)) ≥ 0 := by
          linarith [show ((1 / 2 : ℝ) * t k ^ 2 * wk k 0 - 1) ^ 2 +
            (t k + (1 / 2 : ℝ) * t k ^ 2 * wk k 1) ^ 2 - 1 =
            -((t k) ^ 2 * (wk k 0 - 1 - t k * wk k 1 -
              (1 / 4 : ℝ) * t k ^ 2 * ((wk k 0) ^ 2 + (wk k 1) ^ 2))) by ring]
        exact nonneg_of_mul_nonneg_right hpow (sq_pos_of_pos (ht_pos k))
    have hlim : Tendsto (fun k ↦ wk k 0 - 1 - t k * wk k 1 -
        (1 / 4 : ℝ) * t k ^ 2 * ((wk k 0) ^ 2 + (wk k 1) ^ 2)) atTop (𝓝 (w 0 - 1)) := by
      have hw0 := e2_coord_tendsto hwk 0
      have hw1 := e2_coord_tendsto hwk 1
      simpa using (((hw0.sub_const 1).sub (ht₀.mul hw1)).sub
        (((ht₀.pow 2).const_mul (1 / 4 : ℝ)).mul ((hw0.pow 2).add (hw1.pow 2))))
    have hge : 0 ≤ w 0 - 1 := ge_of_tendsto hlim (Eventually.of_forall hq_nonneg)
    exact show (1 : ℝ) ≤ w 0 by linarith
  · intro hw0
    rw [VariationalAnalysis.mem_secondOrderTangentSet_iff_eventually]
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
    let wk : ℕ → E2 := fun k ↦ w + ε k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht₀ : Tendsto t atTop (𝓝 0) := by simpa [t, ε, inv_pow] using hε₀.pow 2
    have hwk_lim : Tendsto wk atTop (𝓝 w) := by
      simpa [wk] using (tendsto_const_nhds (x := w)).add (hε₀.smul_const _)
    have hratio : Tendsto (fun k ↦ (ε k)⁻¹ * (t k * |w 1| +
        (1 / 4 : ℝ) * t k ^ 2 * ((|w 0| + 1) ^ 2 + (w 1) ^ 2))) atTop (𝓝 0) := by
      have h1 : (fun k ↦ (ε k)⁻¹ * (t k * |w 1| +
          (1 / 4 : ℝ) * t k ^ 2 * ((|w 0| + 1) ^ 2 + (w 1) ^ 2))) = fun k ↦
          ε k * |w 1| + (1 / 4 : ℝ) * (ε k) ^ 3 * ((|w 0| + 1) ^ 2 + (w 1) ^ 2) := by
        ext k; dsimp [t, ε]; field_simp
      rw [h1]
      simpa using (hε₀.mul_const |w 1|).add (((hε₀.pow 3).const_mul (1 / 4 : ℝ)).mul_const _)
    refine ⟨t, wk, ht_pos, ht₀, hwk_lim, ?_⟩
    filter_upwards [hratio.eventually (Iio_mem_nhds zero_lt_one),
      hε₀.eventually (Iio_mem_nhds zero_lt_one)] with k hk_rat hk_ε
    rw [mem_example43Set_iff]
    have hc0 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 0 = (1 / 2 : ℝ) * t k ^ 2 * (w 0 + ε k) := by
      simp [wk, EuclideanSpace.single]; ring
    have hc1 : ((0 : E2) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 1 = t k + (1 / 2 : ℝ) * t k ^ 2 * w 1 := by
      simp [wk, EuclideanSpace.single]
    rw [hc0, hc1]
    have hw_bd : (w 0 + ε k) ^ 2 ≤ (|w 0| + 1) ^ 2 := by
      have h1 : |w 0 + ε k| ≤ |w 0| + 1 :=
        (abs_add_le (w 0) (ε k)).trans (by linarith [abs_of_pos (hε_pos k)])
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have htw1 : t k * w 1 ≤ t k * |w 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self (w 1)) (ht_pos k).le
    have herr : t k * |w 1| + (1 / 4 : ℝ) * t k ^ 2 * ((|w 0| + 1) ^ 2 + (w 1) ^ 2) ≤ ε k := by
      have hmul := mul_le_mul_of_nonneg_left hk_rat.le (hε_pos k).le
      rwa [← mul_assoc, mul_inv_cancel₀ (hε_pos k).ne', one_mul, mul_one] at hmul
    have hineq : 1 - (w 0 + ε k) + t k * w 1 +
        (1 / 4 : ℝ) * t k ^ 2 * ((w 0 + ε k) ^ 2 + (w 1) ^ 2) ≤ 0 := by
      have h4 : 0 ≤ (1 / 4 : ℝ) * t k ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left (add_le_add_right hw_bd ((w 1) ^ 2)) h4,
        show 1 - (w 0 + ε k) ≤ -ε k by linarith [show (1 : ℝ) ≤ w 0 from hw0]]
    have hmul_sq := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (t k)) hineq
    linarith [show ((1 / 2 : ℝ) * t k ^ 2 * (w 0 + ε k) - 1) ^ 2 +
      (t k + (1 / 2 : ℝ) * t k ^ 2 * w 1) ^ 2 - 1 =
      (t k) ^ 2 * (1 - (w 0 + ε k) + t k * w 1 +
        (1 / 4 : ℝ) * t k ^ 2 * ((w 0 + ε k) ^ 2 + (w 1) ^ 2)) by ring]

/-- Strict inclusion $\Omega \subsetneq T_K^2(g(0); \nabla g(0) 1)$ in Example 4.3. -/
theorem omega_ssubset_secondOrderTangentSet_example43Set :
    ((fun w ↦ fderiv ℝ example43Map 0 w + fderiv ℝ (fderiv ℝ example43Map) 0 1 1) ''
        VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1) ⊂
      VariationalAnalysis.secondOrderTangentSet example43Set (example43Map 0)
        (fderiv ℝ example43Map 0 1) := by
  rw [omega_example43, secondOrderTangentSet_example43Set, ssubset_iff_subset_ne]
  refine ⟨fun w hw ↦ by simp only [mem_ofPred_eq] at hw ⊢; linarith, fun heq ↦ ?_⟩
  have hmem : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) ∈ {w : E2 | w 0 = (2 : ℝ)} := by
    rw [heq]; simp [EuclideanSpace.single]
  have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) 0 = 2 := hmem
  simp at h1

/-- Characterization of stationary multipliers $\nabla_x L(0, \lambda) = 0$ in Example 4.3:
$\lambda_2 = 0$. -/
theorem stationary_iff_example43 (lam : EuclideanSpace ℝ (Fin 2)) :
    gradient example43Obj 0 + (fderiv ℝ example43Map 0).adjoint lam = 0 ↔ lam 1 = 0 := by
  have hgrad0 : gradient example43Obj 0 = 0 := by
    rw [show gradient example43Obj 0 = fderiv ℝ example43Obj 0 1 by
      simpa using (inner_gradient_eq_fderiv (f := example43Obj) (x := (0 : ℝ)) 1),
      fderiv_example43Obj]
    simp
  have hadj : (fderiv ℝ example43Map 0).adjoint lam = lam 1 := by
    calc (fderiv ℝ example43Map 0).adjoint lam
        = ⟪(fderiv ℝ example43Map 0).adjoint lam, (1 : ℝ)⟫_ℝ := by simp
      _ = ⟪lam, fderiv ℝ example43Map 0 1⟫_ℝ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪lam, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ := by
          rw [derivs_example43Map_zero.1]
      _ = lam 1 := by rw [e2_inner]; simp [EuclideanSpace.single]
  rw [hgrad0, zero_add, hadj]

/-- Verification of Theorem 4.2 and failure of $\sigma_{T_K^2}$ replacement in
Example 4.3: for every stationary $\lambda$,
$\nabla_{xx}^2 L(0, \lambda)(1, 1) - \sigma_\Omega(\lambda) = 1 > 0$, whereas at
$\bar \lambda = (-2, 0)$, $\sigma_{T_K^2}(\bar \lambda) = -2 > -4 = \sigma_\Omega(\bar \lambda)$
and $\nabla_{xx}^2 L(0, \bar \lambda)(1, 1) - \sigma_{T_K^2}(\bar \lambda) = -1 < 0$. -/
theorem necessary_and_sigmaTK2_comparison_example43 :
    ⟪gradient example43Obj 0, (1 : ℝ)⟫_ℝ = 0 ∧
    (∀ lam : EuclideanSpace ℝ (Fin 2),
      gradient example43Obj 0 + (fderiv ℝ example43Map 0).adjoint lam = 0 →
        (lagrangianHess example43Obj example43Map 0 lam 1 : EReal) -
          supportFn ((fun w ↦ fderiv ℝ example43Map 0 w +
              fderiv ℝ (fderiv ℝ example43Map) 0 1 1) ''
            VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1) lam =
          (1 : EReal) ∧
        (0 : EReal) < (lagrangianHess example43Obj example43Map 0 lam 1 : EReal) -
          supportFn ((fun w ↦ fderiv ℝ example43Map 0 w +
              fderiv ℝ (fderiv ℝ example43Map) 0 1 1) ''
            VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1) lam) ∧
    (let lamBar : EuclideanSpace ℝ (Fin 2) :=
        (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ);
      gradient example43Obj 0 + (fderiv ℝ example43Map 0).adjoint lamBar = 0 ∧
      supportFn ((fun w ↦ fderiv ℝ example43Map 0 w +
          fderiv ℝ (fderiv ℝ example43Map) 0 1 1) ''
        VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1) lamBar =
        ((-4 : ℝ) : EReal) ∧
      supportFn (VariationalAnalysis.secondOrderTangentSet example43Set (example43Map 0)
        (fderiv ℝ example43Map 0 1)) lamBar = ((-2 : ℝ) : EReal) ∧
      (lagrangianHess example43Obj example43Map 0 lamBar 1 : EReal) -
        supportFn (VariationalAnalysis.secondOrderTangentSet example43Set (example43Map 0)
          (fderiv ℝ example43Map 0 1)) lamBar = ((-1 : ℝ) : EReal) ∧
      (lagrangianHess example43Obj example43Map 0 lamBar 1 : EReal) -
        supportFn (VariationalAnalysis.secondOrderTangentSet example43Set (example43Map 0)
          (fderiv ℝ example43Map 0 1)) lamBar < (0 : EReal)) := by
  have hgrad : ⟪gradient example43Obj 0, (1 : ℝ)⟫_ℝ = 0 := by
    rw [inner_gradient_eq_fderiv, fderiv_example43Obj]; simp
  have hsup_omega : ∀ lam : E2, lam 1 = 0 →
      supportFn {w : E2 | w 0 = 2} lam = ((2 * lam 0 : ℝ) : EReal) := by
    intro lam hlam1
    refine le_antisymm (supportFn_le_iff.2 fun w hw ↦ ?_) ?_
    · rw [EReal.coe_le_coe_iff, e2_inner, show w 0 = 2 from hw, hlam1]
      linarith
    · have hw2 : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ {w : E2 | w 0 = 2} := by
        simp [EuclideanSpace.single]
      refine (le_supportFn hw2 lam).trans_eq' ?_
      congr 1; rw [e2_inner]; simp [EuclideanSpace.single]; ring
  have hhess : ∀ lam : E2, lagrangianHess example43Obj example43Map 0 lam 1 = 1 + 2 * lam 0 := by
    intro lam
    rw [lagrangianHess_apply, fderiv_fderiv_example43Obj_zero, derivs_example43Map_zero.2,
      e2_inner]
    simp [EuclideanSpace.single]; ring
  refine ⟨hgrad, fun lam hstat ↦ ?_, ?_⟩
  · have hlam1 : lam 1 = 0 := (stationary_iff_example43 lam).1 hstat
    rw [omega_example43, hsup_omega lam hlam1, hhess lam, ← EReal.coe_sub]
    have heq : (1 + 2 * lam 0 - 2 * lam 0 : ℝ) = 1 := by ring
    rw [heq]; exact ⟨rfl, by norm_num⟩
  · dsimp only
    let lamBar : E2 := (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hlam0 : lamBar 0 = -2 := by simp [lamBar, EuclideanSpace.single]
    have hlam1 : lamBar 1 = 0 := by simp [lamBar, EuclideanSpace.single]
    have hstat : gradient example43Obj 0 + (fderiv ℝ example43Map 0).adjoint lamBar = 0 :=
      (stationary_iff_example43 lamBar).2 hlam1
    have hsΩ : supportFn ((fun w ↦ fderiv ℝ example43Map 0 w +
          fderiv ℝ (fderiv ℝ example43Map) 0 1 1) ''
        VariationalAnalysis.secondOrderTangentSet (example43Map ⁻¹' example43Set) 0 1) lamBar =
        ((-4 : ℝ) : EReal) := by
      rw [omega_example43, hsup_omega lamBar hlam1, hlam0]; norm_num
    have hsTK2 : supportFn (VariationalAnalysis.secondOrderTangentSet example43Set
        (example43Map 0) (fderiv ℝ example43Map 0 1)) lamBar = ((-2 : ℝ) : EReal) := by
      rw [secondOrderTangentSet_example43Set]
      refine le_antisymm (supportFn_le_iff.2 fun w hw ↦ ?_) ?_
      · rw [EReal.coe_le_coe_iff, e2_inner, hlam0, hlam1]
        linarith [show 1 ≤ w 0 from hw]
      · have hw1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ {w : E2 | (1 : ℝ) ≤ w 0} := by
          simp [EuclideanSpace.single]
        refine (le_supportFn hw1 lamBar).trans_eq' ?_
        rw [e2_inner, hlam0, hlam1]; norm_num
    have hhess_val : lagrangianHess example43Obj example43Map 0 lamBar 1 = -3 := by
      rw [hhess lamBar, hlam0]; norm_num
    refine ⟨hstat, hsΩ, hsTK2, ?_, ?_⟩
    · rw [hsTK2, hhess_val, ← EReal.coe_sub]; norm_num
    · rw [hsTK2, hhess_val, ← EReal.coe_sub]; norm_num

end Example43

/-! ### Example 4.12: Directional Nondegeneracy on $y_2 = |y_1|^{3/2}$ -/

section Example412

/-- Objective function $f(x_1, x_2) = (x_2 + 1)^2$ on $\mathbb{R}^2$. -/
def example412Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1 + 1) ^ 2

/-- Definitional unfolding of `example412Obj`. -/
theorem example412Obj_def :
    example412Obj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 + 1) ^ 2 := by rfl

/-- Pointwise evaluation of `example412Obj`. -/
@[simp]
theorem example412Obj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example412Obj x = (x 1 + 1) ^ 2 := by rfl

/-- Constraint curve $K = \{(y_1, y_2) \in \mathbb{R}^2 \mid y_2 = |y_1|^{3/2}\}$. -/
noncomputable def example412Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 1 = |y 0| ^ (3 / 2 : ℝ)}

/-- Definitional unfolding of `example412Set`. -/
theorem example412Set_def :
    example412Set = {y : EuclideanSpace ℝ (Fin 2) | y 1 = |y 0| ^ (3 / 2 : ℝ)} := by rfl

/-- Membership characterization for `example412Set`. -/
@[simp]
theorem mem_example412Set_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ example412Set ↔ y 1 = |y 0| ^ (3 / 2 : ℝ) := by
  rw [example412Set_def, mem_ofPred_eq]

private lemma rpow_three_halves_eq_mul_sqrt {r : ℝ} (hr : 0 ≤ r) :
    r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
  by_cases h0 : r = 0
  · subst h0; simp
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma example412Set_sq_eq_cube {y : E2} (hy : y ∈ example412Set) (hy0 : 0 ≤ y 0) :
    (y 1) ^ 2 = (y 0) ^ 3 := by
  have h1 := mem_example412Set_iff.1 hy
  rw [abs_of_nonneg hy0, rpow_three_halves_eq_mul_sqrt hy0] at h1
  rw [h1, mul_pow, Real.sq_sqrt hy0]; ring

/-- The constraint set $K = \{(y_1, y_2) \mid y_2 = |y_1|^{3/2}\}$ is closed. -/
theorem isClosed_example412Set : IsClosed example412Set := by
  have hpre : example412Set =
      (fun y : E2 ↦ y 1 - |y 0| * Real.sqrt |y 0|) ⁻¹' {0} := by
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero, mem_example412Set_iff,
      rpow_three_halves_eq_mul_sqrt (abs_nonneg _)]
  rw [hpre]
  have hcont0 : Continuous (fun y : E2 ↦ |y 0|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  exact isClosed_singleton.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub
      (hcont0.mul (Real.continuous_sqrt.comp hcont0)))

private lemma hasFDerivAt_example412Obj (x : E2) :
    HasFDerivAt example412Obj ((2 * (x 1 + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hlin : HasFDerivAt (fun y : E2 ↦ y 1 + 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add_const 1
  exact (hlin.pow 2).congr_fderiv (by congr 1; simp [nsmul_eq_mul]; ring)

private lemma contDiffAt_example412Obj : ContDiffAt ℝ 2 example412Obj 0 := by
  have hcd : ContDiff ℝ 2 example412Obj := by
    change ContDiff ℝ 2 (fun x : E2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x + 1) ^ 2)
    fun_prop
  exact hcd.contDiffAt

/-- The origin $\bar x = 0$ is a directional local minimizer of $f(x_1, x_2) = (x_2 + 1)^2$ over
$K$ in direction $e_1$. -/
theorem isDirLocalMinOn_example412 :
    IsDirLocalMinOn example412Obj example412Set 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  refine isDirLocalMinOn_iff.2 ⟨by simp, 1, zero_lt_one, 1, zero_lt_one, fun x hx _ ↦ ?_⟩
  have hx1 : 0 ≤ x 1 := by
    rw [mem_example412Set_iff.1 hx]
    exact Real.rpow_nonneg (abs_nonneg _) _
  simp only [example412Obj_apply, PiLp.zero_apply, zero_add, one_pow]
  nlinarith

/-- The direction $e_1$ belongs to $T_K(0)$. -/
theorem mem_posTangentConeAt_example412 :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ posTangentConeAt example412Set 0 := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let dk : ℕ → E2 := fun k ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    Real.sqrt (t k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt₀ : Tendsto (fun k ↦ Real.sqrt (t k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht₀
  refine ⟨t, dk, ht_pos, ht₀, ?_, fun k ↦ ?_⟩
  · simpa [dk] using (tendsto_const_nhds (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hsqrt₀.smul_const _)
  · rw [mem_example412Set_iff]
    have hc0 : (0 + t k • dk k) 0 = t k := by simp [dk, EuclideanSpace.single]
    have hc1 : (0 + t k • dk k) 1 = t k * Real.sqrt (t k) := by simp [dk, EuclideanSpace.single]
    rw [hc0, hc1, abs_of_pos (ht_pos k), rpow_three_halves_eq_mul_sqrt (ht_pos k).le]

/-- The directional derivative of $f(x_1, x_2) = (x_2 + 1)^2$ at $0$ along $e_1$ is zero. -/
theorem inner_gradient_example412_eq_zero :
    ⟪gradient example412Obj 0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
  rw [inner_gradient_eq_fderiv, (hasFDerivAt_example412Obj 0).fderiv]
  simp

/-- The directional limiting normal cone $N_K(0; e_1)$ equals $\{0\} \times \mathbb{R}$. -/
theorem dirLimitingNormalCone_example412 :
    dirLimitingNormalCone example412Set 0
      (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by
  rw [fderiv_id, ContinuousLinearMap.id_apply]
  ext v; constructor
  · intro hv
    obtain ⟨t, dk, vk, ht_pos, ht₀, hdk, hvk, hmem⟩ := mem_dirLimitingNormalCone_iff.1 hv
    have hdk0_lim : Tendsto (fun k ↦ dk k 0) atTop (𝓝 1) := by
      simpa [EuclideanSpace.single] using e2_coord_tendsto hdk 0
    have hdk0_pos : ∀ᶠ k in atTop, (0 : ℝ) < dk k 0 :=
      hdk0_lim.eventually (Ioi_mem_nhds zero_lt_one)
    have hx0_lim : Tendsto (fun k ↦ t k * dk k 0) atTop (𝓝 0) := by
      simpa using ht₀.mul hdk0_lim
    have horth : ∀ᶠ k in atTop,
        ⟪vk k, EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((3 / 2 : ℝ) * Real.sqrt (t k * dk k 0)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
      filter_upwards [hdk0_pos] with k hk0
      let x : E2 := (0 : E2) + t k • dk k
      let s₀ : ℝ := t k * dk k 0
      have hs₀_pos : 0 < s₀ := mul_pos (ht_pos k) hk0
      have hx0 : x 0 = s₀ := by simp [x, s₀]
      let γ : ℝ → E2 := fun u ↦ (s₀ + u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((s₀ + u) * Real.sqrt (s₀ + u)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hγ0 : γ 0 = x := by
        have hx_mem : x ∈ example412Set :=
          (VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.1 (hmem k)).1
        have hx1 := mem_example412Set_iff.1 hx_mem
        rw [hx0, abs_of_pos hs₀_pos, rpow_three_halves_eq_mul_sqrt hs₀_pos.le] at hx1
        exact e2_ext (by simp [γ, hx0, EuclideanSpace.single])
          (by simp [γ, hx1, EuclideanSpace.single])
      have hγS : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ example412Set := by
        have hpos_ev : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < s₀ + u :=
          (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds (by simpa))
        filter_upwards [hpos_ev] with u hu
        rw [mem_example412Set_iff]
        have h0u : (γ u) 0 = s₀ + u := by simp [γ, EuclideanSpace.single]
        have h1u : (γ u) 1 = (s₀ + u) * Real.sqrt (s₀ + u) := by simp [γ, EuclideanSpace.single]
        rw [h0u, h1u, abs_of_pos hu, rpow_three_halves_eq_mul_sqrt hu.le]
      have hγ_deriv : HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((3 / 2 : ℝ) * Real.sqrt s₀) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
        have hlin : HasDerivAt (fun u : ℝ ↦ s₀ + u) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add s₀
        have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (s₀ + u)) (1 / (2 * Real.sqrt s₀)) 0 := by
          have h0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s₀)) (s₀ + 0) := by
            simpa [add_zero, one_div] using Real.hasDerivAt_sqrt hs₀_pos.ne'
          simpa [Function.comp_def] using h0.comp (0 : ℝ) hlin
        have hmul : HasDerivAt (fun u : ℝ ↦ (s₀ + u) * Real.sqrt (s₀ + u))
            ((3 / 2 : ℝ) * Real.sqrt s₀) 0 := by
          have hpr := hlin.mul hsq
          have hcoeff : 1 * Real.sqrt s₀ + (s₀ + 0) * (1 / (2 * Real.sqrt s₀)) =
              (3 / 2 : ℝ) * Real.sqrt s₀ := by
            have hs : Real.sqrt s₀ ≠ 0 := (Real.sqrt_pos.2 hs₀_pos).ne'
            have hsq_eq : Real.sqrt s₀ * Real.sqrt s₀ = s₀ := Real.mul_self_sqrt hs₀_pos.le
            field_simp [hs]
            linarith [hsq_eq]
          exact hpr.congr_deriv (by simpa [add_zero] using hcoeff)
        have hsum :
            HasDerivAt
              ((fun u : ℝ ↦ (s₀ + u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
                fun u : ℝ ↦ ((s₀ + u) * Real.sqrt (s₀ + u)) •
                  EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
                ((3 / 2 : ℝ) * Real.sqrt s₀) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 :=
          ((hlin.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
            (hmul.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_deriv
            (by simp)
        simpa [γ, Pi.add_def] using hsum
      exact inner_eq_zero_of_mem_innerFrechetNormalCone_of_hasDerivAt (hmem k) hγ0 hγS hγ_deriv
    have htan_lim : Tendsto (fun k ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((3 / 2 : ℝ) * Real.sqrt (t k * dk k 0)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        atTop (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
      have hsq : Tendsto (fun k ↦ Real.sqrt (t k * dk k 0)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hx0_lim
      simpa using (tendsto_const_nhds (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        ((hsq.const_mul (3 / 2 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hlim0 := tendsto_nhds_unique (hvk.inner htan_lim)
      (tendsto_const_nhds.congr' (horth.mono fun _ h ↦ h.symm))
    simpa [e2_inner, EuclideanSpace.single] using hlim0
  · intro hv0
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
    let dk : ℕ → E2 := fun k ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sqrt (t k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let vk : ℕ → E2 := fun k ↦ (-(3 / 2 : ℝ) * v 1 * Real.sqrt (t k)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht₀ : Tendsto t atTop (𝓝 0) := by
      simpa [t, inv_pow] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)).pow 2
    have hsq₀ : Tendsto (fun k ↦ Real.sqrt (t k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht₀
    refine mem_dirLimitingNormalCone_iff.2 ⟨t, dk, vk, ht_pos, ht₀, ?_, ?_, fun k ↦ ?_⟩
    · simpa [dk] using (tendsto_const_nhds (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (hsq₀.smul_const _)
    · have hv_eq : v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
        e2_ext (by simp [show v 0 = 0 from hv0, EuclideanSpace.single])
          (by simp [EuclideanSpace.single])
      rw [hv_eq]
      dsimp only [vk]
      simpa [neg_mul] using ((hsq₀.const_mul (-(3 / 2 : ℝ) * v 1)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (tendsto_const_nhds (x := v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    · let x : E2 := (0 : E2) + t k • dk k
      have hx0 : x 0 = t k := by simp [x, dk, EuclideanSpace.single]
      have hx1 : x 1 = t k * Real.sqrt (t k) := by simp [x, dk, EuclideanSpace.single]
      have hx_mem : x ∈ example412Set := by
        rw [mem_example412Set_iff, hx0, hx1, abs_of_pos (ht_pos k),
          rpow_three_halves_eq_mul_sqrt (ht_pos k).le]
      refine VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.2 ⟨hx_mem, fun ε hε ↦ ?_⟩
      let b : ℝ := Real.sqrt (t k)
      have hb_pos : 0 < b := Real.sqrt_pos.2 (ht_pos k)
      have hbb : b ^ 2 = t k := Real.sq_sqrt (ht_pos k).le
      let M : ℝ := |v 1| * (2 * Real.sqrt (2 * t k) + b) / (2 * t k)
      have hM_nonneg : 0 ≤ M := by positivity
      refine ⟨min (t k / 2) (ε / (M + 1)), lt_min (half_pos (ht_pos k)) (by positivity),
        fun y hy hnorm ↦ ?_⟩
      have hdiff0 : |y 0 - t k| ≤ ‖y - x‖ := by
        simpa [hx0] using e2_coord_abs_le_norm (y - x) 0
      have hy0_pos : 0 < y 0 := by
        have hlt : ‖y - x‖ < t k / 2 := hnorm.trans_le (min_le_left _ _)
        linarith [(abs_le.1 (hdiff0.trans hlt.le)).1, ht_pos k]
      have hy0_le : y 0 ≤ 2 * t k := by
        have hlt : ‖y - x‖ < t k / 2 := hnorm.trans_le (min_le_left _ _)
        linarith [(abs_le.1 (hdiff0.trans hlt.le)).2, ht_pos k]
      let a : ℝ := Real.sqrt (y 0)
      have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
      have haa : a ^ 2 = y 0 := Real.sq_sqrt hy0_pos.le
      have ha_le : a ≤ Real.sqrt (2 * t k) := Real.sqrt_le_sqrt hy0_le
      have hy1 : y 1 = a ^ 3 := by
        rw [mem_example412Set_iff.1 hy, abs_of_pos hy0_pos,
          rpow_three_halves_eq_mul_sqrt hy0_pos.le, show a ^ 3 = a ^ 2 * a by ring, haa]
      have hx1' : x 1 = b ^ 3 := by rw [hx1, show b ^ 3 = b ^ 2 * b by ring, hbb]
      have hid : ⟪vk k, y - x⟫_ℝ = (v 1 / 2) * (a - b) ^ 2 * (2 * a + b) := by
        rw [e2_inner]
        have hvk0 : vk k 0 = -(3 / 2 : ℝ) * v 1 * b := by simp [vk, b, EuclideanSpace.single]
        have hvk1 : vk k 1 = v 1 := by simp [vk, EuclideanSpace.single]
        rw [hvk0, hvk1, PiLp.sub_apply, PiLp.sub_apply, hy1, hx1', hx0, ← haa, ← hbb]
        ring
      have hab : |a - b| ≤ ‖y - x‖ / b := by
        have hprod : (a - b) * (a + b) = y 0 - t k := by rw [← haa, ← hbb]; ring
        have hab_pos : b ≤ a + b := by linarith
        calc |a - b| = |a - b| * (a + b) / (a + b) := by
              have : 0 < a + b := by positivity
              field_simp [this.ne']
          _ = |(a - b) * (a + b)| / (a + b) := by
              rw [abs_mul, abs_of_pos (by linarith : 0 < a + b)]
          _ = |y 0 - t k| / (a + b) := by rw [hprod]
          _ ≤ ‖y - x‖ / b := div_le_div₀ (norm_nonneg _) hdiff0 hb_pos hab_pos
      have habs : |⟪vk k, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2 := by
        rw [hid, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_pow, abs_of_nonneg (by positivity : 0 ≤ 2 * a + b)]
        have hsq : |a - b| ^ 2 ≤ ‖y - x‖ ^ 2 / t k := by
          calc |a - b| ^ 2 ≤ (‖y - x‖ / b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
            _ = ‖y - x‖ ^ 2 / t k := by rw [div_pow, hbb]
        calc |v 1| / 2 * |a - b| ^ 2 * (2 * a + b)
            ≤ |v 1| / 2 * (‖y - x‖ ^ 2 / t k) * (2 * Real.sqrt (2 * t k) + b) := by
              gcongr
          _ = M * ‖y - x‖ ^ 2 := by dsimp [M]; ring
      have hM_le : M * ‖y - x‖ ≤ ε := by
        have hlt : ‖y - x‖ ≤ ε / (M + 1) := (hnorm.trans_le (min_le_right _ _)).le
        calc M * ‖y - x‖ ≤ (M + 1) * (ε / (M + 1)) := by
              exact mul_le_mul (by linarith) hlt (norm_nonneg _) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      calc ⟪vk k, y - x⟫_ℝ ≤ |⟪vk k, y - x⟫_ℝ| := le_abs_self _
        _ ≤ M * ‖y - x‖ ^ 2 := habs
        _ = (M * ‖y - x‖) * ‖y - x‖ := by ring
        _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)

/-- The outer second-order tangent set $T_K^2(0; e_1)$ is empty in Example 4.12. -/
theorem secondOrderTangentSet_example412 :
    VariationalAnalysis.secondOrderTangentSet example412Set 0
      (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = ∅ := by
  rw [fderiv_id, ContinuousLinearMap.id_apply, eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨t, wk, ht_pos, ht₀, hwk, hmem⟩ := VariationalAnalysis.mem_secondOrderTangentSet_iff.1 hw
  have hlim0 : Tendsto (fun k ↦ 1 + (1 / 2 : ℝ) * t k * wk k 0) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((ht₀.const_mul (1 / 2 : ℝ)).mul (e2_coord_tendsto hwk 0))
  have hpos_ev : ∀ᶠ k in atTop, (0 : ℝ) < 1 + (1 / 2 : ℝ) * t k * wk k 0 :=
    hlim0.eventually (Ioi_mem_nhds zero_lt_one)
  have hev_eq : ∀ᶠ k in atTop,
      (1 / 4 : ℝ) * t k * (wk k 1) ^ 2 = (1 + (1 / 2 : ℝ) * t k * wk k 0) ^ 3 := by
    filter_upwards [hpos_ev] with k hk0
    have hk := hmem k
    have hc0 : ((0 : E2) + t k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 0 = t k * (1 + (1 / 2 : ℝ) * t k * wk k 0) := by
      simp [EuclideanSpace.single]; ring
    have hc1 : ((0 : E2) + t k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k ^ 2) • wk k) 1 = (1 / 2 : ℝ) * t k ^ 2 * wk k 1 := by
      simp [EuclideanSpace.single]
    have hnonneg : 0 ≤ t k * (1 + (1 / 2 : ℝ) * t k * wk k 0) :=
      mul_nonneg (ht_pos k).le hk0.le
    have hsq := example412Set_sq_eq_cube hk (by rwa [hc0])
    rw [hc0, hc1] at hsq
    have htk3 : t k ^ 3 ≠ 0 := (pow_pos (ht_pos k) 3).ne'
    apply mul_left_cancel₀ htk3
    calc t k ^ 3 * ((1 / 4 : ℝ) * t k * (wk k 1) ^ 2)
        = ((1 / 2 : ℝ) * t k ^ 2 * wk k 1) ^ 2 := by ring
      _ = (t k * (1 + (1 / 2 : ℝ) * t k * wk k 0)) ^ 3 := hsq
      _ = t k ^ 3 * (1 + (1 / 2 : ℝ) * t k * wk k 0) ^ 3 := by ring
  have hlhs : Tendsto (fun k ↦ (1 / 4 : ℝ) * t k * (wk k 1) ^ 2) atTop (𝓝 0) := by
    simpa using (ht₀.const_mul (1 / 4 : ℝ)).mul ((e2_coord_tendsto hwk 1).pow 2)
  have hrhs : Tendsto (fun k ↦ (1 + (1 / 2 : ℝ) * t k * wk k 0) ^ 3) atTop (𝓝 1) := by
    simpa using hlim0.pow 3
  exact absurd (tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs) (by norm_num)

/-- The asymptotic second-order tangent cone $T_K''(0; e_1)$ equals
$\mathbb{R} \times \mathbb{R}_+$ in Example 4.12. -/
theorem asympSecondOrderTangentCone_example412 :
    asympSecondOrderTangentCone example412Set 0
      (fderiv ℝ (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 0
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 1} := by
  rw [fderiv_id, ContinuousLinearMap.id_apply]
  ext w; constructor
  · intro hw
    obtain ⟨t, r, wk, ht_pos, hr_pos, _, _, _, hwk, hmem⟩ :=
      mem_asympSecondOrderTangentCone_iff.1 hw
    exact ge_of_tendsto (e2_coord_tendsto hwk 1) (Eventually.of_forall fun k ↦ by
      have hk := mem_example412Set_iff.1 (hmem k)
      have hc1 : ((0 : E2) + t k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((1 / 2 : ℝ) * t k * r k) • wk k) 1 = (1 / 2 : ℝ) * t k * r k * wk k 1 := by
        simp [EuclideanSpace.single]
      rw [hc1] at hk
      have hnn : 0 ≤ (1 / 2 : ℝ) * t k * r k * wk k 1 := hk ▸ Real.rpow_nonneg (abs_nonneg _) _
      exact nonneg_of_mul_nonneg_right hnn (by have := ht_pos k; have := hr_pos k; positivity))
  · intro hw1
    let a : ℕ → ℝ := fun k ↦ if w 1 = 0 then 1 / ((k : ℝ) + 1) else w 1
    let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1 + |w 0|)
    let denom : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) * r k * w 0
    let t : ℕ → ℝ := fun k ↦ r k ^ 2 * a k ^ 2 / (4 * denom k ^ 3)
    let wk : ℕ → E2 := fun k ↦
      w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      a k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have ha_pos : ∀ k, 0 < a k := fun k ↦ by
      dsimp [a]; split_ifs with h
      · positivity
      · exact lt_of_le_of_ne hw1 (Ne.symm h)
    have ha_lim : Tendsto a atTop (𝓝 (w 1)) := by
      by_cases h : w 1 = 0
      · simpa [a, h] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
      · simp [a, h]
    have hr_pos : ∀ k, 0 < r k := fun k ↦ by
      dsimp [r]; have : 0 ≤ |w 0| := abs_nonneg _; positivity
    have hr_lim : Tendsto r atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hr_pos k).le) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      dsimp [r]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [abs_nonneg (w 0)])
    have hden_ge : ∀ k, (1 / 2 : ℝ) ≤ denom k := fun k ↦ by
      have hmul : |r k * w 0| ≤ 1 := by
        rw [abs_mul, abs_of_pos (hr_pos k)]
        have hdiv : r k * |w 0| = |w 0| / ((k : ℝ) + 1 + |w 0|) := by dsimp [r]; ring
        rw [hdiv, div_le_one (by have : 0 ≤ |w 0| := abs_nonneg _; positivity)]
        linarith
      have h1 := (abs_le.1 hmul).1
      dsimp [denom]; linarith
    have hden_pos : ∀ k, 0 < denom k := fun k ↦ lt_of_lt_of_le (by norm_num) (hden_ge k)
    have hden_lim : Tendsto denom atTop (𝓝 1) := by
      simpa [denom] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((hr_lim.const_mul (1 / 2 : ℝ)).mul_const (w 0))
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by
      dsimp [t]; have := ha_pos k; have := hr_pos k; have := hden_pos k; positivity
    have htr_lim : Tendsto (fun k ↦ t k / r k) atTop (𝓝 0) := by
      have hquot : Tendsto (fun k ↦ r k * a k ^ 2 / (4 * denom k ^ 3)) atTop (𝓝 0) := by
        convert (hr_lim.mul (ha_lim.pow 2)).div ((hden_lim.pow 3).const_mul (4 : ℝ))
          (by norm_num) using 1
        ring
      refine hquot.congr fun k ↦ ?_
      dsimp [t]; field_simp [(hr_pos k).ne', (hden_pos k).ne']
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      simpa using (htr_lim.mul hr_lim).congr fun k ↦ div_mul_cancel₀ (t k) (hr_pos k).ne'
    have hwk_lim : Tendsto wk atTop (𝓝 w) :=
      e2_tendsto_of_coords (by simp [wk]) (by simpa [wk] using ha_lim)
    refine mem_asympSecondOrderTangentCone_iff.2
      ⟨t, r, wk, ht_pos, hr_pos, ht_lim, hr_lim, htr_lim, hwk_lim, fun k ↦ ?_⟩
    rw [mem_example412Set_iff]
    have hc0 : ((0 : E2) + t k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 0 = t k * denom k := by
      simp [wk, denom, EuclideanSpace.single]; ring
    have hc1 : ((0 : E2) + t k • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((1 / 2 : ℝ) * t k * r k) • wk k) 1 = (1 / 2 : ℝ) * t k * r k * a k := by
      simp [wk, EuclideanSpace.single]
    have htd_pos : 0 < t k * denom k := mul_pos (ht_pos k) (hden_pos k)
    have hc1_nonneg : 0 ≤ (1 / 2 : ℝ) * t k * r k * a k := by
      have := ht_pos k; have := hr_pos k; have := ha_pos k; positivity
    have htk : 4 * denom k ^ 3 * t k = r k ^ 2 * a k ^ 2 := by
      dsimp [t]; field_simp [(hden_pos k).ne']
    have hsq : ((1 / 2 : ℝ) * t k * r k * a k) ^ 2 = (t k * denom k) ^ 3 := by
      calc ((1 / 2 : ℝ) * t k * r k * a k) ^ 2
          = (1 / 4 : ℝ) * t k ^ 2 * (r k ^ 2 * a k ^ 2) := by ring
        _ = (1 / 4 : ℝ) * t k ^ 2 * (4 * denom k ^ 3 * t k) := by rw [← htk]
        _ = (t k * denom k) ^ 3 := by ring
    rw [hc0, hc1, abs_of_pos htd_pos, rpow_three_halves_eq_mul_sqrt htd_pos.le]
    have hsq_both : ((1 / 2 : ℝ) * t k * r k * a k) ^ 2 =
        (t k * denom k * Real.sqrt (t k * denom k)) ^ 2 := by
      rw [hsq, mul_pow, mul_pow, Real.sq_sqrt htd_pos.le]; ring
    exact (sq_eq_sq₀ hc1_nonneg (mul_nonneg htd_pos.le (Real.sqrt_nonneg _))).1 hsq_both

/-- Directional nondegeneracy holds for $g(x) = x \in K$ at $0$ in direction $e_1$. -/
theorem hasDirNondegeneracy_example412 :
    HasDirNondegeneracy (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      example412Set 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [hasDirNondegeneracy_iff]
  intro lam hadj _
  simpa [fderiv_id, ContinuousLinearMap.adjoint_id] using hadj

/-- Application of Corollary 4.11: the unique directional multiplier in
Example 4.12 is $\lambda = (0, -2)$, satisfying $\Lambda(0; e_1) = \Lambda^c(0; e_1) = \{(0, -2)\}$
and $\sigma_{T_K''(0; e_1)}(\lambda) = 0$. -/
theorem multiplier_and_cor411_example412 :
    let d : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let lam : EuclideanSpace ℝ (Fin 2) := (-2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    dirMMultiplierSet example412Obj id example412Set 0 d = {lam} ∧
    dirClarkeMultiplierSet example412Obj id example412Set 0 d = {lam} ∧
    supportFn (asympSecondOrderTangentCone example412Set (id 0) (fderiv ℝ id 0 d)) lam = 0 ∧
    (∃ lam' : EuclideanSpace ℝ (Fin 2),
      dirMMultiplierSet example412Obj id example412Set 0 d = {lam'} ∧
      dirClarkeMultiplierSet example412Obj id example412Set 0 d = {lam'} ∧
      supportFn (asympSecondOrderTangentCone example412Set (id 0) (fderiv ℝ id 0 d)) lam' ≤ 0 ∧
      ((VariationalAnalysis.secondOrderTangentSet example412Set (id 0) (fderiv ℝ id 0 d)).Nonempty →
        (0 : EReal) ≤ (lagrangianHess example412Obj id 0 lam' d : EReal) -
          supportFn (VariationalAnalysis.secondOrderTangentSet example412Set (id 0)
            (fderiv ℝ id 0 d)) lam')) := by
  dsimp only
  let d : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let lam : E2 := (-2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hcor := second_order_necessary_nondegenerate contDiffAt_example412Obj contDiffAt_id
    isClosed_example412Set (by simpa [d] using mem_posTangentConeAt_example412)
    (by simpa [d] using isDirLocalMinOn_example412)
    (by simpa [d] using inner_gradient_example412_eq_zero) hasDirNondegeneracy_example412
  rcases hcor with ⟨lam', hM', hC', hsup', htan'⟩
  have hgrad0 : gradient example412Obj 0 = (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    apply ext_inner_right ℝ; intro u
    rw [inner_gradient_eq_fderiv, (hasFDerivAt_example412Obj 0).fderiv, e2_inner]
    simp [EuclideanSpace.single]
  have hlam_M : lam ∈ dirMMultiplierSet example412Obj id example412Set 0 d := by
    refine mem_dirMMultiplierSet_iff.2 ⟨?_, ?_⟩
    · rw [show id (0 : E2) = 0 from rfl, dirLimitingNormalCone_example412]
      simp [lam, EuclideanSpace.single]
    · rw [fderiv_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hgrad0]
      simp [lam]
  have hlam_eq : lam = lam' := by
    have hmem : lam ∈ ({lam'} : Set E2) := hM' ▸ hlam_M
    exact Set.mem_singleton_iff.1 hmem
  subst hlam_eq
  have hsup0 :
      supportFn (asympSecondOrderTangentCone example412Set (id 0) (fderiv ℝ id 0 d)) lam = 0 := by
    rw [show id (0 : E2) = 0 from rfl, asympSecondOrderTangentCone_example412]
    refine le_antisymm (supportFn_le_iff.2 fun w hw ↦ ?_) ?_
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff, e2_inner]
      simp [lam, EuclideanSpace.single]
      linarith [show 0 ≤ w 1 from hw]
    · have h0 : (0 : E2) ∈ {w : E2 | 0 ≤ w 1} := by simp
      refine (le_supportFn h0 lam).trans_eq' ?_
      simp
  exact ⟨hM', hC', hsup0, ⟨lam, hM', hC', hsup', htan'⟩⟩

end Example412

end Papers.arxiv_2404_17696
