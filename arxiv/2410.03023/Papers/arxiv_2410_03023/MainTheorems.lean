module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilgam Latypov, Yuriy Dorn,
   "$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation
   Costs in Lipschitz Functions", arXiv:2410.03023, https://arxiv.org/abs/2410.03023v1, DOI:
   https://doi.org/10.1007/s43069-024-00411-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2410_03023.Basic
public import Papers.arxiv_2410_03023.ClippingAndSmoothness

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for `(CAoLF)`: Convexity, Feasibility, Stability, Tightness, and Geometry

This module formalizes Section 3.1 (coordinate inequalities for `(T_2)`) and Section 4 (convexity
of `(SWCM)` and `(T_2)`, Theorem 1 on `(CAoLF)` feasibility, Remarks 1–3, Theorem 2 on stability
under approximate Lipschitz constants, and Figure 2's tangent closed-ball intersection geometry)
of Latypov and Dorn (arXiv:2410.03023v1), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Convexity and `(T_2)` bounds**: `t2Feasible_convex`, `swcmFeasible_convex`,
  `t2Feasible_abs_sub_le`, and `t2Feasible_cases_le`.
- **Theorem 1 (Feasibility)**: `caolfFeasible_gray_steps`, `caolfFeasible_implies_swcmFeasible*`,
  `isCaolfOptimal_implies_swcmFeasible*`, `IsCaolfOptimal.isRelativelyGammaCompetitive*`, and
  `isSwcmOptimal_le_isCaolfOptimal*`.
- **Theorem 2 (Stability) and Remarks 1–2**: `scaledLipschitz`, `kappaMax`, scaling invariance
  (`caolfFeasible_const_mul_iff`, `isCaolfOptimal_const_mul_iff`), problem `(T_4)` comparisons
  (`caolfFeasible_t4_implies_tildeT3`, `gamma_tilde_le_gamma_bar`,
  `gamma_tilde_le_kappaMax_mul_gamma_star`), one-sided `(CAoLF)` stability
  (`caolf_stability_sub_le*`, `isCaolfOptimal_stability_sub_le*`), and two-sided `(T_2)`
  stability (`t2_stability_abs_sub_le`, `isT2Optimal_stability_abs_sub_le`).
- **Remark 3 (Tightness) and Figure 2**: 1D tightness example on `ℝ` and `PiLp 2 (Fin 1 → ℝ)`,
  ratio identities, `tightness_gamma_ratio_tendsto`, and `closedBall_inter_collinear`.
- **Joint witnesses**: `witness_joint_theorems` (Theorems 1–2) and `approx_joint_witness`
  (`(APPROX)` across all three constraint regimes).
-/

public section

open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_03023

/-! ### Convexity of `(T_2)` and `(SWCM)` and elementary `(T_2)` bounds -/

section ConvexityAndT2Bounds

/-- Convexity of the joint feasible set `{(γ, x) | T2Feasible K xref v M γ x}` when `K` is
convex. -/
theorem t2Feasible_convex {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (xref : ι → E) (v M : ι → ℝ) :
    Convex ℝ {q : ℝ × E | T2Feasible K xref v M q.1 q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change T2Feasible K xref v M q₁.1 q₁.2 at hq₁
  change T2Feasible K xref v M q₂.1 q₂.2 at hq₂
  change T2Feasible K xref v M (a * q₁.1 + b * q₂.1) (a • q₁.2 + b • q₂.2)
  refine t2Feasible_iff.mpr ⟨hK hq₁.mem hq₂.mem ha hb hab,
    add_nonneg (mul_nonneg ha hq₁.nonneg) (mul_nonneg hb hq₂.nonneg), fun i ↦ ?_⟩
  have hshift : a • q₁.2 + b • q₂.2 - xref i = a • (q₁.2 - xref i) + b • (q₂.2 - xref i) := by
    calc a • q₁.2 + b • q₂.2 - xref i = a • q₁.2 + b • q₂.2 - (a + b) • xref i := by
          rw [hab, one_smul]
      _ = a • (q₁.2 - xref i) + b • (q₂.2 - xref i) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖a • q₁.2 + b • q₂.2 - xref i‖ ≤ a * ‖q₁.2 - xref i‖ + b * ‖q₂.2 - xref i‖ := by
    rw [hshift]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hbound : a * ‖q₁.2 - xref i‖ + b * ‖q₂.2 - xref i‖ ≤ ((a * q₁.1 + b * q₂.1) * v i) / M i :=
    (add_le_add (mul_le_mul_of_nonneg_left (hq₁.norm_sub_le i) ha)
      (mul_le_mul_of_nonneg_left (hq₂.norm_sub_le i) hb)).trans_eq (by ring)
  exact hnorm.trans hbound

/-- Convexity of the joint feasible set `{(γ, x) | SwcmFeasible K f v γ x}` when `K` is convex
and each criterion `f i` is convex on `K`. -/
theorem swcmFeasible_convex {U ι : Type*} [AddCommMonoid U] [Module ℝ U]
    {K : Set U} (hK : Convex ℝ K) {f : ι → U → ℝ} (hf : ∀ i : ι, ConvexOn ℝ K (f i))
    (v : ι → ℝ) :
    Convex ℝ {q : ℝ × U | SwcmFeasible K f v q.1 q.2} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change SwcmFeasible K f v q₁.1 q₁.2 at hq₁
  change SwcmFeasible K f v q₂.1 q₂.2 at hq₂
  change SwcmFeasible K f v (a * q₁.1 + b * q₂.1) (a • q₁.2 + b • q₂.2)
  refine swcmFeasible_iff.mpr ⟨hK hq₁.mem hq₂.mem ha hb hab,
    add_nonneg (mul_nonneg ha hq₁.nonneg) (mul_nonneg hb hq₂.nonneg), fun i ↦ ?_⟩
  have hconv : f i (a • q₁.2 + b • q₂.2) ≤ a * f i q₁.2 + b * f i q₂.2 :=
    (hf i).2 hq₁.mem hq₂.mem ha hb hab
  have hle : a * f i q₁.2 + b * f i q₂.2 ≤ a * ((1 + q₁.1) * v i) + b * ((1 + q₂.1) * v i) :=
    add_le_add (mul_le_mul_of_nonneg_left (hq₁.le_mul i) ha)
      (mul_le_mul_of_nonneg_left (hq₂.le_mul i) hb)
  have heq :
      a * ((1 + q₁.1) * v i) + b * ((1 + q₂.1) * v i) = (1 + (a * q₁.1 + b * q₂.1)) * v i := by
    calc a * ((1 + q₁.1) * v i) + b * ((1 + q₂.1) * v i) =
          (a + b + (a * q₁.1 + b * q₂.1)) * v i := by ring
      _ = (1 + (a * q₁.1 + b * q₂.1)) * v i := by rw [hab]
  exact hconv.trans (hle.trans_eq heq)

/-- Coordinatewise absolute error bound `|v i - f i x| ≤ γ * v i` for `(T_2)`-feasible points. -/
theorem t2Feasible_abs_sub_le {E ι : Type*} [NormedAddCommGroup E]
    {K : Set E} {f : ι → E → ℝ} {xref : ι → E} {v M : ι → ℝ}
    (href : ∀ i : ι, xref i ∈ K) (hM : ∀ i : ι, 0 < M i)
    (hlip : ∀ i : ι, LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι, v i = f i (xref i)) {γ : ℝ} {x : E}
    (h : T2Feasible K xref v M γ x) (i : ι) :
    |v i - f i x| ≤ γ * v i := by
  have h1 : |v i - f i x| ≤ M i * ‖x - xref i‖ := by
    rw [hv i, abs_sub_comm]
    exact (lipschitzOnWith_iff_abs_sub_le (hM i).le).mp (hlip i) x h.mem (xref i) (href i)
  have h2 : M i * ‖x - xref i‖ ≤ M i * ((γ * v i) / M i) :=
    mul_le_mul_of_nonneg_left (h.norm_sub_le i) (hM i).le
  exact h1.trans (h2.trans_eq (mul_div_cancel₀ _ (hM i).ne'))

/-- Non-strict two-case inequality breakdown from `(T_2)` feasibility: either
`v i ≤ f i x ≤ (1 + γ) * v i` or `f i x ≤ v i ≤ (1 + γ) * v i`. -/
theorem t2Feasible_cases_le {E ι : Type*} [NormedAddCommGroup E]
    {K : Set E} {f : ι → E → ℝ} {xref : ι → E} {v M : ι → ℝ}
    (href : ∀ i : ι, xref i ∈ K) (hM : ∀ i : ι, 0 < M i)
    (hlip : ∀ i : ι, LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι, v i = f i (xref i)) {γ : ℝ} {x : E}
    (h : T2Feasible K xref v M γ x) (i : ι) :
    (v i ≤ f i x ∧ f i x ≤ (1 + γ) * v i) ∨ (f i x ≤ v i ∧ v i ≤ (1 + γ) * v i) := by
  have habs := t2Feasible_abs_sub_le href hM hlip hv h i
  by_cases hle : v i ≤ f i x
  · rw [abs_sub_comm] at habs
    have hdiff : f i x - v i ≤ γ * v i := (le_abs_self _).trans habs
    exact Or.inl ⟨hle, by linarith⟩
  · have hnn : 0 ≤ γ * v i := (abs_nonneg _).trans habs
    exact Or.inr ⟨le_of_not_ge hle, by linarith⟩

end ConvexityAndT2Bounds

/-! ### Theorem 1: Feasibility of `(CAoLF)` for `(SWCM)` -/

section Theorem1Feasibility

private theorem box_hybrid_mem {ι : Type*} {p : ℝ≥0∞} {T : ι → Set ℝ}
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    (hK : K = {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j : ι, x.ofLp j ∈ T j})
    {dir : ι → CoordMonotonicity} {xref x : PiLp p (fun _ : ι ↦ ℝ)}
    (hxref : xref ∈ K) (hx : x ∈ K) (z : ι → ℝ)
    (hz : ∀ j : ι, z j = xref.ofLp j ∨ z j = projGray dir xref.ofLp x.ofLp j) :
    WithLp.toLp p z ∈ K := by
  subst hK
  intro j
  change z j ∈ T j
  rcases hz j with hzj | hzj
  · rw [hzj]; exact hxref j
  · rw [hzj]
    rcases projGray_apply_eq_or dir xref.ofLp x.ofLp j with hproj | hproj
    · rw [hproj]; exact hxref j
    · rw [hproj]; exact hx j

variable {ι ι' : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Stepwise verification of the proof of Theorem 1 (Feasibility) for each coordinate `i`. -/
theorem caolfFeasible_gray_steps {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {S : ι' → Set (PiLp p (fun _ : ι ↦ ℝ))} {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {dir : ι' → ι → CoordMonotonicity} {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) (S i) (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v M γ x) (i : ι') :
    let y : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p (projGray (dir i) (xref i).ofLp x.ofLp)
    InGrayRegion (dir i) (xref i).ofLp y.ofLp ∧ f i y ≤ f i (xref i) ∧
      ‖x - y‖ = ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ ∧
      ‖x - y‖ ≤ (γ * v i) / M i ∧ f i x - f i y ≤ γ * v i ∧
      f i x - f i (xref i) ≤ γ * v i := by
  intro y
  have hyIn := projGray_mem_grayRegion (dir i) (xref i).ofLp x.ofLp
  have hyS : y ∈ S i := hmem i x h.mem _ fun _ ↦ Or.inr rfl
  have hfy : f i y ≤ f i (xref i) :=
    apply_projGray_le_of_hasCoordMonotonicityPiLp (hmono i) (hmem i x h.mem)
  have hsub : x - y = WithLp.toLp p (clipSigned (dir i) x.ofLp (xref i).ofLp) := by
    change WithLp.toLp p (x.ofLp - projGray (dir i) (xref i).ofLp x.ofLp) = _
    rw [sub_projGray_eq_clipSigned]
  have hnorm_eq : ‖x - y‖ = ‖WithLp.toLp p (clipLiteral (dir i) x.ofLp (xref i).ofLp)‖ := by
    rw [hsub, norm_toLp_clipSigned_eq_clipLiteral]
  have hnorm_le : ‖x - y‖ ≤ (γ * v i) / M i := hnorm_eq.trans_le (h.norm_clipLiteral_le i)
  have hdiff : f i x - f i y ≤ γ * v i := by
    have h2 : |f i x - f i y| ≤ M i * ‖x - y‖ :=
      (lipschitzOnWith_iff_abs_sub_le (hM i).le).mp (hlip i) x (hxS i h.mem) y hyS
    have h3 : M i * ‖x - y‖ ≤ M i * ((γ * v i) / M i) :=
      mul_le_mul_of_nonneg_left hnorm_le (hM i).le
    exact (le_abs_self _).trans (h2.trans (h3.trans_eq (mul_div_cancel₀ _ (hM i).ne')))
  exact ⟨hyIn, hfy, hnorm_eq, hnorm_le, hdiff, by linarith⟩

/-- Theorem 1 (Feasibility): every `(CAoLF)`-feasible pair `(γ, x)` is `(SWCM)`-feasible on `K`
under coordinatewise monotonicity and Lipschitz regularity on hybrid-closed domains `S i ⊇ K`. -/
theorem caolfFeasible_implies_swcmFeasible {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {S : ι' → Set (PiLp p (fun _ : ι ↦ ℝ))} {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {dir : ι' → ι → CoordMonotonicity} {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) (S i) (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    (hv : ∀ i : ι', v i = f i (xref i)) {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v M γ x) :
    SwcmFeasible K f v γ x := by
  refine swcmFeasible_iff.mpr ⟨h.mem, h.nonneg, fun i ↦ ?_⟩
  have hstep := (caolfFeasible_gray_steps hxS hmem hmono hM hlip h i).2.2.2.2.2
  linarith [hv i]

/-- Global-domain specialization of `caolfFeasible_implies_swcmFeasible` (`S i = Set.univ`). -/
theorem caolfFeasible_implies_swcmFeasible_univ {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) Set.univ (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) Set.univ)
    (hv : ∀ i : ι', v i = f i (xref i)) {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v M γ x) :
    SwcmFeasible K f v γ x :=
  caolfFeasible_implies_swcmFeasible (S := fun _ ↦ Set.univ) (fun _ ↦ Set.subset_univ _)
    (fun _ _ _ _ _ ↦ Set.mem_univ _) hmono hM hlip hv h

/-- Box-domain specialization of `caolfFeasible_implies_swcmFeasible` (`K = {x | ∀ j, ...}`). -/
theorem caolfFeasible_implies_swcmFeasible_box {T : ι → Set ℝ}
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    (hK : K = {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j : ι, x.ofLp j ∈ T j})
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (href : ∀ i : ι', xref i ∈ K)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) K (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι', v i = f i (xref i)) {γ : ℝ} {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v M γ x) :
    SwcmFeasible K f v γ x :=
  caolfFeasible_implies_swcmFeasible (S := fun _ ↦ K) (fun _ ↦ Set.Subset.rfl)
    (fun i _ hx z hz ↦ box_hybrid_mem hK (href i) hx z hz) hmono hM hlip hv h

/-- Every optimal `(CAoLF)` solution is `(SWCM)`-feasible (general domain `S`). -/
theorem isCaolfOptimal_implies_swcmFeasible {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {S : ι' → Set (PiLp p (fun _ : ι ↦ ℝ))} {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {dir : ι' → ι → CoordMonotonicity} {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) (S i) (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    (hv : ∀ i : ι', v i = f i (xref i)) {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) :
    SwcmFeasible K f v γStar xStar :=
  caolfFeasible_implies_swcmFeasible hxS hmem hmono hM hlip hv h.feasible

/-- Global-domain specialization of `isCaolfOptimal_implies_swcmFeasible`. -/
theorem isCaolfOptimal_implies_swcmFeasible_univ {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) Set.univ (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) Set.univ)
    (hv : ∀ i : ι', v i = f i (xref i)) {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) :
    SwcmFeasible K f v γStar xStar :=
  caolfFeasible_implies_swcmFeasible_univ hmono hM hlip hv h.feasible

/-- Box-domain specialization of `isCaolfOptimal_implies_swcmFeasible`. -/
theorem isCaolfOptimal_implies_swcmFeasible_box {T : ι → Set ℝ}
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    (hK : K = {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j : ι, x.ofLp j ∈ T j})
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (href : ∀ i : ι', xref i ∈ K)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) K (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι', v i = f i (xref i)) {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) :
    SwcmFeasible K f v γStar xStar :=
  caolfFeasible_implies_swcmFeasible_box hK href hmono hM hlip hv h.feasible

/-- Every optimal `(CAoLF)` solution is relatively `γStar`-competitive at `xref`. -/
theorem IsCaolfOptimal.isRelativelyGammaCompetitive {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {S : ι' → Set (PiLp p (fun _ : ι ↦ ℝ))} {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {dir : ι' → ι → CoordMonotonicity} {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) (S i) (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    (hv : ∀ i : ι', v i = f i (xref i)) {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) :
    IsRelativelyGammaCompetitive K f xref γStar xStar :=
  ((swcmFeasible_iff_isRelativelyGammaCompetitive hv).mp
    (isCaolfOptimal_implies_swcmFeasible hxS hmem hmono hM hlip hv h)).2

/-- Global-domain specialization of `IsCaolfOptimal.isRelativelyGammaCompetitive`. -/
theorem IsCaolfOptimal.isRelativelyGammaCompetitive_univ {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) Set.univ (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) Set.univ)
    (hv : ∀ i : ι', v i = f i (xref i)) {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) :
    IsRelativelyGammaCompetitive K f xref γStar xStar :=
  ((swcmFeasible_iff_isRelativelyGammaCompetitive hv).mp
    (isCaolfOptimal_implies_swcmFeasible_univ hmono hM hlip hv h)).2

/-- Box-domain specialization of `IsCaolfOptimal.isRelativelyGammaCompetitive`. -/
theorem IsCaolfOptimal.isRelativelyGammaCompetitive_box {T : ι → Set ℝ}
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    (hK : K = {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j : ι, x.ofLp j ∈ T j})
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (href : ∀ i : ι', xref i ∈ K)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) K (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι', v i = f i (xref i)) {γStar : ℝ} {xStar : PiLp p (fun _ : ι ↦ ℝ)}
    (h : IsCaolfOptimal p K dir xref v M γStar xStar) :
    IsRelativelyGammaCompetitive K f xref γStar xStar :=
  ((swcmFeasible_iff_isRelativelyGammaCompetitive hv).mp
    (isCaolfOptimal_implies_swcmFeasible_box hK href hmono hM hlip hv h)).2

/-- The optimal `(SWCM)` value never exceeds the optimal `(CAoLF)` value. -/
theorem isSwcmOptimal_le_isCaolfOptimal {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {S : ι' → Set (PiLp p (fun _ : ι ↦ ℝ))} {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {dir : ι' → ι → CoordMonotonicity} {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) (S i) (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    (hv : ∀ i : ι', v i = f i (xref i)) {γSwcm γCaolf : ℝ}
    {xSwcm xCaolf : PiLp p (fun _ : ι ↦ ℝ)}
    (hSwcm : IsSwcmOptimal K f v γSwcm xSwcm)
    (hCaolf : IsCaolfOptimal p K dir xref v M γCaolf xCaolf) :
    γSwcm ≤ γCaolf :=
  hSwcm.le_gamma (isCaolfOptimal_implies_swcmFeasible hxS hmem hmono hM hlip hv hCaolf)

/-- Global-domain specialization of `isSwcmOptimal_le_isCaolfOptimal`. -/
theorem isSwcmOptimal_le_isCaolfOptimal_univ {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) Set.univ (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) Set.univ)
    (hv : ∀ i : ι', v i = f i (xref i)) {γSwcm γCaolf : ℝ}
    {xSwcm xCaolf : PiLp p (fun _ : ι ↦ ℝ)}
    (hSwcm : IsSwcmOptimal K f v γSwcm xSwcm)
    (hCaolf : IsCaolfOptimal p K dir xref v M γCaolf xCaolf) :
    γSwcm ≤ γCaolf :=
  hSwcm.le_gamma (isCaolfOptimal_implies_swcmFeasible_univ hmono hM hlip hv hCaolf)

/-- Box-domain specialization of `isSwcmOptimal_le_isCaolfOptimal`. -/
theorem isSwcmOptimal_le_isCaolfOptimal_box {T : ι → Set ℝ}
    {K : Set (PiLp p (fun _ : ι ↦ ℝ))}
    (hK : K = {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j : ι, x.ofLp j ∈ T j})
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {dir : ι' → ι → CoordMonotonicity}
    {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}
    (href : ∀ i : ι', xref i ∈ K)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) K (f i))
    (hM : ∀ i : ι', 0 < M i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι', v i = f i (xref i)) {γSwcm γCaolf : ℝ}
    {xSwcm xCaolf : PiLp p (fun _ : ι ↦ ℝ)}
    (hSwcm : IsSwcmOptimal K f v γSwcm xSwcm)
    (hCaolf : IsCaolfOptimal p K dir xref v M γCaolf xCaolf) :
    γSwcm ≤ γCaolf :=
  hSwcm.le_gamma (isCaolfOptimal_implies_swcmFeasible_box hK href hmono hM hlip hv hCaolf)

end Theorem1Feasibility

/-! ### Theorem 2 (Stability) and Remarks 1–2 -/

section Theorem2Stability

section ScalingDefs

variable {ι' : Type*}

/-- Approximate Lipschitz constants `κ i * M i`. -/
def scaledLipschitz (κ M : ι' → ℝ) (i : ι') : ℝ := κ i * M i

/-- Unapplied definitional equality for `scaledLipschitz`. -/
theorem scaledLipschitz_def (κ M : ι' → ℝ) :
    scaledLipschitz κ M = fun i ↦ κ i * M i := (rfl)

/-- Evaluation rule for `scaledLipschitz`. -/
@[simp, grind =]
theorem scaledLipschitz_apply (κ M : ι' → ℝ) (i : ι') :
    scaledLipschitz κ M i = κ i * M i := (rfl)

variable [Fintype ι'] [Nonempty ι']

/-- Maximum relative Lipschitz estimation factor `κ_max = max_i κ i`. -/
def kappaMax (κ : ι' → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty κ

/-- Definitional equality for `kappaMax`. -/
theorem kappaMax_def (κ : ι' → ℝ) :
    kappaMax κ = Finset.univ.sup' Finset.univ_nonempty κ := (rfl)

/-- Every coordinate factor `κ i` is bounded above by `kappaMax κ`. -/
theorem le_kappaMax (κ : ι' → ℝ) (i : ι') : κ i ≤ kappaMax κ :=
  Finset.le_sup' κ (Finset.mem_univ i)

/-- Upper-bound characterization of `kappaMax κ`. -/
theorem kappaMax_le_iff {κ : ι' → ℝ} {c : ℝ} : kappaMax κ ≤ c ↔ ∀ i : ι', κ i ≤ c := by
  rw [kappaMax_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const]

/-- Strict positivity of `kappaMax κ` when every `κ i` is positive. -/
theorem kappaMax_pos {κ : ι' → ℝ} (hκ : ∀ i : ι', 0 < κ i) : 0 < kappaMax κ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι'›
  exact (hκ i₀).trans_le (le_kappaMax κ i₀)

end ScalingDefs

section CaolfScalingAndStability

variable {ι ι' : Type*} [Fintype ι] {p : ℝ≥0∞}
  {K : Set (PiLp p (fun _ : ι ↦ ℝ))} {dir : ι' → ι → CoordMonotonicity}
  {xref : ι' → PiLp p (fun _ : ι ↦ ℝ)} {v M : ι' → ℝ}

/-- Remark 1 (uniform scaling invariance of feasibility): multiplying all Lipschitz constants by
`κ₀ > 0` scales `γ ↦ κ₀ * γ` and preserves `x`. -/
theorem caolfFeasible_const_mul_iff {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {γ : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)} :
    CaolfFeasible p K dir xref v (fun i ↦ κ₀ * M i) (κ₀ * γ) x ↔
      CaolfFeasible p K dir xref v M γ x := by
  simp only [caolfFeasible_iff]
  have hγ : 0 ≤ κ₀ * γ ↔ 0 ≤ γ := mul_nonneg_iff_of_pos_left hκ₀
  have hbound : ∀ i : ι', ((κ₀ * γ) * v i) / (κ₀ * M i) = (γ * v i) / M i := fun i ↦ by
    calc ((κ₀ * γ) * v i) / (κ₀ * M i) = (κ₀ * (γ * v i)) / (κ₀ * M i) := by ring
      _ = (γ * v i) / M i := mul_div_mul_left _ _ hκ₀.ne'
  simp only [hγ, hbound]

/-- Division form of `caolfFeasible_const_mul_iff`. -/
theorem caolfFeasible_const_mul_div_iff {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {γ : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)} :
    CaolfFeasible p K dir xref v (fun i ↦ κ₀ * M i) γ x ↔
      CaolfFeasible p K dir xref v M (γ / κ₀) x := by
  simpa only [mul_div_cancel₀ γ hκ₀.ne'] using caolfFeasible_const_mul_iff (K := K) (dir := dir)
    (xref := xref) (v := v) (M := M) hκ₀ (γ := γ / κ₀) (x := x)

/-- Remark 1 (uniform scaling invariance of optimality): multiplying all Lipschitz constants by
`κ₀ > 0` scales `γStar ↦ κ₀ * γStar` and preserves `xStar`. -/
theorem isCaolfOptimal_const_mul_iff {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {γStar : ℝ}
    {xStar : PiLp p (fun _ : ι ↦ ℝ)} :
    IsCaolfOptimal p K dir xref v (fun i ↦ κ₀ * M i) (κ₀ * γStar) xStar ↔
      IsCaolfOptimal p K dir xref v M γStar xStar := by
  simp only [isCaolfOptimal_iff, caolfFeasible_const_mul_iff hκ₀]
  refine and_congr_right fun _ ↦ ⟨fun h x γ hx ↦ ?_, fun h x γ hx ↦ ?_⟩
  · exact (mul_le_mul_iff_right₀ hκ₀).mp (h x (κ₀ * γ) ((caolfFeasible_const_mul_iff hκ₀).mpr hx))
  · rw [mul_comm κ₀ γStar]
    exact (le_div_iff₀ hκ₀).mp (h x (γ / κ₀) ((caolfFeasible_const_mul_div_iff hκ₀).mp hx))

section WithFintypeCriteria

variable [Fintype ι'] [Nonempty ι']

/-- Feasibility monotonicity between problems `(T_4)` and `(\widetilde{T_3})`. -/
theorem caolfFeasible_t4_implies_tildeT3 {κ : ι' → ℝ} (hκ : ∀ i : ι', 0 < κ i)
    (hM : ∀ i : ι', 0 < M i) (hv0 : ∀ i : ι', 0 ≤ v i) {γ : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)}
    (h : CaolfFeasible p K dir xref v (fun i ↦ kappaMax κ * M i) γ x) :
    CaolfFeasible p K dir xref v (scaledLipschitz κ M) γ x := by
  refine caolfFeasible_iff.mpr ⟨h.mem, h.nonneg, fun i ↦ (h.norm_clipLiteral_le i).trans ?_⟩
  rw [scaledLipschitz_apply]
  exact div_le_div_of_nonneg_left (mul_nonneg h.nonneg (hv0 i))
    (mul_pos (hκ i) (hM i)) (mul_le_mul_of_nonneg_right (le_kappaMax κ i) (hM i).le)

/-- Identity `γBar = kappaMax κ * γStar` relating optimal values of `(T_4)` and `(CAoLF)`. -/
theorem gamma_bar_eq_kappaMax_mul_gamma_star {κ : ι' → ℝ} (hκ : ∀ i : ι', 0 < κ i)
    {γStar γBar : ℝ} {xStar xBar : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : IsCaolfOptimal p K dir xref v M γStar xStar)
    (hBar : IsCaolfOptimal p K dir xref v (fun i ↦ kappaMax κ * M i) γBar xBar) :
    γBar = kappaMax κ * γStar :=
  hBar.gamma_unique ((isCaolfOptimal_const_mul_iff (kappaMax_pos hκ)).mpr hStar)

/-- Optimal value comparison `γTilde ≤ γBar` between `(\widetilde{T_3})` and `(T_4)`. -/
theorem gamma_tilde_le_gamma_bar {κ : ι' → ℝ} (hκ : ∀ i : ι', 0 < κ i)
    (hM : ∀ i : ι', 0 < M i) (hv0 : ∀ i : ι', 0 ≤ v i) {γTilde γBar : ℝ}
    {xTilde xBar : PiLp p (fun _ : ι ↦ ℝ)}
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde)
    (hBar : IsCaolfOptimal p K dir xref v (fun i ↦ kappaMax κ * M i) γBar xBar) :
    γTilde ≤ γBar :=
  hTilde.le_gamma (caolfFeasible_t4_implies_tildeT3 hκ hM hv0 hBar.feasible)

/-- Optimal value comparison `γTilde ≤ kappaMax κ * γStar` from any `(CAoLF)`-feasible pair. -/
theorem gamma_tilde_le_kappaMax_mul_gamma_of_feasible {κ : ι' → ℝ} (hκ : ∀ i : ι', 0 < κ i)
    (hM : ∀ i : ι', 0 < M i) (hv0 : ∀ i : ι', 0 ≤ v i) {γStar γTilde : ℝ}
    {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : CaolfFeasible p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    γTilde ≤ kappaMax κ * γStar :=
  hTilde.le_gamma (caolfFeasible_t4_implies_tildeT3 hκ hM hv0
    ((caolfFeasible_const_mul_iff (kappaMax_pos hκ)).mpr hStar))

/-- Optimal value comparison `γTilde ≤ kappaMax κ * γStar` between `(\widetilde{T_3})` and
`(CAoLF)`. -/
theorem gamma_tilde_le_kappaMax_mul_gamma_star {κ : ι' → ℝ} (hκ : ∀ i : ι', 0 < κ i)
    (hM : ∀ i : ι', 0 < M i) (hv0 : ∀ i : ι', 0 ≤ v i) {γStar γTilde : ℝ}
    {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : IsCaolfOptimal p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    γTilde ≤ kappaMax κ * γStar :=
  gamma_tilde_le_kappaMax_mul_gamma_of_feasible hκ hM hv0 hStar.feasible hTilde

/-- Theorem 2 (repaired one-sided stability bound for `(CAoLF)`): an optimal solution `xTilde` of
`(\widetilde{T_3})` satisfies `f i xTilde - f i (xref i) ≤ (kappaMax κ / κ i) * γStar * v i`. -/
theorem caolf_stability_sub_le [Fact (1 ≤ p)] {S : ι' → Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {κ : ι' → ℝ}
    (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) (S i) (f i))
    (hM : ∀ i : ι', 0 < M i) (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    (hv : ∀ i : ι', v i = f i (xref i)) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : CaolfFeasible p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', f i xTilde - f i (xref i) ≤ (kappaMax κ / κ i) * γStar * v i := by
  intro i
  have hγ := gamma_tilde_le_kappaMax_mul_gamma_of_feasible hκ hM hv0 hStar hTilde
  have hclip :
      ‖WithLp.toLp p (clipLiteral (dir i) xTilde.ofLp (xref i).ofLp)‖ ≤
        ((γTilde / κ i) * v i) / M i := by
    have hnorm := hTilde.feasible.norm_clipLiteral_le i
    rw [scaledLipschitz_apply] at hnorm
    refine hnorm.trans_eq ?_
    have hne : κ i ≠ 0 := (hκ i).ne'
    field_simp [hne]
  have hle := le_one_add_mul_of_norm_clipLiteral_le (hxS i hTilde.mem) (hmem i xTilde hTilde.mem)
    (hmono i) (hM i) (hlip i) (hv i) hclip
  have hsub : f i xTilde - f i (xref i) ≤ (γTilde / κ i) * v i := by linarith [hv i]
  have hstep : (γTilde / κ i) * v i ≤ (kappaMax κ / κ i) * γStar * v i :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ (hκ i).le) (hv0 i)).trans_eq
      (by ring)
  exact hsub.trans hstep

/-- Global-domain specialization of `caolf_stability_sub_le` (`S i = Set.univ`). -/
theorem caolf_stability_sub_le_univ [Fact (1 ≤ p)] {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ}
    {κ : ι' → ℝ} (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) Set.univ (f i))
    (hM : ∀ i : ι', 0 < M i) (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) Set.univ)
    (hv : ∀ i : ι', v i = f i (xref i)) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : CaolfFeasible p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', f i xTilde - f i (xref i) ≤ (kappaMax κ / κ i) * γStar * v i :=
  caolf_stability_sub_le (S := fun _ ↦ Set.univ) (fun _ ↦ Set.subset_univ _)
    (fun _ _ _ _ _ ↦ Set.mem_univ _) hmono hM hκ hlip hv hv0 hStar hTilde

/-- Box-domain specialization of `caolf_stability_sub_le`. -/
theorem caolf_stability_sub_le_box [Fact (1 ≤ p)] {T : ι → Set ℝ}
    (hK : K = {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j : ι, x.ofLp j ∈ T j})
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {κ : ι' → ℝ}
    (href : ∀ i : ι', xref i ∈ K)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) K (f i))
    (hM : ∀ i : ι', 0 < M i) (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι', v i = f i (xref i)) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : CaolfFeasible p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', f i xTilde - f i (xref i) ≤ (kappaMax κ / κ i) * γStar * v i :=
  caolf_stability_sub_le (S := fun _ ↦ K) (fun _ ↦ Set.Subset.rfl)
    (fun i _ hx z hz ↦ box_hybrid_mem hK (href i) hx z hz) hmono hM hκ hlip hv hv0 hStar hTilde

/-- Theorem 2 (repaired one-sided stability bound) for optimal `(CAoLF)` and `(\widetilde{T_3})`
solutions. -/
theorem isCaolfOptimal_stability_sub_le [Fact (1 ≤ p)] {S : ι' → Set (PiLp p (fun _ : ι ↦ ℝ))}
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {κ : ι' → ℝ}
    (hxS : ∀ i : ι', K ⊆ S i)
    (hmem : ∀ i : ι', ∀ x ∈ K, ∀ z : ι → ℝ,
      (∀ j : ι, z j = (xref i).ofLp j ∨ z j = projGray (dir i) (xref i).ofLp x.ofLp j) →
      WithLp.toLp p z ∈ S i)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) (S i) (f i))
    (hM : ∀ i : ι', 0 < M i) (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) (S i))
    (hv : ∀ i : ι', v i = f i (xref i)) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : IsCaolfOptimal p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', f i xTilde - f i (xref i) ≤ (kappaMax κ / κ i) * γStar * v i :=
  caolf_stability_sub_le hxS hmem hmono hM hκ hlip hv hv0 hStar.feasible hTilde

/-- Global-domain specialization of `isCaolfOptimal_stability_sub_le`. -/
theorem isCaolfOptimal_stability_sub_le_univ [Fact (1 ≤ p)]
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {κ : ι' → ℝ}
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) Set.univ (f i))
    (hM : ∀ i : ι', 0 < M i) (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) Set.univ)
    (hv : ∀ i : ι', v i = f i (xref i)) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : IsCaolfOptimal p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', f i xTilde - f i (xref i) ≤ (kappaMax κ / κ i) * γStar * v i :=
  caolf_stability_sub_le_univ hmono hM hκ hlip hv hv0 hStar.feasible hTilde

/-- Box-domain specialization of `isCaolfOptimal_stability_sub_le`. -/
theorem isCaolfOptimal_stability_sub_le_box [Fact (1 ≤ p)] {T : ι → Set ℝ}
    (hK : K = {x : PiLp p (fun _ : ι ↦ ℝ) | ∀ j : ι, x.ofLp j ∈ T j})
    {f : ι' → PiLp p (fun _ : ι ↦ ℝ) → ℝ} {κ : ι' → ℝ}
    (href : ∀ i : ι', xref i ∈ K)
    (hmono : ∀ i : ι', HasCoordMonotonicityPiLp p (dir i) K (f i))
    (hM : ∀ i : ι', 0 < M i) (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι', v i = f i (xref i)) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : PiLp p (fun _ : ι ↦ ℝ)}
    (hStar : IsCaolfOptimal p K dir xref v M γStar xStar)
    (hTilde : IsCaolfOptimal p K dir xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', f i xTilde - f i (xref i) ≤ (kappaMax κ / κ i) * γStar * v i :=
  caolf_stability_sub_le_box hK href hmono hM hκ hlip hv hv0 hStar.feasible hTilde

end WithFintypeCriteria

end CaolfScalingAndStability

section T2Stability

variable {E ι' : Type*} [NormedAddCommGroup E] [Fintype ι'] [Nonempty ι']

/-- Two-sided stability bound for unclipped `(T_2)`:
`|f i xTilde - f i (xref i)| ≤ (kappaMax κ / κ i) * γStar * v i`. -/
theorem t2_stability_abs_sub_le {K : Set E} {f : ι' → E → ℝ} {xref : ι' → E} {v M κ : ι' → ℝ}
    (href : ∀ i : ι', xref i ∈ K) (hM : ∀ i : ι', 0 < M i) (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : E}
    (hStar : T2Feasible K xref v M γStar xStar)
    (hTilde : IsT2Optimal K xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', |f i xTilde - f i (xref i)| ≤ (kappaMax κ / κ i) * γStar * v i := by
  intro i
  have hfeas : T2Feasible K xref v (scaledLipschitz κ M) (kappaMax κ * γStar) xStar := by
    refine t2Feasible_iff.mpr
      ⟨hStar.mem, mul_nonneg (kappaMax_pos hκ).le hStar.nonneg, fun j ↦ ?_⟩
    rw [scaledLipschitz_apply]
    have hle1 : (γStar * v j) / M j = ((kappaMax κ * γStar) * v j) / (kappaMax κ * M j) := by
      calc (γStar * v j) / M j = (kappaMax κ * (γStar * v j)) / (kappaMax κ * M j) :=
            (mul_div_mul_left _ _ (kappaMax_pos hκ).ne').symm
        _ = ((kappaMax κ * γStar) * v j) / (kappaMax κ * M j) := by ring
    have hle2 :
        ((kappaMax κ * γStar) * v j) / (kappaMax κ * M j) ≤
          ((kappaMax κ * γStar) * v j) / (κ j * M j) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (kappaMax_pos hκ).le hStar.nonneg) (hv0 j))
        (mul_pos (hκ j) (hM j)) (mul_le_mul_of_nonneg_right (le_kappaMax κ j) (hM j).le)
    exact (hStar.norm_sub_le j).trans (hle1.trans_le hle2)
  have hγ := hTilde.le_gamma hfeas
  have h1 : |f i xTilde - f i (xref i)| ≤ M i * ‖xTilde - xref i‖ :=
    (lipschitzOnWith_iff_abs_sub_le (hM i).le).mp (hlip i) xTilde hTilde.mem (xref i) (href i)
  have h2 : M i * ‖xTilde - xref i‖ ≤ M i * ((γTilde * v i) / (κ i * M i)) :=
    mul_le_mul_of_nonneg_left
      (by simpa only [scaledLipschitz_apply] using hTilde.feasible.norm_sub_le i) (hM i).le
  have h3 : M i * ((γTilde * v i) / (κ i * M i)) = (γTilde / κ i) * v i := by
    have hMi : M i ≠ 0 := (hM i).ne'
    have hκi : κ i ≠ 0 := (hκ i).ne'
    field_simp [hMi, hκi]
  have h4 : (γTilde / κ i) * v i ≤ (kappaMax κ / κ i) * γStar * v i :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ (hκ i).le) (hv0 i)).trans_eq
      (by ring)
  exact h1.trans (h2.trans (h3.trans_le h4))

/-- Two-sided stability bound for optimal `(T_2)` solutions. -/
theorem isT2Optimal_stability_abs_sub_le {K : Set E} {f : ι' → E → ℝ} {xref : ι' → E}
    {v M κ : ι' → ℝ} (href : ∀ i : ι', xref i ∈ K) (hM : ∀ i : ι', 0 < M i)
    (hκ : ∀ i : ι', 0 < κ i)
    (hlip : ∀ i : ι', LipschitzOnWith (Real.toNNReal (M i)) (f i) K) (hv0 : ∀ i : ι', 0 ≤ v i)
    {γStar γTilde : ℝ} {xStar xTilde : E}
    (hStar : IsT2Optimal K xref v M γStar xStar)
    (hTilde : IsT2Optimal K xref v (scaledLipschitz κ M) γTilde xTilde) :
    ∀ i : ι', |f i xTilde - f i (xref i)| ≤ (kappaMax κ / κ i) * γStar * v i :=
  t2_stability_abs_sub_le href hM hκ hlip hv0 hStar.feasible hTilde

end T2Stability

end Theorem2Stability

/-! ### Remark 3 (Tightness Example) and Figure 2 (Tangent Closed Balls) -/

section TightnessAndFigure2

/-- Objective family `f₀(x) = 1 + M₁ |x|` and `f₁(x) = 1 + M₂ |x - 1|` for Remark 3. -/
def tightnessFun (M₁ M₂ : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  match i with
  | 0 => 1 + M₁ * |x|
  | 1 => 1 + M₂ * |x - 1|

/-- Definitional equality for `tightnessFun`. -/
theorem tightnessFun_def (M₁ M₂ : ℝ) (i : Fin 2) :
    tightnessFun M₁ M₂ i = fun x ↦ match i with
      | 0 => 1 + M₁ * |x|
      | 1 => 1 + M₂ * |x - 1| := (rfl)

/-- Evaluation rule for `tightnessFun`. -/
@[simp, grind =]
theorem tightnessFun_apply (M₁ M₂ : ℝ) (i : Fin 2) (x : ℝ) :
    tightnessFun M₁ M₂ i x = match i with
      | 0 => 1 + M₁ * |x|
      | 1 => 1 + M₂ * |x - 1| := (rfl)

/-- Reference points `x₀ = 0, x₁ = 1` for the 1D tightness example. -/
def tightnessXref (i : Fin 2) : ℝ :=
  match i with
  | 0 => 0
  | 1 => 1

/-- Unapplied definitional equality for `tightnessXref`. -/
theorem tightnessXref_def :
    tightnessXref = fun i : Fin 2 ↦ match i with | 0 => (0 : ℝ) | 1 => 1 := (rfl)

/-- Evaluation rule for `tightnessXref`. -/
@[simp, grind =]
theorem tightnessXref_apply (i : Fin 2) :
    tightnessXref i = match i with | 0 => (0 : ℝ) | 1 => 1 := (rfl)

/-- Two-element parameter vector `(M₁, M₂)` for the 1D tightness example. -/
def tightnessLip (M₁ M₂ : ℝ) (i : Fin 2) : ℝ :=
  match i with
  | 0 => M₁
  | 1 => M₂

/-- Unapplied definitional equality for `tightnessLip`. -/
theorem tightnessLip_def (M₁ M₂ : ℝ) :
    tightnessLip M₁ M₂ = fun i : Fin 2 ↦ match i with | 0 => M₁ | 1 => M₂ := (rfl)

/-- Evaluation rule for `tightnessLip`. -/
@[simp, grind =]
theorem tightnessLip_apply (M₁ M₂ : ℝ) (i : Fin 2) :
    tightnessLip M₁ M₂ i = match i with | 0 => M₁ | 1 => M₂ := (rfl)

/-- `PiLp 2 (fun _ : Fin 1 ↦ ℝ)` embedding of `tightnessFun`. -/
def tightnessFunPiLp (M₁ M₂ : ℝ) (i : Fin 2) (x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) : ℝ :=
  tightnessFun M₁ M₂ i (x.ofLp 0)

/-- Unapplied definitional equality for `tightnessFunPiLp`. -/
theorem tightnessFunPiLp_def (M₁ M₂ : ℝ) (i : Fin 2) :
    tightnessFunPiLp M₁ M₂ i = fun x : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦
      tightnessFun M₁ M₂ i (x.ofLp 0) := (rfl)

/-- Evaluation rule for `tightnessFunPiLp`. -/
@[simp, grind =]
theorem tightnessFunPiLp_apply (M₁ M₂ : ℝ) (i : Fin 2)
    (x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) :
    tightnessFunPiLp M₁ M₂ i x = tightnessFun M₁ M₂ i (x.ofLp 0) := (rfl)

/-- `PiLp 2 (fun _ : Fin 1 ↦ ℝ)` embedding of `tightnessXref`. -/
def tightnessXrefPiLp (i : Fin 2) : PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
  WithLp.toLp 2 (fun _ ↦ tightnessXref i)

/-- Unapplied definitional equality for `tightnessXrefPiLp`. -/
theorem tightnessXrefPiLp_def :
    tightnessXrefPiLp = fun i : Fin 2 ↦ WithLp.toLp 2 (fun _ ↦ tightnessXref i) := (rfl)

/-- Evaluation rule for `tightnessXrefPiLp`. -/
@[simp, grind =]
theorem tightnessXrefPiLp_apply (i : Fin 2) :
    tightnessXrefPiLp i = WithLp.toLp 2 (fun _ ↦ tightnessXref i) := (rfl)

/-- Exact optimal parameter `γ*(M₁, M₂) = 1 / (1 / M₁ + 1 / M₂)`. -/
noncomputable def tightnessGamma (M₁ M₂ : ℝ) : ℝ := 1 / (1 / M₁ + 1 / M₂)

/-- Definitional equality for `tightnessGamma`. -/
theorem tightnessGamma_def (M₁ M₂ : ℝ) :
    tightnessGamma M₁ M₂ = 1 / (1 / M₁ + 1 / M₂) := (rfl)

/-- Exact optimal point `x*(M₁, M₂) = M₂ / (M₁ + M₂)` for the 1D tightness example. -/
noncomputable def tightnessPoint (M₁ M₂ : ℝ) : ℝ := M₂ / (M₁ + M₂)

/-- Definitional equality for `tightnessPoint`. -/
theorem tightnessPoint_def (M₁ M₂ : ℝ) :
    tightnessPoint M₁ M₂ = M₂ / (M₁ + M₂) := (rfl)

/-- `PiLp 2 (fun _ : Fin 1 ↦ ℝ)` embedding of `tightnessPoint`. -/
noncomputable def tightnessPointPiLp (M₁ M₂ : ℝ) : PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
  WithLp.toLp 2 (fun _ ↦ tightnessPoint M₁ M₂)

/-- Definitional equality for `tightnessPointPiLp`. -/
theorem tightnessPointPiLp_def (M₁ M₂ : ℝ) :
    tightnessPointPiLp M₁ M₂ = WithLp.toLp 2 (fun _ ↦ tightnessPoint M₁ M₂) := (rfl)

private theorem norm_piLp1_eq_abs (x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) : ‖x‖ = |x.ofLp 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs]
  exact Real.sqrt_sq_eq_abs (x.ofLp 0)

/-- Benchmark values `tightnessFun M₁ M₂ i (tightnessXref i) = 1`. -/
theorem tightnessFun_xref (M₁ M₂ : ℝ) (i : Fin 2) :
    tightnessFun M₁ M₂ i (tightnessXref i) = 1 := by fin_cases i <;> simp

/-- Benchmark values `tightnessFunPiLp M₁ M₂ i (tightnessXrefPiLp i) = 1`. -/
theorem tightnessFunPiLp_xref (M₁ M₂ : ℝ) (i : Fin 2) :
    tightnessFunPiLp M₁ M₂ i (tightnessXrefPiLp i) = 1 := by fin_cases i <;> simp

/-- Global Lipschitz constants for `tightnessFun`. -/
theorem lipschitzOnWith_tightnessFun {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (i : Fin 2) :
    LipschitzOnWith (Real.toNNReal (tightnessLip M₁ M₂ i)) (tightnessFun M₁ M₂ i) Set.univ := by
  fin_cases i
  · refine (lipschitzOnWith_iff_abs_sub_le hM₁).mpr fun x _ y _ ↦ ?_
    simp only [tightnessFun_apply, Real.norm_eq_abs]
    have h1 : |(1 + M₁ * |x|) - (1 + M₁ * |y|)| = M₁ * abs (|x| - |y|) := by
      have heq : (1 + M₁ * |x|) - (1 + M₁ * |y|) = M₁ * (|x| - |y|) := by ring
      rw [heq, abs_mul, abs_of_nonneg hM₁]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hM₁
  · refine (lipschitzOnWith_iff_abs_sub_le hM₂).mpr fun x _ y _ ↦ ?_
    simp only [tightnessFun_apply, Real.norm_eq_abs]
    have h1 : |(1 + M₂ * |x - 1|) - (1 + M₂ * |y - 1|)| = M₂ * abs (|x - 1| - |y - 1|) := by
      have heq : (1 + M₂ * |x - 1|) - (1 + M₂ * |y - 1|) = M₂ * (|x - 1| - |y - 1|) := by ring
      rw [heq, abs_mul, abs_of_nonneg hM₂]
    have h2 : abs (|x - 1| - |y - 1|) ≤ |x - y| := by
      simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 hM₂

/-- Global Lipschitz constants for `tightnessFunPiLp`. -/
theorem lipschitzOnWith_tightnessFunPiLp {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (i : Fin 2) :
    LipschitzOnWith (Real.toNNReal (tightnessLip M₁ M₂ i))
      (tightnessFunPiLp M₁ M₂ i) Set.univ := by
  have hle : 0 ≤ tightnessLip M₁ M₂ i := by fin_cases i <;> simp [hM₁, hM₂]
  refine (lipschitzOnWith_iff_abs_sub_le hle).mpr fun x _ y _ ↦ ?_
  have h1 := (lipschitzOnWith_iff_abs_sub_le hle).mp (lipschitzOnWith_tightnessFun hM₁ hM₂ i)
    (x.ofLp 0) (Set.mem_univ _) (y.ofLp 0) (Set.mem_univ _)
  have hnorm : ‖x.ofLp 0 - y.ofLp 0‖ = ‖x - y‖ := by
    rw [Real.norm_eq_abs, norm_piLp1_eq_abs]; rfl
  simpa only [tightnessFunPiLp_apply] using h1.trans_eq (by rw [hnorm])

/-- Algebraic identity `tightnessGamma M₁ M₂ * (1 / M₁ + 1 / M₂) = 1`. -/
theorem tightnessGamma_mul_sum_inv {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    tightnessGamma M₁ M₂ * (1 / M₁ + 1 / M₂) = 1 :=
  one_div_mul_cancel (add_pos (one_div_pos.mpr hM₁) (one_div_pos.mpr hM₂)).ne'

/-- Exact `(T_2)` optimality of `(tightnessGamma M₁ M₂, tightnessPoint M₁ M₂)` on `ℝ`. -/
theorem isT2Optimal_tightness {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    IsT2Optimal Set.univ tightnessXref (fun _ ↦ 1) (tightnessLip M₁ M₂)
      (tightnessGamma M₁ M₂) (tightnessPoint M₁ M₂) := by
  have hsum : 0 < M₁ + M₂ := add_pos hM₁ hM₂
  have hsinv : 0 < 1 / M₁ + 1 / M₂ := add_pos (one_div_pos.mpr hM₁) (one_div_pos.mpr hM₂)
  have hγnn : 0 ≤ tightnessGamma M₁ M₂ := by rw [tightnessGamma_def]; positivity
  refine isT2Optimal_iff.mpr ⟨t2Feasible_iff.mpr ⟨Set.mem_univ _, hγnn, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · simp only [tightnessXref_apply, tightnessLip_apply, tightnessGamma_def, tightnessPoint_def,
        sub_zero, Real.norm_eq_abs, mul_one, abs_of_nonneg (div_nonneg hM₂.le hsum.le)]
      have h1 : M₁ ≠ 0 := hM₁.ne'; have h2 : M₂ ≠ 0 := hM₂.ne'; have h3 : M₁ + M₂ ≠ 0 := hsum.ne'
      apply le_of_eq; field_simp [h1, h2, h3]; ring
    · simp only [tightnessXref_apply, tightnessLip_apply, tightnessGamma_def, tightnessPoint_def,
        Real.norm_eq_abs, mul_one]
      have hsub : M₂ / (M₁ + M₂) - 1 = -(M₁ / (M₁ + M₂)) := by
        have h3 : M₁ + M₂ ≠ 0 := hsum.ne'; field_simp [h3]; ring
      rw [hsub, abs_neg, abs_of_nonneg (div_nonneg hM₁.le hsum.le)]
      have h1 : M₁ ≠ 0 := hM₁.ne'; have h2 : M₂ ≠ 0 := hM₂.ne'; have h3 : M₁ + M₂ ≠ 0 := hsum.ne'
      apply le_of_eq; field_simp [h1, h2, h3]; ring
  · intro x γ hx
    have hx0 : |x| ≤ γ / M₁ := by
      simpa [tightnessXref_apply, tightnessLip_apply] using hx.norm_sub_le 0
    have hx1 : |x - 1| ≤ γ / M₂ := by
      simpa [tightnessXref_apply, tightnessLip_apply] using hx.norm_sub_le 1
    have htri : (1 : ℝ) ≤ |x| + |x - 1| := by
      have h := abs_add_le x (1 - x)
      rw [abs_sub_comm 1 x] at h
      simpa using h
    have hle : (1 : ℝ) ≤ γ * (1 / M₁ + 1 / M₂) :=
      htri.trans ((add_le_add hx0 hx1).trans_eq (by ring))
    rw [tightnessGamma_def]
    exact (div_le_iff₀ hsinv).mpr hle

/-- Exact `(T_2)` optimality of `(tightnessGamma M₁ M₂, tightnessPointPiLp M₁ M₂)` on
`PiLp 2 (fun _ : Fin 1 ↦ ℝ)`. -/
theorem isT2Optimal_tightness_piLp {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    IsT2Optimal Set.univ tightnessXrefPiLp (fun _ ↦ 1) (tightnessLip M₁ M₂)
      (tightnessGamma M₁ M₂) (tightnessPointPiLp M₁ M₂) := by
  have hreal := isT2Optimal_tightness hM₁ hM₂
  have hnorm : ∀ (x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (i : Fin 2),
      ‖x - tightnessXrefPiLp i‖ = ‖x.ofLp 0 - tightnessXref i‖ := fun x i ↦ by
    rw [norm_piLp1_eq_abs, Real.norm_eq_abs]; rfl
  refine isT2Optimal_iff.mpr ⟨t2Feasible_iff.mpr ⟨Set.mem_univ _, hreal.nonneg, fun i ↦ ?_⟩, ?_⟩
  · rw [hnorm]; exact hreal.feasible.norm_sub_le i
  · intro x γ hx
    refine hreal.le_gamma (t2Feasible_iff.mpr ⟨Set.mem_univ (x.ofLp 0), hx.nonneg, fun i ↦ ?_⟩)
    rw [← hnorm]; exact hx.norm_sub_le i

/-- Exact `(CAoLF)` optimality of `(tightnessGamma M₁ M₂, tightnessPointPiLp M₁ M₂)` on
`PiLp 2 (fun _ : Fin 1 ↦ ℝ)` with `dir = fun _ _ ↦ .none`. -/
theorem isCaolfOptimal_tightness_piLp {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    IsCaolfOptimal 2 Set.univ (fun _ _ ↦ .none) tightnessXrefPiLp (fun _ ↦ 1)
      (tightnessLip M₁ M₂) (tightnessGamma M₁ M₂) (tightnessPointPiLp M₁ M₂) := by
  have ht2 := isT2Optimal_tightness_piLp hM₁ hM₂
  refine isCaolfOptimal_iff.mpr
    ⟨caolfFeasible_none_iff_t2Feasible.mpr ht2.feasible, fun x γ hx ↦ ?_⟩
  exact ht2.le_gamma (caolfFeasible_none_iff_t2Feasible.mp hx)

/-- Exact `(\widetilde{T_3})` optimality for the scaled 1D tightness example with factors
`κ = tightnessLip κ₁ κ₂`, together with `γTilde * (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) = 1`. -/
theorem isCaolfOptimal_tightness_scaled_piLp {M₁ M₂ κ₁ κ₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    IsCaolfOptimal 2 Set.univ (fun _ _ ↦ .none) tightnessXrefPiLp (fun _ ↦ 1)
        (scaledLipschitz (tightnessLip κ₁ κ₂) (tightnessLip M₁ M₂))
        (tightnessGamma (M₁ * κ₁) (M₂ * κ₂)) (tightnessPointPiLp (M₁ * κ₁) (M₂ * κ₂)) ∧
      tightnessGamma (M₁ * κ₁) (M₂ * κ₂) * (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) = 1 := by
  have hscaled : scaledLipschitz (tightnessLip κ₁ κ₂) (tightnessLip M₁ M₂) =
      tightnessLip (M₁ * κ₁) (M₂ * κ₂) := by
    ext i; fin_cases i <;> simp [mul_comm]
  rw [hscaled]
  exact ⟨isCaolfOptimal_tightness_piLp (mul_pos hM₁ hκ₁) (mul_pos hM₂ hκ₂),
    tightnessGamma_mul_sum_inv (mul_pos hM₁ hκ₁) (mul_pos hM₂ hκ₂)⟩

/-- Exact ratio identities for the 1D tightness example (Remark 3). -/
theorem tightness_gamma_ratio_eq {M₁ M₂ κ₁ κ₂ : ℝ} (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0)
    (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) :
    tightnessGamma (M₁ * κ₁) (M₂ * κ₂) / tightnessGamma M₁ M₂ =
        (1 / M₁ + 1 / M₂) / (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) ∧
      (1 / M₁ + 1 / M₂) / (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) =
        (M₂ / M₁ + 1) / (M₂ / (M₁ * κ₁) + 1 / κ₂) := by
  refine ⟨?_, ?_⟩
  · rw [tightnessGamma_def, tightnessGamma_def]
    calc (1 / (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂))) / (1 / (1 / M₁ + 1 / M₂)) =
          (1 / (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂))) * (1 / M₁ + 1 / M₂) := by
          rw [one_div (1 / M₁ + 1 / M₂), div_inv_eq_mul]
      _ = (1 / M₁ + 1 / M₂) / (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) := by
          rw [mul_comm, one_div (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)), ← div_eq_mul_inv]
  have hnum : (1 / M₁ + 1 / M₂) * M₂ = M₂ / M₁ + 1 := by field_simp [hM₁, hM₂]
  have hden : (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) * M₂ = M₂ / (M₁ * κ₁) + 1 / κ₂ := by
    field_simp [hM₁, hM₂, hκ₁, hκ₂]
  calc (1 / M₁ + 1 / M₂) / (1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) =
        ((1 / M₁ + 1 / M₂) * M₂) / ((1 / (M₁ * κ₁) + 1 / (M₂ * κ₂)) * M₂) :=
      (mul_div_mul_right _ _ hM₂).symm
    _ = (M₂ / M₁ + 1) / (M₂ / (M₁ * κ₁) + 1 / κ₂) := by rw [hnum, hden]

/-- Asymptotic tightness limit for Remark 3: when `κ₁ = 1`, `0 < M₁`, `0 < M₂`, `0 < κ₂`, and
`M₂ / M₁ → 0` along a filter `F`, the ratio `γTilde / γStar` converges to `κ₂`. -/
theorem tightness_gamma_ratio_tendsto {α : Type*} {F : Filter α} {M₁ M₂ : α → ℝ} {κ₂ : ℝ}
    (hκ₂ : 0 < κ₂) (hM₁ : ∀ᶠ a in F, 0 < M₁ a) (hM₂ : ∀ᶠ a in F, 0 < M₂ a)
    (hratio : Filter.Tendsto (fun a ↦ M₂ a / M₁ a) F (nhds 0)) :
    Filter.Tendsto
      (fun a ↦ tightnessGamma (M₁ a * 1) (M₂ a * κ₂) / tightnessGamma (M₁ a) (M₂ a))
      F (nhds κ₂) := by
  have hcont : Filter.Tendsto (fun r : ℝ ↦ (r + 1) / (r + 1 / κ₂)) (nhds 0) (nhds κ₂) := by
    have hlim :
        Filter.Tendsto (fun r : ℝ ↦ (r + 1) / (r + 1 / κ₂)) (nhds 0)
          (nhds ((0 + 1) / (0 + 1 / κ₂))) :=
      (continuousAt_id.add continuousAt_const).div
        (continuousAt_id.add continuousAt_const) (by positivity)
    simpa [one_div_one_div] using hlim
  refine (hcont.comp hratio).congr' ?_
  filter_upwards [hM₁, hM₂] with a ha1 ha2
  have heq := tightness_gamma_ratio_eq ha1.ne' ha2.ne' one_ne_zero hκ₂.ne'
  dsimp only [Function.comp_def]
  rw [heq.1, heq.2, mul_one]

/-- Exact Theorem 2 tightness comparison: for `κ₁ = 1 ≤ κ₂`, `(f₀(xTilde) - f₀(x₀)) / γStar`
equals `γTilde / γStar` and converges to `κ₂ = kappaMax ![1, κ₂] / 1`. -/
theorem tightness_obj_ratio_tendsto {α : Type*} {F : Filter α} {M₁ M₂ : α → ℝ} {κ₂ : ℝ}
    (hκ₂ : 1 ≤ κ₂) (hM₁ : ∀ᶠ a in F, 0 < M₁ a) (hM₂ : ∀ᶠ a in F, 0 < M₂ a)
    (hratio : Filter.Tendsto (fun a ↦ M₂ a / M₁ a) F (nhds 0)) :
    (∀ᶠ a in F,
      (tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessPointPiLp (M₁ a * 1) (M₂ a * κ₂)) -
        tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessXrefPiLp 0)) /
        tightnessGamma (M₁ a) (M₂ a) =
      tightnessGamma (M₁ a * 1) (M₂ a * κ₂) / tightnessGamma (M₁ a) (M₂ a)) ∧
    Filter.Tendsto
      (fun a ↦
        (tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessPointPiLp (M₁ a * 1) (M₂ a * κ₂)) -
          tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessXrefPiLp 0)) /
          tightnessGamma (M₁ a) (M₂ a))
      F (nhds (kappaMax (tightnessLip 1 κ₂) / tightnessLip 1 κ₂ 0)) := by
  have hκ₂pos : 0 < κ₂ := lt_of_lt_of_le one_pos hκ₂
  have hfeq :
      ∀ᶠ a in F,
        (tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessPointPiLp (M₁ a * 1) (M₂ a * κ₂)) -
          tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessXrefPiLp 0)) /
          tightnessGamma (M₁ a) (M₂ a) =
        tightnessGamma (M₁ a * 1) (M₂ a * κ₂) / tightnessGamma (M₁ a) (M₂ a) := by
    filter_upwards [hM₁, hM₂] with a ha1 ha2
    have hxnn : 0 ≤ (M₂ a * κ₂) / (M₁ a * 1 + M₂ a * κ₂) := by positivity
    have hnum :
        tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessPointPiLp (M₁ a * 1) (M₂ a * κ₂)) -
          tightnessFunPiLp (M₁ a) (M₂ a) 0 (tightnessXrefPiLp 0) =
        tightnessGamma (M₁ a * 1) (M₂ a * κ₂) := by
      rw [tightnessFunPiLp_apply, tightnessPointPiLp_def, tightnessFun_apply,
        tightnessFunPiLp_apply, tightnessXrefPiLp_apply, tightnessFun_apply, tightnessXref_apply,
        tightnessPoint_def, tightnessGamma_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp, abs_zero,
        mul_zero, add_zero, abs_of_nonneg hxnn]
      have h1 : M₁ a ≠ 0 := ha1.ne'; have h2 : M₂ a ≠ 0 := ha2.ne'
      have h3 : κ₂ ≠ 0 := hκ₂pos.ne'; have h4 : M₁ a * 1 + M₂ a * κ₂ ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4]; ring
    rw [hnum]
  refine ⟨hfeq, ?_⟩
  have hkmax : kappaMax (tightnessLip 1 κ₂) / tightnessLip 1 κ₂ 0 = κ₂ := by
    have hle : kappaMax (tightnessLip 1 κ₂) ≤ κ₂ :=
      kappaMax_le_iff.mpr fun i ↦ by fin_cases i <;> simp [hκ₂]
    have hge : κ₂ ≤ kappaMax (tightnessLip 1 κ₂) := by
      simpa using le_kappaMax (tightnessLip 1 κ₂) (1 : Fin 2)
    simp [le_antisymm hle hge]
  rw [hkmax]
  exact (tightness_gamma_ratio_tendsto hκ₂pos hM₁ hM₂ hratio).congr' (hfeq.mono fun _ h ↦ h.symm)

private theorem closedBall_inter_eq_lineMap_of_ne {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : x₁ ≠ x₂) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (htang : r₁ + r₂ = dist x₁ x₂)
    {z : EuclideanSpace ℝ (Fin 2)} (hd1 : dist x₁ z = r₁) (hd2 : dist z x₂ = r₂) :
    z = (r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂ := by
  have hpos : 0 < r₁ + r₂ := htang ▸ dist_pos.mpr hne
  let u : EuclideanSpace ℝ (Fin 2) := z - x₁
  let w : EuclideanSpace ℝ (Fin 2) := x₂ - z
  have hnu : ‖u‖ = r₁ := by simpa [u, dist_eq_norm, norm_sub_rev] using hd1
  have hnw : ‖w‖ = r₂ := by simpa [w, dist_eq_norm, norm_sub_rev] using hd2
  have hnuw : ‖u + w‖ = r₁ + r₂ := by
    have huw : u + w = x₂ - x₁ := by dsimp [u, w]; abel
    rw [huw, ← dist_eq_norm, dist_comm, htang]
  have hinner : ⟪u, w⟫ = r₁ * r₂ := by
    have hsq := norm_add_sq_real u w
    rw [hnu, hnw, hnuw] at hsq
    linarith
  have hzero : ‖r₂ • u - r₁ • w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr₂,
      Real.norm_of_nonneg hr₁, real_inner_smul_left, real_inner_smul_right, hnu, hnw, hinner]
    ring
  have h1 : r₂ • (z - x₁) = r₁ • (x₂ - z) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hcomb : (r₁ + r₂) • z = r₂ • x₁ + r₁ • x₂ := by
    calc (r₁ + r₂) • z = r₁ • z + r₂ • z := add_smul r₁ r₂ z
      _ = r₁ • z + (r₂ • (z - x₁) + r₂ • x₁) := by rw [smul_sub, sub_add_cancel]
      _ = r₁ • z + (r₁ • (x₂ - z) + r₂ • x₁) := by rw [h1]
      _ = (r₁ • z + r₁ • (x₂ - z)) + r₂ • x₁ := by rw [add_assoc]
      _ = r₁ • x₂ + r₂ • x₁ := by rw [← smul_add, add_sub_cancel]
      _ = r₂ • x₁ + r₁ • x₂ := add_comm _ _
  have hinv : z = (r₁ + r₂)⁻¹ • (r₂ • x₁ + r₁ • x₂) := by
    rw [← hcomb, inv_smul_smul₀ hpos.ne']
  rw [hinv, smul_add, smul_smul, smul_smul]
  simp only [div_eq_inv_mul]

/-- Figure 2 (`fig:theorem_example`): every point `z` in the intersection of two tangent closed
balls `closedBall x₁ r₁ ∩ closedBall x₂ r₂` (`r₁ + r₂ = dist x₁ x₂`) in `EuclideanSpace ℝ (Fin 2)`
is collinear with `x₁` and `x₂`, lies on `segment ℝ x₁ x₂`, and realizes `dist x₁ z = r₁` and
`dist z x₂ = r₂`. -/
theorem closedBall_inter_collinear {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (htang : r₁ + r₂ = dist x₁ x₂) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.closedBall x₁ r₁ ∩ Metric.closedBall x₂ r₂) :
    Collinear ℝ ({x₁, x₂, z} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      z ∈ segment ℝ x₁ x₂ ∧ dist x₁ z = r₁ ∧ dist z x₂ = r₂ := by
  have hd1 : dist x₁ z ≤ r₁ := by simpa only [dist_comm] using Metric.mem_closedBall.mp hz.1
  have hd2 : dist z x₂ ≤ r₂ := Metric.mem_closedBall.mp hz.2
  have htri : dist x₁ x₂ ≤ dist x₁ z + dist z x₂ := dist_triangle x₁ z x₂
  have hd1_eq : dist x₁ z = r₁ := by linarith
  have hd2_eq : dist z x₂ = r₂ := by linarith
  have hr₁ : 0 ≤ r₁ := hd1_eq ▸ dist_nonneg
  have hr₂ : 0 ≤ r₂ := hd2_eq ▸ dist_nonneg
  have hseg : z ∈ segment ℝ x₁ x₂ := by
    by_cases hne : x₁ = x₂
    · have hdist : dist x₁ x₂ = 0 := by rw [hne, dist_self]
      have h0 : dist x₁ z = 0 := by
        linarith [dist_nonneg (x := x₁) (y := z), dist_nonneg (x := z) (y := x₂)]
      have hz1 : z = x₁ := (dist_eq_zero.mp h0).symm
      rw [hz1, hne]
      exact left_mem_segment ℝ x₂ x₂
    · have hpos : 0 < r₁ + r₂ := htang ▸ dist_pos.mpr hne
      refine ⟨r₂ / (r₁ + r₂), r₁ / (r₁ + r₂), div_nonneg hr₂ hpos.le, div_nonneg hr₁ hpos.le,
        by field_simp [hpos.ne']; ring, ?_⟩
      exact (closedBall_inter_eq_lineMap_of_ne hne hr₁ hr₂ htang hd1_eq hd2_eq).symm
  have hcol : Collinear ℝ ({x₁, x₂, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hseg' := hseg
    rw [segment_eq_image_lineMap] at hseg'
    obtain ⟨t, _, rfl⟩ := hseg'
    have hcol' := collinear_insert_of_mem_affineSpan_pair
      (AffineMap.lineMap_mem_affineSpan_pair t x₁ x₂)
    have hset : ({x₁, x₂, AffineMap.lineMap x₁ x₂ t} : Set (EuclideanSpace ℝ (Fin 2))) =
        {AffineMap.lineMap x₁ x₂ t, x₁, x₂} := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  exact ⟨hcol, hseg, hd1_eq, hd2_eq⟩

/-- Figure 2 (`fig:theorem_example`) uniqueness: when `x₁ ≠ x₂`, `0 ≤ r₁`, `0 ≤ r₂`, and
`r₁ + r₂ = dist x₁ x₂`, the intersection of the two closed balls in `EuclideanSpace ℝ (Fin 2)` is
the singleton `{(r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂}`. -/
theorem closedBall_inter_eq_singleton_of_ne {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hne : x₁ ≠ x₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (htang : r₁ + r₂ = dist x₁ x₂) :
    Metric.closedBall x₁ r₁ ∩ Metric.closedBall x₂ r₂ =
      {(r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂} := by
  have hpos : 0 < r₁ + r₂ := htang ▸ dist_pos.mpr hne
  have hneSum : r₁ + r₂ ≠ 0 := hpos.ne'
  let z₀ : EuclideanSpace ℝ (Fin 2) := (r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨_, _, hd1, hd2⟩ := closedBall_inter_collinear htang hz
    exact closedBall_inter_eq_lineMap_of_ne hne hr₁ hr₂ htang hd1 hd2
  · rintro rfl
    have hsum1 : r₂ / (r₁ + r₂) + r₁ / (r₁ + r₂) = 1 := by field_simp [hneSum]; ring
    have hz1 : z₀ - x₁ = (r₁ / (r₁ + r₂)) • (x₂ - x₁) := by
      dsimp [z₀]
      calc (r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂ - x₁ =
            (r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂ -
              (r₂ / (r₁ + r₂) + r₁ / (r₁ + r₂)) • x₁ := by rw [hsum1, one_smul]
        _ = (r₁ / (r₁ + r₂)) • (x₂ - x₁) := by rw [add_smul, smul_sub]; abel
    have hz2 : z₀ - x₂ = (r₂ / (r₁ + r₂)) • (x₁ - x₂) := by
      dsimp [z₀]
      calc (r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂ - x₂ =
            (r₂ / (r₁ + r₂)) • x₁ + (r₁ / (r₁ + r₂)) • x₂ -
              (r₂ / (r₁ + r₂) + r₁ / (r₁ + r₂)) • x₂ := by rw [hsum1, one_smul]
        _ = (r₂ / (r₁ + r₂)) • (x₁ - x₂) := by rw [add_smul, smul_sub]; abel
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
    · rw [dist_eq_norm, hz1, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hpos.le),
        ← dist_eq_norm, dist_comm, ← htang, div_mul_cancel₀ _ hneSum]
    · rw [dist_eq_norm, hz2, norm_smul, Real.norm_of_nonneg (div_nonneg hr₂ hpos.le),
        ← dist_eq_norm, ← htang, div_mul_cancel₀ _ hneSum]

/-- Simultaneous collinearity of both exact (`z₁`) and perturbed (`z₂`) tangent intersection
points with `x₁` and `x₂` in Figure 2 (`fig:theorem_example`). -/
theorem closedBall_inter_pair_collinear {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ r₁' r₂' : ℝ}
    (htang₁ : r₁ + r₂ = dist x₁ x₂) (htang₂ : r₁' + r₂' = dist x₁ x₂)
    {z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (hz₁ : z₁ ∈ Metric.closedBall x₁ r₁ ∩ Metric.closedBall x₂ r₂)
    (hz₂ : z₂ ∈ Metric.closedBall x₁ r₁' ∩ Metric.closedBall x₂ r₂') :
    Collinear ℝ ({x₁, x₂, z₁, z₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hseg₁ := (closedBall_inter_collinear htang₁ hz₁).2.1
  have hseg₂ := (closedBall_inter_collinear htang₂ hz₂).2.1
  rw [segment_eq_image_lineMap] at hseg₁ hseg₂
  obtain ⟨t₁, _, rfl⟩ := hseg₁
  obtain ⟨t₂, _, rfl⟩ := hseg₂
  have hcol := collinear_insert_insert_of_mem_affineSpan_pair
    (AffineMap.lineMap_mem_affineSpan_pair t₁ x₁ x₂)
    (AffineMap.lineMap_mem_affineSpan_pair t₂ x₁ x₂)
  have hset : ({x₁, x₂, AffineMap.lineMap x₁ x₂ t₁, AffineMap.lineMap x₁ x₂ t₂} :
      Set (EuclideanSpace ℝ (Fin 2))) =
      {AffineMap.lineMap x₁ x₂ t₁, AffineMap.lineMap x₁ x₂ t₂, x₁, x₂} := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hset]

end TightnessAndFigure2

/-! ### Joint non-vacuity witness for Theorems 1 and 2 -/

section JointWitness

/-- Compact box `[0, 1] × [0, 1]` in `PiLp 2 (Fin 2 → ℝ)` for the joint witness. -/
def witnessK : Set (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
  {x | ∀ j : Fin 2, x.ofLp j ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `witnessK`. -/
theorem witnessK_def :
    witnessK =
      {x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) | ∀ j : Fin 2, x.ofLp j ∈ Set.Icc (0 : ℝ) 1} :=
  (rfl)

/-- Monotonicity directions for the joint witness. -/
def witnessDir (i j : Fin 2) : CoordMonotonicity :=
  match i, j with
  | 0, 0 => .decreasing
  | 0, 1 => .increasing
  | 1, 0 => .increasing
  | 1, 1 => .increasing

/-- Unapplied definitional equality for `witnessDir`. -/
theorem witnessDir_def :
    witnessDir = fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => .decreasing
      | 0, 1 => .increasing
      | 1, 0 => .increasing
      | 1, 1 => .increasing := (rfl)

/-- Reference points `(1, 0)` and `(0, 0)` for the joint witness. -/
def witnessXref (i : Fin 2) : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  match i with
  | 0 => WithLp.toLp 2 (fun j ↦ match j with | 0 => 1 | 1 => 0)
  | 1 => WithLp.toLp 2 (fun _ ↦ 0)

/-- Unapplied definitional equality for `witnessXref`. -/
theorem witnessXref_def :
    witnessXref = fun i : Fin 2 ↦
      match i with
      | 0 => WithLp.toLp 2 (fun j ↦ match j with | 0 => 1 | 1 => 0)
      | 1 => WithLp.toLp 2 (fun _ ↦ 0) := (rfl)

/-- Objective functions `f₀(x) = 2 - x₀ + x₁` and `f₁(x) = 1 + 2 x₀ + x₁`. -/
def witnessF (i : Fin 2) (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : ℝ :=
  match i with
  | 0 => 2 - x.ofLp 0 + x.ofLp 1
  | 1 => 1 + 2 * x.ofLp 0 + x.ofLp 1

/-- Unapplied definitional equality for `witnessF`. -/
theorem witnessF_def :
    witnessF = fun (i : Fin 2) (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ↦
      match i with
      | 0 => 2 - x.ofLp 0 + x.ofLp 1
      | 1 => 1 + 2 * x.ofLp 0 + x.ofLp 1 := (rfl)

/-- True Lipschitz constants `(2, 3)` for `witnessF`. -/
def witnessM (i : Fin 2) : ℝ := match i with | 0 => 2 | 1 => 3

/-- Unapplied definitional equality for `witnessM`. -/
theorem witnessM_def :
    witnessM = fun i : Fin 2 ↦ match i with | 0 => (2 : ℝ) | 1 => 3 := (rfl)

/-- Perturbation factors `(1, 2)` (`κ₀ ≠ κ₁`) for the joint witness. -/
def witnessKappa (i : Fin 2) : ℝ := match i with | 0 => 1 | 1 => 2

/-- Unapplied definitional equality for `witnessKappa`. -/
theorem witnessKappa_def :
    witnessKappa = fun i : Fin 2 ↦ match i with | 0 => (1 : ℝ) | 1 => 2 := (rfl)

/-- Exact `(CAoLF)` optimal point `(2/5, 0)`. -/
noncomputable def witnessXStar : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => (2 : ℝ) / 5 | 1 => 0)

/-- Definitional equality for `witnessXStar`. -/
theorem witnessXStar_def :
    witnessXStar = WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => (2 : ℝ) / 5 | 1 => 0) :=
  (rfl)

/-- Perturbed `(\widetilde{T_3})` optimal point `(1/4, 0)`. -/
noncomputable def witnessXTilde : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => (1 : ℝ) / 4 | 1 => 0)

/-- Definitional equality for `witnessXTilde`. -/
theorem witnessXTilde_def :
    witnessXTilde = WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => (1 : ℝ) / 4 | 1 => 0) :=
  (rfl)

private theorem norm_piLp2_first_eq {a : ℝ} (ha : 0 ≤ a) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ match j with | 0 => a | 1 => 0)‖ = a := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two, Real.sqrt_sq ha]

private theorem abs_of_clipLiteral_le_norm {dir : Fin 2 → CoordMonotonicity}
    {x xref : PiLp 2 (fun _ : Fin 2 ↦ ℝ)} :
    |clipLiteral dir x.ofLp xref.ofLp 0| ≤
      ‖WithLp.toLp 2 (clipLiteral dir x.ofLp xref.ofLp)‖ := by
  simpa only [Real.norm_eq_abs, WithLp.ofLp_toLp] using
    PiLp.norm_apply_le (WithLp.toLp 2 (clipLiteral dir x.ofLp xref.ofLp)) 0

/-- Joint non-vacuity theorem: `(witnessK, witnessF, witnessDir, witnessXref, 1, witnessM,
witnessKappa)` simultaneously satisfies all hypotheses of Theorem 1 and Theorem 2 with
`γStar = 6 / 5 > 0`, `γTilde = 3 / 2 > 0`, `κ 0 ≠ κ 1`, and `m = 2 ≥ 2`. -/
theorem witness_joint_theorems :
    let v : Fin 2 → ℝ := fun _ ↦ 1
    let γStar : ℝ := 6 / 5
    let γTilde : ℝ := 3 / 2
    0 < γStar ∧ witnessKappa 0 ≠ witnessKappa 1 ∧ 2 ≤ Fintype.card (Fin 2) ∧
      (∀ i : Fin 2, witnessXref i ∈ witnessK) ∧
      (∀ i : Fin 2, v i = witnessF i (witnessXref i)) ∧
      (∀ i : Fin 2, ∀ x ∈ witnessK, 0 < witnessF i x) ∧
      IsCaolfOptimal 2 witnessK witnessDir witnessXref v witnessM γStar witnessXStar ∧
      IsCaolfOptimal 2 witnessK witnessDir witnessXref v
        (scaledLipschitz witnessKappa witnessM) γTilde witnessXTilde ∧
      SwcmFeasible witnessK witnessF v γStar witnessXStar ∧
      IsRelativelyGammaCompetitive witnessK witnessF witnessXref γStar witnessXStar ∧
      (∀ i : Fin 2,
        witnessF i witnessXTilde - witnessF i (witnessXref i) ≤
          (kappaMax witnessKappa / witnessKappa i) * γStar * v i) := by
  intro v γStar γTilde
  have href : ∀ i : Fin 2, witnessXref i ∈ witnessK := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [witnessXref]
  have hv : ∀ i : Fin 2, v i = witnessF i (witnessXref i) := fun i ↦ by
    fin_cases i
    · simp [v, witnessF, witnessXref]; norm_num
    · simp [v, witnessF, witnessXref]
  have hpos : ∀ i : Fin 2, ∀ x ∈ witnessK, 0 < witnessF i x := fun i x hx ↦ by
    have h0 := hx 0; have h1 := hx 1
    fin_cases i <;> dsimp [witnessF] <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hmono : ∀ i : Fin 2, HasCoordMonotonicityPiLp 2 (witnessDir i) witnessK (witnessF i) := by
    refine fun i ↦ hasCoordMonotonicityPiLp_iff.mpr fun j x _ y _ heq hle ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp at heq hle ⊢
    · exact ⟨fun h ↦ by simp [witnessDir] at h,
        fun _ ↦ by have := heq 1 (by decide); simp only [witnessF]; linarith⟩
    · exact ⟨fun _ ↦ by have := heq 0 (by decide); simp only [witnessF]; linarith,
        fun h ↦ by simp [witnessDir] at h⟩
    · exact ⟨fun _ ↦ by have := heq 1 (by decide); simp only [witnessF]; linarith,
        fun h ↦ by simp [witnessDir] at h⟩
    · exact ⟨fun _ ↦ by have := heq 0 (by decide); simp only [witnessF]; linarith,
        fun h ↦ by simp [witnessDir] at h⟩
  have hM : ∀ i : Fin 2, 0 < witnessM i := fun i ↦ by fin_cases i <;> norm_num [witnessM]
  have hκ : ∀ i : Fin 2, 0 < witnessKappa i := fun i ↦ by fin_cases i <;> norm_num [witnessKappa]
  have hlip : ∀ i : Fin 2,
      LipschitzOnWith (Real.toNNReal (witnessM i)) (witnessF i) witnessK := by
    intro i
    refine (lipschitzOnWith_iff_abs_sub_le (hM i).le).mpr fun x _ y _ ↦ ?_
    have hd0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
    have hd1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 1
    fin_cases i <;> dsimp
    · have heq :
          witnessF 0 x - witnessF 0 y = -(x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1) := by
        simp only [witnessF]; ring
      rw [heq, witnessM]
      have htri : |-(x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)| ≤
          |x.ofLp 0 - y.ofLp 0| + |x.ofLp 1 - y.ofLp 1| := by
        simpa only [abs_neg] using abs_add_le (-(x.ofLp 0 - y.ofLp 0)) (x.ofLp 1 - y.ofLp 1)
      linarith
    · have heq :
          witnessF 1 x - witnessF 1 y = 2 * (x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1) := by
        simp only [witnessF]; ring
      rw [heq, witnessM]
      have htri : |2 * (x.ofLp 0 - y.ofLp 0) + (x.ofLp 1 - y.ofLp 1)| ≤
          2 * |x.ofLp 0 - y.ofLp 0| + |x.ofLp 1 - y.ofLp 1| := by
        have hmul : |2 * (x.ofLp 0 - y.ofLp 0)| = 2 * |x.ofLp 0 - y.ofLp 0| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
        linarith [abs_add_le (2 * (x.ofLp 0 - y.ofLp 0)) (x.ofLp 1 - y.ofLp 1), hmul]
      linarith
  have hoptStar :
      IsCaolfOptimal 2 witnessK witnessDir witnessXref v witnessM γStar witnessXStar := by
    have hxmem : witnessXStar ∈ witnessK := fun j ↦ by
      fin_cases j
      · simp [witnessXStar]; norm_num
      · simp [witnessXStar]
    refine isCaolfOptimal_iff.mpr
      ⟨caolfFeasible_iff.mpr ⟨hxmem, by norm_num [γStar], fun i ↦ ?_⟩, fun x γ hx ↦ ?_⟩
    · fin_cases i <;> dsimp
      · have hclip : clipLiteral (witnessDir 0) witnessXStar.ofLp (witnessXref 0).ofLp =
            fun j : Fin 2 ↦ match j with | 0 => (3 : ℝ) / 5 | 1 => 0 := by
          ext j
          fin_cases j
          · simp [clipLiteral_apply, witnessDir, witnessXStar, witnessXref]; norm_num
          · simp [clipLiteral_apply, witnessDir, witnessXStar, witnessXref]
        rw [hclip, norm_piLp2_first_eq (by norm_num)]; norm_num [v, witnessM, γStar]
      · have hclip : clipLiteral (witnessDir 1) witnessXStar.ofLp (witnessXref 1).ofLp =
            fun j : Fin 2 ↦ match j with | 0 => (2 : ℝ) / 5 | 1 => 0 := by
          ext j
          fin_cases j
          · simp [clipLiteral_apply, witnessDir, witnessXStar, witnessXref]; norm_num
          · simp [clipLiteral_apply, witnessDir, witnessXStar, witnessXref]
        rw [hclip, norm_piLp2_first_eq (by norm_num)]; norm_num [v, witnessM, γStar]
    · have h0 := abs_of_clipLiteral_le_norm.trans (hx.norm_clipLiteral_le 0)
      have h1 := abs_of_clipLiteral_le_norm.trans (hx.norm_clipLiteral_le 1)
      have hx0 := hx.mem 0
      have hc0 : clipLiteral (witnessDir 0) x.ofLp (witnessXref 0).ofLp 0 = 1 - x.ofLp 0 := by
        simp [clipLiteral_apply, witnessDir, witnessXref, max_eq_left (sub_nonneg.mpr hx0.2)]
      have hc1 : clipLiteral (witnessDir 1) x.ofLp (witnessXref 1).ofLp 0 = x.ofLp 0 := by
        simp [clipLiteral_apply, witnessDir, witnessXref, max_eq_left hx0.1]
      rw [hc0, abs_of_nonneg (sub_nonneg.mpr hx0.2)] at h0
      rw [hc1, abs_of_nonneg hx0.1] at h1
      simp only [v, witnessM] at h0 h1
      dsimp [γStar]; linarith
  have hoptTilde :
      IsCaolfOptimal 2 witnessK witnessDir witnessXref v (scaledLipschitz witnessKappa witnessM)
        γTilde witnessXTilde := by
    have hxmem : witnessXTilde ∈ witnessK := fun j ↦ by
      fin_cases j
      · simp [witnessXTilde]; norm_num
      · simp [witnessXTilde]
    refine isCaolfOptimal_iff.mpr
      ⟨caolfFeasible_iff.mpr ⟨hxmem, by norm_num [γTilde], fun i ↦ ?_⟩, fun x γ hx ↦ ?_⟩
    · fin_cases i <;> dsimp
      · have hclip : clipLiteral (witnessDir 0) witnessXTilde.ofLp (witnessXref 0).ofLp =
            fun j : Fin 2 ↦ match j with | 0 => (3 : ℝ) / 4 | 1 => 0 := by
          ext j
          fin_cases j
          · simp [clipLiteral_apply, witnessDir, witnessXTilde, witnessXref]; norm_num
          · simp [clipLiteral_apply, witnessDir, witnessXTilde, witnessXref]
        rw [hclip, norm_piLp2_first_eq (by norm_num)]
        norm_num [scaledLipschitz_apply, witnessKappa, witnessM, v, γTilde]
      · have hclip : clipLiteral (witnessDir 1) witnessXTilde.ofLp (witnessXref 1).ofLp =
            fun j : Fin 2 ↦ match j with | 0 => (1 : ℝ) / 4 | 1 => 0 := by
          ext j
          fin_cases j <;> simp [clipLiteral_apply, witnessDir, witnessXTilde, witnessXref]
        rw [hclip, norm_piLp2_first_eq (by norm_num)]
        norm_num [scaledLipschitz_apply, witnessKappa, witnessM, v, γTilde]
    · have h0 := abs_of_clipLiteral_le_norm.trans (hx.norm_clipLiteral_le 0)
      have h1 := abs_of_clipLiteral_le_norm.trans (hx.norm_clipLiteral_le 1)
      have hx0 := hx.mem 0
      have hc0 : clipLiteral (witnessDir 0) x.ofLp (witnessXref 0).ofLp 0 = 1 - x.ofLp 0 := by
        simp [clipLiteral_apply, witnessDir, witnessXref, max_eq_left (sub_nonneg.mpr hx0.2)]
      have hc1 : clipLiteral (witnessDir 1) x.ofLp (witnessXref 1).ofLp 0 = x.ofLp 0 := by
        simp [clipLiteral_apply, witnessDir, witnessXref, max_eq_left hx0.1]
      rw [hc0, abs_of_nonneg (sub_nonneg.mpr hx0.2)] at h0
      rw [hc1, abs_of_nonneg hx0.1] at h1
      simp only [scaledLipschitz_apply, witnessKappa, witnessM, v] at h0 h1
      dsimp [γTilde]; linarith
  exact ⟨by norm_num [γStar], by norm_num [witnessKappa], by decide, href, hv, hpos, hoptStar,
    hoptTilde, isCaolfOptimal_implies_swcmFeasible_box rfl href hmono hM hlip hv hoptStar,
    hoptStar.isRelativelyGammaCompetitive_box rfl href hmono hM hlip hv,
    isCaolfOptimal_stability_sub_le_box rfl href hmono hM hκ hlip hv (fun _ ↦ by simp [v])
      hoptStar hoptTilde⟩

/-- Joint non-vacuity witness for `(APPROX)`: on `witnessK = [0, 1]^2 ⊂ ℝ^2`, three positive
criteria simultaneously exercise Lipschitz clipping (`i = 0`), strict concavity (`i = 1`), and
convex `L`-smoothness via `TauCeti.IsLipschitzGradOn` (`i = 2`), yielding both `ApproxFeasible`
and `SwcmFeasible` at `(γ, x) = (1 / 2, (1 / 2, 0))`. -/
theorem approx_joint_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ match j with | 0 => 1 | 1 => 0
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ
      | 0 => fun x ↦ 1 + x.ofLp 0 | 1 => fun x ↦ 3 - ‖x‖ ^ 2 / 2 | 2 => fun x ↦ 1 + ‖x‖ ^ 2 / 2
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
      | 0 => fun _ ↦ e₀ | 1 => fun x ↦ -x | 2 => id
    let dir : Fin 3 → Fin 2 → CoordMonotonicity := fun _ j ↦ if j = 0 then .increasing else .none
    let xref : Fin 3 → EuclideanSpace ℝ (Fin 2) | 0 => 0 | 1 => e₀ | 2 => 0
    let v : Fin 3 → ℝ | 0 => 1 | 1 => 5 / 2 | 2 => 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j ↦ match j with | 0 => 1 / 2 | 1 => 0
    Convex ℝ witnessK ∧ (0 : ℝ) < 1 / 2 ∧ (∀ i : Fin 3, ∀ y ∈ witnessK, 0 < f i y) ∧
      (∀ i : Fin 3, xref i ∈ witnessK) ∧ (∀ i : Fin 3, v i = f i (xref i)) ∧
      ApproxFeasible witnessK (· = 0) (fun i ↦ i = 0 ∨ i = 1) (· = 2) dir xref g v
        (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) x ∧ SwcmFeasible witnessK f v (1 / 2) x := by
  intro e₀ f g dir xref v x
  have hK : Convex ℝ witnessK := fun y₁ hy₁ y₂ hy₂ a b ha hb hab j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hy₁ j).1, (hy₂ j).1], by nlinarith [(hy₁ j).2, (hy₂ j).2]⟩
  have he₀_in : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪e₀, y⟫ = y.ofLp 0 :=
    fun y ↦ by simp [PiLp.inner_apply, e₀]
  have hnorm_sq : ∀ y ∈ witnessK, ‖y‖ ^ 2 ≤ 2 := fun y hy ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    nlinarith [(hy 0).1, (hy 0).2, (hy 1).1, (hy 1).2]
  have hhalf : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) :=
    (convexOn_quad_approx (by norm_num : (0 : ℝ) ≤ 1 / 2) (0 : _) 0).congr
      fun y _ ↦ by simp only [sub_zero, inner_zero_left, add_zero]; ring
  have href : ∀ i : Fin 3, xref i ∈ witnessK :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [xref, e₀]
  have hv : ∀ i : Fin 3, v i = f i (xref i) := fun i ↦ by
    fin_cases i <;> simp [v, f, xref, e₀, PiLp.norm_sq_eq_of_L2]; norm_num
  have happrox : ApproxFeasible witnessK (· = 0) (fun i ↦ i = 0 ∨ i = 1) (· = 2) dir xref g v
      (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) x := by
    refine approxFeasible_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp [x]; norm_num,
      by norm_num, fun i ↦ ⟨?_, ?_, ?_⟩⟩
    · rintro rfl
      rw [show clipLiteral (dir 0) x.ofLp (xref 0).ofLp =
            fun j : Fin 2 ↦ match j with | 0 => (1 : ℝ) / 2 | 1 => 0 by
          ext j; fin_cases j <;> simp [clipLiteral_apply, dir, x, xref],
        norm_piLp2_first_eq (by norm_num)]; norm_num [v]
    · rintro (rfl | rfl)
      · simp [g, xref, x, he₀_in, v]
      · simp only [g, xref, inner_neg_left, show x - e₀ =
            WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => -(1 : ℝ) / 2 | 1 => 0 by
          ext j; fin_cases j <;> simp [x, e₀]; norm_num, he₀_in]; norm_num [v]
    · rintro rfl
      simp only [g, xref, v, show ‖x - 0‖ ^ 2 = 1 / 4 by
        rw [sub_zero, PiLp.norm_sq_eq_of_L2]; simp [x]; norm_num]; norm_num
  have hswcm := approxFeasible_implies_swcmFeasible_univ
    (fun i ↦ by fin_cases i <;> simp) href hv
    (fun i hi ↦ by
      subst hi
      refine ⟨zero_lt_one, hasCoordMonotonicityPiLp_iff.mpr fun j y _ z _ heq hle ↦ ?_,
        (lipschitzOnWith_iff_abs_sub_le zero_le_one).mpr fun y _ z _ ↦
          by simpa [f, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) 0⟩
      fin_cases j <;> dsimp at heq hle ⊢ <;>
        [exact ⟨fun _ ↦ by simp [f]; linarith, fun h ↦ by simp [dir] at h⟩;
         exact ⟨fun h ↦ by simp [dir] at h, fun h ↦ by simp [dir] at h⟩])
    (fun i hi ↦ by
      fin_cases i
      · exact ⟨⟨hK, fun y _ z _ a b ha hb hab ↦ by
            simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [hab]⟩,
          by simpa [show f 0 = fun y ↦ 1 + innerSL ℝ e₀ y by ext y; simp [f, he₀_in], g, xref]
            using (innerSL ℝ e₀).hasFDerivAt.const_add (1 : ℝ)⟩
      · exact ⟨((concaveOn_const 3 convex_univ).add hhalf.neg).subset
            (Set.subset_univ witnessK) hK |>.congr (fun y _ ↦ by simp [f, sub_eq_add_neg]),
          by simpa [f, g, sub_eq_add_neg, add_comm, map_neg] using
            ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (xref 1)).neg).const_add (3 : ℝ)⟩
      · simp at hi)
    (fun i hi ↦ by
      subst hi
      exact ⟨((convexOn_const 1 convex_univ).add hhalf).subset
          (Set.subset_univ witnessK) hK |>.congr (fun y _ ↦ by simp [f]),
        ⟨fun y _ ↦ by simpa [f, g, add_comm] using
            (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt y).const_add (1 : ℝ),
          fun y _ z _ ↦ by simp [g]⟩⟩) happrox
  refine ⟨hK, by norm_num, fun i y hy ↦ ?_, href, hv, happrox, hswcm⟩
  fin_cases i <;> [linarith [(hy 0).1]; (dsimp [f]; linarith [hnorm_sq y hy]); positivity]

end JointWitness

end Papers.arxiv_2410_03023
