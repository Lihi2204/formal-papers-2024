module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maede Ramazannejad, "Douglas-Rachford
   splitting algorithm for projected solution of quasi variational inequality with non-self
   constraint map", arXiv:2407.13367, https://arxiv.org/abs/2407.13367. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.MonotoneOperator.Halpern
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar Examples, Numerical Benchmark Data, and Appendix Projection Analysis

This module formalizes under standard Lean axioms the planar counterexample, the two-dimensional
numerical benchmark problem, and the complete Appendix metric-projection Lipschitz analysis on
`EuclideanSpace ℝ (Fin 2)` from Maede Ramazannejad, *Douglas-Rachford splitting algorithm for
projected solution of quasi variational inequality with non-self constraint map*,
`arXiv:2407.13367 (v1)`.

## Main declarations

- **Planar `EuclideanSpace ℝ (Fin 2)` constructor and coordinate calculus**:
  `vec2`, `vec2_def`, `vec2_zero_apply`, `vec2_one_apply`, `ext_fin_two`, `vec2_add`, `vec2_sub`,
  `vec2_neg`, `vec2_smul`, `inner_vec2`, `norm_vec2_sq`, `norm_vec2`.
- **Hausdorff-Lipschitz constraint map failing projection Lipschitz continuity**:
  `example1SetC`, `example1Phi`, `nonempty_example1SetC`, `isClosed_example1SetC`,
  `convex_example1SetC`, `nonempty_example1Phi`, `isClosed_example1Phi`, `convex_example1Phi`,
  `hausdorffEDist_example1Phi`, `hausdorffDist_example1Phi`, `hausdorffEDist_example1Phi_le`,
  `nearestPointProj_example1Phi_zero`, `nearestPointProj_example1Phi_one`,
  `norm_nearestPointProj_example1Phi_sub`, `norm_vec2_one_zero_sub_lt_norm_proj_sub`,
  `not_exists_proj_lipschitz_example1Phi`.
- **Two-dimensional numerical benchmark data and operator properties**:
  `unitSquareQ`, `ausselSetC`, `ausselPhi`, `ausselPhi_eq_add`, `mem_ausselPhi_iff`, `ausselOpT`,
  `nonempty_ausselSetC`, `isClosed_ausselSetC`, `convex_ausselSetC`, `nonempty_ausselPhi`,
  `isClosed_ausselPhi`, `convex_ausselPhi`, `norm_ausselOpT_sub_le`,
  `isStronglyMonotoneOperator_ausselOpT`, `exists_aussel_contraction_params`.
- **Coordinatewise clamping projection, unconditional `(1 / 2 ^ 6)`-Lipschitz bound, sharpness,
  and repaired Appendix case formulas**:
  `clampIcc`, `nearestPointProj_ausselPhi`, `norm_nearestPointProj_ausselPhi_sub_le`,
  `nearestPointProj_ausselPhi_left_case2`, `nearestPointProj_ausselPhi_right_case2`,
  `norm_nearestPointProj_ausselPhi_sub_eq_case2`, `nearestPointProj_ausselPhi_repaired_case17`,
  `counterexample_appendix_case17`, `nearestPointProj_ausselPhi_repaired_case20`,
  `counterexample_appendix_case20`, `nearestPointProj_ausselPhi_repaired_case23`,
  `counterexample_appendix_case23`.
- **Exact projection onto `ausselSetC`, projected solution verification, and closed-form
  resolvent / reflected resolvent of `ausselOpT` at step size `4`**:
  `nearestPointProj_ausselSetC_of_ge`, `nearestPointProj_ausselSetC_of_le`,
  `nearestPointProj_ausselSetC_of_mem_unitSquareQ`, `nearestPointProj_ausselSetC_sol`,
  `sub_four_smul_ausselOpT_sol`, `nearestPointProj_ausselPhi_sol`,
  `nearestPointProj_ausselPhi_sol_four`, `resolvent_ausselOpT_four`,
  `reflectedOp_resolvent_ausselOpT_four`.

## Source correspondence

- `main.tex` lines 299–316 (Section 3, Example 1):
  `example1SetC`, `example1Phi`, `hausdorffEDist_example1Phi`, `hausdorffDist_example1Phi`,
  `hausdorffEDist_example1Phi_le`, `nearestPointProj_example1Phi_zero`,
  `nearestPointProj_example1Phi_one`, `norm_nearestPointProj_example1Phi_sub`,
  `norm_vec2_one_zero_sub_lt_norm_proj_sub`, `not_exists_proj_lipschitz_example1Phi`.
- `main.tex` lines 581–600 (Section 3.2, Example 2): `unitSquareQ`, `ausselSetC`, `ausselPhi`,
  `ausselOpT`,
  `nonempty_ausselSetC`, `isClosed_ausselSetC`, `convex_ausselSetC`, `nonempty_ausselPhi`,
  `isClosed_ausselPhi`, `convex_ausselPhi`, `norm_ausselOpT_sub_le`,
  `isStronglyMonotoneOperator_ausselOpT`, `exists_aussel_contraction_params`,
  `nearestPointProj_ausselSetC_sol`, `sub_four_smul_ausselOpT_sol`,
  `nearestPointProj_ausselPhi_sol`, `resolvent_ausselOpT_four`,
  `reflectedOp_resolvent_ausselOpT_four`.
- `main.tex` lines 685–1103 (Appendix 25-case projection table and
  Figure 2 on lines 1007–1097): `clampIcc`, `nearestPointProj_ausselPhi`,
  `norm_nearestPointProj_ausselPhi_sub_le`, `nearestPointProj_ausselPhi_left_case2`,
  `nearestPointProj_ausselPhi_right_case2`, `norm_nearestPointProj_ausselPhi_sub_eq_case2`,
  `nearestPointProj_ausselPhi_repaired_case17`, `counterexample_appendix_case17`,
  `nearestPointProj_ausselPhi_repaired_case20`, `counterexample_appendix_case20`,
  `nearestPointProj_ausselPhi_repaired_case23`, `counterexample_appendix_case23`.

## Formalization Notes

In the Appendix of `arXiv:2407.13367 (v1)` (`main.tex`,
lines 700–1002), the 25-case piecewise tables for $P_{\Phi(x)}(z)$ and $P_{\Phi(y)}(z)$ in
Situation 2 ($x^1 < y^1$ and $y^2 < x^2$) contain three local coordinate-transcription typos:

1. **Case 17 of $P_{\Phi(x)}(z)$ (`main.tex` line 795)**: for
   $1 + x^1 / 2^6 \le z^1 \le 1 + y^1 / 2^6$ and $y^2 / 2^6 \le z^2 \le x^2 / 2^6$, the formula is
   printed as $(1 + x^1 / 2^6, 1 + x^2 / 2^6)$ rather than $(1 + x^1 / 2^6, x^2 / 2^6)$
   (`nearestPointProj_ausselPhi_repaired_case17`, `counterexample_appendix_case17`).
2. **Case 20 of $P_{\Phi(y)}(z)$ (`main.tex` line 966)**: for
   $y^1 / 2^6 \le z^1 \le 1 + x^1 / 2^6$ and $z^2 \le y^2 / 2^6$, the formula is printed with
   superscript $1$ in the second entry as $(z^1, y^1 / 2^6)$ rather than $(z^1, y^2 / 2^6)$
   (`nearestPointProj_ausselPhi_repaired_case20`, `counterexample_appendix_case20`).
3. **Case 23 of $P_{\Phi(y)}(z)$ (`main.tex` line 987)**: the domain for
   $P_{\Phi(y)}(z) = (1 + y^1 / 2^6, z^2)$ is printed with upper bound $z^2 \le 1 + x^2 / 2^6$
   rather than $z^2 \le 1 + y^2 / 2^6$; when $1 + y^2 / 2^6 < z^2 \le 1 + x^2 / 2^6$, the second
   coordinate clamps to $1 + y^2 / 2^6$ (`nearestPointProj_ausselPhi_repaired_case23`,
   `counterexample_appendix_case23`).

The Appendix's concluding Lipschitz estimate
$\|P_{\Phi(x)}(z) - P_{\Phi(y)}(z)\| \le \frac{1}{2^6}\|x - y\|$ (`main.tex` line 1103) is
unaffected and holds unconditionally for all $x, y, z \in \mathbb{R}^2$
(`norm_nearestPointProj_ausselPhi_sub_le`).
-/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2407_13367

/-! ### Planar `EuclideanSpace ℝ (Fin 2)` Constructor and Coordinate Helpers -/

/-- Two-component vector constructor `(a, b)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

/-- Definitional unfolding of `vec2` in terms of `WithLp.toLp 2 ![a, b]`. -/
theorem vec2_def (a b : ℝ) : vec2 a b = WithLp.toLp 2 ![a, b] := rfl

/-- Evaluation of `vec2 a b` at coordinate `0`. -/
@[simp, grind =] theorem vec2_zero_apply (a b : ℝ) : vec2 a b 0 = a := rfl

/-- Evaluation of `vec2 a b` at coordinate `1`. -/
@[simp, grind =] theorem vec2_one_apply (a b : ℝ) : vec2 a b 1 = b := rfl

/-- Coordinatewise extensionality on `EuclideanSpace ℝ (Fin 2)`. -/
theorem ext_fin_two {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

/-- Reconstructing any vector `u : EuclideanSpace ℝ (Fin 2)` from `(u 0, u 1)`. -/
@[simp] theorem vec2_eta (u : EuclideanSpace ℝ (Fin 2)) : vec2 (u 0) (u 1) = u :=
  ext_fin_two rfl rfl

/-- Coordinate equality characterization for `vec2`. -/
theorem vec2_eq_iff {a₁ b₁ a₂ b₂ : ℝ} :
    vec2 a₁ b₁ = vec2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

/-- The origin in `EuclideanSpace ℝ (Fin 2)` equals `vec2 0 0`. -/
@[simp] theorem vec2_zero : vec2 0 0 = 0 := ext_fin_two rfl rfl

/-- Coordinatewise addition formula for `vec2`. -/
theorem vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := ext_fin_two rfl rfl

/-- Coordinatewise subtraction formula for `vec2`. -/
theorem vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := ext_fin_two rfl rfl

/-- Coordinatewise negation formula for `vec2`. -/
theorem vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := ext_fin_two rfl rfl

/-- Coordinatewise scalar multiplication formula for `vec2`. -/
theorem vec2_smul (c a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) := ext_fin_two rfl rfl

private theorem inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private theorem norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Euclidean inner product of two planar vectors `vec2 a₁ b₁` and `vec2 a₂ b₂`. -/
theorem inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [inner_fin_two, vec2_zero_apply, vec2_one_apply, vec2_zero_apply, vec2_one_apply]

/-- Squared Euclidean norm of `vec2 a b`. -/
theorem norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_fin_two, vec2_zero_apply, vec2_one_apply]

/-- Euclidean norm of `vec2 a b`. -/
theorem norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 a b)), norm_vec2_sq]

private theorem continuous_vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ vec2 (f x) (g x)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [simpa using hf; simpa using hg]

private theorem nearestPointProj_eq_of_convex {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {z p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S)
    (hinner : ∀ q ∈ S, ⟪z - p, q - p⟫_ℝ ≤ 0) :
    Metric.nearestPointProj S z = p := by
  have hunp : z ∈ Metric.unpSet S := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]; exact mem_univ z
  have hp_proj : p ∈ Metric.metricProjSet S z :=
    (Metric.mem_metricProjSet_iff_inner_le_zero hS_conv).mpr ⟨hp, hinner⟩
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj).symm

/-! ### Example 1: Hausdorff-Lipschitz Constraint Map Without Projection Lipschitz Continuity -/

/-- Horizontal unit segment $[0, 1] \times \{0\}$ in $\mathbb{R}^2$. -/
def example1SetC : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = 0}

/-- Explicit set-builder formula for `example1SetC`. -/
theorem example1SetC_def : example1SetC = {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = 0} := rfl

/-- Membership characterization for `example1SetC`. -/
@[simp, grind =] theorem mem_example1SetC_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ example1SetC ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = 0 := Iff.rfl

/-- Tilted line-segment constraint map
$\Phi(p) = \{(u, p_0 (1 - u)) \in \mathbb{R}^2 \mid u \in [0, 1]\}$. -/
def example1Phi (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ∃ u ∈ Set.Icc (0 : ℝ) 1, q = vec2 u (p 0 * (1 - u))}

/-- Explicit set-builder formula for `example1Phi`. -/
theorem example1Phi_def (p : EuclideanSpace ℝ (Fin 2)) :
    example1Phi p = {q | ∃ u ∈ Set.Icc (0 : ℝ) 1, q = vec2 u (p 0 * (1 - u))} := rfl

/-- Membership characterization for `example1Phi`. -/
@[simp, grind =] theorem mem_example1Phi_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ example1Phi p ↔ ∃ u ∈ Set.Icc (0 : ℝ) 1, q = vec2 u (p 0 * (1 - u)) := Iff.rfl

/-- The segment `example1SetC` is nonempty. -/
theorem nonempty_example1SetC : example1SetC.Nonempty :=
  ⟨vec2 0 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The segment `example1SetC` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_example1SetC : IsClosed example1SetC :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)

/-- The segment `example1SetC` is convex over `ℝ`. -/
theorem convex_example1SetC : Convex ℝ example1SetC := by
  intro p hp q hq a b ha hb hab
  refine ⟨(convex_Icc (0 : ℝ) 1) hp.1 hq.1 ha hb hab, ?_⟩
  change a * p 1 + b * q 1 = 0
  rw [hp.2, hq.2]; ring

/-- For every `p`, the constraint set `example1Phi p` is nonempty. -/
theorem nonempty_example1Phi (p : EuclideanSpace ℝ (Fin 2)) : (example1Phi p).Nonempty :=
  ⟨vec2 0 (p 0 * (1 - 0)), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- For every `p`, the constraint set `example1Phi p` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_example1Phi (p : EuclideanSpace ℝ (Fin 2)) : IsClosed (example1Phi p) := by
  have himg : example1Phi p = (fun u : ℝ ↦ vec2 u (p 0 * (1 - u))) '' Set.Icc (0 : ℝ) 1 := by
    ext q; simp only [mem_example1Phi_iff, mem_image]
    exact ⟨fun ⟨u, hu, hq⟩ ↦ ⟨u, hu, hq.symm⟩, fun ⟨u, hu, hq⟩ ↦ ⟨u, hu, hq.symm⟩⟩
  rw [himg]
  exact (isCompact_Icc.image
    (continuous_vec2 continuous_id
      (continuous_const.mul (continuous_const.sub continuous_id)))).isClosed

/-- For every `p`, the constraint set `example1Phi p` is convex over `ℝ`. -/
theorem convex_example1Phi (p : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (example1Phi p) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  refine ⟨a * u₁ + b * u₂, (convex_Icc (0 : ℝ) 1) hu₁ hu₂ ha hb hab, ?_⟩
  rw [vec2_smul, vec2_smul, vec2_add]
  refine ext_fin_two rfl ?_
  simp only [vec2_one_apply]
  linear_combination p 0 * hab

private theorem hausdorffEDist_example1Phi_le_abs (x y : ℝ) :
    Metric.hausdorffEDist (example1Phi (vec2 x 0)) (example1Phi (vec2 y 0)) ≤
      ENNReal.ofReal |x - y| := by
  have hpair : ∀ a b : ℝ, ∀ q ∈ example1Phi (vec2 a 0),
      ∃ r ∈ example1Phi (vec2 b 0), edist q r ≤ ENNReal.ofReal |a - b| := by
    rintro a b _ ⟨u, hu, rfl⟩
    refine ⟨vec2 u (b * (1 - u)), ⟨u, hu, rfl⟩, ?_⟩
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [vec2_sub, sub_self, norm_vec2]; simp only [vec2_zero_apply]
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hsq : 0 ^ 2 + (a * (1 - u) - b * (1 - u)) ^ 2 = (|a - b| * (1 - u)) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (abs_nonneg _) h1u)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hu.1])
  exact Metric.hausdorffEDist_le_of_mem_edist (hpair x y)
    (fun q hq ↦ by rw [abs_sub_comm]; exact hpair y x q hq)

private theorem le_hausdorffEDist_example1Phi_of_le {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    ENNReal.ofReal (y - x) ≤
      Metric.hausdorffEDist (example1Phi (vec2 x 0)) (example1Phi (vec2 y 0)) := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := vec2 0 (y * (1 - 0))
  have hq₀ : q₀ ∈ example1Phi (vec2 y 0) := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hinf : ENNReal.ofReal (y - x) ≤ Metric.infEDist q₀ (example1Phi (vec2 x 0)) := by
    refine Metric.le_infEDist.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : q₀ - vec2 u (vec2 x 0 0 * (1 - u)) = vec2 (-u) ((y - x) + x * u) := by
      dsimp only [q₀]; rw [vec2_sub]; exact ext_fin_two (by simp) (by simp; ring)
    rw [hsub]
    have hsq : (y - x) ^ 2 ≤ ‖vec2 (-u) ((y - x) + x * u)‖ ^ 2 := by
      rw [norm_vec2_sq]
      have hprod : 0 ≤ (y - x) * (x * u) :=
        mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hx.1 hu.1)
      nlinarith [sq_nonneg u, sq_nonneg (x * u)]
    nlinarith [norm_nonneg (vec2 (-u) ((y - x) + x * u)), sub_nonneg.mpr hxy]
  rw [Metric.hausdorffEDist_comm]
  exact hinf.trans (Metric.infEDist_le_hausdorffEDist_of_mem hq₀)

/-- Exact extended Hausdorff distance identity
$d_{\mathrm{H,e}}(\Phi(x, 0), \Phi(y, 0)) = |x - y|$ for all $x, y \in [0, 1]$. -/
theorem hausdorffEDist_example1Phi {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Metric.hausdorffEDist (example1Phi (vec2 x 0)) (example1Phi (vec2 y 0)) =
      ENNReal.ofReal |x - y| := by
  refine le_antisymm (hausdorffEDist_example1Phi_le_abs x y) ?_
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact le_hausdorffEDist_example1Phi_of_le hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), Metric.hausdorffEDist_comm]
    exact le_hausdorffEDist_example1Phi_of_le hy hyx

/-- Exact real Hausdorff distance identity
$d_{\mathrm{H}}(\Phi(x, 0), \Phi(y, 0)) = |x - y|$ for all $x, y \in [0, 1]$. -/
theorem hausdorffDist_example1Phi {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Metric.hausdorffDist (example1Phi (vec2 x 0)) (example1Phi (vec2 y 0)) = |x - y| := by
  rw [Metric.hausdorffDist, hausdorffEDist_example1Phi hx hy,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Extended Hausdorff $1$-Lipschitz continuity of `example1Phi` on `example1SetC`. -/
theorem hausdorffEDist_example1Phi_le :
    ∀ p ∈ example1SetC, ∀ q ∈ example1SetC,
      Metric.hausdorffEDist (example1Phi p) (example1Phi q) ≤ ENNReal.ofReal (1 * ‖p - q‖) := by
  intro p hp q hq
  have hp_eq : p = vec2 (p 0) 0 := ext_fin_two rfl hp.2
  have hq_eq : q = vec2 (q 0) 0 := ext_fin_two rfl hq.2
  rw [hp_eq, hq_eq, hausdorffEDist_example1Phi hp.1 hq.1, vec2_sub, sub_self, norm_vec2]
  have hsq : (p 0 - q 0) ^ 2 + 0 ^ 2 = (p 0 - q 0) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs, one_mul]

private theorem nearestPointProj_example1Phi_zero_right (b : ℝ) :
    Metric.nearestPointProj (example1Phi (vec2 0 0)) (vec2 1 b) = vec2 1 0 := by
  refine nearestPointProj_eq_of_convex (nonempty_example1Phi _) (isClosed_example1Phi _)
    (convex_example1Phi _) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩ ?_
  rintro _ ⟨u, -, rfl⟩
  rw [vec2_sub, vec2_sub, inner_vec2]; simp

private theorem nearestPointProj_example1Phi_of_le {t b : ℝ} (hb : 1 + t ^ 2 ≤ b * t) :
    Metric.nearestPointProj (example1Phi (vec2 t 0)) (vec2 1 b) = vec2 0 t := by
  refine nearestPointProj_eq_of_convex (nonempty_example1Phi _) (isClosed_example1Phi _)
    (convex_example1Phi _) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [vec2_sub, vec2_sub, inner_vec2]; simp only [vec2_zero_apply]
  have heq : (1 - 0) * (u - 0) + (b - t) * (t * (1 - u) - t) = u * (1 + t ^ 2 - b * t) := by
    ring
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos hu.1 (by linarith)

/-- Nearest-point projection of `(1, 2)` onto `example1Phi (0, 0)` equals `(1, 0)`. -/
theorem nearestPointProj_example1Phi_zero :
    Metric.nearestPointProj (example1Phi (vec2 0 0)) (vec2 1 2) = vec2 1 0 :=
  nearestPointProj_example1Phi_zero_right 2

/-- Nearest-point projection of `(1, 2)` onto `example1Phi (1, 0)` equals `(0, 1)`. -/
theorem nearestPointProj_example1Phi_one :
    Metric.nearestPointProj (example1Phi (vec2 1 0)) (vec2 1 2) = vec2 0 1 :=
  nearestPointProj_example1Phi_of_le (by norm_num)

/-- The projections of `(1, 2)` onto `example1Phi (0, 0)` and `example1Phi (1, 0)` lie at
Euclidean distance $\sqrt{2}$. -/
theorem norm_nearestPointProj_example1Phi_sub :
    ‖Metric.nearestPointProj (example1Phi (vec2 0 0)) (vec2 1 2) -
        Metric.nearestPointProj (example1Phi (vec2 1 0)) (vec2 1 2)‖ = Real.sqrt 2 := by
  rw [nearestPointProj_example1Phi_zero, nearestPointProj_example1Phi_one, vec2_sub, norm_vec2]
  norm_num

/-- At `(1, 2)`, the distance between the projections onto `example1Phi (0, 0)` and
`example1Phi (1, 0)` strictly exceeds `‖(1, 0) - (0, 0)‖`. -/
theorem norm_vec2_one_zero_sub_lt_norm_proj_sub :
    ‖vec2 1 0 - vec2 0 0‖ <
      ‖Metric.nearestPointProj (example1Phi (vec2 0 0)) (vec2 1 2) -
          Metric.nearestPointProj (example1Phi (vec2 1 0)) (vec2 1 2)‖ := by
  rw [norm_nearestPointProj_example1Phi_sub, vec2_sub, norm_vec2]
  have h1 : Real.sqrt ((1 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2) = 1 := by norm_num
  rw [h1]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- No positive constant $l > 0$ can bound
$\|P_{\Phi(p)}(z) - P_{\Phi(q)}(z)\| \le l \|p - q\|$ uniformly over all
$p, q \in \mathrm{example1SetC}$ and $z \in \mathbb{R}^2$. -/
theorem not_exists_proj_lipschitz_example1Phi {l : ℝ} (hl : 0 < l) :
    ∃ p ∈ example1SetC, ∃ q ∈ example1SetC, ∃ z : EuclideanSpace ℝ (Fin 2),
      l * ‖p - q‖ <
        ‖Metric.nearestPointProj (example1Phi p) z -
            Metric.nearestPointProj (example1Phi q) z‖ := by
  let t : ℝ := min 1 (1 / (l + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos zero_lt_one (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left 1 _
  have ht_le_inv : t ≤ 1 / (l + 1) := min_le_right 1 _
  have hlt_one : l * t < 1 := by
    have hmul : t * (l + 1) ≤ 1 := (le_div_iff₀ (by linarith)).mp ht_le_inv
    linarith
  let b : ℝ := (1 + t ^ 2) / t + 1
  have hb : 1 + t ^ 2 ≤ b * t := by
    have heq : b * t = 1 + t ^ 2 + t := by dsimp only [b]; field_simp [ht_pos.ne']
    linarith
  refine ⟨vec2 0 0, ⟨⟨le_rfl, zero_le_one⟩, rfl⟩,
    vec2 t 0, ⟨⟨ht_pos.le, ht_le_one⟩, rfl⟩, vec2 1 b, ?_⟩
  rw [nearestPointProj_example1Phi_zero_right b, nearestPointProj_example1Phi_of_le hb,
    vec2_sub, vec2_sub, norm_vec2, norm_vec2]
  have hnorm_pq : Real.sqrt ((0 - t) ^ 2 + (0 - 0) ^ 2) = t := by
    have hsq : (0 - t) ^ 2 + (0 - 0) ^ 2 = t ^ 2 := by ring
    rw [hsq, Real.sqrt_sq ht_pos.le]
  have hone_lt : 1 < Real.sqrt ((1 - 0) ^ 2 + (0 - t) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos ht_pos])
  rw [hnorm_pq]
  exact hlt_one.trans hone_lt

/-! ### Example 2: Numerical Benchmark Sets, Diagonal Operator, and Assumptions `(A1)`–`(A3)` -/

/-- Closed unit square $Q = [0, 1] \times [0, 1] \subseteq \mathbb{R}^2$. -/
def unitSquareQ : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Explicit set-builder formula for `unitSquareQ`. -/
theorem unitSquareQ_def :
    unitSquareQ = {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitSquareQ`. -/
@[simp, grind =] theorem mem_unitSquareQ_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitSquareQ ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Upper-right triangle
$C = \{p \in [0, 1] \times [0, 1] \mid 1 \le p_0 + p_1\} \subseteq \mathbb{R}^2$. -/
def ausselSetC : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ p 0 + p 1}

/-- Explicit set-builder formula for `ausselSetC`. -/
theorem ausselSetC_def :
    ausselSetC = {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ p 0 + p 1} := rfl

/-- Membership characterization for `ausselSetC`. -/
@[simp, grind =] theorem mem_ausselSetC_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ausselSetC ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ p 0 + p 1 := Iff.rfl

/-- Translated unit-square constraint map $\Phi(x) = Q + 2^{-6} x$. -/
noncomputable def ausselPhi (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun q ↦ q + (1 / 2 ^ 6 : ℝ) • x) '' unitSquareQ

/-- Explicit image formula for `ausselPhi`. -/
theorem ausselPhi_def (x : EuclideanSpace ℝ (Fin 2)) :
    ausselPhi x = (fun q ↦ q + (1 / 2 ^ 6 : ℝ) • x) '' unitSquareQ := rfl

/-- Pointwise Minkowski-sum representation $\Phi(x) = Q + \{2^{-6} x\}$. -/
theorem ausselPhi_eq_add (x : EuclideanSpace ℝ (Fin 2)) :
    ausselPhi x = unitSquareQ + {(1 / 2 ^ 6 : ℝ) • x} := by
  ext p; simp [ausselPhi_def]

/-- Coordinate box characterization of membership in `ausselPhi x`. -/
@[simp, grind =]
theorem mem_ausselPhi_iff {x p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ausselPhi x ↔
      p 0 ∈ Set.Icc (x 0 / 2 ^ 6) (1 + x 0 / 2 ^ 6) ∧
        p 1 ∈ Set.Icc (x 1 / 2 ^ 6) (1 + x 1 / 2 ^ 6) := by
  rw [ausselPhi_def, mem_image]
  constructor
  · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
    have h0 : (q + (1 / 2 ^ 6 : ℝ) • x) 0 = q 0 + x 0 / 2 ^ 6 := by
      change q 0 + (1 / 2 ^ 6 : ℝ) * x 0 = q 0 + x 0 / 2 ^ 6; ring
    have h1 : (q + (1 / 2 ^ 6 : ℝ) • x) 1 = q 1 + x 1 / 2 ^ 6 := by
      change q 1 + (1 / 2 ^ 6 : ℝ) * x 1 = q 1 + x 1 / 2 ^ 6; ring
    rw [h0, h1]
    exact ⟨⟨by linarith [hq0.1], by linarith [hq0.2]⟩,
      ⟨by linarith [hq1.1], by linarith [hq1.2]⟩⟩
  · rintro ⟨hp0, hp1⟩
    refine ⟨p - (1 / 2 ^ 6 : ℝ) • x, ?_, sub_add_cancel p _⟩
    have h0 : (p - (1 / 2 ^ 6 : ℝ) • x) 0 = p 0 - x 0 / 2 ^ 6 := by
      change p 0 - (1 / 2 ^ 6 : ℝ) * x 0 = p 0 - x 0 / 2 ^ 6; ring
    have h1 : (p - (1 / 2 ^ 6 : ℝ) • x) 1 = p 1 - x 1 / 2 ^ 6 := by
      change p 1 - (1 / 2 ^ 6 : ℝ) * x 1 = p 1 - x 1 / 2 ^ 6; ring
    rw [mem_unitSquareQ_iff, h0, h1]
    exact ⟨⟨by linarith [hp0.1], by linarith [hp0.2]⟩,
      ⟨by linarith [hp1.1], by linarith [hp1.2]⟩⟩

/-- Diagonal linear operator $T(x_0, x_1) = (0.22\, x_0, 0.25\, x_1)$ on $\mathbb{R}^2$. -/
noncomputable def ausselOpT (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 ((22 / 100 : ℝ) * x 0) ((25 / 100 : ℝ) * x 1)

/-- Definitional formula for `ausselOpT`. -/
theorem ausselOpT_def (x : EuclideanSpace ℝ (Fin 2)) :
    ausselOpT x = vec2 ((22 / 100 : ℝ) * x 0) ((25 / 100 : ℝ) * x 1) := rfl

/-- First coordinate of `ausselOpT x`. -/
@[simp, grind =] theorem ausselOpT_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ausselOpT x 0 = (22 / 100 : ℝ) * x 0 := rfl

/-- Second coordinate of `ausselOpT x`. -/
@[simp, grind =] theorem ausselOpT_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ausselOpT x 1 = (25 / 100 : ℝ) * x 1 := rfl

/-- The triangle `ausselSetC` is nonempty. -/
theorem nonempty_ausselSetC : ausselSetC.Nonempty :=
  ⟨vec2 1 1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by norm_num⟩

/-- The triangle `ausselSetC` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ausselSetC : IsClosed ausselSetC := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_Icc.preimage hc0).inter
    ((isClosed_Icc.preimage hc1).inter (isClosed_le continuous_const (hc0.add hc1)))

/-- The triangle `ausselSetC` is convex over `ℝ`. -/
theorem convex_ausselSetC : Convex ℝ ausselSetC := by
  intro p hp q hq a b ha hb hab
  refine ⟨(convex_Icc (0 : ℝ) 1) hp.1 hq.1 ha hb hab,
    (convex_Icc (0 : ℝ) 1) hp.2.1 hq.2.1 ha hb hab, ?_⟩
  change 1 ≤ (a * p 0 + b * q 0) + (a * p 1 + b * q 1)
  have hap : a ≤ a * (p 0 + p 1) := le_mul_of_one_le_right ha hp.2.2
  have hbq : b ≤ b * (q 0 + q 1) := le_mul_of_one_le_right hb hq.2.2
  linarith

/-- For every `x`, the shifted square `ausselPhi x` is nonempty. -/
theorem nonempty_ausselPhi (x : EuclideanSpace ℝ (Fin 2)) : (ausselPhi x).Nonempty := by
  refine ⟨vec2 (x 0 / 2 ^ 6) (x 1 / 2 ^ 6), ?_⟩
  simp only [mem_ausselPhi_iff, vec2_zero_apply, vec2_one_apply, mem_Icc]
  exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩

/-- For every `x`, the shifted square `ausselPhi x` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_ausselPhi (x : EuclideanSpace ℝ (Fin 2)) : IsClosed (ausselPhi x) := by
  have heq : ausselPhi x =
      {p | p 0 ∈ Set.Icc (x 0 / 2 ^ 6) (1 + x 0 / 2 ^ 6) ∧
        p 1 ∈ Set.Icc (x 1 / 2 ^ 6) (1 + x 1 / 2 ^ 6)} :=
    Set.ext fun _ ↦ mem_ausselPhi_iff
  rw [heq]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

/-- For every `x`, the shifted square `ausselPhi x` is convex over `ℝ`. -/
theorem convex_ausselPhi (x : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (ausselPhi x) := by
  intro p hp q hq a b ha hb hab
  rw [mem_ausselPhi_iff] at hp hq ⊢
  exact ⟨(convex_Icc _ _) hp.1 hq.1 ha hb hab, (convex_Icc _ _) hp.2 hq.2 ha hb hab⟩

/-- Lipschitz bound $\|T(x) - T(y)\| \le 0.25\, \|x - y\|$ for `ausselOpT`. -/
theorem norm_ausselOpT_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖ausselOpT x - ausselOpT y‖ ≤ (0.25 : ℝ) * ‖x - y‖ := by
  have hsq : ‖ausselOpT x - ausselOpT y‖ ^ 2 ≤ ((0.25 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, norm_sq_fin_two, norm_sq_fin_two]
    change ((22 / 100 : ℝ) * x 0 - (22 / 100 : ℝ) * y 0) ^ 2 +
        ((25 / 100 : ℝ) * x 1 - (25 / 100 : ℝ) * y 1) ^ 2 ≤
      (0.25 : ℝ) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
    nlinarith [sq_nonneg (x 0 - y 0)]
  have hrhs : 0 ≤ (0.25 : ℝ) * ‖x - y‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith [norm_nonneg (ausselOpT x - ausselOpT y)]

/-- Strong monotonicity of `ausselOpT` with modulus `0.22`. -/
theorem isStronglyMonotoneOperator_ausselOpT :
    IsStronglyMonotoneOperator (0.22 : ℝ) ausselOpT := by
  rw [isStronglyMonotoneOperator_iff]
  intro x y
  rw [inner_fin_two, norm_sq_fin_two]
  change (0.22 : ℝ) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ≤
    ((22 / 100 : ℝ) * x 0 - (22 / 100 : ℝ) * y 0) * (x 0 - y 0) +
      ((25 / 100 : ℝ) * x 1 - (25 / 100 : ℝ) * y 1) * (x 1 - y 1)
  nlinarith [sq_nonneg (x 1 - y 1)]

/-- Existence of positive weights $(\alpha, \beta)$ satisfying
$2 l \le \beta \le \alpha L_{\xi T}$ and $\alpha + 2 L_{\xi T} < 1$ for the parameters
$l = 1 / 2^6$, $L = 0.25$, $\mu = 0.22$, and
$L_{\xi T} = \sqrt{(L / \mu - 1) / (L / \mu + 1)}$. -/
theorem exists_aussel_contraction_params :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      2 * (1 / 2 ^ 6 : ℝ) ≤ β ∧
      β ≤ α * Real.sqrt (((0.25 : ℝ) / 0.22 - 1) / ((0.25 : ℝ) / 0.22 + 1)) ∧
      α + 2 * Real.sqrt (((0.25 : ℝ) / 0.22 - 1) / ((0.25 : ℝ) / 0.22 + 1)) < 1 := by
  set r : ℝ := Real.sqrt (((0.25 : ℝ) / 0.22 - 1) / ((0.25 : ℝ) / 0.22 + 1)) with hr_def
  have hfrac : (((0.25 : ℝ) / 0.22 - 1) / ((0.25 : ℝ) / 0.22 + 1)) = 3 / 47 := by norm_num
  have hr_pos : 0 < r := by rw [hr_def, hfrac]; exact Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r * r = 3 / 47 := by rw [hr_def, hfrac, Real.mul_self_sqrt (by norm_num)]
  have hr_lt_third : r < 1 / 3 := by
    rw [hr_def, hfrac]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨r, 1 / 32, hr_pos, by norm_num, by norm_num, by linarith [hr_sq],
    by linarith [hr_lt_third]⟩

/-! ### Appendix Analysis: Coordinatewise Clamping, Lipschitz Bound, and Case Verification -/

/-- One-dimensional interval clamping map $\mathrm{clamp}_{[a, b]}(t) = \max(a, \min(b, t))$. -/
noncomputable def clampIcc (a b t : ℝ) : ℝ := max a (min b t)

/-- Definitional formula for `clampIcc`. -/
theorem clampIcc_def (a b t : ℝ) : clampIcc a b t = max a (min b t) := rfl

/-- Evaluation unfolding of `clampIcc`. -/
@[simp, grind =] theorem clampIcc_apply (a b t : ℝ) : clampIcc a b t = max a (min b t) := rfl

private theorem max_min_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    max a (min b t) ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b t)⟩

private theorem mul_sub_max_min_nonpos {a b u : ℝ} (hu : u ∈ Set.Icc a b) (t : ℝ) :
    (t - max a (min b t)) * (u - max a (min b t)) ≤ 0 := by
  have hab : a ≤ b := hu.1.trans hu.2
  rcases le_or_gt t a with hta | hat
  · rw [min_eq_right (hta.trans hab), max_eq_left hta]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) (sub_nonneg.mpr hu.1)
  · rcases le_or_gt b t with hbt | htb
    · rw [min_eq_left hbt, max_eq_right hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbt) (sub_nonpos.mpr hu.2)
    · rw [min_eq_right htb.le, max_eq_right hat.le, sub_self, zero_mul]

private theorem abs_max_min_unit_sub_le (a b t : ℝ) :
    |max a (min (1 + a) t) - max b (min (1 + b) t)| ≤ |a - b| := by
  have hmono : ∀ u v : ℝ, u ≤ v →
      max u (min (1 + u) t) ≤ max v (min (1 + v) t) ∧
        max v (min (1 + v) t) ≤ max u (min (1 + u) t) + (v - u) := by
    intro u v huv
    refine ⟨max_le (le_max_of_le_left huv)
        (le_max_of_le_right (min_le_min_right t (by linarith))), ?_⟩
    refine max_le (by linarith [le_max_left u (min (1 + u) t)]) ?_
    have hmin : min (1 + v) t ≤ min (1 + u) t + (v - u) := by
      rcases le_total (1 + u) t with hut | htu
      · rw [min_eq_left hut]; linarith [min_le_left (1 + v) t]
      · rw [min_eq_right htu]; linarith [min_le_right (1 + v) t]
    linarith [le_max_right u (min (1 + u) t)]
  rcases le_total a b with hab | hba
  · obtain ⟨h1, h2⟩ := hmono a b hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith
  · obtain ⟨h1, h2⟩ := hmono b a hba
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith

/-- Closed-form coordinatewise clamping formula for the nearest-point projection onto
`ausselPhi x`. -/
theorem nearestPointProj_ausselPhi (x z : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (ausselPhi x) z =
      vec2 (max (x 0 / 2 ^ 6) (min (1 + x 0 / 2 ^ 6) (z 0)))
        (max (x 1 / 2 ^ 6) (min (1 + x 1 / 2 ^ 6) (z 1))) := by
  let p : EuclideanSpace ℝ (Fin 2) :=
    vec2 (max (x 0 / 2 ^ 6) (min (1 + x 0 / 2 ^ 6) (z 0)))
      (max (x 1 / 2 ^ 6) (min (1 + x 1 / 2 ^ 6) (z 1)))
  have hp : p ∈ ausselPhi x := by
    rw [mem_ausselPhi_iff]
    exact ⟨max_min_mem_Icc (by linarith) (z 0), max_min_mem_Icc (by linarith) (z 1)⟩
  refine nearestPointProj_eq_of_convex (nonempty_ausselPhi x) (isClosed_ausselPhi x)
    (convex_ausselPhi x) hp fun q hq ↦ ?_
  rw [mem_ausselPhi_iff] at hq
  rw [inner_fin_two]
  change (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1) ≤ 0
  exact add_nonpos (mul_sub_max_min_nonpos hq.1 (z 0)) (mul_sub_max_min_nonpos hq.2 (z 1))

/-- Coordinatewise `clampIcc` form of `nearestPointProj_ausselPhi`. -/
theorem nearestPointProj_ausselPhi_eq_clampIcc (x z : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (ausselPhi x) z =
      vec2 (clampIcc (x 0 / 2 ^ 6) (1 + x 0 / 2 ^ 6) (z 0))
        (clampIcc (x 1 / 2 ^ 6) (1 + x 1 / 2 ^ 6) (z 1)) :=
  nearestPointProj_ausselPhi x z

/-- Unconditional metric-projection Lipschitz inequality
$\|P_{\Phi(x)}(z) - P_{\Phi(y)}(z)\| \le \frac{1}{2^6} \|x - y\|$ for all
$x, y, z \in \mathbb{R}^2$. -/
theorem norm_nearestPointProj_ausselPhi_sub_le (x y z : EuclideanSpace ℝ (Fin 2)) :
    ‖Metric.nearestPointProj (ausselPhi x) z - Metric.nearestPointProj (ausselPhi y) z‖ ≤
      (1 / 2 ^ 6 : ℝ) * ‖x - y‖ := by
  have h0_sq := sq_le_sq.mpr (abs_max_min_unit_sub_le (x 0 / 2 ^ 6) (y 0 / 2 ^ 6) (z 0))
  have h1_sq := sq_le_sq.mpr (abs_max_min_unit_sub_le (x 1 / 2 ^ 6) (y 1 / 2 ^ 6) (z 1))
  have hsq : ‖Metric.nearestPointProj (ausselPhi x) z -
      Metric.nearestPointProj (ausselPhi y) z‖ ^ 2 ≤ ((1 / 2 ^ 6 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [nearestPointProj_ausselPhi x z, nearestPointProj_ausselPhi y z, vec2_sub, norm_vec2_sq,
      mul_pow, norm_sq_fin_two]
    change (max (x 0 / 2 ^ 6) (min (1 + x 0 / 2 ^ 6) (z 0)) -
          max (y 0 / 2 ^ 6) (min (1 + y 0 / 2 ^ 6) (z 0))) ^ 2 +
        (max (x 1 / 2 ^ 6) (min (1 + x 1 / 2 ^ 6) (z 1)) -
          max (y 1 / 2 ^ 6) (min (1 + y 1 / 2 ^ 6) (z 1))) ^ 2 ≤
      (1 / 2 ^ 6 : ℝ) ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
    linarith
  have hrhs : 0 ≤ (1 / 2 ^ 6 : ℝ) * ‖x - y‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith [norm_nonneg
    (Metric.nearestPointProj (ausselPhi x) z - Metric.nearestPointProj (ausselPhi y) z)]

/-- When $x_0 < y_0$, $1 + y_0 / 2^6 \le z_0$, and $1 + x_1 / 2^6 \le z_1$, the projection of $z$
onto `ausselPhi x` is the upper-right corner $(1 + x_0 / 2^6, 1 + x_1 / 2^6)$. -/
theorem nearestPointProj_ausselPhi_left_case2 {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 < y 0) (hz0 : 1 + y 0 / 2 ^ 6 ≤ z 0) (hz1 : 1 + x 1 / 2 ^ 6 ≤ z 1) :
    Metric.nearestPointProj (ausselPhi x) z = vec2 (1 + x 0 / 2 ^ 6) (1 + x 1 / 2 ^ 6) := by
  rw [nearestPointProj_ausselPhi]
  refine ext_fin_two ?_ ?_ <;> simp only [vec2_zero_apply, vec2_one_apply]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_left hz1, max_eq_right (by linarith)]

/-- When $y_1 < x_1$, $1 + y_0 / 2^6 \le z_0$, and $1 + x_1 / 2^6 \le z_1$, the projection of $z$
onto `ausselPhi y` is the upper-right corner $(1 + y_0 / 2^6, 1 + y_1 / 2^6)$. -/
theorem nearestPointProj_ausselPhi_right_case2 {x y z : EuclideanSpace ℝ (Fin 2)}
    (hy1 : y 1 < x 1) (hz0 : 1 + y 0 / 2 ^ 6 ≤ z 0) (hz1 : 1 + x 1 / 2 ^ 6 ≤ z 1) :
    Metric.nearestPointProj (ausselPhi y) z = vec2 (1 + y 0 / 2 ^ 6) (1 + y 1 / 2 ^ 6) := by
  rw [nearestPointProj_ausselPhi]
  refine ext_fin_two ?_ ?_ <;> simp only [vec2_zero_apply, vec2_one_apply]
  · rw [min_eq_left hz0, max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Sharpness equality $\|P_{\Phi(x)}(z) - P_{\Phi(y)}(z)\| = \frac{1}{2^6} \|x - y\|$ in the
upper-right quadrant $1 + y_0 / 2^6 \le z_0$, $1 + x_1 / 2^6 \le z_1$ when $x_0 < y_0$ and
$y_1 < x_1$. -/
theorem norm_nearestPointProj_ausselPhi_sub_eq_case2 {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 < y 0) (hy1 : y 1 < x 1)
    (hz0 : 1 + y 0 / 2 ^ 6 ≤ z 0) (hz1 : 1 + x 1 / 2 ^ 6 ≤ z 1) :
    ‖Metric.nearestPointProj (ausselPhi x) z - Metric.nearestPointProj (ausselPhi y) z‖ =
      (1 / 2 ^ 6 : ℝ) * ‖x - y‖ := by
  rw [nearestPointProj_ausselPhi_left_case2 hx0 hz0 hz1,
    nearestPointProj_ausselPhi_right_case2 hy1 hz0 hz1]
  have hsub : vec2 (1 + x 0 / 2 ^ 6) (1 + x 1 / 2 ^ 6) -
      vec2 (1 + y 0 / 2 ^ 6) (1 + y 1 / 2 ^ 6) = (1 / 2 ^ 6 : ℝ) • (x - y) := by
    refine ext_fin_two ?_ ?_
    · change (1 + x 0 / 2 ^ 6) - (1 + y 0 / 2 ^ 6) = (1 / 2 ^ 6 : ℝ) * (x 0 - y 0); ring
    · change (1 + x 1 / 2 ^ 6) - (1 + y 1 / 2 ^ 6) = (1 / 2 ^ 6 : ℝ) * (x 1 - y 1); ring
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Exact projection of $z$ onto `ausselPhi x` on the rectangle
$1 + x_0 / 2^6 \le z_0 \le 1 + y_0 / 2^6$, $y_1 / 2^6 \le z_1 \le x_1 / 2^6$: the projection is
the lower-right corner $(1 + x_0 / 2^6, x_1 / 2^6)$. -/
theorem nearestPointProj_ausselPhi_repaired_case17 {x y z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : z 0 ∈ Set.Icc (1 + x 0 / 2 ^ 6) (1 + y 0 / 2 ^ 6))
    (hz1 : z 1 ∈ Set.Icc (y 1 / 2 ^ 6) (x 1 / 2 ^ 6)) :
    Metric.nearestPointProj (ausselPhi x) z = vec2 (1 + x 0 / 2 ^ 6) (x 1 / 2 ^ 6) := by
  rw [nearestPointProj_ausselPhi]
  refine ext_fin_two ?_ ?_ <;> simp only [vec2_zero_apply, vec2_one_apply]
  · rw [min_eq_left hz0.1, max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith [hz1.2]), max_eq_left hz1.2]

/-- Concrete witness $x = (1/4, 3/4) \in C$, $y = (3/4, 1/4) \in C$,
$z = (1 + 1/128, 1/128)$ satisfying $x_0 < y_0$, $y_1 < x_1$,
$1 + x_0 / 2^6 \le z_0 \le 1 + y_0 / 2^6$, and $y_1 / 2^6 \le z_1 \le x_1 / 2^6$ for which
$P_{\Phi(x)}(z) \ne (1 + x_0 / 2^6, 1 + x_1 / 2^6)$. -/
theorem counterexample_appendix_case17 :
    let x := vec2 (1 / 4) (3 / 4)
    let y := vec2 (3 / 4) (1 / 4)
    let z := vec2 (1 + 1 / 128) (1 / 128)
    x ∈ ausselSetC ∧ y ∈ ausselSetC ∧ x 0 < y 0 ∧ y 1 < x 1 ∧
      z 0 ∈ Set.Icc (1 + x 0 / 2 ^ 6) (1 + y 0 / 2 ^ 6) ∧
      z 1 ∈ Set.Icc (y 1 / 2 ^ 6) (x 1 / 2 ^ 6) ∧
      Metric.nearestPointProj (ausselPhi x) z ≠ vec2 (1 + x 0 / 2 ^ 6) (1 + x 1 / 2 ^ 6) := by
  dsimp only
  have hz0 : (vec2 (1 + 1 / 128) (1 / 128)) 0 ∈
      Set.Icc (1 + (vec2 (1 / 4) (3 / 4)) 0 / 2 ^ 6) (1 + (vec2 (3 / 4) (1 / 4)) 0 / 2 ^ 6) := by
    simp only [vec2_zero_apply, mem_Icc]; norm_num
  have hz1 : (vec2 (1 + 1 / 128) (1 / 128)) 1 ∈
      Set.Icc ((vec2 (3 / 4) (1 / 4)) 1 / 2 ^ 6) ((vec2 (1 / 4) (3 / 4)) 1 / 2 ^ 6) := by
    simp only [vec2_one_apply, mem_Icc]; norm_num
  refine ⟨by simp [mem_ausselSetC_iff]; norm_num, by simp [mem_ausselSetC_iff]; norm_num,
    by norm_num, by norm_num, hz0, hz1, ?_⟩
  rw [nearestPointProj_ausselPhi_repaired_case17 hz0 hz1, Ne, vec2_eq_iff]
  norm_num

/-- Exact projection of $z$ onto `ausselPhi y` when $x_0 < y_0$,
$y_0 / 2^6 \le z_0 \le 1 + x_0 / 2^6$, and $z_1 \le y_1 / 2^6$: the projection is
$(z_0, y_1 / 2^6)$. -/
theorem nearestPointProj_ausselPhi_repaired_case20 {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 < y 0) (hz0 : z 0 ∈ Set.Icc (y 0 / 2 ^ 6) (1 + x 0 / 2 ^ 6))
    (hz1 : z 1 ≤ y 1 / 2 ^ 6) :
    Metric.nearestPointProj (ausselPhi y) z = vec2 (z 0) (y 1 / 2 ^ 6) := by
  rw [nearestPointProj_ausselPhi]
  refine ext_fin_two ?_ ?_ <;> simp only [vec2_zero_apply, vec2_one_apply]
  · rw [min_eq_right (by linarith [hz0.2]), max_eq_right hz0.1]
  · rw [min_eq_right (by linarith), max_eq_left hz1]

/-- Concrete witness $x = (1/4, 3/4) \in C$, $y = (3/4, 1/4) \in C$, $z = (1/2, 0)$ satisfying
$x_0 < y_0$, $y_1 < x_1$, $y_0 / 2^6 \le z_0 \le 1 + x_0 / 2^6$, and $z_1 \le y_1 / 2^6$ for
which $P_{\Phi(y)}(z) \ne (z_0, y_0 / 2^6)$. -/
theorem counterexample_appendix_case20 :
    let x := vec2 (1 / 4) (3 / 4)
    let y := vec2 (3 / 4) (1 / 4)
    let z := vec2 (1 / 2) 0
    x ∈ ausselSetC ∧ y ∈ ausselSetC ∧ x 0 < y 0 ∧ y 1 < x 1 ∧
      z 0 ∈ Set.Icc (y 0 / 2 ^ 6) (1 + x 0 / 2 ^ 6) ∧ z 1 ≤ y 1 / 2 ^ 6 ∧
      Metric.nearestPointProj (ausselPhi y) z ≠ vec2 (z 0) (y 0 / 2 ^ 6) := by
  dsimp only
  have hx0 : (vec2 (1 / 4) (3 / 4)) 0 < (vec2 (3 / 4) (1 / 4)) 0 := by norm_num
  have hz0 : (vec2 (1 / 2) 0) 0 ∈
      Set.Icc ((vec2 (3 / 4) (1 / 4)) 0 / 2 ^ 6) (1 + (vec2 (1 / 4) (3 / 4)) 0 / 2 ^ 6) := by
    simp only [vec2_zero_apply, mem_Icc]; norm_num
  have hz1 : (vec2 (1 / 2) 0) 1 ≤ (vec2 (3 / 4) (1 / 4)) 1 / 2 ^ 6 := by
    simp only [vec2_one_apply]; norm_num
  refine ⟨by simp [mem_ausselSetC_iff]; norm_num, by simp [mem_ausselSetC_iff]; norm_num,
    hx0, by norm_num, hz0, hz1, ?_⟩
  rw [nearestPointProj_ausselPhi_repaired_case20 hx0 hz0 hz1, Ne, vec2_eq_iff]
  norm_num

/-- Exact projection of $z$ onto `ausselPhi y` when $1 + y_0 / 2^6 \le z_0$ and
$y_1 / 2^6 \le z_1 \le 1 + y_1 / 2^6$: the projection is $(1 + y_0 / 2^6, z_1)$. -/
theorem nearestPointProj_ausselPhi_repaired_case23 {y z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : 1 + y 0 / 2 ^ 6 ≤ z 0)
    (hz1 : z 1 ∈ Set.Icc (y 1 / 2 ^ 6) (1 + y 1 / 2 ^ 6)) :
    Metric.nearestPointProj (ausselPhi y) z = vec2 (1 + y 0 / 2 ^ 6) (z 1) := by
  rw [nearestPointProj_ausselPhi]
  refine ext_fin_two ?_ ?_ <;> simp only [vec2_zero_apply, vec2_one_apply]
  · rw [min_eq_left hz0, max_eq_right (by linarith)]
  · rw [min_eq_right hz1.2, max_eq_right hz1.1]

/-- Concrete witness $x = (1/4, 3/4) \in C$, $y = (3/4, 1/4) \in C$,
$z = (2, 1 + x_1 / 2^6)$ satisfying $x_0 < y_0$, $y_1 < x_1$, $1 + y_0 / 2^6 \le z_0$, and
$y_1 / 2^6 \le z_1 \le 1 + x_1 / 2^6$ for which $P_{\Phi(y)}(z) \ne (1 + y_0 / 2^6, z_1)$. -/
theorem counterexample_appendix_case23 :
    let x := vec2 (1 / 4) (3 / 4)
    let y := vec2 (3 / 4) (1 / 4)
    let z := vec2 2 (1 + x 1 / 2 ^ 6)
    x ∈ ausselSetC ∧ y ∈ ausselSetC ∧ x 0 < y 0 ∧ y 1 < x 1 ∧
      1 + y 0 / 2 ^ 6 ≤ z 0 ∧ z 1 ∈ Set.Icc (y 1 / 2 ^ 6) (1 + x 1 / 2 ^ 6) ∧
      Metric.nearestPointProj (ausselPhi y) z ≠ vec2 (1 + y 0 / 2 ^ 6) (z 1) := by
  dsimp only
  refine ⟨by simp [mem_ausselSetC_iff]; norm_num, by simp [mem_ausselSetC_iff]; norm_num,
    by norm_num, by norm_num, by simp; norm_num, by simp [mem_Icc]; norm_num, ?_⟩
  rw [nearestPointProj_ausselPhi, Ne, vec2_eq_iff]
  simp only [vec2_zero_apply, vec2_one_apply]
  norm_num

/-! ### Projection onto `ausselSetC`, Resolvent of `ausselOpT`, and Projected Solution -/

/-- Whenever $z \in [0, 1]^2$ satisfies $1 \le z_0 + z_1$, its nearest-point projection onto
`ausselSetC` is $z$ itself. -/
theorem nearestPointProj_ausselSetC_of_ge {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : z 0 ∈ Set.Icc (0 : ℝ) 1) (hz1 : z 1 ∈ Set.Icc (0 : ℝ) 1) (hsum : 1 ≤ z 0 + z 1) :
    Metric.nearestPointProj ausselSetC z = z :=
  Metric.nearestPointProj_of_mem ⟨hz0, hz1, hsum⟩

/-- Whenever $0 \le z_0$, $0 \le z_1$, and $z_0 + z_1 \le 1$, the nearest-point projection of $z$
onto `ausselSetC` orthogonally projects onto the hypotenuse $p_0 + p_1 = 1$. -/
theorem nearestPointProj_ausselSetC_of_le {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) (hsum : z 0 + z 1 ≤ 1) :
    Metric.nearestPointProj ausselSetC z =
      vec2 (z 0 + (1 - (z 0 + z 1)) / 2) (z 1 + (1 - (z 0 + z 1)) / 2) := by
  let p : EuclideanSpace ℝ (Fin 2) :=
    vec2 (z 0 + (1 - (z 0 + z 1)) / 2) (z 1 + (1 - (z 0 + z 1)) / 2)
  have hp : p ∈ ausselSetC := by
    rw [mem_ausselSetC_iff]
    simp only [p, vec2_zero_apply, vec2_one_apply, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  refine nearestPointProj_eq_of_convex nonempty_ausselSetC isClosed_ausselSetC convex_ausselSetC
    hp fun w hw ↦ ?_
  rw [mem_ausselSetC_iff] at hw
  rw [inner_fin_two]
  have heq : (z - p) 0 * (w - p) 0 + (z - p) 1 * (w - p) 1 =
      ((z 0 + z 1 - 1) / 2) * (w 0 + w 1 - 1) := by
    change (z 0 - (z 0 + (1 - (z 0 + z 1)) / 2)) * (w 0 - (z 0 + (1 - (z 0 + z 1)) / 2)) +
        (z 1 - (z 1 + (1 - (z 0 + z 1)) / 2)) * (w 1 - (z 1 + (1 - (z 0 + z 1)) / 2)) =
      ((z 0 + z 1 - 1) / 2) * (w 0 + w 1 - 1)
    ring
  rw [heq]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw.2.2])

/-- Unified piecewise projection formula onto `ausselSetC` for every $z \in Q = [0, 1]^2$. -/
theorem nearestPointProj_ausselSetC_of_mem_unitSquareQ {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ unitSquareQ) :
    Metric.nearestPointProj ausselSetC z =
      if 1 ≤ z 0 + z 1 then z
      else vec2 (z 0 + (1 - (z 0 + z 1)) / 2) (z 1 + (1 - (z 0 + z 1)) / 2) := by
  split_ifs with hsum
  · exact nearestPointProj_ausselSetC_of_ge hz.1 hz.2 hsum
  · exact nearestPointProj_ausselSetC_of_le hz.1.1 hz.2.1 (le_of_not_ge hsum)

/-- Projecting $z_0 = (1 / 2^7, 1 / 2^7)$ onto `ausselSetC` yields $x^* = (1 / 2, 1 / 2)$. -/
theorem nearestPointProj_ausselSetC_sol :
    Metric.nearestPointProj ausselSetC (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)) =
      vec2 (1 / 2) (1 / 2) := by
  rw [nearestPointProj_ausselSetC_of_le (by norm_num) (by norm_num) (by norm_num)]
  refine ext_fin_two ?_ ?_ <;> simp <;> norm_num

/-- At step size $\xi = 4$ and $z_0 = (1 / 2^7, 1 / 2^7)$, the forward step
$z_0 - 4\, T(z_0)$ equals $(0.12 \cdot 2^{-7}, 0)$. -/
theorem sub_four_smul_ausselOpT_sol :
    vec2 (1 / 2 ^ 7) (1 / 2 ^ 7) - (4 : ℝ) • ausselOpT (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)) =
      vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0 := by
  rw [ausselOpT_def, vec2_smul, vec2_sub]
  refine ext_fin_two ?_ ?_ <;> simp <;> norm_num

/-- Variational inequality fixed-point identity: for every $\xi \ge 0$, projecting
$z_0 - \xi\, T(z_0)$ with $z_0 = (1 / 2^7, 1 / 2^7)$ onto `ausselPhi (1 / 2, 1 / 2)` recovers
$z_0$. -/
theorem nearestPointProj_ausselPhi_sol (ξ : ℝ) (hξ : 0 ≤ ξ) :
    Metric.nearestPointProj (ausselPhi (vec2 (1 / 2) (1 / 2)))
        (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7) - ξ • ausselOpT (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7))) =
      vec2 (1 / 2 ^ 7) (1 / 2 ^ 7) := by
  rw [nearestPointProj_ausselPhi]
  refine ext_fin_two ?_ ?_
  · simp only [vec2_zero_apply]
    have h0 : (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7) - ξ • ausselOpT (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7))) 0 =
        1 / 2 ^ 7 - ξ * ((22 / 100 : ℝ) * (1 / 2 ^ 7)) := rfl
    rw [h0]
    have hle : 1 / 2 ^ 7 - ξ * ((22 / 100 : ℝ) * (1 / 2 ^ 7)) ≤ (1 / 2 : ℝ) / 2 ^ 6 := by
      nlinarith
    rw [min_eq_right (by linarith), max_eq_left hle]
    norm_num
  · simp only [vec2_one_apply]
    have h1 : (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7) - ξ • ausselOpT (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7))) 1 =
        1 / 2 ^ 7 - ξ * ((25 / 100 : ℝ) * (1 / 2 ^ 7)) := rfl
    rw [h1]
    have hle : 1 / 2 ^ 7 - ξ * ((25 / 100 : ℝ) * (1 / 2 ^ 7)) ≤ (1 / 2 : ℝ) / 2 ^ 6 := by
      nlinarith
    rw [min_eq_right (by linarith), max_eq_left hle]
    norm_num

/-- Explicit $\xi = 4$ specialization
$P_{\Phi(1/2, 1/2)}(0.12 \cdot 2^{-7}, 0) = (1 / 2^7, 1 / 2^7)$. -/
theorem nearestPointProj_ausselPhi_sol_four :
    Metric.nearestPointProj (ausselPhi (vec2 (1 / 2) (1 / 2)))
        (vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0) =
      vec2 (1 / 2 ^ 7) (1 / 2 ^ 7) := by
  rw [← sub_four_smul_ausselOpT_sol]
  exact nearestPointProj_ausselPhi_sol 4 (by norm_num)

private theorem isMaximalMonotone_ofFun_ausselOpT :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun ausselOpT) := by
  have hmono : IsMonotoneOperator ausselOpT := by
    rw [isMonotoneOperator_iff]
    intro x y
    exact le_trans (mul_nonneg (by norm_num) (sq_nonneg ‖x - y‖))
      (isStronglyMonotoneOperator_ausselOpT x y)
  have hcont : Continuous ausselOpT :=
    continuous_vec2 (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
  exact MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hmono hcont

/-- Closed-form resolvent $J_{4 T}(u) = ((25 / 47)\, u_0, (1 / 2)\, u_1)$ for `ausselOpT` at step
size $\xi = 4$. -/
theorem resolvent_ausselOpT_four (u : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun ausselOpT) 4 u =
      vec2 ((25 / 47 : ℝ) * u 0) ((1 / 2 : ℝ) * u 1) := by
  symm
  rw [isMaximalMonotone_ofFun_ausselOpT.eq_resolvent_iff (by norm_num)]
  refine ⟨ausselOpT (vec2 ((25 / 47 : ℝ) * u 0) ((1 / 2 : ℝ) * u 1)), rfl, ?_⟩
  rw [ausselOpT_def, vec2_smul, vec2_add]
  refine ext_fin_two ?_ ?_ <;> simp <;> ring

/-- Closed-form reflected resolvent $R_{4 T}(u) = ((3 / 47)\, u_0, 0)$ for `ausselOpT` at step size
$\xi = 4$. -/
theorem reflectedOp_resolvent_ausselOpT_four (u : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.reflectedOp
        (MonotoneOperator.resolvent (MonotoneOperator.ofFun ausselOpT) 4) u =
      vec2 ((3 / 47 : ℝ) * u 0) 0 := by
  rw [MonotoneOperator.reflectedOp_apply, resolvent_ausselOpT_four, vec2_smul]
  refine ext_fin_two ?_ ?_
  · change (2 : ℝ) * ((25 / 47 : ℝ) * u 0) - u 0 = (3 / 47 : ℝ) * u 0
    ring
  · change (2 : ℝ) * ((1 / 2 : ℝ) * u 1) - u 1 = 0
    ring

end Papers.arxiv_2407_13367
