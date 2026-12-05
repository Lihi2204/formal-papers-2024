module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orizon P. Ferreira, Boris S. Mordukhovich,
   Wilkreffy M. S. Santos, João Carlos O. Souza, "An Inexact Boosted Difference of Convex
   Algorithm for Nondifferentiable Functions", arXiv:2412.05697,
   https://arxiv.org/abs/2412.05697. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05697.Complexity

/-!
# Nonsmooth DC Test Problems and Intended-Domain Witnesses (Section 8)

Formalization of the two 2-dimensional nonsmooth DC test functions (`\label{InmBDCAex1}` and
`\label{InmBDCAex2}`) in Section 8 of *An Inexact Boosted Difference of Convex
Algorithm for Nondifferentiable Functions* (`arXiv:2412.05697`), together with non-degenerate
infinite `InmBDCAIterates` trajectories satisfying the paper's parameter choices (`\rho = 0.6`,
`\beta = 0.1`, `\bar{\lambda} = 1`, `\theta = 0.2`, and `\nu_k = 0.01 \|d^k\|^2 / (k + 1)`
in Example 2).

## Main declarations

- Section 8 Example 1: `example1Phi`, `example1G`, `example1H`,
  `example1Opt`, `example1_dc_decomp`, `example1_strongConvex_g`, `example1_strongConvex_h`,
  `example1_global_min`, `example1_standingAssumptions`.
- Section 8 Example 2: `example2Phi`, `example2G`, `example2H`,
  `example2Opt`, `example2_dc_decomp`, `example2_strongConvex_g`, `example2_strongConvex_h`,
  `example2_global_min`, `example2_standingAssumptions`.
- Non-degenerate joint intended-domain witnesses: `exists_nondegenerate_inmBDCA_on_example1`,
  `exists_nondegenerate_inmBDCA_on_example2`.

## Source correspondence

- `\label{InmBDCAex1}`: `example1Phi`, `example1G`, `example1H`, `example1Opt`,
  `example1_dc_decomp`, `example1_strongConvex_g`, `example1_strongConvex_h`,
  `example1_global_min`, `example1_standingAssumptions`,
  `exists_nondegenerate_inmBDCA_on_example1`.
- `\label{InmBDCAex2}`: `example2Phi`, `example2G`, `example2H`, `example2Opt`,
  `example2_dc_decomp`, `example2_strongConvex_g`, `example2_strongConvex_h`,
  `example2_global_min`, `example2_standingAssumptions`,
  `exists_nondegenerate_inmBDCA_on_example2`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2412_05697

section ExamplesAndWitness

private theorem convexOn_coord_sq (i : Fin 2) :
    ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p i) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid : (a * x i + b * y i) ^ 2 =
      a * (x i) ^ 2 + b * (y i) ^ 2 - a * b * (x i - y i) ^ 2 := by
    linear_combination ((x i) ^ 2) * (by nlinarith [hab] : a * (a + b) - a = 0) +
      ((y i) ^ 2) * (by nlinarith [hab] : b * (a + b) - b = 0)
  nlinarith [sq_nonneg (x i - y i), mul_nonneg ha hb]

private theorem convexOn_coord_abs (i : Fin 2) :
    ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin 2) ↦ |p i|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- **Section 8 Example 1**:
$\phi(x, y) := x^2 + y^2 + x + y - |x| - |y|$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def example1Phi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ 2 + (p 1) ^ 2 + p 0 + p 1 - |p 0| - |p 1|

/-- First DC component of Example 1: $g(x, y) := \frac{3}{2}(x^2 + y^2) + x + y$. -/
@[expose] noncomputable def example1G (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2) + p 0 + p 1

/-- Second DC component of Example 1: $h(x, y) := \frac{1}{2}(x^2 + y^2) + |x| + |y|$. -/
@[expose] noncomputable def example1H (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2) + |p 0| + |p 1|

/-- Global minimizer $x_{\mathrm{opt}} = (-1, -1)$ of Example 1. -/
@[expose] noncomputable def example1Opt : EuclideanSpace ℝ (Fin 2) :=
  !₂[-1, -1]

/-- Exact DC decomposition identity $\phi = g - h$ for Example 1. -/
theorem example1_dc_decomp : example1Phi = dcObj example1G example1H := by
  ext p
  simp only [example1Phi, dcObj_apply, example1G, example1H]
  ring

/-- Strong convexity of `example1G` with modulus $\sigma = 1$. -/
theorem example1_strongConvex_g : StrongConvexOn univ (1 : ℝ) example1G := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ example1G p - 1 / 2 * ‖p‖ ^ 2) =
      fun p ↦ (p 0) ^ 2 + (p 1) ^ 2 + p 0 + p 1 := by
    ext p
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [example1G, Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  have hl0 : ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.convexOn convex_univ
  have hl1 : ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.convexOn convex_univ
  convert (((convexOn_coord_sq 0).add (convexOn_coord_sq 1)).add hl0).add hl1 using 1

/-- Strong convexity of `example1H` with modulus $\sigma = 1$. -/
theorem example1_strongConvex_h : StrongConvexOn univ (1 : ℝ) example1H := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ example1H p - 1 / 2 * ‖p‖ ^ 2) =
      fun p ↦ |p 0| + |p 1| := by
    ext p
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [example1H, Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  exact (convexOn_coord_abs 0).add (convexOn_coord_abs 1)

/-- Global optimality of $x_{\mathrm{opt}} = (-1, -1)$ with optimal value $\phi_{\mathrm{opt}} = -2$
in Example 1. -/
theorem example1_global_min :
    example1Phi example1Opt = -2 ∧ IsMinOn example1Phi univ example1Opt := by
  have hval : example1Phi example1Opt = -2 := by
    simp only [example1Phi, example1Opt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  refine ⟨hval, fun p _ ↦ ?_⟩
  rw [hval]
  have h1d : ∀ t : ℝ, -1 ≤ t ^ 2 + t - |t| := by
    intro t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      nlinarith [sq_nonneg t]
    · rw [abs_of_nonpos ht]
      nlinarith [sq_nonneg (t + 1)]
  have h0 := h1d (p 0)
  have h1 := h1d (p 1)
  change -2 ≤ (p 0) ^ 2 + (p 1) ^ 2 + p 0 + p 1 - |p 0| - |p 1|
  linarith

/-- Standing assumptions `(H1)` and `(H2)` hold for Example 1 with $\sigma = 1$. -/
theorem example1_standingAssumptions : DCStandingAssumptions example1G example1H 1 := by
  refine ⟨zero_lt_one, example1_strongConvex_g, example1_strongConvex_h, ⟨-2, ?_⟩⟩
  rintro _ ⟨p, rfl⟩
  rw [← example1_dc_decomp, ← example1_global_min.1]
  exact example1_global_min.2 (mem_univ p)

/-- **Section 8 Example 2**:
$\phi(x, y) := \frac{1}{2}(x^2 + y^2) + |x| + |y| - \frac{5}{2}x$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def example2Phi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2) + |p 0| + |p 1| - (5 / 2 : ℝ) * p 0

/-- First DC component of Example 2: $g(x, y) := x^2 + y^2 + |x| + |y| - \frac{5}{2}x$. -/
@[expose] noncomputable def example2G (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ 2 + (p 1) ^ 2 + |p 0| + |p 1| - (5 / 2 : ℝ) * p 0

/-- Second DC component of Example 2: $h(x, y) := \frac{1}{2}(x^2 + y^2)$. -/
@[expose] noncomputable def example2H (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2)

/-- Global minimizer $x_{\mathrm{opt}} = (1.5, 0)$ of Example 2. -/
@[expose] noncomputable def example2Opt : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 / 2, 0]

/-- Exact DC decomposition identity $\phi = g - h$ for Example 2. -/
theorem example2_dc_decomp : example2Phi = dcObj example2G example2H := by
  ext p
  simp only [example2Phi, dcObj_apply, example2G, example2H]
  ring

/-- Strong convexity of `example2G` with modulus $\sigma = 1$. -/
theorem example2_strongConvex_g : StrongConvexOn univ (1 : ℝ) example2G := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ example2G p - 1 / 2 * ‖p‖ ^ 2) =
      fun p ↦ (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2) + |p 0| + |p 1| - (5 / 2 : ℝ) * p 0 := by
    ext p
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [example2G, Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  have hl0 : ConvexOn ℝ univ (fun p : EuclideanSpace ℝ (Fin 2) ↦ -(5 / 2 : ℝ) * p 0) :=
    ((-(5 / 2 : ℝ)) • (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).convexOn convex_univ
  have hsum := (((((convexOn_coord_sq 0).add (convexOn_coord_sq 1)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (convexOn_coord_abs 0)).add
    (convexOn_coord_abs 1)).add hl0
  convert hsum using 1
  ext p
  simp
  ring

/-- Strong convexity of `example2H` with modulus $\sigma = 1$. -/
theorem example2_strongConvex_h : StrongConvexOn univ (1 : ℝ) example2H := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ example2H p - 1 / 2 * ‖p‖ ^ 2) = fun _ ↦ 0 := by
    ext p
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [example2H, Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  exact convexOn_const 0 convex_univ

/-- Global optimality of $x_{\mathrm{opt}} = (1.5, 0)$ with optimal value
$\phi_{\mathrm{opt}} = -1.125$ in Example 2. -/
theorem example2_global_min :
    example2Phi example2Opt = -9 / 8 ∧ IsMinOn example2Phi univ example2Opt := by
  have hval : example2Phi example2Opt = -9 / 8 := by
    simp only [example2Phi, example2Opt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  refine ⟨hval, fun p _ ↦ ?_⟩
  rw [hval]
  have hx : -9 / 8 ≤ (1 / 2 : ℝ) * (p 0) ^ 2 + |p 0| - (5 / 2 : ℝ) * p 0 := by
    rcases le_total 0 (p 0) with ht | ht
    · rw [abs_of_nonneg ht]
      nlinarith [sq_nonneg (p 0 - 3 / 2)]
    · rw [abs_of_nonpos ht]
      nlinarith [sq_nonneg (p 0 - 7 / 2)]
  have hy : 0 ≤ (1 / 2 : ℝ) * (p 1) ^ 2 + |p 1| := by
    have := abs_nonneg (p 1)
    nlinarith [sq_nonneg (p 1)]
  change -9 / 8 ≤ (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2) + |p 0| + |p 1| - (5 / 2 : ℝ) * p 0
  linarith

/-- Standing assumptions `(H1)` and `(H2)` hold for Example 2 with $\sigma = 1$. -/
theorem example2_standingAssumptions : DCStandingAssumptions example2G example2H 1 := by
  refine ⟨zero_lt_one, example2_strongConvex_g, example2_strongConvex_h, ⟨-9 / 8, ?_⟩⟩
  rintro _ ⟨p, rfl⟩
  rw [← example2_dc_decomp, ← example2_global_min.1]
  exact example2_global_min.2 (mem_univ p)

/-- **Joint intended-domain non-vacuity witness on Example 1**:
with the paper's Section 8 parameters $\rho = 0.6 = 3/5$, $\theta = 0.2 = 1/5$,
$\beta = 0.1 = 1/10$, and $\bar{\lambda}_k = 1$, there exists a non-degenerate infinite InmBDCA
sequence with $d^k = y^k - x^k \neq 0$, $\varepsilon_k > 0$, and $\nu_k > 0$ jointly satisfying
`DCStandingAssumptions`, `InmBDCAIterates`, `StrategyA2`, and `Summable ε`, and converging to
the global minimizer $(-1, -1)$. -/
theorem exists_nondegenerate_inmBDCA_on_example1 :
    ∃ (x y w ξ : ℕ → EuclideanSpace ℝ (Fin 2)) (ε ν lamBar lam : ℕ → ℝ),
      InmBDCAIterates example1G example1H 1 (3 / 5) (1 / 5) (1 / 10)
        x y w ξ ε ν lamBar lam ∧
      (∀ k, y k - x k ≠ 0) ∧
      (∀ k, 0 < ε k) ∧
      (∀ k, 0 < ν k) ∧
      StrategyA2 ν ∧
      Summable ε ∧
      Tendsto x atTop (𝓝 example1Opt) := by
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 2 := fun k ↦ by
    dsimp only [δ]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k).ne'
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[-1 - δ k, -1]
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[-1 - (3 / 4 : ℝ) * δ k, -1]
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[-2 - (9 / 4 : ℝ) * δ k, -2]
  let ξ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[-2 - (9 / 4 : ℝ) * δ k, -2]
  let ε : ℕ → ℝ := δ
  let ν : ℕ → ℝ := δ
  let lamBar : ℕ → ℝ := fun _ ↦ 1
  let lam : ℕ → ℝ := fun _ ↦ 1
  have hdk_ne : ∀ k, y k - x k ≠ 0 := by
    intro k h0
    have hcomp := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    simp only [y, x, PiLp.sub_apply, Matrix.cons_val_zero, PiLp.zero_apply] at hcomp
    linarith [hδ_pos k]
  have hw_mem : ∀ k, w k ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (example1H z : EReal)) (ε k) (x k) := by
    intro k
    rw [mem_epsSubdifferential_inner_coe_iff]
    intro z
    have hinner : ⟪w k, z - x k⟫_ℝ =
        (-2 - (9 / 4 : ℝ) * δ k) * (z 0 - (-1 - δ k)) + (-2) * (z 1 - (-1)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, w, x]
      ring
    have hxk_val : example1H (x k) =
        (1 / 2 : ℝ) * ((-1 - δ k) ^ 2 + (-1) ^ 2) + (1 + δ k) + 1 := by
      have ha0 : |-1 - δ k| = 1 + δ k := by
        rw [abs_of_nonpos (by linarith [hδ_pos k])]
        ring
      have ha1 : |(-1 : ℝ)| = 1 := by norm_num
      simp only [example1H, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ha0, ha1]
    have hz0 : -z 0 ≤ |z 0| := neg_le_abs (z 0)
    have hz1 : -z 1 ≤ |z 1| := neg_le_abs (z 1)
    rw [hxk_val, hinner]
    dsimp only [example1H, ε]
    have hδk := hδ_pos k
    have hδk_le := hδ_le k
    nlinarith [sq_nonneg (z 0 + 1 + (9 / 4 : ℝ) * δ k), sq_nonneg (z 1 + 1), sq_nonneg (δ k)]
  have hxi_mem : ∀ k, ξ k ∈ Optimization.hilbertSubdiff example1G (y k) := by
    intro k
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro z
    have hinner : ⟪ξ k, z - y k⟫_ℝ =
        (-2 - (9 / 4 : ℝ) * δ k) * (z 0 - (-1 - (3 / 4 : ℝ) * δ k)) + (-2) * (z 1 - (-1)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, ξ, y]
      ring
    rw [hinner]
    simp only [example1G, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z 0 - (-1 - (3 / 4 : ℝ) * δ k)), sq_nonneg (z 1 - (-1))]
  have hstep_succ : ∀ k, y k - x k ≠ 0 → x (k + 1) = y k + lam k • (y k - x k) := by
    intro k _
    ext i
    fin_cases i
    · simp [x, y, lam, δ, pow_succ']
      ring
    · simp [x, y, lam]
  have harm : ∀ k, y k - x k ≠ 0 →
      dcObj example1G example1H (y k + lam k • (y k - x k)) ≤
        dcObj example1G example1H (y k) - (3 / 5) * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 + ν k := by
    intro k hne
    rw [← hstep_succ k hne, ← example1_dc_decomp]
    have hxk1 : example1Phi (x (k + 1)) = (δ (k + 1)) ^ 2 - 2 := by
      have ha0 : |-1 - δ (k + 1)| = 1 + δ (k + 1) := by
        rw [abs_of_nonpos (by linarith [hδ_pos (k + 1)])]; ring
      have ha1 : |(-1 : ℝ)| = 1 := by norm_num
      simp only [example1Phi, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ha0, ha1]
      ring
    have hyk : example1Phi (y k) = ((3 / 4 : ℝ) * δ k) ^ 2 - 2 := by
      have ha0 : |-1 - (3 / 4 : ℝ) * δ k| = 1 + (3 / 4 : ℝ) * δ k := by
        rw [abs_of_nonpos (by linarith [hδ_pos k])]; ring
      have ha1 : |(-1 : ℝ)| = 1 := by norm_num
      simp only [example1Phi, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ha0, ha1]
      ring
    have hdk_sq : ‖y k - x k‖ ^ 2 = ((1 / 4 : ℝ) * δ k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [y, x, Real.norm_eq_abs, sq_abs]
      ring
    have hδ_succ : δ (k + 1) = (1 / 2 : ℝ) * δ k := by
      simp [δ, pow_succ', mul_comm]
    rw [hxk1, hyk, hdk_sq, hδ_succ]
    dsimp only [lam, ν]
    nlinarith [sq_nonneg (δ k), hδ_pos k]
  let halg : InmBDCAIterates example1G example1H 1 (3 / 5) (1 / 5) (1 / 10)
      x y w ξ ε ν lamBar lam :=
    { sigma_pos := by norm_num
      rho_pos := by norm_num
      theta_nonneg := by norm_num
      theta_lt := by norm_num
      beta_pos := by norm_num
      beta_lt_one := by norm_num
      eps_nonneg := fun k ↦ (hδ_pos k).le
      nu_nonneg := fun k ↦ (hδ_pos k).le
      lamBar_nonneg := fun _ ↦ zero_le_one
      w_mem := hw_mem
      xi_mem := hxi_mem
      inexact_tol := fun _ ↦ by simp [w, ξ]
      backtrack := fun _ _ ↦ ⟨0, by simp [lam, lamBar]⟩
      armijo := harm
      step_succ := hstep_succ }
  have hsum_δ : Summable δ := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [δ, pow_succ', mul_comm] using hgeom.mul_left (1 / 2 : ℝ)
  have htend_x : Tendsto x atTop (𝓝 example1Opt) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    have hδ_tend : Tendsto δ atTop (𝓝 0) := hsum_δ.tendsto_atTop_zero
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hδ_tend) r hr)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hdist : dist (x k) example1Opt = δ k := by
      rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (hδ_pos k).le, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [x, example1Opt, Real.norm_eq_abs, sq_abs]
      ring
    rw [hdist]
    have h1 := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at h1
  exact ⟨x, y, w, ξ, ε, ν, lamBar, lam, halg, hdk_ne, hδ_pos, hδ_pos, hsum_δ, hsum_δ, htend_x⟩

/-- **Joint intended-domain non-vacuity witness on Example 2**:
with the paper's exact Section 8 parameters $\rho = 0.6 = 3/5$, $\theta = 0.2 = 1/5$,
$\beta = 0.1 = 1/10$, $\bar{\lambda}_k = 1$, and $\nu_k = 0.01 \frac{\|d^k\|^2}{k + 1}$,
there exists a non-degenerate infinite InmBDCA sequence with $d^k \neq 0$, $\varepsilon_k > 0$,
and $\nu_k > 0$ jointly satisfying `InmBDCAIterates`, `StrategyA3`, and `Summable ε`, and
converging to the global minimizer $(1.5, 0)$. -/
theorem exists_nondegenerate_inmBDCA_on_example2 :
    ∃ (x y w ξ : ℕ → EuclideanSpace ℝ (Fin 2)) (ε ν lamBar lam : ℕ → ℝ),
      InmBDCAIterates example2G example2H 1 (3 / 5) (1 / 5) (1 / 10)
        x y w ξ ε ν lamBar lam ∧
      (∀ k, y k - x k ≠ 0) ∧
      (∀ k, 0 < ε k) ∧
      (∀ k, 0 < ν k) ∧
      (∀ k, ν k = (1 / 100 : ℝ) / ((k : ℝ) + 1) * ‖y k - x k‖ ^ 2) ∧
      StrategyA3 x y ν ∧
      Summable ε ∧
      Tendsto x atTop (𝓝 example2Opt) := by
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 2 := fun k ↦ by
    dsimp only [δ]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k).ne'
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[3 / 2 + δ k, 0]
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[3 / 2 + (3 / 4 : ℝ) * δ k, 0]
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[3 / 2 + (3 / 2 : ℝ) * δ k, 0]
  let ξ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[3 / 2 + (3 / 2 : ℝ) * δ k, 0]
  let ε : ℕ → ℝ := fun k ↦ (1 / 8 : ℝ) * (δ k) ^ 2
  let ν : ℕ → ℝ := fun k ↦ (1 / 100 : ℝ) / ((k : ℝ) + 1) * ‖y k - x k‖ ^ 2
  let lamBar : ℕ → ℝ := fun _ ↦ 1
  let lam : ℕ → ℝ := fun _ ↦ 1
  have hdk_ne : ∀ k, y k - x k ≠ 0 := by
    intro k h0
    have hcomp := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    simp only [y, x, PiLp.sub_apply, Matrix.cons_val_zero, PiLp.zero_apply] at hcomp
    linarith [hδ_pos k]
  have hw_mem : ∀ k, w k ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (example2H z : EReal)) (ε k) (x k) := by
    intro k
    rw [mem_epsSubdifferential_inner_coe_iff]
    intro z
    have hinner : ⟪w k, z - x k⟫_ℝ =
        (3 / 2 + (3 / 2 : ℝ) * δ k) * (z 0 - (3 / 2 + δ k)) + 0 * (z 1 - 0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, w, x]
      ring
    rw [hinner]
    simp only [example2H, x, ε, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z 0 - (3 / 2 + (3 / 2 : ℝ) * δ k)), sq_nonneg (z 1)]
  have hxi_mem : ∀ k, ξ k ∈ Optimization.hilbertSubdiff example2G (y k) := by
    intro k
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro z
    have hinner : ⟪ξ k, z - y k⟫_ℝ =
        (3 / 2 + (3 / 2 : ℝ) * δ k) * (z 0 - (3 / 2 + (3 / 4 : ℝ) * δ k)) + 0 * (z 1 - 0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, ξ, y]
      ring
    have hy0_pos : 0 ≤ 3 / 2 + (3 / 4 : ℝ) * δ k := by linarith [hδ_pos k]
    have ha0 : |3 / 2 + (3 / 4 : ℝ) * δ k| = 3 / 2 + (3 / 4 : ℝ) * δ k := abs_of_nonneg hy0_pos
    have hz0 : z 0 ≤ |z 0| := le_abs_self (z 0)
    have hz1 : 0 ≤ |z 1| := abs_nonneg _
    rw [hinner]
    simp only [example2G, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ha0, abs_zero]
    nlinarith [sq_nonneg (z 0 - (3 / 2 + (3 / 4 : ℝ) * δ k)), sq_nonneg (z 1)]
  have hstep_succ : ∀ k, y k - x k ≠ 0 → x (k + 1) = y k + lam k • (y k - x k) := by
    intro k _
    ext i
    fin_cases i
    · simp [x, y, lam, δ, pow_succ']
      ring
    · simp [x, y, lam]
  have harm : ∀ k, y k - x k ≠ 0 →
      dcObj example2G example2H (y k + lam k • (y k - x k)) ≤
        dcObj example2G example2H (y k) - (3 / 5) * (lam k) ^ 2 * ‖y k - x k‖ ^ 2 + ν k := by
    intro k hne
    rw [← hstep_succ k hne, ← example2_dc_decomp]
    have hx_pos : ∀ m, 0 ≤ 3 / 2 + δ m := fun m ↦ by linarith [hδ_pos m]
    have hy_pos : 0 ≤ 3 / 2 + (3 / 4 : ℝ) * δ k := by linarith [hδ_pos k]
    have hxk1 : example2Phi (x (k + 1)) = (1 / 2 : ℝ) * (δ (k + 1)) ^ 2 - 9 / 8 := by
      simp only [example2Phi, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_of_nonneg (hx_pos (k + 1)), abs_zero]
      ring
    have hyk : example2Phi (y k) = (1 / 2 : ℝ) * ((3 / 4 : ℝ) * δ k) ^ 2 - 9 / 8 := by
      simp only [example2Phi, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_of_nonneg hy_pos, abs_zero]
      ring
    have hdk_sq : ‖y k - x k‖ ^ 2 = ((1 / 4 : ℝ) * δ k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [y, x, Real.norm_eq_abs, sq_abs]
      ring
    have hδ_succ : δ (k + 1) = (1 / 2 : ℝ) * δ k := by
      simp [δ, pow_succ', mul_comm]
    have hν_nn : 0 ≤ ν k := by
      dsimp only [ν]; positivity
    rw [hxk1, hyk, hdk_sq, hδ_succ]
    dsimp only [lam]
    nlinarith [sq_nonneg (δ k)]
  let halg : InmBDCAIterates example2G example2H 1 (3 / 5) (1 / 5) (1 / 10)
      x y w ξ ε ν lamBar lam :=
    { sigma_pos := by norm_num
      rho_pos := by norm_num
      theta_nonneg := by norm_num
      theta_lt := by norm_num
      beta_pos := by norm_num
      beta_lt_one := by norm_num
      eps_nonneg := fun k ↦ by dsimp only [ε]; positivity
      nu_nonneg := fun k ↦ by dsimp only [ν]; positivity
      lamBar_nonneg := fun _ ↦ zero_le_one
      w_mem := hw_mem
      xi_mem := hxi_mem
      inexact_tol := fun _ ↦ by simp [w, ξ]
      backtrack := fun _ _ ↦ ⟨0, by simp [lam, lamBar]⟩
      armijo := harm
      step_succ := hstep_succ }
  obtain ⟨hν_pos, _, hA3⟩ :=
    example4_nat_strategyA3 (x := x) (y := y) (by norm_num : (0 : ℝ) < 1 / 100) (fun _ ↦ rfl)
  have hsum_δ : Summable δ := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [δ, pow_succ', mul_comm] using hgeom.mul_left (1 / 2 : ℝ)
  have hsum_ε : Summable ε := by
    have hle : ∀ k, ε k ≤ δ k := fun k ↦ by
      dsimp only [ε]
      have h1 := hδ_pos k
      have h2 := hδ_le k
      nlinarith
    exact Summable.of_nonneg_of_le (fun k ↦ by dsimp only [ε]; positivity) hle hsum_δ
  have htend_x : Tendsto x atTop (𝓝 example2Opt) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    have hδ_tend : Tendsto δ atTop (𝓝 0) := hsum_δ.tendsto_atTop_zero
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hδ_tend) r hr)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hdist : dist (x k) example2Opt = δ k := by
      rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (hδ_pos k).le, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simp [x, example2Opt, Real.norm_eq_abs, sq_abs]
    rw [hdist]
    have h1 := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)] at h1
  exact ⟨x, y, w, ξ, ε, ν, lamBar, lam, halg, hdk_ne, fun k ↦ by dsimp only [ε]; positivity,
    fun k ↦ hν_pos k (hdk_ne k), fun _ ↦ rfl, hA3, hsum_ε, htend_x⟩

end ExamplesAndWitness

end Papers.arxiv_2412_05697
