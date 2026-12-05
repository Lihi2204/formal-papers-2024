module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SelbergZeta.Defs

import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Conformal Hyperbolic Heat Kernel and Prime-Geodesic Summability

This module formalizes the conformal hyperbolic heat-kernel trace contribution on compact
hyperbolic surfaces `Γ \ ℍ` from Section 4 of J. S. Dowker, *"Casimir energy of hyperbolic
elements"* (`arXiv:2402.04107v1`), proved unconditionally under standard Lean axioms.

Obtaining the conformal hyperbolic heat kernel from the minimal scalar heat kernel in the
Selberg trace formula by removing the overall factor `exp(-t / 4)` yields a double sum over
primitive closed geodesics `P` of hyperbolic translation length `ℓ(P) > 0` and positive integer
multiples `n + 1 ≥ 1`. We establish:

1. Positivity, continuity on `(0, ∞)`, geometric majorization over multiples, absolute
   convergence, and explicit Gaussian-exponential decay in `ℓ` of the single-geodesic conformal
   heat kernel `hyperbolicHeatKernelGeodesic`, together with its exact `exp(t / 4)` bridge to
   the minimal Selberg trace-formula kernel `selbergMinimalHeatKernelGeodesic`.
2. An elementary hyperbolic ball-volume packing argument in the upper half-plane `ℍ` proving
   `Summable (fun P : PrimitiveGeodesic Γ ↦ exp(-c * P.length))` for every `c > 2` (in
   particular `c = 3`) and every cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` under
   standard Lean axioms.
3. Unconditional absolute convergence of the total prime-geodesic heat kernel
   `hyperbolicHeatKernelSurface Γ t`, joint summability on `PrimitiveGeodesic Γ × ℕ` justifying
   Fubini interchange of the geodesic and multiple sums, strict positivity for `t > 0`, and
   concrete instantiation on the explicit genus-`2` hyperbolic surface group.

## Main declarations

- `Papers.«arxiv-2402.04107».hyperbolicHeatKernelTerm`: single-multiple summand of the conformal
  hyperbolic heat kernel.
- `Papers.«arxiv-2402.04107».hyperbolicHeatKernelGeodesic`: single-geodesic conformal hyperbolic
  heat kernel `K_h(t, γ)` summed over positive multiples.
- `Papers.«arxiv-2402.04107».selbergMinimalHeatKernelGeodesic`: standard Selberg trace-formula
  heat kernel `exp(-t / 4) K_h(t, γ)` and `hyperbolicHeatKernelGeodesic_eq_exp_mul_selbergMinimal`.
- `Papers.«arxiv-2402.04107».hyperbolicHeatKernelGeodesic_le_gaussian`: explicit Gaussian upper
  bound `K_h(t, l) ≤ C(t, δ) * exp(-l^2 / (4 * t))` for `0 < t` and `0 < δ ≤ l`.
- `Papers.«arxiv-2402.04107».summable_exp_neg_mul_length`,
  `Papers.«arxiv-2402.04107».summable_exp_neg_three_mul_length`: exponential length-spectrum
  summability over `TauCeti.Fuchsian.PrimitiveGeodesic Γ` for `c > 2`.
- `Papers.«arxiv-2402.04107».hyperbolicHeatKernelSurface`: total conformal hyperbolic heat
  kernel `K_h(t)` summed over primitive closed geodesics of `Γ \ ℍ`.
- `Papers.«arxiv-2402.04107».summable_hyperbolicHeatKernelGeodesic`,
  `Papers.«arxiv-2402.04107».summable_prod_hyperbolicHeatKernelTerm`,
  `Papers.«arxiv-2402.04107».hyperbolicHeatKernelSurface_eq_tsum_comm`,
  `Papers.«arxiv-2402.04107».hyperbolicHeatKernelSurface_pos`: absolute convergence, Fubini
  sum interchange, and strict positivity of `K_h(t)`.
- `Papers.«arxiv-2402.04107».genusTwoSurface_heatKernel_nonvacuity`: concrete intended-domain
  instantiation on `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl`.

## Source correspondence

- `main.tex`, §4, lines 2415–2422: conformal hyperbolic heat
  kernel `K_h(t)` and `K_h(t, γ)`, removal of the Selberg factor `e^{-t/4}`, and summation over
  primitive closed geodesics and positive integer multiples.
-/

public section

namespace Papers.arxiv_2402_04107

open Filter MeasureTheory Metric MulAction Set Topology UpperHalfPlane
open TauCeti.Fuchsian
open scoped MatrixGroups Pointwise Real ENNReal

/-! ### 1. Single-Geodesic Conformal Hyperbolic Heat Kernel -/

/-- The `(n + 1)`-st multiple summand of the conformal hyperbolic heat kernel for proper time
`t` and primitive geodesic length `l`:
`(l / √(4πt)) * (exp(-((n + 1) l)^2 / (4t)) / (2 sinh((n + 1) l / 2)))`. -/
noncomputable def hyperbolicHeatKernelTerm (t l : ℝ) (n : ℕ) : ℝ :=
  l / Real.sqrt (4 * Real.pi * t) *
    (Real.exp (-(((n + 1 : ℝ) * l) ^ 2 / (4 * t))) /
      (2 * Real.sinh (((n + 1 : ℝ) * l) / 2)))

/-- Pointwise evaluation of `hyperbolicHeatKernelTerm`. -/
@[simp, grind =]
theorem hyperbolicHeatKernelTerm_apply (t l : ℝ) (n : ℕ) :
    hyperbolicHeatKernelTerm t l n =
      l / Real.sqrt (4 * Real.pi * t) *
        (Real.exp (-(((n + 1 : ℝ) * l) ^ 2 / (4 * t))) /
          (2 * Real.sinh (((n + 1 : ℝ) * l) / 2))) := by
  rw [hyperbolicHeatKernelTerm]

/-- Unapplied definitional unfolding of `hyperbolicHeatKernelTerm`. -/
theorem hyperbolicHeatKernelTerm_def :
    hyperbolicHeatKernelTerm = fun t l (n : ℕ) ↦
      l / Real.sqrt (4 * Real.pi * t) *
        (Real.exp (-(((n + 1 : ℝ) * l) ^ 2 / (4 * t))) /
          (2 * Real.sinh (((n + 1 : ℝ) * l) / 2))) := by
  funext t l n
  exact hyperbolicHeatKernelTerm_apply t l n

/-- Every multiple summand of the conformal hyperbolic heat kernel is strictly positive for
`0 < t` and `0 < l`. -/
theorem hyperbolicHeatKernelTerm_pos {t l : ℝ} (ht : 0 < t) (hl : 0 < l) (n : ℕ) :
    0 < hyperbolicHeatKernelTerm t l n := by
  rw [hyperbolicHeatKernelTerm_apply]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have harg : 0 < ((n + 1 : ℝ) * l) / 2 := by positivity
  have hsinh : 0 < Real.sinh (((n + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.2 harg
  have hsqrt : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.2 (by positivity)
  exact mul_pos (div_pos hl hsqrt) (div_pos (Real.exp_pos _) (by positivity))

/-- Nonnegativity of `hyperbolicHeatKernelTerm` for `0 ≤ t` and `0 ≤ l`. -/
theorem hyperbolicHeatKernelTerm_nonneg {t l : ℝ} (_ht : 0 ≤ t) (hl : 0 ≤ l) (n : ℕ) :
    0 ≤ hyperbolicHeatKernelTerm t l n := by
  rw [hyperbolicHeatKernelTerm_apply]
  have harg : 0 ≤ ((n + 1 : ℝ) * l) / 2 := by positivity
  have hsinh : 0 ≤ Real.sinh (((n + 1 : ℝ) * l) / 2) := Real.sinh_nonneg_iff.2 harg
  exact mul_nonneg (div_nonneg hl (Real.sqrt_nonneg _))
    (div_nonneg (Real.exp_nonneg _) (mul_nonneg zero_le_two hsinh))

/-- Continuity of `t ↦ hyperbolicHeatKernelTerm t l n` on `(0, ∞)` for fixed `l > 0` and `n`. -/
theorem continuousOn_hyperbolicHeatKernelTerm {l : ℝ} (_hl : 0 < l) (n : ℕ) :
    ContinuousOn (fun t ↦ hyperbolicHeatKernelTerm t l n) (Set.Ioi 0) := by
  simp_rw [hyperbolicHeatKernelTerm_apply]
  refine ContinuousOn.mul ?_ (ContinuousOn.div ?_ continuousOn_const fun _ _ ↦ ?_)
  · refine continuousOn_const.div ?_ fun t ht ↦ ?_
    · exact (continuousOn_const.mul continuousOn_id).sqrt
    · exact (Real.sqrt_pos.2 (mul_pos (by positivity) ht)).ne'
  · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht ↦
      (mul_pos (by positivity) ht).ne'
  · have harg : 0 < ((n + 1 : ℝ) * l) / 2 := by positivity
    have hsinh : 0 < Real.sinh (((n + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.2 harg
    linarith

private theorem div_two_mul_sinh_le_two {l : ℝ} (hl : 0 < l) (n : ℕ) :
    l / (2 * Real.sinh (((n + 1 : ℝ) * l) / 2)) ≤ 2 := by
  set u : ℝ := ((n + 1 : ℝ) * l) / 2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlu : l / 2 ≤ u := by
    dsimp [u]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hl.le hn1) zero_le_two
  have h2sinh : u ≤ 2 * Real.sinh u := by
    rw [Real.sinh_eq]
    have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [half_pos hl])
    linarith
  have hl_le : l / 2 ≤ 2 * Real.sinh u := hlu.trans h2sinh
  have hsinh_pos : 0 < 2 * Real.sinh u := lt_of_lt_of_le (half_pos hl) hl_le
  rw [div_le_iff₀ hsinh_pos]
  linarith

/-- Uniform geometric majorization of `hyperbolicHeatKernelTerm t l n` for `0 < t` and
`0 < δ ≤ l`. -/
theorem hyperbolicHeatKernelTerm_le_geometric {t δ l : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hl : δ ≤ l) (n : ℕ) :
    hyperbolicHeatKernelTerm t l n ≤
      2 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(l ^ 2 / (4 * t))) *
        (Real.exp (-(δ ^ 2 / (4 * t)))) ^ n := by
  have hl_pos : 0 < l := hδ.trans_le hl
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.2 (by positivity)
  have hsinh_bound := div_two_mul_sinh_le_two hl_pos n
  have hsq_nat : 1 + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_sq : δ ^ 2 ≤ l ^ 2 := sq_le_sq' (by linarith) hl
  have hexp_arg :
      l ^ 2 / (4 * t) + (n : ℝ) * (δ ^ 2 / (4 * t)) ≤ (((n + 1 : ℝ) * l) ^ 2) / (4 * t) := by
    have h1 : (1 + (n : ℝ)) * l ^ 2 ≤ ((n + 1 : ℝ) * l) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq_nat (sq_nonneg l)
    have h2 : l ^ 2 + (n : ℝ) * δ ^ 2 ≤ (1 + (n : ℝ)) * l ^ 2 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h3 : (l ^ 2 + (n : ℝ) * δ ^ 2) / (4 * t) ≤ (((n + 1 : ℝ) * l) ^ 2) / (4 * t) :=
      div_le_div_of_nonneg_right (h2.trans h1) (by positivity)
    linarith [add_div (l ^ 2) ((n : ℝ) * δ ^ 2) (4 * t),
      mul_div_assoc (n : ℝ) (δ ^ 2) (4 * t)]
  have hexp_le :
      Real.exp (-(((n + 1 : ℝ) * l) ^ 2 / (4 * t))) ≤
        Real.exp (-(l ^ 2 / (4 * t))) * (Real.exp (-(δ ^ 2 / (4 * t)))) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hrewrite :
      hyperbolicHeatKernelTerm t l n =
        (l / (2 * Real.sinh (((n + 1 : ℝ) * l) / 2))) / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(((n + 1 : ℝ) * l) ^ 2 / (4 * t))) := by
    rw [hyperbolicHeatKernelTerm_apply]
    ring
  rw [hrewrite, mul_assoc]
  have hmul := mul_le_mul (div_le_div_of_nonneg_right hsinh_bound hsqrt_pos.le) hexp_le
    (Real.exp_nonneg _) (by positivity)
  simpa only [mul_assoc] using hmul

/-- For fixed `0 < t` and `0 < l`, the multiple series `hyperbolicHeatKernelTerm t l` is
summable. -/
theorem summable_hyperbolicHeatKernelTerm {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    Summable (hyperbolicHeatKernelTerm t l) := by
  have hq_nonneg : 0 ≤ Real.exp (-(l ^ 2 / (4 * t))) := Real.exp_nonneg _
  have hq_lt : Real.exp (-(l ^ 2 / (4 * t))) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  refine Summable.of_nonneg_of_le (fun n ↦ hyperbolicHeatKernelTerm_nonneg ht.le hl.le n)
    (fun n ↦ hyperbolicHeatKernelTerm_le_geometric ht hl le_rfl n) ?_
  exact (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _

/-- The conformal hyperbolic heat kernel `K_h(t, l)` associated with a single primitive closed
geodesic of length `l`, summed over all positive integer multiples `n + 1 ≥ 1`. -/
noncomputable def hyperbolicHeatKernelGeodesic (t l : ℝ) : ℝ :=
  ∑' n : ℕ, hyperbolicHeatKernelTerm t l n

/-- Series expansion of `hyperbolicHeatKernelGeodesic t l`. -/
theorem hyperbolicHeatKernelGeodesic_eq_tsum (t l : ℝ) :
    hyperbolicHeatKernelGeodesic t l = ∑' n : ℕ, hyperbolicHeatKernelTerm t l n := by
  rw [hyperbolicHeatKernelGeodesic]

/-- Unapplied definitional unfolding of `hyperbolicHeatKernelGeodesic`. -/
theorem hyperbolicHeatKernelGeodesic_def :
    hyperbolicHeatKernelGeodesic = fun t l ↦ ∑' n : ℕ, hyperbolicHeatKernelTerm t l n := by
  funext t l
  exact hyperbolicHeatKernelGeodesic_eq_tsum t l

/-- Factored prefactor form `(l / √(4πt)) * ∑' n, exp(-((n+1)l)^2/(4t)) / (2 sinh((n+1)l/2))`
matching the source formula for `K_h(t, γ)`. -/
theorem hyperbolicHeatKernelGeodesic_eq_prefactor_mul_tsum (t l : ℝ) :
    hyperbolicHeatKernelGeodesic t l =
      l / Real.sqrt (4 * Real.pi * t) *
        ∑' n : ℕ,
          Real.exp (-(((n + 1 : ℝ) * l) ^ 2 / (4 * t))) /
            (2 * Real.sinh (((n + 1 : ℝ) * l) / 2)) := by
  rw [hyperbolicHeatKernelGeodesic_eq_tsum, ← tsum_mul_left]
  simp_rw [hyperbolicHeatKernelTerm_apply]

/-- Vanishing of `hyperbolicHeatKernelGeodesic` at `t = 0`. -/
@[simp, grind =]
theorem hyperbolicHeatKernelGeodesic_zero_left (l : ℝ) :
    hyperbolicHeatKernelGeodesic 0 l = 0 := by
  simp [hyperbolicHeatKernelGeodesic_eq_tsum]

/-- Vanishing of `hyperbolicHeatKernelGeodesic` at `l = 0`. -/
@[simp, grind =]
theorem hyperbolicHeatKernelGeodesic_zero_right (t : ℝ) :
    hyperbolicHeatKernelGeodesic t 0 = 0 := by
  simp [hyperbolicHeatKernelGeodesic_eq_tsum]

/-- Strict positivity of the single-geodesic conformal heat kernel for `0 < t` and `0 < l`. -/
theorem hyperbolicHeatKernelGeodesic_pos {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    0 < hyperbolicHeatKernelGeodesic t l := by
  rw [hyperbolicHeatKernelGeodesic_eq_tsum]
  exact lt_of_lt_of_le (hyperbolicHeatKernelTerm_pos ht hl 0)
    ((summable_hyperbolicHeatKernelTerm ht hl).le_tsum 0 fun n _ ↦
      hyperbolicHeatKernelTerm_nonneg ht.le hl.le n)

/-- Nonnegativity of `hyperbolicHeatKernelGeodesic` for `0 ≤ t` and `0 ≤ l`. -/
theorem hyperbolicHeatKernelGeodesic_nonneg {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) :
    0 ≤ hyperbolicHeatKernelGeodesic t l := by
  rw [hyperbolicHeatKernelGeodesic_eq_tsum]
  exact tsum_nonneg fun n ↦ hyperbolicHeatKernelTerm_nonneg ht hl n

/-- **Gaussian upper bound for the single-geodesic conformal heat kernel.** Uniformly for
`0 < t` and `0 < δ ≤ l`, `K_h(t, l)` decays at least as fast as `exp(-l^2 / (4 * t))`. -/
theorem hyperbolicHeatKernelGeodesic_le_gaussian {t δ l : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hl : δ ≤ l) :
    hyperbolicHeatKernelGeodesic t l ≤
      2 / (Real.sqrt (4 * Real.pi * t) * (1 - Real.exp (-(δ ^ 2 / (4 * t))))) *
        Real.exp (-(l ^ 2 / (4 * t))) := by
  have hl_pos : 0 < l := hδ.trans_le hl
  set q : ℝ := Real.exp (-(δ ^ 2 / (4 * t)))
  have hq_nonneg : 0 ≤ q := Real.exp_nonneg _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have hgeom : Summable fun n : ℕ ↦
      2 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(l ^ 2 / (4 * t))) * q ^ n :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
  rw [hyperbolicHeatKernelGeodesic_eq_tsum]
  calc ∑' n : ℕ, hyperbolicHeatKernelTerm t l n
      ≤ ∑' n : ℕ,
          2 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(l ^ 2 / (4 * t))) * q ^ n :=
        (summable_hyperbolicHeatKernelTerm ht hl_pos).tsum_le_tsum
          (fun n ↦ hyperbolicHeatKernelTerm_le_geometric ht hδ hl n) hgeom
    _ = 2 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(l ^ 2 / (4 * t))) * (1 - q)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
    _ = 2 / (Real.sqrt (4 * Real.pi * t) * (1 - q)) * Real.exp (-(l ^ 2 / (4 * t))) := by
        have hsqrt_ne : Real.sqrt (4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        have hq_ne : 1 - q ≠ 0 := (sub_pos.2 hq_lt).ne'
        field_simp [hsqrt_ne, hq_ne]

/-- Linear-exponential majorization of `hyperbolicHeatKernelGeodesic t l` with arbitrary decay
rate `c : ℝ` for `0 < t` and `0 < δ ≤ l`, obtained by completing the square in `-l^2 / (4t)`. -/
theorem hyperbolicHeatKernelGeodesic_le_exp_linear {t δ l : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hl : δ ≤ l) (c : ℝ) :
    hyperbolicHeatKernelGeodesic t l ≤
      2 / (Real.sqrt (4 * Real.pi * t) * (1 - Real.exp (-(δ ^ 2 / (4 * t))))) *
        Real.exp (c ^ 2 * t) * Real.exp (-c * l) := by
  have hgauss := hyperbolicHeatKernelGeodesic_le_gaussian ht hδ hl
  have hsq : -(l ^ 2 / (4 * t)) ≤ c ^ 2 * t + -c * l := by
    have hnonneg : 0 ≤ (l - 2 * c * t) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (l - 2 * c * t) ^ 2 / (4 * t) :=
      div_nonneg hnonneg (by positivity)
    have hexpand :
        (l - 2 * c * t) ^ 2 / (4 * t) = l ^ 2 / (4 * t) - c * l + c ^ 2 * t := by
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
      ring
    linarith
  have hexp : Real.exp (-(l ^ 2 / (4 * t))) ≤ Real.exp (c ^ 2 * t) * Real.exp (-c * l) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hsq
  have hpos_const :
      0 ≤ 2 / (Real.sqrt (4 * Real.pi * t) * (1 - Real.exp (-(δ ^ 2 / (4 * t))))) := by
    have h1 : Real.exp (-(δ ^ 2 / (4 * t))) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
    have h2 : 0 < 1 - Real.exp (-(δ ^ 2 / (4 * t))) := sub_pos.2 h1
    exact div_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) h2.le)
  calc hyperbolicHeatKernelGeodesic t l
      ≤ 2 / (Real.sqrt (4 * Real.pi * t) * (1 - Real.exp (-(δ ^ 2 / (4 * t))))) *
          Real.exp (-(l ^ 2 / (4 * t))) := hgauss
    _ ≤ 2 / (Real.sqrt (4 * Real.pi * t) * (1 - Real.exp (-(δ ^ 2 / (4 * t))))) *
          Real.exp (c ^ 2 * t) * Real.exp (-c * l) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hexp hpos_const

/-- The single-geodesic scalar heat kernel occurring in the standard Selberg trace formula for
the minimal Laplacian on `ℍ`, related to the conformal hyperbolic heat kernel by the factor
`exp(-t / 4)`. -/
noncomputable def selbergMinimalHeatKernelGeodesic (t l : ℝ) : ℝ :=
  Real.exp (-t / 4) * hyperbolicHeatKernelGeodesic t l

/-- Pointwise evaluation of `selbergMinimalHeatKernelGeodesic`. -/
@[simp, grind =]
theorem selbergMinimalHeatKernelGeodesic_apply (t l : ℝ) :
    selbergMinimalHeatKernelGeodesic t l =
      Real.exp (-(t / 4)) * hyperbolicHeatKernelGeodesic t l := by
  rw [selbergMinimalHeatKernelGeodesic, neg_div]

/-- Unapplied definitional unfolding of `selbergMinimalHeatKernelGeodesic`. -/
theorem selbergMinimalHeatKernelGeodesic_def :
    selbergMinimalHeatKernelGeodesic =
      fun t l ↦ Real.exp (-t / 4) * hyperbolicHeatKernelGeodesic t l := by
  funext t l
  rw [neg_div]
  exact selbergMinimalHeatKernelGeodesic_apply t l

/-- Removing the `exp(-t / 4)` factor from the standard Selberg trace-formula heat kernel
recovers the conformal hyperbolic heat kernel `K_h(t, l)`. -/
theorem hyperbolicHeatKernelGeodesic_eq_exp_mul_selbergMinimal (t l : ℝ) :
    hyperbolicHeatKernelGeodesic t l =
      Real.exp (t / 4) * selbergMinimalHeatKernelGeodesic t l := by
  rw [selbergMinimalHeatKernelGeodesic_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

/-! ### 2. Elementary Hyperbolic Ball-Volume Packing and Length-Spectrum Summability -/

private theorem exists_pos_orbit_dist_le (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)] :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, ∃ γ : Γ, dist (γ • z) UpperHalfPlane.I ≤ R := by
  let q : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk (MulAction.orbitRel Γ ℍ)
  let U : ℕ → Set (MulAction.orbitRel.Quotient Γ ℍ) :=
    fun n ↦ q '' Metric.ball UpperHalfPlane.I (n : ℝ)
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    rw [isOpen_coinduced]
    have hpre : q ⁻¹' U n =
        ⋃ γ : Γ, (fun z : ℍ ↦ (γ : PSL(2, ℝ))⁻¹ • z) ⁻¹'
          Metric.ball UpperHalfPlane.I (n : ℝ) := by
      ext z
      simp only [mem_preimage, mem_image, mem_iUnion, U]
      constructor
      · rintro ⟨w, hw, heq⟩
        obtain ⟨γ, hγ⟩ := Quotient.exact heq
        refine ⟨γ⁻¹, ?_⟩
        simpa only [Subgroup.coe_inv, inv_inv, ← Subgroup.smul_def, hγ] using hw
      · rintro ⟨γ, hz⟩
        refine ⟨(γ : PSL(2, ℝ))⁻¹ • z, hz, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
        change (γ⁻¹ : Γ) • z = (γ : PSL(2, ℝ))⁻¹ • z
        rfl
    change IsOpen (q ⁻¹' U n)
    rw [hpre]
    exact isOpen_iUnion fun γ ↦
      isOpen_ball.preimage (isometry_smul ℍ (γ : PSL(2, ℝ))⁻¹).continuous
  have hU_cov : (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) ⊆ ⋃ n : ℕ, U n := by
    intro p _
    obtain ⟨z, rfl⟩ := Quotient.exists_rep p
    refine mem_iUnion.2 ⟨⌈dist z UpperHalfPlane.I⌉₊ + 1, z, ?_, rfl⟩
    rw [Metric.mem_ball]
    calc dist z UpperHalfPlane.I ≤ (⌈dist z UpperHalfPlane.I⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈dist z UpperHalfPlane.I⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  refine ⟨((t.sup id : ℕ) : ℝ) + 1, by positivity, fun z ↦ ?_⟩
  have hmem : q z ∈ ⋃ n ∈ t, U n := ht (mem_univ _)
  simp only [mem_iUnion, mem_image, U] at hmem
  obtain ⟨n, hnt, w, hw, heq⟩ := hmem
  obtain ⟨γ, hγ⟩ := Quotient.exact heq
  refine ⟨γ, ?_⟩
  have hle : (n : ℝ) ≤ (t.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hnt
  have hγ' : γ • z = w := hγ
  rw [hγ']
  linarith [Metric.mem_ball.1 hw]

private theorem volume_ball_I_le {M : ℝ} (hM : 0 < M) :
    volume (Metric.ball UpperHalfPlane.I M) ≤ ENNReal.ofReal (8 * Real.exp (2 * M)) := by
  have hexp_pos : 0 < 2 * Real.exp M := by positivity
  have hsub :
      Metric.ball UpperHalfPlane.I M ⊆
        {z : ℍ | z.re ∈ Set.Icc (-(2 * Real.exp M)) (2 * Real.exp M) ∧
          (2 * Real.exp M)⁻¹ < z.im} := by
    intro z hz
    rw [Metric.mem_ball] at hz
    have hcosh_le : Real.cosh (dist z UpperHalfPlane.I) ≤ Real.exp M := by
      have h1 : Real.cosh (dist z UpperHalfPlane.I) ≤ Real.cosh M :=
        Real.cosh_le_cosh.2 (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hM]; exact hz.le)
      have h2 : Real.cosh M ≤ Real.exp M := by
        rw [Real.cosh_eq]
        have hexp_neg : Real.exp (-M) ≤ Real.exp M := Real.exp_le_exp.2 (by linarith)
        linarith
      exact h1.trans h2
    have hcosh_eq :
        Real.cosh (dist z UpperHalfPlane.I) = (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := by
      rw [UpperHalfPlane.cosh_dist']
      simp
    rw [hcosh_eq] at hcosh_le
    have hy : 0 < z.im := z.im_pos
    have hquad : z.re ^ 2 + z.im ^ 2 + 1 ≤ 2 * z.im * Real.exp M := by
      have := (div_le_iff₀ (mul_pos zero_lt_two hy)).1 hcosh_le
      linarith
    have him_low : (2 * Real.exp M)⁻¹ < z.im := by
      rw [inv_lt_iff_one_lt_mul₀ hexp_pos]
      nlinarith [sq_nonneg z.re, sq_pos_of_pos hy]
    have him_high : z.im ≤ 2 * Real.exp M := by
      nlinarith [sq_nonneg z.re]
    have hre_sq : z.re ^ 2 ≤ (2 * Real.exp M) ^ 2 := by
      have h1 : z.re ^ 2 ≤ 2 * z.im * Real.exp M := by nlinarith [sq_nonneg z.im]
      have h2 : 2 * z.im * Real.exp M ≤ (2 * Real.exp M) ^ 2 := by
        nlinarith [Real.exp_pos M]
      exact h1.trans h2
    have hre_abs : |z.re| ≤ 2 * Real.exp M := by
      have h := sq_le_sq.1 hre_sq
      rwa [abs_of_pos hexp_pos] at h
    exact ⟨abs_le.1 hre_abs, him_low⟩
  calc volume (Metric.ball UpperHalfPlane.I M)
      ≤ volume {z : ℍ | z.re ∈ Set.Icc (-(2 * Real.exp M)) (2 * Real.exp M) ∧
          (2 * Real.exp M)⁻¹ < z.im} := measure_mono hsub
    _ = volume (Set.Icc (-(2 * Real.exp M)) (2 * Real.exp M)) *
          ENNReal.ofReal ((2 * Real.exp M)⁻¹)⁻¹ :=
        UpperHalfPlane.volume_setOf_re_mem_and_lt_im _ (inv_pos.2 hexp_pos)
    _ = ENNReal.ofReal (8 * Real.exp (2 * M)) := by
        rw [Real.volume_Icc, inv_inv, ← ENNReal.ofReal_mul (by linarith [Real.exp_pos M])]
        congr 1
        have hexp2 : Real.exp (2 * M) = Real.exp M * Real.exp M := by
          rw [two_mul, Real.exp_add]
        linarith

private theorem card_finset_orbit_dist_le {Γ : Subgroup PSL(2, ℝ)}
    {δ : ℝ} (hδ : 0 < δ) (hsyst : ∀ γ : Γ, γ ≠ 1 → ∀ z : ℍ, δ ≤ dist z (γ • z))
    {L : ℝ} (hL : 0 ≤ L) (F : Finset Γ)
    (hF : ∀ γ ∈ F, dist UpperHalfPlane.I (γ • UpperHalfPlane.I) ≤ L) :
    (F.card : ℝ) * (volume (Metric.ball UpperHalfPlane.I (δ / 2))).toReal ≤
      8 * Real.exp (2 * (L + δ / 2)) := by
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let B : Γ → Set ℍ := fun γ ↦ (γ : PSL(2, ℝ)) • Metric.ball UpperHalfPlane.I r
  have hB_meas : ∀ γ : Γ, MeasurableSet (B γ) := fun γ ↦ by
    have hpre : B γ = (fun z : ℍ ↦ (γ : PSL(2, ℝ))⁻¹ • z) ⁻¹'
        Metric.ball UpperHalfPlane.I r := by
      ext z
      simp [B]
    rw [hpre]
    exact (isOpen_ball.preimage (isometry_smul ℍ (γ : PSL(2, ℝ))⁻¹).continuous).measurableSet
  have hB_disj : Set.PairwiseDisjoint (F : Set Γ) B := by
    intro γ₁ _ γ₂ _ hne
    change Disjoint (B γ₁) (B γ₂)
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rw [Set.mem_smul_set_iff_inv_smul_mem, Metric.mem_ball] at hw₁ hw₂
    have hd₁ : dist w ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) < r := by
      rw [← dist_smul (γ₁ : PSL(2, ℝ))⁻¹, inv_smul_smul]
      exact hw₁
    have hd₂ : dist w ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) < r := by
      rw [← dist_smul (γ₂ : PSL(2, ℝ))⁻¹, inv_smul_smul]
      exact hw₂
    have htri :
        dist ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) < δ := by
      have h1 := dist_triangle ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) w
        ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I)
      rw [dist_comm ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I) w] at h1
      dsimp [r] at hd₁ hd₂
      linarith
    have hinv_ne : γ₁⁻¹ * γ₂ ≠ 1 := fun h ↦ hne (inv_mul_eq_one.1 h)
    have hs := hsyst (γ₁⁻¹ * γ₂) hinv_ne UpperHalfPlane.I
    have hd_eq :
        dist UpperHalfPlane.I ((γ₁⁻¹ * γ₂) • UpperHalfPlane.I) =
          dist ((γ₁ : PSL(2, ℝ)) • UpperHalfPlane.I)
            ((γ₂ : PSL(2, ℝ)) • UpperHalfPlane.I) := by
      rw [Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv, ← dist_smul (γ₁ : PSL(2, ℝ)),
        ← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
    linarith
  have hB_sub : (⋃ γ ∈ F, B γ) ⊆ Metric.ball UpperHalfPlane.I (L + r) := by
    intro w hw
    simp only [mem_iUnion, exists_prop] at hw
    rcases hw with ⟨γ, hγF, hw⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem, Metric.mem_ball] at hw
    rw [Metric.mem_ball]
    have hd₁ : dist w ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) < r := by
      rw [← dist_smul (γ : PSL(2, ℝ))⁻¹, inv_smul_smul]
      exact hw
    have hd₂ : dist ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ L := by
      rw [dist_comm]
      exact hF γ hγF
    linarith [dist_triangle w ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I]
  have hvol_eq : ∀ γ : Γ, volume (B γ) = volume (Metric.ball UpperHalfPlane.I r) :=
    fun γ ↦ MeasureTheory.measure_smul (volume : Measure ℍ) (γ : PSL(2, ℝ)) _
  have hM : 0 < L + r := by linarith
  have hle_enn :
      (F.card : ℝ≥0∞) * volume (Metric.ball UpperHalfPlane.I r) ≤
        ENNReal.ofReal (8 * Real.exp (2 * (L + r))) := by
    calc (F.card : ℝ≥0∞) * volume (Metric.ball UpperHalfPlane.I r)
        = ∑ γ ∈ F, volume (B γ) := by simp [hvol_eq]
      _ = volume (⋃ γ ∈ F, B γ) := (measure_biUnion_finset hB_disj fun γ _ ↦ hB_meas γ).symm
      _ ≤ volume (Metric.ball UpperHalfPlane.I (L + r)) := measure_mono hB_sub
      _ ≤ ENNReal.ofReal (8 * Real.exp (2 * (L + r))) := volume_ball_I_le hM
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  simpa using htoReal

private theorem summable_exp_neg_mul_orbit_dist (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {c : ℝ} (hc : 2 < c) :
    Summable fun γ : Γ ↦ Real.exp (-c * dist UpperHalfPlane.I (γ • UpperHalfPlane.I)) := by
  obtain ⟨δ, hδ, hsyst⟩ := IsCocompactTorsionFree.exists_pos_systole Γ
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  set v₀ : ℝ := (volume (Metric.ball UpperHalfPlane.I r)).toReal
  have hv_ne_zero : volume (Metric.ball UpperHalfPlane.I r) ≠ 0 :=
    isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hr)
  have hv_lt_top : volume (Metric.ball UpperHalfPlane.I r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall UpperHalfPlane.I r).measure_lt_top
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos hv_ne_zero hv_lt_top.ne
  set C₀ : ℝ := 8 * Real.exp (2 * (1 + r)) / v₀
  set q : ℝ := Real.exp (2 - c)
  have hq_nonneg : 0 ≤ q := Real.exp_nonneg _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine summable_of_sum_le (fun _ ↦ Real.exp_nonneg _)
    (c := C₀ / (1 - q)) fun F ↦ ?_
  let φ : Γ → ℕ := fun γ ↦ ⌊dist UpperHalfPlane.I (γ • UpperHalfPlane.I)⌋₊
  let N : ℕ := F.sup φ + 1
  have hmaps : ∀ γ ∈ F, φ γ ∈ Finset.range N := fun γ hγ ↦ by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup hγ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ k ∈ Finset.range N,
      ∑ γ ∈ F with φ γ = k, Real.exp (-c * dist UpperHalfPlane.I (γ • UpperHalfPlane.I)) ≤
        C₀ * q ^ k := by
    intro k _
    set Fk : Finset Γ := {γ ∈ F | φ γ = k}
    have hFk_dist_low : ∀ γ ∈ Fk, (k : ℝ) ≤ dist UpperHalfPlane.I (γ • UpperHalfPlane.I) := by
      intro γ hγ
      have hφ : φ γ = k := (Finset.mem_filter.1 hγ).2
      rw [← hφ]
      exact Nat.floor_le dist_nonneg
    have hFk_dist_high :
        ∀ γ ∈ Fk, dist UpperHalfPlane.I (γ • UpperHalfPlane.I) ≤ (k : ℝ) + 1 := by
      intro γ hγ
      have hφ : φ γ = k := (Finset.mem_filter.1 hγ).2
      rw [← hφ]
      exact (Nat.lt_floor_add_one _).le
    have hcard_mul := card_finset_orbit_dist_le hδ hsyst (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
      Fk hFk_dist_high
    have hcard : (Fk.card : ℝ) ≤ C₀ * Real.exp (2 * (k : ℝ)) := by
      calc (Fk.card : ℝ)
          ≤ 8 * Real.exp (2 * ((k : ℝ) + 1 + r)) / v₀ := (le_div_iff₀ hv₀_pos).2 hcard_mul
        _ = C₀ * Real.exp (2 * (k : ℝ)) := by
            have hexp :
                Real.exp (2 * ((k : ℝ) + 1 + r)) =
                  Real.exp (2 * (1 + r)) * Real.exp (2 * (k : ℝ)) := by
              rw [← Real.exp_add]
              ring_nf
            rw [hexp]
            dsimp [C₀]
            ring
    calc ∑ γ ∈ Fk, Real.exp (-c * dist UpperHalfPlane.I (γ • UpperHalfPlane.I))
        ≤ ∑ _γ ∈ Fk, Real.exp (-c * (k : ℝ)) := by
          refine Finset.sum_le_sum fun γ hγ ↦ Real.exp_le_exp.2 ?_
          have hd := hFk_dist_low γ hγ
          have hc0 : 0 < c := by linarith
          nlinarith
      _ = (Fk.card : ℝ) * Real.exp (-c * (k : ℝ)) := by simp
      _ ≤ C₀ * Real.exp (2 * (k : ℝ)) * Real.exp (-c * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = C₀ * q ^ k := by
          rw [mul_assoc, ← Real.exp_add]
          dsimp [q]
          rw [← Real.exp_nat_mul]
          congr 2
          ring
  calc ∑ k ∈ Finset.range N,
        ∑ γ ∈ F with φ γ = k, Real.exp (-c * dist UpperHalfPlane.I (γ • UpperHalfPlane.I))
      ≤ ∑ k ∈ Finset.range N, C₀ * q ^ k := Finset.sum_le_sum hshell
    _ = C₀ * ∑ k ∈ Finset.range N, q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * ∑' k : ℕ, q ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (summable_geometric_of_lt_one hq_nonneg hq_lt).sum_le_tsum (Finset.range N)
          fun _ _ ↦ pow_nonneg hq_nonneg _
    _ = C₀ / (1 - q) := by
        rw [tsum_geometric_of_lt_one hq_nonneg hq_lt, div_eq_mul_inv]

private theorem exists_conj_rep_orbit_dist_le {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {R : ℝ}
    (hcov : ∀ z : ℍ, ∃ g : Γ, dist (g • z) UpperHalfPlane.I ≤ R)
    (P : PrimitiveGeodesic Γ) :
    ∃ η : Γ, ConjClasses.mk η = P.1 ∧
      dist UpperHalfPlane.I (η • UpperHalfPlane.I) ≤ 2 * R + P.length := by
  obtain ⟨γ, hγ, hP⟩ := P.exists_rep
  have hlen : P.length = translationLength (γ : PSL(2, ℝ)) := by
    rw [hP, PrimitiveGeodesic.length_mkOfElement]
  have hmk : P.1 = ConjClasses.mk γ := congrArg Subtype.val hP
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
  have htr := IsCocompactTorsionFree.two_lt_abs_trace_of_ne_one hγ.1 hA
  obtain ⟨σ, s, -, hAs⟩ := TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
  have hγs : (γ : PSL(2, ℝ)) = σ * ((Matrix.SpecialLinearGroup.dilation s : SL(2, ℝ)) :
      PSL(2, ℝ)) * σ⁻¹ :=
    hA.symm.trans hAs
  have hlen_abs : P.length = |s| := by
    rw [hlen, hγs, translationLength_conj_dilation]
  set z₀ : ℍ := σ • UpperHalfPlane.I
  have hdist_z₀ : dist z₀ (γ • z₀) = P.length := by
    rw [Subgroup.smul_def, hγs, hlen_abs, dist_comm,
      Matrix.SpecialLinearGroup.dist_conj_dilation_smul_smul_I]
  obtain ⟨g, hg⟩ := hcov z₀
  refine ⟨g * γ * g⁻¹, ?_, ?_⟩
  · rw [hmk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨g⁻¹, by group⟩
  · have hsmul_eq : (g * γ * g⁻¹) • (g • z₀) = g • (γ • z₀) := by
      rw [mul_smul, mul_smul, inv_smul_smul]
    have hd1 : dist UpperHalfPlane.I (g • z₀) ≤ R := by rwa [dist_comm]
    have hd2 : dist (g • z₀) ((g * γ * g⁻¹) • (g • z₀)) = P.length := by
      rw [hsmul_eq, Subgroup.smul_def g, Subgroup.smul_def g, dist_smul, hdist_z₀]
    have hd3 : dist ((g * γ * g⁻¹) • (g • z₀)) ((g * γ * g⁻¹) • UpperHalfPlane.I) ≤ R := by
      rw [Subgroup.smul_def (g * γ * g⁻¹), Subgroup.smul_def (g * γ * g⁻¹), dist_smul]
      exact hg
    linarith [dist_triangle4 UpperHalfPlane.I (g • z₀) ((g * γ * g⁻¹) • (g • z₀))
      ((g * γ * g⁻¹) • UpperHalfPlane.I)]

/-- **Exponential length-spectrum summability on compact hyperbolic surfaces.** For any
cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` and any `c > 2`, the series
`∑_P exp(-c * P.length)` over primitive closed geodesics converges absolutely under standard
Lean axioms. -/
theorem summable_exp_neg_mul_length (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {c : ℝ} (hc : 2 < c) :
    Summable fun P : PrimitiveGeodesic Γ ↦ Real.exp (-c * P.length) := by
  obtain ⟨R, _, hcov⟩ := exists_pos_orbit_dist_le Γ
  choose η hη_mk hη_dist using exists_conj_rep_orbit_dist_le hcov
  have hη_inj : Function.Injective η := by
    intro P₁ P₂ hEq
    apply Subtype.ext
    rw [← hη_mk P₁, ← hη_mk P₂, hEq]
  have hsum_η :
      Summable fun P : PrimitiveGeodesic Γ ↦
        Real.exp (2 * c * R) *
          Real.exp (-c * dist UpperHalfPlane.I (η P • UpperHalfPlane.I)) :=
    ((summable_exp_neg_mul_orbit_dist Γ hc).comp_injective hη_inj).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun P ↦ ?_) hsum_η
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hd := hη_dist P
  have hc0 : 0 < c := by linarith
  nlinarith

/-- Specialization of exponential length-spectrum summability to `c = 3`:
`∑_P exp(-3 * P.length)` converges for every cocompact torsion-free Fuchsian group `Γ`. -/
theorem summable_exp_neg_three_mul_length (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ] :
    Summable fun P : PrimitiveGeodesic Γ ↦ Real.exp (-3 * P.length) :=
  summable_exp_neg_mul_length Γ (by norm_num)

/-! ### 3. Total Conformal Hyperbolic Heat Kernel on Compact Surfaces `Γ \ ℍ` -/

/-- The total conformal hyperbolic heat kernel `K_h(t)` on a hyperbolic surface `Γ \ ℍ`, summed
over all primitive closed geodesics `P : PrimitiveGeodesic Γ`. -/
noncomputable def hyperbolicHeatKernelSurface (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) : ℝ :=
  ∑' P : PrimitiveGeodesic Γ, hyperbolicHeatKernelGeodesic t P.length

/-- Series expansion of `hyperbolicHeatKernelSurface Γ t` over primitive closed geodesics. -/
theorem hyperbolicHeatKernelSurface_eq_tsum (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) :
    hyperbolicHeatKernelSurface Γ t =
      ∑' P : PrimitiveGeodesic Γ, hyperbolicHeatKernelGeodesic t P.length := by
  rw [hyperbolicHeatKernelSurface]

/-- Unapplied definitional unfolding of `hyperbolicHeatKernelSurface`. -/
theorem hyperbolicHeatKernelSurface_def (Γ : Subgroup PSL(2, ℝ)) :
    hyperbolicHeatKernelSurface Γ =
      fun t ↦ ∑' P : PrimitiveGeodesic Γ, hyperbolicHeatKernelGeodesic t P.length := by
  funext t
  exact hyperbolicHeatKernelSurface_eq_tsum Γ t

/-- Vanishing of `hyperbolicHeatKernelSurface` at `t = 0`. -/
@[simp, grind =]
theorem hyperbolicHeatKernelSurface_zero (Γ : Subgroup PSL(2, ℝ)) :
    hyperbolicHeatKernelSurface Γ 0 = 0 := by
  simp [hyperbolicHeatKernelSurface_eq_tsum]

/-- **Absolute convergence of the prime-geodesic heat kernel on a compact hyperbolic surface.**
For every cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` and every `0 < t`, the series
`P ↦ hyperbolicHeatKernelGeodesic t P.length` is summable. -/
theorem summable_hyperbolicHeatKernelGeodesic (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {t : ℝ} (ht : 0 < t) :
    Summable fun P : PrimitiveGeodesic Γ ↦ hyperbolicHeatKernelGeodesic t P.length := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  refine Summable.of_nonneg_of_le
    (fun P ↦ hyperbolicHeatKernelGeodesic_nonneg ht.le P.length_pos.le)
    (fun P ↦ hyperbolicHeatKernelGeodesic_le_exp_linear ht hδ (hsyst P) 3) ?_
  exact (summable_exp_neg_three_mul_length Γ).mul_left _

/-- **Joint summability on `PrimitiveGeodesic Γ × ℕ`.** For `0 < t`, the double family
`(P, n) ↦ hyperbolicHeatKernelTerm t P.length n` is summable on the product type, justifying
arbitrary rearrangement and interchange of the geodesic and multiple sums. -/
theorem summable_prod_hyperbolicHeatKernelTerm (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {t : ℝ} (ht : 0 < t) :
    Summable fun p : PrimitiveGeodesic Γ × ℕ ↦ hyperbolicHeatKernelTerm t p.1.length p.2 := by
  have hnonneg : (0 : PrimitiveGeodesic Γ × ℕ → ℝ) ≤ fun p ↦
      hyperbolicHeatKernelTerm t p.1.length p.2 := fun p ↦
    hyperbolicHeatKernelTerm_nonneg ht.le p.1.length_pos.le p.2
  have h1 : ∀ P : PrimitiveGeodesic Γ,
      Summable fun n : ℕ ↦ hyperbolicHeatKernelTerm t P.length n :=
    fun P ↦ summable_hyperbolicHeatKernelTerm ht P.length_pos
  have h2 : Summable fun P : PrimitiveGeodesic Γ ↦
      ∑' n : ℕ, hyperbolicHeatKernelTerm t P.length n := by
    have hfun :
        (fun P : PrimitiveGeodesic Γ ↦ ∑' n : ℕ, hyperbolicHeatKernelTerm t P.length n) =
          fun P : PrimitiveGeodesic Γ ↦ hyperbolicHeatKernelGeodesic t P.length := by
      funext P
      exact (hyperbolicHeatKernelGeodesic_eq_tsum t P.length).symm
    rw [hfun]
    exact summable_hyperbolicHeatKernelGeodesic Γ ht
  exact (summable_prod_of_nonneg hnonneg).2 ⟨h1, h2⟩

/-- Product-sum representation of `hyperbolicHeatKernelSurface Γ t` for `0 < t`. -/
theorem hyperbolicHeatKernelSurface_eq_tsum_prod (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {t : ℝ} (ht : 0 < t) :
    hyperbolicHeatKernelSurface Γ t =
      ∑' p : PrimitiveGeodesic Γ × ℕ, hyperbolicHeatKernelTerm t p.1.length p.2 := by
  let g : PrimitiveGeodesic Γ → ℕ → ℝ := fun P n ↦ hyperbolicHeatKernelTerm t P.length n
  have hprod : Summable (Function.uncurry g) :=
    summable_prod_hyperbolicHeatKernelTerm Γ ht
  have h1 : ∀ P : PrimitiveGeodesic Γ, Summable (g P) :=
    fun P ↦ summable_hyperbolicHeatKernelTerm ht P.length_pos
  have htsum : (∑' p : PrimitiveGeodesic Γ × ℕ, Function.uncurry g p) = ∑' (P) (n), g P n :=
    hprod.tsum_prod_uncurry h1
  rw [hyperbolicHeatKernelSurface_eq_tsum]
  change (∑' P : PrimitiveGeodesic Γ, hyperbolicHeatKernelGeodesic t P.length) =
    ∑' p : PrimitiveGeodesic Γ × ℕ, Function.uncurry g p
  rw [htsum]
  refine tsum_congr fun P ↦ ?_
  exact hyperbolicHeatKernelGeodesic_eq_tsum t P.length

/-- **Fubini interchange of geodesic and multiple sums** for `hyperbolicHeatKernelSurface Γ t`
when `0 < t`. -/
theorem hyperbolicHeatKernelSurface_eq_tsum_comm (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {t : ℝ} (ht : 0 < t) :
    hyperbolicHeatKernelSurface Γ t =
      ∑' n : ℕ, ∑' P : PrimitiveGeodesic Γ, hyperbolicHeatKernelTerm t P.length n := by
  have hprod :
      Summable (Function.uncurry fun P : PrimitiveGeodesic Γ ↦ fun n : ℕ ↦
        hyperbolicHeatKernelTerm t P.length n) :=
    summable_prod_hyperbolicHeatKernelTerm Γ ht
  have hcomm :
      (∑' (n : ℕ) (P : PrimitiveGeodesic Γ), hyperbolicHeatKernelTerm t P.length n) =
        ∑' (P : PrimitiveGeodesic Γ) (n : ℕ), hyperbolicHeatKernelTerm t P.length n :=
    hprod.tsum_comm
  have hfun :
      (fun P : PrimitiveGeodesic Γ ↦ hyperbolicHeatKernelGeodesic t P.length) =
        fun P : PrimitiveGeodesic Γ ↦ ∑' n : ℕ, hyperbolicHeatKernelTerm t P.length n := by
    funext P
    exact hyperbolicHeatKernelGeodesic_eq_tsum t P.length
  rw [hyperbolicHeatKernelSurface_eq_tsum, hfun, ← hcomm]

/-- Factored prefactor form `(4πt)^{-1/2} ∑_P l(P) ∑_n exp(-((n+1)l(P))^2/(4t)) / (2 sinh(...))`
matching the displayed total heat-kernel formula in the source text. -/
theorem hyperbolicHeatKernelSurface_eq_prefactor_mul_tsum (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) :
    hyperbolicHeatKernelSurface Γ t =
      (Real.sqrt (4 * Real.pi * t))⁻¹ *
        ∑' P : PrimitiveGeodesic Γ,
          P.length *
            ∑' n : ℕ,
              Real.exp (-(((n + 1 : ℝ) * P.length) ^ 2 / (4 * t))) /
                (2 * Real.sinh (((n + 1 : ℝ) * P.length) / 2)) := by
  rw [hyperbolicHeatKernelSurface_eq_tsum]
  have hfun :
      (fun P : PrimitiveGeodesic Γ ↦ hyperbolicHeatKernelGeodesic t P.length) =
        fun P : PrimitiveGeodesic Γ ↦
          (Real.sqrt (4 * Real.pi * t))⁻¹ *
            (P.length *
              ∑' n : ℕ,
                Real.exp (-(((n + 1 : ℝ) * P.length) ^ 2 / (4 * t))) /
                  (2 * Real.sinh (((n + 1 : ℝ) * P.length) / 2))) := by
    funext P
    rw [hyperbolicHeatKernelGeodesic_eq_prefactor_mul_tsum]
    ring
  rw [hfun, tsum_mul_left]

/-- **Strict positivity of the total conformal hyperbolic heat kernel** on any compact
hyperbolic surface `Γ \ ℍ` for `0 < t`. -/
theorem hyperbolicHeatKernelSurface_pos (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {t : ℝ} (ht : 0 < t) :
    0 < hyperbolicHeatKernelSurface Γ t := by
  obtain ⟨P₀⟩ := PrimitiveGeodesic.nonempty (Γ := Γ)
  rw [hyperbolicHeatKernelSurface_eq_tsum]
  exact lt_of_lt_of_le (hyperbolicHeatKernelGeodesic_pos ht P₀.length_pos)
    ((summable_hyperbolicHeatKernelGeodesic Γ ht).le_tsum P₀ fun P _ ↦
      hyperbolicHeatKernelGeodesic_nonneg ht.le P.length_pos.le)

/-- Summability of the Selberg minimal geodesic heat kernel over `PrimitiveGeodesic Γ` for
`0 < t`. -/
theorem summable_selbergMinimalHeatKernelGeodesic (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {t : ℝ} (ht : 0 < t) :
    Summable fun P : PrimitiveGeodesic Γ ↦ selbergMinimalHeatKernelGeodesic t P.length := by
  simp only [selbergMinimalHeatKernelGeodesic_apply]
  exact (summable_hyperbolicHeatKernelGeodesic Γ ht).mul_left _

/-- Surface-level Selberg trace-formula bridge: removing `exp(-t / 4)` from the total minimal
Selberg geodesic heat kernel gives `hyperbolicHeatKernelSurface Γ t`. -/
theorem hyperbolicHeatKernelSurface_eq_exp_mul_tsum_selbergMinimal (Γ : Subgroup PSL(2, ℝ))
    (t : ℝ) :
    hyperbolicHeatKernelSurface Γ t =
      Real.exp (t / 4) *
        ∑' P : PrimitiveGeodesic Γ, selbergMinimalHeatKernelGeodesic t P.length := by
  simp only [selbergMinimalHeatKernelGeodesic_apply]
  rw [tsum_mul_left, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    hyperbolicHeatKernelSurface_eq_tsum]

/-! ### 4. Boundary Sharpness and Concrete Genus-2 Surface Instantiation -/

/-- For the trivial group `⊥ ≤ PSL(2, ℝ)` (which fails cocompactness and has no primitive closed
geodesics), `hyperbolicHeatKernelSurface ⊥ t = 0` for all `t`, demonstrating that cocompactness
is essential for strict positivity `0 < hyperbolicHeatKernelSurface Γ t`. -/
@[simp, grind =]
theorem hyperbolicHeatKernelSurface_bot (t : ℝ) :
    hyperbolicHeatKernelSurface (⊥ : Subgroup PSL(2, ℝ)) t = 0 := by
  rw [hyperbolicHeatKernelSurface_eq_tsum]
  exact tsum_empty

/-- **Concrete intended-domain non-vacuity on the explicit genus-`2` hyperbolic surface group.**
Instantiates all summability, Fubini-interchange, positivity, and Selberg-factor properties on
`TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl` under standard Lean axioms. -/
theorem genusTwoSurface_heatKernel_nonvacuity {t : ℝ} (ht : 0 < t) :
    let Γ₂ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
    (Summable fun P : PrimitiveGeodesic Γ₂ ↦ Real.exp (-3 * P.length)) ∧
      (Summable fun P : PrimitiveGeodesic Γ₂ ↦ hyperbolicHeatKernelGeodesic t P.length) ∧
      (Summable fun p : PrimitiveGeodesic Γ₂ × ℕ ↦
        hyperbolicHeatKernelTerm t p.1.length p.2) ∧
      0 < hyperbolicHeatKernelSurface Γ₂ t ∧
      hyperbolicHeatKernelSurface Γ₂ t =
        ∑' n : ℕ, ∑' P : PrimitiveGeodesic Γ₂, hyperbolicHeatKernelTerm t P.length n ∧
      hyperbolicHeatKernelSurface Γ₂ t =
        Real.exp (t / 4) *
          ∑' P : PrimitiveGeodesic Γ₂, selbergMinimalHeatKernelGeodesic t P.length :=
  ⟨summable_exp_neg_three_mul_length _,
    summable_hyperbolicHeatKernelGeodesic _ ht,
    summable_prod_hyperbolicHeatKernelTerm _ ht,
    hyperbolicHeatKernelSurface_pos _ ht,
    hyperbolicHeatKernelSurface_eq_tsum_comm _ ht,
    hyperbolicHeatKernelSurface_eq_exp_mul_tsum_selbergMinimal _ t⟩

end Papers.arxiv_2402_04107
