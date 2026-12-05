module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rainey Lyons, Grigor Nika, Adrian Muntean,
   "A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation",
   arXiv:2404.03990, https://arxiv.org/abs/2404.03990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2404_03990.DiscreteScheme
public import Papers.arxiv_2404_03990.NonlocalEnergy
public import Papers.arxiv_2404_03990.PeriodicKernel

/-!
# Pseudo-Energy Stability and Semi-Discrete Free-Energy Dissipation

This module formalizes Section 3.4 (Theorem 3.2, Eqs. (18)--(21)) and Remark 3.1 (Theorem 3.3,
semi-discrete free-energy dissipation) of Rainey Lyons, Grigor Nika, and Adrian Muntean,
*A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation*
(`arXiv:2404.03990`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03990.IsSchemeStep.discreteInner_sub_chemPot_eq`: exact quadratic upwind
  dissipation identity for $\langle \rho^{k+1} - \rho^k, w^{k+1} \rangle_h$.
- `Papers.arxiv_2404_03990.IsSchemeStep.discreteInner_sub_chemPot_nonpos`: nonpositivity
  $\langle \rho^{k+1} - \rho^k, w^{k+1} \rangle_h \le 0$ (Eq. (20)).
- `Papers.arxiv_2404_03990.IsSchemeStep.pseudoEnergy_sub_le_sharp`,
  `IsSchemeStep.pseudoEnergy_sub_le_on`, `IsSchemeStep.pseudoEnergy_sub_le`,
  `IsSchemeStep.pseudoEnergy_sub_le_of_cellAvg`: discrete pseudo-energy stability inequality
  $\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k) - \hat{\mathcal{E}}_h(\rho^k, \rho^{k-1}) \le
  \|\rho^{k+1} - \rho^k\|_{\ell^2}^2$ (Theorem 3.2).
- `Papers.arxiv_2404_03990.semiDiscreteChemPot`, `IsSemiDiscreteStep`, `semiDiscreteFreeEnergy`,
  `semiDiscrete_hasDerivAt_freeEnergy`, `semiDiscrete_deriv_freeEnergy_nonpos`: semi-discrete
  (continuous-in-time) scheme and strict free-energy dissipation
  $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_h(t) \le 0$ (Remark 3.1, Theorem 3.3).

## Source correspondence

- Section 3.4, Eq. (20) (`\label{Eq:NegativeInnerPotential}`, lines 376--392):
  `IsSchemeStep.discreteInner_sub_chemPot_eq`,
  `IsSchemeStep.discreteInner_sub_chemPot_le_neg_min_sq`,
  `IsSchemeStep.discreteInner_sub_chemPot_nonpos`.
- Section 3.4, Theorem 3.2 and Eq. (21) (`\label{Eq:PsuEnergyDiff}`, lines 369--419):
  `IsSchemeStep.pseudoEnergy_sub_le_sharp`, `IsSchemeStep.pseudoEnergy_sub_le_on`,
  `IsSchemeStep.pseudoEnergy_sub_le`, `IsSchemeStep.pseudoEnergy_sub_le_of_cellAvg`.
- Section 3.4, Remark 3.1 / Theorem 3.3 (lines 421--440):
  `semiDiscreteChemPot`, `IsSemiDiscreteStep`, `semiDiscreteFreeEnergy`,
  `semiDiscrete_hasDerivAt_freeEnergy`, `semiDiscrete_deriv_freeEnergy_nonpos`.

## Formalization Notes

See `README.md#formalization-notes` and `SolvabilityAndBenchmarks.lean` for the exact kernel-mass
normalization
hypothesis $[J \star 1] \le 1$ (automatically satisfied by cell-averaged kernels via
`discreteKernelMass_cellAvgPeriodicKernel`) and convexity domain $S$ used in Theorem 3.2.
-/

public section

open scoped Topology

namespace Papers.arxiv_2404_03990

/-! ### Section 3.4: Chemical Potential Dissipation (Eq. (20)) -/

section ChemPotDissipation

variable {N : ℕ} [NeZero N]

/-- Exact upwind dissipation identity
$\langle \rho^{k+1} - \rho^k, w^{k+1} \rangle_h = -h^2 \Delta t
\sum_p (u_{x,p} F_{x,p} + u_{y,p} F_{y,p})$
for any step of the periodic finite-volume scheme with $\Delta t \ne 0$. -/
theorem IsSchemeStep.discreteInner_sub_chemPot_eq {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J ρ_curr ρ_next : Grid2D N → ℝ} (hdt : dt ≠ 0)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    discreteInner h (ρ_next - ρ_curr) (discreteChemPot h fc' fe' J ρ_next ρ_curr) =
      -(h ^ 2 * dt) *
        ((∑ p : Grid2D N,
          velX h (discreteChemPot h fc' fe' J ρ_next ρ_curr) p *
            fluxX β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p) +
        ∑ p : Grid2D N,
          velY h (discreteChemPot h fc' fe' J ρ_next ρ_curr) p *
            fluxY β h ρ_next (discreteChemPot h fc' fe' J ρ_next ρ_curr) p) := by
  set w := discreteChemPot h fc' fe' J ρ_next ρ_curr
  rw [discreteInner_def]
  have hterm : ∑ p : Grid2D N, (ρ_next - ρ_curr) p * w p =
      -dt * ∑ p : Grid2D N, fluxDiv β h ρ_next w p * w p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.sub_apply]
    rw [hstep.sub_eq hdt p]
    ring
  rw [hterm, sum_fluxDiv_mul_eq]
  ring

/-- Upwind quadratic dissipation lower bound on $\langle \rho^{k+1} - \rho^k, w^{k+1} \rangle_h$
for $\Delta t > 0$. -/
theorem IsSchemeStep.discreteInner_sub_chemPot_le_neg_min_sq {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J ρ_curr ρ_next : Grid2D N → ℝ} (hdt : 0 < dt)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    discreteInner h (ρ_next - ρ_curr) (discreteChemPot h fc' fe' J ρ_next ρ_curr) ≤
      -(h ^ 2 * dt) *
        ((∑ p : Grid2D N,
          min (splitMobility β (ρ_next p) (ρ_next (shiftX p)))
              (splitMobility β (ρ_next (shiftX p)) (ρ_next p)) *
            (velX h (discreteChemPot h fc' fe' J ρ_next ρ_curr) p) ^ 2) +
        ∑ p : Grid2D N,
          min (splitMobility β (ρ_next p) (ρ_next (shiftY p)))
              (splitMobility β (ρ_next (shiftY p)) (ρ_next p)) *
            (velY h (discreteChemPot h fc' fe' J ρ_next ρ_curr) p) ^ 2) := by
  set w := discreteChemPot h fc' fe' J ρ_next ρ_curr
  rw [hstep.discreteInner_sub_chemPot_eq hdt.ne']
  have hcoeff : 0 ≤ h ^ 2 * dt := by positivity
  have hx : ∑ p : Grid2D N,
      min (splitMobility β (ρ_next p) (ρ_next (shiftX p)))
          (splitMobility β (ρ_next (shiftX p)) (ρ_next p)) * (velX h w p) ^ 2 ≤
      ∑ p : Grid2D N, velX h w p * fluxX β h ρ_next w p := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [fluxX_def]
    exact min_splitMobility_mul_sq_le_mul_upwindFlux β _ _ _
  have hy : ∑ p : Grid2D N,
      min (splitMobility β (ρ_next p) (ρ_next (shiftY p)))
          (splitMobility β (ρ_next (shiftY p)) (ρ_next p)) * (velY h w p) ^ 2 ≤
      ∑ p : Grid2D N, velY h w p * fluxY β h ρ_next w p := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [fluxY_def]
    exact min_splitMobility_mul_sq_le_mul_upwindFlux β _ _ _
  have hsum := add_le_add hx hy
  nlinarith

/-- Nonpositivity of the chemical-potential pairing
$\langle \rho^{k+1} - \rho^k, w^{k+1} \rangle_h \le 0$ (Section 3.4, Eq. (20)) for any
$\beta \ge 0$ and $\Delta t > 0$. -/
theorem IsSchemeStep.discreteInner_sub_chemPot_nonpos {β dt h : ℝ} {fc' fe' : ℝ → ℝ}
    {J ρ_curr ρ_next : Grid2D N → ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    discreteInner h (ρ_next - ρ_curr) (discreteChemPot h fc' fe' J ρ_next ρ_curr) ≤ 0 := by
  set w := discreteChemPot h fc' fe' J ρ_next ρ_curr
  rw [hstep.discreteInner_sub_chemPot_eq hdt.ne']
  have hcoeff : 0 ≤ h ^ 2 * dt := by positivity
  have hx : 0 ≤ ∑ p : Grid2D N, velX h w p * fluxX β h ρ_next w p := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [fluxX_def]
    exact mul_upwindFlux_nonneg hβ _ _ _
  have hy : 0 ≤ ∑ p : Grid2D N, velY h w p * fluxY β h ρ_next w p := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [fluxY_def]
    exact mul_upwindFlux_nonneg hβ _ _ _
  nlinarith

end ChemPotDissipation

/-! ### Section 3.4: Convex Subgradient Inequality and Theorem 3.2 -/

section PseudoEnergyStability

/-- Supporting-hyperplane inequality for a convex function differentiable at $x \in S$:
$f(x) - f(y) \le f'(x) (x - y)$ for all $y \in S$. -/
theorem ConvexOn.sub_le_hasDerivAt_mul_sub {S : Set ℝ} {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ S f) {x y f'x : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hf : HasDerivAt f f'x x) :
    f x - f y ≤ f'x * (x - y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hslope : Filter.Tendsto (fun t : ℝ ↦ (f (x + t * (y - x)) - f x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (f'x * (y - x))) := by
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t * (y - x))) (f'x * (y - x)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t * (y - x)) (y - x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
        have hf0 : HasDerivAt f f'x (x + (0 : ℝ) * (y - x)) := by simpa using hf
        exact hf0.comp (0 : ℝ) hlin
      have hts := hcomp.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      simpa [div_eq_inv_mul] using hts
    have hle_eventually : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (f (x + t * (y - x)) - f x) / t ≤ f y - f x := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rcases ht with ⟨ht0, ht1⟩
      have hconv_t := hconv.2 hx hy (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
      simp only [smul_eq_mul] at hconv_t
      have heq_pt : (1 - t) * x + t * y = x + t * (y - x) := by ring
      rw [heq_pt] at hconv_t
      rw [div_le_iff₀ ht0]
      linarith
    have hlim_le : f'x * (y - x) ≤ f y - f x :=
      le_of_tendsto hslope hle_eventually
    linarith [show f'x * (x - y) = -(f'x * (y - x)) by ring]

variable {N : ℕ} [NeZero N]

/-- Sharp two-step pseudo-energy bound (Section 3.4, Theorem 3.2 with explicit kernel-mass
remainder):
$\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k) - \hat{\mathcal{E}}_h(\rho^k, \rho^{k-1}) \le
\|\rho^{k+1} - \rho^k\|_{\ell^2}^2 - (1 - [J \star 1]) \|\rho^k - \rho^{k-1}\|_{\ell^2}^2$. -/
theorem IsSchemeStep.pseudoEnergy_sub_le_sharp {β dt h : ℝ} {fc fe fc' fe' : ℝ → ℝ}
    {J ρ_prev ρ_curr ρ_next : Grid2D N → ℝ} {S : Set ℝ}
    (hβ : 0 ≤ β) (hdt : 0 < dt)
    (hJ_nonneg : ∀ q, 0 ≤ J q) (hJ_symm : IsSymmetricKernel J)
    (hfc_conv : ConvexOn ℝ S fc) (hfe_conv : ConvexOn ℝ S fe)
    (hcurr_mem : ∀ p, ρ_curr p ∈ S) (hnext_mem : ∀ p, ρ_next p ∈ S)
    (hfc_deriv : ∀ p, HasDerivAt fc (fc' (ρ_next p)) (ρ_next p))
    (hfe_deriv : ∀ p, HasDerivAt fe (fe' (ρ_curr p)) (ρ_curr p))
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    pseudoEnergy h fc fe J ρ_next ρ_curr - pseudoEnergy h fc fe J ρ_curr ρ_prev ≤
      (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 -
        (1 - discreteKernelMass h J) * (discreteL2Norm h (ρ_curr - ρ_prev)) ^ 2 := by
  set w := discreteChemPot h fc' fe' J ρ_next ρ_curr
  have hsum_eq :
      (h ^ 2 * ∑ p : Grid2D N, (fc (ρ_next p) - fe (ρ_next p) + (ρ_next p) ^ 2)) -
      (h ^ 2 * ∑ p : Grid2D N, (fc (ρ_curr p) - fe (ρ_curr p) + (ρ_curr p) ^ 2)) =
      h ^ 2 * ∑ p : Grid2D N,
        (fc (ρ_next p) - fc (ρ_curr p) - fe (ρ_next p) + fe (ρ_curr p) +
          (ρ_next p) ^ 2 - (ρ_curr p) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
    ring
  have hunpack :
      pseudoEnergy h fc fe J ρ_next ρ_curr - pseudoEnergy h fc fe J ρ_curr ρ_prev =
        (h ^ 2 * ∑ p : Grid2D N,
          (fc (ρ_next p) - fc (ρ_curr p) - fe (ρ_next p) + fe (ρ_curr p) +
            (ρ_next p) ^ 2 - (ρ_curr p) ^ 2)) +
        (-discreteInner h (circConv h J ρ_next) ρ_next +
          discreteInner h (circConv h J ρ_curr) ρ_curr) +
        (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 -
        (discreteL2Norm h (ρ_curr - ρ_prev)) ^ 2 +
        discreteInner h (circConv h J (ρ_next - ρ_curr)) (ρ_next - ρ_curr) -
        discreteInner h (circConv h J (ρ_curr - ρ_prev)) (ρ_curr - ρ_prev) := by
    simp only [pseudoEnergy_def, discreteFreeEnergy_def]
    linarith [hsum_eq]
  have hA : h ^ 2 * ∑ p : Grid2D N,
      (fc (ρ_next p) - fc (ρ_curr p) - fe (ρ_next p) + fe (ρ_curr p) +
        (ρ_next p) ^ 2 - (ρ_curr p) ^ 2) ≤
      discreteInner h (ρ_next - ρ_curr)
        (fun p ↦ fc' (ρ_next p) - fe' (ρ_curr p) + 2 * ρ_next p) := by
    rw [discreteInner_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (sq_nonneg h)
    have hfc_p : fc (ρ_next p) - fc (ρ_curr p) ≤ fc' (ρ_next p) * (ρ_next p - ρ_curr p) :=
      ConvexOn.sub_le_hasDerivAt_mul_sub hfc_conv (hnext_mem p) (hcurr_mem p) (hfc_deriv p)
    have hfe_p : fe (ρ_curr p) - fe (ρ_next p) ≤ fe' (ρ_curr p) * (ρ_curr p - ρ_next p) :=
      ConvexOn.sub_le_hasDerivAt_mul_sub hfe_conv (hcurr_mem p) (hnext_mem p) (hfe_deriv p)
    have hsq_p : (ρ_next p) ^ 2 - (ρ_curr p) ^ 2 ≤ 2 * ρ_next p * (ρ_next p - ρ_curr p) := by
      have hid : 2 * ρ_next p * (ρ_next p - ρ_curr p) - ((ρ_next p) ^ 2 - (ρ_curr p) ^ 2) =
          (ρ_next p - ρ_curr p) ^ 2 := by ring
      nlinarith [sq_nonneg (ρ_next p - ρ_curr p)]
    simp only [Pi.sub_apply]
    linarith [show fe' (ρ_curr p) * (ρ_curr p - ρ_next p) =
      -(fe' (ρ_curr p) * (ρ_next p - ρ_curr p)) by ring]
  have hB : -discreteInner h (circConv h J ρ_next) ρ_next +
      discreteInner h (circConv h J ρ_curr) ρ_curr =
      -discreteInner h (circConv h J (ρ_next - ρ_curr)) (ρ_next - ρ_curr) -
        2 * discreteInner h (circConv h J ρ_curr) (ρ_next - ρ_curr) :=
    neg_discreteInner_circConv_add_eq h hJ_symm ρ_next ρ_curr
  have hAB : discreteInner h (ρ_next - ρ_curr)
        (fun p ↦ fc' (ρ_next p) - fe' (ρ_curr p) + 2 * ρ_next p) -
      2 * discreteInner h (circConv h J ρ_curr) (ρ_next - ρ_curr) =
      discreteInner h (ρ_next - ρ_curr) w := by
    simp only [discreteInner_def, w, discreteChemPot_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hw_le : discreteInner h (ρ_next - ρ_curr) w ≤ 0 :=
    hstep.discreteInner_sub_chemPot_nonpos hβ hdt
  have hconv_prev : -discreteInner h (circConv h J (ρ_curr - ρ_prev)) (ρ_curr - ρ_prev) ≤
      discreteKernelMass h J * (discreteL2Norm h (ρ_curr - ρ_prev)) ^ 2 :=
    (neg_le_abs _).trans (abs_discreteInner_circConv_self_le h hJ_nonneg (ρ_curr - ρ_prev))
  calc
    pseudoEnergy h fc fe J ρ_next ρ_curr - pseudoEnergy h fc fe J ρ_curr ρ_prev
        ≤ discreteInner h (ρ_next - ρ_curr)
            (fun p ↦ fc' (ρ_next p) - fe' (ρ_curr p) + 2 * ρ_next p) +
          (-discreteInner h (circConv h J (ρ_next - ρ_curr)) (ρ_next - ρ_curr) -
            2 * discreteInner h (circConv h J ρ_curr) (ρ_next - ρ_curr)) +
          (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 -
          (discreteL2Norm h (ρ_curr - ρ_prev)) ^ 2 +
          discreteInner h (circConv h J (ρ_next - ρ_curr)) (ρ_next - ρ_curr) -
          discreteInner h (circConv h J (ρ_curr - ρ_prev)) (ρ_curr - ρ_prev) := by
      linarith [hunpack, hA, hB]
    _ = discreteInner h (ρ_next - ρ_curr) w + (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 -
          (discreteL2Norm h (ρ_curr - ρ_prev)) ^ 2 -
          discreteInner h (circConv h J (ρ_curr - ρ_prev)) (ρ_curr - ρ_prev) := by
      linarith [hAB]
    _ ≤ (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 -
          (1 - discreteKernelMass h J) * (discreteL2Norm h (ρ_curr - ρ_prev)) ^ 2 := by
      linarith [hw_le, hconv_prev]

/-- Theorem 3.2 (convex domain $S \subseteq \mathbb{R}$, e.g. $S = (-1, 1)$ for Flory-Huggins):
for any $\beta \ge 0$, $\Delta t > 0$, $h > 0$, nonnegative symmetric kernel $J$ with
$[J \star 1] \le 1$, and convex splitting $f = f_c - f_e$ on $S$,
$\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k) - \hat{\mathcal{E}}_h(\rho^k, \rho^{k-1}) \le
\|\rho^{k+1} - \rho^k\|_{\ell^2}^2$. -/
theorem IsSchemeStep.pseudoEnergy_sub_le_on {β dt h : ℝ} {fc fe fc' fe' : ℝ → ℝ}
    {J ρ_prev ρ_curr ρ_next : Grid2D N → ℝ} {S : Set ℝ}
    (hβ : 0 ≤ β) (hdt : 0 < dt)
    (hJ_nonneg : ∀ q, 0 ≤ J q) (hJ_symm : IsSymmetricKernel J)
    (hJ_mass : discreteKernelMass h J ≤ 1)
    (hfc_conv : ConvexOn ℝ S fc) (hfe_conv : ConvexOn ℝ S fe)
    (hcurr_mem : ∀ p, ρ_curr p ∈ S) (hnext_mem : ∀ p, ρ_next p ∈ S)
    (hfc_deriv : ∀ p, HasDerivAt fc (fc' (ρ_next p)) (ρ_next p))
    (hfe_deriv : ∀ p, HasDerivAt fe (fe' (ρ_curr p)) (ρ_curr p))
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    pseudoEnergy h fc fe J ρ_next ρ_curr - pseudoEnergy h fc fe J ρ_curr ρ_prev ≤
      (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 := by
  have hsharp := hstep.pseudoEnergy_sub_le_sharp hβ hdt hJ_nonneg hJ_symm hfc_conv hfe_conv
    hcurr_mem hnext_mem hfc_deriv hfe_deriv (ρ_prev := ρ_prev)
  have hrem : 0 ≤ (1 - discreteKernelMass h J) * (discreteL2Norm h (ρ_curr - ρ_prev)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Theorem 3.2 (global $\mathbb{R}$ formulation, e.g. for the Ginzburg-Landau potential):
$\hat{\mathcal{E}}_h(\rho^{k+1}, \rho^k) - \hat{\mathcal{E}}_h(\rho^k, \rho^{k-1}) \le
\|\rho^{k+1} - \rho^k\|_{\ell^2}^2$. -/
theorem IsSchemeStep.pseudoEnergy_sub_le {β dt h : ℝ} {fc fe fc' fe' : ℝ → ℝ}
    {J ρ_prev ρ_curr ρ_next : Grid2D N → ℝ}
    (hβ : 0 ≤ β) (hdt : 0 < dt)
    (hJ_nonneg : ∀ q, 0 ≤ J q) (hJ_symm : IsSymmetricKernel J)
    (hJ_mass : discreteKernelMass h J ≤ 1)
    (hfc_conv : ConvexOn ℝ Set.univ fc) (hfe_conv : ConvexOn ℝ Set.univ fe)
    (hfc_deriv : ∀ x, HasDerivAt fc (fc' x) x) (hfe_deriv : ∀ x, HasDerivAt fe (fe' x) x)
    (hstep : IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next) :
    pseudoEnergy h fc fe J ρ_next ρ_curr - pseudoEnergy h fc fe J ρ_curr ρ_prev ≤
      (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 :=
  hstep.pseudoEnergy_sub_le_on hβ hdt hJ_nonneg hJ_symm hJ_mass hfc_conv hfe_conv
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
    (fun p ↦ hfc_deriv (ρ_next p)) (fun p ↦ hfe_deriv (ρ_curr p))

/-- Theorem 3.2 specialized directly to the cell-averaged periodic discretization of any
continuum interaction kernel `IsInteractionKernel 2 J_cont` on a domain of side $N h \ge 2$,
automatically discharging symmetry, nonnegativity, and $[J_h \star 1] = 1$. -/
theorem IsSchemeStep.pseudoEnergy_sub_le_of_cellAvg {β dt h : ℝ} {fc fe fc' fe' : ℝ → ℝ}
    {J_cont : EuclideanSpace ℝ (Fin 2) → ℝ} {ρ_prev ρ_curr ρ_next : Grid2D N → ℝ} {S : Set ℝ}
    (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h) (hL : 2 ≤ N * h)
    (hJ : IsInteractionKernel 2 J_cont)
    (hfc_conv : ConvexOn ℝ S fc) (hfe_conv : ConvexOn ℝ S fe)
    (hcurr_mem : ∀ p, ρ_curr p ∈ S) (hnext_mem : ∀ p, ρ_next p ∈ S)
    (hfc_deriv : ∀ p, HasDerivAt fc (fc' (ρ_next p)) (ρ_next p))
    (hfe_deriv : ∀ p, HasDerivAt fe (fe' (ρ_curr p)) (ρ_curr p))
    (hstep : IsSchemeStep β dt h fc' fe' (cellAvgPeriodicKernel N h J_cont) ρ_curr ρ_next) :
    pseudoEnergy h fc fe (cellAvgPeriodicKernel N h J_cont) ρ_next ρ_curr -
        pseudoEnergy h fc fe (cellAvgPeriodicKernel N h J_cont) ρ_curr ρ_prev ≤
      (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 :=
  hstep.pseudoEnergy_sub_le_on hβ hdt
    (cellAvgPeriodicKernel_nonneg N h hJ.nonneg)
    (isSymmetricKernel_cellAvgPeriodicKernel hh hL hJ.support_subset hJ.even)
    (le_of_eq (discreteKernelMass_cellAvgPeriodicKernel hh hL hJ.support_subset hJ.integral_eq_one))
    hfc_conv hfe_conv hcurr_mem hnext_mem hfc_deriv hfe_deriv

end PseudoEnergyStability

/-! ### Remark 3.1 / Theorem 3.3: Semi-Discrete Free-Energy Dissipation -/

section SemiDiscrete

variable {N : ℕ} [NeZero N]

/-- Semi-discrete chemical potential $w_p(t) = f'(\rho_p(t)) + 2\rho_p(t) - 2(J \star \rho(t))_p$.
-/
noncomputable def semiDiscreteChemPot (h : ℝ) (f' : ℝ → ℝ)
    (J ρ : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  f' (ρ p) + 2 * ρ p - 2 * circConv h J ρ p

theorem semiDiscreteChemPot_def (h : ℝ) (f' : ℝ → ℝ) (J ρ : Grid2D N → ℝ) (p : Grid2D N) :
    semiDiscreteChemPot h f' J ρ p = f' (ρ p) + 2 * ρ p - 2 * circConv h J ρ p := by
  delta semiDiscreteChemPot; rfl

/-- Semi-discrete (continuous in time, upwind finite-volume in space) evolution equation
$\rho'_p(t) + (\nabla_h \cdot F(t))_p = 0$. -/
def IsSemiDiscreteStep (β h : ℝ) (f' : ℝ → ℝ) (J : Grid2D N → ℝ)
    (ρ ρ' : Grid2D N → ℝ) : Prop :=
  ∀ p : Grid2D N, ρ' p + fluxDiv β h ρ (semiDiscreteChemPot h f' J ρ) p = 0

theorem isSemiDiscreteStep_def (β h : ℝ) (f' : ℝ → ℝ) (J : Grid2D N → ℝ)
    (ρ ρ' : Grid2D N → ℝ) :
    IsSemiDiscreteStep β h f' J ρ ρ' =
      ∀ p : Grid2D N, ρ' p + fluxDiv β h ρ (semiDiscreteChemPot h f' J ρ) p = 0 := by
  delta IsSemiDiscreteStep; rfl

@[simp]
theorem isSemiDiscreteStep_iff {β h : ℝ} {f' : ℝ → ℝ} {J : Grid2D N → ℝ}
    {ρ ρ' : Grid2D N → ℝ} :
    IsSemiDiscreteStep β h f' J ρ ρ' ↔
      ∀ p : Grid2D N, ρ' p + fluxDiv β h ρ (semiDiscreteChemPot h f' J ρ) p = 0 := by
  delta IsSemiDiscreteStep; exact Iff.rfl

/-- Semi-discrete free energy functional
$\mathcal{E}_h(\rho(t)) = h^2 \sum_p [f(\rho_p(t)) + \rho_p(t)^2] -
\langle J \star \rho(t), \rho(t) \rangle_h$. -/
noncomputable def semiDiscreteFreeEnergy (h : ℝ) (f : ℝ → ℝ)
    (J ρ : Grid2D N → ℝ) : ℝ :=
  h ^ 2 * ∑ p : Grid2D N, (f (ρ p) + (ρ p) ^ 2) -
    discreteInner h (circConv h J ρ) ρ

theorem semiDiscreteFreeEnergy_def (h : ℝ) (f : ℝ → ℝ) (J ρ : Grid2D N → ℝ) :
    semiDiscreteFreeEnergy h f J ρ =
      h ^ 2 * ∑ p : Grid2D N, (f (ρ p) + (ρ p) ^ 2) -
        discreteInner h (circConv h J ρ) ρ := by
  delta semiDiscreteFreeEnergy; rfl

/-- Time-derivative identity $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_h(\rho(t)) =
\langle \rho'(t), w(t) \rangle_h$ for a symmetric discrete kernel $J$. -/
theorem semiDiscrete_hasDerivAt_freeEnergy {h t : ℝ} {f f' : ℝ → ℝ}
    {J : Grid2D N → ℝ} {ρ ρ' : ℝ → Grid2D N → ℝ}
    (hJ_symm : IsSymmetricKernel J)
    (hρ_deriv : ∀ p : Grid2D N, HasDerivAt (fun s ↦ ρ s p) (ρ' t p) t)
    (hf_deriv : ∀ p : Grid2D N, HasDerivAt f (f' (ρ t p)) (ρ t p)) :
    HasDerivAt (fun s ↦ semiDiscreteFreeEnergy h f J (ρ s))
      (discreteInner h (ρ' t) (semiDiscreteChemPot h f' J (ρ t))) t := by
  have h_local : HasDerivAt
      (fun s ↦ h ^ 2 * ∑ p : Grid2D N, (f (ρ s p) + (ρ s p) ^ 2))
      (h ^ 2 * ∑ p : Grid2D N, (f' (ρ t p) * ρ' t p + 2 * ρ t p * ρ' t p)) t := by
    refine (HasDerivAt.fun_sum fun p _ ↦ ?_).const_mul (h ^ 2)
    have h1 := (hf_deriv p).comp t (hρ_deriv p)
    have h2 : HasDerivAt (fun s ↦ (ρ s p) ^ 2) (2 * ρ t p * ρ' t p) t := by
      have hsq := (hρ_deriv p).pow 2
      have hval : (2 : ℕ) * ρ t p ^ (2 - 1) * ρ' t p = 2 * ρ t p * ρ' t p := by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
        ring
      rwa [hval] at hsq
    exact h1.add h2
  have h_nonlocal : HasDerivAt
      (fun s ↦ discreteInner h (circConv h J (ρ s)) (ρ s))
      (2 * discreteInner h (circConv h J (ρ t)) (ρ' t)) t := by
    have hrewrite : (fun s ↦ discreteInner h (circConv h J (ρ s)) (ρ s)) =
        fun s ↦ h ^ 2 * ∑ p : Grid2D N, (h ^ 2 * ∑ q : Grid2D N, J q * ρ s (p - q)) * ρ s p := by
      ext s
      simp only [discreteInner_def, circConv_def]
    rw [hrewrite]
    have hsum_deriv : HasDerivAt
        (fun s ↦ ∑ p : Grid2D N, (h ^ 2 * ∑ q : Grid2D N, J q * ρ s (p - q)) * ρ s p)
        (∑ p : Grid2D N,
          ((h ^ 2 * ∑ q : Grid2D N, J q * ρ' t (p - q)) * ρ t p +
            (h ^ 2 * ∑ q : Grid2D N, J q * ρ t (p - q)) * ρ' t p)) t := by
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      have hc : HasDerivAt (fun s ↦ h ^ 2 * ∑ q : Grid2D N, J q * ρ s (p - q))
          (h ^ 2 * ∑ q : Grid2D N, J q * ρ' t (p - q)) t :=
        (HasDerivAt.fun_sum fun q _ ↦ (hρ_deriv (p - q)).const_mul (J q)).const_mul (h ^ 2)
      exact hc.mul (hρ_deriv p)
    have hmul_deriv := hsum_deriv.const_mul (h ^ 2)
    have hval_eq : h ^ 2 * ∑ p : Grid2D N,
        ((h ^ 2 * ∑ q : Grid2D N, J q * ρ' t (p - q)) * ρ t p +
          (h ^ 2 * ∑ q : Grid2D N, J q * ρ t (p - q)) * ρ' t p) =
        2 * discreteInner h (circConv h J (ρ t)) (ρ' t) := by
      have hcomm := discreteInner_circConv_comm h hJ_symm (ρ' t) (ρ t)
      simp only [discreteInner_def, circConv_def] at hcomm ⊢
      have hsplit : ∑ p : Grid2D N,
          ((h ^ 2 * ∑ q : Grid2D N, J q * ρ' t (p - q)) * ρ t p +
            (h ^ 2 * ∑ q : Grid2D N, J q * ρ t (p - q)) * ρ' t p) =
          (∑ p : Grid2D N, (h ^ 2 * ∑ q : Grid2D N, J q * ρ' t (p - q)) * ρ t p) +
          ∑ p : Grid2D N, (h ^ 2 * ∑ q : Grid2D N, J q * ρ t (p - q)) * ρ' t p :=
        Finset.sum_add_distrib
      rw [hsplit, mul_add, hcomm]
      ring
    rwa [hval_eq] at hmul_deriv
  have h_tot : HasDerivAt
      (fun s ↦ h ^ 2 * ∑ p : Grid2D N, (f (ρ s p) + (ρ s p) ^ 2) -
        discreteInner h (circConv h J (ρ s)) (ρ s))
      (h ^ 2 * ∑ p : Grid2D N, (f' (ρ t p) * ρ' t p + 2 * ρ t p * ρ' t p) -
        2 * discreteInner h (circConv h J (ρ t)) (ρ' t)) t :=
    h_local.sub h_nonlocal
  have h_fn : (fun s ↦ h ^ 2 * ∑ p : Grid2D N, (f (ρ s p) + (ρ s p) ^ 2) -
      discreteInner h (circConv h J (ρ s)) (ρ s)) =
      fun s ↦ semiDiscreteFreeEnergy h f J (ρ s) :=
    funext fun s ↦ (semiDiscreteFreeEnergy_def h f J (ρ s)).symm
  have h_val : h ^ 2 * ∑ p : Grid2D N, (f' (ρ t p) * ρ' t p + 2 * ρ t p * ρ' t p) -
      2 * discreteInner h (circConv h J (ρ t)) (ρ' t) =
      discreteInner h (ρ' t) (semiDiscreteChemPot h f' J (ρ t)) := by
    simp only [discreteInner_def, semiDiscreteChemPot_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rwa [h_fn, h_val] at h_tot

/-- Theorem 3.3 (Remark 3.1): strict free-energy dissipation
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E}_h(\rho(t)) \le 0$ for the semi-discrete scheme for any
$h > 0$, $\beta \ge 0$, and symmetric discrete kernel $J$. -/
theorem semiDiscrete_deriv_freeEnergy_nonpos {β h t : ℝ} {f f' : ℝ → ℝ}
    {J : Grid2D N → ℝ} {ρ ρ' : ℝ → Grid2D N → ℝ}
    (hβ : 0 ≤ β) (hJ_symm : IsSymmetricKernel J)
    (hρ_deriv : ∀ p : Grid2D N, HasDerivAt (fun s ↦ ρ s p) (ρ' t p) t)
    (hf_deriv : ∀ p : Grid2D N, HasDerivAt f (f' (ρ t p)) (ρ t p))
    (hsemi : IsSemiDiscreteStep β h f' J (ρ t) (ρ' t)) :
    deriv (fun s ↦ semiDiscreteFreeEnergy h f J (ρ s)) t ≤ 0 := by
  rw [(semiDiscrete_hasDerivAt_freeEnergy hJ_symm hρ_deriv hf_deriv).deriv]
  set w := semiDiscreteChemPot h f' J (ρ t)
  have heq : discreteInner h (ρ' t) w =
      -h ^ 2 * ((∑ p : Grid2D N, velX h w p * fluxX β h (ρ t) w p) +
        ∑ p : Grid2D N, velY h w p * fluxY β h (ρ t) w p) := by
    rw [discreteInner_def]
    have hsum : ∑ p : Grid2D N, ρ' t p * w p =
        -∑ p : Grid2D N, fluxDiv β h (ρ t) w p * w p := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp : ρ' t p = -fluxDiv β h (ρ t) w p := by linarith [hsemi p]
      rw [hp]
      ring
    rw [hsum, sum_fluxDiv_mul_eq]
    ring
  rw [heq]
  have hsq : 0 ≤ h ^ 2 := sq_nonneg h
  have hx : 0 ≤ ∑ p : Grid2D N, velX h w p * fluxX β h (ρ t) w p := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [fluxX_def]
    exact mul_upwindFlux_nonneg hβ _ _ _
  have hy : 0 ≤ ∑ p : Grid2D N, velY h w p * fluxY β h (ρ t) w p := by
    refine Finset.sum_nonneg fun p _ ↦ ?_
    rw [fluxY_def]
    exact mul_upwindFlux_nonneg hβ _ _ _
  nlinarith

end SemiDiscrete

end Papers.arxiv_2404_03990
