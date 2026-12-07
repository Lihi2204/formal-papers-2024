module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.Estimates
public import PaperLib.Topology.FixedPoint.Kakutani
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Existence of Discrete Solutions via Convexity and Kakutani's Fixed-Point Theorem

This module formalizes Section 6 of `arXiv:2403.02785v2`, establishing the
existence of solutions `(m, u, α, ϖ)` to the fully discrete Semi-Lagrangian price-formation MFG
system (`IsDiscreteMFGSolution`) in Lean with standard axioms.

Under `IsLegendreMFGHamiltonian`, `HasHamiltonianDerivBounds`, `HasLipschitzConvexData`, and a
unit-mass nonnegative initial grid density `mBar`, convexity of `V` and `uBar` propagates backward
through `slStepOp`, making every discrete value slice `u_k` discretely convex (`IsGridConvex`) and
its $\mathbb{P}_1$ interpolant `p1Interp ρ (u_k)` globally convex on $\mathbb{R}$. Consequently,
`slObjective` is $\kappa h$-strongly convex in $\alpha$, `slMinimizerSet` is the singleton
`{slMinSelector ...}`, optimal controls and $\ell^1(\mathbb{Z})$ forward densities depend
$1/2$-Hölder continuously on the price vector, and `discreteKakutaniMap` on `priceBox` admits a
Kakutani fixed point (`exists_isKakutaniFixedPtOn_of_isCompact_of_convex`) yielding an exact
`IsDiscreteMFGSolution`.

## Main declarations

* `Papers.arxiv_2403_02785.IsGridConvex`: discrete convexity `2 * u j ≤ u (j - 1) + u (j + 1)`,
  with `IsGridConvex.convexOn_p1Interp`, `slStepOp_isGridConvex`, and `slValueGrid_isGridConvex`.
* `Papers.arxiv_2403_02785.slObjective_quadratic_growth_of_mem_slMinimizerSet`,
  `Papers.arxiv_2403_02785.slMinimizerSet_eq_singleton_slMinSelector`: quadratic growth and
  uniqueness of discrete optimal controls under `IsGridConvex uNext`.
* `Papers.arxiv_2403_02785.abs_slValueGrid_sub_of_price_diff`,
  `Papers.arxiv_2403_02785.sq_sub_slMinSelector_le_of_price_diff`,
  `Papers.arxiv_2403_02785.tsum_abs_slDensityGrid_sub_le`: uniform Lipschitz/Hölder continuity
  of backward values, optimal controls, and $\ell^1(\mathbb{Z})$ forward densities in the price.
* `Papers.arxiv_2403_02785.priceBox`, `Papers.arxiv_2403_02785.discretePriceStep`,
  `Papers.arxiv_2403_02785.discretePriceMap`, `Papers.arxiv_2403_02785.discreteKakutaniMap`:
  compact convex price box and continuous fixed-point / Kakutani correspondence.
* `Papers.arxiv_2403_02785.exists_kakutaniFixedPt_discretePriceMap`,
  `Papers.arxiv_2403_02785.exists_isDiscreteMFGSolution`: Kakutani fixed-point existence and
  unconditional existence of a full `IsDiscreteMFGSolution`.
* `Papers.arxiv_2403_02785.relaxed_subdiff_sign_counterexample`,
  `Papers.arxiv_2403_02785.exists_multiStep_discreteMFG_witness`: counterexample for the
  Section 6 Step 4 sign discrepancy and multi-step non-degenerate existence witness.

## Source correspondence

* Section `\label{existence}`, Steps 1–4 and existence conclusion (lines 830–1032):
  `priceBox`, `discretePriceStep`, `discretePriceMap`, `discreteKakutaniMap`,
  `continuousOn_discretePriceMap`, `hasClosedGraphOn_discreteKakutaniMap`,
  `exists_kakutaniFixedPt_discretePriceMap`, `exists_isDiscreteMFGSolution`.

## Formalization Notes

* In `arXiv:2403.02785v2`, Section 6 Step 4 (line 1010) writes
  $\hat{\Lambda}_{ik} = \tilde{\varpi} + l_0'(\Lambda_{ik})$, whereas Step 1 (line 874) uses
  $\mu_{ik} = (l_0')^{-1}(-\varpi_k - p) \# B_{ik}(p)$ and Step 3 (line 925) gives
  $p_{i,k} = -\tilde{\varpi}_k - l_0'(\alpha_{i,k})$. With the `+` sign in line 1010, at a fixed
  point $(\varpi, B) = (\tilde{\varpi}, \tilde{B})$ a point $p = \varpi_k + l_0'(\alpha^*)$ maps
  under Step 1 to $(l_0')^{-1}(-2\varpi_k - l_0'(\alpha^*)) \neq \alpha^*$ whenever
  $\varpi_k \neq -l_0'(\alpha^*)$ (`relaxed_subdiff_sign_counterexample`). Using
  $\hat{\Lambda}_{ik} = -\tilde{\varpi}_k - l_0'(\Lambda_{ik})$ yields an exact
  `IsDiscreteMFGSolution` (`exists_isDiscreteMFGSolution`).
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

/-! ### Section 1: Discrete Grid Convexity and Global Convexity of `p1Interp` -/

/-- Discrete convexity of a spatial grid function `u : ℤ → ℝ`:
`2 * u j ≤ u (j - 1) + u (j + 1)` for every node `j : ℤ`. -/
def IsGridConvex (u : ℤ → ℝ) : Prop :=
  ∀ j : ℤ, 2 * u j ≤ u (j - 1) + u (j + 1)

theorem isGridConvex_def (u : ℤ → ℝ) :
    IsGridConvex u ↔ ∀ j : ℤ, 2 * u j ≤ u (j - 1) + u (j + 1) := Iff.rfl

@[simp, grind =] theorem isGridConvex_iff (u : ℤ → ℝ) :
    IsGridConvex u ↔ ∀ j : ℤ, 2 * u j ≤ u (j - 1) + u (j + 1) := Iff.rfl

private theorem convexOn_univ_midpoint {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x y : ℝ) :
    f ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y := by
  have hc := @hf.2 x trivial y trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [smul_eq_mul] using hc

/-- Any function `f : ℝ → ℝ` that is convex on `ℝ` restricts to a discretely convex function on
`gridX ρ`. -/
theorem IsGridConvex.of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (ρ : ℝ) :
    IsGridConvex (fun j : ℤ ↦ f (gridX ρ j)) := fun j ↦ by
  have hmid : (1 / 2 : ℝ) * gridX ρ (j - 1) + (1 / 2 : ℝ) * gridX ρ (j + 1) = gridX ρ j := by
    simp only [gridX_apply, Int.cast_sub, Int.cast_add, Int.cast_one]; ring
  have hconv := convexOn_univ_midpoint hf (gridX ρ (j - 1)) (gridX ρ (j + 1))
  rw [hmid] at hconv; dsimp only; linarith

/-- Discrete slopes `u (j + 1) - u j` are nondecreasing under `IsGridConvex u`. -/
theorem IsGridConvex.slope_mono {u : ℤ → ℝ} (hu : IsGridConvex u) {j₁ j₂ : ℤ} (hle : j₁ ≤ j₂) :
    u (j₁ + 1) - u j₁ ≤ u (j₂ + 1) - u j₂ := by
  have hnat : ∀ d : ℕ, u (j₁ + 1) - u j₁ ≤ u (j₁ + (d : ℤ) + 1) - u (j₁ + (d : ℤ)) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := hu (j₁ + (d : ℤ) + 1)
      have h1 : j₁ + (d : ℤ) + 1 - 1 = j₁ + (d : ℤ) := by omega
      have h2 : j₁ + ((d + 1 : ℕ) : ℤ) = j₁ + (d : ℤ) + 1 := by omega
      rw [h1] at hstep; rw [h2]; linarith
  have hd := hnat (j₂ - j₁).toNat
  have heq : j₁ + ((j₂ - j₁).toNat : ℤ) = j₂ := by omega
  rwa [heq] at hd

private theorem IsGridConvex.sub_ge_mul_slope_right {u : ℤ → ℝ} (hu : IsGridConvex u)
    (m : ℤ) (d : ℕ) : (d : ℝ) * (u (m + 1) - u m) ≤ u (m + (d : ℤ)) - u m := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : u (m + 1) - u m ≤ u (m + (d : ℤ) + 1) - u (m + (d : ℤ)) := hu.slope_mono (by omega)
    have h1 : m + ((d + 1 : ℕ) : ℤ) = m + (d : ℤ) + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith

private theorem IsGridConvex.sub_le_mul_slope_left {u : ℤ → ℝ} (hu : IsGridConvex u)
    (m : ℤ) (d : ℕ) : u m - u (m - (d : ℤ)) ≤ (d : ℝ) * (u (m + 1) - u m) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : u (m - (d : ℤ) - 1 + 1) - u (m - (d : ℤ) - 1) ≤ u (m + 1) - u m :=
      hu.slope_mono (by omega)
    have h1 : m - ((d + 1 : ℕ) : ℤ) = m - (d : ℤ) - 1 := by omega
    have h2 : m - (d : ℤ) - 1 + 1 = m - (d : ℤ) := by omega
    rw [h2] at hs; rw [h1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith

/-- Explicit affine formula for `p1Interp ρ u x` on a grid cell `[gridX ρ m, gridX ρ (m + 1)]`. -/
theorem p1Interp_cell_linear {ρ : ℝ} (hρ : 0 < ρ) (u : ℤ → ℝ) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (gridX ρ m) (gridX ρ (m + 1))) :
    p1Interp ρ u x = u m + ((u (m + 1) - u m) / ρ) * (x - gridX ρ m) := by
  rw [p1Interp_apply]
  have hsupp : ∀ j ∉ ({m, m + 1} : Finset ℤ), u j * p1Basis ρ j x = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hdist : ρ ≤ |x - gridX ρ j| := by
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · have hjle : (j : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have hxj : gridX ρ j ≤ gridX ρ m - ρ := by
          rw [gridX_apply, gridX_apply]; linarith [mul_le_mul_of_nonneg_right hjle hρ.le]
        exact (by linarith [hx.1] : ρ ≤ x - gridX ρ j).trans (le_abs_self _)
      · exact absurd rfl hj.1
      · have hjge : (m : ℝ) + 2 ≤ (j : ℝ) := by
          have hgt' : m + 2 ≤ j := by omega
          exact_mod_cast hgt'
        have hxj : gridX ρ (m + 1) + ρ ≤ gridX ρ j := by
          rw [gridX_apply, gridX_apply, Int.cast_add, Int.cast_one]
          linarith [mul_le_mul_of_nonneg_right hjge hρ.le]
        rw [abs_sub_comm]; exact (by linarith [hx.2] : ρ ≤ gridX ρ j - x).trans (le_abs_self _)
    rw [p1Basis_eq_zero_of_abs_ge hρ hdist, mul_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega : m ≠ m + 1)]
  have h1 : 0 ≤ x - gridX ρ m := sub_nonneg.mpr hx.1
  have h2 : x - gridX ρ m ≤ ρ := by
    have hg : gridX ρ (m + 1) = gridX ρ m + ρ := by
      rw [gridX_apply, gridX_apply, Int.cast_add, Int.cast_one]; ring
    linarith [hx.2]
  have hb_m : p1Basis ρ m x = 1 - (x - gridX ρ m) / ρ := by
    rw [p1Basis_apply, abs_of_nonneg h1]
    exact max_eq_left (sub_nonneg.mpr ((div_le_one hρ).mpr h2))
  have hb_m1 : p1Basis ρ (m + 1) x = (x - gridX ρ m) / ρ := by
    have hdiff : x - gridX ρ (m + 1) = (x - gridX ρ m) - ρ := by
      rw [gridX_apply, gridX_apply, Int.cast_add, Int.cast_one]; ring
    rw [p1Basis_apply, hdiff, abs_of_nonpos (by linarith), neg_sub]
    have hlin : 1 - (ρ - (x - gridX ρ m)) / ρ = (x - gridX ρ m) / ρ := by field_simp [hρ.ne']; ring
    rw [hlin]; exact max_eq_left (div_nonneg h1 hρ.le)
  rw [hb_m, hb_m1]; ring

/-- Supporting-line inequality for `p1Interp ρ u` when `IsGridConvex u`: every cell affine piece
lies globally below `p1Interp ρ u` on all of `ℝ`. -/
theorem IsGridConvex.p1Interp_ge_cell_tangent {ρ : ℝ} (hρ : 0 < ρ) {u : ℤ → ℝ}
    (hu : IsGridConvex u) (m : ℤ) (z : ℝ) :
    u m + ((u (m + 1) - u m) / ρ) * (z - gridX ρ m) ≤ p1Interp ρ u z := by
  let n : ℤ := ⌊z / ρ⌋
  have hzn_lo : gridX ρ n ≤ z := by
    rw [gridX_apply]; exact (le_div_iff₀ hρ).mp (Int.floor_le (z / ρ))
  have hzn_hi : z ≤ gridX ρ (n + 1) := by
    rw [gridX_apply, Int.cast_add, Int.cast_one]
    exact ((div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (z / ρ))).le
  rw [p1Interp_cell_linear hρ u n ⟨hzn_lo, hzn_hi⟩]
  rcases le_or_gt m n with hmn | hnm
  · let d : ℕ := (n - m).toNat
    have hmd : m + (d : ℤ) = n := by omega
    have htel := hu.sub_ge_mul_slope_right m d; rw [hmd] at htel
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hu.slope_mono hmn) hρ.le) (sub_nonneg.mpr hzn_lo)
    have hx_split : z - gridX ρ m = (d : ℝ) * ρ + (z - gridX ρ n) := by
      rw [gridX_apply, gridX_apply, ← hmd, Int.cast_add, Int.cast_natCast]; ring
    have hd_cancel : ((u (m + 1) - u m) / ρ) * ((d : ℝ) * ρ) = (d : ℝ) * (u (m + 1) - u m) := by
      field_simp [hρ.ne']
    rw [hx_split, mul_add, hd_cancel]; linarith
  · let d : ℕ := (m - (n + 1)).toNat
    have hmd : m - (d : ℤ) = n + 1 := by omega
    have htel := hu.sub_le_mul_slope_left m d; rw [hmd] at htel
    have hmul := mul_le_mul_of_nonpos_right
      (div_le_div_of_nonneg_right (hu.slope_mono hnm.le) hρ.le) (sub_nonpos.mpr hzn_hi)
    have hcell_id : u n + ((u (n + 1) - u n) / ρ) * (z - gridX ρ n) =
        u (n + 1) + ((u (n + 1) - u n) / ρ) * (z - gridX ρ (n + 1)) := by
      rw [gridX_apply, gridX_apply, Int.cast_add, Int.cast_one]; field_simp [hρ.ne']; ring
    have hx_split : z - gridX ρ m = -((d : ℝ) * ρ) + (z - gridX ρ (n + 1)) := by
      rw [gridX_apply, gridX_apply, ← hmd, Int.cast_sub, Int.cast_natCast]; ring
    have hd_cancel : ((u (m + 1) - u m) / ρ) * (-((d : ℝ) * ρ)) =
        -((d : ℝ) * (u (m + 1) - u m)) := by field_simp [hρ.ne']
    rw [hcell_id, hx_split, mul_add, hd_cancel]; linarith

/-- If `u : ℤ → ℝ` is discretely convex (`IsGridConvex u`) and `0 < ρ`, then `p1Interp ρ u` is
globally convex on `ℝ`. -/
theorem IsGridConvex.convexOn_p1Interp {ρ : ℝ} (hρ : 0 < ρ) {u : ℤ → ℝ} (hu : IsGridConvex u) :
    ConvexOn ℝ Set.univ (p1Interp ρ u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let z : ℝ := a * x + b * y
  let m : ℤ := ⌊z / ρ⌋
  have hz_lo : gridX ρ m ≤ z := by
    rw [gridX_apply]; exact (le_div_iff₀ hρ).mp (Int.floor_le (z / ρ))
  have hz_hi : z ≤ gridX ρ (m + 1) := by
    rw [gridX_apply, Int.cast_add, Int.cast_one]
    exact ((div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (z / ρ))).le
  have h_eq := p1Interp_cell_linear hρ u m ⟨hz_lo, hz_hi⟩
  have hlin : u m + ((u (m + 1) - u m) / ρ) * (z - gridX ρ m) =
      a * (u m + ((u (m + 1) - u m) / ρ) * (x - gridX ρ m)) +
        b * (u m + ((u (m + 1) - u m) / ρ) * (y - gridX ρ m)) := by
    dsimp only [z]
    calc u m + ((u (m + 1) - u m) / ρ) * (a * x + b * y - gridX ρ m)
        = (a + b) * u m + ((u (m + 1) - u m) / ρ) *
            (a * x + b * y - (a + b) * gridX ρ m) := by rw [hab, one_mul, one_mul]
      _ = a * (u m + ((u (m + 1) - u m) / ρ) * (x - gridX ρ m)) +
            b * (u m + ((u (m + 1) - u m) / ρ) * (y - gridX ρ m)) := by ring
  change p1Interp ρ u z ≤ a * p1Interp ρ u x + b * p1Interp ρ u y
  rw [h_eq, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (hu.p1Interp_ge_cell_tangent hρ m x) ha)
    (mul_le_mul_of_nonneg_left (hu.p1Interp_ge_cell_tangent hρ m y) hb)

private theorem IsUniformlyConvexCost.midpoint_strong_convex {l₀ : ℝ → ℝ} {κ : ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (α₁ α₂ : ℝ) :
    l₀ ((α₁ + α₂) / 2) + (κ / 8) * (α₁ - α₂) ^ 2 ≤ (l₀ α₁ + l₀ α₂) / 2 := by
  let αm : ℝ := (α₁ + α₂) / 2
  have hl₁ := hl₀.strong_convex_bound α₁ αm
  have hl₂ := hl₀.strong_convex_bound α₂ αm
  rw [show α₁ - αm = (α₁ - α₂) / 2 by dsimp only [αm]; ring] at hl₁
  rw [show α₂ - αm = -(α₁ - α₂) / 2 by dsimp only [αm]; ring] at hl₂
  have hsum : l₀ αm + (κ / 8) * (α₁ - α₂) ^ 2 =
      ((l₀ αm + deriv l₀ αm * ((α₁ - α₂) / 2) + (κ / 2) * ((α₁ - α₂) / 2) ^ 2) +
        (l₀ αm + deriv l₀ αm * (-(α₁ - α₂) / 2) + (κ / 2) * (-(α₁ - α₂) / 2) ^ 2)) / 2 := by ring
  change l₀ αm + (κ / 8) * (α₁ - α₂) ^ 2 ≤ (l₀ α₁ + l₀ α₂) / 2; linarith

/-- Backward preservation of `IsGridConvex` under `slStepOp`. -/
theorem slStepOp_isGridConvex {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ} {uNext : ℤ → ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hV : ConvexOn ℝ Set.univ V) (hρ : 0 < ρ) (hh : 0 < h)
    (hu_lip : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|)
    (hu_conv : IsGridConvex uNext) :
    IsGridConvex (slStepOp l₀ V ρ h ϖk uNext) := by
  have hI_conv := hu_conv.convexOn_p1Interp hρ
  have hκ : 0 < κ := hl₀.2.1
  intro j
  obtain ⟨α₁, hα₁⟩ := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖk)
    hl₀ hρ hh hu_lip (j - 1)).2
  obtain ⟨α₂, hα₂⟩ := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖk)
    hl₀ hρ hh hu_lip (j + 1)).2
  have hbdd_j := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖk)
    hl₀ hρ hh hu_lip j).1
  have h_eq₁ := (mem_slMinimizerSet_iff_eq_slStepOp.mp hα₁).2
  have h_eq₂ := (mem_slMinimizerSet_iff_eq_slStepOp.mp hα₂).2
  let αm : ℝ := (α₁ + α₂) / 2
  have hle_j := slStepOp_le_slObjective hbdd_j αm
  have hfoot_mid : charFoot ρ h j αm =
      (1 / 2 : ℝ) * charFoot ρ h (j - 1) α₁ + (1 / 2 : ℝ) * charFoot ρ h (j + 1) α₂ := by
    dsimp only [αm]; simp only [charFoot_apply, gridX_apply, Int.cast_sub, Int.cast_add,
      Int.cast_one]; ring
  have hI_mid : p1Interp ρ uNext (charFoot ρ h j αm) ≤
      (1 / 2 : ℝ) * p1Interp ρ uNext (charFoot ρ h (j - 1) α₁) +
        (1 / 2 : ℝ) * p1Interp ρ uNext (charFoot ρ h (j + 1) α₂) := by
    have hc := convexOn_univ_midpoint hI_conv (charFoot ρ h (j - 1) α₁) (charFoot ρ h (j + 1) α₂)
    rwa [← hfoot_mid] at hc
  have hl_mid : l₀ αm ≤ (1 / 2 : ℝ) * l₀ α₁ + (1 / 2 : ℝ) * l₀ α₂ := by
    have hm := hl₀.midpoint_strong_convex α₁ α₂
    have hnn : 0 ≤ (κ / 8) * (α₁ - α₂) ^ 2 := by positivity
    change l₀ ((α₁ + α₂) / 2) ≤ _; linarith
  have hV_mid : V (gridX ρ j) ≤ (1 / 2 : ℝ) * V (gridX ρ (j - 1)) +
      (1 / 2 : ℝ) * V (gridX ρ (j + 1)) := by
    have hx_mid : (1 / 2 : ℝ) * gridX ρ (j - 1) + (1 / 2 : ℝ) * gridX ρ (j + 1) = gridX ρ j := by
      simp only [gridX_apply, Int.cast_sub, Int.cast_add, Int.cast_one]; ring
    have hc := convexOn_univ_midpoint hV (gridX ρ (j - 1)) (gridX ρ (j + 1))
    rwa [hx_mid] at hc
  rw [← h_eq₁, ← h_eq₂]; rw [slObjective_apply] at hle_j
  rw [slObjective_apply, slObjective_apply]
  have hw_mid : ϖk * αm = (1 / 2 : ℝ) * (ϖk * α₁) + (1 / 2 : ℝ) * (ϖk * α₂) := by
    dsimp only [αm]; ring
  have hmul_h := mul_le_mul_of_nonneg_left (by linarith :
    l₀ αm + V (gridX ρ j) + ϖk * αm ≤
      (1 / 2 : ℝ) * (l₀ α₁ + V (gridX ρ (j - 1)) + ϖk * α₁) +
        (1 / 2 : ℝ) * (l₀ α₂ + V (gridX ρ (j + 1)) + ϖk * α₂)) hh.le
  linarith

/-- Every slice `slValueGrid l₀ V uBar ρ h N ϖ k` (`k ≤ N`) is discretely convex under
`IsUniformlyConvexCost l₀ κ` and `HasLipschitzConvexData V uBar Lv Lu`. -/
theorem slValueGrid_isGridConvex {l₀ V uBar : ℝ → ℝ} {κ ρ h : ℝ} {Lv Lu : NNReal}
    (N : ℕ) (hl₀ : IsUniformlyConvexCost l₀ κ) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (ϖ : ℕ → ℝ) :
    ∀ k ≤ N, IsGridConvex (slValueGrid l₀ V uBar ρ h N ϖ k) := by
  suffices hback : ∀ d ≤ N, IsGridConvex (slValueGrid l₀ V uBar ρ h N ϖ (N - d)) by
    intro k hk; have hd := hback (N - k) (Nat.sub_le N k)
    rwa [show N - (N - k) = k by omega] at hd
  intro d hd
  induction d with
  | zero =>
    rw [show slValueGrid l₀ V uBar ρ h N ϖ (N - 0) = fun j ↦ uBar (gridX ρ j) from
      funext (slValueGrid_terminal l₀ V uBar ρ h N ϖ)]
    exact IsGridConvex.of_convexOn hData.2.2.2 ρ
  | succ d ih =>
    have hlt : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    have hstep_eq : slValueGrid l₀ V uBar ρ h N ϖ (N - (d + 1)) =
        slStepOp l₀ V ρ h (ϖ (N - (d + 1))) (slValueGrid l₀ V uBar ρ h N ϖ (N - d)) := by
      ext i; rw [slValueGrid_step l₀ V uBar ρ h hlt ϖ i, hsucc]
    rw [hstep_eq]
    exact slStepOp_isGridConvex hl₀ hData.2.1 hρ hh
      (slValueGrid_gridLipschitz N hl₀ hData hρ hh ϖ (N - d) (Nat.sub_le N d))
      (ih (Nat.le_of_succ_le hd))

/-! ### Section 2: Quadratic Growth, Uniqueness of Optimal Controls, and Price Continuity -/

/-- Midpoint strong convexity of `slObjective` when `IsGridConvex uNext`. -/
theorem slObjective_midpoint_strong_convex {l₀ V : ℝ → ℝ} {κ ρ h ϖk : ℝ} {uNext : ℤ → ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h) (hu_conv : IsGridConvex uNext)
    (i : ℤ) (α₁ α₂ : ℝ) :
    slObjective l₀ V ρ h ϖk uNext i ((α₁ + α₂) / 2) + (κ * h / 8) * (α₁ - α₂) ^ 2 ≤
      (slObjective l₀ V ρ h ϖk uNext i α₁ + slObjective l₀ V ρ h ϖk uNext i α₂) / 2 := by
  let αm : ℝ := (α₁ + α₂) / 2
  have hI_conv := hu_conv.convexOn_p1Interp hρ
  have hfoot_mid : charFoot ρ h i αm =
      (1 / 2 : ℝ) * charFoot ρ h i α₁ + (1 / 2 : ℝ) * charFoot ρ h i α₂ := by
    dsimp only [αm]; rw [charFoot_apply, charFoot_apply, charFoot_apply]; ring
  have hI_mid : p1Interp ρ uNext (charFoot ρ h i αm) ≤
      (1 / 2 : ℝ) * p1Interp ρ uNext (charFoot ρ h i α₁) +
        (1 / 2 : ℝ) * p1Interp ρ uNext (charFoot ρ h i α₂) := by
    have hc := convexOn_univ_midpoint hI_conv (charFoot ρ h i α₁) (charFoot ρ h i α₂)
    rwa [← hfoot_mid] at hc
  have hl_mid : l₀ αm + (κ / 8) * (α₁ - α₂) ^ 2 ≤ (l₀ α₁ + l₀ α₂) / 2 :=
    hl₀.midpoint_strong_convex α₁ α₂
  have hw_mid : ϖk * αm = (ϖk * α₁ + ϖk * α₂) / 2 := by dsimp only [αm]; ring
  have hlag : (l₀ αm + V (gridX ρ i) + ϖk * αm) + (κ / 8) * (α₁ - α₂) ^ 2 ≤
      ((l₀ α₁ + V (gridX ρ i) + ϖk * α₁) + (l₀ α₂ + V (gridX ρ i) + ϖk * α₂)) / 2 := by linarith
  have hmul_h := mul_le_mul_of_nonneg_left hlag hh.le
  rw [show h * ((l₀ αm + V (gridX ρ i) + ϖk * αm) + (κ / 8) * (α₁ - α₂) ^ 2) =
      h * (l₀ αm + V (gridX ρ i) + ϖk * αm) + (κ * h / 8) * (α₁ - α₂) ^ 2 by ring,
    show h * (((l₀ α₁ + V (gridX ρ i) + ϖk * α₁) + (l₀ α₂ + V (gridX ρ i) + ϖk * α₂)) / 2) =
      (h * (l₀ α₁ + V (gridX ρ i) + ϖk * α₁) + h * (l₀ α₂ + V (gridX ρ i) + ϖk * α₂)) / 2 by
      ring] at hmul_h
  change slObjective l₀ V ρ h ϖk uNext i αm + (κ * h / 8) * (α₁ - α₂) ^ 2 ≤ _
  rw [slObjective_apply, slObjective_apply, slObjective_apply]; linarith

/-- Quadratic growth of `slObjective` around any minimizer `αStar ∈ slMinimizerSet` when
`IsGridConvex uNext`. -/
theorem slObjective_quadratic_growth_of_mem_slMinimizerSet {l₀ V : ℝ → ℝ} {κ ρ h ϖk : ℝ}
    {uNext : ℤ → ℝ} {i : ℤ} {αStar : ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ)
    (hh : 0 < h) (hu_conv : IsGridConvex uNext)
    (hmin : αStar ∈ slMinimizerSet l₀ V ρ h ϖk uNext i) (α : ℝ) :
    (κ * h / 4) * (α - αStar) ^ 2 ≤
      slObjective l₀ V ρ h ϖk uNext i α - slObjective l₀ V ρ h ϖk uNext i αStar := by
  have hmid := slObjective_midpoint_strong_convex (V := V) (ϖk := ϖk) hl₀ hρ hh hu_conv i α αStar
  have hle := hmin ((α + αStar) / 2)
  linarith

/-- Strict uniqueness of the discrete optimal control under `IsGridConvex uNext`:
`slMinimizerSet l₀ V ρ h ϖk uNext i = {slMinSelector l₀ V ρ h ϖk uNext i}`. -/
theorem slMinimizerSet_eq_singleton_slMinSelector {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu_lip : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|)
    (hu_conv : IsGridConvex uNext) (i : ℤ) :
    slMinimizerSet l₀ V ρ h ϖk uNext i = {slMinSelector l₀ V ρ h ϖk uNext i} := by
  have hleast := isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := ϖk) hl₀ hρ hh hu_lip i
  ext α; simp only [Set.mem_singleton_iff]
  refine ⟨fun hα ↦ ?_, fun h ↦ h ▸ hleast.1⟩
  have hq := slObjective_quadratic_growth_of_mem_slMinimizerSet hl₀ hρ hh hu_conv hleast.1 α
  rw [le_antisymm (hα _) (hleast.1 α), sub_self] at hq
  have hkh : 0 < κ * h / 4 := by have := hl₀.2.1; positivity
  have h0 : (α - slMinSelector l₀ V ρ h ϖk uNext i) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hq hkh) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Zero-extension of a finite-horizon price vector `w : Fin N → ℝ` to `ℕ → ℝ`. -/
def extendPrice {N : ℕ} (w : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk : k < N then w ⟨k, hk⟩ else 0

theorem extendPrice_def {N : ℕ} (w : Fin N → ℝ) :
    extendPrice w = fun k ↦ if hk : k < N then w ⟨k, hk⟩ else 0 := rfl

@[simp, grind =] theorem extendPrice_of_lt {N : ℕ} (w : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    extendPrice w k = w ⟨k, hk⟩ := by simp only [extendPrice, hk, ↓reduceDIte]

@[simp, grind =] theorem extendPrice_of_ge {N : ℕ} (w : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) :
    extendPrice w k = 0 := by
  have hnot : ¬ k < N := not_lt.mpr hk
  simp only [extendPrice, hnot, ↓reduceDIte]

theorem abs_extendPrice_le_norm {N : ℕ} (w : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    |extendPrice w k| ≤ ‖w‖ := by
  rw [extendPrice_of_lt w hk, ← Real.norm_eq_abs]; exact norm_le_pi_norm w ⟨k, hk⟩

/-- Global `ℓ^∞(ℤ)` stability of `p1Interp ρ` under bounded grid differences. -/
theorem abs_p1Interp_sub_p1Interp_le {ρ E : ℝ} (hρ : 0 < ρ) {u₁ u₂ : ℤ → ℝ}
    (hdiff : ∀ j : ℤ, |u₁ j - u₂ j| ≤ E) (x : ℝ) :
    |p1Interp ρ u₁ x - p1Interp ρ u₂ x| ≤ E := by
  let n : ℤ := ⌊x / ρ⌋
  have hxn_lo : gridX ρ n ≤ x := by
    rw [gridX_apply]; exact (le_div_iff₀ hρ).mp (Int.floor_le (x / ρ))
  have hxn_hi : x ≤ gridX ρ (n + 1) := by
    rw [gridX_apply, Int.cast_add, Int.cast_one]
    exact ((div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (x / ρ))).le
  rw [p1Interp_cell_linear hρ u₁ n ⟨hxn_lo, hxn_hi⟩,
    p1Interp_cell_linear hρ u₂ n ⟨hxn_lo, hxn_hi⟩]
  let t : ℝ := (x - gridX ρ n) / ρ
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxn_lo) hρ.le
  have ht1 : t ≤ 1 := (div_le_one hρ).mpr (by
    rw [gridX_apply, Int.cast_add, Int.cast_one] at hxn_hi; rw [gridX_apply]; linarith)
  rw [show (u₁ n + (u₁ (n + 1) - u₁ n) / ρ * (x - gridX ρ n)) -
      (u₂ n + (u₂ (n + 1) - u₂ n) / ρ * (x - gridX ρ n)) =
      (1 - t) * (u₁ n - u₂ n) + t * (u₁ (n + 1) - u₂ (n + 1)) by
    dsimp only [t]; field_simp [hρ.ne']; ring]
  calc |(1 - t) * (u₁ n - u₂ n) + t * (u₁ (n + 1) - u₂ (n + 1))|
      ≤ |(1 - t) * (u₁ n - u₂ n)| + |t * (u₁ (n + 1) - u₂ (n + 1))| := abs_add_le _ _
    _ = (1 - t) * |u₁ n - u₂ n| + t * |u₁ (n + 1) - u₂ (n + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * E + t * E := add_le_add (mul_le_mul_of_nonneg_left (hdiff n) (by linarith))
        (mul_le_mul_of_nonneg_left (hdiff (n + 1)) ht0)
    _ = E := by ring

private theorem slStepOp_sub_le_of_price_diff {l₀ V : ℝ → ℝ} {κ ρ h L E C_star : ℝ}
    (ϖ₁ ϖ₂ : ℝ) {u₁ u₂ : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu₁_lip : ∀ i₁ i₂ : ℤ, |u₁ i₁ - u₁ i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|)
    (hu₂_lip : ∀ i₁ i₂ : ℤ, |u₂ i₁ - u₂ i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|)
    (hu_diff : ∀ j : ℤ, |u₁ j - u₂ j| ≤ E) (i : ℤ)
    (hα₂ : |slMinSelector l₀ V ρ h ϖ₂ u₂ i| ≤ C_star) :
    slStepOp l₀ V ρ h ϖ₁ u₁ i - slStepOp l₀ V ρ h ϖ₂ u₂ i ≤ E + h * C_star * |ϖ₁ - ϖ₂| := by
  have hbdd₁ := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ₁)
    hl₀ hρ hh hu₁_lip i).1
  let α₂ := slMinSelector l₀ V ρ h ϖ₂ u₂ i
  have hl₂ := isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := ϖ₂) hl₀ hρ hh hu₂_lip i
  rw [← (mem_slMinimizerSet_iff_eq_slStepOp.mp hl₂.1).2]
  have hle₁ := slStepOp_le_slObjective hbdd₁ α₂
  have hdiff_obj : slObjective l₀ V ρ h ϖ₁ u₁ i α₂ - slObjective l₀ V ρ h ϖ₂ u₂ i α₂ =
      (p1Interp ρ u₁ (charFoot ρ h i α₂) - p1Interp ρ u₂ (charFoot ρ h i α₂)) +
        h * ((ϖ₁ - ϖ₂) * α₂) := by rw [slObjective_apply, slObjective_apply]; ring
  have hI_le := (abs_le.mp (abs_p1Interp_sub_p1Interp_le hρ hu_diff (charFoot ρ h i α₂))).2
  have h1 : (ϖ₁ - ϖ₂) * α₂ ≤ |ϖ₁ - ϖ₂| * C_star :=
    ((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_left hα₂ (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_left h1 hh.le]

/-- Uniform `ℓ^∞(ℤ)` Lipschitz dependence of `slValueGrid` on bounded price vectors `w₁, w₂`
(`‖w₁‖ ≤ M`, `‖w₂‖ ≤ M`). -/
theorem abs_slValueGrid_sub_of_price_diff {l₀ V uBar : ℝ → ℝ} {κ T ρ h M : ℝ} {Lv Lu : NNReal}
    {N : ℕ} (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h)
    {w₁ w₂ : Fin N → ℝ} (hw₁ : ‖w₁‖ ≤ M) (hw₂ : ‖w₂‖ ≤ M) :
    ∀ k ≤ N, ∀ i : ℤ,
      |slValueGrid l₀ V uBar ρ h N (extendPrice w₁) k i -
          slValueGrid l₀ V uBar ρ h N (extendPrice w₂) k i| ≤
        ((N - k : ℕ) : ℝ) * h *
          ((2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + M)) / κ) * ‖w₁ - w₂‖ := by
  set Lmax : ℝ := (Lu : ℝ) + T * (Lv : ℝ)
  set C_star : ℝ := (2 * (Lmax + |deriv l₀ 0| + M)) / κ
  have hM0 : 0 ≤ M := (norm_nonneg w₁).trans hw₁
  have hT0 : 0 ≤ T := by rw [← hT]; exact mul_nonneg (Nat.cast_nonneg N) hh.le
  have hC0 : 0 ≤ C_star := div_nonneg (by positivity) hl₀.2.1.le
  have hw₁_bd : ∀ k < N, |extendPrice w₁ k| ≤ M :=
    fun k hk ↦ (abs_extendPrice_le_norm w₁ hk).trans hw₁
  have hw₂_bd : ∀ k < N, |extendPrice w₂ k| ≤ M :=
    fun k hk ↦ (abs_extendPrice_le_norm w₂ hk).trans hw₂
  suffices hback : ∀ d ≤ N, ∀ i : ℤ,
      |slValueGrid l₀ V uBar ρ h N (extendPrice w₁) (N - d) i -
          slValueGrid l₀ V uBar ρ h N (extendPrice w₂) (N - d) i| ≤
        (d : ℝ) * h * C_star * ‖w₁ - w₂‖ by
    intro k hk i; have hd := hback (N - k) (Nat.sub_le N k) i
    rwa [show N - (N - k) = k by omega] at hd
  intro d hd
  induction d with
  | zero =>
    intro i; simp only [Nat.sub_zero, slValueGrid_terminal, sub_self, abs_zero, Nat.cast_zero,
      zero_mul, le_rfl]
  | succ d ih =>
    intro i
    have hlt : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    set k := N - (d + 1)
    have hu₁_lip := slValueGrid_gridLipschitz_horizon hT hl₀ hData hρ hh (extendPrice w₁)
      (Nat.sub_le N d)
    have hu₂_lip := slValueGrid_gridLipschitz_horizon hT hl₀ hData hρ hh (extendPrice w₂)
      (Nat.sub_le N d)
    have hwk_diff : |extendPrice w₁ k - extendPrice w₂ k| ≤ ‖w₁ - w₂‖ := by
      rw [extendPrice_of_lt w₁ hlt, extendPrice_of_lt w₂ hlt, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (w₁ - w₂) ⟨k, hlt⟩
    have hα₁_bd : |slMinSelector l₀ V ρ h (extendPrice w₁ k)
        (slValueGrid l₀ V uBar ρ h N (extendPrice w₁) (N - d)) i| ≤ C_star := by
      simpa only [hsucc] using abs_slMinSelector_le hT hl₀ hData hρ hh (extendPrice w₁) hw₁_bd hlt i
    have hα₂_bd : |slMinSelector l₀ V ρ h (extendPrice w₂ k)
        (slValueGrid l₀ V uBar ρ h N (extendPrice w₂) (N - d)) i| ≤ C_star := by
      simpa only [hsucc] using abs_slMinSelector_le hT hl₀ hData hρ hh (extendPrice w₂) hw₂_bd hlt i
    rw [slValueGrid_step l₀ V uBar ρ h hlt (extendPrice w₁) i,
      slValueGrid_step l₀ V uBar ρ h hlt (extendPrice w₂) i, hsucc]
    have h12 := slStepOp_sub_le_of_price_diff (extendPrice w₁ k) (extendPrice w₂ k)
      hl₀ hρ hh hu₁_lip hu₂_lip (ih (Nat.le_of_succ_le hd)) i hα₂_bd
    have h21 := slStepOp_sub_le_of_price_diff (extendPrice w₂ k) (extendPrice w₁ k)
      hl₀ hρ hh hu₂_lip hu₁_lip
      (fun j ↦ by rw [abs_sub_comm]; exact ih (Nat.le_of_succ_le hd) j) i hα₁_bd
    rw [abs_sub_comm (extendPrice w₂ k)] at h21
    have hmul : h * C_star * |extendPrice w₁ k - extendPrice w₂ k| ≤ h * C_star * ‖w₁ - w₂‖ :=
      mul_le_mul_of_nonneg_left hwk_diff (by positivity)
    have hcast : ((d + 1 : ℕ) : ℝ) * h * C_star * ‖w₁ - w₂‖ =
        (d : ℝ) * h * C_star * ‖w₁ - w₂‖ + h * C_star * ‖w₁ - w₂‖ := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `1/2`-Hölder estimate on the optimal control `slMinSelector` over all nodes `i : ℤ`
with respect to bounded price vectors `w₁, w₂ : Fin N → ℝ`. -/
theorem sq_sub_slMinSelector_le_of_price_diff {l₀ V uBar : ℝ → ℝ} {κ T ρ h M : ℝ} {Lv Lu : NNReal}
    {N : ℕ} (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h)
    {w₁ w₂ : Fin N → ℝ} (hw₁ : ‖w₁‖ ≤ M) (hw₂ : ‖w₂‖ ≤ M) {k : ℕ} (hk : k < N) (i : ℤ) :
    let u₁ := slValueGrid l₀ V uBar ρ h N (extendPrice w₁) (k + 1)
    let u₂ := slValueGrid l₀ V uBar ρ h N (extendPrice w₂) (k + 1)
    let C_star := (2 * (((Lu : ℝ) + T * (Lv : ℝ)) + |deriv l₀ 0| + M)) / κ
    (κ * h / 2) *
        (slMinSelector l₀ V ρ h (extendPrice w₁ k) u₁ i -
          slMinSelector l₀ V ρ h (extendPrice w₂ k) u₂ i) ^ 2 ≤
      2 * (T + h) * C_star * ‖w₁ - w₂‖ := by
  intro u₁ u₂ C_star
  have hM0 : 0 ≤ M := (norm_nonneg w₁).trans hw₁
  have hT0 : 0 ≤ T := by rw [← hT]; exact mul_nonneg (Nat.cast_nonneg N) hh.le
  have hC0 : 0 ≤ C_star := div_nonneg (by positivity) hl₀.2.1.le
  have hw₁_bd : ∀ m < N, |extendPrice w₁ m| ≤ M :=
    fun m hm ↦ (abs_extendPrice_le_norm w₁ hm).trans hw₁
  have hw₂_bd : ∀ m < N, |extendPrice w₂ m| ≤ M :=
    fun m hm ↦ (abs_extendPrice_le_norm w₂ hm).trans hw₂
  have hu₁_lip := slValueGrid_gridLipschitz_horizon hT hl₀ hData hρ hh (extendPrice w₁)
    (Nat.succ_le_of_lt hk)
  have hu₂_lip := slValueGrid_gridLipschitz_horizon hT hl₀ hData hρ hh (extendPrice w₂)
    (Nat.succ_le_of_lt hk)
  have hu₁_conv := slValueGrid_isGridConvex N hl₀ hData hρ hh (extendPrice w₁) (k + 1)
    (Nat.succ_le_of_lt hk)
  have hu₂_conv := slValueGrid_isGridConvex N hl₀ hData hρ hh (extendPrice w₂) (k + 1)
    (Nat.succ_le_of_lt hk)
  let α₁ := slMinSelector l₀ V ρ h (extendPrice w₁ k) u₁ i
  let α₂ := slMinSelector l₀ V ρ h (extendPrice w₂ k) u₂ i
  have hl₁ := isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := extendPrice w₁ k)
    hl₀ hρ hh hu₁_lip i
  have hl₂ := isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := extendPrice w₂ k)
    hl₀ hρ hh hu₂_lip i
  have hq₁ := slObjective_quadratic_growth_of_mem_slMinimizerSet hl₀ hρ hh hu₁_conv hl₁.1 α₂
  have hq₂ := slObjective_quadratic_growth_of_mem_slMinimizerSet hl₀ hρ hh hu₂_conv hl₂.1 α₁
  have hu_diff : ∀ j : ℤ, |u₁ j - u₂ j| ≤ T * C_star * ‖w₁ - w₂‖ := fun j ↦ by
    have hd := abs_slValueGrid_sub_of_price_diff hT hl₀ hData hρ hh hw₁ hw₂ (k + 1)
      (Nat.succ_le_of_lt hk) j
    have hNk : ((N - (k + 1) : ℕ) : ℝ) * h ≤ T := by
      rw [← hT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N _)) hh.le
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNk hC0) (norm_nonneg _))
  have hI_bd : ∀ y : ℝ, |p1Interp ρ u₁ y - p1Interp ρ u₂ y| ≤ T * C_star * ‖w₁ - w₂‖ :=
    abs_p1Interp_sub_p1Interp_le hρ hu_diff
  have hwk_diff : |extendPrice w₁ k - extendPrice w₂ k| ≤ ‖w₁ - w₂‖ := by
    rw [extendPrice_of_lt w₁ hk, extendPrice_of_lt w₂ hk, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (w₁ - w₂) ⟨k, hk⟩
  have hα₁_bd := abs_slMinSelector_le hT hl₀ hData hρ hh (extendPrice w₁) hw₁_bd hk i
  have hα₂_bd := abs_slMinSelector_le hT hl₀ hData hρ hh (extendPrice w₂) hw₂_bd hk i
  have hg_diff : ∀ α : ℝ, |α| ≤ C_star →
      |slObjective l₀ V ρ h (extendPrice w₁ k) u₁ i α -
          slObjective l₀ V ρ h (extendPrice w₂ k) u₂ i α| ≤
        (T + h) * C_star * ‖w₁ - w₂‖ := fun α hα ↦ by
    rw [slObjective_apply, slObjective_apply,
      show (p1Interp ρ u₁ (charFoot ρ h i α) + h * (l₀ α + V (gridX ρ i) + extendPrice w₁ k * α)) -
        (p1Interp ρ u₂ (charFoot ρ h i α) + h * (l₀ α + V (gridX ρ i) + extendPrice w₂ k * α)) =
        (p1Interp ρ u₁ (charFoot ρ h i α) - p1Interp ρ u₂ (charFoot ρ h i α)) +
          h * ((extendPrice w₁ k - extendPrice w₂ k) * α) by ring]
    have hw_abs : |h * ((extendPrice w₁ k - extendPrice w₂ k) * α)| ≤ h * C_star * ‖w₁ - w₂‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hh]
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul hwk_diff hα (abs_nonneg _) (norm_nonneg _)) hh.le]
    exact (abs_add_le _ _).trans ((add_le_add (hI_bd _) hw_abs).trans_eq (by ring))
  have hd₂ := (abs_le.mp (hg_diff α₂ hα₂_bd)).2
  have hd₁ := (abs_le.mp (hg_diff α₁ hα₁_bd)).1
  rw [show (α₂ - α₁) ^ 2 = (α₁ - α₂) ^ 2 by ring] at hq₁
  change (κ * h / 2) * (α₁ - α₂) ^ 2 ≤ 2 * (T + h) * C_star * ‖w₁ - w₂‖; linarith

/-! ### Section 3: `ℓ¹(ℤ)` Continuity of Forward Densities and Continuity of `discretePriceMap` -/

/-- Global `ℓ¹(ℤ)` Lipschitz bound `(4 / ρ) * |y₁ - y₂|` on the basis vector `i ↦ p1Basis ρ i y`. -/
theorem tsum_abs_p1Basis_sub_le {ρ : ℝ} (hρ : 0 < ρ) (y₁ y₂ : ℝ) :
    Summable (fun i : ℤ ↦ |p1Basis ρ i y₁ - p1Basis ρ i y₂|) ∧
      (∑' i : ℤ, |p1Basis ρ i y₁ - p1Basis ρ i y₂|) ≤ (4 / ρ) * |y₁ - y₂| := by
  have hsumm : Summable (fun i : ℤ ↦ |p1Basis ρ i y₁ - p1Basis ρ i y₂|) :=
    ((summable_p1Basis hρ y₁).sub (summable_p1Basis hρ y₂)).norm.congr fun i ↦ Real.norm_eq_abs _
  refine ⟨hsumm, ?_⟩
  rcases le_or_gt ρ |y₁ - y₂| with hge | hlt
  · have h2 : (∑' i : ℤ, |p1Basis ρ i y₁ - p1Basis ρ i y₂|) ≤ 2 := by
      have hterm : ∀ i : ℤ,
          |p1Basis ρ i y₁ - p1Basis ρ i y₂| ≤ p1Basis ρ i y₁ + p1Basis ρ i y₂ := fun i ↦
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (p1Basis_nonneg ρ i y₁), abs_of_nonneg (p1Basis_nonneg ρ i y₂)])
      refine (hsumm.tsum_le_tsum hterm ((summable_p1Basis hρ y₁).add
        (summable_p1Basis hρ y₂))).trans_eq ?_
      rw [(summable_p1Basis hρ y₁).tsum_add (summable_p1Basis hρ y₂), tsum_p1Basis hρ,
        tsum_p1Basis hρ]; norm_num
    have h1 : (1 : ℝ) ≤ |y₁ - y₂| / ρ := (one_le_div hρ).mpr hge
    exact h2.trans (by linarith [show 4 * (|y₁ - y₂| / ρ) = (4 / ρ) * |y₁ - y₂| by ring])
  · let m : ℤ := ⌊y₁ / ρ⌋
    let S : Finset ℤ := Finset.Icc (m - 1) (m + 2)
    have hy₁_lo : (m : ℝ) * ρ ≤ y₁ := (le_div_iff₀ hρ).mp (Int.floor_le (y₁ / ρ))
    have hy₁_hi : y₁ < ((m : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (y₁ / ρ))
    have hlt_lu := abs_lt.mp hlt
    have hy₂_lo : (m : ℝ) * ρ - ρ < y₂ := by linarith [hlt_lu.2]
    have hy₂_hi : y₂ < ((m : ℝ) + 1) * ρ + ρ := by linarith [hlt_lu.1]
    have hsupp : ∀ i ∉ S, |p1Basis ρ i y₁ - p1Basis ρ i y₂| = 0 := fun i hi ↦ by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hi
      rcases hi with hleft | hright
      · have hile : (i : ℝ) ≤ (m : ℝ) - 2 := by
          have h' : i ≤ m - 2 := by omega
          exact_mod_cast h'
        have hxi : gridX ρ i ≤ (m : ℝ) * ρ - 2 * ρ := by
          rw [gridX_apply]; linarith [mul_le_mul_of_nonneg_right hile hρ.le]
        have hd₁ : ρ ≤ |y₁ - gridX ρ i| := (by linarith : ρ ≤ y₁ - gridX ρ i).trans (le_abs_self _)
        have hd₂ : ρ ≤ |y₂ - gridX ρ i| := (by linarith : ρ ≤ y₂ - gridX ρ i).trans (le_abs_self _)
        rw [p1Basis_eq_zero_of_abs_ge hρ hd₁, p1Basis_eq_zero_of_abs_ge hρ hd₂, sub_self, abs_zero]
      · have hige : (m : ℝ) + 3 ≤ (i : ℝ) := by
          have h' : m + 3 ≤ i := by omega
          exact_mod_cast h'
        have hxi : ((m : ℝ) + 1) * ρ + 2 * ρ ≤ gridX ρ i := by
          rw [gridX_apply]; linarith [mul_le_mul_of_nonneg_right hige hρ.le]
        have hd₁ : ρ ≤ |y₁ - gridX ρ i| := by
          rw [abs_sub_comm]; exact (by linarith : ρ ≤ gridX ρ i - y₁).trans (le_abs_self _)
        have hd₂ : ρ ≤ |y₂ - gridX ρ i| := by
          rw [abs_sub_comm]; exact (by linarith : ρ ≤ gridX ρ i - y₂).trans (le_abs_self _)
        rw [p1Basis_eq_zero_of_abs_ge hρ hd₁, p1Basis_eq_zero_of_abs_ge hρ hd₂, sub_self, abs_zero]
    rw [tsum_eq_sum hsupp]
    have hcard : S.card = 4 := by simp only [S, Int.card_Icc]; omega
    calc ∑ i ∈ S, |p1Basis ρ i y₁ - p1Basis ρ i y₂|
        ≤ ∑ _i ∈ S, (|y₁ - y₂| / ρ) := Finset.sum_le_sum fun i _ ↦ abs_p1Basis_sub_le hρ i y₁ y₂
      _ = (S.card : ℝ) * (|y₁ - y₂| / ρ) := by simp
      _ = (4 / ρ) * |y₁ - y₂| := by rw [hcard]; norm_num; ring

/-- One-step `ℓ¹(ℤ)` stability of `slTransportStep` with respect to both density and control. -/
theorem tsum_abs_slTransportStep_sub_le {ρ h E_α : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h)
    {α₁ α₂ m₁ m₂ : ℤ → ℝ} (hα : ∀ j : ℤ, |α₁ j - α₂ j| ≤ E_α)
    (hm₁_nn : ∀ j : ℤ, 0 ≤ m₁ j) (hm₁_sum : Summable (fun j : ℤ ↦ m₁ j * ρ))
    (hm₂_nn : ∀ j : ℤ, 0 ≤ m₂ j) (hm₂_sum : Summable (fun j : ℤ ↦ m₂ j * ρ))
    (hm₂_mass : (∑' j : ℤ, m₂ j * ρ) = 1) :
    Summable (fun i : ℤ ↦ |slTransportStep ρ h α₁ m₁ i - slTransportStep ρ h α₂ m₂ i| * ρ) ∧
      (∑' i : ℤ, |slTransportStep ρ h α₁ m₁ i - slTransportStep ρ h α₂ m₂ i| * ρ) ≤
        (∑' j : ℤ, |m₁ j - m₂ j| * ρ) + (4 * h / ρ) * E_α := by
  have hm₁_abs : Summable (fun j : ℤ ↦ |m₁ j|) :=
    (hm₁_sum.mul_right ρ⁻¹).congr fun j ↦ by
      rw [mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one, abs_of_nonneg (hm₁_nn j)]
  have hm₂_abs : Summable (fun j : ℤ ↦ |m₂ j|) :=
    (hm₂_sum.mul_right ρ⁻¹).congr fun j ↦ by
      rw [mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one, abs_of_nonneg (hm₂_nn j)]
  have hm_diff_sum : Summable (fun j : ℤ ↦ |m₁ j - m₂ j| * ρ) :=
    ((hm₁_abs.add hm₂_abs).mul_right ρ).of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) hρ.le)
      fun _ ↦ mul_le_mul_of_nonneg_right (abs_sub _ _) hρ.le
  have hts₁ := tsum_slTransportStep_mul hρ h α₁ hm₁_abs
  have hts₂ := tsum_slTransportStep_mul hρ h α₂ hm₂_abs
  have hdiff_summ : Summable (fun i : ℤ ↦
      |slTransportStep ρ h α₁ m₁ i - slTransportStep ρ h α₂ m₂ i| * ρ) :=
    ((hts₁.1.norm).add (hts₂.1.norm)).of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) hρ.le)
      fun i ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hρ]
        linarith [mul_le_mul_of_nonneg_right
          (abs_sub (slTransportStep ρ h α₁ m₁ i) (slTransportStep ρ h α₂ m₂ i)) hρ.le]
  refine ⟨hdiff_summ, ?_⟩
  let G₁ : ℤ → ℤ → ℝ := fun j i ↦ p1Basis ρ i (charFoot ρ h j (α₁ j)) * |m₁ j - m₂ j| * ρ
  let G₂ : ℤ → ℤ → ℝ := fun j i ↦
    |p1Basis ρ i (charFoot ρ h j (α₁ j)) - p1Basis ρ i (charFoot ρ h j (α₂ j))| * (m₂ j * ρ)
  have hG₁_nn : ∀ p : ℤ × ℤ, 0 ≤ Function.uncurry G₁ p := fun p ↦
    mul_nonneg (mul_nonneg (p1Basis_nonneg ρ p.2 _) (abs_nonneg _)) hρ.le
  have hG₂_nn : ∀ p : ℤ × ℤ, 0 ≤ Function.uncurry G₂ p := fun p ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg (hm₂_nn p.1) hρ.le)
  have hG₁_col : ∀ j : ℤ, Summable (G₁ j) := fun j ↦ by
    rw [show G₁ j = fun i ↦ p1Basis ρ i (charFoot ρ h j (α₁ j)) * (|m₁ j - m₂ j| * ρ) by
      ext i; dsimp only [G₁]; ring]
    exact (summable_p1Basis hρ _).mul_right _
  have hG₁_tsum : ∀ j : ℤ, (∑' i : ℤ, G₁ j i) = |m₁ j - m₂ j| * ρ := fun j ↦ by
    rw [show G₁ j = fun i ↦ p1Basis ρ i (charFoot ρ h j (α₁ j)) * (|m₁ j - m₂ j| * ρ) by
      ext i; dsimp only [G₁]; ring, tsum_mul_right, tsum_p1Basis hρ, one_mul]
  have hG₁_summ : Summable (Function.uncurry G₁) :=
    (summable_prod_of_nonneg hG₁_nn).mpr ⟨hG₁_col, hm_diff_sum.congr fun j ↦ (hG₁_tsum j).symm⟩
  have hG₂_col : ∀ j : ℤ, Summable (G₂ j) := fun j ↦
    (tsum_abs_p1Basis_sub_le hρ _ _).1.mul_right (m₂ j * ρ)
  have hG₂_tsum : ∀ j : ℤ, (∑' i : ℤ, G₂ j i) ≤ ((4 * h / ρ) * E_α) * (m₂ j * ρ) := fun j ↦ by
    dsimp only [G₂]; rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hm₂_nn j) hρ.le)
    have hb := (tsum_abs_p1Basis_sub_le hρ (charFoot ρ h j (α₁ j)) (charFoot ρ h j (α₂ j))).2
    have hf : |charFoot ρ h j (α₁ j) - charFoot ρ h j (α₂ j)| ≤ h * E_α := by
      rw [charFoot_apply, charFoot_apply, show (gridX ρ j + h * α₁ j) - (gridX ρ j + h * α₂ j) =
        h * (α₁ j - α₂ j) by ring, abs_mul, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (hα j) hh
    exact hb.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring))
  have hG₂_col_summ : Summable (fun j : ℤ ↦ ∑' i : ℤ, G₂ j i) :=
    Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun i ↦ hG₂_nn (j, i)) hG₂_tsum
      (hm₂_sum.mul_left _)
  have hG₂_summ : Summable (Function.uncurry G₂) :=
    (summable_prod_of_nonneg hG₂_nn).mpr ⟨hG₂_col, hG₂_col_summ⟩
  have hpt : ∀ i : ℤ,
      |slTransportStep ρ h α₁ m₁ i - slTransportStep ρ h α₂ m₂ i| * ρ ≤
        (∑' j : ℤ, G₁ j i) + ∑' j : ℤ, G₂ j i := fun i ↦ by
    have hs₁ := summable_slTransportStep_of_summable_abs hρ.le h α₁ hm₁_abs i
    have hs₂ := summable_slTransportStep_of_summable_abs hρ.le h α₂ hm₂_abs i
    rw [slTransportStep_apply, slTransportStep_apply, ← hs₁.tsum_sub hs₂]
    have hnorm_sum := (hs₁.sub hs₂).norm
    have hle1 : |∑' j : ℤ, (p1Basis ρ i (charFoot ρ h j (α₁ j)) * m₁ j -
          p1Basis ρ i (charFoot ρ h j (α₂ j)) * m₂ j)| * ρ ≤
        (∑' j : ℤ, ‖p1Basis ρ i (charFoot ρ h j (α₁ j)) * m₁ j -
          p1Basis ρ i (charFoot ρ h j (α₂ j)) * m₂ j‖) * ρ := by
      rw [← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnorm_sum) hρ.le
    rw [← tsum_mul_right] at hle1; refine hle1.trans ?_
    have hr₁ : Summable (fun j : ℤ ↦ G₁ j i) := hG₁_summ.prod_symm.prod_factor i
    have hr₂ : Summable (fun j : ℤ ↦ G₂ j i) := hG₂_summ.prod_symm.prod_factor i
    rw [← hr₁.tsum_add hr₂]
    refine (hnorm_sum.mul_right ρ).tsum_le_tsum (fun j ↦ ?_) (hr₁.add hr₂)
    rw [Real.norm_eq_abs, show p1Basis ρ i (charFoot ρ h j (α₁ j)) * m₁ j -
        p1Basis ρ i (charFoot ρ h j (α₂ j)) * m₂ j =
        p1Basis ρ i (charFoot ρ h j (α₁ j)) * (m₁ j - m₂ j) +
          (p1Basis ρ i (charFoot ρ h j (α₁ j)) - p1Basis ρ i (charFoot ρ h j (α₂ j))) * m₂ j by
      ring]
    have htri := abs_add_le (p1Basis ρ i (charFoot ρ h j (α₁ j)) * (m₁ j - m₂ j))
      ((p1Basis ρ i (charFoot ρ h j (α₁ j)) - p1Basis ρ i (charFoot ρ h j (α₂ j))) * m₂ j)
    rw [abs_mul, abs_mul, abs_of_nonneg (p1Basis_nonneg ρ i _), abs_of_nonneg (hm₂_nn j)] at htri
    dsimp only [G₁, G₂]; linarith [mul_le_mul_of_nonneg_right htri hρ.le]
  have hrow₁ : Summable (fun i : ℤ ↦ ∑' j : ℤ, G₁ j i) := hG₁_summ.prod_symm.prod
  have hrow₂ : Summable (fun i : ℤ ↦ ∑' j : ℤ, G₂ j i) := hG₂_summ.prod_symm.prod
  calc (∑' i : ℤ, |slTransportStep ρ h α₁ m₁ i - slTransportStep ρ h α₂ m₂ i| * ρ)
      ≤ ∑' i : ℤ, ((∑' j : ℤ, G₁ j i) + ∑' j : ℤ, G₂ j i) :=
        hdiff_summ.tsum_le_tsum hpt (hrow₁.add hrow₂)
    _ = (∑' j : ℤ, ∑' i : ℤ, G₁ j i) + ∑' j : ℤ, ∑' i : ℤ, G₂ j i := by
        rw [hrow₁.tsum_add hrow₂, hG₁_summ.tsum_comm, hG₂_summ.tsum_comm]
    _ ≤ (∑' j : ℤ, |m₁ j - m₂ j| * ρ) + ∑' j : ℤ, ((4 * h / ρ) * E_α) * (m₂ j * ρ) := by
        simp only [hG₁_tsum]
        exact add_le_add le_rfl (hG₂_col_summ.tsum_le_tsum hG₂_tsum (hm₂_sum.mul_left _))
    _ = (∑' j : ℤ, |m₁ j - m₂ j| * ρ) + (4 * h / ρ) * E_α := by
        rw [tsum_mul_left, hm₂_mass, mul_one]

/-- Multi-step `ℓ¹(ℤ)` stability of `slDensityGrid` under uniform control perturbations `E_α`. -/
theorem tsum_abs_slDensityGrid_sub_le {ρ h E_α : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h)
    {mBar : ℝ → ℝ} (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1)
    {N : ℕ} {α₁ α₂ : ℕ → ℤ → ℝ} (hα : ∀ k < N, ∀ j : ℤ, |α₁ k j - α₂ k j| ≤ E_α) :
    ∀ k ≤ N,
      Summable (fun i : ℤ ↦
        |slDensityGrid mBar ρ h α₁ k i - slDensityGrid mBar ρ h α₂ k i| * ρ) ∧
      (∑' i : ℤ, |slDensityGrid mBar ρ h α₁ k i - slDensityGrid mBar ρ h α₂ k i| * ρ) ≤
        (k : ℝ) * ((4 * h / ρ) * E_α) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [slDensityGrid_zero, sub_self, abs_zero, zero_mul]; exact summable_zero
    · simp only [slDensityGrid_zero, sub_self, abs_zero, zero_mul, tsum_zero, Nat.cast_zero,
        le_rfl]
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    rcases ih hkN.le with ⟨_, hle⟩
    have hm₁ := slDensityGrid_nonneg_and_mass_one hρ h mBar α₁ hmBar_nn hmBar_sum hmBar_mass k
    have hm₂ := slDensityGrid_nonneg_and_mass_one hρ h mBar α₂ hmBar_nn hmBar_sum hmBar_mass k
    have hstep := tsum_abs_slTransportStep_sub_le hρ hh (hα k hkN)
      hm₁.1 hm₁.2.1 hm₂.1 hm₂.2.1 hm₂.2.2
    refine ⟨by simpa only [slDensityGrid_succ] using hstep.1, ?_⟩
    simp_rw [slDensityGrid_succ]
    rw [show ((k + 1 : ℕ) : ℝ) * ((4 * h / ρ) * E_α) =
      (k : ℝ) * ((4 * h / ρ) * E_α) + (4 * h / ρ) * E_α by rw [Nat.cast_add, Nat.cast_one]; ring]
    linarith [hstep.2]

/-! ### Section 4: Price Box, Price Update Map, Kakutani Fixed Point, and Main Existence -/

/-- The compact convex finite-horizon price box `[-M, M]^N ⊆ (Fin N → ℝ)`. -/
def priceBox (M : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {w : Fin N → ℝ | ∀ k : Fin N, w k ∈ Set.Icc (-M) M}

theorem priceBox_def (M : ℝ) (N : ℕ) :
    priceBox M N = {w : Fin N → ℝ | ∀ k : Fin N, w k ∈ Set.Icc (-M) M} := rfl

@[simp, grind =] theorem mem_priceBox_iff {M : ℝ} {N : ℕ} {w : Fin N → ℝ} :
    w ∈ priceBox M N ↔ ∀ k : Fin N, w k ∈ Set.Icc (-M) M := Iff.rfl

theorem priceBox_eq_univ_pi (M : ℝ) (N : ℕ) :
    priceBox M N = Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-M) M := by
  ext w; simp only [priceBox_def, Set.mem_ofPred_eq, Set.mem_univ_pi]

theorem priceBox_nonempty {M : ℝ} (hM : 0 ≤ M) (N : ℕ) : (priceBox M N).Nonempty :=
  ⟨0, fun _ ↦ ⟨by simp; linarith, by simp [hM]⟩⟩

theorem isCompact_priceBox (M : ℝ) (N : ℕ) : IsCompact (priceBox M N) := by
  rw [priceBox_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem convex_priceBox (M : ℝ) (N : ℕ) : Convex ℝ (priceBox M N) := by
  rw [priceBox_eq_univ_pi]; exact convex_pi fun _ _ ↦ convex_Icc (-M) M

theorem norm_le_of_mem_priceBox {M : ℝ} {N : ℕ} (hM : 0 ≤ M) {w : Fin N → ℝ}
    (hw : w ∈ priceBox M N) : ‖w‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).mpr fun k ↦ by rw [Real.norm_eq_abs]; exact abs_le.mpr (hw k)

/-- Optimal control field associated with a finite-horizon price candidate `w : Fin N → ℝ`. -/
noncomputable def candidateControl (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (w : Fin N → ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  slMinSelector l₀ V ρ h (extendPrice w k)
    (slValueGrid l₀ V uBar ρ h N (extendPrice w) (k + 1)) i

theorem candidateControl_def (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) :
    candidateControl l₀ V uBar ρ h N w = fun k i ↦
      slMinSelector l₀ V ρ h (extendPrice w k)
        (slValueGrid l₀ V uBar ρ h N (extendPrice w) (k + 1)) i := rfl

@[simp, grind =] theorem candidateControl_apply (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (w : Fin N → ℝ) (k : ℕ) (i : ℤ) :
    candidateControl l₀ V uBar ρ h N w k i =
      slMinSelector l₀ V ρ h (extendPrice w k)
        (slValueGrid l₀ V uBar ρ h N (extendPrice w) (k + 1)) i := rfl

/-- Forward discrete density associated with a finite-horizon price candidate `w : Fin N → ℝ`. -/
noncomputable def candidateDensity (l₀ V uBar mBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (w : Fin N → ℝ) : ℕ → ℤ → ℝ :=
  slDensityGrid mBar ρ h (candidateControl l₀ V uBar ρ h N w)

theorem candidateDensity_def (l₀ V uBar mBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) :
    candidateDensity l₀ V uBar mBar ρ h N w =
      slDensityGrid mBar ρ h (candidateControl l₀ V uBar ρ h N w) := rfl

@[simp, grind =] theorem candidateDensity_apply (l₀ V uBar mBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (w : Fin N → ℝ) (k : ℕ) (i : ℤ) :
    candidateDensity l₀ V uBar mBar ρ h N w k i =
      slDensityGrid mBar ρ h (candidateControl l₀ V uBar ρ h N w) k i := rfl

/-- Subdifferential shift `U_{i, k}(w) = -w_k - l_0'(α_{i, k}(w))` entering Step 2 of Section 6. -/
noncomputable def candidateShift (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (w : Fin N → ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  -extendPrice w k - deriv l₀ (candidateControl l₀ V uBar ρ h N w k i)

theorem candidateShift_def (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) :
    candidateShift l₀ V uBar ρ h N w = fun k i ↦
      -extendPrice w k - deriv l₀ (candidateControl l₀ V uBar ρ h N w k i) := rfl

@[simp, grind =] theorem candidateShift_apply (l₀ V uBar : ℝ → ℝ) (ρ h : ℝ) (N : ℕ)
    (w : Fin N → ℝ) (k : ℕ) (i : ℤ) :
    candidateShift l₀ V uBar ρ h N w k i =
      -extendPrice w k - deriv l₀ (candidateControl l₀ V uBar ρ h N w k i) := rfl

/-- Crucial `w`-independent uniform bound `|candidateShift ... w k i| ≤ Lu + T * Lv` for ALL
`w : Fin N → ℝ`, `k < N`, and `i : ℤ`. -/
theorem abs_candidateShift_le {l₀ V uBar : ℝ → ℝ} {κ T ρ h : ℝ} {Lv Lu : NNReal}
    {N : ℕ} (hT : (N : ℝ) * h = T) (hl₀ : IsUniformlyConvexCost l₀ κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hρ : 0 < ρ) (hh : 0 < h)
    (w : Fin N → ℝ) {k : ℕ} (hk : k < N) (i : ℤ) :
    |candidateShift l₀ V uBar ρ h N w k i| ≤ (Lu : ℝ) + T * (Lv : ℝ) := by
  rw [candidateShift_apply, show -extendPrice w k -
      deriv l₀ (candidateControl l₀ V uBar ρ h N w k i) =
    -(deriv l₀ (candidateControl l₀ V uBar ρ h N w k i) + extendPrice w k) by ring, abs_neg]
  have hu_lip := slValueGrid_gridLipschitz_horizon hT hl₀ hData hρ hh (extendPrice w)
    (Nat.succ_le_of_lt hk)
  exact abs_deriv_add_price_le_of_slMinimizerSet hl₀ hρ hh hu_lip
    (isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := extendPrice w k) hl₀ hρ hh hu_lip i).1

private theorem abs_deriv_H_sub_le {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (p q : ℝ) :
    |deriv (H 0) p - deriv (H 0) q| ≤ κ⁻¹ * |p - q| := by
  have hκ0 : 0 ≤ κ⁻¹ := inv_nonneg.mpr hLeg.1.2.1.le
  rw [hLeg.deriv_p 0 p, hLeg.deriv_p 0 q, neg_sub_neg, abs_sub_comm]
  have hl := hLeg.1.lipschitzWith_marginalCostInv.dist_le_mul (-p) (-q)
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hκ0,
    show -p - -q = -(p - q) by ring, abs_neg] at hl

private theorem summable_deriv_H_mul_density {l₀ V : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ ρ B_U : ℝ} (ϖ : ℝ) {U mk : ℤ → ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hρ : 0 < ρ) (hU : ∀ i : ℤ, |U i| ≤ B_U) (hmk_nn : ∀ i : ℤ, 0 ≤ mk i)
    (hmk_sum : Summable (fun i : ℤ ↦ mk i * ρ)) :
    Summable (fun i : ℤ ↦ deriv (H (gridX ρ i)) (ϖ + U i) * mk i * ρ) := by
  have hκ0 : 0 ≤ κ⁻¹ := inv_nonneg.mpr hLeg.1.2.1.le
  refine Summable.of_norm_bounded
    (g := fun i : ℤ ↦ (|deriv (H 0) 0| + κ⁻¹ * (|ϖ| + B_U)) * (mk i * ρ))
    (hmk_sum.mul_left _) fun i ↦ ?_
  have hm_i : 0 ≤ mk i * ρ := mul_nonneg (hmk_nn i) hρ.le
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hm_i,
    hLeg.deriv_p_indep_x (gridX ρ i) 0]
  refine mul_le_mul_of_nonneg_right ?_ hm_i
  have htri := abs_sub_abs_le_abs_sub (deriv (H 0) (ϖ + U i)) (deriv (H 0) 0)
  have hlip := abs_deriv_H_sub_le hLeg (ϖ + U i) 0; rw [sub_zero] at hlip
  have habs : |ϖ + U i| ≤ |ϖ| + B_U := by linarith [abs_add_le ϖ (U i), hU i]
  nlinarith

/-- Single-step updated price `ϖ̃_k(w)` solving `priceBalanceMap H ρ (U_k(w)) (m_k(w)) ϖ̃ = -Q(t_k)`
when a solution exists, and `0` otherwise. -/
noncomputable def discretePriceStep (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ)
    (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) (k : Fin N) : ℝ := by
  classical
  exact if hex : ∃ ϖ : ℝ, priceBalanceMap H ρ
      (candidateShift l₀ V uBar ρ h N w k.1)
      (candidateDensity l₀ V uBar mBar ρ h N w k.1) ϖ = -Q (gridT h k.1)
    then Classical.choose hex else 0

theorem discretePriceStep_def (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ)
    (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) (k : Fin N) :
    discretePriceStep H l₀ V uBar mBar Q ρ h N w k = by
      classical
      exact if hex : ∃ ϖ : ℝ, priceBalanceMap H ρ
          (candidateShift l₀ V uBar ρ h N w k.1)
          (candidateDensity l₀ V uBar mBar ρ h N w k.1) ϖ = -Q (gridT h k.1)
        then Classical.choose hex else 0 := rfl

/-- Full finite-horizon price update operator `Φ_ϖ : (Fin N → ℝ) → (Fin N → ℝ)`. -/
noncomputable def discretePriceMap (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ)
    (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun k ↦ discretePriceStep H l₀ V uBar mBar Q ρ h N w k

theorem discretePriceMap_def (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) :
    discretePriceMap H l₀ V uBar mBar Q ρ h N =
      fun w k ↦ discretePriceStep H l₀ V uBar mBar Q ρ h N w k := rfl

@[simp, grind =] theorem discretePriceMap_apply (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ)
    (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) (k : Fin N) :
    discretePriceMap H l₀ V uBar mBar Q ρ h N w k =
      discretePriceStep H l₀ V uBar mBar Q ρ h N w k := rfl

/-- Set-valued Kakutani correspondence `w ↦ {discretePriceMap ... w}` on `Fin N → ℝ`. -/
noncomputable def discreteKakutaniMap (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ)
    (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {discretePriceMap H l₀ V uBar mBar Q ρ h N w}

theorem discreteKakutaniMap_def (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ)
    (ρ h : ℝ) (N : ℕ) (w : Fin N → ℝ) :
    discreteKakutaniMap H l₀ V uBar mBar Q ρ h N w =
      {discretePriceMap H l₀ V uBar mBar Q ρ h N w} := rfl

@[simp, grind =] theorem mem_discreteKakutaniMap_iff (H : ℝ → ℝ → ℝ)
    (l₀ V uBar mBar Q : ℝ → ℝ) (ρ h : ℝ) (N : ℕ) (w w' : Fin N → ℝ) :
    w' ∈ discreteKakutaniMap H l₀ V uBar mBar Q ρ h N w ↔
      w' = discretePriceMap H l₀ V uBar mBar Q ρ h N w := Set.mem_singleton_iff

/-- Exact balance equation and uniform `w`-independent bound satisfied by `discretePriceStep`. -/
theorem discretePriceStep_spec {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H T ρ h C_Q : ℝ} {Lv Lu : NNReal} {N : ℕ}
    (hT : (N : ℝ) * h = T) (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1)
    (hQ : ∀ k < N, |Q (gridT h k)| ≤ C_Q) (w : Fin N → ℝ) (k : Fin N) :
    priceBalanceMap H ρ (candidateShift l₀ V uBar ρ h N w k.1)
        (candidateDensity l₀ V uBar mBar ρ h N w k.1)
        (discretePriceStep H l₀ V uBar mBar Q ρ h N w k) = -Q (gridT h k.1) ∧
      |discretePriceStep H l₀ V uBar mBar Q ρ h N w k| ≤
        (|deriv (H 0) 0| + κ⁻¹ * ((Lu : ℝ) + T * (Lv : ℝ)) + C_Q) / θ := by
  classical
  have hm := slDensityGrid_nonneg_and_mass_one hρ h mBar
    (candidateControl l₀ V uBar ρ h N w) hmBar_nn hmBar_sum hmBar_mass k.1
  have hU := abs_candidateShift_le hT hLeg.1 hData hρ hh w k.2
  have hexu := existsUnique_priceBalanceMap_eq hLeg hH hρ hU hm.1 hm.2.1 hm.2.2 (Q (gridT h k.1))
  have hex : ∃ ϖ : ℝ, priceBalanceMap H ρ (candidateShift l₀ V uBar ρ h N w k.1)
      (candidateDensity l₀ V uBar mBar ρ h N w k.1) ϖ = -Q (gridT h k.1) := hexu.1.exists
  have hsol : priceBalanceMap H ρ (candidateShift l₀ V uBar ρ h N w k.1)
      (candidateDensity l₀ V uBar mBar ρ h N w k.1)
      (discretePriceStep H l₀ V uBar mBar Q ρ h N w k) = -Q (gridT h k.1) := by
    simp only [discretePriceStep, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  exact ⟨hsol, (hexu.2.2 _ hsol).trans
    (div_le_div_of_nonneg_right (by linarith [hQ k.1 k.2]) hH.1.le)⟩

/-- Continuity of `discretePriceMap` on every `priceBox M N`. -/
theorem continuousOn_discretePriceMap {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H T ρ h M : ℝ} {Lv Lu : NNReal} {N : ℕ}
    (hT : (N : ℝ) * h = T) (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1) (hM : 0 ≤ M) :
    ContinuousOn (discretePriceMap H l₀ V uBar mBar Q ρ h N) (priceBox M N) := by
  let C_Q : ℝ := ∑ k : Fin N, |Q (gridT h k.1)|
  have hQ : ∀ k < N, |Q (gridT h k)| ≤ C_Q := fun k hk ↦
    Finset.single_le_sum (f := fun j : Fin N ↦ |Q (gridT h j.1)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨k, hk⟩)
  rw [continuousOn_pi]; intro k w₀ hw₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hθ : 0 < θ := hH.1
  have hθε : 0 < θ * ε := mul_pos hθ hε
  have hκ : 0 < κ := hLeg.1.2.1
  have hκ0 : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
  set B_U : ℝ := (Lu : ℝ) + T * (Lv : ℝ)
  set C_star : ℝ := (2 * (B_U + |deriv l₀ 0| + M)) / κ
  have hT0 : 0 ≤ T := by rw [← hT]; exact mul_nonneg (Nat.cast_nonneg N) hh.le
  have hC_star0 : 0 ≤ C_star := div_nonneg (by positivity) hκ.le
  let ϖ₀ := discretePriceStep H l₀ V uBar mBar Q ρ h N w₀ k
  have hspec₀ := discretePriceStep_spec hT hLeg hH hData hρ hh hmBar_nn hmBar_sum hmBar_mass
    hQ w₀ k
  set M_H : ℝ := |deriv (H 0) 0| + κ⁻¹ * (|ϖ₀| + B_U) + 1
  have hM_H_pos : 0 < M_H := by positivity
  have huc_deriv : UniformContinuousOn (deriv l₀) (Set.Icc (-C_star) C_star) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hLeg.1.continuous_deriv.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_deriv
  obtain ⟨η_d, hη_d_pos, hη_d⟩ := huc_deriv ((θ * ε / 4) / (κ⁻¹ + 1)) (by positivity)
  let δ₁ : ℝ := min 1 ((θ * ε / 4) / (κ⁻¹ + 1))
  let η_α : ℝ := min η_d ((θ * ε / (4 * M_H)) / ((N : ℝ) * (4 * h / ρ) + 1))
  have hη_α_pos : 0 < η_α := lt_min hη_d_pos (by positivity)
  let δ₂ : ℝ := (κ * h / 2) * η_α ^ 2 / (2 * (T + h) * C_star + 1)
  refine ⟨min δ₁ δ₂, lt_min (lt_min zero_lt_one (by positivity)) (by positivity),
    fun w hw hdist ↦ ?_⟩
  have hw₀_norm : ‖w₀‖ ≤ M := norm_le_of_mem_priceBox hM hw₀
  have hw_norm : ‖w‖ ≤ M := norm_le_of_mem_priceBox hM hw
  have hdist₁ : ‖w - w₀‖ < δ₁ := by
    simpa only [dist_eq_norm] using hdist.trans_le (min_le_left _ _)
  have hdist₂ : ‖w - w₀‖ < δ₂ := by
    simpa only [dist_eq_norm] using hdist.trans_le (min_le_right _ _)
  have hα_diff : ∀ m < N, ∀ j : ℤ,
      |candidateControl l₀ V uBar ρ h N w m j -
        candidateControl l₀ V uBar ρ h N w₀ m j| < η_α := fun m hm j ↦ by
    have hsq := sq_sub_slMinSelector_le_of_price_diff hT hLeg.1 hData hρ hh hw_norm hw₀_norm hm j
    have h1 : 2 * (T + h) * C_star * ‖w - w₀‖ < (κ * h / 2) * η_α ^ 2 := by
      have hnn : 0 ≤ 2 * (T + h) * C_star := by positivity
      calc 2 * (T + h) * C_star * ‖w - w₀‖
          ≤ (2 * (T + h) * C_star + 1) * ‖w - w₀‖ := by nlinarith [norm_nonneg (w - w₀)]
        _ < (2 * (T + h) * C_star + 1) * δ₂ := mul_lt_mul_of_pos_left hdist₂ (by positivity)
        _ = (κ * h / 2) * η_α ^ 2 := by
            dsimp only [δ₂]; field_simp [show (2 * (T + h) * C_star + 1) ≠ 0 by positivity]
    have hsq' : |candidateControl l₀ V uBar ρ h N w m j -
        candidateControl l₀ V uBar ρ h N w₀ m j| ^ 2 < η_α ^ 2 := by
      rw [sq_abs]; exact lt_of_mul_lt_mul_left (hsq.trans_lt h1) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 2 hη_α_pos.le hsq'
  have hm_l1_pair := tsum_abs_slDensityGrid_sub_le hρ hh.le hmBar_nn hmBar_sum hmBar_mass
    (fun m hm j ↦ (hα_diff m hm j).le) k.1 k.2.le
  have hm_l1_lt : (∑' i : ℤ, |candidateDensity l₀ V uBar mBar ρ h N w k.1 i -
      candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i| * ρ) < θ * ε / (4 * M_H) := by
    have hkN : (k.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr k.2.le
    have hm1 : (k.1 : ℝ) * (4 * h / ρ) < (N : ℝ) * (4 * h / ρ) + 1 := by
      linarith [mul_le_mul_of_nonneg_right hkN (show 0 ≤ 4 * h / ρ by positivity)]
    have h1 : (k.1 : ℝ) * ((4 * h / ρ) * η_α) < θ * ε / (4 * M_H) :=
      calc (k.1 : ℝ) * ((4 * h / ρ) * η_α)
          = ((k.1 : ℝ) * (4 * h / ρ)) * η_α := by ring
        _ < ((N : ℝ) * (4 * h / ρ) + 1) * η_α := mul_lt_mul_of_pos_right hm1 hη_α_pos
        _ ≤ ((N : ℝ) * (4 * h / ρ) + 1) *
              ((θ * ε / (4 * M_H)) / ((N : ℝ) * (4 * h / ρ) + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = θ * ε / (4 * M_H) := mul_div_cancel₀ _ (by positivity)
    exact hm_l1_pair.2.trans_lt h1
  have hU_diff : ∀ i : ℤ,
      |candidateShift l₀ V uBar ρ h N w₀ k.1 i -
        candidateShift l₀ V uBar ρ h N w k.1 i| ≤
        2 * ((θ * ε / 4) / (κ⁻¹ + 1)) := fun i ↦ by
    rw [abs_sub_comm, candidateShift_apply, candidateShift_apply]
    have hw_i : |extendPrice w k.1 - extendPrice w₀ k.1| ≤ (θ * ε / 4) / (κ⁻¹ + 1) := by
      have hle : |extendPrice w k.1 - extendPrice w₀ k.1| ≤ ‖w - w₀‖ := by
        rw [extendPrice_of_lt w k.2, extendPrice_of_lt w₀ k.2, ← Real.norm_eq_abs]
        exact norm_le_pi_norm (w - w₀) k
      exact hle.trans (hdist₁.le.trans (min_le_right _ _))
    have hα_mem_w : candidateControl l₀ V uBar ρ h N w k.1 i ∈ Set.Icc (-C_star) C_star :=
      abs_le.mp (abs_slMinSelector_le hT hLeg.1 hData hρ hh (extendPrice w)
        (fun m hm ↦ (abs_extendPrice_le_norm w hm).trans hw_norm) k.2 i)
    have hα_mem_w₀ : candidateControl l₀ V uBar ρ h N w₀ k.1 i ∈ Set.Icc (-C_star) C_star :=
      abs_le.mp (abs_slMinSelector_le hT hLeg.1 hData hρ hh (extendPrice w₀)
        (fun m hm ↦ (abs_extendPrice_le_norm w₀ hm).trans hw₀_norm) k.2 i)
    have hd_lt : |deriv l₀ (candidateControl l₀ V uBar ρ h N w k.1 i) -
        deriv l₀ (candidateControl l₀ V uBar ρ h N w₀ k.1 i)| < (θ * ε / 4) / (κ⁻¹ + 1) := by
      have hdist_α : dist (candidateControl l₀ V uBar ρ h N w k.1 i)
          (candidateControl l₀ V uBar ρ h N w₀ k.1 i) < η_d := by
        rw [Real.dist_eq]; exact (hα_diff k.1 k.2 i).trans_le (min_le_left _ _)
      simpa only [Real.dist_eq] using hη_d _ hα_mem_w _ hα_mem_w₀ hdist_α
    rw [show (-extendPrice w k.1 - deriv l₀ (candidateControl l₀ V uBar ρ h N w k.1 i)) -
        (-extendPrice w₀ k.1 - deriv l₀ (candidateControl l₀ V uBar ρ h N w₀ k.1 i)) =
        -(extendPrice w k.1 - extendPrice w₀ k.1) -
          (deriv l₀ (candidateControl l₀ V uBar ρ h N w k.1 i) -
            deriv l₀ (candidateControl l₀ V uBar ρ h N w₀ k.1 i)) by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
  let ϖ_w := discretePriceStep H l₀ V uBar mBar Q ρ h N w k
  have hspec_w := discretePriceStep_spec hT hLeg hH hData hρ hh hmBar_nn hmBar_sum hmBar_mass
    hQ w k
  have hm_w : (∀ i : ℤ, 0 ≤ candidateDensity l₀ V uBar mBar ρ h N w k.1 i) ∧
      Summable (fun i : ℤ ↦ candidateDensity l₀ V uBar mBar ρ h N w k.1 i * ρ) ∧
      (∑' i : ℤ, candidateDensity l₀ V uBar mBar ρ h N w k.1 i * ρ) = 1 :=
    slDensityGrid_nonneg_and_mass_one hρ h mBar
      (candidateControl l₀ V uBar ρ h N w) hmBar_nn hmBar_sum hmBar_mass k.1
  have hm_w₀ : (∀ i : ℤ, 0 ≤ candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i) ∧
      Summable (fun i : ℤ ↦ candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i * ρ) ∧
      (∑' i : ℤ, candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i * ρ) = 1 :=
    slDensityGrid_nonneg_and_mass_one hρ h mBar
      (candidateControl l₀ V uBar ρ h N w₀) hmBar_nn hmBar_sum hmBar_mass k.1
  have hU_w := abs_candidateShift_le hT hLeg.1 hData hρ hh w k.2
  have hU_w₀ := abs_candidateShift_le hT hLeg.1 hData hρ hh w₀ k.2
  have hexu_w := existsUnique_priceBalanceMap_eq hLeg hH hρ hU_w hm_w.1 hm_w.2.1 hm_w.2.2
    (Q (gridT h k.1))
  have hslope_diff : θ * |ϖ_w - ϖ₀| ≤
      |priceBalanceMap H ρ (candidateShift l₀ V uBar ρ h N w₀ k.1)
          (candidateDensity l₀ V uBar mBar ρ h N w₀ k.1) ϖ₀ -
        priceBalanceMap H ρ (candidateShift l₀ V uBar ρ h N w k.1)
          (candidateDensity l₀ V uBar mBar ρ h N w k.1) ϖ₀| := by
    have heq_bal := hspec_w.1.trans hspec₀.1.symm
    rcases le_total ϖ₀ ϖ_w with hle | hle
    · calc θ * |ϖ_w - ϖ₀| = θ * (ϖ_w - ϖ₀) := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        _ ≤ _ := hexu_w.2.1 ϖ₀ ϖ_w hle
        _ = _ := by rw [heq_bal]
        _ ≤ _ := le_abs_self _
    · calc θ * |ϖ_w - ϖ₀| = θ * (ϖ₀ - ϖ_w) := by
            rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        _ ≤ _ := hexu_w.2.1 ϖ_w ϖ₀ hle
        _ = _ := by rw [heq_bal]
        _ ≤ _ := (le_abs_self _).trans_eq (abs_sub_comm _ _)
  have hdp_bd : ∀ i : ℤ,
      |deriv (H (gridX ρ i)) (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i)| ≤ M_H := fun i ↦ by
    rw [hLeg.deriv_p_indep_x (gridX ρ i) 0]
    have htri := abs_sub_abs_le_abs_sub
      (deriv (H 0) (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i)) (deriv (H 0) 0)
    have hlip := abs_deriv_H_sub_le hLeg (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i) 0
    rw [sub_zero] at hlip
    have habs : |ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i| ≤ |ϖ₀| + B_U := by
      linarith [abs_add_le ϖ₀ (candidateShift l₀ V uBar ρ h N w k.1 i), hU_w i]
    dsimp only [M_H]; nlinarith
  let f₀ : ℤ → ℝ := fun i ↦
    deriv (H (gridX ρ i)) (ϖ₀ + candidateShift l₀ V uBar ρ h N w₀ k.1 i) *
      candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i * ρ
  let fw : ℤ → ℝ := fun i ↦
    deriv (H (gridX ρ i)) (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i) *
      candidateDensity l₀ V uBar mBar ρ h N w k.1 i * ρ
  have hf₀_sum : Summable f₀ := summable_deriv_H_mul_density ϖ₀ hLeg hρ hU_w₀ hm_w₀.1 hm_w₀.2.1
  have hfw_sum : Summable fw := summable_deriv_H_mul_density ϖ₀ hLeg hρ hU_w hm_w.1 hm_w.2.1
  have hm_diff_summ : Summable (fun i : ℤ ↦
      |candidateDensity l₀ V uBar mBar ρ h N w k.1 i -
        candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i| * ρ) := hm_l1_pair.1
  have hbal_diff : |priceBalanceMap H ρ (candidateShift l₀ V uBar ρ h N w₀ k.1)
        (candidateDensity l₀ V uBar mBar ρ h N w₀ k.1) ϖ₀ -
      priceBalanceMap H ρ (candidateShift l₀ V uBar ρ h N w k.1)
        (candidateDensity l₀ V uBar mBar ρ h N w k.1) ϖ₀| < θ * ε := by
    rw [priceBalanceMap_apply, priceBalanceMap_apply]
    change |∑' i : ℤ, f₀ i - ∑' i : ℤ, fw i| < θ * ε
    rw [← hf₀_sum.tsum_sub hfw_sum, ← Real.norm_eq_abs]
    have hdom_sum := (hm_diff_summ.mul_left M_H).add
      (hm_w₀.2.1.mul_left (κ⁻¹ * (2 * ((θ * ε / 4) / (κ⁻¹ + 1)))))
    have hterm : ∀ i : ℤ, ‖f₀ i - fw i‖ ≤
        M_H * (|candidateDensity l₀ V uBar mBar ρ h N w k.1 i -
          candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i| * ρ) +
        (κ⁻¹ * (2 * ((θ * ε / 4) / (κ⁻¹ + 1)))) *
          (candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i * ρ) := fun i ↦ by
      rw [Real.norm_eq_abs, show f₀ i - fw i =
          deriv (H (gridX ρ i)) (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i) *
            ((candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i -
              candidateDensity l₀ V uBar mBar ρ h N w k.1 i) * ρ) +
          (deriv (H 0) (ϖ₀ + candidateShift l₀ V uBar ρ h N w₀ k.1 i) -
            deriv (H 0) (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i)) *
            (candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i * ρ) by
        dsimp only [f₀, fw]
        rw [hLeg.deriv_p_indep_x (gridX ρ i) 0, hLeg.deriv_p_indep_x (gridX ρ i) 0]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos hρ, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hdp_bd i) (mul_nonneg (abs_nonneg _) hρ.le)
      · have hm_i : 0 ≤ candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i * ρ :=
          mul_nonneg (hm_w₀.1 i) hρ.le
        rw [abs_mul, abs_of_nonneg hm_i]
        refine mul_le_mul_of_nonneg_right ?_ hm_i
        have hl := abs_deriv_H_sub_le hLeg (ϖ₀ + candidateShift l₀ V uBar ρ h N w₀ k.1 i)
          (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i)
        rw [show (ϖ₀ + candidateShift l₀ V uBar ρ h N w₀ k.1 i) -
            (ϖ₀ + candidateShift l₀ V uBar ρ h N w k.1 i) =
          candidateShift l₀ V uBar ρ h N w₀ k.1 i -
            candidateShift l₀ V uBar ρ h N w k.1 i by ring] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left (hU_diff i) hκ0)
    have hle_ts := (norm_tsum_le_tsum_norm (hf₀_sum.sub hfw_sum).norm).trans
      (((hf₀_sum.sub hfw_sum).norm).tsum_le_tsum hterm hdom_sum)
    rw [(hm_diff_summ.mul_left M_H).tsum_add (hm_w₀.2.1.mul_left _), tsum_mul_left, tsum_mul_left,
      hm_w₀.2.2, mul_one] at hle_ts
    have ht₁ : M_H * (∑' i : ℤ, |candidateDensity l₀ V uBar mBar ρ h N w k.1 i -
        candidateDensity l₀ V uBar mBar ρ h N w₀ k.1 i| * ρ) < θ * ε / 4 :=
      (mul_lt_mul_of_pos_left hm_l1_lt hM_H_pos).trans_eq (by field_simp [hM_H_pos.ne'])
    have ht₂ : κ⁻¹ * (2 * ((θ * ε / 4) / (κ⁻¹ + 1))) ≤ θ * ε / 2 := by
      have hc0 : 0 ≤ 2 * ((θ * ε / 4) / (κ⁻¹ + 1)) := by positivity
      exact (mul_le_mul_of_nonneg_right (by linarith : κ⁻¹ ≤ κ⁻¹ + 1) hc0).trans_eq
        (by field_simp [show κ⁻¹ + 1 ≠ 0 by positivity]; ring)
    linarith
  rw [Real.dist_eq, discretePriceMap_apply, discretePriceMap_apply]
  exact lt_of_mul_lt_mul_left (hslope_diff.trans_lt hbal_diff) hθ.le

/-- Closed-graph property of `discreteKakutaniMap` on `priceBox M N`. -/
theorem hasClosedGraphOn_discreteKakutaniMap {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H T ρ h M : ℝ} {Lv Lu : NNReal} {N : ℕ}
    (hT : (N : ℝ) * h = T) (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1) (hM : 0 ≤ M) :
    HasClosedGraphOn (priceBox M N) (discreteKakutaniMap H l₀ V uBar mBar Q ρ h N) :=
  hasClosedGraphOn_singleton_of_continuousOn
    (continuousOn_discretePriceMap hT hLeg hH hData hρ hh hmBar_nn hmBar_sum hmBar_mass hM)

/-- Existence of a Kakutani fixed point `w* ∈ priceBox M_ϖ N` of `discreteKakutaniMap`. -/
theorem exists_kakutaniFixedPt_discretePriceMap {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H T ρ h C_Q : ℝ} {Lv Lu : NNReal} {N : ℕ}
    (hT : (N : ℝ) * h = T) (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1)
    (hQ : ∀ k < N, |Q (gridT h k)| ≤ C_Q) (hCQ0 : 0 ≤ C_Q) :
    let M_ϖ := (|deriv (H 0) 0| + κ⁻¹ * ((Lu : ℝ) + T * (Lv : ℝ)) + C_Q) / θ
    ∃ wStar : Fin N → ℝ,
      IsKakutaniFixedPtOn (priceBox M_ϖ N)
        (discreteKakutaniMap H l₀ V uBar mBar Q ρ h N) wStar := by
  intro M_ϖ
  have hT0 : 0 ≤ T := by rw [← hT]; exact mul_nonneg (Nat.cast_nonneg N) hh.le
  have hκ0 : 0 ≤ κ⁻¹ := inv_nonneg.mpr hLeg.1.2.1.le
  have hM0 : 0 ≤ M_ϖ := div_nonneg (by positivity) hH.1.le
  refine exists_isKakutaniFixedPtOn_of_isCompact_of_convex
    (priceBox_nonempty hM0 N) (isCompact_priceBox M_ϖ N) (convex_priceBox M_ϖ N)
    (hasClosedGraphOn_discreteKakutaniMap hT hLeg hH hData hρ hh hmBar_nn hmBar_sum hmBar_mass hM0)
    (fun _ _ ↦ Set.singleton_nonempty _) (fun _ _ ↦ convex_singleton _) fun w _ w' hw' ↦ ?_
  rw [mem_discreteKakutaniMap_iff] at hw'; subst hw'; intro k
  exact abs_le.mp (discretePriceStep_spec hT hLeg hH hData hρ hh hmBar_nn hmBar_sum hmBar_mass
    hQ w k).2

/-- **Main discrete existence theorem** (`IsDiscreteMFGSolution`): under `IsLegendreMFGHamiltonian`,
`HasHamiltonianDerivBounds`, `HasLipschitzConvexData`, positive grid steps `0 < ρ`, `0 < h`,
`0 < N` with `(N : ℝ) * h = T`, and unit-mass nonnegative initial grid density `mBar`, there exists
a coupled solution `(m, u, α, ϖ)` to the fully discrete MFG system with grid-convex value slices
and strictly unique optimal controls at every node. -/
theorem exists_isDiscreteMFGSolution {l₀ V uBar mBar Q : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ θ C_H T ρ h : ℝ} {Lv Lu : NNReal} {N : ℕ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H)
    (hData : HasLipschitzConvexData V uBar Lv Lu)
    (hρ : 0 < ρ) (hh : 0 < h) (hN : 0 < N) (hT : (N : ℝ) * h = T)
    (hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x)
    (hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX ρ i)))
    (hmBar_mass : (∑' i : ℤ, mBar (gridX ρ i) * ρ) = 1) :
    ∃ (m u α : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ),
      IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ ∧
      (∀ k ≤ N, IsGridConvex (u k)) ∧
      (∀ k < N, ∀ i : ℤ, slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i = {α k i}) ∧
      (∀ k ≤ N, (∀ i : ℤ, 0 ≤ m k i) ∧ (∑' i : ℤ, m k i * ρ) = 1) := by
  let C_Q : ℝ := ∑ k : Fin N, |Q (gridT h k.1)|
  have hCQ0 : 0 ≤ C_Q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hQ : ∀ k < N, |Q (gridT h k)| ≤ C_Q := fun k hk ↦
    Finset.single_le_sum (f := fun j : Fin N ↦ |Q (gridT h j.1)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨k, hk⟩)
  obtain ⟨wStar, hwStar⟩ := exists_kakutaniFixedPt_discretePriceMap hT hLeg hH hData hρ hh
    hmBar_nn hmBar_sum hmBar_mass hQ hCQ0
  have hfix : discretePriceMap H l₀ V uBar mBar Q ρ h N wStar = wStar :=
    (mem_discreteKakutaniMap_iff H l₀ V uBar mBar Q ρ h N wStar wStar).mp hwStar.2 |>.symm
  let ϖ : ℕ → ℝ := extendPrice wStar
  let u : ℕ → ℤ → ℝ := slValueGrid l₀ V uBar ρ h N ϖ
  let α : ℕ → ℤ → ℝ := candidateControl l₀ V uBar ρ h N wStar
  let m : ℕ → ℤ → ℝ := candidateDensity l₀ V uBar mBar ρ h N wStar
  have hm_props := slDensityGrid_nonneg_and_mass_one hρ h mBar α hmBar_nn hmBar_sum hmBar_mass
  have hsol : IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ := by
    refine ⟨hρ, hh, hN, hT,
      fun i ↦ slValueGrid_terminal l₀ V uBar ρ h N ϖ i,
      fun k hk i ↦ slValueGrid_step l₀ V uBar ρ h hk ϖ i,
      fun k hk i ↦ (isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := ϖ k) hLeg.1 hρ hh
        (slValueGrid_gridLipschitz_horizon hT hLeg.1 hData hρ hh ϖ (Nat.succ_le_of_lt hk)) i).1,
      fun i ↦ slDensityGrid_zero mBar ρ h α i,
      fun k _ i ↦ ?_, fun k hk ↦ ?_⟩
    · have hm_abs : Summable (fun j : ℤ ↦ |m k j|) :=
        ((hm_props k).2.1.mul_right ρ⁻¹).congr fun j ↦ by
          dsimp only [m, candidateDensity]
          rw [mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one, abs_of_nonneg ((hm_props k).1 j)]
      exact ⟨summable_slTransportStep_of_summable_abs hρ.le h (α k) hm_abs i,
        slDensityGrid_succ mBar ρ h α k i⟩
    · let kFin : Fin N := ⟨k, hk⟩
      have hstep_eq : discretePriceStep H l₀ V uBar mBar Q ρ h N wStar kFin = ϖ k := by
        have h1 := congrFun hfix kFin; rw [discretePriceMap_apply] at h1
        simpa only [ϖ, kFin, extendPrice_of_lt wStar hk] using h1
      have hbal := (discretePriceStep_spec hT hLeg hH hData hρ hh hmBar_nn hmBar_sum hmBar_mass
        hQ wStar kFin).1
      rw [hstep_eq, priceBalanceMap_apply] at hbal
      rw [isPriceUpdateStep_iff]
      simp_rw [show ∀ i : ℤ, (ϖ k - ϖ k) - deriv l₀ (α k i) =
          ϖ k + candidateShift l₀ V uBar ρ h N wStar kFin.1 i from fun i ↦ by
        rw [candidateShift_apply]; dsimp only [ϖ, α, kFin]; ring]
      exact ⟨summable_deriv_H_mul_density (ϖ k) hLeg hρ
        (abs_candidateShift_le hT hLeg.1 hData hρ hh wStar kFin.2)
        (hm_props k).1 (hm_props k).2.1, hbal⟩
  refine ⟨m, u, α, ϖ, hsol, slValueGrid_isGridConvex N hLeg.1 hData hρ hh ϖ, fun k hk i ↦ ?_,
    fun k _ ↦ ⟨(hm_props k).1, (hm_props k).2.2⟩⟩
  exact slMinimizerSet_eq_singleton_slMinSelector hLeg.1 hρ hh
    (slValueGrid_gridLipschitz_horizon hT hLeg.1 hData hρ hh ϖ (Nat.succ_le_of_lt hk))
    (slValueGrid_isGridConvex N hLeg.1 hData hρ hh ϖ (k + 1) (Nat.succ_le_of_lt hk)) i

/-! ### Section 5: Sign-Discrepancy Counterexample and Multi-Step Existence Witness -/

/-- Counterexample on genuine standing-assumption carriers (`l₀ = quadCost`, `V = uBar =
hypPotential`, `N = 1`, `ρ = 1`, `h = 1`, `Q ≡ 0`) showing that if `p` is chosen with the `+` sign
`p = ϖ₀ + deriv l₀ α*` rather than `p = -ϖ₀ - deriv l₀ α*`, the Step 1 pushforward
`(l₀')⁻¹(-ϖ₀ - p)` does not recover `α*` at node `i = 1`. -/
theorem relaxed_subdiff_sign_counterexample :
    let l₀ : ℝ → ℝ := quadCost
    let V : ℝ → ℝ := hypPotential
    let uBar : ℝ → ℝ := hypPotential
    let H : ℝ → ℝ → ℝ := legendreHamiltonian l₀ V
    IsLegendreMFGHamiltonian l₀ V H 1 ∧
      HasHamiltonianDerivBounds H (1 / 2) 1 ∧
      HasLipschitzConvexData V uBar 1 1 ∧
      let u := slValueGrid l₀ V uBar 1 1 1 (fun _ ↦ 0)
      let αStar := slMinSelector l₀ V 1 1 0 (u 1) 1
      let p_plus := (0 : ℝ) + deriv l₀ αStar
      let p_minus := -(0 : ℝ) - deriv l₀ αStar
      marginalCostInv l₀ (-(0 : ℝ) - p_plus) ≠ αStar ∧
        marginalCostInv l₀ (-(0 : ℝ) - p_minus) = αStar := by
  intro l₀ V uBar H
  have hLeg := slValueGrid_unbounded_linear_counterexample.1
  have hData := slValueGrid_unbounded_linear_counterexample.2.1
  have hd_quad : deriv quadCost = fun α : ℝ ↦ α := by
    ext α
    have h1 : HasDerivAt quadCost ((1 / 2 : ℝ) * (2 * α ^ 1)) α := by
      rw [quadCost_def]; exact (hasDerivAt_pow 2 α).const_mul (1 / 2 : ℝ)
    rw [h1.deriv]; ring
  have hH : HasHamiltonianDerivBounds H (1 / 2) 1 := by
    have hfun : ∀ x, H x = fun p ↦ (1 / 2 : ℝ) * p ^ 2 - V x := fun x ↦ by
      ext p; dsimp only [H, l₀]
      rw [isUniformlyConvexCost_quadCost.legendreHamiltonian_eq V x p]
      have hd : deriv quadCost (-p) = -p := congrFun hd_quad (-p)
      have hinv : marginalCostInv quadCost (-p) = -p := by
        simpa [hd] using isUniformlyConvexCost_quadCost.marginalCostInv_deriv (-p)
      rw [hinv, quadCost_apply]; ring
    refine ⟨by norm_num, zero_lt_one, fun x ↦ by rw [hfun x]; fun_prop, fun x p ↦ ?_⟩
    rw [hfun x]
    have hd1 : deriv (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2 - V x) = fun q : ℝ ↦ q := by
      ext q
      have hq := (((hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ)).sub_const (V x)).deriv
      rw [hq]; ring
    have hd2 : iteratedDeriv 2 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2 - V x) = fun _ : ℝ ↦ (1 : ℝ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      ext q; exact deriv_id q
    have hd3 : iteratedDeriv 3 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2 - V x) p = 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]
    rw [hd2, hd3]; norm_num
  refine ⟨hLeg, hH, hData, ?_⟩
  intro u αStar p_plus p_minus
  have hrec : marginalCostInv l₀ (-(0 : ℝ) - p_minus) = αStar := by
    dsimp only [p_minus]
    rw [show -(0 : ℝ) - (-(0 : ℝ) - deriv l₀ αStar) = deriv l₀ αStar by ring]
    exact hLeg.1.marginalCostInv_deriv αStar
  refine ⟨?_, hrec⟩
  intro heq_wrong
  have hderiv_eq : -(0 : ℝ) - p_plus = deriv l₀ αStar := by
    have h1 := congrArg (deriv l₀) heq_wrong; rwa [hLeg.1.deriv_marginalCostInv] at h1
  dsimp only [p_plus, l₀] at hderiv_eq; rw [hd_quad] at hderiv_eq
  have hα0 : αStar = 0 := by linarith
  have hleast := isLeast_slMinSelector_of_gridLipschitz (V := V) (ϖk := 0) hLeg.1 zero_lt_one
    zero_lt_one (slValueGrid_gridLipschitz_horizon (T := 1) (by norm_num) hLeg.1 hData
      zero_lt_one zero_lt_one (fun _ ↦ 0) (le_refl 1)) 1
  have hleast_mem : αStar ∈ slMinimizerSet l₀ V 1 1 0 (u 1) 1 := hleast.1
  have hmin0 : (0 : ℝ) ∈ slMinimizerSet l₀ V 1 1 0 (u 1) 1 := by rwa [hα0] at hleast_mem
  have hlt := hmin0 (-1 / 2)
  have hu1_eq : u 1 = fun j ↦ uBar (gridX 1 j) :=
    funext (slValueGrid_terminal l₀ V uBar 1 1 1 (fun _ ↦ 0))
  rw [hu1_eq, slObjective_zero zero_lt_one, slObjective_apply] at hlt
  have hcell : p1Interp 1 (fun j ↦ uBar (gridX 1 j)) (charFoot 1 1 1 (-1 / 2)) =
      (1 / 2 : ℝ) * uBar 0 + (1 / 2 : ℝ) * uBar 1 := by
    rw [show charFoot 1 1 1 (-1 / 2) = 1 / 2 by rw [charFoot_apply, gridX_apply]; norm_num,
      p1Interp_cell_linear zero_lt_one (fun j ↦ uBar (gridX 1 j)) 0
        ⟨by rw [gridX_apply]; norm_num, by rw [gridX_apply]; norm_num⟩]
    simp only [gridX_apply, Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul]; ring
  rw [hcell, show gridX 1 (1 : ℤ) = 1 by rw [gridX_apply]; norm_num] at hlt
  dsimp only [l₀, uBar] at hlt
  rw [quadCost_apply, quadCost_apply, hypPotential_apply, hypPotential_apply] at hlt
  have hsqrt2 : (5 / 4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [show Real.sqrt (1 + 0 ^ 2) = 1 by norm_num,
    show Real.sqrt (1 + 1 ^ 2) = Real.sqrt 2 by norm_num] at hlt
  linarith

/-- Non-degenerate multi-step witness for `exists_isDiscreteMFGSolution` with time-varying supply
`Q(t) = 1 + t`, non-constant `V = uBar = hypPotential`, and `N = 2` steps. -/
theorem exists_multiStep_discreteMFG_witness :
    ∃ (l₀ V uBar mBar Q : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ θ C_H T ρ h : ℝ)
      (Lv Lu : NNReal) (N : ℕ) (m u α : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ),
      1 < N ∧ V 0 ≠ V 1 ∧ Q 0 ≠ Q (gridT h 1) ∧
      IsLegendreMFGHamiltonian l₀ V H κ ∧
      HasHamiltonianDerivBounds H θ C_H ∧
      HasLipschitzConvexData V uBar Lv Lu ∧
      IsDiscreteMFGSolution H l₀ V uBar mBar Q T ρ h N m u α ϖ ∧
      (∀ k ≤ N, IsGridConvex (u k)) ∧
      (∀ k < N, ∀ i : ℤ, slMinimizerSet l₀ V ρ h (ϖ k) (u (k + 1)) i = {α k i}) := by
  let l₀ : ℝ → ℝ := quadCost
  let V : ℝ → ℝ := hypPotential
  let uBar : ℝ → ℝ := hypPotential
  let H : ℝ → ℝ → ℝ := legendreHamiltonian l₀ V
  let mBar : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  let Q : ℝ → ℝ := fun t ↦ 1 + t
  have hLeg := relaxed_subdiff_sign_counterexample.1
  have hH := relaxed_subdiff_sign_counterexample.2.1
  have hData := relaxed_subdiff_sign_counterexample.2.2.1
  have hmBar_nn : ∀ x : ℝ, 0 ≤ mBar x := fun x ↦ by dsimp [mBar]; split_ifs <;> norm_num
  have hmBar_sum : Summable (fun i : ℤ ↦ mBar (gridX 1 i)) := by
    rw [show (fun i : ℤ ↦ mBar (gridX 1 i)) = fun i ↦ if i = 0 then (1 : ℝ) else 0 by
      ext i; simp [mBar, gridX_apply]]
    refine summable_of_ne_finset_zero (s := {0}) fun i hi ↦ ?_
    have hne : i ≠ 0 := Finset.mem_singleton.not.mp hi; simp [hne]
  have hmBar_mass : (∑' i : ℤ, mBar (gridX 1 i) * 1) = 1 := by
    rw [show (fun i : ℤ ↦ mBar (gridX 1 i) * 1) = fun i ↦ if i = 0 then (1 : ℝ) else 0 by
      ext i; simp [mBar, gridX_apply], tsum_ite_eq]
  obtain ⟨m, u, α, ϖ, hsol, hconv, huniq, _⟩ :=
    exists_isDiscreteMFGSolution (Q := Q) (T := 2) (N := 2) hLeg hH hData
      zero_lt_one zero_lt_one (by decide) (by norm_num) hmBar_nn hmBar_sum hmBar_mass
  refine ⟨l₀, V, uBar, mBar, Q, H, 1, 1 / 2, 1, 2, 1, 1, 1, 1, 2, m, u, α, ϖ,
    by decide, hypPotential_nonconstant, ?_, hLeg, hH, hData, hsol, hconv, huniq⟩
  dsimp only [Q]; rw [gridT_apply]; norm_num

end Papers.arxiv_2403_02785
