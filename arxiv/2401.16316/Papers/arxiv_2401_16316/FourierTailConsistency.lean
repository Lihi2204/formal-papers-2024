module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v1),
   https://arxiv.org/abs/2401.16316v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Papers.arxiv_2401_16316.FourierProjection
public import Papers.arxiv_2401_16316.FourierQuadrature
public import Papers.arxiv_2401_16316.GridSpaces
public import Papers.arxiv_2401_16316.TorusSpaces
public import Papers.arxiv_2401_16316.TorusSobolev
import PaperLib.Analysis.TorusSobolev.FractionalEmbedding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Sharp Gradient Sampling and $O(h^2)$ Fourier Tail Bounds

Establishes discrete $H_h^1$ gradient stability for sampled $C^1_{\mathrm{per}}$ functions from
coordinate-wise partial derivative bounds and the sharp $O(h^2)$ Fourier tail bound on
$\partial_i(u - \mathcal{P}_N u)$ in $C^0_{\mathrm{per}}(\Omega)$ for $u \in C^4_{\mathrm{per}}$.

## Main declarations

- `Papers.arxiv_2401_16316.gradNorm_gridSample_le_of_partialDerivL_le`: discrete gradient bound
  from uniform pointwise bounds on `TorusCk.partialDerivL`.
- `Papers.arxiv_2401_16316.partialDerivL_sub_fourierProj_le`: $O(h^2)$ Fourier tail gradient
  bound $|\partial_i(u - \mathcal{P}_N u)(z)| \le 36 h^2 \|u\|_{H^4}$.

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Section 2.3:
  gradient projection error bounds for `\label{thm:preliminary-convergence}` (Equation (2.15)).

## Formalization notes

None in the results established in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Complex
open scoped BigOperators ContDiff InnerProductSpace

private lemma unitAddTorus_add_coord {z : UnitAddTorus (Fin 2)} {i : Fin 2} {a b : ℝ} :
    (z + fun j ↦ ((a * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) +
        (fun j ↦ ((b * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) =
      z + fun j ↦ (((a + b) * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle) := by
  ext j
  simp only [Pi.add_apply, add_assoc, ← AddCircle.coe_add]
  congr 2
  ring

private lemma hasDerivAt_coord_shift {k : ℕ} (u : TorusCk (k + 1)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ u (z + fun j ↦ ((r * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)))
      (TorusCk.partialDerivL i u
        (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) t := by
  let zt : UnitAddTorus (Fin 2) :=
    z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)
  have h0 := TorusCk.hasDerivAt_partialDerivL i u zt
  have hshift : (fun r : ℝ ↦
      zt + fun j ↦ (((r - t) * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) =
      fun r ↦ z + fun j ↦ ((r * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle) := by
    funext r
    simpa only [zt, add_sub_cancel] using
      (unitAddTorus_add_coord (z := z) (i := i) (a := t) (b := r - t))
  have hcomp := h0.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  change HasDerivAt (fun r : ℝ ↦ u (zt + fun j ↦
      (((r - t) * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) _ t at hcomp
  have heq_fn : (fun r : ℝ ↦ u (zt + fun j ↦
      (((r - t) * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) =
      fun r ↦ u (z + fun j ↦ ((r * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) :=
    funext fun r ↦ congrArg u (congrFun hshift r)
  rw [heq_fn, mul_one] at hcomp
  exact hcomp

private lemma abs_coord_step_sub_le_of_bound {k : ℕ} (u : TorusCk (k + 1)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) (s M : ℝ) (hM : ∀ w, |TorusCk.partialDerivL i u w| ≤ M) :
    |u (z + fun j ↦ ((s * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) - u z| ≤
      |s| * M := by
  let g : ℝ → ℝ :=
    fun t ↦ u (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))
  have hderiv : ∀ t : ℝ, HasDerivAt g (TorusCk.partialDerivL i u
      (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) t :=
    hasDerivAt_coord_shift u i z
  have hz0 : g 0 = u z := by
    have hz_eq : (fun j : Fin 2 ↦
        (((0 : ℝ) * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) = 0 := by
      ext j; simp
    dsimp only [g]
    rw [hz_eq, add_zero]
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hcont : ContinuousOn g (Icc 0 s) := fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g _ hs hcont fun t _ ↦ hderiv t
    have hsub : g s - g 0 = TorusCk.partialDerivL i u
        (z + fun j ↦ ((ξ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) * s := by
      rw [hξ, sub_zero, div_mul_cancel₀ _ hs.ne']
    change |g s - u z| ≤ |s| * M
    rw [← hz0, hsub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg s)
  · change |g 0 - u z| ≤ |0| * M
    rw [hz0, sub_self, abs_zero, zero_mul]
  · have hcont : ContinuousOn g (Icc s 0) := fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g _ hs hcont fun t _ ↦ hderiv t
    have hneg : (0 - s) ≠ 0 := by linarith
    have hsub : g s - g 0 = -(TorusCk.partialDerivL i u
        (z + fun j ↦ ((ξ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) * (0 - s)) := by
      have h0s : g 0 - g s = TorusCk.partialDerivL i u
          (z + fun j ↦ ((ξ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) * (0 - s) := by
        rw [hξ, div_mul_cancel₀ _ hneg]
      linarith
    change |g s - u z| ≤ |s| * M
    rw [← hz0, hsub, abs_neg, abs_mul, show |0 - s| = |s| by simp [abs_neg], mul_comm]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg s)

private lemma gridPoint_shiftX_add_mesh {N : ℕ} [NeZero N] (p : GridIdx N) :
    gridPoint N (p.1 + 1, p.2) =
      gridPoint N p + (fun j ↦ ((meshSize N * (if j = 0 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)) := by
  ext j
  fin_cases j
  · simp [gridPoint_zero, gridCoord_add_one]
  · simp [gridPoint_one]

private lemma gridPoint_shiftY_add_mesh {N : ℕ} [NeZero N] (p : GridIdx N) :
    gridPoint N (p.1, p.2 + 1) =
      gridPoint N p + (fun j ↦ ((meshSize N * (if j = 1 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)) := by
  ext j
  fin_cases j
  · simp [gridPoint_zero]
  · simp [gridPoint_one, gridCoord_add_one]

theorem gradNorm_gridSample_le_of_partialDerivL_le {N k : ℕ} [NeZero N]
    (u : TorusCk (k + 1)) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ i z, |TorusCk.partialDerivL i u z| ≤ M) :
    gradNorm (gridSample (N := N) u) ≤ Real.sqrt 2 * M := by
  have hh_pos : 0 < meshSize N := meshSize_pos N
  have hdx : ∀ p : GridIdx N,
      |(meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)| ≤
        M := fun p ↦ by
    rw [gridSample_apply, gridSample_apply, gridPoint_shiftX_add_mesh, abs_mul, abs_inv,
      abs_of_pos hh_pos]
    have h1 := abs_coord_step_sub_le_of_bound u 0 (gridPoint N p) (meshSize N) M (hM 0)
    rw [abs_of_pos hh_pos] at h1
    calc (meshSize N)⁻¹ * _ ≤ (meshSize N)⁻¹ * (meshSize N * M) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
      _ = M := by field_simp [hh_pos.ne']
  have hdy : ∀ p : GridIdx N,
      |(meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p)| ≤
        M := fun p ↦ by
    rw [gridSample_apply, gridSample_apply, gridPoint_shiftY_add_mesh, abs_mul, abs_inv,
      abs_of_pos hh_pos]
    have h1 := abs_coord_step_sub_le_of_bound u 1 (gridPoint N p) (meshSize N) M (hM 1)
    rw [abs_of_pos hh_pos] at h1
    calc (meshSize N)⁻¹ * _ ≤ (meshSize N)⁻¹ * (meshSize N * M) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
      _ = M := by field_simp [hh_pos.ne']
  have hcard : (meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ) = 1 := by
    rw [meshSize_eq, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
  have hsq : (gradNorm (gridSample (N := N) u)) ^ 2 ≤ (Real.sqrt 2 * M) ^ 2 := by
    rw [sq_gradNorm, edgeInner_grad_def]
    have hx : (meshSize N) ^ 2 * ∑ p : GridIdx N,
          (meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p) *
            ((meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)) ≤
          M ^ 2 := by
      have hs : ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)) ≤
          ∑ _p : GridIdx N, M ^ 2 := Finset.sum_le_sum fun p _ ↦ by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdx p) 2
      calc (meshSize N) ^ 2 * ∑ p : GridIdx N, _
          ≤ (meshSize N) ^ 2 * ((Fintype.card (GridIdx N) : ℝ) * M ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
        _ = ((meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ)) * M ^ 2 := by ring
        _ = M ^ 2 := by rw [hcard, one_mul]
    have hy : (meshSize N) ^ 2 * ∑ p : GridIdx N,
          (meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p) *
            ((meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p)) ≤
          M ^ 2 := by
      have hs : ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p)) ≤
          ∑ _p : GridIdx N, M ^ 2 := Finset.sum_le_sum fun p _ ↦ by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdy p) 2
      calc (meshSize N) ^ 2 * ∑ p : GridIdx N, _
          ≤ (meshSize N) ^ 2 * ((Fintype.card (GridIdx N) : ℝ) * M ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
        _ = ((meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ)) * M ^ 2 := by ring
        _ = M ^ 2 := by rw [hcard, one_mul]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (meshSize N) ^ 2 * ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)) +
          (meshSize N) ^ 2 * ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p))
        ≤ M ^ 2 + M ^ 2 := add_le_add hx hy
      _ = (Real.sqrt 2 * M) ^ 2 := by rw [mul_pow, h2]; ring
  nlinarith [gradNorm_nonneg (gridSample (N := N) u),
    mul_nonneg (Real.sqrt_nonneg 2) hM_nn]

private def latticeShell (r : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.Ioc (-(r : ℤ)) r).image (fun b i ↦ match i with | 0 => (r : ℤ) | 1 => b) ∪
    (Finset.Ico (-(r : ℤ)) r).image (fun b i ↦ match i with | 0 => -(r : ℤ) | 1 => b) ∪
    (Finset.Ico (-(r : ℤ)) r).image (fun a i ↦ match i with | 0 => a | 1 => (r : ℤ)) ∪
    (Finset.Ioc (-(r : ℤ)) r).image (fun a i ↦ match i with | 0 => a | 1 => -(r : ℤ))

private lemma latticeShell_card_le (r : ℕ) : (latticeShell r).card ≤ 8 * r := by
  have hioc : (Finset.Ioc (-(r : ℤ)) r).card = 2 * r := by rw [Int.card_Ioc]; omega
  have hico : (Finset.Ico (-(r : ℤ)) r).card = 2 * r := by rw [Int.card_Ico]; omega
  unfold latticeShell
  refine ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans hioc.le) (Finset.card_image_le.trans hico.le)))
      (Finset.card_image_le.trans hico.le))) (Finset.card_image_le.trans hioc.le))).trans ?_
  omega

private lemma mem_latticeShell_of_max {n : Fin 2 → ℤ} {r : ℕ} (hr : 1 ≤ r)
    (hmax : max (n 0).natAbs (n 1).natAbs = r) : n ∈ latticeShell r := by
  have hbnd : -(r : ℤ) ≤ n 0 ∧ n 0 ≤ r ∧ -(r : ℤ) ≤ n 1 ∧ n 1 ≤ r := by omega
  have hcase : n 0 = r ∨ n 0 = -(r : ℤ) ∨ n 1 = r ∨ n 1 = -(r : ℤ) := by omega
  have mk_eq : ∀ a b : ℤ, n 0 = a → n 1 = b →
      (fun i : Fin 2 ↦ match i with | 0 => a | 1 => b) = n := fun a b h0 h1 ↦ by
    ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
  unfold latticeShell
  rcases hcase with h0 | h0 | h1 | h1
  · by_cases hb : n 1 = -(r : ℤ)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(r : ℤ), Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, mk_eq r (-(r : ℤ)) h0 hb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr
          ⟨n 1, Finset.mem_Ioc.mpr ⟨by omega, hbnd.2.2.2⟩, mk_eq r (n 1) h0 rfl⟩)))
  · by_cases hb : n 1 = (r : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨-(r : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, mk_eq (-(r : ℤ)) r h0 hb⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr
          ⟨n 1, Finset.mem_Ico.mpr ⟨hbnd.2.2.1, by omega⟩, mk_eq (-(r : ℤ)) (n 1) h0 rfl⟩)))
  · by_cases ha : n 0 = (r : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr
          ⟨(r : ℤ), Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, mk_eq r r ha h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr
          ⟨n 0, Finset.mem_Ico.mpr ⟨hbnd.1, by omega⟩, mk_eq (n 0) r rfl h1⟩))
  · by_cases ha : n 0 = -(r : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr
          ⟨-(r : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, mk_eq (-(r : ℤ)) (-(r : ℤ)) ha h1⟩)))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr
          ⟨n 0, Finset.mem_Ioc.mpr ⟨by omega, hbnd.2.1⟩, mk_eq (n 0) (-(r : ℤ)) rfl h1⟩)

private lemma r_sq_le_of_mem_latticeShell {r : ℕ} {n : Fin 2 → ℤ} (hn : n ∈ latticeShell r) :
    (r : ℝ) ^ 2 ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 := by
  have hz : (r : ℤ) ^ 2 ≤ n 0 ^ 2 + n 1 ^ 2 := by
    unfold latticeShell at hn
    simp only [Finset.mem_union, Finset.mem_image] at hn
    rcases hn with ((⟨x, _, hx⟩ | ⟨x, _, hx⟩) | ⟨x, _, hx⟩) | ⟨x, _, hx⟩ <;>
      rw [← hx] <;> dsimp <;> nlinarith [sq_nonneg x]
  exact_mod_cast hz

private lemma inv_pow_five_le_sub {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) ^ 5)⁻¹ ≤ ((r - 1 : ℕ) : ℝ) ^ (-4 : ℤ) - (r : ℝ) ^ (-4 : ℤ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1_pos : (0 : ℝ) < (r - 1 : ℕ) := by
    have : 1 ≤ r - 1 := by omega
    positivity
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    have : 1 ≤ r := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    hr1_cast]
  have hrm1_pos : 0 < (r : ℝ) - 1 := by linarith
  have hge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnum : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 4 - ((r : ℝ) - 1) ^ 4 := by
    have h1 : (r : ℝ) ^ 4 - ((r : ℝ) - 1) ^ 4 =
        4 * (r : ℝ) ^ 3 - 6 * (r : ℝ) ^ 2 + 4 * (r : ℝ) - 1 := by
      ring
    rw [h1]
    nlinarith [sq_nonneg (r : ℝ)]
  have hden : ((r : ℝ) - 1) ^ 4 * (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 8 := by
    have hlt : (r : ℝ) - 1 ≤ (r : ℝ) := by linarith
    calc ((r : ℝ) - 1) ^ 4 * (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * (r : ℝ) ^ 4 := by gcongr
      _ = (r : ℝ) ^ 8 := by ring
  simp_rw [inv_eq_one_div]
  rw [div_sub_div _ _ (pow_ne_zero 4 hrm1_pos.ne') (pow_ne_zero 4 hr_pos.ne'),
    one_mul, mul_one,
    div_le_div_iff₀ (pow_pos hr_pos 5) (mul_pos (pow_pos hrm1_pos 4) (pow_pos hr_pos 4))]
  calc 1 * (((r : ℝ) - 1) ^ 4 * (r : ℝ) ^ 4) ≤ (r : ℝ) ^ 8 := by linarith
    _ = ((r : ℝ) ^ 3) * (r : ℝ) ^ 5 := by ring
    _ ≤ ((r : ℝ) ^ 4 - ((r : ℝ) - 1) ^ 4) * (r : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_right hnum (by positivity)

private lemma sum_Icc_inv_pow_five_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ r ∈ Finset.Icc a b, ((r : ℝ) ^ 5)⁻¹ ≤ ((a - 1 : ℕ) : ℝ) ^ (-4 : ℤ) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty]
    positivity
  have hab' : a ≤ b := Nat.le_of_not_lt hab
  have hle : ∑ r ∈ Finset.Icc a b, ((r : ℝ) ^ 5)⁻¹ ≤
      ∑ r ∈ Finset.Icc a b, (((r - 1 : ℕ) : ℝ) ^ (-4 : ℤ) - (r : ℝ) ^ (-4 : ℤ)) :=
    Finset.sum_le_sum fun r hr ↦ inv_pow_five_le_sub (ha.trans (Finset.mem_Icc.mp hr).1)
  have htel : ∑ r ∈ Finset.Icc a b, (((r - 1 : ℕ) : ℝ) ^ (-4 : ℤ) - (r : ℝ) ^ (-4 : ℤ)) =
      ((a - 1 : ℕ) : ℝ) ^ (-4 : ℤ) - (b : ℝ) ^ (-4 : ℤ) := by
    have hbij : Finset.Icc a b = (Finset.range (b + 1 - a)).image (fun j ↦ a + j) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr; exact ⟨r - a, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    have hsub : ∀ j : ℕ, ((((a + j) - 1 : ℕ) : ℝ) ^ (-4 : ℤ) - ((a + j : ℕ) : ℝ) ^ (-4 : ℤ)) =
        ((a - 1 + j : ℕ) : ℝ) ^ (-4 : ℤ) - ((a - 1 + (j + 1) : ℕ) : ℝ) ^ (-4 : ℤ) := fun j ↦ by
      have h1 : (a + j) - 1 = a - 1 + j := by omega
      have h2 : a + j = a - 1 + (j + 1) := by omega
      rw [h1, h2]
    simp_rw [hsub]
    rw [Finset.sum_range_sub' (fun j ↦ ((a - 1 + j : ℕ) : ℝ) ^ (-4 : ℤ)) (b + 1 - a),
      add_zero, show a - 1 + (b + 1 - a) = b by omega]
  rw [htel] at hle
  have hb_nn : 0 ≤ (b : ℝ) ^ (-4 : ℤ) := by positivity
  linarith

private lemma tail_inv_cube_sum_le (K : ℕ) (S : Finset (Fin 2 → ℤ)) :
    ∑ n ∈ S, (if n ∈ fourierModeBox K then (0 : ℝ) else
        ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) ≤
      648 * (meshSize (2 * K + 1)) ^ 4 := by
  let R : ℕ := S.sup fun n ↦ max (n 0).natAbs (n 1).natAbs
  let Tset : Finset (Fin 2 → ℤ) := S.filter fun n ↦ n ∉ fourierModeBox K
  have hfilt : ∑ n ∈ S, (if n ∈ fourierModeBox K then (0 : ℝ) else
        ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) =
      ∑ n ∈ Tset, ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹ := by
    dsimp only [Tset]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n ∈ fourierModeBox K <;> simp [hn]
  have hsub : Tset ⊆ (Finset.Icc (K + 1) R).biUnion latticeShell := by
    intro n hn
    obtain ⟨hnS, hnB⟩ := Finset.mem_filter.mp hn
    rw [mem_fourierModeBox_iff, not_and_or, not_le, not_le] at hnB
    let r := max (n 0).natAbs (n 1).natAbs
    have hr_lo : K + 1 ≤ r := by
      dsimp only [r]
      rcases hnB with h0 | h1
      · rcases abs_cases (n 0) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h0 <;>
          exact le_trans (by omega) (le_max_left _ _)
      · rcases abs_cases (n 1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h1 <;>
          exact le_trans (by omega) (le_max_right _ _)
    have hr_hi : r ≤ R := Finset.le_sup (f := fun m ↦ max (m 0).natAbs (m 1).natAbs) hnS
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩,
      mem_latticeShell_of_max (by omega) rfl⟩
  let g : (Fin 2 → ℤ) → ℝ := fun n ↦ ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ by
    dsimp [g]
    exact inv_nonneg.mpr (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 3 n).le
  have h1 : ∑ n ∈ Tset, g n ≤ ∑ n ∈ (Finset.Icc (K + 1) R).biUnion latticeShell, g n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg_nn _
  have h2 : ∑ n ∈ (Finset.Icc (K + 1) R).biUnion latticeShell, g n ≤
      ∑ r ∈ Finset.Icc (K + 1) R, ∑ n ∈ latticeShell r, g n := by
    induction Finset.Icc (K + 1) R using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert has]
      have hun :=
        Finset.sum_union_inter (s₁ := latticeShell a) (s₂ := s.biUnion latticeShell) (f := g)
      have hinter : 0 ≤ ∑ n ∈ latticeShell a ∩ s.biUnion latticeShell, g n :=
        Finset.sum_nonneg fun n _ ↦ hg_nn n
      linarith
  have h3 : ∑ r ∈ Finset.Icc (K + 1) R, ∑ n ∈ latticeShell r, g n ≤
      ∑ r ∈ Finset.Icc (K + 1) R, 8 * ((r : ℝ) ^ 5)⁻¹ := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hpt : ∀ n ∈ latticeShell r, g n ≤ ((r : ℝ) ^ 6)⁻¹ := fun n hn ↦ by
      have hsq_r := r_sq_le_of_mem_latticeShell hn
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hlam : (r : ℝ) ^ 2 ≤ 1 + UnitAddTorus.periodicFreqSq 1 n := by
        rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two]
        have h0 : (n 0 : ℝ) ^ 2 ≤ (2 * Real.pi * (n 0 : ℝ) / 1) ^ 2 := by
          have : (2 * Real.pi * (n 0 : ℝ) / 1) ^ 2 = (2 * Real.pi) ^ 2 * (n 0 : ℝ) ^ 2 := by ring
          rw [this]
          exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h2pi)
        have h1 : (n 1 : ℝ) ^ 2 ≤ (2 * Real.pi * (n 1 : ℝ) / 1) ^ 2 := by
          have : (2 * Real.pi * (n 1 : ℝ) / 1) ^ 2 = (2 * Real.pi) ^ 2 * (n 1 : ℝ) ^ 2 := by ring
          rw [this]
          exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h2pi)
        linarith
      have hcube : (r : ℝ) ^ 6 ≤ (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3 := by
        calc (r : ℝ) ^ 6 = ((r : ℝ) ^ 2) ^ 3 := by ring
          _ ≤ (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) hlam 3
      exact inv_anti₀ (pow_pos hrpos 6) hcube
    have hsum_c : ∑ n ∈ latticeShell r, g n ≤ ∑ _n ∈ latticeShell r, ((r : ℝ) ^ 6)⁻¹ :=
      Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_c
    have hcard : ((latticeShell r).card : ℝ) ≤ 8 * (r : ℝ) := by
      exact_mod_cast latticeShell_card_le r
    have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ((r : ℝ) ^ 6)⁻¹)
    have heq : (8 * (r : ℝ)) * ((r : ℝ) ^ 6)⁻¹ = 8 * ((r : ℝ) ^ 5)⁻¹ := by
      field_simp [hrpos.ne']
    linarith
  have h4 : ∑ r ∈ Finset.Icc (K + 1) R, 8 * ((r : ℝ) ^ 5)⁻¹ ≤
      648 * (meshSize (2 * K + 1)) ^ 4 := by
    rw [← Finset.mul_sum]
    by_cases hK : K = 0
    · subst hK
      have hmesh1 : meshSize (2 * 0 + 1) = 1 := by rw [meshSize_eq]; norm_num
      rw [hmesh1, one_pow, mul_one]
      by_cases hR : R = 0
      · rw [hR, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
        norm_num
      · have hsplit : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have htail := sum_Icc_inv_pow_five_le 2 R le_rfl
        norm_num at htail ⊢
        linarith
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
      have hsum_le := sum_Icc_inv_pow_five_le (K + 1) R (by omega)
      rw [show (K + 1) - 1 = K by omega, show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl,
        zpow_neg, zpow_natCast] at hsum_le
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
      have hN_le : (2 * K + 1 : ℝ) ≤ 3 * (K : ℝ) := by
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        linarith
      have hK_inv : (K : ℝ)⁻¹ ≤ 3 * meshSize (2 * K + 1) := by
        rw [meshSize_eq]
        have hposN : (0 : ℝ) < (2 * K + 1 : ℕ) := by positivity
        have hcast : ((2 * K + 1 : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        calc (K : ℝ)⁻¹ = 3 * (3 * (K : ℝ))⁻¹ := by field_simp [hK_pos.ne']
          _ ≤ 3 * (2 * (K : ℝ) + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hN_le) (by positivity)
      have hpow4 : ((K : ℝ) ^ 4)⁻¹ ≤ (3 * meshSize (2 * K + 1)) ^ 4 := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hK_inv 4
      calc 8 * ∑ r ∈ Finset.Icc (K + 1) R, ((r : ℝ) ^ 5)⁻¹
          ≤ 8 * ((K : ℝ) ^ 4)⁻¹ := by linarith
        _ ≤ 8 * (3 * meshSize (2 * K + 1)) ^ 4 := by linarith
        _ = 648 * (meshSize (2 * K + 1)) ^ 4 := by ring
  rw [hfilt]
  exact h1.trans (h2.trans (h3.trans h4))

private lemma mFourierCoeff_sub_fourierProj (K : ℕ) (u : TorusCk 4) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun w : UnitAddTorus (Fin 2) ↦
        ((u - fourierProj K 4 u) w : ℂ)) n =
      if n ∈ fourierModeBox K then 0 else
        UnitAddTorus.mFourierCoeff (fun w : UnitAddTorus (Fin 2) ↦ (u w : ℂ)) n := by
  let e : TorusCk 4 := u - fourierProj K 4 u
  have he_cos : UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 e) n =
      UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 u) n -
        UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (fourierProj K 4 u)) n := by
    have hsub : TorusCk.toPeriodicL2 e =
        TorusCk.toPeriodicL2 u - TorusCk.toPeriodicL2 (fourierProj K 4 u) :=
      map_sub TorusCk.toPeriodicL2 u (fourierProj K 4 u)
    rw [hsub, UnitAddTorus.torusCosCoeff_sub_periodic zero_lt_one]
  have he_sin : UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 e) n =
      UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 u) n -
        UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (fourierProj K 4 u)) n := by
    have hsub : TorusCk.toPeriodicL2 e =
        TorusCk.toPeriodicL2 u - TorusCk.toPeriodicL2 (fourierProj K 4 u) :=
      map_sub TorusCk.toPeriodicL2 u (fourierProj K 4 u)
    rw [hsub, UnitAddTorus.torusSinCoeff_sub_periodic zero_lt_one]
  have hcoeff_eq : ∀ {k : ℕ} (v : TorusCk k),
      ((UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 v) n : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 v) n : ℝ) : ℂ) * Complex.I =
        UnitAddTorus.mFourierCoeff (fun w ↦ (v w : ℂ)) n := fun {k} v ↦ by
    rw [← UnitAddTorus.mFourierCoeff_ofReal_periodicL2 (TorusCk.toPeriodicL2 v) n,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    let uC := Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
      (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (TorusCk.toPeriodicL2 v))
    have hae : (uC : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun w ↦ (v w : ℂ) := by
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL
          (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (TorusCk.toPeriodicL2 v)),
        UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one (TorusCk.toPeriodicL2 v),
        TorusCk.toPeriodicL2_ae v] with w h1 h2 h3
      rw [h1, Complex.ofRealCLM_apply, h2, h3]
    exact hae.mono fun w hw ↦ by dsimp only; rw [hw]
  rw [← hcoeff_eq e, ← hcoeff_eq u, he_cos, he_sin, fourierProj_eq,
    torusCosCoeff_fourierProjOfL2, torusSinCoeff_fourierProjOfL2]
  by_cases hn : n ∈ fourierModeBox K
  · simp [hn]
  · simp [hn]

theorem partialDerivL_sub_fourierProj_le (K : ℕ) (u : TorusCk 4) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) :
    |TorusCk.partialDerivL i (u - fourierProj K 4 u) z| ≤
      36 * (meshSize (2 * K + 1)) ^ 2 * ‖TorusCk.toPeriodicSobolev u‖ := by
  let e : TorusCk 4 := u - fourierProj K 4 u
  let eS := TorusCk.toPeriodicSobolev e
  let uS := TorusCk.toPeriodicSobolev u
  let uC : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
      (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one eS.val)
  have huC_ae : (uC : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun w ↦ (e w : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one eS.val),
      UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one eS.val,
      TorusCk.toPeriodicL2_ae e] with w h1 h2 h3
    dsimp only [uC]
    rw [h1, Complex.ofRealCLM_apply, h2, TorusCk.toPeriodicSobolev_val, h3]
  have huC_mem : UnitAddTorus.MemFracSobolev (4 : ℝ) uC := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num]
    refine UnitAddTorus.memFracSobolev_nat_of_contDiff_ae ?_ huC_ae
    have hcomp : (fun y : Fin 2 → ℝ ↦ (e (fun j ↦ (y j : UnitAddCircle)) : ℂ)) =
        Complex.ofRealCLM ∘ torusLift e := by
      funext y; rw [Function.comp_apply, torusLift_apply]; rfl
    rw [hcomp]
    exact Complex.ofRealCLM.contDiff.comp e.contDiff
  have hc_eq : ∀ n : Fin 2 → ℤ,
      UnitAddTorus.mFourierCoeff uC n =
        UnitAddTorus.mFourierCoeff (fun w : UnitAddTorus (Fin 2) ↦ (e w : ℂ)) n := fun n ↦ by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (huC_ae.mono fun _ hw ↦ by dsimp only; rw [hw])
  have hrep_eq : ∀ w : UnitAddTorus (Fin 2),
      (e w : ℂ) = UnitAddTorus.sobolevRep uC w := by
    have hae_rep := UnitAddTorus.sobolevRep_ae_eq (d := Fin 2) (s := 4)
      (by norm_num [Fintype.card_fin]) huC_mem
    have hae_both : (fun w : UnitAddTorus (Fin 2) ↦ (e w : ℂ)) =ᵐ[volume]
        UnitAddTorus.sobolevRep uC := huC_ae.symm.trans hae_rep
    have hae_univ : (fun w : UnitAddTorus (Fin 2) ↦ (e w : ℂ)) =ᵐ[volume.restrict Set.univ]
        UnitAddTorus.sobolevRep uC := by
      rwa [Measure.restrict_univ]
    have hcont1 : Continuous (fun w : UnitAddTorus (Fin 2) ↦ (e w : ℂ)) :=
      Complex.continuous_ofReal.comp e.continuous
    have hcont2 : Continuous (UnitAddTorus.sobolevRep uC) :=
      UnitAddTorus.continuous_sobolevRep (by norm_num [Fintype.card_fin]) huC_mem
    intro w
    exact Measure.eqOn_open_of_ae_eq hae_univ isOpen_univ hcont1.continuousOn hcont2.continuousOn
      (Set.mem_univ w)
  let c : (Fin 2 → ℤ) → ℂ := fun n ↦
    UnitAddTorus.mFourierCoeff (fun w : UnitAddTorus (Fin 2) ↦ (e w : ℂ)) n
  have hc_val : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff uC n = c n := hc_eq
  let F : (Fin 2 → ℝ) → ℂ := fun y ↦ (e (fun j ↦ (y j : UnitAddCircle)) : ℂ)
  have hF_tsum : F = fun y ↦ ∑' n : Fin 2 → ℤ,
      c n • UnitAddTorus.mFourier n fun j ↦ (y j : UnitAddCircle) := by
    funext y
    change (e (fun j ↦ (y j : UnitAddCircle)) : ℂ) = _
    rw [hrep_eq, UnitAddTorus.sobolevRep_apply]
    simp_rw [hc_val, smul_eq_mul]
  let vbound : (Fin 2 → ℤ) → ℝ := fun n ↦
    (2 * Real.pi * 3) * ((1 + ‖n‖) ^ 1 * ‖UnitAddTorus.mFourierCoeff uC n‖)
  have hv_sum : Summable vbound := by
    have h1 := UnitAddTorus.summable_one_add_norm_pow_mul_norm_mFourierCoeff (d := Fin 2)
      (s := 4) (k := 1) (by norm_num [Fintype.card_fin]) huC_mem
    exact h1.mul_left (2 * Real.pi * 3)
  have hiter_bd : ∀ (k0 : ℕ) (n : Fin 2 → ℤ) (y : Fin 2 → ℝ), k0 ≤ 1 →
      ‖iteratedFDeriv ℝ k0
        (fun x : Fin 2 → ℝ ↦ c n • UnitAddTorus.mFourier n fun j ↦ (x j : UnitAddCircle)) y‖ ≤
        vbound n := fun k0 n y hk0 ↦ by
    have hcd : ContDiffAt ℝ k0
        (fun x : Fin 2 → ℝ ↦ UnitAddTorus.mFourier n fun j ↦ (x j : UnitAddCircle)) y :=
      (TauCeti.UnitAddTorus.contDiff_mFourier_coe n).contDiffAt.of_le (mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul, ← hc_val n]
    have hsum_abs : ∑ j : Fin 2, |(n j : ℝ)| ≤ 3 * (1 + ‖n‖) := by
      have h0 : |(n 0 : ℝ)| ≤ ‖n‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm n 0
      have h1 : |(n 1 : ℝ)| ≤ ‖n‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm n 1
      rw [Fin.sum_univ_two]
      linarith [norm_nonneg n]
    have h2pi3 : (1 : ℝ) ≤ 2 * Real.pi * 3 := by linarith [Real.two_le_pi]
    have hpow_le : (2 * Real.pi * 3) ^ k0 ≤ 2 * Real.pi * 3 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk0 with rfl | rfl
      · simpa using h2pi3
      · simp
    have h1_le : (1 : ℝ) ≤ (1 + ‖n‖) ^ 1 := by simp [norm_nonneg]
    have hterm : ‖iteratedFDeriv ℝ k0
        (fun x : Fin 2 → ℝ ↦ UnitAddTorus.mFourier n fun j ↦ (x j : UnitAddCircle)) y‖ ≤
        (2 * Real.pi * 3) * (1 + ‖n‖) ^ 1 := by
      refine (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le n k0 y).trans ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk0 with rfl | rfl
      · simp only [pow_zero]
        exact le_trans (by linarith [Real.two_le_pi]) (le_mul_of_one_le_right (by positivity) h1_le)
      · simp only [pow_one]
        exact (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans_eq (by ring)
    calc ‖UnitAddTorus.mFourierCoeff uC n‖ *
          ‖iteratedFDeriv ℝ k0
            (fun x : Fin 2 → ℝ ↦ UnitAddTorus.mFourier n fun j ↦ (x j : UnitAddCircle)) y‖
        ≤ ‖UnitAddTorus.mFourierCoeff uC n‖ * ((2 * Real.pi * 3) * (1 + ‖n‖) ^ 1) :=
          mul_le_mul_of_nonneg_left hterm (norm_nonneg _)
      _ = vbound n := by dsimp [vbound]; ring
  obtain ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have hF_deriv : fderiv ℝ F x (Pi.single i 1) = ((TorusCk.partialDerivL i e z : ℝ) : ℂ) := by
    have hcomp : F = Complex.ofRealCLM ∘ e.toCkHolderSpace := by
      funext y
      change (e (fun j ↦ (y j : UnitAddCircle)) : ℂ) = (e.toCkHolderSpace y : ℂ)
      rw [TorusCk.coe_toTorus]
    have hfd : HasFDerivAt F
        (Complex.ofRealCLM.comp (fderiv ℝ e.toCkHolderSpace x)) x := by
      rw [hcomp]
      exact Complex.ofRealCLM.hasFDerivAt.comp x
        ((e.toCkHolderSpace.contDiff.differentiable (by simp)) x).hasFDerivAt
    have hfd_eq := hfd.fderiv
    have hpt := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℂ ↦ L (Pi.single i (1 : ℝ))) hfd_eq
    rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at hpt
    have hx' : (fun j : Fin 2 ↦ (x j : UnitAddCircle)) = z := hx
    rw [hpt, ← TorusCk.partialDerivL_toCkHolderSpace i e x, ← TorusCk.coe_toTorus, hx']
  have htsum_1 := iteratedFDeriv_tsum_apply (N := (1 : ℕ∞))
    (fun n ↦ ((TauCeti.UnitAddTorus.contDiff_mFourier_coe n).const_smul (c n)).of_le
      (mod_cast le_top))
    (fun _ _ ↦ hv_sum)
    (fun k0 n y hk0 ↦ hiter_bd k0 n y (by exact_mod_cast hk0))
    (k := 1) le_rfl x
  rw [← hF_tsum] at htsum_1
  have hpt_bd : |TorusCk.partialDerivL i e z| ≤ ‖iteratedFDeriv ℝ 1 F x‖ := by
    have hpi : ‖Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)‖ ≤ 1 := by
      simp [Pi.norm_single]
    calc |TorusCk.partialDerivL i e z|
        = ‖((TorusCk.partialDerivL i e z : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖fderiv ℝ F x (Pi.single i 1)‖ := by rw [hF_deriv]
      _ ≤ ‖fderiv ℝ F x‖ * ‖Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)‖ := (fderiv ℝ F x).le_opNorm _
      _ ≤ ‖fderiv ℝ F x‖ * 1 := mul_le_mul_of_nonneg_left hpi (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 1 F x‖ := by rw [mul_one, norm_iteratedFDeriv_one]
  let gterm : (Fin 2 → ℤ) → ℝ := fun n ↦
    ‖iteratedFDeriv ℝ 1
      (fun y : Fin 2 → ℝ ↦ c n • UnitAddTorus.mFourier n fun j ↦ (y j : UnitAddCircle)) x‖
  have hgterm_sum : Summable gterm :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ hiter_bd 1 n x le_rfl) hv_sum
  have hgterm_bd : ∀ n : Fin 2 → ℤ, gterm n ≤
      if n ∈ fourierModeBox K then 0 else
        Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) *
          ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2 *
            ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n‖) := fun n ↦ by
    dsimp [gterm]
    by_cases hn : n ∈ fourierModeBox K
    · have hc0 : c n = 0 := by
        dsimp [c]
        rw [mFourierCoeff_sub_fourierProj]
        simp [hn]
      simp [hc0, hn]
    · have hcd : ContDiffAt ℝ (1 : ℕ)
          (fun y : Fin 2 → ℝ ↦ UnitAddTorus.mFourier n fun j ↦ (y j : UnitAddCircle)) x :=
        (TauCeti.UnitAddTorus.contDiff_mFourier_coe n).contDiffAt.of_le (mod_cast le_top)
      simp_rw [← smul_eq_mul]
      rw [iteratedFDeriv_const_smul_apply' (i := 1) hcd, norm_smul]
      have hc_eq_u : c n = UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n := by
        dsimp [c]
        rw [mFourierCoeff_sub_fourierProj]
        simp [hn]
      have hmf := (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le n 1 x)
      rw [pow_one, Fin.sum_univ_two] at hmf
      have hlam_pos : 0 < 1 + UnitAddTorus.periodicFreqSq 1 n := by
        simpa using UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 1 n
      have hsq_2 : (2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|)) ^ 2 ≤
          2 * UnitAddTorus.periodicFreqSq 1 n := by
        rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two]
        have h01 : (2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|)) ^ 2 =
            ((2 * Real.pi * |(n 0 : ℝ)|) + (2 * Real.pi * |(n 1 : ℝ)|)) ^ 2 := by ring
        rw [h01]
        have hcs : ((2 * Real.pi * |(n 0 : ℝ)|) + (2 * Real.pi * |(n 1 : ℝ)|)) ^ 2 ≤
            2 * ((2 * Real.pi * |(n 0 : ℝ)|) ^ 2 + (2 * Real.pi * |(n 1 : ℝ)|) ^ 2) := by
          nlinarith [sq_nonneg (2 * Real.pi * |(n 0 : ℝ)| - 2 * Real.pi * |(n 1 : ℝ)|)]
        refine hcs.trans_eq ?_
        congr 1
        simp only [div_one, mul_pow, sq_abs]
      have hle_sqrt : 2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|) ≤
          Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) *
            (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2 := by
        have hrhs_sq : (Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) *
            (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2) ^ 2 =
            2 * (1 + UnitAddTorus.periodicFreqSq 1 n) := by
          rw [mul_pow, Real.sq_sqrt
            (mul_nonneg zero_le_two (inv_nonneg.mpr
              (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 3 n).le))]
          field_simp [hlam_pos.ne']
        have hsq_le : (2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|)) ^ 2 ≤
            (Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) *
              (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2) ^ 2 := by
          rw [hrhs_sq]
          linarith [UnitAddTorus.periodicFreqSq_nonneg 1 n]
        nlinarith [show 0 ≤ 2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|) by positivity,
          show 0 ≤ Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) *
            (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2 by positivity]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, hc_eq_u]
      calc ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n‖ *
            ‖iteratedFDeriv ℝ 1
              (fun y ↦ UnitAddTorus.mFourier n fun j ↦ (y j : UnitAddCircle)) x‖
          ≤ ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n‖ *
              (2 * Real.pi * (|(n 0 : ℝ)| + |(n 1 : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hmf (norm_nonneg _)
        _ ≤ ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n‖ *
              (Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) *
                (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2) :=
            mul_le_mul_of_nonneg_left hle_sqrt (norm_nonneg _)
        _ = Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) *
              ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2 *
                ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n‖) := by ring
  have htsum_bd : ∑' n : Fin 2 → ℤ, gterm n ≤
      36 * (meshSize (2 * K + 1)) ^ 2 * ‖uS‖ := by
    have hrhs_nn : 0 ≤ 36 * (meshSize (2 * K + 1)) ^ 2 * ‖uS‖ := by positivity
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun S ↦ ?_
    let a : (Fin 2 → ℤ) → ℝ := fun n ↦
      if n ∈ fourierModeBox K then 0 else
        Real.sqrt (2 * ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹)
    let b : (Fin 2 → ℤ) → ℝ := fun n ↦
      (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 2 *
        ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n‖
    have hsum_ab : ∑ n ∈ S, gterm n ≤ ∑ n ∈ S, a n * b n := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      refine (hgterm_bd n).trans_eq ?_
      dsimp [a, b]
      split_ifs <;> simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
    have ha_sq : ∑ n ∈ S, a n ^ 2 ≤ 1296 * (meshSize (2 * K + 1)) ^ 4 := by
      have heq : ∑ n ∈ S, a n ^ 2 =
          2 * ∑ n ∈ S, (if n ∈ fourierModeBox K then (0 : ℝ) else
            ((1 + UnitAddTorus.periodicFreqSq 1 n) ^ 3)⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [a]
        split_ifs
        · ring
        · rw [Real.sq_sqrt (mul_nonneg zero_le_two
            (inv_nonneg.mpr (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 3 n).le))]
      rw [heq]
      linarith [tail_inv_cube_sum_le K S]
    have hb_sq : ∑ n ∈ S, b n ^ 2 ≤ ‖uS‖ ^ 2 := by
      have heq_sum : ∑ n ∈ S, b n ^ 2 = ∑ n ∈ S,
          (1 : ℝ) ^ 2 * (1 + UnitAddTorus.periodicFreqSq 1 n) ^ 4 *
            (UnitAddTorus.torusCosCoeff uS.val n ^ 2 +
              UnitAddTorus.torusSinCoeff uS.val n ^ 2) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsq_c : ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n‖ ^ 2 =
            UnitAddTorus.torusCosCoeff uS.val n ^ 2 +
              UnitAddTorus.torusSinCoeff uS.val n ^ 2 := by
          have hc_eq : ((UnitAddTorus.torusCosCoeff uS.val n : ℝ) : ℂ) +
              ((UnitAddTorus.torusSinCoeff uS.val n : ℝ) : ℂ) * Complex.I =
              UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) n := by
            rw [TorusCk.toPeriodicSobolev_val,
              ← UnitAddTorus.mFourierCoeff_ofReal_periodicL2 (TorusCk.toPeriodicL2 u) n,
              TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
              TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
            refine integral_congr_ae ?_
            let uC' := Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
              (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (TorusCk.toPeriodicL2 u))
            have hae' : (uC' : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun w ↦ (u w : ℂ) := by
              filter_upwards [Complex.ofRealCLM.coeFn_compLpL
                  (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (TorusCk.toPeriodicL2 u)),
                UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one (TorusCk.toPeriodicL2 u),
                TorusCk.toPeriodicL2_ae u] with w h1 h2 h3
              rw [h1, Complex.ofRealCLM_apply, h2, h3]
            exact hae'.mono fun w hw ↦ by dsimp only; rw [hw]
          rw [← hc_eq, Complex.sq_norm, Complex.normSq_apply]
          simp [sq]
        dsimp [b]
        rw [mul_pow, hsq_c, one_pow, one_mul, ← pow_mul]
      rw [heq_sum]
      have hhs := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq uS
      have hsub := hhs.summable.sum_le_tsum S fun k _ ↦ by
        rw [one_pow, one_mul]
        exact mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 4 k).le (by positivity)
      rw [hhs.tsum_eq] at hsub
      simpa only [one_pow] using hsub
    have hprod_sq : (∑ n ∈ S, a n * b n) ^ 2 ≤ (36 * (meshSize (2 * K + 1)) ^ 2 * ‖uS‖) ^ 2 := by
      calc (∑ n ∈ S, a n * b n) ^ 2 ≤ (∑ n ∈ S, a n ^ 2) * (∑ n ∈ S, b n ^ 2) := hcs
        _ ≤ (1296 * (meshSize (2 * K + 1)) ^ 4) * ‖uS‖ ^ 2 :=
            mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (36 * (meshSize (2 * K + 1)) ^ 2 * ‖uS‖) ^ 2 := by ring
    have hs_nn : 0 ≤ ∑ n ∈ S, gterm n := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hab_nn : 0 ≤ ∑ n ∈ S, a n * b n := by linarith
    have hab_le : ∑ n ∈ S, a n * b n ≤ 36 * (meshSize (2 * K + 1)) ^ 2 * ‖uS‖ := by
      nlinarith
    exact hsum_ab.trans hab_le
  calc |TorusCk.partialDerivL i e z|
      ≤ ‖iteratedFDeriv ℝ 1 F x‖ := hpt_bd
    _ = ‖∑' n : Fin 2 → ℤ, iteratedFDeriv ℝ 1
          (fun y : Fin 2 → ℝ ↦ c n • UnitAddTorus.mFourier n fun j ↦ (y j : UnitAddCircle)) x‖ := by
        rw [htsum_1]
    _ ≤ ∑' n : Fin 2 → ℤ, gterm n := norm_tsum_le_tsum_norm hgterm_sum
    _ ≤ 36 * (meshSize (2 * K + 1)) ^ 2 * ‖uS‖ := htsum_bd

end Papers.arxiv_2401_16316
