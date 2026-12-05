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

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
public import Papers.arxiv_2401_16316.ContinuousCH
public import Papers.arxiv_2401_16316.ContinuousCHRegularity
public import Papers.arxiv_2401_16316.GridSpaces
public import Papers.arxiv_2401_16316.InverseInequality
public import Papers.arxiv_2401_16316.TorusSobolev
public import Papers.arxiv_2401_16316.TorusSpaces
import PaperLib.Analysis.TorusSobolev.Fractional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Grid Sampling and Spatial Fourier Projection

Defines the canonical cell-centered grid projection $\mathcal{P}_h$ (`gridSample`) and the spatial
Fourier projection $\mathcal{P}_N$ (`fourierProj`, `fourierProjOfL2`) into trigonometric
polynomials $\mathcal{B}^K(\Omega)$ for $N = 2K + 1$. Establishes discrete $L^\infty / H^1_h /
\Delta_h$ bounds for $\mathcal{P}_h u$, Sobolev projection estimates (2.12), and uniform strict
separation $1 \pm \mathcal{P}_N \Phi \ge \frac{3}{4} \varepsilon_0$ for small $h$.

## Main declarations

- `Papers.arxiv_2401_16316.gridCoord`, `Papers.arxiv_2401_16316.gridPoint`, and
  `Papers.arxiv_2401_16316.gridSample`: cell-centered grid projection $\mathcal{P}_h$.
- `Papers.arxiv_2401_16316.gradNorm_gridSample_le` and
  `Papers.arxiv_2401_16316.linfNorm_discreteLaplacian_gridSample_le`: stability bounds for
  $\mathcal{P}_h u$.
- `Papers.arxiv_2401_16316.fourierModeBox`, `Papers.arxiv_2401_16316.fourierProjOfL2`, and
  `Papers.arxiv_2401_16316.fourierProj`: spatial Fourier projection $\mathcal{P}_N$.
- `Papers.arxiv_2401_16316.norm_freqTrunc_sub_le` and
  `Papers.arxiv_2401_16316.norm_fourierProjOfL2_sub_periodicSobolevToTorusCk_le`: projection
  estimates (2.12).
- `Papers.arxiv_2401_16316.fourierProj_strict_separation`: strict separation of $\Phi_N$.

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Sections 2.2, 2.3:
  `\label{initial data-0}`, `\label{projection-est-0}`.

## Formalization notes

None in the definitions and results established in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Complex
open scoped BigOperators ContDiff InnerProductSpace

/-! ### 1. Cell-Centered Grid Points and Projection $\mathcal{P}_h$ -/

/-- 1D cell-centered coordinate $p_i = (i - 1/2) h \in \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`)
for `i : ZMod N` (`h = 1 / N`). -/
def gridCoord (N : ℕ) (i : ZMod N) : UnitAddCircle :=
  (((i.val : ℝ) - 1 / 2) / (N : ℝ) : UnitAddCircle)

/-- 2D cell-centered grid point `(p_i, p_j)` on `UnitAddTorus (Fin 2)`. -/
def gridPoint (N : ℕ) (p : GridIdx N) : UnitAddTorus (Fin 2) :=
  fun k ↦ match k with
  | 0 => gridCoord N p.1
  | 1 => gridCoord N p.2

lemma gridCoord_def (N : ℕ) (i : ZMod N) :
    gridCoord N i = (((i.val : ℝ) - 1 / 2) / (N : ℝ) : UnitAddCircle) := by
  unfold gridCoord; rfl

lemma gridPoint_zero (N : ℕ) (p : GridIdx N) :
    gridPoint N p 0 = gridCoord N p.1 := by
  unfold gridPoint; rfl

lemma gridPoint_one (N : ℕ) (p : GridIdx N) :
    gridPoint N p 1 = gridCoord N p.2 := by
  unfold gridPoint; rfl

/-- Cell-centered grid sampling projection $\mathcal{P}_h : C(\mathbb{T}^2) \to
\mathcal{C}_{\mathrm{per}}$ (Equation (2.10)). -/
def gridSample {N : ℕ} (f : UnitAddTorus (Fin 2) → ℝ) : GridFun N :=
  fun p ↦ f (gridPoint N p)

lemma gridSample_def {N : ℕ} (f : UnitAddTorus (Fin 2) → ℝ) :
    gridSample f = fun p ↦ f (gridPoint N p) := by
  unfold gridSample; rfl

@[simp]
lemma gridSample_apply {N : ℕ} (f : UnitAddTorus (Fin 2) → ℝ) (p : GridIdx N) :
    gridSample f p = f (gridPoint N p) := by
  unfold gridSample; rfl

@[simp]
lemma gridSample_add {N : ℕ} (f g : UnitAddTorus (Fin 2) → ℝ) :
    gridSample (f + g) = gridSample f + gridSample (N := N) g := by
  ext p; simp [gridSample_apply]

@[simp]
lemma gridSample_sub {N : ℕ} (f g : UnitAddTorus (Fin 2) → ℝ) :
    gridSample (f - g) = gridSample f - gridSample (N := N) g := by
  ext p; simp [gridSample_apply]

@[simp]
lemma gridSample_smul {N : ℕ} (c : ℝ) (f : UnitAddTorus (Fin 2) → ℝ) :
    gridSample (c • f) = c • gridSample (N := N) f := by
  ext p; simp [gridSample_apply]

lemma gridSample_const {N : ℕ} (c : ℝ) :
    gridSample (fun _ ↦ c) = fun _ : GridIdx N ↦ c := by
  ext p; simp [gridSample_apply]

lemma linfNorm_gridSample_le {N k : ℕ} [NeZero N] (u : TorusCk k) :
    linfNorm (gridSample (N := N) u) ≤ ‖u‖ :=
  (linfNorm_le_iff _).mpr fun p ↦ u.norm_apply_le (gridPoint N p)

lemma l2Norm_gridSample_le {N k : ℕ} [NeZero N] (u : TorusCk k) :
    l2Norm (gridSample (N := N) u) ≤ ‖u‖ :=
  (l2Norm_le_linfNorm _).trans (linfNorm_gridSample_le u)

private lemma coe_addCircle_eq_of_sub_int {x y : ℝ} (m : ℤ) (hm : x - y = (m : ℝ)) :
    (x : UnitAddCircle) = (y : UnitAddCircle) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨m, by simp [zsmul_eq_mul, hm]⟩

lemma gridCoord_add_one {N : ℕ} [NeZero N] (i : ZMod N) :
    gridCoord N (i + 1) = gridCoord N i + (meshSize N : UnitAddCircle) := by
  unfold gridCoord
  rw [← AddCircle.coe_add, meshSize_eq]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : (i + 1 : ZMod N).val = (i.val + (1 : ZMod N).val) % N := ZMod.val_add i 1
  by_cases hN1 : N = 1
  · subst hN1
    have hi0 : i = 0 := Subsingleton.elim i 0
    have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim 1 0
    subst hi0
    rw [h10, add_zero]
    refine coe_addCircle_eq_of_sub_int (-1) ?_
    norm_num
  · have : Fact (1 < N) := ⟨by have := NeZero.pos N; omega⟩
    have h1 : (1 : ZMod N).val = 1 := ZMod.val_one N
    have hdiv := Nat.div_add_mod (i.val + 1) N
    have hdiv_r : (N : ℝ) * (((i.val + 1) / N : ℕ) : ℝ) + (((i.val + 1) % N : ℕ) : ℝ) =
        (i.val : ℝ) + 1 := by
      exact_mod_cast hdiv
    have hdiff : ((i + 1 : ZMod N).val : ℝ) - ((i.val : ℝ) + 1) =
        -(((i.val + 1) / N : ℕ) : ℝ) * (N : ℝ) := by
      rw [hval, h1]
      linarith
    refine coe_addCircle_eq_of_sub_int (-(((i.val + 1) / N : ℕ) : ℤ)) ?_
    rw [Int.cast_neg, Int.cast_natCast]
    calc (((i + 1 : ZMod N).val : ℝ) - 1 / 2) / (N : ℝ) -
          ((((i.val : ℝ) - 1 / 2) / (N : ℝ)) + (N : ℝ)⁻¹)
        = (((i + 1 : ZMod N).val : ℝ) - ((i.val : ℝ) + 1)) / (N : ℝ) := by
          field_simp [hN]; ring
      _ = (-(((i.val + 1) / N : ℕ) : ℝ) * (N : ℝ)) / (N : ℝ) := by rw [hdiff]
      _ = -(((i.val + 1) / N : ℕ) : ℝ) := by field_simp [hN]

lemma gridCoord_sub_one {N : ℕ} [NeZero N] (i : ZMod N) :
    gridCoord N (i - 1) = gridCoord N i - (meshSize N : UnitAddCircle) := by
  have h := gridCoord_add_one (i - 1)
  rw [sub_add_cancel] at h
  exact (eq_sub_iff_add_eq.mpr h.symm)

private lemma gridPoint_shiftX_add {N : ℕ} [NeZero N] (p : GridIdx N) :
    gridPoint N (p.1 + 1, p.2) =
      gridPoint N p + (fun j ↦ ((meshSize N * (if j = 0 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)) := by
  ext j
  fin_cases j
  · simp [gridPoint, gridCoord_add_one]
  · simp [gridPoint]

private lemma gridPoint_shiftX_sub {N : ℕ} [NeZero N] (p : GridIdx N) :
    gridPoint N (p.1 - 1, p.2) =
      gridPoint N p + (fun j ↦ (((-meshSize N) * (if j = 0 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)) := by
  ext j
  fin_cases j
  · change gridCoord N (p.1 - 1) =
      gridCoord N p.1 + (((-meshSize N) * (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)
    rw [gridCoord_sub_one,
      (show (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 from rfl),
      mul_one, AddCircle.coe_neg, sub_eq_add_neg]
  · simp [gridPoint]

private lemma gridPoint_shiftY_add {N : ℕ} [NeZero N] (p : GridIdx N) :
    gridPoint N (p.1, p.2 + 1) =
      gridPoint N p + (fun j ↦ ((meshSize N * (if j = 1 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)) := by
  ext j
  fin_cases j
  · simp [gridPoint]
  · simp [gridPoint, gridCoord_add_one]

private lemma gridPoint_shiftY_sub {N : ℕ} [NeZero N] (p : GridIdx N) :
    gridPoint N (p.1, p.2 - 1) =
      gridPoint N p + (fun j ↦ (((-meshSize N) * (if j = 1 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)) := by
  ext j
  fin_cases j
  · simp [gridPoint]
  · change gridCoord N (p.2 - 1) =
      gridCoord N p.2 + (((-meshSize N) * (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) : ℝ) :
        UnitAddCircle)
    rw [gridCoord_sub_one,
      (show (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1 from rfl),
      mul_one, AddCircle.coe_neg, sub_eq_add_neg]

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

private lemma abs_coord_step_sub_le {k : ℕ} (u : TorusCk (k + 1)) (i : Fin 2)
    (z : UnitAddTorus (Fin 2)) (s : ℝ) :
    |u (z + fun j ↦ ((s * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) - u z| ≤
      |s| * ‖TorusCk.partialDerivL i u‖ := by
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
  have hg_bd : ∀ t : ℝ, |TorusCk.partialDerivL i u
      (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))| ≤
      ‖TorusCk.partialDerivL i u‖ := fun t ↦ (TorusCk.partialDerivL i u).norm_apply_le _
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hcont : ContinuousOn g (Icc 0 s) := fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g _ hs hcont fun t _ ↦ hderiv t
    have hsub : g s - g 0 = TorusCk.partialDerivL i u
        (z + fun j ↦ ((ξ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) * s := by
      rw [hξ, sub_zero, div_mul_cancel₀ _ hs.ne']
    change |g s - u z| ≤ |s| * ‖TorusCk.partialDerivL i u‖
    rw [← hz0, hsub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hg_bd ξ) (abs_nonneg s)
  · change |g 0 - u z| ≤ |0| * ‖TorusCk.partialDerivL i u‖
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
    change |g s - u z| ≤ |s| * ‖TorusCk.partialDerivL i u‖
    rw [← hz0, hsub, abs_neg, abs_mul, show |0 - s| = |s| by simp [abs_neg], mul_comm]
    exact mul_le_mul_of_nonneg_left (hg_bd ξ) (abs_nonneg s)

/-- Discrete $H_h^1$ gradient bound for $\mathcal{P}_h u$ when $u \in C^1_{\mathrm{per}}(\Omega)$:
$\|\nabla_h (\mathcal{P}_h u)\|_2 \le 3\sqrt{2}\,\|u\|_{C^1}$. -/
theorem gradNorm_gridSample_le {N k : ℕ} [NeZero N] (u : TorusCk (k + 1)) :
    gradNorm (gridSample (N := N) u) ≤ 3 * Real.sqrt 2 * ‖u‖ := by
  have hh_pos : 0 < meshSize N := meshSize_pos N
  have hdx : ∀ p : GridIdx N,
      |(meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)| ≤
        3 * ‖u‖ := fun p ↦ by
    rw [gridSample_apply, gridSample_apply, gridPoint_shiftX_add, abs_mul, abs_inv,
      abs_of_pos hh_pos]
    have h1 := (abs_coord_step_sub_le u 0 (gridPoint N p) (meshSize N)).trans
      (mul_le_mul_of_nonneg_left (TorusCk.norm_partialDerivL_le 0 u) (abs_nonneg _))
    rw [abs_of_pos hh_pos] at h1
    calc (meshSize N)⁻¹ * _ ≤ (meshSize N)⁻¹ * (meshSize N * (3 * ‖u‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
      _ = 3 * ‖u‖ := by field_simp [hh_pos.ne']
  have hdy : ∀ p : GridIdx N,
      |(meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p)| ≤
        3 * ‖u‖ := fun p ↦ by
    rw [gridSample_apply, gridSample_apply, gridPoint_shiftY_add, abs_mul, abs_inv,
      abs_of_pos hh_pos]
    have h1 := (abs_coord_step_sub_le u 1 (gridPoint N p) (meshSize N)).trans
      (mul_le_mul_of_nonneg_left (TorusCk.norm_partialDerivL_le 1 u) (abs_nonneg _))
    rw [abs_of_pos hh_pos] at h1
    calc (meshSize N)⁻¹ * _ ≤ (meshSize N)⁻¹ * (meshSize N * (3 * ‖u‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
      _ = 3 * ‖u‖ := by field_simp [hh_pos.ne']
  have hcard : (meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ) = 1 := by
    rw [meshSize_eq, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
  have hsq : (gradNorm (gridSample (N := N) u)) ^ 2 ≤ (3 * Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [sq_gradNorm, edgeInner_grad_def]
    have hx : (meshSize N) ^ 2 * ∑ p : GridIdx N,
          (meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p) *
            ((meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)) ≤
          (3 * ‖u‖) ^ 2 := by
      have hs : ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)) ≤
          ∑ _p : GridIdx N, (3 * ‖u‖) ^ 2 := Finset.sum_le_sum fun p _ ↦ by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdx p) 2
      calc (meshSize N) ^ 2 * ∑ p : GridIdx N, _
          ≤ (meshSize N) ^ 2 * ((Fintype.card (GridIdx N) : ℝ) * (3 * ‖u‖) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
        _ = ((meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ)) * (3 * ‖u‖) ^ 2 := by ring
        _ = (3 * ‖u‖) ^ 2 := by rw [hcard, one_mul]
    have hy : (meshSize N) ^ 2 * ∑ p : GridIdx N,
          (meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p) *
            ((meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p)) ≤
          (3 * ‖u‖) ^ 2 := by
      have hs : ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p)) ≤
          ∑ _p : GridIdx N, (3 * ‖u‖) ^ 2 := Finset.sum_le_sum fun p _ ↦ by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdy p) 2
      calc (meshSize N) ^ 2 * ∑ p : GridIdx N, _
          ≤ (meshSize N) ^ 2 * ((Fintype.card (GridIdx N) : ℝ) * (3 * ‖u‖) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
        _ = ((meshSize N) ^ 2 * (Fintype.card (GridIdx N) : ℝ)) * (3 * ‖u‖) ^ 2 := by ring
        _ = (3 * ‖u‖) ^ 2 := by rw [hcard, one_mul]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (meshSize N) ^ 2 * ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1 + 1, p.2) - gridSample (N := N) u p)) +
          (meshSize N) ^ 2 * ∑ p : GridIdx N,
            (meshSize N)⁻¹ * (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p) *
              ((meshSize N)⁻¹ *
                (gridSample (N := N) u (p.1, p.2 + 1) - gridSample (N := N) u p))
        ≤ (3 * ‖u‖) ^ 2 + (3 * ‖u‖) ^ 2 := add_le_add hx hy
      _ = (3 * Real.sqrt 2 * ‖u‖) ^ 2 := by
        calc (3 * ‖u‖) ^ 2 + (3 * ‖u‖) ^ 2 = 9 * 2 * ‖u‖ ^ 2 := by ring
          _ = 9 * (Real.sqrt 2) ^ 2 * ‖u‖ ^ 2 := by rw [h2]
          _ = (3 * Real.sqrt 2 * ‖u‖) ^ 2 := by ring
  nlinarith [gradNorm_nonneg (gridSample (N := N) u),
    show 0 ≤ 3 * Real.sqrt 2 * ‖u‖ by positivity]

/-- Discrete Laplacian $L^\infty$ stability bound for $\mathcal{P}_h u$ when
$u \in C^2_{\mathrm{per}}(\Omega)$: $\|\Delta_h (\mathcal{P}_h u)\|_\infty \le 36 \|u\|_{C^2}$. -/
theorem linfNorm_discreteLaplacian_gridSample_le {N k : ℕ} [NeZero N] (u : TorusCk (k + 2)) :
    linfNorm (discreteLaplacian (gridSample (N := N) u)) ≤ 36 * ‖u‖ := by
  have hh_pos : 0 < meshSize N := meshSize_pos N
  have h1d : ∀ (i : Fin 2) (z : UnitAddTorus (Fin 2)),
      |(meshSize N)⁻¹ * ((meshSize N)⁻¹ *
        (u (z + fun j ↦ ((meshSize N * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) -
          u z) -
        (meshSize N)⁻¹ * (u z -
          u (z + fun j ↦ (((-meshSize N) * (if j = i then (1 : ℝ) else 0) : ℝ) :
            UnitAddCircle))))| ≤
      18 * ‖u‖ := fun i z ↦ by
    let g : ℝ → ℝ :=
      fun t ↦ u (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))
    have hd1 : ∀ t : ℝ, HasDerivAt g (TorusCk.partialDerivL i u
        (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) t :=
      hasDerivAt_coord_shift u i z
    have hz0 : g 0 = u z := by
      have hz_eq : (fun j : Fin 2 ↦
          (((0 : ℝ) * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) = 0 := by
        ext j; simp
      dsimp only [g]
      rw [hz_eq, add_zero]
    have hcont1 : ContinuousOn g (Icc 0 (meshSize N)) :=
      fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn g (Icc (-meshSize N) 0) :=
      fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt
    obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope g _ hh_pos hcont1 fun t _ ↦ hd1 t
    obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ :=
      exists_hasDerivAt_eq_slope g _ (neg_lt_zero.mpr hh_pos) hcont2 fun t _ ↦ hd1 t
    let z2 : UnitAddTorus (Fin 2) :=
      z + fun j ↦ ((ξ₂ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)
    have hdiff_s : (z + fun j ↦ ((ξ₁ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) =
        z2 + fun j ↦ (((ξ₁ - ξ₂) * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle) := by
      simpa only [z2, add_sub_cancel] using
        (unitAddTorus_add_coord (z := z) (i := i) (a := ξ₂) (b := ξ₁ - ξ₂)).symm
    have hstep2 := abs_coord_step_sub_le (TorusCk.partialDerivL i u) i z2 (ξ₁ - ξ₂)
    rw [← hdiff_s] at hstep2
    have hpd2 : ‖TorusCk.partialDerivL i (TorusCk.partialDerivL i u)‖ ≤ 9 * ‖u‖ :=
      (TorusCk.norm_partialDerivL_le i _).trans
        ((mul_le_mul_of_nonneg_left (a := 3) (TorusCk.norm_partialDerivL_le i u)
          (by norm_num)).trans_eq (by ring))
    have hgap : |ξ₁ - ξ₂| ≤ 2 * meshSize N := by
      rw [abs_le]
      exact ⟨by linarith [hξ₁.1, hξ₂.2], by linarith [hξ₁.2, hξ₂.1]⟩
    have hder_diff : |TorusCk.partialDerivL i u
          (z + fun j ↦ ((ξ₁ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) -
          TorusCk.partialDerivL i u z2| ≤ 2 * meshSize N * (9 * ‖u‖) :=
      hstep2.trans (mul_le_mul hgap hpd2
        (norm_nonneg (TorusCk.partialDerivL i (TorusCk.partialDerivL i u))) (by positivity))
    have hval1 : (meshSize N)⁻¹ * (g (meshSize N) - g 0) =
        TorusCk.partialDerivL i u
          (z + fun j ↦ ((ξ₁ * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) := by
      rw [hξ₁_eq, sub_zero, ← div_eq_inv_mul]
    have hval2 : (meshSize N)⁻¹ * (g 0 - g (-meshSize N)) =
        TorusCk.partialDerivL i u z2 := by
      rw [hξ₂_eq, sub_neg_eq_add, zero_add, ← div_eq_inv_mul]
    change |(meshSize N)⁻¹ *
        ((meshSize N)⁻¹ * (g (meshSize N) - u z) - (meshSize N)⁻¹ * (u z - g (-meshSize N)))| ≤
      18 * ‖u‖
    rw [← hz0, hval1, hval2, abs_mul, abs_inv, abs_of_pos hh_pos]
    calc (meshSize N)⁻¹ * _ ≤ (meshSize N)⁻¹ * (2 * meshSize N * (9 * ‖u‖)) :=
          mul_le_mul_of_nonneg_left hder_diff (inv_nonneg.mpr hh_pos.le)
      _ = 18 * ‖u‖ := by field_simp [hh_pos.ne']; ring
  rw [linfNorm_le_iff]
  intro p
  rw [discreteLaplacian_apply]
  simp only [gridSample_apply]
  rw [gridPoint_shiftX_add, gridPoint_shiftX_sub, gridPoint_shiftY_add, gridPoint_shiftY_sub]
  have hx := h1d 0 (gridPoint N p)
  have hy := h1d 1 (gridPoint N p)
  exact (abs_add_le _ _).trans (by linarith)

lemma l2Norm_discreteLaplacian_gridSample_le {N k : ℕ} [NeZero N] (u : TorusCk (k + 2)) :
    l2Norm (discreteLaplacian (gridSample (N := N) u)) ≤ 36 * ‖u‖ :=
  (l2Norm_le_linfNorm _).trans (linfNorm_discreteLaplacian_gridSample_le u)

/-! ### 2. Spatial Fourier Projection $\mathcal{P}_N$ -/

/-- Index box $\mathcal{B}^K = [-K, K]^2 \subset \mathbb{Z}^2$ corresponding to $N = 2K + 1$
modes per coordinate. -/
def fourierModeBox (K : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

lemma mem_fourierModeBox_iff (K : ℕ) (k : Fin 2 → ℤ) :
    k ∈ fourierModeBox K ↔ |k 0| ≤ K ∧ |k 1| ≤ K := by
  unfold fourierModeBox
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · intro h i; fin_cases i <;> [exact h.1; exact h.2]

lemma neg_mem_fourierModeBox {K : ℕ} {k : Fin 2 → ℤ} (hk : k ∈ fourierModeBox K) :
    -k ∈ fourierModeBox K := by
  rw [mem_fourierModeBox_iff] at hk ⊢
  simpa [abs_neg] using hk

private def mFourierModeRe (m : ℕ) (k : Fin 2 → ℤ) : TorusCk m :=
  TorusCk.ofTorusContDiff (fun z ↦ (UnitAddTorus.mFourier k z).re) (by
    have hcomp : torusLift (fun z ↦ (UnitAddTorus.mFourier k z).re) =
        Complex.reCLM ∘ fun x : Fin 2 → ℝ ↦
          UnitAddTorus.mFourier k fun i ↦ (x i : UnitAddCircle) := by
      funext x; rw [torusLift_apply]; rfl
    rw [hcomp]
    exact (Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe k)).of_le
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤)))

private def mFourierModeIm (m : ℕ) (k : Fin 2 → ℤ) : TorusCk m :=
  TorusCk.ofTorusContDiff (fun z ↦ -(UnitAddTorus.mFourier k z).im) (by
    have hcomp : torusLift (fun z ↦ -(UnitAddTorus.mFourier k z).im) =
        (-Complex.imCLM) ∘ fun x : Fin 2 → ℝ ↦
          UnitAddTorus.mFourier k fun i ↦ (x i : UnitAddCircle) := by
      funext x; rw [torusLift_apply]; rfl
    rw [hcomp]
    exact ((-Complex.imCLM).contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe k)).of_le
      (mod_cast (le_top : (m : ℕ∞) ≤ ⊤)))

private def l2ToH0CLM :
    Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) →L[ℝ] UnitAddTorus.PeriodicSobolev 2 1 0 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u, UnitAddTorus.memPeriodicSobolev_zero_order zero_lt_one u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      let P : UnitAddTorus.PeriodicSobolev 2 1 0 :=
        ⟨u, UnitAddTorus.memPeriodicSobolev_zero_order zero_lt_one u⟩
      change ‖P‖ ≤ 1 * ‖u‖
      rw [UnitAddTorus.PeriodicSobolev.norm_zero_order P,
        UnitAddTorus.PeriodicSobolev.toL2_apply, one_mul]

/-- Spatial Fourier projection $\mathcal{P}_N : L^2(\mathbb{T}^2) \to C^m_{\mathrm{per}}(\Omega)$
onto $\mathcal{B}^K(\Omega)$ (`N = 2K + 1`) as a continuous linear map. -/
def fourierProjOfL2 (K m : ℕ) :
    Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) →L[ℝ] TorusCk m :=
  ∑ k ∈ fourierModeBox K,
    (((UnitAddTorus.PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
        l2ToH0CLM).smulRight (mFourierModeRe m k) +
      ((UnitAddTorus.PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := 0) k).comp
        l2ToH0CLM).smulRight (mFourierModeIm m k))

/-- Spatial Fourier projection $\mathcal{P}_N : C^k_{\mathrm{per}}(\Omega) \to
C^m_{\mathrm{per}}(\Omega)$ onto $\mathcal{B}^K(\Omega)$. -/
def fourierProj (K m : ℕ) {k : ℕ} (u : TorusCk k) : TorusCk m :=
  fourierProjOfL2 K m (TorusCk.toPeriodicL2 u)

private lemma torusCk_coe_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TorusCk k)
    (z : UnitAddTorus (Fin 2)) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TorusCk.coe_add, ih]

theorem fourierProjOfL2_apply (K m : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) (z : UnitAddTorus (Fin 2)) :
    fourierProjOfL2 K m u z =
      ∑ k ∈ fourierModeBox K,
        (UnitAddTorus.torusCosCoeff u k * (UnitAddTorus.mFourier k z).re -
          UnitAddTorus.torusSinCoeff u k * (UnitAddTorus.mFourier k z).im) := by
  unfold fourierProjOfL2
  rw [sum_apply, torusCk_coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_apply, TorusCk.coe_add, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, TorusCk.coe_smul, TorusCk.coe_smul]
  simp only [mFourierModeRe, mFourierModeIm, TorusCk.coe_ofTorusContDiff,
    ContinuousLinearMap.comp_apply, l2ToH0CLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk,
    UnitAddTorus.PeriodicSobolev.cosCoeffCLM_apply,
    UnitAddTorus.PeriodicSobolev.sinCoeffCLM_apply]
  ring

theorem fourierProj_apply (K m : ℕ) {k : ℕ} (u : TorusCk k) (z : UnitAddTorus (Fin 2)) :
    fourierProj K m u z = fourierProjOfL2 K m (TorusCk.toPeriodicL2 u) z := by
  unfold fourierProj; rfl

lemma toLowerL_fourierProjOfL2 (K : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) :
    TorusCk.toLowerL h (fourierProjOfL2 K m₂ u) = fourierProjOfL2 K m₁ u := by
  apply TorusCk.ext
  intro z
  rw [TorusCk.toLowerL_apply, fourierProjOfL2_apply, fourierProjOfL2_apply]

lemma fourierProjOfL2_coe_complex (K m : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) (z : UnitAddTorus (Fin 2)) :
    ((fourierProjOfL2 K m u z : ℝ) : ℂ) =
      ∑ k ∈ fourierModeBox K,
        (((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I) *
          UnitAddTorus.mFourier k z := by
  let a : (Fin 2 → ℤ) → ℂ := fun k ↦
    (((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
      ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I) *
      UnitAddTorus.mFourier k z
  have hre_pt : ∀ k : Fin 2 → ℤ, (a k).re =
      UnitAddTorus.torusCosCoeff u k * (UnitAddTorus.mFourier k z).re -
        UnitAddTorus.torusSinCoeff u k * (UnitAddTorus.mFourier k z).im := fun k ↦ by
    simp [a, Complex.mul_re]
  have him_neg : ∀ k : Fin 2 → ℤ, (a (-k)).im = -(a k).im := fun k ↦ by
    simp only [a, UnitAddTorus.mFourier_neg, UnitAddTorus.torusCosCoeff_neg,
      UnitAddTorus.torusSinCoeff_neg, Complex.conj_re, Complex.conj_im, Complex.mul_im,
      Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_re]
    ring
  have him_zero : ∑ k ∈ fourierModeBox K, (a k).im = 0 := by
    have hbij : ∑ k ∈ fourierModeBox K, (a (-k)).im = ∑ k ∈ fourierModeBox K, (a k).im :=
      Finset.sum_equiv (Equiv.neg (Fin 2 → ℤ))
        (fun k ↦ ⟨fun hk ↦ neg_mem_fourierModeBox hk, fun hk ↦ by
          simpa using neg_mem_fourierModeBox hk⟩)
        (fun _ _ ↦ rfl)
    have hneg_sum : ∑ k ∈ fourierModeBox K, (a (-k)).im = -∑ k ∈ fourierModeBox K, (a k).im := by
      simp_rw [him_neg, Finset.sum_neg_distrib]
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re, fourierProjOfL2_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hre_pt k).symm
  · rw [Complex.ofReal_im, Complex.im_sum]
    simpa [a] using him_zero.symm

private lemma mFourierCoeff_mFourier (k n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin 2) ↦ UnitAddTorus.mFourier k z) n =
      if n = k then 1 else 0 := by
  simp [Pi.single_apply, TauCeti.UnitAddTorus.mFourierCoeff_mFourier k n]

private lemma mFourierCoeff_toPeriodicL2_eq {k : ℕ} (v : TorusCk k) (n : Fin 2 → ℤ) :
    ((UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 v) n : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 v) n : ℝ) : ℂ) * Complex.I =
      UnitAddTorus.mFourierCoeff (fun z ↦ (v z : ℂ)) n := by
  rw [← UnitAddTorus.mFourierCoeff_ofReal_periodicL2 (TorusCk.toPeriodicL2 v) n]
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ?_
  let uC := Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 2)))
    (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (TorusCk.toPeriodicL2 v))
  have hae : (uC : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun z ↦ (v z : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one (TorusCk.toPeriodicL2 v)),
      UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one (TorusCk.toPeriodicL2 v),
      TorusCk.toPeriodicL2_ae v] with z h1 h2 h3
    rw [h1, Complex.ofRealCLM_apply, h2, h3]
  exact hae.mono fun z hz ↦ by dsimp only; rw [hz]

private lemma integrable_finset_sum_torus {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin 2) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) (volume : Measure (UnitAddTorus (Fin 2)))) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) (volume : Measure (UnitAddTorus (Fin 2))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_torus {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin 2) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) (volume : Measure (UnitAddTorus (Fin 2)))) :
    ∫ z : UnitAddTorus (Fin 2), (∑ i ∈ s, f i z) =
      ∑ i ∈ s, ∫ z : UnitAddTorus (Fin 2), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hf_a : Integrable (f a) volume := hf a (Finset.mem_insert_self a t)
    have hf_t : Integrable (fun z ↦ ∑ i ∈ t, f i z) volume :=
      integrable_finset_sum_torus t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a hf_t, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma mFourierCoeff_fourierProjOfL2 (K m : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (fourierProjOfL2 K m u z : ℂ)) n =
      if n ∈ fourierModeBox K then
        ((UnitAddTorus.torusCosCoeff u n : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u n : ℝ) : ℂ) * Complex.I
      else 0 := by
  have hfun : (fun z : UnitAddTorus (Fin 2) ↦ (fourierProjOfL2 K m u z : ℂ)) =
      fun z ↦ ∑ k ∈ fourierModeBox K,
        (((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I) *
          UnitAddTorus.mFourier k z := by
    funext z; exact fourierProjOfL2_coe_complex K m u z
  rw [hfun, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint : ∀ k ∈ fourierModeBox K, Integrable (fun z : UnitAddTorus (Fin 2) ↦
      UnitAddTorus.mFourier (-n) z * ((((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
        ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I) *
        UnitAddTorus.mFourier k z)) volume := fun k _ ↦
    ((UnitAddTorus.mFourier (-n)).continuous.mul
      (continuous_const.mul (UnitAddTorus.mFourier k).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [integral_finset_sum_torus (fourierModeBox K) _ hint]
  have hterm : ∀ k ∈ fourierModeBox K,
      ∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier (-n) z *
        ((((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I) *
          UnitAddTorus.mFourier k z) =
        if n = k then ((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I else 0 := fun k _ ↦ by
    have heq : (fun z ↦ UnitAddTorus.mFourier (-n) z *
        ((((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I) *
          UnitAddTorus.mFourier k z)) =
        fun z ↦ (((UnitAddTorus.torusCosCoeff u k : ℝ) : ℂ) +
          ((UnitAddTorus.torusSinCoeff u k : ℝ) : ℂ) * Complex.I) *
          (UnitAddTorus.mFourier (-n) z * UnitAddTorus.mFourier k z) := by
      funext z; ring
    rw [heq, integral_const_mul]
    have hm0 := mFourierCoeff_mFourier k n
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hm0
    simp only [smul_eq_mul] at hm0
    rw [hm0]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_ite_eq]

lemma torusCosCoeff_fourierProjOfL2 (K m : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) (n : Fin 2 → ℤ) :
    UnitAddTorus.torusCosCoeff (TorusCk.toPeriodicL2 (fourierProjOfL2 K m u)) n =
      if n ∈ fourierModeBox K then UnitAddTorus.torusCosCoeff u n else 0 := by
  have hm := mFourierCoeff_toPeriodicL2_eq (fourierProjOfL2 K m u) n
  have hcoeff := mFourierCoeff_fourierProjOfL2 K m u n
  rw [← hm] at hcoeff
  have hre := congrArg Complex.re hcoeff
  by_cases hn : n ∈ fourierModeBox K
  · simpa [hn] using hre
  · simpa [hn] using hre

lemma torusSinCoeff_fourierProjOfL2 (K m : ℕ)
    (u : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) (n : Fin 2 → ℤ) :
    UnitAddTorus.torusSinCoeff (TorusCk.toPeriodicL2 (fourierProjOfL2 K m u)) n =
      if n ∈ fourierModeBox K then UnitAddTorus.torusSinCoeff u n else 0 := by
  have hm := mFourierCoeff_toPeriodicL2_eq (fourierProjOfL2 K m u) n
  have hcoeff := mFourierCoeff_fourierProjOfL2 K m u n
  rw [← hm] at hcoeff
  have him := congrArg Complex.im hcoeff
  by_cases hn : n ∈ fourierModeBox K
  · simpa [hn] using him
  · simpa [hn] using him

theorem toPeriodicSobolev_fourierProjOfL2_eq_freqTrunc {K m : ℕ}
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) :
    TorusCk.toPeriodicSobolev (fourierProjOfL2 K m u.val) =
      UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K) u := by
  apply UnitAddTorus.PeriodicSobolev.ext
  apply UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one <;> intro k
  · rw [TorusCk.toPeriodicSobolev_val, torusCosCoeff_fourierProjOfL2,
      UnitAddTorus.PeriodicSobolev.torusCosCoeff_freqTrunc]
    by_cases hk : k ∈ fourierModeBox K
    · simp [hk]
    · have hk2 : k ∉ fourierModeBox K ∪ (fourierModeBox K).image Neg.neg := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h | h
        · exact hk h
        · rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
          exact hk (neg_mem_fourierModeBox hj)
      simp [hk, hk2]
  · rw [TorusCk.toPeriodicSobolev_val, torusSinCoeff_fourierProjOfL2,
      UnitAddTorus.PeriodicSobolev.torusSinCoeff_freqTrunc]
    by_cases hk : k ∈ fourierModeBox K
    · simp [hk]
    · have hk2 : k ∉ fourierModeBox K ∪ (fourierModeBox K).image Neg.neg := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h | h
        · exact hk h
        · rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
          exact hk (neg_mem_fourierModeBox hj)
      simp [hk, hk2]

lemma norm_toPeriodicSobolev_fourierProjOfL2_le {K m : ℕ}
    (u : UnitAddTorus.PeriodicSobolev 2 1 m) :
    ‖TorusCk.toPeriodicSobolev (fourierProjOfL2 K m u.val)‖ ≤ ‖u‖ := by
  rw [toPeriodicSobolev_fourierProjOfL2_eq_freqTrunc]
  have hsq : ‖UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_)
      (UnitAddTorus.PeriodicSobolev.hasSum_norm_sq _)
      (UnitAddTorus.PeriodicSobolev.hasSum_norm_sq u)
    rw [UnitAddTorus.PeriodicSobolev.torusCosCoeff_freqTrunc,
      UnitAddTorus.PeriodicSobolev.torusSinCoeff_freqTrunc]
    split_ifs
    · exact le_rfl
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity)
        (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 m k).le) (by positivity)
  nlinarith [norm_nonneg (UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K) u),
    norm_nonneg u]

lemma fourierProj_laplacianL (K m : ℕ) {k : ℕ} (u : TorusCk (k + 2)) :
    fourierProj K m (TorusCk.laplacianL u) =
      TorusCk.laplacianL (fourierProj K (m + 2) u) := by
  apply TorusCk.toPeriodicL2_injective
  apply UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one <;> intro n
  · have hu : TorusCk.toPeriodicL2 (TorusCk.laplacianL u) =
        (UnitAddTorus.periodicLaplacianL 2 1 k (TorusCk.toPeriodicSobolev u)).val := by
      rw [TorusCk.toPeriodicSobolev_laplacianL, TorusCk.toPeriodicSobolev_val]
    have hlap : TorusCk.toPeriodicL2 (TorusCk.laplacianL (fourierProj K (m + 2) u)) =
        (UnitAddTorus.periodicLaplacianL 2 1 m
          (TorusCk.toPeriodicSobolev (fourierProj K (m + 2) u))).val := by
      rw [TorusCk.toPeriodicSobolev_laplacianL, TorusCk.toPeriodicSobolev_val]
    rw [fourierProj, torusCosCoeff_fourierProjOfL2, hu,
      UnitAddTorus.torusCosCoeff_periodicLaplacianL, hlap,
      UnitAddTorus.torusCosCoeff_periodicLaplacianL, TorusCk.toPeriodicSobolev_val,
      TorusCk.toPeriodicSobolev_val, fourierProj, torusCosCoeff_fourierProjOfL2]
    split_ifs <;> simp
  · have hu : TorusCk.toPeriodicL2 (TorusCk.laplacianL u) =
        (UnitAddTorus.periodicLaplacianL 2 1 k (TorusCk.toPeriodicSobolev u)).val := by
      rw [TorusCk.toPeriodicSobolev_laplacianL, TorusCk.toPeriodicSobolev_val]
    have hlap : TorusCk.toPeriodicL2 (TorusCk.laplacianL (fourierProj K (m + 2) u)) =
        (UnitAddTorus.periodicLaplacianL 2 1 m
          (TorusCk.toPeriodicSobolev (fourierProj K (m + 2) u))).val := by
      rw [TorusCk.toPeriodicSobolev_laplacianL, TorusCk.toPeriodicSobolev_val]
    rw [fourierProj, torusSinCoeff_fourierProjOfL2, hu,
      UnitAddTorus.torusSinCoeff_periodicLaplacianL, hlap,
      UnitAddTorus.torusSinCoeff_periodicLaplacianL, TorusCk.toPeriodicSobolev_val,
      TorusCk.toPeriodicSobolev_val, fourierProj, torusSinCoeff_fourierProjOfL2]
    split_ifs <;> simp

/-! ### 3. Projection Approximation Bounds (2.12) and Strict Separation of $\Phi_N$ -/

/-- Projection approximation bound in $H^n_{\mathrm{per}}$ (Equation (2.12)):
$\|\mathcal{P}_N u - u\|_{H^n} \le h^{\ell - n} \|u\|_{H^\ell}$ for $0 \le n \le \ell$ and
$N = 2K + 1$, $h = 1/N$. -/
theorem norm_freqTrunc_sub_le (K : ℕ) {n l : ℕ} (hnl : n ≤ l)
    (u : UnitAddTorus.PeriodicSobolev 2 1 l) :
    ‖UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K)
          (UnitAddTorus.PeriodicSobolev.toLower hnl u) -
        UnitAddTorus.PeriodicSobolev.toLower hnl u‖ ≤
      (meshSize (2 * K + 1)) ^ (l - n) * ‖u‖ := by
  let N := 2 * K + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hbox_sym : fourierModeBox K ∪ (fourierModeBox K).image Neg.neg = fourierModeBox K := by
    ext k
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hk | ⟨j, hj, rfl⟩)
      · exact hk
      · exact neg_mem_fourierModeBox hj
    · exact Or.inl
  have htail : ∀ k : Fin 2 → ℤ, k ∉ fourierModeBox K →
      (N : ℝ) ^ 2 ≤ 1 + UnitAddTorus.periodicFreqSq 1 k := fun k hk ↦ by
    rw [mem_fourierModeBox_iff, not_and_or, not_le, not_le] at hk
    have hcoord : ∃ i : Fin 2, (K : ℤ) + 1 ≤ |k i| := by
      rcases hk with h0 | h1
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩
    obtain ⟨i, hi⟩ := hcoord
    have hi_r : (K : ℝ) + 1 ≤ |(k i : ℝ)| := by exact_mod_cast hi
    have hpi : (N : ℝ) ≤ 2 * Real.pi * ((K : ℝ) + 1) := by
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hN_le : (2 * K + 1 : ℝ) ≤ 2 * ((K : ℝ) + 1) := by linarith
      calc (N : ℝ) = (2 * K + 1 : ℝ) := by dsimp [N]; push_cast; ring
        _ ≤ 2 * ((K : ℝ) + 1) := hN_le
        _ ≤ (2 * Real.pi) * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_right h2pi (by positivity)
        _ = 2 * Real.pi * ((K : ℝ) + 1) := by ring
    have hterm : (N : ℝ) ^ 2 ≤ (2 * Real.pi * (k i : ℝ) / 1) ^ 2 := by
      calc (N : ℝ) ^ 2 ≤ (2 * Real.pi * ((K : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ hN_pos.le hpi 2
        _ ≤ (2 * Real.pi * |(k i : ℝ)|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi_r (by positivity)) 2
        _ = (2 * Real.pi * (k i : ℝ) / 1) ^ 2 := by
            rw [div_one, mul_pow, mul_pow, sq_abs]; ring
    have hsum : (2 * Real.pi * (k i : ℝ) / 1) ^ 2 ≤ UnitAddTorus.periodicFreqSq 1 k := by
      rw [UnitAddTorus.periodicFreqSq_def]
      exact Finset.single_le_sum (f := fun j : Fin 2 ↦ (2 * Real.pi * (k j : ℝ) / 1) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hsq :
      ‖UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K)
            (UnitAddTorus.PeriodicSobolev.toLower hnl u) -
          UnitAddTorus.PeriodicSobolev.toLower hnl u‖ ^ 2 ≤
        ((meshSize N) ^ (l - n) * ‖u‖) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (l - n) 2, pow_mul, meshSize_eq]
    have hts1 := UnitAddTorus.PeriodicSobolev.hasSum_norm_sq
      (UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K)
        (UnitAddTorus.PeriodicSobolev.toLower hnl u) -
        UnitAddTorus.PeriodicSobolev.toLower hnl u)
    have hts2 := (UnitAddTorus.PeriodicSobolev.hasSum_norm_sq u).mul_left
      ((((N : ℝ)⁻¹) ^ 2) ^ (l - n))
    refine hasSum_le (fun k ↦ ?_) hts1 hts2
    rw [UnitAddTorus.PeriodicSobolev.val_sub,
      UnitAddTorus.torusCosCoeff_sub_periodic zero_lt_one,
      UnitAddTorus.torusSinCoeff_sub_periodic zero_lt_one,
      UnitAddTorus.PeriodicSobolev.torusCosCoeff_freqTrunc,
      UnitAddTorus.PeriodicSobolev.torusSinCoeff_freqTrunc, hbox_sym,
      UnitAddTorus.PeriodicSobolev.val_toLower]
    by_cases hk : k ∈ fourierModeBox K
    · simp only [hk, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_zero]
      exact mul_nonneg (pow_nonneg (sq_nonneg _) _)
        (mul_nonneg (mul_nonneg (pow_nonneg one_pos.le 2)
          (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 l k).le)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    · simp only [hk, ↓reduceIte, zero_sub, neg_sq, one_pow, one_mul]
      have hw : (N : ℝ) ^ 2 ≤ 1 + UnitAddTorus.periodicFreqSq 1 k := htail k hk
      have hw_pos : 0 < 1 + UnitAddTorus.periodicFreqSq 1 k :=
        lt_of_lt_of_le (sq_pos_of_pos hN_pos) hw
      have hinv : (1 + UnitAddTorus.periodicFreqSq 1 k)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hN_pos) hw
      have hinv_eq : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ ^ 2 := (inv_pow (N : ℝ) 2).symm
      have hinv_pow : ((1 + UnitAddTorus.periodicFreqSq 1 k)⁻¹) ^ (l - n) ≤
          (((N : ℝ)⁻¹) ^ 2) ^ (l - n) := by
        rw [← hinv_eq]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hw_pos.le) hinv (l - n)
      have hsplit : (1 + UnitAddTorus.periodicFreqSq 1 k) ^ n =
          ((1 + UnitAddTorus.periodicFreqSq 1 k)⁻¹) ^ (l - n) *
            (1 + UnitAddTorus.periodicFreqSq 1 k) ^ l := by
        rw [inv_pow, mul_comm, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hw_pos.ne'),
          ← pow_add, Nat.add_sub_of_le hnl]
      have hcs : 0 ≤ UnitAddTorus.torusCosCoeff u.val k ^ 2 +
          UnitAddTorus.torusSinCoeff u.val k ^ 2 := by positivity
      calc (1 + UnitAddTorus.periodicFreqSq 1 k) ^ n *
            (UnitAddTorus.torusCosCoeff u.val k ^ 2 +
              UnitAddTorus.torusSinCoeff u.val k ^ 2)
          = ((1 + UnitAddTorus.periodicFreqSq 1 k)⁻¹) ^ (l - n) *
              ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ l *
                (UnitAddTorus.torusCosCoeff u.val k ^ 2 +
                  UnitAddTorus.torusSinCoeff u.val k ^ 2)) := by
            rw [hsplit]; ring
        _ ≤ (((N : ℝ)⁻¹) ^ 2) ^ (l - n) *
              ((1 + UnitAddTorus.periodicFreqSq 1 k) ^ l *
                (UnitAddTorus.torusCosCoeff u.val k ^ 2 +
                  UnitAddTorus.torusSinCoeff u.val k ^ 2)) :=
            mul_le_mul_of_nonneg_right hinv_pow
              (mul_nonneg (UnitAddTorus.one_add_periodicFreqSq_pow_pos 1 l k).le hcs)
  have hrhs_nn : 0 ≤ (meshSize N) ^ (l - n) * ‖u‖ :=
    mul_nonneg (pow_nonneg (meshSize_pos N).le _) (norm_nonneg u)
  nlinarith [norm_nonneg (UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K)
    (UnitAddTorus.PeriodicSobolev.toLower hnl u) -
    UnitAddTorus.PeriodicSobolev.toLower hnl u)]

/-- $C^k_{\mathrm{per}}$ projection approximation from $H^l_{\mathrm{per}}$
for $k + 2 \le l$:
$\|\mathcal{P}_N u - u\|_{C^k} \le C h^{l - (k + 2)} \|u\|_{H^l}$. -/
theorem norm_fourierProjOfL2_sub_periodicSobolevToTorusCk_le (K : ℕ) {k l : ℕ}
    (hkl : k + 2 ≤ l) (u : UnitAddTorus.PeriodicSobolev 2 1 l) :
    ‖fourierProjOfL2 K k u.val -
        periodicSobolevToTorusCk (by omega : k + 1 < k + 2)
          (UnitAddTorus.PeriodicSobolev.toLower hkl u)‖ ≤
      ‖(periodicSobolevToTorusCk (k := k) (m := k + 2) (by omega))‖ *
        ((meshSize (2 * K + 1)) ^ (l - (k + 2)) * ‖u‖) := by
  let u_lo := UnitAddTorus.PeriodicSobolev.toLower hkl u
  let diffS : UnitAddTorus.PeriodicSobolev 2 1 (k + 2) :=
    UnitAddTorus.PeriodicSobolev.freqTrunc (fourierModeBox K) u_lo - u_lo
  have heq : fourierProjOfL2 K k u.val -
      periodicSobolevToTorusCk (by omega : k + 1 < k + 2) u_lo =
      periodicSobolevToTorusCk (k := k) (m := k + 2) (by omega) diffS := by
    apply TorusCk.toPeriodicL2_injective
    rw [map_sub, toPeriodicL2_periodicSobolevToTorusCk, toPeriodicL2_periodicSobolevToTorusCk,
      map_sub]
    have htr := congrArg UnitAddTorus.PeriodicSobolev.val
      (toPeriodicSobolev_fourierProjOfL2_eq_freqTrunc (K := K) (m := k + 2) u_lo)
    rw [TorusCk.toPeriodicSobolev_val] at htr
    have hcoe : fourierProjOfL2 K k u.val =
        TorusCk.toLowerL (by omega : k ≤ k + 2) (fourierProjOfL2 K (k + 2) u_lo.val) := by
      have h1 := toLowerL_fourierProjOfL2 K (by omega : k ≤ k + 2) u.val
      simpa [u_lo, UnitAddTorus.PeriodicSobolev.val_toLower] using h1.symm
    rw [hcoe, TorusCk.toPeriodicL2_toLowerL, htr]
    simp only [UnitAddTorus.PeriodicSobolev.toL2_apply]
  rw [heq]
  have h1 := (periodicSobolevToTorusCk (k := k) (m := k + 2) (by omega)).le_opNorm diffS
  have h2 := norm_freqTrunc_sub_le K hkl u
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- Uniform $C^k_{\mathrm{per}}$ approximation and strict separation of $\mathcal{P}_h \Phi_N$
when $\Phi \in \mathcal{R}$ satisfies `HasStrictSeparation T ε₀ Φ`. -/
theorem fourierProj_strict_separation {T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Φ : ℝ → TorusCk 2} (hR : InRegularityClass T Φ) (hsep : HasStrictSeparation T ε₀ Φ) :
    ∃ (K₀ : ℕ) (C₄ : ℝ), 0 ≤ C₄ ∧ ∀ K ≥ K₀, ∀ t ∈ Icc 0 T,
      (∀ z, (3 / 4 : ℝ) * ε₀ ≤ 1 + fourierProj K 4 (Φ t) z ∧
        (3 / 4 : ℝ) * ε₀ ≤ 1 - fourierProj K 4 (Φ t) z) ∧
      ‖fourierProj K 4 (Φ t)‖ ≤ C₄ := by
  obtain ⟨⟨B₆, hB₆, hreg⟩, -⟩ := regularity_consequences hT hR
  let C_emb0 := ‖(periodicSobolevToTorusCk (k := 0) (m := 2) (by omega))‖
  let C_emb4 := ‖(periodicSobolevToTorusCk (k := 4) (m := 6) (by omega))‖
  have hB₆_nn : 0 ≤ B₆ := hB₆
  have hK₀_ex : ∃ K₀ : ℕ, C_emb0 * ((meshSize (2 * K₀ + 1)) ^ 4 * B₆) ≤ ε₀ / 4 := by
    let target := ε₀ / (4 * (C_emb0 * B₆ + 1))
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (show 0 < target by positivity)
    refine ⟨K₀, ?_⟩
    have hmesh : meshSize (2 * K₀ + 1) ≤ 1 := by
      rw [meshSize_eq]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * K₀ + 1))
    have hm1 : meshSize (2 * K₀ + 1) ≤ 1 / ((K₀ : ℝ) + 1) := by
      rw [meshSize_eq, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (by omega : K₀ + 1 ≤ 2 * K₀ + 1)
    have hm_lt : meshSize (2 * K₀ + 1) < target := lt_of_le_of_lt hm1 hK₀
    have hpow4 : (meshSize (2 * K₀ + 1)) ^ 4 ≤ meshSize (2 * K₀ + 1) := by
      have hm_nn := (meshSize_pos (2 * K₀ + 1)).le
      have h1 : (meshSize (2 * K₀ + 1)) ^ 3 ≤ 1 := pow_le_one₀ hm_nn hmesh
      calc (meshSize (2 * K₀ + 1)) ^ 4
          = (meshSize (2 * K₀ + 1)) ^ 3 * meshSize (2 * K₀ + 1) := by ring
        _ ≤ 1 * meshSize (2 * K₀ + 1) := mul_le_mul_of_nonneg_right h1 hm_nn
        _ = meshSize (2 * K₀ + 1) := one_mul _
    calc C_emb0 * ((meshSize (2 * K₀ + 1)) ^ 4 * B₆)
        ≤ C_emb0 * (meshSize (2 * K₀ + 1) * B₆) := by gcongr
      _ ≤ C_emb0 * (target * B₆) := by gcongr
      _ = (C_emb0 * B₆) * (ε₀ / (4 * (C_emb0 * B₆ + 1))) := by dsimp [target]; ring
      _ ≤ (C_emb0 * B₆ + 1) * (ε₀ / (4 * (C_emb0 * B₆ + 1))) := by gcongr; linarith
      _ = ε₀ / 4 := by
          have hne : C_emb0 * B₆ + 1 ≠ 0 := by positivity
          field_simp [hne]
  obtain ⟨K₀, hK₀⟩ := hK₀_ex
  refine ⟨K₀, C_emb4 * B₆, mul_nonneg (norm_nonneg _) hB₆_nn, fun K hK t ht ↦ ?_⟩
  obtain ⟨hmem, hbd6, -⟩ := hreg t ht
  let u6 : UnitAddTorus.PeriodicSobolev 2 1 6 := ⟨TorusCk.toPeriodicL2 (Φ t), hmem⟩
  have hsep' := (hasStrictSeparation_iff T ε₀ Φ).mp hsep
  refine ⟨fun z ↦ ?_, ?_⟩
  · have hproj0 := norm_fourierProjOfL2_sub_periodicSobolevToTorusCk_le K (k := 0) (l := 6)
      (by omega) u6
    have hu_eq : periodicSobolevToTorusCk (k := 0) (m := 2) (by omega)
        (UnitAddTorus.PeriodicSobolev.toLower (by omega : 2 ≤ 6) u6) z = Φ t z := by
      apply TorusCk.eq_of_toPeriodicL2_eq
      rw [toPeriodicL2_periodicSobolevToTorusCk, UnitAddTorus.PeriodicSobolev.toL2_apply,
        UnitAddTorus.PeriodicSobolev.val_toLower]
    have hlow : fourierProj K 0 (Φ t) z = fourierProj K 4 (Φ t) z := by
      have h1 := congrFun (congrArg DFunLike.coe
        (toLowerL_fourierProjOfL2 K (by omega : 0 ≤ 4) (TorusCk.toPeriodicL2 (Φ t)))) z
      simpa [TorusCk.toLowerL_apply, fourierProj] using h1.symm
    have hdiff_z : |fourierProj K 4 (Φ t) z - Φ t z| ≤ ε₀ / 4 := by
      rw [← hlow, ← hu_eq]
      let ref : TorusCk 0 := periodicSobolevToTorusCk (k := 0) (m := 2) (by omega)
        (UnitAddTorus.PeriodicSobolev.toLower (by omega : 2 ≤ 6) u6)
      have h1 := (fourierProjOfL2 K 0 u6.val - ref).norm_apply_le z
      have hmesh_le : meshSize (2 * K + 1) ≤ meshSize (2 * K₀ + 1) := by
        rw [meshSize_eq, meshSize_eq]
        exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : 2 * K₀ + 1 ≤ 2 * K + 1))
      have hpow_le : (meshSize (2 * K + 1)) ^ (6 - (0 + 2)) ≤ (meshSize (2 * K₀ + 1)) ^ 4 :=
        pow_le_pow_left₀ (meshSize_pos _).le hmesh_le 4
      calc |fourierProj K 0 (Φ t) z - ref z|
          ≤ ‖fourierProjOfL2 K 0 u6.val - ref‖ := by
            simpa [TorusCk.coe_sub, fourierProj] using h1
        _ ≤ C_emb0 * ((meshSize (2 * K + 1)) ^ (6 - (0 + 2)) * ‖u6‖) := hproj0
        _ ≤ C_emb0 * ((meshSize (2 * K₀ + 1)) ^ 4 * B₆) := by gcongr
        _ ≤ ε₀ / 4 := hK₀
    have ha := abs_le.mp hdiff_z
    exact ⟨by linarith [(hsep' t ht z).1, ha.1], by linarith [(hsep' t ht z).2, ha.2]⟩
  · have heq4 : fourierProj K 4 (Φ t) =
        periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)
          (TorusCk.toPeriodicSobolev (fourierProjOfL2 K 6 u6.val)) := by
      apply TorusCk.toPeriodicL2_injective
      rw [toPeriodicL2_periodicSobolevToTorusCk, TorusCk.toPeriodicSobolev_toL2,
        ← TorusCk.toPeriodicL2_toLowerL (by omega : 4 ≤ 6),
        toLowerL_fourierProjOfL2]
      rfl
    rw [heq4]
    have h1 := (periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)).le_opNorm
      (TorusCk.toPeriodicSobolev (fourierProjOfL2 K 6 u6.val))
    have h2 := norm_toPeriodicSobolev_fourierProjOfL2_le (K := K) (m := 6) u6
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hbd6) (norm_nonneg _))

end Papers.arxiv_2401_16316
