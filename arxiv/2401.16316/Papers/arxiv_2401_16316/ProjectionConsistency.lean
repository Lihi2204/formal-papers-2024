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
public import Papers.arxiv_2401_16316.ConvexSplitting
public import Papers.arxiv_2401_16316.FourierProjection
public import Papers.arxiv_2401_16316.FourierQuadrature
public import Papers.arxiv_2401_16316.FourierTailConsistency
public import Papers.arxiv_2401_16316.GridSpaces
public import Papers.arxiv_2401_16316.InverseInequality
public import Papers.arxiv_2401_16316.SpectralConsistency
public import Papers.arxiv_2401_16316.TorusSpaces
public import Papers.arxiv_2401_16316.TorusSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Truncation Residual and $\ell^2(0, T; H_h^{-1})$ Consistency for the Convex-Splitting Scheme

Establishes the $C^1$ chain rule and separation-based Lipschitz stability of the logarithmic
Flory--Huggins chemical potential derivative in `TorusCk`, defines the convex-splitting truncation
residual `schemeTruncationResidual`, proves that it is mean-zero, and combines the spectral
consistency bounds of `SpectralConsistency` with the Fourier tail estimates of
`FourierTailConsistency` and the temporal Taylor remainder to establish the optimal $O((\Delta t +
h^2)^2)$ $\ell^2(0, T; H_h^{-1})$ consistency bound `sum_schemeTruncationResidual_sq_le`.

## Main declarations

- `Papers.arxiv_2401_16316.partialDerivL_floryHugginsDerivTorusCk`,
  `Papers.arxiv_2401_16316.floryHugginsSecondDeriv_sub_abs_le`, and
  `Papers.arxiv_2401_16316.abs_partialDerivL_floryHugginsDerivTorusCk_sub_le`: $C^1$ bounds
  for $f_{\mathrm{FH}}(u)$.
- `Papers.arxiv_2401_16316.schemeTruncationResidual`: discrete truncation residual $\tau^m$ of
  the first-order convex-splitting scheme (2.6).
- `Papers.arxiv_2401_16316.gridMean_schemeTruncationResidual_eq_zero` and
  `Papers.arxiv_2401_16316.sum_schemeTruncationResidual_sq_le`: mass neutrality and
  $\ell^2(0, T; H_h^{-1})$ consistency bound $\Delta t \sum_{m=0}^{k-1} \|\tau^m\|_{-1,h}^2 \le
  C_\tau (\Delta t + h^2)^2$.

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Section 2.3:
  consistency ingredients for `\label{thm:preliminary-convergence}` (Equation (2.15)).

## Formalization notes

None in the definitions and results established in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Complex
open scoped BigOperators InnerProductSpace

/-! ### 1. $C^1$ Chain Rule and Lipschitz Stability for Flory--Huggins Derivative -/

private lemma floryHugginsDeriv_hasDerivAt_pt {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt floryHugginsDeriv (floryHugginsSecondDeriv s) s := by
  have hfun : floryHugginsDeriv = fun x ↦ Real.log (1 + x) - Real.log (1 - x) :=
    funext floryHugginsDeriv_def
  rw [hfun, floryHugginsSecondDeriv_def]
  have hp : 0 < 1 + s := by linarith
  have hm : 0 < 1 - s := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  convert (ha.log hp.ne').sub (hb.log hm.ne') using 1
  field_simp [hp.ne', hm.ne']
  ring

theorem partialDerivL_floryHugginsDerivTorusCk {k : ℕ} (i : Fin 2) (u : TorusCk (k + 1))
    (hu : ∀ z, -1 < u z ∧ u z < 1) (z : UnitAddTorus (Fin 2)) :
    TorusCk.partialDerivL i (floryHugginsDerivTorusCk u hu) z =
      floryHugginsSecondDeriv (u z) * TorusCk.partialDerivL i u z := by
  have hd_u := TorusCk.hasDerivAt_partialDerivL i u z
  have hd_fh := floryHugginsDeriv_hasDerivAt_pt (hu z).1 (hu z).2
  have hcomp := hd_fh.comp_of_eq (0 : ℝ) hd_u (by congr 1; ext j; simp)
  have hcomp' : HasDerivAt (fun t : ℝ ↦ floryHugginsDerivTorusCk u hu
      (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)))
      (floryHugginsSecondDeriv (u z) * TorusCk.partialDerivL i u z) 0 := by
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Function.comp_apply, floryHugginsDerivTorusCk_apply]
  exact (TorusCk.hasDerivAt_partialDerivL i (floryHugginsDerivTorusCk u hu) z).unique hcomp'

theorem floryHugginsSecondDeriv_sub_abs_le {ε₀ a b : ℝ} (hε₀ : 0 < ε₀)
    (ha : ε₀ ≤ 1 + a ∧ ε₀ ≤ 1 - a) (hb : ε₀ ≤ 1 + b ∧ ε₀ ≤ 1 - b) :
    |floryHugginsSecondDeriv a - floryHugginsSecondDeriv b| ≤ (2 / ε₀ ^ 2) * |a - b| := by
  have hp_a : 0 < 1 + a := lt_of_lt_of_le hε₀ ha.1
  have hm_a : 0 < 1 - a := lt_of_lt_of_le hε₀ ha.2
  have hp_b : 0 < 1 + b := lt_of_lt_of_le hε₀ hb.1
  have hm_b : 0 < 1 - b := lt_of_lt_of_le hε₀ hb.2
  have hid : floryHugginsSecondDeriv a - floryHugginsSecondDeriv b =
      (b - a) / ((1 + a) * (1 + b)) + (a - b) / ((1 - a) * (1 - b)) := by
    rw [floryHugginsSecondDeriv_def, floryHugginsSecondDeriv_def]
    field_simp [hp_a.ne', hm_a.ne', hp_b.ne', hm_b.ne']
    ring
  have hp_den : ε₀ ^ 2 ≤ (1 + a) * (1 + b) := by nlinarith
  have hm_den : ε₀ ^ 2 ≤ (1 - a) * (1 - b) := by nlinarith
  rw [hid]
  calc |(b - a) / ((1 + a) * (1 + b)) + (a - b) / ((1 - a) * (1 - b))|
      ≤ |(b - a) / ((1 + a) * (1 + b))| + |(a - b) / ((1 - a) * (1 - b))| := abs_add_le _ _
    _ = |a - b| / ((1 + a) * (1 + b)) + |a - b| / ((1 - a) * (1 - b)) := by
        rw [abs_div, abs_div, abs_sub_comm b a, abs_of_pos (mul_pos hp_a hp_b),
          abs_of_pos (mul_pos hm_a hm_b)]
    _ ≤ |a - b| / ε₀ ^ 2 + |a - b| / ε₀ ^ 2 := by gcongr
    _ = (2 / ε₀ ^ 2) * |a - b| := by ring

theorem abs_partialDerivL_floryHugginsDerivTorusCk_sub_le {k : ℕ} {ε₀ R δ₀ δ₁ : ℝ} (hε₀ : 0 < ε₀)
    {u₁ u₂ : TorusCk (k + 1)} (hu₁ : ∀ z, -1 < u₁ z ∧ u₁ z < 1)
    (hu₂ : ∀ z, -1 < u₂ z ∧ u₂ z < 1)
    (hsep₁ : ∀ z, ε₀ ≤ 1 + u₁ z ∧ ε₀ ≤ 1 - u₁ z)
    (hsep₂ : ∀ z, ε₀ ≤ 1 + u₂ z ∧ ε₀ ≤ 1 - u₂ z)
    (hR : ‖u₁‖ ≤ R) (hδ₀ : ∀ z, |u₁ z - u₂ z| ≤ δ₀)
    (hδ₁ : ∀ i z, |TorusCk.partialDerivL i (u₁ - u₂) z| ≤ δ₁)
    (i : Fin 2) (z : UnitAddTorus (Fin 2)) :
    |TorusCk.partialDerivL i
        (floryHugginsDerivTorusCk u₁ hu₁ - floryHugginsDerivTorusCk u₂ hu₂) z| ≤
      (6 * R / ε₀ ^ 2) * δ₀ + (2 / ε₀) * δ₁ := by
  rw [map_sub, TorusCk.coe_sub, partialDerivL_floryHugginsDerivTorusCk,
    partialDerivL_floryHugginsDerivTorusCk]
  have hid : floryHugginsSecondDeriv (u₁ z) * TorusCk.partialDerivL i u₁ z -
      floryHugginsSecondDeriv (u₂ z) * TorusCk.partialDerivL i u₂ z =
      (floryHugginsSecondDeriv (u₁ z) - floryHugginsSecondDeriv (u₂ z)) *
        TorusCk.partialDerivL i u₁ z +
      floryHugginsSecondDeriv (u₂ z) *
        (TorusCk.partialDerivL i u₁ z - TorusCk.partialDerivL i u₂ z) := by ring
  have hpd₁ : |TorusCk.partialDerivL i u₁ z| ≤ 3 * R :=
    ((TorusCk.partialDerivL i u₁).norm_apply_le z).trans
      ((TorusCk.norm_partialDerivL_le i u₁).trans (mul_le_mul_of_nonneg_left hR (by norm_num)))
  have hf₂_pos : 0 < floryHugginsSecondDeriv (u₂ z) :=
    floryHugginsSecondDeriv_pos (hu₂ z).1 (hu₂ z).2
  have hf₂_bd : |floryHugginsSecondDeriv (u₂ z)| ≤ 2 / ε₀ := by
    rw [abs_of_pos hf₂_pos, floryHugginsSecondDeriv_def, one_div, one_div]
    have h1 : (1 + u₂ z)⁻¹ ≤ ε₀⁻¹ := inv_anti₀ hε₀ (hsep₂ z).1
    have h2 : (1 - u₂ z)⁻¹ ≤ ε₀⁻¹ := inv_anti₀ hε₀ (hsep₂ z).2
    linarith [show 2 / ε₀ = ε₀⁻¹ + ε₀⁻¹ by ring]
  have hdiff_pd : |TorusCk.partialDerivL i u₁ z - TorusCk.partialDerivL i u₂ z| ≤ δ₁ := by
    simpa [map_sub, TorusCk.coe_sub] using hδ₁ i z
  have hlip := (floryHugginsSecondDeriv_sub_abs_le hε₀ (hsep₁ z) (hsep₂ z)).trans
    (mul_le_mul_of_nonneg_left (hδ₀ z) (by positivity))
  have hR_nn : 0 ≤ R := (norm_nonneg u₁).trans hR
  have hδ₀_nn : 0 ≤ δ₀ := (abs_nonneg _).trans (hδ₀ z)
  have hδ₁_nn : 0 ≤ δ₁ := (abs_nonneg _).trans hdiff_pd
  rw [hid]
  calc |(floryHugginsSecondDeriv (u₁ z) - floryHugginsSecondDeriv (u₂ z)) *
          TorusCk.partialDerivL i u₁ z +
        floryHugginsSecondDeriv (u₂ z) *
          (TorusCk.partialDerivL i u₁ z - TorusCk.partialDerivL i u₂ z)|
      ≤ |(floryHugginsSecondDeriv (u₁ z) - floryHugginsSecondDeriv (u₂ z)) *
          TorusCk.partialDerivL i u₁ z| +
        |floryHugginsSecondDeriv (u₂ z) *
          (TorusCk.partialDerivL i u₁ z - TorusCk.partialDerivL i u₂ z)| := abs_add_le _ _
    _ = |floryHugginsSecondDeriv (u₁ z) - floryHugginsSecondDeriv (u₂ z)| *
          |TorusCk.partialDerivL i u₁ z| +
        |floryHugginsSecondDeriv (u₂ z)| *
          |TorusCk.partialDerivL i u₁ z - TorusCk.partialDerivL i u₂ z| := by
        rw [abs_mul, abs_mul]
    _ ≤ ((2 / ε₀ ^ 2) * δ₀) * (3 * R) + (2 / ε₀) * δ₁ :=
        add_le_add
          (mul_le_mul hlip hpd₁ (abs_nonneg _) (by positivity))
          (mul_le_mul hf₂_bd hdiff_pd (abs_nonneg _) (by positivity))
    _ = (6 * R / ε₀ ^ 2) * δ₀ + (2 / ε₀) * δ₁ := by ring

/-! ### 2. Scheme Truncation Residual and $\ell^2(0, T; H_h^{-1})$ Consistency Bound -/

/-- Discrete truncation residual $\tau^m$ of the convex-splitting scheme (2.6) evaluated on
$\Phi_N^m := \mathcal{P}_h \mathcal{P}_N \Phi(m \Delta t)$. -/
def schemeTruncationResidual (θ₀ ε dt : ℝ) (K : ℕ) (Φ : ℝ → TorusCk 2) (m : ℕ) :
    GridFun (2 * K + 1) :=
  let uPrev : GridFun (2 * K + 1) := gridSample (fourierProj K 4 (Φ ((m : ℝ) * dt)))
  let uNext : GridFun (2 * K + 1) := gridSample (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt)))
  fun p ↦ (uNext p - uPrev p) / dt - discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) p

lemma schemeTruncationResidual_apply (θ₀ ε dt : ℝ) (K : ℕ) (Φ : ℝ → TorusCk 2) (m : ℕ)
    (p : GridIdx (2 * K + 1)) :
    schemeTruncationResidual θ₀ ε dt K Φ m p =
      (gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt))) p -
        gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ ((m : ℝ) * dt))) p) / dt -
      discreteLaplacian (chemicalPotential θ₀ ε
        (gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ ((m : ℝ) * dt))))
        (gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt))))) p := by
  unfold schemeTruncationResidual; rfl

theorem gridMean_schemeTruncationResidual_eq_zero {θ₀ ε T ε₀ dt : ℝ} (hT : 0 < T)
    (hε₀ : 0 < ε₀) {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hsep : HasStrictSeparation T ε₀ Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) {K m : ℕ}
    (hm : (m : ℝ) * dt ∈ Icc 0 T) (hm1 : ((m + 1 : ℕ) : ℝ) * dt ∈ Icc 0 T) :
    gridMean (schemeTruncationResidual θ₀ ε dt K Φ m) = 0 := by
  let uPrev : GridFun (2 * K + 1) := gridSample (fourierProj K 4 (Φ ((m : ℝ) * dt)))
  let uNext : GridFun (2 * K + 1) := gridSample (fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt)))
  have hcons0 := (fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K 4 hm).2
  have hcons1 := (fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K 4 hm1).2
  have hsub_eq : schemeTruncationResidual θ₀ ε dt K Φ m =
      dt⁻¹ • (uNext - uPrev) - discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) := by
    ext p
    rw [schemeTruncationResidual_apply]
    simp [uPrev, uNext, div_eq_mul_inv, mul_comm]
  rw [hsub_eq, gridMean_sub, gridMean_smul, gridMean_sub, hcons1, hcons0, sub_self, mul_zero,
    gridMean_discreteLaplacian, sub_self]

private lemma hMinusOneNorm_smul {N : ℕ} [NeZero N] (c : ℝ) (u : MeanZeroGrid N) :
    hMinusOneNorm (c • u) = |c| * hMinusOneNorm u := by
  have hsq : (hMinusOneNorm (c • u)) ^ 2 = (|c| * hMinusOneNorm u) ^ 2 := by
    rw [sq_hMinusOneNorm, hMinusOneInner_smul_left, hMinusOneInner_smul_right, mul_pow, sq_abs,
      sq_hMinusOneNorm]
    ring
  nlinarith [hMinusOneNorm_nonneg (c • u), mul_nonneg (abs_nonneg c) (hMinusOneNorm_nonneg u)]

private lemma abs_hMinusOneInner_le {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    |hMinusOneInner u v| ≤ hMinusOneNorm u * hMinusOneNorm v := by
  let ψu := weightedInvElliptic (unitEdgeCoeff N) u
  let ψv := weightedInvElliptic (unitEdgeCoeff N) v
  have hcell : hMinusOneInner u v = edgeInner (discreteGrad ψu.1) (discreteGrad ψv.1) :=
    hMinusOneInner_def u v
  have hgu : gradNorm ψu.1 = hMinusOneNorm u := by
    have hsq : (gradNorm ψu.1) ^ 2 = (hMinusOneNorm u) ^ 2 := by
      rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm]
    nlinarith [gradNorm_nonneg ψu.1, hMinusOneNorm_nonneg u]
  have hgv : gradNorm ψv.1 = hMinusOneNorm v := by
    have hsq : (gradNorm ψv.1) ^ 2 = (hMinusOneNorm v) ^ 2 := by
      rw [sq_hMinusOneNorm, hMinusOneInner_self_eq_sq_gradNorm]
    nlinarith [gradNorm_nonneg ψv.1, hMinusOneNorm_nonneg v]
  rw [hcell, ← hgu, ← hgv]
  exact abs_edgeInner_grad_le ψu.1 ψv.1

private lemma hMinusOneNorm_add_le {N : ℕ} [NeZero N] (u v : MeanZeroGrid N) :
    hMinusOneNorm (u + v) ≤ hMinusOneNorm u + hMinusOneNorm v := by
  have hsq : (hMinusOneNorm (u + v)) ^ 2 ≤ (hMinusOneNorm u + hMinusOneNorm v) ^ 2 := by
    rw [sq_hMinusOneNorm, hMinusOneInner_add_left, hMinusOneInner_add_right,
      hMinusOneInner_add_right, hMinusOneInner_comm v u, ← sq_hMinusOneNorm u,
      ← sq_hMinusOneNorm v]
    have hcs := (le_abs_self (hMinusOneInner u v)).trans (abs_hMinusOneInner_le u v)
    linarith
  nlinarith [hMinusOneNorm_nonneg (u + v), hMinusOneNorm_nonneg u, hMinusOneNorm_nonneg v]

private lemma toPeriodicL2_eq_of_eq {k₁ k₂ : ℕ} {u : TorusCk k₁} {v : TorusCk k₂}
    (huv : ∀ z, u z = v z) :
    TorusCk.toPeriodicL2 u = TorusCk.toPeriodicL2 v := by
  apply (UnitAddTorus.periodicL2ToVolCLE 2 zero_lt_one).injective
  apply Lp.ext
  filter_upwards [UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one (TorusCk.toPeriodicL2 u),
    TorusCk.toPeriodicL2_ae u,
    UnitAddTorus.coeFn_periodicL2ToVolCLE zero_lt_one (TorusCk.toPeriodicL2 v),
    TorusCk.toPeriodicL2_ae v] with z h1 h2 h3 h4
  rw [h1, h2, h3, h4, huv z]

private lemma gridSample_torus_sub {N k : ℕ} (u v : TorusCk k) :
    gridSample (N := N) ⇑(u - v) = gridSample u - gridSample (N := N) v := by
  ext p; simp

private lemma gridSample_torus_smul {N k : ℕ} (c : ℝ) (u : TorusCk k) :
    gridSample (N := N) ⇑(c • u) = c • gridSample (N := N) u := by
  ext p; simp

private lemma sum_range_integral_Ioo_le {f : ℝ → ℝ} (hf_nn : ∀ r, 0 ≤ f r)
    {T dt : ℝ} (hT : 0 < T) (hdt : 0 < dt) {k : ℕ} (hk : (k : ℝ) * dt ≤ T)
    (hf_int : IntegrableOn f (Ioo 0 T)) :
    ∑ m ∈ Finset.range k, ∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), f r ≤
      ∫ r in Ioo 0 T, f r := by
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable f volume a b :=
    fun ha hab hb ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hf_int.mono_set (Ioo_subset_Ioo ha hb))
  have hsum_eq : ∀ n : ℕ, (n : ℝ) * dt ≤ T →
      ∑ m ∈ Finset.range n, ∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), f r =
        ∫ r in (0 : ℝ)..((n : ℝ) * dt), f r := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm_le : (m : ℝ) * dt ≤ ((m + 1 : ℕ) : ℝ) * dt := by
        push_cast; linarith
      have hm_T : (m : ℝ) * dt ≤ T := hm_le.trans hn
      have hterm : ∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), f r =
          ∫ r in ((m : ℝ) * dt)..(((m + 1 : ℕ) : ℝ) * dt), f r := by
        rw [intervalIntegral.integral_of_le hm_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [Finset.sum_range_succ, ih hm_T, hterm, intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl (by positivity) hm_T) (hint_sub (by positivity) hm_le hn)]
  rw [hsum_eq k hk]
  have hT_eq : ∫ r in (0 : ℝ)..T, f r = ∫ r in Ioo 0 T, f r := by
    rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [← hT_eq]
  exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hk
    (Eventually.of_forall fun _ ↦ hf_nn _) (hint_sub le_rfl hT.le le_rfl)

private lemma toLower2_lt1 {w : TorusCk 4} (hw : ∀ z, -1 < w z ∧ w z < 1) :
    ∀ z, -1 < TorusCk.toLowerL (by omega : 2 ≤ 4) w z ∧
      TorusCk.toLowerL (by omega : 2 ≤ 4) w z < 1 := fun z ↦ by
  simpa only [TorusCk.toLowerL_apply] using hw z

private lemma toPeriodicL2_fhDeriv_lower {w : TorusCk 4} (hw : ∀ z, -1 < w z ∧ w z < 1) :
    TorusCk.toPeriodicL2 (floryHugginsDerivTorusCk w hw) =
      TorusCk.toPeriodicL2
        (floryHugginsDerivTorusCk (TorusCk.toLowerL (by omega : 2 ≤ 4) w) (toLower2_lt1 hw)) :=
  toPeriodicL2_eq_of_eq fun z ↦ by
    simp [floryHugginsDerivTorusCk_apply, TorusCk.toLowerL_apply]

private lemma step_residual_split {θ₀ ε dt : ℝ} {K m : ℕ}
    {Φ : ℝ → TorusCk 2} {Φ_t_cont : ℝ → TorusCk 0} {w₁ : TorusCk 4}
    (hw₁_lt1 : ∀ z, -1 < w₁ z ∧ w₁ z < 1)
    (hΦ_t_eq : Φ_t_cont (((m + 1 : ℕ) : ℝ) * dt) =
      TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w₁ hw₁_lt1))
    (hu_proj_lt1 : ∀ z, -1 < fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt)) z ∧
      fourierProj K 4 (Φ (((m + 1 : ℕ) : ℝ) * dt)) z < 1) :
    let N : ℕ := 2 * K + 1
    let t₀ : ℝ := (m : ℝ) * dt
    let t₁ : ℝ := ((m + 1 : ℕ) : ℝ) * dt
    let uPrev : GridFun N := gridSample (fourierProj K 4 (Φ t₀))
    let uNext : GridFun N := gridSample (fourierProj K 4 (Φ t₁))
    let w₁_2 : TorusCk 2 := TorusCk.toLowerL (by omega : 2 ≤ 4) w₁
    let fh₁_4 : TorusCk 4 := floryHugginsDerivTorusCk w₁ hw₁_lt1
    let fh₁_2 : TorusCk 2 := floryHugginsDerivTorusCk w₁_2 (toLower2_lt1 hw₁_lt1)
    let u_proj : TorusCk 4 := fourierProj K 4 (Φ t₁)
    let τ₁ : GridFun N := dt⁻¹ • (uNext - uPrev) - gridSample (fourierProj K 0 (Φ_t_cont t₁))
    let τ₂ : GridFun N := gridSample (fourierProj K 0 (TorusCk.laplacianL fh₁_2)) -
      discreteLaplacian (gridSample (fourierProj K 4 fh₁_2))
    let τ₃ : GridFun N :=
      discreteLaplacian (gridSample (fourierProj K 4 fh₁_4) - gridSample fh₁_4)
    let τ₄ : GridFun N := discreteLaplacian (gridSample fh₁_4 -
      gridSample (floryHugginsDerivTorusCk u_proj hu_proj_lt1))
    let τ₅ : GridFun N := (-θ₀) • discreteLaplacian (uNext - uPrev)
    let τ₆ : GridFun N :=
      θ₀ • (discreteLaplacian uNext - gridSample (fourierProj K 0 (TorusCk.laplacianL w₁_2)))
    let τ₇ : GridFun N := ε ^ 2 • (discreteLaplacian (discreteLaplacian uNext) -
      gridSample (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w₁))))
    schemeTruncationResidual θ₀ ε dt K Φ m = τ₁ + (τ₂ + τ₃ + τ₄ + τ₅ + τ₆ + τ₇) := by
  intro N t₀ t₁ uPrev uNext w₁_2 fh₁_4 fh₁_2 u_proj τ₁ τ₂ τ₃ τ₄ τ₅ τ₆ τ₇
  have hfh_L2 : TorusCk.toPeriodicL2 fh₁_4 = TorusCk.toPeriodicL2 fh₁_2 :=
    toPeriodicL2_fhDeriv_lower hw₁_lt1
  have hpde_proj : gridSample (N := N) (fourierProj K 0 (Φ_t_cont t₁)) =
      gridSample (fourierProj K 0 (TorusCk.laplacianL fh₁_2)) -
        θ₀ • gridSample (fourierProj K 0 (TorusCk.laplacianL w₁_2)) -
        ε ^ 2 • gridSample (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w₁))) := by
    have hchem : continuousChemPotentialCk (k := 2) θ₀ ε w₁ hw₁_lt1 =
        fh₁_2 - θ₀ • w₁_2 - ε ^ 2 • TorusCk.laplacianL w₁ := by
      apply TorusCk.ext; intro z
      simp [continuousChemPotentialCk_apply, fh₁_2, w₁_2, floryHugginsDerivTorusCk_apply,
        TorusCk.coe_sub, TorusCk.coe_smul, TorusCk.toLowerL_apply]
    rw [hΦ_t_eq, hchem, map_sub, map_sub, map_smul, map_smul,
      fourierProj_sub, fourierProj_sub, fourierProj_smul, fourierProj_smul,
      gridSample_torus_sub, gridSample_torus_sub, gridSample_torus_smul, gridSample_torus_smul]
  have hfh_sam1 : gridSample (N := N) (fourierProj K 4 fh₁_2) =
      gridSample (N := N) (fourierProj K 4 fh₁_4) := by
    rw [fourierProj_eq, fourierProj_eq, hfh_L2]
  have hfh_sam2 : gridSample (N := N) (floryHugginsDerivTorusCk u_proj hu_proj_lt1) =
      fun p ↦ floryHugginsDeriv (uNext p) := by
    ext p; simp [uNext, u_proj]
  have hchem_lap : discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) =
      discreteLaplacian (fun p ↦ floryHugginsDeriv (uNext p)) -
        θ₀ • discreteLaplacian uPrev -
        ε ^ 2 • discreteLaplacian (discreteLaplacian uNext) := by
    ext p
    simp only [discreteLaplacian_apply, chemicalPotential_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  ext p
  have hres : schemeTruncationResidual θ₀ ε dt K Φ m p =
      dt⁻¹ * (uNext p - uPrev p) - discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) p := by
    rw [schemeTruncationResidual_apply]
    change (uNext p - uPrev p) / dt -
      discreteLaplacian (chemicalPotential θ₀ ε uPrev uNext) p = _
    rw [div_eq_inv_mul]
  have hτ₃_pt : τ₃ p = discreteLaplacian (gridSample (N := N) (fourierProj K 4 fh₁_2)) p -
      discreteLaplacian (gridSample (N := N) fh₁_4) p := by
    dsimp only [τ₃]; rw [discreteLaplacian_sub, hfh_sam1, Pi.sub_apply]
  have hτ₄_pt : τ₄ p = discreteLaplacian (gridSample (N := N) fh₁_4) p -
      discreteLaplacian (fun q ↦ floryHugginsDeriv (uNext q)) p := by
    dsimp only [τ₄]; rw [discreteLaplacian_sub, hfh_sam2, Pi.sub_apply]
  have hτ₅_pt : τ₅ p = (-θ₀) * (discreteLaplacian uNext p - discreteLaplacian uPrev p) := by
    dsimp only [τ₅]; rw [Pi.smul_apply, smul_eq_mul, discreteLaplacian_sub, Pi.sub_apply]
  rw [hres, hchem_lap]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hτ₃_pt, hτ₄_pt, hτ₅_pt]
  dsimp only [τ₁, τ₂, τ₆, τ₇]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hp := congrFun hpde_proj p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp
  linarith

private lemma step_tau1_sq_le {θ₀ ε T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Φ Φ_t : ℝ → TorusCk 2} {Φ_t_cont Φ_tt : ℝ → TorusCk 0}
    (hR : InRegularityClass T Φ) (hΦ_cont : ContinuousOn Φ (Icc 0 T))
    (hsep : HasStrictSeparation T ε₀ Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t)
    (hcont_t : ContinuousOn Φ_t_cont (Icc 0 T))
    (hae_low : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
      Φ_t_cont)
    (hd2_low : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1)
    (hint2 : IntegrableOn (fun t ↦ ‖Φ_tt t‖ ^ 2) (Ioo 0 T))
    {K : ℕ} {dt : ℝ} (hdt : 0 < dt) {m : ℕ} (ht₀_nn : 0 ≤ (m : ℝ) * dt)
    (ht₁_T : ((m + 1 : ℕ) : ℝ) * dt ≤ T)
    {w₁ : TorusCk 4} (hw₁_lt1 : ∀ z, -1 < w₁ z ∧ w₁ z < 1)
    (hΦ_t_eq : Φ_t_cont (((m + 1 : ℕ) : ℝ) * dt) =
      TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w₁ hw₁_lt1)) :
    let N : ℕ := 2 * K + 1
    let t₀ : ℝ := (m : ℝ) * dt
    let t₁ : ℝ := ((m + 1 : ℕ) : ℝ) * dt
    let uPrev : GridFun N := gridSample (fourierProj K 4 (Φ t₀))
    let uNext : GridFun N := gridSample (fourierProj K 4 (Φ t₁))
    let τ₁ : GridFun N := dt⁻¹ • (uNext - uPrev) - gridSample (fourierProj K 0 (Φ_t_cont t₁))
    ∃ hm₁ : gridMean τ₁ = 0,
      (hMinusOneNorm ⟨τ₁, (mem_meanZeroGrid_iff _).mpr hm₁⟩) ^ 2 ≤
        (1 / 16 : ℝ) * dt * ∫ r in Ioo t₀ t₁, ‖Φ_tt r‖ ^ 2 := by
  intro N t₀ t₁ uPrev uNext τ₁
  have ht₀₁ : t₀ ≤ t₁ := by dsimp [t₀, t₁]; push_cast; linarith
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀_nn, ht₀₁.trans ht₁_T⟩
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₀_nn.trans ht₀₁, ht₁_T⟩
  have hdt_sub : t₁ - t₀ = dt := by dsimp [t₀, t₁]; push_cast; ring
  have hm_diff_u : gridMean (uNext - uPrev) = 0 := by
    have h0 := (fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K 4 ht₀_mem).2
    have h1 := (fourierProj_gridMean_eq_init hT hε₀ hR hsep hd hpde K 4 ht₁_mem).2
    rw [gridMean_sub, h1, h0, sub_self]
  have hm_tcont : gridMean (gridSample (N := N) (fourierProj K 0 (Φ_t_cont t₁))) = 0 := by
    rw [gridMean_gridSample_fourierProj, hΦ_t_eq]
    let μ := continuousChemPotentialCk (k := 2) θ₀ ε w₁ hw₁_lt1
    have heq : (fun z ↦ TorusCk.laplacianL μ z) =
        fun z ↦ TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 μ) z +
          TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 μ) z := by
      ext z; exact TorusCk.laplacianL_apply μ z
    have hi0 : Integrable (TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 μ))
        (volume : Measure (UnitAddTorus (Fin 2))) :=
      Continuous.integrable_of_hasCompactSupport
        (TorusCk.partialDerivL 0 (TorusCk.partialDerivL 0 μ)).continuous (.of_compactSpace _)
    have hi1 : Integrable (TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 μ))
        (volume : Measure (UnitAddTorus (Fin 2))) :=
      Continuous.integrable_of_hasCompactSupport
        (TorusCk.partialDerivL 1 (TorusCk.partialDerivL 1 μ)).continuous (.of_compactSpace _)
    rw [heq, integral_add hi0 hi1, TorusCk.integral_partialDerivL_eq_zero,
      TorusCk.integral_partialDerivL_eq_zero, add_zero]
  have hm₁ : gridMean τ₁ = 0 := by
    dsimp only [τ₁]
    rw [gridMean_sub, gridMean_smul, hm_diff_u, mul_zero, hm_tcont, sub_zero]
  refine ⟨hm₁, ?_⟩
  let errT : TorusCk 0 :=
    TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t₁ - Φ t₀) - dt • Φ_t_cont t₁
  have herr_eq : τ₁ = dt⁻¹ • gridSample (N := N) (fourierProj K 0 errT) := by
    have hproj_err : gridSample (N := N) (fourierProj K 0 errT) =
        (uNext - uPrev) - dt • gridSample (N := N) (fourierProj K 0 (Φ_t_cont t₁)) := by
      dsimp only [errT]
      rw [fourierProj_sub, fourierProj_smul, gridSample_torus_sub, gridSample_torus_smul]
      congr 1
      rw [fourierProj_eq, TorusCk.toPeriodicL2_toLowerL, map_sub, map_sub (fourierProjOfL2 K 0),
        ← fourierProj_eq, ← fourierProj_eq, gridSample_torus_sub,
        gridSample_fourierProj_congr_deg K 0 4 (Φ t₁),
        gridSample_fourierProj_congr_deg K 0 4 (Φ t₀)]
    ext p
    dsimp only [τ₁]
    rw [Pi.smul_apply, hproj_err]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdt.ne']
  have hl2_err : l2Norm τ₁ ≤ dt⁻¹ * ‖errT‖ := by
    rw [herr_eq]
    have hsm : l2Norm (dt⁻¹ • gridSample (N := N) (fourierProj K 0 errT)) =
        |dt⁻¹| * l2Norm (gridSample (N := N) (fourierProj K 0 errT)) := by
      have hl_sq : (l2Norm (dt⁻¹ • gridSample (N := N) (fourierProj K 0 errT))) ^ 2 =
          (|dt⁻¹| * l2Norm (gridSample (N := N) (fourierProj K 0 errT))) ^ 2 := by
        rw [sq_l2Norm, cellInner_smul_left, cellInner_smul_right, mul_pow, sq_abs, sq_l2Norm]
        ring
      nlinarith [l2Norm_nonneg (dt⁻¹ • gridSample (N := N) (fourierProj K 0 errT)),
        mul_nonneg (abs_nonneg dt⁻¹)
          (l2Norm_nonneg (gridSample (N := N) (fourierProj K 0 errT)))]
    rw [hsm, abs_of_pos (inv_pos.mpr hdt)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hdt.le)
    rw [fourierProj_eq]
    exact (l2Norm_gridSample_fourierProjOfL2_le K 0 _).trans (TorusCk.norm_toPeriodicL2_le errT)
  have hh1_err : hMinusOneNorm ⟨τ₁, (mem_meanZeroGrid_iff _).mpr hm₁⟩ ≤
      (1 / 4 : ℝ) * (dt⁻¹ * ‖errT‖) :=
    (hMinusOneNorm_le_l2Norm _).trans (mul_le_mul_of_nonneg_left hl2_err (by norm_num))
  have htay := taylor_time_remainder hT hΦ_cont hd hcont_t hae_low hd2_low hint2
    ht₀_nn ht₀₁ ht₁_T
  rw [hdt_sub] at htay
  have hsq1 : (hMinusOneNorm ⟨τ₁, (mem_meanZeroGrid_iff _).mpr hm₁⟩) ^ 2 ≤
      ((1 / 4 : ℝ) * (dt⁻¹ * ‖errT‖)) ^ 2 :=
    pow_le_pow_left₀ (hMinusOneNorm_nonneg _) hh1_err 2
  have hsq2 : ((1 / 4 : ℝ) * (dt⁻¹ * ‖errT‖)) ^ 2 = (1 / 16 : ℝ) * (dt⁻¹) ^ 2 * ‖errT‖ ^ 2 := by
    ring
  rw [hsq2] at hsq1
  calc (hMinusOneNorm ⟨τ₁, (mem_meanZeroGrid_iff _).mpr hm₁⟩) ^ 2
      ≤ (1 / 16 : ℝ) * (dt⁻¹) ^ 2 * ‖errT‖ ^ 2 := hsq1
    _ ≤ (1 / 16 : ℝ) * (dt⁻¹) ^ 2 * (dt ^ 3 * ∫ r in Ioo t₀ t₁, ‖Φ_tt r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htay (by positivity)
    _ = (1 / 16 : ℝ) * dt * ∫ r in Ioo t₀ t₁, ‖Φ_tt r‖ ^ 2 := by
        field_simp [hdt.ne']

private lemma step_tau234_bd {ε₀ B₆ C_fh4 : ℝ} (hε₀ : 0 < ε₀) (hB₆ : 0 ≤ B₆) (hC_fh4 : 0 ≤ C_fh4)
    (hfh4_bd : ∀ (u : TorusCk 4) (hu : ∀ z, -1 < u z ∧ u z < 1),
      (∀ z, ε₀ ≤ 1 + u z ∧ ε₀ ≤ 1 - u z) →
      ‖u‖ ≤ ‖periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)‖ * B₆ →
      ‖floryHugginsDerivTorusCk u hu‖ ≤ C_fh4)
    (K : ℕ) {Φ_t1 : TorusCk 2} {Φ₆ : UnitAddTorus.PeriodicSobolev 2 1 6}
    (hΦ6_val : Φ₆.val = TorusCk.toPeriodicL2 Φ_t1) (hΦ6_bd : ‖Φ₆‖ ≤ B₆)
    {w₁ : TorusCk 4} (hw₁_eq : ∀ z, w₁ z = Φ_t1 z)
    (hw₁_bd : ‖w₁‖ ≤ ‖periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)‖ * B₆)
    (hw₁_lt1 : ∀ z, -1 < w₁ z ∧ w₁ z < 1) (hw₁_sep : ∀ z, ε₀ ≤ 1 + w₁ z ∧ ε₀ ≤ 1 - w₁ z)
    (hu_proj_sep : ∀ z, (3 / 4 : ℝ) * ε₀ ≤ 1 + fourierProj K 4 Φ_t1 z ∧
      (3 / 4 : ℝ) * ε₀ ≤ 1 - fourierProj K 4 Φ_t1 z)
    (hu_proj_lt1 : ∀ z, -1 < fourierProj K 4 Φ_t1 z ∧ fourierProj K 4 Φ_t1 z < 1) :
    let N : ℕ := 2 * K + 1
    let h : ℝ := meshSize N
    let ε₁ : ℝ := (3 / 4 : ℝ) * ε₀
    let R₄ : ℝ := ‖periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)‖ * B₆
    let C_emb0 : ℝ := ‖periodicSobolevToTorusCk (k := 0) (m := 2) (by omega)‖
    let C_2h : ℝ := (Real.pi / 24) * (TorusCk.sobolevCkNormConst 4 * C_fh4)
    let C_3h : ℝ := Real.sqrt 2 * (36 * (TorusCk.sobolevCkNormConst 4 * C_fh4))
    let C_4h : ℝ := Real.sqrt 2 * ((6 * R₄ / ε₁ ^ 2) * (C_emb0 * B₆) +
      (2 / ε₁) * (36 * (TorusCk.sobolevCkNormConst 4 * R₄)))
    let w₁_2 : TorusCk 2 := TorusCk.toLowerL (by omega : 2 ≤ 4) w₁
    let fh₁_4 : TorusCk 4 := floryHugginsDerivTorusCk w₁ hw₁_lt1
    let fh₁_2 : TorusCk 2 := floryHugginsDerivTorusCk w₁_2 (toLower2_lt1 hw₁_lt1)
    let u_proj : TorusCk 4 := fourierProj K 4 Φ_t1
    let τ₂ : GridFun N := gridSample (fourierProj K 0 (TorusCk.laplacianL fh₁_2)) -
      discreteLaplacian (gridSample (fourierProj K 4 fh₁_2))
    let τ₃ : GridFun N :=
      discreteLaplacian (gridSample (fourierProj K 4 fh₁_4) - gridSample fh₁_4)
    let τ₄ : GridFun N := discreteLaplacian (gridSample fh₁_4 -
      gridSample (floryHugginsDerivTorusCk u_proj hu_proj_lt1))
    (∃ hm₂ : gridMean τ₂ = 0,
      hMinusOneNorm ⟨τ₂, (mem_meanZeroGrid_iff _).mpr hm₂⟩ ≤ C_2h * h ^ 2) ∧
    (∃ hm₃ : gridMean τ₃ = 0,
      hMinusOneNorm ⟨τ₃, (mem_meanZeroGrid_iff _).mpr hm₃⟩ ≤ C_3h * h ^ 2) ∧
    (∃ hm₄ : gridMean τ₄ = 0,
      hMinusOneNorm ⟨τ₄, (mem_meanZeroGrid_iff _).mpr hm₄⟩ ≤ C_4h * h ^ 2) := by
  intro N h ε₁ R₄ C_emb0 C_2h C_3h C_4h w₁_2 fh₁_4 fh₁_2 u_proj τ₂ τ₃ τ₄
  have hh_pos : 0 < h := meshSize_pos N
  have hh_le_one : h ≤ 1 := by
    rw [show h = meshSize N from rfl, meshSize_eq]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁_le : ε₁ ≤ ε₀ := by dsimp [ε₁]; linarith
  have hR₄_nn : 0 ≤ R₄ := mul_nonneg (norm_nonneg _) hB₆
  have hsobo_nn : 0 ≤ TorusCk.sobolevCkNormConst 4 := (TorusCk.sobolevCkNormConst_pos 4).le
  have hw₁_sep1 : ∀ z, ε₁ ≤ 1 + w₁ z ∧ ε₁ ≤ 1 - w₁ z := fun z ↦
    ⟨hε₁_le.trans (hw₁_sep z).1, hε₁_le.trans (hw₁_sep z).2⟩
  have hw₁_L2 : TorusCk.toPeriodicL2 w₁ = TorusCk.toPeriodicL2 Φ_t1 :=
    toPeriodicL2_eq_of_eq hw₁_eq
  have hfh_L2 : TorusCk.toPeriodicL2 fh₁_4 = TorusCk.toPeriodicL2 fh₁_2 :=
    toPeriodicL2_fhDeriv_lower hw₁_lt1
  have hu_proj_w1 : u_proj = fourierProj K 4 w₁ := by
    dsimp [u_proj]; rw [fourierProj_eq, fourierProj_eq, hw₁_L2]
  have hfh4_norm : ‖fh₁_4‖ ≤ C_fh4 := hfh4_bd w₁ hw₁_lt1 hw₁_sep hw₁_bd
  let fh₁_3S : UnitAddTorus.PeriodicSobolev 2 1 3 :=
    UnitAddTorus.PeriodicSobolev.toLower (by omega : 3 ≤ 4) (TorusCk.toPeriodicSobolev fh₁_4)
  have hfh_3S_val : fh₁_3S.val = TorusCk.toPeriodicL2 fh₁_2 := by
    dsimp only [fh₁_3S]
    rw [UnitAddTorus.PeriodicSobolev.val_toLower, TorusCk.toPeriodicSobolev_val, hfh_L2]
  have hfh_3S_bd : ‖fh₁_3S‖ ≤ TorusCk.sobolevCkNormConst 4 * C_fh4 :=
    (UnitAddTorus.PeriodicSobolev.norm_toLower_le _ _).trans
      ((TorusCk.norm_toPeriodicSobolev_le fh₁_4).trans
        (mul_le_mul_of_nonneg_left hfh4_norm hsobo_nn))
  obtain ⟨hm₂, hτ₂_raw⟩ := hMinusOneNorm_laplacian_proj_sub_le K fh₁_2 fh₁_3S hfh_3S_val
  have hτ₂_bd : hMinusOneNorm ⟨τ₂, (mem_meanZeroGrid_iff _).mpr hm₂⟩ ≤ C_2h * h ^ 2 := by
    calc hMinusOneNorm ⟨τ₂, (mem_meanZeroGrid_iff _).mpr hm₂⟩
        ≤ (Real.pi / 24) * h ^ 2 * ‖fh₁_3S‖ := hτ₂_raw
      _ ≤ (Real.pi / 24) * h ^ 2 * (TorusCk.sobolevCkNormConst 4 * C_fh4) := by gcongr
      _ = C_2h * h ^ 2 := by dsimp [C_2h]; ring
  have hm₃ : gridMean τ₃ = 0 := gridMean_discreteLaplacian _
  have hτ₃_bd : hMinusOneNorm ⟨τ₃, (mem_meanZeroGrid_iff _).mpr hm₃⟩ ≤ C_3h * h ^ 2 := by
    have heq_sam : gridSample (N := N) (fourierProj K 4 fh₁_4) - gridSample (N := N) fh₁_4 =
        gridSample (N := N) ⇑(fourierProj K 4 fh₁_4 - fh₁_4) :=
      (gridSample_torus_sub _ _).symm
    have hsub3 : (⟨τ₃, (mem_meanZeroGrid_iff _).mpr hm₃⟩ : MeanZeroGrid N) =
        ⟨discreteLaplacian (gridSample (N := N) ⇑(fourierProj K 4 fh₁_4 - fh₁_4)),
          (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian _)⟩ := by
      apply Subtype.ext; dsimp only [τ₃]; exact congrArg discreteLaplacian heq_sam
    rw [hsub3, hMinusOneNorm_discreteLaplacian]
    have hpd3 : ∀ i z, |TorusCk.partialDerivL i (fourierProj K 4 fh₁_4 - fh₁_4) z| ≤
        36 * (TorusCk.sobolevCkNormConst 4 * C_fh4) * h ^ 2 := fun i z ↦ by
      have hneg : TorusCk.partialDerivL i (fourierProj K 4 fh₁_4 - fh₁_4) z =
          -TorusCk.partialDerivL i (fh₁_4 - fourierProj K 4 fh₁_4) z := by
        rw [map_sub, map_sub, TorusCk.coe_sub, TorusCk.coe_sub]; ring
      rw [hneg, abs_neg]
      have htail := partialDerivL_sub_fourierProj_le K fh₁_4 i z
      have hsobo : ‖TorusCk.toPeriodicSobolev fh₁_4‖ ≤ TorusCk.sobolevCkNormConst 4 * C_fh4 :=
        (TorusCk.norm_toPeriodicSobolev_le fh₁_4).trans
          (mul_le_mul_of_nonneg_left hfh4_norm hsobo_nn)
      calc |TorusCk.partialDerivL i (fh₁_4 - fourierProj K 4 fh₁_4) z|
          ≤ 36 * h ^ 2 * ‖TorusCk.toPeriodicSobolev fh₁_4‖ := htail
        _ ≤ 36 * h ^ 2 * (TorusCk.sobolevCkNormConst 4 * C_fh4) := by gcongr
        _ = 36 * (TorusCk.sobolevCkNormConst 4 * C_fh4) * h ^ 2 := by ring
    have hM3_nn : 0 ≤ 36 * (TorusCk.sobolevCkNormConst 4 * C_fh4) * h ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hsobo_nn hC_fh4)) (sq_nonneg h)
    have hgrad3 := gradNorm_gridSample_le_of_partialDerivL_le (N := N)
      (fourierProj K 4 fh₁_4 - fh₁_4) hM3_nn hpd3
    exact hgrad3.trans_eq (by dsimp [C_3h]; ring)
  have hm₄ : gridMean τ₄ = 0 := gridMean_discreteLaplacian _
  have hτ₄_bd : hMinusOneNorm ⟨τ₄, (mem_meanZeroGrid_iff _).mpr hm₄⟩ ≤ C_4h * h ^ 2 := by
    have heq_sam : gridSample (N := N) fh₁_4 -
          gridSample (N := N) (floryHugginsDerivTorusCk u_proj hu_proj_lt1) =
        gridSample (N := N) ⇑(floryHugginsDerivTorusCk w₁ hw₁_lt1 -
          floryHugginsDerivTorusCk u_proj hu_proj_lt1) :=
      (gridSample_torus_sub (floryHugginsDerivTorusCk w₁ hw₁_lt1) _).symm
    have hsub4 : (⟨τ₄, (mem_meanZeroGrid_iff _).mpr hm₄⟩ : MeanZeroGrid N) =
        ⟨discreteLaplacian (gridSample (N := N) ⇑(floryHugginsDerivTorusCk w₁ hw₁_lt1 -
          floryHugginsDerivTorusCk u_proj hu_proj_lt1)),
          (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian _)⟩ := by
      apply Subtype.ext; dsimp only [τ₄]; exact congrArg discreteLaplacian heq_sam
    rw [hsub4, hMinusOneNorm_discreteLaplacian]
    have hδ₀ : ∀ z, |w₁ z - u_proj z| ≤ (C_emb0 * B₆) * h ^ 2 := fun z ↦ by
      let ref : TorusCk 0 := periodicSobolevToTorusCk (k := 0) (m := 2) (by omega)
        (UnitAddTorus.PeriodicSobolev.toLower (by omega : 2 ≤ 6) Φ₆)
      have href : ref z = w₁ z := by
        dsimp [ref]
        rw [eq_periodicSobolevToTorusCk_of_val _ _ Φ_t1
          (by rw [UnitAddTorus.PeriodicSobolev.val_toLower, hΦ6_val]) z, hw₁_eq z]
      have hu0 : u_proj z = fourierProj K 0 Φ_t1 z := by
        have h1 := congrFun (congrArg DFunLike.coe
          (toLowerL_fourierProjOfL2 K (by omega : 0 ≤ 4) (TorusCk.toPeriodicL2 Φ_t1))) z
        rw [TorusCk.toLowerL_apply] at h1
        simpa only [u_proj, fourierProj_apply] using h1
      have hproj := norm_fourierProjOfL2_sub_periodicSobolevToTorusCk_le K (k := 0) (l := 6)
        (by omega) Φ₆
      have h1 := (fourierProjOfL2 K 0 Φ₆.val - ref).norm_apply_le z
      have hh4_le : h ^ 4 ≤ h ^ 2 := by
        have hh_sq : h ^ 2 ≤ 1 := by nlinarith [hh_pos.le, hh_le_one]
        calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
          _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hh_sq (sq_nonneg h)
          _ = h ^ 2 := one_mul _
      calc |w₁ z - u_proj z|
          = |u_proj z - w₁ z| := abs_sub_comm _ _
        _ = |(fourierProjOfL2 K 0 Φ₆.val - ref) z| := by
            rw [TorusCk.coe_sub, hu0, ← href, fourierProj_eq, hΦ6_val]
        _ ≤ ‖fourierProjOfL2 K 0 Φ₆.val - ref‖ := h1
        _ ≤ C_emb0 * (h ^ (6 - (0 + 2)) * ‖Φ₆‖) := hproj
        _ ≤ C_emb0 * (h ^ 2 * B₆) := by
            have h6 : 6 - (0 + 2) = 4 := rfl
            rw [h6]
            gcongr
        _ = (C_emb0 * B₆) * h ^ 2 := by ring
    have hδ₁ : ∀ i z, |TorusCk.partialDerivL i (w₁ - u_proj) z| ≤
        (36 * (TorusCk.sobolevCkNormConst 4 * R₄)) * h ^ 2 := fun i z ↦ by
      rw [hu_proj_w1]
      have htail := partialDerivL_sub_fourierProj_le K w₁ i z
      have hsobo : ‖TorusCk.toPeriodicSobolev w₁‖ ≤ TorusCk.sobolevCkNormConst 4 * R₄ :=
        (TorusCk.norm_toPeriodicSobolev_le w₁).trans (mul_le_mul_of_nonneg_left hw₁_bd hsobo_nn)
      calc |TorusCk.partialDerivL i (w₁ - fourierProj K 4 w₁) z|
          ≤ 36 * h ^ 2 * ‖TorusCk.toPeriodicSobolev w₁‖ := htail
        _ ≤ 36 * h ^ 2 * (TorusCk.sobolevCkNormConst 4 * R₄) := by gcongr
        _ = (36 * (TorusCk.sobolevCkNormConst 4 * R₄)) * h ^ 2 := by ring
    have hpd4 : ∀ i z, |TorusCk.partialDerivL i (floryHugginsDerivTorusCk w₁ hw₁_lt1 -
          floryHugginsDerivTorusCk u_proj hu_proj_lt1) z| ≤
        ((6 * R₄ / ε₁ ^ 2) * (C_emb0 * B₆) +
          (2 / ε₁) * (36 * (TorusCk.sobolevCkNormConst 4 * R₄))) * h ^ 2 := fun i z ↦ by
      have h1 := abs_partialDerivL_floryHugginsDerivTorusCk_sub_le (k := 3) hε₁
        hw₁_lt1 hu_proj_lt1 hw₁_sep1 hu_proj_sep hw₁_bd hδ₀ hδ₁ i z
      exact h1.trans_eq (by ring)
    have hM4_nn : 0 ≤ ((6 * R₄ / ε₁ ^ 2) * (C_emb0 * B₆) +
        (2 / ε₁) * (36 * (TorusCk.sobolevCkNormConst 4 * R₄))) * h ^ 2 := by
      refine mul_nonneg (add_nonneg ?_ ?_) (sq_nonneg h)
      · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hR₄_nn) (sq_nonneg _))
          (mul_nonneg (norm_nonneg _) hB₆)
      · exact mul_nonneg (div_nonneg zero_le_two hε₁.le)
          (mul_nonneg (by norm_num) (mul_nonneg hsobo_nn hR₄_nn))
    have hgrad4 := gradNorm_gridSample_le_of_partialDerivL_le (N := N)
      (floryHugginsDerivTorusCk w₁ hw₁_lt1 - floryHugginsDerivTorusCk u_proj hu_proj_lt1)
      hM4_nn hpd4
    exact hgrad4.trans_eq (by dsimp [C_4h]; ring)
  exact ⟨⟨hm₂, hτ₂_bd⟩, ⟨hm₃, hτ₃_bd⟩, ⟨hm₄, hτ₄_bd⟩⟩

private lemma step_tau567_bd {θ₀ ε T : ℝ} {Φ : ℝ → TorusCk 2}
    {B₆ C_t1 C_t2 C₆ : ℝ}
    (htemp_bd : ∀ (K d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      have diff := gridSample (N := 2 * K + 1) (fourierProj K d (Φ t)) -
        gridSample (N := 2 * K + 1) (fourierProj K d (Φ s));
      ∃ hmean : gridMean diff = 0,
        hMinusOneNorm ⟨diff, (mem_meanZeroGrid_iff _).mpr hmean⟩ ≤ C_t1 * (t - s) ∧
        l2Norm diff ≤ C_t2 * (t - s) ∧ gradNorm diff ≤ C₆ * (t - s))
    (K : ℕ) {dt : ℝ} (hdt : 0 < dt) {m : ℕ} (ht₀_nn : 0 ≤ (m : ℝ) * dt)
    (ht₁_T : ((m + 1 : ℕ) : ℝ) * dt ≤ T)
    {Φ₆ : UnitAddTorus.PeriodicSobolev 2 1 6}
    (hΦ6_val : Φ₆.val = TorusCk.toPeriodicL2 (Φ (((m + 1 : ℕ) : ℝ) * dt)))
    (hΦ6_bd : ‖Φ₆‖ ≤ B₆) {w₁ : TorusCk 4}
    (hw₁_L2 : TorusCk.toPeriodicL2 w₁ = TorusCk.toPeriodicL2 (Φ (((m + 1 : ℕ) : ℝ) * dt))) :
    let N : ℕ := 2 * K + 1
    let h : ℝ := meshSize N
    let t₀ : ℝ := (m : ℝ) * dt
    let t₁ : ℝ := ((m + 1 : ℕ) : ℝ) * dt
    let uPrev : GridFun N := gridSample (fourierProj K 4 (Φ t₀))
    let uNext : GridFun N := gridSample (fourierProj K 4 (Φ t₁))
    let w₁_2 : TorusCk 2 := TorusCk.toLowerL (by omega : 2 ≤ 4) w₁
    let C_5t : ℝ := |θ₀| * C₆
    let C_6h : ℝ := |θ₀| * ((Real.pi / 24) * B₆)
    let C_7h : ℝ := ε ^ 2 * ((Real.pi / 12) * B₆)
    let τ₅ : GridFun N := (-θ₀) • discreteLaplacian (uNext - uPrev)
    let τ₆ : GridFun N :=
      θ₀ • (discreteLaplacian uNext - gridSample (fourierProj K 0 (TorusCk.laplacianL w₁_2)))
    let τ₇ : GridFun N := ε ^ 2 • (discreteLaplacian (discreteLaplacian uNext) -
      gridSample (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w₁))))
    (∃ hm₅ : gridMean τ₅ = 0, hMinusOneNorm ⟨τ₅, (mem_meanZeroGrid_iff _).mpr hm₅⟩ ≤ C_5t * dt) ∧
    (∃ hm₆ : gridMean τ₆ = 0,
      hMinusOneNorm ⟨τ₆, (mem_meanZeroGrid_iff _).mpr hm₆⟩ ≤ C_6h * h ^ 2) ∧
    (∃ hm₇ : gridMean τ₇ = 0,
      hMinusOneNorm ⟨τ₇, (mem_meanZeroGrid_iff _).mpr hm₇⟩ ≤ C_7h * h ^ 2) := by
  intro N h t₀ t₁ uPrev uNext w₁_2 C_5t C_6h C_7h τ₅ τ₆ τ₇
  have ht₀₁ : t₀ ≤ t₁ := by dsimp [t₀, t₁]; push_cast; linarith
  have hdt_sub : t₁ - t₀ = dt := by dsimp [t₀, t₁]; push_cast; ring
  have hw₁_2_L2 : TorusCk.toPeriodicL2 w₁_2 = TorusCk.toPeriodicL2 w₁ :=
    TorusCk.toPeriodicL2_toLowerL _ _
  have huNext_eq_w1 : uNext = gridSample (fourierProj K 4 w₁) := by
    dsimp [uNext]; rw [fourierProj_eq, fourierProj_eq, hw₁_L2]
  have hm₅ : gridMean τ₅ = 0 := by
    dsimp only [τ₅]; rw [gridMean_smul, gridMean_discreteLaplacian, mul_zero]
  have hτ₅_bd : hMinusOneNorm ⟨τ₅, (mem_meanZeroGrid_iff _).mpr hm₅⟩ ≤ C_5t * dt := by
    let r5 : MeanZeroGrid N := ⟨discreteLaplacian (uNext - uPrev),
      (mem_meanZeroGrid_iff _).mpr (gridMean_discreteLaplacian _)⟩
    have heq5 : (⟨τ₅, (mem_meanZeroGrid_iff _).mpr hm₅⟩ : MeanZeroGrid N) = (-θ₀) • r5 := by
      ext p; rfl
    rw [heq5, hMinusOneNorm_smul, abs_neg, hMinusOneNorm_discreteLaplacian]
    have hgrad_diff := (htemp_bd K 4 ht₀_nn ht₀₁ ht₁_T).2.2.2
    rw [hdt_sub] at hgrad_diff
    change |θ₀| * gradNorm (gridSample (N := N) (fourierProj K 4 (Φ t₁)) -
      gridSample (N := N) (fourierProj K 4 (Φ t₀))) ≤ C_5t * dt
    exact (mul_le_mul_of_nonneg_left hgrad_diff (abs_nonneg θ₀)).trans_eq (by dsimp [C_5t]; ring)
  let w₁_3 : UnitAddTorus.PeriodicSobolev 2 1 3 :=
    UnitAddTorus.PeriodicSobolev.toLower (by omega : 3 ≤ 6) Φ₆
  have hw₁_3_val : w₁_3.val = TorusCk.toPeriodicL2 w₁_2 := by
    dsimp only [w₁_3]
    rw [UnitAddTorus.PeriodicSobolev.val_toLower, hΦ6_val, hw₁_2_L2, hw₁_L2]
  obtain ⟨hm_r6, hτ₆_raw⟩ := hMinusOneNorm_laplacian_proj_sub_le K w₁_2 w₁_3 hw₁_3_val
  have hr6_eq : (gridSample (N := N) (fourierProj K 0 (TorusCk.laplacianL w₁_2)) -
        discreteLaplacian (gridSample (N := N) (fourierProj K 4 w₁_2))) =
      -(discreteLaplacian uNext -
        gridSample (N := N) (fourierProj K 0 (TorusCk.laplacianL w₁_2))) := by
    have hu2 : gridSample (N := N) (fourierProj K 4 w₁_2) = uNext := by
      rw [huNext_eq_w1, fourierProj_eq, fourierProj_eq, hw₁_2_L2]
    rw [hu2]
    ext p; simp
  have hm₆ : gridMean τ₆ = 0 := by
    dsimp only [τ₆]; rw [gridMean_smul, gridMean_sub, gridMean_discreteLaplacian, zero_sub]
    have hmean_neg : -gridMean (gridSample (N := N) (fourierProj K 0 (TorusCk.laplacianL w₁_2))) =
        0 := by
      have h2 := hm_r6
      rw [gridMean_sub, gridMean_discreteLaplacian, sub_zero] at h2
      linarith
    rw [hmean_neg, mul_zero]
  have hτ₆_bd : hMinusOneNorm ⟨τ₆, (mem_meanZeroGrid_iff _).mpr hm₆⟩ ≤ C_6h * h ^ 2 := by
    let r6 : MeanZeroGrid N := ⟨gridSample (N := N) (fourierProj K 0 (TorusCk.laplacianL w₁_2)) -
      discreteLaplacian (gridSample (N := N) (fourierProj K 4 w₁_2)),
      (mem_meanZeroGrid_iff _).mpr hm_r6⟩
    have heq6 : (⟨τ₆, (mem_meanZeroGrid_iff _).mpr hm₆⟩ : MeanZeroGrid N) = (-θ₀) • r6 := by
      ext p
      simp only [τ₆, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, r6, hr6_eq,
        Pi.neg_apply]
      ring
    rw [heq6, hMinusOneNorm_smul, abs_neg]
    have hw3_bd : ‖w₁_3‖ ≤ B₆ :=
      (UnitAddTorus.PeriodicSobolev.norm_toLower_le _ _).trans hΦ6_bd
    calc |θ₀| * hMinusOneNorm r6
        ≤ |θ₀| * ((Real.pi / 24) * h ^ 2 * ‖w₁_3‖) :=
          mul_le_mul_of_nonneg_left hτ₆_raw (abs_nonneg _)
      _ ≤ |θ₀| * ((Real.pi / 24) * h ^ 2 * B₆) := by gcongr
      _ = C_6h * h ^ 2 := by dsimp [C_6h]; ring
  let w₁_5 : UnitAddTorus.PeriodicSobolev 2 1 5 :=
    UnitAddTorus.PeriodicSobolev.toLower (by omega : 5 ≤ 6) Φ₆
  have hw₁_5_val : w₁_5.val = TorusCk.toPeriodicL2 w₁ := by
    dsimp only [w₁_5]
    rw [UnitAddTorus.PeriodicSobolev.val_toLower, hΦ6_val, hw₁_L2]
  obtain ⟨hm_r7, hτ₇_raw⟩ := hMinusOneNorm_biharmonic_proj_sub_le K w₁ w₁_5 hw₁_5_val
  have hr7_eq : (gridSample (N := N) (fourierProj K 0 (TorusCk.laplacianL
        (TorusCk.laplacianL w₁))) -
        discreteLaplacian (discreteLaplacian (gridSample (N := N) (fourierProj K 4 w₁)))) =
      -(discreteLaplacian (discreteLaplacian uNext) -
        gridSample (N := N) (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w₁)))) := by
    rw [← huNext_eq_w1]
    ext p; simp
  have hm₇ : gridMean τ₇ = 0 := by
    dsimp only [τ₇]
    have hmean_l := hm_r7
    rw [gridMean_sub, gridMean_discreteLaplacian, sub_zero] at hmean_l
    rw [gridMean_smul, gridMean_sub, gridMean_discreteLaplacian, hmean_l, sub_zero, mul_zero]
  have hτ₇_bd : hMinusOneNorm ⟨τ₇, (mem_meanZeroGrid_iff _).mpr hm₇⟩ ≤ C_7h * h ^ 2 := by
    let r7 : MeanZeroGrid N := ⟨gridSample (N := N)
      (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w₁))) -
      discreteLaplacian (discreteLaplacian (gridSample (N := N) (fourierProj K 4 w₁))),
      (mem_meanZeroGrid_iff _).mpr hm_r7⟩
    have heq7 : (⟨τ₇, (mem_meanZeroGrid_iff _).mpr hm₇⟩ : MeanZeroGrid N) = (-(ε ^ 2)) • r7 := by
      ext p
      simp only [τ₇, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, r7, hr7_eq,
        Pi.neg_apply]
      ring
    rw [heq7, hMinusOneNorm_smul, abs_neg, abs_of_nonneg (sq_nonneg ε)]
    have hw5_bd : ‖w₁_5‖ ≤ B₆ :=
      (UnitAddTorus.PeriodicSobolev.norm_toLower_le _ _).trans hΦ6_bd
    calc ε ^ 2 * hMinusOneNorm r7
        ≤ ε ^ 2 * ((Real.pi / 12) * h ^ 2 * ‖w₁_5‖) :=
          mul_le_mul_of_nonneg_left hτ₇_raw (sq_nonneg ε)
      _ ≤ ε ^ 2 * ((Real.pi / 12) * h ^ 2 * B₆) := by gcongr
      _ = C_7h * h ^ 2 := by dsimp [C_7h]; ring
  exact ⟨⟨hm₅, hτ₅_bd⟩, ⟨hm₆, hτ₆_bd⟩, ⟨hm₇, hτ₇_bd⟩⟩

private lemma step_truncation_sq_le {θ₀ ε T ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    {Φ Φ_t : ℝ → TorusCk 2} {Φ_t_cont Φ_tt : ℝ → TorusCk 0}
    (hR : InRegularityClass T Φ) (hΦ_cont : ContinuousOn Φ (Icc 0 T))
    (hsep : HasStrictSeparation T ε₀ Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t)
    (hcont_t : ContinuousOn Φ_t_cont (Icc 0 T))
    (hae_low : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
      Φ_t_cont)
    (hd2_low : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1)
    (hint2 : IntegrableOn (fun t ↦ ‖Φ_tt t‖ ^ 2) (Ioo 0 T))
    {K₀ : ℕ} {B₆ C_fh4 C_t1 C_t2 C₆ : ℝ} (hB₆ : 0 ≤ B₆) (hC_fh4 : 0 ≤ C_fh4)
    (hreg6 : ∀ t ∈ Icc 0 T,
      ∃ hmem : UnitAddTorus.MemPeriodicSobolev 1 6 (TorusCk.toPeriodicL2 (Φ t)),
        ‖(⟨TorusCk.toPeriodicL2 (Φ t), hmem⟩ : UnitAddTorus.PeriodicSobolev 2 1 6)‖ ≤ B₆ ∧
        ∃ w : TorusCk 4, (∀ z, w z = Φ t z) ∧
          ‖w‖ ≤ ‖periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)‖ * B₆)
    (hproj_sep : ∀ K ≥ K₀, ∀ t ∈ Icc 0 T,
      (∀ z, (3 / 4 : ℝ) * ε₀ ≤ 1 + fourierProj K 4 (Φ t) z ∧
        (3 / 4 : ℝ) * ε₀ ≤ 1 - fourierProj K 4 (Φ t) z))
    (hfh4_bd : ∀ (u : TorusCk 4) (hu : ∀ z, -1 < u z ∧ u z < 1),
      (∀ z, ε₀ ≤ 1 + u z ∧ ε₀ ≤ 1 - u z) →
      ‖u‖ ≤ ‖periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)‖ * B₆ →
      ‖floryHugginsDerivTorusCk u hu‖ ≤ C_fh4)
    (htemp_bd : ∀ (K d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      have diff := gridSample (N := 2 * K + 1) (fourierProj K d (Φ t)) -
        gridSample (N := 2 * K + 1) (fourierProj K d (Φ s));
      ∃ hmean : gridMean diff = 0,
        hMinusOneNorm ⟨diff, (mem_meanZeroGrid_iff _).mpr hmean⟩ ≤ C_t1 * (t - s) ∧
        l2Norm diff ≤ C_t2 * (t - s) ∧ gradNorm diff ≤ C₆ * (t - s))
    {K : ℕ} (hK : K ≥ K₀) {dt : ℝ} (hdt : 0 < dt) {k : ℕ} (hk : (k : ℝ) * dt ≤ T)
    {m : ℕ} (hm : m < k) :
    let ε₁ := (3 / 4 : ℝ) * ε₀
    let R₄ := ‖periodicSobolevToTorusCk (k := 4) (m := 6) (by omega)‖ * B₆
    let C_emb0 := ‖periodicSobolevToTorusCk (k := 0) (m := 2) (by omega)‖
    let C_H := (Real.pi / 24) * (TorusCk.sobolevCkNormConst 4 * C_fh4) +
      Real.sqrt 2 * (36 * (TorusCk.sobolevCkNormConst 4 * C_fh4)) +
      Real.sqrt 2 * ((6 * R₄ / ε₁ ^ 2) * (C_emb0 * B₆) +
        (2 / ε₁) * (36 * (TorusCk.sobolevCkNormConst 4 * R₄))) +
      |θ₀| * ((Real.pi / 24) * B₆) + ε ^ 2 * ((Real.pi / 12) * B₆)
    let M_err := max C_H (|θ₀| * C₆)
    hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) ≤
      (1 / 8 : ℝ) * dt * (∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), ‖Φ_tt r‖ ^ 2) +
      2 * M_err ^ 2 * (dt + (meshSize (2 * K + 1)) ^ 2) ^ 2 := by
  intro ε₁ R₄ C_emb0 C_H M_err
  let N : ℕ := 2 * K + 1
  let h : ℝ := meshSize N
  have hpde' := (satisfiesCHPDE_iff θ₀ ε T Φ Φ_t).mp hpde
  have hsep' := (hasStrictSeparation_iff T ε₀ Φ).mp hsep
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; positivity
  let t₀ : ℝ := (m : ℝ) * dt
  let t₁ : ℝ := ((m + 1 : ℕ) : ℝ) * dt
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have ht₀₁ : t₀ ≤ t₁ := by dsimp [t₀, t₁]; push_cast; linarith
  have ht₁_T : t₁ ≤ T := by
    calc t₁ = ((m + 1 : ℕ) : ℝ) * dt := rfl
      _ ≤ (k : ℝ) * dt := mul_le_mul_of_nonneg_right (by exact_mod_cast (hm : m + 1 ≤ k)) hdt.le
      _ ≤ T := hk
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀_nn, ht₀₁.trans ht₁_T⟩
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₀_nn.trans ht₀₁, ht₁_T⟩
  obtain ⟨hmem6, hΦ6_bd, w₁, hw₁_eq, hw₁_bd⟩ := hreg6 t₁ ht₁_mem
  let Φ₆ : UnitAddTorus.PeriodicSobolev 2 1 6 := ⟨TorusCk.toPeriodicL2 (Φ t₁), hmem6⟩
  have hw₁_lt1 : ∀ z, -1 < w₁ z ∧ w₁ z < 1 := fun z ↦ by
    rw [hw₁_eq z]; exact hpde'.1 t₁ ht₁_mem z
  have hw₁_sep : ∀ z, ε₀ ≤ 1 + w₁ z ∧ ε₀ ≤ 1 - w₁ z := fun z ↦ by
    rw [hw₁_eq z]; exact hsep' t₁ ht₁_mem z
  obtain ⟨_, hpde_t1⟩ := continuousCH_pde_everywhere hT hε₀ hΦ_cont hsep hcont_t
    hae_low hpde ht₁_mem w₁ hw₁_eq
  have hΦ_t_eq : Φ_t_cont t₁ =
      TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w₁ hw₁_lt1) :=
    TorusCk.ext hpde_t1
  have hw₁_L2 : TorusCk.toPeriodicL2 w₁ = TorusCk.toPeriodicL2 (Φ t₁) :=
    toPeriodicL2_eq_of_eq hw₁_eq
  have hu_proj_sep := hproj_sep K hK t₁ ht₁_mem
  have hu_proj_lt1 : ∀ z, -1 < fourierProj K 4 (Φ t₁) z ∧ fourierProj K 4 (Φ t₁) z < 1 :=
    fun z ↦ ⟨by linarith [(hu_proj_sep z).1], by linarith [(hu_proj_sep z).2]⟩
  have hsplit := step_residual_split hw₁_lt1 hΦ_t_eq hu_proj_lt1
  obtain ⟨hm₁, hτ₁_sq⟩ := step_tau1_sq_le hT hε₀ hR hΦ_cont hsep hd hpde hcont_t hae_low
    hd2_low hint2 hdt ht₀_nn ht₁_T hw₁_lt1 hΦ_t_eq
  obtain ⟨⟨hm₂, hτ₂_bd⟩, ⟨hm₃, hτ₃_bd⟩, ⟨hm₄, hτ₄_bd⟩⟩ :=
    step_tau234_bd hε₀ hB₆ hC_fh4 hfh4_bd K (Φ₆ := Φ₆) rfl hΦ6_bd hw₁_eq hw₁_bd hw₁_lt1
      hw₁_sep hu_proj_sep hu_proj_lt1
  obtain ⟨⟨hm₅, hτ₅_bd⟩, ⟨hm₆, hτ₆_bd⟩, ⟨hm₇, hτ₇_bd⟩⟩ :=
    step_tau567_bd htemp_bd K hdt ht₀_nn ht₁_T (Φ₆ := Φ₆) rfl hΦ6_bd hw₁_L2
  let uPrev : GridFun N := gridSample (fourierProj K 4 (Φ t₀))
  let uNext : GridFun N := gridSample (fourierProj K 4 (Φ t₁))
  let w₁_2 : TorusCk 2 := TorusCk.toLowerL (by omega : 2 ≤ 4) w₁
  let fh₁_4 : TorusCk 4 := floryHugginsDerivTorusCk w₁ hw₁_lt1
  let fh₁_2 : TorusCk 2 := floryHugginsDerivTorusCk w₁_2 (toLower2_lt1 hw₁_lt1)
  let u_proj : TorusCk 4 := fourierProj K 4 (Φ t₁)
  let z₁ : MeanZeroGrid N := ⟨dt⁻¹ • (uNext - uPrev) - gridSample (fourierProj K 0 (Φ_t_cont t₁)),
    (mem_meanZeroGrid_iff _).mpr hm₁⟩
  let z₂ : MeanZeroGrid N := ⟨gridSample (fourierProj K 0 (TorusCk.laplacianL fh₁_2)) -
    discreteLaplacian (gridSample (fourierProj K 4 fh₁_2)), (mem_meanZeroGrid_iff _).mpr hm₂⟩
  let z₃ : MeanZeroGrid N :=
    ⟨discreteLaplacian (gridSample (fourierProj K 4 fh₁_4) - gridSample fh₁_4),
      (mem_meanZeroGrid_iff _).mpr hm₃⟩
  let z₄ : MeanZeroGrid N := ⟨discreteLaplacian (gridSample fh₁_4 -
    gridSample (floryHugginsDerivTorusCk u_proj hu_proj_lt1)), (mem_meanZeroGrid_iff _).mpr hm₄⟩
  let z₅ : MeanZeroGrid N := ⟨(-θ₀) • discreteLaplacian (uNext - uPrev),
    (mem_meanZeroGrid_iff _).mpr hm₅⟩
  let z₆ : MeanZeroGrid N :=
    ⟨θ₀ • (discreteLaplacian uNext - gridSample (fourierProj K 0 (TorusCk.laplacianL w₁_2))),
      (mem_meanZeroGrid_iff _).mpr hm₆⟩
  let z₇ : MeanZeroGrid N := ⟨ε ^ 2 • (discreteLaplacian (discreteLaplacian uNext) -
    gridSample (fourierProj K 0 (TorusCk.laplacianL (TorusCk.laplacianL w₁)))),
    (mem_meanZeroGrid_iff _).mpr hm₇⟩
  let z_rest : MeanZeroGrid N := z₂ + z₃ + z₄ + z₅ + z₆ + z₇
  let z_tot : MeanZeroGrid N := z₁ + z_rest
  have hz_tot_eq : z_tot = toMeanZero (schemeTruncationResidual θ₀ ε dt K Φ m) := by
    have hm_res : gridMean (schemeTruncationResidual θ₀ ε dt K Φ m) = 0 :=
      gridMean_schemeTruncationResidual_eq_zero hT hε₀ hR hsep hd hpde ht₀_mem ht₁_mem
    apply Subtype.ext
    rw [toMeanZero_val_of_mean_zero hm_res]
    exact hsplit.symm
  have hrest_bd : hMinusOneNorm z_rest ≤ M_err * (dt + h ^ 2) := by
    have htri : hMinusOneNorm z_rest ≤ hMinusOneNorm z₂ + hMinusOneNorm z₃ + hMinusOneNorm z₄ +
        hMinusOneNorm z₅ + hMinusOneNorm z₆ + hMinusOneNorm z₇ := by
      have t6 := hMinusOneNorm_add_le (z₂ + z₃ + z₄ + z₅ + z₆) z₇
      have t5 := hMinusOneNorm_add_le (z₂ + z₃ + z₄ + z₅) z₆
      have t4 := hMinusOneNorm_add_le (z₂ + z₃ + z₄) z₅
      have t3 := hMinusOneNorm_add_le (z₂ + z₃) z₄
      have t2 := hMinusOneNorm_add_le z₂ z₃
      dsimp [z_rest]; linarith
    have hCH : C_H ≤ M_err := le_max_left _ _
    have hCT : |θ₀| * C₆ ≤ M_err := le_max_right _ _
    have hsum_eq : (Real.pi / 24) * (TorusCk.sobolevCkNormConst 4 * C_fh4) * h ^ 2 +
        Real.sqrt 2 * (36 * (TorusCk.sobolevCkNormConst 4 * C_fh4)) * h ^ 2 +
        Real.sqrt 2 * ((6 * R₄ / ε₁ ^ 2) * (C_emb0 * B₆) +
          (2 / ε₁) * (36 * (TorusCk.sobolevCkNormConst 4 * R₄))) * h ^ 2 +
        |θ₀| * C₆ * dt + |θ₀| * ((Real.pi / 24) * B₆) * h ^ 2 +
        ε ^ 2 * ((Real.pi / 12) * B₆) * h ^ 2 = (|θ₀| * C₆) * dt + C_H * h ^ 2 := by
      dsimp only [C_H]; ring
    have hsum_le : (|θ₀| * C₆) * dt + C_H * h ^ 2 ≤ M_err * (dt + h ^ 2) := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_right hCT hdt.le)
        (mul_le_mul_of_nonneg_right hCH (sq_nonneg h))
      linarith
    linarith
  have htot_bd : hMinusOneNorm z_tot ≤ hMinusOneNorm z₁ + M_err * (dt + h ^ 2) :=
    (hMinusOneNorm_add_le z₁ z_rest).trans (add_le_add le_rfl hrest_bd)
  have htot_sq : (hMinusOneNorm z_tot) ^ 2 ≤
      (1 / 8 : ℝ) * dt * (∫ r in Ioo t₀ t₁, ‖Φ_tt r‖ ^ 2) + 2 * M_err ^ 2 * (dt + h ^ 2) ^ 2 := by
    have hsq_a := pow_le_pow_left₀ (hMinusOneNorm_nonneg z_tot) htot_bd 2
    have hsq_b : (hMinusOneNorm z₁ + M_err * (dt + h ^ 2)) ^ 2 ≤
        2 * (hMinusOneNorm z₁) ^ 2 + 2 * (M_err * (dt + h ^ 2)) ^ 2 := by
      nlinarith [sq_nonneg (hMinusOneNorm z₁ - M_err * (dt + h ^ 2))]
    calc (hMinusOneNorm z_tot) ^ 2
        ≤ 2 * (hMinusOneNorm z₁) ^ 2 + 2 * (M_err * (dt + h ^ 2)) ^ 2 := hsq_a.trans hsq_b
      _ ≤ 2 * ((1 / 16 : ℝ) * dt * ∫ r in Ioo t₀ t₁, ‖Φ_tt r‖ ^ 2) +
            2 * M_err ^ 2 * (dt + h ^ 2) ^ 2 := by
          linarith [hτ₁_sq, show 2 * (M_err * (dt + h ^ 2)) ^ 2 =
            2 * M_err ^ 2 * (dt + h ^ 2) ^ 2 by ring]
      _ = (1 / 8 : ℝ) * dt * (∫ r in Ioo t₀ t₁, ‖Φ_tt r‖ ^ 2) +
            2 * M_err ^ 2 * (dt + h ^ 2) ^ 2 := by ring
  rwa [hMinusOneSq_def, ← sq_hMinusOneNorm, ← hz_tot_eq]

/-- $\ell^2(0, T; H_h^{-1})$ consistency bound for the first-order convex-splitting truncation
residual $\tau^m$ at spatial resolution $N = 2K + 1$:
$\Delta t \sum_{m=0}^{k-1} \|\tau^m\|_{-1,h}^2 \le C_\tau (\Delta t + h^2)^2$. -/
theorem sum_schemeTruncationResidual_sq_le {θ₀ ε T : ℝ} (hT : 0 < T)
    {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) :
    ∃ (K₀ : ℕ) (C_τ : ℝ), 0 ≤ C_τ ∧ ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt → ∀ {k : ℕ},
      (k : ℝ) * dt ≤ T →
      dt * ∑ m ∈ Finset.range k,
        hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) ≤
        C_τ * (dt + (meshSize (2 * K + 1)) ^ 2) ^ 2 := by
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := ((inRegularityClass_iff T Φ).mp hR).1
  have hpde' := (satisfiesCHPDE_iff θ₀ ε T Φ Φ_t).mp hpde
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_strictSeparation_of_abs_lt_one hT.le hΦ_cont hpde'.1
  obtain ⟨⟨B₆, hB₆, hreg6⟩, ⟨Φ'_t, Φ_t_cont, _, _, hd1', hcont_t, hae',
      ⟨Φ_tt, hd2', hint2⟩, _⟩⟩ := regularity_consequences hT hR
  have hae_d : Φ_t =ᵐ[volume.restrict (Ioo 0 T)] Φ'_t := hd.ae_eq hd1'
  have hae_mid : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ'_t t) :=
    hae_d.mono fun _ ht ↦ by dsimp only; rw [ht]
  have hae_low : (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
      Φ_t_cont := hae_mid.trans hae'
  have hd2_low : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1 :=
    hd2'.congr_ae hae_mid.symm
  obtain ⟨K₀, _, _, hproj_sep⟩ := fourierProj_strict_separation hT hε₀ hR hsep
  let C_emb4 : ℝ := ‖(periodicSobolevToTorusCk (k := 4) (m := 6) (by omega))‖
  let C_emb0 : ℝ := ‖(periodicSobolevToTorusCk (k := 0) (m := 2) (by omega))‖
  let R₄ : ℝ := C_emb4 * B₆
  obtain ⟨C_fh4, hC_fh4, hfh4_bd⟩ := exists_norm_floryHugginsDerivTorusCk_le 4 (R := R₄) hε₀
  obtain ⟨C_t1, C_t2, C₆, _, _, hC₆, htemp_bd⟩ := temporal_diff_proj_bounds hT hε₀ hR hsep hd hpde
  let ε₁ : ℝ := (3 / 4 : ℝ) * ε₀
  let C_H : ℝ := (Real.pi / 24) * (TorusCk.sobolevCkNormConst 4 * C_fh4) +
    Real.sqrt 2 * (36 * (TorusCk.sobolevCkNormConst 4 * C_fh4)) +
    Real.sqrt 2 * ((6 * R₄ / ε₁ ^ 2) * (C_emb0 * B₆) +
      (2 / ε₁) * (36 * (TorusCk.sobolevCkNormConst 4 * R₄))) +
    |θ₀| * ((Real.pi / 24) * B₆) + ε ^ 2 * ((Real.pi / 12) * B₆)
  let M_err : ℝ := max C_H (|θ₀| * C₆)
  have hM_err : 0 ≤ M_err := le_trans (by positivity) (le_max_right _ _)
  let I_tt : ℝ := ∫ r in Ioo 0 T, ‖Φ_tt r‖ ^ 2
  have hI_tt : 0 ≤ I_tt := integral_nonneg fun _ ↦ sq_nonneg _
  let C_τ : ℝ := (1 / 8 : ℝ) * I_tt + 2 * M_err ^ 2 * T
  refine ⟨K₀, C_τ, by positivity, fun K hK dt hdt k hk ↦ ?_⟩
  let h : ℝ := meshSize (2 * K + 1)
  have hm_bd : ∀ m ∈ Finset.range k,
      hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) ≤
        (1 / 8 : ℝ) * dt * (∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), ‖Φ_tt r‖ ^ 2) +
        2 * M_err ^ 2 * (dt + h ^ 2) ^ 2 := fun m hm ↦
    step_truncation_sq_le hT hε₀ hR hΦ_cont hsep hd hpde hcont_t hae_low hd2_low hint2
      hB₆ hC_fh4 hreg6 (fun K' hK' t ht ↦ (hproj_sep K' hK' t ht).1)
      hfh4_bd htemp_bd hK hdt hk (Finset.mem_range.mp hm)
  have hsum1 : dt * ∑ m ∈ Finset.range k,
        hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m) ≤
      dt * ∑ m ∈ Finset.range k,
        ((1 / 8 : ℝ) * dt * (∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), ‖Φ_tt r‖ ^ 2) +
          2 * M_err ^ 2 * (dt + h ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum hm_bd) hdt.le
  have hsum_exp : dt * ∑ m ∈ Finset.range k,
        ((1 / 8 : ℝ) * dt * (∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), ‖Φ_tt r‖ ^ 2) +
          2 * M_err ^ 2 * (dt + h ^ 2) ^ 2) =
      (1 / 8 : ℝ) * dt ^ 2 *
        (∑ m ∈ Finset.range k,
          ∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), ‖Φ_tt r‖ ^ 2) +
      2 * M_err ^ 2 * ((k : ℝ) * dt) * (dt + h ^ 2) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hint_sum := sum_range_integral_Ioo_le (fun r ↦ sq_nonneg ‖Φ_tt r‖) hT hdt hk hint2
  have hdt_sq : dt ^ 2 ≤ (dt + h ^ 2) ^ 2 := by
    nlinarith [hdt.le, sq_nonneg h]
  calc dt * ∑ m ∈ Finset.range k, hMinusOneSq (schemeTruncationResidual θ₀ ε dt K Φ m)
      ≤ (1 / 8 : ℝ) * dt ^ 2 *
          (∑ m ∈ Finset.range k,
            ∫ r in Ioo ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt), ‖Φ_tt r‖ ^ 2) +
          2 * M_err ^ 2 * ((k : ℝ) * dt) * (dt + h ^ 2) ^ 2 := hsum1.trans_eq hsum_exp
    _ ≤ (1 / 8 : ℝ) * dt ^ 2 * I_tt + 2 * M_err ^ 2 * T * (dt + h ^ 2) ^ 2 := by
        refine add_le_add (mul_le_mul_of_nonneg_left hint_sum (by positivity)) ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk (by positivity)) (sq_nonneg _)
    _ ≤ (1 / 8 : ℝ) * (dt + h ^ 2) ^ 2 * I_tt + 2 * M_err ^ 2 * T * (dt + h ^ 2) ^ 2 := by
        gcongr
    _ = C_τ * (dt + h ^ 2) ^ 2 := by dsimp [C_τ]; ring

end Papers.arxiv_2401_16316
