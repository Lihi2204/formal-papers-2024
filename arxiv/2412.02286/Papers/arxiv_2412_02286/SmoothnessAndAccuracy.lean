module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02286.SmoothnessIndicators
public import Papers.arxiv_2412_02286.Weights

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularity and First-Order Accuracy of the WENO-Shepard Method

Formalization under standard Lean axioms of the $C^\nu(\Omega)$ regularity theorem and the
$O(h)$ first-order accuracy estimate in smooth regions for the WENO-Shepard operator:

1. **$C^\nu(\Omega)$ regularity**: since the smoothness indicators $I_i$ are independent of the
   evaluation point $x$, `wenoWeight` and `wenoShepardInterp` inherit $C^\nu(\Omega)$ regularity
   whenever the shifted radial weights $x \mapsto \omega(\|x_i - x\|/h)$ are $C^\nu(\Omega)$
   (for instance when $x \mapsto \omega(\|x\|)$ is $C^\nu(\mathbb{R}^n)$), $\omega \ge 0$,
   $\sum_j \omega_j(x) > 0$ on $\Omega$, and $\varepsilon + I_j > 0$. Specializations are
   established for fill-distance scaling and for Wendland's compactly supported $C^2$
   (`wendlandW2`) and $C^4$ (`wendlandW4`) radial basis functions.
2. **First-order accuracy $O(h)$ in smooth regions**: on a convex domain $\Omega$ containing all
   nodes, compact support of $\omega$ on $[0, c]$ together with the WENO-Shepard partition of
   unity yields $|\mathcal{I}_{\mathrm{WENO-S}}(x) - f(x)| \le c \sqrt{n}\, M_1 h$ across
   $\Omega$ and its closure $\overline{\Omega}$, as well as concrete bounds for `wendlandW2` and
   `wendlandW4`.

## Main declarations

* **Regularity**:
  `Papers.arxiv_2412_02286.sum_shiftedWeight_div_pos`,
  `Papers.arxiv_2412_02286.contDiffOn_wenoWeight`,
  `Papers.arxiv_2412_02286.contDiffOn_wenoShepardInterp`,
  `Papers.arxiv_2412_02286.contDiffOn_wenoShepardInterp_of_fillDistance`,
  `Papers.arxiv_2412_02286.contDiffOn_wenoShepardInterp_of_radial`,
  `Papers.arxiv_2412_02286.contDiffOn_shiftedWeight_wendlandW2`,
  `Papers.arxiv_2412_02286.contDiffOn_shiftedWeight_wendlandW4`,
  `Papers.arxiv_2412_02286.contDiffOn_wenoShepardInterp_wendlandW2`,
  `Papers.arxiv_2412_02286.contDiffOn_wenoShepardInterp_wendlandW4`.
* **First-order accuracy**:
  `Papers.arxiv_2412_02286.wenoShepardInterp_sub_le_of_fderiv`,
  `Papers.arxiv_2412_02286.norm_fderivWithin_le_of_coordinateDeriv`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_sub_le_of_coordinateDeriv`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_sub_le_of_fillDistance`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_sub_le_of_fillDistance_closure`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_wendlandW2_sub_le`,
  `Papers.arxiv_2412_02286.wenoShepardInterp_wendlandW4_sub_le`.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v1`):
* Theorem 3.1: `sum_shiftedWeight_div_pos`, `contDiffOn_wenoWeight`,
  `contDiffOn_wenoShepardInterp`, `contDiffOn_wenoShepardInterp_of_fillDistance`,
  `contDiffOn_wenoShepardInterp_of_radial`, `contDiffOn_shiftedWeight_wendlandW2`,
  `contDiffOn_shiftedWeight_wendlandW4`, `contDiffOn_wenoShepardInterp_wendlandW2`,
  `contDiffOn_wenoShepardInterp_wendlandW4`.
* Theorem 3.2: `wenoShepardInterp_sub_le_of_fderiv`,
  `norm_fderivWithin_le_of_coordinateDeriv`, `wenoShepardInterp_sub_le_of_coordinateDeriv`,
  `wenoShepardInterp_sub_le_of_fillDistance`, `wenoShepardInterp_sub_le_of_fillDistance_closure`,
  `wenoShepardInterp_wendlandW2_sub_le`, `wenoShepardInterp_wendlandW4_sub_le`.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v1` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. In particular,
$C^\nu(\Omega)$ regularity requires the radial kernel $x \mapsto \omega(\|x\|)$
to be $C^\nu(\mathbb{R}^n)$ (since a univariate $C^\infty$ profile with $\omega'(0) \ne 0$
produces a conical cusp at nodes) together with $\sum_j \omega_j(x) > 0$ on $\Omega$, while
first-order $O(h)$ accuracy requires convexity (or quasi-convexity) of $\Omega$
and support size $c > 1$ ($\omega > 0$ on $[0, 1]$).
-/

@[expose] public section

namespace Papers.arxiv_2412_02286

/-! ### 1. $C^\nu(\Omega)$ Regularity of the WENO-Shepard Operator -/

section Regularity

private lemma sum_shiftedWeight_div_pos_of_nonneg {N n : ℕ} {ω : ℝ → ℝ} {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hω : ∀ j : Fin N, ∀ x ∈ Ω, 0 ≤ shiftedWeight ω h (nodes j) x)
    (hsum : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ t := by
  intro x hx
  have hex : ∃ j₀ : Fin N, 0 < shiftedWeight ω h (nodes j₀) x := by
    by_contra hnone
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin N)), shiftedWeight ω h (nodes j) x ≤ 0 :=
      fun j _ ↦ not_lt.mp fun hj ↦ hnone ⟨j, hj⟩
    linarith [Finset.sum_nonpos hle, hsum x hx]
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos_j₀ : 0 < shiftedWeight ω h (nodes j₀) x / (eps + ind j₀) ^ t :=
    div_pos hj₀ (Real.rpow_pos_of_pos (hind j₀) t)
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ shiftedWeight ω h (nodes j) x / (eps + ind j) ^ t := fun j _ ↦
    div_nonneg (hω j x hx) (Real.rpow_nonneg (hind j).le t)
  exact lt_of_lt_of_le hpos_j₀ (Finset.single_le_sum hnonneg (Finset.mem_univ j₀))

private lemma sum_shiftedWeight_pos_of_fillDistance_nonnegOn {N n : ℕ} {ω : ℝ → ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r, 0 ≤ r → 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r) :
    ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
  let ω' : ℝ → ℝ := fun r ↦ ω (max r 0)
  have hpos' := sum_shiftedWeight_pos_of_fillDistance hΩ_bdd hΩ_ne hh hh_pos
    (fun r ↦ hω_nonneg _ (le_max_right r 0))
    (fun r hr ↦ by
      change 0 < ω (max r 0)
      rw [max_eq_left hr.1]
      exact hω_pos r hr)
  intro x hx
  refine (hpos' x hx).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [shiftedWeight_def, shiftedWeight_def]
  change ω (max (‖nodes j - x‖ / h) 0) = ω (‖nodes j - x‖ / h)
  rw [max_eq_left (div_nonneg (norm_nonneg _) hh_pos.le)]

private lemma contDiffOn_wenoWeight_of_nonneg {ν N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ω : ℝ → ℝ} {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {ind : Fin N → ℝ} {eps : ℝ}
    (t : ℝ) (i : Fin N)
    (hω_cd : ∀ j : Fin N, ContDiffOn ℝ ν (fun x ↦ shiftedWeight ω h (nodes j) x) Ω)
    (hω_nonneg : ∀ j : Fin N, ∀ x ∈ Ω, 0 ≤ shiftedWeight ω h (nodes j) x)
    (hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ContDiffOn ℝ ν (wenoWeight ω h nodes ind eps t i) Ω := by
  let num : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    shiftedWeight ω h (nodes i) x / (eps + ind i) ^ t
  let den : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∑ j : Fin N, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ t
  have hnum : ContDiffOn ℝ ν num Ω := (hω_cd i).div_const _
  have hden : ContDiffOn ℝ ν den Ω :=
    ContDiffOn.sum fun j _ ↦ (hω_cd j).div_const _
  have hden_ne : ∀ x ∈ Ω, den x ≠ 0 := fun x hx ↦
    (sum_shiftedWeight_div_pos_of_nonneg t hω_nonneg hsum_pos hind x hx).ne'
  refine (hnum.div hden hden_ne).congr fun x hx ↦ ?_
  exact wenoWeight_eq_shiftedWeight_div ω h nodes ind eps t i x (hsum_pos x hx) hind

private lemma contDiffOn_wenoShepardInterp_of_nonneg {ν N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ω : ℝ → ℝ} {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {ind : Fin N → ℝ} {eps : ℝ}
    (t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hω_cd : ∀ i : Fin N, ContDiffOn ℝ ν (fun x ↦ shiftedWeight ω h (nodes i) x) Ω)
    (hω_nonneg : ∀ j : Fin N, ∀ x ∈ Ω, 0 ≤ shiftedWeight ω h (nodes j) x)
    (hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ContDiffOn ℝ ν (wenoShepardInterp ω h nodes ind eps t f) Ω := by
  have hsum_cd : ContDiffOn ℝ ν
      (fun x ↦ ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x * f (nodes i)) Ω :=
    ContDiffOn.sum fun i _ ↦
      (contDiffOn_wenoWeight_of_nonneg t i hω_cd hω_nonneg hsum_pos hind).mul contDiffOn_const
  exact hsum_cd.congr fun x _ ↦ wenoShepardInterp_def ω h nodes ind eps t f x

/-- Positivity on $\Omega$ of the rescaled shifted-weight denominator
$\sum_{j=1}^N \omega_j(x) / (\varepsilon + I_j)^t$ when $\omega \ge 0$,
$\sum_{j=1}^N \omega_j(x) > 0$ on $\Omega$, and $\varepsilon + I_j > 0$ for all $j$. -/
theorem sum_shiftedWeight_div_pos {N n : ℕ} {ω : ℝ → ℝ} (hω : ∀ r, 0 ≤ ω r) {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hsum : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x / (eps + ind j) ^ t :=
  sum_shiftedWeight_div_pos_of_nonneg t (fun _ _ _ ↦ hω _) hsum hind

/-- $C^\nu(\Omega)$ regularity of the normalized nonlinear WENO-Shepard weights
$\mathcal{W}_i(x)$ when each shifted weight $x \mapsto \omega(\|x_j - x\| / h)$ is $C^\nu(\Omega)$,
$\omega \ge 0$, $\sum_{j=1}^N \omega_j(x) > 0$ on $\Omega$, and $\varepsilon + I_j > 0$. -/
theorem contDiffOn_wenoWeight {ν N n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ω : ℝ → ℝ} {h : ℝ} {nodes : Fin N → EuclideanSpace ℝ (Fin n)}
    {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ) (i : Fin N)
    (hω_cd : ∀ j : Fin N, ContDiffOn ℝ ν (fun x ↦ shiftedWeight ω h (nodes j) x) Ω)
    (hω_nonneg : ∀ r, 0 ≤ ω r)
    (hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ContDiffOn ℝ ν (wenoWeight ω h nodes ind eps t i) Ω :=
  contDiffOn_wenoWeight_of_nonneg t i hω_cd (fun _ _ _ ↦ hω_nonneg _) hsum_pos hind

/-- $C^\nu(\Omega)$ regularity of the nonlinear WENO-Shepard interpolation operator
$\mathcal{I}_{\mathrm{WENO-S}}$ when each shifted weight $x \mapsto \omega(\|x_i - x\| / h)$
is $C^\nu(\Omega)$, $\omega \ge 0$, $\sum_{j=1}^N \omega_j(x) > 0$ on $\Omega$, and
$\varepsilon + I_j > 0$ for all $j$. -/
theorem contDiffOn_wenoShepardInterp {ν N n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ω : ℝ → ℝ} {h : ℝ} {nodes : Fin N → EuclideanSpace ℝ (Fin n)}
    {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hω_cd : ∀ i : Fin N, ContDiffOn ℝ ν (fun x ↦ shiftedWeight ω h (nodes i) x) Ω)
    (hω_nonneg : ∀ r, 0 ≤ ω r)
    (hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ContDiffOn ℝ ν (wenoShepardInterp ω h nodes ind eps t f) Ω :=
  contDiffOn_wenoShepardInterp_of_nonneg t f hω_cd (fun _ _ _ ↦ hω_nonneg _) hsum_pos hind

/-- $C^\nu(\Omega)$ regularity of $\mathcal{I}_{\mathrm{WENO-S}}$ on a bounded nonempty domain
$\Omega$ scaled by the fill distance $h = h_{X,\Omega} > 0$, provided $\omega \ge 0$, $\omega > 0$
on $[0, 1]$, each shifted weight is $C^\nu(\Omega)$, and $\varepsilon + I_j > 0$ for all $j$. -/
theorem contDiffOn_wenoShepardInterp_of_fillDistance {ν N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ω : ℝ → ℝ} {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {ind : Fin N → ℝ} {eps : ℝ}
    (t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r)
    (hω_cd : ∀ i : Fin N, ContDiffOn ℝ ν (fun x ↦ shiftedWeight ω h (nodes i) x) Ω)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ContDiffOn ℝ ν (wenoShepardInterp ω h nodes ind eps t f) Ω :=
  contDiffOn_wenoShepardInterp t f hω_cd hω_nonneg
    (sum_shiftedWeight_pos_of_fillDistance hΩ_bdd hΩ_ne hh hh_pos hω_nonneg hω_pos) hind

/-- $C^\nu(\Omega)$ regularity of $\mathcal{I}_{\mathrm{WENO-S}}$ when the radial kernel
$x \mapsto \omega(\|x\|)$ belongs to $C^\nu(\mathbb{R}^n)$, $\omega \ge 0$ on $[0, \infty)$,
$\omega > 0$ on $[0, 1]$, and $\varepsilon + I_j > 0$ for all $j$. -/
theorem contDiffOn_wenoShepardInterp_of_radial {ν N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ω : ℝ → ℝ} {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {ind : Fin N → ℝ} {eps : ℝ}
    (t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r ≥ 0, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r)
    (hω_rad : ContDiff ℝ ν (fun x : EuclideanSpace ℝ (Fin n) ↦ ω ‖x‖))
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    ContDiffOn ℝ ν (wenoShepardInterp ω h nodes ind eps t f) Ω := by
  have hω_cd : ∀ i : Fin N, ContDiffOn ℝ ν (fun x ↦ shiftedWeight ω h (nodes i) x) Ω := by
    intro i
    have hid : ContDiff ℝ ν (fun x : EuclideanSpace ℝ (Fin n) ↦ x) := contDiff_id
    have haff : ContDiff ℝ ν (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / h) • (nodes i - x)) :=
      (contDiff_const (c := 1 / h)).smul ((contDiff_const (c := nodes i)).sub hid)
    refine (hω_rad.comp haff).contDiffOn.congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [shiftedWeight_def, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hh_pos.le),
      one_div_mul_eq_div]
  exact contDiffOn_wenoShepardInterp_of_nonneg t f hω_cd
    (fun j x _ ↦ hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le))
    (sum_shiftedWeight_pos_of_fillDistance_nonnegOn hΩ_bdd hΩ_ne hh hh_pos hω_nonneg hω_pos) hind

/-- $C^2(\Omega)$ regularity of the shifted Wendland weight
$x \mapsto \omega_{\mathrm{W2}}(\|x_i - x\| / h)$ for $\varepsilon_W > 0$ and $h > 0$. -/
theorem contDiffOn_shiftedWeight_wendlandW2 {n : ℕ} {epsW h : ℝ}
    (hepsW : 0 < epsW) (hh : 0 < h) (xi : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ContDiffOn ℝ 2 (fun x ↦ shiftedWeight (wendlandW2 epsW) h xi x) Ω := by
  have hcd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ wendlandW2 (epsW / h) ‖x - xi‖) :=
    (contDiff_wendlandW2_norm (div_pos hepsW hh)).comp (contDiff_id.sub contDiff_const)
  refine hcd.contDiffOn.congr fun x _ ↦ ?_
  have hmul : epsW * (‖x - xi‖ / h) = (epsW / h) * ‖x - xi‖ := by ring
  rw [shiftedWeight_def, wendlandW2_def, wendlandW2_def, norm_sub_rev xi x, hmul]
  ring

/-- $C^4(\Omega)$ regularity of the shifted Wendland weight
$x \mapsto \omega_{\mathrm{W4}}(\|x_i - x\| / h)$ for $\varepsilon_W > 0$ and $h > 0$. -/
theorem contDiffOn_shiftedWeight_wendlandW4 {n : ℕ} {epsW h : ℝ}
    (hepsW : 0 < epsW) (hh : 0 < h) (xi : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ContDiffOn ℝ 4 (fun x ↦ shiftedWeight (wendlandW4 epsW) h xi x) Ω := by
  have hcd : ContDiff ℝ 4 (fun x : EuclideanSpace ℝ (Fin n) ↦ wendlandW4 (epsW / h) ‖x - xi‖) :=
    (contDiff_wendlandW4_norm (div_pos hepsW hh)).comp (contDiff_id.sub contDiff_const)
  refine hcd.contDiffOn.congr fun x _ ↦ ?_
  have hmul : epsW * (‖x - xi‖ / h) = (epsW / h) * ‖x - xi‖ := by ring
  rw [shiftedWeight_def, wendlandW4_def, wendlandW4_def, norm_sub_rev xi x, hmul]
  ring

/-- $C^2(\Omega)$ regularity of the WENO-Shepard operator with Wendland's $C^2$ radial function
$\omega_{\mathrm{W2}}$ ($0 < \varepsilon_W < 1$), fill-distance scaling $h > 0$, $\varepsilon > 0$,
and smoothness indicators `smoothnessIndicator nodes δ f`. -/
theorem contDiffOn_wenoShepardInterp_wendlandW2 {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {epsW eps : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hepsW_pos : 0 < epsW) (hepsW_lt : epsW < 1) (heps : 0 < eps)
    (δ t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ContDiffOn ℝ 2
      (wenoShepardInterp (wendlandW2 epsW) h nodes (smoothnessIndicator nodes δ f) eps t f) Ω := by
  have hω_nonneg : ∀ j : Fin N, ∀ x ∈ Ω,
      0 ≤ shiftedWeight (wendlandW2 epsW) h (nodes j) x := fun j x _ ↦ by
    rw [shiftedWeight_def]
    exact wendlandW2_nonneg hepsW_pos.le (div_nonneg (norm_nonneg _) hh_pos.le)
  have hsum_pos := sum_shiftedWeight_pos_of_fillDistance_nonnegOn
    hΩ_bdd hΩ_ne hh hh_pos (fun _ hr ↦ wendlandW2_nonneg hepsW_pos.le hr)
    (fun r hr ↦ wendlandW2_pos hepsW_pos.le hr.1
      (by nlinarith [hr.1, hr.2, hepsW_pos, hepsW_lt]))
  exact contDiffOn_wenoShepardInterp_of_nonneg t f
    (fun i ↦ contDiffOn_shiftedWeight_wendlandW2 hepsW_pos hh_pos (nodes i) Ω)
    hω_nonneg hsum_pos
    (fun j ↦ add_pos_of_pos_of_nonneg heps (smoothnessIndicator_nonneg nodes δ f j))

/-- $C^4(\Omega)$ regularity of the WENO-Shepard operator with Wendland's $C^4$ radial function
$\omega_{\mathrm{W4}}$ ($0 < \varepsilon_W < 1$), fill-distance scaling $h > 0$, $\varepsilon > 0$,
and smoothness indicators `smoothnessIndicator nodes δ f`. -/
theorem contDiffOn_wenoShepardInterp_wendlandW4 {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {epsW eps : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hepsW_pos : 0 < epsW) (hepsW_lt : epsW < 1) (heps : 0 < eps)
    (δ t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ContDiffOn ℝ 4
      (wenoShepardInterp (wendlandW4 epsW) h nodes (smoothnessIndicator nodes δ f) eps t f) Ω := by
  have hω_nonneg : ∀ j : Fin N, ∀ x ∈ Ω,
      0 ≤ shiftedWeight (wendlandW4 epsW) h (nodes j) x := fun j x _ ↦ by
    rw [shiftedWeight_def]
    exact wendlandW4_nonneg hepsW_pos.le (div_nonneg (norm_nonneg _) hh_pos.le)
  have hsum_pos := sum_shiftedWeight_pos_of_fillDistance_nonnegOn
    hΩ_bdd hΩ_ne hh hh_pos (fun _ hr ↦ wendlandW4_nonneg hepsW_pos.le hr)
    (fun r hr ↦ wendlandW4_pos hepsW_pos.le hr.1
      (by nlinarith [hr.1, hr.2, hepsW_pos, hepsW_lt]))
  exact contDiffOn_wenoShepardInterp_of_nonneg t f
    (fun i ↦ contDiffOn_shiftedWeight_wendlandW4 hepsW_pos hh_pos (nodes i) Ω)
    hω_nonneg hsum_pos
    (fun j ↦ add_pos_of_pos_of_nonneg heps (smoothnessIndicator_nonneg nodes δ f j))

end Regularity

/-! ### 2. First-Order Accuracy $O(h)$ in Smooth Regions -/

section Accuracy

private lemma wenoUnnormWeight_congr_nonneg {N n : ℕ} {ω : ℝ → ℝ} (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hω : ∀ j : Fin N, 0 ≤ shiftedWeight ω h (nodes j) x)
    (j : Fin N) :
    wenoUnnormWeight (fun r ↦ max (ω r) 0) h nodes ind eps t j x =
      wenoUnnormWeight ω h nodes ind eps t j x := by
  have hshift : ∀ k : Fin N,
      shiftedWeight (fun r ↦ max (ω r) 0) h (nodes k) x = shiftedWeight ω h (nodes k) x :=
    fun k ↦ by
      have hk := hω k
      rw [shiftedWeight_def] at hk ⊢
      exact max_eq_left hk
  rw [wenoUnnormWeight_def, wenoUnnormWeight_def, linearShepardWeight_def, linearShepardWeight_def]
  simp_rw [hshift]

private lemma sum_wenoUnnormWeight_pos_of_nonneg {N n : ℕ} {ω : ℝ → ℝ} (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hω : ∀ j : Fin N, 0 ≤ shiftedWeight ω h (nodes j) x)
    (hsum : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 < eps + ind j) :
    0 < ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x := by
  have hshift : ∀ j : Fin N,
      shiftedWeight (fun r ↦ max (ω r) 0) h (nodes j) x = shiftedWeight ω h (nodes j) x :=
    fun j ↦ by
      have hj := hω j
      rw [shiftedWeight_def] at hj ⊢
      exact max_eq_left hj
  have hsum' : 0 < ∑ j : Fin N, shiftedWeight (fun r ↦ max (ω r) 0) h (nodes j) x := by
    simpa only [hshift] using hsum
  have hpos' := sum_wenoUnnormWeight_pos (fun r ↦ le_max_right (ω r) 0) h nodes t x hsum' hind
  refine hpos'.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact wenoUnnormWeight_congr_nonneg h nodes t x hω j

private lemma wenoWeight_nonneg_of_nonneg {N n : ℕ} {ω : ℝ → ℝ} (h : ℝ)
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {ind : Fin N → ℝ} {eps : ℝ} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hω : ∀ j : Fin N, 0 ≤ shiftedWeight ω h (nodes j) x)
    (hind : ∀ j : Fin N, 0 ≤ eps + ind j) (i : Fin N) :
    0 ≤ wenoWeight ω h nodes ind eps t i x := by
  have hw' := wenoWeight_nonneg (fun r ↦ le_max_right (ω r) 0) h nodes t hind i x
  refine hw'.trans_eq ?_
  rw [wenoWeight_def, wenoWeight_def]
  simp_rw [wenoUnnormWeight_congr_nonneg h nodes t x hω]

private lemma wenoShepardInterp_sub_le_at {N n : ℕ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {c h : ℝ} (hh : 0 < h)
    {ω : ℝ → ℝ} (hω_supp : ∀ r, c < r → ω r = 0)
    {ind : Fin N → ℝ} {eps : ℝ} (hind : ∀ j : Fin N, 0 < eps + ind j)
    (t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hω_x : ∀ j : Fin N, 0 ≤ shiftedWeight ω h (nodes j) x)
    (hsum_x : 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hlip_x : ∀ i : Fin N, |f (nodes i) - f x| ≤ L * ‖nodes i - x‖) :
    |wenoShepardInterp ω h nodes ind eps t f x - f x| ≤ c * L * h := by
  have hunnorm_pos : 0 < ∑ j : Fin N, wenoUnnormWeight ω h nodes ind eps t j x :=
    sum_wenoUnnormWeight_pos_of_nonneg h nodes t x hω_x hsum_x hind
  rw [wenoShepardInterp_sub_eq_sum ω h nodes ind eps t f x hunnorm_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin N,
      |wenoWeight ω h nodes ind eps t i x * (f (nodes i) - f x)| ≤
        wenoWeight ω h nodes ind eps t i x * (c * L * h) := by
    intro i
    have hw_nonneg : 0 ≤ wenoWeight ω h nodes ind eps t i x :=
      wenoWeight_nonneg_of_nonneg h nodes t x hω_x (fun j ↦ (hind j).le) i
    rw [abs_mul, abs_of_nonneg hw_nonneg]
    by_cases hzero : shiftedWeight ω h (nodes i) x = 0
    · rw [wenoWeight_eq_zero_of_shiftedWeight_eq_zero ω h nodes ind eps t i x hzero,
        zero_mul, zero_mul]
    · have hdiv_le : ‖nodes i - x‖ / h ≤ c := by
        by_contra hgt
        apply hzero
        rw [shiftedWeight_def]
        exact hω_supp _ (lt_of_not_ge hgt)
      have hdist_le : ‖nodes i - x‖ ≤ c * h := (div_le_iff₀ hh).mp hdiv_le
      have hf_le : |f (nodes i) - f x| ≤ c * L * h := calc
        |f (nodes i) - f x| ≤ L * ‖nodes i - x‖ := hlip_x i
        _ ≤ L * (c * h) := mul_le_mul_of_nonneg_left hdist_le hL_nonneg
        _ = c * L * h := by ring
      exact mul_le_mul_of_nonneg_left hf_le hw_nonneg
  calc ∑ i : Fin N, |wenoWeight ω h nodes ind eps t i x * (f (nodes i) - f x)|
      ≤ ∑ i : Fin N, wenoWeight ω h nodes ind eps t i x * (c * L * h) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin N, wenoWeight ω h nodes ind eps t i x) * (c * L * h) :=
        (Finset.sum_mul _ _ _).symm
    _ = c * L * h := by
        rw [sum_wenoWeight_eq_one ω h nodes ind eps t x hunnorm_pos, one_mul]

private lemma sum_shiftedWeight_pos_closure_of_fillDistance {N n : ℕ} {ω : ℝ → ℝ}
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    (hω_nonneg : ∀ r, 0 ≤ r → 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r) :
    ∀ x ∈ closure Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x := by
  have hne_N : Nonempty (Fin N) := by
    by_contra hempty
    have hrange : Set.range nodes = ∅ :=
      Set.range_eq_empty_iff.mpr ⟨fun j ↦ hempty ⟨j⟩⟩
    have hh0 : h = 0 := by rw [hh, hrange, Metric.fillDistance_empty_left]
    linarith
  have hinf_closure : ∀ x ∈ closure Ω, Metric.infDist x (Set.range nodes) ≤ h := by
    have hsub : Ω ⊆ {y : EuclideanSpace ℝ (Fin n) | Metric.infDist y (Set.range nodes) ≤ h} :=
      fun y hy ↦ (Metric.fillDistance_le_iff hΩ_ne hΩ_bdd).mp hh.symm.le y hy
    have hclosed : IsClosed
        {y : EuclideanSpace ℝ (Fin n) | Metric.infDist y (Set.range nodes) ≤ h} :=
      isClosed_Iic.preimage (Metric.continuous_infDist_pt (Set.range nodes))
    exact closure_minimal hsub hclosed
  intro x hx
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ dist x (nodes j))
    Finset.univ_nonempty
  have hdist_le : dist x (nodes j₀) ≤ h := by
    have hle_inf : dist x (nodes j₀) ≤ Metric.infDist x (Set.range nodes) :=
      (Metric.le_infDist (Set.range_nonempty nodes)).mpr (by
        rintro _ ⟨j, rfl⟩
        exact hj₀ j (Finset.mem_univ j))
    exact hle_inf.trans (hinf_closure x hx)
  have hmem : ‖nodes j₀ - x‖ / h ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (norm_nonneg _) hh_pos.le, (div_le_one hh_pos).mpr ?_⟩
    simpa only [dist_eq_norm, norm_sub_rev] using hdist_le
  have hpos_j₀ : 0 < shiftedWeight ω h (nodes j₀) x := by
    rw [shiftedWeight_def]
    exact hω_pos _ hmem
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ shiftedWeight ω h (nodes j) x := fun j _ ↦ by
    rw [shiftedWeight_def]
    exact hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le)
  exact lt_of_lt_of_le hpos_j₀ (Finset.single_le_sum hnonneg (Finset.mem_univ j₀))

/-- Pointwise $O(h)$ accuracy bound on a convex domain $\Omega$ containing all nodes, given a
uniform bound $\sup_{y \in \Omega} \|D_\Omega f(y)\| \le M_1$ and support of $\omega$ contained in
$(-\infty, c]$:
$|\mathcal{I}_{\mathrm{WENO-S}}(x) - f(x)| \le c M_1 h$ for all $x \in \Omega$. -/
theorem wenoShepardInterp_sub_le_of_fderiv {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_conv : Convex ℝ Ω)
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} (hnodes : ∀ i, nodes i ∈ Ω)
    {c h : ℝ} (hh : 0 < h) {ω : ℝ → ℝ}
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_supp : ∀ r, c < r → ω r = 0)
    (hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    {ind : Fin N → ℝ} {eps : ℝ} (hind : ∀ j : Fin N, 0 < eps + ind j)
    (t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : DifferentiableOn ℝ f Ω)
    {M₁ : ℝ} (hM₁ : ∀ y ∈ Ω, ‖fderivWithin ℝ f Ω y‖ ≤ M₁) :
    ∀ x ∈ Ω, |wenoShepardInterp ω h nodes ind eps t f x - f x| ≤ c * M₁ * h := by
  intro x hx
  have hM₁_nonneg : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ x hx)
  refine wenoShepardInterp_sub_le_at hh hω_supp hind t
    (fun _ ↦ hω_nonneg _) (hsum_pos x hx) hM₁_nonneg fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using
    hΩ_conv.norm_image_sub_le_of_norm_fderivWithin_le hf_diff hM₁ hx (hnodes i)

/-- Operator-norm bound $\|D_\Omega f(y)\| \le \sqrt{n}\, M_1$ on an open set $\Omega$ from
coordinate partial derivative bounds $|\partial_k f(y)| \le M_1$ ($k \in \mathrm{Fin}\, n$). -/
theorem norm_fderivWithin_le_of_coordinateDeriv {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M₁ : ℝ} (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ y ∈ Ω, ∀ k : Fin n, |TauCeti.coordinateDeriv [k] f y| ≤ M₁) :
    ∀ y ∈ Ω, ‖fderivWithin ℝ f Ω y‖ ≤ Real.sqrt n * M₁ := by
  intro y hy
  rw [fderivWithin_of_isOpen hΩ_open hy]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg n) hM₁_nonneg)
    fun v ↦ ?_
  rw [Real.norm_eq_abs, (fderiv ℝ f y).apply_eq_sum_single v]
  have hcoord : ∀ k : Fin n,
      v k • fderiv ℝ f y (EuclideanSpace.single k 1) =
        v k * TauCeti.coordinateDeriv [k] f y := fun k ↦ by
    rw [smul_eq_mul, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  simp_rw [hcoord]
  have habs : |∑ k : Fin n, v k * TauCeti.coordinateDeriv [k] f y| ≤
      M₁ * ∑ k : Fin n, (1 : ℝ) * |v k| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, one_mul, mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hM₁ y hy k) (abs_nonneg _)
  have hcs : (∑ k : Fin n, (1 : ℝ) * |v k|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ |v k|)
    have hones : ∑ _k : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
    have hnorm : ∑ k : Fin n, |v k| ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq v, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs]
    rwa [hones, hnorm] at hsq
  have hsqrt : ∑ k : Fin n, (1 : ℝ) * |v k| ≤ Real.sqrt n * ‖v‖ := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg zero_le_one (abs_nonneg _))]
    refine (Real.sqrt_le_sqrt hcs).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg v)]
  calc |∑ k : Fin n, v k * TauCeti.coordinateDeriv [k] f y|
      ≤ M₁ * ∑ k : Fin n, (1 : ℝ) * |v k| := habs
    _ ≤ M₁ * (Real.sqrt n * ‖v‖) := mul_le_mul_of_nonneg_left hsqrt hM₁_nonneg
    _ = Real.sqrt n * M₁ * ‖v‖ := by ring

/-- Pointwise $O(h)$ accuracy bound on an open convex domain $\Omega$ containing all nodes in terms
of uniform bounds $|\partial_k f(y)| \le M_1$ on first-order coordinate derivatives:
$|\mathcal{I}_{\mathrm{WENO-S}}(x) - f(x)| \le c \sqrt{n}\, M_1 h$ for all $x \in \Omega$. -/
theorem wenoShepardInterp_sub_le_of_coordinateDeriv {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} (hnodes : ∀ i, nodes i ∈ Ω)
    {c h : ℝ} (hh : 0 < h) {ω : ℝ → ℝ}
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_supp : ∀ r, c < r → ω r = 0)
    (hsum_pos : ∀ x ∈ Ω, 0 < ∑ j : Fin N, shiftedWeight ω h (nodes j) x)
    {ind : Fin N → ℝ} {eps : ℝ} (hind : ∀ j : Fin N, 0 < eps + ind j)
    (t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : DifferentiableOn ℝ f Ω)
    {M₁ : ℝ} (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ y ∈ Ω, ∀ k : Fin n, |TauCeti.coordinateDeriv [k] f y| ≤ M₁) :
    ∀ x ∈ Ω, |wenoShepardInterp ω h nodes ind eps t f x - f x| ≤ c * Real.sqrt n * M₁ * h := by
  intro x hx
  have hbound := wenoShepardInterp_sub_le_of_fderiv hΩ_conv hnodes hh hω_nonneg hω_supp hsum_pos
    hind t hf_diff (norm_fderivWithin_le_of_coordinateDeriv hΩ_open hM₁_nonneg hM₁) x hx
  simpa only [mul_assoc] using hbound

/-- First-order $O(h)$ accuracy on an open bounded convex domain $\Omega$ scaled by the fill
distance $h = h_{X,\Omega} > 0$, using smoothness indicators `smoothnessIndicator nodes δ f` and
compactly supported $\omega$ vanishing on $(c, \infty)$ with $\omega > 0$ on $[0, 1]$. -/
theorem wenoShepardInterp_sub_le_of_fillDistance {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} (hnodes : ∀ i, nodes i ∈ Ω)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    {c : ℝ} {ω : ℝ → ℝ}
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r)
    (hω_supp : ∀ r, c < r → ω r = 0)
    {eps : ℝ} (heps : 0 < eps) (δ t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : DifferentiableOn ℝ f Ω)
    {M₁ : ℝ} (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ y ∈ Ω, ∀ k : Fin n, |TauCeti.coordinateDeriv [k] f y| ≤ M₁) :
    ∀ x ∈ Ω,
      |wenoShepardInterp ω h nodes (smoothnessIndicator nodes δ f) eps t f x - f x| ≤
        c * Real.sqrt n * M₁ * h := by
  intro x hx
  have hsum := sum_shiftedWeight_pos_of_fillDistance
    hΩ_bdd ⟨x, hx⟩ hh hh_pos hω_nonneg hω_pos
  exact wenoShepardInterp_sub_le_of_coordinateDeriv hΩ_open hΩ_conv hnodes hh_pos
    hω_nonneg hω_supp hsum
    (fun j ↦ add_pos_of_pos_of_nonneg heps (smoothnessIndicator_nonneg nodes δ f j))
    t hf_diff hM₁_nonneg hM₁ x hx

private lemma wenoShepardInterp_sub_le_of_fillDistance_closure_nonnegOn {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} (hnodes : ∀ i, nodes i ∈ Ω)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    {c : ℝ} {ω : ℝ → ℝ}
    (hω_nonneg : ∀ r, 0 ≤ r → 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r)
    (hω_supp : ∀ r, c < r → ω r = 0)
    {eps : ℝ} (heps : 0 < eps) (δ t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_diff : DifferentiableOn ℝ f Ω)
    {M₁ : ℝ} (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ y ∈ Ω, ∀ k : Fin n, |TauCeti.coordinateDeriv [k] f y| ≤ M₁) :
    ∀ x ∈ closure Ω,
      |wenoShepardInterp ω h nodes (smoothnessIndicator nodes δ f) eps t f x - f x| ≤
        c * Real.sqrt n * M₁ * h := by
  intro x hx
  set L : ℝ := Real.sqrt n * M₁
  have hL_nonneg : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg n) hM₁_nonneg
  have hfd_bound := norm_fderivWithin_le_of_coordinateDeriv hΩ_open hM₁_nonneg hM₁
  have hsum_x := sum_shiftedWeight_pos_closure_of_fillDistance
    hΩ_bdd hΩ_ne hh hh_pos hω_nonneg hω_pos x hx
  have hω_x : ∀ j : Fin N, 0 ≤ shiftedWeight ω h (nodes j) x := fun j ↦ by
    rw [shiftedWeight_def]
    exact hω_nonneg _ (div_nonneg (norm_nonneg _) hh_pos.le)
  have hlip_x : ∀ i : Fin N, |f (nodes i) - f x| ≤ L * ‖nodes i - x‖ := by
    intro i
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hf_cont x hx) (ε / 2)
      (half_pos hε)
    set δ₂ : ℝ := (ε / 2) / (L + 1)
    have hδ₂_pos : 0 < δ₂ := div_pos (half_pos hε) (by positivity)
    have hLδ₂ : L * δ₂ ≤ ε / 2 := by
      have hle : L ≤ L + 1 := le_add_of_nonneg_right zero_le_one
      calc L * δ₂ ≤ (L + 1) * ((ε / 2) / (L + 1)) :=
            mul_le_mul_of_nonneg_right hle hδ₂_pos.le
        _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
    obtain ⟨y, hyΩ, hy_dist⟩ := Metric.mem_closure_iff.mp hx (min δ₁ δ₂) (lt_min hδ₁_pos hδ₂_pos)
    have hyx_lt₁ : dist y x < δ₁ := by
      rw [dist_comm]
      exact lt_of_lt_of_le hy_dist (min_le_left _ _)
    have hxy_lt₂ : ‖x - y‖ < δ₂ := by
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le hy_dist (min_le_right _ _)
    have hfy_x : |f y - f x| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ₁ (subset_closure hyΩ) hyx_lt₁
    have hf_iy : |f (nodes i) - f y| ≤ L * ‖nodes i - y‖ := by
      simpa only [Real.norm_eq_abs] using
        hΩ_conv.norm_image_sub_le_of_norm_fderivWithin_le hf_diff hfd_bound hyΩ (hnodes i)
    have hnorm_tri : ‖nodes i - y‖ ≤ ‖nodes i - x‖ + δ₂ := by
      rw [← sub_add_sub_cancel (nodes i) x y]
      exact (norm_add_le _ _).trans (by gcongr)
    have hf_ix : |f (nodes i) - f y| ≤ L * (‖nodes i - x‖ + δ₂) :=
      hf_iy.trans (mul_le_mul_of_nonneg_left hnorm_tri hL_nonneg)
    have hsub_eq : f (nodes i) - f x = (f (nodes i) - f y) + (f y - f x) :=
      (sub_add_sub_cancel _ _ _).symm
    calc |f (nodes i) - f x|
        = |(f (nodes i) - f y) + (f y - f x)| := by rw [hsub_eq]
      _ ≤ |f (nodes i) - f y| + |f y - f x| := abs_add_le _ _
      _ ≤ L * (‖nodes i - x‖ + δ₂) + ε / 2 := by gcongr
      _ = L * ‖nodes i - x‖ + (L * δ₂ + ε / 2) := by ring
      _ ≤ L * ‖nodes i - x‖ + (ε / 2 + ε / 2) := by gcongr
      _ = L * ‖nodes i - x‖ + ε := by ring
  have hbound := wenoShepardInterp_sub_le_at hh_pos hω_supp
    (fun j ↦ add_pos_of_pos_of_nonneg heps (smoothnessIndicator_nonneg nodes δ f j))
    t hω_x hsum_x hL_nonneg hlip_x
  simpa only [L, mul_assoc] using hbound

/-- Extension of the fill-distance $O(h)$ accuracy bound to all points $x \in \overline{\Omega}$
when $f$ is continuous on $\overline{\Omega}$ and $\Omega$ is nonempty:
$|\mathcal{I}_{\mathrm{WENO-S}}(x) - f(x)| \le c \sqrt{n}\, M_1 h$ for all
$x \in \overline{\Omega}$. -/
theorem wenoShepardInterp_sub_le_of_fillDistance_closure {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} (hnodes : ∀ i, nodes i ∈ Ω)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    {c : ℝ} {ω : ℝ → ℝ}
    (hω_nonneg : ∀ r, 0 ≤ ω r) (hω_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < ω r)
    (hω_supp : ∀ r, c < r → ω r = 0)
    {eps : ℝ} (heps : 0 < eps) (δ t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_diff : DifferentiableOn ℝ f Ω)
    {M₁ : ℝ} (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ y ∈ Ω, ∀ k : Fin n, |TauCeti.coordinateDeriv [k] f y| ≤ M₁) :
    ∀ x ∈ closure Ω,
      |wenoShepardInterp ω h nodes (smoothnessIndicator nodes δ f) eps t f x - f x| ≤
        c * Real.sqrt n * M₁ * h :=
  wenoShepardInterp_sub_le_of_fillDistance_closure_nonnegOn hΩ_open hΩ_bdd hΩ_conv hΩ_ne
    hnodes hh hh_pos (fun r _ ↦ hω_nonneg r) hω_pos hω_supp heps δ t hf_cont hf_diff
    hM₁_nonneg hM₁

/-- First-order $O(h)$ accuracy across $\overline{\Omega}$ for the WENO-Shepard operator with
Wendland's $C^2$ weight $\omega_{\mathrm{W2}}$ ($0 < \varepsilon_W < 1$), with support parameter
$c = 1 / \varepsilon_W$. -/
theorem wenoShepardInterp_wendlandW2_sub_le {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} (hnodes : ∀ i, nodes i ∈ Ω)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    {epsW eps : ℝ} (hepsW_pos : 0 < epsW) (hepsW_lt : epsW < 1) (heps : 0 < eps)
    (δ t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_diff : DifferentiableOn ℝ f Ω)
    {M₁ : ℝ} (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ y ∈ Ω, ∀ k : Fin n, |TauCeti.coordinateDeriv [k] f y| ≤ M₁) :
    ∀ x ∈ closure Ω,
      |wenoShepardInterp (wendlandW2 epsW) h nodes
          (smoothnessIndicator nodes δ f) eps t f x - f x| ≤
        (1 / epsW) * Real.sqrt n * M₁ * h := by
  refine wenoShepardInterp_sub_le_of_fillDistance_closure_nonnegOn
    hΩ_open hΩ_bdd hΩ_conv hΩ_ne hnodes hh hh_pos
    (fun _ hr ↦ wendlandW2_nonneg hepsW_pos.le hr)
    (fun r hr ↦ wendlandW2_pos hepsW_pos.le hr.1
      (by nlinarith [hr.1, hr.2, hepsW_pos, hepsW_lt]))
    (fun r hr ↦ wendlandW2_of_one_le ((div_lt_iff₀' hepsW_pos).mp hr).le)
    heps δ t hf_cont hf_diff hM₁_nonneg hM₁

/-- First-order $O(h)$ accuracy across $\overline{\Omega}$ for the WENO-Shepard operator with
Wendland's $C^4$ weight $\omega_{\mathrm{W4}}$ ($0 < \varepsilon_W < 1$), with support parameter
$c = 1 / \varepsilon_W$. -/
theorem wenoShepardInterp_wendlandW4_sub_le {N n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {nodes : Fin N → EuclideanSpace ℝ (Fin n)} (hnodes : ∀ i, nodes i ∈ Ω)
    {h : ℝ} (hh : h = Metric.fillDistance (Set.range nodes) Ω) (hh_pos : 0 < h)
    {epsW eps : ℝ} (hepsW_pos : 0 < epsW) (hepsW_lt : epsW < 1) (heps : 0 < eps)
    (δ t : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_diff : DifferentiableOn ℝ f Ω)
    {M₁ : ℝ} (hM₁_nonneg : 0 ≤ M₁)
    (hM₁ : ∀ y ∈ Ω, ∀ k : Fin n, |TauCeti.coordinateDeriv [k] f y| ≤ M₁) :
    ∀ x ∈ closure Ω,
      |wenoShepardInterp (wendlandW4 epsW) h nodes
          (smoothnessIndicator nodes δ f) eps t f x - f x| ≤
        (1 / epsW) * Real.sqrt n * M₁ * h := by
  refine wenoShepardInterp_sub_le_of_fillDistance_closure_nonnegOn
    hΩ_open hΩ_bdd hΩ_conv hΩ_ne hnodes hh hh_pos
    (fun _ hr ↦ wendlandW4_nonneg hepsW_pos.le hr)
    (fun r hr ↦ wendlandW4_pos hepsW_pos.le hr.1
      (by nlinarith [hr.1, hr.2, hepsW_pos, hepsW_lt]))
    (fun r hr ↦ wendlandW4_of_one_le ((div_lt_iff₀' hepsW_pos).mp hr).le)
    heps δ t hf_cont hf_diff hM₁_nonneg hM₁

end Accuracy

end Papers.arxiv_2412_02286
