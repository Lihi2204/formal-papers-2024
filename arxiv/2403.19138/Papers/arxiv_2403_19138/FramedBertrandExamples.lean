module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nozomi Nakatsuyama, Masatomo Takahashi, "Bertrand types of regular curves and Bertrand framed
curves in the Euclidean 3-space", arXiv:2403.19138 (v1), https://arxiv.org/abs/2403.19138v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_19138.FramedBertrand
public import Papers.arxiv_2403_19138.FramedBertrandTypes
public import Papers.arxiv_2403_19138.FramedBertrandTypesNu

import PaperLib.Geometry.DifferentialGeometry.FramedCurve.Rigidity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Examples of Bertrand Framed Curves

Formalization of the two concrete families of Bertrand framed curves closing Section 4 of
Nakatsuyama and Takahashi, *Bertrand types of regular curves and Bertrand framed curves in the
Euclidean 3-space* (`arXiv:2403.19138v1`), stated on canonical Euclidean 3-space, interval
framed-curve, and spherical Legendre carriers under standard Lean axioms:

- **Trigonometric framed curve family on $[0, 2\pi)$** (`main.tex` lines 1707–1740): explicit
  base curve $\gamma$ and orthonormal normal fields $(\nu_1, \nu_2)$ parametrized by
  $p, q \in \mathbb{R} \setminus \{0\}$ with $q \neq \pm\sqrt{1 + p^2}$, verification of
  $\mu(t) = \frac{1}{\sqrt{1 + p^2}}(-p\cos\sqrt{1 + p^2}t, -p\sin\sqrt{1 + p^2}t, 1)$ and
  curvature $(0, p\cos t, p\sin t, \sin qt)$, angle choices $\theta(t) = n\pi$,
  $\theta(t) = \pi/2 + n\pi$, and $\theta(t) = \pi/2 + n\pi - t$ realizing the
  $(\nu_1, \overline{\nu}_1)$-, $(\nu_1, \overline{\nu}_2)$-, $(\nu_2, \overline{\nu}_1)$-,
  $(\nu_2, \overline{\nu}_2)$-, $(\mu, \overline{\nu}_1)$-, and $(\mu, \overline{\nu}_2)$-Bertrand
  framed types, and specialization $q = 2$, $p \neq 0, \pm\sqrt{3}$ with
  $\lambda(t) = -(2/p)\sin t$ and $\lambda(t) = -(2/p)\cos t$ realizing the
  $(\nu_1, \overline{\mu})$- and $(\nu_2, \overline{\mu})$-Bertrand framed types.
- **Spherical Legendre framed curves** (`main.tex` lines 1765–1798): for any spherical Legendre
  curve $(\gamma, \nu) : I \to \Delta$ with spherical curvatures $(m, n)$, the canonical framed
  embedding $(\gamma, \gamma, \nu)$ has curvature $(0, m, n, m)$ and is simultaneously a
  $(\nu_1, \overline{\nu}_1)$-, $(\nu_1, \overline{\nu}_2)$-, $(\nu_2, \overline{\nu}_1)$-,
  $(\nu_2, \overline{\nu}_2)$-, and (with $\lambda = -1$) $(\nu_1, \overline{\mu})$-Bertrand
  framed curve, while the swapped embedding $(\gamma, \nu, \gamma)$ has curvature
  $(0, -n, -m, -m)$ and is simultaneously a $(\nu_1, \overline{\nu}_1)$-,
  $(\nu_1, \overline{\nu}_2)$-, $(\nu_2, \overline{\nu}_1)$-, $(\nu_2, \overline{\nu}_2)$-, and
  (with $\lambda = -1$) $(\nu_2, \overline{\mu})$-Bertrand framed curve.

## Main declarations

- `Papers.arxiv_2403_19138.trigFramedBase`, `Papers.arxiv_2403_19138.trigFramedNu1`,
  `Papers.arxiv_2403_19138.trigFramedNu2`
- `Papers.arxiv_2403_19138.framedMu_trigFramed`,
  `Papers.arxiv_2403_19138.isFramedCurveOn_trigFramed`,
  `Papers.arxiv_2403_19138.isFramedCurveOn_trigFramed_Ico`
- `Papers.arxiv_2403_19138.trigFramed_bertrand_types_Ico`,
  `Papers.arxiv_2403_19138.trigFramed_q_two_nu1_mu_and_nu2_mu_Ico`,
  `Papers.arxiv_2403_19138.trigFramed_one_two_all_eight_types_and_not_mu_mu`
- `Papers.arxiv_2403_19138.sphericalLegendre_self_bertrand_types`,
  `Papers.arxiv_2403_19138.sphericalLegendre_swap_bertrand_types`,
  `Papers.arxiv_2403_19138.exists_sphericalLegendre_bertrand_of_curvatures`

## Source correspondence

Corresponds to Section 4 (`main.tex` lines 1705–1799) of `arXiv:2403.19138v1`:
- Unlabelled Example (`main.tex` lines 1707–1740): `trigFramedBase`, `trigFramedNu1`,
  `trigFramedNu2`, `framedMu_trigFramed`, `isFramedCurveOn_trigFramed_Ico`,
  `trigFramed_bertrand_types_Ico`, `trigFramed_q_two_nu1_mu_and_nu2_mu_Ico`
- Unlabelled Example on Spherical Legendre curves (`main.tex` lines 1765–1798):
  `sphericalLegendre_self_bertrand_types`, `sphericalLegendre_swap_bertrand_types`,
  `exists_sphericalLegendre_bertrand_of_curvatures`

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_19138

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Private Calculus and Trigonometric Helpers -/

section Helpers

private lemma inner_vec3_ex (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_eq_one_of_sq_ex {a₀ a₁ a₂ : ℝ} (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, inner_vec3_ex]
  linarith

private lemma hasDerivAt_vec3_ex {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private lemma isNontrivialInterval_Ico_two_pi :
    IsNontrivialInterval (Ico (0 : ℝ) (2 * Real.pi)) := by
  rw [isNontrivialInterval_iff]
  refine ⟨convex_Ico 0 (2 * Real.pi), ⟨0, ?_, Real.pi, ?_, Real.pi_ne_zero.symm⟩⟩
  · exact ⟨le_refl 0, by linarith [Real.pi_pos]⟩
  · exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

private lemma sqrt_one_add_sq_gt_one {p : ℝ} (hp : p ≠ 0) : 1 < √(1 + p ^ 2) := by
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ < √(1 + p ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by linarith)

private lemma one_add_sqrt_ne_zero (p : ℝ) : 1 + √(1 + p ^ 2) ≠ 0 := by
  have hpos : 0 < √(1 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  linarith

private lemma one_sub_sqrt_ne_zero {p : ℝ} (hp : p ≠ 0) : 1 - √(1 + p ^ 2) ≠ 0 := by
  have hgt := sqrt_one_add_sq_gt_one hp
  linarith

private lemma sq_sqrt_one_add_sq (p : ℝ) : √(1 + p ^ 2) ^ 2 = 1 + p ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Auxiliary unrotated first unit normal vector `e₁(t) = (-sin(s t), cos(s t), 0)` where
`s = √(1 + p²)`. -/
private def trigBaseE1 (p t : ℝ) : ℝ³ :=
  toLp 2 ![-Real.sin (√(1 + p ^ 2) * t), Real.cos (√(1 + p ^ 2) * t), 0]

/-- Auxiliary unrotated second unit normal vector
`e₂(t) = (-cos(s t)/s, -sin(s t)/s, -p/s)` where `s = √(1 + p²)`. -/
private def trigBaseE2 (p t : ℝ) : ℝ³ :=
  toLp 2 ![-Real.cos (√(1 + p ^ 2) * t) / √(1 + p ^ 2),
    -Real.sin (√(1 + p ^ 2) * t) / √(1 + p ^ 2), -p / √(1 + p ^ 2)]

private lemma denseNonzeroOn_of_not_eq_zero_on_ball {I : Set ℝ} {f : ℝ → ℝ}
    (h : ∀ t₀ ∈ I, ∀ r > 0, ∃ t ∈ Metric.ball t₀ r ∩ I, f t ≠ 0) :
    DenseNonzeroOn I f := by
  rw [denseNonzeroOn_iff]
  intro t₀ ht₀
  rw [mem_closure_iff]
  intro U hU ht₀U
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀U
  obtain ⟨t, ⟨htb, htI⟩, hft⟩ := h t₀ ht₀ r hr
  exact ⟨t, hball htb, htI, hft⟩

/-- Any function `f` differentiable on a nontrivial interval `I` satisfying
`c₁ * f(t)² + c₂ * (f'_I(t))² = 1` on `I` cannot vanish on a relative neighborhood of any point of
`I`, hence is densely nonzero on `I`. -/
private lemma denseNonzeroOn_of_sq_add_deriv_sq_eq_one {I : Set ℝ} (hI : IsNontrivialInterval I)
    {f df : ℝ → ℝ} {c₁ c₂ : ℝ} (hd : ∀ t ∈ I, HasDerivWithinAt f (df t) I t)
    (hsq : ∀ t ∈ I, c₁ * f t ^ 2 + c₂ * df t ^ 2 = 1) :
    DenseNonzeroOn I f := by
  refine denseNonzeroOn_of_not_eq_zero_on_ball fun t₀ ht₀ r hr ↦ ?_
  by_contra! hall
  obtain ⟨t₁, ht₁, hne⟩ : ∃ t₁ ∈ I, t₁ ≠ t₀ := by
    rw [isNontrivialInterval_iff] at hI
    rcases hI.2 with ⟨x, hx, y, hy, hxy⟩
    by_cases hxt : x = t₀
    · exact ⟨y, hy, fun hyt ↦ hxy (hxt.trans hyt.symm)⟩
    · exact ⟨x, hx, hxt⟩
  let δ := min (r / 2) |t₁ - t₀|
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (abs_pos.mpr (sub_ne_zero.mpr hne))
  let s := t₀ + (δ / 2 / |t₁ - t₀|) * (t₁ - t₀)
  have hcoef_nonneg : 0 ≤ δ / 2 / |t₁ - t₀| := by positivity
  have hcoef_le_one : δ / 2 / |t₁ - t₀| ≤ 1 := by
    rw [div_le_one (abs_pos.mpr (sub_ne_zero.mpr hne))]
    linarith [min_le_right (r / 2) |t₁ - t₀|]
  have hs_mem_I : s ∈ I := by
    have hconv := (isNontrivialInterval_iff.mp hI).1
    have heq : s = (1 - δ / 2 / |t₁ - t₀|) * t₀ + (δ / 2 / |t₁ - t₀|) * t₁ := by ring
    rw [heq]
    exact hconv ht₀ ht₁ (sub_nonneg.mpr hcoef_le_one) hcoef_nonneg (by ring)
  have hs_dist : |s - t₀| = δ / 2 := by
    have habs_ne : |t₁ - t₀| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'
    have hsub : s - t₀ = (δ / 2 / |t₁ - t₀|) * (t₁ - t₀) := by dsimp only [s]; ring
    rw [hsub, abs_mul, abs_of_nonneg hcoef_nonneg]
    field_simp [habs_ne]
  have hs_ball : s ∈ Metric.ball t₀ (r / 2) := by
    rw [Metric.mem_ball, Real.dist_eq, hs_dist]
    linarith [min_le_left (r / 2) |t₁ - t₀|]
  have hnhds : Metric.ball t₀ r ∩ I ∈ 𝓝[I] s := by
    refine Filter.inter_mem ?_ self_mem_nhdsWithin
    exact nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (by linarith) hs_ball))
  have hdf0_has : HasDerivWithinAt f 0 I s :=
    (hasDerivWithinAt_const s I (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun x hx ↦ hall x hx)
      (hall s ⟨Metric.ball_subset_ball (by linarith) hs_ball, hs_mem_I⟩)
  have hdf_zero : df s = 0 :=
    ((hd s hs_mem_I).derivWithin (hI.uniqueDiffOn s hs_mem_I)).symm.trans
      (hdf0_has.derivWithin (hI.uniqueDiffOn s hs_mem_I))
  have hf_zero : f s = 0 := hall s ⟨Metric.ball_subset_ball (by linarith) hs_ball, hs_mem_I⟩
  have h1 := hsq s hs_mem_I
  rw [hf_zero, hdf_zero] at h1
  norm_num at h1

end Helpers

/-! ### 2. Trigonometric Framed Curve Family on `[0, 2π)` -/

/-- Base curve `γ(t)` of the trigonometric framed curve family parametrized by `p, q : ℝ`:
$$\gamma(t) = \frac{1}{\sqrt{1+p^2}}\Bigl(
  -\frac{p}{2}\Bigl(-\frac{\cos((q+\sqrt{1+p^2})t)}{q+\sqrt{1+p^2}}
    -\frac{\cos((q-\sqrt{1+p^2})t)}{q-\sqrt{1+p^2}}\Bigr),
  \frac{p}{2}\Bigl(\frac{\sin((q+\sqrt{1+p^2})t)}{q+\sqrt{1+p^2}}
    -\frac{\sin((q-\sqrt{1+p^2})t)}{q-\sqrt{1+p^2}}\Bigr),
  -\frac{1}{q}\cos(qt)\Bigr).$$ -/
def trigFramedBase (p q t : ℝ) : ℝ³ :=
  (1 / √(1 + p ^ 2)) • toLp 2 ![
    -(p / 2) * (-(1 / (q + √(1 + p ^ 2))) * Real.cos ((q + √(1 + p ^ 2)) * t) -
      (1 / (q - √(1 + p ^ 2))) * Real.cos ((q - √(1 + p ^ 2)) * t)),
    (p / 2) * ((1 / (q + √(1 + p ^ 2))) * Real.sin ((q + √(1 + p ^ 2)) * t) -
      (1 / (q - √(1 + p ^ 2))) * Real.sin ((q - √(1 + p ^ 2)) * t)),
    -(1 / q) * Real.cos (q * t)]

lemma trigFramedBase_def (p q t : ℝ) :
    trigFramedBase p q t =
      (1 / √(1 + p ^ 2)) • toLp 2 ![
        -(p / 2) * (-(1 / (q + √(1 + p ^ 2))) * Real.cos ((q + √(1 + p ^ 2)) * t) -
          (1 / (q - √(1 + p ^ 2))) * Real.cos ((q - √(1 + p ^ 2)) * t)),
        (p / 2) * ((1 / (q + √(1 + p ^ 2))) * Real.sin ((q + √(1 + p ^ 2)) * t) -
          (1 / (q - √(1 + p ^ 2))) * Real.sin ((q - √(1 + p ^ 2)) * t)),
        -(1 / q) * Real.cos (q * t)] := by rfl

/-- First normal vector field `ν₁(t)` of the trigonometric framed curve family parametrized by
`p : ℝ`. -/
def trigFramedNu1 (p t : ℝ) : ℝ³ :=
  (p / √(1 + p ^ 2)) • toLp 2 ![
    -(p / 2) * ((1 / (1 + √(1 + p ^ 2))) * Real.sin ((1 + √(1 + p ^ 2)) * t) +
      (1 / (1 - √(1 + p ^ 2))) * Real.sin ((1 - √(1 + p ^ 2)) * t)),
    (p / 2) * ((1 / (1 + √(1 + p ^ 2))) * Real.cos ((1 + √(1 + p ^ 2)) * t) -
      (1 / (1 - √(1 + p ^ 2))) * Real.cos ((1 - √(1 + p ^ 2)) * t)),
    Real.sin t]

lemma trigFramedNu1_def (p t : ℝ) :
    trigFramedNu1 p t =
      (p / √(1 + p ^ 2)) • toLp 2 ![
        -(p / 2) * ((1 / (1 + √(1 + p ^ 2))) * Real.sin ((1 + √(1 + p ^ 2)) * t) +
          (1 / (1 - √(1 + p ^ 2))) * Real.sin ((1 - √(1 + p ^ 2)) * t)),
        (p / 2) * ((1 / (1 + √(1 + p ^ 2))) * Real.cos ((1 + √(1 + p ^ 2)) * t) -
          (1 / (1 - √(1 + p ^ 2))) * Real.cos ((1 - √(1 + p ^ 2)) * t)),
        Real.sin t] := by rfl

/-- Second normal vector field `ν₂(t)` of the trigonometric framed curve family parametrized by
`p : ℝ`. -/
def trigFramedNu2 (p t : ℝ) : ℝ³ :=
  (p / √(1 + p ^ 2)) • toLp 2 ![
    -(p / 2) * (-(1 / (1 + √(1 + p ^ 2))) * Real.cos ((1 + √(1 + p ^ 2)) * t) -
      (1 / (1 - √(1 + p ^ 2))) * Real.cos ((1 - √(1 + p ^ 2)) * t)),
    (p / 2) * ((1 / (1 + √(1 + p ^ 2))) * Real.sin ((1 + √(1 + p ^ 2)) * t) -
      (1 / (1 - √(1 + p ^ 2))) * Real.sin ((1 - √(1 + p ^ 2)) * t)),
    -Real.cos t]

lemma trigFramedNu2_def (p t : ℝ) :
    trigFramedNu2 p t =
      (p / √(1 + p ^ 2)) • toLp 2 ![
        -(p / 2) * (-(1 / (1 + √(1 + p ^ 2))) * Real.cos ((1 + √(1 + p ^ 2)) * t) -
          (1 / (1 - √(1 + p ^ 2))) * Real.cos ((1 - √(1 + p ^ 2)) * t)),
        (p / 2) * ((1 / (1 + √(1 + p ^ 2))) * Real.sin ((1 + √(1 + p ^ 2)) * t) -
          (1 / (1 - √(1 + p ^ 2))) * Real.sin ((1 - √(1 + p ^ 2)) * t)),
        -Real.cos t] := by rfl

private lemma trigFramedNu1_eq_rotatedNu1 {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    trigFramedNu1 p t = rotatedNu1 id (trigBaseE1 p) (trigBaseE2 p) t := by
  set s := √(1 + p ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1p : 1 + s ≠ 0 := one_add_sqrt_ne_zero p
  have h1m : 1 - s ≠ 0 := one_sub_sqrt_ne_zero hp
  have hs2 : s ^ 2 = 1 + p ^ 2 := sq_sqrt_one_add_sq p
  have hprod : (1 + s) * (1 - s) = -p ^ 2 := by linear_combination -hs2
  have hsin_p : Real.sin ((1 + s) * t) =
      Real.sin t * Real.cos (s * t) + Real.cos t * Real.sin (s * t) := by
    rw [show (1 + s) * t = t + s * t by ring, Real.sin_add]
  have hsin_m : Real.sin ((1 - s) * t) =
      Real.sin t * Real.cos (s * t) - Real.cos t * Real.sin (s * t) := by
    rw [show (1 - s) * t = t - s * t by ring, Real.sin_sub]
  have hcos_p : Real.cos ((1 + s) * t) =
      Real.cos t * Real.cos (s * t) - Real.sin t * Real.sin (s * t) := by
    rw [show (1 + s) * t = t + s * t by ring, Real.cos_add]
  have hcos_m : Real.cos ((1 - s) * t) =
      Real.cos t * Real.cos (s * t) + Real.sin t * Real.sin (s * t) := by
    rw [show (1 - s) * t = t - s * t by ring, Real.cos_sub]
  ext i
  rw [rotatedNu1_def, trigFramedNu1_def]
  fin_cases i
  · dsimp only [trigBaseE1, trigBaseE2, id_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ofLp_toLp, Matrix.cons_val]
    change (p / s) * (-(p / 2) * ((1 / (1 + s)) * Real.sin ((1 + s) * t) +
        (1 / (1 - s)) * Real.sin ((1 - s) * t))) =
      Real.cos t * -Real.sin (s * t) - Real.sin t * (-Real.cos (s * t) / s)
    rw [hsin_p, hsin_m]
    field_simp [hs_ne, h1p, h1m]
    linear_combination
      -2 * (Real.sin t * Real.cos (s * t) - s * Real.cos t * Real.sin (s * t)) * hprod
  · dsimp only [trigBaseE1, trigBaseE2, id_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ofLp_toLp, Matrix.cons_val]
    change (p / s) * ((p / 2) * ((1 / (1 + s)) * Real.cos ((1 + s) * t) -
        (1 / (1 - s)) * Real.cos ((1 - s) * t))) =
      Real.cos t * Real.cos (s * t) - Real.sin t * (-Real.sin (s * t) / s)
    rw [hcos_p, hcos_m]
    field_simp [hs_ne, h1p, h1m]
    linear_combination
      -2 * (s * Real.cos t * Real.cos (s * t) + Real.sin t * Real.sin (s * t)) * hprod
  · dsimp only [trigBaseE1, trigBaseE2, id_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ofLp_toLp, Matrix.cons_val]
    change (p / s) * Real.sin t = Real.cos t * 0 - Real.sin t * (-p / s)
    ring

private lemma trigFramedNu2_eq_rotatedNu2 {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    trigFramedNu2 p t = rotatedNu2 id (trigBaseE1 p) (trigBaseE2 p) t := by
  set s := √(1 + p ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1p : 1 + s ≠ 0 := one_add_sqrt_ne_zero p
  have h1m : 1 - s ≠ 0 := one_sub_sqrt_ne_zero hp
  have hs2 : s ^ 2 = 1 + p ^ 2 := sq_sqrt_one_add_sq p
  have hprod : (1 + s) * (1 - s) = -p ^ 2 := by linear_combination -hs2
  have hsin_p : Real.sin ((1 + s) * t) =
      Real.sin t * Real.cos (s * t) + Real.cos t * Real.sin (s * t) := by
    rw [show (1 + s) * t = t + s * t by ring, Real.sin_add]
  have hsin_m : Real.sin ((1 - s) * t) =
      Real.sin t * Real.cos (s * t) - Real.cos t * Real.sin (s * t) := by
    rw [show (1 - s) * t = t - s * t by ring, Real.sin_sub]
  have hcos_p : Real.cos ((1 + s) * t) =
      Real.cos t * Real.cos (s * t) - Real.sin t * Real.sin (s * t) := by
    rw [show (1 + s) * t = t + s * t by ring, Real.cos_add]
  have hcos_m : Real.cos ((1 - s) * t) =
      Real.cos t * Real.cos (s * t) + Real.sin t * Real.sin (s * t) := by
    rw [show (1 - s) * t = t - s * t by ring, Real.cos_sub]
  ext i
  rw [rotatedNu2_def, trigFramedNu2_def]
  fin_cases i
  · dsimp only [trigBaseE1, trigBaseE2, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ofLp_toLp, Matrix.cons_val]
    change (p / s) * (-(p / 2) * (-(1 / (1 + s)) * Real.cos ((1 + s) * t) -
        (1 / (1 - s)) * Real.cos ((1 - s) * t))) =
      Real.sin t * -Real.sin (s * t) + Real.cos t * (-Real.cos (s * t) / s)
    rw [hcos_p, hcos_m]
    field_simp [hs_ne, h1p, h1m]
    linear_combination
      -2 * (-Real.cos t * Real.cos (s * t) - s * Real.sin t * Real.sin (s * t)) * hprod
  · dsimp only [trigBaseE1, trigBaseE2, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ofLp_toLp, Matrix.cons_val]
    change (p / s) * ((p / 2) * ((1 / (1 + s)) * Real.sin ((1 + s) * t) -
        (1 / (1 - s)) * Real.sin ((1 - s) * t))) =
      Real.sin t * Real.cos (s * t) + Real.cos t * (-Real.sin (s * t) / s)
    rw [hsin_p, hsin_m]
    field_simp [hs_ne, h1p, h1m]
    linear_combination
      -2 * (s * Real.sin t * Real.cos (s * t) - Real.cos t * Real.sin (s * t)) * hprod
  · dsimp only [trigBaseE1, trigBaseE2, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ofLp_toLp, Matrix.cons_val]
    change (p / s) * -Real.cos t = Real.sin t * 0 + Real.cos t * (-p / s)
    ring

private lemma framedMu_trigBaseE (p t : ℝ) :
    framedMu (trigBaseE1 p) (trigBaseE2 p) t =
      (1 / √(1 + p ^ 2)) • toLp 2
        ![-p * Real.cos (√(1 + p ^ 2) * t), -p * Real.sin (√(1 + p ^ 2) * t), 1] := by
  have hs_ne : √(1 + p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ext i
  fin_cases i
  · simp [framedMu_def, cross3_apply_zero, trigBaseE1, trigBaseE2]; ring
  · simp [framedMu_def, cross3_apply_one, trigBaseE1, trigBaseE2]; ring
  · simp [framedMu_def, cross3_apply_two, trigBaseE1, trigBaseE2]
    field_simp [hs_ne]
    linear_combination Real.sin_sq_add_cos_sq (√(1 + p ^ 2) * t)

/-- For any `p ≠ 0` and `t : ℝ`, the generalized tangent `μ(t) = ν₁(t) × ν₂(t)` of the
trigonometric framed curve family equals
`(1 / √(1 + p²)) • (-p cos(√(1 + p²) t), -p sin(√(1 + p²) t), 1)`. -/
theorem framedMu_trigFramed {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    framedMu (trigFramedNu1 p) (trigFramedNu2 p) t =
      (1 / √(1 + p ^ 2)) • toLp 2
        ![-p * Real.cos (√(1 + p ^ 2) * t), -p * Real.sin (√(1 + p ^ 2) * t), 1] := by
  rw [funext (trigFramedNu1_eq_rotatedNu1 hp), funext (trigFramedNu2_eq_rotatedNu2 hp),
    framedMu_rotated, framedMu_trigBaseE]

private lemma hasDerivAt_trigFramedBase {p q : ℝ} (hq : q ≠ 0)
    (hq_pos : q ≠ √(1 + p ^ 2)) (hq_neg : q ≠ -√(1 + p ^ 2)) (t : ℝ) :
    HasDerivAt (trigFramedBase p q)
      (Real.sin (q * t) • framedMu (trigBaseE1 p) (trigBaseE2 p) t) t := by
  set s := √(1 + p ^ 2)
  have hqp : q + s ≠ 0 := fun h ↦ hq_neg (by linarith)
  have hqm : q - s ≠ 0 := sub_ne_zero.mpr hq_pos
  have hd_cos_p : HasDerivAt (fun r ↦ -(1 / (q + s)) * Real.cos ((q + s) * r))
      (Real.sin ((q + s) * t)) t := by
    have h1 := ((Real.hasDerivAt_cos ((q + s) * t)).comp t
      ((hasDerivAt_id' t).const_mul (q + s))).const_mul (-(1 / (q + s)))
    refine h1.congr_deriv ?_
    field_simp [hqp]
  have hd_cos_m : HasDerivAt (fun r ↦ (1 / (q - s)) * Real.cos ((q - s) * r))
      (-Real.sin ((q - s) * t)) t := by
    have h1 := ((Real.hasDerivAt_cos ((q - s) * t)).comp t
      ((hasDerivAt_id' t).const_mul (q - s))).const_mul (1 / (q - s))
    refine h1.congr_deriv ?_
    field_simp [hqm]
  have hd0 : HasDerivAt
      (fun r ↦ -(p / 2) * (-(1 / (q + s)) * Real.cos ((q + s) * r) -
        (1 / (q - s)) * Real.cos ((q - s) * r)))
      (-p * Real.sin (q * t) * Real.cos (s * t)) t := by
    refine ((hd_cos_p.sub hd_cos_m).const_mul (-(p / 2))).congr_deriv ?_
    have hp_sin : Real.sin ((q + s) * t) =
        Real.sin (q * t) * Real.cos (s * t) + Real.cos (q * t) * Real.sin (s * t) := by
      rw [show (q + s) * t = q * t + s * t by ring, Real.sin_add]
    have hm_sin : Real.sin ((q - s) * t) =
        Real.sin (q * t) * Real.cos (s * t) - Real.cos (q * t) * Real.sin (s * t) := by
      rw [show (q - s) * t = q * t - s * t by ring, Real.sin_sub]
    rw [hp_sin, hm_sin]
    ring
  have hd_sin_p : HasDerivAt (fun r ↦ (1 / (q + s)) * Real.sin ((q + s) * r))
      (Real.cos ((q + s) * t)) t := by
    have h1 := ((Real.hasDerivAt_sin ((q + s) * t)).comp t
      ((hasDerivAt_id' t).const_mul (q + s))).const_mul (1 / (q + s))
    refine h1.congr_deriv ?_
    field_simp [hqp]
  have hd_sin_m : HasDerivAt (fun r ↦ (1 / (q - s)) * Real.sin ((q - s) * r))
      (Real.cos ((q - s) * t)) t := by
    have h1 := ((Real.hasDerivAt_sin ((q - s) * t)).comp t
      ((hasDerivAt_id' t).const_mul (q - s))).const_mul (1 / (q - s))
    refine h1.congr_deriv ?_
    field_simp [hqm]
  have hd1 : HasDerivAt
      (fun r ↦ (p / 2) * ((1 / (q + s)) * Real.sin ((q + s) * r) -
        (1 / (q - s)) * Real.sin ((q - s) * r)))
      (-p * Real.sin (q * t) * Real.sin (s * t)) t := by
    refine ((hd_sin_p.sub hd_sin_m).const_mul (p / 2)).congr_deriv ?_
    have hp_cos : Real.cos ((q + s) * t) =
        Real.cos (q * t) * Real.cos (s * t) - Real.sin (q * t) * Real.sin (s * t) := by
      rw [show (q + s) * t = q * t + s * t by ring, Real.cos_add]
    have hm_cos : Real.cos ((q - s) * t) =
        Real.cos (q * t) * Real.cos (s * t) + Real.sin (q * t) * Real.sin (s * t) := by
      rw [show (q - s) * t = q * t - s * t by ring, Real.cos_sub]
    rw [hp_cos, hm_cos]
    ring
  have hd2 : HasDerivAt (fun r ↦ -(1 / q) * Real.cos (q * r)) (Real.sin (q * t)) t := by
    have h1 := ((Real.hasDerivAt_cos (q * t)).comp t
      ((hasDerivAt_id' t).const_mul q)).const_mul (-(1 / q))
    refine h1.congr_deriv ?_
    field_simp [hq]
  have hvec := (hasDerivAt_vec3_ex hd0 hd1 hd2).const_smul (1 / s)
  refine hvec.congr_deriv ?_
  rw [framedMu_trigBaseE]
  ext i
  fin_cases i <;>
    dsimp [s] <;>
    ring

private lemma isFramedCurveOn_trigBaseE {I : Set ℝ} (hI : IsNontrivialInterval I)
    {p q : ℝ} (hq : q ≠ 0) (hq_pos : q ≠ √(1 + p ^ 2)) (hq_neg : q ≠ -√(1 + p ^ 2)) :
    IsFramedCurveOn I (trigFramedBase p q) (trigBaseE1 p) (trigBaseE2 p) ∧
      (∀ t ∈ I, framedEll (trigBaseE1 p) (trigBaseE2 p) I t = 1) ∧
      (∀ t ∈ I, framedM (trigBaseE1 p) (trigBaseE2 p) I t = p) ∧
      (∀ t ∈ I, framedN (trigBaseE1 p) (trigBaseE2 p) I t = 0) ∧
      (∀ t ∈ I, framedAlpha (trigFramedBase p q) (trigBaseE1 p) (trigBaseE2 p) I t =
        Real.sin (q * t)) := by
  set s := √(1 + p ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : s ^ 2 = 1 + p ^ 2 := sq_sqrt_one_add_sq p
  have hlin_s : ContDiff ℝ ∞ (fun t : ℝ ↦ s * t) := contDiff_const.mul contDiff_id
  have hlin_qp : ContDiff ℝ ∞ (fun t : ℝ ↦ (q + s) * t) := contDiff_const.mul contDiff_id
  have hlin_qm : ContDiff ℝ ∞ (fun t : ℝ ↦ (q - s) * t) := contDiff_const.mul contDiff_id
  have hlin_q : ContDiff ℝ ∞ (fun t : ℝ ↦ q * t) := contDiff_const.mul contDiff_id
  have hγ_cd : ContDiff ℝ ∞ (trigFramedBase p q) := by
    refine ContDiff.const_smul _ (contDiff_euclidean.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.mul
        ((contDiff_const.mul (Real.contDiff_cos.comp hlin_qp)).sub
          (contDiff_const.mul (Real.contDiff_cos.comp hlin_qm)))
    · exact contDiff_const.mul
        ((contDiff_const.mul (Real.contDiff_sin.comp hlin_qp)).sub
          (contDiff_const.mul (Real.contDiff_sin.comp hlin_qm)))
    · exact contDiff_const.mul (Real.contDiff_cos.comp hlin_q)
  have he1_cd : ContDiff ℝ ∞ (trigBaseE1 p) := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;>
      [exact (Real.contDiff_sin.comp hlin_s).neg; exact Real.contDiff_cos.comp hlin_s;
        exact contDiff_const]
  have he2_cd : ContDiff ℝ ∞ (trigBaseE2 p) := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;>
      [exact (Real.contDiff_cos.comp hlin_s).neg.div_const _;
        exact (Real.contDiff_sin.comp hlin_s).neg.div_const _; exact contDiff_const]
  have hde1 : ∀ t ∈ I, derivWithin (trigBaseE1 p) I t =
      toLp 2 ![-s * Real.cos (s * t), -s * Real.sin (s * t), 0] := fun t ht ↦ by
    have hd0 : HasDerivAt (fun r ↦ -Real.sin (s * r)) (-s * Real.cos (s * t)) t :=
      (((Real.hasDerivAt_sin (s * t)).comp t
        ((hasDerivAt_id' t).const_mul s)).neg).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun r ↦ Real.cos (s * r)) (-s * Real.sin (s * t)) t :=
      ((Real.hasDerivAt_cos (s * t)).comp t
        ((hasDerivAt_id' t).const_mul s)).congr_deriv (by ring)
    exact (hasDerivAt_vec3_ex hd0 hd1 (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt.derivWithin
      (hI.uniqueDiffOn t ht)
  have hde2 : ∀ t ∈ I, derivWithin (trigBaseE2 p) I t =
      toLp 2 ![Real.sin (s * t), -Real.cos (s * t), 0] := fun t ht ↦ by
    have hd0 : HasDerivAt (fun r ↦ -Real.cos (s * r) / s) (Real.sin (s * t)) t := by
      refine ((((Real.hasDerivAt_cos (s * t)).comp t
        ((hasDerivAt_id' t).const_mul s)).neg).div_const s).congr_deriv ?_
      field_simp [hs_ne]
    have hd1 : HasDerivAt (fun r ↦ -Real.sin (s * r) / s) (-Real.cos (s * t)) t := by
      refine ((((Real.hasDerivAt_sin (s * t)).comp t
        ((hasDerivAt_id' t).const_mul s)).neg).div_const s).congr_deriv ?_
      field_simp [hs_ne]
    exact (hasDerivAt_vec3_ex hd0 hd1 (hasDerivAt_const t _)).hasDerivWithinAt.derivWithin
      (hI.uniqueDiffOn t ht)
  have hdγ : ∀ t ∈ I, derivWithin (trigFramedBase p q) I t =
      Real.sin (q * t) • framedMu (trigBaseE1 p) (trigBaseE2 p) t := fun t ht ↦
    (hasDerivAt_trigFramedBase hq hq_pos hq_neg t).hasDerivWithinAt.derivWithin
      (hI.uniqueDiffOn t ht)
  have horth_e : ∀ t : ℝ, ‖trigBaseE1 p t‖ = 1 ∧ ‖trigBaseE2 p t‖ = 1 ∧
      ⟪trigBaseE1 p t, trigBaseE2 p t⟫ = 0 := fun t ↦ by
    refine ⟨norm_eq_one_of_sq_ex (by linear_combination Real.sin_sq_add_cos_sq (s * t)),
      norm_eq_one_of_sq_ex ?_, ?_⟩
    · calc (-Real.cos (s * t) / s) ^ 2 + (-Real.sin (s * t) / s) ^ 2 + (-p / s) ^ 2
          = (Real.cos (s * t) ^ 2 + Real.sin (s * t) ^ 2 + p ^ 2) / s ^ 2 := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq (s * t), hs2, div_self (by positivity)]
    · dsimp only [trigBaseE1, trigBaseE2]
      rw [inner_vec3_ex]; ring
  have hfc : IsFramedCurveOn I (trigFramedBase p q) (trigBaseE1 p) (trigBaseE2 p) := by
    refine ⟨hγ_cd.contDiffOn, he1_cd.contDiffOn, he2_cd.contDiffOn, fun t _ ↦ horth_e t,
      fun t ht ↦ ?_⟩
    have hf : IsRightHandedFrame3 (trigBaseE1 p t) (trigBaseE2 p t)
        (framedMu (trigBaseE1 p) (trigBaseE2 p) t) :=
      (isRightHandedFrame3_iff _ _ _).mpr ⟨(horth_e t).1, (horth_e t).2.1, (horth_e t).2.2, rfl⟩
    rw [hdγ t ht, real_inner_smul_left, real_inner_smul_left, hf.inner_b_t, hf.inner_b_n,
      mul_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨hfc, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [framedEll_def, hde1 t ht]
    dsimp only [trigBaseE2]
    rw [inner_vec3_ex]
    change -s * Real.cos (s * t) * (-Real.cos (s * t) / s) +
      -s * Real.sin (s * t) * (-Real.sin (s * t) / s) + 0 * (-p / s) = 1
    field_simp [hs_ne]
    linear_combination s * Real.cos_sq_add_sin_sq (s * t)
  · rw [framedM_def, hde1 t ht, framedMu_trigBaseE, real_inner_smul_right, inner_vec3_ex]
    change 1 / s * (-s * Real.cos (s * t) * (-p * Real.cos (s * t)) +
      -s * Real.sin (s * t) * (-p * Real.sin (s * t)) + 0 * 1) = p
    field_simp [hs_ne]
    linear_combination p * s * Real.cos_sq_add_sin_sq (s * t)
  · rw [framedN_def, hde2 t ht, framedMu_trigBaseE, real_inner_smul_right, inner_vec3_ex]
    change 1 / s * (Real.sin (s * t) * (-p * Real.cos (s * t)) +
      -Real.cos (s * t) * (-p * Real.sin (s * t)) + 0 * 1) = 0
    ring
  · have hf := isRightHandedFrame3_framed hfc ht
    rw [framedAlpha_def, hdγ t ht, real_inner_smul_left, hf.inner_b_b, mul_one]

/-- On any nontrivial interval `I ⊆ ℝ`, for `p, q ≠ 0` with `q ≠ ±√(1 + p²)`, the trigonometric
triple `(trigFramedBase p q, trigFramedNu1 p, trigFramedNu2 p)` is a framed curve with curvature
`(0, p cos t, p sin t, sin(q t))`. -/
theorem isFramedCurveOn_trigFramed {I : Set ℝ} (hI : IsNontrivialInterval I)
    {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hq_pos : q ≠ √(1 + p ^ 2)) (hq_neg : q ≠ -√(1 + p ^ 2)) :
    IsFramedCurveOn I (trigFramedBase p q) (trigFramedNu1 p) (trigFramedNu2 p) ∧
      (∀ t ∈ I, framedEll (trigFramedNu1 p) (trigFramedNu2 p) I t = 0) ∧
      (∀ t ∈ I, framedM (trigFramedNu1 p) (trigFramedNu2 p) I t = p * Real.cos t) ∧
      (∀ t ∈ I, framedN (trigFramedNu1 p) (trigFramedNu2 p) I t = p * Real.sin t) ∧
      (∀ t ∈ I, framedAlpha (trigFramedBase p q) (trigFramedNu1 p) (trigFramedNu2 p) I t =
        Real.sin (q * t)) := by
  obtain ⟨hfc0, hℓ0, hm0, hn0, hα0⟩ := isFramedCurveOn_trigBaseE hI hq hq_pos hq_neg
  have hid_deriv : ∀ t ∈ I, derivWithin (id : ℝ → ℝ) I t =
      framedEll (trigBaseE1 p) (trigBaseE2 p) I t := fun t ht ↦ by
    rw [hℓ0 t ht]
    exact (hasDerivAt_id' t).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn t ht)
  obtain ⟨hrot, _, hℓ_rot, hm_rot, hn_rot, hα_rot, _⟩ :=
    adaptedFrame_frenet_and_curvatures hI hfc0 contDiffOn_id hid_deriv
  rw [← funext (trigFramedNu1_eq_rotatedNu1 hp), ← funext (trigFramedNu2_eq_rotatedNu2 hp)]
    at hrot hℓ_rot hm_rot hn_rot hα_rot
  refine ⟨hrot, hℓ_rot, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ (hα_rot t ht).trans (hα0 t ht)⟩
  · rw [hm_rot t ht, hm0 t ht, hn0 t ht, id_eq]; ring
  · rw [hn_rot t ht, hm0 t ht, hn0 t ht, id_eq]; ring

/-- Specialization to `[0, 2π)`: for `p, q ≠ 0` with `q ≠ ±√(1 + p²)`,
`(trigFramedBase p q, trigFramedNu1 p, trigFramedNu2 p)` is a framed curve on `[0, 2π)` with
curvature `(0, p cos t, p sin t, sin(q t))`. -/
theorem isFramedCurveOn_trigFramed_Ico {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hq_pos : q ≠ √(1 + p ^ 2)) (hq_neg : q ≠ -√(1 + p ^ 2)) :
    let I := Ico (0 : ℝ) (2 * Real.pi)
    IsFramedCurveOn I (trigFramedBase p q) (trigFramedNu1 p) (trigFramedNu2 p) ∧
      (∀ t ∈ I, framedEll (trigFramedNu1 p) (trigFramedNu2 p) I t = 0) ∧
      (∀ t ∈ I, framedM (trigFramedNu1 p) (trigFramedNu2 p) I t = p * Real.cos t) ∧
      (∀ t ∈ I, framedN (trigFramedNu1 p) (trigFramedNu2 p) I t = p * Real.sin t) ∧
      (∀ t ∈ I, framedAlpha (trigFramedBase p q) (trigFramedNu1 p) (trigFramedNu2 p) I t =
        Real.sin (q * t)) :=
  isFramedCurveOn_trigFramed isNontrivialInterval_Ico_two_pi hp hq hq_pos hq_neg

/-- Explicit angle choices `θ(t) = kπ`, `θ(t) = π/2 + kπ`, and `θ(t) = π/2 + kπ - t` (`k ∈ ℤ`)
verify the curvature conditions and establish that `(trigFramedBase p q, trigFramedNu1 p,
trigFramedNu2 p)` on `[0, 2π)` is simultaneously a `(ν₁, ν̄₁)`-, `(ν₁, ν̄₂)`-, `(ν₂, ν̄₁)`-,
`(ν₂, ν̄₂)`-, `(μ, ν̄₁)`-, and `(μ, ν̄₂)`-Bertrand framed curve (as well as Bertrand and
Mannheim). -/
theorem trigFramed_bertrand_types_Ico {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hq_pos : q ≠ √(1 + p ^ 2)) (hq_neg : q ≠ -√(1 + p ^ 2)) :
    let I := Ico (0 : ℝ) (2 * Real.pi)
    let γ := trigFramedBase p q
    let ν₁ := trigFramedNu1 p
    let ν₂ := trigFramedNu2 p
    (∀ (k : ℤ) (lam : ℝ), ∀ t ∈ I,
      lam * framedEll ν₁ ν₂ I t * Real.cos (k * Real.pi) -
        (framedAlpha γ ν₁ ν₂ I t + lam * framedM ν₁ ν₂ I t) * Real.sin (k * Real.pi) = 0) ∧
    (∀ (k : ℤ) (lam : ℝ), ∀ t ∈ I,
      lam * framedEll ν₁ ν₂ I t * Real.sin (Real.pi / 2 + k * Real.pi) +
        (framedAlpha γ ν₁ ν₂ I t + lam * framedM ν₁ ν₂ I t) *
          Real.cos (Real.pi / 2 + k * Real.pi) = 0 ∧
      lam * framedEll ν₁ ν₂ I t * Real.sin (Real.pi / 2 + k * Real.pi) +
        (framedAlpha γ ν₁ ν₂ I t + lam * framedN ν₁ ν₂ I t) *
          Real.cos (Real.pi / 2 + k * Real.pi) = 0) ∧
    (∀ k : ℤ, ∀ t ∈ I,
      framedM ν₁ ν₂ I t * Real.cos (Real.pi / 2 + k * Real.pi - t) -
        framedN ν₁ ν₂ I t * Real.sin (Real.pi / 2 + k * Real.pi - t) = 0) ∧
    IsFramedBertrandCurveOn I γ ν₁ ν₂ ∧
    IsFramedMannheimCurveOn I γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu1 .nu1 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu1 .nu2 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu2 .nu1 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu2 .nu2 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .mu .nu1 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .mu .nu2 γ ν₁ ν₂ := by
  intro I γ ν₁ ν₂
  have hI := isNontrivialInterval_Ico_two_pi
  obtain ⟨hfc, hℓ, hm, hn, _⟩ := isFramedCurveOn_trigFramed hI hp hq hq_pos hq_neg
  have h1 : ∀ (k : ℤ) (lam : ℝ), ∀ t ∈ I,
      lam * framedEll ν₁ ν₂ I t * Real.cos (k * Real.pi) -
        (framedAlpha γ ν₁ ν₂ I t + lam * framedM ν₁ ν₂ I t) * Real.sin (k * Real.pi) = 0 :=
    fun k lam t ht ↦ by rw [hℓ t ht, Real.sin_int_mul_pi k]; ring
  have hcos_half : ∀ k : ℤ, Real.cos (Real.pi / 2 + k * Real.pi) = 0 := fun k ↦ by
    rw [add_comm, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have h2 : ∀ (k : ℤ) (lam : ℝ), ∀ t ∈ I,
      lam * framedEll ν₁ ν₂ I t * Real.sin (Real.pi / 2 + k * Real.pi) +
        (framedAlpha γ ν₁ ν₂ I t + lam * framedM ν₁ ν₂ I t) *
          Real.cos (Real.pi / 2 + k * Real.pi) = 0 ∧
      lam * framedEll ν₁ ν₂ I t * Real.sin (Real.pi / 2 + k * Real.pi) +
        (framedAlpha γ ν₁ ν₂ I t + lam * framedN ν₁ ν₂ I t) *
          Real.cos (Real.pi / 2 + k * Real.pi) = 0 :=
    fun k lam t ht ↦ by rw [hℓ t ht, hcos_half k]; constructor <;> ring
  have h3 : ∀ k : ℤ, ∀ t ∈ I,
      framedM ν₁ ν₂ I t * Real.cos (Real.pi / 2 + k * Real.pi - t) -
        framedN ν₁ ν₂ I t * Real.sin (Real.pi / 2 + k * Real.pi - t) = 0 := fun k t ht ↦ by
    rw [hm t ht, hn t ht,
      show Real.pi / 2 + k * Real.pi - t = Real.pi / 2 - (t - k * Real.pi) by ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_sub, Real.cos_sub,
      Real.sin_int_mul_pi k]
    ring
  obtain ⟨hnn1, hnn2, hb, hmann⟩ := isFramedBertrandTypeOn_nu1_of_adapted hI hfc hℓ
  obtain ⟨h21, h22⟩ := isFramedBertrandTypeOn_nu2_of_adapted hI hfc hℓ
  have hmu1 : IsFramedBertrandTypeOn I .mu .nu1 γ ν₁ ν₂ :=
    (isFramedBertrandTypeOn_mu_nu1_iff_angle hI hfc).mpr
      ⟨fun t ↦ Real.pi / 2 + (0 : ℤ) * Real.pi - t, contDiffOn_const.sub contDiffOn_id, h3 0⟩
  have hmu2 : IsFramedBertrandTypeOn I .mu .nu2 γ ν₁ ν₂ :=
    (isFramedBertrandTypeOn_mu_nu2_iff).mpr hmu1
  exact ⟨h1, h2, h3, hb, hmann, hnn1, hnn2, h21, h22, hmu1, hmu2⟩

/-- When `q = 2` and `p ≠ 0, ±√3`, taking `λ₁(t) = -(2/p) sin t` and `λ₂(t) = -(2/p) cos t` on
`[0, 2π)` satisfies the curvature equations for `(ν₁, μ̄)` and `(ν₂, μ̄)`, making
`(trigFramedBase p 2, trigFramedNu1 p, trigFramedNu2 p)` both a `(ν₁, μ̄)`- and `(ν₂, μ̄)`-Bertrand
framed curve on `[0, 2π)`. -/
theorem trigFramed_q_two_nu1_mu_and_nu2_mu_Ico {p : ℝ} (hp : p ≠ 0)
    (hp_pos : p ≠ √3) (hp_neg : p ≠ -√3) :
    let I := Ico (0 : ℝ) (2 * Real.pi)
    let γ := trigFramedBase p 2
    let ν₁ := trigFramedNu1 p
    let ν₂ := trigFramedNu2 p
    let lam₁ : ℝ → ℝ := fun t ↦ -(2 / p) * Real.sin t
    let lam₂ : ℝ → ℝ := fun t ↦ -(2 / p) * Real.cos t
    DenseNonzeroOn I lam₁ ∧
    DenseNonzeroOn I lam₂ ∧
    (∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam₁ t * framedM ν₁ ν₂ I t = 0) ∧
    (∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam₂ t * framedN ν₁ ν₂ I t = 0) ∧
    IsFramedBertrandTypeOn I .nu1 .mu γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu2 .mu γ ν₁ ν₂ := by
  intro I γ ν₁ ν₂ lam₁ lam₂
  have hI := isNontrivialInterval_Ico_two_pi
  have h2_pos : (2 : ℝ) ≠ √(1 + p ^ 2) := fun h ↦ by
    have hsq : (2 : ℝ) ^ 2 = √(1 + p ^ 2) ^ 2 := congrArg (· ^ 2) h
    rw [sq_sqrt_one_add_sq p] at hsq
    have hp2 : p ^ 2 = (√3) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp2 with rfl | rfl
    · exact hp_pos rfl
    · exact hp_neg rfl
  have h2_neg : (2 : ℝ) ≠ -√(1 + p ^ 2) := by
    have hs_pos : 0 < √(1 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  obtain ⟨hfc, hℓ, hm, hn, hα⟩ := isFramedCurveOn_trigFramed hI hp two_ne_zero h2_pos h2_neg
  have hlam₁_dnz : DenseNonzeroOn I lam₁ := by
    refine denseNonzeroOn_of_sq_add_deriv_sq_eq_one hI
      (df := fun t ↦ -(2 / p) * Real.cos t) (c₁ := (p / 2) ^ 2) (c₂ := (p / 2) ^ 2)
      (fun t _ ↦ ((Real.hasDerivAt_sin t).const_mul (-(2 / p))).hasDerivWithinAt)
      (fun t _ ↦ ?_)
    dsimp only [lam₁]
    have hsc := Real.sin_sq_add_cos_sq t
    field_simp [hp]
    linear_combination hsc
  have hlam₂_dnz : DenseNonzeroOn I lam₂ := by
    refine denseNonzeroOn_of_sq_add_deriv_sq_eq_one hI
      (df := fun t ↦ (2 / p) * Real.sin t) (c₁ := (p / 2) ^ 2) (c₂ := (p / 2) ^ 2)
      (fun t _ ↦ (((Real.hasDerivAt_cos t).const_mul (-(2 / p))).congr_deriv
        (by ring)).hasDerivWithinAt)
      (fun t _ ↦ ?_)
    dsimp only [lam₂]
    have hsc := Real.cos_sq_add_sin_sq t
    field_simp [hp]
    linear_combination hsc
  have hrel₁ : ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam₁ t * framedM ν₁ ν₂ I t = 0 := fun t ht ↦ by
    rw [hα t ht, hm t ht, Real.sin_two_mul]
    dsimp only [lam₁]
    field_simp [hp]
    ring
  have hrel₂ : ∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t + lam₂ t * framedN ν₁ ν₂ I t = 0 := fun t ht ↦ by
    rw [hα t ht, hn t ht, Real.sin_two_mul]
    dsimp only [lam₂]
    field_simp [hp]
    ring
  have hnu1_mu : IsFramedBertrandTypeOn I .nu1 .mu γ ν₁ ν₂ :=
    (isFramedBertrandTypeOn_nu1_mu_iff hI hfc).mpr
      ⟨hℓ, lam₁, contDiffOn_const.mul Real.contDiff_sin.contDiffOn, hlam₁_dnz, hrel₁⟩
  have hnu2_mu : IsFramedBertrandTypeOn I .nu2 .mu γ ν₁ ν₂ :=
    (isFramedBertrandTypeOn_nu2_mu_iff hI hfc).mpr
      ⟨hℓ, lam₂, contDiffOn_const.mul Real.contDiff_cos.contDiffOn, hlam₂_dnz, hrel₂⟩
  exact ⟨hlam₁_dnz, hlam₂_dnz, hrel₁, hrel₂, hnu1_mu, hnu2_mu⟩

/-- Concrete non-vacuity and sharpness witness at `p = 1, q = 2` on `[0, 2π)`: the framed curve
`(trigFramedBase 1 2, trigFramedNu1 1, trigFramedNu2 1)` has singular points (at `t = 0` and
`t = π`), simultaneously realizes all eight non-`(μ, μ̄)` Bertrand framed types on `[0, 2π)`, and
is **not** a `(μ, μ̄)`-Bertrand framed curve. -/
theorem trigFramed_one_two_all_eight_types_and_not_mu_mu :
    let I := Ico (0 : ℝ) (2 * Real.pi)
    let γ := trigFramedBase 1 2
    let ν₁ := trigFramedNu1 1
    let ν₂ := trigFramedNu2 1
    IsFramedCurveOn I γ ν₁ ν₂ ∧
    derivWithin γ I 0 = 0 ∧
    IsFramedBertrandTypeOn I .nu1 .nu1 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu1 .nu2 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu2 .nu1 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu2 .nu2 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .mu .nu1 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .mu .nu2 γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu1 .mu γ ν₁ ν₂ ∧
    IsFramedBertrandTypeOn I .nu2 .mu γ ν₁ ν₂ ∧
    ¬ IsFramedBertrandTypeOn I .mu .mu γ ν₁ ν₂ := by
  intro I γ ν₁ ν₂
  have hI := isNontrivialInterval_Ico_two_pi
  have h1_pos : (1 : ℝ) ≠ √3 := fun h ↦ by
    have hsq : (1 : ℝ) ^ 2 = (√3) ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have h1_neg : (1 : ℝ) ≠ -√3 := by
    have hs : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have h2_pos : (2 : ℝ) ≠ √(1 + (1 : ℝ) ^ 2) := fun h ↦ by
    have hsq : (2 : ℝ) ^ 2 = √(1 + (1 : ℝ) ^ 2) ^ 2 := congrArg (· ^ 2) h
    rw [sq_sqrt_one_add_sq 1] at hsq; norm_num at hsq
  have h2_neg : (2 : ℝ) ≠ -√(1 + (1 : ℝ) ^ 2) := by
    have hs : 0 < √(1 + (1 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  obtain ⟨hfc, _, hm, _, hα⟩ := isFramedCurveOn_trigFramed hI one_ne_zero two_ne_zero h2_pos h2_neg
  obtain ⟨_, _, _, _, _, h11, h12, h21, h22, hmu1, hmu2⟩ :=
    trigFramed_bertrand_types_Ico one_ne_zero two_ne_zero h2_pos h2_neg
  obtain ⟨_, _, _, _, h1mu, h2mu⟩ :=
    trigFramed_q_two_nu1_mu_and_nu2_mu_Ico one_ne_zero h1_pos h1_neg
  have h0I : (0 : ℝ) ∈ I := ⟨le_refl 0, by linarith [Real.pi_pos]⟩
  have hsing : derivWithin γ I 0 = 0 := by
    rw [derivWithin_eq_framedAlpha_smul_framedMu hfc h0I, hα 0 h0I, mul_zero, Real.sin_zero,
      zero_smul]
  have hnot_mumu : ¬ IsFramedBertrandTypeOn I .mu .mu γ ν₁ ν₂ := fun hmumu ↦ by
    have hm0 := ((isFramedBertrandTypeOn_mu_mu_iff hI hfc).mp hmumu 0 h0I).1
    rw [hm 0 h0I, Real.cos_zero, mul_one] at hm0
    exact one_ne_zero hm0
  exact ⟨hfc, hsing, h11, h12, h21, h22, hmu1, hmu2, h1mu, h2mu, hnot_mumu⟩

/-! ### 3. Spherical Legendre Framed Curves -/

/-- For any spherical Legendre curve `(γ, ν)` on a nontrivial interval `I` with spherical
curvatures `(m, n) = (sphericalAlpha γ ν I, sphericalBeta γ ν I)` and `μ = γ × ν`:
1. `(γ, ν, μ)` satisfies the spherical Frenet-type equations `γ'_I = m • μ`, `ν'_I = n • μ`, and
   `μ'_I = -m • γ - n • ν`;
2. `(γ, γ, ν)` is a framed curve on `I` with curvature `(0, m, n, m)`;
3. `(γ, γ, ν)` is simultaneously a `(ν₁, ν̄₁)`-, `(ν₁, ν̄₂)`-, `(ν₂, ν̄₁)`-, `(ν₂, ν̄₂)`-, and
   (taking `λ = -1`) `(ν₁, μ̄)`-Bertrand framed curve on `I`. -/
theorem sphericalLegendre_self_bertrand_types {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν : ℝ → ℝ³} (hs : IsSphericalLegendreOn I γ ν) :
    (∀ t ∈ I, derivWithin γ I t = sphericalAlpha γ ν I t • sphericalMu γ ν t ∧
      derivWithin ν I t = sphericalBeta γ ν I t • sphericalMu γ ν t ∧
      derivWithin (sphericalMu γ ν) I t =
        (-sphericalAlpha γ ν I t) • γ t + (-sphericalBeta γ ν I t) • ν t) ∧
    IsFramedCurveOn I γ γ ν ∧
    (∀ t ∈ I, framedMu γ ν t = sphericalMu γ ν t ∧
      framedEll γ ν I t = 0 ∧
      framedM γ ν I t = sphericalAlpha γ ν I t ∧
      framedN γ ν I t = sphericalBeta γ ν I t ∧
      framedAlpha γ γ ν I t = sphericalAlpha γ ν I t) ∧
    IsFramedBertrandTypeOn I .nu1 .nu1 γ γ ν ∧
    IsFramedBertrandTypeOn I .nu1 .nu2 γ γ ν ∧
    IsFramedBertrandTypeOn I .nu2 .nu1 γ γ ν ∧
    IsFramedBertrandTypeOn I .nu2 .nu2 γ γ ν ∧
    (∀ t ∈ I, framedAlpha γ γ ν I t + (-1 : ℝ) * framedM γ ν I t = 0) ∧
    IsFramedBertrandTypeOn I .nu1 .mu γ γ ν := by
  have hfc : IsFramedCurveOn I γ γ ν := hs.isFramedCurveOn_self hI
  have hcurv : ∀ t ∈ I, framedMu γ ν t = sphericalMu γ ν t ∧
      framedEll γ ν I t = 0 ∧
      framedM γ ν I t = sphericalAlpha γ ν I t ∧
      framedN γ ν I t = sphericalBeta γ ν I t ∧
      framedAlpha γ γ ν I t = sphericalAlpha γ ν I t :=
    fun _ ht ↦ framed_self_of_isSphericalLegendreOn hs ht
  have hℓ : ∀ t ∈ I, framedEll γ ν I t = 0 := fun t ht ↦ (hcurv t ht).2.1
  obtain ⟨h11, h12, _, _⟩ := isFramedBertrandTypeOn_nu1_of_adapted hI hfc hℓ
  obtain ⟨h21, h22⟩ := isFramedBertrandTypeOn_nu2_of_adapted hI hfc hℓ
  have hrel : ∀ t ∈ I, framedAlpha γ γ ν I t + (-1 : ℝ) * framedM γ ν I t = 0 := fun t ht ↦ by
    rw [(hcurv t ht).2.2.2.2, (hcurv t ht).2.2.1]; ring
  have h1mu : IsFramedBertrandTypeOn I .nu1 .mu γ γ ν :=
    (isFramedBertrandTypeOn_nu1_mu_iff hI hfc).mpr
      ⟨hℓ, fun _ ↦ -1, contDiffOn_const,
        (DenseNonzeroOn.const_iff hI.nonempty (-1)).mpr (by norm_num), hrel⟩
  exact ⟨fun _ ht ↦ sphericalLegendre_frenet_equations hs hI ht,
    hfc, hcurv, h11, h12, h21, h22, hrel, h1mu⟩

/-- For any spherical Legendre curve `(γ, ν)` on a nontrivial interval `I` with spherical
curvatures `(m, n) = (sphericalAlpha γ ν I, sphericalBeta γ ν I)`:
1. `(γ, ν, γ)` is a framed curve on `I` with `framedMu ν γ = -sphericalMu γ ν` and curvature
   `(0, -n, -m, -m)`;
2. `(γ, ν, γ)` is simultaneously a `(ν₁, ν̄₁)`-, `(ν₁, ν̄₂)`-, `(ν₂, ν̄₁)`-, `(ν₂, ν̄₂)`-, and
   (taking `λ = -1`) `(ν₂, μ̄)`-Bertrand framed curve on `I`. -/
theorem sphericalLegendre_swap_bertrand_types {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν : ℝ → ℝ³} (hs : IsSphericalLegendreOn I γ ν) :
    IsFramedCurveOn I γ ν γ ∧
    (∀ t ∈ I, framedMu ν γ t = -sphericalMu γ ν t ∧
      framedEll ν γ I t = 0 ∧
      framedM ν γ I t = -sphericalBeta γ ν I t ∧
      framedN ν γ I t = -sphericalAlpha γ ν I t ∧
      framedAlpha γ ν γ I t = -sphericalAlpha γ ν I t) ∧
    IsFramedBertrandTypeOn I .nu1 .nu1 γ ν γ ∧
    IsFramedBertrandTypeOn I .nu1 .nu2 γ ν γ ∧
    IsFramedBertrandTypeOn I .nu2 .nu1 γ ν γ ∧
    IsFramedBertrandTypeOn I .nu2 .nu2 γ ν γ ∧
    (∀ t ∈ I, framedAlpha γ ν γ I t + (-1 : ℝ) * framedN ν γ I t = 0) ∧
    IsFramedBertrandTypeOn I .nu2 .mu γ ν γ := by
  have hfc : IsFramedCurveOn I γ ν γ := hs.isFramedCurveOn_swap hI
  have hcurv : ∀ t ∈ I, framedMu ν γ t = -sphericalMu γ ν t ∧
      framedEll ν γ I t = 0 ∧
      framedM ν γ I t = -sphericalBeta γ ν I t ∧
      framedN ν γ I t = -sphericalAlpha γ ν I t ∧
      framedAlpha γ ν γ I t = -sphericalAlpha γ ν I t :=
    fun _ ht ↦ framed_swap_of_isSphericalLegendreOn hs hI ht
  have hℓ : ∀ t ∈ I, framedEll ν γ I t = 0 := fun t ht ↦ (hcurv t ht).2.1
  obtain ⟨h11, h12, _, _⟩ := isFramedBertrandTypeOn_nu1_of_adapted hI hfc hℓ
  obtain ⟨h21, h22⟩ := isFramedBertrandTypeOn_nu2_of_adapted hI hfc hℓ
  have hrel : ∀ t ∈ I, framedAlpha γ ν γ I t + (-1 : ℝ) * framedN ν γ I t = 0 := fun t ht ↦ by
    rw [(hcurv t ht).2.2.2.2, (hcurv t ht).2.2.2.1]; ring
  have h2mu : IsFramedBertrandTypeOn I .nu2 .mu γ ν γ :=
    (isFramedBertrandTypeOn_nu2_mu_iff hI hfc).mpr
      ⟨hℓ, fun _ ↦ -1, contDiffOn_const,
        (DenseNonzeroOn.const_iff hI.nonempty (-1)).mpr (by norm_num), hrel⟩
  exact ⟨hfc, hcurv, h11, h12, h21, h22, hrel, h2mu⟩

/-- Every smooth spherical curvature pair `(m, n)` on a nontrivial interval `I` is realized by a
spherical Legendre curve `(γ, ν)` on `I` whose canonical framed embeddings `(γ, γ, ν)` and
`(γ, ν, γ)` are `(ν₁, μ̄)`- and `(ν₂, μ̄)`-Bertrand framed curves, respectively (as well as all four
`(ν_i, ν̄_j)`-Bertrand framed types). -/
theorem exists_sphericalLegendre_bertrand_of_curvatures {I : Set ℝ} (hI : IsNontrivialInterval I)
    {m n : ℝ → ℝ} (hm : ContDiffOn ℝ ∞ m I) (hn : ContDiffOn ℝ ∞ n I) :
    ∃ γ ν : ℝ → ℝ³, IsSphericalLegendreOn I γ ν ∧
      (∀ t ∈ I, sphericalAlpha γ ν I t = m t ∧ sphericalBeta γ ν I t = n t) ∧
      IsFramedBertrandTypeOn I .nu1 .mu γ γ ν ∧
      IsFramedBertrandTypeOn I .nu2 .mu γ ν γ := by
  obtain ⟨γ, ν, hs, hmn⟩ := exists_isSphericalLegendreOn_of_curvatures hI hm hn
  exact ⟨γ, ν, hs, hmn, (sphericalLegendre_self_bertrand_types hI hs).2.2.2.2.2.2.2.2,
    (sphericalLegendre_swap_bertrand_types hI hs).2.2.2.2.2.2.2⟩

end Papers.arxiv_2403_19138
