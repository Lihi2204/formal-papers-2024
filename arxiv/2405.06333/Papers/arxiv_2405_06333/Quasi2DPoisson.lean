module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2405_06333.Defs

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Quasi-2D Poisson Summation Formula

This module proves Lemma 3.1 (`\label{thm:psf}`, `new.tex:550--556`) of `arXiv:2405.06333v1`,
establishing the quasi-2D Poisson summation identity for functions on $\mathbb{R}^3$ periodized
along a 2D rectangular lattice $\bm{\ell}(\bm{n}) = (n_x L_x, n_y L_y, 0)$.

## Main declarations

- `Papers.arxiv_2405_06333.not_summable_quasi2D_of_periodic_nonzero`: counterexample showing that
  if $f$ itself is doubly-periodic and nonzero at $\bm{r}$, the lattice sum diverges.
- `Papers.arxiv_2405_06333.physicsFourier3D`: physics-normalized 3D Fourier transform
  $\widetilde{f}(\bm{k}) = \int_{\mathbb{R}^3} f(\bm{r}') e^{-\mathsf{i}\bm{k}\cdot\bm{r}'}$
  $d\bm{r}'$.
- `Papers.arxiv_2405_06333.quasi2D_periodized_periodic`: double periodicity of the 2D lattice sum
  $\sum_{\bm{n} \in \mathbb{Z}^2} f(\bm{r} + \bm{\ell}(\bm{n}))$.
- `Papers.arxiv_2405_06333.quasi2D_poisson_summation`: Lemma 3.1, the
  quasi-2D Poisson summation formula for 3D Schwartz functions.

## Source correspondence

- `new.tex` `\label{thm:psf}` (Lemma 3.1, L550--556): `not_summable_quasi2D_of_periodic_nonzero`,
  `physicsFourier3D`, `quasi2D_periodized_periodic`, `quasi2D_poisson_summation`.

## Formalization Notes

In Lemma 3.1 (`new.tex:551`), the prose hypothesis states "Let $f(\bm{\rho}, z)$ be a function
which is doubly-periodic in $\bm{\rho} = (x, y)$", whereas it is the lattice periodization
$\sum_{\bm{n}} f(\bm{r} + \bm{\ell})$ that is doubly-periodic while
$f : \mathbb{R}^3 \to \mathbb{C}$ decays rapidly so that its 3D Fourier transform $\widetilde{f}$
and lattice sum converge; see `not_summable_quasi2D_of_periodic_nonzero` and
`quasi2D_poisson_summation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace SchwartzMap

/-- Counterexample to the literal prose wording of Lemma 3.1 (`new.tex:551`): if $f$ is itself
$(L_x, L_y)$-doubly-periodic and nonzero at $\bm{r}$, then the lattice sum
$\sum_{\bm{n} \in \mathbb{Z}^2} f(\bm{r} + \bm{\ell}(\bm{n}))$ cannot converge. -/
theorem not_summable_quasi2D_of_periodic_nonzero {Lx Ly : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} {r : EuclideanSpace ℝ (Fin 3)}
    (hper : ∀ n : ℤ × ℤ, f (r + latticeShift2D Lx Ly n) = f r) (hne : f r ≠ 0) :
    ¬ Summable (fun n : ℤ × ℤ ↦ f (r + latticeShift2D Lx Ly n)) := by
  intro hsum
  have hconst : Summable (fun _ : ℤ × ℤ ↦ f r) := hsum.congr fun n ↦ hper n
  exact hne (tendsto_nhds_unique hconst.tendsto_cofinite_zero tendsto_const_nhds).symm

/-- Physics-normalized 3D Fourier transform
$\widetilde{f}(\bm{k}) =
  \int_{\mathbb{R}^3} f(\bm{r}') e^{-\mathsf{i} \langle \bm{k}, \bm{r}' \rangle}\,d\bm{r}'$. -/
def physicsFourier3D (f : EuclideanSpace ℝ (Fin 3) → ℂ) (k : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ r' : EuclideanSpace ℝ (Fin 3),
    f r' * Complex.exp (-Complex.I * (⟪k, r'⟫ : ℂ))

theorem physicsFourier3D_def (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (k : EuclideanSpace ℝ (Fin 3)) :
    physicsFourier3D f k =
      ∫ r' : EuclideanSpace ℝ (Fin 3),
        f r' * Complex.exp (-Complex.I * (⟪k, r'⟫ : ℂ)) := (rfl)

private lemma schwartz3_factored_bound (g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    ∃ C > 0, ∀ x y z : ℝ,
      ‖g (vec3 x y z)‖ ≤ C * (1 + x ^ 4)⁻¹ * (1 + y ^ 4)⁻¹ * (1 + z ^ 4)⁻¹ := by
  obtain ⟨d0, hd0_pos, hd0⟩ := g.decay 0 0
  obtain ⟨d12, hd12_pos, hd12⟩ := g.decay 12 0
  refine ⟨4 * (d0 + d12), by positivity, fun x y z ↦ ?_⟩
  have hn0 : ‖g (vec3 x y z)‖ ≤ d0 := by
    simpa [norm_iteratedFDeriv_zero] using hd0 (vec3 x y z)
  have hn12 : ‖vec3 x y z‖ ^ 12 * ‖g (vec3 x y z)‖ ≤ d12 := by
    simpa [norm_iteratedFDeriv_zero] using hd12 (vec3 x y z)
  let R : ℝ := x ^ 2 + y ^ 2 + z ^ 2
  let S : ℝ := R ^ 2
  have hS_eq : ‖vec3 x y z‖ ^ 12 = S ^ 3 := by
    have h2 : ‖vec3 x y z‖ ^ 2 = R := norm_sq_vec3 x y z
    calc
      ‖vec3 x y z‖ ^ 12 = (‖vec3 x y z‖ ^ 2) ^ 6 := by ring
      _ = R ^ 6 := by rw [h2]
      _ = S ^ 3 := by dsimp [S]; ring
  have hpoly : (1 + x ^ 4) * (1 + y ^ 4) * (1 + z ^ 4) ≤ 4 * (1 + S ^ 3) := by
    have h1 : (1 + x ^ 4) * (1 + y ^ 4) * (1 + z ^ 4) ≤ (1 + S) ^ 3 := by
      have hx : 1 + x ^ 4 ≤ 1 + S := by
        dsimp [S, R]
        nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hy : 1 + y ^ 4 ≤ 1 + S := by
        dsimp [S, R]
        nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hz : 1 + z ^ 4 ≤ 1 + S := by
        dsimp [S, R]
        nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hxy : (1 + x ^ 4) * (1 + y ^ 4) ≤ (1 + S) * (1 + S) :=
        mul_le_mul hx hy (by positivity) (by dsimp [S]; positivity)
      calc
        (1 + x ^ 4) * (1 + y ^ 4) * (1 + z ^ 4)
            ≤ ((1 + S) * (1 + S)) * (1 + S) :=
              mul_le_mul hxy hz (by positivity) (by dsimp [S]; positivity)
        _ = (1 + S) ^ 3 := by ring
    have h2 : (1 + S) ^ 3 ≤ 4 * (1 + S ^ 3) := by
      have hS0 : 0 ≤ S := by dsimp [S]; positivity
      nlinarith [sq_nonneg (S - 1)]
    exact h1.trans h2
  have hmul : (1 + x ^ 4) * (1 + y ^ 4) * (1 + z ^ 4) * ‖g (vec3 x y z)‖ ≤ 4 * (d0 + d12) := by
    calc
      (1 + x ^ 4) * (1 + y ^ 4) * (1 + z ^ 4) * ‖g (vec3 x y z)‖
          ≤ 4 * (1 + S ^ 3) * ‖g (vec3 x y z)‖ := by gcongr
      _ = 4 * (‖g (vec3 x y z)‖ + S ^ 3 * ‖g (vec3 x y z)‖) := by ring
      _ ≤ 4 * (d0 + d12) := by rw [← hS_eq]; linarith
  have hp1 : 0 < 1 + x ^ 4 := by positivity
  have hp2 : 0 < 1 + y ^ 4 := by positivity
  have hp3 : 0 < 1 + z ^ 4 := by positivity
  have hdiv3 : ‖g (vec3 x y z)‖ * (1 + x ^ 4) * (1 + y ^ 4) ≤
      4 * (d0 + d12) / (1 + z ^ 4) := (le_div_iff₀ hp3).mpr (by linarith)
  have hdiv2 : ‖g (vec3 x y z)‖ * (1 + x ^ 4) ≤
      4 * (d0 + d12) / (1 + z ^ 4) / (1 + y ^ 4) := (le_div_iff₀ hp2).mpr hdiv3
  have hdiv1 : ‖g (vec3 x y z)‖ ≤
      4 * (d0 + d12) / (1 + z ^ 4) / (1 + y ^ 4) / (1 + x ^ 4) := (le_div_iff₀ hp1).mpr hdiv2
  calc
    ‖g (vec3 x y z)‖ ≤ 4 * (d0 + d12) / (1 + z ^ 4) / (1 + y ^ 4) / (1 + x ^ 4) := hdiv1
    _ = 4 * (d0 + d12) * (1 + x ^ 4)⁻¹ * (1 + y ^ 4)⁻¹ * (1 + z ^ 4)⁻¹ := by field_simp

private lemma inv_one_add_pow_four_le_two_mul_inv_sq (u : ℝ) :
    (1 + u ^ 4)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u ^ 2 - 1)]

private lemma inv_one_add_pow_four_le_sq_inv_sq (u : ℝ) :
    (1 + u ^ 4)⁻¹ ≤ 2 * ((1 + u ^ 2)⁻¹) ^ 2 := by
  have h : (1 + u ^ 2) ^ 2 ≤ 2 * (1 + u ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma integral_eucl3_eq_iterated {H : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hH : Integrable H volume)
    (hslice : ∀ x : ℝ, Integrable (fun p : ℝ × ℝ ↦ H (vec3 x p.1 p.2)) (volume.prod volume)) :
    ∫ r : EuclideanSpace ℝ (Fin 3), H r = ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, H (vec3 x y z) := by
  let e1 : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let e2 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  let e3 : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
  let equiv3 : (ℝ × (ℝ × ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    ((MeasurableEquiv.refl ℝ).prodCongr e3).trans (e2.trans e1)
  have hp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hp2 : MeasurePreserving e2 (volume.prod volume) volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 0).symm
  have hp3 : MeasurePreserving e3 (volume.prod volume) volume :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0).symm).comp
      ((MeasurePreserving.id volume).prod
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm)
  have hpres : MeasurePreserving equiv3 (volume.prod (volume.prod volume)) volume :=
    (hp1.comp hp2).comp ((MeasurePreserving.id volume).prod hp3)
  have heval : ∀ q : ℝ × (ℝ × ℝ), equiv3 q = vec3 q.1 q.2.1 q.2.2 := fun q ↦ by
    rw [vec3_def]
    ext i
    fin_cases i <;> rfl
  have hint3 : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ H (vec3 q.1 q.2.1 q.2.2))
      (volume.prod (volume.prod volume)) := by
    have h := (hpres.integrable_comp_emb equiv3.measurableEmbedding).mpr hH
    exact h.congr (Eventually.of_forall fun q ↦ congrArg H (heval q))
  rw [← hpres.integral_comp']
  simp_rw [heval]
  rw [integral_prod _ hint3]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ integral_prod _ (hslice x))

private lemma fourierInv_real_eq_integral_exp_smul (g : ℝ → ℂ) (w : ℝ) :
    𝓕⁻ g w = ∫ v : ℝ, Complex.exp (↑(2 * π * w * v) * Complex.I) • g v := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp
  congr 2
  push_cast
  ring

private lemma physicsFourier3D_eq_mathlib_fourier (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (k : EuclideanSpace ℝ (Fin 3)) :
    physicsFourier3D f k = (𝓕 f) ((2 * π)⁻¹ • k) := by
  rw [physicsFourier3D_def, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun r' ↦ ?_)
  dsimp
  rw [mul_comm]
  congr 2
  have hinner : ⟪r', (2 * π)⁻¹ • k⟫ = (2 * π)⁻¹ * ⟪k, r'⟫ := by
    rw [inner_smul_right, real_inner_comm]
  rw [hinner]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')
  field_simp [hpi]

/-- The periodized sum $\sum_{\bm{n} \in \mathbb{Z}^2} f(\bm{r} + \bm{\ell}(\bm{n}))$ of a
3D Schwartz function is doubly-periodic in $(x, y)$ with periods $(L_x, L_y)$. -/
theorem quasi2D_periodized_periodic (Lx Ly : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (r : EuclideanSpace ℝ (Fin 3)) (m : ℤ × ℤ) :
    (∑' n : ℤ × ℤ, f (r + latticeShift2D Lx Ly m + latticeShift2D Lx Ly n)) =
      ∑' n : ℤ × ℤ, f (r + latticeShift2D Lx Ly n) := by
  have hshift : ∀ n : ℤ × ℤ,
      r + latticeShift2D Lx Ly m + latticeShift2D Lx Ly n =
        r + latticeShift2D Lx Ly (m + n) := fun n ↦ by
    apply ext_coord <;> simp <;> ring
  simp_rw [hshift]
  exact (Equiv.addLeft m).tsum_eq fun n ↦ f (r + latticeShift2D Lx Ly n)

private lemma inv_one_add_affine_sq_isBigO_cocompact {a x0 : ℝ} (ha : a ≠ 0) :
    (fun u : ℝ ↦ (1 + (x0 + u * a) ^ 2)⁻¹) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨4 / a ^ 2, ?_⟩
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  have hbd : ∀ u : ℝ, max 1 (2 * |x0| / |a|) ≤ |u| →
      (1 + (x0 + u * a) ^ 2)⁻¹ ≤ (4 / a ^ 2) * |u| ^ (-2 : ℝ) := by
    intro u hu
    have hu1 : 1 ≤ |u| := (le_max_left _ _).trans hu
    have hu2 : 2 * |x0| ≤ |u| * |a| := (div_le_iff₀ (abs_pos.mpr ha)).mp
      ((le_max_right _ _).trans hu)
    have htri : |u| * |a| / 2 ≤ |x0 + u * a| := by
      have h := abs_sub_abs_le_abs_sub (u * a) (-x0)
      rw [sub_neg_eq_add, add_comm (u * a) x0, abs_mul, abs_neg] at h
      linarith
    have hsq : (u * a) ^ 2 / 4 ≤ 1 + (x0 + u * a) ^ 2 := by
      have hsq' : (|u| * |a| / 2) ^ 2 ≤ |x0 + u * a| ^ 2 :=
        pow_le_pow_left₀ (by positivity) htri 2
      rw [div_pow, mul_pow, sq_abs, sq_abs, sq_abs] at hsq'
      linarith
    have hrpow : |u| ^ (-2 : ℝ) = 1 / u ^ 2 := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
        abs_mul_abs_self, ← sq, one_div]
    rw [hrpow]
    have hu_pos : 0 < (u * a) ^ 2 / 4 := by
      have : u ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hu1)
      have : u * a ≠ 0 := mul_ne_zero this ha
      positivity
    calc
      (1 + (x0 + u * a) ^ 2)⁻¹ ≤ ((u * a) ^ 2 / 4)⁻¹ := inv_anti₀ hu_pos hsq
      _ = (4 / a ^ 2) * (1 / u ^ 2) := by field_simp
  have hm_pos : 0 < max 1 (2 * |x0| / |a|) := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-max 1 (2 * |x0| / |a|))] with u hu
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hu_neg : u < 0 := lt_of_le_of_lt hu (neg_lt_zero.mpr hm_pos)
    exact hbd u (by rw [abs_of_neg hu_neg]; linarith)
  · filter_upwards [eventually_ge_atTop (max 1 (2 * |x0| / |a|))] with u hu
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hu
    exact hbd u (by rw [abs_of_pos hu_pos]; exact hu)

private lemma summable_inv_one_add_int_mul_sq {a x0 : ℝ} (ha : a ≠ 0) :
    Summable (fun n : ℤ ↦ (1 + (x0 + (n : ℝ) * a) ^ 2)⁻¹) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((inv_one_add_affine_sq_isBigO_cocompact ha).comp_tendsto Int.tendsto_coe_cofinite)

private lemma integrable_inv_one_add_pow_four : Integrable (fun u : ℝ ↦ (1 + u ^ 4)⁻¹) :=
  (integrable_inv_one_add_sq.const_mul 2).mono'
    (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_one_add_pow_four_le_two_mul_inv_sq u)

private lemma fourier_comp_mul_right {g : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (w : ℝ) :
    𝓕 (fun u : ℝ ↦ g (u * L)) w =
      (L : ℂ)⁻¹ * ∫ t : ℝ, g t * Complex.exp (-2 * π * Complex.I * (((w / L) * t : ℝ) : ℂ)) := by
  rw [fourier_real_eq_integral_exp_smul]
  have hsub : (fun u : ℝ ↦ Complex.exp (↑(-2 * π * u * w) * Complex.I) • g (u * L)) =
      fun u : ℝ ↦ (fun t : ℝ ↦ g t *
        Complex.exp (-2 * π * Complex.I * (((w / L) * t : ℝ) : ℂ))) (L * u) := by
    ext u
    simp only [smul_eq_mul, mul_comm L u]
    rw [mul_comm]
    congr 2
    push_cast
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hLc]
  rw [hsub, Measure.integral_comp_mul_left
    (fun t : ℝ ↦ g t * Complex.exp (-2 * π * Complex.I * (((w / L) * t : ℝ) : ℂ))) L]
  simp [abs_of_pos hL, Algebra.smul_def]

/-- Quasi-2D Poisson summation formula (Lemma 3.1, `new.tex:550--556`):
for a 3D Schwartz function $f : \mathbb{R}^3 \to \mathbb{C}$ and periods $L_x, L_y > 0$,
$\sum_{\bm{n} \in \mathbb{Z}^2} f(\bm{r} + \bm{\ell}(\bm{n}))
  = \frac{1}{2\pi L_x L_y} \sum_{\bm{n} \in \mathbb{Z}^2} \int_{\mathbb{R}}
    \widetilde{f}(k_x, k_y, k_z) e^{\mathsf{i} \bm{k}_{\bm{\rho}} \cdot \bm{\rho}}
    e^{\mathsf{i} k_z z}\,dk_z$. -/
theorem quasi2D_poisson_summation {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) (r : EuclideanSpace ℝ (Fin 3)) :
    (∑' n : ℤ × ℤ, f (r + latticeShift2D Lx Ly n)) =
      (1 / (2 * π * Lx * Ly) : ℂ) * ∑' n : ℤ × ℤ,
        (∫ kz : ℝ,
          physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
            Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) *
            Complex.exp (Complex.I * (kz : ℂ) * (coordZ r : ℂ))) := by
  obtain ⟨Cf, hCf_pos, hCf⟩ := schwartz3_factored_bound f
  obtain ⟨CF, hCF_pos, hCF⟩ := schwartz3_factored_bound (𝓕 f)
  let x := coordX r
  let y := coordY r
  let z := coordZ r
  have hCf2 : ∀ x' y' z' : ℝ,
      ‖f (vec3 x' y' z')‖ ≤ (8 * Cf) * (1 + x' ^ 2)⁻¹ * (1 + y' ^ 2)⁻¹ * (1 + z' ^ 2)⁻¹ := by
    intro x' y' z'
    calc
      ‖f (vec3 x' y' z')‖
          ≤ Cf * (1 + x' ^ 4)⁻¹ * (1 + y' ^ 4)⁻¹ * (1 + z' ^ 4)⁻¹ := hCf x' y' z'
      _ ≤ Cf * (2 * (1 + x' ^ 2)⁻¹) * (2 * (1 + y' ^ 2)⁻¹) * (2 * (1 + z' ^ 2)⁻¹) := by
            have h1 := inv_one_add_pow_four_le_two_mul_inv_sq x'
            have h2 := inv_one_add_pow_four_le_two_mul_inv_sq y'
            have h3 := inv_one_add_pow_four_le_two_mul_inv_sq z'
            have h12 : Cf * (1 + x' ^ 4)⁻¹ * (1 + y' ^ 4)⁻¹ ≤
                Cf * (2 * (1 + x' ^ 2)⁻¹) * (2 * (1 + y' ^ 2)⁻¹) := by
              have ha : Cf * (1 + x' ^ 4)⁻¹ ≤ Cf * (2 * (1 + x' ^ 2)⁻¹) := by gcongr
              exact mul_le_mul ha h2 (by positivity) (by positivity)
            exact mul_le_mul h12 h3 (by positivity) (by positivity)
      _ = (8 * Cf) * (1 + x' ^ 2)⁻¹ * (1 + y' ^ 2)⁻¹ * (1 + z' ^ 2)⁻¹ := by ring
  let φ2D : ℝ → ℝ → ℝ → ℂ := fun wx wy z' ↦
    ∫ x' : ℝ, ∫ y' : ℝ, f (vec3 x' y' z') *
      Complex.exp (-2 * π * Complex.I * ((wx * x' + wy * y' : ℝ) : ℂ))
  have hint_xy : ∀ wx wy z' : ℝ, Integrable (fun p : ℝ × ℝ ↦
      f (vec3 p.1 p.2 z') *
        Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ)))
      (volume.prod volume) := by
    intro wx wy z'
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        ((8 * Cf) * (1 + z' ^ 2)⁻¹ * (1 + p.1 ^ 2)⁻¹) * (1 + p.2 ^ 2)⁻¹) (volume.prod volume) :=
      (integrable_inv_one_add_sq.const_mul _).mul_prod integrable_inv_one_add_sq
    refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    have hce : ‖Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ))‖ = 1 := by
      have h1 : -2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ) =
          ((-2 * π * (wx * p.1 + wy * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hce, mul_one]
    linarith [hCf2 p.1 p.2 z']
  have hφ_bound : ∀ wx wy z' : ℝ, ‖φ2D wx wy z'‖ ≤ 8 * Cf * π ^ 2 * (1 + z' ^ 2)⁻¹ := by
    intro wx wy z'
    dsimp [φ2D]
    rw [← integral_prod _ (hint_xy wx wy z')]
    calc
      ‖∫ p : ℝ × ℝ, f (vec3 p.1 p.2 z') *
          Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ)) ∂volume.prod volume‖
          ≤ ∫ p : ℝ × ℝ,
              ((8 * Cf) * (1 + z' ^ 2)⁻¹ * (1 + p.1 ^ 2)⁻¹) * (1 + p.2 ^ 2)⁻¹
              ∂volume.prod volume := by
            refine norm_integral_le_of_norm_le
              ((integrable_inv_one_add_sq.const_mul _).mul_prod integrable_inv_one_add_sq)
              (Eventually.of_forall fun p ↦ ?_)
            have hce :
                ‖Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ))‖ = 1 := by
              have h1 : -2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ) =
                  ((-2 * π * (wx * p.1 + wy * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [h1, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hce, mul_one]
            linarith [hCf2 p.1 p.2 z']
      _ = (∫ x' : ℝ, (8 * Cf) * (1 + z' ^ 2)⁻¹ * (1 + x' ^ 2)⁻¹) *
            (∫ y' : ℝ, (1 + y' ^ 2)⁻¹) :=
          integral_prod_mul (fun x' : ℝ ↦ (8 * Cf) * (1 + z' ^ 2)⁻¹ * (1 + x' ^ 2)⁻¹)
            (fun y' : ℝ ↦ (1 + y' ^ 2)⁻¹)
      _ = 8 * Cf * π ^ 2 * (1 + z' ^ 2)⁻¹ := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]
            ring
  have hφ_cont : ∀ wx wy : ℝ, Continuous (φ2D wx wy) := by
    intro wx wy
    have heq : φ2D wx wy = fun z' : ℝ ↦
        ∫ p : ℝ × ℝ, f (vec3 p.1 p.2 z') *
          Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ))
          ∂volume.prod volume := by
      ext z'; exact (integral_prod _ (hint_xy wx wy z')).symm
    rw [heq]
    refine continuous_of_dominated
      (fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun z' ↦ Eventually.of_forall fun p ↦ ?_)
      ((integrable_inv_one_add_sq.const_mul (8 * Cf)).mul_prod integrable_inv_one_add_sq)
      (Eventually.of_forall fun _ ↦ by fun_prop)
    have hce : ‖Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ))‖ = 1 := by
      have h1 : -2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ) =
          ((-2 * π * (wx * p.1 + wy * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hce, mul_one]
    have hz1 : (1 + z' ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    calc
      ‖f (vec3 p.1 p.2 z')‖
          ≤ (8 * Cf) * (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ * (1 + z' ^ 2)⁻¹ := hCf2 p.1 p.2 z'
      _ ≤ (8 * Cf) * (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ * 1 := by gcongr
      _ = (8 * Cf) * (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ := mul_one _
  have hφ_int : ∀ wx wy : ℝ, Integrable (φ2D wx wy) := fun wx wy ↦
    (integrable_inv_one_add_sq.const_mul (8 * Cf * π ^ 2)).mono'
      (hφ_cont wx wy).aestronglyMeasurable (Eventually.of_forall (hφ_bound wx wy))
  have hφ_fourier : ∀ wx wy wz : ℝ, 𝓕 (φ2D wx wy) wz = (𝓕 f) (vec3 wx wy wz) := by
    intro wx wy wz
    rw [fourier_real_eq_integral_exp_smul, SchwartzMap.fourier_coe, Real.fourier_eq']
    have h3D_int : Integrable (fun r' : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (↑(-2 * π * ⟪r', vec3 wx wy wz⟫) * Complex.I) • f r') volume := by
      refine (f.integrable (μ := volume)).norm.mono'
        (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun r' ↦ ?_)
      simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]
    have h3D_slice : ∀ x' : ℝ, Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (↑(-2 * π * ⟪vec3 x' p.1 p.2, vec3 wx wy wz⟫) * Complex.I) •
          f (vec3 x' p.1 p.2))
        (volume.prod volume) := by
      intro x'
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          ((8 * Cf) * (1 + x' ^ 2)⁻¹ * (1 + p.1 ^ 2)⁻¹) * (1 + p.2 ^ 2)⁻¹)
          (volume.prod volume) :=
        (integrable_inv_one_add_sq.const_mul _).mul_prod integrable_inv_one_add_sq
      refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      linarith [hCf2 x' p.1 p.2]
    rw [integral_eucl3_eq_iterated h3D_int h3D_slice]
    have hprod_zxy : Integrable (Function.uncurry fun z' (p : ℝ × ℝ) ↦
        Complex.exp (↑(-2 * π * z' * wz) * Complex.I) *
          (f (vec3 p.1 p.2 z') *
            Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ))))
        (volume.prod (volume.prod volume)) := by
      have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
          ((8 * Cf) * (1 + q.1 ^ 2)⁻¹) * ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹))
          (volume.prod (volume.prod volume)) :=
        (integrable_inv_one_add_sq.const_mul (8 * Cf)).mul_prod
          (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)
      refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      dsimp [Function.uncurry]
      have hc1 : ‖Complex.exp (↑(-2 * π * q.1 * wz) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      have hc2 :
          ‖Complex.exp (-2 * π * Complex.I * ((wx * q.2.1 + wy * q.2.2 : ℝ) : ℂ))‖ = 1 := by
        have h1 : -2 * π * Complex.I * ((wx * q.2.1 + wy * q.2.2 : ℝ) : ℂ) =
            ((-2 * π * (wx * q.2.1 + wy * q.2.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hc1, hc2, one_mul, mul_one]
      linarith [hCf2 q.2.1 q.2.2 q.1]
    have hLHS : (∫ z' : ℝ, Complex.exp (↑(-2 * π * z' * wz) * Complex.I) • φ2D wx wy z') =
        ∫ z' : ℝ, ∫ p : ℝ × ℝ,
          Complex.exp (↑(-2 * π * z' * wz) * Complex.I) *
            (f (vec3 p.1 p.2 z') *
              Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ)))
          ∂volume.prod volume := by
      refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
      simp only [smul_eq_mul, φ2D]
      rw [← integral_prod _ (hint_xy wx wy z'), ← integral_const_mul]
    rw [hLHS, MeasureTheory.integral_integral_swap hprod_zxy]
    have hprod_xy : Integrable (fun p : ℝ × ℝ ↦
        ∫ z' : ℝ, Complex.exp (↑(-2 * π * z' * wz) * Complex.I) *
          (f (vec3 p.1 p.2 z') *
            Complex.exp (-2 * π * Complex.I * ((wx * p.1 + wy * p.2 : ℝ) : ℂ))))
        (volume.prod volume) := hprod_zxy.swap.integral_prod_left
    rw [integral_prod _ hprod_xy]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
    simp only [inner_vec3, smul_eq_mul]
    have hexp : Complex.exp (↑(-2 * π * z' * wz) * Complex.I) *
        (f (vec3 x' y' z') *
          Complex.exp (-2 * π * Complex.I * ((wx * x' + wy * y' : ℝ) : ℂ))) =
        (Complex.exp (↑(-2 * π * z' * wz) * Complex.I) *
          Complex.exp (-2 * π * Complex.I * ((wx * x' + wy * y' : ℝ) : ℂ))) *
          f (vec3 x' y' z') := by ring
    rw [hexp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFφ_int : ∀ wx wy : ℝ, Integrable (𝓕 (φ2D wx wy)) := by
    intro wx wy
    rw [show 𝓕 (φ2D wx wy) = fun wz ↦ (𝓕 f) (vec3 wx wy wz) from funext (hφ_fourier wx wy)]
    exact (integrable_inv_one_add_pow_four.const_mul CF).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun wz ↦ by
        have hx1 : (1 + wx ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (wx ^ 2)])
        have hy1 : (1 + wy ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (wy ^ 2)])
        calc
          ‖(𝓕 f) (vec3 wx wy wz)‖
              ≤ CF * (1 + wx ^ 4)⁻¹ * (1 + wy ^ 4)⁻¹ * (1 + wz ^ 4)⁻¹ := hCF wx wy wz
          _ ≤ CF * 1 * 1 * (1 + wz ^ 4)⁻¹ := by gcongr
          _ = CF * (1 + wz ^ 4)⁻¹ := by ring)
  have hφ_dual4 : ∀ wx wy : ℝ,
      ‖φ2D wx wy z‖ ≤ 2 * CF * π * (1 + wx ^ 4)⁻¹ * (1 + wy ^ 4)⁻¹ := by
    intro wx wy
    have hinv := congrFun ((hφ_cont wx wy).fourierInv_fourier_eq (hφ_int wx wy) (hFφ_int wx wy)) z
    rw [← hinv, fourierInv_real_eq_integral_exp_smul]
    simp_rw [hφ_fourier wx wy, smul_eq_mul]
    calc
      ‖∫ wz : ℝ, Complex.exp (↑(2 * π * z * wz) * Complex.I) * (𝓕 f) (vec3 wx wy wz)‖
          ≤ ∫ wz : ℝ,
              (CF * (1 + wx ^ 4)⁻¹ * (1 + wy ^ 4)⁻¹) * (2 * (1 + wz ^ 2)⁻¹) := by
            refine norm_integral_le_of_norm_le
              ((integrable_inv_one_add_sq.const_mul 2).const_mul _)
              (Eventually.of_forall fun wz ↦ ?_)
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            exact (hCF wx wy wz).trans (by
              gcongr
              exact inv_one_add_pow_four_le_two_mul_inv_sq wz)
      _ = 2 * CF * π * (1 + wx ^ 4)⁻¹ * (1 + wy ^ 4)⁻¹ := by
            rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
            ring
  have hφ_inv : ∀ (n : ℤ × ℤ),
      (1 / (2 * π) : ℂ) *
        (∫ kz : ℝ,
          physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
            Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) *
            Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
      φ2D ((n.1 : ℝ) / Lx) ((n.2 : ℝ) / Ly) z *
        Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) := by
    intro n
    let wx : ℝ := (n.1 : ℝ) / Lx
    let wy : ℝ := (n.2 : ℝ) / Ly
    have hinv := congrFun ((hφ_cont wx wy).fourierInv_fourier_eq (hφ_int wx wy) (hFφ_int wx wy)) z
    rw [fourierInv_real_eq_integral_exp_smul] at hinv
    simp_rw [hφ_fourier wx wy, smul_eq_mul] at hinv
    have hfactor : (∫ kz : ℝ,
        physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
          Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) *
          Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
        Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) *
          ∫ kz : ℝ,
            physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
              Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hfactor]
    have hchange : (1 / (2 * π) : ℂ) *
        (∫ kz : ℝ,
          physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
            Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
        ∫ wz : ℝ, Complex.exp (↑(2 * π * z * wz) * Complex.I) * (𝓕 f) (vec3 wx wy wz) := by
      let G : ℝ → ℂ := fun wz ↦
        Complex.exp (↑(2 * π * z * wz) * Complex.I) * (𝓕 f) (vec3 wx wy wz)
      have h2pi : (2 * (π : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')
      have hrewrite : (fun kz : ℝ ↦
          physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
            Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) =
          fun kz : ℝ ↦ G ((2 * π)⁻¹ * kz) := by
        ext kz
        dsimp [G]
        rw [physicsFourier3D_eq_mathlib_fourier]
        have hv : (2 * π)⁻¹ • vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz =
            vec3 wx wy ((2 * π)⁻¹ * kz) := by
          apply ext_coord <;> simp [wx, wy] <;> field_simp [pi_pos.ne']
        rw [hv, mul_comm]
        congr 2
        push_cast
        field_simp [h2pi]
      rw [hrewrite, Measure.integral_comp_mul_left G (2 * π)⁻¹]
      simp [G, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), Algebra.smul_def, ← mul_assoc,
        div_eq_inv_mul]
    calc
      (1 / (2 * π) : ℂ) *
          (Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) *
            ∫ kz : ℝ,
              physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
                Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ)))
          = Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) *
              ((1 / (2 * π) : ℂ) *
                ∫ kz : ℝ,
                  physicsFourier3D f
                      (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
                    Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))) := by ring
      _ = Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) * φ2D wx wy z := by
            rw [hchange, hinv]
      _ = φ2D wx wy z * Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) := mul_comm _ _
  -- 1D partial Fourier transform in `x`:
  let φ1D : ℝ → ℝ → ℂ := fun wx y' ↦
    ∫ x' : ℝ, f (vec3 x' y' z) * Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))
  have hφ1D_y4 : ∀ wx y' : ℝ, ‖φ1D wx y'‖ ≤ 2 * Cf * π * (1 + y' ^ 4)⁻¹ := by
    intro wx y'
    dsimp [φ1D]
    calc
      ‖∫ x' : ℝ, f (vec3 x' y' z) * Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))‖
          ≤ ∫ x' : ℝ, (Cf * (1 + y' ^ 4)⁻¹) * (2 * (1 + x' ^ 2)⁻¹) := by
            refine norm_integral_le_of_norm_le
              ((integrable_inv_one_add_sq.const_mul 2).const_mul _)
              (Eventually.of_forall fun x' ↦ ?_)
            have hce : ‖Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))‖ = 1 := by
              have h1 : -2 * π * Complex.I * ((wx * x' : ℝ) : ℂ) =
                  ((-2 * π * (wx * x') : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [h1, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hce, mul_one]
            have hz1 : (1 + z ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (z ^ 2)])
            have hx2 := inv_one_add_pow_four_le_two_mul_inv_sq x'
            calc
              ‖f (vec3 x' y' z)‖
                  ≤ Cf * (1 + x' ^ 4)⁻¹ * (1 + y' ^ 4)⁻¹ * (1 + z ^ 4)⁻¹ := hCf x' y' z
              _ ≤ Cf * (2 * (1 + x' ^ 2)⁻¹) * (1 + y' ^ 4)⁻¹ * 1 := by
                    have h12 : Cf * (1 + x' ^ 4)⁻¹ * (1 + y' ^ 4)⁻¹ ≤
                        Cf * (2 * (1 + x' ^ 2)⁻¹) * (1 + y' ^ 4)⁻¹ := by gcongr
                    exact mul_le_mul h12 hz1 (by positivity) (by positivity)
              _ = (Cf * (1 + y' ^ 4)⁻¹) * (2 * (1 + x' ^ 2)⁻¹) := by ring
      _ = 2 * Cf * π * (1 + y' ^ 4)⁻¹ := by
            rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
            ring
  have hφ1D_cont : ∀ wx : ℝ, Continuous (φ1D wx) := fun wx ↦ by
    refine continuous_of_dominated
      (fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun y' ↦ Eventually.of_forall fun x' ↦ ?_)
      (integrable_inv_one_add_sq.const_mul (2 * Cf))
      (Eventually.of_forall fun _ ↦ by fun_prop)
    have hce : ‖Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))‖ = 1 := by
      have h1 : -2 * π * Complex.I * ((wx * x' : ℝ) : ℂ) =
          ((-2 * π * (wx * x') : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hce, mul_one]
    have hy1 : (1 + y' ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y' ^ 2)])
    have hz1 : (1 + z ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (z ^ 2)])
    have hx2 := inv_one_add_pow_four_le_two_mul_inv_sq x'
    calc
      ‖f (vec3 x' y' z)‖
          ≤ Cf * (1 + x' ^ 4)⁻¹ * (1 + y' ^ 4)⁻¹ * (1 + z ^ 4)⁻¹ := hCf x' y' z
      _ ≤ Cf * (2 * (1 + x' ^ 2)⁻¹) * 1 * 1 := by
            have h1 : Cf * (1 + x' ^ 4)⁻¹ ≤ Cf * (2 * (1 + x' ^ 2)⁻¹) := by gcongr
            have h2 := mul_le_mul h1 hy1 (by positivity) (by positivity)
            exact mul_le_mul h2 hz1 (by positivity) (by positivity)
      _ = 2 * Cf * (1 + x' ^ 2)⁻¹ := by ring
  have hφ1D_int : ∀ wx : ℝ, Integrable (φ1D wx) := fun wx ↦
    (integrable_inv_one_add_pow_four.const_mul (2 * Cf * π)).mono'
      (hφ1D_cont wx).aestronglyMeasurable (Eventually.of_forall (hφ1D_y4 wx))
  have hφ1D_fourier : ∀ wx wy : ℝ, 𝓕 (φ1D wx) wy = φ2D wx wy z := by
    intro wx wy
    rw [fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    dsimp [φ1D, φ2D]
    have hswap_xy : Integrable (Function.uncurry fun y'' x' ↦
        Complex.exp (↑(-2 * π * y'' * wy) * Complex.I) *
          (f (vec3 x' y'' z) * Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          ((8 * Cf) * (1 + p.1 ^ 2)⁻¹) * (1 + p.2 ^ 2)⁻¹) (volume.prod volume) :=
        (integrable_inv_one_add_sq.const_mul (8 * Cf)).mul_prod integrable_inv_one_add_sq
      refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      dsimp [Function.uncurry]
      have hc1 : ‖Complex.exp (↑(-2 * π * p.1 * wy) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      have hc2 : ‖Complex.exp (-2 * π * Complex.I * ((wx * p.2 : ℝ) : ℂ))‖ = 1 := by
        have h1 : -2 * π * Complex.I * ((wx * p.2 : ℝ) : ℂ) =
            ((-2 * π * (wx * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hc1, hc2, one_mul, mul_one]
      have hz1 : (1 + z ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      calc
        ‖f (vec3 p.2 p.1 z)‖
            ≤ (8 * Cf) * (1 + p.2 ^ 2)⁻¹ * (1 + p.1 ^ 2)⁻¹ * (1 + z ^ 2)⁻¹ := hCf2 p.2 p.1 z
        _ ≤ (8 * Cf) * (1 + p.2 ^ 2)⁻¹ * (1 + p.1 ^ 2)⁻¹ * 1 := by gcongr
        _ = ((8 * Cf) * (1 + p.1 ^ 2)⁻¹) * (1 + p.2 ^ 2)⁻¹ := by ring
    have hl : (∫ y'' : ℝ, Complex.exp (↑(-2 * π * y'' * wy) * Complex.I) *
        ∫ x' : ℝ, f (vec3 x' y'' z) *
          Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))) =
        ∫ y'' : ℝ, ∫ x' : ℝ,
          Complex.exp (↑(-2 * π * y'' * wy) * Complex.I) *
            (f (vec3 x' y'' z) * Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))) :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm)
    rw [hl, MeasureTheory.integral_integral_swap hswap_xy]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun y'' ↦ ?_)
    dsimp
    have hexp : Complex.exp (↑(-2 * π * y'' * wy) * Complex.I) *
        (f (vec3 x' y'' z) * Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))) =
        f (vec3 x' y'' z) * (Complex.exp (↑(-2 * π * y'' * wy) * Complex.I) *
          Complex.exp (-2 * π * Complex.I * ((wx * x' : ℝ) : ℂ))) := by ring
    rw [hexp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hφ1D_wx4 : ∀ wx y' : ℝ, ‖φ1D wx y'‖ ≤ 4 * CF * π ^ 2 * (1 + wx ^ 4)⁻¹ := by
    intro wx y'
    have hcont_F : Continuous (𝓕 (φ1D wx)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (hφ1D_int wx)
    have hF_int : Integrable (𝓕 (φ1D wx)) := by
      refine (integrable_inv_one_add_pow_four.const_mul
        (2 * CF * π * (1 + wx ^ 4)⁻¹)).mono' hcont_F.aestronglyMeasurable
        (Eventually.of_forall fun wy ↦ ?_)
      rw [hφ1D_fourier wx wy]
      exact hφ_dual4 wx wy
    have hinv := congrFun ((hφ1D_cont wx).fourierInv_fourier_eq (hφ1D_int wx) hF_int) y'
    rw [← hinv, fourierInv_real_eq_integral_exp_smul]
    simp_rw [hφ1D_fourier wx, smul_eq_mul]
    calc
      ‖∫ wy : ℝ, Complex.exp (↑(2 * π * y' * wy) * Complex.I) * φ2D wx wy z‖
          ≤ ∫ wy : ℝ, (2 * CF * π * (1 + wx ^ 4)⁻¹) * (2 * (1 + wy ^ 2)⁻¹) := by
            refine norm_integral_le_of_norm_le
              ((integrable_inv_one_add_sq.const_mul 2).const_mul _)
              (Eventually.of_forall fun wy ↦ ?_)
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            exact (hφ_dual4 wx wy).trans (by
              gcongr
              exact inv_one_add_pow_four_le_two_mul_inv_sq wy)
      _ = 4 * CF * π ^ 2 * (1 + wx ^ 4)⁻¹ := by
            rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
            ring
  let M1 : ℝ := max (2 * Cf * π) (4 * CF * π ^ 2) + 1
  have hM1_pos : 0 < M1 := by
    have : 0 ≤ max (2 * Cf * π) (4 * CF * π ^ 2) := le_max_of_le_left (by positivity)
    dsimp [M1]; linarith
  have hφ1D_joint : ∀ wx y' : ℝ,
      ‖φ1D wx y'‖ ≤ 2 * M1 * (1 + wx ^ 2)⁻¹ * (1 + y' ^ 2)⁻¹ := by
    intro wx y'
    have hb1 : ‖φ1D wx y'‖ ≤ M1 * (1 + wx ^ 4)⁻¹ := by
      have hle : 4 * CF * π ^ 2 ≤ M1 := by
        dsimp [M1]; linarith [le_max_right (2 * Cf * π) (4 * CF * π ^ 2)]
      exact (hφ1D_wx4 wx y').trans (by gcongr)
    have hb2 : ‖φ1D wx y'‖ ≤ M1 * (1 + y' ^ 4)⁻¹ := by
      have hle : 2 * Cf * π ≤ M1 := by
        dsimp [M1]; linarith [le_max_left (2 * Cf * π) (4 * CF * π ^ 2)]
      exact (hφ1D_y4 wx y').trans (by gcongr)
    have hsq : ‖φ1D wx y'‖ ^ 2 ≤ (2 * M1 * (1 + wx ^ 2)⁻¹ * (1 + y' ^ 2)⁻¹) ^ 2 := by
      have hs1 := inv_one_add_pow_four_le_sq_inv_sq wx
      have hs2 := inv_one_add_pow_four_le_sq_inv_sq y'
      calc
        ‖φ1D wx y'‖ ^ 2 = ‖φ1D wx y'‖ * ‖φ1D wx y'‖ := sq _
        _ ≤ (M1 * (1 + wx ^ 4)⁻¹) * (M1 * (1 + y' ^ 4)⁻¹) :=
              mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        _ ≤ (M1 * (2 * ((1 + wx ^ 2)⁻¹) ^ 2)) * (M1 * (2 * ((1 + y' ^ 2)⁻¹) ^ 2)) := by
              gcongr
        _ = (2 * M1 * (1 + wx ^ 2)⁻¹ * (1 + y' ^ 2)⁻¹) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  -- 1D Poisson summation in `x` for each `y'`:
  have hpoisson_x : ∀ y' : ℝ,
      (∑' nx : ℤ, f (vec3 (x + (nx : ℝ) * Lx) y' z)) =
        ∑' mx : ℤ, (Lx : ℂ)⁻¹ * φ1D ((mx : ℝ) / Lx) y' *
          Complex.exp (2 * π * Complex.I * (mx : ℂ) * ((x / Lx : ℝ) : ℂ)) := by
    intro y'
    let gx : ℝ → ℂ := fun u ↦ f (vec3 (u * Lx) y' z)
    have hgx_cont : Continuous gx := by dsimp [gx]; fun_prop
    have hgx_decay : gx =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
      refine (IsBigO.of_bound (8 * Cf) (Eventually.of_forall fun u ↦ ?_)).trans
        (inv_one_add_affine_sq_isBigO_cocompact (x0 := 0) hLx.ne')
      rw [zero_add, Real.norm_of_nonneg (by positivity)]
      have hy1 : (1 + y' ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hz1 : (1 + z ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      calc
        ‖gx u‖ ≤ (8 * Cf) * (1 + (u * Lx) ^ 2)⁻¹ * (1 + y' ^ 2)⁻¹ * (1 + z ^ 2)⁻¹ :=
            hCf2 (u * Lx) y' z
        _ ≤ (8 * Cf) * (1 + (u * Lx) ^ 2)⁻¹ * 1 * 1 := by gcongr
        _ = (8 * Cf) * (1 + (u * Lx) ^ 2)⁻¹ := by ring
    have hFgx : ∀ w : ℝ, 𝓕 gx w = (Lx : ℂ)⁻¹ * φ1D (w / Lx) y' := fun w ↦
      fourier_comp_mul_right (g := fun t ↦ f (vec3 t y' z)) hLx w
    have hs_Fgx : Summable (fun mx : ℤ ↦ 𝓕 gx mx) := by
      refine Summable.of_norm_bounded
        ((summable_inv_one_add_int_mul_sq (x0 := 0) (inv_ne_zero hLx.ne')).mul_left
          (Lx⁻¹ * (2 * M1))) fun mx ↦ ?_
      rw [hFgx, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hLx.le, zero_add,
        ← div_eq_mul_inv]
      have hy1 : (1 + y' ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      calc
        Lx⁻¹ * ‖φ1D ((mx : ℝ) / Lx) y'‖
            ≤ Lx⁻¹ * (2 * M1 * (1 + ((mx : ℝ) / Lx) ^ 2)⁻¹ * (1 + y' ^ 2)⁻¹) := by
              gcongr; exact hφ1D_joint _ _
        _ ≤ Lx⁻¹ * (2 * M1 * (1 + ((mx : ℝ) / Lx) ^ 2)⁻¹ * 1) := by gcongr
        _ = Lx⁻¹ * (2 * M1) * (1 + ((mx : ℝ) / Lx) ^ 2)⁻¹ := by ring
    have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hgx_cont one_lt_two
      hgx_decay hs_Fgx (x / Lx)
    have hl : (∑' nx : ℤ, gx (x / Lx + (nx : ℝ))) =
        ∑' nx : ℤ, f (vec3 (x + (nx : ℝ) * Lx) y' z) := by
      refine tsum_congr fun nx ↦ ?_
      dsimp [gx]
      congr 2
      field_simp [hLx.ne']
    rw [hl] at hp
    rw [hp]
    refine tsum_congr fun mx ↦ ?_
    rw [hFgx, fourier_coe_apply]
    simp [div_one]
  -- 1D Poisson summation in `y` for each `mx`:
  have hpoisson_y : ∀ mx : ℤ,
      (∑' ny : ℤ, φ1D ((mx : ℝ) / Lx) (y + (ny : ℝ) * Ly)) =
        ∑' my : ℤ, (Ly : ℂ)⁻¹ * φ2D ((mx : ℝ) / Lx) ((my : ℝ) / Ly) z *
          Complex.exp (2 * π * Complex.I * (my : ℂ) * ((y / Ly : ℝ) : ℂ)) := by
    intro mx
    let wx : ℝ := (mx : ℝ) / Lx
    let gy : ℝ → ℂ := fun v ↦ φ1D wx (v * Ly)
    have hgy_cont : Continuous gy := (hφ1D_cont wx).comp (by fun_prop)
    have hgy_decay : gy =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
      refine (IsBigO.of_bound (2 * M1) (Eventually.of_forall fun v ↦ ?_)).trans
        (inv_one_add_affine_sq_isBigO_cocompact (x0 := 0) hLy.ne')
      rw [zero_add, Real.norm_of_nonneg (by positivity)]
      have hx1 : (1 + wx ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      calc
        ‖gy v‖ ≤ 2 * M1 * (1 + wx ^ 2)⁻¹ * (1 + (v * Ly) ^ 2)⁻¹ := hφ1D_joint wx (v * Ly)
        _ ≤ 2 * M1 * 1 * (1 + (v * Ly) ^ 2)⁻¹ := by gcongr
        _ = (2 * M1) * (1 + (v * Ly) ^ 2)⁻¹ := by ring
    have hFgy : ∀ w : ℝ, 𝓕 gy w = (Ly : ℂ)⁻¹ * φ2D wx (w / Ly) z := by
      intro w
      rw [fourier_comp_mul_right (g := φ1D wx) hLy w]
      congr 1
      refine ( ?_ : _ = 𝓕 (φ1D wx) (w / Ly)).trans (hφ1D_fourier wx (w / Ly))
      rw [fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp
      rw [mul_comm]
      congr 2
      push_cast
      ring
    have hs_Fgy : Summable (fun my : ℤ ↦ 𝓕 gy my) := by
      refine Summable.of_norm_bounded
        ((summable_inv_one_add_int_mul_sq (x0 := 0) (inv_ne_zero hLy.ne')).mul_left
          (Ly⁻¹ * (4 * CF * π))) fun my ↦ ?_
      rw [hFgy, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hLy.le, zero_add,
        ← div_eq_mul_inv]
      have hx1 : (1 + wx ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (wx ^ 2)])
      have hy2 := inv_one_add_pow_four_le_two_mul_inv_sq ((my : ℝ) / Ly)
      calc
        Ly⁻¹ * ‖φ2D wx ((my : ℝ) / Ly) z‖
            ≤ Ly⁻¹ * (2 * CF * π * (1 + wx ^ 4)⁻¹ * (1 + ((my : ℝ) / Ly) ^ 4)⁻¹) := by
              gcongr; exact hφ_dual4 wx _
        _ ≤ Ly⁻¹ * (2 * CF * π * 1 * (2 * (1 + ((my : ℝ) / Ly) ^ 2)⁻¹)) := by gcongr
        _ = Ly⁻¹ * (4 * CF * π) * (1 + ((my : ℝ) / Ly) ^ 2)⁻¹ := by ring
    have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hgy_cont one_lt_two
      hgy_decay hs_Fgy (y / Ly)
    have hl : (∑' ny : ℤ, gy (y / Ly + (ny : ℝ))) =
        ∑' ny : ℤ, φ1D wx (y + (ny : ℝ) * Ly) := by
      refine tsum_congr fun ny ↦ ?_
      dsimp [gy]
      congr 1
      field_simp [hLy.ne']
    rw [hl] at hp
    rw [hp]
    refine tsum_congr fun my ↦ ?_
    rw [hFgy, fourier_coe_apply]
    dsimp [wx]
    simp only [div_one]
  -- Summability on `ℤ × ℤ` for Fubini/commutation of lattice sums:
  have hs_sx : Summable (fun nx : ℤ ↦ (1 + (x + (nx : ℝ) * Lx) ^ 2)⁻¹) :=
    summable_inv_one_add_int_mul_sq hLx.ne'
  have hs_sy : Summable (fun ny : ℤ ↦ (1 + (y + (ny : ℝ) * Ly) ^ 2)⁻¹) :=
    summable_inv_one_add_int_mul_sq hLy.ne'
  have hs_mx : Summable (fun mx : ℤ ↦ (1 + ((mx : ℝ) / Lx) ^ 2)⁻¹) := by
    simpa [zero_add, div_eq_mul_inv] using
      summable_inv_one_add_int_mul_sq (x0 := 0) (inv_ne_zero hLx.ne')
  have hs_my : Summable (fun my : ℤ ↦ (1 + ((my : ℝ) / Ly) ^ 2)⁻¹) := by
    simpa [zero_add, div_eq_mul_inv] using
      summable_inv_one_add_int_mul_sq (x0 := 0) (inv_ne_zero hLy.ne')
  have hs_lhs : Summable (fun n : ℤ × ℤ ↦ f (r + latticeShift2D Lx Ly n)) := by
    refine Summable.of_norm_bounded
      ((hs_sx.mul_of_nonneg hs_sy (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (8 * Cf)) fun n ↦ ?_
    have hr_eq : r + latticeShift2D Lx Ly n =
        vec3 (x + (n.1 : ℝ) * Lx) (y + (n.2 : ℝ) * Ly) z := by
      apply ext_coord <;> simp [x, y, z]
    rw [hr_eq]
    have hz1 : (1 + z ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    calc
      ‖f (vec3 (x + (n.1 : ℝ) * Lx) (y + (n.2 : ℝ) * Ly) z)‖
          ≤ (8 * Cf) * (1 + (x + (n.1 : ℝ) * Lx) ^ 2)⁻¹ *
              (1 + (y + (n.2 : ℝ) * Ly) ^ 2)⁻¹ * (1 + z ^ 2)⁻¹ := hCf2 _ _ _
      _ ≤ (8 * Cf) * (1 + (x + (n.1 : ℝ) * Lx) ^ 2)⁻¹ *
              (1 + (y + (n.2 : ℝ) * Ly) ^ 2)⁻¹ * 1 := by gcongr
      _ = (8 * Cf) * ((1 + (x + (n.1 : ℝ) * Lx) ^ 2)⁻¹ *
              (1 + (y + (n.2 : ℝ) * Ly) ^ 2)⁻¹) := by ring
  have hs_mid : Summable (fun p : ℤ × ℤ ↦
      (Lx : ℂ)⁻¹ * φ1D ((p.2 : ℝ) / Lx) (y + (p.1 : ℝ) * Ly) *
        Complex.exp (2 * π * Complex.I * (p.2 : ℂ) * ((x / Lx : ℝ) : ℂ))) := by
    refine Summable.of_norm_bounded
      ((hs_sy.mul_of_nonneg hs_mx (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (Lx⁻¹ * (2 * M1))) fun p ↦ ?_
    have hce : ‖Complex.exp (2 * π * Complex.I * (p.2 : ℂ) * ((x / Lx : ℝ) : ℂ))‖ = 1 := by
      have h1 : 2 * π * Complex.I * (p.2 : ℂ) * ((x / Lx : ℝ) : ℂ) =
          ((2 * π * (p.2 : ℝ) * (x / Lx) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hce, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hLx.le]
    calc
      Lx⁻¹ * ‖φ1D ((p.2 : ℝ) / Lx) (y + (p.1 : ℝ) * Ly)‖
          ≤ Lx⁻¹ * (2 * M1 * (1 + ((p.2 : ℝ) / Lx) ^ 2)⁻¹ *
              (1 + (y + (p.1 : ℝ) * Ly) ^ 2)⁻¹) := by
            gcongr; exact hφ1D_joint _ _
      _ = Lx⁻¹ * (2 * M1) * ((1 + (y + (p.1 : ℝ) * Ly) ^ 2)⁻¹ *
            (1 + ((p.2 : ℝ) / Lx) ^ 2)⁻¹) := by ring
  let rhsTerm : ℤ × ℤ → ℂ := fun n ↦
    ∫ kz : ℝ,
      physicsFourier3D f (vec3 (2 * π * (n.1 : ℝ) / Lx) (2 * π * (n.2 : ℝ) / Ly) kz) *
        Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) *
        Complex.exp (Complex.I * (kz : ℂ) * (z : ℂ))
  have hrhs_eq : ∀ n : ℤ × ℤ,
      (1 / (2 * π * Lx * Ly) : ℂ) * rhsTerm n =
        (Lx : ℂ)⁻¹ * (Ly : ℂ)⁻¹ * φ2D ((n.1 : ℝ) / Lx) ((n.2 : ℝ) / Ly) z *
          Complex.exp (2 * π * Complex.I * (n.1 : ℂ) * ((x / Lx : ℝ) : ℂ)) *
          Complex.exp (2 * π * Complex.I * (n.2 : ℂ) * ((y / Ly : ℝ) : ℂ)) := by
    intro n
    have hi := hφ_inv n
    have hsplit : (1 / (2 * π * Lx * Ly) : ℂ) * rhsTerm n =
        (Lx : ℂ)⁻¹ * (Ly : ℂ)⁻¹ * ((1 / (2 * π) : ℂ) * rhsTerm n) := by
      have hLx0 : (Lx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLx.ne'
      have hLy0 : (Ly : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLy.ne'
      have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
      field_simp [hLx0, hLy0, hpi0]
    rw [hsplit, hi]
    have hinner : ⟪recipVec2D Lx Ly n, r⟫ =
        2 * π * (n.1 : ℝ) * (x / Lx) + 2 * π * (n.2 : ℝ) * (y / Ly) := by
      rw [inner_eq_coord]
      simp only [coordX_recipVec2D, coordY_recipVec2D, coordZ_recipVec2D, zero_mul, add_zero, x, y]
      ring
    have hexp : Complex.exp (Complex.I * (⟪recipVec2D Lx Ly n, r⟫ : ℂ)) =
        Complex.exp (2 * π * Complex.I * (n.1 : ℂ) * ((x / Lx : ℝ) : ℂ)) *
          Complex.exp (2 * π * Complex.I * (n.2 : ℂ) * ((y / Ly : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, hinner]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  have hs_rhs_scaled : Summable (fun n : ℤ × ℤ ↦ (1 / (2 * π * Lx * Ly) : ℂ) * rhsTerm n) := by
    refine Summable.of_norm_bounded
      ((hs_mx.mul_of_nonneg hs_my (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
        (Lx⁻¹ * Ly⁻¹ * (8 * CF * π))) fun n ↦ ?_
    rw [hrhs_eq n]
    have hc1 : ‖Complex.exp (2 * π * Complex.I * (n.1 : ℂ) * ((x / Lx : ℝ) : ℂ))‖ = 1 := by
      have h1 : 2 * π * Complex.I * (n.1 : ℂ) * ((x / Lx : ℝ) : ℂ) =
          ((2 * π * (n.1 : ℝ) * (x / Lx) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    have hc2 : ‖Complex.exp (2 * π * Complex.I * (n.2 : ℂ) * ((y / Ly : ℝ) : ℂ))‖ = 1 := by
      have h1 : 2 * π * Complex.I * (n.2 : ℂ) * ((y / Ly : ℝ) : ℂ) =
          ((2 * π * (n.2 : ℝ) * (y / Ly) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hc2, mul_one, hc1, mul_one, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hLx.le, Real.norm_of_nonneg hLy.le]
    have hx2 := inv_one_add_pow_four_le_two_mul_inv_sq ((n.1 : ℝ) / Lx)
    have hy2 := inv_one_add_pow_four_le_two_mul_inv_sq ((n.2 : ℝ) / Ly)
    calc
      Lx⁻¹ * Ly⁻¹ * ‖φ2D ((n.1 : ℝ) / Lx) ((n.2 : ℝ) / Ly) z‖
          ≤ Lx⁻¹ * Ly⁻¹ *
              (2 * CF * π * (1 + ((n.1 : ℝ) / Lx) ^ 4)⁻¹ * (1 + ((n.2 : ℝ) / Ly) ^ 4)⁻¹) := by
            gcongr; exact hφ_dual4 _ _
      _ ≤ Lx⁻¹ * Ly⁻¹ *
            (2 * CF * π * (2 * (1 + ((n.1 : ℝ) / Lx) ^ 2)⁻¹) *
              (2 * (1 + ((n.2 : ℝ) / Ly) ^ 2)⁻¹)) := by
            have h12 : 2 * CF * π * (1 + ((n.1 : ℝ) / Lx) ^ 4)⁻¹ ≤
                2 * CF * π * (2 * (1 + ((n.1 : ℝ) / Lx) ^ 2)⁻¹) := by gcongr
            have h123 := mul_le_mul h12 hy2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h123 (by positivity)
      _ = Lx⁻¹ * Ly⁻¹ * (8 * CF * π) *
            ((1 + ((n.1 : ℝ) / Lx) ^ 2)⁻¹ * (1 + ((n.2 : ℝ) / Ly) ^ 2)⁻¹) := by ring
  -- Assemble the 2D identity:
  have hlhs_swap : (∑' n : ℤ × ℤ, f (r + latticeShift2D Lx Ly n)) =
      ∑' ny : ℤ, ∑' nx : ℤ, f (vec3 (x + (nx : ℝ) * Lx) (y + (ny : ℝ) * Ly) z) := by
    have hswap : (∑' n : ℤ × ℤ, f (r + latticeShift2D Lx Ly n)) =
        ∑' p : ℤ × ℤ, f (r + latticeShift2D Lx Ly (p.2, p.1)) :=
      ((Equiv.prodComm ℤ ℤ).tsum_eq (fun n ↦ f (r + latticeShift2D Lx Ly n))).symm
    have hs_swapped : Summable (fun p : ℤ × ℤ ↦ f (r + latticeShift2D Lx Ly (p.2, p.1))) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hs_lhs
    rw [hswap, hs_swapped.tsum_prod]
    refine tsum_congr fun ny ↦ tsum_congr fun nx ↦ ?_
    congr 1
    apply ext_coord <;> simp [x, y, z]
  calc
    (∑' n : ℤ × ℤ, f (r + latticeShift2D Lx Ly n))
        = ∑' ny : ℤ, ∑' nx : ℤ, f (vec3 (x + (nx : ℝ) * Lx) (y + (ny : ℝ) * Ly) z) := hlhs_swap
    _ = ∑' ny : ℤ, ∑' mx : ℤ,
          (Lx : ℂ)⁻¹ * φ1D ((mx : ℝ) / Lx) (y + (ny : ℝ) * Ly) *
            Complex.exp (2 * π * Complex.I * (mx : ℂ) * ((x / Lx : ℝ) : ℂ)) := by
          refine tsum_congr fun ny ↦ hpoisson_x _
    _ = ∑' mx : ℤ, ∑' ny : ℤ,
          (Lx : ℂ)⁻¹ * φ1D ((mx : ℝ) / Lx) (y + (ny : ℝ) * Ly) *
            Complex.exp (2 * π * Complex.I * (mx : ℂ) * ((x / Lx : ℝ) : ℂ)) :=
          ((show Summable (Function.uncurry fun ny mx : ℤ ↦
            (Lx : ℂ)⁻¹ * φ1D ((mx : ℝ) / Lx) (y + (ny : ℝ) * Ly) *
              Complex.exp (2 * π * Complex.I * (mx : ℂ) * ((x / Lx : ℝ) : ℂ)))
            from hs_mid).tsum_comm).symm
    _ = ∑' mx : ℤ,
          ((Lx : ℂ)⁻¹ * Complex.exp (2 * π * Complex.I * (mx : ℂ) * ((x / Lx : ℝ) : ℂ))) *
            ∑' ny : ℤ, φ1D ((mx : ℝ) / Lx) (y + (ny : ℝ) * Ly) := by
          refine tsum_congr fun mx ↦ ?_
          rw [← tsum_mul_left]
          refine tsum_congr fun ny ↦ by ring
    _ = ∑' mx : ℤ, ∑' my : ℤ, (1 / (2 * π * Lx * Ly) : ℂ) * rhsTerm (mx, my) := by
          refine tsum_congr fun mx ↦ ?_
          rw [hpoisson_y mx, ← tsum_mul_left]
          refine tsum_congr fun my ↦ ?_
          rw [hrhs_eq (mx, my)]
          ring
    _ = ∑' n : ℤ × ℤ, (1 / (2 * π * Lx * Ly) : ℂ) * rhsTerm n := hs_rhs_scaled.tsum_prod.symm
    _ = (1 / (2 * π * Lx * Ly) : ℂ) * ∑' n : ℤ × ℤ, rhsTerm n := tsum_mul_left

end Papers.arxiv_2405_06333

end

end
