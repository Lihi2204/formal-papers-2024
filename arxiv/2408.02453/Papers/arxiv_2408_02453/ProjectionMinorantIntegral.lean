module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02453.Defs
public import Papers.arxiv_2408_02453.PlurisubharmonicMinorants

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Haar-Integral Nonnegativity of Plurisubharmonic Projection Minorants

This module establishes the Haar integrability and integral nonnegativity on `AddCircle T`
(`[Fact (0 < T)]`, normalized Haar measure `haarAddCircle`) of the plurisubharmonic minorants
$\Phi_1$ (`rieszMinorantSmall`, for $1 < p \le 2$) and $\Phi_2$ (`rieszMinorantLarge`, for
$2 < p$) evaluated along $(P_+ f(x), \overline{P_- f(x)})$ for any
$f \in L^p(\mathrm{AddCircle}\ T)$:

1. **Pointwise growth domination and $L^p$ integrability**:
   any continuous minorant $\Phi : \mathbb{C} \times \mathbb{C} \to \mathbb{R}$ satisfying
   $|\Phi(z, w)| \le |z w|^{p / 2}$ obeys
   $|\Phi(z, \overline{w})| \le (|z|^p + |w|^p) / 2$, yielding Haar integrability of
   $x \mapsto \Phi(P_+ f(x), \overline{P_- f(x)})$ whenever $P_+ f, P_- f \in L^p$.
2. **Analytic polynomial partial sums and circle-average nonnegativity**:
   for each truncation order $N \in \mathbb{N}$, the $N$-th symmetric Fourier partial sums of
   $P_+ f$ and $\overline{P_- f}$ agree pointwise on `AddCircle T` with $G_N(e_1(x))$ and
   $H_N(e_1(x))$ for entire complex polynomials $G_N, H_N : \mathbb{C} \to \mathbb{C}$ satisfying
   $H_N(0) = 0$. Transporting `haarAddCircle` to `Real.circleAverage` on the unit circle shows
   that the truncated Haar integrals are nonnegative for every $N$.
3. **Passage to the limit via Carleson–Hunt domination**:
   combining Carleson–Hunt almost-everywhere convergence and $L^p$ maximal domination on
   `AddCircle T` with Lebesgue's dominated convergence theorem passes nonnegativity from the
   truncated partial sums to $(P_+ f, \overline{P_- f})$ under standard Lean axioms.

## Main declarations

* `integrable_rieszMinorantSmall_proj`: Haar integrability of
  $x \mapsto \Phi_1(P_+ f(x), \overline{P_- f(x)})$ for $1 < p \le 2$.
* `integral_rieszMinorantSmall_proj_nonneg`: nonnegativity
  $0 \le \int_{\mathrm{AddCircle}\ T} \Phi_1(P_+ f(x), \overline{P_- f(x)})\,d\mu$ for
  $1 < p \le 2$.
* `integrable_rieszMinorantLarge_proj`: Haar integrability of
  $x \mapsto \Phi_2(P_+ f(x), \overline{P_- f(x)})$ for $2 < p$.
* `integral_rieszMinorantLarge_proj_nonneg`: nonnegativity
  $0 \le \int_{\mathrm{AddCircle}\ T} \Phi_2(P_+ f(x), \overline{P_- f(x)})\,d\mu$ for $2 < p$.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v1`):
  * Section 3, Proof of the First Part of Theorem 1.1 (lines 258–262):
    `integrable_rieszMinorantSmall_proj`, `integral_rieszMinorantSmall_proj_nonneg`.
  * Section 3, Proof of the Second Part of Theorem 1.1 (lines 277–279):
    `integrable_rieszMinorantLarge_proj`, `integral_rieszMinorantLarge_proj_nonneg`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02453

open AddCircle Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

variable {T : ℝ} [Fact (0 < T)]

/-! ### 1. Pointwise Growth Bounds and $L^p$ Integrability Helpers -/

private lemma norm_mul_star_rpow_half_le (p : ℝ) (z w : ℂ) :
    ‖z * star w‖ ^ (p / 2) ≤ (‖z‖ ^ p + ‖w‖ ^ p) / 2 := by
  rw [Complex.norm_mul, norm_star, Real.mul_rpow (norm_nonneg z) (norm_nonneg w)]
  have hsq (u : ℝ) (hu : 0 ≤ u) : (u ^ (p / 2)) ^ 2 = u ^ p := by
    rw [← Real.rpow_ofNat, ← Real.rpow_mul hu, div_mul_cancel₀ _ two_ne_zero]
  have hdiff : 0 ≤ (‖z‖ ^ (p / 2) - ‖w‖ ^ (p / 2)) ^ 2 := sq_nonneg _
  nlinarith [hsq ‖z‖ (norm_nonneg z), hsq ‖w‖ (norm_nonneg w)]

private lemma abs_rieszMinorantSmall_le (p : ℝ) (z w : ℂ) :
    |rieszMinorantSmall p z w| ≤ ‖z * w‖ ^ (p / 2) := by
  rw [rieszMinorantSmall_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (Real.abs_cos_le_one _)

private lemma abs_rieszMinorantLarge_le (p : ℝ) (z w : ℂ) :
    |rieszMinorantLarge p z w| ≤ ‖z * w‖ ^ (p / 2) := by
  rw [rieszMinorantLarge_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
    (abs_kalajAngularProfile_le_one _ _)

private lemma integrable_norm_rpow_of_memLp {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {g : AddCircle T → E}
    (hg : MemLp g (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Integrable (fun x ↦ ‖g x‖ ^ p) (haarAddCircle (T := T)) := by
  have h := hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp.le] at h

/-! ### 2. Analytic Polynomial Representation of Truncated Projection Partial Sums -/

omit [Fact (0 < T)] in
private lemma fourier_natCast_eq_pow (m : ℕ) (x : AddCircle T) :
    fourier (m : ℤ) x = (fourier 1 x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_add, Nat.cast_one, fourier_add, ih, pow_succ]

omit [Fact (0 < T)] in
private lemma star_fourier_neg_natCast_eq_pow (m : ℕ) (x : AddCircle T) :
    star (fourier (-(m : ℤ)) x) = (fourier 1 x) ^ m := by
  rw [fourier_neg]
  change conj (conj (fourier (m : ℤ) x)) = _
  rw [RingHomCompTriple.comp_apply, RingHom.id_apply, fourier_natCast_eq_pow]

private def analyticProjPoly {p : ℝ} (N : ℕ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) (ζ : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1), fourierCoeff f (m : ℤ) * ζ ^ m

private def coanalyticProjPoly {p : ℝ} (N : ℕ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) (ζ : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, star (fourierCoeff f (-(m : ℤ))) * ζ ^ m

private lemma differentiable_analyticProjPoly {p : ℝ} (N : ℕ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Differentiable ℂ (analyticProjPoly N f) := by
  unfold analyticProjPoly
  fun_prop

private lemma differentiable_coanalyticProjPoly {p : ℝ} (N : ℕ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Differentiable ℂ (coanalyticProjPoly N f) := by
  unfold coanalyticProjPoly
  fun_prop

private lemma coanalyticProjPoly_zero {p : ℝ} (N : ℕ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    coanalyticProjPoly N f 0 = 0 := by
  unfold coanalyticProjPoly
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [zero_pow (by omega), mul_zero]

private lemma circlePartialSum_circleRieszProj_eq {p : ℝ} (hp : 1 < p) (N : ℕ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) (x : AddCircle T) :
    circlePartialSum N (circleRieszProj f) x = analyticProjPoly N f (fourier 1 x) := by
  rw [circlePartialSum_apply, analyticProjPoly]
  simp_rw [fourierCoeff_circleRieszProj hp f, smul_eq_mul, mul_ite, mul_zero, ← Finset.sum_filter]
  refine (Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ))
    (fun m hm ↦ by
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega)
    (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
    (fun k hk ↦ ⟨k.toNat, by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [Finset.mem_coe, Finset.mem_range]
      omega, by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      dsimp only
      omega⟩)
    (fun m _ ↦ by rw [fourier_natCast_eq_pow, mul_comm])).symm

private lemma star_circlePartialSum_circleCoanalyticProj_eq {p : ℝ} (hp : 1 < p) (N : ℕ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) (x : AddCircle T) :
    star (circlePartialSum N (circleCoanalyticProj f) x) =
      coanalyticProjPoly N f (fourier 1 x) := by
  have hsum : circlePartialSum N (circleCoanalyticProj f) x =
      ∑ m ∈ Finset.Icc 1 N, fourier (-(m : ℤ)) x * fourierCoeff f (-(m : ℤ)) := by
    rw [circlePartialSum_apply]
    simp_rw [fourierCoeff_circleCoanalyticProj hp f, smul_eq_mul, mul_ite, mul_zero,
      ← Finset.sum_filter]
    refine (Finset.sum_nbij (fun m : ℕ ↦ -(m : ℤ))
      (fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega)
      (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
      (fun k hk ↦ ⟨(-k).toNat, by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega, by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
        dsimp only
        omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hsum, star_sum, coanalyticProjPoly]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_mul, star_fourier_neg_natCast_eq_pow]

private lemma integral_haarAddCircle_comp_fourier_one (φ : ℂ → ℝ) :
    (∫ x : AddCircle T, φ (fourier 1 x) ∂haarAddCircle) = Real.circleAverage φ 0 1 := by
  simpa [fourier_apply] using AddCircle.integral_haarAddCircle_comp_toCircle (T := T) φ 0 1

private lemma integral_minorant_partialSum_proj_nonneg {p : ℝ} (hp : 1 < p)
    {Φ : ℂ → ℂ → ℝ}
    (hΦ_avg : ∀ (G H : ℂ → ℂ), Differentiable ℂ G → Differentiable ℂ H → H 0 = 0 →
      0 ≤ Real.circleAverage (fun ζ ↦ Φ (G ζ) (H ζ)) 0 1)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) (N : ℕ) :
    0 ≤ ∫ x, Φ (circlePartialSum N (circleRieszProj f) x)
      (star (circlePartialSum N (circleCoanalyticProj f) x)) ∂haarAddCircle := by
  simp_rw [circlePartialSum_circleRieszProj_eq hp N f,
    star_circlePartialSum_circleCoanalyticProj_eq hp N f]
  rw [integral_haarAddCircle_comp_fourier_one
    (fun ζ ↦ Φ (analyticProjPoly N f ζ) (coanalyticProjPoly N f ζ))]
  exact hΦ_avg _ _ (differentiable_analyticProjPoly N f)
    (differentiable_coanalyticProjPoly N f) (coanalyticProjPoly_zero N f)

/-! ### 3. Abstract Dominated-Convergence Passage for Plurisubharmonic Minorants -/

private lemma integrable_and_integral_minorant_proj_nonneg {p : ℝ} (hp : 1 < p)
    {Φ : ℂ → ℂ → ℝ}
    (hΦ_cont : Continuous fun zw : ℂ × ℂ ↦ Φ zw.1 zw.2)
    (hΦ_bd : ∀ z w : ℂ, |Φ z w| ≤ ‖z * w‖ ^ (p / 2))
    (hΦ_avg : ∀ (G H : ℂ → ℂ), Differentiable ℂ G → Differentiable ℂ H → H 0 = 0 →
      0 ≤ Real.circleAverage (fun ζ ↦ Φ (G ζ) (H ζ)) 0 1)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Integrable (fun x ↦ Φ (circleRieszProj f x) (star (circleCoanalyticProj f x)))
      (haarAddCircle (T := T)) ∧
    0 ≤ ∫ x, Φ (circleRieszProj f x) (star (circleCoanalyticProj f x)) ∂haarAddCircle := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let u := circleRieszProj f
  let v := circleCoanalyticProj f
  have hΦ_star_cont : Continuous fun zw : ℂ × ℂ ↦ Φ zw.1 (star zw.2) :=
    hΦ_cont.comp (continuous_fst.prodMk (continuous_star.comp continuous_snd))
  have hmeas_lim : AEStronglyMeasurable (fun x ↦ Φ (u x) (star (v x))) haarAddCircle :=
    hΦ_star_cont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v))
  have hlim_int : Integrable (fun x ↦ Φ (u x) (star (v x))) haarAddCircle := by
    have hu_int := integrable_norm_rpow_of_memLp hp_pos (Lp.memLp u)
    have hv_int := integrable_norm_rpow_of_memLp hp_pos (Lp.memLp v)
    refine Integrable.mono' ((hu_int.add hv_int).div_const 2) hmeas_lim
      (Eventually.of_forall fun x ↦ ?_)
    exact (Real.norm_eq_abs _).trans_le
      ((hΦ_bd _ _).trans (norm_mul_star_rpow_half_le p (u x) (v x)))
  obtain ⟨hMu_mem, hMu_le⟩ :=
    carleson_hunt_memLp_carlesonMaximalOperator_toReal hq hq_top (Lp.memLp u)
  obtain ⟨hMv_mem, hMv_le⟩ :=
    carleson_hunt_memLp_carlesonMaximalOperator_toReal hq hq_top (Lp.memLp v)
  let bound : AddCircle T → ℝ := fun x ↦
    (‖(carlesonMaximalOperator u x).toReal‖ ^ p +
      ‖(carlesonMaximalOperator v x).toReal‖ ^ p) / 2
  have hbound_int : Integrable bound haarAddCircle :=
    ((integrable_norm_rpow_of_memLp hp_pos hMu_mem).add
      (integrable_norm_rpow_of_memLp hp_pos hMv_mem)).div_const 2
  let F : ℕ → AddCircle T → ℝ := fun N x ↦
    Φ (circlePartialSum N u x) (star (circlePartialSum N v x))
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) haarAddCircle :=
    (hΦ_star_cont.comp ((continuous_circlePartialSum N u).prodMk
      (continuous_circlePartialSum N v))).aestronglyMeasurable
  have hF_bound (N : ℕ) : ∀ᵐ x ∂haarAddCircle, ‖F N x‖ ≤ bound x := by
    filter_upwards [hMu_le N, hMv_le N] with x hxu hxv
    have hpu : ‖circlePartialSum N u x‖ ^ p ≤ ‖(carlesonMaximalOperator u x).toReal‖ ^ p := by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact Real.rpow_le_rpow (norm_nonneg _) hxu hp_pos.le
    have hpv : ‖circlePartialSum N v x‖ ^ p ≤ ‖(carlesonMaximalOperator v x).toReal‖ ^ p := by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact Real.rpow_le_rpow (norm_nonneg _) hxv hp_pos.le
    calc
      ‖F N x‖ = |F N x| := Real.norm_eq_abs _
      _ ≤ ‖circlePartialSum N u x * star (circlePartialSum N v x)‖ ^ (p / 2) := hΦ_bd _ _
      _ ≤ (‖circlePartialSum N u x‖ ^ p + ‖circlePartialSum N v x‖ ^ p) / 2 :=
            norm_mul_star_rpow_half_le p _ _
      _ ≤ bound x := by dsimp only [bound]; linarith
  have hF_lim : ∀ᵐ x ∂haarAddCircle,
      Tendsto (fun N ↦ F N x) atTop (𝓝 (Φ (u x) (star (v x)))) := by
    filter_upwards [carleson_hunt_ae_tendsto_circlePartialSum_lp hq hq_top u,
      carleson_hunt_ae_tendsto_circlePartialSum_lp hq hq_top v] with x hxu hxv
    exact (hΦ_star_cont.tendsto (u x, v x)).comp (hxu.prodMk_nhds hxv)
  have htend : Tendsto (fun N ↦ ∫ x, F N x ∂haarAddCircle) atTop
      (𝓝 (∫ x, Φ (u x) (star (v x)) ∂haarAddCircle)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  exact ⟨hlim_int, ge_of_tendsto htend
    (Eventually.of_forall (integral_minorant_partialSum_proj_nonneg hp hΦ_avg f))⟩

/-! ### 4. Main Integrability and Nonnegativity Theorems for $\Phi_1$ and $\Phi_2$ -/

/-- For `1 < p ≤ 2` and `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`, the small-exponent minorant
`x ↦ rieszMinorantSmall p (circleRieszProj f x) (star (circleCoanalyticProj f x))` is Haar
integrable on `AddCircle T`. -/
theorem integrable_rieszMinorantSmall_proj {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Integrable
      (fun x ↦ rieszMinorantSmall p (circleRieszProj f x) (star (circleCoanalyticProj f x)))
      (haarAddCircle (T := T)) :=
  (integrable_and_integral_minorant_proj_nonneg hp1
    (continuous_rieszMinorantSmall (zero_lt_one.trans hp1))
    (abs_rieszMinorantSmall_le p)
    (fun _ _ ↦ circleAverage_rieszMinorantSmall_comp_nonneg hp1 hp2) f).1

/-- For `1 < p ≤ 2` and `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`, the Haar integral on
`AddCircle T` of `rieszMinorantSmall p (circleRieszProj f x) (star (circleCoanalyticProj f x))`
is nonnegative. -/
theorem integral_rieszMinorantSmall_proj_nonneg {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    0 ≤ ∫ x, rieszMinorantSmall p (circleRieszProj f x) (star (circleCoanalyticProj f x))
      ∂haarAddCircle :=
  (integrable_and_integral_minorant_proj_nonneg hp1
    (continuous_rieszMinorantSmall (zero_lt_one.trans hp1))
    (abs_rieszMinorantSmall_le p)
    (fun _ _ ↦ circleAverage_rieszMinorantSmall_comp_nonneg hp1 hp2) f).2

/-- For `2 < p` and `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`, the large-exponent minorant
`x ↦ rieszMinorantLarge p (circleRieszProj f x) (star (circleCoanalyticProj f x))` is Haar
integrable on `AddCircle T`. -/
theorem integrable_rieszMinorantLarge_proj {p : ℝ} (hp : 2 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Integrable
      (fun x ↦ rieszMinorantLarge p (circleRieszProj f x) (star (circleCoanalyticProj f x)))
      (haarAddCircle (T := T)) :=
  (integrable_and_integral_minorant_proj_nonneg (by linarith)
    (continuous_rieszMinorantLarge hp.le)
    (abs_rieszMinorantLarge_le p)
    (fun _ _ ↦ circleAverage_rieszMinorantLarge_comp_nonneg hp) f).1

/-- For `2 < p` and `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`, the Haar integral on
`AddCircle T` of `rieszMinorantLarge p (circleRieszProj f x) (star (circleCoanalyticProj f x))`
is nonnegative. -/
theorem integral_rieszMinorantLarge_proj_nonneg {p : ℝ} (hp : 2 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    0 ≤ ∫ x, rieszMinorantLarge p (circleRieszProj f x) (star (circleCoanalyticProj f x))
      ∂haarAddCircle :=
  (integrable_and_integral_minorant_proj_nonneg (by linarith)
    (continuous_rieszMinorantLarge hp.le)
    (abs_rieszMinorantLarge_le p)
    (fun _ _ ↦ circleAverage_rieszMinorantLarge_comp_nonneg hp) f).2

end Papers.arxiv_2408_02453
