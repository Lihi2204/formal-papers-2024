module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13772.BetaDomination
public import Papers.arxiv_2406_13772.FractionalPoincare
public import Papers.arxiv_2406_13772.Operators
public import Papers.arxiv_2406_13772.RoughOperators

import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Truncation
import PaperLib.MeasureTheory.Function.CalderonNormability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted Pointwise Subrepresentation Formulas and Fractional Riesz Domination

This module establishes the Muckenhoupt $A_1$-weighted pointwise subrepresentation formulas for the
identity and maximal rough singular integral operators, together with the first-order Riesz
domination of the fractional subrepresentation operator $I_\alpha(\mathcal{D}^\alpha f)$, from
Cong Hoang, Kabe Moen, and Carlos Pérez, *"A new look at subrepresentation formulas"*,
`arXiv:2406.13772v1`, under standard Lean axioms:

1. **Classical $(1, 1)$ Poincaré inequality for Lipschitz functions and dyadic differentiation**:
   weak differentiability via Rademacher's theorem (`LocallyLipschitzOn.hasWeakFDerivOn_fderiv`),
   ball $(1, 1)$ Poincaré inequality for Lipschitz functions, dyadic ball-average convergence to
   $f(x)$, dyadic telescoping oscillation bound, and vanishing of large-ball averages for
   compactly supported continuous functions.
2. **Weighted $A_1$ subrepresentation for the identity operator**: local ball oscillation bound and
   global pointwise bound $|f(x)| \le c_n [w]_{A_1} T_w(|\nabla f|)(x)$ in both extended-nonnegative
   and real-valued Bochner forms for compactly supported Lipschitz functions ($n \ge 2$).
3. **Weighted $A_1$ subrepresentation for maximal rough singular integrals**: global pointwise
   bound $T^\star_\Omega f(x) \le c_n \|\Omega\|_{L^{n, \infty}(\mathbb{S}^{n-1})} [w]_{A_1}
   T_w(|\nabla f|)(x)$ for homogeneous degree-zero mean-zero kernels $\Omega \in
   L^{n, \infty}(\mathbb{S}^{n-1})$ and compactly supported smooth (or Lipschitz) functions.
4. **First-order Riesz potential domination of $(1 - \alpha) I_\alpha(\mathcal{D}^\alpha f)$**:
   pointwise Bochner integrability and exact bound $(1 - \alpha) I_\alpha(\mathcal{D}^\alpha f)(x)
   \le c_{\alpha, n} I_1(|\nabla f|)(x)$ for compactly supported smooth (or $C^1$) functions.
5. **Weighted $A_1$ fractional subrepresentation for the identity operator**: local ball and global
   pointwise bounds $|f(x)| \le c_n (1 - \alpha) [w]_{A_1} T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$
   with a purely dimensional constant $c_n > 0$ independent of $\alpha \in (0, 1)$, $w \in A_1$,
   and $f$.

## Main declarations

* `Papers.arxiv_2406_13772.setLAverage_ball_sub_setAverage_le_gradient`,
  `Papers.arxiv_2406_13772.tendsto_setAverage_ball_dyadic_of_continuous`,
  `Papers.arxiv_2406_13772.enorm_sub_setAverage_ball_le_tsum_osc`,
  `Papers.arxiv_2406_13772.tendsto_setAverage_ball_atTop_zero`
* `Papers.arxiv_2406_13772.enorm_sub_setAverage_ball_le_ePotentialOp_gradient`,
  `Papers.arxiv_2406_13772.integrable_potentialOp_norm_gradient`,
  `Papers.arxiv_2406_13772.exists_enorm_le_ePotentialOp_gradient`,
  `Papers.arxiv_2406_13772.exists_abs_le_potentialOp_norm_gradient`
* `Papers.arxiv_2406_13772.exists_eMaximalRoughSingular_le_ePotentialOp_of_lipschitz`,
  `Papers.arxiv_2406_13772.exists_eMaximalRoughSingular_le_ePotentialOp`,
  `Papers.arxiv_2406_13772.exists_maximalRoughSingular_le_potentialOp`
* `Papers.arxiv_2406_13772.rieszPotential_eNonlinearFracDeriv_le_rieszPotential_gradient`,
  `Papers.arxiv_2406_13772.integrable_rieszKernel_mul_nonlinearFracDeriv`,
  `Papers.arxiv_2406_13772.rieszBochner_nonlinearFracDeriv_le_rieszBochner_gradient_of_contDiff`,
  `Papers.arxiv_2406_13772.rieszBochner_nonlinearFracDeriv_le_rieszBochner_gradient`
* `Papers.arxiv_2406_13772.exists_enorm_sub_setAverage_ball_le_eFracPotentialOp`,
  `Papers.arxiv_2406_13772.exists_enorm_le_eFracPotentialOp_nonlinearFracDeriv`,
  `Papers.arxiv_2406_13772.exists_abs_le_fracPotentialOp_nonlinearFracDeriv`

## Source correspondence

* `main.tex` (`arXiv:2406.13772v1`):
  - Theorem 2.1 (`\label{identity}`, lines 431–441; proof lines 633–690):
    `enorm_sub_setAverage_ball_le_ePotentialOp_gradient`, `exists_enorm_le_ePotentialOp_gradient`,
    `exists_abs_le_potentialOp_norm_gradient`.
  - Theorem 2.2 (`\label{rough}`, lines 455–460; proof lines 695–726):
    `exists_eMaximalRoughSingular_le_ePotentialOp`, `exists_maximalRoughSingular_le_potentialOp`.
  - Lemma 2.4 & Remark 2.5 (`\label{I1-domination}`, lines 493–512; proof lines 801–829):
    `rieszPotential_eNonlinearFracDeriv_le_rieszPotential_gradient`,
    `rieszBochner_nonlinearFracDeriv_le_rieszBochner_gradient` (together with
    `exists_fracRieszDominationConst_le` and `tendsto_fracRieszDominationConst_toSphere_real_univ`
    in `BetaDomination.lean`).
  - Theorem 2.6 (`\label{identityfractional}`, lines 583–598; proof lines 859–889):
    `exists_enorm_sub_setAverage_ball_le_eFracPotentialOp`,
    `exists_enorm_le_eFracPotentialOp_nonlinearFracDeriv`,
    `exists_abs_le_fracPotentialOp_nonlinearFracDeriv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Classical $(1, 1)$ Poincaré for Lipschitz Functions and Dyadic Differentiation -/

section LipschitzPoincareAndDyadic

private lemma nontrivial_euc_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Euc n) :=
  (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).mp (by rw [finrank_euclideanSpace_fin]; omega)

private lemma volume_ball_mul_euc {n : ℕ} (x : Euc n) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    volume (Metric.ball x (t * r)) = ENNReal.ofReal (t ^ n) * volume (Metric.ball x r) := by
  rw [Measure.addHaar_ball_of_pos volume x (mul_pos ht hr),
    Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    mul_pow, ENNReal.ofReal_mul (pow_nonneg ht.le n), mul_assoc]

/-- Every globally Lipschitz function on $\mathbb{R}^n$ restricts to a $W^{1, 1}$ Sobolev function
on any bounded open domain $\Omega \subseteq \mathbb{R}^n$, with value $f$ and weak gradient
`gradient f` almost everywhere on $\Omega$. -/
private lemma exists_w11_of_lipschitzWith {n : ℕ} {K : ℝ≥0} {f : Euc n → ℝ}
    (hf : LipschitzWith K f) (Ω : Opens (Euc n)) (hΩ_bdd : IsBounded (Ω : Set (Euc n))) :
    ∃ v : TauCeti.W1p volume Ω 1,
      TauCeti.W1p.value v =ᵐ[volume.restrict (Ω : Set (Euc n))] f ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict (Ω : Set (Euc n))] gradient f := by
  have hΩ_fin : volume (Ω : Set (Euc n)) ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt hΩ_bdd.isCompact_closure.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc n))) := isFiniteMeasure_restrict.2 hΩ_fin
  obtain ⟨M, hM⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hu : MemLp f 1 (volume.restrict (Ω : Set (Euc n))) :=
    MemLp.of_bound hf.continuous.aestronglyMeasurable M
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦ hM y (subset_closure hy))
  have hD : MemLp (fderiv ℝ f) 1 (volume.restrict (Ω : Set (Euc n))) :=
    MemLp.of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K
      (.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hf)
  exact TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hD
    hf.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv

/-- **Classical $(1, 1)$ Poincaré inequality on Euclidean balls for Lipschitz functions.**
For any $K$-Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$, center $x \in \mathbb{R}^n$,
and radius $R > 0$,
$$\fint_{B(x, R)} |f(y) - f_{B(x, R)}|\,\mathrm{d}y
  \le 2^{n + 1} R \fint_{B(x, R)} \|\nabla f(y)\|\,\mathrm{d}y.$$ -/
theorem setLAverage_ball_sub_setAverage_le_gradient {n : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith K f)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ⨍⁻ y in Metric.ball x R, ‖f y - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * R) *
        ⨍⁻ y in Metric.ball x R, ‖gradient f y‖ₑ ∂volume := by
  let B : Opens (Euc n) := ⟨Metric.ball x R, isOpen_ball⟩
  obtain ⟨v, hval, hgrad⟩ := exists_w11_of_lipschitzWith hf B isBounded_ball
  have hpoinc := TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset
    (c := x) (R := R) Subset.rfl v
  have havg_eq : ⨍ y in Metric.ball x R, TauCeti.W1p.value v y ∂volume =
      ⨍ y in Metric.ball x R, f y ∂volume := average_congr hval
  rw [finrank_euclideanSpace_fin, havg_eq] at hpoinc
  have : IsFiniteMeasure (volume.restrict (Metric.ball x R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint_v : IntegrableOn (TauCeti.W1p.value v) (Metric.ball x R) volume :=
    (Lp.memLp (TauCeti.W1p.value v)).integrable le_rfl
  have hint_g : IntegrableOn (TauCeti.W1p.gradient v) (Metric.ball x R) volume :=
    (Lp.memLp (TauCeti.W1p.gradient v)).integrable le_rfl
  set m := ⨍ z in Metric.ball x R, f z ∂volume
  simp_rw [← Real.norm_eq_abs] at hpoinc
  have henn := ENNReal.ofReal_le_ofReal hpoinc
  have hlhs_eq : ∫⁻ y in Metric.ball x R, ‖TauCeti.W1p.value v y - m‖ₑ ∂volume =
      ∫⁻ y in Metric.ball x R, ‖f y - m‖ₑ ∂volume :=
    lintegral_congr_ae (hval.mono fun y hy ↦ by dsimp only; rw [hy])
  have hrhs_eq : ∫⁻ y in Metric.ball x R, ‖TauCeti.W1p.gradient v y‖ₑ ∂volume =
      ∫⁻ y in Metric.ball x R, ‖gradient f y‖ₑ ∂volume :=
    lintegral_congr_ae (hgrad.mono fun _ hy ↦ congrArg (‖·‖ₑ) hy)
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_norm_eq_lintegral_eNorm (f := fun y ↦ TauCeti.W1p.value v y - m)
      (hint_v.sub (integrable_const m)),
    ofReal_integral_norm_eq_lintegral_eNorm hint_g, hlhs_eq, hrhs_eq] at henn
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    mul_left_comm _ (volume (Metric.ball x R))⁻¹]
  exact mul_le_mul_right henn _

/-- **Lebesgue differentiation along shrinking dyadic balls for continuous functions.**
For any continuous $f : \mathbb{R}^n \to \mathbb{R}$, center $x \in \mathbb{R}^n$, and radius
$R > 0$, the averages $\fint_{B(x, 2^{-k} R)} f(z)\,\mathrm{d}z$ converge to $f(x)$ as
$k \to \infty$. -/
theorem tendsto_setAverage_ball_dyadic_of_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k : ℕ ↦ ⨍ z in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R), f z ∂volume)
      atTop (𝓝 (f x)) := by
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) * R
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (zpow_pos two_pos _) hR
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k * R) atTop (𝓝 (0 * R)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const R
    refine (by simpa using hpow : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k * R) atTop (𝓝 0)).congr
      fun k ↦ by dsimp [r]; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (tendsto_order.mp hr_tend).2 δ hδ_pos |>.exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  set B := Metric.ball x (r k)
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume x (hr_pos k)).ne'
  have hBtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hvol_pos : 0 < volume.real B := ENNReal.toReal_pos hB0 hBtop
  have hint_f : IntegrableOn f B volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x (r k))).mono_set
      ball_subset_closedBall
  have hsub : (⨍ z in B, f z ∂volume) - f x = ⨍ z in B, (f z - f x) ∂volume := by
    rw [setAverage_eq, setAverage_eq, integral_sub hint_f (integrableOn_const hBtop),
      setIntegral_const, smul_sub, inv_smul_smul₀ hvol_pos.ne']
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub]
  have hpt : ∀ z ∈ B, ‖f z - f x‖ ≤ ε / 2 := fun z hz ↦
    (Real.dist_eq (f z) (f x) ▸ hδ ((mem_ball.mp hz).trans (hN k hk))).le
  have hnorm_le : ‖⨍ z in B, (f z - f x) ∂volume‖ ≤ ε / 2 := by
    rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    calc (volume.real B)⁻¹ * ‖∫ z in B, (f z - f x) ∂volume‖
        ≤ (volume.real B)⁻¹ * ∫ z in B, ‖f z - f x‖ ∂volume :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hvol_pos.le)
      _ ≤ (volume.real B)⁻¹ * ∫ _ in B, (ε / 2) ∂volume :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hint_f.sub (integrableOn_const hBtop)).norm
              (integrableOn_const hBtop) measurableSet_ball hpt) (inv_nonneg.mpr hvol_pos.le)
      _ = ε / 2 := by
          rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
  linarith

/-- **Dyadic telescoping oscillation bound on Euclidean balls.**
For any continuous $f : \mathbb{R}^n \to \mathbb{R}$, center $x \in \mathbb{R}^n$, and radius
$R > 0$,
$$\|f(x) - f_{B(x, R)}\|_e \le 2^n \sum_{k = 0}^\infty
  \fint_{B(x, 2^{-k} R)} \|f(y) - f_{B(x, 2^{-k} R)}\|_e\,\mathrm{d}y.$$ -/
theorem enorm_sub_setAverage_ball_le_tsum_osc {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ‖f x - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ ≤
      (2 : ℝ≥0∞) ^ n * ∑' k : ℕ,
        ⨍⁻ y in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R),
          ‖f y - ⨍ z in Metric.ball x ((2 : ℝ) ^ (-(k : ℤ)) * R), f z ∂volume‖ₑ ∂volume := by
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) * R
  let B : ℕ → Set (Euc n) := fun k ↦ Metric.ball x (r k)
  let a : ℕ → ℝ := fun k ↦ ⨍ z in B k, f z ∂volume
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (zpow_pos two_pos _) hR
  have ha0 : a 0 = ⨍ z in Metric.ball x R, f z ∂volume := by simp [a, B, r]
  have htend_a : Tendsto a atTop (𝓝 (f x)) := tendsto_setAverage_ball_dyadic_of_continuous hf x hR
  have htend_enorm : Tendsto (fun N : ℕ ↦ ‖a N - a 0‖ₑ) atTop (𝓝 ‖f x - a 0‖ₑ) := by
    simp_rw [← ofReal_norm]
    exact ENNReal.tendsto_ofReal ((htend_a.sub_const (a 0)).norm)
  have htel : ‖f x - a 0‖ₑ ≤ ∑' k : ℕ, ‖a (k + 1) - a k‖ₑ := by
    refine le_of_tendsto' htend_enorm fun N ↦ ?_
    rw [(Finset.sum_range_sub a N).symm]
    exact (eNorm_sum_le (Finset.range N) fun k ↦ a (k + 1) - a k).trans
      (sum_le_tsum (Finset.range N))
  have hstep : ∀ k : ℕ, ‖a (k + 1) - a k‖ₑ ≤
      (2 : ℝ≥0∞) ^ n * ⨍⁻ y in B k, ‖f y - a k‖ₑ ∂volume := fun k ↦ by
    have hr_rel : r k = 2 * r (k + 1) := by
      dsimp [r]; rw [show -((k : ℤ) + 1) = -(k : ℤ) - 1 by omega, zpow_sub_one₀ two_pos.ne']
      ring
    have hsub : B (k + 1) ⊆ B k := ball_subset_ball (by rw [hr_rel]; linarith [hr_pos (k + 1)])
    have hB1_0 : volume (B (k + 1)) ≠ 0 := (Metric.measure_ball_pos volume x (hr_pos (k + 1))).ne'
    have hBk_top : volume (B k) ≠ ∞ := measure_ball_lt_top.ne
    have hvol_div : volume (B k) / volume (B (k + 1)) = (2 : ℝ≥0∞) ^ n := by
      dsimp [B]
      rw [hr_rel, volume_ball_mul_euc x two_pos (hr_pos (k + 1)),
        ENNReal.mul_div_cancel_right hB1_0 measure_ball_lt_top.ne,
        ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
    calc ‖a (k + 1) - a k‖ₑ
        ≤ (volume (B k) / volume (B (k + 1))) * ⨍⁻ y in B k, ‖f y - a k‖ₑ ∂volume :=
          TauCeti.enorm_setAverage_sub_le_of_subset hsub hB1_0 hBk_top
            hf.aestronglyMeasurable (a k)
      _ = (2 : ℝ≥0∞) ^ n * ⨍⁻ y in B k, ‖f y - a k‖ₑ ∂volume := by rw [hvol_div]
  rw [← ha0]
  exact htel.trans ((tsum_le_tsum hstep).trans_eq ENNReal.tsum_mul_left)

/-- **Vanishing of large-ball averages for compactly supported continuous functions.**
For $n \ge 1$ and any continuous $f : \mathbb{R}^n \to \mathbb{R}$ with compact support,
$\lim_{R \to \infty} \fint_{B(x, R)} f(z)\,\mathrm{d}z = 0$ at every $x \in \mathbb{R}^n$. -/
theorem tendsto_setAverage_ball_atTop_zero {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun R : ℝ ↦ ⨍ z in Metric.ball x R, f z ∂volume) atTop (𝓝 0) := by
  have hint : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  set I : ℝ := ∫ z, ‖f z‖ ∂volume
  set ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hbound_zero : Tendsto (fun R : ℝ ↦ I / (R ^ n * ω_n)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = I * 0 by ring]
    exact tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : n ≠ 0)).atTop_mul_const hω_pos))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hvol_real : volume.real (Metric.ball x R) = R ^ n * ω_n := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le n), ← measureReal_def]
  rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg),
    hvol_real, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hint.norm (.of_forall fun _ ↦ norm_nonneg _)))
    (inv_nonneg.mpr (by positivity))

end LipschitzPoincareAndDyadic

/-! ### 2. Weighted $A_1$ Subrepresentation for the Identity Operator -/

section WeightedIdentitySubrepresentation

/-- **Local weighted $A_1$ ball subrepresentation inequality.**
For $n \ge 2$, $w \in A_1$, any Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$, center
$x \in \mathbb{R}^n$, and radius $R > 0$,
$$\|f(x) - f_{B(x, R)}\|_e \le 2^{2 n + 3} [w]_{A_1}
  T_w(\mathbf{1}_{B(x, R)} \|\nabla f\|_e)(x).$$ -/
theorem enorm_sub_setAverage_ball_le_ePotentialOp_gradient {n : ℕ} (hn : 2 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith K f)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ‖f x - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 3)) * MeasureTheory.muckenhouptOneConst volume w *
        ePotentialOp w ((Metric.ball x R).indicator fun y ↦ ‖gradient f y‖ₑ) x := by
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) * R
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (zpow_pos two_pos _) hR
  have hpoinc_sum : (∑' k : ℕ, ⨍⁻ y in Metric.ball x (r k),
        ‖f y - ⨍ z in Metric.ball x (r k), f z ∂volume‖ₑ ∂volume) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) * ∑' k : ℕ,
        ENNReal.ofReal ((r k) ^ (1 : ℝ)) / volume (Metric.ball x (r k)) *
          ∫⁻ y in Metric.ball x (r k), ‖gradient f y‖ₑ ∂volume := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    refine (setLAverage_ball_sub_setAverage_le_gradient hf_lip x (hr_pos k)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), Real.rpow_one, setLAverage_eq,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  have hpot := tsum_nat_ball_lintegral_le_eFracPotentialOp hn1 zero_lt_one (by linarith) hw hR x
    (fun y ↦ ‖gradient f y‖ₑ)
  rw [eFracPotentialOp_one] at hpot
  have hinv_le : (1 - (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ)))⁻¹ * (2 : ℝ) ^ (1 : ℝ) ≤ 4 := by
    have hpow : (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) one_le_two (by linarith)).trans_eq
        (by norm_num)
    have hinv : (1 - (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    rw [Real.rpow_one]; linarith
  have h2n : ((2 : ℝ≥0∞) ^ n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
  calc ‖f x - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ
      ≤ (2 : ℝ≥0∞) ^ n * ∑' k : ℕ, ⨍⁻ y in Metric.ball x (r k),
          ‖f y - ⨍ z in Metric.ball x (r k), f z ∂volume‖ₑ ∂volume :=
        enorm_sub_setAverage_ball_le_tsum_osc hf_lip.continuous x hR
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * (ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
          (ENNReal.ofReal ((1 - (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ)))⁻¹ * (2 : ℝ) ^ (1 : ℝ)) *
            MeasureTheory.muckenhouptOneConst volume w *
            ePotentialOp w ((Metric.ball x R).indicator fun y ↦ ‖gradient f y‖ₑ) x)) := by
        rw [h2n]; exact mul_le_mul_right (hpoinc_sum.trans (mul_le_mul_right hpot _)) _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * (ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
          (ENNReal.ofReal 4 * MeasureTheory.muckenhouptOneConst volume w *
            ePotentialOp w ((Metric.ball x R).indicator fun y ↦ ‖gradient f y‖ₑ) x)) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 3)) * MeasureTheory.muckenhouptOneConst volume w *
          ePotentialOp w ((Metric.ball x R).indicator fun y ↦ ‖gradient f y‖ₑ) x := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 3
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, ← pow_add]
        congr 1; omega

/-- Pointwise Bochner integrability at every $x \in \mathbb{R}^n$ ($n \ge 1$) of the weighted
potential integrand for $\|\nabla f\|$ when $w \in A_1$ and $f$ is Lipschitz with compact
support. -/
theorem integrable_potentialOp_norm_gradient {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LipschitzWith K f)
    (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun y ↦ (‖x - y‖ / (volume.withDensity w).real (Metric.ball x ‖x - y‖)) * ‖gradient f y‖)
      (volume.withDensity w) := by
  have hg_meas : AEStronglyMeasurable (fun y : Euc n ↦ ‖gradient f y‖) volume :=
    (TauCeti.measurable_gradient (f := f)).norm.aestronglyMeasurable
  have hg_bdd : ∃ M : ℝ, ∀ y : Euc n, |‖gradient f y‖| ≤ M :=
    ⟨K, fun y ↦ by
      rw [abs_of_nonneg (norm_nonneg _), TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitz ℝ hf_lip⟩
  simpa using integrable_fracPotentialOp_of_hasCompactSupport hn zero_lt_one hw hg_meas
    hf_supp.gradient.norm hg_bdd x

/-- **Global weighted $A_1$ subrepresentation inequality (`ℝ≥0∞` form).**
For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for every
$w \in A_1$ and every compactly supported Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$,
$\|f(x)\|_e \le c_n [w]_{A_1} T_w(\|\nabla f\|_e)(x)$ for all $x \in \mathbb{R}^n$. -/
theorem exists_enorm_le_ePotentialOp_gradient {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        ‖f x‖ₑ ≤ ENNReal.ofReal c_n * MeasureTheory.muckenhouptOneConst volume w *
          ePotentialOp w (fun y ↦ ‖gradient f y‖ₑ) x := by
  refine ⟨(2 : ℝ) ^ (2 * n + 3), by positivity, fun w hw K f hf_lip hf_supp x ↦ ?_⟩
  have htend_avg : Tendsto (fun R : ℝ ↦ ⨍ z in Metric.ball x R, f z ∂volume) atTop (𝓝 0) :=
    tendsto_setAverage_ball_atTop_zero (by omega) hf_lip.continuous hf_supp x
  have htend_lhs : Tendsto (fun R : ℝ ↦ ‖f x - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ)
      atTop (𝓝 ‖f x‖ₑ) := by
    rw [show ‖f x‖ₑ = ENNReal.ofReal ‖f x - 0‖ by rw [sub_zero, ofReal_norm]]
    simp_rw [← ofReal_norm]
    exact ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub htend_avg).norm)
  refine le_of_tendsto htend_lhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  refine (enorm_sub_setAverage_ball_le_ePotentialOp_gradient hn hw hf_lip x hR).trans ?_
  refine mul_le_mul_right (ePotentialOp_mono (fun y ↦ ?_) x) _
  by_cases hy : y ∈ Metric.ball x R <;> simp [hy]

/-- **Global weighted $A_1$ subrepresentation inequality (Bochner integral form).**
For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for every
$w \in A_1$ and every compactly supported Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$,
$$|f(x)| \le c_n [w]_{A_1} T_w(\|\nabla f\|)(x)$$
for all $x \in \mathbb{R}^n$. -/
theorem exists_abs_le_potentialOp_norm_gradient {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        |f x| ≤ c_n * (MeasureTheory.muckenhouptOneConst volume w).toReal *
          potentialOp w (fun y ↦ ‖gradient f y‖) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ := exists_enorm_le_ePotentialOp_gradient hn
  refine ⟨c_n, hc_pos, fun w hw K f hf_lip hf_supp x ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hK_top : MeasureTheory.muckenhouptOneConst volume w < ∞ :=
    (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hint := integrable_potentialOp_norm_gradient hn1 hw hf_lip hf_supp x
  have hbridge : ENNReal.ofReal (potentialOp w (fun y ↦ ‖gradient f y‖) x) =
      ePotentialOp w (fun y ↦ ‖gradient f y‖ₑ) x := by
    simpa only [ofReal_norm] using ofReal_potentialOp_eq_ePotentialOp hn1
      (.of_forall fun _ ↦ norm_nonneg _)
      (fun r hr ↦ withDensity_ball_lt_top_of_isMuckenhouptOne hw x hr) hint
  have hpot_nn : 0 ≤ potentialOp w (fun y ↦ ‖gradient f y‖) x :=
    potentialOp_nonneg (.of_forall fun _ ↦ norm_nonneg _) x
  have hrhs_nn : 0 ≤ c_n * (MeasureTheory.muckenhouptOneConst volume w).toReal *
      potentialOp w (fun y ↦ ‖gradient f y‖) x := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, ← Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_mul (mul_nonneg hc_pos.le ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_toReal hK_top.ne, hbridge]
  exact hmain w hw K f hf_lip hf_supp x

end WeightedIdentitySubrepresentation

/-! ### 3. Weighted $A_1$ Subrepresentation for Maximal Rough Singular Integrals -/

section WeightedRoughSubrepresentation

/-- Local Lebesgue integrability on balls $B(0, R)$ ($R > 0$, $n \ge 1$) of any homogeneous
degree-zero kernel $\Omega \in L^1(\mathbb{S}^{n-1})$. -/
private lemma integrableOn_ball_of_integrable_toSphere {n : ℕ} (hn : 1 ≤ n)
    {Ω : Euc n → ℝ} (hΩ_hom : IsHomogeneousDegZero Ω)
    (hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere) {R : ℝ} (hR : 0 < R) :
    IntegrableOn Ω (Metric.ball 0 R) volume := by
  have := nontrivial_euc_of_one_le hn
  let rR : Ioi (0 : ℝ) := ⟨R, hR⟩
  let φ : Ioi (0 : ℝ) → ℝ := (Iio rR).indicator fun _ ↦ 1
  have hφ_int : Integrable φ (Measure.volumeIoiPow (n - 1)) := by
    have hfin : Measure.volumeIoiPow (n - 1) (Iio rR) < ∞ := by
      rw [Measure.volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator measurableSet_Iio
  have hprod_int : Integrable
      (fun p : Metric.sphere (0 : Euc n) 1 × Ioi (0 : ℝ) ↦ Ω p.1.1 * φ p.2)
      (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) :=
    hΩ_int.mul_prod hφ_int
  have hmp := volume.measurePreserving_homeomorphUnitSphereProd (E := Euc n)
  rw [finrank_euclideanSpace_fin] at hmp
  have hcomap_int : Integrable
      (fun y : ({(0 : Euc n)}ᶜ : Set (Euc n)) ↦
        (Metric.ball (0 : Euc n) R).indicator Ω y.1)
      (volume.comap Subtype.val) := by
    have hcomp := (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr hprod_int
    refine hcomp.congr (.of_forall fun y ↦ ?_)
    have hy0 : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2
    simp only [φ, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      hΩ_hom ‖y.1‖⁻¹ (inv_pos.mpr hy0) y.1]
    by_cases hyR : ‖y.1‖ < R
    · have h1 : (homeomorphUnitSphereProd (Euc n) y).2 ∈ Iio rR := by
        rw [mem_Iio, ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe]; exact hyR
      simp [h1, show y.1 ∈ Metric.ball (0 : Euc n) R by simpa using hyR]
    · have h1 : (homeomorphUnitSphereProd (Euc n) y).2 ∉ Iio rR := by
        rw [mem_Iio, ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe]; exact hyR
      simp [h1, show y.1 ∉ Metric.ball (0 : Euc n) R by simpa using hyR]
  have huniv : Integrable (fun y : Euc n ↦ (Metric.ball (0 : Euc n) R).indicator Ω y) volume := by
    rw [← restrict_compl_singleton (μ := volume) (0 : Euc n), ← IntegrableOn,
      integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hcomap_int
  rwa [integrable_indicator_iff measurableSet_ball] at huniv

/-- Pointwise monotonicity of `eLorentzNorm` at secondary exponent $q = 1$. -/
private lemma eLorentzNorm_one_mono_enorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → ℝ} (h : ∀ x, ‖f₁ x‖ₑ ≤ ‖f₂ x‖ₑ) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    MeasureTheory.eLorentzNorm f₁ p 1 μ ≤ MeasureTheory.eLorentzNorm f₂ p 1 μ := by
  rw [MeasureTheory.eLorentzNorm_eq_lintegral_rpow f₁ hp0 one_ne_zero ENNReal.one_ne_top,
    MeasureTheory.eLorentzNorm_eq_lintegral_rpow f₂ hp0 one_ne_zero ENNReal.one_ne_top]
  simp only [inv_one, ENNReal.toReal_one, ENNReal.rpow_one]
  exact lintegral_mono fun s ↦
    mul_le_mul_left (mul_le_mul_right (μ.decreasingRearrangement_mono h s) _) _

/-- Normalized $L^{p, 1}$ comparison between a centered ball $B(x, R)$ and its circumscribed open
cube `openCube x.ofLp R`. -/
private lemma normalizedELorentzNorm_ball_le_openCube {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    normalizedELorentzNorm (Metric.ball x R) g p 1 ≤
      ENNReal.ofReal
          (((2 : ℝ) ^ n / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^
            (p⁻¹).toReal) *
        normalizedELorentzNorm
          (↑(MeasureTheory.openCube x.ofLp R) : Set (EuclideanSpace ℝ (Fin n))) g p 1 := by
  set B := Metric.ball x R
  set Q : Set (EuclideanSpace ℝ (Fin n)) := ↑(MeasureTheory.openCube x.ofLp R)
  set ω_n : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume x hR).ne'
  have hBtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hQ_vol : volume Q = ENNReal.ofReal ((2 * R) ^ n) :=
    MeasureTheory.volume_openCube x.ofLp hR
  have hQ0 : volume Q ≠ 0 := by rw [hQ_vol]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hQtop : volume Q ≠ ∞ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
  rw [normalizedELorentzNorm_eq_mul_eLorentzNorm_indicator measurableSet_ball hB0 hBtop g p 1,
    normalizedELorentzNorm_eq_mul_eLorentzNorm_indicator
      (MeasureTheory.openCube x.ofLp R).isOpen.measurableSet hQ0 hQtop g p 1]
  have hsub : B ⊆ Q := MeasureTheory.ball_subset_openCube_ofLp x R
  have hind_le : MeasureTheory.eLorentzNorm (B.indicator g) p 1 volume ≤
      MeasureTheory.eLorentzNorm (Q.indicator g) p 1 volume := by
    refine eLorentzNorm_one_mono_enorm (fun z ↦ ?_) hp0
    by_cases hzB : z ∈ B
    · simp [hzB, hsub hzB]
    · simp [hzB]
  have hvol_B : volume B = ENNReal.ofReal (R ^ n * ω_n) := by
    rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hR.le n)]
  have hratio : (volume B) ^ (-(p⁻¹).toReal) =
      ENNReal.ofReal (((2 : ℝ) ^ n / ω_n) ^ (p⁻¹).toReal) * (volume Q) ^ (-(p⁻¹).toReal) := by
    rw [hvol_B, hQ_vol, ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hbase : (2 : ℝ) ^ n / ω_n * ((2 * R) ^ n)⁻¹ = (R ^ n * ω_n)⁻¹ := by
      rw [mul_pow]
      have hR0 : R ^ n ≠ 0 := pow_ne_zero n hR.ne'
      have h2_0 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_pos.ne'
      field_simp [hω_pos.ne', hR0, h2_0]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), hbase]
  rw [hratio, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right hind_le _) _

/-- Inclusion of `openCube x.ofLp R` into the dilated Euclidean ball $B(x, 2^n R)$ ($n \ge 1$). -/
private lemma openCube_ofLp_subset_ball_two_pow {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    (↑(MeasureTheory.openCube x.ofLp R) : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.ball x ((2 : ℝ) ^ n * R) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (↑(MeasureTheory.openCube x.ofLp R) : Set (EuclideanSpace ℝ (Fin n))) ⊆
      Metric.ball x (Real.sqrt n * R) := by
    simpa only [WithLp.toLp_ofLp] using MeasureTheory.openCube_subset_ball x.ofLp R
  refine h1.trans (ball_subset_ball (mul_le_mul_of_nonneg_right ?_ hR.le))
  have hsq_le : Real.sqrt n ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨Nat.cast_nonneg n, by nlinarith⟩
  exact hsq_le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)

/-- **Weighted $A_1$ subrepresentation for maximal rough singular integrals (`ℝ≥0∞` Lipschitz
form).** For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for every
homogeneous degree-zero kernel $\Omega \in L^{n, \infty}(\mathbb{S}^{n-1})$ with zero average on
$\mathbb{S}^{n-1}$, every $w \in A_1$, and every compactly supported Lipschitz function $f$,
$$T^\star_\Omega f(x) \le c_n \|\Omega\|_{L^{n, \infty}(\mathbb{S}^{n-1})}
  [w]_{A_1} T_w(\|\nabla f\|_e)(x).$$ -/
theorem exists_eMaximalRoughSingular_le_ePotentialOp_of_lipschitz {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val) (ENNReal.ofReal n) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        eMaximalRoughSingular Ω f x ≤
          ENNReal.ofReal c_n *
            MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) (ENNReal.ofReal n) ∞ volume.toSphere *
            MeasureTheory.muckenhouptOneConst volume w *
            ePotentialOp w (fun y ↦ ‖gradient f y‖ₑ) x := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
  have hn_sub_pos : 0 < (n : ℝ) - 1 := sub_pos.mpr hn_gt1
  obtain ⟨C_sob, hC_sob_pos, hsob⟩ :=
    TauCeti.W1p.eLorentzNorm_sub_setAverage_openCube_le_of_muckenhoupt (n := n)
  set ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne'
      measure_ball_lt_top.ne
  set q_n : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hqn_pos : 0 < q_n := div_pos hn_pos hn_sub_pos
  set p₁ : ℝ≥0∞ := ENNReal.ofReal n
  set p₂ : ℝ≥0∞ := ENNReal.ofReal q_n
  have hp₂0 : p₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hqn_pos).ne'
  have hp_conj : p₁.HolderConjugate p₂ := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_inv_of_pos hqn_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hn_pos.le) (inv_nonneg.mpr hqn_pos.le)]
    have hsum : (n : ℝ)⁻¹ + q_n⁻¹ = 1 := by
      dsimp [q_n]; field_simp [hn_pos.ne', hn_sub_pos.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hq_conj : (∞ : ℝ≥0∞).HolderConjugate 1 := by rw [ENNReal.holderConjugate_iff]; simp
  set c_polar : ℝ := ω_n * ((n : ℝ) * ω_n) ^ (-1 / (n : ℝ))
  set c_cube : ℝ := ((2 : ℝ) ^ n / ω_n) ^ (p₂⁻¹).toReal
  set c_ps : ℝ := (C_sob : ℝ) * q_n * ((n : ℝ) / ((n : ℝ) - 1))
  set c_shift : ℝ := (((2 : ℝ) ^ (n - 1)) ^ n * ω_n) / (2 : ℝ) ^ n
  set c_total : ℝ := (2 : ℝ) ^ n * c_polar * c_cube * c_ps * c_shift * 4
  have hc_total_pos : 0 < c_total := by
    have : 0 < (C_sob : ℝ) := hC_sob_pos
    dsimp [c_total, c_polar, c_cube, c_ps, c_shift]; positivity
  refine ⟨c_total, hc_total_pos,
    fun Ω hΩ_hom hΩ_mem hΩ_zero w hw K f hf_lip hf_supp x ↦ ?_⟩
  have hΩ_int : Integrable (Ω ∘ Subtype.val) volume.toSphere :=
    integrable_toSphere_of_memLorentz_top hn_gt1 hΩ_mem
  let Q : ℤ → Opens (Euc n) := fun k ↦ MeasureTheory.openCube x.ofLp ((2 : ℝ) ^ k)
  let c : ℤ → ℝ := fun k ↦ ⨍ z in (↑(Q k) : Set (Euc n)), f z ∂volume
  set L_Ω : ℝ≥0∞ := MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) p₁ ∞ volume.toSphere
  have hterm_le : ∀ k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
          (∫⁻ y in Metric.ball (0 : Euc n) ((2 : ℝ) ^ k),
            ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume) ≤
        (ENNReal.ofReal (c_polar * c_cube * c_ps * c_shift) * L_Ω) *
          (ENNReal.ofReal (((2 : ℝ) ^ (k + (n : ℤ))) ^ (1 : ℝ)) /
            volume (Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ)))) *
            ∫⁻ z in Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ))), ‖gradient f z‖ₑ ∂volume) :=
    fun k ↦ by
      set R : ℝ := (2 : ℝ) ^ k
      have hR : 0 < R := zpow_pos two_pos k
      set B₀ := Metric.ball (0 : Euc n) R
      set μB := (volume B₀)⁻¹ • volume.restrict B₀
      have hB₀_0 : volume B₀ ≠ 0 := (Metric.measure_ball_pos volume (0 : Euc n) hR).ne'
      have hB₀_top : volume B₀ ≠ ∞ := measure_ball_lt_top.ne
      have hB₀_vol : volume B₀ = ENNReal.ofReal (R ^ n * ω_n) := by
        rw [Measure.addHaar_ball_of_pos volume (0 : Euc n) hR, finrank_euclideanSpace_fin,
          ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hR.le n)]
      have hpre_vol : ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) * volume B₀ =
          ENNReal.ofReal ω_n := by
        rw [hB₀_vol, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
        congr 1
        have hmul1 : (2 : ℝ) ^ (-k * (n : ℝ)) * R ^ n = 1 := by
          dsimp [R]
          rw [← zpow_natCast ((2 : ℝ) ^ k) n, ← zpow_mul, ← Real.rpow_intCast 2 (k * (n : ℤ)),
            ← Real.rpow_add two_pos,
            show -(k : ℝ) * (n : ℝ) + ((k * (n : ℤ) : ℤ) : ℝ) = 0 by push_cast; ring,
            Real.rpow_zero]
        rw [← mul_assoc, hmul1, one_mul]
      have havg_B₀ : ∫⁻ y in B₀, ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume =
          volume B₀ * ∫⁻ y, ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂μB := by
        dsimp [μB]; rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel hB₀_0 hB₀_top, one_mul]
      have hΩ_meas_B₀ : AEStronglyMeasurable Ω μB :=
        (integrableOn_ball_of_integrable_toSphere hn1 hΩ_hom hΩ_int hR).1.smul_measure _
      have hf_meas_B₀ : AEStronglyMeasurable (fun y : Euc n ↦ f (x - y) - c k) μB :=
        ((hf_lip.continuous.comp (continuous_const.sub continuous_id)).sub
          continuous_const).aestronglyMeasurable
      have hholder := MeasureTheory.lintegral_enorm_mul_le_eLorentzNorm_mul
        (p₁ := p₁) (p₂ := p₂) (q₁ := ∞) (q₂ := 1) (μ := μB) hΩ_meas_B₀ hf_meas_B₀
      have hΩ_scale := eLorentzNorm_ball_average_eq_toSphere hn1 hΩ_hom
        (MeasureTheory.memLorentz_iff.mp hΩ_mem).1 hn_pos hR
      have hshift_ball : MeasureTheory.eLorentzNorm (fun y ↦ f (x - y) - c k) p₂ 1 μB =
          normalizedELorentzNorm (Metric.ball x R) (fun z ↦ f z - c k) p₂ 1 :=
        normalizedELorentzNorm_ball_sub_left_sub_const x R (c k) f p₂ 1
      have hcube_cmp := normalizedELorentzNorm_ball_le_openCube x hR (fun z ↦ f z - c k) hp₂0
      obtain ⟨u, hu_val, hu_grad⟩ := exists_w11_of_lipschitzWith hf_lip (Q k)
        (MeasureTheory.isBounded_openCube x.ofLp R)
      have hw1 : MeasureTheory.IsMuckenhouptArWeight (volume : Measure (Fin n → ℝ)) 1
          (fun _ ↦ (1 : ℝ≥0∞)) := by
        rw [MeasureTheory.isMuckenhouptArWeight_one]
        exact MeasureTheory.isMuckenhouptOne_const volume zero_lt_one ENNReal.one_lt_top
      have hsob_rel : 1 / (1 : ℝ) - 1 / q_n = 1 / ((n : ℝ) * 1) := by
        dsimp [q_n]; field_simp [hn_pos.ne', hn_sub_pos.ne']; ring
      have hps_raw := hsob (p := 1) (r := 1) (q_r := q_n) le_rfl hn_gt1 le_rfl le_rfl hsob_rel
        x.ofLp hR hw1 u
      dsimp only at hps_raw
      have hcomp_one : ((fun _ : Fin n → ℝ ↦ (1 : ℝ≥0∞)) ∘ WithLp.ofLp) =
          (1 : Euc n → ℝ≥0∞) := rfl
      simp only [hcomp_one, withDensity_one, ENNReal.ofReal_one, div_one, Real.rpow_one,
        ENNReal.rpow_one, MeasureTheory.muckenhouptArConst_one] at hps_raw
      have hA1_one : MeasureTheory.muckenhouptOneConst (volume : Measure (Fin n → ℝ))
          (fun _ ↦ (1 : ℝ≥0∞)) ≤ 1 := by
        rw [MeasureTheory.muckenhouptOneConst_le_iff
          (.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)]
        simpa using MeasureTheory.isMuckenhouptOneWith_iff.mp
          (MeasureTheory.isMuckenhouptOneWith_one_const (volume : Measure (Fin n → ℝ)) 1)
      have havg_u : ⨍ y in (↑(Q k) : Set (Euc n)), TauCeti.W1p.value u y ∂volume = c k :=
        average_congr hu_val
      have hlor_u : normalizedELorentzNorm (↑(Q k) : Set (Euc n)) (fun z ↦ f z - c k) p₂ 1 =
          MeasureTheory.eLorentzNorm
            (fun z ↦ TauCeti.W1p.value u z -
              ⨍ y in (↑(Q k) : Set (Euc n)), TauCeti.W1p.value u y ∂volume)
            p₂ 1 ((volume (↑(Q k) : Set (Euc n)))⁻¹ • volume.restrict (↑(Q k) : Set (Euc n))) := by
        rw [havg_u, ← normalizedELorentzNorm_def]
        exact (normalizedELorentzNorm_congr_ae
          (hu_val.mono fun _ hz ↦ congrArg (· - c k) hz) p₂ 1).symm
      have hgrad_u : (⨍⁻ z in (↑(Q k) : Set (Euc n)), ‖TauCeti.W1p.gradient u z‖ₑ ∂volume) =
          ⨍⁻ z in (↑(Q k) : Set (Euc n)), ‖gradient f z‖ₑ ∂volume :=
        laverage_congr (hu_grad.mono fun _ hz ↦ congrArg (‖·‖ₑ) hz)
      have hps_Q : normalizedELorentzNorm (↑(Q k) : Set (Euc n)) (fun z ↦ f z - c k) p₂ 1 ≤
          ENNReal.ofReal (c_ps * R) * ⨍⁻ z in (↑(Q k) : Set (Euc n)), ‖gradient f z‖ₑ ∂volume := by
        rw [hlor_u]
        refine hps_raw.trans ?_
        rw [hgrad_u]
        exact (mul_le_mul_left (mul_le_mul_right hA1_one _) _).trans_eq (by rw [mul_one])
      have hRk_shift : (2 : ℝ) ^ n * R = (2 : ℝ) ^ (k + (n : ℤ)) := by
        dsimp [R]; rw [← zpow_natCast 2 n, ← zpow_add₀ two_pos.ne', add_comm]
      have hQ_sub_B : (↑(Q k) : Set (Euc n)) ⊆ Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ))) :=
        hRk_shift ▸ openCube_ofLp_subset_ball_two_pow hn1 x hR
      have hQ_to_B : ENNReal.ofReal R *
            (⨍⁻ z in (↑(Q k) : Set (Euc n)), ‖gradient f z‖ₑ ∂volume) ≤
          ENNReal.ofReal c_shift *
            (ENNReal.ofReal (((2 : ℝ) ^ (k + (n : ℤ))) ^ (1 : ℝ)) /
              volume (Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ)))) *
              ∫⁻ z in Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ))), ‖gradient f z‖ₑ ∂volume) := by
        have hQ_vol : volume (↑(Q k) : Set (Euc n)) =
            ENNReal.ofReal ((2 * R) ^ n) := MeasureTheory.volume_openCube x.ofLp hR
        have hB_shift_pos : 0 < (2 : ℝ) ^ (k + (n : ℤ)) := zpow_pos two_pos _
        have hB_vol : volume (Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ)))) =
            ENNReal.ofReal (((2 : ℝ) ^ (k + (n : ℤ))) ^ n * ω_n) := by
          rw [Measure.addHaar_ball_of_pos volume x hB_shift_pos, finrank_euclideanSpace_fin,
            ← ofReal_measureReal measure_ball_lt_top.ne,
            ← ENNReal.ofReal_mul (pow_nonneg hB_shift_pos.le n)]
        have hweight_eq : ENNReal.ofReal R / volume (↑(Q k) : Set (Euc n)) =
            ENNReal.ofReal c_shift *
              (ENNReal.ofReal (((2 : ℝ) ^ (k + (n : ℤ))) ^ (1 : ℝ)) /
                volume (Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ))))) := by
          rw [hQ_vol, hB_vol, Real.rpow_one, ← hRk_shift,
            ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by dsimp [c_shift]; positivity)]
          congr 1; dsimp [c_shift]
          have hpow2 : ((2 : ℝ) ^ n * R) ^ n = ((2 : ℝ) ^ (n - 1)) ^ n * (2 * R) ^ n := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
            have hexp : n * n = (n - 1) * n + n := by
              calc n * n = (n - 1 + 1) * n := by rw [Nat.sub_add_cancel hn1]
                _ = (n - 1) * n + n := by ring
            rw [hexp, pow_add]; ring
          rw [hpow2]
          have h1 : (2 * R) ^ n ≠ 0 := pow_ne_zero n (by positivity)
          have h2 : ((2 : ℝ) ^ (n - 1)) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero _ two_pos.ne')
          have h3 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_pos.ne'
          field_simp [h1, h2, h3, hω_pos.ne']
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
          show ENNReal.ofReal R * ((volume (↑(Q k) : Set (Euc n)))⁻¹ *
              ∫⁻ z in (↑(Q k) : Set (Euc n)), ‖gradient f z‖ₑ ∂volume) =
            (ENNReal.ofReal R / volume (↑(Q k) : Set (Euc n))) *
              ∫⁻ z in (↑(Q k) : Set (Euc n)), ‖gradient f z‖ₑ ∂volume by
            rw [ENNReal.div_eq_inv_mul]; ring,
          hweight_eq, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (lintegral_mono_set hQ_sub_B) _) _
      rw [havg_B₀, ← mul_assoc, hpre_vol]
      calc ENNReal.ofReal ω_n * ∫⁻ y, ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂μB
          ≤ ENNReal.ofReal ω_n * (MeasureTheory.eLorentzNorm Ω p₁ ∞ μB *
              MeasureTheory.eLorentzNorm (fun y ↦ f (x - y) - c k) p₂ 1 μB) :=
            mul_le_mul_right hholder _
        _ ≤ ENNReal.ofReal ω_n *
              ((ENNReal.ofReal (((n : ℝ) * ω_n) ^ (-1 / (n : ℝ))) * L_Ω) *
                (ENNReal.ofReal c_cube * (ENNReal.ofReal (c_ps * R) *
                  ⨍⁻ z in (↑(Q k) : Set (Euc n)), ‖gradient f z‖ₑ ∂volume))) := by
            rw [hΩ_scale, hshift_ball]
            exact mul_le_mul_right (mul_le_mul_right
              (hcube_cmp.trans (mul_le_mul_right hps_Q _)) _) _
        _ = (ENNReal.ofReal (c_polar * c_cube * c_ps) * L_Ω) *
              (ENNReal.ofReal R *
                ⨍⁻ z in (↑(Q k) : Set (Euc n)), ‖gradient f z‖ₑ ∂volume) := by
            have hc_ps_nn : 0 ≤ c_ps := by
              have : 0 < (C_sob : ℝ) := hC_sob_pos
              dsimp [c_ps]; positivity
            have hc_cube_nn : 0 ≤ c_cube := by dsimp [c_cube]; positivity
            have hc_pol_nn : 0 ≤ c_polar := by dsimp [c_polar]; positivity
            rw [ENNReal.ofReal_mul hc_ps_nn, ENNReal.ofReal_mul (mul_nonneg hc_pol_nn hc_cube_nn),
              ENNReal.ofReal_mul hc_pol_nn]
            dsimp [c_polar]; rw [ENNReal.ofReal_mul hω_pos.le]; ring
        _ ≤ (ENNReal.ofReal (c_polar * c_cube * c_ps * c_shift) * L_Ω) *
              (ENNReal.ofReal (((2 : ℝ) ^ (k + (n : ℤ))) ^ (1 : ℝ)) /
                volume (Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ)))) *
                ∫⁻ z in Metric.ball x ((2 : ℝ) ^ (k + (n : ℤ))), ‖gradient f z‖ₑ ∂volume) := by
            have hc3_nn : 0 ≤ c_polar * c_cube * c_ps := by
              have : 0 < (C_sob : ℝ) := hC_sob_pos
              dsimp [c_polar, c_cube, c_ps]; positivity
            refine (mul_le_mul_right hQ_to_B _).trans_eq ?_
            rw [ENNReal.ofReal_mul hc3_nn]; ring
  -- Sum over k ∈ ℤ, reindex j = k + n, and bound via tsum_int_ball_lintegral_le_eFracPotentialOp.
  set ballTerm : ℤ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 : ℝ)) / volume (Metric.ball x ((2 : ℝ) ^ j)) *
      ∫⁻ z in Metric.ball x ((2 : ℝ) ^ j), ‖gradient f z‖ₑ ∂volume
  have hreindex : (∑' k : ℤ, ballTerm (k + (n : ℤ))) = ∑' j : ℤ, ballTerm j :=
    (Equiv.addRight (n : ℤ)).tsum_eq ballTerm
  have hpot := tsum_int_ball_lintegral_le_eFracPotentialOp hn1 zero_lt_one hn_gt1 hw x
    (fun z ↦ ‖gradient f z‖ₑ)
  rw [eFracPotentialOp_one] at hpot
  have hinv_le : (1 - (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ)))⁻¹ * (2 : ℝ) ^ (1 : ℝ) ≤ 4 := by
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) one_le_two (by linarith)).trans_eq
        (by norm_num)
    have hinv : (1 - (2 : ℝ) ^ ((1 : ℝ) - (n : ℝ)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    rw [Real.rpow_one]; linarith
  calc eMaximalRoughSingular Ω f x
      ≤ ENNReal.ofReal (2 ^ n) * ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-k * (n : ℝ))) *
          ∫⁻ y in Metric.ball (0 : Euc n) ((2 : ℝ) ^ k), ‖Ω y‖ₑ * ‖f (x - y) - c k‖ₑ ∂volume :=
        eMaximalRoughSingular_le_tsum_ball hn1 hΩ_hom hΩ_int hΩ_zero hf_lip hf_supp c x
    _ ≤ ENNReal.ofReal (2 ^ n) *
          ((ENNReal.ofReal (c_polar * c_cube * c_ps * c_shift) * L_Ω) *
            ∑' j : ℤ, ballTerm j) :=
        mul_le_mul_right ((tsum_le_tsum hterm_le).trans_eq
          (by rw [ENNReal.tsum_mul_left, hreindex])) _
    _ ≤ ENNReal.ofReal (2 ^ n) *
          ((ENNReal.ofReal (c_polar * c_cube * c_ps * c_shift) * L_Ω) *
            (ENNReal.ofReal 4 * MeasureTheory.muckenhouptOneConst volume w *
              ePotentialOp w (fun y ↦ ‖gradient f y‖ₑ) x)) := by
        refine mul_le_mul_right (mul_le_mul_right (hpot.trans ?_) _) _
        exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hinv_le) _) _
    _ = ENNReal.ofReal c_total * L_Ω * MeasureTheory.muckenhouptOneConst volume w *
          ePotentialOp w (fun y ↦ ‖gradient f y‖ₑ) x := by
        have hc4_nn : 0 ≤ c_polar * c_cube * c_ps * c_shift := by
          have : 0 < (C_sob : ℝ) := hC_sob_pos
          dsimp [c_polar, c_cube, c_ps, c_shift]; positivity
        have h1 : ENNReal.ofReal c_total = ENNReal.ofReal (2 ^ n) *
            ENNReal.ofReal (c_polar * c_cube * c_ps * c_shift) * ENNReal.ofReal 4 := by
          rw [show c_total = (2 : ℝ) ^ n * (c_polar * c_cube * c_ps * c_shift) * 4 by
              dsimp [c_total]; ring,
            ENNReal.ofReal_mul (mul_nonneg (pow_nonneg two_pos.le n) hc4_nn),
            ENNReal.ofReal_mul (pow_nonneg two_pos.le n)]
        rw [h1]; ring

open scoped ContDiff in
/-- **Weighted $A_1$ subrepresentation for maximal rough singular integrals (`ℝ≥0∞` smooth form).**
For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for every
homogeneous degree-zero kernel $\Omega \in L^{n, \infty}(\mathbb{S}^{n-1})$ with zero average on
$\mathbb{S}^{n-1}$, every $w \in A_1$, and every smooth function $f \in C^\infty_c(\mathbb{R}^n)$,
$T^\star_\Omega f(x) \le c_n \|\Omega\|_{L^{n, \infty}(\mathbb{S}^{n-1})} [w]_{A_1}
T_w(\|\nabla f\|_e)(x)$ for all $x \in \mathbb{R}^n$. -/
theorem exists_eMaximalRoughSingular_le_ePotentialOp {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val) (ENNReal.ofReal n) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        eMaximalRoughSingular Ω f x ≤
          ENNReal.ofReal c_n *
            MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) (ENNReal.ofReal n) ∞ volume.toSphere *
            MeasureTheory.muckenhouptOneConst volume w *
            ePotentialOp w (fun y ↦ ‖gradient f y‖ₑ) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ := exists_eMaximalRoughSingular_le_ePotentialOp_of_lipschitz hn
  refine ⟨c_n, hc_pos, fun Ω hΩ_hom hΩ_mem hΩ_zero w hw f hf_smooth hf_supp x ↦ ?_⟩
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_supp hf_smooth (by simp)
  exact hmain Ω hΩ_hom hΩ_mem hΩ_zero w hw K f hf_lip hf_supp x

open scoped ContDiff in
/-- **Weighted $A_1$ subrepresentation for maximal rough singular integrals (Bochner integral
form).** For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for every
homogeneous degree-zero kernel $\Omega \in L^{n, \infty}(\mathbb{S}^{n-1})$ with zero average on
$\mathbb{S}^{n-1}$, every $w \in A_1$, and every smooth function $f \in C^\infty_c(\mathbb{R}^n)$,
$$T^\star_\Omega f(x) \le c_n \|\Omega\|_{L^{n, \infty}(\mathbb{S}^{n-1})}
  [w]_{A_1} T_w(\|\nabla f\|)(x)$$
for all $x \in \mathbb{R}^n$. -/
theorem exists_maximalRoughSingular_le_potentialOp {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ), IsHomogeneousDegZero Ω →
        MeasureTheory.MemLorentz (Ω ∘ Subtype.val) (ENNReal.ofReal n) ∞ volume.toSphere →
        ∫ θ, Ω θ.1 ∂volume.toSphere = 0 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        maximalRoughSingular Ω f x ≤
          c_n *
            (MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) (ENNReal.ofReal n) ∞
              volume.toSphere).toReal *
            (MeasureTheory.muckenhouptOneConst volume w).toReal *
            potentialOp w (fun y ↦ ‖gradient f y‖) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ := exists_eMaximalRoughSingular_le_ePotentialOp_of_lipschitz hn
  refine ⟨c_n, hc_pos, fun Ω hΩ_hom hΩ_mem hΩ_zero w hw f hf_smooth hf_supp x ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_supp hf_smooth (by simp)
  have hΩ_int := integrable_toSphere_of_memLorentz_top hn_gt1 hΩ_mem
  have hL_top := (MeasureTheory.memLorentz_iff.mp hΩ_mem).2
  have hK_top := (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hint := integrable_potentialOp_norm_gradient hn1 hw hf_lip hf_supp x
  have hbridge_pot : ENNReal.ofReal (potentialOp w (fun y ↦ ‖gradient f y‖) x) =
      ePotentialOp w (fun y ↦ ‖gradient f y‖ₑ) x := by
    simpa only [ofReal_norm] using ofReal_potentialOp_eq_ePotentialOp hn1
      (.of_forall fun _ ↦ norm_nonneg _)
      (fun r hr ↦ withDensity_ball_lt_top_of_isMuckenhouptOne hw x hr) hint
  have hbridge_max := ofReal_maximalRoughSingular_eq_eMaximalRoughSingular hn1 hΩ_hom hΩ_int
    hΩ_zero hf_lip hf_supp x
  have hpot_nn : 0 ≤ potentialOp w (fun y ↦ ‖gradient f y‖) x :=
    potentialOp_nonneg (.of_forall fun _ ↦ norm_nonneg _) x
  have hrhs_nn : 0 ≤ c_n *
      (MeasureTheory.eLorentzNorm (Ω ∘ Subtype.val) (ENNReal.ofReal n) ∞ volume.toSphere).toReal *
      (MeasureTheory.muckenhouptOneConst volume w).toReal *
      potentialOp w (fun y ↦ ‖gradient f y‖) x := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, hbridge_max,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_toReal hL_top.ne,
    ENNReal.ofReal_toReal hK_top.ne, hbridge_pot]
  exact hmain Ω hΩ_hom hΩ_mem hΩ_zero w hw K f hf_lip hf_supp x

end WeightedRoughSubrepresentation

/-! ### 4. First-Order Riesz Domination of $(1 - \alpha) I_\alpha(\mathcal{D}^\alpha f)$ -/

section RieszDomination

/-- **First-order Riesz domination of $(1 - \alpha) I_\alpha(\mathcal{D}^\alpha f)$ (`ℝ≥0∞`
form).** For $n \ge 2$, $0 < \alpha < 1$, any $C^1$ function $f : \mathbb{R}^n \to \mathbb{R}$, and
any $x \in \mathbb{R}^n$,
$$(1 - \alpha)\, I_\alpha(\mathcal{D}^\alpha f)(x)
  \le c_{\alpha, n}\, I_1(\|\nabla f\|)(x)$$
with the explicit constant `fracRieszDominationConst α n`. -/
theorem rieszPotential_eNonlinearFracDeriv_le_rieszPotential_gradient {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (1 - α) * TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x ≤
      ENNReal.ofReal (fracRieszDominationConst α n) *
        TauCeti.rieszPotential volume 1 (fun u ↦ ‖gradient f u‖) x := by
  have := nontrivial_euc_of_one_le (by omega : 1 ≤ n)
  have hlhs_eq : TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x =
      ∫⁻ y : Euc n, ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
        (∫⁻ z : Euc n, ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume)
          ∂volume := by
    rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    rw [← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hpos, eNorm_eq_self,
      eNonlinearFracDeriv_apply]
  rw [hlhs_eq]
  exact lintegral_riesz_nonlinearFracDeriv_le_rieszPotential_gradient hn hα₀ hα₁ hf x

/-- Pointwise Bochner integrability at every $x \in \mathbb{R}^n$ ($n \ge 2$) of the order-$\alpha$
Riesz potential integrand of $\mathcal{D}^\alpha f$ when $0 < \alpha < 1$ and
$f \in C^1_c(\mathbb{R}^n)$. -/
theorem integrable_rieszKernel_mul_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (α - (n : ℝ)) * nonlinearFracDeriv α f y)
      volume := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euc_of_one_le hn1
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  have hmeas : Measurable (fun y : Euc n ↦ ‖x - y‖ ^ (α - (n : ℝ)) * nonlinearFracDeriv α f y) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const _).mul
      (measurable_nonlinearFracDeriv α hf.continuous.measurable)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hae : ∀ᵐ y : Euc n ∂volume,
      ‖‖x - y‖ ^ (α - (n : ℝ)) * nonlinearFracDeriv α f y‖ₑ =
        ‖x - y‖ₑ ^ (α - (n : ℝ)) * ‖eNonlinearFracDeriv α f y‖ₑ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have hnn_d : 0 ≤ nonlinearFracDeriv α f y := nonlinearFracDeriv_nonneg α f y
    rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hpos.le _) hnn_d),
      ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← ENNReal.ofReal_rpow_of_pos hpos,
      ofReal_norm (x - y),
      ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv hn1 hα₀ hα₁ hf_lip hfc y, eNorm_eq_self]
  have hrp : TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x =
      ∫⁻ y : Euc n, ‖x - y‖ₑ ^ (α - (n : ℝ)) * ‖eNonlinearFracDeriv α f y‖ₑ ∂volume := by
    rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin]
  rw [lintegral_congr_ae hae, ← hrp]
  have hdom := rieszPotential_eNonlinearFracDeriv_le_rieszPotential_gradient hn hα₀ hα₁ hf x
  rw [rieszPotential_one_norm_gradient_eq_ofReal_rieszBochner hn1 hf hfc x] at hdom
  have hprod_lt : ENNReal.ofReal (1 - α) *
      TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x < ∞ :=
    hdom.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁)).ne'] at hprod_lt
  exact lt_irrefl ∞ hprod_lt

/-- **First-order Riesz domination of $(1 - \alpha) I_\alpha(\mathcal{D}^\alpha f)$ (Bochner $C^1_c$
form).** For $n \ge 2$, $0 < \alpha < 1$, any $f \in C^1_c(\mathbb{R}^n)$, and any
$x \in \mathbb{R}^n$,
$$(1 - \alpha)\, I_\alpha(\mathcal{D}^\alpha f)(x)
  \le c_{\alpha, n}\, I_1(\|\nabla f\|)(x).$$ -/
theorem rieszBochner_nonlinearFracDeriv_le_rieszBochner_gradient_of_contDiff {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - α) * TauCeti.rieszBochner volume α (nonlinearFracDeriv α f) x ≤
      fracRieszDominationConst α n *
        TauCeti.rieszBochner volume 1 (fun u ↦ ‖gradient f u‖) x := by
  have hn1 : 1 ≤ n := by omega
  have := nontrivial_euc_of_one_le hn1
  obtain ⟨K, hf_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  have hint_α := integrable_rieszKernel_mul_nonlinearFracDeriv hn hα₀ hα₁ hf hfc x
  have hbridge_α : ENNReal.ofReal (TauCeti.rieszBochner volume α (nonlinearFracDeriv α f) x) =
      TauCeti.rieszPotential volume α (eNonlinearFracDeriv α f) x := by
    rw [TauCeti.rieszBochner_def, TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
      ofReal_integral_eq_lintegral_ofReal hint_α (.of_forall fun y ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (nonlinearFracDeriv_nonneg α f y))]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← ENNReal.ofReal_rpow_of_pos hpos,
      ofReal_norm (x - y),
      ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv hn1 hα₀ hα₁ hf_lip hfc y, eNorm_eq_self]
  have hbridge_1 := rieszPotential_one_norm_gradient_eq_ofReal_rieszBochner hn1 hf hfc x
  have hc_pos := fracRieszDominationConst_pos hn hα₀ hα₁
  have hrhs_nn : 0 ≤ fracRieszDominationConst α n *
      TauCeti.rieszBochner volume 1 (fun u ↦ ‖gradient f u‖) x :=
    mul_nonneg hc_pos.le (TauCeti.rieszBochner_nonneg (.of_forall fun _ ↦ norm_nonneg _) x)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, ENNReal.ofReal_mul (sub_pos.mpr hα₁).le,
    ENNReal.ofReal_mul hc_pos.le, hbridge_α, ← hbridge_1]
  exact rieszPotential_eNonlinearFracDeriv_le_rieszPotential_gradient hn hα₀ hα₁ hf x

open scoped ContDiff in
/-- **First-order Riesz domination of $(1 - \alpha) I_\alpha(\mathcal{D}^\alpha f)$ (Bochner
$C^\infty_c$ form).** For $n \ge 2$, $0 < \alpha < 1$, any $f \in C^\infty_c(\mathbb{R}^n)$, and
any $x \in \mathbb{R}^n$,
$$(1 - \alpha)\, I_\alpha(\mathcal{D}^\alpha f)(x)
  \le c_{\alpha, n}\, I_1(\|\nabla f\|)(x)$$
where $c_{\alpha, n} = \mathrm{fracRieszDominationConst}(\alpha, n)$. -/
theorem rieszBochner_nonlinearFracDeriv_le_rieszBochner_gradient {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - α) * TauCeti.rieszBochner volume α (nonlinearFracDeriv α f) x ≤
      fracRieszDominationConst α n *
        TauCeti.rieszBochner volume 1 (fun u ↦ ‖gradient f u‖) x :=
  rieszBochner_nonlinearFracDeriv_le_rieszBochner_gradient_of_contDiff hn hα₀ hα₁
    (hf.of_le (by simp)) hfc x

end RieszDomination

/-! ### 5. Weighted $A_1$ Fractional Subrepresentation for the Identity Operator -/

section WeightedFractionalSubrepresentation

/-- **Local weighted $A_1$ fractional ball subrepresentation inequality.**
For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for all
$0 < \alpha < 1$, $w \in A_1$, any Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$, center
$x \in \mathbb{R}^n$, and radius $R > 0$,
$$\|f(x) - f_{B(x, R)}\|_e \le c_n (1 - \alpha) [w]_{A_1}
  T_{w, \alpha}(\mathbf{1}_{B(x, R)} \mathcal{D}^\alpha f)(x).$$ -/
theorem exists_enorm_sub_setAverage_ball_le_eFracPotentialOp {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
        ‖f x - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ ≤
          ENNReal.ofReal (c_n * (1 - α)) * MeasureTheory.muckenhouptOneConst volume w *
            eFracPotentialOp w α ((Metric.ball x R).indicator (eNonlinearFracDeriv α f)) x := by
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨c_bbm, hc_bbm_pos, hbbm⟩ := exists_setLAverage_ball_sub_setAverage_le_bbm hn1
  refine ⟨4 * (2 : ℝ) ^ n * c_bbm, by positivity,
    fun α hα0 hα1 w hw K f hf_lip x R hR ↦ ?_⟩
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) * R
  have hr_pos : ∀ k, 0 < r k := fun k ↦ mul_pos (zpow_pos two_pos _) hR
  have h1a_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hosc_sum : (∑' k : ℕ, ⨍⁻ y in Metric.ball x (r k),
        ‖f y - ⨍ z in Metric.ball x (r k), f z ∂volume‖ₑ ∂volume) ≤
      ENNReal.ofReal (c_bbm * (1 - α)) * ∑' k : ℕ,
        ENNReal.ofReal ((r k) ^ α) / volume (Metric.ball x (r k)) *
          ∫⁻ y in Metric.ball x (r k), eNonlinearFracDeriv α f y ∂volume := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    have hint_k : IntegrableOn f (Metric.ball x (r k)) volume :=
      (hf_lip.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall x (r k))).mono_set ball_subset_closedBall
    have hk_bbm := hbbm α hα0 hα1 x (r k) (hr_pos k) f hint_k
    have hloc_le : (⨍⁻ y in Metric.ball x (r k), ∫⁻ z in Metric.ball x (r k),
          ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume ∂volume) ≤
        (∫⁻ y in Metric.ball x (r k), eNonlinearFracDeriv α f y ∂volume) /
          volume (Metric.ball x (r k)) := by
      rw [setLAverage_eq]
      exact ENNReal.div_le_div_right
        (lintegral_mono fun y ↦ setLIntegral_le_lintegral _ _) _
    refine (hk_bbm.trans (mul_le_mul_right hloc_le _)).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hc_bbm_pos.le h1a_pos.le),
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  have hpot := tsum_nat_ball_lintegral_le_eFracPotentialOp hn1 hα0 (by linarith) hw hR x
    (eNonlinearFracDeriv α f)
  have hinv_le : (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ * (2 : ℝ) ^ α ≤ 4 := by
    have hpow1 : (2 : ℝ) ^ (α - (n : ℝ)) ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le (z := (-1 : ℝ)) one_le_two (by linarith)).trans_eq
        (by norm_num)
    have hinv : (1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have hpow2 : (2 : ℝ) ^ α ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (z := (1 : ℝ)) one_le_two hα1.le).trans_eq
        (Real.rpow_one 2)
    nlinarith [Real.rpow_pos_of_pos two_pos α]
  have h2n : ((2 : ℝ≥0∞) ^ n) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
  calc ‖f x - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ
      ≤ (2 : ℝ≥0∞) ^ n * ∑' k : ℕ, ⨍⁻ y in Metric.ball x (r k),
          ‖f y - ⨍ z in Metric.ball x (r k), f z ∂volume‖ₑ ∂volume :=
        enorm_sub_setAverage_ball_le_tsum_osc hf_lip.continuous x hR
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * (ENNReal.ofReal (c_bbm * (1 - α)) *
          (ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - (n : ℝ)))⁻¹ * (2 : ℝ) ^ α) *
            MeasureTheory.muckenhouptOneConst volume w *
            eFracPotentialOp w α ((Metric.ball x R).indicator (eNonlinearFracDeriv α f)) x)) := by
        rw [h2n]; exact mul_le_mul_right (hosc_sum.trans (mul_le_mul_right hpot _)) _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * (ENNReal.ofReal (c_bbm * (1 - α)) *
          (ENNReal.ofReal 4 * MeasureTheory.muckenhouptOneConst volume w *
            eFracPotentialOp w α ((Metric.ball x R).indicator (eNonlinearFracDeriv α f)) x)) := by
        gcongr
    _ = ENNReal.ofReal (4 * (2 : ℝ) ^ n * c_bbm * (1 - α)) *
          MeasureTheory.muckenhouptOneConst volume w *
          eFracPotentialOp w α ((Metric.ball x R).indicator (eNonlinearFracDeriv α f)) x := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 3; ring

/-- **Global weighted $A_1$ fractional subrepresentation inequality (`ℝ≥0∞` form).**
For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for all
$0 < \alpha < 1$, $w \in A_1$, and any compactly supported Lipschitz function
$f : \mathbb{R}^n \to \mathbb{R}$,
$$\|f(x)\|_e \le c_n (1 - \alpha) [w]_{A_1} T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$$
for all $x \in \mathbb{R}^n$. -/
theorem exists_enorm_le_eFracPotentialOp_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        ‖f x‖ₑ ≤ ENNReal.ofReal (c_n * (1 - α)) * MeasureTheory.muckenhouptOneConst volume w *
          eFracPotentialOp w α (eNonlinearFracDeriv α f) x := by
  obtain ⟨c_n, hc_pos, hloc⟩ := exists_enorm_sub_setAverage_ball_le_eFracPotentialOp hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 w hw K f hf_lip hf_supp x ↦ ?_⟩
  have htend_avg : Tendsto (fun R : ℝ ↦ ⨍ z in Metric.ball x R, f z ∂volume) atTop (𝓝 0) :=
    tendsto_setAverage_ball_atTop_zero (by omega) hf_lip.continuous hf_supp x
  have htend_lhs : Tendsto (fun R : ℝ ↦ ‖f x - ⨍ z in Metric.ball x R, f z ∂volume‖ₑ)
      atTop (𝓝 ‖f x‖ₑ) := by
    rw [show ‖f x‖ₑ = ENNReal.ofReal ‖f x - 0‖ by rw [sub_zero, ofReal_norm]]
    simp_rw [← ofReal_norm]
    exact ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub htend_avg).norm)
  refine le_of_tendsto htend_lhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  refine (hloc α hα0 hα1 w hw K f hf_lip x R hR).trans ?_
  refine mul_le_mul_right (eFracPotentialOp_mono (fun y ↦ ?_) x) _
  by_cases hy : y ∈ Metric.ball x R <;> simp [hy]

/-- **Global weighted $A_1$ fractional subrepresentation inequality (Bochner integral form).**
For $n \ge 2$, there exists a purely dimensional constant $c_n > 0$ such that for all
$0 < \alpha < 1$, $w \in A_1$, and any compactly supported Lipschitz function
$f : \mathbb{R}^n \to \mathbb{R}$,
$$|f(x)| \le c_n (1 - \alpha)\, [w]_{A_1}\, T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$$
for all $x \in \mathbb{R}^n$. -/
theorem exists_abs_le_fracPotentialOp_nonlinearFracDeriv {n : ℕ} (hn : 2 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), MeasureTheory.IsMuckenhouptOne volume w →
      ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K f → HasCompactSupport f →
      ∀ (x : EuclideanSpace ℝ (Fin n)),
        |f x| ≤ c_n * (1 - α) * (MeasureTheory.muckenhouptOneConst volume w).toReal *
          fracPotentialOp w α (nonlinearFracDeriv α f) x := by
  obtain ⟨c_n, hc_pos, hmain⟩ := exists_enorm_le_eFracPotentialOp_nonlinearFracDeriv hn
  refine ⟨c_n, hc_pos, fun α hα0 hα1 w hw K f hf_lip hf_supp x ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have h1a_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hK_top : MeasureTheory.muckenhouptOneConst volume w < ∞ :=
    (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hint := integrable_fracPotentialOp_nonlinearFracDeriv hn1 hα0 hα1 hw hf_lip hf_supp x
  have hbridge : ENNReal.ofReal (fracPotentialOp w α (nonlinearFracDeriv α f) x) =
      eFracPotentialOp w α (eNonlinearFracDeriv α f) x := by
    have h1 := ofReal_fracPotentialOp_eq_eFracPotentialOp hn1
      (.of_forall fun y ↦ nonlinearFracDeriv_nonneg α f y)
      (fun r hr ↦ withDensity_ball_lt_top_of_isMuckenhouptOne hw x hr) hint
    refine h1.trans (congrArg (fun g ↦ eFracPotentialOp w α g x) (funext fun y ↦ ?_))
    exact ofReal_nonlinearFracDeriv_eq_eNonlinearFracDeriv hn1 hα0 hα1 hf_lip hf_supp y
  have hpot_nn : 0 ≤ fracPotentialOp w α (nonlinearFracDeriv α f) x :=
    fracPotentialOp_nonneg (.of_forall fun y ↦ nonlinearFracDeriv_nonneg α f y) x
  have hrhs_nn : 0 ≤ c_n * (1 - α) * (MeasureTheory.muckenhouptOneConst volume w).toReal *
      fracPotentialOp w α (nonlinearFracDeriv α f) x := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, ← Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (mul_nonneg hc_pos.le h1a_pos.le),
    ENNReal.ofReal_toReal hK_top.ne, hbridge]
  exact hmain α hα0 hα1 w hw K f hf_lip hf_supp x

end WeightedFractionalSubrepresentation

end Papers.arxiv_2406_13772

end
