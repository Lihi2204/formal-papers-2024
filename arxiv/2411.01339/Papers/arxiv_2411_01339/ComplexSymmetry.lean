module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Viet Hai, Waleed Noor, Osmar Reis
   Severiano, "Cyclicity of composition operators on the Paley-Wiener spaces", arXiv:2411.01339,
   https://arxiv.org/abs/2411.01339v4, DOI: https://doi.org/10.5802/crmath.765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HilbertConjugation
public import Papers.arxiv_2411_01339.AdjointFormula

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Complex Symmetry, Normality, and Strict-Contraction Cyclicity of Composition Operators

This module formalizes Propositions 3.1 and 3.2 (together with Table 1 Rows 4–5 and the non-normal
complex-symmetric witness from Section 1) of `arXiv:2411.01339v4` on the Paley–Wiener spaces
$B^2_\sigma$ (`MeasureTheory.PaleyWienerSpace`), proved under standard Lean axioms.

## Main declarations

- **Proposition 3.1 (`0 < |a| < 1`)**:
  - `Papers.arxiv_2411_01339.not_isCyclic_compOp_of_abs_lt_one`: $C_\phi$ is never cyclic when
    $0 < |a| < 1$ and $\sigma > 0$.
  - `isCyclicVector_adjoint_compOp_reproducingKernel_of_ne`,
    `not_isCyclicVector_adjoint_compOp_reproducingKernel_attractiveFixedPoint`,
    `isCyclicVector_adjoint_compOp_reproducingKernel_iff_of_abs_lt_one`:
    exact characterization of cyclic reproducing kernels $k_w$ for $C_\phi^\dagger$ when
    $0 < |a| < 1$ ($w \ne \frac{b}{1 - a}$), together with the concrete fixed-point counterexample
    `not_isCyclicVector_adjoint_reproducingKernel_zero_half`.
  - `isCyclic_adjoint_compOp_of_abs_lt_one`, `not_isComplexSymmetric_compOp_of_abs_lt_one`, and
    combined `prop_case_abs_lt_one`.
- **Conjugation $J_a$ and Proposition 3.2 (`a = ±1`)**:
  - `paleyWienerConj`: the antiunitary involution $(J_a f)(z) = \overline{f(-a \overline{z})}$ on
    $B^2_\sigma$ for $|a| = 1$.
  - `adjoint_compOp_of_abs_eq_one`, `isSymmetric_paleyWienerConj_compOp`,
    `isComplexSymmetric_compOp_of_abs_eq_one`, `isStarNormal_compOp_iff_of_abs_eq_one`,
    `isSelfAdjoint_compOp_iff_of_abs_eq_one`, `isSelfAdjoint_compOp_iff_mem_imag_of_abs_eq_one`,
    `compOp_mem_unitary_iff_of_abs_eq_one`, and combined `prop_normal_of_eq_one_or_neg_one`.
- **Global characterizations (`0 < |a| ≤ 1`) and non-normal witness**:
  - `isComplexSymmetric_compOp_iff`, `isStarNormal_compOp_iff`, `isSelfAdjoint_compOp_iff`,
    `isSelfAdjoint_compOp_iff_mem_imag`, `compOp_mem_unitary_iff`, and
    `exists_isComplexSymmetric_not_isStarNormal_compOp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.01339v4`), Sections 1 & 3:
- Table 1 Rows 4–5 and Section 1 non-normal complex-symmetric remark (`main.tex:141, 156–159`):
  `isComplexSymmetric_compOp_iff`, `isStarNormal_compOp_iff`,
  `exists_isComplexSymmetric_not_isStarNormal_compOp`.
- Proposition 3.1 (`\label{case a<1}`, `main.tex:473–476`): `not_isCyclic_compOp_of_abs_lt_one`,
  `isCyclicVector_adjoint_compOp_reproducingKernel_of_ne`,
  `isCyclic_adjoint_compOp_of_abs_lt_one`, `not_isComplexSymmetric_compOp_of_abs_lt_one`,
  `prop_case_abs_lt_one`.
- Conjugation $J_a$ and Proposition 3.2 (`\label{normal}`, `main.tex:478, 487–504`):
  `paleyWienerConj`, `isSymmetric_paleyWienerConj_compOp`,
  `isComplexSymmetric_compOp_of_abs_eq_one`, `isStarNormal_compOp_iff_of_abs_eq_one`,
  `isSelfAdjoint_compOp_iff_of_abs_eq_one`, `compOp_mem_unitary_iff_of_abs_eq_one`,
  `prop_normal_of_eq_one_or_neg_one`.

## Formalization Notes

In the proof of Proposition 3.1 (`main.tex:475`), the intermediate sentence claims that every
reproducing kernel $k_w$ is a cyclic vector for $C_\phi^*$ when $0 < |a| < 1$. At the attractive
fixed point $w = \alpha = \frac{b}{1 - a}$, one has $\phi^{[n]}(\alpha) = \alpha$ for all $n$, so
$C_\phi^* k_\alpha = k_\alpha$ has a 1-dimensional orbit span and is not cyclic in $B^2_\sigma$
($\sigma > 0$). This is witnessed by `not_isCyclicVector_adjoint_reproducingKernel_zero_half` and
characterized sharply by `isCyclicVector_adjoint_compOp_reproducingKernel_iff_of_abs_lt_one`; the
proposition's statement that $C_\phi^*$ is cyclic remains true using any $w \ne \alpha$.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01339

open ComplexConjugate ContinuousLinearMap Filter MeasureTheory Metric Real Set
open scoped ContinuousLinearMap ENNReal InnerProduct InnerProductSpace Topology

/-! ### 1. Outer-Support Orthogonality and Injectivity Helpers on `L²[-σ, σ]` -/

private lemma lp_norm_sq {σ : ℝ} (u : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    ‖u‖ ^ 2 = ∫ t in Icc (-σ) σ, ‖u t‖ ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u t))

private lemma conjStarAlgEquiv_compOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) :
    (PaleyWienerSpace.paleyWienerFourier hσ).conjStarAlgEquiv (compOp hσ ha0 ha1 b) =
      fourierCompOp hσ ha0 ha1 b := by
  ext F : 1
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    paleyWienerFourier_compOp_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma fourierCompOp_injective {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) :
    Function.Injective (fourierCompOp hσ ha0 ha1 b) := by
  refine fun F G hFG ↦ sub_eq_zero.mp ?_
  have hzero : fourierCompOp hσ ha0 ha1 b (F - G) = 0 := by rw [map_sub, hFG, sub_self]
  let μ : Measure ℝ := volume.restrict (Icc (-σ) σ)
  let D : Lp ℂ 2 μ := F - G
  have hsq0 : ‖fourierCompOp hσ ha0 ha1 b D‖ ^ 2 = 0 := by rw [hzero, norm_zero, sq]; ring
  rw [norm_fourierCompOp_sq] at hsq0
  have hint_zero : (∫ u in Icc (-σ) σ, Real.exp (-2 * b.im * u) * ‖D u‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hsq0).resolve_left (inv_ne_zero (abs_ne_zero.mpr ha0))
  have hD_sq : ‖D‖ ^ 2 ≤ 0 := by
    have hle : (∫ u in Icc (-σ) σ, Real.exp (-2 * σ * |b.im|) * ‖D u‖ ^ 2) ≤
        ∫ u in Icc (-σ) σ, Real.exp (-2 * b.im * u) * ‖D u‖ ^ 2 := by
      have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      have hint_rhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * b.im * u) * ‖D u‖ ^ 2)
          (Icc (-σ) σ) volume := by
        simpa [IntegrableOn, μ, mul_comm] using IntegrableOn.mul_continuousOn
          (Lp.memLp D).norm.integrable_sq (Continuous.continuousOn (by fun_prop)) isCompact_Icc
      refine integral_mono_ae ((Lp.memLp D).norm.integrable_sq.const_mul _) hint_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have habs : |b.im * u| ≤ σ * |b.im| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)
      linarith [le_abs_self (b.im * u)]
    rw [integral_const_mul, hint_zero, ← lp_norm_sq D] at hle
    exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hD_sq (sq_nonneg _)))

private def outerIndicatorLp {σ : ℝ} (c d : ℝ) : Lp ℂ 2 (volume.restrict (Icc (-σ) σ)) :=
  have : IsFiniteMeasure (volume.restrict (Icc (-σ) σ)) := ⟨by simp⟩
  (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_ne_top _ _))).toLp ((Icc c d).indicator fun _ ↦ (1 : ℂ))

private lemma coeFn_outerIndicatorLp {σ : ℝ} (c d : ℝ) :
    (outerIndicatorLp (σ := σ) c d : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-σ) σ)]
      (Icc c d).indicator fun _ ↦ (1 : ℂ) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-σ) σ)) := ⟨by simp⟩
  exact (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_ne_top _ _))).coeFn_toLp

private lemma outerIndicatorLp_ne_zero {σ c d : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ Icc (-σ) σ) :
    outerIndicatorLp (σ := σ) c d ≠ 0 := fun h0 ↦ by
  let u := outerIndicatorLp (σ := σ) c d
  have hsq : ‖u‖ ^ 2 = d - c := by
    have hcongr : (∫ t in Icc (-σ) σ, ‖u t‖ ^ 2) =
        ∫ t in Icc (-σ) σ, (Icc c d).indicator (fun _ : ℝ ↦ (1 : ℝ)) t :=
      integral_congr_ae ((coeFn_outerIndicatorLp (σ := σ) c d).mono fun t ht ↦ by
        dsimp only [u]; rw [ht]; by_cases htcd : t ∈ Icc c d <;> simp [htcd])
    rw [lp_norm_sq u, hcongr, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right hsub, setIntegral_const, Real.volume_real_Icc_of_le hcd.le,
      smul_eq_mul, mul_one]
  have hzero : ‖u‖ ^ 2 = 0 := by change ‖outerIndicatorLp (σ := σ) c d‖ ^ 2 = 0; rw [h0]; simp
  linarith

private lemma inner_outerIndicatorLp_fourierCompOp_eq_zero {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) {c d : ℝ}
    (hdisj : Disjoint (Icc c d) (Ioo (-|a| * σ) (|a| * σ)))
    (H : Lp ℂ 2 (volume.restrict (Icc (-σ) σ))) :
    ⟪outerIndicatorLp (σ := σ) c d, fourierCompOp hσ ha0 ha1 b H⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_outerIndicatorLp (σ := σ) c d,
    coeFn_fourierCompOp hσ ha0 ha1 b H] with t htu htH
  dsimp only [Pi.zero_apply]
  rw [htu, htH]
  by_cases htcd : t ∈ Icc c d
  · rw [indicator_of_notMem (Set.disjoint_left.mp hdisj htcd), mul_zero, inner_zero_right]
  · rw [indicator_of_notMem htcd, inner_zero_left]

/-! ### 2. Strict Contractions (`0 < |a| < 1`) -/

/-- When $\sigma > 0$, $a \in \mathbb{R}$ satisfies $0 < |a| < 1$, and $b \in \mathbb{C}$, the
composition operator $C_\phi$ is not cyclic on $B^2_\sigma$. -/
theorem not_isCyclic_compOp_of_abs_lt_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| < 1) (b : ℂ) :
    ¬ Dynamics.IsCyclic (compOp hσ.le ha0 ha1.le b) := by
  rw [Dynamics.isCyclic_iff_of_linearIsometryEquiv
    (paleyWienerFourier_compOp_apply hσ.le ha0 ha1.le b), Dynamics.isCyclic_iff]
  rintro ⟨F, hF⟩
  rw [Dynamics.isCyclicVector_iff_forall_inner_left_eq_zero] at hF
  let T := fourierCompOp hσ.le ha0 ha1.le b
  have ha_pos : 0 < |a| := abs_pos.mpr ha0
  have habs_lt : |a| * σ < σ := (mul_lt_mul_of_pos_right ha1 hσ).trans_eq (one_mul σ)
  let u₁ := outerIndicatorLp (σ := σ) (-σ) (-|a| * σ)
  let u₂ := outerIndicatorLp (σ := σ) (|a| * σ) σ
  have hu₁_ne : u₁ ≠ 0 := outerIndicatorLp_ne_zero (by linarith)
    (fun t ht ↦ ⟨ht.1, by linarith [ht.2, mul_pos ha_pos hσ]⟩)
  have hu₂_ne : u₂ ≠ 0 := outerIndicatorLp_ne_zero habs_lt
    (fun t ht ↦ ⟨by linarith [ht.1, mul_pos ha_pos hσ], ht.2⟩)
  have hu₁_T : ∀ H, ⟪u₁, T H⟫_ℂ = 0 :=
    inner_outerIndicatorLp_fourierCompOp_eq_zero hσ.le ha0 ha1.le b
      (Set.disjoint_left.mpr fun t ht hIoo ↦ by linarith [ht.2, hIoo.1])
  have hu₂_T : ∀ H, ⟪u₂, T H⟫_ℂ = 0 :=
    inner_outerIndicatorLp_fourierCompOp_eq_zero hσ.le ha0 ha1.le b
      (Set.disjoint_left.mpr fun t ht hIoo ↦ by linarith [ht.1, hIoo.2])
  have hu_orth : ⟪u₂, u₁⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_outerIndicatorLp (σ := σ) (|a| * σ) σ,
      coeFn_outerIndicatorLp (σ := σ) (-σ) (-|a| * σ)] with t ht₂ ht₁
    dsimp only [u₁, u₂, Pi.zero_apply]; rw [ht₂, ht₁]
    by_cases ht : t ∈ Icc (|a| * σ) σ
    · have hnot : t ∉ Icc (-σ) (-|a| * σ) := fun h ↦ by
        linarith [ht.1, h.2, mul_pos ha_pos hσ]
      rw [indicator_of_notMem hnot, inner_zero_right]
    · rw [indicator_of_notMem ht, inner_zero_left]
  by_cases hc₁ : ⟪u₁, F⟫_ℂ = 0
  · refine hu₁_ne (hF u₁ fun n ↦ ?_)
    cases n with
    | zero => simpa using hc₁
    | succ n =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hu₁_T ((T ^ n) F)
  · let G := star ⟪u₂, F⟫_ℂ • u₁ - star ⟪u₁, F⟫_ℂ • u₂
    have hG_ne : G ≠ 0 := fun hG0 ↦ by
      have h0 : ⟪u₂, G⟫_ℂ = 0 := by rw [hG0, inner_zero_right]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hu_orth, mul_zero, zero_sub,
        neg_eq_zero, mul_eq_zero] at h0
      rcases h0 with hstar | hu₂0
      · exact hc₁ (star_eq_zero.mp hstar)
      · exact hu₂_ne (inner_self_eq_zero.mp hu₂0)
    refine hG_ne (hF G fun n ↦ ?_)
    cases n with
    | zero =>
      simp only [G, pow_zero, one_apply_eq_self, inner_sub_left, inner_smul_left,
        ← Complex.star_def, star_star]
      ring
    | succ n =>
      change ⟪G, (T ^ (n + 1)) F⟫_ℂ = 0
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      dsimp only [G]
      rw [inner_sub_left, inner_smul_left, inner_smul_left, hu₁_T ((T ^ n) F),
        hu₂_T ((T ^ n) F), mul_zero, mul_zero, sub_zero]

/-- For $0 < |a| < 1$ and every $w \ne \frac{b}{1 - a}$, the reproducing kernel $k_w$ is a cyclic
vector for $C_\phi^\dagger$ on $B^2_\sigma$. -/
theorem isCyclicVector_adjoint_compOp_reproducingKernel_of_ne {σ : ℝ} (hσ : 0 < σ) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| < 1) (b : ℂ) {w : ℂ} (hw : w ≠ attractiveFixedPoint a b) :
    Dynamics.IsCyclicVector (compOp hσ.le ha0 ha1.le b).adjoint
      (PaleyWienerSpace.reproducingKernel hσ.le w) := by
  rw [Dynamics.isCyclicVector_iff_forall_inner_eq_zero]
  intro f hf
  have ha_ne1 : a ≠ 1 := fun h ↦ by subst h; norm_num at ha1
  let α := attractiveFixedPoint a b
  have hzero : ∀ n : ℕ, f ((affineSymbol a b)^[n] w) = 0 := fun n ↦ by
    have hn := hf n
    rwa [adjoint_compOp_pow_reproducingKernel,
      PaleyWienerSpace.inner_reproducingKernel_left] at hn
  have hne_α : ∀ n : ℕ, (affineSymbol a b)^[n] w ≠ α := fun n h_eq ↦ by
    have hdiff : (affineSymbol a b)^[n] w - α = (a : ℂ) ^ n * (w - α) := by
      rw [affineSymbol_iterate_of_ne_one ha_ne1]
      dsimp only [α]
      rw [attractiveFixedPoint_def]
      have hsub : 1 - (a : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ ha_ne1 (Complex.ofReal_injective h.symm)
      field_simp [hsub]; ring
    have hmul0 : (a : ℂ) ^ n * (w - α) = 0 := by rw [← hdiff, h_eq, sub_self]
    exact mul_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ha0)) (sub_ne_zero.mpr hw) hmul0
  have htend : Tendsto (fun n : ℕ ↦ (affineSymbol a b)^[n] w) atTop (𝓝[≠] α) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_affineSymbol_iterate_attractiveFixedPoint ha1 b w)
      (.of_forall fun n ↦ hne_α n)
  have hfreq : ∃ᶠ z in 𝓝[≠] α, f z = 0 :=
    htend.frequently (p := fun z ↦ f z = 0) (Frequently.of_forall hzero)
  have hana : AnalyticOnNhd ℂ f univ := f.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have heq0 := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ α) hfreq
  exact PaleyWienerSpace.ext fun z ↦ heq0 (mem_univ z)

/-- At the attractive fixed point $\alpha = \frac{b}{1 - a}$, the reproducing kernel $k_\alpha$ is
fixed by $C_\phi^\dagger$ and hence is **not** a cyclic vector for $C_\phi^\dagger$ on
$B^2_\sigma$ ($\sigma > 0$). -/
theorem not_isCyclicVector_adjoint_compOp_reproducingKernel_attractiveFixedPoint {σ : ℝ}
    (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| < 1) (b : ℂ) :
    ¬ Dynamics.IsCyclicVector (compOp hσ.le ha0 ha1.le b).adjoint
      (PaleyWienerSpace.reproducingKernel hσ.le (attractiveFixedPoint a b)) := by
  rw [Dynamics.isCyclicVector_iff_forall_inner_eq_zero]
  intro hcyc
  have ha_ne1 : a ≠ 1 := fun h ↦ by subst h; norm_num at ha1
  let k := PaleyWienerSpace.reproducingKernel hσ.le (attractiveFixedPoint a b)
  have hfix : ∀ n : ℕ, (((compOp hσ.le ha0 ha1.le b).adjoint) ^ n) k = k := fun n ↦ by
    dsimp only [k]
    rw [adjoint_compOp_pow_reproducingKernel,
      Function.iterate_fixed (affineSymbol_attractiveFixedPoint ha_ne1 b)]
  obtain ⟨u, v, hu, hv, huv⟩ := PaleyWienerSpace.exists_two_orthonormal_paleyWienerSpace hσ
  by_cases hku : ⟪k, u⟫_ℂ = 0
  · have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
    exact hu_ne (hcyc u fun n ↦ by rw [hfix n]; exact hku)
  · let g := ⟪k, v⟫_ℂ • u - ⟪k, u⟫_ℂ • v
    have hg_ne : g ≠ 0 := fun hg0 ↦ by
      have h0 : ⟪v, g⟫_ℂ = 0 := by rw [hg0, inner_zero_right]
      have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
      have hvv : ⟪v, v⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hvu, hvv, mul_zero, mul_one,
        zero_sub, neg_eq_zero] at h0
      exact hku h0
    refine hg_ne (hcyc g fun n ↦ ?_)
    rw [hfix n, inner_sub_right, inner_smul_right, inner_smul_right]
    ring

/-- Sharp characterization of cyclic reproducing kernels $k_w$ for $C_\phi^\dagger$ when
$0 < |a| < 1$ and $\sigma > 0$: $k_w$ is cyclic if and only if $w \ne \frac{b}{1 - a}$. -/
theorem isCyclicVector_adjoint_compOp_reproducingKernel_iff_of_abs_lt_one {σ : ℝ} (hσ : 0 < σ)
    {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| < 1) (b w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ.le ha0 ha1.le b).adjoint
      (PaleyWienerSpace.reproducingKernel hσ.le w) ↔ w ≠ attractiveFixedPoint a b := by
  refine ⟨fun h heq ↦ ?_, isCyclicVector_adjoint_compOp_reproducingKernel_of_ne hσ ha0 ha1 b⟩
  subst heq
  exact not_isCyclicVector_adjoint_compOp_reproducingKernel_attractiveFixedPoint hσ ha0 ha1 b h

/-- Concrete witness on $B^2_\pi$ ($\sigma = \pi$, $\phi(z) = \frac{1}{2} z$, $w = 0$) showing that
the reproducing kernel $k_0$ at the fixed point $\alpha = 0$ is fixed by $C_\phi^\dagger$ and hence
is not a cyclic vector for $C_\phi^\dagger$. -/
theorem not_isCyclicVector_adjoint_reproducingKernel_zero_half :
    ¬ Dynamics.IsCyclicVector
      (compOp Real.pi_pos.le (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num) 0).adjoint
      (PaleyWienerSpace.reproducingKernel Real.pi_pos.le 0) := by
  have hfp : attractiveFixedPoint (1 / 2) 0 = 0 := by simp [attractiveFixedPoint_def]
  simpa only [hfp] using
    not_isCyclicVector_adjoint_compOp_reproducingKernel_attractiveFixedPoint Real.pi_pos
      (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num) 0

/-- When $\sigma > 0$, $0 < |a| < 1$, and $b \in \mathbb{C}$, the adjoint $C_\phi^\dagger$ is
cyclic on $B^2_\sigma$. -/
theorem isCyclic_adjoint_compOp_of_abs_lt_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| < 1) (b : ℂ) :
    Dynamics.IsCyclic (compOp hσ.le ha0 ha1.le b).adjoint :=
  ⟨PaleyWienerSpace.reproducingKernel hσ.le (attractiveFixedPoint a b + 1),
    isCyclicVector_adjoint_compOp_reproducingKernel_of_ne hσ ha0 ha1 b (by simp)⟩

/-- When $\sigma > 0$, $0 < |a| < 1$, and $b \in \mathbb{C}$, the composition operator $C_\phi$ is
not complex symmetric on $B^2_\sigma$. -/
theorem not_isComplexSymmetric_compOp_of_abs_lt_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| < 1) (b : ℂ) :
    ¬ HilbertConjugation.IsComplexSymmetric (compOp hσ.le ha0 ha1.le b) := fun hsymm ↦
  not_isCyclic_compOp_of_abs_lt_one hσ ha0 ha1 b
    (hsymm.isCyclic_iff_adjoint.mpr (isCyclic_adjoint_compOp_of_abs_lt_one hσ ha0 ha1 b))

/-- For $\sigma > 0$, $a \in \mathbb{R}$ with $0 < |a| < 1$, and $b \in \mathbb{C}$, $C_\phi$ is
not cyclic, $C_\phi^\dagger$ is cyclic, and $C_\phi$ is not complex symmetric on $B^2_\sigma$. -/
theorem prop_case_abs_lt_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| < 1)
    (b : ℂ) :
    ¬ Dynamics.IsCyclic (compOp hσ.le ha0 ha1.le b) ∧
      Dynamics.IsCyclic (compOp hσ.le ha0 ha1.le b).adjoint ∧
      ¬ HilbertConjugation.IsComplexSymmetric (compOp hσ.le ha0 ha1.le b) :=
  ⟨not_isCyclic_compOp_of_abs_lt_one hσ ha0 ha1 b,
    isCyclic_adjoint_compOp_of_abs_lt_one hσ ha0 ha1 b,
    not_isComplexSymmetric_compOp_of_abs_lt_one hσ ha0 ha1 b⟩

/-! ### 3. Conjugation `J_a` and Isometric-Scale Symbols (`|a| = 1`) -/

private lemma star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private def paleyWienerConjFun {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : |a| = 1)
    (f : PaleyWienerSpace σ) : PaleyWienerSpace σ where
  toFun z := star (f (-(a : ℂ) * star z))
  differentiable' := by
    let h : ℂ → ℂ := fun w ↦ f (-(a : ℂ) * w)
    have hh : Differentiable ℂ h := f.differentiable.comp (differentiable_id.const_mul (-(a : ℂ)))
    intro z
    have hd := (hh.differentiableAt (x := star z)).hasDerivAt.conj_conj
    rw [Complex.star_def, Complex.conj_conj] at hd
    simpa only [Function.comp_def, ← Complex.star_def] using hd.differentiableAt
  hasExponentialTypeLE' := by
    have hcomp := f.hasExponentialTypeLE.comp_affine hσ (-(a : ℂ)) 0
    have hnorm : ‖-(a : ℂ)‖ * σ = σ := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, ha, one_mul]
    rw [hnorm] at hcomp
    simpa [add_zero] using hcomp.conj_comp_conj
  memLp' := by
    have ha0 : -a ≠ 0 := neg_ne_zero.mpr (abs_ne_zero.mp (ha.trans_ne one_ne_zero))
    have hcont : Continuous (fun x : ℝ ↦ star (f (-(a : ℂ) * star (x : ℂ)))) :=
      continuous_star.comp (f.continuous.comp ((continuous_const.mul continuous_star).comp
        Complex.continuous_ofReal))
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    refine (f.memLp.norm.integrable_sq.comp_mul_left' ha0).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_star, star_ofReal, Complex.ofReal_mul, Complex.ofReal_neg]

private lemma paleyWienerConjFun_involutive {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : |a| = 1) :
    Function.Involutive (paleyWienerConjFun hσ ha) := fun f ↦ by
  have ha_sq : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
  refine PaleyWienerSpace.ext fun z ↦ ?_
  change star (star (f (-(a : ℂ) * star (-(a : ℂ) * star z)))) = f z
  rw [star_mul', star_neg, star_ofReal, star_star, star_star]
  have harg : -(a : ℂ) * (-(a : ℂ) * z) = z := by
    calc -(a : ℂ) * (-(a : ℂ) * z) = ((a ^ 2 : ℝ) : ℂ) * z := by push_cast; ring
      _ = z := by rw [ha_sq, Complex.ofReal_one, one_mul]
  rw [harg]

private lemma norm_paleyWienerConjFun {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : |a| = 1)
    (f : PaleyWienerSpace σ) : ‖paleyWienerConjFun hσ ha f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [(paleyWienerConjFun hσ ha f).norm_sq_eq_integral, f.norm_sq_eq_integral]
  have hfun : (fun x : ℝ ↦ ‖paleyWienerConjFun hσ ha f x‖ ^ 2) =
      fun x : ℝ ↦ ‖f (((-a) * x : ℝ) : ℂ)‖ ^ 2 := by
    ext x
    change ‖star (f (-(a : ℂ) * star (x : ℂ)))‖ ^ 2 = ‖f (((-a) * x : ℝ) : ℂ)‖ ^ 2
    rw [norm_star, star_ofReal, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [hfun, Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖f y‖ ^ 2) (-a), abs_inv, abs_neg, ha,
    inv_one, one_smul]

/-- The Hilbert conjugation $(J_a f)(z) = \overline{f(-a \overline{z})}$ on `PaleyWienerSpace σ`
for $0 \le \sigma$ and $a \in \mathbb{R}$ with $|a| = 1$. -/
def paleyWienerConj {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : |a| = 1) :
    HilbertConjugation (PaleyWienerSpace σ) :=
  let lin : PaleyWienerSpace σ →ₗ⋆[ℂ] PaleyWienerSpace σ :=
    { toFun := paleyWienerConjFun hσ ha
      map_add' := fun _ _ ↦ PaleyWienerSpace.ext fun _ ↦ star_add _ _
      map_smul' := fun c _ ↦ PaleyWienerSpace.ext fun _ ↦ star_mul' c _ }
  have hinv : Function.Involutive lin := paleyWienerConjFun_involutive hσ ha
  { toLinearIsometryEquiv :=
      { LinearEquiv.ofInvolutive lin hinv with
        norm_map' := norm_paleyWienerConjFun hσ ha }
    involutive' := hinv }

@[simp, grind =]
theorem paleyWienerConj_apply {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : |a| = 1)
    (f : PaleyWienerSpace σ) (z : ℂ) :
    paleyWienerConj hσ ha f z = star (f (-(a : ℂ) * star z)) := by
  unfold paleyWienerConj paleyWienerConjFun; rfl

theorem paleyWienerConj_def {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha : |a| = 1)
    (f : PaleyWienerSpace σ) :
    ⇑(paleyWienerConj hσ ha f) = fun z : ℂ ↦ star (f (-(a : ℂ) * star z)) := by
  ext z; exact paleyWienerConj_apply hσ ha f z

/-- Explicit adjoint of $C_\phi$ for $|a| = 1$: when $\phi(z) = a z + b$ with $|a| = 1$, one has
$C_\phi^\dagger = C_\psi$ where $\psi(z) = a z - a \overline{b}$. -/
theorem adjoint_compOp_of_abs_eq_one {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (ha : |a| = 1) (b : ℂ) :
    (compOp hσ ha0 ha1 b).adjoint = compOp hσ ha0 ha1 (-(a : ℂ) * star b) := by
  have ha_sq : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
  ext f : 1
  apply (PaleyWienerSpace.paleyWienerFourier hσ).injective
  rw [paleyWienerFourier_adjoint_compOp, paleyWienerFourier_compOp_apply]
  apply Lp.ext
  let F := PaleyWienerSpace.paleyWienerFourier hσ f
  filter_upwards [coeFn_fourierCompOpAdjoint hσ ha0 ha1 b F,
    coeFn_fourierCompOp_of_abs_eq_one hσ ha0 ha1 ha (-(a : ℂ) * star b) F] with t ht_adj ht_psi
  rw [ht_adj, ht_psi]
  have hdiv : t / a = a * t := by
    rw [div_eq_iff ha0]
    calc t = a ^ 2 * t := by rw [ha_sq, one_mul]
      _ = a * t * a := by ring
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  rw [hdiv, Complex.star_def, ← Complex.exp_conj]
  congr 2
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def]
  field_simp [haC]

/-- For $0 \le \sigma$, $|a| = 1$, and $b \in \mathbb{C}$, $C_\phi$ is $J_a$-symmetric on
$B^2_\sigma$. -/
theorem isSymmetric_paleyWienerConj_compOp {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (ha : |a| = 1) (b : ℂ) :
    HilbertConjugation.IsSymmetric (paleyWienerConj hσ ha) (compOp hσ ha0 ha1 b) := by
  have ha_sq : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
  have haC_sq : (a : ℂ) ^ 2 = 1 := by exact_mod_cast ha_sq
  rw [HilbertConjugation.isSymmetric_iff_conj_eq_adjoint,
    adjoint_compOp_of_abs_eq_one hσ ha0 ha1 ha b]
  refine fun f ↦ PaleyWienerSpace.ext fun z ↦ ?_
  simp only [paleyWienerConj_apply, compOp_apply, affineSymbol_apply, star_star]
  congr 1
  simp only [star_add, star_mul', star_neg, star_ofReal, star_star]
  linear_combination (a : ℂ) * z * haC_sq

/-- For $0 \le \sigma$, $|a| = 1$, and $b \in \mathbb{C}$, $C_\phi$ is always complex symmetric on
$B^2_\sigma$. -/
theorem isComplexSymmetric_compOp_of_abs_eq_one {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (ha : |a| = 1) (b : ℂ) :
    HilbertConjugation.IsComplexSymmetric (compOp hσ ha0 ha1 b) :=
  ⟨paleyWienerConj hσ ha, isSymmetric_paleyWienerConj_compOp hσ ha0 ha1 ha b⟩

private lemma eq_of_exp_mul_ae_eq {σ : ℝ} (hσ : 0 < σ) {c₁ c₂ : ℂ}
    (hae : (fun t : ℝ ↦ Complex.exp (c₁ * (t : ℂ))) =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ Complex.exp (c₂ * (t : ℂ))) : c₁ = c₂ := by
  have heq_Ioo : ∀ t ∈ Ioo (-σ) σ, Complex.exp (c₁ * (t : ℂ)) = Complex.exp (c₂ * (t : ℂ)) := by
    intro t₀ ht₀; by_contra hne
    let U : Set ℝ := Ioo (-σ) σ ∩ {t : ℝ | Complex.exp (c₁ * (t : ℂ)) ≠ Complex.exp (c₂ * (t : ℂ))}
    have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
    have hpos : 0 < volume U := hU_open.measure_pos volume ⟨t₀, ht₀, hne⟩
    have hzero : volume U = 0 := by
      have hae_vol := (ae_restrict_iff' measurableSet_Icc).mp hae
      refine measure_mono_null (fun t ⟨ht_Ioo, ht_ne⟩ ↦ ?_) (ae_iff.mp hae_vol)
      exact fun h_eq ↦ ht_ne (h_eq (Ioo_subset_Icc_self ht_Ioo))
    exact hpos.ne' hzero
  have hev : (fun t : ℝ ↦ Complex.exp (c₁ * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Complex.exp (c₂ * (t : ℂ)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hσ) heq_Ioo
  have hderiv : ∀ c : ℂ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) c 0 := fun c ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
    simpa using hlin.cexp
  exact ((hderiv c₁).congr_of_eventuallyEq hev.symm).unique (hderiv c₂)

/-- For $\sigma > 0$, the reproducing-kernel map $w \mapsto k_w$ on `PaleyWienerSpace σ` is
injective. -/
theorem reproducingKernel_injective {σ : ℝ} (hσ : 0 < σ) :
    Function.Injective (PaleyWienerSpace.reproducingKernel hσ.le) := fun w₁ w₂ hk ↦ by
  have hF := congr_arg (PaleyWienerSpace.paleyWienerFourier hσ.le) hk
  have hae : (fun t : ℝ ↦ Complex.exp ((-Complex.I * star w₁) * (t : ℂ)))
      =ᵐ[volume.restrict (Icc (-σ) σ)]
      fun t : ℝ ↦ Complex.exp ((-Complex.I * star w₂) * (t : ℂ)) := by
    have hc : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
    filter_upwards [PaleyWienerSpace.coeFn_paleyWienerFourier_reproducingKernel hσ.le w₁,
      PaleyWienerSpace.coeFn_paleyWienerFourier_reproducingKernel hσ.le w₂] with t ht₁ ht₂
    have heq_t := congr_arg (fun G : Lp ℂ 2 _ ↦ G t) hF
    rw [ht₁, ht₂] at heq_t
    exact mul_left_cancel₀ hc heq_t
  exact star_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    (eq_of_exp_mul_ae_eq hσ hae))

/-- For $\sigma > 0$, two composition operators $C_{\phi_1}$ and $C_{\phi_2}$ on
`PaleyWienerSpace σ` are equal if and only if their affine symbols coincide. -/
theorem compOp_eq_compOp_iff {σ : ℝ} (hσ : 0 < σ) {a₁ : ℝ} (ha₁0 : a₁ ≠ 0) (ha₁1 : |a₁| ≤ 1)
    {b₁ : ℂ} {a₂ : ℝ} (ha₂0 : a₂ ≠ 0) (ha₂1 : |a₂| ≤ 1) {b₂ : ℂ} :
    compOp hσ.le ha₁0 ha₁1 b₁ = compOp hσ.le ha₂0 ha₂1 b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩
  have hadj := congr_arg ContinuousLinearMap.adjoint h
  have hsym : ∀ w : ℂ, affineSymbol a₁ b₁ w = affineSymbol a₂ b₂ w := fun w ↦ by
    have hw := congr_arg (fun T : PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ ↦
      T (PaleyWienerSpace.reproducingKernel hσ.le w)) hadj
    rw [adjoint_compOp_reproducingKernel, adjoint_compOp_reproducingKernel] at hw
    exact reproducingKernel_injective hσ hw
  have hb : b₁ = b₂ := by simpa [affineSymbol_apply] using hsym 0
  refine ⟨Complex.ofReal_injective ?_, hb⟩
  have h1 := hsym 1; simp only [affineSymbol_apply, mul_one, hb] at h1
  exact add_right_cancel h1

/-- For $\sigma > 0$, $|a| = 1$, and $b \in \mathbb{C}$, $C_\phi$ is normal on $B^2_\sigma$ if and
only if $a = 1$, or $a = -1$ and $\mathrm{Im}(b) = 0$. -/
theorem isStarNormal_compOp_iff_of_abs_eq_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (ha : |a| = 1) (b : ℂ) :
    IsStarNormal (compOp hσ.le ha0 ha1 b) ↔ a = 1 ∨ (a = -1 ∧ b.im = 0) := by
  rw [isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint,
    adjoint_compOp_of_abs_eq_one hσ.le ha0 ha1 ha b, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, compOp_comp, compOp_comp, compOp_eq_compOp_iff hσ]
  rcases abs_eq zero_le_one |>.mp ha with rfl | rfl
  · simp [add_comm]
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, neg_mul, true_and,
      (by norm_num : (-1 : ℝ) ≠ 1), false_or]
    refine ⟨fun h ↦ ?_, fun hbim ↦ ?_⟩
    · have h2 : star b = b := by linear_combination -h / 2
      exact Complex.conj_eq_iff_im.mp h2
    · have hconj : star b = b := Complex.conj_eq_iff_im.mpr hbim
      rw [hconj]

/-- For $\sigma > 0$, $|a| = 1$, and $b \in \mathbb{C}$, $C_\phi$ is self-adjoint on $B^2_\sigma$
if and only if $a = 1$ and $\mathrm{Re}(b) = 0$, or $a = -1$ and $\mathrm{Im}(b) = 0$. -/
theorem isSelfAdjoint_compOp_iff_of_abs_eq_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (ha : |a| = 1) (b : ℂ) :
    IsSelfAdjoint (compOp hσ.le ha0 ha1 b) ↔ (a = 1 ∧ b.re = 0) ∨ (a = -1 ∧ b.im = 0) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_compOp_of_abs_eq_one hσ.le ha0 ha1 ha b,
    eq_comm, compOp_eq_compOp_iff hσ]
  rcases abs_eq zero_le_one |>.mp ha with rfl | rfl
  · simp only [Complex.ofReal_one, neg_one_mul, true_and, (by norm_num : (1 : ℝ) ≠ -1),
      false_and, or_false, Complex.star_def, Complex.ext_iff, Complex.neg_re, Complex.conj_re,
      Complex.neg_im, Complex.conj_im]
    exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by ring⟩⟩
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul, true_and,
      (by norm_num : (-1 : ℝ) ≠ 1), false_and, false_or]
    exact ⟨fun h ↦ Complex.conj_eq_iff_im.mp h.symm, fun h ↦ (Complex.conj_eq_iff_im.mpr h).symm⟩

/-- Equivalent self-adjointness characterization for $\sigma > 0$ and $|a| = 1$ written in terms of
$b \in i\mathbb{R}$ and $b \in \mathbb{R}$. -/
theorem isSelfAdjoint_compOp_iff_mem_imag_of_abs_eq_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (ha : |a| = 1) (b : ℂ) :
    IsSelfAdjoint (compOp hσ.le ha0 ha1 b) ↔
      (a = 1 ∧ ∃ r : ℝ, b = Complex.I * (r : ℂ)) ∨ (a = -1 ∧ ∃ r : ℝ, b = (r : ℂ)) := by
  rw [isSelfAdjoint_compOp_iff_of_abs_eq_one hσ ha0 ha1 ha b]
  have himag : b.re = 0 ↔ ∃ r : ℝ, b = Complex.I * (r : ℂ) :=
    ⟨fun hre ↦ ⟨b.im, Complex.ext (by simp [hre]) (by simp)⟩, fun ⟨r, hr⟩ ↦ by subst hr; simp⟩
  have hreal : b.im = 0 ↔ ∃ r : ℝ, b = (r : ℂ) :=
    ⟨fun him ↦ ⟨b.re, Complex.ext rfl (by simp [him])⟩, fun ⟨r, hr⟩ ↦ by subst hr; simp⟩
  rw [himag, hreal]

/-- For $\sigma > 0$, $|a| = 1$, and $b \in \mathbb{C}$, $C_\phi$ is unitary on $B^2_\sigma$ if and
only if $\mathrm{Im}(b) = 0$. -/
theorem compOp_mem_unitary_iff_of_abs_eq_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (ha : |a| = 1) (b : ℂ) :
    compOp hσ.le ha0 ha1 b ∈ unitary (PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ) ↔ b.im = 0 := by
  have ha_sq : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint,
    adjoint_compOp_of_abs_eq_one hσ.le ha0 ha1 ha b, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, compOp_comp, compOp_comp,
    show (1 : PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ) =
      ContinuousLinearMap.id ℂ (PaleyWienerSpace σ) from rfl,
    ← compOp_one_zero hσ.le, compOp_eq_compOp_iff hσ, compOp_eq_compOp_iff hσ]
  have hmul : a * a = 1 := by simpa [sq] using ha_sq
  simp only [hmul, true_and]
  refine ⟨fun ⟨_, h2⟩ ↦ ?_, fun hbim ↦ ?_⟩
  · have hsub : (a : ℂ) * b + -(a : ℂ) * star b = (a : ℂ) * (b - star b) := by ring
    rw [hsub, mul_eq_zero] at h2
    exact Complex.conj_eq_iff_im.mp
      (sub_eq_zero.mp (h2.resolve_left (Complex.ofReal_ne_zero.mpr ha0))).symm
  · have hconj : star b = b := Complex.conj_eq_iff_im.mpr hbim
    rw [hconj]
    refine ⟨?_, by ring⟩
    calc (a : ℂ) * (-(a : ℂ) * b) + b = -(((a ^ 2 : ℝ) : ℂ) * b) + b := by push_cast; ring
      _ = 0 := by rw [ha_sq, Complex.ofReal_one, one_mul, neg_add_cancel]

/-- Bundled symmetry and spectral-class characterization for $a \in \{1, -1\}$, $\sigma > 0$, and
$b \in \mathbb{C}$, combining complex symmetry, normality, self-adjointness, unitarity, and
$J_a$-symmetry on $B^2_\sigma$. -/
theorem prop_normal_of_eq_one_or_neg_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (b : ℂ) :
    let ha_abs : |a| = 1 := abs_eq zero_le_one |>.mpr ha
    let ha0 : a ≠ 0 := abs_ne_zero.mp (ha_abs.trans_ne one_ne_zero)
    let C := compOp hσ.le ha0 ha_abs.le b
    HilbertConjugation.IsComplexSymmetric C ∧
      (IsStarNormal C ↔ a = 1 ∨ (a = -1 ∧ b.im = 0)) ∧
      (IsSelfAdjoint C ↔ (a = 1 ∧ b.re = 0) ∨ (a = -1 ∧ b.im = 0)) ∧
      (C ∈ unitary (PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ) ↔ b.im = 0) ∧
      HilbertConjugation.IsSymmetric (paleyWienerConj hσ.le ha_abs) C := by
  have ha_abs : |a| = 1 := abs_eq zero_le_one |>.mpr ha
  have ha0 : a ≠ 0 := abs_ne_zero.mp (ha_abs.trans_ne one_ne_zero)
  exact ⟨isComplexSymmetric_compOp_of_abs_eq_one hσ.le ha0 ha_abs.le ha_abs b,
    isStarNormal_compOp_iff_of_abs_eq_one hσ ha0 ha_abs.le ha_abs b,
    isSelfAdjoint_compOp_iff_of_abs_eq_one hσ ha0 ha_abs.le ha_abs b,
    compOp_mem_unitary_iff_of_abs_eq_one hσ ha0 ha_abs.le ha_abs b,
    isSymmetric_paleyWienerConj_compOp hσ.le ha0 ha_abs.le ha_abs b⟩

/-! ### 4. Global Characterizations Across All `0 < |a| ≤ 1` and Non-Normal Witness -/

private lemma not_isStarNormal_compOp_of_abs_lt_one {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| < 1) (b : ℂ) :
    ¬ IsStarNormal (compOp hσ.le ha0 ha1.le b) := by
  intro hnorm
  let Φ := (PaleyWienerSpace.paleyWienerFourier hσ.le).conjStarAlgEquiv
  have hnorm_F : IsStarNormal (fourierCompOp hσ.le ha0 ha1.le b) := by
    rw [← conjStarAlgEquiv_compOp hσ.le ha0 ha1.le b, isStarNormal_iff, Commute, SemiconjBy,
      ← map_star, ← map_mul, ← map_mul]
    exact congr_arg Φ hnorm.star_comm_self.eq
  let T := fourierCompOp hσ.le ha0 ha1.le b
  let u₁ := outerIndicatorLp (σ := σ) (-σ) (-|a| * σ)
  have ha_pos : 0 < |a| := abs_pos.mpr ha0
  have habs_lt : |a| * σ < σ := (mul_lt_mul_of_pos_right ha1 hσ).trans_eq (one_mul σ)
  have hu₁_ne : u₁ ≠ 0 := outerIndicatorLp_ne_zero (by linarith)
    (fun t ht ↦ ⟨ht.1, by linarith [ht.2, mul_pos ha_pos hσ]⟩)
  have hadj_zero : T.adjoint u₁ = 0 := ext_inner_right ℂ fun H ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact inner_outerIndicatorLp_fourierCompOp_eq_zero hσ.le ha0 ha1.le b
      (Set.disjoint_left.mpr fun t ht hIoo ↦ by linarith [ht.2, hIoo.1]) H
  have hnorm_eq := (ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hnorm_F) u₁
  rw [hadj_zero, norm_zero, norm_eq_zero] at hnorm_eq
  exact hu₁_ne (fourierCompOp_injective hσ.le ha0 ha1.le b (hnorm_eq.trans (map_zero T).symm))

/-- For $\sigma > 0$, $a \in \mathbb{R}$ with $0 < |a| \le 1$, and $b \in \mathbb{C}$, $C_\phi$ is
complex symmetric on $B^2_\sigma$ if and only if $a = 1$ or $a = -1$. -/
theorem isComplexSymmetric_compOp_iff {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    HilbertConjugation.IsComplexSymmetric (compOp hσ.le ha0 ha1 b) ↔ a = 1 ∨ a = -1 := by
  rcases lt_or_eq_of_le ha1 with ha_lt | ha_eq
  · refine ⟨fun h ↦ (not_isComplexSymmetric_compOp_of_abs_lt_one hσ ha0 ha_lt b h).elim, ?_⟩
    rintro (rfl | rfl) <;> norm_num at ha_lt
  · exact ⟨fun _ ↦ abs_eq zero_le_one |>.mp ha_eq,
      fun _ ↦ isComplexSymmetric_compOp_of_abs_eq_one hσ.le ha0 ha1 ha_eq b⟩

/-- For $\sigma > 0$, $a \in \mathbb{R}$ with $0 < |a| \le 1$, and $b \in \mathbb{C}$, $C_\phi$ is
normal on $B^2_\sigma$ if and only if $a = 1$, or $a = -1$ and $\mathrm{Im}(b) = 0$. -/
theorem isStarNormal_compOp_iff {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    IsStarNormal (compOp hσ.le ha0 ha1 b) ↔ a = 1 ∨ (a = -1 ∧ b.im = 0) := by
  rcases lt_or_eq_of_le ha1 with ha_lt | ha_eq
  · refine ⟨fun h ↦ (not_isStarNormal_compOp_of_abs_lt_one hσ ha0 ha_lt b h).elim, ?_⟩
    rintro (rfl | ⟨rfl, _⟩) <;> norm_num at ha_lt
  · exact isStarNormal_compOp_iff_of_abs_eq_one hσ ha0 ha1 ha_eq b

/-- For $\sigma > 0$, $a \in \mathbb{R}$ with $0 < |a| \le 1$, and $b \in \mathbb{C}$, $C_\phi$ is
self-adjoint on $B^2_\sigma$ if and only if $a = 1$ and $\mathrm{Re}(b) = 0$, or $a = -1$ and
$\mathrm{Im}(b) = 0$. -/
theorem isSelfAdjoint_compOp_iff {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    IsSelfAdjoint (compOp hσ.le ha0 ha1 b) ↔ (a = 1 ∧ b.re = 0) ∨ (a = -1 ∧ b.im = 0) := by
  rcases lt_or_eq_of_le ha1 with ha_lt | ha_eq
  · refine ⟨fun hsa ↦ (not_isStarNormal_compOp_of_abs_lt_one hσ ha0 ha_lt b hsa.isStarNormal).elim,
      ?_⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> norm_num at ha_lt
  · exact isSelfAdjoint_compOp_iff_of_abs_eq_one hσ ha0 ha1 ha_eq b

/-- Equivalent global self-adjointness characterization written with $b \in i\mathbb{R}$ and
$b \in \mathbb{R}$. -/
theorem isSelfAdjoint_compOp_iff_mem_imag {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) :
    IsSelfAdjoint (compOp hσ.le ha0 ha1 b) ↔
      (a = 1 ∧ ∃ r : ℝ, b = Complex.I * (r : ℂ)) ∨ (a = -1 ∧ ∃ r : ℝ, b = (r : ℂ)) := by
  rcases lt_or_eq_of_le ha1 with ha_lt | ha_eq
  · refine ⟨fun hsa ↦ (not_isStarNormal_compOp_of_abs_lt_one hσ ha0 ha_lt b hsa.isStarNormal).elim,
      ?_⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> norm_num at ha_lt
  · exact isSelfAdjoint_compOp_iff_mem_imag_of_abs_eq_one hσ ha0 ha1 ha_eq b

/-- For $\sigma > 0$, $a \in \mathbb{R}$ with $0 < |a| \le 1$, and $b \in \mathbb{C}$, $C_\phi$ is
unitary on $B^2_\sigma$ if and only if ($a = 1$ or $a = -1$) and $\mathrm{Im}(b) = 0$. -/
theorem compOp_mem_unitary_iff {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    compOp hσ.le ha0 ha1 b ∈ unitary (PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ) ↔
      (a = 1 ∨ a = -1) ∧ b.im = 0 := by
  rcases lt_or_eq_of_le ha1 with ha_lt | ha_eq
  · refine ⟨fun hu ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hu
      exact (not_isStarNormal_compOp_of_abs_lt_one hσ ha0 ha_lt b
        ⟨by rw [Commute, SemiconjBy, h1, h2]⟩).elim
    · rintro ⟨rfl | rfl, _⟩ <;> norm_num at ha_lt
  · rw [compOp_mem_unitary_iff_of_abs_eq_one hσ ha0 ha1 ha_eq b]
    exact ⟨fun hb ↦ ⟨abs_eq zero_le_one |>.mp ha_eq, hb⟩, fun h ↦ h.2⟩

/-- Explicit witness ($\phi(z) = -z + i$) of a bounded composition operator on $B^2_\sigma$
($\sigma > 0$) that is complex symmetric ($J_{-1}$-symmetric and involutive) yet not normal. -/
theorem isComplexSymmetric_and_not_isStarNormal_compOp_neg_one_I {σ : ℝ} (hσ : 0 < σ) :
    HilbertConjugation.IsComplexSymmetric
      (compOp hσ.le (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) Complex.I) ∧
    ¬ IsStarNormal (compOp hσ.le (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) Complex.I) := by
  rw [isComplexSymmetric_compOp_iff hσ, isStarNormal_compOp_iff hσ]
  exact ⟨Or.inr rfl, by norm_num [Complex.I_im]⟩

/-- Existence of a non-normal complex-symmetric bounded composition operator on every
Paley–Wiener space $B^2_\sigma$ ($\sigma > 0$). -/
theorem exists_isComplexSymmetric_not_isStarNormal_compOp {σ : ℝ} (hσ : 0 < σ) :
    ∃ (a : ℝ) (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ),
      HilbertConjugation.IsComplexSymmetric (compOp hσ.le ha0 ha1 b) ∧
        ¬ IsStarNormal (compOp hσ.le ha0 ha1 b) :=
  ⟨-1, by norm_num, by norm_num, Complex.I,
    isComplexSymmetric_and_not_isStarNormal_compOp_neg_one_I hσ⟩

end Papers.arxiv_2411_01339
