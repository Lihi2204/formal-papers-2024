module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C Bronski, Vera Mikyoung Hur, Sarah E
   Simpson, "Bounds on unstable spectrum for dispersive Hamiltonian PDEs", arXiv:2410.19113 (v1),
   https://arxiv.org/abs/2410.19113. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2410_19113.QuasiperiodicOperator
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Compact Resolvent Perturbation, Closedness, and Full Hamiltonian Quartet Symmetry

This module develops the compact diagonal resolvent theory, Birman–Schwinger Fredholm perturbation,
closedness, pure-point discrete spectrum, joint norm continuity of `(τ, z) ↦ R(z, A_τ)`, and full
Hamiltonian quartet eigenvalue symmetry (`-z`, `conj z`, `-conj z`) for the linearized quasiperiodic
dispersive operators of Bronski, Hur, and Simpson (`arXiv:2410.19113v1`), proved in Lean with
standard axioms.

## Main declarations

* `HasCompactDispersion`, `hasCompactDispersion_of_superlinear`, `hasCompactDispersion_bbm`,
  `exists_real_pos_notMem_iUnion_generalGershgorinDisk`: dispersive relative-compactness criterion,
  verification for superlinear dispersion and BBM, and real spectral gaps outside Gershgorin disks.
* `diagResolventCLM`, `diagDerivResolventCLM`, `birmanSchwingerCLM`,
  `isUnit_one_sub_birmanSchwingerCLM`, `mem_resolventSet_generalDispersiveHomotopy`,
  `resolvent_generalDispersiveHomotopy_eq`, `isCompactOperator_resolvent_generalDispersiveHomotopy`,
  `isClosed_generalDispersiveHomotopy`,
  `mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue`,
  `continuousOn_resolvent_generalDispersiveHomotopy`: compact diagonal resolvents, Fredholm
  alternative outside the Gershgorin disks, closedness, discrete pure-point spectrum, and joint norm
  continuity of `(τ, z) ↦ R(z, A_τ)`.
* `hasModalEigenvalue_neg_conj_iff`, `hasModalEigenvalue_quartet_zero_floquet`,
  `hasModalEigenvalue_quartet_half_floquet`, `quartet_of_exists_floquet_hasModalEigenvalue`,
  `quartet_of_exists_floquet_dispersiveHamiltonianOp`, `quartet_of_exists_floquet_bbmOperator`:
  Hamiltonian `-conj z` reflection symmetry and full quartet closure (`-z`, `conj z`, `-conj z`) at
  `μ = 0`, at `μ = 1 / 2`, and across the Floquet union `μ ∈ (-1 / 2, 1 / 2]`.

## Source correspondence

* `main.tex`, Section 1 (lines 80–112):
  `hasModalEigenvalue_neg_conj_iff`, `hasModalEigenvalue_quartet_zero_floquet`,
  `hasModalEigenvalue_quartet_half_floquet`, `quartet_of_exists_floquet_hasModalEigenvalue`.
* `main.tex`, Section 2, Theorem 2.1 & eq. (2.8) (lines 153–193):
  `HasCompactDispersion`, `hasCompactDispersion_of_superlinear`,
  `mem_resolventSet_generalDispersiveHomotopy`, `resolvent_generalDispersiveHomotopy_eq`,
  `mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue`,
  `continuousOn_resolvent_generalDispersiveHomotopy`.
* `main.tex`, Section 3.3 (lines 560–578):
  `hasCompactDispersion_bbm`, `hasModalEigenvalue_bbmOperator_neg_conj_iff`,
  `quartet_of_exists_floquet_bbmOperator`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace InnerProduct

namespace Papers.arxiv_2410_19113

/-! ## Section 1: Dispersive Relative Compactness and Real Spectral Gaps -/

section CompactDispersionCriteria

/-- Relative compactness / dispersive coercivity condition on `(γ, β)` at period `T` and Floquet
exponent `μ`: `|γ(ξ_k)| → +∞` and `|β(ξ_k)| / (1 + |γ(ξ_k)|) → 0` as `|k| → ∞`. -/
def HasCompactDispersion (γ β : ℝ → ℝ) (T μ : ℝ) : Prop :=
  Tendsto (fun k : ℤ ↦ |γ (floquetWaveNumber T μ k)|) cofinite atTop ∧
    Tendsto (fun k : ℤ ↦ |β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|))
      cofinite (𝓝 0)

/-- Unfolding characterization of `HasCompactDispersion`. -/
theorem hasCompactDispersion_iff (γ β : ℝ → ℝ) (T μ : ℝ) :
    HasCompactDispersion γ β T μ ↔
      Tendsto (fun k : ℤ ↦ |γ (floquetWaveNumber T μ k)|) cofinite atTop ∧
        Tendsto (fun k : ℤ ↦ |β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|))
          cofinite (𝓝 0) := by rfl

/-- **Superlinear dispersion implies `HasCompactDispersion`.** -/
theorem hasCompactDispersion_of_superlinear {ω : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (c μ : ℝ)
    (hω : Tendsto (fun ξ : ℝ ↦ |ω ξ| / |ξ|) (cocompact ℝ) atTop) :
    HasCompactDispersion (fun ξ ↦ ω ξ + c * ξ) id T μ := by
  have hξ_inf := tendsto_abs_floquetWaveNumber_cofinite hT μ
  have hξ_cocompact : Tendsto (floquetWaveNumber T μ) cofinite (cocompact ℝ) :=
    Metric.cobounded_eq_cocompact (α := ℝ) ▸
      tendsto_norm_atTop_iff_cobounded.mp (by simpa only [Real.norm_eq_abs] using hξ_inf)
  have hrat_top := hω.comp hξ_cocompact
  have hγ_rat_top : Tendsto
      (fun k : ℤ ↦ |ω (floquetWaveNumber T μ k) + c * floquetWaveNumber T μ k| /
        |floquetWaveNumber T μ k|) cofinite atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hrat_top.eventually_ge_atTop (max 0 M + |c| + 1),
      hξ_inf.eventually_ge_atTop 1] with k hrat hk1
    have hk_pos : 0 < |floquetWaveNumber T μ k| := by linarith
    have htri : |ω (floquetWaveNumber T μ k)| - |c| * |floquetWaveNumber T μ k| ≤
        |ω (floquetWaveNumber T μ k) + c * floquetWaveNumber T μ k| := by
      simpa [abs_mul] using abs_sub_abs_le_abs_sub (ω (floquetWaveNumber T μ k))
        (-(c * floquetWaveNumber T μ k))
    change (max 0 M + |c| + 1) ≤ |ω (floquetWaveNumber T μ k)| / |floquetWaveNumber T μ k| at hrat
    rw [le_div_iff₀ hk_pos] at hrat ⊢
    nlinarith [le_max_right 0 M, le_max_left 0 M]
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hγ_rat_top.eventually_ge_atTop (max 1 M),
      hξ_inf.eventually_ge_atTop 1] with k hrat hk1
    rw [le_div_iff₀ (by linarith : 0 < |floquetWaveNumber T μ k|)] at hrat
    nlinarith [le_max_right 1 M, le_max_left 1 M]
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hγ_rat_top.eventually_gt_atTop (ε⁻¹ + 1),
      hξ_inf.eventually_gt_atTop 0] with k hrat hk0
    dsimp only [id_eq]
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    rw [lt_div_iff₀ hk0] at hrat
    rw [div_lt_iff₀ (by positivity)]
    have hinv : (ε⁻¹ + 1) * |floquetWaveNumber T μ k| * ε =
        |floquetWaveNumber T μ k| + ε * |floquetWaveNumber T μ k| := by field_simp [hε.ne']
    nlinarith [mul_lt_mul_of_pos_right hrat hε]

/-- **BBM dispersion satisfies `HasCompactDispersion`** whenever `c ≠ 0` and `T > 0`. -/
theorem hasCompactDispersion_bbm {c T : ℝ} (hc : c ≠ 0) (hT : 0 < T) (μ : ℝ) :
    HasCompactDispersion (fun ξ ↦ c * ξ) (fun ξ ↦ ξ / (1 + ξ ^ 2)) T μ := by
  have hξ_inf := tendsto_abs_floquetWaveNumber_cofinite hT μ
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hξ_inf.eventually_ge_atTop (M / |c|)] with k hk
    rw [abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hk hc_pos.le
    rwa [mul_div_cancel₀ M hc_pos.ne'] at hmul
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hξ_inf.eventually_gt_atTop (max 1 ε⁻¹)] with k hk
    rw [dist_zero_right]
    set ξ := floquetWaveNumber T μ k
    have hξ1 : 1 < |ξ| := lt_of_le_of_lt (le_max_left 1 ε⁻¹) hk
    have hξ_inv : ε⁻¹ < |ξ| := lt_of_le_of_lt (le_max_right 1 ε⁻¹) hk
    rw [Real.norm_of_nonneg (by positivity), abs_div, abs_of_pos (by positivity : 0 < 1 + ξ ^ 2)]
    have hle1 : |ξ| / (1 + ξ ^ 2) / (1 + |c * ξ|) ≤ |ξ| / (1 + ξ ^ 2) :=
      div_le_self (by positivity) (by linarith [abs_nonneg (c * ξ)])
    have hle2 : |ξ| / (1 + ξ ^ 2) ≤ |ξ|⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < |ξ|)]
      nlinarith [sq_abs ξ]
    linarith [inv_lt_of_inv_lt₀ hε hξ_inv]

/-- Existence of arbitrarily large positive real points `σ > 0` such that both `σ` and `-σ` lie
strictly outside all unified Gershgorin disks under `HasCompactDispersion γ β T μ`. -/
theorem exists_real_pos_notMem_iUnion_generalGershgorinDisk
    {T : ℝ} {γ β : ℝ → ℝ} {μ : ℝ} (hdisp : HasCompactDispersion γ β T μ) (qNorm R : ℝ) :
    ∃ σ : ℝ, max 0 R < σ ∧
      (σ : ℂ) ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ qNorm k ∧
      (-(σ : ℂ)) ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ qNorm k := by
  let q := max 1 |qNorm|
  have hq_pos : 0 < q := by positivity
  have hev := hdisp.2.eventually (Metric.ball_mem_nhds 0 (show 0 < (2 * q)⁻¹ by positivity))
  rw [eventually_cofinite] at hev
  have hfin : {k : ℤ | (2 * q)⁻¹ ≤
      |β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|)}.Finite :=
    hev.subset fun k hk ↦ by
      change ¬ dist _ 0 < (2 * q)⁻¹
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity), not_lt]; exact hk
  classical
  let σ : ℝ := max 0 R + 2 * q + ∑ k ∈ hfin.toFinset, (|β (floquetWaveNumber T μ k)| * q + 1)
  have hsum_nn : 0 ≤ ∑ k ∈ hfin.toFinset, (|β (floquetWaveNumber T μ k)| * q + 1) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hσ_gt : max 0 R < σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_left 0 R) hσ_gt
  have hnotMem : (σ : ℂ) ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ qNorm k := by
    rw [Set.mem_iUnion]; push Not; intro k; rw [mem_generalGershgorinDisk_iff, not_le]
    have hre : σ ≤ ‖(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)‖ := by
      simpa [abs_of_pos hσ_pos] using
        Complex.abs_re_le_norm ((σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))
    have him : |γ (floquetWaveNumber T μ k)| ≤
        ‖(σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) - Complex.I * (γ (floquetWaveNumber T μ k) : ℂ))
    have hq_le : |β (floquetWaveNumber T μ k)| * qNorm ≤ |β (floquetWaveNumber T μ k)| * q :=
      mul_le_mul_of_nonneg_left ((le_abs_self qNorm).trans (le_max_right 1 |qNorm|)) (abs_nonneg _)
    by_cases hk : (2 * q)⁻¹ ≤ |β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|)
    · have hle := Finset.single_le_sum (fun i _ ↦ by positivity :
        ∀ i ∈ hfin.toFinset, 0 ≤ |β (floquetWaveNumber T μ i)| * q + 1) (hfin.mem_toFinset.mpr hk)
      have hσ_ge : |β (floquetWaveNumber T μ k)| * q + 1 ≤ σ := by
        dsimp [σ]; linarith [le_max_left 0 R]
      linarith
    · push Not at hk; rw [div_lt_iff₀ (by positivity)] at hk
      have hmul := mul_lt_mul_of_pos_right hk hq_pos
      have hsimp : (2 * q)⁻¹ * (1 + |γ (floquetWaveNumber T μ k)|) * q =
          (1 + |γ (floquetWaveNumber T μ k)|) / 2 := by field_simp [hq_pos.ne']
      rw [hsimp] at hmul
      have hσ_ge : 2 ≤ σ := by dsimp [σ, q]; linarith [le_max_left 0 R, le_max_left 1 |qNorm|]
      linarith
  have hneg : (-(σ : ℂ)) ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ qNorm k := fun hmem ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    have hk' := (neg_conj_mem_generalGershgorinDisk_iff γ β T μ qNorm k (-(σ : ℂ))).mpr hk
    simp only [map_neg, Complex.conj_ofReal, neg_neg] at hk'
    exact hnotMem (Set.mem_iUnion.mpr ⟨k, hk'⟩)
  exact ⟨σ, hσ_gt, hnotMem, hneg⟩

end CompactDispersionCriteria

/-! ## Section 2: Compact Diagonal Resolvents and Birman–Schwinger Perturbation -/

section BoundedDiagHelpers

variable {T : ℝ} [Fact (0 < T)]

private theorem exists_nonneg_forall_norm_le_of_tendsto_cofinite {m : ℤ → ℂ}
    (hlim : Tendsto m cofinite (𝓝 0)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖m k‖ ≤ C := by
  have hev := (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds zero_lt_one)
  rw [eventually_cofinite] at hev
  have hfin : {k : ℤ | 1 ≤ ‖m k‖}.Finite := hev.subset fun _ hk ↦ not_lt.mpr hk
  classical
  refine ⟨1 + ∑ k ∈ hfin.toFinset, ‖m k‖,
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), fun k ↦ ?_⟩
  by_cases hk : 1 ≤ ‖m k‖
  · linarith [Finset.single_le_sum (fun i _ ↦ norm_nonneg (m i)) (hfin.mem_toFinset.mpr hk)]
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ hfin.toFinset) ↦ norm_nonneg (m i)]

private theorem fourierDiag_memℓp {m : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k : ℤ, ‖m k‖ ≤ C) (u : CircleL2 T) : Memℓp (fun k ↦ m k * fourierCoeff u k) 2 := by
  have hu : Memℓp (fourierBasis.repr u) 2 := lp.memℓp _
  refine (hu.const_smul C).mono' fun k ↦ ?_
  simp only [Pi.smul_apply, fourierBasis_repr, norm_mul, norm_smul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)

private def fourierDiagCLM (m : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ k : ℤ, ‖m k‖ ≤ C) :
    CircleL2 T →L[ℂ] CircleL2 T :=
  LinearMap.mkContinuous
    { toFun u := (fourierBasis (T := T)).repr.symm
        ⟨fun k ↦ m k * fourierCoeff u k, fourierDiag_memℓp hC hm u⟩
      map_add' u v := by
        rw [← map_add]; congr 1; ext k
        simp only [lp.coeFn_add, Pi.add_apply, ← fourierCoeffCLM_apply, map_add, mul_add]
      map_smul' a u := by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext k
        simp only [lp.coeFn_smul, Pi.smul_apply, ← fourierCoeffCLM_apply, map_smul, smul_eq_mul]
        ring }
    C fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [LinearIsometryEquiv.norm_map]
      have hnorm : ‖(⟨fun k ↦ m k * fourierCoeff u k, fourierDiag_memℓp hC hm u⟩ :
          lp (fun _ : ℤ ↦ ℂ) 2)‖ ≤ ‖C • fourierBasis.repr u‖ := by
        refine lp.norm_mono two_ne_zero fun k ↦ ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hC,
          fourierBasis_repr]
        exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)
      exact hnorm.trans_eq (by rw [norm_smul, Real.norm_of_nonneg hC, fourierBasis.repr.norm_map])

private theorem fourierCoeff_fourierDiagCLM (m : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : ℤ, ‖m k‖ ≤ C) (u : CircleL2 T) (k : ℤ) :
    fourierCoeff (fourierDiagCLM m C hC hm u) k = m k * fourierCoeff u k := by
  rw [← fourierBasis_repr]
  change (fourierBasis (T := T)).repr ((fourierBasis (T := T)).repr.symm _) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem opNorm_fourierDiagCLM_le (m : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k : ℤ, ‖m k‖ ≤ C) : ‖fourierDiagCLM (T := T) m C hC hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private def boundedDiagCLM (m : ℤ → ℂ) : CircleL2 T →L[ℂ] CircleL2 T :=
  let := Classical.propDecidable (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖m k‖ ≤ C)
  if h : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖m k‖ ≤ C then
    fourierDiagCLM m h.choose h.choose_spec.1 h.choose_spec.2
  else 0

private theorem fourierCoeff_boundedDiagCLM {m : ℤ → ℂ}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖m k‖ ≤ C) (u : CircleL2 T) (k : ℤ) :
    fourierCoeff (boundedDiagCLM m u) k = m k * fourierCoeff u k := by
  classical simp only [boundedDiagCLM, dite_eq_left hbdd, fourierCoeff_fourierDiagCLM]

private theorem adjoint_boundedDiagCLM {m : ℤ → ℂ}
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖m k‖ ≤ C) :
    (boundedDiagCLM (T := T) m)† = boundedDiagCLM (fun k ↦ starRingEnd ℂ (m k)) := by
  have hbdd' : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖starRingEnd ℂ (m k)‖ ≤ C := by
    obtain ⟨C, hC, hm⟩ := hbdd; exact ⟨C, hC, fun k ↦ by rw [Complex.norm_conj]; exact hm k⟩
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [← fourierBasis.repr.inner_map_map, ← fourierBasis.repr.inner_map_map u,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [fourierBasis_repr, fourierCoeff_boundedDiagCLM hbdd,
    fourierCoeff_boundedDiagCLM hbdd', RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; ring

private theorem isCompactOperator_boundedDiagCLM {m : ℤ → ℂ}
    (hlim : Tendsto m cofinite (𝓝 0)) : IsCompactOperator (boundedDiagCLM (T := T) m) := by
  have hbdd := exists_nonneg_forall_norm_le_of_tendsto_cofinite hlim
  let modeCLM (k : ℤ) : ℂ →L[ℂ] CircleL2 T :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (fourierBasis (T := T) k)
  let F (N : ℕ) : CircleL2 T →L[ℂ] CircleL2 T :=
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (m n • modeCLM n).comp (fourierCoeffCLM n)
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall fun N ↦ ?_)
  · rw [Metric.tendsto_nhds]; intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hev := (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds hhalf)
    rw [eventually_cofinite] at hev
    have hfin : {k : ℤ | ε / 2 ≤ ‖m k‖}.Finite := hev.subset fun _ hk ↦ not_lt.mpr hk
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ k : ℤ, ε / 2 ≤ ‖m k‖ → k ∈ Finset.Icc (-(N₀ : ℤ)) N₀ := by
      classical
      rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
      · refine ⟨0, fun k hk ↦ False.elim ?_⟩
        have : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk; simp [hemp] at this
      · obtain ⟨M, _, hM⟩ := hfin.toFinset.exists_max_image (fun k : ℤ ↦ k.natAbs) hne
        refine ⟨M.natAbs, fun k hk ↦ ?_⟩
        have hkM := hM k (hfin.mem_toFinset.mpr hk); rw [Finset.mem_Icc]; omega
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    rw [dist_eq_norm]
    have hsub_eq : F N - boundedDiagCLM (T := T) m =
        fourierDiagCLM (T := T)
          (fun k ↦ if k ∈ Finset.Icc (-(N : ℤ)) N then 0 else -m k) (ε / 2) hhalf.le
          (fun k ↦ by
            split_ifs with hk
            · simp [hhalf.le]
            · rw [norm_neg]; by_contra hgt
              have hmem0 := hN₀ k (not_le.mp hgt).le; rw [Finset.mem_Icc] at hmem0 hk; omega) := by
      apply ContinuousLinearMap.ext; intro u; apply circleL2_ext_fourierCoeff; intro k
      have hFn : fourierCoeff (F N u) k =
          if k ∈ Finset.Icc (-(N : ℤ)) N then m k * fourierCoeff u k else 0 := by
        rw [← fourierCoeffCLM_apply]; simp only [F, sum_apply, map_sum]
        have hterm (n : ℤ) :
            fourierCoeffCLM k (((m n • modeCLM n).comp (fourierCoeffCLM n)) u) =
              if k = n then m n * fourierCoeff u n else 0 := by
          simp only [ContinuousLinearMap.comp_apply, modeCLM, smul_apply,
            ContinuousLinearMap.smulRight_apply, one_apply_eq_self, map_smul, smul_eq_mul,
            fourierCoeffCLM_apply, ← fourierBasis_repr, HilbertBasis.repr_self]
          by_cases hkn : k = n
          · subst hkn; simp [mul_comm]
          · simp [hkn]
        simp_rw [hterm]
        by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
        · rw [ite_eq_left hk, Finset.sum_ite_eq]; exact ite_eq_left hk
        · simp only [hk, ite_false]
          exact Finset.sum_eq_zero fun n hn ↦ by
            have hne : k ≠ n := fun hkn ↦ hk (hkn ▸ hn); simp [hne]
      rw [sub_apply, ← fourierCoeffCLM_apply k (_ - _), map_sub,
        fourierCoeffCLM_apply, fourierCoeffCLM_apply, hFn, fourierCoeff_boundedDiagCLM hbdd,
        fourierCoeff_fourierDiagCLM]
      split_ifs with hk <;> ring
    rw [hsub_eq]; exact (opNorm_fourierDiagCLM_le _ _ _ _).trans_lt (half_lt_self hε)
  · refine Finset.sum_induction _ (fun G : CircleL2 T →L[ℂ] CircleL2 T ↦ IsCompactOperator G)
      (fun _ _ hG hG' ↦ hG.add hG') isCompactOperator_zero fun n _ ↦ ?_
    change IsCompactOperator ((m n • modeCLM n) ∘ fourierCoeffCLM n)
    exact (isCompactOperator_of_locallyCompactSpace_dom (fourierCoeffCLM n)).clm_comp
      (m n • modeCLM n)

end BoundedDiagHelpers

private theorem tendsto_inv_sub_generalGershgorinCenter {γ : ℝ → ℝ} {T μ : ℝ}
    (hγ : Tendsto (fun k : ℤ ↦ |γ (floquetWaveNumber T μ k)|) cofinite atTop) (z : ℂ) :
    Tendsto (fun k : ℤ ↦ (z - generalGershgorinCenter γ T μ k)⁻¹) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hγ.eventually_gt_atTop (|z.im| + ε⁻¹ + 1)] with k hk
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_inv]
  have him : |z.im - γ (floquetWaveNumber T μ k)| ≤ ‖z - generalGershgorinCenter γ T μ k‖ := by
    simpa [generalGershgorinCenter_def] using
      Complex.abs_im_le_norm (z - generalGershgorinCenter γ T μ k)
  have htri : |γ (floquetWaveNumber T μ k)| - |z.im| ≤ |z.im - γ (floquetWaveNumber T μ k)| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  exact inv_lt_of_inv_lt₀ hε (by linarith)

private theorem tendsto_deriv_inv_sub_generalGershgorinCenter
    {γ β : ℝ → ℝ} {T μ : ℝ} (hdisp : HasCompactDispersion γ β T μ) (z : ℂ) :
    Tendsto (fun k : ℤ ↦ Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
      (z - generalGershgorinCenter γ T μ k)⁻¹) cofinite (𝓝 0) := by
  rcases hdisp with ⟨hγ, hβ⟩
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hγ.eventually_gt_atTop (2 * |z.im| + 2),
    hβ.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with k hk hβk
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
  change dist _ 0 < ε / 2 at hβk
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hβk
  have him : |z.im - γ (floquetWaveNumber T μ k)| ≤ ‖z - generalGershgorinCenter γ T μ k‖ := by
    simpa [generalGershgorinCenter_def] using
      Complex.abs_im_le_norm (z - generalGershgorinCenter γ T μ k)
  have htri : |γ (floquetWaveNumber T μ k)| - |z.im| ≤ |z.im - γ (floquetWaveNumber T μ k)| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have hlower : (1 + |γ (floquetWaveNumber T μ k)|) / 2 ≤
      ‖z - generalGershgorinCenter γ T μ k‖ := by linarith
  have hpos : 0 < 1 + |γ (floquetWaveNumber T μ k)| := by positivity
  have hinv_le : ‖z - generalGershgorinCenter γ T μ k‖⁻¹ ≤
      2 / (1 + |γ (floquetWaveNumber T μ k)|) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right hlower (by positivity :
      0 ≤ 2 / (1 + |γ (floquetWaveNumber T μ k)|))
    have h1 : (1 + |γ (floquetWaveNumber T μ k)|) / 2 *
        (2 / (1 + |γ (floquetWaveNumber T μ k)|)) = 1 := by field_simp [hpos.ne']
    linarith
  calc
    |β (floquetWaveNumber T μ k)| * ‖z - generalGershgorinCenter γ T μ k‖⁻¹
      ≤ |β (floquetWaveNumber T μ k)| * (2 / (1 + |γ (floquetWaveNumber T μ k)|)) :=
        mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _)
    _ = 2 * (|β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|)) := by ring
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hβk zero_lt_two
    _ = ε := mul_div_cancel₀ ε two_ne_zero

/-- Diagonal unperturbed resolvent `(z - i γ(-i ∂_x))⁻¹` on `CircleL2 T`. -/
def diagResolventCLM (γ β : ℝ → ℝ) (T μ : ℝ) [Fact (0 < T)] (z : ℂ) : CircleL2 T →L[ℂ] CircleL2 T :=
  let _ := β; boundedDiagCLM (fun k ↦ (z - generalGershgorinCenter γ T μ k)⁻¹)

/-- Diagonal derivative-resolvent `i β(-i ∂_x) (z - i γ(-i ∂_x))⁻¹` on `CircleL2 T`. -/
def diagDerivResolventCLM (γ β : ℝ → ℝ) (T μ : ℝ) [Fact (0 < T)] (z : ℂ) :
    CircleL2 T →L[ℂ] CircleL2 T :=
  boundedDiagCLM fun k ↦
    Complex.I * (β (floquetWaveNumber T μ k) : ℂ) * (z - generalGershgorinCenter γ T μ k)⁻¹

section CompactResolventAndSpectrum

variable {T : ℝ} [Fact (0 < T)]

/-- Modal characterization of `diagResolventCLM` under `HasCompactDispersion γ β T μ`. -/
theorem fourierCoeff_diagResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (z : ℂ) (u : CircleL2 T) (k : ℤ) :
    fourierCoeff (diagResolventCLM γ β T μ z u) k =
      (z - generalGershgorinCenter γ T μ k)⁻¹ * fourierCoeff u k :=
  fourierCoeff_boundedDiagCLM
    (exists_nonneg_forall_norm_le_of_tendsto_cofinite
      (tendsto_inv_sub_generalGershgorinCenter hdisp.1 z)) u k

/-- `diagResolventCLM γ β T μ z` is a compact operator under `HasCompactDispersion γ β T μ`. -/
theorem isCompactOperator_diagResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (z : ℂ) :
    IsCompactOperator (diagResolventCLM γ β T μ z) :=
  isCompactOperator_boundedDiagCLM (tendsto_inv_sub_generalGershgorinCenter hdisp.1 z)

/-- Modal characterization of `diagDerivResolventCLM` under `HasCompactDispersion γ β T μ`. -/
theorem fourierCoeff_diagDerivResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (z : ℂ) (u : CircleL2 T) (k : ℤ) :
    fourierCoeff (diagDerivResolventCLM γ β T μ z u) k =
      Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
        (z - generalGershgorinCenter γ T μ k)⁻¹ * fourierCoeff u k :=
  fourierCoeff_boundedDiagCLM
    (exists_nonneg_forall_norm_le_of_tendsto_cofinite
      (tendsto_deriv_inv_sub_generalGershgorinCenter hdisp z)) u k

/-- `diagDerivResolventCLM γ β T μ z` is compact under `HasCompactDispersion γ β T μ`. -/
theorem isCompactOperator_diagDerivResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (z : ℂ) :
    IsCompactOperator (diagDerivResolventCLM γ β T μ z) :=
  isCompactOperator_boundedDiagCLM (tendsto_deriv_inv_sub_generalGershgorinCenter hdisp z)

/-- Adjoint of `diagResolventCLM` equals `-diagResolventCLM γ β T μ (-starRingEnd ℂ z)`. -/
theorem adjoint_diagResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (z : ℂ) :
    (diagResolventCLM γ β T μ z)† = -diagResolventCLM γ β T μ (-starRingEnd ℂ z) := by
  have hbdd := exists_nonneg_forall_norm_le_of_tendsto_cofinite
    (tendsto_inv_sub_generalGershgorinCenter hdisp.1 z)
  have hbdd_conj : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ,
      ‖starRingEnd ℂ ((z - generalGershgorinCenter γ T μ k)⁻¹)‖ ≤ C := by
    obtain ⟨C, hC, hm⟩ := hbdd; exact ⟨C, hC, fun k ↦ by rw [Complex.norm_conj]; exact hm k⟩
  apply ContinuousLinearMap.ext; intro u; apply circleL2_ext_fourierCoeff; intro k
  rw [diagResolventCLM, adjoint_boundedDiagCLM hbdd, fourierCoeff_boundedDiagCLM hbdd_conj,
    neg_apply, ← fourierCoeffCLM_apply k (-_), map_neg, fourierCoeffCLM_apply,
    fourierCoeff_diagResolventCLM hdisp]
  have hconj : starRingEnd ℂ ((z - generalGershgorinCenter γ T μ k)⁻¹) =
      -((-starRingEnd ℂ z - generalGershgorinCenter γ T μ k)⁻¹) := by
    rw [map_inv₀, neg_inv]; congr 1
    simp only [generalGershgorinCenter_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj, neg_mul]

/-- Adjoint of `diagDerivResolventCLM` equals `diagDerivResolventCLM γ β T μ (-starRingEnd ℂ z)`. -/
theorem adjoint_diagDerivResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (z : ℂ) :
    (diagDerivResolventCLM γ β T μ z)† = diagDerivResolventCLM γ β T μ (-starRingEnd ℂ z) := by
  have hbdd := exists_nonneg_forall_norm_le_of_tendsto_cofinite
    (tendsto_deriv_inv_sub_generalGershgorinCenter hdisp z)
  rw [diagDerivResolventCLM, adjoint_boundedDiagCLM hbdd, diagDerivResolventCLM]; congr 1; ext k
  have hinv : starRingEnd ℂ ((z - generalGershgorinCenter γ T μ k)⁻¹) =
      -((-starRingEnd ℂ z - generalGershgorinCenter γ T μ k)⁻¹) := by
    rw [map_inv₀, neg_inv]; congr 1
    simp only [generalGershgorinCenter_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, hinv]; ring

/-- Birman–Schwinger operator
`(τ : ℂ) • (diagDerivResolventCLM γ β T μ z).comp (potentialMulCLM Q)`. -/
def birmanSchwingerCLM (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) (z : ℂ) :
    CircleL2 T →L[ℂ] CircleL2 T :=
  (τ : ℂ) • (diagDerivResolventCLM γ β T μ z).comp (potentialMulCLM Q)

/-- Definitional formula for `birmanSchwingerCLM`. -/
theorem birmanSchwingerCLM_def (γ β : ℝ → ℝ) (Q : C(AddCircle T, ℝ)) (μ τ : ℝ) (z : ℂ) :
    birmanSchwingerCLM γ β Q μ τ z =
      (τ : ℂ) • (diagDerivResolventCLM γ β T μ z).comp (potentialMulCLM Q) := by rfl

/-- Compactness of `birmanSchwingerCLM γ β Q μ τ z` under `HasCompactDispersion γ β T μ`. -/
theorem isCompactOperator_birmanSchwingerCLM {γ β : ℝ → ℝ} (Q : C(AddCircle T, ℝ)) {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) (τ : ℝ) (z : ℂ) :
    IsCompactOperator (birmanSchwingerCLM γ β Q μ τ z) := by
  rw [birmanSchwingerCLM_def]
  exact ((isCompactOperator_diagDerivResolventCLM hdisp z).comp_clm (potentialMulCLM Q)).smul
    (τ : ℂ)

private theorem mem_domain_and_apply_of_birmanSchwinger_fixed
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ} (hdisp : HasCompactDispersion γ β T μ) {z : ℂ}
    (hne : ∀ k : ℤ, z ≠ generalGershgorinCenter γ T μ k)
    {u : CircleL2 T} (hfix : birmanSchwingerCLM γ β Q μ τ z u = u) :
    ∃ hu : u ∈ (generalDispersiveHomotopy γ β Q μ τ).domain,
      generalDispersiveHomotopy γ β Q μ τ ⟨u, hu⟩ = z • u := by
  have hmodal (k : ℤ) : generalModalCoeff γ β Q μ τ u k = z * fourierCoeff u k := by
    have hc := congrArg (fun w : CircleL2 T ↦ fourierCoeff w k) hfix
    rw [birmanSchwingerCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
      ← fourierCoeffCLM_apply k (_ • _), map_smul, smul_eq_mul, fourierCoeffCLM_apply,
      fourierCoeff_diagDerivResolventCLM hdisp] at hc
    have hzk : z - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hne k)
    have hmul := congrArg (fun w : ℂ ↦ (z - generalGershgorinCenter γ T μ k) * w) hc
    have hcancel : (z - generalGershgorinCenter γ T μ k) *
        ((τ : ℂ) * (Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          (z - generalGershgorinCenter γ T μ k)⁻¹ * fourierCoeff (potentialMulCLM Q u) k)) =
        (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          fourierCoeff (potentialMulCLM Q u) k := by field_simp [hzk]
    change _ = (z - generalGershgorinCenter γ T μ k) * fourierCoeff u k at hmul
    rw [hcancel] at hmul; rw [generalModalCoeff_def, hmul, generalGershgorinCenter_def]; ring
  have hu_dom : u ∈ (generalDispersiveHomotopy γ β Q μ τ).domain := by
    rw [mem_domain_generalDispersiveHomotopy_iff]
    have hl2 : Memℓp (fourierBasis.repr u) 2 := lp.memℓp _
    convert hl2.const_smul z using 1; ext k; simp [hmodal k, fourierBasis_repr]
  refine ⟨hu_dom, circleL2_ext_fourierCoeff fun k ↦ ?_⟩
  rw [fourierCoeff_generalDispersiveHomotopy, hmodal, ← fourierCoeffCLM_apply k (z • u),
    map_smul, smul_eq_mul, fourierCoeffCLM_apply]

/-- **Invertibility of `1 - birmanSchwingerCLM` outside all Gershgorin disks.** -/
theorem isUnit_one_sub_birmanSchwingerCLM {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k) :
    IsUnit (1 - birmanSchwingerCLM γ β Q μ τ z) := by
  have hK := isCompactOperator_birmanSchwingerCLM Q hdisp τ z
  have hne := ne_generalGershgorinCenter_of_notMem_iUnion (potentialL1Norm_nonneg Q) hz
  rcases hK.hasEigenvalue_or_mem_resolventSet one_ne_zero with heig | hres
  · exfalso
    obtain ⟨u, hu⟩ := heig.exists_hasEigenvector
    have hfix : birmanSchwingerCLM γ β Q μ τ z u = u := by simpa using hu.apply_eq_smul
    obtain ⟨hu_dom, hAu⟩ := mem_domain_and_apply_of_birmanSchwinger_fixed hdisp hne hfix
    exact hz (mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue hQ hτ
      ((hasModalEigenvalue_iff _ _).mpr ⟨⟨u, hu_dom⟩, hu.2, hAu⟩))
  · rwa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, one_smul] at hres

private theorem isResolventAt_of_isUnit_one_sub_birmanSchwingerCLM
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ} (hdisp : HasCompactDispersion γ β T μ) {z : ℂ}
    (hne : ∀ k : ℤ, z ≠ generalGershgorinCenter γ T μ k)
    (hunit : IsUnit (1 - birmanSchwingerCLM γ β Q μ τ z)) :
    LinearPMap.IsResolventAt (generalDispersiveHomotopy γ β Q μ τ) z
      (Ring.inverse (1 - birmanSchwingerCLM γ β Q μ τ z) * diagResolventCLM γ β T μ z) := by
  set K := birmanSchwingerCLM γ β Q μ τ z; set R₀ := diagResolventCLM γ β T μ z
  set M := Ring.inverse (1 - K)
  have hMK : ∀ w : CircleL2 T, M w - K (M w) = w := fun w ↦ by
    simpa [sub_mul] using congrArg (fun S : CircleL2 T →L[ℂ] CircleL2 T ↦ S w)
      (Ring.mul_inverse_cancel (1 - K) hunit)
  have hKM : ∀ w : CircleL2 T, M (w - K w) = w := fun w ↦ by
    simpa [mul_sub] using congrArg (fun S : CircleL2 T →L[ℂ] CircleL2 T ↦ S w)
      (Ring.inverse_mul_cancel (1 - K) hunit)
  have hpoint (y : CircleL2 T) (k : ℤ) :
      z * fourierCoeff ((M * R₀) y) k - generalModalCoeff γ β Q μ τ ((M * R₀) y) k =
        fourierCoeff y k := by
    set u := (M * R₀) y; have hu_eq : u - K u = R₀ y := hMK (R₀ y)
    have hc := congrArg (fun w : CircleL2 T ↦ fourierCoeff w k) hu_eq
    rw [← fourierCoeffCLM_apply k (u - K u), map_sub, fourierCoeffCLM_apply, fourierCoeffCLM_apply,
      show K = birmanSchwingerCLM γ β Q μ τ z from rfl, birmanSchwingerCLM_def, smul_apply,
      ContinuousLinearMap.comp_apply, ← fourierCoeffCLM_apply k (_ • _), map_smul, smul_eq_mul,
      fourierCoeffCLM_apply, fourierCoeff_diagDerivResolventCLM hdisp,
      fourierCoeff_diagResolventCLM hdisp] at hc
    have hzk : z - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hne k)
    have hmul := congrArg (fun w : ℂ ↦ (z - generalGershgorinCenter γ T μ k) * w) hc
    change (z - generalGershgorinCenter γ T μ k) * _ =
      (z - generalGershgorinCenter γ T μ k) * _ at hmul
    rw [mul_sub] at hmul
    have hc1 : (z - generalGershgorinCenter γ T μ k) *
        ((τ : ℂ) * (Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          (z - generalGershgorinCenter γ T μ k)⁻¹ * fourierCoeff (potentialMulCLM Q u) k)) =
        (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          fourierCoeff (potentialMulCLM Q u) k := by field_simp [hzk]
    have hc2 : (z - generalGershgorinCenter γ T μ k) *
        ((z - generalGershgorinCenter γ T μ k)⁻¹ * fourierCoeff y k) = fourierCoeff y k := by
      field_simp [hzk]
    rw [hc1, hc2] at hmul; rw [generalModalCoeff_def, ← hmul, generalGershgorinCenter_def]; ring
  have hmem (y : CircleL2 T) : (M * R₀) y ∈ (generalDispersiveHomotopy γ β Q μ τ).domain := by
    rw [mem_domain_generalDispersiveHomotopy_iff]
    have hrew : generalModalCoeff γ β Q μ τ ((M * R₀) y) =
        fun k ↦ z * fourierCoeff ((M * R₀) y) k - fourierCoeff y k := by
      ext k; linear_combination -(hpoint y k)
    rw [hrew]
    have h1 : Memℓp (fourierBasis.repr ((M * R₀) y)) 2 := lp.memℓp _
    have h2 : Memℓp (fourierBasis.repr y) 2 := lp.memℓp _
    convert (h1.const_smul z).sub h2 using 1; ext k; simp [fourierBasis_repr]
  refine ⟨hmem, fun y ↦ circleL2_ext_fourierCoeff fun k ↦ ?_, fun x ↦ ?_⟩
  · rw [← fourierCoeffCLM_apply k (_ - _), map_sub, map_smul, smul_eq_mul, fourierCoeffCLM_apply,
      fourierCoeffCLM_apply, fourierCoeff_generalDispersiveHomotopy]
    exact hpoint y k
  · have hR₀_eq : R₀ (z • (x : CircleL2 T) - generalDispersiveHomotopy γ β Q μ τ x) =
        (x : CircleL2 T) - K (x : CircleL2 T) := by
      apply circleL2_ext_fourierCoeff; intro k
      rw [fourierCoeff_diagResolventCLM hdisp, ← fourierCoeffCLM_apply k (_ - _), map_sub,
        map_smul, smul_eq_mul, fourierCoeffCLM_apply, fourierCoeffCLM_apply,
        fourierCoeff_generalDispersiveHomotopy, generalModalCoeff_def,
        ← fourierCoeffCLM_apply k ((x : CircleL2 T) - _), map_sub, fourierCoeffCLM_apply,
        fourierCoeffCLM_apply, show K = birmanSchwingerCLM γ β Q μ τ z from rfl,
        birmanSchwingerCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
        ← fourierCoeffCLM_apply k (_ • _), map_smul, smul_eq_mul, fourierCoeffCLM_apply,
        fourierCoeff_diagDerivResolventCLM hdisp]
      have hzk : z - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hne k)
      rw [generalGershgorinCenter_def] at hzk ⊢; field_simp [hzk]; ring
    change M (R₀ (z • (x : CircleL2 T) - generalDispersiveHomotopy γ β Q μ τ x)) = (x : CircleL2 T)
    rw [hR₀_eq, hKM]

/-- **Resolvent membership outside the Gershgorin disks.** -/
theorem mem_resolventSet_generalDispersiveHomotopy {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k) :
    z ∈ (generalDispersiveHomotopy γ β Q μ τ).resolventSet :=
  (isResolventAt_of_isUnit_one_sub_birmanSchwingerCLM hdisp
    (ne_generalGershgorinCenter_of_notMem_iUnion (potentialL1Norm_nonneg Q) hz)
    (isUnit_one_sub_birmanSchwingerCLM hdisp hQ hτ hz)).mem_resolventSet

/-- **Explicit resolvent factorization outside the Gershgorin disks.** -/
theorem resolvent_generalDispersiveHomotopy_eq {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∉ ⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k) :
    (generalDispersiveHomotopy γ β Q μ τ).resolvent z =
      Ring.inverse (1 - birmanSchwingerCLM γ β Q μ τ z) * diagResolventCLM γ β T μ z :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_of_isUnit_one_sub_birmanSchwingerCLM hdisp
      (ne_generalGershgorinCenter_of_notMem_iUnion (potentialL1Norm_nonneg Q) hz)
      (isUnit_one_sub_birmanSchwingerCLM hdisp hQ hτ hz))

/-- **Compactness of the resolvent** for every `z ∈ resolventSet` when `τ ∈ [0, 1]`. -/
theorem isCompactOperator_resolvent_generalDispersiveHomotopy
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ} (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ (generalDispersiveHomotopy γ β Q μ τ).resolventSet) :
    IsCompactOperator ((generalDispersiveHomotopy γ β Q μ τ).resolvent z) := by
  obtain ⟨σ, -, hσ_not, -⟩ :=
    exists_real_pos_notMem_iUnion_generalGershgorinDisk (T := T) hdisp (potentialL1Norm Q) 0
  have hσ_res := mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ hσ_not
  have hσ_comp : IsCompactOperator ((generalDispersiveHomotopy γ β Q μ τ).resolvent (σ : ℂ)) := by
    rw [resolvent_generalDispersiveHomotopy_eq hdisp hQ hτ hσ_not]
    exact (isCompactOperator_diagResolventCLM hdisp (σ : ℂ)).mul_left _
  rw [sub_eq_iff_eq_add.mp (LinearPMap.resolvent_sub_resolvent hz hσ_res)]
  exact ((hσ_comp.clm_comp _).smul _).add hσ_comp

/-- **`generalDispersiveHomotopy` is a closed operator** for every `τ ∈ [0, 1]`. -/
theorem isClosed_generalDispersiveHomotopy {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (generalDispersiveHomotopy γ β Q μ τ).IsClosed := by
  obtain ⟨σ, -, hσ_not, -⟩ :=
    exists_real_pos_notMem_iUnion_generalGershgorinDisk (T := T) hdisp (potentialL1Norm Q) 0
  exact LinearPMap.isClosed_of_mem_resolventSet
    (mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ hσ_not)

/-- **Spectral characterization (purely discrete point spectrum).** -/
theorem mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ} (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    z ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z := by
  refine ⟨fun hspec ↦ ?_, HasModalEigenvalue.mem_spectrum⟩
  set A := generalDispersiveHomotopy γ β Q μ τ
  obtain ⟨σ, hσ_gt, hσ_not, -⟩ :=
    exists_real_pos_notMem_iUnion_generalGershgorinDisk (T := T) hdisp (potentialL1Norm Q) ‖z‖
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_left 0 ‖z‖) hσ_gt
  have hσ_gt_z : ‖z‖ < σ := lt_of_le_of_lt (le_max_right 0 ‖z‖) hσ_gt
  have hσ_res : (σ : ℂ) ∈ A.resolventSet :=
    mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ hσ_not
  have hne : (σ : ℂ) - z ≠ 0 := fun heq ↦ by
    have hnorm : ‖(σ : ℂ)‖ = ‖z‖ := by rw [sub_eq_zero.mp heq]
    rw [Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at hnorm; linarith
  have hinv_ne : ((σ : ℂ) - z)⁻¹ ≠ 0 := inv_ne_zero hne
  have hmem_spec_R : ((σ : ℂ) - z)⁻¹ ∈ _root_.spectrum ℂ (A.resolvent (σ : ℂ)) := by
    by_contra hnot
    have hw := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hσ_res hinv_ne).mp hnot
    rw [inv_inv, sub_sub_cancel] at hw; exact (LinearPMap.mem_spectrum_iff A z).mp hspec hw
  have hR_comp := isCompactOperator_resolvent_generalDispersiveHomotopy hdisp hQ hτ hσ_res
  obtain ⟨u, hu⟩ := ((hR_comp.hasEigenvalue_iff_mem_spectrum hinv_ne).mpr
    hmem_spec_R).exists_hasEigenvector
  have hRu : A.resolvent (σ : ℂ) u = ((σ : ℂ) - z)⁻¹ • u := hu.apply_eq_smul
  have hu_eq : u = ((σ : ℂ) - z) • A.resolvent (σ : ℂ) u := by
    rw [hRu, smul_smul, mul_inv_cancel₀ hne, one_smul]
  let w_dom : A.domain := ⟨A.resolvent (σ : ℂ) u, LinearPMap.resolvent_mem_domain hσ_res u⟩
  let u_dom : A.domain := ((σ : ℂ) - z) • w_dom
  have hu_val : (u_dom : CircleL2 T) = u := hu_eq.symm
  rw [hasModalEigenvalue_iff]; refine ⟨u_dom, by rw [hu_val]; exact hu.2, ?_⟩
  have happ : A w_dom = (σ : ℂ) • (w_dom : CircleL2 T) - u := LinearPMap.apply_resolvent hσ_res u
  have hA_smul : A u_dom = ((σ : ℂ) - z) • A w_dom := A.toFun.map_smul ((σ : ℂ) - z) w_dom
  rw [hA_smul, happ, hu_val]
  change ((σ : ℂ) - z) • ((σ : ℂ) • A.resolvent (σ : ℂ) u - u) = z • u
  rw [smul_sub, smul_comm ((σ : ℂ) - z) (σ : ℂ), ← hu_eq]; module

/-- Every spectral point of `generalDispersiveHomotopy γ β Q μ τ` (`τ ∈ [0, 1]`) lies in
`⋃ k, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k`. -/
theorem subset_iUnion_generalGershgorinDisk_spectrum
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ} (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (generalDispersiveHomotopy γ β Q μ τ).spectrum ⊆
      ⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k :=
  fun _ hz ↦ mem_iUnion_generalGershgorinDisk_of_hasModalEigenvalue hQ hτ
    ((mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ _).mp hz)

end CompactResolventAndSpectrum

/-! ## Section 3: Joint Norm Continuity of the Resolvent `(τ, z) ↦ R(z, A_τ)` -/

private theorem exists_pos_le_norm_sub_generalGershgorinCenter_on_compact {T : ℝ} {γ : ℝ → ℝ}
    {μ : ℝ} (hγ : Tendsto (fun k : ℤ ↦ |γ (floquetWaveNumber T μ k)|) cofinite atTop)
    {K : Set ℂ} (hK : IsCompact K) (hdisj : ∀ z ∈ K, ∀ k : ℤ, z ≠ generalGershgorinCenter γ T μ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ k : ℤ, δ ≤ ‖z - generalGershgorinCenter γ T μ k‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  obtain ⟨B, hB_pos, hB⟩ := hK.isBounded.exists_pos_norm_le
  have hev := hγ.eventually_gt_atTop (B + 1); rw [eventually_cofinite] at hev
  have hfin : {k : ℤ | |γ (floquetWaveNumber T μ k)| ≤ B + 1}.Finite :=
    hev.subset fun _ hk ↦ not_lt.mpr hk
  have hpos_single (k : ℤ) : ∃ δ_k : ℝ, 0 < δ_k ∧
      ∀ z ∈ K, δ_k ≤ ‖z - generalGershgorinCenter γ T μ k‖ := by
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne
      ((continuous_id.sub continuous_const).norm.continuousOn)
    exact ⟨‖z₀ - generalGershgorinCenter γ T μ k‖,
      norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj z₀ hz₀K k)), fun z hz ↦ hz₀min hz⟩
  have htail (z : ℂ) (hz : z ∈ K) (k : ℤ) (hk : B + 1 < |γ (floquetWaveNumber T μ k)|) :
      1 ≤ ‖z - generalGershgorinCenter γ T μ k‖ := by
    have hzB : |z.im| ≤ B := (Complex.abs_im_le_norm z).trans (hB z hz)
    have him := Complex.abs_im_le_norm (z - generalGershgorinCenter γ T μ k)
    simp only [Complex.sub_im, im_generalGershgorinCenter] at him
    have htri : |γ (floquetWaveNumber T μ k)| - |z.im| ≤ |z.im - γ (floquetWaveNumber T μ k)| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  classical
  choose δf hδf_pos hδf_le using hpos_single
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne_fin
  · refine ⟨1, zero_lt_one, fun z hz k ↦ htail z hz k ?_⟩
    by_contra hle; have := hfin.mem_toFinset.mpr (not_lt.mp hle); simp [hemp] at this
  · obtain ⟨k_min, _, hk_min⟩ := hfin.toFinset.exists_min_image δf hne_fin
    refine ⟨min 1 (δf k_min), lt_min zero_lt_one (hδf_pos k_min), fun z hz k ↦ ?_⟩
    by_cases hk : |γ (floquetWaveNumber T μ k)| ≤ B + 1
    · exact (min_le_right 1 (δf k_min)).trans
        ((hk_min k (hfin.mem_toFinset.mpr hk)).trans (hδf_le k z hz))
    · exact (min_le_left 1 (δf k_min)).trans (htail z hz k (not_le.mp hk))

section ContinuityAndSymmetry

variable {T : ℝ} [Fact (0 < T)]

/-- Operator-norm continuity of `z ↦ diagResolventCLM γ β T μ z` on compact sets off `i γ(ξ_k)`. -/
theorem continuousOn_diagResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) {K : Set ℂ} (hK : IsCompact K)
    (hdisj : ∀ z ∈ K, ∀ k : ℤ, z ≠ generalGershgorinCenter γ T μ k) :
    ContinuousOn (diagResolventCLM γ β T μ) K := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_le_norm_sub_generalGershgorinCenter_on_compact hdisp.1 hK hdisj
  intro z₀ hz₀; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨δ ^ 2 * (ε / 2), by positivity, fun z hzK hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hpt (k : ℤ) : ‖(z - generalGershgorinCenter γ T μ k)⁻¹ -
      (z₀ - generalGershgorinCenter γ T μ k)⁻¹‖ ≤ ε / 2 := by
    have hz_ne : z - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hdisj z hzK k)
    have hz₀_ne : z₀ - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hdisj z₀ hz₀ k)
    have hid : (z - generalGershgorinCenter γ T μ k)⁻¹ -
        (z₀ - generalGershgorinCenter γ T μ k)⁻¹ =
        (z₀ - z) * (z - generalGershgorinCenter γ T μ k)⁻¹ *
          (z₀ - generalGershgorinCenter γ T μ k)⁻¹ := by field_simp [hz_ne, hz₀_ne]; ring
    rw [hid, norm_mul, norm_mul, norm_inv, norm_inv, norm_sub_rev z₀ z]
    calc
      ‖z - z₀‖ * ‖z - generalGershgorinCenter γ T μ k‖⁻¹ *
          ‖z₀ - generalGershgorinCenter γ T μ k‖⁻¹
        ≤ (δ ^ 2 * (ε / 2)) * δ⁻¹ * δ⁻¹ :=
          mul_le_mul (mul_le_mul hdist.le (inv_anti₀ hδ_pos (hδ z hzK k))
            (by positivity) (by positivity))
            (inv_anti₀ hδ_pos (hδ z₀ hz₀ k)) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp [hδ_pos.ne']
  have hsub_eq : diagResolventCLM γ β T μ z - diagResolventCLM γ β T μ z₀ =
      fourierDiagCLM (T := T)
        (fun k ↦ (z - generalGershgorinCenter γ T μ k)⁻¹ -
          (z₀ - generalGershgorinCenter γ T μ k)⁻¹) (ε / 2) (half_pos hε).le hpt := by
    apply ContinuousLinearMap.ext; intro u; apply circleL2_ext_fourierCoeff; intro k
    rw [sub_apply, ← fourierCoeffCLM_apply k (_ - _), map_sub,
      fourierCoeffCLM_apply, fourierCoeffCLM_apply, fourierCoeff_diagResolventCLM hdisp,
      fourierCoeff_diagResolventCLM hdisp, fourierCoeff_fourierDiagCLM, sub_mul]
  rw [hsub_eq]; exact (opNorm_fourierDiagCLM_le _ _ _ _).trans_lt (half_lt_self hε)

/-- Operator-norm continuity of `z ↦ diagDerivResolventCLM γ β T μ z` on compact sets avoiding
`i γ(ξ_k)`. -/
theorem continuousOn_diagDerivResolventCLM {γ β : ℝ → ℝ} {μ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ) {K : Set ℂ} (hK : IsCompact K)
    (hdisj : ∀ z ∈ K, ∀ k : ℤ, z ≠ generalGershgorinCenter γ T μ k) :
    ContinuousOn (diagDerivResolventCLM γ β T μ) K := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_le_norm_sub_generalGershgorinCenter_on_compact hdisp.1 hK hdisj
  obtain ⟨B, hB_pos, hB⟩ := hK.isBounded.exists_pos_norm_le
  have hratio_bdd : ∃ M : ℝ, 0 < M ∧ ∀ k : ℤ,
      |β (floquetWaveNumber T μ k)| ≤ M * (1 + |γ (floquetWaveNumber T μ k)|) := by
    have hev := hdisp.2.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
    rw [eventually_cofinite] at hev
    have hfin : {k : ℤ | 1 ≤ |β (floquetWaveNumber T μ k)| /
        (1 + |γ (floquetWaveNumber T μ k)|)}.Finite :=
      hev.subset fun k hk ↦ by
        change ¬ dist _ 0 < 1; rw [dist_zero_right, Real.norm_of_nonneg (by positivity), not_lt]
        exact hk
    classical
    refine ⟨1 + ∑ k ∈ hfin.toFinset,
        |β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|),
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ by positivity), fun k ↦ ?_⟩
    rw [← div_le_iff₀ (by positivity)]
    by_cases hk : 1 ≤ |β (floquetWaveNumber T μ k)| / (1 + |γ (floquetWaveNumber T μ k)|)
    · linarith [Finset.single_le_sum (fun i _ ↦ by positivity :
        ∀ i ∈ hfin.toFinset,
          0 ≤ |β (floquetWaveNumber T μ i)| / (1 + |γ (floquetWaveNumber T μ i)|))
        (hfin.mem_toFinset.mpr hk)]
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ hfin.toFinset) ↦ (by positivity :
        0 ≤ |β (floquetWaveNumber T μ i)| / (1 + |γ (floquetWaveNumber T μ i)|))]
  obtain ⟨M, hM_pos, hM⟩ := hratio_bdd
  let C_K : ℝ := M * (1 + 2 * B + 2) / min 1 δ + 2 * M
  have hmin_pos : 0 < min 1 δ := lt_min zero_lt_one hδ_pos
  have hCK_pos : 0 < C_K := by dsimp [C_K]; positivity
  have hbound_K (z : ℂ) (hzK : z ∈ K) (k : ℤ) :
      |β (floquetWaveNumber T μ k)| * ‖z - generalGershgorinCenter γ T μ k‖⁻¹ ≤ C_K := by
    by_cases hk : 2 * B + 2 < |γ (floquetWaveNumber T μ k)|
    · have hzB : |z.im| ≤ B := (Complex.abs_im_le_norm z).trans (hB z hzK)
      have him := Complex.abs_im_le_norm (z - generalGershgorinCenter γ T μ k)
      simp only [Complex.sub_im, im_generalGershgorinCenter] at him
      have htri : |γ (floquetWaveNumber T μ k)| - |z.im| ≤
          |z.im - γ (floquetWaveNumber T μ k)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have hlower : (1 + |γ (floquetWaveNumber T μ k)|) / 2 ≤
          ‖z - generalGershgorinCenter γ T μ k‖ := by linarith
      have hden : 0 < 1 + |γ (floquetWaveNumber T μ k)| := by positivity
      have hinv : ‖z - generalGershgorinCenter γ T μ k‖⁻¹ ≤
          2 / (1 + |γ (floquetWaveNumber T μ k)|) := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have := mul_le_mul_of_nonneg_right hlower (by positivity :
          0 ≤ 2 / (1 + |γ (floquetWaveNumber T μ k)|))
        have h1 : (1 + |γ (floquetWaveNumber T μ k)|) / 2 *
            (2 / (1 + |γ (floquetWaveNumber T μ k)|)) = 1 := by field_simp [hden.ne']
        linarith
      calc
        |β (floquetWaveNumber T μ k)| * ‖z - generalGershgorinCenter γ T μ k‖⁻¹
          ≤ M * (1 + |γ (floquetWaveNumber T μ k)|) *
              (2 / (1 + |γ (floquetWaveNumber T μ k)|)) :=
            mul_le_mul (hM k) hinv (by positivity) (by positivity)
        _ = 2 * M := by field_simp [hden.ne']
        _ ≤ C_K := by dsimp [C_K]; exact le_add_of_nonneg_left (by positivity)
    · push Not at hk
      have h1 : ‖z - generalGershgorinCenter γ T μ k‖⁻¹ ≤ (min 1 δ)⁻¹ :=
        inv_anti₀ hmin_pos ((min_le_right 1 δ).trans (hδ z hzK k))
      have h2 : |β (floquetWaveNumber T μ k)| ≤ M * (1 + 2 * B + 2) :=
        (hM k).trans (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
      calc
        |β (floquetWaveNumber T μ k)| * ‖z - generalGershgorinCenter γ T μ k‖⁻¹
          ≤ M * (1 + 2 * B + 2) * (min 1 δ)⁻¹ :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = M * (1 + 2 * B + 2) / min 1 δ := (div_eq_mul_inv _ _).symm
        _ ≤ C_K := by dsimp [C_K]; exact le_add_of_nonneg_right (by positivity)
  intro z₀ hz₀; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨δ * (ε / 2) / C_K, by positivity, fun z hzK hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hpt (k : ℤ) :
      ‖Complex.I * (β (floquetWaveNumber T μ k) : ℂ) * (z - generalGershgorinCenter γ T μ k)⁻¹ -
        Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          (z₀ - generalGershgorinCenter γ T μ k)⁻¹‖ ≤ ε / 2 := by
    have hz_ne : z - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hdisj z hzK k)
    have hz₀_ne : z₀ - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hdisj z₀ hz₀ k)
    have hid : Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          (z - generalGershgorinCenter γ T μ k)⁻¹ -
        Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          (z₀ - generalGershgorinCenter γ T μ k)⁻¹ =
        Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
          (z₀ - generalGershgorinCenter γ T μ k)⁻¹ *
          (z₀ - z) * (z - generalGershgorinCenter γ T μ k)⁻¹ := by field_simp [hz_ne, hz₀_ne]; ring
    rw [hid, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_inv, norm_inv, norm_sub_rev z₀ z, mul_assoc (_ * _)]
    calc
      |β (floquetWaveNumber T μ k)| * ‖z₀ - generalGershgorinCenter γ T μ k‖⁻¹ *
          (‖z - z₀‖ * ‖z - generalGershgorinCenter γ T μ k‖⁻¹)
        ≤ C_K * ((δ * (ε / 2) / C_K) * δ⁻¹) :=
          mul_le_mul (hbound_K z₀ hz₀ k)
            (mul_le_mul hdist.le (inv_anti₀ hδ_pos (hδ z hzK k)) (by positivity) (by positivity))
            (by positivity) hCK_pos.le
      _ = ε / 2 := by field_simp [hδ_pos.ne', hCK_pos.ne']
  have hsub_eq : diagDerivResolventCLM γ β T μ z - diagDerivResolventCLM γ β T μ z₀ =
      fourierDiagCLM (T := T)
        (fun k ↦ Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
            (z - generalGershgorinCenter γ T μ k)⁻¹ -
          Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
            (z₀ - generalGershgorinCenter γ T μ k)⁻¹) (ε / 2) (half_pos hε).le hpt := by
    apply ContinuousLinearMap.ext; intro u; apply circleL2_ext_fourierCoeff; intro k
    rw [sub_apply, ← fourierCoeffCLM_apply k (_ - _), map_sub,
      fourierCoeffCLM_apply, fourierCoeffCLM_apply, fourierCoeff_diagDerivResolventCLM hdisp,
      fourierCoeff_diagDerivResolventCLM hdisp, fourierCoeff_fourierDiagCLM, sub_mul]
  rw [hsub_eq]; exact (opNorm_fourierDiagCLM_le _ _ _ _).trans_lt (half_lt_self hε)

/-- **Joint norm continuity of `(τ, z) ↦ (generalDispersiveHomotopy γ β Q μ τ).resolvent z`** on
`[0, 1] × K` for any compact set `K ⊆ ℂ` disjoint from all Gershgorin disks. -/
theorem continuousOn_resolvent_generalDispersiveHomotopy
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ} (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    {K : Set ℂ} (hK : IsCompact K)
    (hdisj : Disjoint K (⋃ k : ℤ, generalGershgorinDisk γ β T μ (potentialL1Norm Q) k)) :
    ContinuousOn (fun p : ℝ × ℂ ↦ (generalDispersiveHomotopy γ β Q μ p.1).resolvent p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
  have hne : ∀ z ∈ K, ∀ k : ℤ, z ≠ generalGershgorinCenter γ T μ k := fun z hzK k ↦
    ne_generalGershgorinCenter_of_notMem_iUnion (potentialL1Norm_nonneg Q)
      (disjoint_left.mp hdisj hzK) k
  have hcont_R0 : ContinuousOn (fun p : ℝ × ℂ ↦ diagResolventCLM γ β T μ p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    (continuousOn_diagResolventCLM hdisp hK hne).comp continuousOn_snd (fun _ hp ↦ hp.2)
  have hcont_S0 : ContinuousOn (fun p : ℝ × ℂ ↦ diagDerivResolventCLM γ β T μ p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    (continuousOn_diagDerivResolventCLM hdisp hK hne).comp continuousOn_snd (fun _ hp ↦ hp.2)
  have hcont_BS : ContinuousOn (fun p : ℝ × ℂ ↦ 1 - birmanSchwingerCLM γ β Q μ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) := by
    refine continuousOn_const.sub ?_
    have hτ_cont : ContinuousOn (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have hcomp_cont : ContinuousOn
        (fun p : ℝ × ℂ ↦ (diagDerivResolventCLM γ β T μ p.2).comp (potentialMulCLM Q))
        (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
      ((ContinuousLinearMap.mul ℂ (CircleL2 T →L[ℂ] CircleL2 T)).flip
        (potentialMulCLM Q)).continuous.comp_continuousOn hcont_S0
    exact hτ_cont.smul hcomp_cont
  have hcont_inv : ContinuousOn
      (fun p : ℝ × ℂ ↦ Ring.inverse (1 - birmanSchwingerCLM γ β Q μ p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ K) := fun p₀ hp₀ ↦ by
    have hunit := isUnit_one_sub_birmanSchwingerCLM hdisp hQ hp₀.1 (disjoint_left.mp hdisj hp₀.2)
    have hinv_at : ContinuousAt Ring.inverse (1 - birmanSchwingerCLM γ β Q μ p₀.1 p₀.2) :=
      hunit.unit_spec ▸ NormedRing.inverse_continuousAt hunit.unit
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun p : ℝ × ℂ ↦ 1 - birmanSchwingerCLM γ β Q μ p.1 p.2) hinv_at (hcont_BS p₀ hp₀)
  refine ContinuousOn.congr (hcont_inv.mul hcont_R0) fun p hp ↦ ?_
  exact resolvent_generalDispersiveHomotopy_eq hdisp hQ hp.1 (disjoint_left.mp hdisj hp.2)

/-! ## Section 4: Hamiltonian `-conj z` Symmetry and Full Quartet Closure -/

/-- **Hamiltonian `-conj z` eigenvalue symmetry** for `generalDispersiveHomotopy γ β Q μ τ`. -/
theorem hasModalEigenvalue_neg_conj_iff {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (-starRingEnd ℂ z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z := by
  suffices hforward : ∀ w : ℂ,
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) w →
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (-starRingEnd ℂ w) by
    exact ⟨fun h ↦ by simpa using hforward (-starRingEnd ℂ z) h, hforward z⟩
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0; simpa using hw
  set A := generalDispersiveHomotopy γ β Q μ τ
  obtain ⟨σ, hσ_gt, hσ_not, hnegσ_not⟩ :=
    exists_real_pos_notMem_iUnion_generalGershgorinDisk (T := T) hdisp (potentialL1Norm Q) ‖w‖
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_left 0 ‖w‖) hσ_gt
  have hσ_gt_w : ‖w‖ < σ := lt_of_le_of_lt (le_max_right 0 ‖w‖) hσ_gt
  have hσ_res := mem_resolventSet_generalDispersiveHomotopy hdisp hQ hτ hσ_not
  have hne_w : (σ : ℂ) - w ≠ 0 := fun heq ↦ by
    have hnorm : ‖(σ : ℂ)‖ = ‖w‖ := by rw [sub_eq_zero.mp heq]
    rw [Complex.norm_real, Real.norm_of_nonneg hσ_pos.le] at hnorm; linarith
  have hinv_ne : ((σ : ℂ) - w)⁻¹ ≠ 0 := inv_ne_zero hne_w
  have hmem_spec_R : ((σ : ℂ) - w)⁻¹ ∈ _root_.spectrum ℂ (A.resolvent (σ : ℂ)) := by
    by_contra hnot
    have hres_w := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hσ_res hinv_ne).mp hnot
    rw [inv_inv, sub_sub_cancel] at hres_w
    exact (LinearPMap.mem_spectrum_iff A w).mp hw.mem_spectrum hres_w
  have hmem_spec_adj : starRingEnd ℂ (((σ : ℂ) - w)⁻¹) ∈
      _root_.spectrum ℂ ((A.resolvent (σ : ℂ))†) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, spectrum.mem_iff]; intro hunit
    apply (spectrum.mem_iff.mp hmem_spec_R)
    have hst := hunit.star
    rwa [Algebra.algebraMap_eq_smul_one, star_sub, star_smul, star_one, star_star,
      RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
      ← Algebra.algebraMap_eq_smul_one] at hst
  have hconj_ne : starRingEnd ℂ (((σ : ℂ) - w)⁻¹) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hinv_ne
  have hadj_comp := (isCompactOperator_resolvent_generalDispersiveHomotopy hdisp hQ hτ
    hσ_res).adjoint
  obtain ⟨u, hu⟩ := ((hadj_comp.hasEigenvalue_iff_mem_spectrum hconj_ne).mpr
    hmem_spec_adj).exists_hasEigenvector
  set K_pos := birmanSchwingerCLM γ β Q μ τ (σ : ℂ); set MQ := potentialMulCLM Q
  set S_neg := diagDerivResolventCLM γ β T μ (-(σ : ℂ))
  set R_neg := diagResolventCLM γ β T μ (-(σ : ℂ))
  set L_neg : CircleL2 T →L[ℂ] CircleL2 T := (τ : ℂ) • MQ.comp S_neg
  have hunit_pos := isUnit_one_sub_birmanSchwingerCLM hdisp hQ hτ hσ_not
  have hconj_σ : -starRingEnd ℂ (σ : ℂ) = -(σ : ℂ) := by simp
  have hadj_K : K_pos† = L_neg := by
    rw [show K_pos = birmanSchwingerCLM γ β Q μ τ (σ : ℂ) from rfl, birmanSchwingerCLM_def,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_comp, adjoint_potentialMulCLM,
      adjoint_diagDerivResolventCLM hdisp, hconj_σ]
  have hadj_one_sub : (1 - K_pos)† = 1 - L_neg := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hadj_K]
  have hunit_L : IsUnit (1 - L_neg) := by
    rw [← hadj_one_sub, ← ContinuousLinearMap.star_eq_adjoint]; exact hunit_pos.star
  have hadj_inv : (Ring.inverse (1 - K_pos))† = Ring.inverse (1 - L_neg) := by
    have h2 : (Ring.inverse (1 - K_pos))† * (1 - L_neg) = 1 := by
      rw [← hadj_one_sub, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ hunit_pos,
        ContinuousLinearMap.adjoint_one]
    calc (Ring.inverse (1 - K_pos))†
        = (Ring.inverse (1 - K_pos))† * ((1 - L_neg) * Ring.inverse (1 - L_neg)) := by
          rw [Ring.mul_inverse_cancel _ hunit_L, mul_one]
      _ = ((Ring.inverse (1 - K_pos))† * (1 - L_neg)) * Ring.inverse (1 - L_neg) := by
          rw [mul_assoc]
      _ = Ring.inverse (1 - L_neg) := by rw [h2, one_mul]
  have hadj_R : (A.resolvent (σ : ℂ))† = -R_neg * Ring.inverse (1 - L_neg) := by
    rw [resolvent_generalDispersiveHomotopy_eq hdisp hQ hτ hσ_not,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      adjoint_diagResolventCLM hdisp, hconj_σ, hadj_inv, ← ContinuousLinearMap.mul_def]
  set y := Ring.inverse (1 - L_neg) u
  have hy_eq_u : (1 - L_neg) y = u := by
    simpa [y] using congrArg (fun S : CircleL2 T →L[ℂ] CircleL2 T ↦ S u)
      (Ring.mul_inverse_cancel _ hunit_L)
  have hy_ne : y ≠ 0 := fun hy0 ↦ hu.2 (by rw [← hy_eq_u, hy0, map_zero])
  have hRy : -R_neg y = ((σ : ℂ) - starRingEnd ℂ w)⁻¹ • (y - L_neg y) := by
    have hlhs : ((A.resolvent (σ : ℂ))†) u = -R_neg y := by
      rw [hadj_R, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply]
    have hrhs : starRingEnd ℂ (((σ : ℂ) - w)⁻¹) • u =
        ((σ : ℂ) - starRingEnd ℂ w)⁻¹ • (y - L_neg y) := by
      rw [← hy_eq_u, sub_apply, one_apply_eq_self, map_inv₀, map_sub, Complex.conj_ofReal]
    exact hlhs.symm.trans (hu.apply_eq_smul.trans hrhs)
  have hne_cw : (σ : ℂ) - starRingEnd ℂ w ≠ 0 := by
    simpa [map_sub, Complex.conj_ofReal] using (map_ne_zero (starRingEnd ℂ)).mpr hne_w
  have hrel_y : y - L_neg y = -(((σ : ℂ) - starRingEnd ℂ w) • R_neg y) := by
    have h1 := congrArg (fun x : CircleL2 T ↦ ((σ : ℂ) - starRingEnd ℂ w) • x) hRy
    change ((σ : ℂ) - starRingEnd ℂ w) • (-R_neg y) =
      ((σ : ℂ) - starRingEnd ℂ w) • (((σ : ℂ) - starRingEnd ℂ w)⁻¹ • (y - L_neg y)) at h1
    rw [smul_smul, mul_inv_cancel₀ hne_cw, one_smul, smul_neg] at h1; exact h1.symm
  set v := S_neg y
  have hne_negσ := ne_generalGershgorinCenter_of_notMem_iUnion (potentialL1Norm_nonneg Q) hnegσ_not
  have hy_coord (k : ℤ) :
      (-starRingEnd ℂ w - generalGershgorinCenter γ T μ k) * fourierCoeff y k =
        (-(σ : ℂ) - generalGershgorinCenter γ T μ k) * ((τ : ℂ) * fourierCoeff (MQ v) k) := by
    have hc := congrArg (fun x : CircleL2 T ↦ fourierCoeff x k) hrel_y
    rw [← fourierCoeffCLM_apply k (y - L_neg y), map_sub, fourierCoeffCLM_apply,
      fourierCoeffCLM_apply, ← fourierCoeffCLM_apply k (-_), map_neg,
      map_smul, smul_eq_mul, fourierCoeffCLM_apply, fourierCoeff_diagResolventCLM hdisp] at hc
    have hLc : fourierCoeff (L_neg y) k = (τ : ℂ) * fourierCoeff (MQ v) k := by
      simp only [L_neg, v, smul_apply, ContinuousLinearMap.comp_apply,
        ← fourierCoeffCLM_apply k (_ • _), map_smul, smul_eq_mul, fourierCoeffCLM_apply]
    rw [hLc] at hc
    have hzk : -(σ : ℂ) - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hne_negσ k)
    have hmul := congrArg (fun x : ℂ ↦ (-(σ : ℂ) - generalGershgorinCenter γ T μ k) * x) hc
    change (-(σ : ℂ) - generalGershgorinCenter γ T μ k) * _ =
      (-(σ : ℂ) - generalGershgorinCenter γ T μ k) * _ at hmul
    have hrhs : (-(σ : ℂ) - generalGershgorinCenter γ T μ k) *
        (-(((σ : ℂ) - starRingEnd ℂ w) *
          ((-(σ : ℂ) - generalGershgorinCenter γ T μ k)⁻¹ * fourierCoeff y k))) =
        -((σ : ℂ) - starRingEnd ℂ w) * fourierCoeff y k := by field_simp [hzk]
    rw [mul_sub, hrhs] at hmul; linear_combination hmul
  have hv_modal (k : ℤ) :
      generalModalCoeff γ β Q μ τ v k = (-starRingEnd ℂ w) * fourierCoeff v k := by
    have hvk := fourierCoeff_diagDerivResolventCLM hdisp (-(σ : ℂ)) y k
    have hzk : -(σ : ℂ) - generalGershgorinCenter γ T μ k ≠ 0 := sub_ne_zero.mpr (hne_negσ k)
    rw [generalModalCoeff_def, hvk]
    have hstep := congrArg (fun x : ℂ ↦ Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
      (-(σ : ℂ) - generalGershgorinCenter γ T μ k)⁻¹ * x) (hy_coord k)
    change _ * (_ * _) = _ * (_ * _) at hstep
    have hrhs : Complex.I * (β (floquetWaveNumber T μ k) : ℂ) *
        (-(σ : ℂ) - generalGershgorinCenter γ T μ k)⁻¹ *
        ((-(σ : ℂ) - generalGershgorinCenter γ T μ k) * ((τ : ℂ) * fourierCoeff (MQ v) k)) =
        (τ : ℂ) * Complex.I * (β (floquetWaveNumber T μ k) : ℂ) * fourierCoeff (MQ v) k := by
      field_simp [hzk]
    rw [hrhs] at hstep; rw [← hstep, generalGershgorinCenter_def]; ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨k₁, hk₁_pos, -⟩ := exists_max_norm_fourierCoeff hy_ne
    have hyk₁ : fourierCoeff y k₁ ≠ 0 := norm_pos_iff.mp hk₁_pos
    by_cases hβk₁ : β (floquetWaveNumber T μ k₁) = 0
    · have hξ0 : floquetWaveNumber T μ k₁ = 0 := (hβ0 _).mp hβk₁
      have hc0 : generalGershgorinCenter γ T μ k₁ = 0 := by
        simp [generalGershgorinCenter_def, hξ0, hγ0]
      have h0coeff : fourierCoeff (MQ v) k₁ = 0 := by
        rw [hv0, map_zero, ← fourierCoeffCLM_apply, map_zero]
      have hcoord' := hy_coord k₁
      rw [hc0, sub_zero, h0coeff, mul_zero, mul_zero] at hcoord'
      have hw_zero : -starRingEnd ℂ w = 0 := (mul_eq_zero.mp hcoord').resolve_right hyk₁
      exact hw0 (by simpa using congrArg (fun x : ℂ ↦ -starRingEnd ℂ x) hw_zero)
    · have hvk₁ : fourierCoeff v k₁ ≠ 0 := by
        rw [fourierCoeff_diagDerivResolventCLM hdisp]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) ?_) hyk₁
        · exact Complex.ofReal_ne_zero.mpr hβk₁
        · exact inv_ne_zero (sub_ne_zero.mpr (hne_negσ k₁))
      exact hvk₁ (by rw [hv0, ← fourierCoeffCLM_apply, map_zero])
  have hv_dom : v ∈ A.domain := by
    rw [mem_domain_generalDispersiveHomotopy_iff]
    have hl2 : Memℓp (fourierBasis.repr v) 2 := lp.memℓp _
    convert hl2.const_smul (-starRingEnd ℂ w) using 1; ext k; simp [hv_modal k, fourierBasis_repr]
  rw [hasModalEigenvalue_iff]
  refine ⟨⟨v, hv_dom⟩, hv_ne, circleL2_ext_fourierCoeff fun k ↦ ?_⟩
  rw [fourierCoeff_generalDispersiveHomotopy, hv_modal, ← fourierCoeffCLM_apply k (_ • v),
    map_smul, smul_eq_mul, fourierCoeffCLM_apply]

/-- Reflection symmetry `z ↦ -conj z` for the full spectrum of
`generalDispersiveHomotopy γ β Q μ τ`. -/
theorem mem_spectrum_neg_conj_iff
    {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ0 : γ 0 = 0) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    -starRingEnd ℂ z ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum ↔
      z ∈ (generalDispersiveHomotopy γ β Q μ τ).spectrum := by
  rw [mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ,
    mem_spectrum_generalDispersiveHomotopy_iff_hasModalEigenvalue hdisp hQ hτ,
    hasModalEigenvalue_neg_conj_iff hdisp hQ hγ0 hβ0 hτ]

/-- Hamiltonian `-conj z` eigenvalue symmetry for `dispersiveHamiltonianOp ω c Q μ` under
superlinear dispersion and `ω 0 = 0` (such as any odd dispersion relation `Function.Odd ω`). -/
theorem hasModalEigenvalue_dispersiveHamiltonianOp_neg_conj_iff
    {ω : ℝ → ℝ} {c : ℝ} {Q : C(AddCircle T, ℝ)} {μ : ℝ}
    (hω : Tendsto (fun ξ : ℝ ↦ |ω ξ| / |ξ|) (cocompact ℝ) atTop) (hω0 : ω 0 = 0)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) (z : ℂ) :
    HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) (-starRingEnd ℂ z) ↔
      HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) z := by
  rw [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def]
  exact hasModalEigenvalue_neg_conj_iff
    (hasCompactDispersion_of_superlinear (Fact.out : 0 < T) c μ hω)
    hQ (by simp [hω0]) (fun _ ↦ Iff.rfl) ⟨zero_le_one, le_rfl⟩ z

/-- Hamiltonian `-conj z` eigenvalue symmetry for `bbmOperator c Q μ` whenever `c ≠ 0`. -/
theorem hasModalEigenvalue_bbmOperator_neg_conj_iff {c : ℝ} (hc : c ≠ 0) {Q : C(AddCircle T, ℝ)}
    {μ : ℝ} (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) (z : ℂ) :
    HasModalEigenvalue (bbmOperator c Q μ) (-starRingEnd ℂ z) ↔
      HasModalEigenvalue (bbmOperator c Q μ) z := by
  rw [bbmOperator_def, bbmHomotopy_def]
  refine hasModalEigenvalue_neg_conj_iff (hasCompactDispersion_bbm hc (Fact.out : 0 < T) μ)
    hQ (by simp) (fun ξ ↦ ?_) ⟨zero_le_one, le_rfl⟩ z
  exact div_eq_zero_iff.trans (or_iff_left (by positivity : 1 + ξ ^ 2 ≠ 0))

/-! ### Full Hamiltonian Quartet Symmetry (`-z`, `conj z`, `-conj z`) -/

private theorem odd_apply_zero {f : ℝ → ℝ} (hf : Function.Odd f) : f 0 = 0 := by
  have h := hf 0; simp only [neg_zero] at h; linarith

/-- **Floquet negation symmetry (`(μ, z) ↦ (-μ, -z)`):** `-z` is an eigenvalue at `-μ` iff `z` is
an eigenvalue at `μ`. -/
theorem hasModalEigenvalue_neg_neg_floquet_iff {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {μ τ : ℝ}
    (hdisp : HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ : Function.Odd γ) (hβ : Function.Odd β) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q (-μ) τ) (-z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z := by
  have hz_eq : -z = starRingEnd ℂ (-starRingEnd ℂ z) := by simp
  rw [hz_eq, hasModalEigenvalue_conj_neg_floquet_iff hγ hβ Q μ τ (-starRingEnd ℂ z),
    hasModalEigenvalue_neg_conj_iff hdisp hQ (odd_apply_zero hγ) hβ0 hτ z]

/-- **Periodic negation symmetry (`z ↦ -z` at `μ = 0`).** -/
theorem hasModalEigenvalue_neg_zero_floquet_iff {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {τ : ℝ}
    (hdisp : HasCompactDispersion γ β T 0)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ : Function.Odd γ) (hβ : Function.Odd β) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) (-z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) z := by
  simpa using hasModalEigenvalue_neg_neg_floquet_iff hdisp hQ hγ hβ hβ0 hτ z

/-- **Full Hamiltonian quartet closure at `μ = 0` (periodic boundary conditions).** -/
theorem hasModalEigenvalue_quartet_zero_floquet {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {τ : ℝ}
    (hdisp : HasCompactDispersion γ β T 0)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ : Function.Odd γ) (hβ : Function.Odd β) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) z) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) (-z) ∧
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) (starRingEnd ℂ z) ∧
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q 0 τ) (-starRingEnd ℂ z) :=
  ⟨(hasModalEigenvalue_neg_zero_floquet_iff hdisp hQ hγ hβ hβ0 hτ z).mpr hz,
    (hasModalEigenvalue_conj_zero_floquet_iff hγ hβ Q τ z).mpr hz,
    (hasModalEigenvalue_neg_conj_iff hdisp hQ (odd_apply_zero hγ) hβ0 hτ z).mpr hz⟩

/-- **Antiperiodic negation symmetry (`z ↦ -z` at `μ = 1 / 2`).** -/
theorem hasModalEigenvalue_neg_half_floquet_iff {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {τ : ℝ}
    (hdisp : HasCompactDispersion γ β T (1 / 2))
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ : Function.Odd γ) (hβ : Function.Odd β) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) (-z) ↔
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) z := by
  have hz_eq : -z = starRingEnd ℂ (-starRingEnd ℂ z) := by simp
  rw [hz_eq, hasModalEigenvalue_conj_half_floquet_iff hγ hβ Q τ (-starRingEnd ℂ z),
    hasModalEigenvalue_neg_conj_iff hdisp hQ (odd_apply_zero hγ) hβ0 hτ z]

/-- **Full Hamiltonian quartet closure at `μ = 1 / 2` (antiperiodic boundary conditions).** -/
theorem hasModalEigenvalue_quartet_half_floquet {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {τ : ℝ}
    (hdisp : HasCompactDispersion γ β T (1 / 2))
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ : Function.Odd γ) (hβ : Function.Odd β) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) z) :
    HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) (-z) ∧
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) (starRingEnd ℂ z) ∧
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q (1 / 2) τ) (-starRingEnd ℂ z) :=
  ⟨(hasModalEigenvalue_neg_half_floquet_iff hdisp hQ hγ hβ hβ0 hτ z).mpr hz,
    (hasModalEigenvalue_conj_half_floquet_iff hγ hβ Q τ z).mpr hz,
    (hasModalEigenvalue_neg_conj_iff hdisp hQ (odd_apply_zero hγ) hβ0 hτ z).mpr hz⟩

/-- **Bloch–Floquet union conjugation closure across `μ ∈ (-1 / 2, 1 / 2]`.** -/
theorem exists_floquet_hasModalEigenvalue_conj_iff {γ β : ℝ → ℝ} (hγ : Function.Odd γ)
    (hβ : Function.Odd β) (Q : C(AddCircle T, ℝ)) (τ : ℝ) (z : ℂ) :
    (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (starRingEnd ℂ z)) ↔
      ∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z := by
  have hforward : ∀ w : ℂ,
      (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) w) →
      ∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (starRingEnd ℂ w) := by
    rintro w ⟨μ, hμ, hw⟩
    rcases eq_or_lt_of_le hμ.2 with rfl | hlt
    · exact ⟨1 / 2, ⟨by norm_num, le_rfl⟩,
        (hasModalEigenvalue_conj_half_floquet_iff hγ hβ Q τ w).mpr hw⟩
    · exact ⟨-μ, ⟨by linarith, by linarith [hμ.1]⟩,
        (hasModalEigenvalue_conj_neg_floquet_iff hγ hβ Q μ τ w).mpr hw⟩
  exact ⟨fun h ↦ by simpa using hforward (starRingEnd ℂ z) h, hforward z⟩

/-- **Full Hamiltonian quartet closure across the Floquet union `μ ∈ (-1 / 2, 1 / 2]`.** -/
theorem quartet_of_exists_floquet_hasModalEigenvalue {γ β : ℝ → ℝ} {Q : C(AddCircle T, ℝ)} {τ : ℝ}
    (hdisp : ∀ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), HasCompactDispersion γ β T μ)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ))
    (hγ : Function.Odd γ) (hβ : Function.Odd β) (hβ0 : ∀ ξ : ℝ, β ξ = 0 ↔ ξ = 0)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) z) :
    (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (-z)) ∧
      (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (starRingEnd ℂ z)) ∧
      (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (-starRingEnd ℂ z)) := by
  have hconj := (exists_floquet_hasModalEigenvalue_conj_iff hγ hβ Q τ z).mpr hz
  have hneg_conj : ∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (-starRingEnd ℂ z) := by
    obtain ⟨μ, hμ, hμz⟩ := hz
    exact ⟨μ, hμ,
      (hasModalEigenvalue_neg_conj_iff (hdisp μ hμ) hQ (odd_apply_zero hγ) hβ0 hτ z).mpr hμz⟩
  have hneg : ∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      HasModalEigenvalue (generalDispersiveHomotopy γ β Q μ τ) (-z) := by
    simpa using (exists_floquet_hasModalEigenvalue_conj_iff hγ hβ Q τ (-starRingEnd ℂ z)).mpr
      hneg_conj
  exact ⟨hneg, hconj, hneg_conj⟩

/-- Full Hamiltonian quartet closure across `μ ∈ (-1 / 2, 1 / 2]` for `dispersiveHamiltonianOp`. -/
theorem quartet_of_exists_floquet_dispersiveHamiltonianOp {ω : ℝ → ℝ} {c : ℝ}
    {Q : C(AddCircle T, ℝ)} (hω_odd : Function.Odd ω)
    (hω_sup : Tendsto (fun ξ : ℝ ↦ |ω ξ| / |ξ|) (cocompact ℝ) atTop)
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) {z : ℂ}
    (hz : ∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) z) :
    (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) (-z)) ∧
      (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) (starRingEnd ℂ z)) ∧
      (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (dispersiveHamiltonianOp ω c Q μ) (-starRingEnd ℂ z)) := by
  have hγ : Function.Odd (fun ξ : ℝ ↦ ω ξ + c * ξ) := fun ξ ↦ by dsimp; rw [hω_odd ξ]; ring
  have hβ : Function.Odd (id : ℝ → ℝ) := fun _ ↦ rfl
  simp_rw [dispersiveHamiltonianOp_def, dispersiveHamiltonianHomotopy_def] at hz ⊢
  exact quartet_of_exists_floquet_hasModalEigenvalue
    (fun μ _ ↦ hasCompactDispersion_of_superlinear (Fact.out : 0 < T) c μ hω_sup)
    hQ hγ hβ (fun _ ↦ Iff.rfl) ⟨zero_le_one, le_rfl⟩ hz

/-- Full Hamiltonian quartet closure across `μ ∈ (-1 / 2, 1 / 2]` for `bbmOperator` (`c ≠ 0`). -/
theorem quartet_of_exists_floquet_bbmOperator {c : ℝ} (hc : c ≠ 0) {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (potentialComplex Q : AddCircle T → ℂ)) {z : ℂ}
    (hz : ∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), HasModalEigenvalue (bbmOperator c Q μ) z) :
    (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), HasModalEigenvalue (bbmOperator c Q μ) (-z)) ∧
      (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (bbmOperator c Q μ) (starRingEnd ℂ z)) ∧
      (∃ μ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        HasModalEigenvalue (bbmOperator c Q μ) (-starRingEnd ℂ z)) := by
  have hγ : Function.Odd (fun ξ : ℝ ↦ c * ξ) := fun ξ ↦ by dsimp; ring
  have hβ : Function.Odd (fun ξ : ℝ ↦ ξ / (1 + ξ ^ 2)) := fun ξ ↦ by dsimp; simp [neg_div]
  simp_rw [bbmOperator_def, bbmHomotopy_def] at hz ⊢
  refine quartet_of_exists_floquet_hasModalEigenvalue
    (fun μ _ ↦ hasCompactDispersion_bbm hc (Fact.out : 0 < T) μ)
    hQ hγ hβ (fun ξ ↦ ?_) ⟨zero_le_one, le_rfl⟩ hz
  exact div_eq_zero_iff.trans (or_iff_left (by positivity : 1 + ξ ^ 2 ≠ 0))

end ContinuityAndSymmetry

end Papers.arxiv_2410_19113
