module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v2), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.StarSpectralStd

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.NumberTheory.Real.Irrational

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-!
# Spectral Representation via Pseudo-Eigenfunctions on Irrational-Length Star Networks

This module formalizes Section 5.4 (`\label{prop-Riesz_1}`, tex L1223--1245) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) for `starAltOperator L hL D kMinus` (`Ã`)
under standard Lean axioms.

## Main declarations

* Irrational-length positive-branch characterization & simplicity (`1 ≤ D < N`, `kMinus ≠ 0`):
  `Papers.arxiv_2407_06661.starPseudoMode`,
  `Papers.arxiv_2407_06661.starPseudoMode_mem_domain_and_eigen`,
  `Papers.arxiv_2407_06661.starAltOperator_eigenvector_pos_eq_w22Sin`,
  `Papers.arxiv_2407_06661.sin_mul_ne_zero_of_starAltOperator_eigenvector_pos`,
  `Papers.arxiv_2407_06661.component_ne_zero_of_starAltOperator_eigenvector_pos`,
  `Papers.arxiv_2407_06661.cos_mul_ne_zero_of_starAltOperator_eigenvector_pos_two`,
  `Papers.arxiv_2407_06661.starAltOperator_eigenspace_pos_le_one`,
  `Papers.arxiv_2407_06661.exists_eigenvector_starAltOperator_pos_iff_cot`, and
  `Papers.arxiv_2407_06661.eq_smul_starPseudoMode_of_starAltOperator_eigenvector_pos`.
* Negative-`kMinus` counterexample to `\label{prop-Riesz_1}` (`N = 2, D = 1, L = ![1, √2]`):
  `Papers.arxiv_2407_06661.irrTwoLengths`, `Papers.arxiv_2407_06661.kreinFreq`,
  `Papers.arxiv_2407_06661.kreinKMinus`, `Papers.arxiv_2407_06661.kreinNullMode`,
  `Papers.arxiv_2407_06661.starWeightedInner_kreinNullMode_self`,
  `Papers.arxiv_2407_06661.kreinOrthWitness`,
  `Papers.arxiv_2407_06661.inner_kreinOrthWitness_eigenvector_eq_zero`,
  `Papers.arxiv_2407_06661.not_dense_span_eigenvectors_starAltOperator_krein`,
  `Papers.arxiv_2407_06661.not_isRieszBasis_eigenvectors_starAltOperator_krein`,
  `Papers.arxiv_2407_06661.exists_harmonic_eigenvector_starAltOperator_irrTwo`,
  `Papers.arxiv_2407_06661.exists_neg_eigenvector_starAltOperator_irrTwo`, and
  `Papers.arxiv_2407_06661.eigenvalue_pos_of_starAltOperator_pos_kMinus`.
* Repaired `\label{prop-Riesz_1}` for `0 < kMinus`:
  `Papers.arxiv_2407_06661.starWeightEquiv`,
  `Papers.arxiv_2407_06661.starWeightedSymOperator`,
  `Papers.arxiv_2407_06661.isFormalAdjoint_starWeightedSymOperator`,
  `Papers.arxiv_2407_06661.exists_isResolventAt_zero_isCompactOperator_starWeightedSymOperator`,
  `Papers.arxiv_2407_06661.isSelfAdjoint_and_hasCompactResolvent_starWeightedSymOperator`,
  `Papers.arxiv_2407_06661.exists_hilbertBasis_eigenvectors_starWeightedSymOperator`,
  `Papers.arxiv_2407_06661.exists_rieszBasis_starAltOperator_of_pos`, and
  `Papers.arxiv_2407_06661.prop_riesz_1_starAltOperator_irrational`.

## Source correspondence

* Section 5.4 (`\label{prop-Riesz_1}`, L1223--1245): irrational-length simplicity, cotangent
  dispersion relation, `kMinus < 0` Krein-null counterexample, and `0 < kMinus` Riesz basis.

## Formalization Notes

* Proposition `\label{prop-Riesz_1}` omits `0 < kMinus` (and when `kMinus < 0`, omits negative
  and zero eigenvalues `λ ≤ 0`). On `L = ![1, √2]`, a Krein-null eigenfunction occurs at
  `kreinKMinus < 0`, making real eigenfunctions of `Ã` non-dense in `StarL2`.
* Line 1229 claims `cos(√λ L_l) ≠ 0` for all `1 ≤ l ≤ N`; this holds for `N = 2` (proved here)
  but not for `N ≥ 3` (remaining edges can cancel in Kirchhoff balance). Simplicity and the
  cotangent dispersion relation hold for all `1 ≤ D < N` using only `sin(√λ L_l) ≠ 0`.
-/

/-! ### 1. Ambient `L²` properties, trigonometric norm, and weighted symmetry -/

private lemma separableSpace_starL2 {N : ℕ} (L : Fin N → ℝ) : SeparableSpace (StarL2 L) := by
  have hnt : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hs : ∀ j : Fin N, SeparableSpace (EdgeL2 (L j)) := fun j ↦
    let _ : SecondCountableTopology (EdgeL2 (L j)) :=
      MeasureTheory.Lp.SecondCountableTopology (X := ℝ) (E := ℝ)
        (μ := volume.restrict (Ioo 0 (L j))) (p := 2)
    inferInstance
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeL2 (L j))).symm
  exact e.surjective.denseRange.separableSpace e.continuous

private lemma not_finiteDimensional_starL2 {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) : ¬ FiniteDimensional ℝ (StarL2 L) := by
  let j₀ : Fin N := ⟨0, hN⟩
  set L₀ : ℝ := L j₀
  have hL₀ : 0 < L₀ := hL j₀
  let I : ℕ → Set ℝ := fun n ↦ Ioo (L₀ / 2 ^ (n + 1)) (L₀ / 2 ^ n)
  let c : ℕ → ℝ := fun n ↦ Real.sqrt (2 ^ (n + 1) / L₀)
  have hI_sub : ∀ n : ℕ, I n ⊆ Ioo 0 L₀ := fun n x hx ↦
    ⟨lt_trans (by positivity) hx.1,
      lt_of_lt_of_le hx.2 (div_le_self hL₀.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))⟩
  have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := by
    have hlt : ∀ {m n : ℕ}, m < n → Disjoint (I m) (I n) := fun {m n} hmn ↦
      Set.disjoint_left.mpr fun x hxm hxn ↦ by
        have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hmn)
        have hle := div_le_div_of_nonneg_left hL₀.le (by positivity) hpow
        linarith [hxm.1, hxn.2]
    intro m n hmn
    rcases lt_trichotomy m n with h | rfl | h
    · exact hlt h
    · exact absurd rfl hmn
    · exact (hlt h).symm
  have hmemLp : ∀ n : ℕ,
      MemLp ((I n).indicator fun _ : ℝ ↦ c n) 2 (volume.restrict (Ioo 0 L₀)) := fun n ↦
    MemLp.of_bound (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable (c n)
      (Filter.Eventually.of_forall fun x ↦ by
        have hc : 0 ≤ c n := Real.sqrt_nonneg _
        by_cases hx : x ∈ I n <;> simp [hx, abs_of_nonneg hc, hc])
  let f : ℕ → EdgeL2 L₀ := fun n ↦ (hmemLp n).toLp ((I n).indicator fun _ : ℝ ↦ c n)
  let v : ℕ → StarL2 L := fun n ↦
    WithLp.toLp 2 (fun j : Fin N ↦ if h : j = j₀ then h ▸ f n else 0)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n
    rw [inner_starL2_eq_sum, Finset.sum_eq_single j₀]
    · simp only [v, dite_true, inner_edgeL2_eq_setIntegral]
      have hae : (fun x : ℝ ↦ (f m : ℝ → ℝ) x * (f n : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo 0 L₀)]
          fun x ↦ (I m).indicator (fun _ ↦ c m) x * (I n).indicator (fun _ ↦ c n) x := by
        filter_upwards [(hmemLp m).coeFn_toLp, (hmemLp n).coeFn_toLp] with x hxm hxn
        rw [hxm, hxn]
      rw [integral_congr_ae hae]
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte]
        have hmul : (fun x : ℝ ↦ (I m).indicator (fun _ ↦ c m) x *
            (I m).indicator (fun _ ↦ c m) x) = (I m).indicator (fun _ ↦ c m ^ 2) := by
          ext x; by_cases hx : x ∈ I m <;> simp [hx, sq]
        rw [hmul, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (hI_sub m),
          setIntegral_const, Measure.real, Real.volume_Ioo]
        have hdiff : L₀ / 2 ^ m - L₀ / 2 ^ (m + 1) = L₀ / 2 ^ (m + 1) := by
          rw [pow_succ]; field_simp; ring
        rw [hdiff, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
          Real.sq_sqrt (by positivity)]
        field_simp [hL₀.ne']
      · simp only [hmn, ↓reduceIte]
        have hzero : (fun x : ℝ ↦ (I m).indicator (fun _ ↦ c m) x *
            (I n).indicator (fun _ ↦ c n) x) = fun _ ↦ 0 := by
          ext x; by_cases hxm : x ∈ I m
          · simp [hxm, Set.disjoint_left.mp (hI_disj hmn) hxm]
          · simp [hxm]
        rw [hzero, MeasureTheory.integral_zero]
    · intro j _ hj; simp [v, hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  exact not_finiteDimensional_of_orthonormal_nat horth

private lemma nontrivial_starL2 {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    Nontrivial (StarL2 L) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact not_finiteDimensional_starL2 hN hL inferInstance

/-- Exact `L²` norm squared of `edgeValueL2 L (w1pSin hL ω)` on `(0, L)` for `ω ≠ 0`. -/
theorem norm_edgeValueL2_w1pSin_sq {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0) :
    ‖edgeValueL2 L (w1pSin hL ω)‖ ^ 2 = (2 * ω * L - Real.sin (2 * ω * L)) / (4 * ω) := by
  rw [← real_inner_self_eq_norm_sq, inner_edgeL2_eq_setIntegral]
  have hae : (fun x : ℝ ↦ (edgeValueL2 L (w1pSin hL ω) : ℝ → ℝ) x *
        (edgeValueL2 L (w1pSin hL ω) : ℝ → ℝ) x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.sin (ω * x) ^ 2 := by
    filter_upwards [edgeValueL2_w1pSin_ae hL ω] with x hx; rw [hx, sq]
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le]
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * ω * x) / (4 * ω)
  have hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt F (Real.sin (ω * x) ^ 2) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ω * t) / (4 * ω))
        (Real.cos (2 * ω * x) / 2) x := by
      refine (((Real.hasDerivAt_sin (2 * ω * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 * ω))).div_const (4 * ω)).congr_deriv ?_
      field_simp [hω]; ring
    refine (((hasDerivAt_id x).div_const 2).sub h2).congr_deriv ?_
    rw [Real.sin_sq_eq_half_sub, mul_assoc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      0 L)]
  simp only [F, zero_div, mul_zero, Real.sin_zero, sub_zero]
  field_simp [hω]; ring

/-- `edgeValueL2 L (w1pSin hL ω)` is nonzero whenever `0 < L` and `ω ≠ 0`. -/
theorem edgeValueL2_w1pSin_ne_zero {L : ℝ} (hL : 0 < L) {ω : ℝ} (hω : ω ≠ 0) :
    edgeValueL2 L (w1pSin hL ω) ≠ 0 := fun h0 ↦ by
  have h1 : w1pSin hL ω = 0 := ext_edgeValueL2 (h0.trans (map_zero (edgeValueL2 L)).symm)
  have h2 : w22Sin hL ω = 0 := edgeH2ToH1_injective L (by rw [edgeH2ToH1_w22Sin, h1, map_zero])
  have h3 := congrArg (edgeH2DerivTrace0 hL) h2
  rw [edgeH2DerivTrace0_w22Sin, map_zero] at h3
  exact hω h3

private lemma sum_twoPhaseConductivity_mul {N : ℕ} (D : ℕ) (kMinus : ℝ) (f : Fin N → ℝ) :
    ∑ j : Fin N, twoPhaseConductivity D kMinus j * f j =
      (∑ j : Fin N with j.val < D, f j) + kMinus * ∑ j : Fin N with D ≤ j.val, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D)]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]) ?_
  rw [Finset.mul_sum]
  have hf : Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < D) =
      Finset.univ.filter (fun j : Fin N ↦ D ≤ j.val) := by ext j; simp [not_lt]
  rw [hf]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hge : ¬ j.val < D := not_lt.mpr (Finset.mem_filter.mp hj).2
    simp [hge]

private lemma starDirichletFormConst_pos_ge {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) (u : StarH10 L hL) :
    let LMax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ L
    (min 1 kMinus / (1 + LMax ^ 2)) * ‖u‖ ^ 2 ≤
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u u := by
  intro LMax
  have hL_le : ∀ j : Fin N, L j ≤ LMax := fun j ↦ Finset.le_sup' L (Finset.mem_univ j)
  let kMin : ℝ := min 1 kMinus
  have hkMin_pos : 0 < kMin := lt_min zero_lt_one hkM
  have hsum_le : kMin * ∑ j : Fin N, ‖edgeDerivL2 (L j) (u.1 j)‖ ^ 2 ≤
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u u := by
    rw [starDirichletFormConst_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [twoPhaseConductivity_apply]
    split_ifs <;> [exact min_le_left 1 kMinus; exact min_le_right 1 kMinus]
  have hden_pos : (0 : ℝ) < 1 + LMax ^ 2 := by positivity
  calc (kMin / (1 + LMax ^ 2)) * ‖u‖ ^ 2
      ≤ (kMin / (1 + LMax ^ 2)) *
          ((1 + LMax ^ 2) * ∑ j : Fin N, ‖edgeDerivL2 (L j) (u.1 j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_starH10_sq_le_sum_edgeDerivL2_sq hL_le u) (by positivity)
    _ = kMin * ∑ j : Fin N, ‖edgeDerivL2 (L j) (u.1 j)‖ ^ 2 := by field_simp [hden_pos.ne']
    _ ≤ starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u u := hsum_le

/-- The weighted form `(Ã ψ, φ)_k` equals `⟪A ψ, φ⟫_{L²}` for `ψ, φ ∈ D(Ã)`. -/
theorem starWeightedInner_starAltOperator_eq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (ψ φ : (starAltOperator L hL D kMinus).domain) :
    starWeightedInner L D kMinus (starAltOperator L hL D kMinus ψ) (φ : StarL2 L) =
      ⟪starStdOperator L hL D kMinus
        ⟨ψ.1, le_of_eq ((starAltOperator_domain L hL D kMinus).trans
          (starStdOperator_domain L hL D kMinus).symm) ψ.2⟩,
        (φ : StarL2 L)⟫_ℝ := by
  rw [starWeightedInner_apply, inner_starL2_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starAltOperator_apply_coe_eq, starStdOperator_apply_coe_eq, inner_neg_left, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, mul_neg]

/-- `starAltOperator` is formally symmetric with respect to `starWeightedInner L D kMinus`. -/
theorem starWeightedInner_starAltOperator_symm {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (ψ φ : (starAltOperator L hL D kMinus).domain) :
    starWeightedInner L D kMinus (starAltOperator L hL D kMinus ψ) (φ : StarL2 L) =
      starWeightedInner L D kMinus (ψ : StarL2 L) (starAltOperator L hL D kMinus φ) := by
  let ψStd : (starStdOperator L hL D kMinus).domain :=
    ⟨ψ.1, le_of_eq ((starAltOperator_domain L hL D kMinus).trans
      (starStdOperator_domain L hL D kMinus).symm) ψ.2⟩
  let φStd : (starStdOperator L hL D kMinus).domain :=
    ⟨φ.1, le_of_eq ((starAltOperator_domain L hL D kMinus).trans
      (starStdOperator_domain L hL D kMinus).symm) φ.2⟩
  have hsym := isFormalAdjoint_starStdOperator L hL D kMinus ψStd φStd
  have hcomm1 : ⟪(ψ : StarL2 L), starStdOperator L hL D kMinus φStd⟫_ℝ =
      ⟪starStdOperator L hL D kMinus φStd, (ψ : StarL2 L)⟫_ℝ := real_inner_comm _ _
  have hcomm2 : starWeightedInner L D kMinus (starAltOperator L hL D kMinus φ) (ψ : StarL2 L) =
      starWeightedInner L D kMinus (ψ : StarL2 L) (starAltOperator L hL D kMinus φ) := by
    rw [starWeightedInner_apply, starWeightedInner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  exact (starWeightedInner_starAltOperator_eq ψ φ).trans
    (hsym.trans (hcomm1.trans ((starWeightedInner_starAltOperator_eq φ ψ).symm.trans hcomm2)))

/-! ### 2. Irrational-length positive-branch characterization and simplicity (Section 5.4) -/

/-- Explicit trigonometric pseudo-eigenfunction ansatz (L1238) on a star network with `1 ≤ N`:
`j ↦ (sin(ω L_{N-1}) / sin(ω L_j)) • w22Sin (hL j) ω`. -/
def starPseudoModeH2 {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (ω : ℝ) : StarH2Hat L :=
  fun j ↦ (Real.sin (ω * L ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) / Real.sin (ω * L j)) •
    w22Sin (hL j) ω

/-- `StarL2` realization of `starPseudoModeH2`. -/
def starPseudoMode {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (ω : ℝ) : StarL2 L :=
  starH2HatToL2 L (starPseudoModeH2 hN hL ω)

@[simp]
theorem starPseudoMode_apply {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (ω : ℝ) (j : Fin N) :
    starPseudoMode hN hL ω j =
      (Real.sin (ω * L ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) / Real.sin (ω * L j)) •
        edgeValueL2 (L j) (w1pSin (hL j) ω) := by
  dsimp [starPseudoMode]
  rw [starH2HatToL2_apply]
  dsimp [starPseudoModeH2]
  rw [map_smul, edgeH2ToH1_w22Sin, map_smul]

/-- When `sin(ω L_j) ≠ 0` for all `j` and the cotangent dispersion equation holds,
`starPseudoMode hN hL ω` is a nonzero eigenfunction of `starAltOperator` with eigenvalue
`ω ^ 2`. -/
theorem starPseudoMode_mem_domain_and_eigen {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ}
    (hL : ∀ j : Fin N, 0 < L j) (D : ℕ) (kMinus ω : ℝ) (hω : ω ≠ 0)
    (hsin : ∀ j : Fin N, Real.sin (ω * L j) ≠ 0)
    (hcot : (∑ j : Fin N with j.val < D, Real.cot (ω * L j)) +
      kMinus * (∑ j : Fin N with D ≤ j.val, Real.cot (ω * L j)) = 0) :
    ∃ hmem : starPseudoMode hN hL ω ∈ (starAltOperator L hL D kMinus).domain,
      starPseudoMode hN hL ω ≠ 0 ∧
        starAltOperator L hL D kMinus ⟨starPseudoMode hN hL ω, hmem⟩ =
          (ω ^ 2) • starPseudoMode hN hL ω := by
  let jLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  let sLast : ℝ := Real.sin (ω * L jLast)
  have hH10 : starH2HatToH1Hat L (starPseudoModeH2 hN hL ω) ∈ starH10Submodule L hL := by
    refine mem_starH10Submodule_iff.mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · have htr : ∀ l : Fin N, edgeTraceL (hL l)
          (starH2HatToH1Hat L (starPseudoModeH2 hN hL ω) l) = sLast := fun l ↦ by
        rw [starH2HatToH1Hat_apply]; dsimp [starPseudoModeH2]
        rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTraceL_w1pSin, smul_eq_mul,
          div_mul_cancel₀ _ (hsin l)]
      exact (htr i).trans (htr j).symm
    · rw [starH2HatToH1Hat_apply]; dsimp [starPseudoModeH2]
      rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTrace0_w1pSin, smul_zero]
  have hKirch : ∑ j : Fin N, twoPhaseConductivity D kMinus j *
      edgeH2DerivTraceL (hL j) (starPseudoModeH2 hN hL ω j) = 0 := by
    have hterm : ∀ j : Fin N, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) (starPseudoModeH2 hN hL ω j) =
        (sLast * ω) * (twoPhaseConductivity D kMinus j * Real.cot (ω * L j)) := fun j ↦ by
      dsimp [starPseudoModeH2]
      rw [map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, Real.cot_eq_cos_div_sin]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_twoPhaseConductivity_mul, hcot, mul_zero]
  have hmem : starPseudoMode hN hL ω ∈ (starAltOperator L hL D kMinus).domain := by
    rw [starAltOperator_domain]
    exact starH2HatToL2_mem_starOperatorDomainSubmodule hH10 hKirch
  refine ⟨hmem, fun h0 ↦ ?_, PiLp.ext fun j ↦ ?_⟩
  · have hj := congrArg (fun x : StarL2 L ↦ x jLast) h0
    rw [starPseudoMode_apply, div_self (hsin jLast), one_smul, PiLp.zero_apply] at hj
    exact edgeValueL2_w1pSin_ne_zero (hL jLast) hω hj
  · have hmem' : starH2HatToL2 L (starPseudoModeH2 hN hL ω) ∈
        (starAltOperator L hL D kMinus).domain := hmem
    change starAltOperator L hL D kMinus ⟨starH2HatToL2 L (starPseudoModeH2 hN hL ω), hmem'⟩ j =
      ((ω ^ 2) • starPseudoMode hN hL ω) j
    rw [starAltOperator_apply_of_lift, PiLp.smul_apply, starPseudoMode_apply]
    dsimp [starPseudoModeH2]
    rw [map_smul, edgeSecondDerivL2_w22Sin, neg_smul, smul_neg, neg_neg, smul_comm]

/-- Every positive-eigenvalue eigenvector `ψ` of `starAltOperator` at `lam > 0` (`ω = √lam`)
has sinusoidal edge representation `U j = α j • w22Sin (hL j) ω` satisfying central continuity
and Kirchhoff flux balance. -/
theorem starAltOperator_eigenvector_pos_eq_w22Sin {N : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j : Fin N, 0 < L j} {D : ℕ} {kMinus lam : ℝ} (hlam : 0 < lam)
    (ψ : (starAltOperator L hL D kMinus).domain)
    (heig : starAltOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) :
    let ω : ℝ := Real.sqrt lam
    let ψ' : starOperatorDomainSubmodule L hL D kMinus :=
      ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩
    let U : StarH2Hat L := starOperatorLift ψ'
    let α : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / ω
    (∀ j : Fin N, U j = α j • w22Sin (hL j) ω) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j = α j • edgeValueL2 (L j) (w1pSin (hL j) ω)) ∧
      (∀ i j : Fin N, α i * Real.sin (ω * L i) = α j * Real.sin (ω * L j)) ∧
      (∑ j : Fin N, twoPhaseConductivity D kMinus j * (α j * Real.cos (ω * L j)) = 0) := by
  intro ω ψ' U α
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  obtain ⟨hH10L, hH100⟩ := mem_starH10Submodule_iff.mp (starOperatorLift_mem_starH10 ψ')
  have hU_eq : ∀ j : Fin N, U j = α j • w22Sin (hL j) ω := fun j ↦ by
    refine eq_smul_w22Sin_of_edgeTrace0_eq_zero (hL j) hω_ne ?_ ?_
    · have hj := congrArg (fun x : StarL2 L ↦ x j) heig
      change starAltOperator L hL D kMinus ψ j = (lam • (ψ : StarL2 L)) j at hj
      have hR : (ψ : StarL2 L) j = edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := by
        rw [← starH2HatToL2_starOperatorLift ψ', starH2HatToL2_apply]
      rw [starAltOperator_apply_coe_eq, PiLp.smul_apply, hR, ← Real.sq_sqrt hlam.le] at hj
      change -(edgeSecondDerivL2 (L j) (U j)) =
        (ω ^ 2) • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) at hj
      rw [neg_eq_iff_eq_neg, ← neg_smul] at hj
      exact hj
    · simpa [U, starH2HatToH1Hat_apply] using hH100 j
  have hψ_eq : ∀ j : Fin N, (ψ : StarL2 L) j = α j • edgeValueL2 (L j) (w1pSin (hL j) ω) :=
    fun j ↦ by
      rw [← starH2HatToL2_starOperatorLift ψ', starH2HatToL2_apply]
      change edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) = _
      rw [hU_eq j, map_smul, map_smul, edgeH2ToH1_w22Sin]
  have hcont : ∀ i j : Fin N, α i * Real.sin (ω * L i) = α j * Real.sin (ω * L j) := fun i j ↦ by
    have hij := hH10L i j
    simp only [starH2HatToH1Hat_apply] at hij
    change edgeTraceL (hL i) (edgeH2ToH1 (L i) (U i)) =
      edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) at hij
    have htr : ∀ k : Fin N, edgeTraceL (hL k) (edgeH2ToH1 (L k) (α k • w22Sin (hL k) ω)) =
        α k * Real.sin (ω * L k) := fun k ↦ by
      rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTraceL_w1pSin, smul_eq_mul]
    rw [hU_eq i, hU_eq j, htr i, htr j] at hij
    exact hij
  have hkirch : ∑ j : Fin N,
      twoPhaseConductivity D kMinus j * (α j * Real.cos (ω * L j)) = 0 := by
    have hk : ∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) = 0 :=
      starOperatorLift_kirchhoff ψ'
    have hterm : ∀ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) =
        ω * (twoPhaseConductivity D kMinus j * (α j * Real.cos (ω * L j))) := fun j ↦ by
      rw [hU_eq j, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hk
    exact (mul_eq_zero.mp hk).resolve_left hω_ne
  exact ⟨hU_eq, hψ_eq, hcont, hkirch⟩

private lemma exists_alpha_ne_zero_of_eigenvector_pos {N D : ℕ} {L : Fin N → ℝ}
    {hL : ∀ j : Fin N, 0 < L j} {kMinus lam : ℝ} (hlam : 0 < lam)
    {ψ : (starAltOperator L hL D kMinus).domain} (hψ_ne : (ψ : StarL2 L) ≠ 0)
    (heig : starAltOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) :
    ∃ m : Fin N, edgeH2DerivTrace0 (hL m) (starOperatorLift
      ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩ m) / Real.sqrt lam ≠ 0 := by
  obtain ⟨_, hψ_eq, _, _⟩ := starAltOperator_eigenvector_pos_eq_w22Sin hlam ψ heig
  dsimp only at hψ_eq
  by_contra hall; push Not at hall
  exact hψ_ne (PiLp.ext fun i ↦ by rw [hψ_eq i, hall i, zero_smul, PiLp.zero_apply])

/-- Under pairwise irrational length ratios (`L i / L j ∉ ℚ` for `i ≠ j`) and `kMinus ≠ 0`,
every nonzero eigenvector of `starAltOperator` at `lam > 0` (`ω = √lam`) satisfies
`sin(ω L_j) ≠ 0` on every edge `j`. -/
theorem sin_mul_ne_zero_of_starAltOperator_eigenvector_pos {N D : ℕ}
    {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam)
    {ψ : (starAltOperator L hL D kMinus).domain} (hψ_ne : (ψ : StarL2 L) ≠ 0)
    (heig : starAltOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) (j : Fin N) :
    Real.sin (Real.sqrt lam * L j) ≠ 0 := by
  set ω : ℝ := Real.sqrt lam
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  obtain ⟨_, _, hcont, hkirch⟩ := starAltOperator_eigenvector_pos_eq_w22Sin hlam ψ heig
  dsimp only at hcont hkirch
  let α : Fin N → ℝ := fun i ↦ edgeH2DerivTrace0 (hL i)
    (starOperatorLift ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩ i) / ω
  obtain ⟨m, hm_ne⟩ := exists_alpha_ne_zero_of_eigenvector_pos hlam hψ_ne heig
  intro hsin_j
  by_cases hmj : m = j
  · subst hmj
    have hα_other : ∀ i : Fin N, i ≠ m → α i = 0 := fun i him ↦ by
      have hi : α i * Real.sin (ω * L i) = α m * Real.sin (ω * L m) := hcont i m
      rw [hsin_j, mul_zero, mul_eq_zero] at hi
      exact hi.resolve_right fun hsin_i ↦
        not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hirr him) hω_ne ⟨hsin_i, hsin_j⟩
    have hsum_single :
        twoPhaseConductivity D kMinus m * (α m * Real.cos (ω * L m)) = 0 := by
      rw [← hkirch, Finset.sum_eq_single m]
      · intro i _ him
        have hi : α i = 0 := hα_other i him
        dsimp [α, ω] at hi
        rw [hi, zero_mul, mul_zero]
      · intro hm_univ; exact absurd (Finset.mem_univ m) hm_univ
    have hk_nz : twoPhaseConductivity D kMinus m ≠ 0 := by
      rw [twoPhaseConductivity_apply]; split_ifs <;> [exact one_ne_zero; exact hkM]
    have hcos_m : Real.cos (ω * L m) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hsum_single).resolve_left hk_nz)).resolve_left hm_ne
    have hs := Real.cos_sq_add_sin_sq (ω * L m)
    rw [hcos_m, hsin_j] at hs; linarith
  · have hm : α m * Real.sin (ω * L m) = α j * Real.sin (ω * L j) := hcont m j
    rw [hsin_j, mul_zero, mul_eq_zero] at hm
    exact not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hirr hmj) hω_ne
      ⟨hm.resolve_left hm_ne, hsin_j⟩

/-- Every component of a nonzero positive-eigenvalue eigenvector of `starAltOperator` is nonzero
under pairwise irrational length ratios and `kMinus ≠ 0`. -/
theorem component_ne_zero_of_starAltOperator_eigenvector_pos {N D : ℕ}
    {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam)
    {ψ : (starAltOperator L hL D kMinus).domain} (hψ_ne : (ψ : StarL2 L) ≠ 0)
    (heig : starAltOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) (j : Fin N) :
    (ψ : StarL2 L) j ≠ 0 := by
  set ω : ℝ := Real.sqrt lam
  obtain ⟨_, hψ_eq, hcont, _⟩ := starAltOperator_eigenvector_pos_eq_w22Sin hlam ψ heig
  dsimp only at hψ_eq hcont
  obtain ⟨m, hm_ne⟩ := exists_alpha_ne_zero_of_eigenvector_pos hlam hψ_ne heig
  have hsin := sin_mul_ne_zero_of_starAltOperator_eigenvector_pos hL hirr hkM hlam hψ_ne heig
  have hαj : edgeH2DerivTrace0 (hL j) (starOperatorLift
      ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩ j) / ω ≠ 0 := fun hα0 ↦ by
    have hmj := hcont m j
    change _ = (edgeH2DerivTrace0 (hL j) (starOperatorLift
      ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩ j) / ω) *
        Real.sin (ω * L j) at hmj
    rw [hα0, zero_mul] at hmj
    exact mul_ne_zero hm_ne (hsin m) hmj
  rw [hψ_eq j]
  exact smul_ne_zero hαj (edgeValueL2_w1pSin_ne_zero (hL j) (Real.sqrt_pos.mpr hlam).ne')

/-- For `N = 2` (`D = 1`), `cos(√lam * L j) ≠ 0` also holds on both edges for every nonzero
positive-eigenvalue eigenvector of `starAltOperator` under irrational length ratios. -/
theorem cos_mul_ne_zero_of_starAltOperator_eigenvector_pos_two {L : Fin 2 → ℝ}
    (hL : ∀ j : Fin 2, 0 < L j)
    (hirr : ∀ ⦃i j : Fin 2⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam)
    {ψ : (starAltOperator L hL 1 kMinus).domain} (hψ_ne : (ψ : StarL2 L) ≠ 0)
    (heig : starAltOperator L hL 1 kMinus ψ = lam • (ψ : StarL2 L)) (j : Fin 2) :
    Real.cos (Real.sqrt lam * L j) ≠ 0 := by
  set ω : ℝ := Real.sqrt lam
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  obtain ⟨_, _, hcont, hkirch⟩ := starAltOperator_eigenvector_pos_eq_w22Sin hlam ψ heig
  dsimp only at hcont hkirch
  let α : Fin 2 → ℝ := fun i ↦ edgeH2DerivTrace0 (hL i)
    (starOperatorLift ⟨ψ.1, le_of_eq (starAltOperator_domain L hL 1 kMinus) ψ.2⟩ i) / ω
  have hsin := sin_mul_ne_zero_of_starAltOperator_eigenvector_pos hL hirr hkM hlam hψ_ne heig
  obtain ⟨m, hm_ne⟩ := exists_alpha_ne_zero_of_eigenvector_pos hlam hψ_ne heig
  have hα_ne : ∀ i : Fin 2, α i ≠ 0 := fun i hα0 ↦ by
    have hm : α m * Real.sin (ω * L m) = α i * Real.sin (ω * L i) := hcont m i
    rw [hα0, zero_mul] at hm
    exact mul_ne_zero hm_ne (hsin m) hm
  have hkirch2 : α 0 * Real.cos (ω * L 0) + kMinus * (α 1 * Real.cos (ω * L 1)) = 0 := by
    simpa [Fin.sum_univ_two] using hkirch
  intro hcos_j
  fin_cases j <;> dsimp at hcos_j
  · rw [hcos_j, mul_zero, zero_add] at hkirch2
    have hcos1 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hkirch2).resolve_left hkM)).resolve_left (hα_ne 1)
    exact not_cos_eq_zero_and_cos_eq_zero_of_div_notMem_rat (hirr (by decide : (0 : Fin 2) ≠ 1))
      hω_ne ⟨hcos_j, hcos1⟩
  · rw [hcos_j, mul_zero, mul_zero, add_zero] at hkirch2
    have hcos0 := (mul_eq_zero.mp hkirch2).resolve_left (hα_ne 0)
    exact not_cos_eq_zero_and_cos_eq_zero_of_div_notMem_rat (hirr (by decide : (0 : Fin 2) ≠ 1))
      hω_ne ⟨hcos0, hcos_j⟩

/-- **Simplicity of positive eigenvalues (L1230)**: under irrational length ratios, `1 ≤ D < N`,
and `kMinus ≠ 0`, every positive eigenvalue `lam > 0` of `starAltOperator` is simple. -/
theorem starAltOperator_eigenspace_pos_le_one {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam)
    {ψ₁ ψ₂ : (starAltOperator L hL D kMinus).domain} (hψ₂_ne : (ψ₂ : StarL2 L) ≠ 0)
    (heig₁ : starAltOperator L hL D kMinus ψ₁ = lam • (ψ₁ : StarL2 L))
    (heig₂ : starAltOperator L hL D kMinus ψ₂ = lam • (ψ₂ : StarL2 L)) :
    ∃ c : ℝ, (ψ₁ : StarL2 L) = c • (ψ₂ : StarL2 L) := by
  set ω : ℝ := Real.sqrt lam
  obtain ⟨_, hψ₁_eq, _, _⟩ := starAltOperator_eigenvector_pos_eq_w22Sin hlam ψ₁ heig₁
  obtain ⟨_, hψ₂_eq, _, _⟩ := starAltOperator_eigenvector_pos_eq_w22Sin hlam ψ₂ heig₂
  dsimp only at hψ₁_eq hψ₂_eq
  let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  let α₁ : ℝ := edgeH2DerivTrace0 (hL j₀) (starOperatorLift
    ⟨ψ₁.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ₁.2⟩ j₀) / ω
  let α₂ : ℝ := edgeH2DerivTrace0 (hL j₀) (starOperatorLift
    ⟨ψ₂.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ₂.2⟩ j₀) / ω
  have hα₂_ne : α₂ ≠ 0 := fun h0 ↦ by
    have hj : (ψ₂ : StarL2 L) j₀ = α₂ • edgeValueL2 (L j₀) (w1pSin (hL j₀) ω) := hψ₂_eq j₀
    rw [h0, zero_smul] at hj
    exact component_ne_zero_of_starAltOperator_eigenvector_pos hL hirr hkM hlam hψ₂_ne heig₂ j₀ hj
  let c : ℝ := α₁ / α₂
  refine ⟨c, sub_eq_zero.mp ?_⟩
  let φ : (starAltOperator L hL D kMinus).domain := ψ₁ - c • ψ₂
  have hφ_eig : starAltOperator L hL D kMinus φ = lam • (φ : StarL2 L) := by
    change (starAltOperator L hL D kMinus).toFun (ψ₁ - c • ψ₂) = lam • (φ : StarL2 L)
    rw [LinearMap.map_sub, LinearMap.map_smul]
    change starAltOperator L hL D kMinus ψ₁ - c • starAltOperator L hL D kMinus ψ₂ =
      lam • ((ψ₁ : StarL2 L) - c • (ψ₂ : StarL2 L))
    rw [heig₁, heig₂, smul_sub, smul_comm lam c]
  have hφ_j₀ : (φ : StarL2 L) j₀ = 0 := by
    change (ψ₁ : StarL2 L) j₀ - c • (ψ₂ : StarL2 L) j₀ = 0
    have h1 : (ψ₁ : StarL2 L) j₀ = α₁ • edgeValueL2 (L j₀) (w1pSin (hL j₀) ω) := hψ₁_eq j₀
    have h2 : (ψ₂ : StarL2 L) j₀ = α₂ • edgeValueL2 (L j₀) (w1pSin (hL j₀) ω) := hψ₂_eq j₀
    rw [h1, h2, smul_smul, div_mul_cancel₀ α₁ hα₂_ne, sub_self]
  by_contra hne
  exact component_ne_zero_of_starAltOperator_eigenvector_pos hL hirr hkM hlam hne hφ_eig j₀ hφ_j₀

/-- Positive eigenvalue characterization (L1235--1236) under irrational length ratios:
`lam > 0` (`ω = √lam`) is an eigenvalue of `starAltOperator` iff `sin(ω L_j) ≠ 0` for all `j`
and `∑_{j < D} cot(ω L_j) + kMinus * ∑_{D ≤ j} cot(ω L_j) = 0`. -/
theorem exists_eigenvector_starAltOperator_pos_iff_cot {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam) :
    (∃ ψ : (starAltOperator L hL D kMinus).domain, (ψ : StarL2 L) ≠ 0 ∧
      starAltOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) ↔
      (∀ j : Fin N, Real.sin (Real.sqrt lam * L j) ≠ 0) ∧
        (∑ j : Fin N with j.val < D, Real.cot (Real.sqrt lam * L j)) +
          kMinus * (∑ j : Fin N with D ≤ j.val, Real.cot (Real.sqrt lam * L j)) = 0 := by
  set ω : ℝ := Real.sqrt lam
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  constructor
  · rintro ⟨ψ, hψ_ne, heig⟩
    have hsin := sin_mul_ne_zero_of_starAltOperator_eigenvector_pos hL hirr hkM hlam hψ_ne heig
    refine ⟨hsin, ?_⟩
    obtain ⟨_, hψ_eq, hcont, hkirch⟩ := starAltOperator_eigenvector_pos_eq_w22Sin hlam ψ heig
    dsimp only at hψ_eq hcont hkirch
    let α : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (starOperatorLift
      ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩ j) / ω
    let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
    set c : ℝ := α j₀ * Real.sin (ω * L j₀)
    have hc_ne : c ≠ 0 := by
      refine mul_ne_zero (fun h0 ↦ ?_) (hsin j₀)
      have hj : (ψ : StarL2 L) j₀ = α j₀ • edgeValueL2 (L j₀) (w1pSin (hL j₀) ω) := hψ_eq j₀
      rw [h0, zero_smul] at hj
      exact component_ne_zero_of_starAltOperator_eigenvector_pos hL hirr hkM hlam hψ_ne heig j₀ hj
    have hα_cot : ∀ j : Fin N, α j * Real.cos (ω * L j) = c * Real.cot (ω * L j) := fun j ↦ by
      have hj : α j * Real.sin (ω * L j) = c := hcont j j₀
      have hsj : Real.sin (ω * L j) ≠ 0 := hsin j
      rw [Real.cot_eq_cos_div_sin, ← hj]; field_simp [hsj]
    change ∑ j : Fin N, twoPhaseConductivity D kMinus j * (α j * Real.cos (ω * L j)) = 0 at hkirch
    simp_rw [hα_cot, show ∀ j : Fin N, twoPhaseConductivity D kMinus j *
        (c * Real.cot (ω * L j)) = c * (twoPhaseConductivity D kMinus j * Real.cot (ω * L j))
      from fun j ↦ by ring, ← Finset.mul_sum, sum_twoPhaseConductivity_mul, mul_eq_zero] at hkirch
    exact hkirch.resolve_left hc_ne
  · rintro ⟨hsin, hcot⟩
    obtain ⟨hmem, hne, heig⟩ := starPseudoMode_mem_domain_and_eigen (lt_of_lt_of_le hD hDN.le)
      hL D kMinus ω hω_ne hsin hcot
    exact ⟨⟨starPseudoMode (lt_of_lt_of_le hD hDN.le) hL ω, hmem⟩, hne,
      by simpa [hω_sq] using heig⟩

/-- Under irrational length ratios, every nonzero positive-eigenvalue eigenvector of
`starAltOperator` is a nonzero scalar multiple of `starPseudoMode hN hL (Real.sqrt lam)`. -/
theorem eq_smul_starPseudoMode_of_starAltOperator_eigenvector_pos {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus lam : ℝ} (hkM : kMinus ≠ 0) (hlam : 0 < lam)
    {ψ : (starAltOperator L hL D kMinus).domain} (hψ_ne : (ψ : StarL2 L) ≠ 0)
    (heig : starAltOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) :
    ∃ α : ℝ, α ≠ 0 ∧
      (ψ : StarL2 L) = α • starPseudoMode (lt_of_lt_of_le hD hDN.le) hL (Real.sqrt lam) := by
  have hN : 1 ≤ N := lt_of_lt_of_le hD hDN.le
  obtain ⟨hsin, hcot⟩ :=
    (exists_eigenvector_starAltOperator_pos_iff_cot hD hDN hL hirr hkM hlam).mp ⟨ψ, hψ_ne, heig⟩
  obtain ⟨hmem, hne, heig_m⟩ := starPseudoMode_mem_domain_and_eigen hN hL D kMinus
    (Real.sqrt lam) (Real.sqrt_pos.mpr hlam).ne' hsin hcot
  rw [Real.sq_sqrt hlam.le] at heig_m
  obtain ⟨α, hα⟩ := starAltOperator_eigenspace_pos_le_one hD hDN hL hirr hkM hlam hne heig heig_m
  exact ⟨α, fun h0 ↦ hψ_ne (by simpa [h0] using hα), hα⟩

/-! ### 3. Counterexample to Proposition `\ref{prop-Riesz_1}` when `kMinus < 0` -/

/-- Two-edge irrational-ratio lengths `L = ![1, √2]`. -/
def irrTwoLengths : Fin 2 → ℝ := ![1, Real.sqrt 2]

/-- Both edges of `irrTwoLengths` have strictly positive length. -/
theorem irrTwoLengths_pos : ∀ j : Fin 2, 0 < irrTwoLengths j := fun j ↦ by
  fin_cases j <;> simp [irrTwoLengths]

/-- Every pair of distinct edges in `irrTwoLengths` has irrational length ratio. -/
theorem irrTwoLengths_irr :
    ∀ ⦃i j : Fin 2⦄, i ≠ j → irrTwoLengths i / irrTwoLengths j ∉ Set.range ((↑) : ℚ → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rintro ⟨q, hq⟩
    change (q : ℝ) = 1 / Real.sqrt 2 at hq
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      rw [h0, Rat.cast_zero] at hq
      exact one_div_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' hq.symm
    exact irrational_sqrt_two ⟨q⁻¹, by rw [Rat.cast_inv, hq, one_div, inv_inv]⟩
  · rintro ⟨q, hq⟩; simp only [irrTwoLengths] at hq
    exact irrational_sqrt_two ⟨q, by simpa using hq⟩
  · exact absurd rfl hij

/-- Existence of a Krein-null frequency `ω₀ ∈ (π / 2, 3π / 4)` for `L = ![1, √2]`:
`sin(2 √2 ω₀) = √2 sin(2 ω₀)` with `√2 ω₀ ∈ (π / 2, π)`, nonvanishing sines, and negative
cosines on both edges. -/
theorem exists_kreinNull_freq :
    ∃ ω₀ ∈ Ioo (Real.pi / 2) (3 * Real.pi / 4),
      Real.sin (2 * Real.sqrt 2 * ω₀) = Real.sqrt 2 * Real.sin (2 * ω₀) ∧
        Real.sin ω₀ ≠ 0 ∧ Real.cos ω₀ < 0 ∧
        Real.sqrt 2 * ω₀ ∈ Ioo (Real.pi / 2) Real.pi ∧
        Real.sin (Real.sqrt 2 * ω₀) ≠ 0 ∧ Real.cos (Real.sqrt 2 * ω₀) < 0 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsin_neg : Real.sin (Real.sqrt 2 * Real.pi) < 0 := by
    rw [show Real.sqrt 2 * Real.pi = (Real.sqrt 2 * Real.pi - Real.pi) + Real.pi by ring,
      Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hsqrt2_gt])
      (by nlinarith [Real.pi_pos, hsqrt2_lt])
  let a : ℝ := Real.pi / 2
  let b : ℝ := Real.pi / Real.sqrt 2
  have hab : a ≤ b := (div_lt_div_of_pos_left Real.pi_pos hsqrt2_pos (by linarith)).le
  have hb_lt : b < 3 * Real.pi / 4 := by
    rw [div_lt_div_iff₀ hsqrt2_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [Real.pi_pos, hsqrt2_gt]
  let f : ℝ → ℝ := fun ω ↦ Real.sin (2 * Real.sqrt 2 * ω) - Real.sqrt 2 * Real.sin (2 * ω)
  have hcont : ContinuousOn f (Icc a b) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).continuousOn
  have hfa : f a < 0 := by
    have ha1 : 2 * Real.sqrt 2 * a = Real.sqrt 2 * Real.pi := by dsimp [a]; ring
    have ha2 : 2 * a = Real.pi := by dsimp [a]; ring
    simp only [f, ha1, ha2, Real.sin_pi, mul_zero, sub_zero]
    exact hsin_neg
  have hfb : 0 < f b := by
    have h1 : 2 * Real.sqrt 2 * b = 2 * Real.pi := by dsimp [b]; field_simp [hsqrt2_pos.ne']
    have h2 : 2 * b = Real.sqrt 2 * Real.pi := by
      dsimp [b]; rw [mul_div_assoc', div_eq_iff hsqrt2_pos.ne']
      calc 2 * Real.pi = (Real.sqrt 2 * Real.sqrt 2) * Real.pi := by
            rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        _ = Real.sqrt 2 * Real.pi * Real.sqrt 2 := by ring
    simp only [f, h1, h2, Real.sin_two_pi, zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hsqrt2_pos hsin_neg)
  obtain ⟨ω₀, hω₀_mem, hω₀_eq⟩ := intermediate_value_Ioo hab hcont ⟨hfa, hfb⟩
  have hω₀_gt : Real.pi / 2 < ω₀ := hω₀_mem.1
  have hω₀_lt : ω₀ < Real.pi / Real.sqrt 2 := hω₀_mem.2
  have h2ω₀_mem : Real.sqrt 2 * ω₀ ∈ Ioo (Real.pi / 2) Real.pi :=
    ⟨by nlinarith [Real.pi_pos, hsqrt2_gt, hω₀_gt], (lt_div_iff₀' hsqrt2_pos).mp hω₀_lt⟩
  refine ⟨ω₀, ⟨hω₀_gt, lt_trans hω₀_lt hb_lt⟩, sub_eq_zero.mp hω₀_eq,
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hω₀_gt])
      (by linarith [Real.pi_pos, hω₀_lt, hb_lt])).ne',
    Real.cos_neg_of_pi_div_two_lt_of_lt hω₀_gt (by linarith [Real.pi_pos, hω₀_lt, hb_lt]),
    h2ω₀_mem,
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, h2ω₀_mem.1]) h2ω₀_mem.2).ne',
    Real.cos_neg_of_pi_div_two_lt_of_lt h2ω₀_mem.1 (by linarith [Real.pi_pos, h2ω₀_mem.2])⟩

/-- Distinguished frequency `ω₀ ∈ (π / 2, 3π / 4)` producing a Krein-null eigenmode. -/
def kreinFreq : ℝ := exists_kreinNull_freq.choose

/-- Distinguished negative conductivity `kMinus < 0` matched to `kreinFreq`. -/
def kreinKMinus : ℝ :=
  -(Real.cos kreinFreq / Real.sin kreinFreq) /
    (Real.cos (Real.sqrt 2 * kreinFreq) / Real.sin (Real.sqrt 2 * kreinFreq))

/-- `kreinFreq ∈ (π / 2, 3π / 4)`. -/
theorem kreinFreq_mem_Ioo : kreinFreq ∈ Ioo (Real.pi / 2) (3 * Real.pi / 4) :=
  exists_kreinNull_freq.choose_spec.1

/-- `kreinKMinus < 0`. -/
theorem kreinKMinus_neg : kreinKMinus < 0 := by
  have hs := exists_kreinNull_freq.choose_spec
  have hmem1 : kreinFreq ∈ Ioo (Real.pi / 2) (3 * Real.pi / 4) := kreinFreq_mem_Ioo
  have hmem2 : Real.sqrt 2 * kreinFreq ∈ Ioo (Real.pi / 2) Real.pi := hs.2.2.2.2.1
  have h1 : 0 < Real.sin kreinFreq := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos, hmem1.1]) (by linarith [Real.pi_pos, hmem1.2])
  have h2 : 0 < Real.sin (Real.sqrt 2 * kreinFreq) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos, hmem2.1]) hmem2.2
  dsimp [kreinKMinus]
  exact div_neg_of_pos_of_neg (neg_pos.mpr (div_neg_of_neg_of_pos hs.2.2.2.1 h1))
    (div_neg_of_neg_of_pos hs.2.2.2.2.2.2 h2)

private lemma kreinNullMode_mem_and_eigen :
    ∃ hmem : starPseudoMode (by decide : 1 ≤ 2) irrTwoLengths_pos kreinFreq ∈
        (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus).domain,
      starPseudoMode (by decide : 1 ≤ 2) irrTwoLengths_pos kreinFreq ≠ 0 ∧
        starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus
            ⟨starPseudoMode (by decide : 1 ≤ 2) irrTwoLengths_pos kreinFreq, hmem⟩ =
          (kreinFreq ^ 2) • starPseudoMode (by decide : 1 ≤ 2) irrTwoLengths_pos kreinFreq := by
  have hs := exists_kreinNull_freq.choose_spec
  have hω_pos : 0 < kreinFreq := by linarith [Real.pi_pos, kreinFreq_mem_Ioo.1]
  have hsin0 : Real.sin kreinFreq ≠ 0 := hs.2.2.1
  have hsin1 : Real.sin (Real.sqrt 2 * kreinFreq) ≠ 0 := hs.2.2.2.2.2.1
  have hcos1 : Real.cos (Real.sqrt 2 * kreinFreq) ≠ 0 := hs.2.2.2.2.2.2.ne
  have hsin : ∀ j : Fin 2, Real.sin (kreinFreq * irrTwoLengths j) ≠ 0 := fun j ↦ by
    fin_cases j
    · simpa [irrTwoLengths] using hsin0
    · change Real.sin (kreinFreq * Real.sqrt 2) ≠ 0
      rw [mul_comm]; exact hsin1
  have hcot : (∑ j : Fin 2 with j.val < 1, Real.cot (kreinFreq * irrTwoLengths j)) +
      kreinKMinus * (∑ j : Fin 2 with 1 ≤ j.val, Real.cot (kreinFreq * irrTwoLengths j)) = 0 := by
    rw [show Finset.univ.filter (fun j : Fin 2 ↦ j.val < 1) = {0} by decide,
      show Finset.univ.filter (fun j : Fin 2 ↦ 1 ≤ j.val) = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [irrTwoLengths, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      Real.cot_eq_cos_div_sin, kreinKMinus]
    rw [mul_comm kreinFreq (Real.sqrt 2)]
    field_simp [hsin0, hsin1, hcos1]; ring
  exact starPseudoMode_mem_domain_and_eigen (by decide) irrTwoLengths_pos 1 kreinKMinus
    kreinFreq hω_pos.ne' hsin hcot

/-- Explicit Krein-null eigenfunction `ψ₀ ∈ D(Ã)` on `L = ![1, √2]` at `kMinus = kreinKMinus < 0`
and eigenvalue `kreinFreq ^ 2`. -/
def kreinNullMode :
    (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus).domain :=
  ⟨starPseudoMode (by decide : 1 ≤ 2) irrTwoLengths_pos kreinFreq,
    kreinNullMode_mem_and_eigen.choose⟩

theorem kreinNullMode_ne_zero : (kreinNullMode : StarL2 irrTwoLengths) ≠ 0 :=
  kreinNullMode_mem_and_eigen.choose_spec.1

theorem starAltOperator_kreinNullMode :
    starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus kreinNullMode =
      (kreinFreq ^ 2) • (kreinNullMode : StarL2 irrTwoLengths) :=
  kreinNullMode_mem_and_eigen.choose_spec.2

/-- `kreinNullMode` has vanishing indefinite weighted self-product `(ψ₀, ψ₀)_k = 0`. -/
theorem starWeightedInner_kreinNullMode_self :
    starWeightedInner irrTwoLengths 1 kreinKMinus
      (kreinNullMode : StarL2 irrTwoLengths) (kreinNullMode : StarL2 irrTwoLengths) = 0 := by
  have hs := exists_kreinNull_freq.choose_spec
  have hω_ne : kreinFreq ≠ 0 :=
    (by linarith [Real.pi_pos, kreinFreq_mem_Ioo.1] : 0 < kreinFreq).ne'
  rw [starWeightedInner_apply, Fin.sum_univ_two]
  have hk0 : twoPhaseConductivity 1 kreinKMinus (0 : Fin 2) = 1 := by simp
  have hk1 : twoPhaseConductivity 1 kreinKMinus (1 : Fin 2) = kreinKMinus := by simp
  rw [hk0, hk1, one_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h0 : ‖(kreinNullMode : StarL2 irrTwoLengths) 0‖ ^ 2 =
      (Real.sin (Real.sqrt 2 * kreinFreq) / Real.sin kreinFreq) ^ 2 *
        ((2 * kreinFreq - Real.sin (2 * kreinFreq)) / (4 * kreinFreq)) := by
    change ‖starPseudoMode (by decide : 1 ≤ 2) irrTwoLengths_pos kreinFreq 0‖ ^ 2 = _
    rw [starPseudoMode_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_edgeValueL2_w1pSin_sq (irrTwoLengths_pos 0) hω_ne]
    simp [irrTwoLengths, mul_comm kreinFreq (Real.sqrt 2)]
  have h1 : ‖(kreinNullMode : StarL2 irrTwoLengths) 1‖ ^ 2 =
      (2 * Real.sqrt 2 * kreinFreq - Real.sin (2 * Real.sqrt 2 * kreinFreq)) /
        (4 * kreinFreq) := by
    change ‖starPseudoMode (by decide : 1 ≤ 2) irrTwoLengths_pos kreinFreq 1‖ ^ 2 = _
    have hdiv : Real.sin (kreinFreq * irrTwoLengths ⟨2 - 1, by decide⟩) /
        Real.sin (kreinFreq * irrTwoLengths 1) = 1 :=
      div_self (by
        change Real.sin (kreinFreq * Real.sqrt 2) ≠ 0
        rw [mul_comm]; exact hs.2.2.2.2.2.1)
    rw [starPseudoMode_apply, hdiv, one_smul,
      norm_edgeValueL2_w1pSin_sq (irrTwoLengths_pos 1) hω_ne]
    have hm : 2 * kreinFreq * irrTwoLengths 1 = 2 * Real.sqrt 2 * kreinFreq := by
      simp [irrTwoLengths]; ring
    rw [hm]
  have hsin1 : Real.sin kreinFreq ≠ 0 := hs.2.2.1
  have hsin2 : Real.sin (Real.sqrt 2 * kreinFreq) ≠ 0 := hs.2.2.2.2.2.1
  have hcos2 : Real.cos (Real.sqrt 2 * kreinFreq) ≠ 0 := hs.2.2.2.2.2.2.ne
  have h2sin : Real.sin (2 * Real.sqrt 2 * kreinFreq) =
      Real.sqrt 2 * Real.sin (2 * kreinFreq) := hs.2.1
  have hdouble1 : Real.sin (2 * kreinFreq) = 2 * Real.sin kreinFreq * Real.cos kreinFreq :=
    Real.sin_two_mul kreinFreq
  have hdouble2 : Real.sin (2 * Real.sqrt 2 * kreinFreq) =
      2 * Real.sin (Real.sqrt 2 * kreinFreq) * Real.cos (Real.sqrt 2 * kreinFreq) := by
    rw [mul_assoc, Real.sin_two_mul]
  have hprod : Real.sin (Real.sqrt 2 * kreinFreq) * Real.cos (Real.sqrt 2 * kreinFreq) =
      Real.sqrt 2 * (Real.sin kreinFreq * Real.cos kreinFreq) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [← mul_assoc, ← hdouble2, h2sin, hdouble1]; ring
  rw [h0, h1, h2sin, hdouble1]
  calc (Real.sin (Real.sqrt 2 * kreinFreq) / Real.sin kreinFreq) ^ 2 *
        ((2 * kreinFreq - 2 * Real.sin kreinFreq * Real.cos kreinFreq) / (4 * kreinFreq)) +
      kreinKMinus * ((2 * Real.sqrt 2 * kreinFreq -
        Real.sqrt 2 * (2 * Real.sin kreinFreq * Real.cos kreinFreq)) / (4 * kreinFreq))
      = ((2 * kreinFreq - 2 * Real.sin kreinFreq * Real.cos kreinFreq) / (4 * kreinFreq)) *
          ((Real.sin (Real.sqrt 2 * kreinFreq) /
            (Real.sin kreinFreq ^ 2 * Real.cos (Real.sqrt 2 * kreinFreq))) *
            (Real.sin (Real.sqrt 2 * kreinFreq) * Real.cos (Real.sqrt 2 * kreinFreq) -
              Real.sqrt 2 * (Real.sin kreinFreq * Real.cos kreinFreq))) := by
        dsimp [kreinKMinus]; field_simp [hω_ne, hsin1, hsin2, hcos2]; ring
    _ = 0 := by rw [hprod, sub_self, mul_zero, mul_zero]

/-- Nonzero vector `g := (j ↦ k_j • ψ₀_j)` orthogonal to all real eigenfunctions of `Ã` at
`kMinus = kreinKMinus < 0`. -/
def kreinOrthWitness : StarL2 irrTwoLengths :=
  WithLp.toLp 2 (fun j : Fin 2 ↦
    twoPhaseConductivity 1 kreinKMinus j • (kreinNullMode : StarL2 irrTwoLengths) j)

/-- `kreinOrthWitness` is nonzero in `StarL2 irrTwoLengths`. -/
theorem kreinOrthWitness_ne_zero : kreinOrthWitness ≠ 0 := fun h0 ↦
  kreinNullMode_ne_zero (PiLp.ext fun j ↦ by
    have hj := congrArg (fun x : StarL2 irrTwoLengths ↦ x j) h0
    simp only [kreinOrthWitness, PiLp.zero_apply] at hj
    have hkj : twoPhaseConductivity 1 kreinKMinus j ≠ 0 := by
      rw [twoPhaseConductivity_apply]; split_ifs <;> [exact one_ne_zero; exact kreinKMinus_neg.ne]
    exact (smul_eq_zero.mp hj).resolve_left hkj)

/-- **Counterexample to Proposition `\ref{prop-Riesz_1}` (orthogonality)**: `kreinOrthWitness ≠ 0`
is `L²`-orthogonal to every real eigenfunction of `starAltOperator` at `kMinus = kreinKMinus`. -/
theorem inner_kreinOrthWitness_eigenvector_eq_zero (lam : ℝ)
    (φ : (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus).domain)
    (heig : starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus φ =
      lam • (φ : StarL2 irrTwoLengths)) :
    ⟪kreinOrthWitness, (φ : StarL2 irrTwoLengths)⟫_ℝ = 0 := by
  have hinner_eq : ⟪kreinOrthWitness, (φ : StarL2 irrTwoLengths)⟫_ℝ =
      starWeightedInner irrTwoLengths 1 kreinKMinus
        (kreinNullMode : StarL2 irrTwoLengths) (φ : StarL2 irrTwoLengths) := by
    rw [inner_starL2_eq_sum, starWeightedInner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪twoPhaseConductivity 1 kreinKMinus j • (kreinNullMode : StarL2 irrTwoLengths) j,
      (φ : StarL2 irrTwoLengths) j⟫_ℝ = _
    rw [inner_smul_left, RCLike.conj_to_real]
  have hsmul_r : ∀ (a : ℝ) (u v : StarL2 irrTwoLengths),
      starWeightedInner irrTwoLengths 1 kreinKMinus u (a • v) =
        a * starWeightedInner irrTwoLengths 1 kreinKMinus u v := fun a u v ↦ by
    rw [starWeightedInner_apply, starWeightedInner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.smul_apply, inner_smul_right]; ring
  rw [hinner_eq]
  by_cases hlam : lam = kreinFreq ^ 2
  · rw [hlam] at heig
    have hω_sq_pos : 0 < kreinFreq ^ 2 :=
      sq_pos_of_pos (by linarith [Real.pi_pos, kreinFreq_mem_Ioo.1])
    obtain ⟨c, hc⟩ := starAltOperator_eigenspace_pos_le_one (D := 1) (N := 2) le_rfl (by omega)
      irrTwoLengths_pos irrTwoLengths_irr kreinKMinus_neg.ne hω_sq_pos kreinNullMode_ne_zero
      heig starAltOperator_kreinNullMode
    rw [hc, hsmul_r, starWeightedInner_kreinNullMode_self, mul_zero]
  · have hsym := starWeightedInner_starAltOperator_symm kreinNullMode φ
    rw [starAltOperator_kreinNullMode, heig, hsmul_r] at hsym
    have hsmul_l : starWeightedInner irrTwoLengths 1 kreinKMinus
          ((kreinFreq ^ 2) • (kreinNullMode : StarL2 irrTwoLengths)) (φ : StarL2 irrTwoLengths) =
        (kreinFreq ^ 2) * starWeightedInner irrTwoLengths 1 kreinKMinus
          (kreinNullMode : StarL2 irrTwoLengths) (φ : StarL2 irrTwoLengths) := by
      rw [starWeightedInner_apply, starWeightedInner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [PiLp.smul_apply, inner_smul_left, RCLike.conj_to_real]; ring
    rw [hsmul_l] at hsym
    exact (mul_eq_zero.mp (by linarith : (kreinFreq ^ 2 - lam) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (Ne.symm hlam))

private def kreinEigenspaceSet : Set (StarL2 irrTwoLengths) :=
  {x | ∃ (lam : ℝ) (φ : (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus).domain),
    (φ : StarL2 irrTwoLengths) = x ∧
      starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus φ =
        lam • (φ : StarL2 irrTwoLengths)}

/-- **Counterexample to Proposition `\ref{prop-Riesz_1}` (non-density)**: the real eigenfunctions
of `starAltOperator` at `kMinus = kreinKMinus < 0` on `L = ![1, √2]` do not span a dense
subspace of `StarL2 irrTwoLengths`. -/
theorem not_dense_span_eigenvectors_starAltOperator_krein :
    ¬ Dense (Submodule.span ℝ {x : StarL2 irrTwoLengths |
      ∃ (lam : ℝ) (φ : (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus).domain),
        (φ : StarL2 irrTwoLengths) = x ∧
          starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus φ =
            lam • (φ : StarL2 irrTwoLengths)} : Set (StarL2 irrTwoLengths)) := by
  intro hdense
  have horth_bot := Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdense)
  have hmem : kreinOrthWitness ∈ (Submodule.span ℝ kreinEigenspaceSet)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hle : Submodule.span ℝ kreinEigenspaceSet ≤
        LinearMap.ker (innerSL ℝ kreinOrthWitness).toLinearMap := by
      rw [Submodule.span_le]
      rintro x ⟨lam, φ, rfl, heig⟩
      exact inner_kreinOrthWitness_eigenvector_eq_zero lam φ heig
    have hu0 : ⟪kreinOrthWitness, u⟫_ℝ = 0 := hle hu
    rwa [real_inner_comm]
  change kreinOrthWitness ∈ (Submodule.span ℝ kreinEigenspaceSet)ᗮ at hmem
  rw [show (Submodule.span ℝ kreinEigenspaceSet)ᗮ = ⊥ from horth_bot, Submodule.mem_bot] at hmem
  exact kreinOrthWitness_ne_zero hmem

/-- **Counterexample to Proposition `\ref{prop-Riesz_1}` (no Riesz basis)**: no family of real
eigenfunctions of `starAltOperator` at `kMinus = kreinKMinus < 0` on `L = ![1, √2]` forms a
Riesz basis of `StarL2 irrTwoLengths`. -/
theorem not_isRieszBasis_eigenvectors_starAltOperator_krein {ι : Type*}
    (v : ι → StarL2 irrTwoLengths) (A B : ℝ)
    (heig : ∀ i : ι, ∃ (lam : ℝ)
      (φ : (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus).domain),
        (φ : StarL2 irrTwoLengths) = v i ∧
          starAltOperator irrTwoLengths irrTwoLengths_pos 1 kreinKMinus φ =
            lam • (φ : StarL2 irrTwoLengths)) :
    ¬ InnerProductSpace.IsRieszBasis ℝ v A B := fun hrb ↦ by
  have hdense := (InnerProductSpace.isRieszBasis_iff.mp hrb).2
  have hsub : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ kreinEigenspaceSet := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (heig i)
  exact not_dense_span_eigenvectors_starAltOperator_krein
    (Dense.mono (SetLike.coe_subset_coe.mpr hsub) hdense)

/-- **Omitted zero-eigenvalue harmonic mode for `kMinus < 0`**: on `irrTwoLengths = ![1, √2]`,
when `kMinus = -√2 < 0`, `λ = 0` is an eigenvalue of `starAltOperator`. -/
theorem exists_harmonic_eigenvector_starAltOperator_irrTwo :
    ∃ ψ : (starAltOperator irrTwoLengths irrTwoLengths_pos 1 (-Real.sqrt 2)).domain,
      (ψ : StarL2 irrTwoLengths) ≠ 0 ∧
        starAltOperator irrTwoLengths irrTwoLengths_pos 1 (-Real.sqrt 2) ψ =
          (0 : ℝ) • (ψ : StarL2 irrTwoLengths) := by
  let a : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 1 / Real.sqrt 2
  let U : StarH2Hat irrTwoLengths := fun j ↦ w22Affine (irrTwoLengths_pos j) (a j) 0
  have hH10 : starH2HatToH1Hat irrTwoLengths U ∈
      starH10Submodule irrTwoLengths irrTwoLengths_pos := by
    refine mem_starH10Submodule_iff.mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · have htr : ∀ l : Fin 2, edgeTraceL (irrTwoLengths_pos l)
          (starH2HatToH1Hat irrTwoLengths U l) = 1 := fun l ↦ by
        rw [starH2HatToH1Hat_apply]; dsimp [U]
        rw [edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, add_zero]
        fin_cases l <;>
          simp [a, irrTwoLengths, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      exact (htr i).trans (htr j).symm
    · rw [starH2HatToH1Hat_apply]; dsimp [U]
      rw [edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine]
  have hKirch : ∑ j : Fin 2, twoPhaseConductivity 1 (-Real.sqrt 2) j *
      edgeH2DerivTraceL (irrTwoLengths_pos j) (U j) = 0 := by
    rw [Fin.sum_univ_two, twoPhaseConductivity_apply, twoPhaseConductivity_apply]; dsimp [U]
    rw [edgeH2DerivTraceL_w22Affine, edgeH2DerivTraceL_w22Affine]
    simp [a]
  have hmem : starH2HatToL2 irrTwoLengths U ∈
      (starAltOperator irrTwoLengths irrTwoLengths_pos 1 (-Real.sqrt 2)).domain := by
    rw [starAltOperator_domain]
    exact starH2HatToL2_mem_starOperatorDomainSubmodule hH10 hKirch
  refine ⟨⟨starH2HatToL2 irrTwoLengths U, hmem⟩, fun h0 ↦ ?_, PiLp.ext fun j ↦ ?_⟩
  · have hj := congrArg (fun x : StarL2 irrTwoLengths ↦ x 0) h0
    rw [starH2HatToL2_apply, PiLp.zero_apply] at hj; dsimp [U] at hj
    rw [edgeH2ToH1_w22Affine] at hj
    have h1 := ext_edgeValueL2 (hj.trans (map_zero (edgeValueL2 (irrTwoLengths 0))).symm)
    have h2 := congrArg (edgeTraceL (irrTwoLengths_pos 0)) h1
    rw [edgeTraceL_w1pAffine, map_zero] at h2
    simp [a, irrTwoLengths] at h2
  · rw [starAltOperator_apply_of_lift, zero_smul, PiLp.zero_apply]; dsimp [U]
    rw [edgeSecondDerivL2_w22Affine, neg_zero]

/-- **Omitted negative-eigenvalue hyperbolic mode for `kMinus < 0`**: on
`irrTwoLengths = ![1, √2]`, for `kMinus = -(coth 1) / (coth √2) < 0`, `λ = -1` is an
eigenvalue of `starAltOperator`. -/
theorem exists_neg_eigenvector_starAltOperator_irrTwo :
    let kMinus : ℝ :=
      -(Real.cosh 1 / Real.sinh 1) / (Real.cosh (Real.sqrt 2) / Real.sinh (Real.sqrt 2))
    kMinus < 0 ∧
      ∃ ψ : (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kMinus).domain,
        (ψ : StarL2 irrTwoLengths) ≠ 0 ∧
          starAltOperator irrTwoLengths irrTwoLengths_pos 1 kMinus ψ =
            (-1 : ℝ) • (ψ : StarL2 irrTwoLengths) := by
  intro kMinus
  have hsinh_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.sinh x := fun {x} hx ↦ by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx), Real.one_lt_exp_iff.mpr hx]
  have hsh1 : 0 < Real.sinh 1 := hsinh_pos one_pos
  have hsh2 : 0 < Real.sinh (Real.sqrt 2) := hsinh_pos (by positivity)
  have hch1 : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hch2 : 0 < Real.cosh (Real.sqrt 2) := Real.cosh_pos (Real.sqrt 2)
  have hk_neg : kMinus < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hch1 hsh1)) (div_pos hch2 hsh2)
  let c : Fin 2 → ℝ := fun j ↦
    if j.val = 0 then (Real.sinh 1)⁻¹ else (Real.sinh (Real.sqrt 2))⁻¹
  let U : StarH2Hat irrTwoLengths := fun j ↦ c j • w22Sinh (irrTwoLengths_pos j) 1
  have hH10 : starH2HatToH1Hat irrTwoLengths U ∈
      starH10Submodule irrTwoLengths irrTwoLengths_pos := by
    refine mem_starH10Submodule_iff.mpr ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · have htr : ∀ l : Fin 2, edgeTraceL (irrTwoLengths_pos l)
          (starH2HatToH1Hat irrTwoLengths U l) = 1 := fun l ↦ by
        rw [starH2HatToH1Hat_apply]; dsimp [U]
        rw [map_smul, edgeH2ToH1_w22Sinh, map_smul, edgeTraceL_w1pSinh, smul_eq_mul, one_mul]
        fin_cases l <;> simp [c, irrTwoLengths, hsh1.ne', hsh2.ne']
      exact (htr i).trans (htr j).symm
    · rw [starH2HatToH1Hat_apply]; dsimp [U]
      rw [map_smul, edgeH2ToH1_w22Sinh, map_smul, edgeTrace0_w1pSinh, smul_zero]
  have hKirch : ∑ j : Fin 2, twoPhaseConductivity 1 kMinus j *
      edgeH2DerivTraceL (irrTwoLengths_pos j) (U j) = 0 := by
    have hc0 : c (0 : Fin 2) = (Real.sinh 1)⁻¹ := by simp [c]
    have hc1 : c (1 : Fin 2) = (Real.sinh (Real.sqrt 2))⁻¹ := by simp [c]
    have hk0 : twoPhaseConductivity 1 kMinus (0 : Fin 2) = 1 := by simp
    have hk1 : twoPhaseConductivity 1 kMinus (1 : Fin 2) = kMinus := by simp
    have hL0 : irrTwoLengths (0 : Fin 2) = 1 := by simp [irrTwoLengths]
    have hL1 : irrTwoLengths (1 : Fin 2) = Real.sqrt 2 := by simp [irrTwoLengths]
    rw [Fin.sum_univ_two]; dsimp [U]
    rw [map_smul, map_smul, edgeH2DerivTraceL_w22Sinh, edgeH2DerivTraceL_w22Sinh,
      smul_eq_mul, smul_eq_mul, hk0, hk1, hc0, hc1, hL0, hL1]
    dsimp [kMinus]; field_simp [hsh1.ne', hsh2.ne', hch2.ne']; ring
  have hmem : starH2HatToL2 irrTwoLengths U ∈
      (starAltOperator irrTwoLengths irrTwoLengths_pos 1 kMinus).domain := by
    rw [starAltOperator_domain]
    exact starH2HatToL2_mem_starOperatorDomainSubmodule hH10 hKirch
  refine ⟨hk_neg, ⟨starH2HatToL2 irrTwoLengths U, hmem⟩, fun h0 ↦ ?_, PiLp.ext fun j ↦ ?_⟩
  · have hj := congrArg (fun x : StarL2 irrTwoLengths ↦ x 0) h0
    rw [starH2HatToL2_apply, PiLp.zero_apply] at hj; dsimp [U] at hj
    rw [map_smul, edgeH2ToH1_w22Sinh, map_smul] at hj
    have hc0 : c 0 ≠ 0 := by simp [c, hsh1.ne']
    have h1 := ext_edgeValueL2
      ((smul_eq_zero.mp hj).resolve_left hc0 |>.trans
        (map_zero (edgeValueL2 (irrTwoLengths 0))).symm)
    have h2 := congrArg (edgeTraceL (irrTwoLengths_pos 0)) h1
    rw [edgeTraceL_w1pSinh, map_zero, one_mul] at h2
    simp [irrTwoLengths, hsh1.ne'] at h2
  · rw [starAltOperator_apply_of_lift, PiLp.smul_apply, starH2HatToL2_apply]; dsimp [U]
    rw [map_smul, edgeSecondDerivL2_w22Sinh, map_smul, edgeH2ToH1_w22Sinh, map_smul,
      one_pow, one_smul, neg_smul, one_smul]

/-- Conversely, when `0 < kMinus` and `1 ≤ D < N`, every real eigenvalue of `starAltOperator` is
strictly positive. -/
theorem eigenvalue_pos_of_starAltOperator_pos_kMinus {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j : Fin N, 0 < L j) {kMinus lam : ℝ} (hkM : 0 < kMinus)
    {ψ : (starAltOperator L hL D kMinus).domain} (hψ_ne : (ψ : StarL2 L) ≠ 0)
    (heig : starAltOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) : 0 < lam := by
  have hpos_w : 0 < starWeightedInner L D kMinus (ψ : StarL2 L) (ψ : StarL2 L) :=
    (forall_starWeightedInner_pos_iff hD hDN hL kMinus).mpr hkM (ψ : StarL2 L) hψ_ne
  let ψStd : (starStdOperator L hL D kMinus).domain :=
    ⟨ψ.1, le_of_eq ((starAltOperator_domain L hL D kMinus).trans
      (starStdOperator_domain L hL D kMinus).symm) ψ.2⟩
  let ψ' : starOperatorDomainSubmodule L hL D kMinus :=
    ⟨ψ.1, le_of_eq (starAltOperator_domain L hL D kMinus) ψ.2⟩
  let u : StarH10 L hL :=
    ⟨starH2HatToH1Hat L (starOperatorLift ψ'), starOperatorLift_mem_starH10 ψ'⟩
  have hu_l2 : starH1HatToL2 L u.1 = (ψ : StarL2 L) := by
    change starH1HatToL2 L (starH2HatToH1Hat L (starOperatorLift ψ')) = (ψ : StarL2 L)
    rw [starH1HatToL2_starH2HatToH1Hat, starH2HatToL2_starOperatorLift]
  have hibp : ⟪starStdOperator L hL D kMinus ψStd, (ψ : StarL2 L)⟫_ℝ =
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u u := by
    conv_lhs => rhs; rw [← hu_l2]
    exact inner_starStdOperator_eq_starDirichletFormConst L hL D kMinus ψStd u
  have hEq : lam * starWeightedInner L D kMinus (ψ : StarL2 L) (ψ : StarL2 L) =
      starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u u := by
    have hlhs : starWeightedInner L D kMinus (starAltOperator L hL D kMinus ψ) (ψ : StarL2 L) =
        lam * starWeightedInner L D kMinus (ψ : StarL2 L) (ψ : StarL2 L) := by
      rw [heig, starWeightedInner_apply, starWeightedInner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [PiLp.smul_apply, inner_smul_left, RCLike.conj_to_real]; ring
    exact hlhs.symm.trans ((starWeightedInner_starAltOperator_eq ψ ψ).trans hibp)
  have hu_ne : u ≠ 0 := fun h0 ↦
    hψ_ne (by rw [← hu_l2, h0, ZeroMemClass.coe_zero, map_zero])
  have ha_ge := starDirichletFormConst_pos_ge (lt_of_lt_of_le hD hDN.le) L hL D hkM u
  have ha_pos : 0 < starDirichletFormConst L hL (twoPhaseConductivity D kMinus) u u :=
    lt_of_lt_of_le (mul_pos (div_pos (lt_min zero_lt_one hkM) (by positivity))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne))) ha_ge
  rw [← hEq] at ha_pos
  exact (mul_pos_iff_of_pos_right hpos_w).mp ha_pos

/-! ### 4. Repaired Proposition `\ref{prop-Riesz_1}` for `0 < kMinus` -/

/-- Positive square-root edge weight `w_j = √k_j` (`1` for `j < D`, `√kMinus` for `D ≤ j`). -/
def starWeight (D : ℕ) (kMinus : ℝ) {N : ℕ} (j : Fin N) : ℝ :=
  if j.val < D then 1 else Real.sqrt kMinus

@[simp]
theorem starWeight_apply (D : ℕ) (kMinus : ℝ) {N : ℕ} (j : Fin N) :
    starWeight D kMinus j = if j.val < D then 1 else Real.sqrt kMinus := (rfl)

theorem starWeight_pos {D : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus) {N : ℕ} (j : Fin N) :
    0 < starWeight D kMinus j := by
  rw [starWeight_apply]; split_ifs <;> positivity

theorem starWeight_sq {D : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus) {N : ℕ} (j : Fin N) :
    starWeight D kMinus j ^ 2 = twoPhaseConductivity D kMinus j := by
  rw [starWeight_apply, twoPhaseConductivity_apply]
  split_ifs <;> [norm_num; exact Real.sq_sqrt hkM.le]

private def starWeightCLM {N : ℕ} (L : Fin N → ℝ) (w : Fin N → ℝ) :
    StarL2 L →L[ℝ] StarL2 L :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin N ↦ w j • x j)
      map_add' := fun x y ↦ PiLp.ext fun j ↦ by simp [smul_add]
      map_smul' := fun c x ↦ PiLp.ext fun j ↦ by simp [smul_comm c] }
    (∑ j : Fin N, |w j|)
    fun x ↦ by
      set M : ℝ := ∑ j : Fin N, |w j|
      have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (w j)
      have hsq : ‖WithLp.toLp 2 (fun j : Fin N ↦ w j • x j)‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
        rw [norm_starL2_sq_eq_sum, mul_pow, norm_starL2_sq_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle := Finset.single_le_sum (fun i _ ↦ abs_nonneg (w i)) (Finset.mem_univ j)
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 2) (sq_nonneg _)
      change ‖WithLp.toLp 2 (fun j : Fin N ↦ w j • x j)‖ ≤ M * ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin N ↦ w j • x j)),
        mul_nonneg hM (norm_nonneg x)]

private theorem starWeightCLM_apply {N : ℕ} (L : Fin N → ℝ) (w : Fin N → ℝ)
    (x : StarL2 L) (j : Fin N) :
    starWeightCLM L w x j = w j • x j := (rfl)

/-- Diagonal Hilbert-space equivalence `W : StarL2 L ≃L[ℝ] StarL2 L` multiplying edge `j` by `1`
for `j < D` and `√kMinus` for `D ≤ j`. -/
def starWeightEquiv {N : ℕ} (L : Fin N → ℝ) (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    StarL2 L ≃L[ℝ] StarL2 L :=
  ContinuousLinearEquiv.equivOfInverse
    (starWeightCLM L (starWeight D kMinus))
    (starWeightCLM L fun j ↦ (starWeight D kMinus j)⁻¹)
    (fun x ↦ PiLp.ext fun j ↦ by
      rw [starWeightCLM_apply, starWeightCLM_apply, smul_smul,
        inv_mul_cancel₀ (starWeight_pos hkM j).ne', one_smul])
    (fun x ↦ PiLp.ext fun j ↦ by
      rw [starWeightCLM_apply, starWeightCLM_apply, smul_smul,
        mul_inv_cancel₀ (starWeight_pos hkM j).ne', one_smul])

@[simp]
theorem starWeightEquiv_apply {N : ℕ} (L : Fin N → ℝ) (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus)
    (x : StarL2 L) (j : Fin N) :
    starWeightEquiv L D hkM x j = starWeight D kMinus j • x j := (rfl)

@[simp]
theorem starWeightEquiv_symm_apply {N : ℕ} (L : Fin N → ℝ) (D : ℕ) {kMinus : ℝ}
    (hkM : 0 < kMinus) (x : StarL2 L) (j : Fin N) :
    (starWeightEquiv L D hkM).symm x j = (starWeight D kMinus j)⁻¹ • x j := (rfl)

theorem inner_starWeightEquiv_eq_starWeightedInner {N : ℕ} (L : Fin N → ℝ) (D : ℕ)
    {kMinus : ℝ} (hkM : 0 < kMinus) (x y : StarL2 L) :
    ⟪starWeightEquiv L D hkM x, starWeightEquiv L D hkM y⟫_ℝ =
      starWeightedInner L D kMinus x y := by
  rw [inner_starL2_eq_sum, starWeightedInner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starWeightEquiv_apply, starWeightEquiv_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← mul_assoc, ← sq, starWeight_sq hkM j]

/-- Conjugated operator `B = W ∘ Ã ∘ W⁻¹` on `StarL2 L` for `0 < kMinus`. -/
def starWeightedSymOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ)
    {kMinus : ℝ} (hkM : 0 < kMinus) : StarL2 L →ₗ.[ℝ] StarL2 L where
  domain := (starAltOperator L hL D kMinus).domain.comap
    ((starWeightEquiv L D hkM).symm : StarL2 L →ₗ[ℝ] StarL2 L)
  toFun :=
    { toFun := fun φ ↦ starWeightEquiv L D hkM
        (starAltOperator L hL D kMinus ⟨(starWeightEquiv L D hkM).symm φ.1, φ.2⟩)
      map_add' := fun φ₁ φ₂ ↦ by
        have hsum : (⟨(starWeightEquiv L D hkM).symm (φ₁ + φ₂).1, (φ₁ + φ₂).2⟩ :
              (starAltOperator L hL D kMinus).domain) =
            ⟨(starWeightEquiv L D hkM).symm φ₁.1, φ₁.2⟩ +
              ⟨(starWeightEquiv L D hkM).symm φ₂.1, φ₂.2⟩ :=
          Subtype.ext (map_add (starWeightEquiv L D hkM).symm φ₁.1 φ₂.1)
        rw [hsum, (starAltOperator L hL D kMinus).map_add, map_add]
      map_smul' := fun c φ ↦ by
        have hsm : (⟨(starWeightEquiv L D hkM).symm (c • φ).1, (c • φ).2⟩ :
              (starAltOperator L hL D kMinus).domain) =
            c • ⟨(starWeightEquiv L D hkM).symm φ.1, φ.2⟩ :=
          Subtype.ext (map_smul (starWeightEquiv L D hkM).symm c φ.1)
        rw [hsm, (starAltOperator L hL D kMinus).map_smul, map_smul]; rfl }

@[simp]
theorem mem_starWeightedSymOperator_domain_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus) {φ : StarL2 L} :
    φ ∈ (starWeightedSymOperator L hL D hkM).domain ↔
      (starWeightEquiv L D hkM).symm φ ∈ (starAltOperator L hL D kMinus).domain := Iff.rfl

theorem starWeightedSymOperator_apply_coe {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus)
    (φ : (starWeightedSymOperator L hL D hkM).domain) :
    starWeightedSymOperator L hL D hkM φ =
      starWeightEquiv L D hkM (starAltOperator L hL D kMinus
        ⟨(starWeightEquiv L D hkM).symm φ.1,
          (mem_starWeightedSymOperator_domain_iff hkM).mp φ.2⟩) := (rfl)

theorem starWeightedSymOperator_eigenvector_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} (hkM : 0 < kMinus)
    (φ : (starWeightedSymOperator L hL D hkM).domain) (lam : ℝ) :
    starWeightedSymOperator L hL D hkM φ = lam • (φ : StarL2 L) ↔
      starAltOperator L hL D kMinus ⟨(starWeightEquiv L D hkM).symm φ.1,
          (mem_starWeightedSymOperator_domain_iff hkM).mp φ.2⟩ =
        lam • (starWeightEquiv L D hkM).symm φ.1 := by
  rw [starWeightedSymOperator_apply_coe]
  exact ⟨fun h ↦ by simpa [map_smul] using congrArg (starWeightEquiv L D hkM).symm h,
    fun h ↦ by simpa [map_smul] using congrArg (starWeightEquiv L D hkM) h⟩

/-- `starWeightedSymOperator` is formally self-adjoint for every `0 < kMinus`. -/
theorem isFormalAdjoint_starWeightedSymOperator {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    (starWeightedSymOperator L hL D hkM).IsFormalAdjoint
      (starWeightedSymOperator L hL D hkM) := by
  intro φ₁ φ₂
  let W := starWeightEquiv L D hkM
  let ψ₁ : (starAltOperator L hL D kMinus).domain :=
    ⟨W.symm φ₁.1, (mem_starWeightedSymOperator_domain_iff hkM).mp φ₁.2⟩
  let ψ₂ : (starAltOperator L hL D kMinus).domain :=
    ⟨W.symm φ₂.1, (mem_starWeightedSymOperator_domain_iff hkM).mp φ₂.2⟩
  have h1 : ⟪starWeightedSymOperator L hL D hkM φ₁, (φ₂ : StarL2 L)⟫_ℝ =
      starWeightedInner L D kMinus (starAltOperator L hL D kMinus ψ₁) ψ₂.1 := by
    rw [starWeightedSymOperator_apply_coe, show (φ₂ : StarL2 L) = W ψ₂.1 from
      (W.apply_symm_apply φ₂.1).symm]
    exact inner_starWeightEquiv_eq_starWeightedInner L D hkM _ _
  have h2 : ⟪(φ₁ : StarL2 L), starWeightedSymOperator L hL D hkM φ₂⟫_ℝ =
      starWeightedInner L D kMinus ψ₁.1 (starAltOperator L hL D kMinus ψ₂) := by
    rw [starWeightedSymOperator_apply_coe, show (φ₁ : StarL2 L) = W ψ₁.1 from
      (W.apply_symm_apply φ₁.1).symm]
    exact inner_starWeightEquiv_eq_starWeightedInner L D hkM _ _
  exact h1.trans ((starWeightedInner_starAltOperator_symm ψ₁ ψ₂).trans h2.symm)

private def starH10SubtypeL {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    StarH10 L hL →L[ℝ] StarH1Hat L :=
  LinearMap.mkContinuous (starH10Submodule L hL).subtype 1 fun u ↦ by
    rw [one_mul, Submodule.coe_subtype, Submodule.norm_coe]

private def starH10ToL2 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    StarH10 L hL →L[ℝ] StarL2 L :=
  (starH1HatToL2 L).comp (starH10SubtypeL L hL)

private lemma isCoercive_starDirichletFormConst_pos {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    IsTCoercive (shiftedBilinearForm
      (starDirichletFormConst L hL (twoPhaseConductivity D kMinus)) (starH10ToL2 L hL) 0) := by
  let LMax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ L
  have hc₀_pos : 0 < min 1 kMinus / (1 + LMax ^ 2) :=
    div_pos (lt_min zero_lt_one hkM) (by positivity)
  refine IsTCoercive.of_apply_right (ContinuousLinearEquiv.refl ℝ (StarH10 L hL)) hc₀_pos
    fun u ↦ ?_
  rw [ContinuousLinearEquiv.refl_apply, shiftedBilinearForm_apply, zero_mul, sub_zero]
  exact starDirichletFormConst_pos_ge hN L hL D hkM u

private lemma weight_sq_alt_eq_std {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j} {D : ℕ}
    {kMinus : ℝ} (hkM : 0 < kMinus) (ψ : (starAltOperator L hL D kMinus).domain) :
    starWeightEquiv L D hkM (starWeightEquiv L D hkM (starAltOperator L hL D kMinus ψ)) =
      starStdOperator L hL D kMinus
        ⟨ψ.1, le_of_eq ((starAltOperator_domain L hL D kMinus).trans
          (starStdOperator_domain L hL D kMinus).symm) ψ.2⟩ := by
  refine PiLp.ext fun j ↦ ?_
  rw [starWeightEquiv_apply, starWeightEquiv_apply, starAltOperator_apply_coe_eq,
    starStdOperator_apply_coe_eq, smul_smul, ← sq, starWeight_sq hkM j, smul_neg]

/-- `0` lies in the resolvent set of `starWeightedSymOperator`, with a compact resolvent operator
`R_B = W ∘ R_A ∘ W`. -/
theorem exists_isResolventAt_zero_isCompactOperator_starWeightedSymOperator {N : ℕ}
    (hN : 1 ≤ N) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ}
    (hkM : 0 < kMinus) :
    ∃ R : StarL2 L →L[ℝ] StarL2 L,
      (starWeightedSymOperator L hL D hkM).IsResolventAt 0 R ∧ IsCompactOperator R := by
  have hT := isCoercive_starDirichletFormConst_pos hN L hL D hkM
  let R_A : StarL2 L →L[ℝ] StarL2 L := tCoerciveResolventCLM hT
  have hR_A : (starStdOperator L hL D kMinus).IsResolventAt 0 R_A := by
    refine isResolventAt_tCoerciveResolventCLM (isFormalAdjoint_starStdOperator L hL D kMinus)
      (fun u g hvar ↦ ?_) hT
    obtain ⟨hu, hAu⟩ := exists_mem_domain_starStdOperator_eq_of_variational L hL D kMinus hkM.ne'
      u g (fun φ ↦ by simpa [starH10ToL2, starH10SubtypeL] using hvar φ)
    have hu' : starH10ToL2 L hL u ∈ (starStdOperator L hL D kMinus).domain := hu
    refine ⟨hu', ?_⟩
    have hsub : (⟨starH10ToL2 L hL u, hu'⟩ : (starStdOperator L hL D kMinus).domain) =
        ⟨starH1HatToL2 L u.1, hu⟩ := rfl
    rw [hsub, hAu, zero_smul, sub_zero]
  have hcomp_A : IsCompactOperator R_A := isCompactOperator_tCoerciveResolventCLM hT
    ((isCompactOperator_starH1HatToL2 hL).comp_clm (starH10SubtypeL L hL))
  let W := starWeightEquiv L D hkM
  let R_B : StarL2 L →L[ℝ] StarL2 L :=
    (W : StarL2 L →L[ℝ] StarL2 L).comp (R_A.comp (W : StarL2 L →L[ℝ] StarL2 L))
  have hdom : ∀ g : StarL2 L, R_B g ∈ (starWeightedSymOperator L hL D hkM).domain := fun g ↦ by
    rw [mem_starWeightedSymOperator_domain_iff]
    change W.symm (W (R_A (W g))) ∈ (starAltOperator L hL D kMinus).domain
    rw [W.symm_apply_apply, starAltOperator_domain, ← starStdOperator_domain]
    exact hR_A.mem_domain (W g)
  have hcomp_B : IsCompactOperator R_B := by
    change IsCompactOperator (⇑(W : StarL2 L →L[ℝ] StarL2 L) ∘
      (⇑R_A ∘ ⇑(W : StarL2 L →L[ℝ] StarL2 L)))
    exact (hcomp_A.comp_clm (W : StarL2 L →L[ℝ] StarL2 L)).clm_comp
      (W : StarL2 L →L[ℝ] StarL2 L)
  refine ⟨R_B, ⟨hdom, fun g ↦ ?_, fun φ ↦ ?_⟩, hcomp_B⟩
  · have hA_eq := hR_A.smul_sub_apply (W g)
    rw [zero_smul, zero_sub] at hA_eq ⊢
    have hsym_dom : (⟨W.symm (R_B g),
          (mem_starWeightedSymOperator_domain_iff hkM).mp (hdom g)⟩ :
          (starAltOperator L hL D kMinus).domain) =
        ⟨R_A (W g), by
          rw [starAltOperator_domain, ← starStdOperator_domain]
          exact hR_A.mem_domain (W g)⟩ := Subtype.ext (W.symm_apply_apply _)
    rw [starWeightedSymOperator_apply_coe, hsym_dom]
    apply W.injective
    change W (-(W (starAltOperator L hL D kMinus ⟨R_A (W g), _⟩))) = W g
    rw [map_neg, weight_sq_alt_eq_std hkM]
    exact hA_eq
  · let ψ : (starAltOperator L hL D kMinus).domain :=
      ⟨W.symm φ.1, (mem_starWeightedSymOperator_domain_iff hkM).mp φ.2⟩
    let ψStd : (starStdOperator L hL D kMinus).domain :=
      ⟨ψ.1, le_of_eq ((starAltOperator_domain L hL D kMinus).trans
        (starStdOperator_domain L hL D kMinus).symm) ψ.2⟩
    have hW_eq : W ((0 : ℝ) • (φ : StarL2 L) - starWeightedSymOperator L hL D hkM φ) =
        (0 : ℝ) • (ψStd : StarL2 L) - starStdOperator L hL D kMinus ψStd := by
      rw [zero_smul, zero_sub, starWeightedSymOperator_apply_coe, map_neg,
        weight_sq_alt_eq_std hkM, zero_smul, zero_sub]
    change W (R_A (W ((0 : ℝ) • (φ : StarL2 L) - starWeightedSymOperator L hL D hkM φ))) = φ.1
    rw [hW_eq, hR_A.apply_smul_sub ψStd]
    exact W.apply_symm_apply φ.1

/-- `starWeightedSymOperator` is self-adjoint and has compact resolvent for all `1 ≤ N`,
`0 < L j`, and `0 < kMinus`. -/
theorem isSelfAdjoint_and_hasCompactResolvent_starWeightedSymOperator {N : ℕ} (hN : 1 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    IsSelfAdjoint (starWeightedSymOperator L hL D hkM) ∧
      (starWeightedSymOperator L hL D hkM).HasCompactResolvent := by
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_starWeightedSymOperator hN L hL D hkM
  exact ⟨isSelfAdjoint_of_isFormalAdjoint_of_isResolventAt
      (isFormalAdjoint_starWeightedSymOperator L hL D hkM) hR,
    hasCompactResolvent_of_isResolventAt hR hcomp⟩

/-- Orthonormal Hilbert basis of `StarL2 L` consisting of eigenvectors of
`starWeightedSymOperator L hL D hkM` (`0 < kMinus`). -/
theorem exists_hilbertBasis_eigenvectors_starWeightedSymOperator {N : ℕ} (hN : 1 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (b : HilbertBasis ℕ ℝ (StarL2 L)) (eig : ℕ → ℝ),
      ∀ n : ℕ, ∃ h : b n ∈ (starWeightedSymOperator L hL D hkM).domain,
        starWeightedSymOperator L hL D hkM ⟨b n, h⟩ = eig n • b n := by
  have : SeparableSpace (StarL2 L) := separableSpace_starL2 L
  obtain ⟨R, hR, hcomp⟩ :=
    exists_isResolventAt_zero_isCompactOperator_starWeightedSymOperator hN L hL D hkM
  exact exists_hilbertBasis_nat_eigenvectors_of_isResolventAt
    (not_finiteDimensional_starL2 hN hL) (isFormalAdjoint_starWeightedSymOperator L hL D hkM)
    hR hcomp

/-- **Riesz basis of eigenfunctions of `starAltOperator` for every `0 < kMinus`** (`1 ≤ D < N`,
positive edge lengths `0 < L j`), obtained by transporting the orthonormal eigenbasis of
`starWeightedSymOperator` via `(starWeightEquiv L D hkM).symm`. -/
theorem exists_rieszBasis_starAltOperator_of_pos {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (ψ : ℕ → StarL2 L) (eig : ℕ → ℝ) (A B : ℝ),
      0 < A ∧ A ≤ B ∧
      InnerProductSpace.IsRieszBasis ℝ ψ A B ∧
      (∀ n : ℕ, ∃ h : ψ n ∈ (starAltOperator L hL D kMinus).domain,
        ψ n ≠ 0 ∧ 0 < eig n ∧
          starAltOperator L hL D kMinus ⟨ψ n, h⟩ = eig n • ψ n) := by
  have hN : 1 ≤ N := lt_of_lt_of_le hD hDN.le
  have _ : Nontrivial (StarL2 L) := nontrivial_starL2 hN hL
  obtain ⟨b, eig, hb⟩ := exists_hilbertBasis_eigenvectors_starWeightedSymOperator hN L hL D hkM
  let W := starWeightEquiv L D hkM
  let ψ : ℕ → StarL2 L := fun n ↦ W.symm (b n)
  let A : ℝ := ‖(W : StarL2 L →L[ℝ] StarL2 L)‖⁻¹ ^ 2
  let B : ℝ := ‖(W.symm : StarL2 L →L[ℝ] StarL2 L)‖ ^ 2
  have hrb : InnerProductSpace.IsRieszBasis ℝ ψ A B :=
    isRieszBasis_of_continuousLinearEquiv b W.symm
  have hAB := (InnerProductSpace.isRieszSequence_iff_finset.mp
    (InnerProductSpace.isRieszBasis_iff.mp hrb).1)
  have hAB_le : A ≤ B := by
    have h0 := hAB.2.2 {0} (fun _ ↦ 1)
    simp only [Finset.sum_singleton, one_smul, norm_one, one_pow] at h0
    linarith
  refine ⟨ψ, eig, A, B, hAB.1, hAB_le, hrb, fun n ↦ ?_⟩
  obtain ⟨hb_dom, hb_eig⟩ := hb n
  have hψ_dom : ψ n ∈ (starAltOperator L hL D kMinus).domain :=
    (mem_starWeightedSymOperator_domain_iff hkM).mp hb_dom
  have hψ_ne : ψ n ≠ 0 := fun h0 ↦ by
    have hb0 : b n = 0 := by simpa [ψ] using congrArg W h0
    have hnorm := b.orthonormal.1 n
    rw [hb0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hψ_eig : starAltOperator L hL D kMinus ⟨ψ n, hψ_dom⟩ = eig n • ψ n :=
    (starWeightedSymOperator_eigenvector_iff hkM ⟨b n, hb_dom⟩ (eig n)).mp hb_eig
  exact ⟨hψ_dom, hψ_ne,
    eigenvalue_pos_of_starAltOperator_pos_kMinus hD hDN hL hkM hψ_ne hψ_eig, hψ_eig⟩

/-- **Repaired Proposition `\ref{prop-Riesz_1}` (Section 5.4, L1223--1245)**: for every
`1 ≤ D < N`, positive lengths `0 < L j` with `L i / L j ∉ ℚ` (`i ≠ j`), and **positive**
conductivity `0 < kMinus`, `starAltOperator` admits an `ℕ`-indexed Riesz basis `(ψ_n)` of
`StarL2 L` consisting of simple eigenfunctions `ψ_n = α_n • starPseudoMode hN hL (√λ_n)` with
positive eigenvalues `λ_n > 0` satisfying `sin(√λ_n L_j) ≠ 0` and
`∑_{j < D} cot(√λ_n L_j) + kMinus * ∑_{D ≤ j} cot(√λ_n L_j) = 0`. -/
theorem prop_riesz_1_starAltOperator_irrational {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ ⦃i j : Fin N⦄, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : 0 < kMinus) :
    ∃ (ψ : ℕ → StarL2 L) (eig : ℕ → ℝ) (A B : ℝ),
      0 < A ∧ A ≤ B ∧
      InnerProductSpace.IsRieszBasis ℝ ψ A B ∧
      (∀ n : ℕ, ∃ h : ψ n ∈ (starAltOperator L hL D kMinus).domain,
        ψ n ≠ 0 ∧ 0 < eig n ∧
        starAltOperator L hL D kMinus ⟨ψ n, h⟩ = eig n • ψ n ∧
        (∀ φ : (starAltOperator L hL D kMinus).domain,
          starAltOperator L hL D kMinus φ = eig n • (φ : StarL2 L) →
            ∃ c : ℝ, (φ : StarL2 L) = c • ψ n) ∧
        (∀ j : Fin N, Real.sin (Real.sqrt (eig n) * L j) ≠ 0) ∧
        (∑ j : Fin N with j.val < D, Real.cot (Real.sqrt (eig n) * L j)) +
          kMinus * (∑ j : Fin N with D ≤ j.val, Real.cot (Real.sqrt (eig n) * L j)) = 0 ∧
        (∃ α : ℝ, α ≠ 0 ∧
          ψ n = α • starPseudoMode (lt_of_lt_of_le hD hDN.le) hL (Real.sqrt (eig n)))) := by
  obtain ⟨ψ, eig, A, B, hA, hAB, hrb, hspec⟩ :=
    exists_rieszBasis_starAltOperator_of_pos hD hDN L hL hkM
  refine ⟨ψ, eig, A, B, hA, hAB, hrb, fun n ↦ ?_⟩
  obtain ⟨hdom, hne, hpos, heig⟩ := hspec n
  have hcot := (exists_eigenvector_starAltOperator_pos_iff_cot hD hDN hL hirr hkM.ne' hpos).mp
    ⟨⟨ψ n, hdom⟩, hne, heig⟩
  have hmode := eq_smul_starPseudoMode_of_starAltOperator_eigenvector_pos hD hDN hL hirr hkM.ne'
    hpos hne heig
  exact ⟨hdom, hne, hpos, heig, fun φ hφ ↦
    starAltOperator_eigenspace_pos_le_one hD hDN hL hirr hkM.ne' hpos hne hφ heig,
    hcot.1, hcot.2, hmode⟩

end Papers.arxiv_2407_06661
