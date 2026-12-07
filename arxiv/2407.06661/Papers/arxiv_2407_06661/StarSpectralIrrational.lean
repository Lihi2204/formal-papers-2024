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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Standard Spectral Representation on Irrational-Length Star Networks

Formalization of Section 5.2 (`\label{weird}`, Proposition `\label{base_bis}`, L1096--1136)
of Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) under standard Lean axioms for
`starStdOperator L hL D kMinus` when `1 ≤ D < N`, `kMinus < 0`, and `L i / L j ∉ ℚ` (`i ≠ j`).

## Main declarations

* `Papers.arxiv_2407_06661.starIrrationalPosDispersion`,
  `Papers.arxiv_2407_06661.starIrrationalNegDispersion`,
  `Papers.arxiv_2407_06661.starHarmonicResonance`,
  `Papers.arxiv_2407_06661.starIrrationalPosMode`,
  `Papers.arxiv_2407_06661.starIrrationalNegMode`,
  `Papers.arxiv_2407_06661.starHarmonicMode`.
* `Papers.arxiv_2407_06661.starIrrational_pos_eigenpair`,
  `Papers.arxiv_2407_06661.starIrrational_neg_eigenpair`,
  `Papers.arxiv_2407_06661.starIrrational_zero_eigenpair`,
  `Papers.arxiv_2407_06661.starIrrational_eigenvector_component_ne_zero`,
  `Papers.arxiv_2407_06661.starIrrational_eigenvalue_simple`,
  `Papers.arxiv_2407_06661.starIrrational_eigenpair_trichotomy`,
  `Papers.arxiv_2407_06661.exists_hilbertBasis_starStdOperator_irrational`.
* `Papers.arxiv_2407_06661.exists_infinite_neg_eigenvalues_starStdOperator_irrational`,
  `Papers.arxiv_2407_06661.exists_infinite_pos_eigenvalues_starStdOperator_irrational`,
  `Papers.arxiv_2407_06661.not_dense_span_pos_eigenvectors_starStdOperator_irrational`,
  `Papers.arxiv_2407_06661.counterexample_neg_branch_sqrt2`,
  `Papers.arxiv_2407_06661.counterexample_zero_branch_sqrt2`.

## Source correspondence & errata

* Section 5.2 (`\ref{weird}`, `\ref{condis_bis}`, `\ref{disp_relbis}`, `\ref{base_bis}`).
* Errata in `arXiv:2407.06661v2`: (1) Proposition `\ref{base_bis}` omits the `λ < 0` and
  `λ = 0` branches (both yield nonzero eigenfunctions orthogonal to all `λ > 0` modes);
  (2) L1123 writes `+ √|k^-| ∑ coth(...)` instead of `- √|k^-| ∑ coth(...)` from dropping
  the sign of `k^- < 0`; (3) L1113 assumes `D ≥ 2` instead of using Kirchhoff balance when
  `D = 1` or `N - D = 1`; (4) L1127 writes `sin(λ_n x)` instead of `sin(√λ_n x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Dispersion equations and closed-form three-branch modes -/

/-- Positive-branch dispersion equation (`λ = ω ^ 2 > 0`):
`∑_{j < D} cot(ω L_j) - √|kMinus| ∑_{D ≤ j} coth((ω / √|kMinus|) L_j) = 0`. -/
def starIrrationalPosDispersion {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus ω : ℝ) : Prop :=
  (∑ j : Fin N with j.val < D, Real.cos (ω * L j) / Real.sin (ω * L j)) -
    Real.sqrt (-kMinus) * (∑ j : Fin N with D ≤ j.val,
      Real.cosh ((ω / Real.sqrt (-kMinus)) * L j) /
        Real.sinh ((ω / Real.sqrt (-kMinus)) * L j)) = 0

theorem starIrrationalPosDispersion_def {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus ω : ℝ) :
    starIrrationalPosDispersion L D kMinus ω ↔
      (∑ j : Fin N with j.val < D, Real.cos (ω * L j) / Real.sin (ω * L j)) -
        Real.sqrt (-kMinus) * (∑ j : Fin N with D ≤ j.val,
          Real.cosh ((ω / Real.sqrt (-kMinus)) * L j) /
            Real.sinh ((ω / Real.sqrt (-kMinus)) * L j)) = 0 := Iff.rfl

/-- Negative-branch dispersion equation (`λ = -(μ ^ 2) < 0`):
`∑_{j < D} coth(μ L_j) - √|kMinus| ∑_{D ≤ j} cot((μ / √|kMinus|) L_j) = 0`. -/
def starIrrationalNegDispersion {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus μ : ℝ) : Prop :=
  (∑ j : Fin N with j.val < D, Real.cosh (μ * L j) / Real.sinh (μ * L j)) -
    Real.sqrt (-kMinus) * (∑ j : Fin N with D ≤ j.val,
      Real.cos ((μ / Real.sqrt (-kMinus)) * L j) /
        Real.sin ((μ / Real.sqrt (-kMinus)) * L j)) = 0

theorem starIrrationalNegDispersion_def {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus μ : ℝ) :
    starIrrationalNegDispersion L D kMinus μ ↔
      (∑ j : Fin N with j.val < D, Real.cosh (μ * L j) / Real.sinh (μ * L j)) -
        Real.sqrt (-kMinus) * (∑ j : Fin N with D ≤ j.val,
          Real.cos ((μ / Real.sqrt (-kMinus)) * L j) /
            Real.sin ((μ / Real.sqrt (-kMinus)) * L j)) = 0 := Iff.rfl

/-- Zero-branch Kirchhoff resonance (`λ = 0`): `∑_{j < D} 1/L_j + kMinus ∑_{D ≤ j} 1/L_j = 0`.
-/
def starHarmonicResonance {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus : ℝ) : Prop :=
  ∑ j : Fin N, twoPhaseConductivity D kMinus j / L j = 0

theorem starHarmonicResonance_def {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus : ℝ) :
    starHarmonicResonance L D kMinus ↔
      ∑ j : Fin N, twoPhaseConductivity D kMinus j / L j = 0 := Iff.rfl

theorem starHarmonicResonance_iff {N : ℕ} (L : Fin N → ℝ) (D : ℕ) (kMinus : ℝ) :
    starHarmonicResonance L D kMinus ↔
      (∑ j : Fin N with j.val < D, (L j)⁻¹) +
        kMinus * (∑ j : Fin N with D ≤ j.val, (L j)⁻¹) = 0 := by
  rw [starHarmonicResonance_def, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D)]
  refine iff_of_eq (congrArg (· = 0) (congrArg₂ (· + ·) ?_ ?_))
  · exact Finset.sum_congr rfl fun j hj ↦ by
      simp [twoPhaseConductivity_apply, (Finset.mem_filter.mp hj).2, one_div]
  · refine Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ ?_
    simp [twoPhaseConductivity_apply, not_lt.mpr (Finset.mem_filter.mp hj).2, div_eq_mul_inv]

/-- Canonical positive-branch mode `U ∈ StarH2Hat L` with central vertex value `1`. -/
def starIrrationalPosMode {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus ω : ℝ) : StarH2Hat L := fun j ↦
  if j.val < D then (Real.sin (ω * L j))⁻¹ • w22Sin (hL j) ω
  else (Real.sinh ((ω / Real.sqrt (-kMinus)) * L j))⁻¹ •
    w22Sinh (hL j) (ω / Real.sqrt (-kMinus))

@[simp]
theorem starIrrationalPosMode_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus ω : ℝ) (j : Fin N) :
    starIrrationalPosMode L hL D kMinus ω j =
      if j.val < D then (Real.sin (ω * L j))⁻¹ • w22Sin (hL j) ω
      else (Real.sinh ((ω / Real.sqrt (-kMinus)) * L j))⁻¹ •
        w22Sinh (hL j) (ω / Real.sqrt (-kMinus)) := by rfl

/-- Canonical negative-branch mode `U ∈ StarH2Hat L` with central vertex value `1`. -/
def starIrrationalNegMode {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus μ : ℝ) : StarH2Hat L := fun j ↦
  if j.val < D then (Real.sinh (μ * L j))⁻¹ • w22Sinh (hL j) μ
  else (Real.sin ((μ / Real.sqrt (-kMinus)) * L j))⁻¹ •
    w22Sin (hL j) (μ / Real.sqrt (-kMinus))

@[simp]
theorem starIrrationalNegMode_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (D : ℕ) (kMinus μ : ℝ) (j : Fin N) :
    starIrrationalNegMode L hL D kMinus μ j =
      if j.val < D then (Real.sinh (μ * L j))⁻¹ • w22Sinh (hL j) μ
      else (Real.sin ((μ / Real.sqrt (-kMinus)) * L j))⁻¹ •
        w22Sin (hL j) (μ / Real.sqrt (-kMinus)) := by rfl

/-- Canonical harmonic (`λ = 0`) mode `U ∈ StarH2Hat L` with edge profile `x / L_j`. -/
def starHarmonicMode {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) : StarH2Hat L :=
  fun j ↦ (L j)⁻¹ • w22Affine (hL j) 1 0

@[simp]
theorem starHarmonicMode_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j : Fin N) :
    starHarmonicMode L hL j = (L j)⁻¹ • w22Affine (hL j) 1 0 := by rfl

/-- Paper `α_n`-ratio representation (L1127--1128) for positive-branch modes relative to edge `0`.
-/
theorem starH2HatToL2_smul_posMode_eq_amp {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (kMinus ω c : ℝ) :
    let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
    Real.sin (ω * L j₀) ≠ 0 → let α : ℝ := c / Real.sin (ω * L j₀)
    ∀ j : Fin N, starH2HatToL2 L (c • starIrrationalPosMode L hL D kMinus ω) j =
      if j.val < D then
        (α * (Real.sin (ω * L j₀) / Real.sin (ω * L j))) • edgeValueL2 (L j) (w1pSin (hL j) ω)
      else (α * (Real.sin (ω * L j₀) / Real.sinh ((ω / Real.sqrt (-kMinus)) * L j))) •
        edgeValueL2 (L j) (w1pSinh (hL j) (ω / Real.sqrt (-kMinus))) := by
  intro j₀ hsin0 α j
  rw [starH2HatToL2_apply, Pi.smul_apply, starIrrationalPosMode_apply]
  split_ifs
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, smul_smul]
    congr 1; dsimp [α]; field_simp [hsin0]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, smul_smul]
    congr 1; dsimp [α]; field_simp [hsin0]

/-- Paper `α_n`-ratio representation for negative-branch modes relative to edge `0`. -/
theorem starH2HatToL2_smul_negMode_eq_amp {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (kMinus μ c : ℝ) (hμ : μ ≠ 0) :
    let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
    let α : ℝ := c / Real.sinh (μ * L j₀)
    ∀ j : Fin N, starH2HatToL2 L (c • starIrrationalNegMode L hL D kMinus μ) j =
      if j.val < D then
        (α * (Real.sinh (μ * L j₀) / Real.sinh (μ * L j))) • edgeValueL2 (L j) (w1pSinh (hL j) μ)
      else (α * (Real.sinh (μ * L j₀) / Real.sin ((μ / Real.sqrt (-kMinus)) * L j))) •
        edgeValueL2 (L j) (w1pSin (hL j) (μ / Real.sqrt (-kMinus))) := by
  intro j₀ α j
  have hsh0 : Real.sinh (μ * L j₀) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hμ (hL j₀).ne')
  rw [starH2HatToL2_apply, Pi.smul_apply, starIrrationalNegMode_apply]
  split_ifs
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, smul_smul]
    congr 1; dsimp [α]; field_simp [hsh0]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, smul_smul]
    congr 1; dsimp [α]; field_simp [hsh0]

/-- Scaled harmonic (`λ = 0`) mode formula relative to edge `0`. -/
theorem starH2HatToL2_smul_harmonicMode_eq_amp {N : ℕ} (hN : 1 ≤ N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (c : ℝ) :
    let j₀ : Fin N := ⟨0, hN⟩
    let α : ℝ := c / L j₀
    ∀ j : Fin N, starH2HatToL2 L (c • starHarmonicMode L hL) j =
      (α * (L j₀ / L j)) • edgeValueL2 (L j) (w1pAffine (hL j) 1 0) := by
  intro j₀ α j
  rw [starH2HatToL2_apply, Pi.smul_apply, starHarmonicMode_apply, map_smul, map_smul, map_smul,
    map_smul, edgeH2ToH1_w22Affine, smul_smul]
  congr 1; dsimp [α]; field_simp [(hL j₀).ne']

/-! ### 2. Nonvanishing helpers and forward eigenfunction verification -/

private lemma edgeValueL2_ne_zero_of_derivTrace0 {L : ℝ} (hL : 0 < L) {U : EdgeH2 L}
    (hd : edgeH2DerivTrace0 hL U ≠ 0) : edgeValueL2 L (edgeH2ToH1 L U) ≠ 0 := fun h0 ↦ by
  have h1 : edgeH2ToH1 L U = edgeH2ToH1 L 0 :=
    (ext_edgeValueL2 (h0.trans (map_zero (edgeValueL2 L)).symm)).trans
      (map_zero (edgeH2ToH1 L)).symm
  exact hd (by rw [edgeH2ToH1_injective L h1, map_zero])

private lemma cos_ne_zero_of_sin_eq_zero {θ : ℝ} (hs : Real.sin θ = 0) : Real.cos θ ≠ 0 := by
  intro hc; have h := Real.sin_sq_add_cos_sq θ; rw [hs, hc] at h; norm_num at h

private lemma twoPhaseConductivity_lt {D N : ℕ} {kMinus : ℝ} {j : Fin N} (hj : j.val < D) :
    twoPhaseConductivity D kMinus j = 1 := by simp [twoPhaseConductivity_apply, hj]

private lemma twoPhaseConductivity_ge {D N : ℕ} {kMinus : ℝ} {j : Fin N} (hj : D ≤ j.val) :
    twoPhaseConductivity D kMinus j = kMinus := by
  simp [twoPhaseConductivity_apply, not_lt.mpr hj]

private lemma sq_eq_neg_kMinus_mul {kMinus x : ℝ} (hkM : kMinus < 0) :
    x ^ 2 = -(kMinus * (x / Real.sqrt (-kMinus)) ^ 2) := by
  rw [div_pow, Real.sq_sqrt (neg_pos.mpr hkM).le]; field_simp [hkM.ne]

private lemma starH2HatToH1Hat_mem_of_const_traceL {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {U : StarH2Hat L} {c : ℝ}
    (htr0 : ∀ j : Fin N, edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0)
    (htrL : ∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = c) :
    starH2HatToH1Hat L U ∈ starH10Submodule L hL := by
  rw [mem_starH10Submodule_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩ <;> simp only [starH2HatToH1Hat_apply]
  exacts [(htrL i).trans (htrL j).symm, htr0 j]

private lemma kirchhoff_smul_posMode {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) (ω c : ℝ) :
    ∑ j : Fin N, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starIrrationalPosMode L hL D kMinus ω) j) =
      (c * ω) * ((∑ j : Fin N with j.val < D, Real.cos (ω * L j) / Real.sin (ω * L j)) -
        Real.sqrt (-kMinus) * ∑ j : Fin N with D ≤ j.val,
          Real.cosh ((ω / Real.sqrt (-kMinus)) * L j) /
            Real.sinh ((ω / Real.sqrt (-kMinus)) * L j)) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D)]
  have h1 : (∑ j : Fin N with j.val < D, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starIrrationalPosMode L hL D kMinus ω) j)) =
      (c * ω) * ∑ j : Fin N with j.val < D, Real.cos (ω * L j) / Real.sin (ω * L j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjD := (Finset.mem_filter.mp hj).2
    rw [twoPhaseConductivity_lt hjD, one_mul, Pi.smul_apply, starIrrationalPosMode_apply]
    split_ifs
    · rw [map_smul, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, smul_eq_mul]; ring
  have h2 : (∑ j : Fin N with ¬ j.val < D, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starIrrationalPosMode L hL D kMinus ω) j)) =
      -(c * ω * Real.sqrt (-kMinus)) * ∑ j : Fin N with D ≤ j.val,
        Real.cosh ((ω / Real.sqrt (-kMinus)) * L j) /
          Real.sinh ((ω / Real.sqrt (-kMinus)) * L j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ ?_
    have hjD := (Finset.mem_filter.mp hj).2
    rw [twoPhaseConductivity_ge hjD, Pi.smul_apply, starIrrationalPosMode_apply]
    split_ifs with h
    · exact absurd h (not_lt.mpr hjD)
    · rw [map_smul, map_smul, edgeH2DerivTraceL_w22Sinh, smul_eq_mul, smul_eq_mul]
      field_simp [hs.ne']; rw [Real.sq_sqrt (neg_pos.mpr hkM).le]; ring
  rw [h1, h2]; ring

private lemma kirchhoff_smul_negMode {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) (μ c : ℝ) :
    ∑ j : Fin N, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starIrrationalNegMode L hL D kMinus μ) j) =
      (c * μ) * ((∑ j : Fin N with j.val < D, Real.cosh (μ * L j) / Real.sinh (μ * L j)) -
        Real.sqrt (-kMinus) * ∑ j : Fin N with D ≤ j.val,
          Real.cos ((μ / Real.sqrt (-kMinus)) * L j) /
            Real.sin ((μ / Real.sqrt (-kMinus)) * L j)) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D)]
  have h1 : (∑ j : Fin N with j.val < D, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starIrrationalNegMode L hL D kMinus μ) j)) =
      (c * μ) * ∑ j : Fin N with j.val < D, Real.cosh (μ * L j) / Real.sinh (μ * L j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjD := (Finset.mem_filter.mp hj).2
    rw [twoPhaseConductivity_lt hjD, one_mul, Pi.smul_apply, starIrrationalNegMode_apply]
    split_ifs
    · rw [map_smul, map_smul, edgeH2DerivTraceL_w22Sinh, smul_eq_mul, smul_eq_mul]; ring
  have h2 : (∑ j : Fin N with ¬ j.val < D, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starIrrationalNegMode L hL D kMinus μ) j)) =
      -(c * μ * Real.sqrt (-kMinus)) * ∑ j : Fin N with D ≤ j.val,
        Real.cos ((μ / Real.sqrt (-kMinus)) * L j) /
          Real.sin ((μ / Real.sqrt (-kMinus)) * L j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ ?_
    have hjD := (Finset.mem_filter.mp hj).2
    rw [twoPhaseConductivity_ge hjD, Pi.smul_apply, starIrrationalNegMode_apply]
    split_ifs with h
    · exact absurd h (not_lt.mpr hjD)
    · rw [map_smul, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, smul_eq_mul]
      field_simp [hs.ne']; rw [Real.sq_sqrt (neg_pos.mpr hkM).le]; ring
  rw [h1, h2]; ring

private lemma starStdOperator_apply_eq_eigen {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus : ℝ} {U : StarH2Hat L}
    (hmem : starH2HatToL2 L U ∈ (starStdOperator L hL D kMinus).domain) {lam : ℝ}
    (heq : ∀ j : Fin N, -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 (L j) (U j)) =
      lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))) :
    starStdOperator L hL D kMinus ⟨starH2HatToL2 L U, hmem⟩ = lam • starH2HatToL2 L U :=
  PiLp.ext fun j ↦ by
    rw [starStdOperator_apply_of_lift, heq j, PiLp.smul_apply, starH2HatToL2_apply]

/-- A scaled positive-branch mode satisfying `sin(ω L_j) ≠ 0` and the dispersion relation
belongs to `D(A)`. -/
theorem starIrrationalPosMode_mem_domain {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {ω : ℝ} (hω : 0 < ω)
    (hsin : ∀ j : Fin N, j.val < D → Real.sin (ω * L j) ≠ 0)
    (hdisp : starIrrationalPosDispersion L D kMinus ω) (c : ℝ) :
    starH2HatToL2 L (c • starIrrationalPosMode L hL D kMinus ω) ∈
      (starStdOperator L hL D kMinus).domain := by
  have hκ : 0 < ω / Real.sqrt (-kMinus) := div_pos hω (Real.sqrt_pos.mpr (neg_pos.mpr hkM))
  rw [starStdOperator_domain]
  refine starH2HatToL2_mem_starOperatorDomainSubmodule
    (starH2HatToH1Hat_mem_of_const_traceL hL (c := c) (fun j ↦ ?_) (fun j ↦ ?_)) ?_
  · rw [Pi.smul_apply, starIrrationalPosMode_apply]; split_ifs
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin,
        smul_zero, smul_zero]
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTrace0_w1pSinh,
        smul_zero, smul_zero]
  · rw [Pi.smul_apply, starIrrationalPosMode_apply]; split_ifs with hj
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (hsin j hj), mul_one]
    · have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hκ.ne' (hL j).ne')
      rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hsh, mul_one]
  · rw [kirchhoff_smul_posMode hL hkM ω c,
      (starIrrationalPosDispersion_def L D kMinus ω).mp hdisp, mul_zero]

/-- Eigenvalue equation for `starIrrationalPosMode`. -/
theorem starIrrationalPosMode_eigenvector {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {ω c : ℝ}
    (hmem : starH2HatToL2 L (c • starIrrationalPosMode L hL D kMinus ω) ∈
      (starStdOperator L hL D kMinus).domain) :
    starStdOperator L hL D kMinus ⟨_, hmem⟩ =
      (ω ^ 2) • starH2HatToL2 L (c • starIrrationalPosMode L hL D kMinus ω) := by
  refine starStdOperator_apply_eq_eigen hmem fun j ↦ ?_
  rw [Pi.smul_apply, starIrrationalPosMode_apply]; split_ifs with hj
  · rw [twoPhaseConductivity_lt hj, one_smul, map_smul, map_smul, edgeSecondDerivL2_w22Sin,
      map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, map_smul]
    simp only [smul_smul]; rw [← neg_smul]; congr 1; ring
  · rw [twoPhaseConductivity_ge (not_lt.mp hj), map_smul, map_smul, edgeSecondDerivL2_w22Sinh,
      map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, map_smul]
    simp only [smul_smul]; rw [← neg_smul]; congr 1
    rw [sq_eq_neg_kMinus_mul (x := ω) hkM]; ring

/-- Every edge component of a nonzero scaled `starIrrationalPosMode` is nonzero. -/
theorem starIrrationalPosMode_component_ne_zero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {ω c : ℝ} (hω : 0 < ω) (hc : c ≠ 0)
    (hsin : ∀ j : Fin N, j.val < D → Real.sin (ω * L j) ≠ 0) (j : Fin N) :
    starH2HatToL2 L (c • starIrrationalPosMode L hL D kMinus ω) j ≠ 0 := by
  let κ := ω / Real.sqrt (-kMinus)
  have hκ : 0 < κ := div_pos hω (Real.sqrt_pos.mpr (neg_pos.mpr hkM))
  rw [starH2HatToL2_apply, Pi.smul_apply, starIrrationalPosMode_apply]; split_ifs with hj
  · rw [map_smul, map_smul, map_smul, map_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero hc (inv_ne_zero (hsin j hj)))
      (edgeValueL2_ne_zero_of_derivTrace0 (hL j)
        (by rw [edgeH2DerivTrace0_w22Sin]; exact hω.ne'))
  · have hsh : Real.sinh (κ * L j) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hκ.ne' (hL j).ne')
    rw [map_smul, map_smul, map_smul, map_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero hc (inv_ne_zero hsh))
      (edgeValueL2_ne_zero_of_derivTrace0 (hL j)
        (by rw [edgeH2DerivTrace0_w22Sinh]; exact hκ.ne'))

/-- A scaled negative-branch mode satisfying `sin((μ / √|kMinus|) L_j) ≠ 0` and the dispersion
relation belongs to `D(A)`. -/
theorem starIrrationalNegMode_mem_domain {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {μ : ℝ} (hμ : 0 < μ)
    (hsin : ∀ j : Fin N, D ≤ j.val → Real.sin ((μ / Real.sqrt (-kMinus)) * L j) ≠ 0)
    (hdisp : starIrrationalNegDispersion L D kMinus μ) (c : ℝ) :
    starH2HatToL2 L (c • starIrrationalNegMode L hL D kMinus μ) ∈
      (starStdOperator L hL D kMinus).domain := by
  rw [starStdOperator_domain]
  refine starH2HatToL2_mem_starOperatorDomainSubmodule
    (starH2HatToH1Hat_mem_of_const_traceL hL (c := c) (fun j ↦ ?_) (fun j ↦ ?_)) ?_
  · rw [Pi.smul_apply, starIrrationalNegMode_apply]; split_ifs
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTrace0_w1pSinh,
        smul_zero, smul_zero]
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin,
        smul_zero, smul_zero]
  · rw [Pi.smul_apply, starIrrationalNegMode_apply]; split_ifs with hj
    · have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hμ.ne' (hL j).ne')
      rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hsh, mul_one]
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (hsin j (not_lt.mp hj)), mul_one]
  · rw [kirchhoff_smul_negMode hL hkM μ c,
      (starIrrationalNegDispersion_def L D kMinus μ).mp hdisp, mul_zero]

/-- Eigenvalue equation for `starIrrationalNegMode`. -/
theorem starIrrationalNegMode_eigenvector {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {μ c : ℝ}
    (hmem : starH2HatToL2 L (c • starIrrationalNegMode L hL D kMinus μ) ∈
      (starStdOperator L hL D kMinus).domain) :
    starStdOperator L hL D kMinus ⟨_, hmem⟩ =
      (-(μ ^ 2)) • starH2HatToL2 L (c • starIrrationalNegMode L hL D kMinus μ) := by
  refine starStdOperator_apply_eq_eigen hmem fun j ↦ ?_
  rw [Pi.smul_apply, starIrrationalNegMode_apply]; split_ifs with hj
  · rw [twoPhaseConductivity_lt hj, one_smul, map_smul, map_smul, edgeSecondDerivL2_w22Sinh,
      map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, map_smul]
    simp only [smul_smul]; rw [← neg_smul]; congr 1; ring
  · rw [twoPhaseConductivity_ge (not_lt.mp hj), map_smul, map_smul, edgeSecondDerivL2_w22Sin,
      map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, map_smul]
    simp only [smul_smul]; rw [← neg_smul]; congr 1
    rw [sq_eq_neg_kMinus_mul (x := μ) hkM]; ring

/-- Every edge component of a nonzero scaled `starIrrationalNegMode` is nonzero. -/
theorem starIrrationalNegMode_component_ne_zero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {μ c : ℝ} (hμ : 0 < μ) (hc : c ≠ 0)
    (hsin : ∀ j : Fin N, D ≤ j.val → Real.sin ((μ / Real.sqrt (-kMinus)) * L j) ≠ 0) (j : Fin N) :
    starH2HatToL2 L (c • starIrrationalNegMode L hL D kMinus μ) j ≠ 0 := by
  let ν := μ / Real.sqrt (-kMinus)
  have hν : 0 < ν := div_pos hμ (Real.sqrt_pos.mpr (neg_pos.mpr hkM))
  rw [starH2HatToL2_apply, Pi.smul_apply, starIrrationalNegMode_apply]; split_ifs with hj
  · have hsh : Real.sinh (μ * L j) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hμ.ne' (hL j).ne')
    rw [map_smul, map_smul, map_smul, map_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero hc (inv_ne_zero hsh))
      (edgeValueL2_ne_zero_of_derivTrace0 (hL j)
        (by rw [edgeH2DerivTrace0_w22Sinh]; exact hμ.ne'))
  · rw [map_smul, map_smul, map_smul, map_smul, smul_smul]
    exact smul_ne_zero (mul_ne_zero hc (inv_ne_zero (hsin j (not_lt.mp hj))))
      (edgeValueL2_ne_zero_of_derivTrace0 (hL j)
        (by rw [edgeH2DerivTrace0_w22Sin]; exact hν.ne'))

/-- Under `starHarmonicResonance`, any scaled `starHarmonicMode` belongs to `D(A)`. -/
theorem starHarmonicMode_mem_domain {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (hres : starHarmonicResonance L D kMinus) (c : ℝ) :
    starH2HatToL2 L (c • starHarmonicMode L hL) ∈ (starStdOperator L hL D kMinus).domain := by
  rw [starStdOperator_domain]
  refine starH2HatToL2_mem_starOperatorDomainSubmodule
    (starH2HatToH1Hat_mem_of_const_traceL hL (c := c) (fun j ↦ ?_) (fun j ↦ ?_)) ?_
  · rw [Pi.smul_apply, starHarmonicMode_apply, map_smul, map_smul, map_smul, map_smul,
      edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine, smul_zero, smul_zero]
  · rw [Pi.smul_apply, starHarmonicMode_apply, map_smul, map_smul, map_smul, map_smul,
      edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, one_mul, add_zero, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ (hL j).ne', mul_one]
  · have hterm : ∀ j : Fin N, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starHarmonicMode L hL) j) =
          c * (twoPhaseConductivity D kMinus j / L j) := fun j ↦ by
      rw [Pi.smul_apply, starHarmonicMode_apply, map_smul, map_smul,
        edgeH2DerivTraceL_w22Affine, smul_eq_mul, smul_eq_mul, mul_one, div_eq_mul_inv]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [(starHarmonicResonance_def L D kMinus).mp hres, mul_zero]

/-- Eigenvalue `0` equation for `starHarmonicMode`. -/
theorem starHarmonicMode_eigenvector {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus : ℝ} (c : ℝ)
    (hmem : starH2HatToL2 L (c • starHarmonicMode L hL) ∈
      (starStdOperator L hL D kMinus).domain) :
    starStdOperator L hL D kMinus ⟨_, hmem⟩ = 0 := by
  rw [← zero_smul ℝ (starH2HatToL2 L (c • starHarmonicMode L hL))]
  refine starStdOperator_apply_eq_eigen hmem fun j ↦ ?_
  rw [Pi.smul_apply, starHarmonicMode_apply, map_smul, map_smul, edgeSecondDerivL2_w22Affine,
    smul_zero, smul_zero, smul_zero, neg_zero, zero_smul]

/-- Every edge component of a nonzero scaled `starHarmonicMode` is nonzero. -/
theorem starHarmonicMode_component_ne_zero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {c : ℝ} (hc : c ≠ 0) (j : Fin N) :
    starH2HatToL2 L (c • starHarmonicMode L hL) j ≠ 0 := by
  rw [starH2HatToL2_apply, Pi.smul_apply, starHarmonicMode_apply, map_smul, map_smul, map_smul,
    map_smul, smul_smul]
  exact smul_ne_zero (mul_ne_zero hc (inv_ne_zero (hL j).ne'))
    (edgeValueL2_ne_zero_of_derivTrace0 (hL j)
      (by rw [edgeH2DerivTrace0_w22Affine]; exact one_ne_zero))

/-! ### 3. Exhaustive 3-branch characterization, nonvanishing, and simplicity -/

private lemma starStdOperator_lift_ode {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus lam : ℝ} {ψ : (starStdOperator L hL D kMinus).domain}
    {ψ' : starOperatorDomainSubmodule L hL D kMinus} (hψ' : (ψ' : StarL2 L) = ψ.1)
    (heig : starStdOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) (j : Fin N) :
    -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 (L j) (starOperatorLift ψ' j)) =
      lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (starOperatorLift ψ' j)) := by
  have h1 := congrArg (fun x : StarL2 L ↦ x j) heig
  have hdom : ψ = ⟨starH2HatToL2 L (starOperatorLift ψ'), by
      rw [starStdOperator_domain, starH2HatToL2_starOperatorLift]; exact ψ'.2⟩ :=
    Subtype.ext (hψ'.symm.trans (starH2HatToL2_starOperatorLift ψ').symm)
  rwa [hdom, starStdOperator_apply_of_lift, PiLp.smul_apply, starH2HatToL2_apply] at h1

private lemma edgeSecondDerivL2_neg_phase_of_ode {N : ℕ} {L : Fin N → ℝ}
    {D : ℕ} {kMinus lam : ℝ} (hkM : kMinus < 0) {U : StarH2Hat L} {j : Fin N} (hj : D ≤ j.val)
    (hode : -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 (L j) (U j)) =
      lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))) :
    edgeSecondDerivL2 (L j) (U j) =
      (lam / (-kMinus)) • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := by
  rw [twoPhaseConductivity_ge hj] at hode
  calc edgeSecondDerivL2 (L j) (U j)
      = (-kMinus)⁻¹ • ((-kMinus) • edgeSecondDerivL2 (L j) (U j)) := by
          rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hkM.ne), one_smul]
    _ = (-kMinus)⁻¹ • (lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))) := by
          congr 1; simpa only [neg_smul] using hode
    _ = (lam / (-kMinus)) • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := by
          rw [smul_smul, div_eq_inv_mul]

private lemma exists_starOperatorLift_data {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {D : ℕ} {kMinus lam : ℝ} (ψ : (starStdOperator L hL D kMinus).domain)
    (heig : starStdOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) (j₀ : Fin N) :
    ∃ (U : StarH2Hat L) (c : ℝ), starH2HatToL2 L U = ψ.1 ∧
      (∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = c) ∧
      (∀ j : Fin N, edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0) ∧
      (∑ j : Fin N, twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) = 0) ∧
      (∀ j : Fin N, -(twoPhaseConductivity D kMinus j • edgeSecondDerivL2 (L j) (U j)) =
        lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))) := by
  let ψ' : starOperatorDomainSubmodule L hL D kMinus :=
    ⟨ψ.1, le_of_eq (starStdOperator_domain L hL D kMinus) ψ.2⟩
  obtain ⟨hcont, hdir0⟩ := mem_starH10Submodule_iff.mp (starOperatorLift_mem_starH10 ψ')
  simp only [starH2HatToH1Hat_apply] at hcont hdir0
  exact ⟨starOperatorLift ψ',
    edgeTraceL (hL j₀) (edgeH2ToH1 (L j₀) (starOperatorLift ψ' j₀)),
    starH2HatToL2_starOperatorLift ψ', fun j ↦ hcont j j₀, hdir0,
    starOperatorLift_kirchhoff ψ', fun j ↦ starStdOperator_lift_ode (ψ' := ψ') rfl heig j⟩

private lemma eq_zero_of_mul_sin_eq_zero_of_sum_cos_eq_zero {N : ℕ} (S : Finset (Fin N))
    {L a : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    (hsin : ∀ j ∈ S, a j * Real.sin (ω * L j) = 0)
    (hsum : ∑ j ∈ S, a j * (ω * Real.cos (ω * L j)) = 0) :
    ∀ j ∈ S, a j = 0 := by
  by_cases hex : ∃ j₁ ∈ S, Real.sin (ω * L j₁) = 0
  · obtain ⟨j₁, hj₁S, hj₁s⟩ := hex
    have hother : ∀ j ∈ S, j ≠ j₁ → a j = 0 := fun j hjS hjne ↦
      (mul_eq_zero.mp (hsin j hjS)).resolve_right fun hjs ↦
        not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hirr j₁ j hjne.symm)
          hω ⟨hj₁s, hjs⟩
    have hterm : a j₁ * (ω * Real.cos (ω * L j₁)) = 0 := by
      rw [← hsum, eq_comm]
      refine Finset.sum_eq_single j₁ (fun j hjS hjne ↦ ?_) (fun h ↦ absurd hj₁S h)
      rw [hother j hjS hjne, zero_mul]
    have ha₁ : a j₁ = 0 :=
      (mul_eq_zero.mp hterm).resolve_right (mul_ne_zero hω (cos_ne_zero_of_sin_eq_zero hj₁s))
    intro j hjS
    by_cases hjj : j = j₁
    · exact hjj ▸ ha₁
    · exact hother j hjS hjj
  · push Not at hex
    exact fun j hjS ↦ (mul_eq_zero.mp (hsin j hjS)).resolve_right (hex j hjS)

private lemma starH2HatToL2_zero_ext {N : ℕ} {L : Fin N → ℝ} :
    starH2HatToL2 L (0 : StarH2Hat L) = 0 :=
  PiLp.ext fun j ↦ by rw [starH2HatToL2_apply, Pi.zero_apply, map_zero, map_zero, PiLp.zero_apply]

/-- **Positive-branch eigenpair classification** (`λ > 0`). -/
theorem starIrrational_pos_eigenpair {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starStdOperator L hL D kMinus).domain) (hψ : (ψ : StarL2 L) ≠ 0)
    {lam : ℝ} (hlam : 0 < lam)
    (heig : starStdOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) :
    let ω := Real.sqrt lam
    (∀ j : Fin N, j.val < D → Real.sin (ω * L j) ≠ 0) ∧
      starIrrationalPosDispersion L D kMinus ω ∧
      (∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) =
        starH2HatToL2 L (c • starIrrationalPosMode L hL D kMinus ω)) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j ≠ 0) := by
  intro ω
  have hω : 0 < ω := Real.sqrt_pos.mpr hlam
  let s := Real.sqrt (-kMinus); have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let κ := ω / s; have hκ : 0 < κ := div_pos hω hs
  let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  obtain ⟨U, c, hU_L2, hc_eq, hdir0, hKirch, hode⟩ := exists_starOperatorLift_data ψ heig j₀
  let a : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / ω
  let b : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / κ
  have hU_pos : ∀ j : Fin N, j.val < D → U j = a j • w22Sin (hL j) ω := fun j hj ↦ by
    have hj_ode := hode j
    rw [twoPhaseConductivity_lt hj, one_smul, neg_eq_iff_eq_neg, ← neg_smul,
      show -lam = -(ω ^ 2) by rw [← Real.sq_sqrt hlam.le]] at hj_ode
    exact eq_smul_w22Sin_of_edgeTrace0_eq_zero (hL j) hω.ne' hj_ode (hdir0 j)
  have hU_neg : ∀ j : Fin N, D ≤ j.val → U j = b j • w22Sinh (hL j) κ := fun j hj ↦ by
    have hj_ode := edgeSecondDerivL2_neg_phase_of_ode hkM hj (hode j)
    rw [show lam / (-kMinus) = κ ^ 2 by
      rw [show -kMinus = s ^ 2 by linarith [Real.sq_sqrt (neg_pos.mpr hkM).le],
        show lam = ω ^ 2 by rw [Real.sq_sqrt hlam.le]]; dsimp [κ]; ring] at hj_ode
    have h := eq_smul_w22Sinh_add_smul_w22CoshSub (hL j) hκ.ne' hj_ode
    rwa [hdir0 j, zero_smul, add_zero] at h
  have hc_sin : ∀ j : Fin N, j.val < D → a j * Real.sin (ω * L j) = c := fun j hj ↦ by
    have h := hc_eq j
    rwa [hU_pos j hj, map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTraceL_w1pSin, smul_eq_mul] at h
  have hc_sinh : ∀ j : Fin N, D ≤ j.val → b j * Real.sinh (κ * L j) = c := fun j hj ↦ by
    have h := hc_eq j
    rwa [hU_neg j hj, map_smul, edgeH2ToH1_w22Sinh, map_smul, edgeTraceL_w1pSinh,
      smul_eq_mul] at h
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hU_neg0 : ∀ j : Fin N, D ≤ j.val → U j = 0 := fun j hj ↦ by
      have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hκ.ne' (hL j).ne')
      have h := hc_sinh j hj; rw [hc0, mul_eq_zero] at h
      rw [hU_neg j hj, h.resolve_right hsh, zero_smul]
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < D),
        a j * (ω * Real.cos (ω * L j)) = 0 := by
      have hneg0 : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < D),
          twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hU_neg0 j (not_lt.mp (Finset.mem_filter.mp hj).2), map_zero, mul_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D),
        hneg0, add_zero] at hKirch
      rw [← hKirch]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjD := (Finset.mem_filter.mp hj).2
      rw [twoPhaseConductivity_lt hjD, one_mul, hU_pos j hjD, map_smul, edgeH2DerivTraceL_w22Sin,
        smul_eq_mul]
    have ha0 := eq_zero_of_mul_sin_eq_zero_of_sum_cos_eq_zero
      (Finset.univ.filter fun j : Fin N ↦ j.val < D) hω.ne' hirr
      (fun j hj ↦ by rw [← hc0]; exact hc_sin j (Finset.mem_filter.mp hj).2) hsum0
    have hU0 : U = 0 := funext fun j ↦ by
      by_cases hj : j.val < D
      · rw [hU_pos j hj, ha0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), zero_smul]; rfl
      · exact hU_neg0 j (not_lt.mp hj)
    exact hψ (by rw [← hU_L2, hU0]; exact starH2HatToL2_zero_ext)
  have hsin_nz : ∀ j : Fin N, j.val < D → Real.sin (ω * L j) ≠ 0 := fun j hj h0 ↦
    hc_ne (by simpa [h0] using (hc_sin j hj).symm)
  have hU_eq : U = c • starIrrationalPosMode L hL D kMinus ω := funext fun j ↦ by
    rw [Pi.smul_apply, starIrrationalPosMode_apply]; split_ifs with hj
    · rw [hU_pos j hj, show a j = c * (Real.sin (ω * L j))⁻¹ by
        rw [← hc_sin j hj, mul_inv_cancel_right₀ (hsin_nz j hj)], smul_smul]
    · have hjD := not_lt.mp hj
      have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hκ.ne' (hL j).ne')
      rw [hU_neg j hjD, show b j = c * (Real.sinh (κ * L j))⁻¹ by
        rw [← hc_sinh j hjD, mul_inv_cancel_right₀ hsh], smul_smul]
  have hdisp : starIrrationalPosDispersion L D kMinus ω := by
    rw [starIrrationalPosDispersion_def]
    rw [hU_eq, kirchhoff_smul_posMode hL hkM ω c, mul_eq_zero] at hKirch
    exact hKirch.resolve_left (mul_ne_zero hc_ne hω.ne')
  have hψ_eq := hU_L2.symm.trans (congrArg (starH2HatToL2 L) hU_eq)
  exact ⟨hsin_nz, hdisp, ⟨c, hc_ne, hψ_eq⟩, fun j ↦
    hψ_eq ▸ starIrrationalPosMode_component_ne_zero hL hkM hω hc_ne hsin_nz j⟩

/-- **Negative-branch eigenpair classification** (`λ < 0`). -/
theorem starIrrational_neg_eigenpair {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starStdOperator L hL D kMinus).domain) (hψ : (ψ : StarL2 L) ≠ 0)
    {lam : ℝ} (hlam : lam < 0)
    (heig : starStdOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) :
    let μ := Real.sqrt (-lam)
    (∀ j : Fin N, D ≤ j.val → Real.sin ((μ / Real.sqrt (-kMinus)) * L j) ≠ 0) ∧
      starIrrationalNegDispersion L D kMinus μ ∧
      (∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) =
        starH2HatToL2 L (c • starIrrationalNegMode L hL D kMinus μ)) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j ≠ 0) := by
  intro μ
  have hμ : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  let s := Real.sqrt (-kMinus); have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let ν := μ / s; have hν : 0 < ν := div_pos hμ hs
  let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  obtain ⟨U, c, hU_L2, hc_eq, hdir0, hKirch, hode⟩ := exists_starOperatorLift_data ψ heig j₀
  let a : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / μ
  let b : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / ν
  have hU_pos : ∀ j : Fin N, j.val < D → U j = a j • w22Sinh (hL j) μ := fun j hj ↦ by
    have hj_ode := hode j
    rw [twoPhaseConductivity_lt hj, one_smul, neg_eq_iff_eq_neg, ← neg_smul,
      show -lam = μ ^ 2 by rw [Real.sq_sqrt (neg_pos.mpr hlam).le]] at hj_ode
    have h := eq_smul_w22Sinh_add_smul_w22CoshSub (hL j) hμ.ne' hj_ode
    rwa [hdir0 j, zero_smul, add_zero] at h
  have hU_neg : ∀ j : Fin N, D ≤ j.val → U j = b j • w22Sin (hL j) ν := fun j hj ↦ by
    have hj_ode := edgeSecondDerivL2_neg_phase_of_ode hkM hj (hode j)
    rw [show lam / (-kMinus) = -(ν ^ 2) by
      rw [show -kMinus = s ^ 2 by linarith [Real.sq_sqrt (neg_pos.mpr hkM).le],
        show lam = -(μ ^ 2) by linarith [Real.sq_sqrt (neg_pos.mpr hlam).le]]; dsimp [ν]; ring]
      at hj_ode
    exact eq_smul_w22Sin_of_edgeTrace0_eq_zero (hL j) hν.ne' hj_ode (hdir0 j)
  have hc_sinh : ∀ j : Fin N, j.val < D → a j * Real.sinh (μ * L j) = c := fun j hj ↦ by
    have h := hc_eq j
    rwa [hU_pos j hj, map_smul, edgeH2ToH1_w22Sinh, map_smul, edgeTraceL_w1pSinh,
      smul_eq_mul] at h
  have hc_sin : ∀ j : Fin N, D ≤ j.val → b j * Real.sin (ν * L j) = c := fun j hj ↦ by
    have h := hc_eq j
    rwa [hU_neg j hj, map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTraceL_w1pSin, smul_eq_mul] at h
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hU_pos0 : ∀ j : Fin N, j.val < D → U j = 0 := fun j hj ↦ by
      have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hμ.ne' (hL j).ne')
      have h := hc_sinh j hj; rw [hc0, mul_eq_zero] at h
      rw [hU_pos j hj, h.resolve_right hsh, zero_smul]
    have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ D ≤ j.val),
        b j * (ν * Real.cos (ν * L j)) = 0 := by
      have hpos0 : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < D),
          twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hU_pos0 j (Finset.mem_filter.mp hj).2, map_zero, mul_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < D),
        hpos0, zero_add] at hKirch
      have hkm : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < D),
          twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) =
          kMinus * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ D ≤ j.val),
            b j * (ν * Real.cos (ν * L j)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr (by ext j; simp [not_lt]) fun j hj ↦ ?_
        have hjD := (Finset.mem_filter.mp hj).2
        rw [twoPhaseConductivity_ge hjD, hU_neg j hjD, map_smul, edgeH2DerivTraceL_w22Sin,
          smul_eq_mul]
      rw [hkm, mul_eq_zero] at hKirch; exact hKirch.resolve_left hkM.ne
    have hb0 := eq_zero_of_mul_sin_eq_zero_of_sum_cos_eq_zero
      (Finset.univ.filter fun j : Fin N ↦ D ≤ j.val) hν.ne' hirr
      (fun j hj ↦ by rw [← hc0]; exact hc_sin j (Finset.mem_filter.mp hj).2) hsum0
    have hU0 : U = 0 := funext fun j ↦ by
      by_cases hj : j.val < D
      · exact hU_pos0 j hj
      · rw [hU_neg j (not_lt.mp hj),
          hb0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hj⟩), zero_smul]; rfl
    exact hψ (by rw [← hU_L2, hU0]; exact starH2HatToL2_zero_ext)
  have hsin_nz : ∀ j : Fin N, D ≤ j.val → Real.sin (ν * L j) ≠ 0 := fun j hj h0 ↦
    hc_ne (by simpa [h0] using (hc_sin j hj).symm)
  have hU_eq : U = c • starIrrationalNegMode L hL D kMinus μ := funext fun j ↦ by
    rw [Pi.smul_apply, starIrrationalNegMode_apply]; split_ifs with hj
    · have hsh := Real.sinh_ne_zero.mpr (mul_ne_zero hμ.ne' (hL j).ne')
      rw [hU_pos j hj, show a j = c * (Real.sinh (μ * L j))⁻¹ by
        rw [← hc_sinh j hj, mul_inv_cancel_right₀ hsh], smul_smul]
    · have hjD := not_lt.mp hj
      rw [hU_neg j hjD, show b j = c * (Real.sin (ν * L j))⁻¹ by
        rw [← hc_sin j hjD, mul_inv_cancel_right₀ (hsin_nz j hjD)], smul_smul]
  have hdisp : starIrrationalNegDispersion L D kMinus μ := by
    rw [starIrrationalNegDispersion_def]
    rw [hU_eq, kirchhoff_smul_negMode hL hkM μ c, mul_eq_zero] at hKirch
    exact hKirch.resolve_left (mul_ne_zero hc_ne hμ.ne')
  have hψ_eq := hU_L2.symm.trans (congrArg (starH2HatToL2 L) hU_eq)
  exact ⟨hsin_nz, hdisp, ⟨c, hc_ne, hψ_eq⟩, fun j ↦
    hψ_eq ▸ starIrrationalNegMode_component_ne_zero hL hkM hμ hc_ne hsin_nz j⟩

/-- **Zero-branch eigenpair classification** (`λ = 0`). -/
theorem starIrrational_zero_eigenpair {N : ℕ} (hN : 1 ≤ N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (D : ℕ) {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (ψ : (starStdOperator L hL D kMinus).domain) (hψ : (ψ : StarL2 L) ≠ 0)
    (heig : starStdOperator L hL D kMinus ψ = 0) :
    starHarmonicResonance L D kMinus ∧
      (∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) = starH2HatToL2 L (c • starHarmonicMode L hL)) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j ≠ 0) := by
  obtain ⟨U, c, hU_L2, hc_eq, hdir0, hKirch, hode⟩ :=
    exists_starOperatorLift_data ψ (by rw [heig, zero_smul] : _ = (0 : ℝ) • _) ⟨0, hN⟩
  have hU_aff : ∀ j : Fin N, U j = (edgeH2DerivTrace0 (hL j) (U j)) • w22Affine (hL j) 1 0 := by
    intro j
    have hj_ode := hode j; rw [zero_smul, neg_eq_zero] at hj_ode
    have hk_nz : twoPhaseConductivity D kMinus j ≠ 0 := by
      rw [twoPhaseConductivity_apply]; split_ifs <;> [exact one_ne_zero; exact hkM]
    have haff := eq_w22Affine (hL j) ((smul_eq_zero_iff_right hk_nz).mp hj_ode)
    rw [hdir0 j] at haff
    have hlin := eq_w22Affine (hL j) (by rw [map_smul, edgeSecondDerivL2_w22Affine, smul_zero] :
      edgeSecondDerivL2 (L j) (edgeH2DerivTrace0 (hL j) (U j) • w22Affine (hL j) 1 0) = 0)
    rw [map_smul, map_smul, edgeH2ToH1_w22Affine, map_smul, edgeTrace0_w1pAffine, smul_zero,
      edgeH2DerivTrace0_w22Affine, smul_eq_mul, mul_one] at hlin
    exact haff.trans hlin.symm
  have hU_eq : U = c • starHarmonicMode L hL := funext fun j ↦ by
    have htr := hc_eq j
    rw [hU_aff j, map_smul, edgeH2ToH1_w22Affine, map_smul, edgeTraceL_w1pAffine, one_mul,
      add_zero, smul_eq_mul] at htr
    rw [hU_aff j, show edgeH2DerivTrace0 (hL j) (U j) = c * (L j)⁻¹ by
      rw [← htr, mul_inv_cancel_right₀ (hL j).ne'], Pi.smul_apply, starHarmonicMode_apply,
      smul_smul]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hψ (by
    rw [← hU_L2, hU_eq, hc0, zero_smul]; exact starH2HatToL2_zero_ext)
  have hres : starHarmonicResonance L D kMinus := by
    rw [starHarmonicResonance_def]
    have hterm : ∀ j : Fin N,
        twoPhaseConductivity D kMinus j * edgeH2DerivTraceL (hL j) (U j) =
          c * (twoPhaseConductivity D kMinus j / L j) := fun j ↦ by
      rw [hU_eq, Pi.smul_apply, starHarmonicMode_apply, map_smul, map_smul,
        edgeH2DerivTraceL_w22Affine, smul_eq_mul, smul_eq_mul, mul_one, div_eq_mul_inv]; ring
    simp_rw [hterm, ← Finset.mul_sum] at hKirch
    exact (mul_eq_zero.mp hKirch).resolve_left hc_ne
  have hψ_eq := hU_L2.symm.trans (congrArg (starH2HatToL2 L) hU_eq)
  exact ⟨hres, ⟨c, hc_ne, hψ_eq⟩, fun j ↦
    hψ_eq ▸ starHarmonicMode_component_ne_zero hL hc_ne j⟩

/-- **Edge nonvanishing** across all three spectral branches (`λ > 0`, `λ < 0`, `λ = 0`). -/
theorem starIrrational_eigenvector_component_ne_zero {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starStdOperator L hL D kMinus).domain) (hψ : (ψ : StarL2 L) ≠ 0)
    {lam : ℝ} (heig : starStdOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) (j : Fin N) :
    (ψ : StarL2 L) j ≠ 0 := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · exact (starIrrational_neg_eigenpair hD hDN hL hirr hkM ψ hψ hneg heig).2.2.2 j
  · rw [zero_smul] at heig
    exact (starIrrational_zero_eigenpair (lt_of_lt_of_le hD hDN.le) hL D hkM.ne ψ hψ heig).2.2 j
  · exact (starIrrational_pos_eigenpair hD hDN hL hirr hkM ψ hψ hpos heig).2.2.2 j

private lemma eq_div_smul_of_eq_mode {N : ℕ} {L : Fin N → ℝ} {ψ₁ ψ₂ : StarL2 L} {U : StarH2Hat L}
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (h1 : ψ₁ = starH2HatToL2 L (c₁ • U))
    (h2 : ψ₂ = starH2HatToL2 L (c₂ • U)) : ψ₂ = (c₂ / c₁) • ψ₁ := by
  rw [h1, h2]; refine PiLp.ext fun j ↦ ?_
  simp only [starH2HatToL2_apply, PiLp.smul_apply, Pi.smul_apply, map_smul, smul_smul,
    div_mul_cancel₀ _ hc₁]

/-- **Simplicity of all eigenvalues** (`λ > 0`, `λ < 0`, and `λ = 0`). -/
theorem starIrrational_eigenvalue_simple {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) {lam : ℝ}
    (ψ₁ ψ₂ : (starStdOperator L hL D kMinus).domain) (hψ₁ : (ψ₁ : StarL2 L) ≠ 0)
    (h₁ : starStdOperator L hL D kMinus ψ₁ = lam • (ψ₁ : StarL2 L))
    (h₂ : starStdOperator L hL D kMinus ψ₂ = lam • (ψ₂ : StarL2 L)) :
    ∃ α : ℝ, (ψ₂ : StarL2 L) = α • (ψ₁ : StarL2 L) := by
  by_cases hψ₂ : (ψ₂ : StarL2 L) = 0
  · exact ⟨0, by rw [hψ₂, zero_smul]⟩
  · rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · obtain ⟨_, _, ⟨c₁, hc₁, h1⟩, _⟩ :=
        starIrrational_neg_eigenpair hD hDN hL hirr hkM ψ₁ hψ₁ hneg h₁
      obtain ⟨_, _, ⟨c₂, _, h2⟩, _⟩ :=
        starIrrational_neg_eigenpair hD hDN hL hirr hkM ψ₂ hψ₂ hneg h₂
      exact ⟨c₂ / c₁, eq_div_smul_of_eq_mode hc₁ h1 h2⟩
    · rw [zero_smul] at h₁ h₂
      have hN := lt_of_lt_of_le hD hDN.le
      obtain ⟨_, ⟨c₁, hc₁, h1⟩, _⟩ := starIrrational_zero_eigenpair hN hL D hkM.ne ψ₁ hψ₁ h₁
      obtain ⟨_, ⟨c₂, _, h2⟩, _⟩ := starIrrational_zero_eigenpair hN hL D hkM.ne ψ₂ hψ₂ h₂
      exact ⟨c₂ / c₁, eq_div_smul_of_eq_mode hc₁ h1 h2⟩
    · obtain ⟨_, _, ⟨c₁, hc₁, h1⟩, _⟩ :=
        starIrrational_pos_eigenpair hD hDN hL hirr hkM ψ₁ hψ₁ hpos h₁
      obtain ⟨_, _, ⟨c₂, _, h2⟩, _⟩ :=
        starIrrational_pos_eigenpair hD hDN hL hirr hkM ψ₂ hψ₂ hpos h₂
      exact ⟨c₂ / c₁, eq_div_smul_of_eq_mode hc₁ h1 h2⟩

/-- **Complete 3-branch eigenpair trichotomy with closed-form ratio formula**. -/
theorem starIrrational_eigenpair_trichotomy {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starStdOperator L hL D kMinus).domain) (hψ : (ψ : StarL2 L) ≠ 0)
    {lam : ℝ} (heig : starStdOperator L hL D kMinus ψ = lam • (ψ : StarL2 L)) :
    let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
    (0 < lam ∧ let ω := Real.sqrt lam;
      (∀ j : Fin N, j.val < D → Real.sin (ω * L j) ≠ 0) ∧
      starIrrationalPosDispersion L D kMinus ω ∧
      ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, (ψ : StarL2 L) j =
        if j.val < D then
          (α * (Real.sin (ω * L j₀) / Real.sin (ω * L j))) •
            edgeValueL2 (L j) (w1pSin (hL j) ω)
        else
          (α * (Real.sin (ω * L j₀) /
              Real.sinh ((ω / Real.sqrt (-kMinus)) * L j))) •
            edgeValueL2 (L j) (w1pSinh (hL j) (ω / Real.sqrt (-kMinus)))) ∨
    (lam < 0 ∧ let μ := Real.sqrt (-lam);
      (∀ j : Fin N, D ≤ j.val →
        Real.sin ((μ / Real.sqrt (-kMinus)) * L j) ≠ 0) ∧
      starIrrationalNegDispersion L D kMinus μ ∧
      ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, (ψ : StarL2 L) j =
        if j.val < D then
          (α * (Real.sinh (μ * L j₀) / Real.sinh (μ * L j))) •
            edgeValueL2 (L j) (w1pSinh (hL j) μ)
        else
          (α * (Real.sinh (μ * L j₀) /
              Real.sin ((μ / Real.sqrt (-kMinus)) * L j))) •
            edgeValueL2 (L j) (w1pSin (hL j) (μ / Real.sqrt (-kMinus)))) ∨
    (lam = 0 ∧ starHarmonicResonance L D kMinus ∧
      ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, (ψ : StarL2 L) j =
        (α * (L j₀ / L j)) • edgeValueL2 (L j) (w1pAffine (hL j) 1 0)) := by
  intro j₀
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · right; left
    obtain ⟨hsin, hdisp, ⟨c, hc, hψ_eq⟩, _⟩ :=
      starIrrational_neg_eigenpair hD hDN hL hirr hkM ψ hψ hneg heig
    have hμ : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
    have hsh0 := Real.sinh_ne_zero.mpr (mul_ne_zero hμ.ne' (hL j₀).ne')
    refine ⟨hneg, hsin, hdisp, c / Real.sinh (Real.sqrt (-lam) * L j₀), div_ne_zero hc hsh0,
      fun j ↦ hψ_eq ▸ by simpa only [j₀] using
        starH2HatToL2_smul_negMode_eq_amp hD hDN hL kMinus (Real.sqrt (-lam)) c hμ.ne' j⟩
  · right; right; rw [zero_smul] at heig
    have hN := lt_of_lt_of_le hD hDN.le
    obtain ⟨hres, ⟨c, hc, hψ_eq⟩, _⟩ := starIrrational_zero_eigenpair hN hL D hkM.ne ψ hψ heig
    refine ⟨rfl, hres, c / L j₀, div_ne_zero hc (hL j₀).ne', fun j ↦ hψ_eq ▸ by
      simpa only [j₀] using starH2HatToL2_smul_harmonicMode_eq_amp hN hL c j⟩
  · left
    obtain ⟨hsin, hdisp, ⟨c, hc, hψ_eq⟩, _⟩ :=
      starIrrational_pos_eigenpair hD hDN hL hirr hkM ψ hψ hpos heig
    refine ⟨hpos, hsin, hdisp, c / Real.sin (Real.sqrt lam * L j₀), div_ne_zero hc (hsin j₀ hD),
      fun j ↦ hψ_eq ▸ by simpa only [j₀] using
        starH2HatToL2_smul_posMode_eq_amp hD hDN hL kMinus (Real.sqrt lam) c (hsin j₀ hD) j⟩

/-! ### 4. Repaired Proposition `\label{base_bis}` -/

private lemma separableSpace_starL2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    SeparableSpace (StarL2 L) := by
  have : ∀ j : Fin N, SeparableSpace (EdgeL2 (L j)) := fun j ↦ by
    let b := intervalSineHilbertBasis (hL j)
    have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
    exact b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeL2 (L j))).symm
  exact e.surjective.denseRange.separableSpace e.continuous

private lemma not_finiteDimensional_starL2 {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) : ¬ FiniteDimensional ℝ (StarL2 L) := by
  let j₀ : Fin N := ⟨0, hN⟩
  let b := intervalSineHilbertBasis (hL j₀)
  let v : ℕ → StarL2 L := fun n ↦
    WithLp.toLp 2 (fun j : Fin N ↦ if h : j = j₀ then h ▸ b n else 0)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n
    rw [inner_starL2_eq_sum, Finset.sum_eq_single j₀]
    · simp only [v]; exact orthonormal_iff_ite.mp b.orthonormal m n
    · intro j _ hj; simp [v, hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  exact not_finiteDimensional_of_orthonormal_nat hv

/-- **Repaired Proposition `\label{base_bis}`**: whenever `1 ≤ D < N`, `0 < L j`, `kMinus < 0`,
and `L i / L j ∉ ℚ` for `i ≠ j`, `StarL2 L` admits a `HilbertBasis ℕ ℝ (StarL2 L)` consisting
of simple, everywhere-nonvanishing eigenvectors of `starStdOperator L hL D kMinus`, each
classified by the three-branch dispersion/resonance characterization and closed-form mode
formula. -/
theorem exists_hilbertBasis_starStdOperator_irrational {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
    ∃ (b : HilbertBasis ℕ ℝ (StarL2 L)) (eig : ℕ → ℝ), ∀ n : ℕ,
      (∃ h : b n ∈ (starStdOperator L hL D kMinus).domain,
        starStdOperator L hL D kMinus ⟨b n, h⟩ = eig n • b n) ∧
      (∀ φ : (starStdOperator L hL D kMinus).domain,
        starStdOperator L hL D kMinus φ = eig n • (φ : StarL2 L) →
        ∃ α : ℝ, (φ : StarL2 L) = α • b n) ∧
      (∀ j : Fin N, b n j ≠ 0) ∧
      ((0 < eig n ∧ let ω := Real.sqrt (eig n);
        (∀ j : Fin N, j.val < D → Real.sin (ω * L j) ≠ 0) ∧
        starIrrationalPosDispersion L D kMinus ω ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, b n j =
          if j.val < D then
            (α * (Real.sin (ω * L j₀) / Real.sin (ω * L j))) •
              edgeValueL2 (L j) (w1pSin (hL j) ω)
          else
            (α * (Real.sin (ω * L j₀) /
                Real.sinh ((ω / Real.sqrt (-kMinus)) * L j))) •
              edgeValueL2 (L j) (w1pSinh (hL j) (ω / Real.sqrt (-kMinus)))) ∨
      (eig n < 0 ∧ let μ := Real.sqrt (-eig n);
        (∀ j : Fin N, D ≤ j.val →
          Real.sin ((μ / Real.sqrt (-kMinus)) * L j) ≠ 0) ∧
        starIrrationalNegDispersion L D kMinus μ ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, b n j =
          if j.val < D then
            (α * (Real.sinh (μ * L j₀) / Real.sinh (μ * L j))) •
              edgeValueL2 (L j) (w1pSinh (hL j) μ)
          else
            (α * (Real.sinh (μ * L j₀) /
                Real.sin ((μ / Real.sqrt (-kMinus)) * L j))) •
              edgeValueL2 (L j) (w1pSin (hL j) (μ / Real.sqrt (-kMinus)))) ∨
      (eig n = 0 ∧ starHarmonicResonance L D kMinus ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, b n j =
          (α * (L j₀ / L j)) • edgeValueL2 (L j) (w1pAffine (hL j) 1 0))) := by
  have hN : 1 ≤ N := lt_of_lt_of_le hD hDN.le
  obtain ⟨μ₀, R, hR, hcomp⟩ :=
    exists_isResolventAt_isCompactOperator_starStdOperator hN L hL D hkM
  have : SeparableSpace (StarL2 L) := separableSpace_starL2 hL
  obtain ⟨b, eig, hb⟩ := exists_hilbertBasis_nat_eigenvectors_of_isResolventAt
    (not_finiteDimensional_starL2 hN hL) (isFormalAdjoint_starStdOperator L hL D kMinus) hR hcomp
  refine ⟨b, eig, fun n ↦ ?_⟩
  obtain ⟨hmem, heig⟩ := hb n
  have hbn_ne : b n ≠ 0 := by
    intro h0; have hn := b.orthonormal.1 n; rw [h0, norm_zero] at hn; norm_num at hn
  let ψ : (starStdOperator L hL D kMinus).domain := ⟨b n, hmem⟩
  exact ⟨⟨hmem, heig⟩,
    fun φ hφ ↦ starIrrational_eigenvalue_simple hD hDN hL hirr hkM ψ φ hbn_ne heig hφ,
    fun j ↦ starIrrational_eigenvector_component_ne_zero hD hDN hL hirr hkM ψ hbn_ne heig j,
    starIrrational_eigenpair_trichotomy hD hDN hL hirr hkM ψ hbn_ne heig⟩

/-! ### 5. Infinitely many negative and positive eigenvalues and counterexamples -/

private lemma mul_cot_gt_of_small {β c B d : ℝ} (hβ : 0 < β) (hc : 0 < c) (hB : 0 < B)
    (hd : 0 < d) (hd_pi : d ≤ (Real.pi / 3) / c) (hd_B : d ≤ β / (4 * c * B)) :
    B < β * (Real.cos (d * c) / Real.sin (d * c)) := by
  let θ := d * c
  have hθ_pos : 0 < θ := mul_pos hd hc
  have hθ_le : θ ≤ Real.pi / 3 := (le_div_iff₀ hc).mp hd_pi
  have hlt_pi : θ < Real.pi := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
  have hcos_ge : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_pos.le, hlt_pi.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
  have hcot : 1 / (2 * θ) ≤ Real.cos θ / Real.sin θ := by
    calc 1 / (2 * θ) = (1 / 2 : ℝ) / θ := by ring
      _ ≤ Real.cos θ / Real.sin θ := div_le_div₀ (by positivity) hcos_ge
        (Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt_pi) (Real.sin_le hθ_pos.le)
  have hθ_bd : 4 * θ * B ≤ β := by
    have h1 : d * (4 * c * B) ≤ β := (le_div_iff₀ (by positivity)).mp hd_B
    linarith [show θ = d * c from rfl]
  have hB2 : B < β / (2 * θ) := by
    rw [lt_div_iff₀ (mul_pos two_pos hθ_pos)]; linarith [mul_pos hθ_pos hB]
  exact lt_of_lt_of_le hB2 (by rw [show β / (2 * θ) = β * (1 / (2 * θ)) by ring]; gcongr)

private lemma continuousOn_sum_finset {α : Type*} (S : Finset α) (f : α → ℝ → ℝ) (s : Set ℝ)
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_sum_finset {α : Type*} (S : Finset α) (f : α → ℝ → ℝ) (x₀ : ℝ)
    (hf : ∀ i ∈ S, ContinuousAt (f i) x₀) : ContinuousAt (fun x ↦ ∑ i ∈ S, f i x) x₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_coth_div {N : ℕ} (T : Finset (Fin N)) (a : Fin N → ℝ)
    (ha : ∀ j ∈ T, 0 < a j) (α : ℝ) :
    ContinuousOn (fun x : ℝ ↦ α * ∑ j ∈ T, Real.cosh (a j * x) / Real.sinh (a j * x))
      (Ioi 0) :=
  ContinuousOn.mul continuousOn_const (continuousOn_sum_finset T _ _ fun j hj ↦
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn.div
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
      fun _ hx ↦ Real.sinh_ne_zero.mpr (mul_ne_zero (ha j hj).ne' (mem_Ioi.mp hx).ne'))

private lemma continuousAt_sub_sum_erase_cot {N : ℕ} (S : Finset (Fin N)) (j₀ : Fin N)
    (c : Fin N → ℝ) (β : ℝ) {g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀) (hg : ContinuousOn g (Ioi 0))
    (hsin : ∀ j ∈ S, j ≠ j₀ → Real.sin (x₀ * c j) ≠ 0) :
    ContinuousAt (fun x ↦ g x - β * ∑ j ∈ S.erase j₀, Real.cos (x * c j) / Real.sin (x * c j))
      x₀ :=
  (hg.continuousAt (Ioi_mem_nhds hx₀)).sub
    (continuousAt_const.mul (continuousAt_sum_finset _ _ _ fun j hj ↦
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt.div
        (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
        (hsin j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)))

private lemma exists_root_sub_mul_cot_in_Ioo {N : ℕ} (S : Finset (Fin N)) (j₀ : Fin N)
    (hj₀ : j₀ ∈ S) {c : Fin N → ℝ} (hc : ∀ j, 0 < c j)
    (hcirr : ∀ i j : Fin N, i ≠ j → c i / c j ∉ Set.range ((↑) : ℚ → ℝ))
    {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) (m : ℕ) :
    ∃ x ∈ Ioo (((m + 1 : ℕ) : ℝ) * Real.pi / c j₀) (((m + 2 : ℕ) : ℝ) * Real.pi / c j₀),
      (∀ j ∈ S, Real.sin (x * c j) ≠ 0) ∧
      g x - β * ∑ j ∈ S, Real.cos (x * c j) / Real.sin (x * c j) = 0 := by
  classical
  let a : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / c j₀
  let b : ℝ := ((m + 2 : ℕ) : ℝ) * Real.pi / c j₀
  have ha_pos : 0 < a := div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) Real.pi_pos) (hc j₀)
  have hab : a < b := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by push_cast; linarith) Real.pi_pos) (hc j₀)
  let poles : Finset ℝ := (S.biUnion fun j ↦ (Finset.Icc 1 (Nat.ceil (b * c j) + 1)).image
    fun n : ℕ ↦ (n : ℝ) * Real.pi / c j).filter fun x ↦ a < x ∧ x ≤ b
  have hb_le : m + 2 ≤ Nat.ceil (b * c j₀) + 1 := by
    have h1 : ((m + 2 : ℕ) : ℝ) ≤ (Nat.ceil (b * c j₀) : ℝ) := by
      have hbc : b * c j₀ = ((m + 2 : ℕ) : ℝ) * Real.pi := div_mul_cancel₀ _ (hc j₀).ne'
      calc ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * Real.pi :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
        _ = b * c j₀ := hbc.symm
        _ ≤ _ := Nat.le_ceil _
    exact Nat.le_succ_of_le (Nat.cast_le (α := ℝ).mp h1)
  have hb_mem : b ∈ poles := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j₀, hj₀,
    Finset.mem_image.mpr ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, hb_le⟩, rfl⟩⟩, hab, le_rfl⟩
  let xStar : ℝ := poles.min' ⟨b, hb_mem⟩
  have hxStar_mem : xStar ∈ poles := Finset.min'_mem poles ⟨b, hb_mem⟩
  obtain ⟨haxStar, hxStar_le⟩ := (Finset.mem_filter.mp hxStar_mem).2
  have hxStar_pos : 0 < xStar := lt_trans ha_pos haxStar
  have hsin_Ioo : ∀ x ∈ Ioo a xStar, ∀ j ∈ S, Real.sin (x * c j) ≠ 0 := fun x hx j hj h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
    have hk_pos : 0 < k := by
      have h1 : (0 : ℝ) < (k : ℝ) * Real.pi := by
        rw [hk]; exact mul_pos (lt_trans ha_pos hx.1) (hc j)
      exact_mod_cast (mul_pos_iff_of_pos_right Real.pi_pos).mp h1
    let n := k.toNat
    have hkn : (k : ℝ) = (n : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    have hxn : x = (n : ℝ) * Real.pi / c j := by
      rw [← hkn, hk, mul_div_cancel_right₀ _ (hc j).ne']
    have hn_real : (n : ℝ) ≤ (Nat.ceil (b * c j) : ℝ) := calc
      (n : ℝ) ≤ (n : ℝ) * Real.pi :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
      _ = x * c j := by rw [hxn, div_mul_cancel₀ _ (hc j).ne']
      _ ≤ b * c j := mul_le_mul_of_nonneg_right (hx.2.le.trans hxStar_le) (hc j).le
      _ ≤ (Nat.ceil (b * c j) : ℝ) := Nat.le_ceil _
    exact not_lt_of_ge (Finset.min'_le poles x (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨by
        dsimp [n]; omega, Nat.le_succ_of_le (Nat.cast_le (α := ℝ).mp hn_real)⟩, hxn.symm⟩⟩,
        hx.1, hx.2.le.trans hxStar_le⟩)) hx.2
  obtain ⟨jStar, hjStar_S, hjStar_img⟩ :=
    Finset.mem_biUnion.mp (Finset.mem_filter.mp hxStar_mem).1
  obtain ⟨nStar, _, hnStar_eq⟩ := Finset.mem_image.mp hjStar_img
  have hxa_sin0 : Real.sin (a * c j₀) = 0 := by
    rw [show a * c j₀ = ((m + 1 : ℕ) : ℝ) * Real.pi from div_mul_cancel₀ _ (hc j₀).ne',
      Real.sin_nat_mul_pi]
  have hxStar_sin0 : Real.sin (xStar * c jStar) = 0 := by
    rw [← hnStar_eq, div_mul_cancel₀ _ (hc jStar).ne', Real.sin_nat_mul_pi]
  let gL : ℝ → ℝ := fun x ↦ g x - β * ∑ j ∈ S.erase j₀, Real.cos (x * c j) / Real.sin (x * c j)
  let gR : ℝ → ℝ := fun x ↦
    g x - β * ∑ j ∈ S.erase jStar, Real.cos (x * c j) / Real.sin (x * c j)
  have hgL_cont := continuousAt_sub_sum_erase_cot S j₀ c β ha_pos hg fun j _ hjne h0 ↦
    not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hcirr j₀ j hjne.symm)
      ha_pos.ne' ⟨hxa_sin0, h0⟩
  have hgR_cont := continuousAt_sub_sum_erase_cot S jStar c β hxStar_pos hg fun j _ hjne h0 ↦
    not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hcirr jStar j hjne.symm)
      hxStar_pos.ne' ⟨hxStar_sin0, h0⟩
  obtain ⟨δL, hδL_pos, hδL_ball⟩ := Metric.continuousAt_iff.mp hgL_cont 1 zero_lt_one
  let BL := max (gL a + 1) 1
  have hBL_pos : 0 < BL := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let dL := min (δL / 2) (min ((xStar - a) / 3)
    (min ((Real.pi / 3) / c j₀) (β / (4 * c j₀ * BL))))
  have hdL_pos : 0 < dL := lt_min (half_pos hδL_pos) (lt_min (div_pos (sub_pos.mpr haxStar)
    (by norm_num)) (lt_min (div_pos (div_pos Real.pi_pos (by norm_num)) (hc j₀))
      (div_pos hβ (mul_pos (mul_pos (by norm_num) (hc j₀)) hBL_pos))))
  let xL := a + dL
  have hxL_val : gL xL - β * (Real.cos (xL * c j₀) / Real.sin (xL * c j₀)) < 0 := by
    have hd : dist xL a < δL := by
      rw [Real.dist_eq, show xL - a = dL by simp [xL], abs_of_pos hdL_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδL_pos)
    have hgL_lt : gL xL < BL := lt_of_lt_of_le (by linarith [(abs_lt.mp (hδL_ball hd)).2])
      (le_max_left _ _)
    have hcot_eq : Real.cos (xL * c j₀) / Real.sin (xL * c j₀) =
        Real.cos (dL * c j₀) / Real.sin (dL * c j₀) := by
      have harg : xL * c j₀ = dL * c j₀ + ((m + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [xL, a]; rw [add_mul, div_mul_cancel₀ _ (hc j₀).ne']; ring
      rw [harg, Real.cos_add, Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      simp only [mul_zero, sub_zero, add_zero]
      exact mul_div_mul_right _ _ (pow_ne_zero (m + 1) (by norm_num))
    have hbig := mul_cot_gt_of_small hβ (hc j₀) hBL_pos hdL_pos
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [← hcot_eq] at hbig; exact sub_neg.mpr (lt_trans hgL_lt hbig)
  obtain ⟨δR, hδR_pos, hδR_ball⟩ := Metric.continuousAt_iff.mp hgR_cont 1 zero_lt_one
  let BR := min (gR xStar - 1) (-1)
  have hBR_neg : BR < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let dR := min (δR / 2) (min ((xStar - a) / 3)
    (min ((Real.pi / 3) / c jStar) (β / (4 * c jStar * (-BR)))))
  have hdR_pos : 0 < dR := lt_min (half_pos hδR_pos) (lt_min (div_pos (sub_pos.mpr haxStar)
    (by norm_num)) (lt_min (div_pos (div_pos Real.pi_pos (by norm_num)) (hc jStar))
      (div_pos hβ (mul_pos (mul_pos (by norm_num) (hc jStar)) (neg_pos.mpr hBR_neg)))))
  let xR := xStar - dR
  have hxL_lt_xR : xL < xR := by
    have hd1 : dL ≤ (xStar - a) / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hd2 : dR ≤ (xStar - a) / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp [xL, xR]; linarith
  have hxR_val : 0 < gR xR - β * (Real.cos (xR * c jStar) / Real.sin (xR * c jStar)) := by
    have hd : dist xR xStar < δR := by
      rw [Real.dist_eq, show xR - xStar = -dR by simp [xR], abs_neg, abs_of_pos hdR_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδR_pos)
    have hgR_gt : BR < gR xR := lt_of_le_of_lt (min_le_left _ _)
      (by linarith [(abs_lt.mp (hδR_ball hd)).1])
    have hcot_eq : Real.cos (xR * c jStar) / Real.sin (xR * c jStar) =
        -(Real.cos (dR * c jStar) / Real.sin (dR * c jStar)) := by
      have harg : xR * c jStar = (nStar : ℝ) * Real.pi - dR * c jStar := by
        dsimp [xR]; rw [sub_mul, ← hnStar_eq, div_mul_cancel₀ _ (hc jStar).ne']
      rw [harg, Real.cos_nat_mul_pi_sub, Real.sin_nat_mul_pi_sub, div_neg,
        mul_div_mul_left _ _ (pow_ne_zero nStar (by norm_num))]
    have hbig := mul_cot_gt_of_small hβ (hc jStar) (neg_pos.mpr hBR_neg) hdR_pos
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    rw [hcot_eq, mul_neg, sub_neg_eq_add]; linarith
  let F : ℝ → ℝ := fun x ↦ g x - β * ∑ j ∈ S, Real.cos (x * c j) / Real.sin (x * c j)
  have hFL : F xL = gL xL - β * (Real.cos (xL * c j₀) / Real.sin (xL * c j₀)) := by
    dsimp [F, gL]; rw [← Finset.add_sum_erase S _ hj₀]; ring
  have hFR : F xR = gR xR - β * (Real.cos (xR * c jStar) / Real.sin (xR * c jStar)) := by
    dsimp [F, gR]; rw [← Finset.add_sum_erase S _ hjStar_S]; ring
  have hxL_Ioo : xL ∈ Ioo a xStar := ⟨by dsimp [xL]; linarith, by dsimp [xL]; linarith⟩
  have hxR_Ioo : xR ∈ Ioo a xStar := ⟨lt_trans hxL_Ioo.1 hxL_lt_xR, by dsimp [xR]; linarith⟩
  have hF_cont : ContinuousOn F (Icc xL xR) := fun x hx ↦ by
    have hx_Ioo : x ∈ Ioo a xStar :=
      ⟨lt_of_lt_of_le hxL_Ioo.1 hx.1, lt_of_le_of_lt hx.2 hxR_Ioo.2⟩
    exact ((hg.continuousAt (Ioi_mem_nhds (lt_trans ha_pos hx_Ioo.1))).sub
      (continuousAt_const.mul (continuousAt_sum_finset _ _ _ fun j hj ↦
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt.div
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
          (hsin_Ioo x hx_Ioo j hj)))).continuousWithinAt
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Ioo hxL_lt_xR.le hF_cont
    ⟨hFL.symm ▸ hxL_val, hFR.symm ▸ hxR_val⟩
  have hx_Ioo : x ∈ Ioo a xStar := ⟨lt_trans hxL_Ioo.1 hx_mem.1, lt_trans hx_mem.2 hxR_Ioo.2⟩
  exact ⟨x, ⟨hx_Ioo.1, lt_of_lt_of_le hx_Ioo.2 hxStar_le⟩, hsin_Ioo x hx_Ioo, hx_eq⟩

private lemma starL2_apply_eq_zero {N : ℕ} {L : Fin N → ℝ} {ψ : StarL2 L} (hψ : ψ = 0)
    (j : Fin N) : ψ j = 0 := by rw [hψ, PiLp.zero_apply]

/-- **Existence of infinitely many negative eigenvalues** for every irrational-length star graph
with `1 ≤ D < N` and `kMinus < 0`. -/
theorem exists_infinite_neg_eigenvalues_starStdOperator_irrational {N D : ℕ} (_hD : 1 ≤ D)
    (hDN : D < N) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (μ : ℕ → ℝ) (ψ : ℕ → (starStdOperator L hL D kMinus).domain), ∀ m : ℕ,
      0 < μ m ∧ μ m < μ (m + 1) ∧ (ψ m : StarL2 L) ≠ 0 ∧
      starStdOperator L hL D kMinus (ψ m) = (-(μ m ^ 2)) • (ψ m : StarL2 L) := by
  let s := Real.sqrt (-kMinus); have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let S := Finset.univ.filter fun j : Fin N ↦ D ≤ j.val
  let T := Finset.univ.filter fun j : Fin N ↦ j.val < D
  let j₀ : Fin N := ⟨D, hDN⟩; let c : Fin N → ℝ := fun j ↦ L j / s
  have hc : ∀ j, 0 < c j := fun j ↦ div_pos (hL j) hs
  have hcirr : ∀ i j : Fin N, i ≠ j → c i / c j ∉ Set.range ((↑) : ℚ → ℝ) := fun i j hij ↦ by
    simpa only [c, div_div_div_cancel_right₀ hs.ne'] using hirr i j hij
  have hstep : ∀ m : ℕ, ∃ μ ∈ Ioo (((m + 1 : ℕ) : ℝ) * Real.pi / c j₀)
      (((m + 2 : ℕ) : ℝ) * Real.pi / c j₀),
      (∀ j : Fin N, D ≤ j.val → Real.sin ((μ / s) * L j) ≠ 0) ∧
      starIrrationalNegDispersion L D kMinus μ := fun m ↦ by
    obtain ⟨μ, hμ_mem, hsin, hdisp⟩ := exists_root_sub_mul_cot_in_Ioo S j₀
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, le_rfl⟩) hc hcirr hs
      (continuousOn_sum_coth_div T L (fun j _ ↦ hL j) 1) m
    refine ⟨μ, hμ_mem, fun j hj ↦ ?_, ?_⟩
    · simpa only [show μ * c j = (μ / s) * L j by dsimp [c]; ring] using
        hsin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · rw [starIrrationalNegDispersion_def]
      simpa only [one_mul, S, T, mul_comm (L _),
        show ∀ j : Fin N, μ * c j = (μ / s) * L j by intro j; dsimp [c]; ring] using hdisp
  let μ : ℕ → ℝ := fun m ↦ (hstep m).choose
  have hμ_spec : ∀ m, _ := fun m ↦ (hstep m).choose_spec
  have hμ_pos : ∀ m, 0 < μ m := fun m ↦ lt_of_le_of_lt
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (hc j₀).le) (hμ_spec m).1.1
  have hmem : ∀ m : ℕ, starH2HatToL2 L ((1 : ℝ) • starIrrationalNegMode L hL D kMinus (μ m)) ∈
      (starStdOperator L hL D kMinus).domain := fun m ↦
    starIrrationalNegMode_mem_domain hL hkM (hμ_pos m) (hμ_spec m).2.1 (hμ_spec m).2.2 1
  refine ⟨μ, fun m ↦ ⟨_, hmem m⟩, fun m ↦ ⟨hμ_pos m,
    lt_trans (hμ_spec m).1.2 (by simpa only [Nat.add_assoc] using (hμ_spec (m + 1)).1.1),
    fun h0 ↦ starIrrationalNegMode_component_ne_zero hL hkM (hμ_pos m) one_ne_zero
      (hμ_spec m).2.1 j₀ (starL2_apply_eq_zero h0 j₀),
    starIrrationalNegMode_eigenvector hL hkM (μ := μ m) (c := 1) (hmem m)⟩⟩

/-- **Existence of infinitely many positive eigenvalues** for every irrational-length star graph
with `1 ≤ D < N` and `kMinus < 0`. -/
theorem exists_infinite_pos_eigenvalues_starStdOperator_irrational {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (ω : ℕ → ℝ) (ψ : ℕ → (starStdOperator L hL D kMinus).domain), ∀ m : ℕ,
      0 < ω m ∧ ω m < ω (m + 1) ∧ (ψ m : StarL2 L) ≠ 0 ∧
      starStdOperator L hL D kMinus (ψ m) = (ω m ^ 2) • (ψ m : StarL2 L) := by
  let s := Real.sqrt (-kMinus); have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let S := Finset.univ.filter fun j : Fin N ↦ j.val < D
  let T := Finset.univ.filter fun j : Fin N ↦ D ≤ j.val
  let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  have hstep : ∀ m : ℕ, ∃ ω ∈ Ioo (((m + 1 : ℕ) : ℝ) * Real.pi / L j₀)
      (((m + 2 : ℕ) : ℝ) * Real.pi / L j₀),
      (∀ j : Fin N, j.val < D → Real.sin (ω * L j) ≠ 0) ∧
      starIrrationalPosDispersion L D kMinus ω := fun m ↦ by
    obtain ⟨ω, hω_mem, hsin, hdisp⟩ := exists_root_sub_mul_cot_in_Ioo S j₀
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hD⟩) hL hirr one_pos
      (continuousOn_sum_coth_div T (fun j ↦ L j / s) (fun j _ ↦ div_pos (hL j) hs) s) m
    refine ⟨ω, hω_mem, fun j hj ↦ hsin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), ?_⟩
    rw [starIrrationalPosDispersion_def]
    have hdisp' : (s * ∑ j ∈ T, Real.cosh ((ω / s) * L j) / Real.sinh ((ω / s) * L j)) -
        ∑ j ∈ S, Real.cos (ω * L j) / Real.sin (ω * L j) = 0 := by
      simpa only [one_mul, div_mul_eq_mul_div, mul_comm (L _)] using hdisp
    linarith
  let ω : ℕ → ℝ := fun m ↦ (hstep m).choose
  have hω_spec : ∀ m, _ := fun m ↦ (hstep m).choose_spec
  have hω_pos : ∀ m, 0 < ω m := fun m ↦ lt_of_le_of_lt
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (hL j₀).le) (hω_spec m).1.1
  have hmem : ∀ m : ℕ, starH2HatToL2 L ((1 : ℝ) • starIrrationalPosMode L hL D kMinus (ω m)) ∈
      (starStdOperator L hL D kMinus).domain := fun m ↦
    starIrrationalPosMode_mem_domain hL hkM (hω_pos m) (hω_spec m).2.1 (hω_spec m).2.2 1
  refine ⟨ω, fun m ↦ ⟨_, hmem m⟩, fun m ↦ ⟨hω_pos m,
    lt_trans (hω_spec m).1.2 (by simpa only [Nat.add_assoc] using (hω_spec (m + 1)).1.1),
    fun h0 ↦ starIrrationalPosMode_component_ne_zero hL hkM (hω_pos m) one_ne_zero
      (hω_spec m).2.1 j₀ (starL2_apply_eq_zero h0 j₀),
    starIrrationalPosMode_eigenvector hL hkM (ω := ω m) (c := 1) (hmem m)⟩⟩

private lemma orthogonal_of_distinct_eigenvalues {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {D : ℕ} {kMinus lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    (ψ₁ ψ₂ : (starStdOperator L hL D kMinus).domain)
    (h₁ : starStdOperator L hL D kMinus ψ₁ = lam₁ • (ψ₁ : StarL2 L))
    (h₂ : starStdOperator L hL D kMinus ψ₂ = lam₂ • (ψ₂ : StarL2 L)) :
    ⟪(ψ₁ : StarL2 L), (ψ₂ : StarL2 L)⟫_ℝ = 0 := by
  have hsym := isFormalAdjoint_starStdOperator L hL D kMinus ψ₁ ψ₂
  rw [h₁, h₂, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
  exact (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * _ = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- **General refutation of positive-only completeness** in Proposition `\label{base_bis}`:
the orthogonal complement of all `λ > 0` eigenfunctions is nontrivial for every `1 ≤ D < N`,
`0 < L j`, `kMinus < 0`, and pairwise irrational lengths. -/
theorem not_dense_span_pos_eigenvectors_starStdOperator_irrational {N D : ℕ} (hD : 1 ≤ D)
    (hDN : D < N) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    let S_pos : Set (StarL2 L) := {φ | ∃ (hφ : φ ∈ (starStdOperator L hL D kMinus).domain)
      (lam : ℝ), 0 < lam ∧ starStdOperator L hL D kMinus ⟨φ, hφ⟩ = lam • φ}
    (Submodule.span ℝ S_pos)ᗮ ≠ ⊥ := by
  intro S_pos hbot
  obtain ⟨μ, ψ, hspec⟩ :=
    exists_infinite_neg_eigenvalues_starStdOperator_irrational hD hDN L hL hirr hkM
  obtain ⟨_, _, hψ_ne, heig⟩ := hspec 0
  have horth : (ψ 0 : StarL2 L) ∈ (Submodule.span ℝ S_pos)ᗮ := by
    rw [Submodule.mem_orthogonal]
    have hle : Submodule.span ℝ S_pos ≤
        LinearMap.ker (innerSL ℝ (ψ 0 : StarL2 L)).toLinearMap := by
      rw [Submodule.span_le]; rintro φ ⟨hφ, lam, hlam, hAφ⟩
      change ⟪(ψ 0 : StarL2 L), φ⟫_ℝ = 0
      exact orthogonal_of_distinct_eigenvalues hL (by nlinarith) (ψ 0) ⟨φ, hφ⟩ heig hAφ
    intro u hu; have hu0 : ⟪(ψ 0 : StarL2 L), u⟫_ℝ = 0 := hle hu; rwa [real_inner_comm]
  rw [hbot, Submodule.mem_bot] at horth; exact hψ_ne horth

private lemma pos_one_sqrt_two : ∀ j : Fin 2, 0 < (![1, Real.sqrt 2] : Fin 2 → ℝ) j := by
  intro j; fin_cases j <;> simp [Real.sqrt_pos]

private lemma irrational_one_sqrt_two :
    ∀ i j : Fin 2, i ≠ j →
      (![1, Real.sqrt 2] : Fin 2 → ℝ) i / (![1, Real.sqrt 2] : Fin 2 → ℝ) j ∉
        Set.range ((↑) : ℚ → ℝ) := by
  intro i j hij ⟨q, hq⟩
  fin_cases i <;> fin_cases j <;> dsimp at hq
  · exact hij rfl
  · exact (irrational_inv_iff.mpr irrational_sqrt_two) ⟨q, by simpa using hq⟩
  · exact irrational_sqrt_two ⟨q, by simpa using hq⟩
  · exact hij rfl

private lemma sum_inv_one_sqrt2_lt1 :
    (∑ j : Fin 2 with j.val < 1, ((![1, Real.sqrt 2] : Fin 2 → ℝ) j)⁻¹) = 1 := by
  rw [Finset.sum_eq_single 0] <;> simp

private lemma sum_inv_one_sqrt2_ge1 :
    (∑ j : Fin 2 with 1 ≤ j.val, ((![1, Real.sqrt 2] : Fin 2 → ℝ) j)⁻¹) = (Real.sqrt 2)⁻¹ := by
  rw [Finset.sum_eq_single 1] <;> simp

/-- **Explicit `λ < 0` counterexample to Proposition `\label{base_bis}`** on `N = 2, D = 1`,
`L = ![1, √2]`, `kMinus = -1`: `0` is not an eigenvalue, yet there exists a nonzero negative
eigenfunction (`μ₀ ∈ (7π/(6√2), 5π/(4√2))`, `coth μ₀ - cot(√2 μ₀) = 0`) orthogonal to every
`λ > 0` eigenfunction of `starStdOperator`. -/
theorem counterexample_neg_branch_sqrt2 :
    ∃ (hL : ∀ j : Fin 2, 0 < (![1, Real.sqrt 2] : Fin 2 → ℝ) j),
      (∀ i j : Fin 2, i ≠ j →
        (![1, Real.sqrt 2] : Fin 2 → ℝ) i / (![1, Real.sqrt 2] : Fin 2 → ℝ) j ∉
          Set.range ((↑) : ℚ → ℝ)) ∧
      (∀ φ : (starStdOperator ![1, Real.sqrt 2] hL 1 (-1)).domain,
        (φ : StarL2 ![1, Real.sqrt 2]) ≠ 0 →
        starStdOperator ![1, Real.sqrt 2] hL 1 (-1) φ ≠ 0) ∧
      ∃ (μ₀ : ℝ) (ψ₀ : (starStdOperator ![1, Real.sqrt 2] hL 1 (-1)).domain),
        μ₀ ∈ Ioo (7 * Real.pi / (6 * Real.sqrt 2)) (5 * Real.pi / (4 * Real.sqrt 2)) ∧
        Real.cosh μ₀ / Real.sinh μ₀ -
          Real.cos (Real.sqrt 2 * μ₀) / Real.sin (Real.sqrt 2 * μ₀) = 0 ∧
        (ψ₀ : StarL2 ![1, Real.sqrt 2]) ≠ 0 ∧
        starStdOperator ![1, Real.sqrt 2] hL 1 (-1) ψ₀ =
          (-(μ₀ ^ 2)) • (ψ₀ : StarL2 ![1, Real.sqrt 2]) ∧
        ∀ (φ : (starStdOperator ![1, Real.sqrt 2] hL 1 (-1)).domain) (lam : ℝ),
          0 < lam → starStdOperator ![1, Real.sqrt 2] hL 1 (-1) φ = lam • (φ : StarL2 _) →
          ⟪(ψ₀ : StarL2 ![1, Real.sqrt 2]), (φ : StarL2 ![1, Real.sqrt 2])⟫_ℝ = 0 := by
  let L : Fin 2 → ℝ := ![1, Real.sqrt 2]; let hL := pos_one_sqrt_two
  refine ⟨hL, irrational_one_sqrt_two, ?_, ?_⟩
  · intro φ hφ hAφ
    obtain ⟨hres, _⟩ := starIrrational_zero_eigenpair (by omega) hL 1 (by norm_num) φ hφ hAφ
    rw [starHarmonicResonance_iff, sum_inv_one_sqrt2_lt1, sum_inv_one_sqrt2_ge1] at hres
    have hsq : (Real.sqrt 2) ^ 2 = 1 := by
      rw [inv_injective (by linarith : (Real.sqrt 2)⁻¹ = 1⁻¹)]; norm_num
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  · let a := 7 * Real.pi / (6 * Real.sqrt 2); let b := 5 * Real.pi / (4 * Real.sqrt 2)
    have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hab : a < b := by
      dsimp [a, b]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
    let f : ℝ → ℝ := fun μ ↦
      Real.cosh μ / Real.sinh μ - Real.cos (Real.sqrt 2 * μ) / Real.sin (Real.sqrt 2 * μ)
    have hsin_ne : ∀ μ ∈ Icc a b, Real.sin (Real.sqrt 2 * μ) ≠ 0 := fun μ hμ ↦ by
      have ha1 : Real.sqrt 2 * a = 7 * Real.pi / 6 := by dsimp [a]; field_simp [hrt2.ne']
      have hb1 : Real.sqrt 2 * b = 5 * Real.pi / 4 := by dsimp [b]; field_simp [hrt2.ne']
      have hlo : 7 * Real.pi / 6 ≤ Real.sqrt 2 * μ := by nlinarith [hμ.1]
      have hhi : Real.sqrt 2 * μ ≤ 5 * Real.pi / 4 := by nlinarith [hμ.2]
      have hneg : Real.sin (Real.sqrt 2 * μ) < 0 := by
        rw [show Real.sqrt 2 * μ = Real.pi + (Real.sqrt 2 * μ - Real.pi) by ring, Real.sin_add,
          Real.sin_pi, Real.cos_pi]; ring_nf; rw [neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      exact hneg.ne
    have hfa : f a < 0 := by
      have harg : Real.sqrt 2 * a = Real.pi + Real.pi / 6 := by
        dsimp [a]; field_simp [hrt2.ne']; ring
      have hcot : Real.cos (Real.sqrt 2 * a) / Real.sin (Real.sqrt 2 * a) = Real.sqrt 3 := by
        rw [harg, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_six,
          Real.sin_pi_div_six]; field_simp; ring
      have hrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have ha_gt : 7 / 3 < a := by
        dsimp [a]; rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
      have hexp : 4 < Real.exp (2 * a) := by linarith [Real.add_one_le_exp (2 * a)]
      have hcoth : Real.cosh a / Real.sinh a =
          (Real.exp (2 * a) + 1) / (Real.exp (2 * a) - 1) := by
        have h2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
        rw [Real.cosh_eq, Real.sinh_eq, h2, Real.exp_neg]; field_simp [(Real.exp_pos a).ne']
      have hcoth_lt : Real.cosh a / Real.sinh a < 5 / 3 := by
        rw [hcoth, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      have := Real.lt_sqrt_of_sq_lt (by norm_num : (5 / 3 : ℝ) ^ 2 < 3)
      dsimp [f]; rw [hcot]; linarith
    have hfb : 0 < f b := by
      have harg : Real.sqrt 2 * b = Real.pi + Real.pi / 4 := by
        dsimp [b]; field_simp [hrt2.ne']; ring
      have hcot : Real.cos (Real.sqrt 2 * b) / Real.sin (Real.sqrt 2 * b) = 1 := by
        rw [harg, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four,
          Real.sin_pi_div_four]; field_simp; ring
      have hcoth_gt : 1 < Real.cosh b / Real.sinh b := by
        rw [one_lt_div (Real.sinh_pos_iff.mpr (lt_trans (by dsimp [a]; positivity) hab))]
        nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.cosh_pos b]
      dsimp [f]; rw [hcot]; linarith
    have hf_cont : ContinuousOn f (Icc a b) := fun μ hμ ↦
      ((Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt
          (Real.sinh_ne_zero.mpr (lt_of_lt_of_le (by dsimp [a]; positivity) hμ.1).ne')).sub
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.div
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
          (hsin_ne μ hμ))).continuousWithinAt
    obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := intermediate_value_Ioo hab.le hf_cont ⟨hfa, hfb⟩
    have hμ₀_pos : 0 < μ₀ := lt_trans (by dsimp [a]; positivity) hμ₀_mem.1
    have hsin_all : ∀ j : Fin 2, 1 ≤ j.val →
        Real.sin ((μ₀ / Real.sqrt (-(-1 : ℝ))) * L j) ≠ 0 := fun j hj ↦ by
      fin_cases j
      · simp at hj
      · simpa [L, mul_comm] using hsin_ne μ₀ (Ioo_subset_Icc_self hμ₀_mem)
    have hdisp : starIrrationalNegDispersion L 1 (-1) μ₀ := by
      rw [starIrrationalNegDispersion_def,
        show (∑ j : Fin 2 with j.val < 1, Real.cosh (μ₀ * L j) / Real.sinh (μ₀ * L j)) =
          Real.cosh μ₀ / Real.sinh μ₀ from by rw [Finset.sum_eq_single 0] <;> simp [L],
        show (∑ j : Fin 2 with 1 ≤ j.val, Real.cos ((μ₀ / Real.sqrt (-(-1 : ℝ))) * L j) /
            Real.sin ((μ₀ / Real.sqrt (-(-1 : ℝ))) * L j)) =
          Real.cos (Real.sqrt 2 * μ₀) / Real.sin (Real.sqrt 2 * μ₀) from by
            rw [Finset.sum_eq_single 1] <;> simp [L, mul_comm],
        show Real.sqrt (-(-1 : ℝ)) = 1 by norm_num, one_mul]
      exact hμ₀_eq
    have hmem : starH2HatToL2 L ((1 : ℝ) • starIrrationalNegMode L hL 1 (-1) μ₀) ∈
        (starStdOperator L hL 1 (-1)).domain :=
      starIrrationalNegMode_mem_domain hL (by norm_num) hμ₀_pos hsin_all hdisp 1
    let ψ₀ : (starStdOperator L hL 1 (-1)).domain := ⟨_, hmem⟩
    have hψ₀_ne : (ψ₀ : StarL2 L) ≠ 0 := fun h0 ↦
      starIrrationalNegMode_component_ne_zero hL (by norm_num) hμ₀_pos one_ne_zero hsin_all 0
        (starL2_apply_eq_zero h0 0)
    have heig := starIrrationalNegMode_eigenvector hL (D := 1) (kMinus := -1) (μ := μ₀) (c := 1)
      (by norm_num) hmem
    exact ⟨μ₀, ψ₀, hμ₀_mem, hμ₀_eq, hψ₀_ne, heig, fun φ lam hlam hAφ ↦
      orthogonal_of_distinct_eigenvalues hL (by nlinarith) ψ₀ φ heig hAφ⟩

/-- **Explicit `λ = 0` counterexample to Proposition `\label{base_bis}`** on `N = 2, D = 1`,
`L = ![1, √2]`, `kMinus = -√2`: `starHarmonicResonance` holds and yields a nonzero harmonic
eigenfunction of `starStdOperator` orthogonal to every `λ > 0` eigenfunction. -/
theorem counterexample_zero_branch_sqrt2 :
    ∃ (hL : ∀ j : Fin 2, 0 < (![1, Real.sqrt 2] : Fin 2 → ℝ) j),
      (∀ i j : Fin 2, i ≠ j →
        (![1, Real.sqrt 2] : Fin 2 → ℝ) i / (![1, Real.sqrt 2] : Fin 2 → ℝ) j ∉
          Set.range ((↑) : ℚ → ℝ)) ∧
      ∃ (ψ₀ : (starStdOperator ![1, Real.sqrt 2] hL 1 (-Real.sqrt 2)).domain),
        (ψ₀ : StarL2 ![1, Real.sqrt 2]) ≠ 0 ∧
        starStdOperator ![1, Real.sqrt 2] hL 1 (-Real.sqrt 2) ψ₀ = 0 ∧
        ∀ (φ : (starStdOperator ![1, Real.sqrt 2] hL 1 (-Real.sqrt 2)).domain) (lam : ℝ),
          0 < lam →
          starStdOperator ![1, Real.sqrt 2] hL 1 (-Real.sqrt 2) φ = lam • (φ : StarL2 _) →
          ⟪(ψ₀ : StarL2 ![1, Real.sqrt 2]), (φ : StarL2 ![1, Real.sqrt 2])⟫_ℝ = 0 := by
  let L : Fin 2 → ℝ := ![1, Real.sqrt 2]; let hL := pos_one_sqrt_two
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hres : starHarmonicResonance L 1 (-Real.sqrt 2) := by
    rw [starHarmonicResonance_iff, sum_inv_one_sqrt2_lt1, sum_inv_one_sqrt2_ge1, neg_mul,
      mul_inv_cancel₀ hrt2.ne']; ring
  have hmem : starH2HatToL2 L ((1 : ℝ) • starHarmonicMode L hL) ∈
      (starStdOperator L hL 1 (-Real.sqrt 2)).domain := starHarmonicMode_mem_domain hL hres 1
  let ψ₀ : (starStdOperator L hL 1 (-Real.sqrt 2)).domain := ⟨_, hmem⟩
  have hψ₀_ne : (ψ₀ : StarL2 L) ≠ 0 := fun h0 ↦
    starHarmonicMode_component_ne_zero hL one_ne_zero 0 (starL2_apply_eq_zero h0 0)
  have heig := starHarmonicMode_eigenvector hL (D := 1) (kMinus := -Real.sqrt 2) 1 hmem
  exact ⟨hL, irrational_one_sqrt_two, ψ₀, hψ₀_ne, heig, fun φ lam hlam hAφ ↦
    orthogonal_of_distinct_eigenvalues hL hlam.ne ψ₀ φ (by rw [heig, zero_smul]) hAφ⟩

end Papers.arxiv_2407_06661
