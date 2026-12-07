module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661, https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.StarMixedSpectralStd

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Mixed Dirichlet--Neumann Spectral Representation on Irrational-Length Star Networks

Formalization of Section 6.2 (`\label{weird_neumann}`, `\eqref{eqeq}`, Remark L1321) of
Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`) under standard Lean axioms for
`starMixedStdOperator` with `(NdPos NnPos NdNeg NnNeg : ℕ)`, `NdPos + NnPos + NdNeg + NnNeg = N`,
`1 ≤ NdPos + NdNeg`, `0 < L j`, `L i / L j ∉ ℚ` (`i ≠ j`), and `kMinus < 0`.

## Main declarations

* `starMixedIrrPosDispersion`, `starMixedIrrNegDispersion`, `starMixedIrrHarmonicResonance`,
  `starMixedIrrPosH2`, `starMixedIrrNegH2`, `starMixedIrrHarmonicH2`,
  `starMixedH2HatToL2_smul_{posH2,negH2,harmonicH2}_eq_amp`.
* `starMixedIrr_{pos,neg,zero}_eigenpair`, `starMixedIrr_eigenvector_component_ne_zero`,
  `starMixedIrr_eigenvalue_simple`, `starMixedIrrEigenBranchRep`,
  `starMixedIrr_eigenpair_trichotomy`, `exists_hilbertBasis_starMixedStdOperator_irrational`.
* `exists_infinite_{neg,pos}_eigenvalues_starMixedStdOperator_irrational`,
  `not_dense_span_pos_eigenvectors_starMixedStdOperator_irrational`,
  `counterexample_2222_{neg,zero}_branch_irr`, `counterexample_2222_literal_L1309_fails`.

## Source correspondence & errata

* Section 6.2 (`\label{weird_neumann}`, `\eqref{eqeq}`, Remark L1321).
* Errata in `arXiv:2407.06661v2` Section 6.2: (1) `\eqref{eqeq}` omits `λ < 0` and `λ = 0`;
  (2) L1307--1318 omits `L_1`, `L_j` in `sin`/`cos`/`sinh`/`cosh` and includes extra `x` in
  `sinh`/`cosh` denominators.
-/

public section
noncomputable section
namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Topology

private abbrev IsFourPartition {N : ℕ} (P₀ P₁ P₂ P₃ : Fin N → Prop) : Prop :=
  ∀ j, (P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ P₁ j ∧ ¬P₂ j ∧ ¬P₃ j) ∨
    (¬P₀ j ∧ ¬P₁ j ∧ P₂ j ∧ ¬P₃ j) ∨ (¬P₀ j ∧ ¬P₁ j ∧ ¬P₂ j ∧ P₃ j)
private lemma starMixed_four_partition {N : ℕ} (a b c : ℕ) :
    IsFourPartition (isStarMixedPosDir (N := N) a) (isStarMixedPosNeu a b)
      (isStarMixedNegDir a b c) (isStarMixedNegNeu a b c) := fun _ ↦ by
  simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff,
    isStarMixedNegNeu_iff]; omega
private lemma sum_split_four {N : ℕ} (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀]
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] (hp : IsFourPartition P₀ P₁ P₂ P₃)
    (f : Fin N → ℝ) :
    ∑ j : Fin N, f j = (∑ j with P₀ j, f j) + (∑ j with P₁ j, f j) +
      (∑ j with P₂ j, f j) + (∑ j with P₃ j, f j) := by
  rw [Finset.sum_congr rfl fun j _ ↦ show f j = (if P₀ j then f j else 0) +
      (if P₁ j then f j else 0) + (if P₂ j then f j else 0) + (if P₃ j then f j else 0) by
    rcases hp j with ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ | ⟨g0, g1, g2, g3⟩ <;>
      simp [g0, g1, g2, g3]]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter]
private lemma exists_isStarMixedDirEdge_irr {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg) :
    ∃ j₀ : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j₀ := by
  rcases Nat.eq_zero_or_pos NdPos with rfl | h1
  · exact ⟨⟨NnPos, by omega⟩,
      isStarMixedDirEdge_iff.mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
  · exact ⟨⟨0, by omega⟩, isStarMixedDirEdge_iff.mpr (Or.inl h1)⟩
private lemma starMixedConductivity_ne_zero_irr {N NdPos NnPos : ℕ} {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (j : Fin N) : starMixedConductivity NdPos NnPos kMinus j ≠ 0 := by
  rw [starMixedConductivity_apply]; split_ifs <;> [exact one_ne_zero; exact hkM]
/-- Positive-branch dispersion equation `\eqref{eqeq}` for `λ = ω^2 > 0` (`ω > 0`). -/
def starMixedIrrPosDispersion {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ)
    (kMinus ω : ℝ) : Prop :=
  (∑ j with isStarMixedPosDir NdPos j, Real.cos (ω * L j) / Real.sin (ω * L j)) -
    (∑ j with isStarMixedPosNeu NdPos NnPos j, Real.sin (ω * L j) / Real.cos (ω * L j)) -
    Real.sqrt (-kMinus) * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j,
      Real.cosh ((ω / Real.sqrt (-kMinus)) * L j) / Real.sinh ((ω / Real.sqrt (-kMinus)) * L j)) -
    Real.sqrt (-kMinus) * (∑ j with isStarMixedNegNeu NdPos NnPos NdNeg j,
      Real.sinh ((ω / Real.sqrt (-kMinus)) * L j) /
        Real.cosh ((ω / Real.sqrt (-kMinus)) * L j)) = 0
/-- Negative-branch dispersion equation (`λ = -(κ ^ 2) < 0`, `κ > 0`). -/
def starMixedIrrNegDispersion {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ)
    (kMinus κ : ℝ) : Prop :=
  Real.sqrt (-kMinus) * (∑ j with isStarMixedPosDir NdPos j,
      Real.cosh (κ * L j) / Real.sinh (κ * L j)) +
    Real.sqrt (-kMinus) * (∑ j with isStarMixedPosNeu NdPos NnPos j,
      Real.sinh (κ * L j) / Real.cosh (κ * L j)) -
    (-kMinus) * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j,
      Real.cos ((κ / Real.sqrt (-kMinus)) * L j) / Real.sin ((κ / Real.sqrt (-kMinus)) * L j)) +
    (-kMinus) * (∑ j with isStarMixedNegNeu NdPos NnPos NdNeg j,
      Real.sin ((κ / Real.sqrt (-kMinus)) * L j) /
        Real.cos ((κ / Real.sqrt (-kMinus)) * L j)) = 0
/-- Zero-branch harmonic resonance (`λ = 0`): `∑_{G₁} (L j)⁻¹ + kMinus * ∑_{G₃} (L j)⁻¹ = 0`. -/
def starMixedIrrHarmonicResonance {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ)
    (kMinus : ℝ) : Prop :=
  (∑ j with isStarMixedPosDir NdPos j, (L j)⁻¹) +
    kMinus * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j, (L j)⁻¹) = 0
private lemma sum_dir_conductivity_div_eq {N : ℕ} (L : Fin N → ℝ)
    (NdPos NnPos NdNeg : ℕ) (kMinus : ℝ) :
    (∑ j : Fin N, if isStarMixedDirEdge NdPos NnPos NdNeg j then
      starMixedConductivity NdPos NnPos kMinus j / L j else 0) =
    (∑ j with isStarMixedPosDir NdPos j, (L j)⁻¹) +
      kMinus * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j, (L j)⁻¹) := by
  rw [Finset.sum_congr rfl fun j _ ↦ show (if isStarMixedDirEdge NdPos NnPos NdNeg j then
        starMixedConductivity NdPos NnPos kMinus j / L j else 0) =
      (if isStarMixedPosDir NdPos j then (L j)⁻¹ else 0) +
        (if isStarMixedNegDir NdPos NnPos NdNeg j then kMinus * (L j)⁻¹ else 0) by
    simp only [isStarMixedDirEdge_iff, isStarMixedPosDir_iff, isStarMixedNegDir_iff,
      starMixedConductivity_apply]
    split_ifs <;> try omega
    · rw [one_div, add_zero]
    · rw [div_eq_mul_inv, zero_add]
    · rw [add_zero]]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
/-- Equivalence between `starMixedIrrHarmonicResonance` and central-vertex determinant sum. -/
theorem starMixedIrrHarmonicResonance_iff_sum_dir {N : ℕ} (L : Fin N → ℝ)
    (NdPos NnPos NdNeg : ℕ) (kMinus : ℝ) :
    starMixedIrrHarmonicResonance L NdPos NnPos NdNeg kMinus ↔
      (∑ j : Fin N, if isStarMixedDirEdge NdPos NnPos NdNeg j then
        starMixedConductivity NdPos NnPos kMinus j / L j else 0) = 0 := by
  rw [starMixedIrrHarmonicResonance, sum_dir_conductivity_div_eq]
private def branchH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (P₀ P₁ P₂ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁] [DecidablePred P₂]
    (μ ν : ℝ) : StarH2Hat L := fun j ↦
  if P₀ j then (Real.sin (μ * L j))⁻¹ • w22Sin (hL j) μ
  else if P₁ j then (Real.cos (μ * L j))⁻¹ • w22CosSub (hL j) μ 0
  else if P₂ j then (Real.sinh (ν * L j))⁻¹ • w22Sinh (hL j) ν
  else (Real.cosh (ν * L j))⁻¹ • w22CoshSub (hL j) ν 0
/-- Canonical positive-branch `H²` profile normalized to central trace `U_j(L_j) = 1`. -/
def starMixedIrrPosH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (kMinus ω : ℝ) : StarH2Hat L :=
  branchH2 hL (isStarMixedPosDir NdPos) (isStarMixedPosNeu NdPos NnPos)
    (isStarMixedNegDir NdPos NnPos NdNeg) ω (ω / Real.sqrt (-kMinus))
@[simp] theorem starMixedIrrPosH2_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (kMinus ω : ℝ) (j : Fin N) :
    starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω j =
      let κ := ω / Real.sqrt (-kMinus)
      if isStarMixedPosDir NdPos j then (Real.sin (ω * L j))⁻¹ • w22Sin (hL j) ω
      else if isStarMixedPosNeu NdPos NnPos j then (Real.cos (ω * L j))⁻¹ • w22CosSub (hL j) ω 0
      else if isStarMixedNegDir NdPos NnPos NdNeg j then (Real.sinh (κ * L j))⁻¹ • w22Sinh (hL j) κ
      else (Real.cosh (κ * L j))⁻¹ • w22CoshSub (hL j) κ 0 := (rfl)
/-- Canonical negative-branch `H²` profile normalized to central trace `U_j(L_j) = 1`. -/
def starMixedIrrNegH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (kMinus κ : ℝ) : StarH2Hat L :=
  branchH2 hL (isStarMixedNegDir NdPos NnPos NdNeg) (isStarMixedNegNeu NdPos NnPos NdNeg)
    (isStarMixedPosDir NdPos) (κ / Real.sqrt (-kMinus)) κ
@[simp] theorem starMixedIrrNegH2_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (kMinus κ : ℝ) (j : Fin N) :
    starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ j =
      let ν := κ / Real.sqrt (-kMinus)
      if isStarMixedPosDir NdPos j then (Real.sinh (κ * L j))⁻¹ • w22Sinh (hL j) κ
      else if isStarMixedPosNeu NdPos NnPos j then
        (Real.cosh (κ * L j))⁻¹ • w22CoshSub (hL j) κ 0
      else if isStarMixedNegDir NdPos NnPos NdNeg j then (Real.sin (ν * L j))⁻¹ • w22Sin (hL j) ν
      else (Real.cos (ν * L j))⁻¹ • w22CosSub (hL j) ν 0 := by
  dsimp [starMixedIrrNegH2, branchH2]; split_ifs <;> first
    | rfl | (exfalso; simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff,
        isStarMixedNegDir_iff, isStarMixedNegNeu_iff] at *; omega)
/-- Canonical harmonic (`λ = 0`) `H²` profile normalized to central trace `U_j(L_j) = 1`. -/
def starMixedIrrHarmonicH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) : StarH2Hat L := fun j ↦
  if isStarMixedDirEdge NdPos NnPos NdNeg j then w22Affine (hL j) (L j)⁻¹ 0
  else w22Affine (hL j) 0 1
@[simp] theorem starMixedIrrHarmonicH2_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (j : Fin N) :
    starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg j =
      if isStarMixedDirEdge NdPos NnPos NdNeg j then w22Affine (hL j) (L j)⁻¹ 0
      else w22Affine (hL j) 0 1 := (rfl)
/-- Central-trace normalization denominator on edge `j` for positive-branch modes. -/
def starMixedIrrPosDenom {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ)
    (kMinus ω : ℝ) (j : Fin N) : ℝ :=
  let κ := ω / Real.sqrt (-kMinus)
  if isStarMixedPosDir NdPos j then Real.sin (ω * L j)
  else if isStarMixedPosNeu NdPos NnPos j then Real.cos (ω * L j)
  else if isStarMixedNegDir NdPos NnPos NdNeg j then Real.sinh (κ * L j) else Real.cosh (κ * L j)
/-- Central-trace normalization denominator on edge `j` for negative-branch modes. -/
def starMixedIrrNegDenom {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ)
    (kMinus κ : ℝ) (j : Fin N) : ℝ :=
  let ν := κ / Real.sqrt (-kMinus)
  if isStarMixedPosDir NdPos j then Real.sinh (κ * L j)
  else if isStarMixedPosNeu NdPos NnPos j then Real.cosh (κ * L j)
  else if isStarMixedNegDir NdPos NnPos NdNeg j then Real.sin (ν * L j) else Real.cos (ν * L j)

/-- Central-trace normalization denominator on edge `j` for harmonic modes. -/
def starMixedIrrHarmonicDenom {N : ℕ} (L : Fin N → ℝ) (NdPos NnPos NdNeg : ℕ) (j : Fin N) : ℝ :=
  if isStarMixedDirEdge NdPos NnPos NdNeg j then L j else 1

private lemma smul_w22Affine {L : ℝ} (hL : 0 < L) (c a b : ℝ) :
    c • w22Affine hL a b = w22Affine hL (c * a) (c * b) := by
  have h := eq_w22Affine hL (U := c • w22Affine hL a b)
    (by rw [map_smul, edgeSecondDerivL2_w22Affine, smul_zero])
  rwa [map_smul, edgeH2DerivTrace0_w22Affine, map_smul, edgeH2ToH1_w22Affine, map_smul,
    edgeTrace0_w1pAffine, smul_eq_mul, smul_eq_mul] at h

/-- Repaired `\eqref{eqeq}` ratio representation for positive-branch modes relative to `j₀`. -/
theorem starMixedH2HatToL2_smul_posH2_eq_amp {N : ℕ} (NdPos NnPos NdNeg : ℕ)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (kMinus ω c : ℝ) (j₀ : Fin N)
    (hd₀ : starMixedIrrPosDenom L NdPos NnPos NdNeg kMinus ω j₀ ≠ 0) :
    let d₀ := starMixedIrrPosDenom L NdPos NnPos NdNeg kMinus ω j₀
    let α := c / d₀; let κ := ω / Real.sqrt (-kMinus)
    ∀ j : Fin N, starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) j =
      if isStarMixedPosDir NdPos j then
        (α * (d₀ / Real.sin (ω * L j))) • edgeValueL2 (L j) (w1pSin (hL j) ω)
      else if isStarMixedPosNeu NdPos NnPos j then
        (α * (d₀ / Real.cos (ω * L j))) • edgeValueL2 (L j) (w1pCosSub (hL j) ω 0)
      else if isStarMixedNegDir NdPos NnPos NdNeg j then
        (α * (d₀ / Real.sinh (κ * L j))) • edgeValueL2 (L j) (w1pSinh (hL j) κ)
      else (α * (d₀ / Real.cosh (κ * L j))) • edgeValueL2 (L j) (w1pCoshSub (hL j) κ 0) := by
  intro d₀ α κ j
  have hsc : ∀ x : ℝ, c * x⁻¹ = α * (d₀ / x) := fun x ↦ by
    dsimp [α]; rw [div_mul_div_cancel₀ hd₀, div_eq_mul_inv]
  rw [starMixedH2HatToL2_apply, Pi.smul_apply, starMixedIrrPosH2_apply]; split_ifs
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, smul_smul, hsc]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CosSub, smul_smul, hsc]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, smul_smul, hsc]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CoshSub, smul_smul, hsc]

/-- Explicit `\eqref{eqeq}` ratio representation relative to `j₀ ∈ G₁`. -/
theorem starMixedH2HatToL2_smul_posH2_eq_amp_posDir {N : ℕ} (NdPos NnPos NdNeg : ℕ)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (kMinus ω c : ℝ) {j₀ : Fin N}
    (hj₀ : isStarMixedPosDir NdPos j₀) (hsin₀ : Real.sin (ω * L j₀) ≠ 0) :
    let α := c / Real.sin (ω * L j₀); let κ := ω / Real.sqrt (-kMinus)
    ∀ j : Fin N, starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) j =
      if isStarMixedPosDir NdPos j then
        (α * (Real.sin (ω * L j₀) / Real.sin (ω * L j))) • edgeValueL2 (L j) (w1pSin (hL j) ω)
      else if isStarMixedPosNeu NdPos NnPos j then
        (α * (Real.sin (ω * L j₀) / Real.cos (ω * L j))) •
          edgeValueL2 (L j) (w1pCosSub (hL j) ω 0)
      else if isStarMixedNegDir NdPos NnPos NdNeg j then
        (α * (Real.sin (ω * L j₀) / Real.sinh (κ * L j))) • edgeValueL2 (L j) (w1pSinh (hL j) κ)
      else (α * (Real.sin (ω * L j₀) / Real.cosh (κ * L j))) •
          edgeValueL2 (L j) (w1pCoshSub (hL j) κ 0) := by
  have hd₀ : starMixedIrrPosDenom L NdPos NnPos NdNeg kMinus ω j₀ = Real.sin (ω * L j₀) := by
    simp [starMixedIrrPosDenom, hj₀]
  simpa only [hd₀] using starMixedH2HatToL2_smul_posH2_eq_amp NdPos NnPos NdNeg hL kMinus ω c j₀
    (hd₀ ▸ hsin₀)

/-- Ratio representation for negative-branch modes relative to `j₀ : Fin N`. -/
theorem starMixedH2HatToL2_smul_negH2_eq_amp {N : ℕ} (NdPos NnPos NdNeg : ℕ)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (kMinus κ c : ℝ) (j₀ : Fin N)
    (hd₀ : starMixedIrrNegDenom L NdPos NnPos NdNeg kMinus κ j₀ ≠ 0) :
    let d₀ := starMixedIrrNegDenom L NdPos NnPos NdNeg kMinus κ j₀
    let α := c / d₀; let ν := κ / Real.sqrt (-kMinus)
    ∀ j : Fin N, starMixedH2HatToL2 L (c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ) j =
      if isStarMixedPosDir NdPos j then
        (α * (d₀ / Real.sinh (κ * L j))) • edgeValueL2 (L j) (w1pSinh (hL j) κ)
      else if isStarMixedPosNeu NdPos NnPos j then
        (α * (d₀ / Real.cosh (κ * L j))) • edgeValueL2 (L j) (w1pCoshSub (hL j) κ 0)
      else if isStarMixedNegDir NdPos NnPos NdNeg j then
        (α * (d₀ / Real.sin (ν * L j))) • edgeValueL2 (L j) (w1pSin (hL j) ν)
      else (α * (d₀ / Real.cos (ν * L j))) • edgeValueL2 (L j) (w1pCosSub (hL j) ν 0) := by
  intro d₀ α ν j
  have hsc : ∀ x : ℝ, c * x⁻¹ = α * (d₀ / x) := fun x ↦ by
    dsimp [α]; rw [div_mul_div_cancel₀ hd₀, div_eq_mul_inv]
  rw [starMixedH2HatToL2_apply, Pi.smul_apply, starMixedIrrNegH2_apply]; split_ifs
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, smul_smul, hsc]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CoshSub, smul_smul, hsc]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, smul_smul, hsc]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CosSub, smul_smul, hsc]

/-- Ratio representation for harmonic (`λ = 0`) modes relative to `j₀ : Fin N`. -/
theorem starMixedH2HatToL2_smul_harmonicH2_eq_amp {N : ℕ} (NdPos NnPos NdNeg : ℕ)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (c : ℝ) (j₀ : Fin N) :
    let d₀ := starMixedIrrHarmonicDenom L NdPos NnPos NdNeg j₀; let α := c / d₀
    ∀ j : Fin N, starMixedH2HatToL2 L (c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg) j =
      if isStarMixedDirEdge NdPos NnPos NdNeg j then
        (α * (d₀ / L j)) • edgeValueL2 (L j) (w1pAffine (hL j) 1 0)
      else (α * d₀) • edgeValueL2 (L j) (w1pAffine (hL j) 0 1) := by
  intro d₀ α j
  have hd₀ : d₀ ≠ 0 := by
    dsimp [d₀, starMixedIrrHarmonicDenom]; split_ifs <;> [exact (hL j₀).ne'; exact one_ne_zero]
  rw [starMixedH2HatToL2_apply, Pi.smul_apply, starMixedIrrHarmonicH2_apply]; split_ifs
  · rw [show w22Affine (hL j) (L j)⁻¹ 0 = (L j)⁻¹ • w22Affine (hL j) 1 0 by
        rw [smul_w22Affine, mul_one, mul_zero],
      map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Affine, smul_smul]
    congr 1; dsimp [α]; rw [div_mul_div_cancel₀ hd₀, div_eq_mul_inv c]
  · rw [map_smul, map_smul, edgeH2ToH1_w22Affine]; congr 1; dsimp [α]
    exact (div_mul_cancel₀ c hd₀).symm

/-! ### 2. Unified branch verification and forward eigenfunctions -/

private lemma group_cond_pos {N NdPos NnPos : ℕ} (kMinus : ℝ) (j : Fin N)
    (h : isStarMixedPosDir NdPos j ∨ isStarMixedPosNeu NdPos NnPos j) :
    starMixedConductivity NdPos NnPos kMinus j = 1 := by
  simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff] at h
  rw [starMixedConductivity_apply, ite_eq_left (by omega)]

private lemma group_cond_neg {N NdPos NnPos NdNeg : ℕ} (kMinus : ℝ) (j : Fin N)
    (h : isStarMixedNegDir NdPos NnPos NdNeg j ∨ isStarMixedNegNeu NdPos NnPos NdNeg j) :
    starMixedConductivity NdPos NnPos kMinus j = kMinus := by
  simp only [isStarMixedNegDir_iff, isStarMixedNegNeu_iff] at h
  rw [starMixedConductivity_apply, ite_eq_right (by omega)]

private lemma edgeValueL2_ne_zero_of_traceL {L : ℝ} (hL : 0 < L) {U : EdgeH2 L}
    (htr : edgeTraceL hL (edgeH2ToH1 L U) ≠ 0) : edgeValueL2 L (edgeH2ToH1 L U) ≠ 0 := fun h0 ↦
  htr (by rw [ext_edgeValueL2 (h0.trans (map_zero (edgeValueL2 L)).symm), map_zero])

private lemma cos_ne_zero_of_sin_eq_zero {θ : ℝ} (hs : Real.sin θ = 0) : Real.cos θ ≠ 0 :=
  fun hc ↦ by have h := Real.sin_sq_add_cos_sq θ; rw [hs, hc] at h; norm_num at h

private lemma sin_ne_zero_of_cos_eq_zero {θ : ℝ} (hc : Real.cos θ = 0) : Real.sin θ ≠ 0 :=
  fun hs ↦ by have h := Real.sin_sq_add_cos_sq θ; rw [hs, hc] at h; norm_num at h

private lemma starMixedH2HatToH1Hat_mem_of_const_traceL {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) {U : StarH2Hat L} {c : ℝ}
    (hdir : ∀ j : Fin N, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0)
    (htrL : ∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = c) :
    starMixedH2HatToH1Hat L U ∈ starH1MixedSubmodule L hL isDir := by
  rw [mem_starH1MixedSubmodule_iff]; refine ⟨fun i j ↦ ?_, fun j hj ↦ ?_⟩ <;>
    simp only [starMixedH2HatToH1Hat_apply]
  exacts [(htrL i).trans (htrL j).symm, hdir j hj]

private lemma starMixedStdOperator_apply_eq_eigen {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ} {U : StarH2Hat L}
    (hmem : starMixedH2HatToL2 L U ∈ (starMixedStdOperator L hL isDir k).domain) {lam : ℝ}
    (heq : ∀ j : Fin N, -(k j • edgeSecondDerivL2 (L j) (U j)) =
      lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))) :
    starMixedStdOperator L hL isDir k ⟨starMixedH2HatToL2 L U, hmem⟩ =
      lam • starMixedH2HatToL2 L U := PiLp.ext fun j ↦ by
  rw [starMixedStdOperator_apply_of_lift, heq j, PiLp.smul_apply, starMixedH2HatToL2_apply]

private lemma edgeTraceL_smul_branchH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (P₀ P₁ P₂ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁] [DecidablePred P₂]
    {μ ν : ℝ} (hν : 0 < ν)
    (hsin : ∀ j, P₀ j → Real.sin (μ * L j) ≠ 0) (hcos : ∀ j, P₁ j → Real.cos (μ * L j) ≠ 0)
    (c : ℝ) (j : Fin N) :
    edgeTraceL (hL j) (edgeH2ToH1 (L j) ((c • branchH2 hL P₀ P₁ P₂ μ ν) j)) = c := by
  rw [Pi.smul_apply, branchH2]; split_ifs with h0 h1
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTraceL_w1pSin, smul_eq_mul,
      smul_eq_mul, inv_mul_cancel₀ (hsin j h0), mul_one]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CosSub, edgeTraceL_w1pCosSub,
      sub_zero, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (hcos j h1), mul_one]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTraceL_w1pSinh, smul_eq_mul,
      smul_eq_mul, inv_mul_cancel₀ (Real.sinh_ne_zero.mpr (mul_ne_zero hν.ne' (hL j).ne')), mul_one]
  · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22CoshSub, edgeTraceL_w1pCoshSub,
      sub_zero, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ (Real.cosh_pos (ν * L j)).ne', mul_one]

private lemma kirchhoff_smul_branchH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁]
    [DecidablePred P₂] [DecidablePred P₃] (hp : IsFourPartition P₀ P₁ P₂ P₃)
    (k : Fin N → ℝ) (kT kH μ ν c : ℝ)
    (hkT : ∀ j, P₀ j ∨ P₁ j → k j = kT) (hkH : ∀ j, P₂ j ∨ P₃ j → k j = kH) :
    ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) ((c • branchH2 hL P₀ P₁ P₂ μ ν) j) =
      (c * μ * kT) * ((∑ j with P₀ j, Real.cos (μ * L j) / Real.sin (μ * L j)) -
        (∑ j with P₁ j, Real.sin (μ * L j) / Real.cos (μ * L j))) +
      (c * ν * kH) * ((∑ j with P₂ j, Real.cosh (ν * L j) / Real.sinh (ν * L j)) +
        (∑ j with P₃ j, Real.sinh (ν * L j) / Real.cosh (ν * L j))) := by
  have hs : ∀ (P : Fin N → Prop) [DecidablePred P] (g : Fin N → ℝ) (a : ℝ),
      (∀ j, P j → k j * edgeH2DerivTraceL (hL j) ((c • branchH2 hL P₀ P₁ P₂ μ ν) j) = a * g j) →
      (∑ j with P j, k j * edgeH2DerivTraceL (hL j) ((c • branchH2 hL P₀ P₁ P₂ μ ν) j)) =
        a * ∑ j with P j, g j := fun P _ g a h ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_filter.mp hj).2
  rw [sum_split_four P₀ P₁ P₂ P₃ hp]
  rw [hs P₀ (fun j ↦ Real.cos (μ * L j) / Real.sin (μ * L j)) (c * μ * kT) fun j h0 ↦ by
    rw [hkT j (Or.inl h0), Pi.smul_apply, branchH2, ite_eq_left h0, map_smul, map_smul,
      edgeH2DerivTraceL_w22Sin, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring]
  rw [hs P₁ (fun j ↦ Real.sin (μ * L j) / Real.cos (μ * L j)) (-(c * μ * kT)) fun j h1 ↦ by
    have hn : ¬P₀ j := by rcases hp j with g | g | g | g <;> tauto
    rw [hkT j (Or.inr h1), Pi.smul_apply, branchH2, ite_eq_right hn, ite_eq_left h1, map_smul,
      map_smul, edgeH2DerivTraceL_w22CosSub, sub_zero, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
    ring]
  rw [hs P₂ (fun j ↦ Real.cosh (ν * L j) / Real.sinh (ν * L j)) (c * ν * kH) fun j h2 ↦ by
    have hn : ¬P₀ j ∧ ¬P₁ j := by rcases hp j with g | g | g | g <;> tauto
    rw [hkH j (Or.inl h2), Pi.smul_apply, branchH2, ite_eq_right hn.1, ite_eq_right hn.2,
      ite_eq_left h2, map_smul, map_smul, edgeH2DerivTraceL_w22Sinh, smul_eq_mul, smul_eq_mul,
      div_eq_mul_inv]; ring]
  rw [hs P₃ (fun j ↦ Real.sinh (ν * L j) / Real.cosh (ν * L j)) (c * ν * kH) fun j h3 ↦ by
    have hn : ¬P₀ j ∧ ¬P₁ j ∧ ¬P₂ j := by rcases hp j with g | g | g | g <;> tauto
    rw [hkH j (Or.inr h3), Pi.smul_apply, branchH2, ite_eq_right hn.1, ite_eq_right hn.2.1,
      ite_eq_right hn.2.2, map_smul, map_smul, edgeH2DerivTraceL_w22CoshSub, sub_zero, smul_eq_mul,
      smul_eq_mul, div_eq_mul_inv]; ring]
  ring

private lemma branchH2_mem_domain {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁] [DecidablePred P₂]
    (hp : IsFourPartition P₀ P₁ P₂ P₃) (isDir : Fin N → Prop) (hdir : ∀ j, isDir j ↔ P₀ j ∨ P₂ j)
    (k : Fin N → ℝ) {μ ν : ℝ} (hν : 0 < ν) (hsin : ∀ j, P₀ j → Real.sin (μ * L j) ≠ 0)
    (hcos : ∀ j, P₁ j → Real.cos (μ * L j) ≠ 0) (c : ℝ)
    (hK : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) ((c • branchH2 hL P₀ P₁ P₂ μ ν) j) = 0) :
    starMixedH2HatToL2 L (c • branchH2 hL P₀ P₁ P₂ μ ν) ∈
      (starMixedStdOperator L hL isDir k).domain := by
  rw [starMixedStdOperator_domain]
  refine starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
    (starMixedH2HatToH1Hat_mem_of_const_traceL hL isDir (c := c) (fun j hj ↦ ?_)
      (edgeTraceL_smul_branchH2 hL P₀ P₁ P₂ hν hsin hcos c)) (fun j hj ↦ ?_) hK
  · rw [Pi.smul_apply, branchH2]; split_ifs with h0 h1 h2
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sin, edgeTrace0_w1pSin,
        smul_zero, smul_zero]
    · exfalso; rcases (hdir j).mp hj with g | g <;> [exact h0 g; exact by
        rcases hp j with g' | g' | g' | g' <;> tauto]
    · rw [map_smul, map_smul, map_smul, map_smul, edgeH2ToH1_w22Sinh, edgeTrace0_w1pSinh,
        smul_zero, smul_zero]
    · exfalso; rcases (hdir j).mp hj with g | g <;> [exact h0 g; exact h2 g]
  · rw [Pi.smul_apply, branchH2]; split_ifs with h0 _ h2
    · exact absurd ((hdir j).mpr (Or.inl h0)) hj
    · rw [map_smul, map_smul, edgeH2DerivTrace0_w22CosSub]; simp
    · exact absurd ((hdir j).mpr (Or.inr h2)) hj
    · rw [map_smul, map_smul, edgeH2DerivTrace0_w22CoshSub]; simp

private lemma branchH2_eigenvector {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁] [DecidablePred P₂]
    (hp : IsFourPartition P₀ P₁ P₂ P₃) (isDir : Fin N → Prop) (k : Fin N → ℝ)
    (kT kH μ ν lam c : ℝ) (hkT : ∀ j, P₀ j ∨ P₁ j → k j = kT) (hkH : ∀ j, P₂ j ∨ P₃ j → k j = kH)
    (hlamT : kT * μ ^ 2 = lam) (hlamH : -(kH * ν ^ 2) = lam)
    (hmem : starMixedH2HatToL2 L (c • branchH2 hL P₀ P₁ P₂ μ ν) ∈
      (starMixedStdOperator L hL isDir k).domain) :
    starMixedStdOperator L hL isDir k ⟨_, hmem⟩ =
      lam • starMixedH2HatToL2 L (c • branchH2 hL P₀ P₁ P₂ μ ν) := by
  refine starMixedStdOperator_apply_eq_eigen hmem fun j ↦ ?_
  have hgo : ∀ {kj α d : ℝ} {u : EdgeH2 (L j)} {v : EdgeH1 (L j)},
      k j = kj → edgeSecondDerivL2 (L j) u = α • edgeValueL2 (L j) v →
      edgeH2ToH1 (L j) u = v → -(kj * α) = lam →
      -(k j • edgeSecondDerivL2 (L j) (c • d • u)) =
        lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (c • d • u)) := fun hkj h2 h1 hl ↦ by
    simp only [hkj, map_smul, h2, h1, smul_smul, ← neg_smul, ← hl]; congr 1; ring
  rw [Pi.smul_apply, branchH2]; split_ifs with h0 h1 h2
  · exact hgo (hkT j (.inl h0)) (edgeSecondDerivL2_w22Sin (hL j) μ)
      (edgeH2ToH1_w22Sin (hL j) μ) (by linarith)
  · exact hgo (hkT j (.inr h1)) (edgeSecondDerivL2_w22CosSub (hL j) μ 0)
      (edgeH2ToH1_w22CosSub (hL j) μ 0) (by linarith)
  · exact hgo (hkH j (.inl h2)) (edgeSecondDerivL2_w22Sinh (hL j) ν)
      (edgeH2ToH1_w22Sinh (hL j) ν) hlamH
  · exact hgo (hkH j (.inr (by rcases hp j with g | g | g | g <;> tauto)))
      (edgeSecondDerivL2_w22CoshSub (hL j) ν 0) (edgeH2ToH1_w22CoshSub (hL j) ν 0) hlamH

private lemma kirchhoff_smul_posH2_eq {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) {kMinus : ℝ} (hkM : kMinus < 0) (ω c : ℝ) :
    ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) j) = 0 ↔
      c = 0 ∨ ω = 0 ∨ starMixedIrrPosDispersion L NdPos NnPos NdNeg kMinus ω := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  rw [starMixedIrrPosH2, kirchhoff_smul_branchH2 hL _ _ _ _
    (starMixed_four_partition NdPos NnPos NdNeg) _ 1 kMinus _ _ _
    (group_cond_pos kMinus) (group_cond_neg kMinus), starMixedIrrPosDispersion]
  have hk : c * (ω / Real.sqrt (-kMinus)) * kMinus = -(c * ω * Real.sqrt (-kMinus)) := by
    field_simp [hs.ne']; rw [Real.sq_sqrt (neg_pos.mpr hkM).le]; ring
  rw [hk, show ∀ A B C D : ℝ,
      c * ω * 1 * (A - B) + -(c * ω * Real.sqrt (-kMinus)) * (C + D) =
        (c * ω) * (A - B - Real.sqrt (-kMinus) * C - Real.sqrt (-kMinus) * D) from
    fun _ _ _ _ ↦ by ring, mul_eq_zero, mul_eq_zero, or_assoc]

private lemma starMixed_four_part_neg {N : ℕ} (a b c : ℕ) :
    IsFourPartition (isStarMixedNegDir (N := N) a b c) (isStarMixedNegNeu a b c)
      (isStarMixedPosDir a) (isStarMixedPosNeu a b) := fun _ ↦ by
  simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff,
    isStarMixedNegNeu_iff]; omega

private lemma kirchhoff_smul_negH2_eq {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) {kMinus : ℝ} (hkM : kMinus < 0) (κ c : ℝ) :
    ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ) j) = 0 ↔
      c = 0 ∨ κ = 0 ∨ starMixedIrrNegDispersion L NdPos NnPos NdNeg kMinus κ := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  rw [starMixedIrrNegH2, kirchhoff_smul_branchH2 hL _ _ _ _
    (starMixed_four_part_neg NdPos NnPos NdNeg) _ kMinus 1 _ _ _
    (group_cond_neg kMinus) (group_cond_pos kMinus), starMixedIrrNegDispersion]
  have hck : c * κ * 1 = c * (κ / Real.sqrt (-kMinus)) * Real.sqrt (-kMinus) := by
    field_simp [hs.ne']
  rw [hck, show ∀ A B C D : ℝ,
      c * (κ / Real.sqrt (-kMinus)) * kMinus * (C - D) +
        c * (κ / Real.sqrt (-kMinus)) * Real.sqrt (-kMinus) * (A + B) =
      (c * (κ / Real.sqrt (-kMinus))) *
        (Real.sqrt (-kMinus) * A + Real.sqrt (-kMinus) * B - (-kMinus) * C + (-kMinus) * D) from
    fun _ _ _ _ ↦ by ring,
    mul_eq_zero, mul_eq_zero, div_eq_zero_iff, or_iff_left hs.ne', or_assoc]

private lemma kirchhoff_smul_harmonicH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (kMinus c : ℝ) :
    ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) ((c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg) j) =
      c * ((∑ j with isStarMixedPosDir NdPos j, (L j)⁻¹) +
        kMinus * (∑ j with isStarMixedNegDir NdPos NnPos NdNeg j, (L j)⁻¹)) := by
  rw [← sum_dir_conductivity_div_eq L NdPos NnPos NdNeg kMinus, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, starMixedIrrHarmonicH2_apply]; split_ifs
  · rw [map_smul, edgeH2DerivTraceL_w22Affine, smul_eq_mul, div_eq_mul_inv]; ring
  · rw [map_smul, edgeH2DerivTraceL_w22Affine, smul_eq_mul, mul_zero, mul_zero]

/-- Forward positive-branch domain membership for `starMixedIrrPosH2`. -/
theorem starMixedIrrPosH2_mem_domain {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {ω : ℝ} (hω : 0 < ω)
    (hsin : ∀ j : Fin N, isStarMixedPosDir NdPos j → Real.sin (ω * L j) ≠ 0)
    (hcos : ∀ j : Fin N, isStarMixedPosNeu NdPos NnPos j → Real.cos (ω * L j) ≠ 0)
    (hdisp : starMixedIrrPosDispersion L NdPos NnPos NdNeg kMinus ω) (c : ℝ) :
    starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) ∈
      (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain :=
  branchH2_mem_domain hL _ _ _ _ (starMixed_four_partition NdPos NnPos NdNeg) _
    (fun _ ↦ isStarMixedDirEdge_iff) _ (div_pos hω (Real.sqrt_pos.mpr (neg_pos.mpr hkM)))
    hsin hcos c ((kirchhoff_smul_posH2_eq hL NdPos NnPos NdNeg hkM ω c).mpr (Or.inr (Or.inr hdisp)))

/-- Eigenvalue equation `A_mix ψ = ω^2 ψ` for `starMixedIrrPosH2`. -/
theorem starMixedIrrPosH2_eigenvector {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {ω c : ℝ}
    (hmem : starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) ∈
      (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain) :
    starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus) ⟨_, hmem⟩ =
      (ω ^ 2) • starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) :=
  branchH2_eigenvector hL _ _ _ _ (starMixed_four_partition NdPos NnPos NdNeg) _ _ 1 kMinus ω
    (ω / Real.sqrt (-kMinus)) (ω ^ 2) c (group_cond_pos kMinus) (group_cond_neg kMinus) (one_mul _)
    (by rw [div_pow, Real.sq_sqrt (neg_pos.mpr hkM).le]; field_simp [hkM.ne]) hmem

/-- Every edge component of a nonzero scaled `starMixedIrrPosH2` is nonzero. -/
theorem starMixedIrrPosH2_component_ne_zero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {ω c : ℝ} (hω : 0 < ω) (hc : c ≠ 0)
    (hsin : ∀ j : Fin N, isStarMixedPosDir NdPos j → Real.sin (ω * L j) ≠ 0)
    (hcos : ∀ j : Fin N, isStarMixedPosNeu NdPos NnPos j → Real.cos (ω * L j) ≠ 0) (j : Fin N) :
    starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) j ≠ 0 := by
  rw [starMixedH2HatToL2_apply]
  exact edgeValueL2_ne_zero_of_traceL (hL j) ((edgeTraceL_smul_branchH2 hL _ _
    (isStarMixedNegDir NdPos NnPos NdNeg)
    (div_pos hω (Real.sqrt_pos.mpr (neg_pos.mpr hkM))) hsin hcos c j).symm ▸ hc)

/-- Forward negative-branch domain membership for `starMixedIrrNegH2`. -/
theorem starMixedIrrNegH2_mem_domain {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {κ : ℝ} (hκ : 0 < κ)
    (hsin : ∀ j : Fin N,
      isStarMixedNegDir NdPos NnPos NdNeg j → Real.sin ((κ / Real.sqrt (-kMinus)) * L j) ≠ 0)
    (hcos : ∀ j : Fin N,
      isStarMixedNegNeu NdPos NnPos NdNeg j → Real.cos ((κ / Real.sqrt (-kMinus)) * L j) ≠ 0)
    (hdisp : starMixedIrrNegDispersion L NdPos NnPos NdNeg kMinus κ) (c : ℝ) :
    starMixedH2HatToL2 L (c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ) ∈
      (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain :=
  branchH2_mem_domain hL _ _ _ _ (starMixed_four_part_neg NdPos NnPos NdNeg)
    (isStarMixedDirEdge NdPos NnPos NdNeg) (fun _ ↦ isStarMixedDirEdge_iff.trans or_comm) _
    hκ hsin hcos c ((kirchhoff_smul_negH2_eq hL NdPos NnPos NdNeg hkM κ c).mpr
      (Or.inr (Or.inr hdisp)))

/-- Eigenvalue equation `A_mix ψ = -(κ^2) ψ` for `starMixedIrrNegH2`. -/
theorem starMixedIrrNegH2_eigenvector {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (hkM : kMinus < 0) {κ c : ℝ}
    (hmem : starMixedH2HatToL2 L (c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ) ∈
      (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain) :
    starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus) ⟨_, hmem⟩ =
      (-(κ ^ 2)) • starMixedH2HatToL2 L (c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ) :=
  branchH2_eigenvector hL _ _ _ _ (starMixed_four_part_neg NdPos NnPos NdNeg)
    _ _ kMinus 1 (κ / Real.sqrt (-kMinus)) κ (-(κ ^ 2)) c
    (group_cond_neg kMinus) (group_cond_pos kMinus)
    (by rw [div_pow, Real.sq_sqrt (neg_pos.mpr hkM).le]; field_simp [hkM.ne]) (by rw [one_mul]) hmem

/-- Every edge component of a nonzero scaled `starMixedIrrNegH2` is nonzero. -/
theorem starMixedIrrNegH2_component_ne_zero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (_hkM : kMinus < 0) {κ c : ℝ} (hκ : 0 < κ) (hc : c ≠ 0)
    (hsin : ∀ j : Fin N,
      isStarMixedNegDir NdPos NnPos NdNeg j → Real.sin ((κ / Real.sqrt (-kMinus)) * L j) ≠ 0)
    (hcos : ∀ j : Fin N,
      isStarMixedNegNeu NdPos NnPos NdNeg j → Real.cos ((κ / Real.sqrt (-kMinus)) * L j) ≠ 0)
    (j : Fin N) :
    starMixedH2HatToL2 L (c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ) j ≠ 0 := by
  rw [starMixedH2HatToL2_apply]
  exact edgeValueL2_ne_zero_of_traceL (hL j) ((edgeTraceL_smul_branchH2 hL
    _ _ (isStarMixedPosDir NdPos) hκ hsin hcos c j).symm ▸ hc)

private lemma edgeTraceL_smul_harmonicH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) (c : ℝ) (j : Fin N) :
    edgeTraceL (hL j) (edgeH2ToH1 (L j)
      ((c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg) j)) = c := by
  rw [Pi.smul_apply, starMixedIrrHarmonicH2_apply]; split_ifs
  · rw [map_smul, map_smul, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, add_zero, smul_eq_mul,
      inv_mul_cancel₀ (hL j).ne', mul_one]
  · rw [map_smul, map_smul, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, zero_mul, zero_add,
      smul_eq_mul, mul_one]

/-- Under `starMixedIrrHarmonicResonance`, any scaled `starMixedIrrHarmonicH2` belongs to
`D(A_mix)`. -/
theorem starMixedIrrHarmonicH2_mem_domain {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ}
    (hres : starMixedIrrHarmonicResonance L NdPos NnPos NdNeg kMinus) (c : ℝ) :
    starMixedH2HatToL2 L (c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg) ∈
      (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain := by
  rw [starMixedStdOperator_domain]
  refine starMixedH2HatToL2_mem_starMixedOperatorDomainSubmodule
    (starMixedH2HatToH1Hat_mem_of_const_traceL hL _ (c := c) (fun j hj ↦ by
        rw [Pi.smul_apply, starMixedIrrHarmonicH2_apply, ite_eq_left hj, map_smul, map_smul,
          edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine, smul_zero])
      (edgeTraceL_smul_harmonicH2 hL NdPos NnPos NdNeg c))
    (fun j hj ↦ by
      rw [Pi.smul_apply, starMixedIrrHarmonicH2_apply, ite_eq_right hj, map_smul,
        edgeH2DerivTrace0_w22Affine, smul_zero])
    (by rw [kirchhoff_smul_harmonicH2 hL NdPos NnPos NdNeg kMinus c, mul_eq_zero]
        exact Or.inr hres)

/-- Eigenvalue `0` equation for `starMixedIrrHarmonicH2`. -/
theorem starMixedIrrHarmonicH2_eigenvector {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {NdPos NnPos NdNeg : ℕ} {kMinus : ℝ} (c : ℝ)
    (hmem : starMixedH2HatToL2 L (c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg) ∈
      (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus)).domain) :
    starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ⟨_, hmem⟩ = 0 := by
  rw [← zero_smul ℝ (starMixedH2HatToL2 L (c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg))]
  refine starMixedStdOperator_apply_eq_eigen hmem fun j ↦ ?_
  rw [Pi.smul_apply, starMixedIrrHarmonicH2_apply]; split_ifs <;>
    rw [map_smul, edgeSecondDerivL2_w22Affine, smul_zero, smul_zero, neg_zero, zero_smul]

/-- Every edge component of a nonzero scaled `starMixedIrrHarmonicH2` is nonzero. -/
theorem starMixedIrrHarmonicH2_component_ne_zero {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (NdPos NnPos NdNeg : ℕ) {c : ℝ} (hc : c ≠ 0) (j : Fin N) :
    starMixedH2HatToL2 L (c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg) j ≠ 0 := by
  rw [starMixedH2HatToL2_apply]
  exact edgeValueL2_ne_zero_of_traceL (hL j)
    ((edgeTraceL_smul_harmonicH2 hL NdPos NnPos NdNeg c j).symm ▸ hc)

/-! ### 3. Exhaustive 3-branch characterization, nonvanishing, and simplicity -/

private lemma exists_starMixedOperatorLift_data {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ} {lam : ℝ}
    (ψ : (starMixedStdOperator L hL isDir k).domain)
    (heig : starMixedStdOperator L hL isDir k ψ = lam • (ψ : StarL2 L)) (j₀ : Fin N) :
    ∃ (U : StarH2Hat L) (c : ℝ), starMixedH2HatToL2 L U = ψ.1 ∧
      (∀ j : Fin N, edgeTraceL (hL j) (edgeH2ToH1 (L j) (U j)) = c) ∧
      (∀ j : Fin N, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j)) = 0) ∧
      (∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (U j) = 0) ∧
      (∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (U j) = 0) ∧
      (∀ j : Fin N, -(k j • edgeSecondDerivL2 (L j) (U j)) =
        lam • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j))) := by
  let ψ' : starMixedOperatorDomainSubmodule L hL isDir k :=
    ⟨ψ.1, le_of_eq (starMixedStdOperator_domain L hL isDir k) ψ.2⟩
  obtain ⟨hcont, hdir0⟩ :=
    mem_starH1MixedSubmodule_iff.mp (starMixedOperatorLift_mem_starH1Mixed ψ')
  simp only [starMixedH2HatToH1Hat_apply] at hcont hdir0
  have hdom : ψ = ⟨starMixedH2HatToL2 L (starMixedOperatorLift ψ'), by
      rw [starMixedStdOperator_domain, starMixedH2HatToL2_starMixedOperatorLift]; exact ψ'.2⟩ :=
    Subtype.ext (starMixedH2HatToL2_starMixedOperatorLift ψ').symm
  refine ⟨starMixedOperatorLift ψ',
    edgeTraceL (hL j₀) (edgeH2ToH1 (L j₀) (starMixedOperatorLift ψ' j₀)),
    starMixedH2HatToL2_starMixedOperatorLift ψ', fun j ↦ hcont j j₀, hdir0,
    fun j hj ↦ starMixedOperatorLift_neumann0 ψ' hj, starMixedOperatorLift_kirchhoff ψ',
    fun j ↦ ?_⟩
  have h1 := congrArg (fun x : StarL2 L ↦ x j) heig
  rwa [hdom, starMixedStdOperator_apply_of_lift, PiLp.smul_apply, starMixedH2HatToL2_apply] at h1

private lemma eq_zero_of_mul_sin_cos_eq_zero_of_kirchhoff {N : ℕ} (S₁ S₂ : Finset (Fin N))
    (hdisj : Disjoint S₁ S₂) {L a b : Fin N → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    (hsin : ∀ j ∈ S₁, a j * Real.sin (ω * L j) = 0)
    (hcos : ∀ j ∈ S₂, b j * Real.cos (ω * L j) = 0)
    (hsum : (∑ j ∈ S₁, a j * (ω * Real.cos (ω * L j))) -
      (∑ j ∈ S₂, b j * (ω * Real.sin (ω * L j))) = 0) :
    (∀ j ∈ S₁, a j = 0) ∧ (∀ j ∈ S₂, b j = 0) := by
  by_cases hex1 : ∃ j₁ ∈ S₁, Real.sin (ω * L j₁) = 0
  · obtain ⟨j₁, hj₁S, hj₁s⟩ := hex1
    have ha_o : ∀ j ∈ S₁, j ≠ j₁ → a j = 0 := fun j hj hjne ↦
      (mul_eq_zero.mp (hsin j hj)).resolve_right fun h ↦
        not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hirr j₁ j hjne.symm) hω ⟨hj₁s, h⟩
    have hb : ∀ j ∈ S₂, b j = 0 := fun j hj ↦ (mul_eq_zero.mp (hcos j hj)).resolve_right fun h ↦
      not_sin_eq_zero_and_cos_eq_zero_of_div_notMem_rat
        (hirr j₁ j fun e ↦ Finset.disjoint_left.mp hdisj hj₁S (e ▸ hj)) hω ⟨hj₁s, h⟩
    have hS2 : ∑ j ∈ S₂, b j * (ω * Real.sin (ω * L j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hb j hj, zero_mul]
    rw [hS2, sub_zero, Finset.sum_eq_single j₁ (fun j hj hn ↦ by rw [ha_o j hj hn, zero_mul])
        (absurd hj₁S)] at hsum
    have ha₁ := (mul_eq_zero.mp hsum).resolve_right
      (mul_ne_zero hω (cos_ne_zero_of_sin_eq_zero hj₁s))
    exact ⟨fun j hj ↦ if h : j = j₁ then h ▸ ha₁ else ha_o j hj h, hb⟩
  · push Not at hex1
    have ha : ∀ j ∈ S₁, a j = 0 := fun j hj ↦ (mul_eq_zero.mp (hsin j hj)).resolve_right (hex1 j hj)
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [ha j hj, zero_mul], zero_sub, neg_eq_zero] at hsum
    by_cases hex2 : ∃ j₂ ∈ S₂, Real.cos (ω * L j₂) = 0
    · obtain ⟨j₂, hj₂S, hj₂c⟩ := hex2
      have hb_o : ∀ j ∈ S₂, j ≠ j₂ → b j = 0 := fun j hj hjne ↦
        (mul_eq_zero.mp (hcos j hj)).resolve_right fun h ↦
          not_cos_eq_zero_and_cos_eq_zero_of_div_notMem_rat (hirr j₂ j hjne.symm) hω ⟨hj₂c, h⟩
      rw [Finset.sum_eq_single j₂ (fun j hj hn ↦ by rw [hb_o j hj hn, zero_mul])
          (absurd hj₂S)] at hsum
      have hb₂ := (mul_eq_zero.mp hsum).resolve_right
        (mul_ne_zero hω (sin_ne_zero_of_cos_eq_zero hj₂c))
      exact ⟨ha, fun j hj ↦ if h : j = j₂ then h ▸ hb₂ else hb_o j hj h⟩
    · push Not at hex2
      exact ⟨ha, fun j hj ↦ (mul_eq_zero.mp (hcos j hj)).resolve_right (hex2 j hj)⟩

private lemma starMixedH2HatToL2_zero_ext {N : ℕ} {L : Fin N → ℝ} :
    starMixedH2HatToL2 L (0 : StarH2Hat L) = 0 :=
  PiLp.ext fun j ↦ by simp [starMixedH2HatToL2_apply]

private lemma starMixedIrr_branch_eigenpair {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    (P₀ P₁ P₂ P₃ : Fin N → Prop) [DecidablePred P₀] [DecidablePred P₁] [DecidablePred P₂]
    (hp : IsFourPartition P₀ P₁ P₂ P₃)
    (hdir_eq : ∀ j, P₀ j ∨ P₂ j ↔ isStarMixedDirEdge NdPos NnPos NdNeg j)
    (hneu_eq : ∀ j, P₁ j ∨ P₃ j → ¬isStarMixedDirEdge NdPos NnPos NdNeg j)
    {kMinus kTrig kHyp μ ν lam : ℝ} (hkT : kTrig ≠ 0) (hμ : 0 < μ) (hν : 0 < ν)
    (ψ : (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain) (hψ : (ψ : StarL2 L) ≠ 0)
    (heig : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L))
    (hk_T : ∀ j, P₀ j ∨ P₁ j → starMixedConductivity NdPos NnPos kMinus j = kTrig)
    (hk_H : ∀ j, P₂ j ∨ P₃ j → starMixedConductivity NdPos NnPos kMinus j = kHyp)
    (hode_T : kTrig * μ ^ 2 = lam) (hode_H : -(kHyp * ν ^ 2) = lam) :
    (∀ j : Fin N, P₀ j → Real.sin (μ * L j) ≠ 0) ∧
      (∀ j : Fin N, P₁ j → Real.cos (μ * L j) ≠ 0) ∧
      ∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) = starMixedH2HatToL2 L (c • branchH2 hL P₀ P₁ P₂ μ ν) ∧
        ∑ j : Fin N, starMixedConductivity NdPos NnPos kMinus j *
          edgeH2DerivTraceL (hL j) ((c • branchH2 hL P₀ P₁ P₂ μ ν) j) = 0 := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ hψ (PiLp.ext fun j ↦ (h0 ▸ j).elim0)
  obtain ⟨U, c, hU_L2, hc_eq, hdir0, hneu0, hKirch, hode⟩ :=
    exists_starMixedOperatorLift_data ψ heig ⟨0, hN_pos⟩
  have hkH : kHyp ≠ 0 := fun hk0 ↦ by
    rw [hk0, zero_mul, neg_zero] at hode_H
    exact mul_ne_zero hkT (pow_ne_zero 2 hμ.ne') (hode_T.trans hode_H.symm)
  have hdiv : ∀ (j : Fin N) {kj cj : ℝ}, starMixedConductivity NdPos NnPos kMinus j = kj →
      kj ≠ 0 → -(kj * cj) = lam →
      edgeSecondDerivL2 (L j) (U j) = cj • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) :=
    fun j {kj cj} hkj hkjn hlam ↦ by
      have h := hode j; rw [hkj] at h
      rw [← one_smul ℝ (edgeSecondDerivL2 (L j) (U j)), ← inv_mul_cancel₀ (neg_ne_zero.mpr hkjn),
        ← smul_smul, neg_smul, h, smul_smul, ← hlam]; congr 1; field_simp [hkjn]
  have hT' : ∀ j, P₀ j ∨ P₁ j → edgeSecondDerivL2 (L j) (U j) =
      -(μ ^ 2) • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := fun j hj ↦
    hdiv j (hk_T j hj) hkT (by rw [mul_neg, neg_neg, hode_T])
  have hH' : ∀ j, P₂ j ∨ P₃ j → edgeSecondDerivL2 (L j) (U j) =
      (ν ^ 2) • edgeValueL2 (L j) (edgeH2ToH1 (L j) (U j)) := fun j hj ↦
    hdiv j (hk_H j hj) hkH hode_H
  let a : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / μ
  let b : Fin N → ℝ := fun j ↦ edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j))
  let p : Fin N → ℝ := fun j ↦ edgeH2DerivTrace0 (hL j) (U j) / ν
  have hU0 : ∀ j, P₀ j → U j = a j • w22Sin (hL j) μ := fun j hj ↦
    eq_smul_w22Sin_of_edgeTrace0_eq_zero (hL j) hμ.ne' (hT' j (.inl hj))
      (hdir0 j ((hdir_eq j).mp (.inl hj)))
  have hU1 : ∀ j, P₁ j → U j = b j • w22CosSub (hL j) μ 0 := fun j hj ↦
    eq_smul_w22CosSub_zero_of_edgeH2DerivTrace0_eq_zero (hL j) hμ.ne' (hT' j (.inr hj))
      (hneu0 j (hneu_eq j (.inl hj)))
  have hU2 : ∀ j, P₂ j → U j = p j • w22Sinh (hL j) ν := fun j hj ↦ by
    have h := eq_smul_w22Sinh_add_smul_w22CoshSub (hL j) hν.ne' (hH' j (.inl hj))
    rwa [hdir0 j ((hdir_eq j).mp (.inr hj)), zero_smul, add_zero] at h
  have hU3 : ∀ j, P₃ j → U j = b j • w22CoshSub (hL j) ν 0 := fun j hj ↦ by
    have h := eq_smul_w22Sinh_add_smul_w22CoshSub (hL j) hν.ne' (hH' j (.inr hj))
    rwa [hneu0 j (hneu_eq j (.inr hj)), zero_div, zero_smul, zero_add] at h
  have hc0 : ∀ j, P₀ j → a j * Real.sin (μ * L j) = c := fun j hj ↦ by
    simpa only [hU0 j hj, map_smul, edgeH2ToH1_w22Sin (hL j), edgeTraceL_w1pSin, smul_eq_mul]
      using hc_eq j
  have hc1 : ∀ j, P₁ j → b j * Real.cos (μ * L j) = c := fun j hj ↦ by
    simpa only [hU1 j hj, map_smul, edgeH2ToH1_w22CosSub (hL j), edgeTraceL_w1pCosSub, sub_zero,
      smul_eq_mul] using hc_eq j
  have hc2 : ∀ j, P₂ j → p j * Real.sinh (ν * L j) = c := fun j hj ↦ by
    simpa only [hU2 j hj, map_smul, edgeH2ToH1_w22Sinh (hL j), edgeTraceL_w1pSinh, smul_eq_mul]
      using hc_eq j
  have hc3 : ∀ j, P₃ j → b j * Real.cosh (ν * L j) = c := fun j hj ↦ by
    simpa only [hU3 j hj, map_smul, edgeH2ToH1_w22CoshSub (hL j), edgeTraceL_w1pCoshSub, sub_zero,
      smul_eq_mul] using hc_eq j
  have hc_ne : c ≠ 0 := by
    intro hcz
    classical
    have hU2_0 : ∀ j, P₂ j → U j = 0 := fun j hj ↦ by
      rw [hU2 j hj, ((hc2 j hj).trans hcz |> mul_eq_zero.mp).resolve_right
        (Real.sinh_ne_zero.mpr (mul_ne_zero hν.ne' (hL j).ne')), zero_smul]
    have hU3_0 : ∀ j, P₃ j → U j = 0 := fun j hj ↦ by
      rw [hU3 j hj, ((hc3 j hj).trans hcz |> mul_eq_zero.mp).resolve_right
        (Real.cosh_pos (ν * L j)).ne', zero_smul]
    let S₁ := Finset.univ.filter P₀; let S₂ := Finset.univ.filter P₁
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rcases hp j with g | g | g | g <;> simp_all [S₁, S₂]
    have hK := hKirch; rw [sum_split_four P₀ P₁ P₂ P₃ hp] at hK
    have hs0 : (∑ j with P₀ j, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) (U j)) = kTrig * ∑ j ∈ S₁, a j * (μ * Real.cos (μ * L j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have e := (Finset.mem_filter.mp hj).2
      rw [hk_T j (.inl e), hU0 j e, map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul]
    have hs1 : (∑ j with P₁ j, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) (U j)) = -(kTrig * ∑ j ∈ S₂, b j * (μ * Real.sin (μ * L j))) := by
      rw [← neg_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have e := (Finset.mem_filter.mp hj).2
      rw [hk_T j (.inr e), hU1 j e, map_smul, edgeH2DerivTraceL_w22CosSub, sub_zero, smul_eq_mul]
      ring
    have hs2 : (∑ j with P₂ j, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) (U j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hU2_0 j (Finset.mem_filter.mp hj).2, map_zero, mul_zero]
    have hs3 : (∑ j with P₃ j, starMixedConductivity NdPos NnPos kMinus j *
        edgeH2DerivTraceL (hL j) (U j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hU3_0 j (Finset.mem_filter.mp hj).2, map_zero, mul_zero]
    rw [hs0, hs1, hs2, hs3, add_zero, add_zero, ← sub_eq_add_neg, ← mul_sub, mul_eq_zero] at hK
    obtain ⟨ha0, hb0⟩ := eq_zero_of_mul_sin_cos_eq_zero_of_kirchhoff S₁ S₂ hdisj hμ.ne' hirr
      (fun j hj ↦ (hc0 j (Finset.mem_filter.mp hj).2).trans hcz)
      (fun j hj ↦ (hc1 j (Finset.mem_filter.mp hj).2).trans hcz) (hK.resolve_left hkT)
    have hUz : U = 0 := funext fun j ↦ by
      rcases hp j with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · rw [hU0 j h, ha0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩), zero_smul]; rfl
      · rw [hU1 j h, hb0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩), zero_smul]; rfl
      · exact hU2_0 j h
      · exact hU3_0 j h
    exact hψ (by rw [← hU_L2, hUz]; exact starMixedH2HatToL2_zero_ext)
  have hsnz : ∀ j, P₀ j → Real.sin (μ * L j) ≠ 0 :=
    fun j hj h0 ↦ hc_ne (by simpa [h0] using (hc0 j hj).symm)
  have hcnz : ∀ j, P₁ j → Real.cos (μ * L j) ≠ 0 :=
    fun j hj h0 ↦ hc_ne (by simpa [h0] using (hc1 j hj).symm)
  have hU_eq : U = c • branchH2 hL P₀ P₁ P₂ μ ν := funext fun j ↦ by
    rw [Pi.smul_apply, branchH2]; split_ifs with e0 e1 e2
    · rw [hU0 j e0, ← hc0 j e0, smul_smul, mul_inv_cancel_right₀ (hsnz j e0)]
    · rw [hU1 j e1, ← hc1 j e1, smul_smul, mul_inv_cancel_right₀ (hcnz j e1)]
    · rw [hU2 j e2, ← hc2 j e2, smul_smul,
        mul_inv_cancel_right₀ (Real.sinh_ne_zero.mpr (mul_ne_zero hν.ne' (hL j).ne'))]
    · have e3 : P₃ j := by rcases hp j with g | g | g | g <;> tauto
      rw [hU3 j e3, ← hc3 j e3, smul_smul, mul_inv_cancel_right₀ (Real.cosh_pos _).ne']
  exact ⟨hsnz, hcnz, c, hc_ne, hU_L2.symm.trans (congrArg (starMixedH2HatToL2 L) hU_eq),
    hU_eq ▸ hKirch⟩

/-- **Positive-branch eigenpair classification** (`λ > 0`) for `starMixedStdOperator`. -/
theorem starMixedIrr_pos_eigenpair {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain)
    (hψ : (ψ : StarL2 L) ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (heig : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L)) :
    let ω := Real.sqrt lam
    (∀ j : Fin N, isStarMixedPosDir NdPos j → Real.sin (ω * L j) ≠ 0) ∧
      (∀ j : Fin N, isStarMixedPosNeu NdPos NnPos j → Real.cos (ω * L j) ≠ 0) ∧
      starMixedIrrPosDispersion L NdPos NnPos NdNeg kMinus ω ∧
      (∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) =
        starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω)) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j ≠ 0) := by
  intro ω; have hω : 0 < ω := Real.sqrt_pos.mpr hlam
  obtain ⟨hsin, hcos, c, hc_ne, hψ_eq, hK⟩ := starMixedIrr_branch_eigenpair hL hirr
    (isStarMixedPosDir NdPos) (isStarMixedPosNeu NdPos NnPos)
    (isStarMixedNegDir NdPos NnPos NdNeg) (isStarMixedNegNeu NdPos NnPos NdNeg)
    (starMixed_four_partition NdPos NnPos NdNeg) (fun _ ↦ isStarMixedDirEdge_iff.symm)
    (fun j hj ↦ by
      simp only [isStarMixedDirEdge_iff, isStarMixedPosNeu_iff, isStarMixedNegNeu_iff] at hj ⊢
      omega)
    one_ne_zero hω (div_pos hω (Real.sqrt_pos.mpr (neg_pos.mpr hkM))) ψ hψ heig
    (group_cond_pos kMinus) (group_cond_neg kMinus) (by rw [one_mul, Real.sq_sqrt hlam.le])
    (by rw [div_pow, Real.sq_sqrt (neg_pos.mpr hkM).le, Real.sq_sqrt hlam.le]; field_simp [hkM.ne])
  change _ = starMixedH2HatToL2 L (c • starMixedIrrPosH2 hL NdPos NnPos NdNeg kMinus ω) at hψ_eq
  have hdisp := ((kirchhoff_smul_posH2_eq hL NdPos NnPos NdNeg hkM ω c).mp hK).resolve_left hc_ne
    |>.resolve_left hω.ne'
  exact ⟨hsin, hcos, hdisp, ⟨c, hc_ne, hψ_eq⟩, fun j ↦
    hψ_eq ▸ starMixedIrrPosH2_component_ne_zero hL hkM hω hc_ne hsin hcos j⟩

/-- **Negative-branch eigenpair classification** (`λ < 0`) for `starMixedStdOperator`. -/
theorem starMixedIrr_neg_eigenpair {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain)
    (hψ : (ψ : StarL2 L) ≠ 0) {lam : ℝ} (hlam : lam < 0)
    (heig : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L)) :
    let κ := Real.sqrt (-lam)
    (∀ j : Fin N, isStarMixedNegDir NdPos NnPos NdNeg j →
      Real.sin ((κ / Real.sqrt (-kMinus)) * L j) ≠ 0) ∧
      (∀ j : Fin N, isStarMixedNegNeu NdPos NnPos NdNeg j →
        Real.cos ((κ / Real.sqrt (-kMinus)) * L j) ≠ 0) ∧
      starMixedIrrNegDispersion L NdPos NnPos NdNeg kMinus κ ∧
      (∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) =
        starMixedH2HatToL2 L (c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ)) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j ≠ 0) := by
  intro κ; have hκ : 0 < κ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  obtain ⟨hsin, hcos, c, hc_ne, hψ_eq, hK⟩ := starMixedIrr_branch_eigenpair hL hirr
    (isStarMixedNegDir NdPos NnPos NdNeg) (isStarMixedNegNeu NdPos NnPos NdNeg)
    (isStarMixedPosDir NdPos) (isStarMixedPosNeu NdPos NnPos)
    (starMixed_four_part_neg NdPos NnPos NdNeg)
    (fun _ ↦ or_comm.trans isStarMixedDirEdge_iff.symm)
    (fun j hj ↦ by
      simp only [isStarMixedDirEdge_iff, isStarMixedPosNeu_iff, isStarMixedNegNeu_iff] at hj ⊢
      omega)
    hkM.ne (div_pos hκ (Real.sqrt_pos.mpr (neg_pos.mpr hkM))) hκ ψ hψ heig
    (group_cond_neg kMinus) (group_cond_pos kMinus)
    (by rw [div_pow, Real.sq_sqrt (neg_pos.mpr hkM).le, Real.sq_sqrt (neg_pos.mpr hlam).le]
        field_simp [hkM.ne])
    (by rw [one_mul, Real.sq_sqrt (neg_pos.mpr hlam).le, neg_neg])
  change _ = starMixedH2HatToL2 L (c • starMixedIrrNegH2 hL NdPos NnPos NdNeg kMinus κ) at hψ_eq
  have hdisp := ((kirchhoff_smul_negH2_eq hL NdPos NnPos NdNeg hkM κ c).mp hK).resolve_left hc_ne
    |>.resolve_left hκ.ne'
  exact ⟨hsin, hcos, hdisp, ⟨c, hc_ne, hψ_eq⟩, fun j ↦
    hψ_eq ▸ starMixedIrrNegH2_component_ne_zero hL hkM hκ hc_ne hsin hcos j⟩

/-- **Zero-branch eigenpair classification** (`λ = 0`) for `starMixedStdOperator`. -/
theorem starMixedIrr_zero_eigenpair {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (ψ : (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain)
    (hψ : (ψ : StarL2 L) ≠ 0)
    (heig : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = 0) :
    starMixedIrrHarmonicResonance L NdPos NnPos NdNeg kMinus ∧
      (∃ c : ℝ, c ≠ 0 ∧ (ψ : StarL2 L) =
        starMixedH2HatToL2 L (c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg)) ∧
      (∀ j : Fin N, (ψ : StarL2 L) j ≠ 0) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ hψ (PiLp.ext fun j ↦ (h0 ▸ j).elim0)
  obtain ⟨U, c, hU_L2, hc_eq, hdir0, hneu0, hKirch, hode⟩ :=
    exists_starMixedOperatorLift_data ψ (by rw [heig, zero_smul] : _ = (0 : ℝ) • _) ⟨0, hN_pos⟩
  have hU_aff : ∀ j : Fin N, U j = w22Affine (hL j) (edgeH2DerivTrace0 (hL j) (U j))
      (edgeTrace0 (hL j) (edgeH2ToH1 (L j) (U j))) := fun j ↦
    eq_w22Affine (hL j) ((smul_eq_zero_iff_right (starMixedConductivity_ne_zero_irr hkM j)).mp
      (by simpa using hode j))
  have hU_eq : U = c • starMixedIrrHarmonicH2 hL NdPos NnPos NdNeg := funext fun j ↦ by
    have htr := hc_eq j
    rw [Pi.smul_apply, starMixedIrrHarmonicH2_apply]; split_ifs with hj
    · rw [hU_aff j, hdir0 j hj, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, add_zero] at htr
      rw [hU_aff j, hdir0 j hj, show edgeH2DerivTrace0 (hL j) (U j) = c * (L j)⁻¹ by
        rw [← htr, mul_inv_cancel_right₀ (hL j).ne'], smul_w22Affine, mul_zero]
    · rw [hU_aff j, hneu0 j hj, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, zero_mul,
        zero_add] at htr
      rw [hU_aff j, hneu0 j hj, htr, smul_w22Affine, mul_zero, mul_one]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hψ (by
    rw [← hU_L2, hU_eq, hc0, zero_smul]; exact starMixedH2HatToL2_zero_ext)
  have hres : starMixedIrrHarmonicResonance L NdPos NnPos NdNeg kMinus := by
    rw [starMixedIrrHarmonicResonance]
    rw [hU_eq, kirchhoff_smul_harmonicH2, mul_eq_zero] at hKirch
    exact hKirch.resolve_left hc_ne
  have hψ_eq := hU_L2.symm.trans (congrArg (starMixedH2HatToL2 L) hU_eq)
  exact ⟨hres, ⟨c, hc_ne, hψ_eq⟩, fun j ↦
    hψ_eq ▸ starMixedIrrHarmonicH2_component_ne_zero hL NdPos NnPos NdNeg hc_ne j⟩

/-- **Edge nonvanishing** across all three spectral branches (`λ > 0`, `λ < 0`, `λ = 0`). -/
theorem starMixedIrr_eigenvector_component_ne_zero {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain)
    (hψ : (ψ : StarL2 L) ≠ 0) {lam : ℝ}
    (heig : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L)) (j : Fin N) :
    (ψ : StarL2 L) j ≠ 0 := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · exact (starMixedIrr_neg_eigenpair hL hirr hkM ψ hψ hneg heig).2.2.2.2 j
  · rw [zero_smul] at heig; exact (starMixedIrr_zero_eigenpair hL hkM.ne ψ hψ heig).2.2 j
  · exact (starMixedIrr_pos_eigenpair hL hirr hkM ψ hψ hpos heig).2.2.2.2 j

private lemma eq_div_smul_of_eq_mode {N : ℕ} {L : Fin N → ℝ} {ψ₁ ψ₂ : StarL2 L} {U : StarH2Hat L}
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (h1 : ψ₁ = starMixedH2HatToL2 L (c₁ • U))
    (h2 : ψ₂ = starMixedH2HatToL2 L (c₂ • U)) : ψ₂ = (c₂ / c₁) • ψ₁ := by
  rw [h1, h2]; refine PiLp.ext fun j ↦ ?_
  simp only [starMixedH2HatToL2_apply, PiLp.smul_apply, Pi.smul_apply, map_smul, smul_smul,
    div_mul_cancel₀ _ hc₁]

/-- **Simplicity of all eigenvalues** (`λ > 0`, `λ < 0`, `λ = 0`) of `starMixedStdOperator`. -/
theorem starMixedIrr_eigenvalue_simple {N NdPos NnPos NdNeg : ℕ} {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) {lam : ℝ}
    (ψ₁ ψ₂ : (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain) (hψ₁ : (ψ₁ : StarL2 L) ≠ 0)
    (h₁ : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₁ = lam • (ψ₁ : StarL2 L))
    (h₂ : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ₂ = lam • (ψ₂ : StarL2 L)) :
    ∃ α : ℝ, (ψ₂ : StarL2 L) = α • (ψ₁ : StarL2 L) := by
  by_cases hψ₂ : (ψ₂ : StarL2 L) = 0
  · exact ⟨0, by rw [hψ₂, zero_smul]⟩
  · rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · obtain ⟨_, _, _, ⟨c₁, hc₁, h1⟩, _⟩ := starMixedIrr_neg_eigenpair hL hirr hkM ψ₁ hψ₁ hneg h₁
      obtain ⟨_, _, _, ⟨c₂, _, h2⟩, _⟩ := starMixedIrr_neg_eigenpair hL hirr hkM ψ₂ hψ₂ hneg h₂
      exact ⟨c₂ / c₁, eq_div_smul_of_eq_mode hc₁ h1 h2⟩
    · rw [zero_smul] at h₁ h₂
      obtain ⟨_, ⟨c₁, hc₁, h1⟩, _⟩ := starMixedIrr_zero_eigenpair hL hkM.ne ψ₁ hψ₁ h₁
      obtain ⟨_, ⟨c₂, _, h2⟩, _⟩ := starMixedIrr_zero_eigenpair hL hkM.ne ψ₂ hψ₂ h₂
      exact ⟨c₂ / c₁, eq_div_smul_of_eq_mode hc₁ h1 h2⟩
    · obtain ⟨_, _, _, ⟨c₁, hc₁, h1⟩, _⟩ := starMixedIrr_pos_eigenpair hL hirr hkM ψ₁ hψ₁ hpos h₁
      obtain ⟨_, _, _, ⟨c₂, _, h2⟩, _⟩ := starMixedIrr_pos_eigenpair hL hirr hkM ψ₂ hψ₂ hpos h₂
      exact ⟨c₂ / c₁, eq_div_smul_of_eq_mode hc₁ h1 h2⟩

/-- Repaired 3-branch eigenvalue/ratio formula (`λ > 0`, `λ < 0`, `λ = 0`) relative to `j₀`. -/
def starMixedIrrEigenBranchRep {N : ℕ} (NdPos NnPos NdNeg : ℕ) (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (kMinus : ℝ) (j₀ : Fin N) (φ : StarL2 L) (lam : ℝ) : Prop :=
  (0 < lam ∧ let ω := Real.sqrt lam; let κ := ω / Real.sqrt (-kMinus);
    let d₀ := starMixedIrrPosDenom L NdPos NnPos NdNeg kMinus ω j₀;
    (∀ j : Fin N, isStarMixedPosDir NdPos j → Real.sin (ω * L j) ≠ 0) ∧
    (∀ j : Fin N, isStarMixedPosNeu NdPos NnPos j → Real.cos (ω * L j) ≠ 0) ∧
    starMixedIrrPosDispersion L NdPos NnPos NdNeg kMinus ω ∧
    ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, φ j =
      if isStarMixedPosDir NdPos j then
        (α * (d₀ / Real.sin (ω * L j))) • edgeValueL2 (L j) (w1pSin (hL j) ω)
      else if isStarMixedPosNeu NdPos NnPos j then
        (α * (d₀ / Real.cos (ω * L j))) • edgeValueL2 (L j) (w1pCosSub (hL j) ω 0)
      else if isStarMixedNegDir NdPos NnPos NdNeg j then
        (α * (d₀ / Real.sinh (κ * L j))) • edgeValueL2 (L j) (w1pSinh (hL j) κ)
      else (α * (d₀ / Real.cosh (κ * L j))) • edgeValueL2 (L j) (w1pCoshSub (hL j) κ 0)) ∨
  (lam < 0 ∧ let κ := Real.sqrt (-lam); let ν := κ / Real.sqrt (-kMinus);
    let d₀ := starMixedIrrNegDenom L NdPos NnPos NdNeg kMinus κ j₀;
    (∀ j : Fin N, isStarMixedNegDir NdPos NnPos NdNeg j → Real.sin (ν * L j) ≠ 0) ∧
    (∀ j : Fin N, isStarMixedNegNeu NdPos NnPos NdNeg j → Real.cos (ν * L j) ≠ 0) ∧
    starMixedIrrNegDispersion L NdPos NnPos NdNeg kMinus κ ∧
    ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, φ j =
      if isStarMixedPosDir NdPos j then
        (α * (d₀ / Real.sinh (κ * L j))) • edgeValueL2 (L j) (w1pSinh (hL j) κ)
      else if isStarMixedPosNeu NdPos NnPos j then
        (α * (d₀ / Real.cosh (κ * L j))) • edgeValueL2 (L j) (w1pCoshSub (hL j) κ 0)
      else if isStarMixedNegDir NdPos NnPos NdNeg j then
        (α * (d₀ / Real.sin (ν * L j))) • edgeValueL2 (L j) (w1pSin (hL j) ν)
      else (α * (d₀ / Real.cos (ν * L j))) • edgeValueL2 (L j) (w1pCosSub (hL j) ν 0)) ∨
  (lam = 0 ∧ let d₀ := starMixedIrrHarmonicDenom L NdPos NnPos NdNeg j₀;
    starMixedIrrHarmonicResonance L NdPos NnPos NdNeg kMinus ∧
    ∃ α : ℝ, α ≠ 0 ∧ ∀ j : Fin N, φ j =
      if isStarMixedDirEdge NdPos NnPos NdNeg j then
        (α * (d₀ / L j)) • edgeValueL2 (L j) (w1pAffine (hL j) 1 0)
      else (α * d₀) • edgeValueL2 (L j) (w1pAffine (hL j) 0 1))

/-- **Complete 3-branch eigenpair trichotomy** with repaired `\eqref{eqeq}` ratio formulas. -/
theorem starMixedIrr_eigenpair_trichotomy {N NdPos NnPos NdNeg : ℕ} (hN : 1 ≤ N)
    {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0)
    (ψ : (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain)
    (hψ : (ψ : StarL2 L) ≠ 0) {lam : ℝ}
    (heig : starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus) ψ = lam • (ψ : StarL2 L)) :
    starMixedIrrEigenBranchRep NdPos NnPos NdNeg L hL kMinus ⟨0, hN⟩ (ψ : StarL2 L) lam := by
  let j₀ : Fin N := ⟨0, hN⟩; rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · right; left
    obtain ⟨hsin, hcos, hdisp, ⟨c, hc, hψ_eq⟩, _⟩ :=
      starMixedIrr_neg_eigenpair hL hirr hkM ψ hψ hneg heig
    have hd₀ : starMixedIrrNegDenom L NdPos NnPos NdNeg kMinus (Real.sqrt (-lam)) j₀ ≠ 0 := by
      dsimp [starMixedIrrNegDenom]; split_ifs with h1 h2 h3
      · exact Real.sinh_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne'
          (hL j₀).ne')
      · exact (Real.cosh_pos _).ne'
      · exact hsin j₀ h3
      · simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff, isStarMixedNegDir_iff] at h1 h2 h3
        exact hcos j₀ (by rw [isStarMixedNegNeu_iff]; omega)
    exact ⟨hneg, hsin, hcos, hdisp, c / _, div_ne_zero hc hd₀, fun j ↦ hψ_eq ▸
      starMixedH2HatToL2_smul_negH2_eq_amp NdPos NnPos NdNeg hL kMinus _ c j₀ hd₀ j⟩
  · right; right; rw [zero_smul] at heig
    obtain ⟨hres, ⟨c, hc, hψ_eq⟩, _⟩ := starMixedIrr_zero_eigenpair hL hkM.ne ψ hψ heig
    have hd₀ : starMixedIrrHarmonicDenom L NdPos NnPos NdNeg j₀ ≠ 0 := by
      dsimp [starMixedIrrHarmonicDenom]; split_ifs <;> [exact (hL j₀).ne'; exact one_ne_zero]
    exact ⟨rfl, hres, c / _, div_ne_zero hc hd₀, fun j ↦ hψ_eq ▸
      starMixedH2HatToL2_smul_harmonicH2_eq_amp NdPos NnPos NdNeg hL c j₀ j⟩
  · left
    obtain ⟨hsin, hcos, hdisp, ⟨c, hc, hψ_eq⟩, _⟩ :=
      starMixedIrr_pos_eigenpair hL hirr hkM ψ hψ hpos heig
    have hκ : 0 < Real.sqrt lam / Real.sqrt (-kMinus) :=
      div_pos (Real.sqrt_pos.mpr hpos) (Real.sqrt_pos.mpr (neg_pos.mpr hkM))
    have hd₀ : starMixedIrrPosDenom L NdPos NnPos NdNeg kMinus (Real.sqrt lam) j₀ ≠ 0 := by
      dsimp [starMixedIrrPosDenom]; split_ifs with h1 h2 h3
      · exact hsin j₀ h1
      · exact hcos j₀ h2
      · exact Real.sinh_ne_zero.mpr (mul_ne_zero hκ.ne' (hL j₀).ne')
      · exact (Real.cosh_pos _).ne'
    exact ⟨hpos, hsin, hcos, hdisp, c / _, div_ne_zero hc hd₀, fun j ↦ hψ_eq ▸
      starMixedH2HatToL2_smul_posH2_eq_amp NdPos NnPos NdNeg hL kMinus _ c j₀ hd₀ j⟩

private lemma separableSpace_starL2_irr {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    SeparableSpace (StarL2 L) :=
  have : ∀ j : Fin N, SeparableSpace (EdgeL2 (L j)) := fun j ↦
    have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
    (intervalSineHilbertBasis (hL j)).repr.symm.surjective.denseRange.separableSpace
      (intervalSineHilbertBasis (hL j)).repr.symm.continuous
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeL2 (L j))).symm
  e.surjective.denseRange.separableSpace e.continuous

private lemma not_finiteDimensional_starL2_irr {N : ℕ} (hN : 1 ≤ N) {L : Fin N → ℝ}
    (hL : ∀ j, 0 < L j) : ¬ FiniteDimensional ℝ (StarL2 L) := by
  let j₀ : Fin N := ⟨0, hN⟩; let b := intervalSineHilbertBasis (hL j₀)
  refine not_finiteDimensional_of_orthonormal_nat
    (v := fun n ↦ WithLp.toLp 2 (fun j : Fin N ↦ if h : j = j₀ then h ▸ b n else 0))
    (orthonormal_iff_ite.mpr fun m n ↦ ?_)
  rw [inner_starL2_eq_sum, Finset.sum_eq_single j₀]
  · exact orthonormal_iff_ite.mp b.orthonormal m n
  · intro j _ hj; simp [hj]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- **Repaired Section 6.2 spectral basis**: for any mixed counts with `1 ≤ NdPos + NdNeg`,
`0 < L j`, `kMinus < 0`, and pairwise irrational lengths, `StarL2 L` admits a
`HilbertBasis ℕ ℝ (StarL2 L)` of simple, everywhere-nonvanishing eigenvectors of
`starMixedStdOperator`, each classified by `starMixedIrrEigenBranchRep`. -/
theorem exists_hilbertBasis_starMixedStdOperator_irrational {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir : 1 ≤ NdPos + NdNeg)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    let isDir := isStarMixedDirEdge NdPos NnPos NdNeg
    let k := starMixedConductivity NdPos NnPos kMinus
    ∃ (b : HilbertBasis ℕ ℝ (StarL2 L)) (eig : ℕ → ℝ), ∀ n : ℕ,
      (∃ h : b n ∈ (starMixedStdOperator L hL isDir k).domain,
        starMixedStdOperator L hL isDir k ⟨b n, h⟩ = eig n • b n) ∧
      (∀ φ : (starMixedStdOperator L hL isDir k).domain,
        starMixedStdOperator L hL isDir k φ = eig n • (φ : StarL2 L) →
        ∃ α : ℝ, (φ : StarL2 L) = α • b n) ∧
      (∀ j : Fin N, b n j ≠ 0) ∧
      starMixedIrrEigenBranchRep NdPos NnPos NdNeg L hL kMinus ⟨0, by omega⟩ (b n) (eig n) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨μ₀, R, hR, hcomp⟩ := exists_isResolventAt_isCompactOperator_starMixedStdOperator L hL
    (isStarMixedDirEdge NdPos NnPos NdNeg) (exists_isStarMixedDirEdge_irr hN hDir)
    (starMixedConductivity_ne_zero_irr hkM.ne)
  have : SeparableSpace (StarL2 L) := separableSpace_starL2_irr hL
  obtain ⟨b, eig, hb⟩ := exists_hilbertBasis_nat_eigenvectors_of_isResolventAt
    (not_finiteDimensional_starL2_irr hN1 hL) (isFormalAdjoint_starMixedStdOperator L hL _ _)
    hR hcomp
  refine ⟨b, eig, fun n ↦ ?_⟩; obtain ⟨hmem, heig⟩ := hb n
  have hbn_ne : b n ≠ 0 := fun h0 ↦ by
    have hn := b.orthonormal.1 n; rw [h0, norm_zero] at hn; norm_num at hn
  let ψ : (starMixedStdOperator L hL _ _).domain := ⟨b n, hmem⟩
  exact ⟨⟨hmem, heig⟩, fun φ hφ ↦ starMixedIrr_eigenvalue_simple hL hirr hkM ψ φ hbn_ne heig hφ,
    fun j ↦ starMixedIrr_eigenvector_component_ne_zero hL hirr hkM ψ hbn_ne heig j,
    starMixedIrr_eigenpair_trichotomy hN1 hL hirr hkM ψ hbn_ne heig⟩

/-! ### 4. Infinitely many negative & positive eigenvalues and non-dense positive span -/

private lemma mul_cot_gt_of_small {β c B d : ℝ} (hβ : 0 < β) (hc : 0 < c) (hB : 0 < B)
    (hd : 0 < d) (hd_pi : d ≤ (Real.pi / 3) / c) (hd_B : d ≤ β / (4 * c * B)) :
    B < β * (Real.cos (d * c) / Real.sin (d * c)) := by
  let θ := d * c; have hθ : 0 < θ := mul_pos hd hc
  have hθ_le : θ ≤ Real.pi / 3 := (le_div_iff₀ hc).mp hd_pi
  have hlt : θ < Real.pi := lt_of_le_of_lt hθ_le (by linarith [Real.pi_pos])
  have hcos : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.le, hlt.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_le
  have hcot : 1 / (2 * θ) ≤ Real.cos θ / Real.sin θ := by
    rw [show (1 : ℝ) / (2 * θ) = (1 / 2) / θ by ring]
    exact div_le_div₀ (by positivity) hcos (Real.sin_pos_of_pos_of_lt_pi hθ hlt) (Real.sin_le hθ.le)
  have hB2 : B < β / (2 * θ) := by
    have h1 : d * (4 * c * B) ≤ β := (le_div_iff₀ (by positivity)).mp hd_B
    rw [lt_div_iff₀ (mul_pos two_pos hθ)]; linarith [mul_pos hθ hB, show θ = d * c from rfl]
  exact lt_of_lt_of_le hB2 (by rw [show β / (2 * θ) = β * (1 / (2 * θ)) by ring]; gcongr)

private lemma continuousOn_finset_sum_aux {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (D : Set ℝ)
    (hf : ∀ j ∈ s, ContinuousOn (f j) D) : ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_sum_aux {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (a : ℝ)
    (hf : ∀ j ∈ s, ContinuousAt (f j) a) : ContinuousAt (fun x ↦ ∑ j ∈ s, f j x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_coth_tanh {N : ℕ} (T₁ T₂ : Finset (Fin N)) (a : Fin N → ℝ)
    (ha : ∀ j, 0 < a j) (α : ℝ) :
    ContinuousOn (fun x : ℝ ↦ α * ((∑ j ∈ T₁, Real.cosh (a j * x) / Real.sinh (a j * x)) +
      (∑ j ∈ T₂, Real.sinh (a j * x) / Real.cosh (a j * x)))) (Ioi 0) :=
  continuousOn_const.mul ((continuousOn_finset_sum_aux T₁ _ _ fun j _ ↦
    ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hx ↦
      Real.sinh_ne_zero.mpr (mul_ne_zero (ha j).ne' (mem_Ioi.mp hx).ne')).add
    (continuousOn_finset_sum_aux T₂ _ _ fun _ _ ↦ ContinuousOn.div (by fun_prop) (by fun_prop)
      fun _ _ ↦ (Real.cosh_pos _).ne'))

private def branchTerm {N : ℕ} (S₁ : Finset (Fin N)) (c : Fin N → ℝ) (j : Fin N) (x : ℝ) : ℝ :=
  if j ∈ S₁ then Real.cos (x * c j) / Real.sin (x * c j)
  else -(Real.sin (x * c j) / Real.cos (x * c j))

private def isBranchPole {N : ℕ} (S₁ : Finset (Fin N)) (c : Fin N → ℝ) (j : Fin N)
    (x : ℝ) : Prop :=
  (j ∈ S₁ ∧ Real.sin (x * c j) = 0) ∨ (j ∉ S₁ ∧ Real.cos (x * c j) = 0)

private def poleVal {N : ℕ} (S₁ : Finset (Fin N)) (c : Fin N → ℝ) (j : Fin N) (n : ℕ) : ℝ :=
  if j ∈ S₁ then ((n + 1 : ℕ) : ℝ) * Real.pi / c j
  else ((2 * n + 1 : ℕ) : ℝ) * Real.pi / (2 * c j)

private lemma poleVal_pos {N : ℕ} (S₁ : Finset (Fin N)) {c : Fin N → ℝ} (hc : ∀ j, 0 < c j)
    (j : Fin N) (n : ℕ) : 0 < poleVal S₁ c j n := by
  have hcj := hc j; dsimp [poleVal]; split_ifs <;> positivity

private lemma isBranchPole_poleVal {N : ℕ} (S₁ : Finset (Fin N)) {c : Fin N → ℝ}
    (hc : ∀ j, 0 < c j) (j : Fin N) (n : ℕ) : isBranchPole S₁ c j (poleVal S₁ c j n) := by
  dsimp [isBranchPole, poleVal]; split_ifs with hj
  · exact Or.inl ⟨hj, by rw [div_mul_cancel₀ _ (hc j).ne', Real.sin_nat_mul_pi]⟩
  · refine Or.inr ⟨hj, ?_⟩
    rw [show (((2 * n + 1 : ℕ) : ℝ) * Real.pi / (2 * c j)) * c j =
      (n : ℝ) * Real.pi + Real.pi / 2 by field_simp [(hc j).ne']; push_cast; ring,
      Real.cos_add, Real.sin_nat_mul_pi, Real.cos_pi_div_two]; ring

private lemma not_isBranchPole_of_ne {N : ℕ} (S₁ : Finset (Fin N)) {c : Fin N → ℝ}
    (hcirr : ∀ i j : Fin N, i ≠ j → c i / c j ∉ Set.range ((↑) : ℚ → ℝ))
    {j₀ j : Fin N} (hjne : j ≠ j₀) {x : ℝ} (hx : x ≠ 0)
    (hp₀ : isBranchPole S₁ c j₀ x) (hp : isBranchPole S₁ c j x) : False := by
  rcases hp₀ with ⟨_, hs₀⟩ | ⟨_, hc₀⟩ <;> rcases hp with ⟨_, hs⟩ | ⟨_, hc⟩
  · exact not_sin_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hcirr j₀ j hjne.symm) hx ⟨hs₀, hs⟩
  · exact not_sin_eq_zero_and_cos_eq_zero_of_div_notMem_rat (hcirr j₀ j hjne.symm) hx ⟨hs₀, hc⟩
  · exact not_cos_eq_zero_and_sin_eq_zero_of_div_notMem_rat (hcirr j₀ j hjne.symm) hx ⟨hc₀, hs⟩
  · exact not_cos_eq_zero_and_cos_eq_zero_of_div_notMem_rat (hcirr j₀ j hjne.symm) hx ⟨hc₀, hc⟩

private lemma branchTerm_pole_add {N : ℕ} (S₁ : Finset (Fin N)) (c : Fin N → ℝ) (j : Fin N)
    {x₀ d : ℝ} (hp : isBranchPole S₁ c j x₀) :
    branchTerm S₁ c j (x₀ + d) = Real.cos (d * c j) / Real.sin (d * c j) := by
  dsimp [branchTerm]; split_ifs with hj
  · have hs : Real.sin (x₀ * c j) = 0 := by rcases hp with ⟨_, h⟩ | ⟨hn, _⟩ <;> tauto
    rw [add_mul, Real.cos_add, Real.sin_add, hs]; simp only [zero_mul, sub_zero, zero_add]
    exact mul_div_mul_left _ _ (cos_ne_zero_of_sin_eq_zero hs)
  · have hc : Real.cos (x₀ * c j) = 0 := by rcases hp with ⟨hm, _⟩ | ⟨_, h⟩ <;> tauto
    rw [add_mul, Real.cos_add, Real.sin_add, hc]
    simp only [zero_mul, zero_sub, add_zero, div_neg, neg_neg]
    exact mul_div_mul_left _ _ (sin_ne_zero_of_cos_eq_zero hc)

private lemma branchTerm_pole_sub {N : ℕ} (S₁ : Finset (Fin N)) (c : Fin N → ℝ) (j : Fin N)
    {x₀ d : ℝ} (hp : isBranchPole S₁ c j x₀) :
    branchTerm S₁ c j (x₀ - d) = -(Real.cos (d * c j) / Real.sin (d * c j)) := by
  rw [sub_eq_add_neg, branchTerm_pole_add S₁ c j hp, neg_mul, Real.cos_neg, Real.sin_neg, div_neg]

private lemma continuousAt_branchTerm {N : ℕ} (S₁ : Finset (Fin N)) (c : Fin N → ℝ) (j : Fin N)
    {x₀ : ℝ} (hnp : ¬isBranchPole S₁ c j x₀) : ContinuousAt (branchTerm S₁ c j) x₀ := by
  by_cases hj : j ∈ S₁
  · rw [show branchTerm S₁ c j = fun x ↦ Real.cos (x * c j) / Real.sin (x * c j) from
      funext fun x ↦ by simp [branchTerm, hj]]
    exact (by fun_prop : ContinuousAt (fun x ↦ Real.cos (x * c j)) x₀).div
      (by fun_prop : ContinuousAt (fun x ↦ Real.sin (x * c j)) x₀) fun h ↦ hnp (.inl ⟨hj, h⟩)
  · rw [show branchTerm S₁ c j = fun x ↦ -(Real.sin (x * c j) / Real.cos (x * c j)) from
      funext fun x ↦ by simp [branchTerm, hj]]
    exact ((by fun_prop : ContinuousAt (fun x ↦ Real.sin (x * c j)) x₀).div
      (by fun_prop : ContinuousAt (fun x ↦ Real.cos (x * c j)) x₀)
      fun h ↦ hnp (.inr ⟨hj, h⟩)).neg

private lemma exists_nat_poleVal_of_isBranchPole {N : ℕ} (S₁ : Finset (Fin N)) {c : Fin N → ℝ}
    (hc : ∀ j, 0 < c j) {j : Fin N} {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b)
    (hp : isBranchPole S₁ c j x) : ∃ n < Nat.ceil (b * c j) + 2, x = poleVal S₁ c j n := by
  obtain ⟨n, h1, h2⟩ : ∃ n : ℕ, x = poleVal S₁ c j n ∧ (n : ℝ) ≤ b * c j := by
    rcases hp with ⟨h1, hs⟩ | ⟨h2, hc0⟩
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      have hk_pos : 0 < k := by
        exact_mod_cast (mul_pos_iff_of_pos_right Real.pi_pos).mp (hk ▸ mul_pos hx (hc j))
      let n := (k - 1).toNat
      have hkn : (k : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show (n + 1 : ℤ) = k by dsimp [n]; omega).symm
      refine ⟨n, by dsimp [poleVal]; rw [ite_eq_left h1, ← hkn, hk,
          mul_div_cancel_right₀ _ (hc j).ne'],
        le_trans (by push_cast; linarith) <| (le_mul_of_one_le_right (by positivity)
          (by linarith [Real.pi_gt_three])).trans <|
          (hkn ▸ hk).le.trans (mul_le_mul_of_nonneg_right hxb (hc j).le)⟩
    · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc0
      have hk_nn : 0 ≤ k := by
        have : (0 : ℝ) < (2 * (k : ℝ) + 1) * Real.pi / 2 := hk ▸ mul_pos hx (hc j)
        have hpos : (0 : ℤ) < 2 * k + 1 := by
          exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < 2 * (k : ℝ) + 1)
        omega
      let n := k.toNat
      have hxc : x * c j = ((2 * n + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
        rw [hk, show (k : ℝ) = (n : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hk_nn).symm]
        push_cast; ring
      refine ⟨n, by dsimp [poleVal]; rw [ite_eq_right h2, show x = (x * c j) / c j by
          rw [mul_div_cancel_right₀ _ (hc j).ne'], hxc]; ring,
        le_trans (by push_cast; linarith) <| (le_mul_of_one_le_right (by positivity)
          (by linarith [Real.pi_gt_three])).trans <|
          hxc.symm.le.trans (mul_le_mul_of_nonneg_right hxb (hc j).le)⟩
  exact ⟨n, Nat.lt_of_le_of_lt (Nat.cast_le (α := ℝ).mp (h2.trans (Nat.le_ceil _))) (by omega), h1⟩

private lemma exists_near_pole_lt {G : ℝ → ℝ} {x₀ r β cj : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hcj : 0 < cj) (hG : ContinuousAt G x₀) (sgn : ℝ) (hsgn : |sgn| = 1) :
    ∃ d ∈ Ioo 0 r, G (x₀ + sgn * d) < β * (Real.cos (d * cj) / Real.sin (d * cj)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hG 1 zero_lt_one
  let B := max (G x₀ + 1) 1; have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let d := min (δ / 2) (min (r / 2) (min ((Real.pi / 3) / cj) (β / (4 * cj * B))))
  have hd : 0 < d := lt_min (half_pos hδ) (lt_min (half_pos hr)
    (lt_min (div_pos (div_pos Real.pi_pos (by norm_num)) hcj)
      (div_pos hβ (mul_pos (mul_pos (by norm_num) hcj) hB))))
  have hdist : dist (x₀ + sgn * d) x₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hsgn, one_mul, abs_of_pos hd]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  exact ⟨d, ⟨hd, lt_of_le_of_lt (min_le_right _ _ |>.trans (min_le_left _ _)) (half_lt_self hr)⟩,
    lt_trans (lt_of_lt_of_le (by linarith [(abs_lt.mp (hball hdist)).2]) (le_max_left _ _))
      (mul_cot_gt_of_small hβ hcj hB hd
        (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_left _ _))
        (min_le_right _ _ |>.trans (min_le_right _ _) |>.trans (min_le_right _ _)))⟩

private lemma exists_root_sub_mul_cot_sub_tan_in_Ioo {N : ℕ} (S₁ S₂ : Finset (Fin N))
    (hdisj : Disjoint S₁ S₂) (j₀ : Fin N) (hj₀ : j₀ ∈ S₁ ∪ S₂) {c : Fin N → ℝ}
    (hc : ∀ j, 0 < c j) (hcirr : ∀ i j : Fin N, i ≠ j → c i / c j ∉ Set.range ((↑) : ℚ → ℝ))
    {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) (m : ℕ) :
    ∃ x ∈ Ioo (poleVal S₁ c j₀ m) (poleVal S₁ c j₀ (m + 1)),
      (∀ j ∈ S₁, Real.sin (x * c j) ≠ 0) ∧ (∀ j ∈ S₂, Real.cos (x * c j) ≠ 0) ∧
      g x - β * ((∑ j ∈ S₁, Real.cos (x * c j) / Real.sin (x * c j)) -
        ∑ j ∈ S₂, Real.sin (x * c j) / Real.cos (x * c j)) = 0 := by
  classical
  let S := S₁ ∪ S₂; let a := poleVal S₁ c j₀ m; let b := poleVal S₁ c j₀ (m + 1)
  have ha_pos : 0 < a := poleVal_pos S₁ hc j₀ m
  have hab : a < b := by
    have hcj₀ := hc j₀; dsimp [a, b, poleVal]; split_ifs <;>
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by push_cast; linarith) Real.pi_pos)
        (by positivity)
  let poles : Finset ℝ := (S.biUnion fun j ↦ (Finset.range (Nat.ceil (b * c j) + 2)).image
    (poleVal S₁ c j)).filter fun x ↦ a < x ∧ x ≤ b
  obtain ⟨m1, hm1, hm1_eq⟩ :=
    exists_nat_poleVal_of_isBranchPole S₁ hc (poleVal_pos S₁ hc j₀ (m + 1))
    le_rfl (isBranchPole_poleVal S₁ hc j₀ (m + 1))
  have hb_mem : b ∈ poles := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j₀, hj₀,
    Finset.mem_image.mpr ⟨m1, Finset.mem_range.mpr hm1, hm1_eq.symm⟩⟩, hab, le_rfl⟩
  let xStar : ℝ := poles.min' ⟨b, hb_mem⟩
  have hxStar_mem : xStar ∈ poles := Finset.min'_mem poles ⟨b, hb_mem⟩
  obtain ⟨haxStar, hxStar_le⟩ := (Finset.mem_filter.mp hxStar_mem).2
  have hxStar_pos : 0 < xStar := lt_trans ha_pos haxStar
  have hnp_Ioo : ∀ x ∈ Ioo a xStar, ∀ j ∈ S, ¬isBranchPole S₁ c j x := fun x hx j hj hp ↦ by
    obtain ⟨n, hn_lt, hn_eq⟩ := exists_nat_poleVal_of_isBranchPole S₁ hc (lt_trans ha_pos hx.1)
      (hx.2.le.trans hxStar_le) hp
    exact not_lt_of_ge (Finset.min'_le poles x (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨j, hj, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn_lt, hn_eq.symm⟩⟩,
      hx.1, hx.2.le.trans hxStar_le⟩)) hx.2
  obtain ⟨jStar, hjStar_S, hjStar_img⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hxStar_mem).1
  obtain ⟨nStar, _, hnStar_eq⟩ := Finset.mem_image.mp hjStar_img
  have hpa : isBranchPole S₁ c j₀ a := isBranchPole_poleVal S₁ hc j₀ m
  have hpxStar : isBranchPole S₁ c jStar xStar := hnStar_eq ▸ isBranchPole_poleVal S₁ hc jStar nStar
  let gL : ℝ → ℝ := fun x ↦ g x - β * ∑ j ∈ S.erase j₀, branchTerm S₁ c j x
  let gR : ℝ → ℝ := fun x ↦ g x - β * ∑ j ∈ S.erase jStar, branchTerm S₁ c j x
  have hgL_cont : ContinuousAt gL a := (hg.continuousAt (Ioi_mem_nhds ha_pos)).sub
    (continuousAt_const.mul (continuousAt_finset_sum_aux (S.erase j₀) _ a fun j hj ↦
      continuousAt_branchTerm S₁ c j
        (fun hp ↦ not_isBranchPole_of_ne S₁ hcirr (Finset.mem_erase.mp hj).1 ha_pos.ne' hpa hp)))
  have hgR_cont : ContinuousAt gR xStar := (hg.continuousAt (Ioi_mem_nhds hxStar_pos)).sub
    (continuousAt_const.mul (continuousAt_finset_sum_aux (S.erase jStar) _ xStar fun j hj ↦
      continuousAt_branchTerm S₁ c j
        (fun hp ↦ not_isBranchPole_of_ne S₁ hcirr (Finset.mem_erase.mp hj).1
          hxStar_pos.ne' hpxStar hp)))
  obtain ⟨dL, hdL, hxL_lt⟩ := exists_near_pole_lt (half_pos (sub_pos.mpr haxStar)) hβ (hc j₀)
    hgL_cont 1 (by norm_num)
  obtain ⟨dR, hdR, hxR_lt⟩ := exists_near_pole_lt (half_pos (sub_pos.mpr haxStar)) hβ (hc jStar)
    hgR_cont.neg (-1) (by norm_num)
  let xL := a + dL; let xR := xStar - dR
  have hxL_lt_xR : xL < xR := by dsimp [xL, xR]; linarith [hdL.2, hdR.2]
  let F : ℝ → ℝ := fun x ↦ g x - β * ∑ j ∈ S, branchTerm S₁ c j x
  have hFL : F xL < 0 := by
    rw [show F xL = gL xL - β * branchTerm S₁ c j₀ (a + dL) by
        dsimp [F, gL, xL]; rw [← Finset.add_sum_erase S _ hj₀]; ring,
      branchTerm_pole_add S₁ c j₀ hpa]
    rw [one_mul] at hxL_lt; exact sub_neg.mpr hxL_lt
  have hFR : 0 < F xR := by
    rw [show F xR = gR xR - β * branchTerm S₁ c jStar (xStar - dR) by
        dsimp [F, gR, xR]; rw [← Finset.add_sum_erase S _ hjStar_S]; ring,
      branchTerm_pole_sub S₁ c jStar hpxStar]
    rw [neg_one_mul, ← sub_eq_add_neg] at hxR_lt; change -(gR xR) < _ at hxR_lt; linarith
  have hxL_Ioo : xL ∈ Ioo a xStar :=
    ⟨by dsimp [xL]; linarith [hdL.1], by dsimp [xL]; linarith [hdL.2]⟩
  have hxR_Ioo : xR ∈ Ioo a xStar := ⟨lt_trans hxL_Ioo.1 hxL_lt_xR, by dsimp [xR]; linarith [hdR.1]⟩
  have hF_cont : ContinuousOn F (Icc xL xR) := fun x hx ↦ by
    have hx_Ioo : x ∈ Ioo a xStar := ⟨lt_of_lt_of_le hxL_Ioo.1 hx.1, lt_of_le_of_lt hx.2 hxR_Ioo.2⟩
    exact ((hg.continuousAt (Ioi_mem_nhds (lt_trans ha_pos hx_Ioo.1))).sub
      (continuousAt_const.mul (continuousAt_finset_sum_aux S _ x fun j hj ↦
        continuousAt_branchTerm S₁ c j (hnp_Ioo x hx_Ioo j hj)))).continuousWithinAt
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Ioo hxL_lt_xR.le hF_cont ⟨hFL, hFR⟩
  have hx_Ioo : x ∈ Ioo a xStar := ⟨lt_trans hxL_Ioo.1 hx_mem.1, lt_trans hx_mem.2 hxR_Ioo.2⟩
  refine ⟨x, ⟨hx_Ioo.1, lt_of_lt_of_le hx_Ioo.2 hxStar_le⟩,
    fun j hj h0 ↦ hnp_Ioo x hx_Ioo j (Finset.mem_union_left S₂ hj) (.inl ⟨hj, h0⟩),
    fun j hj h0 ↦ hnp_Ioo x hx_Ioo j (Finset.mem_union_right S₁ hj)
      (.inr ⟨Finset.disjoint_right.mp hdisj hj, h0⟩), ?_⟩
  have hsum : ∑ j ∈ S, branchTerm S₁ c j x =
      (∑ j ∈ S₁, Real.cos (x * c j) / Real.sin (x * c j)) -
        ∑ j ∈ S₂, Real.sin (x * c j) / Real.cos (x * c j) := by
    rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ by simp [branchTerm, hj])
      (Finset.sum_congr rfl fun j hj ↦ by simp [branchTerm, Finset.disjoint_right.mp hdisj hj])
  rwa [← hsum]

/-- **Existence of infinitely many negative eigenvalues** for every irrational-length mixed star
graph with `1 ≤ NdNeg + NnNeg` and `kMinus < 0`. -/
theorem exists_infinite_neg_eigenvalues_starMixedStdOperator_irrational
    {N NdPos NnPos NdNeg NnNeg : ℕ} (hN : NdPos + NnPos + NdNeg + NnNeg = N)
    (hNeg : 1 ≤ NdNeg + NnNeg) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (κ : ℕ → ℝ) (ψ : ℕ → (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain), ∀ m : ℕ,
      0 < κ m ∧ κ m < κ (m + 1) ∧ (ψ m : StarL2 L) ≠ 0 ∧
      starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus) (ψ m) = (-(κ m ^ 2)) • (ψ m : StarL2 L) := by
  let s := Real.sqrt (-kMinus); have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let T₁ := Finset.univ.filter (isStarMixedPosDir NdPos (N := N))
  let T₂ := Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))
  let S₁ := Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))
  let S₂ := Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
    simp only [isStarMixedNegDir_iff, isStarMixedNegNeu_iff] at a b; omega
  let j₀ : Fin N := ⟨NdPos + NnPos, by omega⟩
  have hj₀ : j₀ ∈ S₁ ∪ S₂ := by
    rcases Nat.eq_zero_or_pos NdNeg with h0 | h1
    · exact Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by
        rw [isStarMixedNegNeu_iff]; dsimp [j₀]; omega⟩)
    · exact Finset.mem_union_left S₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by
        rw [isStarMixedNegDir_iff]; dsimp [j₀]; omega⟩)
  let c : Fin N → ℝ := fun j ↦ L j / s; have hc : ∀ j, 0 < c j := fun j ↦ div_pos (hL j) hs
  have hcirr : ∀ i j : Fin N, i ≠ j → c i / c j ∉ Set.range ((↑) : ℚ → ℝ) := fun i j hij ↦ by
    simpa only [c, div_div_div_cancel_right₀ hs.ne'] using hirr i j hij
  have hstep : ∀ m : ℕ, ∃ κ ∈ Ioo (poleVal S₁ c j₀ m) (poleVal S₁ c j₀ (m + 1)),
      (∀ j : Fin N, isStarMixedNegDir NdPos NnPos NdNeg j → Real.sin ((κ / s) * L j) ≠ 0) ∧
      (∀ j : Fin N, isStarMixedNegNeu NdPos NnPos NdNeg j → Real.cos ((κ / s) * L j) ≠ 0) ∧
      starMixedIrrNegDispersion L NdPos NnPos NdNeg kMinus κ := fun m ↦ by
    obtain ⟨κ, hκ_mem, hsin, hcos, hdisp⟩ := exists_root_sub_mul_cot_sub_tan_in_Ioo S₁ S₂ hdisj j₀
      hj₀ hc hcirr (neg_pos.mpr hkM) (continuousOn_sum_coth_tanh T₁ T₂ L hL s) m
    have hrw : ∀ j : Fin N, κ * c j = (κ / s) * L j := fun j ↦ by dsimp [c]; ring
    refine ⟨κ, hκ_mem,
      fun j hj ↦ hrw j ▸ hsin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
      fun j hj ↦ hrw j ▸ hcos j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), ?_⟩
    rw [starMixedIrrNegDispersion]; dsimp [T₁, T₂, S₁, S₂, s, c] at hdisp
    have hrw1 : ∀ j : Fin N, L j * κ = κ * L j := fun j ↦ mul_comm _ _
    have hrw2 : ∀ j : Fin N, κ * (L j / Real.sqrt (-kMinus)) = (κ / Real.sqrt (-kMinus)) * L j :=
      fun j ↦ by ring
    simp_rw [hrw1, hrw2] at hdisp; convert hdisp using 1; ring
  let κ : ℕ → ℝ := fun m ↦ (hstep m).choose; have hκ_spec := fun m ↦ (hstep m).choose_spec
  have hκ_pos : ∀ m, 0 < κ m := fun m ↦ lt_trans (poleVal_pos S₁ hc j₀ m) (hκ_spec m).1.1
  have hmem := fun m ↦ starMixedIrrNegH2_mem_domain hL hkM (hκ_pos m)
    (hκ_spec m).2.1 (hκ_spec m).2.2.1 (hκ_spec m).2.2.2 1
  exact ⟨κ, fun m ↦ ⟨_, hmem m⟩, fun m ↦ ⟨hκ_pos m,
    lt_trans (hκ_spec m).1.2 (hκ_spec (m + 1)).1.1,
    fun h0 ↦ starMixedIrrNegH2_component_ne_zero hL hkM (hκ_pos m) one_ne_zero
      (hκ_spec m).2.1 (hκ_spec m).2.2.1 j₀ (congrArg (fun x : StarL2 L ↦ x j₀) h0),
    starMixedIrrNegH2_eigenvector hL hkM (hmem m)⟩⟩

/-- **Existence of infinitely many positive eigenvalues** for every irrational-length mixed star
graph with `1 ≤ NdPos + NnPos` and `kMinus < 0`. -/
theorem exists_infinite_pos_eigenvalues_starMixedStdOperator_irrational
    {N NdPos NnPos NdNeg NnNeg : ℕ} (hN : NdPos + NnPos + NdNeg + NnNeg = N)
    (hPos : 1 ≤ NdPos + NnPos) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    ∃ (ω : ℕ → ℝ) (ψ : ℕ → (starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
      (starMixedConductivity NdPos NnPos kMinus)).domain), ∀ m : ℕ,
      0 < ω m ∧ ω m < ω (m + 1) ∧ (ψ m : StarL2 L) ≠ 0 ∧
      starMixedStdOperator L hL (isStarMixedDirEdge NdPos NnPos NdNeg)
        (starMixedConductivity NdPos NnPos kMinus) (ψ m) = (ω m ^ 2) • (ψ m : StarL2 L) := by
  let s := Real.sqrt (-kMinus); have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hkM)
  let S₁ := Finset.univ.filter (isStarMixedPosDir NdPos (N := N))
  let S₂ := Finset.univ.filter (isStarMixedPosNeu NdPos NnPos (N := N))
  let T₁ := Finset.univ.filter (isStarMixedNegDir NdPos NnPos NdNeg (N := N))
  let T₂ := Finset.univ.filter (isStarMixedNegNeu NdPos NnPos NdNeg (N := N))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
    simp only [isStarMixedPosDir_iff, isStarMixedPosNeu_iff] at a b; omega
  let j₀ : Fin N := ⟨0, by omega⟩
  have hj₀ : j₀ ∈ S₁ ∪ S₂ := by
    rcases Nat.eq_zero_or_pos NdPos with h0 | h1
    · exact Finset.mem_union_right S₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
          by rw [isStarMixedPosNeu_iff]; dsimp [j₀]; omega⟩)
    · exact Finset.mem_union_left S₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,
          by rw [isStarMixedPosDir_iff]; dsimp [j₀]; omega⟩)
  have hstep : ∀ m : ℕ, ∃ ω ∈ Ioo (poleVal S₁ L j₀ m) (poleVal S₁ L j₀ (m + 1)),
      (∀ j : Fin N, isStarMixedPosDir NdPos j → Real.sin (ω * L j) ≠ 0) ∧
      (∀ j : Fin N, isStarMixedPosNeu NdPos NnPos j → Real.cos (ω * L j) ≠ 0) ∧
      starMixedIrrPosDispersion L NdPos NnPos NdNeg kMinus ω := fun m ↦ by
    obtain ⟨ω, hω_mem, hsin, hcos, hdisp⟩ := exists_root_sub_mul_cot_sub_tan_in_Ioo S₁ S₂ hdisj j₀
      hj₀ hL hirr one_pos
      (continuousOn_sum_coth_tanh T₁ T₂ (fun j ↦ L j / s) (fun j ↦ div_pos (hL j) hs) s) m
    refine ⟨ω, hω_mem, fun j hj ↦ hsin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
      fun j hj ↦ hcos j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), ?_⟩
    rw [starMixedIrrPosDispersion]; dsimp [T₁, T₂, S₁, S₂, s] at hdisp
    simp_rw [show ∀ j : Fin N, L j / Real.sqrt (-kMinus) * ω = (ω / Real.sqrt (-kMinus)) * L j from
      fun j ↦ by ring] at hdisp
    rw [← neg_eq_zero]; convert hdisp using 1; ring
  let ω : ℕ → ℝ := fun m ↦ (hstep m).choose; have hω_spec := fun m ↦ (hstep m).choose_spec
  have hω_pos : ∀ m, 0 < ω m := fun m ↦ lt_trans (poleVal_pos S₁ hL j₀ m) (hω_spec m).1.1
  have hmem := fun m ↦ starMixedIrrPosH2_mem_domain hL hkM (hω_pos m)
    (hω_spec m).2.1 (hω_spec m).2.2.1 (hω_spec m).2.2.2 1
  exact ⟨ω, fun m ↦ ⟨_, hmem m⟩, fun m ↦ ⟨hω_pos m, lt_trans (hω_spec m).1.2 (hω_spec (m + 1)).1.1,
    fun h0 ↦ starMixedIrrPosH2_component_ne_zero (NdNeg := NdNeg) hL hkM (hω_pos m) one_ne_zero
      (hω_spec m).2.1 (hω_spec m).2.2.1 j₀ (congrArg (fun x : StarL2 L ↦ x j₀) h0),
    starMixedIrrPosH2_eigenvector hL hkM (hmem m)⟩⟩

/-- **General refutation of positive-only completeness** in Section 6.2 (`\eqref{eqeq}`). -/
theorem not_dense_span_pos_eigenvectors_starMixedStdOperator_irrational
    {N NdPos NnPos NdNeg NnNeg : ℕ} (hN : NdPos + NnPos + NdNeg + NnNeg = N)
    (hNeg : 1 ≤ NdNeg + NnNeg) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (hirr : ∀ i j : Fin N, i ≠ j → L i / L j ∉ Set.range ((↑) : ℚ → ℝ))
    {kMinus : ℝ} (hkM : kMinus < 0) :
    let isDir := isStarMixedDirEdge NdPos NnPos NdNeg
    let k := starMixedConductivity NdPos NnPos kMinus
    let S_pos : Set (StarL2 L) := {φ | ∃ (hφ : φ ∈ (starMixedStdOperator L hL isDir k).domain)
      (lam : ℝ), 0 < lam ∧ starMixedStdOperator L hL isDir k ⟨φ, hφ⟩ = lam • φ}
    (Submodule.span ℝ S_pos)ᗮ ≠ ⊥ := by
  intro isDir k S_pos hbot
  obtain ⟨κ, ψ, hspec⟩ :=
    exists_infinite_neg_eigenvalues_starMixedStdOperator_irrational hN hNeg L hL hirr hkM
  obtain ⟨_, _, hψ_ne, heig⟩ := hspec 0
  have horth : (ψ 0 : StarL2 L) ∈ (Submodule.span ℝ S_pos)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have hle : Submodule.span ℝ S_pos ≤
        LinearMap.ker (innerSL ℝ (ψ 0 : StarL2 L)).toLinearMap := by
      rw [Submodule.span_le]; rintro φ ⟨hφ, lam, hlam, hAφ⟩
      have hsym := isFormalAdjoint_starMixedStdOperator L hL isDir k (ψ 0) ⟨φ, hφ⟩
      rw [heig, hAφ, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
      change ⟪(ψ 0 : StarL2 L), φ⟫_ℝ = 0
      exact (mul_eq_zero.mp (by linarith : (-(κ 0 ^ 2) - lam) * _ = 0)).resolve_left (by nlinarith)
    have hu0 : ⟪(ψ 0 : StarL2 L), u⟫_ℝ = 0 := hle hu; rwa [real_inner_comm]
  rw [hbot, Submodule.mem_bot] at horth; exact hψ_ne horth

end Papers.arxiv_2407_06661
