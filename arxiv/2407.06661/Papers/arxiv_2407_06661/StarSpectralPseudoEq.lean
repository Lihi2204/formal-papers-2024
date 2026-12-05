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

public import Papers.arxiv_2407_06661.StarSpectralStd
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Denumerable

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Pseudo-Eigenfunction Spectral Representation on Equilateral Star Networks

This module formalizes Section 5.3 (equations `\eqref{eig}`--`\eqref{bf_e}` and Proposition
`\label{prop-Riesz}`) of Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`) under standard Lean
axioms, together with the refutation of the L1178 orthogonality claim and its repair. Remarks
`\label{evolsyst2}` and `\label{evolsyst2_bis}` (plus L1202 unitarity counterexample and Riesz
bounds) are formalized in `Papers.arxiv_2407_06661.StarSpectralPseudoEqEvolution`.

## Main declarations

* Eigenpair classification: `starPseudoHalfEigval`,
  `starPseudoSineEigval`, `starPseudoEigval`,
  `not_eigenvalue_le_zero_starAltOperator_equilateral`,
  `eigenpair_starAltOperator_equilateral_classification`.
* Refutation of the L1178 orthogonality claim: `inner_w1pSin_pi_div_two_pi`,
  `counterexample_L1178_nonorthogonal_H1_H2`.
* Repaired Proposition 5.7: `starStdModeBasis`,
  `starPseudoCoeffEquiv`, `starPseudoBasisEquiv`, `starPseudoEigenbasis`,
  `isRieszBasis_starPseudoEigenbasis`, `starPseudoDualFamily`,
  `hasSum_starPseudoEigenbasis_expansion`.

## Source correspondence

* Section 5.3 (`L1139--1181`): equilateral spectral classification for `Ã`, Riesz basis
  representation, and biorthogonal dual expansion.

## Formalization Notes

* L1178 claims `(sin(n π x), sin((2 l - 1) π x / 2))_{L²(0, 1)} = 0` for `n, l ∈ ℕ*` and
  deduces `H₁ ⊥ H₂`. This fails already for `n = l = 1` (`4 / (3 π) ≠ 0`,
  `inner_w1pSin_pi_div_two_pi`), and `H₁ ⊥ H₂` fails whenever `kMinus ≠ 1`
  (`counterexample_L1178_nonorthogonal_H1_H2`). Repaired via `u₁ ⊥ W` in `ℝ^N`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Equilateral setup, eigenvalues, and eigenpair classification -/

/-- Equilateral edge-length profile `j ↦ (1 : ℝ)` on `Fin N`. -/
abbrev equilateralLen (N : ℕ) : Fin N → ℝ := fun _ ↦ (1 : ℝ)
/-- Positivity of the equilateral edge-length profile. -/
theorem equilateralLen_pos (N : ℕ) : ∀ j : Fin N, 0 < equilateralLen N j := fun _ ↦ zero_lt_one
/-- Real `L²` ambient space on the equilateral star network with `N` unit-length edges. -/
abbrev StarEqL2 (N : ℕ) : Type := StarL2 (equilateralLen N)
/-- Complexified `L²` space on the equilateral star network with `N` unit-length edges. -/
abbrev StarEqComplexL2 (N : ℕ) : Type := WithLp 2 (TauCeti.Complexification (StarEqL2 N))

private abbrev starAltEq (N D : ℕ) (kMinus : ℝ) :=
  starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
private abbrev starStdEq (N D : ℕ) :=
  starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1
private abbrev starDomEq (N D : ℕ) (kMinus : ℝ) :=
  starOperatorDomainSubmodule (equilateralLen N) (equilateralLen_pos N) D kMinus

/-- First-family equilateral eigenvalues `ν_n = ((2 n + 1) π / 2)²` (0-indexed). -/
def starPseudoHalfEigval (n : ℕ) : ℝ := (((2 * n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) / 4
theorem starPseudoHalfEigval_def (n : ℕ) :
    starPseudoHalfEigval n = (((2 * n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) / 4 := (rfl)

/-- Second-family equilateral eigenvalues `γ_n = (n + 1)² π²` (0-indexed). -/
def starPseudoSineEigval (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2
theorem starPseudoSineEigval_def (n : ℕ) :
    starPseudoSineEigval n = ((n + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := (rfl)

/-- Reordered equilateral eigenvalue sequence `(λ_n)` (`1` on half-sine, `N - 1` on sine). -/
def starPseudoEigval (N n : ℕ) : ℝ :=
  if n % N = 0 then starPseudoHalfEigval (n / N) else starPseudoSineEigval (n / N)
theorem starPseudoEigval_def (N n : ℕ) : starPseudoEigval N n =
    if n % N = 0 then starPseudoHalfEigval (n / N) else starPseudoSineEigval (n / N) := (rfl)

theorem pi_sq_div_four_le_starPseudoEigval (N n : ℕ) :
    Real.pi ^ 2 / 4 ≤ starPseudoEigval N n := by
  rw [starPseudoEigval_def]; split_ifs
  · have h1 : (1 : ℝ) ≤ ((2 * (n / N) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
    rw [starPseudoHalfEigval_def]; nlinarith [sq_nonneg Real.pi, one_le_pow₀ h1 (n := 2)]
  · have h1 : (1 : ℝ) ≤ ((n / N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n / N)
    rw [starPseudoSineEigval_def]; nlinarith [sq_nonneg Real.pi, one_le_pow₀ h1 (n := 2)]

theorem starPseudoEigval_pos (N n : ℕ) : 0 < starPseudoEigval N n :=
  lt_of_lt_of_le (by positivity [Real.pi_pos]) (pi_sq_div_four_le_starPseudoEigval N n)

/-- Non-decreasing ordering of `(starPseudoEigval N n)`. -/
theorem monotone_starPseudoEigval {N : ℕ} (hN : 2 ≤ N) : Monotone (starPseudoEigval N) := by
  have hN0 : 0 < N := by omega
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hlt := Nat.mod_lt n hN0
  have hdm : n / N * N + n % N = n := by rw [mul_comm]; exact Nat.div_add_mod n N
  have hcast : (0 : ℝ) ≤ (n / N : ℕ) := Nat.cast_nonneg _
  rw [starPseudoEigval_def, starPseudoEigval_def]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
  · have h1 : n + 1 = (n / N) * N + (n % N + 1) := by omega
    rw [show (n + 1) / N = n / N by
        rw [h1, mul_comm, Nat.mul_add_div hN0, Nat.div_eq_of_lt hlt', add_zero],
      show (n + 1) % N = n % N + 1 by rw [h1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']]
    simp only [show n % N + 1 ≠ 0 by omega, ↓reduceIte]; split_ifs
    · rw [starPseudoHalfEigval_def, starPseudoSineEigval_def]
      have hsq : ((2 * (n / N) + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n / N + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg Real.pi)]
    · exact le_rfl
  · have h1 : n + 1 = (n / N + 1) * N := by linarith
    rw [show (n + 1) / N = n / N + 1 by rw [h1, Nat.mul_div_left _ hN0],
      show (n + 1) % N = 0 by rw [h1, Nat.mul_mod_left]]
    simp only [show n % N ≠ 0 by omega, ↓reduceIte, starPseudoSineEigval_def,
      starPseudoHalfEigval_def]
    have hsq : 4 * ((n / N + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * (n / N + 1) + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg Real.pi)]

/-- Elementary tensor product `x ⊗ g` in `StarEqL2 N`. -/
def starTensor {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (g : EdgeL2 1) : StarEqL2 N :=
  WithLp.toLp 2 (fun j : Fin N ↦ x j • g)

@[simp] theorem starTensor_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (g : EdgeL2 1)
    (j : Fin N) : starTensor x g j = x j • g := (rfl)
@[simp] theorem starTensor_zero_left {N : ℕ} (g : EdgeL2 1) :
    starTensor (0 : EuclideanSpace ℝ (Fin N)) g = 0 := PiLp.ext fun _ ↦ by simp
@[simp] theorem starTensor_smul_left {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (g : EdgeL2 1) : starTensor (c • x) g = c • starTensor x g :=
  PiLp.ext fun _ ↦ by simp [smul_smul]
theorem starTensor_add_left {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) (g : EdgeL2 1) :
    starTensor (x + y) g = starTensor x g + starTensor y g := PiLp.ext fun _ ↦ by simp [add_smul]

theorem inner_starTensor {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) (g h : EdgeL2 1) :
    ⟪starTensor x g, starTensor y h⟫_ℝ = ⟪x, y⟫_ℝ * ⟪g, h⟫_ℝ := by
  rw [inner_starL2_eq_sum, PiLp.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [starTensor_apply, starTensor_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, RCLike.inner_apply, conj_trivial]; ring

/-- Edgewise phase-scaling operator `M_k : ℝ^N →L[ℝ] ℝ^N`. -/
def phaseScaleVec (D : ℕ) (kMinus : ℝ) {N : ℕ} :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin N ↦ if j.val < D then kMinus * x j else x j)
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    (max 1 |kMinus|) fun x ↦ by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp; split_ifs
      · rw [abs_mul, mul_pow]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |kMinus|) 2) (sq_nonneg _)
      · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (le_max_left 1 |kMinus|) (n := 2))

@[simp] theorem phaseScaleVec_apply (D : ℕ) (kMinus : ℝ) {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    phaseScaleVec D kMinus x j = if j.val < D then kMinus * x j else x j := (rfl)

private lemma edgeValueL2_w22Sin_mode (ω : ℝ) (g : EdgeL2 1)
    (hg : ⇑g =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ Real.sqrt 2 * Real.sin (ω * x)) :
    edgeValueL2 1 (edgeH2ToH1 1 (w22Sin zero_lt_one ω)) = (1 / Real.sqrt 2) • g := by
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  apply Lp.ext; filter_upwards [edgeValueL2_ae_eq_edgeRepC0 zero_lt_one
    (edgeH2ToH1 1 (w22Sin zero_lt_one ω)), ae_restrict_mem measurableSet_Ioo,
    Lp.coeFn_smul (1 / Real.sqrt 2) g, hg] with x hx1 hxI hx2 hx3
  rw [hx1, edgeH2ToH1_w22Sin, edgeRepC0_w1pSin,
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI), hx2, Pi.smul_apply, hx3, smul_eq_mul]
  field_simp [hsq]

private lemma edgeValueL2_w22Sin_halfMode (n : ℕ) :
    edgeValueL2 1 (edgeH2ToH1 1 (w22Sin zero_lt_one (((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2))) =
      (1 / Real.sqrt 2) • intervalHalfSineHilbertBasis zero_lt_one n := by
  refine edgeValueL2_w22Sin_mode _ _ ?_
  filter_upwards [coeFn_intervalHalfSineHilbertBasis zero_lt_one n] with x hx
  rw [hx, show Real.sqrt (2 / 1) = Real.sqrt 2 by norm_num]; ring_nf

private lemma edgeValueL2_w22Sin_sineMode (n : ℕ) :
    edgeValueL2 1 (edgeH2ToH1 1 (w22Sin zero_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi))) =
      (1 / Real.sqrt 2) • intervalSineHilbertBasis zero_lt_one n := by
  refine edgeValueL2_w22Sin_mode _ _ ?_
  filter_upwards [coeFn_intervalSineHilbertBasis zero_lt_one n] with x hx
  rw [hx, show Real.sqrt (2 / 1) = Real.sqrt 2 by norm_num]; ring_nf

private lemma sum_twoPhaseConductivity_eq {N D : ℕ} (hDN : D ≤ N) (kMinus : ℝ) :
    ∑ j : Fin N, twoPhaseConductivity D kMinus j = (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) := by
  have h1 : (Finset.univ.filter (fun j : Fin N ↦ j.val < D)).card = D :=
    Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, lt_of_lt_of_le hi hDN⟩)
      (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2, rfl⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      (fun _ _ _ _ h ↦ Fin.ext_iff.mp h)
  have h2 : (Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < D)).card = N - D := by
    have hs := Finset.card_compl_add_card (Finset.univ.filter (fun j : Fin N ↦ j.val < D))
    rw [Finset.compl_filter, Fintype.card_fin, h1] at hs; omega
  simp_rw [twoPhaseConductivity_apply, Finset.sum_ite, Finset.sum_const, nsmul_one, nsmul_eq_mul,
    h1, h2, Nat.cast_sub hDN, mul_comm _ kMinus]

private lemma sum_twoPhaseConductivity_mul_phaseScale {N D : ℕ} (kMinus : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    ∑ j : Fin N, twoPhaseConductivity D kMinus j * phaseScaleVec D kMinus w j =
      kMinus * ∑ j : Fin N, w j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [twoPhaseConductivity_apply, phaseScaleVec_apply]; split_ifs <;> ring

private lemma mem_domain_and_starAltOperator_trig {N D : ℕ} (kMinus : ℝ) (a : Fin N → ℝ)
    (ω : ℝ) (g : EdgeL2 1)
    (hg : edgeValueL2 1 (edgeH2ToH1 1 (w22Sin zero_lt_one ω)) = (1 / Real.sqrt 2) • g)
    (hL : ∀ i j : Fin N, a i * Real.sin ω = a j * Real.sin ω)
    (hK : (∑ j : Fin N, twoPhaseConductivity D kMinus j * a j) * Real.cos ω = 0) :
    ∃ hmem : starTensor (WithLp.toLp 2 a) g ∈ (starAltEq N D kMinus).domain,
      starAltEq N D kMinus ⟨starTensor (WithLp.toLp 2 a) g, hmem⟩ =
        (ω ^ 2) • starTensor (WithLp.toLp 2 a) g := by
  let U : StarH2Hat (equilateralLen N) := fun j ↦ (a j * Real.sqrt 2) • w22Sin zero_lt_one ω
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hU : starH2HatToL2 (equilateralLen N) U = starTensor (WithLp.toLp 2 a) g :=
    PiLp.ext fun j ↦ by
      rw [starH2HatToL2_apply, starTensor_apply]
      change edgeValueL2 1 (edgeH2ToH1 1 ((a j * Real.sqrt 2) • w22Sin zero_lt_one ω)) = _
      rw [map_smul, map_smul, hg, smul_smul]; congr 1; field_simp [hsq2]
  have hH : starH2HatToH1Hat (equilateralLen N) U ∈
      starH10Submodule (equilateralLen N) (equilateralLen_pos N) := mem_starH10Submodule_iff.mpr
    ⟨fun i j ↦ by
      simp only [starH2HatToH1Hat_apply, U]
      change edgeTraceL zero_lt_one (edgeH2ToH1 1 ((a i * Real.sqrt 2) • w22Sin zero_lt_one ω)) =
        edgeTraceL zero_lt_one (edgeH2ToH1 1 ((a j * Real.sqrt 2) • w22Sin zero_lt_one ω))
      simp only [map_smul, edgeH2ToH1_w22Sin zero_lt_one, edgeTraceL_w1pSin zero_lt_one,
        mul_one, smul_eq_mul]
      linear_combination Real.sqrt 2 * hL i j,
     fun j ↦ by
      simp only [starH2HatToH1Hat_apply, U]
      change edgeTrace0 zero_lt_one (edgeH2ToH1 1 ((a j * Real.sqrt 2) • w22Sin zero_lt_one ω)) = 0
      rw [map_smul, edgeH2ToH1_w22Sin, map_smul, edgeTrace0_w1pSin, smul_zero]⟩
  have hUk : ∑ j : Fin N, twoPhaseConductivity D kMinus j *
      edgeH2DerivTraceL (equilateralLen_pos N j) (U j) = 0 := by
    have ht : ∀ j, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (equilateralLen_pos N j) (U j) =
        (ω * Real.sqrt 2) * (twoPhaseConductivity D kMinus j * a j * Real.cos ω) := fun j ↦ by
      change twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL zero_lt_one ((a j * Real.sqrt 2) • w22Sin zero_lt_one ω) = _
      rw [map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, mul_one]; ring
    simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul, hK, mul_zero]
  have hm0 : starH2HatToL2 (equilateralLen N) U ∈ (starAltEq N D kMinus).domain :=
    (starAltOperator_domain _ _ D kMinus).symm ▸
      starH2HatToL2_mem_starOperatorDomainSubmodule hH hUk
  have hm1 : starTensor (WithLp.toLp 2 a) g ∈ (starAltEq N D kMinus).domain := hU ▸ hm0
  refine ⟨hm1, PiLp.ext fun j ↦ ?_⟩
  rw [show (⟨starTensor (WithLp.toLp 2 a) g, hm1⟩ : (starAltEq N D kMinus).domain) =
      ⟨starH2HatToL2 (equilateralLen N) U, hm0⟩ from Subtype.ext hU.symm,
    starAltOperator_apply_of_lift, PiLp.smul_apply, starTensor_apply]
  change -edgeSecondDerivL2 1 ((a j * Real.sqrt 2) • w22Sin zero_lt_one ω) = _
  rw [mul_smul, map_smul, map_smul, edgeSecondDerivL2_w22Sin, ← edgeH2ToH1_w22Sin, hg]
  simp only [smul_smul]; rw [← neg_smul]; congr 1; field_simp [hsq2]

/-- Constant-edge vector tensored with `intervalHalfSineHilbertBasis` is an eigenfunction. -/
theorem mem_domain_and_starAltOperator_const_halfSine {N D : ℕ} (kMinus : ℝ) (c : ℝ) (n : ℕ) :
    ∃ hmem : starTensor (WithLp.toLp 2 fun _ : Fin N ↦ c)
        (intervalHalfSineHilbertBasis zero_lt_one n) ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
      starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starTensor (WithLp.toLp 2 fun _ : Fin N ↦ c)
          (intervalHalfSineHilbertBasis zero_lt_one n), hmem⟩ =
        starPseudoHalfEigval n • starTensor (WithLp.toLp 2 fun _ : Fin N ↦ c)
          (intervalHalfSineHilbertBasis zero_lt_one n) := by
  let ω : ℝ := ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2
  have hcos : Real.cos ω = 0 := Real.cos_eq_zero_iff.mpr ⟨n, by dsimp [ω]; push_cast; ring⟩
  have hω : ω ^ 2 = starPseudoHalfEigval n := by rw [starPseudoHalfEigval_def]; dsimp [ω]; ring
  simpa only [hω] using mem_domain_and_starAltOperator_trig (N := N) (D := D) kMinus (fun _ ↦ c)
    ω (intervalHalfSineHilbertBasis zero_lt_one n) (edgeValueL2_w22Sin_halfMode n)
    (fun _ _ ↦ rfl) (by simp [hcos])

/-- `phaseScaleVec D kMinus w ⊗ intervalSine n` (`∑ w = 0`) is an eigenfunction of `Ã`. -/
theorem mem_domain_and_starAltOperator_phaseScale_sine {N D : ℕ} (kMinus : ℝ)
    {w : EuclideanSpace ℝ (Fin N)} (hw : ∑ j : Fin N, w j = 0) (n : ℕ) :
    ∃ hmem : starTensor (phaseScaleVec D kMinus w) (intervalSineHilbertBasis zero_lt_one n) ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
      starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starTensor (phaseScaleVec D kMinus w)
          (intervalSineHilbertBasis zero_lt_one n), hmem⟩ =
        starPseudoSineEigval n • starTensor (phaseScaleVec D kMinus w)
          (intervalSineHilbertBasis zero_lt_one n) := by
  let ω : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi
  have hsin : Real.sin ω = 0 := Real.sin_nat_mul_pi (n + 1)
  have hω : ω ^ 2 = starPseudoSineEigval n := by rw [starPseudoSineEigval_def]; dsimp [ω]; ring
  simpa only [hω] using mem_domain_and_starAltOperator_trig (N := N) (D := D) kMinus
    (fun j ↦ phaseScaleVec D kMinus w j) ω (intervalSineHilbertBasis zero_lt_one n)
    (edgeValueL2_w22Sin_sineMode n) (fun _ _ ↦ by simp [hsin])
    (by rw [sum_twoPhaseConductivity_mul_phaseScale, hw, mul_zero, zero_mul])

/-- Concrete `D = 1, N = 3` orthogonal eigenbasis pair from L1166 for `starPseudoSineEigval n`. -/
theorem concrete_D1_N3_eigenbasis_pair (kMinus : ℝ) (n : ℕ) :
    let v₁ := starTensor (WithLp.toLp 2 (![0, -1, 1] : Fin 3 → ℝ))
      (intervalSineHilbertBasis zero_lt_one n)
    let v₂ := starTensor (WithLp.toLp 2 (![-2 * kMinus, 1, 1] : Fin 3 → ℝ))
      (intervalSineHilbertBasis zero_lt_one n)
    (∃ h₁ : v₁ ∈ (starAltOperator (equilateralLen 3) (equilateralLen_pos 3) 1 kMinus).domain,
      starAltOperator (equilateralLen 3) (equilateralLen_pos 3) 1 kMinus ⟨v₁, h₁⟩ =
        starPseudoSineEigval n • v₁) ∧
    (∃ h₂ : v₂ ∈ (starAltOperator (equilateralLen 3) (equilateralLen_pos 3) 1 kMinus).domain,
      starAltOperator (equilateralLen 3) (equilateralLen_pos 3) 1 kMinus ⟨v₂, h₂⟩ =
        starPseudoSineEigval n • v₂) ∧
    ⟪v₁, v₂⟫_ℝ = 0 ∧ (kMinus ≠ 0 → LinearIndependent ℝ ![v₁, v₂]) := by
  let w₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 1]
  let w₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2, 1, 1]
  have hp₁ : phaseScaleVec 1 kMinus w₁ = WithLp.toLp 2 ![0, -1, 1] :=
    PiLp.ext fun j ↦ by fin_cases j <;> simp [w₁]
  have hp₂ : phaseScaleVec 1 kMinus w₂ = WithLp.toLp 2 ![-2 * kMinus, 1, 1] :=
    PiLp.ext fun j ↦ by fin_cases j <;> simp [w₂]; ring
  refine ⟨hp₁ ▸ mem_domain_and_starAltOperator_phaseScale_sine (D := 1) kMinus
      (by simp [w₁, Fin.sum_univ_three] : ∑ j : Fin 3, w₁ j = 0) n,
    hp₂ ▸ mem_domain_and_starAltOperator_phaseScale_sine (D := 1) kMinus
      (by simp [w₂, Fin.sum_univ_three]; norm_num : ∑ j : Fin 3, w₂ j = 0) n,
    by rw [inner_starTensor, PiLp.inner_apply, Fin.sum_univ_three]; norm_num,
    fun hk ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
  have h0 := congrArg (fun x : StarEqL2 3 ↦ x 0) hc
  have h1 := congrArg (fun x : StarEqL2 3 ↦ x 1) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, starTensor_apply, smul_smul, PiLp.zero_apply] at h0 h1
  have hbs := (intervalSineHilbertBasis zero_lt_one).orthonormal.ne_zero n
  have hc1 : c 1 = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp (by
    simpa only [mul_zero, zero_smul, zero_add] using h0)).resolve_right hbs)).resolve_right
    (mul_ne_zero (by norm_num) hk)
  have hc0 : c 0 = 0 := by
    rw [← add_smul] at h1; linarith [(smul_eq_zero.mp h1).resolve_right hbs]
  fin_cases i <;> [exact hc0; exact hc1]

/-- **Refutation of the L1178 `L²(0, 1)` orthogonality claim**: for `n = l = 1`,
`⟪sin(π x / 2), sin(π x)⟫_{L²(0, 1)} = 4 / (3 π) ≠ 0`. -/
theorem inner_w1pSin_pi_div_two_pi :
    ⟪edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 2)),
      edgeValueL2 1 (w1pSin zero_lt_one Real.pi)⟫_ℝ = 4 / (3 * Real.pi) ∧
    ⟪edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 2)),
      edgeValueL2 1 (w1pSin zero_lt_one Real.pi)⟫_ℝ ≠ 0 := by
  have hint :
      ⟪edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 2)),
        edgeValueL2 1 (w1pSin zero_lt_one Real.pi)⟫_ℝ = 4 / (3 * Real.pi) := by
    rw [inner_edgeL2_eq_setIntegral, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hae : (fun x : ℝ ↦ (edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 2)) : ℝ → ℝ) x *
          (edgeValueL2 1 (w1pSin zero_lt_one Real.pi) : ℝ → ℝ) x) =ᵐ[
          volume.restrict (Ioo 0 1)]
        fun x ↦ (Real.cos (Real.pi * x / 2) - Real.cos (3 * Real.pi * x / 2)) / 2 := by
      filter_upwards [edgeValueL2_w1pSin_ae zero_lt_one (Real.pi / 2),
        edgeValueL2_w1pSin_ae zero_lt_one Real.pi] with x hx1 hx2
      rw [hx1, hx2]
      have htrig : 2 * Real.sin (Real.pi / 2 * x) * Real.sin (Real.pi * x) =
          Real.cos (Real.pi * x / 2) - Real.cos (3 * Real.pi * x / 2) := by
        rw [show Real.pi * x / 2 = Real.pi * x - Real.pi / 2 * x by ring,
          show 3 * Real.pi * x / 2 = Real.pi * x + Real.pi / 2 * x by ring,
          Real.cos_sub, Real.cos_add]; ring
      linarith
    have heq : (∫ x in Ioc 0 1,
          (edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 2)) : ℝ → ℝ) x *
            (edgeValueL2 1 (w1pSin zero_lt_one Real.pi) : ℝ → ℝ) x) =
        ∫ x in (0 : ℝ)..1,
          (Real.cos (Real.pi * x / 2) - Real.cos (3 * Real.pi * x / 2)) / 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.integral_congr_ae hae
    rw [intervalIntegral.integral_of_le zero_le_one, heq]
    let F : ℝ → ℝ := fun x ↦ (1 / Real.pi) * Real.sin ((Real.pi / 2) * x) -
      (1 / (3 * Real.pi)) * Real.sin ((3 * Real.pi / 2) * x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ by
        have hd1 : HasDerivAt (fun y : ℝ ↦ (Real.pi / 2) * y) (Real.pi / 2) x := by
          simpa using (hasDerivAt_id' x).const_mul (Real.pi / 2)
        have hd2 : HasDerivAt (fun y : ℝ ↦ (3 * Real.pi / 2) * y) (3 * Real.pi / 2) x := by
          simpa using (hasDerivAt_id' x).const_mul (3 * Real.pi / 2)
        exact ((hd1.sin.const_mul (1 / Real.pi)).sub
          (hd2.sin.const_mul (1 / (3 * Real.pi)))).congr_deriv (by
            rw [show Real.pi / 2 * x = Real.pi * x / 2 by ring,
              show 3 * Real.pi / 2 * x = 3 * Real.pi * x / 2 by ring]
            field_simp [Real.pi_ne_zero]))
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    have hsin3 : Real.sin ((3 * Real.pi / 2) * 1) = -1 := by
      rw [mul_one, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    dsimp [F]; rw [mul_one, hsin3, Real.sin_pi_div_two]
    simp only [mul_zero, Real.sin_zero, sub_zero]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨hint, hint ▸ div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero)⟩

/-- **Refutation of the L1178 `H₁ ⊥ H₂` claim**: for every `1 ≤ D < N` and every `kMinus ≠ 1`,
there exist nonzero eigenfunctions `ψ₁` (with eigenvalue `(π / 2)^2`, i.e., in `H₁`) and `ψ₂`
(with eigenvalue `π^2`, i.e., in `H₂`) of `starAltOperator` such that `⟪ψ₁, ψ₂⟫_ℝ ≠ 0`. -/
theorem counterexample_L1178_nonorthogonal_H1_H2 {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hk1 : kMinus ≠ 1) :
    ∃ (ψ₁ ψ₂ : (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain),
      (ψ₁ : StarEqL2 N) ≠ 0 ∧ (ψ₂ : StarEqL2 N) ≠ 0 ∧
      starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ψ₁ =
        ((Real.pi / 2) ^ 2) • (ψ₁ : StarEqL2 N) ∧
      starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ψ₂ =
        (Real.pi ^ 2) • (ψ₂ : StarEqL2 N) ∧
      ⟪(ψ₁ : StarEqL2 N), (ψ₂ : StarEqL2 N)⟫_ℝ ≠ 0 := by
  have hN0 : 0 < N := lt_of_lt_of_le hD hDN.le
  let jPos : Fin N := ⟨0, hN0⟩
  let jNeg : Fin N := ⟨D, hDN⟩
  have hjne : jPos ≠ jNeg := fun h ↦ by
    have := congrArg Fin.val h; dsimp [jPos, jNeg] at this; omega
  let u₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun j ↦ (if j = jNeg then (1 : ℝ) else 0) - (if j = jPos then 1 else 0)
  have hw : ∑ j : Fin N, w j = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  obtain ⟨h₁, hA₁⟩ := mem_domain_and_starAltOperator_const_halfSine (N := N) (D := D) kMinus 1 0
  obtain ⟨h₂, hA₂⟩ := mem_domain_and_starAltOperator_phaseScale_sine (N := N) (D := D) kMinus hw 0
  rw [starPseudoHalfEigval_def] at hA₁; rw [starPseudoSineEigval_def] at hA₂
  have hlam₁ : (((2 * 0 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2) / 4 = (Real.pi / 2) ^ 2 := by
    norm_num; ring
  have hlam₂ : ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 = Real.pi ^ 2 := by norm_num
  rw [hlam₁] at hA₁; rw [hlam₂] at hA₂
  have hb1 : intervalHalfSineHilbertBasis zero_lt_one 0 ≠ 0 :=
    (intervalHalfSineHilbertBasis zero_lt_one).orthonormal.ne_zero 0
  have hb2 : intervalSineHilbertBasis zero_lt_one 0 ≠ 0 :=
    (intervalSineHilbertBasis zero_lt_one).orthonormal.ne_zero 0
  have hne₁ : starTensor u₁ (intervalHalfSineHilbertBasis zero_lt_one 0) ≠ 0 := fun h0 ↦
    hb1 (by simpa [u₁] using congrArg (fun x : StarEqL2 N ↦ x jPos) h0)
  have hw_neg : phaseScaleVec D kMinus w jNeg = 1 := by
    rw [phaseScaleVec_apply]
    simp [w, jNeg, hjne.symm]
  have hne₂ : starTensor (phaseScaleVec D kMinus w) (intervalSineHilbertBasis zero_lt_one 0) ≠ 0 :=
    fun h0 ↦ hb2 (by
      have hj := congrArg (fun x : StarEqL2 N ↦ x jNeg) h0
      simpa [hw_neg] using hj)
  have hinner_b :
      ⟪intervalHalfSineHilbertBasis zero_lt_one 0,
        intervalSineHilbertBasis zero_lt_one 0⟫_ℝ ≠ 0 := by
    have h1 := edgeValueL2_w22Sin_halfMode 0
    have h2 := edgeValueL2_w22Sin_sineMode 0
    rw [edgeH2ToH1_w22Sin] at h1 h2
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul] at h1 h2
    let I : ℝ :=
      ⟪intervalHalfSineHilbertBasis zero_lt_one 0, intervalSineHilbertBasis zero_lt_one 0⟫_ℝ
    have hinner_eq :
        ⟪edgeValueL2 1 (w1pSin zero_lt_one (Real.pi / 2)),
          edgeValueL2 1 (w1pSin zero_lt_one Real.pi)⟫_ℝ = (1 / 2 : ℝ) * I := by
      rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * I) =
            (1 / (Real.sqrt 2 * Real.sqrt 2)) * I := by ring
        _ = (1 / 2) * I := by rw [hsq]
    intro h0; change I = 0 at h0; rw [h0, mul_zero] at hinner_eq
    exact inner_w1pSin_pi_div_two_pi.2 hinner_eq
  have hinner_vec : ⟪u₁, phaseScaleVec D kMinus w⟫_ℝ = 1 - kMinus := by
    rw [PiLp.inner_apply]
    have hsum : (∑ j : Fin N, ⟪u₁ j, phaseScaleVec D kMinus w j⟫_ℝ) =
        ∑ j : Fin N, phaseScaleVec D kMinus w j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [u₁]
    rw [hsum]
    have hterm : ∀ j : Fin N, phaseScaleVec D kMinus w j =
        (if j = jNeg then (1 : ℝ) else 0) + (if j = jPos then -kMinus else 0) := fun j ↦ by
      rw [phaseScaleVec_apply]
      by_cases hjn : j = jNeg
      · subst hjn
        simp only [jNeg, lt_self_iff_false, ↓reduceIte, w, hjne.symm, sub_zero, add_zero]
      · by_cases hjp : j = jPos
        · subst hjp
          simp only [jPos, show 0 < D by omega, ↓reduceIte, w, hjn, zero_sub, mul_neg, mul_one,
            zero_add]
        · simp [w, hjn, hjp]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨⟨_, h₁⟩, ⟨_, h₂⟩, hne₁, hne₂, hA₁, hA₂, ?_⟩
  rw [inner_starTensor, hinner_vec]
  exact mul_ne_zero (sub_ne_zero.mpr hk1.symm) hinner_b

private lemma starAltOperator_equilateral_ode {N D : ℕ} {kMinus : ℝ}
    {ψ : (starAltEq N D kMinus).domain} {lam : ℝ}
    (heig : starAltEq N D kMinus ψ = lam • ψ.1) (j : Fin N) :
    edgeSecondDerivL2 (equilateralLen N j)
        (starOperatorLift ⟨ψ.1, le_of_eq (starAltOperator_domain _ _ D kMinus) ψ.2⟩ j) =
      (-lam) • edgeValueL2 (equilateralLen N j) (edgeH2ToH1 (equilateralLen N j)
        (starOperatorLift ⟨ψ.1, le_of_eq (starAltOperator_domain _ _ D kMinus) ψ.2⟩ j)) := by
  let ψ' : starDomEq N D kMinus := ⟨ψ.1, le_of_eq (starAltOperator_domain _ _ D kMinus) ψ.2⟩
  have hc := congrArg (fun x : StarEqL2 N ↦ x j) heig
  have hv := congrArg (fun x : StarEqL2 N ↦ x j) (starH2HatToL2_starOperatorLift ψ')
  rw [starAltOperator_apply_coe_eq] at hc
  change -(edgeSecondDerivL2 (equilateralLen N j) (starOperatorLift ψ' j)) = lam • (ψ.1 j) at hc
  rw [← hv, starH2HatToL2_apply] at hc; simpa [neg_smul] using congrArg Neg.neg hc

/-- Non-positivity exclusion: `Ã` has no nonzero eigenfunction with `lam ≤ 0`. -/
theorem not_eigenvalue_le_zero_starAltOperator_equilateral {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    (ψ : (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    (hψ : (ψ : StarEqL2 N) ≠ 0) {lam : ℝ} (hlam : lam ≤ 0) :
    starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ψ ≠
      lam • (ψ : StarEqL2 N) := by
  intro heig; let ψ' : starDomEq N D kMinus :=
    ⟨ψ.1, le_of_eq (starAltOperator_domain _ _ D kMinus) ψ.2⟩
  obtain ⟨hUL, hU0⟩ := mem_starH10Submodule_iff.mp (starOperatorLift_mem_starH10 ψ')
  have hK := starOperatorLift_kirchhoff ψ'; let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
  have hUz : starOperatorLift ψ' = 0 := by
    rcases lt_or_eq_of_le hlam with hlt | rfl
    · let κ : ℝ := Real.sqrt (-lam); have hκ : 0 < κ := Real.sqrt_pos.mpr (neg_pos.mpr hlt)
      have hUf : ∀ j, starOperatorLift ψ' j =
          (edgeH2DerivTrace0 (equilateralLen_pos N j) (starOperatorLift ψ' j) / κ) •
            w22Sinh (equilateralLen_pos N j) κ := fun j ↦ by
        have hode := starAltOperator_equilateral_ode heig j
        rw [← Real.sq_sqrt (neg_pos.mpr hlt).le] at hode
        have h := eq_smul_w22Sinh_add_smul_w22CoshSub (equilateralLen_pos N j) hκ.ne' hode
        have hj0 := hU0 j; rw [starH2HatToH1Hat_apply] at hj0
        rw [hj0, zero_smul, add_zero] at h; exact h
      let a₀ := edgeH2DerivTrace0 (equilateralLen_pos N j₀) (starOperatorLift ψ' j₀) / κ
      have ha : ∀ j, edgeH2DerivTrace0 (equilateralLen_pos N j) (starOperatorLift ψ' j) / κ =
          a₀ := fun j ↦ by
        have htr := hUL j j₀; simp only [starH2HatToH1Hat_apply] at htr
        rw [hUf j, hUf j₀] at htr
        change edgeTraceL zero_lt_one (edgeH2ToH1 1
            ((edgeH2DerivTrace0 (equilateralLen_pos N j) (starOperatorLift ψ' j) / κ) •
              w22Sinh zero_lt_one κ)) =
          edgeTraceL zero_lt_one (edgeH2ToH1 1 (a₀ • w22Sinh zero_lt_one κ)) at htr
        simp only [map_smul, edgeH2ToH1_w22Sinh zero_lt_one, edgeTraceL_w1pSinh zero_lt_one,
          mul_one, smul_eq_mul] at htr
        exact mul_right_cancel₀ (Real.sinh_pos_iff.mpr hκ).ne' htr
      have hk : (∑ j : Fin N, twoPhaseConductivity D kMinus j *
          edgeH2DerivTraceL (equilateralLen_pos N j) (starOperatorLift ψ' j)) =
          a₀ * κ * Real.cosh κ * ((D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ))) := by
        simp_rw [fun j ↦ show twoPhaseConductivity D kMinus j *
            edgeH2DerivTraceL (equilateralLen_pos N j) (starOperatorLift ψ' j) =
            (a₀ * κ * Real.cosh κ) * twoPhaseConductivity D kMinus j by
          rw [hUf j, ha j]; dsimp only [equilateralLen]
          rw [map_smul, edgeH2DerivTraceL_w22Sinh, smul_eq_mul, mul_one]; ring,
          ← Finset.mul_sum, sum_twoPhaseConductivity_eq hDN.le]
      have ha₀ : a₀ = 0 := (((mul_eq_zero.mp (hk ▸ hK)).resolve_right hΔ |>
        mul_eq_zero.mp).resolve_right (Real.cosh_pos κ).ne' |> mul_eq_zero.mp).resolve_right hκ.ne'
      funext j; rw [hUf j, ha j, ha₀, zero_smul]; rfl
    · have hUf : ∀ j, starOperatorLift ψ' j = w22Affine (equilateralLen_pos N j)
          (edgeH2DerivTrace0 (equilateralLen_pos N j) (starOperatorLift ψ' j)) 0 := fun j ↦ by
        have hode := starAltOperator_equilateral_ode heig j; rw [neg_zero, zero_smul] at hode
        have h := eq_w22Affine (equilateralLen_pos N j) hode
        have hj0 := hU0 j; rw [starH2HatToH1Hat_apply] at hj0; rw [hj0] at h; exact h
      let a₀ := edgeH2DerivTrace0 (equilateralLen_pos N j₀) (starOperatorLift ψ' j₀)
      have ha : ∀ j, edgeH2DerivTrace0 (equilateralLen_pos N j) (starOperatorLift ψ' j) = a₀ :=
        fun j ↦ by
          have htr := hUL j j₀; simp only [starH2HatToH1Hat_apply] at htr
          rw [hUf j, hUf j₀] at htr
          change edgeTraceL zero_lt_one (edgeH2ToH1 1
              (w22Affine zero_lt_one (edgeH2DerivTrace0 (equilateralLen_pos N j)
                (starOperatorLift ψ' j)) 0)) =
            edgeTraceL zero_lt_one (edgeH2ToH1 1 (w22Affine zero_lt_one a₀ 0)) at htr
          rw [edgeH2ToH1_w22Affine, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine,
            edgeTraceL_w1pAffine] at htr
          simpa only [mul_one, add_zero] using htr
      have hk : (∑ j : Fin N, twoPhaseConductivity D kMinus j *
          edgeH2DerivTraceL (equilateralLen_pos N j) (starOperatorLift ψ' j)) =
          a₀ * ((D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ))) := by
        simp_rw [fun j ↦ show twoPhaseConductivity D kMinus j *
            edgeH2DerivTraceL (equilateralLen_pos N j) (starOperatorLift ψ' j) =
            a₀ * twoPhaseConductivity D kMinus j by
          rw [hUf j, ha j, edgeH2DerivTraceL_w22Affine, mul_comm],
          ← Finset.mul_sum, sum_twoPhaseConductivity_eq hDN.le]
      have ha₀ : a₀ = 0 := (mul_eq_zero.mp (hk ▸ hK)).resolve_right hΔ
      funext j; have h0 := starAltOperator_equilateral_ode heig j; rw [neg_zero] at h0
      have hj0 := hU0 j; rw [starH2HatToH1Hat_apply] at hj0
      exact eq_zero_of_edgeSecondDerivL2_eq_smul_of_traces_eq_zero (equilateralLen_pos N j) h0
        hj0 ((ha j).trans ha₀)
  apply hψ; rw [← starH2HatToL2_starOperatorLift ψ']
  exact PiLp.ext fun j ↦ by rw [starH2HatToL2_apply, hUz]; simp

/-- Complete eigenpair classification (`\label{eig}`, L1141--1173). -/
theorem eigenpair_starAltOperator_equilateral_classification {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    (ψ : (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    (hψ : (ψ : StarEqL2 N) ≠ 0) {lam : ℝ}
    (heig : starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ψ =
      lam • (ψ : StarEqL2 N)) :
    (∃ (n : ℕ) (c : ℝ), c ≠ 0 ∧ lam = starPseudoHalfEigval n ∧
      (ψ : StarEqL2 N) = starTensor (WithLp.toLp 2 fun _ : Fin N ↦ c)
        (intervalHalfSineHilbertBasis zero_lt_one n)) ∨
    (∃ (n : ℕ) (w : EuclideanSpace ℝ (Fin N)), w ≠ 0 ∧ (∑ j : Fin N, w j = 0) ∧
      lam = starPseudoSineEigval n ∧
      (ψ : StarEqL2 N) = starTensor (phaseScaleVec D kMinus w)
        (intervalSineHilbertBasis zero_lt_one n)) := by
  have hlp : 0 < lam := by
    by_contra hle
    exact not_eigenvalue_le_zero_starAltOperator_equilateral hD hDN hΔ ψ hψ (not_lt.mp hle) heig
  let ω := Real.sqrt lam; have hω : 0 < ω := Real.sqrt_pos.mpr hlp
  have hω2 : ω ^ 2 = lam := Real.sq_sqrt hlp.le
  let ψ' : starDomEq N D kMinus := ⟨ψ.1, le_of_eq (starAltOperator_domain _ _ D kMinus) ψ.2⟩
  obtain ⟨hUL, hU0⟩ := mem_starH10Submodule_iff.mp (starOperatorLift_mem_starH10 ψ')
  have hK := starOperatorLift_kirchhoff ψ'
  let α : Fin N → ℝ :=
    fun j ↦ edgeH2DerivTrace0 (equilateralLen_pos N j) (starOperatorLift ψ' j) / ω
  have hUf : ∀ j, starOperatorLift ψ' j = α j • w22Sin (equilateralLen_pos N j) ω := fun j ↦ by
    have hode := starAltOperator_equilateral_ode heig j; rw [← hω2] at hode
    have hj0 := hU0 j; rw [starH2HatToH1Hat_apply] at hj0
    exact eq_smul_w22Sin_of_edgeTrace0_eq_zero (equilateralLen_pos N j) hω.ne' hode hj0
  have hαs : ∀ i j, α i * Real.sin ω = α j * Real.sin ω := fun i j ↦ by
    have htr := hUL i j; simp only [starH2HatToH1Hat_apply] at htr
    rw [hUf i, hUf j] at htr
    change edgeTraceL zero_lt_one (edgeH2ToH1 1 (α i • w22Sin zero_lt_one ω)) =
      edgeTraceL zero_lt_one (edgeH2ToH1 1 (α j • w22Sin zero_lt_one ω)) at htr
    simp only [map_smul, edgeH2ToH1_w22Sin zero_lt_one, edgeTraceL_w1pSin zero_lt_one,
      mul_one, smul_eq_mul] at htr
    exact htr
  have hk_eq : (∑ j : Fin N, twoPhaseConductivity D kMinus j * α j) * Real.cos ω = 0 := by
    have ht : ∀ j, twoPhaseConductivity D kMinus j *
        edgeH2DerivTraceL (equilateralLen_pos N j) (starOperatorLift ψ' j) =
        ω * (twoPhaseConductivity D kMinus j * α j * Real.cos ω) := fun j ↦ by
      rw [hUf j]; dsimp only [equilateralLen]
      rw [map_smul, edgeH2DerivTraceL_w22Sin, smul_eq_mul, mul_one]; ring
    simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul] at hK
    exact (mul_eq_zero.mp hK).resolve_left hω.ne'
  by_cases hsin : Real.sin ω = 0
  · right; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have hm_pos : 0 < m := by
      by_contra hle; have : (m : ℝ) * Real.pi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (not_lt.mp hle)) Real.pi_pos.le
      linarith
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hω_eq : ω = ((k + 1 : ℕ) : ℝ) * Real.pi := by rw [← hm, hn]; push_cast; ring
    have hsα : ∑ j : Fin N, twoPhaseConductivity D kMinus j * α j = 0 :=
      (mul_eq_zero.mp hk_eq).resolve_right
        (by rw [hω_eq, Real.cos_nat_mul_pi]; exact pow_ne_zero (k + 1) (by norm_num))
    let w : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun j ↦ if j.val < D then kMinus⁻¹ * α j else α j
    have hp : phaseScaleVec D kMinus w = WithLp.toLp 2 α := PiLp.ext fun j ↦ by
      rw [phaseScaleVec_apply]; dsimp [w]; split_ifs <;> [field_simp [hkM]; rfl]
    have hws : ∑ j : Fin N, w j = 0 := by
      simp_rw [fun j ↦ show w j = kMinus⁻¹ * (twoPhaseConductivity D kMinus j * α j) by
        dsimp [w]; rw [twoPhaseConductivity_apply]; split_ifs <;> [simp; field_simp [hkM]],
        ← Finset.mul_sum, hsα, mul_zero]
    have hψ_eq : (ψ : StarEqL2 N) =
        starTensor (phaseScaleVec D kMinus ((1 / Real.sqrt 2) • w))
          (intervalSineHilbertBasis zero_lt_one k) := by
      rw [← starH2HatToL2_starOperatorLift ψ']; refine PiLp.ext fun j ↦ ?_
      rw [starH2HatToL2_apply, starTensor_apply, map_smul, hp]; dsimp only [equilateralLen]
      rw [hUf j, map_smul, map_smul, hω_eq, edgeValueL2_w22Sin_sineMode k, smul_smul,
        PiLp.smul_apply, smul_eq_mul, mul_comm (α j)]
    exact ⟨k, (1 / Real.sqrt 2) • w,
      fun h0 ↦ hψ (by rw [h0, map_zero, starTensor_zero_left] at hψ_eq; exact hψ_eq),
      by simp_rw [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hws, mul_zero],
      by rw [← hω2, hω_eq, starPseudoSineEigval_def]; ring, hψ_eq⟩
  · left; let j₀ : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩
    have hαc : ∀ j, α j = α j₀ := fun j ↦ mul_right_cancel₀ hsin (hαs j j₀)
    have hsα : ∑ j : Fin N, twoPhaseConductivity D kMinus j * α j =
        α j₀ * ((D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ))) := by
      simp_rw [fun j ↦ show twoPhaseConductivity D kMinus j * α j =
          α j₀ * twoPhaseConductivity D kMinus j by rw [hαc j, mul_comm],
        ← Finset.mul_sum, sum_twoPhaseConductivity_eq hDN.le]
    have hαne : α j₀ ≠ 0 := fun h0 ↦ hψ <| by
      rw [← starH2HatToL2_starOperatorLift ψ']; refine PiLp.ext fun j ↦ ?_
      rw [starH2HatToL2_apply]; dsimp only [equilateralLen]
      rw [hUf j, hαc j, h0, zero_smul, map_zero, map_zero, PiLp.zero_apply]
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp
      ((mul_eq_zero.mp (hsα ▸ hk_eq)).resolve_left (mul_ne_zero hαne hΔ))
    have hm_nn : 0 ≤ m := by
      by_contra hlt; have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [Real.pi_pos]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm_nn
    have hω_eq : ω = ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 := by rw [hm, hn]; push_cast; ring
    have hψ_eq : (ψ : StarEqL2 N) =
        starTensor (WithLp.toLp 2 fun _ : Fin N ↦ α j₀ / Real.sqrt 2)
          (intervalHalfSineHilbertBasis zero_lt_one n) := by
      rw [← starH2HatToL2_starOperatorLift ψ']; refine PiLp.ext fun j ↦ ?_
      rw [starH2HatToL2_apply, starTensor_apply]; dsimp only [equilateralLen]
      rw [hUf j, hαc j, map_smul, map_smul, hω_eq, edgeValueL2_w22Sin_halfMode n,
        smul_smul]; congr 1; ring
    exact ⟨n, α j₀ / Real.sqrt 2, div_ne_zero hαne (Real.sqrt_pos.mpr zero_lt_two).ne',
      by rw [← hω2, hω_eq, starPseudoHalfEigval_def]; ring, hψ_eq⟩

/-! ### 2. Reference Hilbert basis, `Q_star`, and Repaired Proposition `\label{prop-Riesz}` -/

/-- Normalized constant unit vector `u₁ = (1 / √N) • 1` in `EuclideanSpace ℝ (Fin N)`. -/
def starUnitConstVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ : Fin N ↦ 1 / Real.sqrt N)
theorem starUnitConstVec_def (N : ℕ) :
    starUnitConstVec N = WithLp.toLp 2 (fun _ : Fin N ↦ 1 / Real.sqrt N) := (rfl)
@[simp] theorem starUnitConstVec_apply (N : ℕ) (j : Fin N) :
    starUnitConstVec N j = 1 / Real.sqrt N := (rfl)

theorem norm_starUnitConstVec {N : ℕ} (hN : 0 < N) : ‖starUnitConstVec N‖ = 1 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq : ‖starUnitConstVec N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [starUnitConstVec_apply, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
      Real.sq_sqrt hNp.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hNp.ne'
  nlinarith [norm_nonneg (starUnitConstVec N)]

/-- Zero-sum subspace `W = {w ∈ ℝ^N | ∑ j, w j = 0} = (ℝ·u₁)ᗮ`. -/
def starZeroSumSubmodule (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (Submodule.span ℝ {starUnitConstVec N})ᗮ

theorem inner_starUnitConstVec_left {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    ⟪starUnitConstVec N, w⟫_ℝ = (1 / Real.sqrt N) * ∑ j : Fin N, w j := by
  rw [PiLp.inner_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [starUnitConstVec_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem mem_starZeroSumSubmodule_iff {N : ℕ} (hN : 0 < N) (w : EuclideanSpace ℝ (Fin N)) :
    w ∈ starZeroSumSubmodule N ↔ ∑ j : Fin N, w j = 0 := by
  rw [starZeroSumSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm,
    inner_starUnitConstVec_left]
  have hne : (1 / Real.sqrt N : ℝ) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hne, fun h ↦ by rw [h, mul_zero]⟩

theorem finrank_starZeroSumSubmodule {N : ℕ} (hN : 0 < N) :
    Module.finrank ℝ (starZeroSumSubmodule N) = N - 1 := by
  have hne : starUnitConstVec N ≠ 0 := fun h0 ↦ by
    have := norm_starUnitConstVec hN; rw [h0, norm_zero] at this; norm_num at this
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {starUnitConstVec N})
  have hNf : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  have hsp : Module.finrank ℝ (Submodule.span ℝ ({starUnitConstVec N} :
      Set (EuclideanSpace ℝ (Fin N)))) = 1 := finrank_span_singleton hne
  change Module.finrank ℝ (Submodule.span ℝ ({starUnitConstVec N} :
    Set (EuclideanSpace ℝ (Fin N)))) + Module.finrank ℝ (starZeroSumSubmodule N) = _ at hsum
  rw [hsp, hNf] at hsum
  have hle : 1 ≤ N := hN
  omega

/-- Orthonormal basis `(v₀ k)_{k : Fin (N - 1)}` of `W = {w | ∑ w_j = 0}` embedded in `ℝ^N`. -/
def starZeroSumBasis (N : ℕ) (hN : 0 < N) : Fin (N - 1) → EuclideanSpace ℝ (Fin N) :=
  fun k ↦ (stdOrthonormalBasis ℝ (starZeroSumSubmodule N)
    (finCongr (finrank_starZeroSumSubmodule hN).symm k) : EuclideanSpace ℝ (Fin N))

theorem sum_starZeroSumBasis {N : ℕ} (hN : 0 < N) (k : Fin (N - 1)) :
    ∑ j : Fin N, starZeroSumBasis N hN k j = 0 :=
  (mem_starZeroSumSubmodule_iff hN _).mp (stdOrthonormalBasis ℝ (starZeroSumSubmodule N) _).2

theorem orthonormal_starZeroSumBasis {N : ℕ} (hN : 0 < N) :
    Orthonormal ℝ (starZeroSumBasis N hN) := by
  rw [orthonormal_iff_ite]; intro k l
  simpa [starZeroSumBasis, finCongr_apply] using orthonormal_iff_ite.mp
    (stdOrthonormalBasis ℝ (starZeroSumSubmodule N)).orthonormal
    (finCongr (finrank_starZeroSumSubmodule hN).symm k)
    (finCongr (finrank_starZeroSumSubmodule hN).symm l)

/-- Block-ordered bijection `ℕ ≃ ℕ ⊕ (Fin (N - 1) × ℕ)` matching `starPseudoEigval N`. -/
def starModeOrderEquiv {N : ℕ} (hN : 2 ≤ N) : ℕ ≃ ℕ ⊕ (Fin (N - 1) × ℕ) where
  toFun n := if n % N = 0 then Sum.inl (n / N) else
    Sum.inr (⟨n % N - 1, by have := Nat.mod_lt n (by omega : 0 < N); omega⟩, n / N)
  invFun | Sum.inl m => m * N | Sum.inr (k, m) => m * N + (k.val + 1)
  left_inv n := by
    have hlt := Nat.mod_lt n (by omega : 0 < N)
    have hdm : n / N * N + n % N = n := by rw [mul_comm]; exact Nat.div_add_mod n N
    dsimp; split_ifs <;> dsimp <;> omega
  right_inv x := by
    have hN0 : 0 < N := by omega
    rcases x with m | ⟨k, m⟩
    · simp [Nat.mul_mod_left, Nat.mul_div_left m hN0]
    · have hklt : k.val + 1 < N := by omega
      simp [show (m * N + (k.val + 1)) % N = k.val + 1 by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hklt],
        show (m * N + (k.val + 1)) / N = m by
          rw [mul_comm, Nat.mul_add_div hN0, Nat.div_eq_of_lt hklt, add_zero]]

private def starStdModeRaw {N : ℕ} (hN : 2 ≤ N) : ℕ ⊕ (Fin (N - 1) × ℕ) → StarEqL2 N
  | Sum.inl m => starTensor (starUnitConstVec N) (intervalHalfSineHilbertBasis zero_lt_one m)
  | Sum.inr (k, m) => starTensor (starZeroSumBasis N (by omega) k)
      (intervalSineHilbertBasis zero_lt_one m)

private lemma orthonormal_starStdModeRaw {N : ℕ} (hN : 2 ≤ N) :
    Orthonormal ℝ (starStdModeRaw hN) := by
  have hN0 : 0 < N := by omega
  have hu_v : ∀ k, ⟪starUnitConstVec N, starZeroSumBasis N hN0 k⟫_ℝ = 0 := fun k ↦ by
    rw [inner_starUnitConstVec_left, sum_starZeroSumBasis hN0 k, mul_zero]
  rw [orthonormal_iff_ite]; rintro (m₁ | ⟨k₁, m₁⟩) (m₂ | ⟨k₂, m₂⟩)
  · simp only [starStdModeRaw, inner_starTensor, Sum.inl.injEq]
    rw [real_inner_self_eq_norm_sq, norm_starUnitConstVec hN0, one_pow, one_mul,
      orthonormal_iff_ite.mp (intervalHalfSineHilbertBasis zero_lt_one).orthonormal m₁ m₂]
  · simp [starStdModeRaw, inner_starTensor, hu_v k₂]
  · simp [starStdModeRaw, inner_starTensor, real_inner_comm, hu_v k₁]
  · simp only [starStdModeRaw, inner_starTensor, Sum.inr.injEq, Prod.mk.injEq,
      orthonormal_iff_ite.mp (orthonormal_starZeroSumBasis hN0) k₁ k₂,
      orthonormal_iff_ite.mp (intervalSineHilbertBasis zero_lt_one).orthonormal m₁ m₂]
    split_ifs <;> simp_all

private lemma star_inner_tensor_sum {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (g : EdgeL2 1)
    (f : StarEqL2 N) : ⟪starTensor x g, f⟫_ℝ = ⟪g, ∑ j : Fin N, x j • (f j : EdgeL2 1)⟫_ℝ := by
  rw [inner_starL2_eq_sum, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [starTensor_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]

private lemma inner_toLp_edge {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (fEdge : Fin N → EdgeL2 1)
    (g : EdgeL2 1) :
    ⟪x, WithLp.toLp 2 fun i ↦ ⟪fEdge i, g⟫_ℝ⟫_ℝ = ⟪∑ i : Fin N, x i • fEdge i, g⟫_ℝ := by
  rw [PiLp.inner_apply, sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, RCLike.inner_apply, conj_trivial]; simp [mul_comm]

private lemma orthogonal_span_starStdModeRaw_eq_bot {N : ℕ} (hN : 2 ≤ N) :
    (Submodule.span ℝ (Set.range (starStdModeRaw hN)))ᗮ = ⊥ := by
  have hN0 : 0 < N := by omega
  rw [Submodule.eq_bot_iff]; intro f hf; let fE : Fin N → EdgeL2 1 := fun j ↦ f j
  have hu₁ : (∑ j : Fin N, starUnitConstVec N j • fE j) = 0 := by
    rw [← (intervalHalfSineHilbertBasis zero_lt_one).repr.map_eq_zero_iff]; ext m
    rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← star_inner_tensor_sum]
    exact hf _ (Submodule.subset_span ⟨Sum.inl m, rfl⟩)
  have hv₀ : ∀ k, (∑ j : Fin N, starZeroSumBasis N hN0 k j • fE j) = 0 := fun k ↦ by
    rw [← (intervalSineHilbertBasis zero_lt_one).repr.map_eq_zero_iff]; ext m
    rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← star_inner_tensor_sum]
    exact hf _ (Submodule.subset_span ⟨Sum.inr (k, m), rfl⟩)
  refine PiLp.ext fun j ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  let vg : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ ⟪fE i, fE j⟫_ℝ
  let vgW : starZeroSumSubmodule N := ⟨vg, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    (by rw [real_inner_comm, inner_toLp_edge, hu₁, inner_zero_left])⟩
  have h0 : vgW = 0 := by
    rw [← (stdOrthonormalBasis ℝ (starZeroSumSubmodule N)).repr.map_eq_zero_iff]
    refine PiLp.ext fun l ↦ ?_; rw [OrthonormalBasis.repr_apply_apply, PiLp.zero_apply]
    let k : Fin (N - 1) := finCongr (finrank_starZeroSumSubmodule hN0) l
    change ⟪starZeroSumBasis N hN0 k, vg⟫_ℝ = 0; rw [inner_toLp_edge, hv₀ k, inner_zero_left]
  exact congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x j) (congrArg Subtype.val h0)

/-- Reference orthonormal Hilbert basis of `StarEqL2 N` (`2 ≤ N`) from `kMinus = 1` modes. -/
def starStdModeBasis {N : ℕ} (hN : 2 ≤ N) : HilbertBasis ℕ ℝ (StarEqL2 N) :=
  HilbertBasis.mkOfOrthogonalEqBot
    ((orthonormal_starStdModeRaw hN).comp (starModeOrderEquiv hN)
      (starModeOrderEquiv hN).injective)
    (by rw [Set.range_comp, (starModeOrderEquiv hN).surjective.range_eq, Set.image_univ]
        exact orthogonal_span_starStdModeRaw_eq_bot hN)

theorem starStdModeBasis_inl {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    starStdModeBasis hN (m * N) =
      starTensor (starUnitConstVec N) (intervalHalfSineHilbertBasis zero_lt_one m) := by
  have h : starModeOrderEquiv hN (m * N) = Sum.inl m :=
    (starModeOrderEquiv hN).eq_symm_apply.mp rfl
  rw [starStdModeBasis, congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (m * N),
    Function.comp_apply, h]; rfl

theorem starStdModeBasis_inr {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) (m : ℕ) :
    starStdModeBasis hN (m * N + (k.val + 1)) =
      starTensor (starZeroSumBasis N (by omega) k) (intervalSineHilbertBasis zero_lt_one m) := by
  have h : starModeOrderEquiv hN (m * N + (k.val + 1)) = Sum.inr (k, m) :=
    (starModeOrderEquiv hN).eq_symm_apply.mp rfl
  rw [starStdModeBasis, congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (m * N + (k.val + 1)),
    Function.comp_apply, h]; rfl

private def kirchhoffFunctional (N D : ℕ) (kMinus : ℝ) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  ∑ j : Fin N, twoPhaseConductivity D kMinus j • innerSL ℝ (EuclideanSpace.single j (1 : ℝ))

@[simp] private lemma kirchhoffFunctional_apply (N D : ℕ) (kMinus : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    kirchhoffFunctional N D kMinus y = ∑ j : Fin N, twoPhaseConductivity D kMinus j * y j := by
  rw [kirchhoffFunctional, sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
    change twoPhaseConductivity D kMinus j * (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) y) = _
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]

private lemma sum_phaseScaleVec_inv_of_kirchhoff {N D : ℕ} {kMinus : ℝ} (hkM : kMinus ≠ 0)
    {z : EuclideanSpace ℝ (Fin N)} (hz : kirchhoffFunctional N D kMinus z = 0) :
    ∑ j : Fin N, phaseScaleVec D kMinus⁻¹ z j = 0 := by
  simp_rw [fun j ↦ show phaseScaleVec D kMinus⁻¹ z j =
    kMinus⁻¹ * (twoPhaseConductivity D kMinus j * z j) by
      rw [phaseScaleVec_apply, twoPhaseConductivity_apply]
      split_ifs <;> [rw [one_mul]; rw [← mul_assoc, inv_mul_cancel₀ hkM, one_mul]],
    ← Finset.mul_sum]; rw [← kirchhoffFunctional_apply, hz, mul_zero]

/-- Finite-dimensional coefficient map `Q : ℝ^N ≃L[ℝ] ℝ^N` fixing `u₁` and acting as
`phaseScaleVec D kMinus` on `W = {w | ∑ w_j = 0}`. -/
def starPseudoCoeffEquiv {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let hN : 0 < N := lt_of_lt_of_le hD hDN.le
  let u₁ := starUnitConstVec N; let ℓ := kirchhoffFunctional N D kMinus
  let q₁ : ℝ := (1 / Real.sqrt N) * ((D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)))
  have hq₁ : q₁ ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne') hΔ
  have hℓu₁ : ℓ u₁ = q₁ := by
    rw [kirchhoffFunctional_apply]; change ∑ j : Fin N, _ * (1 / Real.sqrt N) = q₁
    simp_rw [q₁, mul_comm _ (1 / Real.sqrt N), ← Finset.mul_sum,
      sum_twoPhaseConductivity_eq hDN.le]
  let cM := innerSL ℝ u₁; let dM := q₁⁻¹ • ℓ
  let Q₀ := cM.smulRight u₁ + (phaseScaleVec D kMinus).comp (.id ℝ _ - cM.smulRight u₁)
  let Q₁ := dM.smulRight u₁ + (phaseScaleVec D kMinus⁻¹).comp (.id ℝ _ - dM.smulRight u₁)
  have hinv : ∀ a b z, a * b = 1 → phaseScaleVec D a (phaseScaleVec D b z) = z :=
    fun a b z h ↦ PiLp.ext fun j ↦ by
      simp only [phaseScaleVec_apply]; split_ifs <;> [rw [← mul_assoc, h, one_mul]; rfl]
  ContinuousLinearEquiv.equivOfInverse Q₀ Q₁
    (fun x ↦ by
      have hw : ∑ j : Fin N, (x - cM x • u₁) j = 0 := by
        rw [← mem_starZeroSumSubmodule_iff hN, starZeroSumSubmodule,
          Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, inner_sub_right,
          inner_smul_right, real_inner_self_eq_norm_sq, norm_starUnitConstVec hN,
          one_pow, mul_one]; dsimp [cM, u₁]; rw [sub_self]
      have hℓw : ℓ (phaseScaleVec D kMinus (x - cM x • u₁)) = 0 := by
        rw [kirchhoffFunctional_apply, sum_twoPhaseConductivity_mul_phaseScale, hw, mul_zero]
      have hQx : Q₀ x = cM x • u₁ + phaseScaleVec D kMinus (x - cM x • u₁) := rfl
      have hd : dM (Q₀ x) = cM x := by
        change q₁⁻¹ * ℓ (Q₀ x) = cM x
        rw [hQx, map_add, map_smul, smul_eq_mul, hℓu₁, hℓw, add_zero]; field_simp [hq₁]
      change dM (Q₀ x) • u₁ + phaseScaleVec D kMinus⁻¹ (Q₀ x - dM (Q₀ x) • u₁) = x
      rw [hd, hQx, add_sub_cancel_left, hinv _ _ _ (inv_mul_cancel₀ hkM), add_sub_cancel])
    (fun y ↦ by
      let z := y - dM y • u₁
      have hℓy : ℓ z = 0 := by
        change ℓ (y - (q₁⁻¹ * ℓ y) • u₁) = 0
        rw [map_sub, map_smul, smul_eq_mul, hℓu₁, mul_right_comm, inv_mul_cancel₀ hq₁,
          one_mul, sub_self]
      have hQy : Q₁ y = dM y • u₁ + phaseScaleVec D kMinus⁻¹ z := rfl
      have hc : cM (Q₁ y) = dM y := by
        change ⟪u₁, dM y • u₁ + phaseScaleVec D kMinus⁻¹ z⟫_ℝ = dM y
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          norm_starUnitConstVec hN, one_pow, mul_one, inner_starUnitConstVec_left,
          sum_phaseScaleVec_inv_of_kirchhoff hkM hℓy, mul_zero, add_zero]
      change cM (Q₁ y) • u₁ + phaseScaleVec D kMinus (Q₁ y - cM (Q₁ y) • u₁) = y
      rw [hc, hQy, add_sub_cancel_left, hinv _ _ _ (mul_inv_cancel₀ hkM)]; dsimp [z]
      rw [add_sub_cancel])

private lemma starPseudoCoeffEquiv_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    starPseudoCoeffEquiv hD hDN hkM hΔ x =
      ⟪starUnitConstVec N, x⟫_ℝ • starUnitConstVec N +
        phaseScaleVec D kMinus (x - ⟪starUnitConstVec N, x⟫_ℝ • starUnitConstVec N) := (rfl)

theorem starPseudoCoeffEquiv_unitConstVec {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) :
    starPseudoCoeffEquiv hD hDN hkM hΔ (starUnitConstVec N) = starUnitConstVec N := by
  have hc : ⟪starUnitConstVec N, starUnitConstVec N⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_starUnitConstVec (lt_of_lt_of_le hD hDN.le), one_pow]
  rw [starPseudoCoeffEquiv_apply, hc, one_smul, sub_self, map_zero, add_zero]

theorem starPseudoCoeffEquiv_mem_zeroSum {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    {w : EuclideanSpace ℝ (Fin N)} (hw : ∑ j : Fin N, w j = 0) :
    starPseudoCoeffEquiv hD hDN hkM hΔ w = phaseScaleVec D kMinus w := by
  have hc : ⟪starUnitConstVec N, w⟫_ℝ = 0 := by rw [inner_starUnitConstVec_left, hw, mul_zero]
  rw [starPseudoCoeffEquiv_apply, hc, zero_smul, zero_add, sub_zero]

theorem starPseudoCoeffEquiv_symm_unitConstVec {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) :
    (starPseudoCoeffEquiv hD hDN hkM hΔ).symm (starUnitConstVec N) = starUnitConstVec N :=
  (starPseudoCoeffEquiv hD hDN hkM hΔ).symm_apply_eq.mpr
    (starPseudoCoeffEquiv_unitConstVec hD hDN hkM hΔ).symm

theorem starPseudoCoeffEquiv_symm_kirchhoff {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    {d : EuclideanSpace ℝ (Fin N)} (hd : ∑ j : Fin N, twoPhaseConductivity D kMinus j * d j = 0) :
    ∑ j : Fin N, (starPseudoCoeffEquiv hD hDN hkM hΔ).symm d j = 0 := by
  have hℓ : kirchhoffFunctional N D kMinus d = 0 := by rw [kirchhoffFunctional_apply]; exact hd
  have hQ₁ : (starPseudoCoeffEquiv hD hDN hkM hΔ).symm d = phaseScaleVec D kMinus⁻¹ d := by
    change (_ • kirchhoffFunctional N D kMinus) d • starUnitConstVec N +
      phaseScaleVec D kMinus⁻¹ (d - (_ • kirchhoffFunctional N D kMinus) d • starUnitConstVec N) =
        _; simp [hℓ]
  rw [hQ₁]; exact sum_phaseScaleVec_inv_of_kirchhoff hkM hℓ

/-- Lift a bounded linear map `A : ℝ^N →L[ℝ] ℝ^N` edgewise to `StarEqL2 N →L[ℝ] StarEqL2 N`. -/
def liftEuclideanCLM {N : ℕ} (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    StarEqL2 N →L[ℝ] StarEqL2 N :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeL2 (equilateralLen N j))
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun j : Fin N ↦
    ∑ i : Fin N, A (EuclideanSpace.single i 1) j •
      ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))

@[simp] theorem liftEuclideanCLM_apply {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (f : StarEqL2 N) (j : Fin N) :
    liftEuclideanCLM A f j = ∑ i : Fin N, A (EuclideanSpace.single i 1) j • f i := by
  simp [liftEuclideanCLM, PiLp.continuousLinearEquiv_symm_apply]

private lemma euclideanSpace_apply_eq_sum_single {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    A x j = ∑ i : Fin N, x i * A (EuclideanSpace.single i 1) j := by
  have hx : x = ∑ i : Fin N, x i • EuclideanSpace.single i (1 : ℝ) := by
    apply ext_inner_right ℝ; intro y; rw [sum_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real, conj_trivial,
        one_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [show A x j = ⟪EuclideanSpace.single j (1 : ℝ), A x⟫_ℝ by
    rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]]
  conv_lhs => rw [hx]
  rw [map_sum, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, inner_smul_right, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]

@[simp] theorem liftEuclideanCLM_starTensor {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (g : EdgeL2 1) :
    liftEuclideanCLM A (starTensor x g) = starTensor (A x) g := by
  refine PiLp.ext fun j ↦ ?_
  rw [liftEuclideanCLM_apply, starTensor_apply, euclideanSpace_apply_eq_sum_single,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [starTensor_apply, smul_smul, mul_comm]

private lemma liftEuclideanCLM_comp {N : ℕ}
    (B A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    liftEuclideanCLM (B.comp A) = (liftEuclideanCLM B).comp (liftEuclideanCLM A) := by
  ext1 f; refine PiLp.ext fun j ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, liftEuclideanCLM_apply, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [euclideanSpace_apply_eq_sum_single B (A (EuclideanSpace.single i 1)) j, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, mul_comm]

private lemma liftEuclideanCLM_id (N : ℕ) :
    liftEuclideanCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) =
      ContinuousLinearMap.id ℝ (StarEqL2 N) := by
  ext1 f; refine PiLp.ext fun j ↦ ?_
  rw [liftEuclideanCLM_apply, ContinuousLinearMap.id_apply, Finset.sum_eq_single j] <;>
    simp +contextual [EuclideanSpace.single]

/-- Edgewise isomorphism `Q_star : StarEqL2 N ≃L[ℝ] StarEqL2 N` lifting `starPseudoCoeffEquiv`.
-/
def starPseudoBasisEquiv {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) : StarEqL2 N ≃L[ℝ] StarEqL2 N :=
  let Q := starPseudoCoeffEquiv hD hDN hkM hΔ
  ContinuousLinearEquiv.equivOfInverse
    (liftEuclideanCLM Q.toContinuousLinearMap) (liftEuclideanCLM Q.symm.toContinuousLinearMap)
    (fun f ↦ by
      change (liftEuclideanCLM _).comp (liftEuclideanCLM _) f = f; rw [← liftEuclideanCLM_comp,
        show Q.symm.toContinuousLinearMap.comp Q.toContinuousLinearMap =
          .id ℝ _ from by ext1 x; simp, liftEuclideanCLM_id]; rfl)
    (fun f ↦ by
      change (liftEuclideanCLM _).comp (liftEuclideanCLM _) f = f; rw [← liftEuclideanCLM_comp,
        show Q.toContinuousLinearMap.comp Q.symm.toContinuousLinearMap =
          .id ℝ _ from by ext1 x; simp, liftEuclideanCLM_id]; rfl)

@[simp] theorem starPseudoBasisEquiv_coe {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) :
    (starPseudoBasisEquiv hD hDN hkM hΔ : StarEqL2 N →L[ℝ] StarEqL2 N) =
      liftEuclideanCLM (starPseudoCoeffEquiv hD hDN hkM hΔ :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) := (rfl)

@[simp] theorem starPseudoBasisEquiv_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) (f : StarEqL2 N) :
    starPseudoBasisEquiv hD hDN hkM hΔ f =
      liftEuclideanCLM (starPseudoCoeffEquiv hD hDN hkM hΔ :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) f := (rfl)

@[simp] theorem starPseudoBasisEquiv_symm_coe {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) :
    ((starPseudoBasisEquiv hD hDN hkM hΔ).symm : StarEqL2 N →L[ℝ] StarEqL2 N) =
      liftEuclideanCLM ((starPseudoCoeffEquiv hD hDN hkM hΔ).symm :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) := (rfl)

@[simp] theorem starPseudoBasisEquiv_symm_apply {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) (f : StarEqL2 N) :
    (starPseudoBasisEquiv hD hDN hkM hΔ).symm f =
      liftEuclideanCLM ((starPseudoCoeffEquiv hD hDN hkM hΔ).symm :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) f := (rfl)

/-- Reordered pseudo-eigenfunction family `(ψ^n)_{n : ℕ}` of `Ã` on `StarEqL2 N`. -/
def starPseudoEigenbasis {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) (n : ℕ) : StarEqL2 N :=
  starPseudoBasisEquiv hD hDN hkM hΔ (starStdModeBasis (by omega : 2 ≤ N) n)

theorem starPseudoEigenbasis_def {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) (n : ℕ) :
    starPseudoEigenbasis hD hDN hkM hΔ n =
      starPseudoBasisEquiv hD hDN hkM hΔ (starStdModeBasis (by omega : 2 ≤ N) n) := (rfl)

/-- **Repaired Proposition 5.7**: `starPseudoEigenbasis` forms a Riesz
basis of `StarEqL2 N` with frame bounds `‖Q_star.symm‖⁻¹ ^ 2` and `‖Q_star‖ ^ 2`. -/
theorem isRieszBasis_starPseudoEigenbasis {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) :
    InnerProductSpace.IsRieszBasis ℝ (starPseudoEigenbasis hD hDN hkM hΔ)
      (‖((starPseudoBasisEquiv hD hDN hkM hΔ).symm : StarEqL2 N →L[ℝ] StarEqL2 N)‖⁻¹ ^ 2)
      (‖(starPseudoBasisEquiv hD hDN hkM hΔ : StarEqL2 N →L[ℝ] StarEqL2 N)‖ ^ 2) := by
  have _ : Nontrivial (StarEqL2 N) := ⟨⟨starStdModeBasis (by omega : 2 ≤ N) 0, 0,
    (starStdModeBasis (by omega : 2 ≤ N)).orthonormal.ne_zero 0⟩⟩
  exact isRieszBasis_of_continuousLinearEquiv
    (starStdModeBasis (by omega : 2 ≤ N)) (starPseudoBasisEquiv hD hDN hkM hΔ)

/-- Biorthogonal dual family `(σ^n)_{n : ℕ}` of `starPseudoEigenbasis` in `StarEqL2 N`. -/
def starPseudoDualFamily {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus ≠ 0)
    (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) (n : ℕ) : StarEqL2 N :=
  rieszDualFamily (starStdModeBasis (by omega : 2 ≤ N)) (starPseudoBasisEquiv hD hDN hkM hΔ) n

theorem inner_starPseudoEigenbasis_dualFamily {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) (i j : ℕ) :
    ⟪starPseudoEigenbasis hD hDN hkM hΔ i, starPseudoDualFamily hD hDN hkM hΔ j⟫_ℝ =
      if i = j then 1 else 0 :=
  inner_rieszBasis_rieszDualFamily
    (starStdModeBasis (by omega : 2 ≤ N)) (starPseudoBasisEquiv hD hDN hkM hΔ) i j

theorem starPseudoDualFamily_unique {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) {σ : ℕ → StarEqL2 N}
    (hσ : ∀ i j : ℕ, ⟪starPseudoEigenbasis hD hDN hkM hΔ i, σ j⟫_ℝ = if i = j then 1 else 0) :
    σ = starPseudoDualFamily hD hDN hkM hΔ :=
  rieszDualFamily_unique
    (starStdModeBasis (by omega : 2 ≤ N)) (starPseudoBasisEquiv hD hDN hkM hΔ) hσ

theorem hasSum_starPseudoEigenbasis_expansion {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    (f : StarEqL2 N) :
    HasSum (fun n : ℕ ↦
      ⟪starPseudoDualFamily hD hDN hkM hΔ n, f⟫_ℝ • starPseudoEigenbasis hD hDN hkM hΔ n) f :=
  hasSum_rieszBasis_expansion
    (starStdModeBasis (by omega : 2 ≤ N)) (starPseudoBasisEquiv hD hDN hkM hΔ) f

/-! ### 3. Diagonal Hilbert-basis calculus, intertwining, and evolution remarks -/

section DiagHilbertMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma tsum_diag_sq_le (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜) {M : ℝ}
    (hbd : ∀ n, ‖d n‖ ≤ M) (x : H) :
    Summable (fun n ↦ ‖d n * b.repr x n‖ ^ 2) ∧ ∑' n, ‖d n * b.repr x n‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
  have hle : ∀ n, ‖d n * b.repr x n‖ ^ 2 ≤ M ^ 2 * ‖⟪b n, x⟫_𝕜‖ ^ 2 := fun n ↦ by
    rw [← b.repr_apply_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd n) 2) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
    ((b.summable_norm_sq_inner x).mul_left _)
  refine ⟨hs, ?_⟩; rw [mul_pow, ← b.tsum_norm_sq_inner x, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hs ((b.summable_norm_sq_inner x).mul_left _)

private lemma memℓp_diag (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜) {C : ℝ} (hC : ∀ n, ‖d n‖ ≤ C)
    (x : H) : Memℓp (fun n ↦ d n * b.repr x n) 2 :=
  memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (tsum_diag_sq_le b d hC x).1)

private def diagHilbertMap (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) : H →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ b.repr.symm
        (⟨fun n ↦ d n * b.repr x n, memℓp_diag b d hd.choose_spec x⟩ : lp (fun _ : ℕ ↦ 𝕜) 2)
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; refine Subtype.ext (funext fun n ↦ ?_)
        simp only [lp.coeFn_add, Pi.add_apply, map_add, mul_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; refine Subtype.ext (funext fun n ↦ ?_)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_smul]; ring }
    (max 0 hd.choose) fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hts := b.tsum_norm_sq_inner (b.repr.symm ⟨fun n ↦ d n * b.repr x n,
        memℓp_diag b d hd.choose_spec x⟩)
      simp_rw [← b.repr_apply_apply, b.repr.apply_symm_apply] at hts
      exact hts.symm ▸ (tsum_diag_sq_le b d
        (fun n ↦ (hd.choose_spec n).trans (le_max_right 0 hd.choose)) x).2

private lemma diagHilbertMap_repr (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℕ) :
    b.repr (diagHilbertMap b d hd x) n = d n * b.repr x n := by
  change b.repr (b.repr.symm (⟨fun k ↦ d k * b.repr x k, _⟩ : lp (fun _ : ℕ ↦ 𝕜) 2)) n = _
  rw [b.repr.apply_symm_apply]

private lemma diagHilbertMap_inner (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℕ) :
    ⟪b n, diagHilbertMap b d hd x⟫_𝕜 = d n * ⟪b n, x⟫_𝕜 := by
  rw [← b.repr_apply_apply, diagHilbertMap_repr, b.repr_apply_apply]

private lemma diagHilbertMap_comp (b : HilbertBasis ℕ 𝕜 H) (d₁ d₂ : ℕ → 𝕜)
    (hd₁ : ∃ C : ℝ, ∀ n, ‖d₁ n‖ ≤ C) (hd₂ : ∃ C : ℝ, ∀ n, ‖d₂ n‖ ≤ C)
    (hd₁₂ : ∃ C : ℝ, ∀ n, ‖d₁ n * d₂ n‖ ≤ C) :
    (diagHilbertMap b d₁ hd₁).comp (diagHilbertMap b d₂ hd₂) =
      diagHilbertMap b (fun n ↦ d₁ n * d₂ n) hd₁₂ := by
  ext1 x; apply b.repr.injective; ext n; simp [diagHilbertMap_repr, mul_assoc]

private lemma diagHilbertMap_one (b : HilbertBasis ℕ 𝕜 H) :
    diagHilbertMap b (fun _ ↦ (1 : 𝕜)) ⟨1, fun _ ↦ by simp⟩ = ContinuousLinearMap.id 𝕜 H := by
  ext1 x; apply b.repr.injective; ext n; simp [diagHilbertMap_repr]

private lemma norm_sq_diagHilbertMap (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) :
    ‖diagHilbertMap b d hd x‖ ^ 2 = ∑' n, ‖d n * ⟪b n, x⟫_𝕜‖ ^ 2 := by
  simpa only [diagHilbertMap_inner] using (b.tsum_norm_sq_inner (diagHilbertMap b d hd x)).symm

private lemma norm_diagHilbertMap_le (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ n, ‖d n‖ ≤ M) (x : H) :
    ‖diagHilbertMap b d hd x‖ ≤ M * ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg x)) ?_
  simpa only [norm_sq_diagHilbertMap, b.repr_apply_apply] using (tsum_diag_sq_le b d hbd x).2

private lemma norm_diagHilbertMap_eq_of_norm_eq_one (b : HilbertBasis ℕ 𝕜 H) (d : ℕ → 𝕜)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (hd1 : ∀ n, ‖d n‖ = 1) (x : H) :
    ‖diagHilbertMap b d hd x‖ = ‖x‖ := by
  have hsq : ‖diagHilbertMap b d hd x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_diagHilbertMap, ← b.tsum_norm_sq_inner x]
    exact tsum_congr fun n ↦ by rw [norm_mul, hd1 n, one_mul]
  nlinarith [norm_nonneg (diagHilbertMap b d hd x), norm_nonneg x]

private lemma continuousOn_diagHilbertMap (b : HilbertBasis ℕ 𝕜 H) (c : ℝ → ℕ → 𝕜)
    (hc : ∀ r, ∃ C : ℝ, ∀ n, ‖c r n‖ ≤ C) {D : Set ℝ}
    (hcont : ∀ n, ContinuousOn (fun r ↦ c r n) D) {M : ℝ}
    (hbd : ∀ r ∈ D, ∀ n, ‖c r n‖ ≤ M) (x : H) :
    ContinuousOn (fun r ↦ diagHilbertMap b (c r) (hc r) x) D := by
  intro t₀ ht₀; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hts : ∀ r : ℝ, ‖diagHilbertMap b (c r) (hc r) x -
      diagHilbertMap b (c t₀) (hc t₀) x‖ ^ 2 = ∑' n, ‖(c r n - c t₀ n) * ⟪b n, x⟫_𝕜‖ ^ 2 :=
    fun r ↦ by
      have hd : diagHilbertMap b (c r) (hc r) x - diagHilbertMap b (c t₀) (hc t₀) x =
          diagHilbertMap b (fun n ↦ c r n - c t₀ n) ⟨(hc r).choose + (hc t₀).choose, fun n ↦
            (norm_sub_le _ _).trans (add_le_add ((hc r).choose_spec n) ((hc t₀).choose_spec n))⟩
            x := by apply b.repr.injective; ext n; simp [map_sub, diagHilbertMap_repr, sub_mul]
      rw [hd, norm_sq_diagHilbertMap]
  have hsq0 : Tendsto (fun r ↦ ‖diagHilbertMap b (c r) (hc r) x -
      diagHilbertMap b (c t₀) (hc t₀) x‖ ^ 2) (nhdsWithin t₀ D) (nhds 0) := by
    simp_rw [hts]; rw [show (0 : ℝ) = ∑' _ : ℕ, 0 from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence
      ((b.summable_norm_sq_inner x).mul_left ((2 * M) ^ 2)) (fun n ↦ ?_) ?_
    · have ht1 : Tendsto (fun r ↦ ‖(c r n - c t₀ n) * ⟪b n, x⟫_𝕜‖ ^ 2)
          (nhdsWithin t₀ D) (nhds (‖(c t₀ n - c t₀ n) * ⟪b n, x⟫_𝕜‖ ^ 2)) :=
        (((hcont n t₀ ht₀).sub continuousWithinAt_const).mul_const _).norm.pow 2
      simpa using ht1
    · filter_upwards [self_mem_nhdsWithin] with r hr n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [hbd r hr n, hbd t₀ ht₀ n])) 2) (sq_nonneg _)
  simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hsq0).congr
    fun r ↦ Real.sqrt_sq (norm_nonneg _)

private lemma hasDerivWithinAt_diagHilbertMap [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (b : HilbertBasis ℕ 𝕜 H) (c : ℝ → ℕ → 𝕜) (hc : ∀ r, ∃ C : ℝ, ∀ n, ‖c r n‖ ≤ C)
    (c' : ℕ → 𝕜) {D : Set ℝ} {t₀ : ℝ} (w : ℕ → ℝ) (x y y' : H)
    (hy : ∀ n, ⟪b n, y⟫_𝕜 = ((w n : ℝ) : 𝕜) * ⟪b n, x⟫_𝕜)
    (hy' : ∀ n, ⟪b n, y'⟫_𝕜 = c' n * ⟪b n, x⟫_𝕜)
    (hderiv : ∀ n, HasDerivWithinAt (fun r ↦ c r n) (c' n) D t₀) {K : ℝ}
    (hslope : ∀ᶠ r in nhdsWithin t₀ (D \ {t₀}), ∀ n,
      ‖slope (fun s ↦ c s n) t₀ r - c' n‖ ≤ K * |w n|) :
    HasDerivWithinAt (fun r ↦ diagHilbertMap b (c r) (hc r) x) y' D t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hts : ∀ r : ℝ, ‖slope (fun s ↦ diagHilbertMap b (c s) (hc s) x) t₀ r - y'‖ ^ 2 =
      ∑' n, ‖(slope (fun s ↦ c s n) t₀ r - c' n) * ⟪b n, x⟫_𝕜‖ ^ 2 := fun r ↦ by
    rw [← b.tsum_norm_sq_inner]; refine tsum_congr fun n ↦ ?_
    rw [inner_sub_right, hy' n, slope_def_module, ← algebraMap_smul 𝕜 (r - t₀)⁻¹,
      inner_smul_right, inner_sub_right, diagHilbertMap_inner, diagHilbertMap_inner,
      RCLike.algebraMap_eq_ofReal, slope_def_module]
    congr 1; apply congrArg (‖·‖)
    rw [← algebraMap_smul 𝕜 (r - t₀)⁻¹ (c r n - c t₀ n), RCLike.algebraMap_eq_ofReal,
      smul_eq_mul]
    ring
  have hsq0 : Tendsto (fun r ↦ ‖slope (fun s ↦ diagHilbertMap b (c s) (hc s) x) t₀ r - y'‖ ^ 2)
      (nhdsWithin t₀ (D \ {t₀})) (nhds 0) := by
    simp_rw [hts]; rw [show (0 : ℝ) = ∑' _ : ℕ, 0 from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence
      ((b.summable_norm_sq_inner y).mul_left (K ^ 2)) (fun n ↦ ?_) ?_
    · simpa using (((hasDerivWithinAt_iff_tendsto_slope.mp (hderiv n)).sub_const
        (c' n)).mul_const ⟪b n, x⟫_𝕜).norm.pow 2
    · refine hslope.mono fun r hr n ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hw : |w n| * ‖⟪b n, x⟫_𝕜‖ = ‖⟪b n, y⟫_𝕜‖ := by rw [hy n, norm_mul, RCLike.norm_ofReal]
      calc ‖slope (fun s ↦ c s n) t₀ r - c' n‖ ^ 2 * ‖⟪b n, x⟫_𝕜‖ ^ 2
          ≤ (K * |w n|) ^ 2 * ‖⟪b n, x⟫_𝕜‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hr n) 2) (sq_nonneg _)
        _ = K ^ 2 * ‖⟪b n, y⟫_𝕜‖ ^ 2 := by rw [mul_pow, mul_assoc, ← mul_pow, hw]
  simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hsq0).congr
    fun r ↦ Real.sqrt_sq (norm_nonneg _)

end DiagHilbertMap

private lemma twoPhaseConductivity_one {N D : ℕ} (j : Fin N) :
    twoPhaseConductivity D 1 j = 1 := by rw [twoPhaseConductivity_apply]; split_ifs <;> rfl

private def liftH2 {N : ℕ} (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (U : StarH2Hat (equilateralLen N)) : StarH2Hat (equilateralLen N) :=
  fun j ↦ ∑ i : Fin N, A (EuclideanSpace.single i 1) j • U i

private lemma edgeH2DerivTraceL_liftH2 {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (U : StarH2Hat (equilateralLen N)) (j : Fin N) :
    edgeH2DerivTraceL (equilateralLen_pos N j) (liftH2 A U j) =
      A (WithLp.toLp 2 fun i ↦ edgeH2DerivTraceL (equilateralLen_pos N i) (U i)) j := by
  dsimp [liftH2]; rw [map_sum, euclideanSpace_apply_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change edgeH2DerivTraceL zero_lt_one (A _ j • U i) = _; rw [map_smul, smul_eq_mul, mul_comm]

private lemma liftH2_mem_starH10 {N : ℕ} (hN : 0 < N)
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hAu : A (starUnitConstVec N) = starUnitConstVec N) {U : StarH2Hat (equilateralLen N)}
    (hU : starH2HatToH1Hat (equilateralLen N) U ∈
      starH10Submodule (equilateralLen N) (equilateralLen_pos N)) :
    starH2HatToH1Hat (equilateralLen N) (liftH2 A U) ∈
      starH10Submodule (equilateralLen N) (equilateralLen_pos N) := by
  obtain ⟨hUL, hU0⟩ := mem_starH10Submodule_iff.mp hU; let j₀ : Fin N := ⟨0, hN⟩
  let ones : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ 1
  have hones : ones = Real.sqrt N • starUnitConstVec N := PiLp.ext fun j ↦ by
    simp [ones, div_eq_mul_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne']
  have hA1 : ∀ j, ∑ i : Fin N, A (EuclideanSpace.single i 1) j = 1 := fun j ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x j)
      (by rw [hones, map_smul, hAu] : A ones = ones)
    rw [euclideanSpace_apply_eq_sum_single] at h1; simpa [ones] using h1
  have hL : ∀ j, edgeTraceL (equilateralLen_pos N j)
      (starH2HatToH1Hat (equilateralLen N) (liftH2 A U) j) =
      edgeTraceL (equilateralLen_pos N j₀) (starH2HatToH1Hat (equilateralLen N) U j₀) := fun j ↦ by
    simp only [starH2HatToH1Hat_apply, liftH2, map_sum, map_smul, smul_eq_mul]
    simp_rw [fun i ↦ show A (EuclideanSpace.single i 1) j *
        edgeTraceL (equilateralLen_pos N j) (edgeH2ToH1 (equilateralLen N j) (U i)) =
        A (EuclideanSpace.single i 1) j *
          edgeTraceL (equilateralLen_pos N j₀) (edgeH2ToH1 (equilateralLen N j₀) (U j₀)) by
      have hi := hUL i j₀; simp only [starH2HatToH1Hat_apply] at hi
      dsimp only [equilateralLen] at hi ⊢; rw [hi], ← Finset.sum_mul, hA1 j, one_mul]
  refine mem_starH10Submodule_iff.mpr ⟨fun i j ↦ (hL i).trans (hL j).symm, fun j ↦ ?_⟩
  simp only [starH2HatToH1Hat_apply, liftH2, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have hi := hU0 i; rw [starH2HatToH1Hat_apply] at hi
    change A _ j * edgeTrace0 (equilateralLen_pos N i) (edgeH2ToH1 (equilateralLen N i) (U i)) = 0
    rw [hi, mul_zero]

private lemma liftH2_mem_domain {N D : ℕ} (hN : 0 < N) {k₁ k₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hAu : A (starUnitConstVec N) = starUnitConstVec N) (u' : starDomEq N D k₁)
    (hK : ∑ j : Fin N, twoPhaseConductivity D k₂ j *
      A (WithLp.toLp 2 fun i ↦ edgeH2DerivTraceL (equilateralLen_pos N i)
        (starOperatorLift u' i)) j = 0) :
    liftEuclideanCLM A u'.1 ∈ starDomEq N D k₂ ∧
      starH2HatToL2 (equilateralLen N) (liftH2 A (starOperatorLift u')) =
        liftEuclideanCLM A u'.1 := by
  let V := liftH2 A (starOperatorLift u')
  have hV : starH2HatToL2 (equilateralLen N) V = liftEuclideanCLM A u'.1 := by
    rw [← starH2HatToL2_starOperatorLift u']; exact PiLp.ext fun j ↦ by
      simp [V, liftH2, liftEuclideanCLM_apply]
  have hVk : ∑ j : Fin N, twoPhaseConductivity D k₂ j *
      edgeH2DerivTraceL (equilateralLen_pos N j) (V j) = 0 := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [edgeH2DerivTraceL_liftH2 A (starOperatorLift u') j]]
    exact hK
  exact ⟨hV ▸ starH2HatToL2_mem_starOperatorDomainSubmodule
    (liftH2_mem_starH10 hN hAu (starOperatorLift_mem_starH10 u')) hVk, hV⟩

private lemma starPseudoBasisEquiv_mem_alt_of_std {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    (u : (starStdEq N D).domain) :
    ∃ hv : starPseudoBasisEquiv hD hDN hkM hΔ u.1 ∈ (starAltEq N D kMinus).domain,
      starAltEq N D kMinus ⟨starPseudoBasisEquiv hD hDN hkM hΔ u.1, hv⟩ =
        starPseudoBasisEquiv hD hDN hkM hΔ (starStdEq N D u) := by
  let Q := starPseudoCoeffEquiv hD hDN hkM hΔ
  let u' : starDomEq N D 1 := ⟨u.1, le_of_eq (starStdOperator_domain _ _ D 1) u.2⟩
  let d : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ edgeH2DerivTraceL (equilateralLen_pos N i) (starOperatorLift u' i)
  have hd : ∑ i : Fin N, d i = 0 := by
    simpa [d, twoPhaseConductivity_one] using starOperatorLift_kirchhoff u'
  obtain ⟨hv0, hV⟩ := liftH2_mem_domain (lt_of_lt_of_le hD hDN.le) (k₂ := kMinus)
    (A := Q.toContinuousLinearMap) (starPseudoCoeffEquiv_unitConstVec hD hDN hkM hΔ) u' (by
      have hQd : Q d = phaseScaleVec D kMinus d :=
        starPseudoCoeffEquiv_mem_zeroSum hD hDN hkM hΔ hd
      change ∑ j : Fin N, twoPhaseConductivity D kMinus j * Q d j = 0
      rw [hQd]; simp_rw [sum_twoPhaseConductivity_mul_phaseScale, hd, mul_zero])
  have hv1 : starPseudoBasisEquiv hD hDN hkM hΔ u.1 ∈ (starAltEq N D kMinus).domain := by
    rw [starPseudoBasisEquiv_apply, starAltOperator_domain]; exact hv0
  have hv0' : starH2HatToL2 (equilateralLen N) (liftH2 Q.toContinuousLinearMap
      (starOperatorLift u')) ∈ (starAltEq N D kMinus).domain :=
    (starAltOperator_domain _ _ D kMinus).symm ▸ (hV.symm ▸ hv0)
  have hQeq : (starPseudoBasisEquiv hD hDN hkM hΔ u.1 : StarEqL2 N) =
      starH2HatToL2 (equilateralLen N) (liftH2 Q.toContinuousLinearMap (starOperatorLift u')) := by
    rw [starPseudoBasisEquiv_apply]; exact hV.symm
  have heqSub : (⟨starPseudoBasisEquiv hD hDN hkM hΔ u.1, hv1⟩ : (starAltEq N D kMinus).domain) =
      ⟨starH2HatToL2 (equilateralLen N) (liftH2 Q.toContinuousLinearMap (starOperatorLift u')),
        hv0'⟩ := Subtype.ext hQeq
  refine ⟨hv1, PiLp.ext fun j ↦ ?_⟩
  rw [heqSub, starAltOperator_apply_of_lift,
    show starPseudoBasisEquiv hD hDN hkM hΔ (starStdEq N D u) j =
      ∑ i : Fin N, Q (EuclideanSpace.single i 1) j • starStdEq N D u i from
        by rw [starPseudoBasisEquiv_apply, liftEuclideanCLM_apply]; rfl]
  simp only [liftH2, map_sum, map_smul, ContinuousLinearEquiv.coe_coe, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui := starStdOperator_apply_coe_eq u i
  change starStdEq N D u i = -(twoPhaseConductivity D 1 i •
    edgeSecondDerivL2 (equilateralLen N i) (starOperatorLift u' i)) at hui
  rw [twoPhaseConductivity_one, one_smul] at hui; rw [hui, smul_neg]

/-- Domain equivalence between `A₀ = starStdOperator ... D 1` and
`Ã = starAltOperator ... D kMinus` via `starPseudoBasisEquiv`. -/
theorem mem_domain_starStdOperator_iff_starPseudoBasisEquiv {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    (u : StarEqL2 N) :
    u ∈ (starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1).domain ↔
      starPseudoBasisEquiv hD hDN hkM hΔ u ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain := by
  refine ⟨fun hu ↦ (starPseudoBasisEquiv_mem_alt_of_std hD hDN hkM hΔ ⟨u, hu⟩).1, fun hv ↦ ?_⟩
  let Q := starPseudoCoeffEquiv hD hDN hkM hΔ
  let v' : starDomEq N D kMinus :=
    ⟨starPseudoBasisEquiv hD hDN hkM hΔ u, le_of_eq (starAltOperator_domain _ _ D kMinus) hv⟩
  let d : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ edgeH2DerivTraceL (equilateralLen_pos N i) (starOperatorLift v' i)
  have hd : (∑ j : Fin N, twoPhaseConductivity D kMinus j * d j) = 0 :=
    starOperatorLift_kirchhoff v'
  obtain ⟨hu, _⟩ := liftH2_mem_domain (lt_of_lt_of_le hD hDN.le) (k₂ := 1)
    (A := Q.symm.toContinuousLinearMap)
    (starPseudoCoeffEquiv_symm_unitConstVec hD hDN hkM hΔ) v' (by
      have hsym := starPseudoCoeffEquiv_symm_kirchhoff hD hDN hkM hΔ hd
      change ∑ j : Fin N, twoPhaseConductivity D 1 j * Q.symm d j = 0
      simpa only [twoPhaseConductivity_one, one_mul] using hsym)
  have hu' : (starPseudoBasisEquiv hD hDN hkM hΔ).symm
      (starPseudoBasisEquiv hD hDN hkM hΔ u) ∈ starDomEq N D 1 := by
    rw [starPseudoBasisEquiv_symm_apply]; exact hu
  rw [(starPseudoBasisEquiv hD hDN hkM hΔ).symm_apply_apply] at hu'
  exact (starStdOperator_domain _ _ D 1).symm ▸ hu'

/-- Intertwining identity `Ã (Q_star u) = Q_star (A₀ u)` on `D(A₀)`. -/
theorem starAltOperator_starPseudoBasisEquiv {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)
    (u : (starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1).domain) :
    starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starPseudoBasisEquiv hD hDN hkM hΔ u.1,
          (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ u.1).mp u.2⟩ =
      starPseudoBasisEquiv hD hDN hkM hΔ
        (starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1 u) :=
  (starPseudoBasisEquiv_mem_alt_of_std hD hDN hkM hΔ u).2

private lemma starStdModeBasis_mem_domain_starStdOperator {N D : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ∃ hmem : starStdModeBasis hN n ∈ (starStdEq N D).domain,
      starStdEq N D ⟨starStdModeBasis hN n, hmem⟩ =
        starPseudoEigval N n • starStdModeBasis hN n := by
  have hN0 : 0 < N := by omega
  have halt : ∀ (w : EuclideanSpace ℝ (Fin N)) (g : EdgeL2 1) (lam : ℝ),
      (∃ h : starTensor w g ∈ (starAltEq N D 1).domain,
        starAltEq N D 1 ⟨starTensor w g, h⟩ = lam • starTensor w g) →
      ∃ h : starTensor w g ∈ (starStdEq N D).domain,
        starStdEq N D ⟨starTensor w g, h⟩ = lam • starTensor w g := fun w g lam ⟨h, hE⟩ ↦
    ⟨(starStdOperator_domain _ _ D 1).symm ▸ (starAltOperator_domain _ _ D 1 ▸ h), PiLp.ext fun j ↦
      by rw [starStdOperator_apply_coe_eq, twoPhaseConductivity_one, one_smul]
         simpa [starAltOperator_apply_coe_eq] using congrArg (fun x : StarEqL2 N ↦ x j) hE⟩
  let m := n / N; rcases Nat.eq_zero_or_pos (n % N) with h0 | hpos
  · have hmn : m * N = n := by rw [mul_comm, ← Nat.div_add_mod n N, h0, add_zero]
    rw [show starPseudoEigval N n = starPseudoHalfEigval m by simp [starPseudoEigval_def, h0, m],
      congrArg (starStdModeBasis hN) hmn.symm, starStdModeBasis_inl]
    exact halt _ _ _ (starUnitConstVec_def N ▸
      mem_domain_and_starAltOperator_const_halfSine (N := N) (D := D) 1 (1 / Real.sqrt N) m)
  · let k : Fin (N - 1) := ⟨n % N - 1, by have hlt : n % N < N := Nat.mod_lt n hN0; omega⟩
    have hmn : m * N + (k.val + 1) = n := by
      have hdm : n / N * N + n % N = n := by rw [mul_comm]; exact Nat.div_add_mod n N
      dsimp [m, k]; omega
    rw [show starPseudoEigval N n = starPseudoSineEigval m by
        simp [starPseudoEigval_def, hpos.ne', m],
      congrArg (starStdModeBasis hN) hmn.symm, starStdModeBasis_inr]
    have hp : phaseScaleVec D 1 (starZeroSumBasis N hN0 k) = starZeroSumBasis N hN0 k :=
      PiLp.ext fun j ↦ by simp [phaseScaleVec_apply]
    exact halt _ _ _ (hp ▸ mem_domain_and_starAltOperator_phaseScale_sine (N := N) (D := D) 1
      (sum_starZeroSumBasis hN0 k) m)

/-- Every `starPseudoEigenbasis ... n` lies in `D(Ã)` with eigenvalue `starPseudoEigval N n`. -/
theorem mem_domain_and_starAltOperator_starPseudoEigenbasis {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) (n : ℕ) :
    ∃ hmem : starPseudoEigenbasis hD hDN hkM hΔ n ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
      starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starPseudoEigenbasis hD hDN hkM hΔ n, hmem⟩ =
        starPseudoEigval N n • starPseudoEigenbasis hD hDN hkM hΔ n := by
  obtain ⟨h0, hA0⟩ := starStdModeBasis_mem_domain_starStdOperator (by omega : 2 ≤ N) (D := D) n
  have h1 : starPseudoEigenbasis hD hDN hkM hΔ n ∈ (starAltEq N D kMinus).domain := by
    rw [starPseudoEigenbasis_def]
    exact (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp h0
  exact ⟨h1, (starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨_, h0⟩).trans
    (by rw [hA0, map_smul]; rfl)⟩

end Papers.arxiv_2407_06661
