module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.EnergyFunctional

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Linking Geometry Estimates for the Euler–Lagrange Functional `φ`

This module formalizes the variational linking geometry (Lemmas 3.2, 3.3, and 3.4) of Shen,
Squassina, and Zeng (`arXiv:2402.12006`, Section 3, lines 854–1056) under the standing
assumptions `(H₁)`–`(H₂)` and one of `(H₃)`–`(H₅)`, under standard Lean axioms:

1. **Subquadratic upper bound `\eqref{HHH}`** (`exists_energyFunctional_le_subquad`): there exist
   `q' ∈ (1, 2)` and `C > 0` such that
   `φ(u) ≤ (1/2) ‖Qu‖_X² - (1/2) ‖Pu‖_X² - (1/4) Ψ(u) + C ‖u‖_X^{q'}` for all `u ∈ H^s(ℝ³)`.
2. **Condition `(A₁)` / Lemma 3.2**
   (`bddAbove_energyFunctional_image_specBall`): `φ` is bounded above (and below) on
   `S ∩ {u | ‖u‖_X ≤ ρ}` for every subset `S` and radius `ρ`.
3. **Condition `(A₄)` / Lemma 3.4**
   (`exists_energyFunctional_le_of_posProj_lt`): for every `σ > 0`, `φ` is uniformly bounded above
   on `{u | ‖Qu‖_X < σ}`.
4. **Conditions `(A₂)`–`(A₃)` / Lemma 3.3**:
   - Vanishing of sphere suprema `β₁(k) → 0` (`tendsto_sphere_max_nonlocalFunctional_atTop`) and,
     under `(H₅)`, `β₂(k) → 0` (`tendsto_sphere_max_integral_nonlin_atTop`);
   - Coercive negative divergence `a(ρ) → -∞` on spheres in `Y ⊕ Z₀`
     (`tendsto_sphere_sup_energyFunctional_neg_atTop`);
   - Existence of linking radii `0 < r_k < ρ_k` with `a_k < m_k` and `b_k → +∞`
     (`exists_linking_radii_energyFunctional`).

## Main declarations

* `Papers.arxiv_2402_12006.exists_energyFunctional_le_subquad`: subquadratic upper bound
  `\eqref{HHH}`.
* `Papers.arxiv_2402_12006.bddAbove_energyFunctional_image_specBall`,
  `Papers.arxiv_2402_12006.bddBelow_energyFunctional_image_specBall`: boundedness of `φ` on
  spectral balls (`(A₁)`).
* `Papers.arxiv_2402_12006.exists_energyFunctional_le_of_posProj_lt`: upper bound on
  `{u | ‖Qu‖_X < σ}` (`(A₄)`).
* `Papers.arxiv_2402_12006.tendsto_sphere_max_nonlocalFunctional_atTop`,
  `Papers.arxiv_2402_12006.tendsto_sphere_max_integral_nonlin_atTop`: vanishing of unit-sphere
  suprema `β₁(k) → 0` and `β₂(k) → 0`.
* `Papers.arxiv_2402_12006.forall_energyFunctional_le_on_sphere`,
  `Papers.arxiv_2402_12006.tendsto_sphere_sup_energyFunctional_neg_atTop`: negative sphere decay
  `a(ρ) → -∞` on `Y ⊕ Z₀`.
* `Papers.arxiv_2402_12006.exists_linking_radii_energyFunctional`: linking radii `0 < r_k < ρ_k`
  satisfying `(A₂)` and `(A₃)`.

## Source correspondence

* `LMX24.tex` (`\section{Proofs of the main results}`,
  lines 854–1056):
  * Lemma 3.2 (`\label{linking1}`, lines 857–868): `bddAbove_energyFunctional_image_specBall`.
  * Estimate `\eqref{HHH}` (lines 886–899): `exists_energyFunctional_le_subquad`.
  * Lemma 3.3 (`\label{linking2}`, lines 873–1029):
    `tendsto_sphere_sup_energyFunctional_neg_atTop`,
    `tendsto_sphere_max_nonlocalFunctional_atTop`,
    `tendsto_sphere_max_integral_nonlin_atTop`,
    `exists_linking_radii_energyFunctional`.
  * Lemma 3.4 (`\label{linking3}`, lines 1034–1056):
    `exists_energyFunctional_le_of_posProj_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2402_12006

/-! ### Basic Spectral Norm Helpers -/

section SpectralNormHelpers

private lemma specNorm_negProj_le {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) : specNorm s V (negProj s V u) ≤ specNorm s V u := by
  have hsq := specNorm_sq_eq_specNorm_negProj_add_posProj hV u
  have hle : specNorm s V (negProj s V u) ^ 2 ≤ specNorm s V u ^ 2 := by
    linarith [sq_nonneg (specNorm s V (posProj s V u))]
  by_contra hlt
  push Not at hlt
  nlinarith [specNorm_nonneg s V u, specNorm_nonneg s V (negProj s V u)]

private lemma specNorm_posProj_le {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (u : Hs s) : specNorm s V (posProj s V u) ≤ specNorm s V u := by
  have hsq := specNorm_sq_eq_specNorm_negProj_add_posProj hV u
  have hle : specNorm s V (posProj s V u) ^ 2 ≤ specNorm s V u ^ 2 := by
    linarith [sq_nonneg (specNorm s V (negProj s V u))]
  by_contra hlt
  push Not at hlt
  nlinarith [specNorm_nonneg s V u, specNorm_nonneg s V (posProj s V u)]

private lemma eq_zero_of_specNorm_eq_zero {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    {u : Hs s} (hu : specNorm s V u = 0) : u = 0 := by
  obtain ⟨c₁, _, hc₁_pos, _, h_equiv⟩ := exists_specNorm_equiv hV
  have hle : c₁ * ‖u‖ ≤ 0 := hu ▸ (h_equiv u).1
  have hnorm0 : ‖u‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hc₁_pos) (norm_nonneg u)
  exact norm_eq_zero.mp hnorm0

private lemma specNorm_pos_of_ne_zero {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    {u : Hs s} (hu : u ≠ 0) : 0 < specNorm s V u :=
  lt_of_le_of_ne (specNorm_nonneg s V u) fun h ↦ hu (eq_zero_of_specNorm_eq_zero hV h.symm)

private lemma exists_mem_sphere_of_ne_zero {s : ℝ} {V : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    {S : Submodule ℝ (Hs s)} (hS : ∃ z ∈ S, z ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ z : Hs s, z ∈ S ∧ specNorm s V z = r := by
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hS
  have hnorm_pos : 0 < specNorm s V z₀ := specNorm_pos_of_ne_zero hV hz₀_ne
  refine ⟨(r / specNorm s V z₀) • z₀, S.smul_mem _ hz₀_mem, ?_⟩
  rw [specNorm_smul, abs_of_pos (div_pos hr hnorm_pos), div_mul_cancel₀ _ hnorm_pos.ne']

private lemma nonlocalFunctional_zero' {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) :
    nonlocalFunctional hs₀ hs₁ ht₀ hK 0 = 0 := by
  have h := nonlocalFunctional_smul hs₀ hs₁ ht₀ hK 0 (0 : Hs s)
  simpa only [zero_smul, zero_pow (by decide : 4 ≠ 0), zero_mul] using h

end SpectralNormHelpers

/-! ### Subquadratic Upper Estimate `\eqref{HHH}` and Boundedness on Spectral Balls -/

section SubquadraticAndBoundedness

/-- Subquadratic upper estimate for `energyFunctional`: under `(H₁)`, `(H₂)`, and `(H₃)`–`(H₅)`,
there exist `q' ∈ (1, 2)` and `C > 0` such that
`φ(u) ≤ (1/2) ‖Qu‖_X² - (1/2) ‖Pu‖_X² - (1/4) Ψ(u) + C ‖u‖_X^{q'}` for all `u ∈ H^s(ℝ³)`. -/
theorem exists_energyFunctional_le_subquad {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g) :
    ∃ q' C : ℝ, 1 < q' ∧ q' < 2 ∧ 0 < C ∧ ∀ u : Hs s,
      energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤
        (1 / 2 : ℝ) * specNorm s V (posProj s V u) ^ 2 -
          (1 / 2 : ℝ) * specNorm s V (negProj s V u) ^ 2 -
          (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK u +
          C * specNorm s V u ^ q' := by
  rcases hq with h3 | h4 | h5
  · obtain ⟨C, hC_pos, hC⟩ :=
      exists_abs_nonlinFunctional_le_mul_specNorm hs₀ hs₁ hV (h3.hasSubcritNonlinWeight hs₀ hs₁)
    refine ⟨q, C, h3.1, by linarith [h3.2.1], hC_pos, fun u ↦ ?_⟩
    rw [energyFunctional_def]
    linarith [neg_le_abs (nonlinFunctional (s := s) q g u), hC u]
  · obtain ⟨C, hC_pos, hC⟩ :=
      exists_abs_nonlinFunctional_le_mul_specNorm hs₀ hs₁ hV (h4.hasSubcritNonlinWeight hs₀ hs₁)
    refine ⟨q, C, by linarith [h4.1], h4.2.1, hC_pos, fun u ↦ ?_⟩
    rw [energyFunctional_def]
    linarith [neg_le_abs (nonlinFunctional (s := s) q g u), hC u]
  · refine ⟨3 / 2, 1, by norm_num, by norm_num, zero_lt_one, fun u ↦ ?_⟩
    have hG_nn : 0 ≤ nonlinFunctional (s := s) q g u :=
      nonlinFunctional_nonneg_of_nonneg_ae (by linarith [h5.1])
        (h5.2.2.2.mono fun _ hx ↦ hx.le) u
    have hpow_nn : 0 ≤ (1 : ℝ) * specNorm s V u ^ (3 / 2 : ℝ) :=
      mul_nonneg zero_le_one (Real.rpow_nonneg (specNorm_nonneg s V u) _)
    rw [energyFunctional_def]
    linarith

/-- Boundedness above of `energyFunctional` on any spectral ball intersection
`S ∩ {u | ‖u‖_X ≤ ρ}` (`(A₁)`). -/
theorem bddAbove_energyFunctional_image_specBall {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (S : Set (Hs s)) (ρ : ℝ) :
    BddAbove (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
      {u : Hs s | u ∈ S ∧ specNorm s V u ≤ ρ}) := by
  obtain ⟨q', C, hq'1, _, hC_pos, hbd⟩ :=
    exists_energyFunctional_le_subquad hs₀ hs₁ ht₀ hV hK hq
  set R : ℝ := max ρ 0
  have hR_nn : 0 ≤ R := le_max_right ρ 0
  refine ⟨(1 / 2 : ℝ) * R ^ 2 + C * R ^ q', ?_⟩
  rintro _ ⟨u, ⟨_, huρ⟩, rfl⟩
  have huR : specNorm s V u ≤ R := huρ.trans (le_max_left ρ 0)
  have hQ : specNorm s V (posProj s V u) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (specNorm_nonneg _ _ _) ((specNorm_posProj_le hV u).trans huR) 2
  have hP : 0 ≤ specNorm s V (negProj s V u) ^ 2 := sq_nonneg _
  have hPsi : 0 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u := nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK u
  have hpow : specNorm s V u ^ q' ≤ R ^ q' :=
    Real.rpow_le_rpow (specNorm_nonneg _ _ _) huR (by linarith)
  have hCpow : C * specNorm s V u ^ q' ≤ C * R ^ q' :=
    mul_le_mul_of_nonneg_left hpow hC_pos.le
  linarith [hbd u]

/-- Specialization of `bddAbove_energyFunctional_image_specBall` to a submodule `Y_sub`. -/
theorem bddAbove_energyFunctional_submodule_specBall {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (Y_sub : Submodule ℝ (Hs s)) (ρ : ℝ) :
    BddAbove (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
      {u : Hs s | u ∈ Y_sub ∧ specNorm s V u ≤ ρ}) :=
  bddAbove_energyFunctional_image_specBall hs₀ hs₁ ht₀ hV hK hq (Y_sub : Set (Hs s)) ρ

/-- Boundedness below of `energyFunctional` on any spectral ball intersection
`S ∩ {u | ‖u‖_X ≤ ρ}`. -/
theorem bddBelow_energyFunctional_image_specBall {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (S : Set (Hs s)) (ρ : ℝ) :
    BddBelow (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
      {u : Hs s | u ∈ S ∧ specNorm s V u ≤ ρ}) := by
  have hq_sub := hq.hasSubcritNonlinWeight hs₀ hs₁
  obtain ⟨C_psi, hC_psi_pos, hPsi⟩ := exists_nonlocalFunctional_le_mul_pow hs₀ hs₁ ht₀ hV hK
  obtain ⟨C_g, hC_g_pos, hG⟩ := exists_abs_nonlinFunctional_le_mul_specNorm hs₀ hs₁ hV hq_sub
  set R : ℝ := max ρ 0
  refine ⟨-(1 / 2 : ℝ) * R ^ 2 - (1 / 4 : ℝ) * (C_psi * R ^ 4) - C_g * R ^ q, ?_⟩
  rintro _ ⟨u, ⟨_, huρ⟩, rfl⟩
  have huR : specNorm s V u ≤ R := huρ.trans (le_max_left ρ 0)
  have hQ : 0 ≤ specNorm s V (posProj s V u) ^ 2 := sq_nonneg _
  have hP : specNorm s V (negProj s V u) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (specNorm_nonneg _ _ _) ((specNorm_negProj_le hV u).trans huR) 2
  have hPsi_u : nonlocalFunctional hs₀ hs₁ ht₀ hK u ≤ C_psi * R ^ 4 :=
    (hPsi u).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (specNorm_nonneg _ _ _) huR 4) hC_psi_pos.le)
  have hG_u : nonlinFunctional (s := s) q g u ≤ C_g * R ^ q :=
    (le_abs_self _).trans ((hG u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (specNorm_nonneg _ _ _) huR (by linarith [hq_sub.1])) hC_g_pos.le))
  rw [energyFunctional_def]
  linarith

end SubquadraticAndBoundedness

/-! ### Upper Bound on Cylinders `{u | ‖Qu‖_X < σ}` (`(A₄)`) -/

section CylinderUpperBound

private lemma neg_half_sq_add_mul_rpow_le {q' C' : ℝ} (hq'1 : 0 ≤ q') (hq'2 : q' < 2)
    (hC' : 0 < C') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 ≤ x → -(1 / 2 : ℝ) * x ^ 2 + C' * x ^ q' ≤ B := by
  have h2q : 0 < 2 - q' := by linarith
  set R : ℝ := max 1 ((2 * C') ^ (1 / (2 - q')))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  refine ⟨C' * R ^ q', by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x R with hxR | hRx
  · have hpow : x ^ q' ≤ R ^ q' := Real.rpow_le_rpow hx hxR hq'1
    have hx2 : 0 ≤ (1 / 2 : ℝ) * x ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hpow hC'.le]
  · have hx_pos : 0 < x := by linarith
    have hx_gt : (2 * C') ^ (1 / (2 - q')) ≤ x := (le_max_right 1 _).trans hRx.le
    have hpow : 2 * C' ≤ x ^ (2 - q') := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hx_gt h2q.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2q.ne', Real.rpow_one] at h1
      exact h1
    have hmul : 2 * C' * x ^ q' ≤ x ^ 2 := by
      calc 2 * C' * x ^ q' ≤ x ^ (2 - q') * x ^ q' :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx _)
        _ = x ^ (2 : ℝ) := by rw [← Real.rpow_add hx_pos]; ring_nf
        _ = x ^ 2 := Real.rpow_two x
    linarith [show 0 ≤ C' * R ^ q' by positivity]

/-- Condition `(A₄)`: for every `σ > 0`, `energyFunctional` is uniformly bounded above on
`{u : Hs s | specNorm s V (posProj s V u) < σ}`. -/
theorem exists_energyFunctional_le_of_posProj_lt {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧ ∀ u : Hs s,
      specNorm s V (posProj s V u) < σ → energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤ C_σ := by
  obtain ⟨q', C, hq'1, hq'2, hC_pos, hsub⟩ :=
    exists_energyFunctional_le_subquad hs₀ hs₁ ht₀ hV hK hq
  set C' : ℝ := C * (2 : ℝ) ^ q'
  have hC'_pos : 0 < C' := by positivity
  obtain ⟨B, hB_nn, hB⟩ := neg_half_sq_add_mul_rpow_le (by linarith) hq'2 hC'_pos
  refine ⟨(1 / 2 : ℝ) * σ ^ 2 + C' * σ ^ q' + B, by positivity, fun u huσ ↦ ?_⟩
  set a : ℝ := specNorm s V (negProj s V u)
  set b : ℝ := specNorm s V (posProj s V u)
  have ha_nn : 0 ≤ a := specNorm_nonneg _ _ _
  have hb_nn : 0 ≤ b := specNorm_nonneg _ _ _
  have hsum_sq : specNorm s V u ^ 2 = a ^ 2 + b ^ 2 :=
    specNorm_sq_eq_specNorm_negProj_add_posProj hV u
  have hu_le_max : specNorm s V u ≤ 2 * max a b := by
    have hsq : specNorm s V u ^ 2 ≤ (2 * max a b) ^ 2 := by
      calc specNorm s V u ^ 2 = a ^ 2 + b ^ 2 := hsum_sq
        _ ≤ (max a b) ^ 2 + (max a b) ^ 2 := add_le_add
            (pow_le_pow_left₀ ha_nn (le_max_left a b) 2)
            (pow_le_pow_left₀ hb_nn (le_max_right a b) 2)
        _ ≤ (2 * max a b) ^ 2 := by nlinarith [le_max_left a b, ha_nn]
    by_contra hlt
    push Not at hlt
    nlinarith [specNorm_nonneg s V u, le_max_left a b, ha_nn]
  have hmax_rpow : (max a b) ^ q' ≤ a ^ q' + b ^ q' := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha_nn _)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb_nn _)
  have hC_rpow : C * specNorm s V u ^ q' ≤ C' * a ^ q' + C' * b ^ q' := by
    calc C * specNorm s V u ^ q' ≤ C * (2 * max a b) ^ q' :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (specNorm_nonneg _ _ _) hu_le_max (by linarith)) hC_pos.le
      _ = C' * (max a b) ^ q' := by
          rw [Real.mul_rpow (by norm_num) (le_trans ha_nn (le_max_left a b))]; ring
      _ ≤ C' * (a ^ q' + b ^ q') := mul_le_mul_of_nonneg_left hmax_rpow hC'_pos.le
      _ = C' * a ^ q' + C' * b ^ q' := by ring
  have hPsi_nn : 0 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u :=
    nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK u
  have hQ_bd : (1 / 2 : ℝ) * b ^ 2 + C' * b ^ q' ≤ (1 / 2 : ℝ) * σ ^ 2 + C' * σ ^ q' := by
    have hb2 : b ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hb_nn huσ.le 2
    have hbq : b ^ q' ≤ σ ^ q' := Real.rpow_le_rpow hb_nn huσ.le (by linarith)
    linarith [mul_le_mul_of_nonneg_left hbq hC'_pos.le]
  have hP_bd : -(1 / 2 : ℝ) * a ^ 2 + C' * a ^ q' ≤ B := hB a ha_nn
  linarith [hsub u]

end CylinderUpperBound

/-! ### Vanishing of Sphere Suprema `β₁(k) → 0` and `β₂(k) → 0` -/

section SphereSupremaVanishing

private lemma bddAbove_nonlocalFunctional_unitSphere {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (Z : Submodule ℝ (Hs s)) :
    BddAbove (nonlocalFunctional hs₀ hs₁ ht₀ hK '' {z : Hs s | z ∈ Z ∧ specNorm s V z = 1}) := by
  obtain ⟨C, _, hC⟩ := exists_nonlocalFunctional_le_mul_pow hs₀ hs₁ ht₀ hV hK
  refine ⟨C, ?_⟩
  rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
  simpa [hz] using hC z

/-- Strict positivity `β₁(k) > 0` of the unit-sphere supremum of `Ψ` on any nontrivial
submodule `Z`. -/
theorem pos_sphere_max_nonlocalFunctional {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (Z : Submodule ℝ (Hs s)) (hZ : ∃ z ∈ Z, z ≠ 0) :
    0 < sSup (nonlocalFunctional hs₀ hs₁ ht₀ hK ''
      {z : Hs s | z ∈ Z ∧ specNorm s V z = 1}) := by
  obtain ⟨z, hz_mem, hz_norm⟩ := exists_mem_sphere_of_ne_zero hV hZ zero_lt_one
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, specNorm_zero] at hz_norm; exact zero_ne_one hz_norm
  have hpsi_pos : 0 < nonlocalFunctional hs₀ hs₁ ht₀ hK z :=
    lt_of_le_of_ne (nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK z) fun h ↦
      hz_ne (eq_zero_of_nonlocalFunctional_eq_zero hs₀ hs₁ ht₀ hK h.symm)
  exact hpsi_pos.trans_le (le_csSup (bddAbove_nonlocalFunctional_unitSphere hs₀ hs₁ ht₀ hV hK Z)
    ⟨z, ⟨hz_mem, hz_norm⟩, rfl⟩)

/-- Along a nested sequence `Z_seq` of positive spectral subspaces whose unit spheres weakly
converge to `0`, `β₁(k) = sup_{z ∈ Z_k, ‖z‖_X = 1} Ψ(z) → 0` as `k → ∞`. -/
theorem tendsto_sphere_max_nonlocalFunctional_atTop {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (Z_seq : ℕ → Submodule ℝ (Hs s))
    (hZ_mono : ∀ k : ℕ, Z_seq (k + 1) ≤ Z_seq k)
    (hZ_ne : ∀ k : ℕ, ∃ z ∈ Z_seq k, z ≠ 0)
    (hZ_weak : ∀ u : ℕ → Hs s, (∀ k : ℕ, u k ∈ Z_seq k) →
      (∀ k : ℕ, specNorm s V (u k) = 1) →
      Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u k)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ sSup (nonlocalFunctional hs₀ hs₁ ht₀ hK ''
      {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1})) atTop (𝓝 0) := by
  let β₁ : ℕ → ℝ := fun k ↦ sSup (nonlocalFunctional hs₀ hs₁ ht₀ hK ''
    {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1})
  have hβ₁_pos : ∀ k : ℕ, 0 < β₁ k := fun k ↦
    pos_sphere_max_nonlocalFunctional hs₀ hs₁ ht₀ hV hK (Z_seq k) (hZ_ne k)
  have hne_sphere : ∀ k : ℕ,
      (nonlocalFunctional hs₀ hs₁ ht₀ hK ''
        {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1}).Nonempty := fun k ↦ by
    obtain ⟨z, hz_mem, hz_norm⟩ := exists_mem_sphere_of_ne_zero hV (hZ_ne k) zero_lt_one
    exact ⟨_, z, ⟨hz_mem, hz_norm⟩, rfl⟩
  have hanti : Antitone β₁ := antitone_nat_of_succ_le fun k ↦ by
    refine csSup_le_csSup (bddAbove_nonlocalFunctional_unitSphere hs₀ hs₁ ht₀ hV hK (Z_seq k))
      (hne_sphere (k + 1)) ?_
    rintro _ ⟨z, ⟨hz_mem, hz_norm⟩, rfl⟩
    exact ⟨z, ⟨hZ_mono k hz_mem, hz_norm⟩, rfl⟩
  have hbdd_below : BddBelow (Set.range β₁) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hβ₁_pos k).le⟩
  have htend_inf : Tendsto β₁ atTop (𝓝 (⨅ k, β₁ k)) := tendsto_atTop_ciInf hanti hbdd_below
  have hinf_nn : 0 ≤ ⨅ k, β₁ k := le_ciInf fun k ↦ (hβ₁_pos k).le
  have hseq : ∀ k : ℕ, ∃ u ∈ Z_seq k, specNorm s V u = 1 ∧
      β₁ k / 2 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u := fun k ↦ by
    obtain ⟨y, ⟨u, ⟨hu_mem, hu_norm⟩, rfl⟩, hy_lt⟩ :=
      exists_lt_of_lt_csSup (hne_sphere k) (half_lt_self (hβ₁_pos k))
    exact ⟨u, hu_mem, hu_norm, hy_lt.le⟩
  choose u hu_mem hu_norm hu_ge using hseq
  have hw : Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) 0)) := by
    rw [map_zero]
    exact hZ_weak u hu_mem hu_norm
  have hpsi_tend : Tendsto (fun k ↦ nonlocalFunctional hs₀ hs₁ ht₀ hK (u k)) atTop (𝓝 0) := by
    simpa only [nonlocalFunctional_zero' hs₀ hs₁ ht₀ hK] using
      tendsto_nonlocalFunctional_of_weak hs₀ hs₁ ht₀ hK hw
  have hhalf_le : (⨅ k, β₁ k) / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' (htend_inf.div_const 2) hpsi_tend hu_ge
  have hinf_eq : ⨅ k, β₁ k = 0 := le_antisymm (by linarith) hinf_nn
  rwa [hinf_eq] at htend_inf

private lemma bddAbove_integral_nonlin_unitSphere {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hq5 : HasSuperquadraticPosNonlinearity s q g) (Z : Submodule ℝ (Hs s)) :
    BddAbove ((fun u : Hs s ↦ ∫ x : R3, g x * |u.toLp x| ^ q) ''
      {z : Hs s | z ∈ Z ∧ specNorm s V z = 1}) := by
  obtain ⟨C, _, hC⟩ :=
    exists_abs_nonlinFunctional_le_mul_specNorm hs₀ hs₁ hV hq5.hasSubcritNonlinWeight
  have hq_pos : 0 < q := by linarith [hq5.1]
  refine ⟨q * C, ?_⟩
  rintro _ ⟨z, ⟨_, hz⟩, rfl⟩
  have heq : ∫ x : R3, g x * |z.toLp x| ^ q = q * nonlinFunctional (s := s) q g z := by
    rw [nonlinFunctional_def, ← mul_assoc, mul_one_div_cancel hq_pos.ne', one_mul]
  dsimp only
  rw [heq]
  have hcz : nonlinFunctional (s := s) q g z ≤ C := by
    simpa [hz] using (le_abs_self _).trans (hC z)
  exact mul_le_mul_of_nonneg_left hcz hq_pos.le

/-- Strict positivity `β₂(k) > 0` under `(H₅)` on any nontrivial submodule `Z`. -/
theorem pos_sphere_max_integral_nonlin {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hq5 : HasSuperquadraticPosNonlinearity s q g)
    (Z : Submodule ℝ (Hs s)) (hZ : ∃ z ∈ Z, z ≠ 0) :
    0 < sSup ((fun u : Hs s ↦ ∫ x : R3, g x * |u.toLp x| ^ q) ''
      {z : Hs s | z ∈ Z ∧ specNorm s V z = 1}) := by
  obtain ⟨z, hz_mem, hz_norm⟩ := exists_mem_sphere_of_ne_zero hV hZ zero_lt_one
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, specNorm_zero] at hz_norm; exact zero_ne_one hz_norm
  have hq_pos : 0 < q := by linarith [hq5.1]
  have hint := integrable_nonlinFunctional hs₀ hs₁ hq5.hasSubcritNonlinWeight z
  have hnn_ae : 0 ≤ᵐ[volume] fun x : R3 ↦ g x * |z.toLp x| ^ q :=
    hq5.2.2.2.mono fun _ hx ↦ mul_nonneg hx.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_pos : 0 < ∫ x : R3, g x * |z.toLp x| ^ q := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn_ae) fun hzero ↦ hz_ne ?_
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn_ae hint).mp hzero.symm
    have hlp_ae0 : (z.toLp : R3 → ℝ) =ᵐ[volume] (0 : Lp ℝ 2 (volume : Measure R3)) := by
      filter_upwards [hae0, hq5.2.2.2, Lp.coeFn_zero ℝ 2 (volume : Measure R3)] with x hx hg hx0
      simp only [Pi.zero_apply] at hx hx0
      have hrpow0 : |z.toLp x| ^ q = 0 := (mul_eq_zero.mp hx).resolve_left hg.ne'
      have habs0 : |z.toLp x| = 0 :=
        (Real.rpow_eq_zero (abs_nonneg _) hq_pos.ne').mp hrpow0
      rw [abs_eq_zero.mp habs0, hx0]
    exact PaperLib.RealFracSobolev.toLp_injective (Lp.ext hlp_ae0)
  exact hint_pos.trans_le (le_csSup (bddAbove_integral_nonlin_unitSphere hs₀ hs₁ hV hq5 Z)
    ⟨z, ⟨hz_mem, hz_norm⟩, rfl⟩)

/-- Under `(H₅)`, along a nested sequence `Z_seq` of positive spectral subspaces whose unit spheres
weakly converge to `0`, `β₂(k) = sup_{z ∈ Z_k, ‖z‖_X = 1} ∫ g(x) |z|^q dx → 0`. -/
theorem tendsto_sphere_max_integral_nonlin_atTop {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {V g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hq5 : HasSuperquadraticPosNonlinearity s q g)
    (Z_seq : ℕ → Submodule ℝ (Hs s))
    (hZ_mono : ∀ k : ℕ, Z_seq (k + 1) ≤ Z_seq k)
    (hZ_ne : ∀ k : ℕ, ∃ z ∈ Z_seq k, z ≠ 0)
    (hZ_weak : ∀ u : ℕ → Hs s, (∀ k : ℕ, u k ∈ Z_seq k) →
      (∀ k : ℕ, specNorm s V (u k) = 1) →
      Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u k)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ sSup ((fun u : Hs s ↦ ∫ x : R3, g x * |u.toLp x| ^ q) ''
      {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1})) atTop (𝓝 0) := by
  let I_g : Hs s → ℝ := fun u ↦ ∫ x : R3, g x * |u.toLp x| ^ q
  let β₂ : ℕ → ℝ := fun k ↦ sSup (I_g '' {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1})
  have hβ₂_pos : ∀ k : ℕ, 0 < β₂ k := fun k ↦
    pos_sphere_max_integral_nonlin hs₀ hs₁ hV hq5 (Z_seq k) (hZ_ne k)
  have hne_sphere : ∀ k : ℕ,
      (I_g '' {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1}).Nonempty := fun k ↦ by
    obtain ⟨z, hz_mem, hz_norm⟩ := exists_mem_sphere_of_ne_zero hV (hZ_ne k) zero_lt_one
    exact ⟨_, z, ⟨hz_mem, hz_norm⟩, rfl⟩
  have hanti : Antitone β₂ := antitone_nat_of_succ_le fun k ↦ by
    refine csSup_le_csSup (bddAbove_integral_nonlin_unitSphere hs₀ hs₁ hV hq5 (Z_seq k))
      (hne_sphere (k + 1)) ?_
    rintro _ ⟨z, ⟨hz_mem, hz_norm⟩, rfl⟩
    exact ⟨z, ⟨hZ_mono k hz_mem, hz_norm⟩, rfl⟩
  have hbdd_below : BddBelow (Set.range β₂) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hβ₂_pos k).le⟩
  have htend_inf : Tendsto β₂ atTop (𝓝 (⨅ k, β₂ k)) := tendsto_atTop_ciInf hanti hbdd_below
  have hinf_nn : 0 ≤ ⨅ k, β₂ k := le_ciInf fun k ↦ (hβ₂_pos k).le
  have hseq : ∀ k : ℕ, ∃ u ∈ Z_seq k, specNorm s V u = 1 ∧ β₂ k / 2 ≤ I_g u := fun k ↦ by
    obtain ⟨y, ⟨u, ⟨hu_mem, hu_norm⟩, rfl⟩, hy_lt⟩ :=
      exists_lt_of_lt_csSup (hne_sphere k) (half_lt_self (hβ₂_pos k))
    exact ⟨u, hu_mem, hu_norm, hy_lt.le⟩
  choose u hu_mem hu_norm hu_ge using hseq
  have hw : Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) 0)) := by
    rw [map_zero]
    exact hZ_weak u hu_mem hu_norm
  have hq_pos : 0 < q := by linarith [hq5.1]
  have hG_tend : Tendsto (fun k ↦ nonlinFunctional (s := s) q g (u k)) atTop (𝓝 0) := by
    simpa only [nonlinFunctional_zero hq_pos g] using
      tendsto_nonlinFunctional_of_weak hs₀ hs₁ hq5.hasSubcritNonlinWeight hw
  have hI_tend : Tendsto (fun k ↦ I_g (u k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ I_g (u k)) = fun k ↦ q * nonlinFunctional (s := s) q g (u k) := by
      ext k
      simp only [I_g, nonlinFunctional_def, ← mul_assoc, mul_one_div_cancel hq_pos.ne', one_mul]
    rw [heq]
    simpa only [mul_zero] using hG_tend.const_mul q
  have hhalf_le : (⨅ k, β₂ k) / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' (htend_inf.div_const 2) hI_tend hu_ge
  have hinf_eq : ⨅ k, β₂ k = 0 := le_antisymm (by linarith) hinf_nn
  rwa [hinf_eq] at htend_inf

end SphereSupremaVanishing

/-! ### Negative Sphere Decay `a(ρ) → -∞` and Linking Radii `(A₂)`–`(A₃)` -/

section LinkingRadii

private lemma sin_arctan_half_eq : Real.sin (Real.arctan (1 / 2 : ℝ)) = 1 / Real.sqrt 5 := by
  rw [Real.sin_arctan]
  have h54 : (1 : ℝ) + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by norm_num
  rw [h54, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp

private lemma exists_sphere_upper_bound_fun {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (Z₀ : Submodule ℝ (Hs s)) [FiniteDimensional ℝ Z₀]
    (hZ₀ : Z₀ ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)) :
    ∃ f : ℝ → ℝ, Tendsto f atTop atBot ∧
      ∀ ρ : ℝ, 0 < ρ →
        ∀ u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ Z₀,
          specNorm s V u = ρ → energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤ f ρ := by
  obtain ⟨q', C_G, hq'1, hq'2, hC_G_pos, hsub⟩ :=
    exists_energyFunctional_le_subquad hs₀ hs₁ ht₀ hV hK hq
  obtain ⟨C_α, hC_α_pos, hPsi_lb⟩ :=
    exists_pos_lower_bound_nonlocalFunctional hs₀ hs₁ ht₀ hV hK (α := 1 / 2)
      (by norm_num) (by norm_num) Z₀ hZ₀
  let f₁ : ℝ → ℝ := fun ρ ↦ -(3 / 10 : ℝ) * ρ ^ 2 + C_G * ρ ^ q'
  let f₂ : ℝ → ℝ := fun ρ ↦ (1 / 2 : ℝ) * ρ ^ 2 - (C_α / 4 : ℝ) * ρ ^ 4 + C_G * ρ ^ q'
  refine ⟨fun ρ ↦ max (f₁ ρ) (f₂ ρ), ?_, fun ρ hρ u hu hnorm ↦ ?_⟩
  · have hf₁ : Tendsto f₁ atTop atBot := by
      have hsq : Tendsto (fun ρ : ℝ ↦ ρ ^ (2 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      have hq_neg : Tendsto (fun ρ : ℝ ↦ -(3 / 10 : ℝ) + C_G * ρ ^ (q' - 2))
          atTop (𝓝 (-(3 / 10 : ℝ))) := by
        have h0 : Tendsto (fun ρ : ℝ ↦ C_G * ρ ^ (-(2 - q'))) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith)).const_mul C_G
        simpa only [neg_sub, add_zero] using h0.const_add (-(3 / 10 : ℝ))
      have hprod := hsq.atTop_mul_neg (by norm_num : -(3 / 10 : ℝ) < 0) hq_neg
      refine hprod.congr' (eventually_atTop.mpr ⟨1, fun ρ hρ1 ↦ ?_⟩)
      have hρ_pos : 0 < ρ := by linarith
      dsimp only [f₁]
      rw [mul_add, mul_neg, ← Real.rpow_two ρ, ← mul_assoc, mul_comm (ρ ^ (2 : ℝ)) C_G, mul_assoc,
        ← Real.rpow_add hρ_pos]
      ring_nf
    have hf₂ : Tendsto f₂ atTop atBot := by
      have h4 : Tendsto (fun ρ : ℝ ↦ ρ ^ (4 : ℝ)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      have h_neg : Tendsto (fun ρ : ℝ ↦
          (1 / 2 : ℝ) * ρ ^ (-2 : ℝ) - C_α / 4 + C_G * ρ ^ (q' - 4))
          atTop (𝓝 (-(C_α / 4))) := by
        have h2 : Tendsto (fun ρ : ℝ ↦ (1 / 2 : ℝ) * ρ ^ (-(2 : ℝ))) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul _
        have hq4 : Tendsto (fun ρ : ℝ ↦ C_G * ρ ^ (-(4 - q'))) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith)).const_mul C_G
        simpa only [neg_sub, zero_sub, add_zero] using (h2.sub_const (C_α / 4)).add hq4
      have hprod := h4.atTop_mul_neg (by linarith : -(C_α / 4) < 0) h_neg
      refine hprod.congr' (eventually_atTop.mpr ⟨1, fun ρ hρ1 ↦ ?_⟩)
      have hρ_pos : 0 < ρ := by linarith
      dsimp only [f₂]
      rw [mul_add, mul_sub, mul_left_comm (ρ ^ (4 : ℝ)) (1 / 2 : ℝ),
        ← Real.rpow_add hρ_pos, show (4 : ℝ) + (-2 : ℝ) = 2 by norm_num, Real.rpow_two,
        mul_left_comm (ρ ^ (4 : ℝ)) C_G, ← Real.rpow_add hρ_pos,
        show (4 : ℝ) + (q' - 4) = q' by ring]
      have h4_eq : ρ ^ (4 : ℝ) = ρ ^ (4 : ℕ) := Real.rpow_natCast ρ 4
      rw [h4_eq]
      ring
    rw [tendsto_atTop_atBot] at hf₁ hf₂ ⊢
    intro B
    obtain ⟨R₁, hR₁⟩ := hf₁ B
    obtain ⟨R₂, hR₂⟩ := hf₂ B
    exact ⟨max R₁ R₂, fun ρ hρ ↦ max_le (hR₁ ρ ((le_max_left R₁ R₂).trans hρ))
      (hR₂ ρ ((le_max_right R₁ R₂).trans hρ))⟩
  · have hsum_sq : ρ ^ 2 = specNorm s V (negProj s V u) ^ 2 +
        specNorm s V (posProj s V u) ^ 2 := by
      rw [← hnorm, specNorm_sq_eq_specNorm_negProj_add_posProj hV u]
    rcases lt_or_ge (specNorm s V (posProj s V u))
        ((1 / 2 : ℝ) * specNorm s V (negProj s V u)) with hlt | hge
    · have hQ_sq : specNorm s V (posProj s V u) ^ 2 ≤
          (1 / 4 : ℝ) * specNorm s V (negProj s V u) ^ 2 := by
        nlinarith [specNorm_nonneg s V (posProj s V u), specNorm_nonneg s V (negProj s V u)]
      have hPsi_nn : 0 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u :=
        nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK u
      have hle_f₁ : energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤ f₁ ρ := by
        dsimp only [f₁]
        have hu_sub := hsub u
        rw [hnorm] at hu_sub
        linarith
      exact hle_f₁.trans (le_max_left _ _)
    · let v : Hs s := ρ⁻¹ • u
      have hv_mem : v ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ Z₀ :=
        Submodule.smul_mem _ _ hu
      have hv_norm : specNorm s V v = 1 := by
        dsimp only [v]
        rw [specNorm_smul, abs_of_pos (inv_pos.mpr hρ), hnorm, inv_mul_cancel₀ hρ.ne']
      have hQv_ge : Real.sin (Real.arctan (1 / 2)) ≤ specNorm s V (posProj s V v) := by
        have hP_sq : specNorm s V (negProj s V u) ^ 2 ≤
            4 * specNorm s V (posProj s V u) ^ 2 := by
          nlinarith [specNorm_nonneg s V (negProj s V u), specNorm_nonneg s V (posProj s V u)]
        have h5Q : ρ ^ 2 ≤ 5 * specNorm s V (posProj s V u) ^ 2 := by linarith
        have hQv_eq : specNorm s V (posProj s V v) =
            ρ⁻¹ * specNorm s V (posProj s V u) := by
          dsimp only [v]
          rw [map_smul, specNorm_smul, abs_of_pos (inv_pos.mpr hρ)]
        have hsq_ge : (1 / 5 : ℝ) ≤ specNorm s V (posProj s V v) ^ 2 := by
          have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
          have h5_eq : (1 / 5 : ℝ) * ρ ^ 2 ≤ specNorm s V (posProj s V u) ^ 2 := by linarith
          rw [hQv_eq, mul_pow, inv_pow]
          calc (1 / 5 : ℝ) = (ρ ^ 2)⁻¹ * ((1 / 5 : ℝ) * ρ ^ 2) := by field_simp [hρ2.ne']
            _ ≤ (ρ ^ 2)⁻¹ * specNorm s V (posProj s V u) ^ 2 :=
                mul_le_mul_of_nonneg_left h5_eq (inv_nonneg.mpr hρ2.le)
        rw [sin_arctan_half_eq]
        have hsqrt5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        have hsq1 : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        by_contra hlt
        push Not at hlt
        nlinarith [specNorm_nonneg s V (posProj s V v), div_nonneg zero_le_one hsqrt5.le]
      have hPsi_v : C_α ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK v :=
        hPsi_lb v hv_mem hv_norm hQv_ge
      have hPsi_u : C_α * ρ ^ 4 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
        have hu_eq : u = ρ • v := by simp only [v, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
        conv_rhs => rw [hu_eq, nonlocalFunctional_smul]
        nlinarith [pow_pos hρ 4]
      have hQ_le : specNorm s V (posProj s V u) ^ 2 ≤ ρ ^ 2 := by
        rw [← hnorm]
        exact pow_le_pow_left₀ (specNorm_nonneg _ _ _) (specNorm_posProj_le hV u) 2
      have hP_nn : 0 ≤ specNorm s V (negProj s V u) ^ 2 := sq_nonneg _
      have hle_f₂ : energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤ f₂ ρ := by
        dsimp only [f₂]
        have hu_sub := hsub u
        rw [hnorm] at hu_sub
        linarith
      exact hle_f₂.trans (le_max_right _ _)

/-- Pointwise negative sphere decay on `Y ⊕ Z₀` (`Z₀ ≤ Z` finite-dimensional): for every `B`,
there exists `R > 0` such that `φ(u) ≤ B` for all `u ∈ Y ⊕ Z₀` with `‖u‖_X = ρ ≥ R`. -/
theorem forall_energyFunctional_le_on_sphere {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (Z₀ : Submodule ℝ (Hs s)) [FiniteDimensional ℝ Z₀]
    (hZ₀ : Z₀ ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, R ≤ ρ →
      ∀ u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ Z₀,
        specNorm s V u = ρ → energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤ B := by
  obtain ⟨f, hf_bot, hf_le⟩ := exists_sphere_upper_bound_fun hs₀ hs₁ ht₀ hV hK hq Z₀ hZ₀
  obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atBot.mp hf_bot B
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ρ hρ u hu hnorm ↦ ?_⟩
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hρ)
  exact (hf_le ρ hρ_pos u hu hnorm).trans (hR₀ ρ ((le_max_left R₀ 1).trans hρ))

/-- Negative sphere supremum divergence `a(ρ) = sup_{u ∈ Y ⊕ Z₀, ‖u‖_X = ρ} φ(u) → -∞`
as `ρ → +∞`, assuming `Y ⊕ Z₀ ≠ ⊥`. -/
theorem tendsto_sphere_sup_energyFunctional_neg_atTop {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (Z₀ : Submodule ℝ (Hs s)) [FiniteDimensional ℝ Z₀]
    (hZ₀ : Z₀ ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))
    (hY₀ : ∃ w ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ Z₀, w ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ sSup (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
      {u : Hs s | u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ Z₀ ∧
        specNorm s V u = ρ})) atTop atBot := by
  rw [tendsto_atTop_atBot]
  intro B
  obtain ⟨R, hR_pos, hR⟩ := forall_energyFunctional_le_on_sphere hs₀ hs₁ ht₀ hV hK hq Z₀ hZ₀ B
  refine ⟨R, fun ρ hρ ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_norm⟩ := exists_mem_sphere_of_ne_zero hV hY₀ (hR_pos.trans_le hρ)
  refine csSup_le ⟨_, w, ⟨hw_mem, hw_norm⟩, rfl⟩ ?_
  rintro _ ⟨u, ⟨hu_mem, hu_norm⟩, rfl⟩
  exact hR ρ hρ u hu_mem hu_norm

private lemma energyFunctional_eq_on_posRange {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (q : ℝ) (g : R3 → ℝ)
    {z : Hs s} (hz : z ∈ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s)) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g z =
      (1 / 2 : ℝ) * specNorm s V z ^ 2 - (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK z -
        nonlinFunctional (s := s) q g z := by
  obtain ⟨w, hw⟩ := hz
  have hQz : posProj s V z = z := by rw [← hw]; exact posProj_posProj hV w
  have hPz : negProj s V z = 0 := by rw [← hw]; exact negProj_posProj hV w
  rw [energyFunctional_def, hQz, hPz, specNorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    sub_zero]

private lemma exists_linking_inner_radii {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    (hq : HasNonlinearityAssumption s q g) (Z_seq : ℕ → Submodule ℝ (Hs s))
    (hZ_mono : ∀ k : ℕ, Z_seq (k + 1) ≤ Z_seq k)
    (hZ_sub : ∀ k : ℕ, Z_seq k ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))
    (hZ_ne : ∀ k : ℕ, ∃ z ∈ Z_seq k, z ≠ 0)
    (hZ_weak : ∀ u : ℕ → Hs s, (∀ k : ℕ, u k ∈ Z_seq k) →
      (∀ k : ℕ, specNorm s V (u k) = 1) →
      Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u k)) atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ k : ℕ, 0 < r k) ∧
      Tendsto (fun k : ℕ ↦ sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
        {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = r k})) atTop atTop := by
  let β₁ : ℕ → ℝ := fun k ↦ sSup (nonlocalFunctional hs₀ hs₁ ht₀ hK ''
    {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1})
  have hβ₁_pos : ∀ k : ℕ, 0 < β₁ k := fun k ↦
    pos_sphere_max_nonlocalFunctional hs₀ hs₁ ht₀ hV hK (Z_seq k) (hZ_ne k)
  have hβ₁_tend : Tendsto β₁ atTop (𝓝 0) :=
    tendsto_sphere_max_nonlocalFunctional_atTop hs₀ hs₁ ht₀ hV hK Z_seq hZ_mono hZ_ne hZ_weak
  have hpsi_le : ∀ (k : ℕ) {r : ℝ} (hr : 0 < r) {z : Hs s}, z ∈ Z_seq k →
      specNorm s V z = r → nonlocalFunctional hs₀ hs₁ ht₀ hK z ≤ β₁ k * r ^ 4 := by
    intro k r hr z hz_mem hz_norm
    let w : Hs s := r⁻¹ • z
    have hw_mem : w ∈ Z_seq k := (Z_seq k).smul_mem _ hz_mem
    have hw_norm : specNorm s V w = 1 := by
      dsimp only [w]
      rw [specNorm_smul, abs_of_pos (inv_pos.mpr hr), hz_norm, inv_mul_cancel₀ hr.ne']
    have hw_le : nonlocalFunctional hs₀ hs₁ ht₀ hK w ≤ β₁ k :=
      le_csSup (bddAbove_nonlocalFunctional_unitSphere hs₀ hs₁ ht₀ hV hK (Z_seq k))
        ⟨w, ⟨hw_mem, hw_norm⟩, rfl⟩
    have hz_eq : z = r • w := by simp only [w, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    conv_lhs => rw [hz_eq, nonlocalFunctional_smul]
    calc r ^ 4 * nonlocalFunctional hs₀ hs₁ ht₀ hK w
        ≤ r ^ 4 * β₁ k := mul_le_mul_of_nonneg_left hw_le (pow_nonneg hr.le 4)
      _ = β₁ k * r ^ 4 := mul_comm _ _
  have hcases : (HasSublinearNonlinearity s q g ∨ HasSubquadraticNegNonlinearity s q g) ∨
      HasSuperquadraticPosNonlinearity s q g := by
    rcases hq with h3 | h4 | h5
    · exact Or.inl (Or.inl h3)
    · exact Or.inl (Or.inr h4)
    · exact Or.inr h5
  rcases hcases with h34 | h5
  · have hq1 : 1 < q := by
      rcases h34 with h3 | h4
      · exact h3.1
      · linarith [h4.1]
    have hq2 : q < 2 := by
      rcases h34 with h3 | h4
      · linarith [h3.2.1]
      · exact h4.2.1
    have hq_sub : HasSubcritNonlinWeight s q g := hq.hasSubcritNonlinWeight hs₀ hs₁
    obtain ⟨C_G, hC_G_pos, hG⟩ := exists_abs_nonlinFunctional_le_mul_specNorm hs₀ hs₁ hV hq_sub
    let r : ℕ → ℝ := fun k ↦ (β₁ k) ^ (-(1 / 2 : ℝ))
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ Real.rpow_pos_of_pos (hβ₁_pos k) _
    have hr_sq : ∀ k : ℕ, β₁ k * r k ^ 2 = 1 := fun k ↦ by
      dsimp only [r]
      rw [← Real.rpow_natCast ((β₁ k) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (hβ₁_pos k).le]
      push_cast
      rw [show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one, mul_inv_cancel₀ (hβ₁_pos k).ne']
    have hr_tend : Tendsto r atTop atTop := by
      have hsqrt_tend : Tendsto (fun k ↦ Real.sqrt (β₁ k)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [Real.sqrt_zero] using hβ₁_tend.sqrt)
          (.of_forall fun k ↦ mem_Ioi.mpr (Real.sqrt_pos.mpr (hβ₁_pos k)))
      have hinv := hsqrt_tend.inv_tendsto_nhdsGT_zero
      refine hinv.congr fun k ↦ ?_
      dsimp only [r, Pi.inv_apply]
      rw [Real.rpow_neg (hβ₁_pos k).le, Real.sqrt_eq_rpow]
    have hcoef_tend : Tendsto (fun k ↦ (1 / 4 : ℝ) * (r k) ^ (2 - q) - C_G) atTop atTop := by
      have h2q : 0 < 2 - q := by linarith
      have hr2q : Tendsto (fun k ↦ (r k) ^ (2 - q)) atTop atTop :=
        (tendsto_rpow_atTop h2q).comp hr_tend
      exact ((tendsto_const_nhds (x := (1 / 4 : ℝ))).pos_mul_atTop (by norm_num) hr2q).atTop_add
        tendsto_const_nhds
    have hrq_tend : Tendsto (fun k ↦ (1 / 8 : ℝ) * (r k) ^ q) atTop atTop :=
      (tendsto_const_nhds (x := (1 / 8 : ℝ))).pos_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by linarith)).comp hr_tend)
    refine ⟨r, hr_pos, tendsto_atTop_mono' atTop ?_ hrq_tend⟩
    filter_upwards [tendsto_atTop.mp hcoef_tend (1 / 8 : ℝ)] with k hk
    obtain ⟨z₀, hz₀_mem, hz₀_norm⟩ := exists_mem_sphere_of_ne_zero hV (hZ_ne k) (hr_pos k)
    refine le_csInf ⟨_, z₀, ⟨hz₀_mem, hz₀_norm⟩, rfl⟩ ?_
    rintro _ ⟨z, ⟨hz_mem, hz_norm⟩, rfl⟩
    have hphi_eq := energyFunctional_eq_on_posRange hs₀ hs₁ ht₀ hV hK q g (hZ_sub k hz_mem)
    have hpsi_bd : nonlocalFunctional hs₀ hs₁ ht₀ hK z ≤ β₁ k * r k ^ 4 :=
      hpsi_le k (hr_pos k) hz_mem hz_norm
    have hG_bd : nonlinFunctional (s := s) q g z ≤ C_G * r k ^ q := by
      simpa [hz_norm] using (le_abs_self _).trans (hG z)
    have hr2_eq : r k ^ 2 = r k ^ (2 - q) * r k ^ q := by
      rw [← Real.rpow_add (hr_pos k), sub_add_cancel, Real.rpow_two]
    have hquad_ge : (1 / 4 : ℝ) * r k ^ 2 ≤
        (1 / 2 : ℝ) * r k ^ 2 - (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK z := by
      have hmul : β₁ k * r k ^ 4 = r k ^ 2 := by
        calc β₁ k * r k ^ 4 = (β₁ k * r k ^ 2) * r k ^ 2 := by ring
          _ = 1 * r k ^ 2 := by rw [hr_sq k]
          _ = r k ^ 2 := one_mul _
      linarith
    calc (1 / 8 : ℝ) * r k ^ q ≤ ((1 / 4 : ℝ) * r k ^ (2 - q) - C_G) * r k ^ q :=
          mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (hr_pos k).le _)
      _ = (1 / 4 : ℝ) * (r k ^ (2 - q) * r k ^ q) - C_G * r k ^ q := by ring
      _ = (1 / 4 : ℝ) * r k ^ 2 - C_G * r k ^ q := by rw [← hr2_eq]
      _ ≤ energyFunctional hs₀ hs₁ ht₀ V hK q g z := by rw [hphi_eq, hz_norm]; linarith
  · let I_g : Hs s → ℝ := fun u ↦ ∫ x : R3, g x * |u.toLp x| ^ q
    let β₂ : ℕ → ℝ := fun k ↦ sSup (I_g '' {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = 1})
    have hβ₂_pos : ∀ k : ℕ, 0 < β₂ k := fun k ↦
      pos_sphere_max_integral_nonlin hs₀ hs₁ hV h5 (Z_seq k) (hZ_ne k)
    have hβ₂_tend : Tendsto β₂ atTop (𝓝 0) :=
      tendsto_sphere_max_integral_nonlin_atTop hs₀ hs₁ hV h5 Z_seq hZ_mono hZ_ne hZ_weak
    have hq_pos : 0 < q := by linarith [h5.1]
    have hq2 : 0 < q - 2 := by linarith [h5.1]
    have hG_le : ∀ (k : ℕ) {r : ℝ} (hr : 0 < r) {z : Hs s}, z ∈ Z_seq k →
        specNorm s V z = r → nonlinFunctional (s := s) q g z ≤ (β₂ k / q) * r ^ q := by
      intro k r hr z hz_mem hz_norm
      let w : Hs s := r⁻¹ • z
      have hw_mem : w ∈ Z_seq k := (Z_seq k).smul_mem _ hz_mem
      have hw_norm : specNorm s V w = 1 := by
        dsimp only [w]
        rw [specNorm_smul, abs_of_pos (inv_pos.mpr hr), hz_norm, inv_mul_cancel₀ hr.ne']
      have hw_le : I_g w ≤ β₂ k :=
        le_csSup (bddAbove_integral_nonlin_unitSphere hs₀ hs₁ hV h5 (Z_seq k))
          ⟨w, ⟨hw_mem, hw_norm⟩, rfl⟩
      have hz_eq : z = r • w := by simp only [w, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hscale : I_g z = r ^ q * I_g w := by
        dsimp only [I_g]
        rw [hz_eq, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r w.toLp] with x hx
        rw [PaperLib.RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
        ring
      rw [nonlinFunctional_def]
      change (1 / q) * I_g z ≤ (β₂ k / q) * r ^ q
      rw [hscale]
      calc (1 / q) * (r ^ q * I_g w) ≤ (1 / q) * (r ^ q * β₂ k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg hr.le _)) (by positivity)
        _ = (β₂ k / q) * r ^ q := by ring
    let r₁ : ℕ → ℝ := fun k ↦ Real.sqrt (1 / (2 * β₁ k))
    let r₂ : ℕ → ℝ := fun k ↦ (q / (8 * β₂ k)) ^ (1 / (q - 2))
    let r : ℕ → ℝ := fun k ↦ min (r₁ k) (r₂ k)
    have hr₁_pos : ∀ k : ℕ, 0 < r₁ k := fun k ↦ Real.sqrt_pos.mpr (by positivity [hβ₁_pos k])
    have hr₂_pos : ∀ k : ℕ, 0 < r₂ k := fun k ↦
      Real.rpow_pos_of_pos (by positivity [hβ₂_pos k]) _
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ lt_min (hr₁_pos k) (hr₂_pos k)
    have hr₁_tend : Tendsto r₁ atTop atTop := by
      have h2β : Tendsto (fun k ↦ 2 * β₁ k) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [mul_zero] using hβ₁_tend.const_mul 2)
          (.of_forall fun k ↦ mem_Ioi.mpr (by positivity [hβ₁_pos k]))
      have hinv := h2β.inv_tendsto_nhdsGT_zero
      refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv |>.congr fun k ↦ ?_
      dsimp only [r₁, Function.comp_def, Pi.inv_apply]
      rw [← Real.sqrt_eq_rpow, one_div]
    have hr₂_tend : Tendsto r₂ atTop atTop := by
      have h8β : Tendsto (fun k ↦ 8 * β₂ k) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [mul_zero] using hβ₂_tend.const_mul 8)
          (.of_forall fun k ↦ mem_Ioi.mpr (by positivity [hβ₂_pos k]))
      have hdiv : Tendsto (fun k ↦ q * (8 * β₂ k)⁻¹) atTop atTop :=
        (tendsto_const_nhds (x := q)).pos_mul_atTop hq_pos h8β.inv_tendsto_nhdsGT_zero
      refine ((tendsto_rpow_atTop (by positivity : 0 < 1 / (q - 2))).comp hdiv).congr fun k ↦ ?_
      simp only [r₂, Function.comp_def, div_eq_mul_inv]
    have hr_tend : Tendsto r atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦
        ((Filter.tendsto_atTop.mp hr₁_tend b).and (Filter.tendsto_atTop.mp hr₂_tend b)).mono
          fun _ hk ↦ le_min hk.1 hk.2
    have hr_sq_tend : Tendsto (fun k ↦ (1 / 4 : ℝ) * r k ^ 2) atTop atTop :=
      (tendsto_const_nhds (x := (1 / 4 : ℝ))).pos_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp hr_tend |>.congr fun k ↦
          Real.rpow_two (r k))
    refine ⟨r, hr_pos, tendsto_atTop_mono (fun k ↦ ?_) hr_sq_tend⟩
    obtain ⟨z₀, hz₀_mem, hz₀_norm⟩ := exists_mem_sphere_of_ne_zero hV (hZ_ne k) (hr_pos k)
    refine le_csInf ⟨_, z₀, ⟨hz₀_mem, hz₀_norm⟩, rfl⟩ ?_
    rintro _ ⟨z, ⟨hz_mem, hz_norm⟩, rfl⟩
    have hphi_eq := energyFunctional_eq_on_posRange hs₀ hs₁ ht₀ hV hK q g (hZ_sub k hz_mem)
    have hpsi_bd : (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK z ≤ (1 / 8 : ℝ) * r k ^ 2 := by
      have hr_sq : r k ^ 2 ≤ 1 / (2 * β₁ k) := by
        calc r k ^ 2 ≤ r₁ k ^ 2 := pow_le_pow_left₀ (hr_pos k).le (min_le_left _ _) 2
          _ = 1 / (2 * β₁ k) := Real.sq_sqrt (by positivity [hβ₁_pos k])
      have hβr : β₁ k * r k ^ 2 ≤ 1 / 2 := by
        calc β₁ k * r k ^ 2 ≤ β₁ k * (1 / (2 * β₁ k)) :=
              mul_le_mul_of_nonneg_left hr_sq (hβ₁_pos k).le
          _ = 1 / 2 := by field_simp [(hβ₁_pos k).ne']
      calc (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK z
          ≤ (1 / 4 : ℝ) * (β₁ k * r k ^ 4) :=
            mul_le_mul_of_nonneg_left (hpsi_le k (hr_pos k) hz_mem hz_norm) (by norm_num)
        _ = (1 / 4 : ℝ) * (β₁ k * r k ^ 2) * r k ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) * r k ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβr (by norm_num)) (sq_nonneg _)
        _ = (1 / 8 : ℝ) * r k ^ 2 := by ring
    have hG_bd : nonlinFunctional (s := s) q g z ≤ (1 / 8 : ℝ) * r k ^ 2 := by
      have hr_q2 : r k ^ (q - 2) ≤ q / (8 * β₂ k) := by
        have h1 := Real.rpow_le_rpow (hr_pos k).le (min_le_right (r₁ k) (r₂ k)) hq2.le
        dsimp only [r₂] at h1
        rw [← Real.rpow_mul (by positivity [hβ₂_pos k]), one_div_mul_cancel hq2.ne',
          Real.rpow_one] at h1
        exact h1
      have hβr : (β₂ k / q) * r k ^ (q - 2) ≤ 1 / 8 := by
        calc (β₂ k / q) * r k ^ (q - 2) ≤ (β₂ k / q) * (q / (8 * β₂ k)) :=
              mul_le_mul_of_nonneg_left hr_q2 (by positivity [hβ₂_pos k])
          _ = 1 / 8 := by field_simp [hq_pos.ne', (hβ₂_pos k).ne']
      have hrq_eq : r k ^ q = r k ^ (q - 2) * r k ^ 2 := by
        rw [← Real.rpow_two (r k), ← Real.rpow_add (hr_pos k), sub_add_cancel]
      calc nonlinFunctional (s := s) q g z ≤ (β₂ k / q) * r k ^ q :=
            hG_le k (hr_pos k) hz_mem hz_norm
        _ = ((β₂ k / q) * r k ^ (q - 2)) * r k ^ 2 := by rw [hrq_eq]; ring
        _ ≤ (1 / 8 : ℝ) * r k ^ 2 := mul_le_mul_of_nonneg_right hβr (sq_nonneg _)
    rw [hphi_eq, hz_norm]
    linarith

/-- Linking-radii existence (`(A₂)`–`(A₃)`): for any nested sequence `Z_seq` of positive
spectral subspaces with weakly null unit spheres and finite-dimensional negative augmentations
`Y_k = Y ⊕ F_k` (assumed nontrivial), there exist radii `0 < r_k < ρ_k` for all `k : ℕ` such that
`a_k < m_k` for all `k : ℕ` and `b_k → +∞` as `k → ∞`. -/
theorem exists_linking_radii_energyFunctional {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (F_seq : ℕ → Submodule ℝ (Hs s))
    (hF_fin : ∀ k : ℕ, FiniteDimensional ℝ (F_seq k))
    (hF_sub : ∀ k : ℕ, F_seq k ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))
    (hY_ne : ∀ k : ℕ, ∃ y ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ F_seq k, y ≠ 0)
    (Z_seq : ℕ → Submodule ℝ (Hs s))
    (hZ_mono : ∀ k : ℕ, Z_seq (k + 1) ≤ Z_seq k)
    (hZ_sub : ∀ k : ℕ, Z_seq k ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))
    (hZ_ne : ∀ k : ℕ, ∃ z ∈ Z_seq k, z ≠ 0)
    (hZ_weak : ∀ u : ℕ → Hs s, (∀ k : ℕ, u k ∈ Z_seq k) →
      (∀ k : ℕ, specNorm s V (u k) = 1) →
      Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u k)) atTop (𝓝 0)) :
    ∃ r ρ : ℕ → ℝ,
      (∀ k : ℕ, 0 < r k ∧ r k < ρ k) ∧
      (∀ k : ℕ,
        sSup (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {u : Hs s | u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ F_seq k ∧
            specNorm s V u = ρ k}) <
        sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z ≤ r k})) ∧
      Tendsto (fun k : ℕ ↦
        sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = r k})) atTop atTop := by
  obtain ⟨r, hr_pos, hb_tend⟩ := exists_linking_inner_radii hs₀ hs₁ ht₀ hV hK hq
    Z_seq hZ_mono hZ_sub hZ_ne hZ_weak
  have houter : ∀ k : ℕ, ∃ ρ_k : ℝ, r k < ρ_k ∧
      sSup (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
        {u : Hs s | u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ F_seq k ∧
          specNorm s V u = ρ_k}) <
      sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
        {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z ≤ r k}) := fun k ↦ by
    let m_k : ℝ := sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
      {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z ≤ r k})
    have _ : FiniteDimensional ℝ (F_seq k) := hF_fin k
    have ha_tend := tendsto_sphere_sup_energyFunctional_neg_atTop hs₀ hs₁ ht₀ hV hK hq
      (F_seq k) (hF_sub k) (hY_ne k)
    obtain ⟨R, hR⟩ := tendsto_atTop_atBot.mp ha_tend (m_k - 1)
    refine ⟨max (r k + 1) R, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    exact (hR _ (le_max_right _ _)).trans_lt (by linarith)
  choose ρ hρ_gt hρ_lt using houter
  exact ⟨r, ρ, fun k ↦ ⟨hr_pos k, hρ_gt k⟩, hρ_lt, hb_tend⟩

/-- Pointwise variant of `exists_linking_radii_energyFunctional` without requiring nontriviality
of `Y ⊕ F_k` (giving `∀ u ∈ Y ⊕ F_k, ‖u‖_X = ρ_k → φ(u) ≤ b < m_k`). -/
theorem exists_linking_radii_energyFunctional_of_forall {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasNonlinearityAssumption s q g)
    (F_seq : ℕ → Submodule ℝ (Hs s))
    (hF_fin : ∀ k : ℕ, FiniteDimensional ℝ (F_seq k))
    (hF_sub : ∀ k : ℕ, F_seq k ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))
    (Z_seq : ℕ → Submodule ℝ (Hs s))
    (hZ_mono : ∀ k : ℕ, Z_seq (k + 1) ≤ Z_seq k)
    (hZ_sub : ∀ k : ℕ, Z_seq k ≤ LinearMap.range (posProj s V : Hs s →ₗ[ℝ] Hs s))
    (hZ_ne : ∀ k : ℕ, ∃ z ∈ Z_seq k, z ≠ 0)
    (hZ_weak : ∀ u : ℕ → Hs s, (∀ k : ℕ, u k ∈ Z_seq k) →
      (∀ k : ℕ, specNorm s V (u k) = 1) →
      Tendsto (fun k ↦ toWeakSpace ℝ (Hs s) (u k)) atTop (𝓝 0)) :
    ∃ r ρ : ℕ → ℝ,
      (∀ k : ℕ, 0 < r k ∧ r k < ρ k) ∧
      (∀ k : ℕ, ∃ b < sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z ≤ r k}),
        ∀ u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ F_seq k,
          specNorm s V u = ρ k → energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤ b) ∧
      Tendsto (fun k : ℕ ↦
        sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z = r k})) atTop atTop := by
  obtain ⟨r, hr_pos, hb_tend⟩ := exists_linking_inner_radii hs₀ hs₁ ht₀ hV hK hq
    Z_seq hZ_mono hZ_sub hZ_ne hZ_weak
  have houter : ∀ k : ℕ, ∃ ρ_k : ℝ, r k < ρ_k ∧
      ∃ b < sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
          {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z ≤ r k}),
        ∀ u ∈ LinearMap.range (negProj s V : Hs s →ₗ[ℝ] Hs s) ⊔ F_seq k,
          specNorm s V u = ρ_k → energyFunctional hs₀ hs₁ ht₀ V hK q g u ≤ b := fun k ↦ by
    let m_k : ℝ := sInf (energyFunctional hs₀ hs₁ ht₀ V hK q g ''
      {z : Hs s | z ∈ Z_seq k ∧ specNorm s V z ≤ r k})
    have _ : FiniteDimensional ℝ (F_seq k) := hF_fin k
    obtain ⟨R, _, hR⟩ := forall_energyFunctional_le_on_sphere hs₀ hs₁ ht₀ hV hK hq
      (F_seq k) (hF_sub k) (m_k - 1)
    refine ⟨max (r k + 1) R, lt_of_lt_of_le (by linarith) (le_max_left _ _), m_k - 1,
      by linarith, hR _ (le_max_right _ _)⟩
  choose ρ hρ_gt hρ_lt using houter
  exact ⟨r, ρ, fun k ↦ ⟨hr_pos k, hρ_gt k⟩, hρ_lt, hb_tend⟩

end LinkingRadii

end Papers.arxiv_2402_12006
