module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On the Li--Zheng
   theorem", arXiv:2404.10916, https://arxiv.org/abs/2404.10916v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_10916/README.md.
-/

public import PaperLib.Topology.Baire.Pettis
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2404_10916.LCAFunctionalEquation

import PaperLib.SetTheory.Descriptive.QuasiPolishColimit
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Poisson.Basic
import Papers.arxiv_2404_10916.RealVariables
import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Finite-Field and Discrete-Rational Li--Zheng Theorems

This module formalizes the finite-field and discrete-rational results of Gennadiy Feldman's
*"On the Li--Zheng theorem"* (`arXiv:2404.10916`), proved under standard Lean axioms:

1. **Finite-field Li--Zheng theorem (`theorem_4_1`)**: for four independent random variables
   `ξ 0, ξ 1, ξ 2, ξ 3` with values in `ZMod p` (`p` prime, `p ≠ 2`) and nowhere-vanishing
   characteristic functions, the joint distribution of
   `(linearForm₁ a₂ a₃ ξ, linearForm₂ b₂ b₃ ξ)` determines all four marginals up to shift when
   `a₂ * b₃ ≠ a₃ * b₂`, and determines `ξ 0` and `ξ 3` up to shift when `a₂ * b₃ = a₃ * b₂`.
2. **Finite-field sharpness (`proposition_4_2`)**: whenever `a₂ * b₃ = a₃ * b₂` in `ZMod p`
   (`p` prime, `p ≠ 2`), there exist independent random variables with `ξ 1 =ᵈ ξ 2`, `η 1 =ᵈ η 2`,
   nowhere-vanishing characteristic functions, and matching joint linear-form distributions such
   that neither `η 1` nor `η 2` is a shift of `ξ 1` or `ξ 2`.
3. **Discrete-rational Li--Zheng theorem (`theorem_4_3`)**: for four independent random variables
   taking values in the discrete field of rational numbers (`TauCeti.ForcedDiscrete ℚ`) with
   nowhere-vanishing characteristic functions, the joint distribution of `(L₁, L₂)` determines
   all four marginals up to shift under each of the three conditions `(I)` `a₂ * b₃ ≠ a₃ * b₂`,
   `(II)` `a₂ * b₃ = a₃ * b₂ ∧ |a₂| ≠ |a₃|` with `ξ 1 =ᵈ ξ 2` and `η 1 =ᵈ η 2`, or
   `(III)` `a₂ * b₃ = a₃ * b₂ ∧ a₂ = a₃` with `ξ 1 =ᵈ ξ 2` and `η 1 =ᵈ η 2`.
4. **Discrete-rational boundary case (`remark_4_4_unique_marginals`,
   `remark_4_4_counterexample`)**: when `a₂ * b₃ = a₃ * b₂` and `a₂ = -a₃`, the outer marginals
   `ξ 0` and `ξ 3` are uniquely determined without shift, whereas `η 1` and `η 2` need not be
   shifts (or convolution factors) of `ξ 1` and `ξ 2`, witnessed by Poisson distributions on `ℕ`
   embedded in `TauCeti.ForcedDiscrete ℚ`.

## Main declarations

* `Papers.arxiv_2404_10916.theorem_4_1`
* `Papers.arxiv_2404_10916.proposition_4_2`
* `Papers.arxiv_2404_10916.theorem_4_3`
* `Papers.arxiv_2404_10916.remark_4_4_unique_marginals`
* `Papers.arxiv_2404_10916.remark_4_4_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2404.10916v1`), Section 4:
  - `\label{th4}` (Theorem 4.1): `theorem_4_1`
  - `\label{pr2}` (Proposition 4.2): `proposition_4_2`
  - `\label{th5}` (Theorem 4.3): `theorem_4_3`
  - `\label{re2}` (Remark 4.4): `remark_4_4_unique_marginals`, `remark_4_4_counterexample`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2404_10916

/-! ### Finite Field `ZMod p` (`p ≠ 2`) -/

section FiniteField

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hp_prime : p.Prime := Fact.out
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp_prime.ne_one)

private lemma zmod_dual_compactElement (p : ℕ) :
    ∀ χ : Additive (PontryaginDual (Multiplicative (ZMod p))),
      TopologicalAddGroup.IsCompactElement χ :=
  fun χ ↦ TopologicalAddGroup.isCompactElement_of_compactSpace χ

/-- Li--Zheng theorem over the prime finite field `ZMod p` with `p ≠ 2`: for four independent
`ZMod p`-valued random variables `ξ` with nowhere-vanishing characteristic functions and nonzero
coefficients `a₂, a₃, b₂, b₃ : ZMod p`, the joint distribution of `(L₁, L₂)` determines the
distributions of all four variables up to shift when `a₂ * b₃ ≠ a₃ * b₂`, and determines the outer
marginals `ξ 0` and `ξ 3` up to shift when `a₂ * b₃ = a₃ * b₂`. -/
theorem theorem_4_1 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ZMod p)
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (ξ : Fin 4 → Ω → ZMod p) (η : Fin 4 → Ω' → ZMod p)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j (χ : PontryaginDual (Multiplicative (ZMod p))), lcaCharFun (P.map (ξ j)) χ ≠ 0)
    (hη_nz : ∀ j (χ : PontryaginDual (Multiplicative (ZMod p))), lcaCharFun (P'.map (η j)) χ ≠ 0)
    (heq : IdentDistrib
      (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P') :
    (a₂ * b₃ ≠ a₃ * b₂ →
      ∀ j : Fin 4, ∃ α : ZMod p, P'.map (η j) = (P.map (ξ j)).map (· + α)) ∧
    (a₂ * b₃ = a₃ * b₂ →
      (∃ α₁ : ZMod p, P'.map (η 0) = (P.map (ξ 0)).map (· + α₁)) ∧
      (∃ α₄ : ZMod p, P'.map (η 3) = (P.map (ξ 3)).map (· + α₄))) := by
  let _ : IsTopologicalRing (ZMod p) := DiscreteTopology.topologicalRing
  let _ : PolishSpace (ZMod p) := Descriptive.polishSpace_of_countable_discrete (ZMod p)
  have hcomp := zmod_dual_compactElement p
  have htwo : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  refine ⟨fun hdet ↦ ?_, fun hdet ↦ ?_⟩
  · exact lca_linearForms_of_det_ne hcomp htwo ha₂ ha₃ hb₂ hb₃ hdet
      hξ_indep hξ_meas hξ_nz hη_indep hη_meas hη_nz heq
  · have hres := lca_linearForms_of_det_eq hcomp ha₂ ha₃ hb₂ hb₃ hdet
      hξ_indep hξ_meas hξ_nz hη_indep hη_meas hη_nz heq
    exact ⟨hres.1, hres.2.1⟩

/-- Sharpness of the finite-field Li--Zheng theorem when `a₂ * b₃ = a₃ * b₂` in `ZMod p`
(`p ≠ 2`): there exist independent `ZMod p`-valued random variables `ξ` and `η` with
nowhere-vanishing characteristic functions, `ξ 1 =ᵈ ξ 2`, `η 1 =ᵈ η 2`, and identically
distributed linear-form pairs `(L₁, L₂)` and `(M₁, M₂)`, such that neither `η 1` nor `η 2` is a
shift of `ξ 1` or `ξ 2`. -/
theorem proposition_4_2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {a₂ a₃ b₂ b₃ : ZMod p}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂) :
    ∃ (P P' : Measure (Fin 4 → ZMod p)) (ξ η : Fin 4 → (Fin 4 → ZMod p) → ZMod p),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure P' ∧
      iIndepFun ξ P ∧
      iIndepFun η P' ∧
      (∀ j, AEMeasurable (ξ j) P) ∧
      (∀ j, AEMeasurable (η j) P') ∧
      (∀ j (χ : PontryaginDual (Multiplicative (ZMod p))), lcaCharFun (P.map (ξ j)) χ ≠ 0) ∧
      (∀ j (χ : PontryaginDual (Multiplicative (ZMod p))), lcaCharFun (P'.map (η j)) χ ≠ 0) ∧
      IdentDistrib (ξ 1) (ξ 2) P P ∧
      IdentDistrib (η 1) (η 2) P' P' ∧
      IdentDistrib
        (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
        (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P' ∧
      (¬ ∃ α : ZMod p, P'.map (η 1) = (P.map (ξ 1)).map (· + α)) ∧
      (¬ ∃ α : ZMod p, P'.map (η 2) = (P.map (ξ 2)).map (· + α)) := by
  let _ : IsTopologicalRing (ZMod p) := DiscreteTopology.topologicalRing
  let _ : PolishSpace (ZMod p) := Descriptive.polishSpace_of_countable_discrete (ZMod p)
  have htwo : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
  let h₀ : PontryaginDual (Multiplicative (ZMod p)) :=
    ⟨TauCeti.zmodPairing p (Multiplicative.ofAdd 1), continuous_of_discreteTopology⟩
  have hh₀_ne1 : h₀ ≠ 1 := by
    intro h1
    have hv := DFunLike.congr_fun h1 (Multiplicative.ofAdd 1)
    change TauCeti.zmodPairing p (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = 1 at hv
    rw [TauCeti.zmodPairing_eq_one_iff] at hv
    have h10 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective hv
    exact one_ne_zero h10
  have hh₀_sq : h₀ ^ 2 ≠ 1 := by
    intro h1
    have hv := DFunLike.congr_fun h1 (Multiplicative.ofAdd 1)
    have hsq : (h₀ ^ 2) (Multiplicative.ofAdd 1) =
        TauCeti.zmodPairing p (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) := by
      rw [PontryaginDual.pow_apply, ← map_pow, ← ofAdd_nsmul, two_nsmul, one_add_one_eq_two]
      change TauCeti.zmodPairing p (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) = _
      exact TauCeti.zmodPairing_comm p (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
    rw [hsq, PontryaginDual.one_apply, TauCeti.zmodPairing_eq_one_iff] at hv
    have h20 : (2 : ZMod p) = 0 := Multiplicative.ofAdd.injective hv
    exact htwo h20
  obtain ⟨μ, ν, hμ_prob, hν_prob, hμ_nz, hν_nz, hnot_shift, hratio⟩ :=
    exists_compactSubgroup_signFlip_counterexample (AddMonoidHom.id (ZMod p))
      continuous_id Function.injective_id inferInstance ⟨h₀, hh₀_ne1, hh₀_sq⟩
  let m : Fin 4 → Measure (ZMod p) := fun _ ↦ μ
  let m' : Fin 4 → Measure (ZMod p) := fun i ↦ match i with
    | ⟨0, _⟩ => μ
    | ⟨1, _⟩ => ν
    | ⟨2, _⟩ => ν
    | ⟨3, _⟩ => μ
  have hm_prob : ∀ i : Fin 4, IsProbabilityMeasure (m i) := fun _ ↦ hμ_prob
  have hm'_prob : ∀ i : Fin 4, IsProbabilityMeasure (m' i) := fun i ↦ by
    fin_cases i <;> assumption
  let P : Measure (Fin 4 → ZMod p) := Measure.pi m
  let P' : Measure (Fin 4 → ZMod p) := Measure.pi m'
  let ξ : Fin 4 → (Fin 4 → ZMod p) → ZMod p := fun j ω ↦ ω j
  let η : Fin 4 → (Fin 4 → ZMod p) → ZMod p := fun j ω' ↦ ω' j
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP'_prob : IsProbabilityMeasure P' := inferInstance
  have hξ_indep : iIndepFun ξ P :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : ZMod p) ↦ x) (fun _ ↦ aemeasurable_id)
  have hη_indep : iIndepFun η P' :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : ZMod p) ↦ x) (fun _ ↦ aemeasurable_id)
  have hξ_meas : ∀ j, AEMeasurable (ξ j) P := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hη_meas : ∀ j, AEMeasurable (η j) P' := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hP_map : ∀ j : Fin 4, P.map (ξ j) = m j :=
    fun j ↦ (measurePreserving_eval m j).map_eq
  have hP'_map : ∀ j : Fin 4, P'.map (η j) = m' j :=
    fun j ↦ (measurePreserving_eval m' j).map_eq
  have hξ_nz : ∀ j χ, lcaCharFun (P.map (ξ j)) χ ≠ 0 := fun j χ ↦ by
    rw [hP_map j]; exact hμ_nz χ
  have hη_nz : ∀ j χ, lcaCharFun (P'.map (η j)) χ ≠ 0 := fun j χ ↦ by
    rw [hP'_map j]
    fin_cases j
    · exact hμ_nz χ
    · exact hν_nz χ
    · exact hν_nz χ
    · exact hμ_nz χ
  have hξ_id : IdentDistrib (ξ 1) (ξ 2) P P :=
    ⟨hξ_meas 1, hξ_meas 2, by rw [hP_map 1, hP_map 2]⟩
  have hη_id : IdentDistrib (η 1) (η 2) P' P' :=
    ⟨hη_meas 1, hη_meas 2, by rw [hP'_map 1, hP'_map 2]⟩
  have heq_forms : IdentDistrib
      (fun ω ↦ (linearForm₁ a₂ a₃ ξ ω, linearForm₂ b₂ b₃ ξ ω))
      (fun ω' ↦ (linearForm₁ a₂ a₃ η ω', linearForm₂ b₂ b₃ η ω')) P P' := by
    rw [identDistrib_linearForms_iff hξ_indep hξ_meas hη_indep hη_meas]
    intro χ₁ χ₂
    rw [hP_map 0, hP_map 1, hP_map 2, hP_map 3,
      hP'_map 0, hP'_map 1, hP'_map 2, hP'_map 3]
    change lcaCharFun μ χ₁ * lcaCharFun μ (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun μ (dualMul a₃ χ₁ * dualMul b₃ χ₂) * lcaCharFun μ χ₂ =
      lcaCharFun μ χ₁ * lcaCharFun ν (dualMul a₂ χ₁ * dualMul b₂ χ₂) *
        lcaCharFun ν (dualMul a₃ χ₁ * dualMul b₃ χ₂) * lcaCharFun μ χ₂
    let c : ZMod p := b₂ / a₂
    have hb₂_eq : b₂ = c * a₂ := (div_mul_cancel₀ b₂ ha₂).symm
    have hratio_coeff : a₂ / b₂ = a₃ / b₃ := (div_eq_div_iff hb₂ hb₃).mpr hdet
    have hb₃_eq : b₃ = c * a₃ := by
      calc b₃ = (b₃ / a₃) * a₃ := (div_mul_cancel₀ b₃ ha₃).symm
        _ = (a₃ / b₃)⁻¹ * a₃ := by rw [inv_div]
        _ = (a₂ / b₂)⁻¹ * a₃ := by rw [hratio_coeff]
        _ = c * a₃ := by rw [inv_div]
    let χ : PontryaginDual (Multiplicative (ZMod p)) := χ₁ * dualMul c χ₂
    have h2_eq : dualMul a₂ χ₁ * dualMul b₂ χ₂ = dualMul a₂ χ := by
      rw [hb₂_eq, dualMul_mul, map_mul]
    have h3_eq : dualMul a₃ χ₁ * dualMul b₃ χ₂ = dualMul a₃ χ := by
      rw [hb₃_eq, dualMul_mul, map_mul]
    rw [h2_eq, h3_eq]
    have hcomp_iff : ∀ {a : ZMod p} (ha : a ≠ 0) (ψ : PontryaginDual (Multiplicative (ZMod p))),
        (dualMul a ψ).toMonoidHom.comp (AddMonoidHom.id (ZMod p)).toMultiplicative = 1 ↔
          ψ = 1 := by
      intro a ha ψ
      have hid : (dualMul a ψ).toMonoidHom.comp
          (AddMonoidHom.id (ZMod p)).toMultiplicative = 1 ↔ dualMul a ψ = 1 := by
        simp only [DFunLike.ext_iff, MonoidHom.comp_apply, MonoidHom.one_apply,
          PontryaginDual.one_apply]
        rfl
      rw [hid]
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, map_one]⟩
      calc ψ = dualMul a⁻¹ (dualMul a ψ) := (dualMul_cancel_inv ha ψ).symm
        _ = dualMul a⁻¹ 1 := by rw [h1]
        _ = 1 := map_one _
    have hratio_eq : ∀ {a : ZMod p} (ha : a ≠ 0),
        lcaCharFun ν (dualMul a χ) / lcaCharFun μ (dualMul a χ) =
          @ite ℂ (χ = 1) (Classical.propDecidable _) 1 (-1) := fun {a} ha ↦ by
      rw [hratio (dualMul a χ)]
      classical
      by_cases h1 : χ = 1
      · have h1' := (hcomp_iff ha χ).mpr h1
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h1' hn)]
      · have h1' : (dualMul a χ).toMonoidHom.comp
            (AddMonoidHom.id (ZMod p)).toMultiplicative ≠ 1 :=
          fun he ↦ h1 ((hcomp_iff ha χ).mp he)
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he h1),
          ite_eq_right_iff.mpr (fun he ↦ absurd he h1')]
    have hprod_ratio :
        (lcaCharFun ν (dualMul a₂ χ) / lcaCharFun μ (dualMul a₂ χ)) *
        (lcaCharFun ν (dualMul a₃ χ) / lcaCharFun μ (dualMul a₃ χ)) = 1 := by
      rw [hratio_eq ha₂, hratio_eq ha₃]
      by_cases h1 : χ = 1 <;> simp [h1]
    have hmid :
        lcaCharFun μ (dualMul a₂ χ) * lcaCharFun μ (dualMul a₃ χ) =
        lcaCharFun ν (dualMul a₂ χ) * lcaCharFun ν (dualMul a₃ χ) := by
      have hne₂ := hμ_nz (dualMul a₂ χ)
      have hne₃ := hμ_nz (dualMul a₃ χ)
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hne₂ hne₃)] at hprod_ratio
      exact hprod_ratio.symm
    calc lcaCharFun μ χ₁ * lcaCharFun μ (dualMul a₂ χ) * lcaCharFun μ (dualMul a₃ χ) *
          lcaCharFun μ χ₂
        = lcaCharFun μ χ₁ * (lcaCharFun μ (dualMul a₂ χ) * lcaCharFun μ (dualMul a₃ χ)) *
          lcaCharFun μ χ₂ := by ring
      _ = lcaCharFun μ χ₁ * (lcaCharFun ν (dualMul a₂ χ) * lcaCharFun ν (dualMul a₃ χ)) *
          lcaCharFun μ χ₂ := by rw [hmid]
      _ = lcaCharFun μ χ₁ * lcaCharFun ν (dualMul a₂ χ) * lcaCharFun ν (dualMul a₃ χ) *
          lcaCharFun μ χ₂ := by ring
  refine ⟨P, P', ξ, η, hP_prob, hP'_prob, hξ_indep, hη_indep, hξ_meas, hη_meas,
    hξ_nz, hη_nz, hξ_id, hη_id, heq_forms, ?_, ?_⟩
  · simpa [hP_map 1, hP'_map 1] using hnot_shift
  · simpa [hP_map 2, hP'_map 2] using hnot_shift

end FiniteField

/-! ### Discrete Rational Field `TauCeti.ForcedDiscrete ℚ` -/

section DiscreteRational

private def ιQ : TauCeti.ForcedDiscrete ℚ →+ ℝ :=
  (Rat.castHom ℝ).toAddMonoidHom.comp (TauCeti.ForcedDiscrete.addEquiv ℚ).symm.toAddMonoidHom

private lemma ιQ_apply (x : TauCeti.ForcedDiscrete ℚ) :
    ιQ x = ((TauCeti.ForcedDiscrete.addEquiv ℚ).symm x : ℝ) := rfl

private lemma ιQ_injective : Function.Injective ιQ :=
  Rat.cast_injective.comp (TauCeti.ForcedDiscrete.addEquiv ℚ).symm.injective

private lemma ιQ_continuous : Continuous ιQ := continuous_of_discreteTopology

private lemma ιQ_measurable : Measurable ιQ := ιQ_continuous.measurable

private lemma ιQ_measurableEmbedding : MeasurableEmbedding ιQ :=
  ⟨ιQ_injective, ιQ_measurable, fun s _ ↦
    ((Set.countable_range ιQ).mono (Set.image_subset_range ιQ s)).measurableSet⟩

private lemma ιQ_smul (q : ℚ) (x : TauCeti.ForcedDiscrete ℚ) :
    ιQ (q • x) = (q : ℝ) * ιQ x := by
  obtain ⟨r, rfl⟩ := (TauCeti.ForcedDiscrete.addEquiv ℚ).surjective x
  rw [TauCeti.ForcedDiscrete.smul_addEquiv, ιQ_apply, ιQ_apply,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, smul_eq_mul, Rat.cast_mul]

private def charOfReal (y : ℝ) : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ)) where
  toFun x := Circle.exp (y * ιQ x.toAdd)
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, map_add, mul_add, Circle.exp_add]
  continuous_toFun := continuous_of_discreteTopology

private lemma charFun_map_ιQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → TauCeti.ForcedDiscrete ℚ} (hX : AEMeasurable X P) (y : ℝ) :
    charFun (P.map (fun ω ↦ ιQ (X ω))) y =
      lcaCharFun (P.map X) (charOfReal y) := by
  have hcomp : (fun ω ↦ ιQ (X ω)) = ιQ ∘ X := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable ιQ_measurable.aemeasurable hX,
    charFun_apply_real, lcaCharFun_def,
    integral_map ιQ_measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change Complex.exp ((y : ℂ) * (ιQ q : ℂ) * Complex.I) =
    ((Circle.exp (y * ιQ q) : Circle) : ℂ)
  rw [Circle.coe_exp]
  push_cast
  ring_nf

private lemma exists_rat_shift_of_real_shift
    (μ ν : Measure (TauCeti.ForcedDiscrete ℚ)) [IsProbabilityMeasure μ]
    {αℝ : ℝ} (hmap : ν.map ιQ = (μ.map ιQ).map (fun x : ℝ ↦ x + αℝ)) :
    ∃ α : TauCeti.ForcedDiscrete ℚ, ν = μ.map (· + α) := by
  have hpos : ∃ q₀ : TauCeti.ForcedDiscrete ℚ, 0 < μ {q₀} := by
    by_contra hnot
    push Not at hnot
    have hzero : ∀ q : TauCeti.ForcedDiscrete ℚ, μ {q} = 0 :=
      fun q ↦ nonpos_iff_eq_zero.mp (hnot q)
    have huniv : μ (⋃ q : TauCeti.ForcedDiscrete ℚ, {q}) = 0 :=
      measure_iUnion_null hzero
    rw [Set.iUnion_of_singleton, measure_univ] at huniv
    exact one_ne_zero huniv
  obtain ⟨q₀, hq₀_pos⟩ := hpos
  have haddℝ : Measurable (fun x : ℝ ↦ x + αℝ) := measurable_id.add measurable_const
  have hmem_pos : 0 < (ν.map ιQ) {ιQ q₀ + αℝ} := by
    rw [hmap, Measure.map_apply haddℝ (measurableSet_singleton _)]
    have hpre : (fun x : ℝ ↦ x + αℝ) ⁻¹' {ιQ q₀ + αℝ} = {ιQ q₀} := by
      ext x
      simp
    rw [hpre, Measure.map_apply ιQ_measurable (measurableSet_singleton _)]
    have hpre₂ : ιQ ⁻¹' {ιQ q₀} = {q₀} := by
      ext q
      exact ιQ_injective.eq_iff
    rw [hpre₂]
    exact hq₀_pos
  rw [Measure.map_apply ιQ_measurable (measurableSet_singleton _)] at hmem_pos
  have hne : (ιQ ⁻¹' {ιQ q₀ + αℝ}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hmem_pos
    exact (lt_irrefl (0 : ℝ≥0∞)) hmem_pos
  obtain ⟨q₁, hq₁⟩ := hne
  have hq₁_eq : ιQ q₁ = ιQ q₀ + αℝ := hq₁
  let α : TauCeti.ForcedDiscrete ℚ := q₁ - q₀
  have hα_eq : ιQ α = αℝ := by
    dsimp only [α]
    rw [map_sub, hq₁_eq, add_sub_cancel_left]
  refine ⟨α, ιQ_measurableEmbedding.map_injective ?_⟩
  have hadd_meas : Measurable (fun x : TauCeti.ForcedDiscrete ℚ ↦ x + α) :=
    (continuous_id.add continuous_const).measurable
  have hcomp : ιQ ∘ (fun x : TauCeti.ForcedDiscrete ℚ ↦ x + α) =
      (fun x : ℝ ↦ x + αℝ) ∘ ιQ := by
    ext x
    simp [map_add, hα_eq]
  rw [Measure.map_map ιQ_measurable hadd_meas, hcomp, ← Measure.map_map haddℝ ιQ_measurable]
  exact hmap

private lemma theorem_4_3_of_real_cond {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {a₂ a₃ b₂ b₃ : ℚ}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (ξ : Fin 4 → Ω → TauCeti.ForcedDiscrete ℚ)
    (η : Fin 4 → Ω' → TauCeti.ForcedDiscrete ℚ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
      lcaCharFun (P.map (ξ j)) χ ≠ 0)
    (hη_nz : ∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
      lcaCharFun (P'.map (η j)) χ ≠ 0)
    (hξ_id : IdentDistrib (ξ 1) (ξ 2) P P)
    (hη_id : IdentDistrib (η 1) (η 2) P' P')
    (hcondℝ : ((a₂ : ℝ) * (b₃ : ℝ) = (a₃ : ℝ) * (b₂ : ℝ) ∧ |(a₂ : ℝ)| ≠ |(a₃ : ℝ)|) ∨
      ((a₂ : ℝ) * (b₃ : ℝ) = (a₃ : ℝ) * (b₂ : ℝ) ∧ (a₂ : ℝ) = (a₃ : ℝ)))
    (heq : IdentDistrib
      (fun ω ↦ (ξ 0 ω + a₂ • ξ 1 ω + a₃ • ξ 2 ω, b₂ • ξ 1 ω + b₃ • ξ 2 ω + ξ 3 ω))
      (fun ω' ↦ (η 0 ω' + a₂ • η 1 ω' + a₃ • η 2 ω', b₂ • η 1 ω' + b₃ • η 2 ω' + η 3 ω'))
      P P') :
    ∀ j : Fin 4, ∃ α : TauCeti.ForcedDiscrete ℚ,
      P'.map (η j) = (P.map (ξ j)).map (· + α) := by
  let ξℝ : Fin 4 → Ω → ℝ := fun j ω ↦ ιQ (ξ j ω)
  let ηℝ : Fin 4 → Ω' → ℝ := fun j ω' ↦ ιQ (η j ω')
  have hξℝ_indep : iIndepFun ξℝ P := hξ_indep.comp (fun _ ↦ ιQ) (fun _ ↦ ιQ_measurable)
  have hηℝ_indep : iIndepFun ηℝ P' := hη_indep.comp (fun _ ↦ ιQ) (fun _ ↦ ιQ_measurable)
  have hξℝ_meas : ∀ j, AEMeasurable (ξℝ j) P :=
    fun j ↦ ιQ_measurable.comp_aemeasurable (hξ_meas j)
  have hηℝ_meas : ∀ j, AEMeasurable (ηℝ j) P' :=
    fun j ↦ ιQ_measurable.comp_aemeasurable (hη_meas j)
  have hξℝ_nz : ∀ j y, charFun (P.map (ξℝ j)) y ≠ 0 := fun j y ↦ by
    rw [show P.map (ξℝ j) = P.map (fun ω ↦ ιQ (ξ j ω)) from rfl, charFun_map_ιQ (hξ_meas j) y]
    exact hξ_nz j (charOfReal y)
  have hηℝ_nz : ∀ j y, charFun (P'.map (ηℝ j)) y ≠ 0 := fun j y ↦ by
    rw [show P'.map (ηℝ j) = P'.map (fun ω' ↦ ιQ (η j ω')) from rfl,
      charFun_map_ιQ (hη_meas j) y]
    exact hη_nz j (charOfReal y)
  have hξℝ_id : IdentDistrib (ξℝ 1) (ξℝ 2) P P := hξ_id.comp ιQ_measurable
  have hηℝ_id : IdentDistrib (ηℝ 1) (ηℝ 2) P' P' := hη_id.comp ιQ_measurable
  have heqℝ : IdentDistrib
      (fun ω ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ξℝ ω,
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ξℝ ω))
      (fun ω' ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ηℝ ω',
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ηℝ ω')) P P' := by
    have h1 : (fun ω ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ξℝ ω,
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ξℝ ω)) =
        Prod.map ιQ ιQ ∘
          (fun ω ↦ (ξ 0 ω + a₂ • ξ 1 ω + a₃ • ξ 2 ω,
            b₂ • ξ 1 ω + b₃ • ξ 2 ω + ξ 3 ω)) := by
      ext ω <;> simp [realLinearForm₁_apply, realLinearForm₂_apply, ξℝ, map_add, ιQ_smul]
    have h2 : (fun ω' ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ηℝ ω',
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ηℝ ω')) =
        Prod.map ιQ ιQ ∘
          (fun ω' ↦ (η 0 ω' + a₂ • η 1 ω' + a₃ • η 2 ω',
            b₂ • η 1 ω' + b₃ • η 2 ω' + η 3 ω')) := by
      ext ω' <;> simp [realLinearForm₁_apply, realLinearForm₂_apply, ηℝ, map_add, ιQ_smul]
    rw [h1, h2]
    exact heq.comp (ιQ_measurable.prodMap ιQ_measurable)
  have hresℝ := theorem_2_2 P P' (a₂ : ℝ) (a₃ : ℝ) (b₂ : ℝ) (b₃ : ℝ)
    (Rat.cast_ne_zero.mpr ha₂) (Rat.cast_ne_zero.mpr ha₃)
    (Rat.cast_ne_zero.mpr hb₂) (Rat.cast_ne_zero.mpr hb₃)
    (Or.inr hcondℝ) ξℝ ηℝ hξℝ_indep hηℝ_indep hξℝ_meas hηℝ_meas
    hξℝ_nz hηℝ_nz hξℝ_id hηℝ_id heqℝ
  intro j
  obtain ⟨αℝ, hαℝ⟩ := hresℝ j
  have hmap_eq : (P'.map (η j)).map ιQ =
      ((P.map (ξ j)).map ιQ).map (fun x : ℝ ↦ x + αℝ) := by
    rw [AEMeasurable.map_map_of_aemeasurable ιQ_measurable.aemeasurable (hη_meas j),
      AEMeasurable.map_map_of_aemeasurable ιQ_measurable.aemeasurable (hξ_meas j)]
    exact hαℝ
  exact exists_rat_shift_of_real_shift (P.map (ξ j)) (P'.map (η j)) hmap_eq

/-- Li--Zheng theorem for the discrete rational field `TauCeti.ForcedDiscrete ℚ`: for four
independent `TauCeti.ForcedDiscrete ℚ`-valued random variables `ξ` with nowhere-vanishing
characteristic functions and nonzero coefficients `a₂, a₃, b₂, b₃ : ℚ`, the joint distribution of
`(ξ 0 + a₂ • ξ 1 + a₃ • ξ 2, b₂ • ξ 1 + b₃ • ξ 2 + ξ 3)` determines the distributions of all four
variables up to shift whenever `(I)` `a₂ * b₃ ≠ a₃ * b₂`, `(II)` `a₂ * b₃ = a₃ * b₂`,
`|a₂| ≠ |a₃|`, and `ξ 1 =ᵈ ξ 2`, `η 1 =ᵈ η 2`, or `(III)` `a₂ * b₃ = a₃ * b₂`, `a₂ = a₃`, and
`ξ 1 =ᵈ ξ 2`, `η 1 =ᵈ η 2`. -/
theorem theorem_4_3 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℚ)
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (ξ : Fin 4 → Ω → TauCeti.ForcedDiscrete ℚ)
    (η : Fin 4 → Ω' → TauCeti.ForcedDiscrete ℚ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
      lcaCharFun (P.map (ξ j)) χ ≠ 0)
    (hη_nz : ∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
      lcaCharFun (P'.map (η j)) χ ≠ 0)
    (hcond : a₂ * b₃ ≠ a₃ * b₂ ∨
      (a₂ * b₃ = a₃ * b₂ ∧ |a₂| ≠ |a₃| ∧
        IdentDistrib (ξ 1) (ξ 2) P P ∧ IdentDistrib (η 1) (η 2) P' P') ∨
      (a₂ * b₃ = a₃ * b₂ ∧ a₂ = a₃ ∧
        IdentDistrib (ξ 1) (ξ 2) P P ∧ IdentDistrib (η 1) (η 2) P' P'))
    (heq : IdentDistrib
      (fun ω ↦ (ξ 0 ω + a₂ • ξ 1 ω + a₃ • ξ 2 ω, b₂ • ξ 1 ω + b₃ • ξ 2 ω + ξ 3 ω))
      (fun ω' ↦ (η 0 ω' + a₂ • η 1 ω' + a₃ • η 2 ω', b₂ • η 1 ω' + b₃ • η 2 ω' + η 3 ω'))
      P P') :
    ∀ j : Fin 4, ∃ α : TauCeti.ForcedDiscrete ℚ,
      P'.map (η j) = (P.map (ξ j)).map (· + α) := by
  rcases hcond with hdet | ⟨hdet, habs, hξ_id, hη_id⟩ | ⟨hdet, ha_eq, hξ_id, hη_id⟩
  · let _fQ : Field (TauCeti.ForcedDiscrete ℚ) := inferInstanceAs (Field ℚ)
    let _trQ : IsTopologicalRing (TauCeti.ForcedDiscrete ℚ) := DiscreteTopology.topologicalRing
    let _pQ : PolishSpace (TauCeti.ForcedDiscrete ℚ) :=
      Descriptive.polishSpace_of_countable_discrete (TauCeti.ForcedDiscrete ℚ)
    have hcomp : ∀ χ : Additive (PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
        TopologicalAddGroup.IsCompactElement χ :=
      fun χ ↦ TopologicalAddGroup.isCompactElement_of_compactSpace χ
    have htwo : (2 : TauCeti.ForcedDiscrete ℚ) ≠ 0 := by
      change (2 : ℚ) ≠ 0
      norm_num
    let a₂' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ a₂
    let a₃' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ a₃
    let b₂' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ b₂
    let b₃' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ b₃
    have ha₂' : a₂' ≠ 0 := ha₂
    have ha₃' : a₃' ≠ 0 := ha₃
    have hb₂' : b₂' ≠ 0 := hb₂
    have hb₃' : b₃' ≠ 0 := hb₃
    have hdet' : a₂' * b₃' ≠ a₃' * b₂' := hdet
    have heq' : IdentDistrib
        (fun ω ↦ (linearForm₁ a₂' a₃' ξ ω, linearForm₂ b₂' b₃' ξ ω))
        (fun ω' ↦ (linearForm₁ a₂' a₃' η ω', linearForm₂ b₂' b₃' η ω')) P P' := heq
    exact lca_linearForms_of_det_ne hcomp htwo ha₂' ha₃' hb₂' hb₃' hdet'
      hξ_indep hξ_meas hξ_nz hη_indep hη_meas hη_nz heq'
  · exact theorem_4_3_of_real_cond P P' ha₂ ha₃ hb₂ hb₃ ξ η hξ_indep hη_indep
      hξ_meas hη_meas hξ_nz hη_nz hξ_id hη_id
      (Or.inl ⟨by exact_mod_cast hdet, by exact_mod_cast habs⟩) heq
  · exact theorem_4_3_of_real_cond P P' ha₂ ha₃ hb₂ hb₃ ξ η hξ_indep hη_indep
      hξ_meas hη_meas hξ_nz hη_nz hξ_id hη_id
      (Or.inr ⟨by exact_mod_cast hdet, by exact_mod_cast ha_eq⟩) heq

/-- In the boundary case `a₂ * b₃ = a₃ * b₂` and `a₂ = -a₃` over `TauCeti.ForcedDiscrete ℚ`, the
joint distribution of `(ξ 0 + a₂ • ξ 1 + a₃ • ξ 2, b₂ • ξ 1 + b₃ • ξ 2 + ξ 3)` uniquely
determines the outer marginal distributions `P.map (ξ 0)` and `P.map (ξ 3)` without shift. -/
theorem remark_4_4_unique_marginals {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (a₂ a₃ b₂ b₃ : ℚ)
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂) (hneg : a₂ = -a₃)
    (ξ : Fin 4 → Ω → TauCeti.ForcedDiscrete ℚ)
    (η : Fin 4 → Ω' → TauCeti.ForcedDiscrete ℚ)
    (hξ_indep : iIndepFun ξ P) (hη_indep : iIndepFun η P')
    (hξ_meas : ∀ j, AEMeasurable (ξ j) P) (hη_meas : ∀ j, AEMeasurable (η j) P')
    (hξ_nz : ∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
      lcaCharFun (P.map (ξ j)) χ ≠ 0)
    (hη_nz : ∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
      lcaCharFun (P'.map (η j)) χ ≠ 0)
    (hξ_id : IdentDistrib (ξ 1) (ξ 2) P P)
    (hη_id : IdentDistrib (η 1) (η 2) P' P')
    (heq : IdentDistrib
      (fun ω ↦ (ξ 0 ω + a₂ • ξ 1 ω + a₃ • ξ 2 ω, b₂ • ξ 1 ω + b₃ • ξ 2 ω + ξ 3 ω))
      (fun ω' ↦ (η 0 ω' + a₂ • η 1 ω' + a₃ • η 2 ω', b₂ • η 1 ω' + b₃ • η 2 ω' + η 3 ω'))
      P P') :
    P'.map (η 0) = P.map (ξ 0) ∧ P'.map (η 3) = P.map (ξ 3) := by
  let ξℝ : Fin 4 → Ω → ℝ := fun j ω ↦ ιQ (ξ j ω)
  let ηℝ : Fin 4 → Ω' → ℝ := fun j ω' ↦ ιQ (η j ω')
  have hξℝ_indep : iIndepFun ξℝ P := hξ_indep.comp (fun _ ↦ ιQ) (fun _ ↦ ιQ_measurable)
  have hηℝ_indep : iIndepFun ηℝ P' := hη_indep.comp (fun _ ↦ ιQ) (fun _ ↦ ιQ_measurable)
  have hξℝ_meas : ∀ j, AEMeasurable (ξℝ j) P :=
    fun j ↦ ιQ_measurable.comp_aemeasurable (hξ_meas j)
  have hηℝ_meas : ∀ j, AEMeasurable (ηℝ j) P' :=
    fun j ↦ ιQ_measurable.comp_aemeasurable (hη_meas j)
  have hξℝ_nz : ∀ j y, charFun (P.map (ξℝ j)) y ≠ 0 := fun j y ↦ by
    rw [show P.map (ξℝ j) = P.map (fun ω ↦ ιQ (ξ j ω)) from rfl, charFun_map_ιQ (hξ_meas j) y]
    exact hξ_nz j (charOfReal y)
  have hηℝ_nz : ∀ j y, charFun (P'.map (ηℝ j)) y ≠ 0 := fun j y ↦ by
    rw [show P'.map (ηℝ j) = P'.map (fun ω' ↦ ιQ (η j ω')) from rfl,
      charFun_map_ιQ (hη_meas j) y]
    exact hη_nz j (charOfReal y)
  have hξℝ_id : IdentDistrib (ξℝ 1) (ξℝ 2) P P := hξ_id.comp ιQ_measurable
  have hηℝ_id : IdentDistrib (ηℝ 1) (ηℝ 2) P' P' := hη_id.comp ιQ_measurable
  have heqℝ : IdentDistrib
      (fun ω ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ξℝ ω,
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ξℝ ω))
      (fun ω' ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ηℝ ω',
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ηℝ ω')) P P' := by
    have h1 : (fun ω ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ξℝ ω,
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ξℝ ω)) =
        Prod.map ιQ ιQ ∘
          (fun ω ↦ (ξ 0 ω + a₂ • ξ 1 ω + a₃ • ξ 2 ω,
            b₂ • ξ 1 ω + b₃ • ξ 2 ω + ξ 3 ω)) := by
      ext ω <;> simp [realLinearForm₁_apply, realLinearForm₂_apply, ξℝ, map_add, ιQ_smul]
    have h2 : (fun ω' ↦ (realLinearForm₁ (a₂ : ℝ) (a₃ : ℝ) ηℝ ω',
        realLinearForm₂ (b₂ : ℝ) (b₃ : ℝ) ηℝ ω')) =
        Prod.map ιQ ιQ ∘
          (fun ω' ↦ (η 0 ω' + a₂ • η 1 ω' + a₃ • η 2 ω',
            b₂ • η 1 ω' + b₃ • η 2 ω' + η 3 ω')) := by
      ext ω' <;> simp [realLinearForm₁_apply, realLinearForm₂_apply, ηℝ, map_add, ιQ_smul]
    rw [h1, h2]
    exact heq.comp (ιQ_measurable.prodMap ιQ_measurable)
  obtain ⟨h0, h3⟩ := remark_2_3_unique_marginals P P' (a₂ : ℝ) (a₃ : ℝ) (b₂ : ℝ) (b₃ : ℝ)
    (Rat.cast_ne_zero.mpr ha₂) (Rat.cast_ne_zero.mpr ha₃)
    (Rat.cast_ne_zero.mpr hb₂) (Rat.cast_ne_zero.mpr hb₃)
    (by exact_mod_cast hdet) (by exact_mod_cast hneg)
    ξℝ ηℝ hξℝ_indep hηℝ_indep hξℝ_meas hηℝ_meas hξℝ_nz hηℝ_nz hξℝ_id hηℝ_id heqℝ
  refine ⟨ιQ_measurableEmbedding.map_injective ?_, ιQ_measurableEmbedding.map_injective ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable ιQ_measurable.aemeasurable (hη_meas 0),
      AEMeasurable.map_map_of_aemeasurable ιQ_measurable.aemeasurable (hξ_meas 0)]
    exact h0
  · rw [AEMeasurable.map_map_of_aemeasurable ιQ_measurable.aemeasurable (hη_meas 3),
      AEMeasurable.map_map_of_aemeasurable ιQ_measurable.aemeasurable (hξ_meas 3)]
    exact h3

private lemma lcaCharFun_poisson_discreteRat
    (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))) :
    let e : ℕ → TauCeti.ForcedDiscrete ℚ := fun n ↦ TauCeti.ForcedDiscrete.addEquiv ℚ (n : ℚ)
    lcaCharFun ((poissonMeasure 1).map e) χ =
      Complex.exp ((χ (Multiplicative.ofAdd (e 1)) : ℂ) - 1) := by
  intro e
  have he_meas : Measurable e := continuous_of_discreteTopology.measurable
  have hae : AEStronglyMeasurable
      (fun x : TauCeti.ForcedDiscrete ℚ ↦ (χ (Multiplicative.ofAdd x) : ℂ))
      ((poissonMeasure 1).map e) :=
    (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).aestronglyMeasurable
  rw [lcaCharFun_def, integral_map he_meas.aemeasurable hae, integral_poissonMeasure]
  let z : ℂ := (χ (Multiplicative.ofAdd (e 1)) : ℂ)
  have hterm : ∀ n : ℕ, (χ (Multiplicative.ofAdd (e n)) : ℂ) = z ^ n := fun n ↦ by
    induction n with
    | zero =>
      have h0 : e 0 = 0 := by simp [e]
      rw [h0, ofAdd_zero, map_one, Circle.coe_one, pow_zero]
    | succ n ih =>
      have hs : e (n + 1) = e n + e 1 := by
        simp [e, Nat.cast_add, map_add]
      rw [hs, ofAdd_add, map_mul, Circle.coe_mul, ih, pow_succ]
  trans (∑' n : ℕ, (Real.exp (-1) : ℂ) * (z ^ n / (Nat.factorial n : ℂ)))
  · refine tsum_congr fun n ↦ ?_
    rw [hterm n, Complex.real_smul]
    push_cast
    ring
  · rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq,
      ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one,
      ← Complex.exp_add]
    dsimp only [z]
    ring_nf

private lemma conv_eq_zero_imp_discreteRat
    {ρ₁ ρ₂ : Measure (TauCeti.ForcedDiscrete ℚ)} [IsProbabilityMeasure ρ₂]
    {s : Set (TauCeti.ForcedDiscrete ℚ)} (hs : MeasurableSet s) (hzero : (ρ₁ ∗ ρ₂) s = 0) :
    ∃ y : TauCeti.ForcedDiscrete ℚ,
      ∀ x₀ : TauCeti.ForcedDiscrete ℚ, y + x₀ ∈ s → ρ₁ {x₀} = 0 := by
  have hcomm : (ρ₂ ∗ ρ₁) s = 0 := by rwa [Measure.conv_comm]
  rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs)] at hcomm
  let F : TauCeti.ForcedDiscrete ℚ → ℝ≥0∞ :=
    fun y ↦ ∫⁻ x, s.indicator (1 : TauCeti.ForcedDiscrete ℚ → ℝ≥0∞) (y + x) ∂ρ₁
  have hF_meas : Measurable F :=
    Measurable.lintegral_prod_right
      (f := fun y x ↦ s.indicator (1 : TauCeti.ForcedDiscrete ℚ → ℝ≥0∞) (y + x))
      ((measurable_one.indicator hs).comp measurable_add)
  have hae : F =ᵐ[ρ₂] 0 := (lintegral_eq_zero_iff hF_meas).mp hcomm
  obtain ⟨y, hy⟩ := hae.exists
  refine ⟨y, fun x₀ hx₀ ↦ ?_⟩
  have hset : F y = ρ₁ ((y + ·) ⁻¹' s) := by
    dsimp only [F]
    have hind : (fun x ↦ s.indicator (1 : TauCeti.ForcedDiscrete ℚ → ℝ≥0∞) (y + x)) =
        ((y + ·) ⁻¹' s).indicator (1 : TauCeti.ForcedDiscrete ℚ → ℝ≥0∞) := by
      ext x
      by_cases hx : y + x ∈ s <;> simp [hx]
    rw [hind, lintegral_indicator_one (hs.preimage (measurable_const_add y))]
  have hle : ρ₁ {x₀} ≤ ρ₁ ((y + ·) ⁻¹' s) :=
    measure_mono (Set.singleton_subset_iff.mpr hx₀)
  rw [← hset, hy] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Boundary counterexample over `TauCeti.ForcedDiscrete ℚ` when `a₂ * b₃ = a₃ * b₂` and
`a₂ = -a₃`: there exist independent `TauCeti.ForcedDiscrete ℚ`-valued random variables `ξ` and
`η` with nowhere-vanishing characteristic functions, `ξ 1 =ᵈ ξ 2`, `η 1 =ᵈ η 2`, and identically
distributed linear-form pairs, while `η 1` (and `η 2`) is neither a shift nor a convolution factor
of `ξ 1` (or `ξ 2`). -/
theorem remark_4_4_counterexample {a₂ a₃ b₂ b₃ : ℚ}
    (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hdet : a₂ * b₃ = a₃ * b₂) (hneg : a₂ = -a₃) :
    ∃ (P P' : Measure (Fin 4 → TauCeti.ForcedDiscrete ℚ))
      (ξ η : Fin 4 → (Fin 4 → TauCeti.ForcedDiscrete ℚ) → TauCeti.ForcedDiscrete ℚ),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure P' ∧
      iIndepFun ξ P ∧
      iIndepFun η P' ∧
      (∀ j, AEMeasurable (ξ j) P) ∧
      (∀ j, AEMeasurable (η j) P') ∧
      (∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
        lcaCharFun (P.map (ξ j)) χ ≠ 0) ∧
      (∀ j (χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ))),
        lcaCharFun (P'.map (η j)) χ ≠ 0) ∧
      IdentDistrib (ξ 1) (ξ 2) P P ∧
      IdentDistrib (η 1) (η 2) P' P' ∧
      IdentDistrib
        (fun ω ↦ (ξ 0 ω + a₂ • ξ 1 ω + a₃ • ξ 2 ω, b₂ • ξ 1 ω + b₃ • ξ 2 ω + ξ 3 ω))
        (fun ω' ↦ (η 0 ω' + a₂ • η 1 ω' + a₃ • η 2 ω', b₂ • η 1 ω' + b₃ • η 2 ω' + η 3 ω'))
        P P' ∧
      (¬ ∃ α : TauCeti.ForcedDiscrete ℚ, P'.map (η 1) = (P.map (ξ 1)).map (· + α)) ∧
      (¬ ∃ α : TauCeti.ForcedDiscrete ℚ, P'.map (η 2) = (P.map (ξ 2)).map (· + α)) ∧
      (¬ ∃ ρ : Measure (TauCeti.ForcedDiscrete ℚ), IsProbabilityMeasure ρ ∧
        (P'.map (η 1) = P.map (ξ 1) ∗ ρ ∨ P.map (ξ 1) = P'.map (η 1) ∗ ρ)) := by
  let _fQ : Field (TauCeti.ForcedDiscrete ℚ) := inferInstanceAs (Field ℚ)
  let _trQ : IsTopologicalRing (TauCeti.ForcedDiscrete ℚ) := DiscreteTopology.topologicalRing
  let _pQ : PolishSpace (TauCeti.ForcedDiscrete ℚ) :=
    Descriptive.polishSpace_of_countable_discrete (TauCeti.ForcedDiscrete ℚ)
  let e : ℕ → TauCeti.ForcedDiscrete ℚ := fun n ↦ TauCeti.ForcedDiscrete.addEquiv ℚ (n : ℚ)
  have he_inj : Function.Injective e :=
    (TauCeti.ForcedDiscrete.addEquiv ℚ).injective.comp Nat.cast_injective
  have he_meas : Measurable e := continuous_of_discreteTopology.measurable
  let μ : Measure (TauCeti.ForcedDiscrete ℚ) := (poissonMeasure 1).map e
  let ν : Measure (TauCeti.ForcedDiscrete ℚ) := μ.map (fun x ↦ -x)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let m : Fin 4 → Measure (TauCeti.ForcedDiscrete ℚ) := fun _ ↦ μ
  let m' : Fin 4 → Measure (TauCeti.ForcedDiscrete ℚ) := fun i ↦ match i with
    | ⟨0, _⟩ => μ
    | ⟨1, _⟩ => ν
    | ⟨2, _⟩ => ν
    | ⟨3, _⟩ => μ
  have hm_prob : ∀ i : Fin 4, IsProbabilityMeasure (m i) := fun _ ↦ hμ_prob
  have hm'_prob : ∀ i : Fin 4, IsProbabilityMeasure (m' i) := fun i ↦ by
    fin_cases i <;> assumption
  let P : Measure (Fin 4 → TauCeti.ForcedDiscrete ℚ) := Measure.pi m
  let P' : Measure (Fin 4 → TauCeti.ForcedDiscrete ℚ) := Measure.pi m'
  let ξ : Fin 4 → (Fin 4 → TauCeti.ForcedDiscrete ℚ) → TauCeti.ForcedDiscrete ℚ := fun j ω ↦ ω j
  let η : Fin 4 → (Fin 4 → TauCeti.ForcedDiscrete ℚ) → TauCeti.ForcedDiscrete ℚ := fun j ω' ↦ ω' j
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP'_prob : IsProbabilityMeasure P' := inferInstance
  have hξ_indep : iIndepFun ξ P :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : TauCeti.ForcedDiscrete ℚ) ↦ x)
      (fun _ ↦ aemeasurable_id)
  have hη_indep : iIndepFun η P' :=
    iIndepFun_pi (X := fun (_ : Fin 4) (x : TauCeti.ForcedDiscrete ℚ) ↦ x)
      (fun _ ↦ aemeasurable_id)
  have hξ_meas : ∀ j, AEMeasurable (ξ j) P := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hη_meas : ∀ j, AEMeasurable (η j) P' := fun j ↦ (measurable_pi_apply j).aemeasurable
  have hP_map : ∀ j : Fin 4, P.map (ξ j) = m j :=
    fun j ↦ (measurePreserving_eval m j).map_eq
  have hP'_map : ∀ j : Fin 4, P'.map (η j) = m' j :=
    fun j ↦ (measurePreserving_eval m' j).map_eq
  have hcf_μ : ∀ χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ)),
      lcaCharFun μ χ ≠ 0 := fun χ ↦ by
    rw [show μ = (poissonMeasure 1).map e from rfl, lcaCharFun_poisson_discreteRat χ]
    exact Complex.exp_ne_zero _
  have hcf_ν_eq : ∀ χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ)),
      lcaCharFun ν χ = lcaCharFun μ χ⁻¹ := fun χ ↦ by
    have hae : AEStronglyMeasurable
        (fun x : TauCeti.ForcedDiscrete ℚ ↦ (χ (Multiplicative.ofAdd x) : ℂ)) ν :=
      (continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)).aestronglyMeasurable
    rw [lcaCharFun_def, lcaCharFun_def,
      show ν = μ.map (fun x : TauCeti.ForcedDiscrete ℚ ↦ -x) from rfl,
      integral_map measurable_neg.aemeasurable hae]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [ofAdd_neg]
  have hcf_ν : ∀ χ : PontryaginDual (Multiplicative (TauCeti.ForcedDiscrete ℚ)),
      lcaCharFun ν χ ≠ 0 := fun χ ↦ by
    rw [hcf_ν_eq χ]
    exact hcf_μ χ⁻¹
  have hξ_nz : ∀ j χ, lcaCharFun (P.map (ξ j)) χ ≠ 0 := fun j χ ↦ by
    rw [hP_map j]; exact hcf_μ χ
  have hη_nz : ∀ j χ, lcaCharFun (P'.map (η j)) χ ≠ 0 := fun j χ ↦ by
    rw [hP'_map j]
    fin_cases j
    · exact hcf_μ χ
    · exact hcf_ν χ
    · exact hcf_ν χ
    · exact hcf_μ χ
  have hξ_id : IdentDistrib (ξ 1) (ξ 2) P P :=
    ⟨hξ_meas 1, hξ_meas 2, by rw [hP_map 1, hP_map 2]⟩
  have hη_id : IdentDistrib (η 1) (η 2) P' P' :=
    ⟨hη_meas 1, hη_meas 2, by rw [hP'_map 1, hP'_map 2]⟩
  have heq_forms : IdentDistrib
      (fun ω ↦ (ξ 0 ω + a₂ • ξ 1 ω + a₃ • ξ 2 ω, b₂ • ξ 1 ω + b₃ • ξ 2 ω + ξ 3 ω))
      (fun ω' ↦ (η 0 ω' + a₂ • η 1 ω' + a₃ • η 2 ω', b₂ • η 1 ω' + b₃ • η 2 ω' + η 3 ω'))
      P P' := by
    let a₂' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ a₂
    let a₃' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ a₃
    let b₂' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ b₂
    let b₃' : TauCeti.ForcedDiscrete ℚ := TauCeti.ForcedDiscrete.addEquiv ℚ b₃
    change IdentDistrib
      (fun ω ↦ (linearForm₁ a₂' a₃' ξ ω, linearForm₂ b₂' b₃' ξ ω))
      (fun ω' ↦ (linearForm₁ a₂' a₃' η ω', linearForm₂ b₂' b₃' η ω')) P P'
    rw [identDistrib_linearForms_iff hξ_indep hξ_meas hη_indep hη_meas]
    intro χ₁ χ₂
    rw [hP_map 0, hP_map 1, hP_map 2, hP_map 3,
      hP'_map 0, hP'_map 1, hP'_map 2, hP'_map 3]
    change lcaCharFun μ χ₁ * lcaCharFun μ (dualMul a₂' χ₁ * dualMul b₂' χ₂) *
        lcaCharFun μ (dualMul a₃' χ₁ * dualMul b₃' χ₂) * lcaCharFun μ χ₂ =
      lcaCharFun μ χ₁ * lcaCharFun ν (dualMul a₂' χ₁ * dualMul b₂' χ₂) *
        lcaCharFun ν (dualMul a₃' χ₁ * dualMul b₃' χ₂) * lcaCharFun μ χ₂
    have ha_inv : a₃ / a₂ = -1 := (div_eq_iff ha₂).mpr (by linarith)
    have hb_div : b₂ / b₃ = -1 := by
      rw [div_eq_iff hb₃, neg_one_mul]
      have hsum : a₃ * (b₂ + b₃) = 0 := by linear_combination -hdet + b₃ * hneg
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left ha₃)
    have hb_inv : b₃ / b₂ = -1 := by
      rw [← inv_div b₂ b₃, hb_div, inv_neg, inv_one]
    have ha'_neg : a₃' = -a₂' := by
      change a₃ = -a₂
      calc a₃ = (a₃ / a₂) * a₂ := (div_mul_cancel₀ a₃ ha₂).symm
        _ = (-1) * a₂ := by rw [ha_inv]
        _ = -a₂ := by ring
    have hb'_neg : b₃' = -b₂' := by
      change b₃ = -b₂
      calc b₃ = (b₃ / b₂) * b₂ := (div_mul_cancel₀ b₃ hb₂).symm
        _ = (-1) * b₂ := by rw [hb_inv]
        _ = -b₂ := by ring
    let ψ := dualMul a₂' χ₁ * dualMul b₂' χ₂
    have hψ_inv : dualMul a₃' χ₁ * dualMul b₃' χ₂ = ψ⁻¹ := by
      rw [ha'_neg, hb'_neg, dualMul_neg, dualMul_neg, mul_inv]
    change lcaCharFun μ χ₁ * lcaCharFun μ ψ * lcaCharFun μ (dualMul a₃' χ₁ * dualMul b₃' χ₂) *
        lcaCharFun μ χ₂ =
      lcaCharFun μ χ₁ * lcaCharFun ν ψ * lcaCharFun ν (dualMul a₃' χ₁ * dualMul b₃' χ₂) *
        lcaCharFun μ χ₂
    rw [hψ_inv, hcf_ν_eq ψ, hcf_ν_eq ψ⁻¹, inv_inv]
    ring
  have hμ_atom : ∀ n : ℕ, 0 < μ {e n} := fun n ↦ by
    rw [show μ = (poissonMeasure 1).map e from rfl,
      Measure.map_apply he_meas (measurableSet_singleton (e n))]
    have hpre : e ⁻¹' {e n} = {n} := by
      ext k
      exact he_inj.eq_iff
    rw [hpre, poissonMeasure_singleton 1 n, ENNReal.ofReal_pos]
    positivity
  let Spos : Set (TauCeti.ForcedDiscrete ℚ) :=
    {x | (0 : ℚ) < (TauCeti.ForcedDiscrete.addEquiv ℚ).symm x}
  let Sneg : Set (TauCeti.ForcedDiscrete ℚ) :=
    {x | (TauCeti.ForcedDiscrete.addEquiv ℚ).symm x < 0}
  have hSpos_meas : MeasurableSet Spos := (Set.to_countable Spos).measurableSet
  have hSneg_meas : MeasurableSet Sneg := (Set.to_countable Sneg).measurableSet
  have hμ_neg_zero : μ Sneg = 0 := by
    rw [show μ = (poissonMeasure 1).map e from rfl, Measure.map_apply he_meas hSneg_meas]
    have hemp : e ⁻¹' Sneg = ∅ := by
      ext n
      simp [Sneg, e]
    rw [hemp, measure_empty]
  have hν_pos_zero : ν Spos = 0 := by
    rw [show ν = μ.map (fun x ↦ -x) from rfl, Measure.map_apply measurable_neg hSpos_meas]
    have hemp : (fun x ↦ -x) ⁻¹' Spos = Sneg := by
      ext x
      simp [Spos, Sneg]
    rw [hemp, hμ_neg_zero]
  have hnot_conv : ¬ ∃ ρ : Measure (TauCeti.ForcedDiscrete ℚ), IsProbabilityMeasure ρ ∧
      (P'.map (η 1) = P.map (ξ 1) ∗ ρ ∨ P.map (ξ 1) = P'.map (η 1) ∗ ρ) := by
    rintro ⟨ρ, hρ_prob, hconv | hconv⟩
    · rw [hP'_map 1, hP_map 1] at hconv
      have hzero : (μ ∗ ρ) Spos = 0 := by rw [← hconv]; exact hν_pos_zero
      obtain ⟨y, hy⟩ := conv_eq_zero_imp_discreteRat hSpos_meas hzero
      obtain ⟨n, hn⟩ := exists_nat_gt (-((TauCeti.ForcedDiscrete.addEquiv ℚ).symm y))
      have hmem : y + e n ∈ Spos := by
        simp only [Spos, Set.mem_ofPred_eq, map_add, AddEquiv.symm_apply_apply, e]
        linarith
      exact (hμ_atom n).ne' (hy (e n) hmem)
    · rw [hP'_map 1, hP_map 1] at hconv
      have hzero : (ν ∗ ρ) Sneg = 0 := by rw [← hconv]; exact hμ_neg_zero
      obtain ⟨y, hy⟩ := conv_eq_zero_imp_discreteRat hSneg_meas hzero
      obtain ⟨n, hn⟩ := exists_nat_gt ((TauCeti.ForcedDiscrete.addEquiv ℚ).symm y)
      have hmem : y + (-e n) ∈ Sneg := by
        simp only [Sneg, Set.mem_ofPred_eq, map_add, map_neg, AddEquiv.symm_apply_apply, e]
        linarith
      have hν_atom : 0 < ν {-e n} := by
        rw [show ν = μ.map (fun x ↦ -x) from rfl,
          Measure.map_apply measurable_neg (measurableSet_singleton (-e n))]
        have hpre : (fun x : TauCeti.ForcedDiscrete ℚ ↦ -x) ⁻¹' {-e n} = {e n} := by
          ext x
          simp
        rw [hpre]
        exact hμ_atom n
      exact hν_atom.ne' (hy (-e n) hmem)
  have hnot_shift₁ : ¬ ∃ α : TauCeti.ForcedDiscrete ℚ,
      P'.map (η 1) = (P.map (ξ 1)).map (· + α) := by
    rintro ⟨α, hα⟩
    refine hnot_conv ⟨Measure.dirac α, Measure.dirac.isProbabilityMeasure, Or.inl ?_⟩
    rw [Measure.conv_dirac]
    exact hα
  have hnot_shift₂ : ¬ ∃ α : TauCeti.ForcedDiscrete ℚ,
      P'.map (η 2) = (P.map (ξ 2)).map (· + α) := by
    rintro ⟨α, hα⟩
    rw [hP'_map 2, hP_map 2] at hα
    exact hnot_shift₁ ⟨α, by simpa [hP'_map 1, hP_map 1] using hα⟩
  exact ⟨P, P', ξ, η, hP_prob, hP'_prob, hξ_indep, hη_indep, hξ_meas, hη_meas,
    hξ_nz, hη_nz, hξ_id, hη_id, heq_forms, hnot_shift₁, hnot_shift₂, hnot_conv⟩

end DiscreteRational

end Papers.arxiv_2404_10916

end
