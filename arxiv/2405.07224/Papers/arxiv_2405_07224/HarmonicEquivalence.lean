module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07224.PotentialCharacterization
public import Papers.arxiv_2405_07224.ShahDivergenceFormula

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Equivalence of Harmonic and Incompressible Games

This module formalizes the first part of Theorem `thm:harmonic` (`Body/Results.tex:46-50`,
`Appendix/App-Incompressible.tex:161-221`): the Shahshahani divergence of the effective replicator
field equals $\frac{1}{2}$ times the multilinear extension of the harmonic residual
(`eq:shah-divergence-repfield-multilinear`), so a finite game is harmonic if and only if it is
Shahshahani-incompressible (and equivalently, if and only if `TauCeti.Manifold.divergence` of the
lifted effective replicator field vanishes identically on `TauCeti.WithMetric (effProdShahMetric)`).

## Main declarations

- `Papers.arxiv_2405_07224.multilinearExt_harmonicResidual_eq`: Equation
  `eq:shah-divergence-repfield-multilinear`.
- `Papers.arxiv_2405_07224.isHarmonicGame_iff_isIncompressibleGame`: Theorem `thm:harmonic`
  (first equivalence).
- `Papers.arxiv_2405_07224.isHarmonicGame_iff_tauCeti_divergence_zero`: intrinsic Riemannian
  formulation using `TauCeti.Manifold.divergence`.
- `Papers.arxiv_2405_07224.isIncompressibleGame_iff_base_change`: independence of base profile.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Manifold

section HarmonicIncompressibleEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

omit [∀ i, DecidableEq (A i)] in
private theorem harmonicResidual_eq (u : ι → (∀ j, A j) → ℝ) (a : ∀ j, A j) :
    harmonicResidual u a =
      ∑ i : ι, ((∑ b : A i, u i (Function.update a i b)) - (Fintype.card (A i) : ℝ) * u i a) :=
  rfl

/-- Multilinear evaluation of `harmonicResidual u` on any weight profile whose player marginals
sum to `1`. -/
theorem multilinearExt_harmonicResidual_of_sum_eq_one (u : ι → (∀ j, A j) → ℝ)
    {x : Weights ι A} (hx : ∀ i, ∑ a : A i, x i a = 1) :
    multilinearExt (harmonicResidual u) x =
      ∑ i : ι, ∑ a : A i, (payoffField u x i a - GameTheory.multilinearPayoff u i x) := by
  rw [multilinearExt_def]
  simp_rw [harmonicResidual_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm (a : ∀ j, A j) :
      ((∑ b : A i, u i (Function.update a i b)) - (Fintype.card (A i) : ℝ) * u i a) *
          ∏ j : ι, x j (a j) =
        (∑ b : A i, u i (Function.update a i b) * ∏ j : ι, x j (a j)) -
          (Fintype.card (A i) : ℝ) * (u i a * ∏ j : ι, x j (a j)) := by
    rw [sub_mul, Finset.sum_mul, mul_assoc]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ b : A i, ∑ a : ∀ j, A j, u i (Function.update a i b) * ∏ j : ι, x j (a j)) =
      ∑ b : A i, payoffField u x i b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hm := multilinearExt_update_eq_sum_mul_payoffField u i b x
    rw [multilinearExt_def, hx i, one_mul] at hm
    exact hm
  have h2 : (∑ a : ∀ j, A j, u i a * ∏ j : ι, x j (a j)) =
      GameTheory.multilinearPayoff u i x := by
    rw [multilinearPayoff_eq_multilinearExt, multilinearExt_def]
  rw [h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Equation `eq:shah-divergence-repfield-multilinear`** (`App-Incompressible.tex:188-220`):
the Shahshahani divergence of `effRepField u a₀` equals $\frac{1}{2}$ times the multilinear
extension of `harmonicResidual u`. -/
theorem multilinearExt_harmonicResidual_eq (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {xe : EffWeights A a₀} (hxe : xe ∈ openCornerOfCube a₀) :
    shahDiv a₀ (effRepField u a₀) xe =
      (1 / 2 : ℝ) * multilinearExt (harmonicResidual u) (iotaZero a₀ xe) := by
  rw [shahDiv_effRepField_eq u a₀ hxe,
    multilinearExt_harmonicResidual_of_sum_eq_one u (sum_iotaZero_eq_one a₀ xe)]

/-- **Theorem `thm:harmonic` (Equivalence of harmonic and incompressible games)**
(`Body/Results.tex:46-50`, `App-Incompressible.tex:171-221`): a finite normal-form game is
harmonic if and only if it is incompressible relative to the Shahshahani metric. -/
theorem isHarmonicGame_iff_isIncompressibleGame (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsHarmonicGame u ↔ IsIncompressibleGame u a₀ := by
  rw [isHarmonicGame_iff_harmonicResidual_eq_zero, multilinearExt_eq_zero_iff_interior,
    isIncompressibleGame_iff]
  constructor
  · intro h xe hxe
    rw [multilinearExt_harmonicResidual_eq u a₀ hxe,
      h (iotaZero a₀ xe) ((iotaZero_mem_interiorSimplexWeights_iff a₀ xe).mpr hxe), mul_zero]
  · intro h x hx
    have hpi : piZero a₀ x ∈ openCornerOfCube a₀ := piZero_mem_openCornerOfCube_of_mem a₀ hx
    have h0 := h (piZero a₀ x) hpi
    rw [multilinearExt_harmonicResidual_eq u a₀ hpi,
      iotaZero_piZero_eq_self a₀ fun i ↦ (hx i).2] at h0
    linarith

/-- Intrinsic manifold characterization of harmonicity via `TauCeti.Manifold.divergence` of
`liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)` on
`TauCeti.WithMetric (effProdShahMetric a₀)`. -/
theorem isHarmonicGame_iff_tauCeti_divergence_zero (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsHarmonicGame u ↔
      ∀ z : TauCeti.WithMetric (effProdShahMetric a₀),
        TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
          (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) z = 0 := by
  rw [isHarmonicGame_iff_isIncompressibleGame u a₀, isIncompressibleGame_iff]
  constructor
  · intro h z
    rw [tauCeti_divergence_effRepField_eq_shahDiv u a₀ z]
    exact h z.ofWithMetric.1 z.ofWithMetric.2
  · intro h xe hxe
    have hz := h (TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨xe, hxe⟩)
    rwa [tauCeti_divergence_effRepField_eq_shahDiv u a₀] at hz

theorem isIncompressibleGame_iff_tauCeti_divergence_zero (u : ι → (∀ j, A j) → ℝ)
    (a₀ : ∀ i, A i) :
    IsIncompressibleGame u a₀ ↔
      ∀ z : TauCeti.WithMetric (effProdShahMetric a₀),
        TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
          (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) z = 0 :=
  (isHarmonicGame_iff_isIncompressibleGame u a₀).symm.trans
    (isHarmonicGame_iff_tauCeti_divergence_zero u a₀)

theorem isIncompressibleGame_iff_base_change (u : ι → (∀ j, A j) → ℝ) (a₀ a₁ : ∀ i, A i) :
    IsIncompressibleGame u a₀ ↔ IsIncompressibleGame u a₁ :=
  (isHarmonicGame_iff_isIncompressibleGame u a₀).symm.trans
    (isHarmonicGame_iff_isIncompressibleGame u a₁)

theorem isIncompressibleGame_iff_of_isStrategicallyEquivalent {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsStrategicallyEquivalent u u') (a₀ : ∀ i, A i) :
    IsIncompressibleGame u a₀ ↔ IsIncompressibleGame u' a₀ := by
  simp only [← isHarmonicGame_iff_isIncompressibleGame]
  exact isHarmonicGame_iff_of_isStrategicallyEquivalent h

theorem IsIncompressibleGame.zero (a₀ : ∀ i, A i) :
    IsIncompressibleGame (fun (_ : ι) (_ : ∀ j, A j) ↦ (0 : ℝ)) a₀ :=
  (isHarmonicGame_iff_isIncompressibleGame _ a₀).mp IsHarmonicGame.zero

theorem IsIncompressibleGame.add {u₁ u₂ : ι → (∀ j, A j) → ℝ} {a₀ : ∀ i, A i}
    (h₁ : IsIncompressibleGame u₁ a₀) (h₂ : IsIncompressibleGame u₂ a₀) :
    IsIncompressibleGame (fun i a ↦ u₁ i a + u₂ i a) a₀ :=
  (isHarmonicGame_iff_isIncompressibleGame _ a₀).mp
    (((isHarmonicGame_iff_isIncompressibleGame _ a₀).mpr h₁).add
      ((isHarmonicGame_iff_isIncompressibleGame _ a₀).mpr h₂))

theorem IsIncompressibleGame.smul (c : ℝ) {u : ι → (∀ j, A j) → ℝ} {a₀ : ∀ i, A i}
    (h : IsIncompressibleGame u a₀) :
    IsIncompressibleGame (fun i a ↦ c * u i a) a₀ :=
  (isHarmonicGame_iff_isIncompressibleGame _ a₀).mp
    (((isHarmonicGame_iff_isIncompressibleGame _ a₀).mpr h).smul c)

theorem IsIncompressibleGame.neg {u : ι → (∀ j, A j) → ℝ} {a₀ : ∀ i, A i}
    (h : IsIncompressibleGame u a₀) :
    IsIncompressibleGame (fun i a ↦ -u i a) a₀ :=
  (isHarmonicGame_iff_isIncompressibleGame _ a₀).mp
    (((isHarmonicGame_iff_isIncompressibleGame _ a₀).mpr h).neg)

theorem IsIncompressibleGame.sub {u₁ u₂ : ι → (∀ j, A j) → ℝ} {a₀ : ∀ i, A i}
    (h₁ : IsIncompressibleGame u₁ a₀) (h₂ : IsIncompressibleGame u₂ a₀) :
    IsIncompressibleGame (fun i a ↦ u₁ i a - u₂ i a) a₀ :=
  (isHarmonicGame_iff_isIncompressibleGame _ a₀).mp
    (((isHarmonicGame_iff_isIncompressibleGame _ a₀).mpr h₁).sub
      ((isHarmonicGame_iff_isIncompressibleGame _ a₀).mpr h₂))

end HarmonicIncompressibleEquivalence

end Papers.arxiv_2405_07224
