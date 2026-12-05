module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v1), https://arxiv.org/abs/2407.01451v1, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.RBMAnsatz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Tactic.Ring

/-!
# Rescaled Vertex Weights, Criteria System, and Torus Product Lemmas

This module provides the rescaled vertex weight formulation, the seven-equation vertex criteria
system `VertexCriteriaSystem` (Equations (38)–(44), Appendix B), and the active-region torus
product lemmas used to derive Selected Configurations 1–5 and the Extra Configuration (Figures 4
and 10–16) directly from `IsToricGroundState` in Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v1`), under standard Lean axioms.

## Main declarations

- `vertexPhaseA`, `vertexPhaseAPos`, `vertexPhaseANeg`, `rescaledVertexParams`: rescaled vertex
  weights $(b_v, w_{v,j}) = i(b, w_j)$ and phase factors $A = \cos(\sum_j w_j)$,
  $A_+ = \cos(b + \sum_j w_j)$, $A_- = \cos(b - \sum_j w_j)$ (Figure 10, Equation (38)).
- `VertexCriteriaSystem`, `selectedConfig45_implies_criteria23_24_25`: the independent vertex
  cosine equations for $b_v = 0$ (Equations (38)–(44)).
- `frrbmWave_rescaled_configS1_ne_zero_iff`: non-vanishing criterion $A_- \neq 0$ for the
  reference configuration $S_1$.
- `activeVertexProd_eq_of_isToricGroundState`, `activeThreeBandProd_eq_of_isToricGroundState`:
  exact torus vertex-flip amplitude product identities isolating the local active support $R$
  around a flipped vertex subset $U$.
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-! ### Rescaled Vertex Weights and Phase Factors (Figure 10, Equation (38)) -/

/-- The fundamental vertex phase factor $A := \cos(w_1 + w_2 + w_3 + w_4)$ (Equation (38)). -/
noncomputable def vertexPhaseA (w : Fin 4 → ℂ) : ℂ :=
  Complex.cos (w 0 + w 1 + w 2 + w 3)

@[simp]
lemma vertexPhaseA_def (w : Fin 4 → ℂ) :
    vertexPhaseA w = Complex.cos (w 0 + w 1 + w 2 + w 3) := by
  unfold vertexPhaseA; rfl

/-- All-$+1$ vertex phase factor $A_+ := \cos(b + w_1 + w_2 + w_3 + w_4)$ for bias
$b \in \mathbb{C}$ (Appendix B). -/
noncomputable def vertexPhaseAPos (b : ℂ) (w : Fin 4 → ℂ) : ℂ :=
  Complex.cos (b + w 0 + w 1 + w 2 + w 3)

@[simp]
lemma vertexPhaseAPos_def (b : ℂ) (w : Fin 4 → ℂ) :
    vertexPhaseAPos b w = Complex.cos (b + w 0 + w 1 + w 2 + w 3) := by
  unfold vertexPhaseAPos; rfl

lemma vertexPhaseAPos_zero (w : Fin 4 → ℂ) :
    vertexPhaseAPos 0 w = vertexPhaseA w := by
  simp [vertexPhaseAPos, vertexPhaseA]

/-- All-$-1$ vertex phase factor $A_- := \cos(b - w_1 - w_2 - w_3 - w_4)$ on the uniform
black-dot configuration $S_1$ of Figures 11–16. -/
noncomputable def vertexPhaseANeg (b : ℂ) (w : Fin 4 → ℂ) : ℂ :=
  Complex.cos (b - w 0 - w 1 - w 2 - w 3)

@[simp]
lemma vertexPhaseANeg_def (b : ℂ) (w : Fin 4 → ℂ) :
    vertexPhaseANeg b w = Complex.cos (b - w 0 - w 1 - w 2 - w 3) := by
  unfold vertexPhaseANeg; rfl

lemma vertexPhaseANeg_zero (w : Fin 4 → ℂ) :
    vertexPhaseANeg 0 w = vertexPhaseA w := by
  rw [vertexPhaseANeg_def, vertexPhaseA_def]
  rw [show 0 - w 0 - w 1 - w 2 - w 3 = -(w 0 + w 1 + w 2 + w 3) by ring, Complex.cos_neg]

/-- FRRBM parameter set with rescaled vertex parameters $(b_v, w_{v,j}) = i(b, w_j)$ and
isotropic face parameters $(a, b_f, w_{f,j}) = (0, 0, \frac{\pi}{4}i)$. -/
noncomputable def rescaledVertexParams (b : ℂ) (w : Fin 4 → ℂ) : FRRBMParams where
  a := 0
  bv := Complex.I * b
  wv := fun j ↦ Complex.I * w j
  bf := 0
  wf := fun _ ↦ (Real.pi / 4 : ℂ) * Complex.I

@[simp]
lemma rescaledVertexParams_a (b : ℂ) (w : Fin 4 → ℂ) :
    (rescaledVertexParams b w).a = 0 := by unfold rescaledVertexParams; rfl

@[simp]
lemma rescaledVertexParams_bv (b : ℂ) (w : Fin 4 → ℂ) :
    (rescaledVertexParams b w).bv = Complex.I * b := by unfold rescaledVertexParams; rfl

@[simp]
lemma rescaledVertexParams_wv (b : ℂ) (w : Fin 4 → ℂ) (j : Fin 4) :
    (rescaledVertexParams b w).wv j = Complex.I * w j := by unfold rescaledVertexParams; rfl

@[simp]
lemma rescaledVertexParams_bf (b : ℂ) (w : Fin 4 → ℂ) :
    (rescaledVertexParams b w).bf = 0 := by unfold rescaledVertexParams; rfl

@[simp]
lemma rescaledVertexParams_wf (b : ℂ) (w : Fin 4 → ℂ) (j : Fin 4) :
    (rescaledVertexParams b w).wf j = (Real.pi / 4 : ℂ) * Complex.I := by
  unfold rescaledVertexParams; rfl

/-! ### Selected Configuration Equations (Equations (38)–(44)) -/

/-- The system of independent equations for $b_v = 0$ extracted from Selected Configurations 1–5
(Equations (38)–(44) in Appendix B). -/
def VertexCriteriaSystem (w : Fin 4 → ℂ) : Prop :=
  vertexPhaseA w ≠ 0 ∧
  Complex.cos (-w 0 + w 1 + w 2 + w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 - w 2 + w 3) * Complex.cos (w 0 + w 1 + w 2 - w 3) =
    (vertexPhaseA w) ^ 4 ∧
  Complex.cos (-w 0 - w 1 + w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 ∧
  Complex.cos (w 0 - w 1 - w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 ∧
  Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 = (vertexPhaseA w) ^ 2 ∧
  Complex.cos (w 0 - w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 + w 2 - w 3) ^ 2 =
    (vertexPhaseA w) ^ 4 ∧
  Complex.cos (-w 0 + w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 - w 2 + w 3) ^ 2 =
    (vertexPhaseA w) ^ 4

/-- Definitional expansion of `VertexCriteriaSystem`. -/
lemma vertexCriteriaSystem_def (w : Fin 4 → ℂ) :
    VertexCriteriaSystem w ↔
      vertexPhaseA w ≠ 0 ∧
      Complex.cos (-w 0 + w 1 + w 2 + w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
          Complex.cos (w 0 + w 1 - w 2 + w 3) * Complex.cos (w 0 + w 1 + w 2 - w 3) =
        (vertexPhaseA w) ^ 4 ∧
      Complex.cos (-w 0 - w 1 + w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 ∧
      Complex.cos (w 0 - w 1 - w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 2 ∧
      Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 = (vertexPhaseA w) ^ 2 ∧
      Complex.cos (w 0 - w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 + w 2 - w 3) ^ 2 =
        (vertexPhaseA w) ^ 4 ∧
      Complex.cos (-w 0 + w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 - w 2 + w 3) ^ 2 =
        (vertexPhaseA w) ^ 4 :=
  Iff.rfl

/-- Derivation of Equations (42), (43), and (44) from Equation (39) and the two three-factor
equations of Selected Configurations 4 and 5 (Figures 14–15, Appendix B). -/
theorem selectedConfig45_implies_criteria23_24_25 {w : Fin 4 → ℂ}
    (hA : vertexPhaseA w ≠ 0)
    (h20 : Complex.cos (-w 0 + w 1 + w 2 + w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 - w 2 + w 3) * Complex.cos (w 0 + w 1 + w 2 - w 3) =
      (vertexPhaseA w) ^ 4)
    (h4 : Complex.cos (-w 0 + w 1 - w 2 + w 3) * Complex.cos (-w 0 + w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 - w 2 + w 3) = (vertexPhaseA w) ^ 3)
    (h5 : Complex.cos (w 0 - w 1 + w 2 - w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 + w 2 - w 3) = (vertexPhaseA w) ^ 3) :
    Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 = (vertexPhaseA w) ^ 2 ∧
    Complex.cos (w 0 - w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 + w 2 - w 3) ^ 2 =
      (vertexPhaseA w) ^ 4 ∧
    Complex.cos (-w 0 + w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 - w 2 + w 3) ^ 2 =
      (vertexPhaseA w) ^ 4 := by
  have hneg : Complex.cos (-w 0 + w 1 - w 2 + w 3) = Complex.cos (w 0 - w 1 + w 2 - w 3) := by
    rw [show -w 0 + w 1 - w 2 + w 3 = -(w 0 - w 1 + w 2 - w 3) by ring, Complex.cos_neg]
  have h23 : Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 = (vertexPhaseA w) ^ 2 := by
    have hprod : Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 * (vertexPhaseA w) ^ 4 =
        (vertexPhaseA w) ^ 2 * (vertexPhaseA w) ^ 4 := by
      calc
        Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 * (vertexPhaseA w) ^ 4
          = Complex.cos (w 0 - w 1 + w 2 - w 3) ^ 2 *
              (Complex.cos (-w 0 + w 1 + w 2 + w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
                Complex.cos (w 0 + w 1 - w 2 + w 3) * Complex.cos (w 0 + w 1 + w 2 - w 3)) := by
              rw [h20]
        _ = (Complex.cos (-w 0 + w 1 - w 2 + w 3) * Complex.cos (-w 0 + w 1 + w 2 + w 3) *
              Complex.cos (w 0 + w 1 - w 2 + w 3)) *
            (Complex.cos (w 0 - w 1 + w 2 - w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
              Complex.cos (w 0 + w 1 + w 2 - w 3)) := by rw [hneg]; ring
        _ = (vertexPhaseA w) ^ 3 * (vertexPhaseA w) ^ 3 := by rw [h4, h5]
        _ = (vertexPhaseA w) ^ 2 * (vertexPhaseA w) ^ 4 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 4 hA) hprod
  have h24 : Complex.cos (w 0 - w 1 + w 2 + w 3) ^ 2 *
      Complex.cos (w 0 + w 1 + w 2 - w 3) ^ 2 = (vertexPhaseA w) ^ 4 := by
    have hsq := congr_arg (fun z : ℂ ↦ z ^ 2) h5
    have hsq' : (vertexPhaseA w) ^ 2 *
        (Complex.cos (w 0 - w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 + w 2 - w 3) ^ 2) =
        (vertexPhaseA w) ^ 2 * (vertexPhaseA w) ^ 4 := by
      calc
        (vertexPhaseA w) ^ 2 *
            (Complex.cos (w 0 - w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 + w 2 - w 3) ^ 2)
          = (Complex.cos (w 0 - w 1 + w 2 - w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
              Complex.cos (w 0 + w 1 + w 2 - w 3)) ^ 2 := by rw [← h23]; ring
        _ = ((vertexPhaseA w) ^ 3) ^ 2 := hsq
        _ = (vertexPhaseA w) ^ 2 * (vertexPhaseA w) ^ 4 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hA) hsq'
  have h25 : Complex.cos (-w 0 + w 1 + w 2 + w 3) ^ 2 *
      Complex.cos (w 0 + w 1 - w 2 + w 3) ^ 2 = (vertexPhaseA w) ^ 4 := by
    have hsq := congr_arg (fun z : ℂ ↦ z ^ 2) h4
    have hsq' : (vertexPhaseA w) ^ 2 *
        (Complex.cos (-w 0 + w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 - w 2 + w 3) ^ 2) =
        (vertexPhaseA w) ^ 2 * (vertexPhaseA w) ^ 4 := by
      calc
        (vertexPhaseA w) ^ 2 *
            (Complex.cos (-w 0 + w 1 + w 2 + w 3) ^ 2 * Complex.cos (w 0 + w 1 - w 2 + w 3) ^ 2)
          = (Complex.cos (-w 0 + w 1 - w 2 + w 3) * Complex.cos (-w 0 + w 1 + w 2 + w 3) *
              Complex.cos (w 0 + w 1 - w 2 + w 3)) ^ 2 := by rw [hneg, ← h23]; ring
        _ = ((vertexPhaseA w) ^ 3) ^ 2 := hsq
        _ = (vertexPhaseA w) ^ 2 * (vertexPhaseA w) ^ 4 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hA) hsq'
  exact ⟨h23, h24, h25⟩

/-! ### Active-Region Torus Amplitude Product Helpers -/

private lemma gammaVertex_rescaled (b : ℂ) (w : Fin 4 → ℂ) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaVertex (rescaledVertexParams b w) Lx Ly v S =
      2 * Complex.cos
        (b + w 0 * spinAtC S (vertexEdge1 v) + w 1 * spinAtC S (vertexEdge2 v) +
          w 2 * spinAtC S (vertexEdge3 v) + w 3 * spinAtC S (vertexEdge4 v)) := by
  rw [gammaVertex_def]; simp only [rescaledVertexParams_bv, rescaledVertexParams_wv]
  rw [show Complex.I * b + Complex.I * w 0 * spinAtC S (vertexEdge1 v) +
      Complex.I * w 1 * spinAtC S (vertexEdge2 v) + Complex.I * w 2 * spinAtC S (vertexEdge3 v) +
      Complex.I * w 3 * spinAtC S (vertexEdge4 v) =
      (b + w 0 * spinAtC S (vertexEdge1 v) + w 1 * spinAtC S (vertexEdge2 v) +
        w 2 * spinAtC S (vertexEdge3 v) + w 3 * spinAtC S (vertexEdge4 v)) * Complex.I by ring,
    Complex.cosh_mul_I]

private lemma gammaVertex_rescaled_configS1 (b : ℂ) (w : Fin 4 → ℂ) (Lx Ly : ℕ)
    [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) :
    gammaVertex (rescaledVertexParams b w) Lx Ly v (configS1 Lx Ly) =
      2 * vertexPhaseANeg b w := by
  rw [gammaVertex_rescaled]
  simp only [spinAtC_def, spinAt_def, configS1_apply, bitSpin_true, Complex.ofReal_neg,
    Complex.ofReal_one, mul_neg, mul_one, vertexPhaseANeg_def]
  congr 2

private lemma configS1_flux_free_vc (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (f : Fin Lx × Fin Ly) : faceFlux f (configS1 Lx Ly) = 1 := by
  rw [faceFlux_def]; simp [spinAt_def, configS1_apply]

private lemma prod_gammaFace_rescaled_eq_deng (b : ℂ) (w : Fin 4 → ℂ) (Lx Ly : ℕ)
    [NeZero Lx] [NeZero Ly] (S : SpinConfig Lx Ly) :
    (∏ f : Fin Lx × Fin Ly, gammaFace (rescaledVertexParams b w) Lx Ly f S) =
      ∏ f : Fin Lx × Fin Ly, gammaFace dengIsotropicParams Lx Ly f S :=
  Finset.prod_congr rfl fun f _ ↦ by simp [gammaFace_def]

private lemma prod_gammaVertex_deng_eq_vc (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) :
    (∏ v : Fin Lx × Fin Ly, gammaVertex dengIsotropicParams Lx Ly v S) =
      (2 : ℂ) ^ (Lx * Ly) := by
  have hvert (v : Fin Lx × Fin Ly) : gammaVertex dengIsotropicParams Lx Ly v S =
      2 * (spinAtC S (vertexEdge1 v) * spinAtC S (vertexEdge2 v) *
        spinAtC S (vertexEdge3 v) * spinAtC S (vertexEdge4 v)) := by
    rw [gammaVertex_def]
    simp only [dengIsotropicParams_bv, dengIsotropicParams_wv, zero_add, spinAtC_def, spinAt_def]
    rw [show
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ) =
        (((Real.pi / 2) * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v)))) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.cosh_mul_I]
    cases S (edgeEquiv Lx Ly (vertexEdge1 v)) <;>
      cases S (edgeEquiv Lx Ly (vertexEdge2 v)) <;>
      cases S (edgeEquiv Lx Ly (vertexEdge3 v)) <;>
      cases S (edgeEquiv Lx Ly (vertexEdge4 v)) <;>
      simp only [bitSpin_false, bitSpin_true] <;> norm_num <;>
      first | done | (ring_nf; rw [mul_comm (Real.pi : ℂ) 2, Complex.cos_two_pi])
  simp_rw [hvert, mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  have he13 : (∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge3 v)) =
      ∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge1 v) :=
    Fintype.prod_equiv (Equiv.prodCongr (Equiv.subRight (1 : Fin Lx)) (Equiv.refl _)) _ _
      fun v ↦ by simp [vertexEdge3_def, vertexEdge1_def, horizEdge_def]
  have he24 : (∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge2 v)) =
      ∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge4 v) :=
    Fintype.prod_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight (1 : Fin Ly))) _ _
      fun v ↦ by simp [vertexEdge2_def, vertexEdge4_def, vertEdge_def]
  have hsq (g : Fin Lx × Fin Ly → TorusEdge Lx Ly) :
      (∏ v, spinAtC S (g v)) * (∏ v, spinAtC S (g v)) = 1 := by
    rw [← Finset.prod_mul_distrib]; simp [spinAtC_def, ← Complex.ofReal_mul, spinAt_mul_self]
  rw [he13, he24]
  linear_combination (2 : ℂ) ^ (Lx * Ly) *
    ((∏ v, spinAtC S (vertexEdge4 v)) ^ 2 * hsq vertexEdge1 + hsq vertexEdge4)

private lemma prod_gammaFace_deng_eq_vc (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) (hflux : ∀ f, faceFlux f S = 1) :
    (∏ f : Fin Lx × Fin Ly, gammaFace dengIsotropicParams Lx Ly f S) =
      (-2 : ℂ) ^ (Lx * Ly) * (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) := by
  have h := frrbmWave_dengIsotropic_eq Lx Ly S
  rw [frrbmWave_def, dengIsotropicParams_a, zero_mul, Complex.exp_zero, one_mul,
    prod_gammaVertex_deng_eq_vc, ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hflux)),
    mul_assoc ((2 : ℂ) ^ (Lx * Ly))] at h
  exact mul_left_cancel₀ (pow_ne_zero (Lx * Ly) (by norm_num : (2 : ℂ) ≠ 0)) h

private lemma prod_bitSpin_vertexFlip_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (v₀ : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    (∏ i : Fin (numQubits Lx Ly), (bitSpin (vertexFlip v₀ S i) : ℂ)) =
      ∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ) := by
  rw [← Equiv.prod_comp (edgeEquiv Lx Ly) (fun i ↦ (bitSpin (vertexFlip v₀ S i) : ℂ)),
    ← Equiv.prod_comp (edgeEquiv Lx Ly) (fun i ↦ (bitSpin (S i) : ℂ))]
  have hterm (e : TorusEdge Lx Ly) :
      (bitSpin (vertexFlip v₀ S (edgeEquiv Lx Ly e)) : ℂ) =
        (if e ∈ vertexEdges v₀ then (-1 : ℂ) else 1) * (bitSpin (S (edgeEquiv Lx Ly e)) : ℂ) := by
    rw [vertexFlip_def, flipEdges_apply]
    by_cases he : e ∈ vertexEdges v₀ <;> cases S (edgeEquiv Lx Ly e) <;> simp [he]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hsign : (∏ e : TorusEdge Lx Ly, if e ∈ vertexEdges v₀ then (-1 : ℂ) else 1) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, vertexEdges_card hLx hLy v₀]; norm_num
  rw [hsign, one_mul]

private lemma frrbmWave_flipVertices_eq {W : FRRBMParams} {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hGS : IsToricGroundState Lx Ly (frrbmState W Lx Ly))
    (U : Finset (Fin Lx × Fin Ly)) (S : SpinConfig Lx Ly) :
    frrbmWave W Lx Ly (flipVertices Lx Ly U S) = frrbmWave W Lx Ly S := by
  classical
  have hflip :=
    (vertexOp_frrbmState_eq_self_iff W Lx Ly).mp ((isToricGroundState_iff Lx Ly).mp hGS).1
  induction U using Finset.induction_on with
  | empty => simp
  | @insert u U' hu ih =>
    rw [flipVertices_insert Lx Ly hu, hflip u (flipVertices Lx Ly U' S), ih]

private lemma prod_gammaFace_rescaled_flipVertices (b : ℂ) (w : Fin 4 → ℂ) (Lx Ly : ℕ)
    [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (U : Finset (Fin Lx × Fin Ly)) :
    (∏ f : Fin Lx × Fin Ly,
      gammaFace (rescaledVertexParams b w) Lx Ly f (flipVertices Lx Ly U (configS1 Lx Ly))) =
      ∏ f : Fin Lx × Fin Ly,
        gammaFace (rescaledVertexParams b w) Lx Ly f (configS1 Lx Ly) := by
  classical
  have hdata : ∀ V : Finset (Fin Lx × Fin Ly),
      (∀ f : Fin Lx × Fin Ly, faceFlux f (flipVertices Lx Ly V (configS1 Lx Ly)) = 1) ∧
      (∏ i : Fin (numQubits Lx Ly),
        (bitSpin (flipVertices Lx Ly V (configS1 Lx Ly) i) : ℂ)) =
        ∏ i : Fin (numQubits Lx Ly), (bitSpin (configS1 Lx Ly i) : ℂ) := by
    intro V
    induction V using Finset.induction_on with
    | empty =>
      refine ⟨fun f ↦ by rw [flipVertices_empty]; exact configS1_flux_free_vc Lx Ly f, ?_⟩
      rw [flipVertices_empty]
    | @insert u V' hu ih =>
      rw [flipVertices_insert Lx Ly hu]
      exact ⟨fun f ↦ by rw [faceFlux_vertexFlip hLx hLy, ih.1 f],
        (prod_bitSpin_vertexFlip_eq Lx Ly hLx hLy u _).trans ih.2⟩
  rw [prod_gammaFace_rescaled_eq_deng, prod_gammaFace_rescaled_eq_deng,
    prod_gammaFace_deng_eq_vc Lx Ly _ (hdata U).1,
    prod_gammaFace_deng_eq_vc Lx Ly _ (configS1_flux_free_vc Lx Ly), (hdata U).2]

private lemma prod_gammaFace_rescaled_configS1_ne_zero (b : ℂ) (w : Fin 4 → ℂ) (Lx Ly : ℕ)
    [NeZero Lx] [NeZero Ly] :
    (∏ f : Fin Lx × Fin Ly, gammaFace (rescaledVertexParams b w) Lx Ly f (configS1 Lx Ly)) ≠ 0 := by
  rw [prod_gammaFace_rescaled_eq_deng,
    prod_gammaFace_deng_eq_vc Lx Ly _ (configS1_flux_free_vc Lx Ly)]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  cases configS1 Lx Ly i <;> simp

/-- Characterization of when the reference configuration amplitude
`frrbmWave (rescaledVertexParams b w) Lx Ly (configS1 Lx Ly)` is non-zero:
iff $A_- = \cos(b - w_1 - w_2 - w_3 - w_4) \neq 0$. -/
theorem frrbmWave_rescaled_configS1_ne_zero_iff (b : ℂ) (w : Fin 4 → ℂ) (Lx Ly : ℕ)
    [NeZero Lx] [NeZero Ly] :
    frrbmWave (rescaledVertexParams b w) Lx Ly (configS1 Lx Ly) ≠ 0 ↔
      vertexPhaseANeg b w ≠ 0 := by
  rw [frrbmWave_def, rescaledVertexParams_a, zero_mul, Complex.exp_zero, one_mul]
  simp_rw [gammaVertex_rescaled_configS1]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hface := prod_gammaFace_rescaled_configS1_ne_zero b w Lx Ly
  have hpos : 0 < Lx * Ly := Nat.mul_pos (NeZero.pos Lx) (NeZero.pos Ly)
  constructor
  · intro h hAm; apply h; rw [hAm, mul_zero, zero_pow hpos.ne', zero_mul]
  · intro hAm; exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hAm)) hface

lemma rescaled_fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h; have hv := congr_arg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

lemma rescaled_fin_neg_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (-1 : Fin n) ≠ 0 :=
  fun h ↦ rescaled_fin_one_ne_zero hn (neg_eq_zero.mp h)

lemma rescaled_fin_one_ne_neg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by nth_rw 2 [h]; exact add_neg_cancel 1
  have hv := congr_arg Fin.val h2
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)] at hv

lemma rescaled_fin_two_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := by
  intro h; have hv := congr_arg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hv

lemma rescaled_fin_two_ne_neg_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) : (2 : Fin n) ≠ -1 := by
  intro h
  have h3 : (2 : Fin n) + 1 = 0 := by rw [← neg_add_cancel (1 : Fin n)]; conv_lhs => rw [h]
  have hv := congr_arg Fin.val h3
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n),
    Nat.mod_eq_of_lt (by omega : 3 < n)] at hv

/-- First endpoint vertex $(x, y)$ of a torus edge. -/
def torusEdgeEnd1 {Lx Ly : ℕ} (e : TorusEdge Lx Ly) : Fin Lx × Fin Ly :=
  match e with | Sum.inl (x, y) => (x, y) | Sum.inr (x, y) => (x, y)

@[simp]
lemma torusEdgeEnd1_inl {Lx Ly : ℕ} (p : Fin Lx × Fin Ly) :
    torusEdgeEnd1 (Sum.inl p : TorusEdge Lx Ly) = p := by
  unfold torusEdgeEnd1; rfl

@[simp]
lemma torusEdgeEnd1_inr {Lx Ly : ℕ} (p : Fin Lx × Fin Ly) :
    torusEdgeEnd1 (Sum.inr p : TorusEdge Lx Ly) = p := by
  unfold torusEdgeEnd1; rfl

/-- Second endpoint vertex $(x+1, y)$ or $(x, y+1)$ of a torus edge. -/
def torusEdgeEnd2 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (e : TorusEdge Lx Ly) :
    Fin Lx × Fin Ly :=
  match e with | Sum.inl (x, y) => (x + 1, y) | Sum.inr (x, y) => (x, y + 1)

@[simp]
lemma torusEdgeEnd2_inl {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (p : Fin Lx × Fin Ly) :
    torusEdgeEnd2 (Sum.inl p : TorusEdge Lx Ly) = (p.1 + 1, p.2) := by
  unfold torusEdgeEnd2; rfl

@[simp]
lemma torusEdgeEnd2_inr {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (p : Fin Lx × Fin Ly) :
    torusEdgeEnd2 (Sum.inr p : TorusEdge Lx Ly) = (p.1, p.2 + 1) := by
  unfold torusEdgeEnd2; rfl

lemma torusEdgeEnd1_vertexEdge1 {Lx Ly : ℕ} (v : Fin Lx × Fin Ly) :
    torusEdgeEnd1 (vertexEdge1 v) = v := by
  rw [vertexEdge1_def, horizEdge_def, torusEdgeEnd1_inl]

lemma torusEdgeEnd1_vertexEdge2 {Lx Ly : ℕ} [NeZero Ly] (v : Fin Lx × Fin Ly) :
    torusEdgeEnd1 (vertexEdge2 v) = (v.1, v.2 - 1) := by
  rw [vertexEdge2_def, vertEdge_def, torusEdgeEnd1_inr]

lemma torusEdgeEnd1_vertexEdge3 {Lx Ly : ℕ} [NeZero Lx] (v : Fin Lx × Fin Ly) :
    torusEdgeEnd1 (vertexEdge3 v) = (v.1 - 1, v.2) := by
  rw [vertexEdge3_def, horizEdge_def, torusEdgeEnd1_inl]

lemma torusEdgeEnd1_vertexEdge4 {Lx Ly : ℕ} (v : Fin Lx × Fin Ly) :
    torusEdgeEnd1 (vertexEdge4 v) = v := by
  rw [vertexEdge4_def, vertEdge_def, torusEdgeEnd1_inr]

lemma torusEdgeEnd2_vertexEdge1 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) :
    torusEdgeEnd2 (vertexEdge1 v) = (v.1 + 1, v.2) := by
  rw [vertexEdge1_def, horizEdge_def, torusEdgeEnd2_inl]

lemma torusEdgeEnd2_vertexEdge2 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) :
    torusEdgeEnd2 (vertexEdge2 v) = v := by
  rw [vertexEdge2_def, vertEdge_def, torusEdgeEnd2_inr]; simp

lemma torusEdgeEnd2_vertexEdge3 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) :
    torusEdgeEnd2 (vertexEdge3 v) = v := by
  rw [vertexEdge3_def, horizEdge_def, torusEdgeEnd2_inl]; simp

lemma torusEdgeEnd2_vertexEdge4 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) :
    torusEdgeEnd2 (vertexEdge4 v) = (v.1, v.2 + 1) := by
  rw [vertexEdge4_def, vertEdge_def, torusEdgeEnd2_inr]

lemma torusEdgeEnd_ne {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (e : TorusEdge Lx Ly) : torusEdgeEnd1 e ≠ torusEdgeEnd2 e := by
  rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> intro h
  · exact rescaled_fin_one_ne_zero hLx
      (add_left_cancel ((congr_arg Prod.fst h).symm.trans (add_zero x).symm))
  · exact rescaled_fin_one_ne_zero hLy
      (add_left_cancel ((congr_arg Prod.snd h).symm.trans (add_zero y).symm))

lemma mem_vertexEdges_iff_torusEdgeEnd {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (u : Fin Lx × Fin Ly) (e : TorusEdge Lx Ly) :
    e ∈ vertexEdges u ↔ u = torusEdgeEnd1 e ∨ u = torusEdgeEnd2 e := by
  rw [mem_vertexEdges_iff]
  rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;>
    simp only [torusEdgeEnd1, torusEdgeEnd2, vertexEdge1_def, vertexEdge2_def, vertexEdge3_def,
      vertexEdge4_def, horizEdge_def, vertEdge_def, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, or_false, false_or]
  · constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext (eq_add_of_sub_eq h1.symm) rfl)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨(add_sub_cancel_right x 1).symm, rfl⟩
  · constructor
    · rintro (⟨rfl, h2⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr (Prod.ext rfl (eq_add_of_sub_eq h2.symm))
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, (add_sub_cancel_right y 1).symm⟩

private lemma spinAtC_flipVertices_configS1_ite {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (U : Finset (Fin Lx × Fin Ly)) (e : TorusEdge Lx Ly) :
    spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e =
      if (torusEdgeEnd1 e ∈ U ↔ torusEdgeEnd2 e ∉ U) then (1 : ℂ) else -1 := by
  classical
  simp only [spinAtC_def, spinAt_def, flipVertices_apply, Equiv.symm_apply_apply, configS1_apply]
  have hne := torusEdgeEnd_ne hLx hLy e
  by_cases h1 : torusEdgeEnd1 e ∈ U <;> by_cases h2 : torusEdgeEnd2 e ∈ U
  · have hfilt : U.filter (fun u ↦ e ∈ vertexEdges u) = {torusEdgeEnd1 e, torusEdgeEnd2 e} := by
      ext u
      simp only [Finset.mem_filter, mem_vertexEdges_iff_torusEdgeEnd, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    rw [hfilt, Finset.card_pair hne]; simp [h1, h2, show ¬Odd 2 by decide]
  · have hfilt : U.filter (fun u ↦ e ∈ vertexEdges u) = {torusEdgeEnd1 e} := by
      ext u; simp only [Finset.mem_filter, mem_vertexEdges_iff_torusEdgeEnd, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, rfl | rfl⟩
        · rfl
        · exact absurd hu h2
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    rw [hfilt, Finset.card_singleton]; simp [h1, h2]
  · have hfilt : U.filter (fun u ↦ e ∈ vertexEdges u) = {torusEdgeEnd2 e} := by
      ext u; simp only [Finset.mem_filter, mem_vertexEdges_iff_torusEdgeEnd, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, rfl | rfl⟩
        · exact absurd hu h1
        · rfl
      · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    rw [hfilt, Finset.card_singleton]; simp [h1, h2]
  · have hfilt : U.filter (fun u ↦ e ∈ vertexEdges u) = ∅ := by
      ext u; simp only [Finset.mem_filter, mem_vertexEdges_iff_torusEdgeEnd,
        Finset.notMem_empty, iff_false, not_and]
      intro hu h; rcases h with rfl | rfl <;> contradiction
    rw [hfilt, Finset.card_empty]; simp [h1, h2]

lemma spinAtC_flip_pos1 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} (h1 : torusEdgeEnd1 e ∈ U)
    (h2 : torusEdgeEnd2 e ∉ U) : spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = 1 := by
  rw [spinAtC_flipVertices_configS1_ite hLx hLy,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨fun _ ↦ h2, fun _ ↦ h1⟩))]

lemma spinAtC_flip_pos2 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} (h1 : torusEdgeEnd1 e ∉ U)
    (h2 : torusEdgeEnd2 e ∈ U) : spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = 1 := by
  rw [spinAtC_flipVertices_configS1_ite hLx hLy,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨fun ha ↦ absurd ha h1, fun hb ↦ absurd h2 hb⟩))]

lemma spinAtC_flip_neg1 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} (h1 : torusEdgeEnd1 e ∈ U)
    (h2 : torusEdgeEnd2 e ∈ U) : spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = -1 := by
  rw [spinAtC_flipVertices_configS1_ite hLx hLy, ite_eq_right_iff.mpr (fun h ↦ absurd h2 (h.mp h1))]

lemma spinAtC_flip_neg0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} (h1 : torusEdgeEnd1 e ∉ U)
    (h2 : torusEdgeEnd2 e ∉ U) : spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = -1 := by
  rw [spinAtC_flipVertices_configS1_ite hLx hLy,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 (h.mpr h2)))]

lemma spinAtC_flip_pos1_of {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} {u₁ u₂ : Fin Lx × Fin Ly}
    (h1 : u₁ ∈ U) (h2 : u₂ ∉ U)
    (hu₁ : torusEdgeEnd1 e = u₁ := by simp) (hu₂ : torusEdgeEnd2 e = u₂ := by simp) :
    spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = 1 := by
  subst hu₁ hu₂; exact spinAtC_flip_pos1 hLx hLy h1 h2

lemma spinAtC_flip_pos2_of {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} {u₁ u₂ : Fin Lx × Fin Ly}
    (h1 : u₁ ∉ U) (h2 : u₂ ∈ U)
    (hu₁ : torusEdgeEnd1 e = u₁ := by simp) (hu₂ : torusEdgeEnd2 e = u₂ := by simp) :
    spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = 1 := by
  subst hu₁ hu₂; exact spinAtC_flip_pos2 hLx hLy h1 h2

lemma spinAtC_flip_neg1_of {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} {u₁ u₂ : Fin Lx × Fin Ly}
    (h1 : u₁ ∈ U) (h2 : u₂ ∈ U)
    (hu₁ : torusEdgeEnd1 e = u₁ := by simp) (hu₂ : torusEdgeEnd2 e = u₂ := by simp) :
    spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = -1 := by
  subst hu₁ hu₂; exact spinAtC_flip_neg1 hLx hLy h1 h2

lemma spinAtC_flip_neg0_of {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    {U : Finset (Fin Lx × Fin Ly)} {e : TorusEdge Lx Ly} {u₁ u₂ : Fin Lx × Fin Ly}
    (h1 : u₁ ∉ U) (h2 : u₂ ∉ U)
    (hu₁ : torusEdgeEnd1 e = u₁ := by simp) (hu₂ : torusEdgeEnd2 e = u₂ := by simp) :
    spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = -1 := by
  subst hu₁ hu₂; exact spinAtC_flip_neg0 hLx hLy h1 h2

/-- Local active-region product identity for `rescaledVertexParams b w`: if every vertex outside
$R$ touches only edges whose two endpoints agree with respect to membership in $U$, then the
product of vertex cosine factors over $R$ equals $A_-^{|R|}$. -/
lemma activeVertexProd_eq_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (hGS : IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly))
    (hAm : vertexPhaseANeg b w ≠ 0) (U R : Finset (Fin Lx × Fin Ly))
    (hout : ∀ v ∉ R, ∀ e ∈ vertexEdges v, ¬ (torusEdgeEnd1 e ∈ U ↔ torusEdgeEnd2 e ∉ U)) :
    (∏ v ∈ R,
      Complex.cos
        (b + w 0 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge1 v) +
          w 1 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge2 v) +
          w 2 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge3 v) +
          w 3 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge4 v))) =
      (vertexPhaseANeg b w) ^ R.card := by
  have hwave := frrbmWave_flipVertices_eq hGS U (configS1 Lx Ly)
  rw [frrbmWave_def, frrbmWave_def] at hwave
  simp only [rescaledVertexParams_a, zero_mul, Complex.exp_zero, one_mul] at hwave
  rw [prod_gammaFace_rescaled_flipVertices b w Lx Ly hLx hLy U] at hwave
  have hv_prod :
      (∏ v : Fin Lx × Fin Ly,
        gammaVertex (rescaledVertexParams b w) Lx Ly v (flipVertices Lx Ly U (configS1 Lx Ly))) =
      ∏ v : Fin Lx × Fin Ly,
        gammaVertex (rescaledVertexParams b w) Lx Ly v (configS1 Lx Ly) :=
    mul_right_cancel₀ (prod_gammaFace_rescaled_configS1_ne_zero b w Lx Ly) hwave
  rw [← Finset.prod_sdiff (Finset.subset_univ R),
    ← Finset.prod_sdiff (Finset.subset_univ R)] at hv_prod
  have hrest_eq :
      (∏ v ∈ Finset.univ \ R,
        gammaVertex (rescaledVertexParams b w) Lx Ly v (flipVertices Lx Ly U (configS1 Lx Ly))) =
      ∏ v ∈ Finset.univ \ R,
        gammaVertex (rescaledVertexParams b w) Lx Ly v (configS1 Lx Ly) := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hv).2
    have hse (e : TorusEdge Lx Ly) (he : e ∈ vertexEdges v) :
        spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) e = -1 := by
      rw [spinAtC_flipVertices_configS1_ite hLx hLy,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hout v hvR e he h))]
    rw [gammaVertex_rescaled, gammaVertex_rescaled_configS1,
      hse (vertexEdge1 v) (by rw [mem_vertexEdges_iff]; left; rfl),
      hse (vertexEdge2 v) (by rw [mem_vertexEdges_iff]; right; left; rfl),
      hse (vertexEdge3 v) (by rw [mem_vertexEdges_iff]; right; right; left; rfl),
      hse (vertexEdge4 v) (by rw [mem_vertexEdges_iff]; right; right; right; rfl),
      vertexPhaseANeg_def]
    congr 2; ring
  have hrest_ne :
      (∏ v ∈ Finset.univ \ R,
        gammaVertex (rescaledVertexParams b w) Lx Ly v (configS1 Lx Ly)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    rw [gammaVertex_rescaled_configS1]; exact mul_ne_zero (by norm_num) hAm
  rw [hrest_eq] at hv_prod
  have hR_eq := mul_left_cancel₀ hrest_ne hv_prod
  simp_rw [gammaVertex_rescaled_configS1, gammaVertex_rescaled] at hR_eq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const] at hR_eq
  exact mul_left_cancel₀ (pow_ne_zero R.card (by norm_num : (2 : ℂ) ≠ 0)) hR_eq

lemma cancel_three_four_pow {X Y : ℂ} (hY : Y ≠ 0) (h3 : X ^ 3 = Y ^ 3)
    (h4 : X ^ 4 = Y ^ 4) : X = Y := by
  have hmul : X * Y ^ 3 = Y * Y ^ 3 := by
    calc X * Y ^ 3 = X * X ^ 3 := by rw [h3]
      _ = X ^ 4 := by ring
      _ = Y ^ 4 := h4
      _ = Y * Y ^ 3 := by ring
  exact mul_right_cancel₀ (pow_ne_zero 3 hY) hmul

lemma mem_vertexEdges_endpoints_nbr {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (u v : Fin Lx × Fin Ly) (e : TorusEdge Lx Ly) (he : e ∈ vertexEdges v)
    (hu : u = torusEdgeEnd1 e ∨ u = torusEdgeEnd2 e) :
    v = u ∨ v = (u.1 + 1, u.2) ∨ v = (u.1 - 1, u.2) ∨
      v = (u.1, u.2 + 1) ∨ v = (u.1, u.2 - 1) := by
  rw [mem_vertexEdges_iff_torusEdgeEnd] at he
  rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> simp only [torusEdgeEnd1, torusEdgeEnd2] at he hu
  · rcases hu with rfl | rfl <;> rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext (add_sub_cancel_right _ _).symm rfl)))
    · exact Or.inl rfl
  · rcases hu with rfl | rfl <;> rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext rfl (add_sub_cancel_right _ _).symm))))
    · exact Or.inl rfl

lemma activeRegion_out_of_nbr {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (U R : Finset (Fin Lx × Fin Ly))
    (hnbr : ∀ u ∈ U, ∀ v : Fin Lx × Fin Ly,
      (v = u ∨ v = (u.1 + 1, u.2) ∨ v = (u.1 - 1, u.2) ∨
        v = (u.1, u.2 + 1) ∨ v = (u.1, u.2 - 1)) → v ∈ R) :
    ∀ v ∉ R, ∀ e ∈ vertexEdges v, ¬ (torusEdgeEnd1 e ∈ U ↔ torusEdgeEnd2 e ∉ U) := by
  intro v hv e he hiff
  have hex : torusEdgeEnd1 e ∈ U ∨ torusEdgeEnd2 e ∈ U := by
    by_contra hn; push Not at hn; exact hn.1 (hiff.mpr hn.2)
  rcases hex with h | h
  · exact hv (hnbr _ h v (mem_vertexEdges_endpoints_nbr _ v e he (Or.inl rfl)))
  · exact hv (hnbr _ h v (mem_vertexEdges_endpoints_nbr _ v e he (Or.inr rfl)))

lemma cos_vertexTerm_eq {b : ℂ} {w : Fin 4 → ℂ} {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {S : SpinConfig Lx Ly} {v : Fin Lx × Fin Ly} {e0 e1 e2 e3 rhs : ℂ}
    (h0 : spinAtC S (vertexEdge1 v) = e0) (h1 : spinAtC S (vertexEdge2 v) = e1)
    (h2 : spinAtC S (vertexEdge3 v) = e2) (h3 : spinAtC S (vertexEdge4 v) = e3)
    (hr : b + w 0 * e0 + w 1 * e1 + w 2 * e2 + w 3 * e3 = rhs) :
    Complex.cos
        (b + w 0 * spinAtC S (vertexEdge1 v) + w 1 * spinAtC S (vertexEdge2 v) +
          w 2 * spinAtC S (vertexEdge3 v) + w 3 * spinAtC S (vertexEdge4 v)) =
      Complex.cos rhs := by
  rw [h0, h1, h2, h3, hr]

/-- Three-band specialization of `activeVertexProd_eq_of_isToricGroundState` for Selected
Configurations 2–5. -/
lemma activeThreeBandProd_eq_of_isToricGroundState {b : ℂ} {w : Fin 4 → ℂ} {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (hGS : IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly))
    (hAm : vertexPhaseANeg b w ≠ 0) (U R0 R1 R2 : Finset (Fin Lx × Fin Ly))
    (hd01 : Disjoint R0 R1) (hd02 : Disjoint R0 R2) (hd12 : Disjoint R1 R2)
    (hout : ∀ v ∉ R0 ∪ R1 ∪ R2, ∀ e ∈ vertexEdges v,
      ¬ (torusEdgeEnd1 e ∈ U ↔ torusEdgeEnd2 e ∉ U))
    {c0 c1 c2 : ℂ}
    (h0 : ∀ v ∈ R0,
      Complex.cos
        (b + w 0 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge1 v) +
          w 1 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge2 v) +
          w 2 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge3 v) +
          w 3 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge4 v)) = c0)
    (h1 : ∀ v ∈ R1,
      Complex.cos
        (b + w 0 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge1 v) +
          w 1 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge2 v) +
          w 2 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge3 v) +
          w 3 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge4 v)) = c1)
    (h2 : ∀ v ∈ R2,
      Complex.cos
        (b + w 0 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge1 v) +
          w 1 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge2 v) +
          w 2 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge3 v) +
          w 3 * spinAtC (flipVertices Lx Ly U (configS1 Lx Ly)) (vertexEdge4 v)) = c2) :
    c0 ^ R0.card * c1 ^ R1.card * c2 ^ R2.card =
      (vertexPhaseANeg b w) ^ (R0.card + R1.card + R2.card) := by
  have hprod :=
    activeVertexProd_eq_of_isToricGroundState hLx hLy hGS hAm U (R0 ∪ R1 ∪ R2) hout
  have hcard : (R0 ∪ R1 ∪ R2).card = R0.card + R1.card + R2.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01]
  rw [hcard, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.prod_union hd01, Finset.prod_congr rfl h0, Finset.prod_congr rfl h1,
    Finset.prod_congr rfl h2, Finset.prod_const, Finset.prod_const, Finset.prod_const] at hprod
  exact hprod

end

end Papers.arxiv_2407_01451
