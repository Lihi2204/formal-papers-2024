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

public import Papers.arxiv_2407_01451.VertexSolutions
public import Papers.arxiv_2407_01451.GroundSpaceDecomposition

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FRRBM Ground-State Sectors, Lattice Parity & Sign-Only Limitation

This module formalizes the FRRBM representational analysis of Section 6, Section 8, and Appendix C
(`\label{sec:appendix for FRRBM}`, Figures 17–19) of Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v1`), under standard Lean axioms.

## Main declarations

- `frrbmWave_dengIsotropic_configS1` .. `frrbmWave_dengIsotropic_configS4`: exact isotropic FRRBM
  amplitudes on the four topological sector representatives $S_1, S_2, S_3, S_4$.
- `frrbmWave_dengIsotropic_odd_lattice_signs`, `frrbmState_dengIsotropic_odd_eq`,
  `frrbmWave_dengIsotropic_even_lattice_signs`, `frrbmState_dengIsotropic_even_eq`: odd- vs.
  even-lattice parity effect showing $|\Psi_{\mathrm{iso}}\rangle = \pm (-|00\rangle + |01\rangle +
  |10\rangle - |11\rangle)$ on odd lattices and $|00\rangle + |01\rangle + |10\rangle + |11\rangle$
  on even lattices.
- `frrbmWave_anisotropicScenarioA_of_flux_free`, `frrbmWave_anisotropicScenarioA_sectors_equal`,
  `anisotropicScenarioA_isToricGroundState`, `frrbmState_anisotropicScenarioA_eq`: uniform positive
  superposition for the anisotropic Scenario A parameter set on every torus.
- `frrbmWave_trivial_eq_dengIsotropic`, `trivialFRRBMParams_isToricGroundState`,
  `trivialFRRBMParams_ne_zero`: ground-state verification for the trivial vertex solution
  $(b_v, w_{v,j}) = (0, 0)$ (Section 8).
- `frrbm_sector_sign_ratio`, `frrbm_sector_magnitudes_equal`, `frrbm_no_unequal_sector_ratios`:
  sign-only limitation proving that all four logical sectors of any Scenario A or Scenario B FRRBM
  ground state differ at most by relative factors of $\pm 1$ (and hence have identical modulus).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

private lemma bitSpin_not' (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp

private lemma dualLoopXv_card (Lx Ly : ℕ) [NeZero Lx] :
    (dualLoopXv Lx Ly).card = Ly := by
  rw [dualLoopXv_def, Finset.card_image_of_injective _ fun y₁ y₂ h ↦ by
    simpa [horizEdge_def] using h, Finset.card_univ, Fintype.card_fin]

private lemma dualLoopXh_card (Lx Ly : ℕ) [NeZero Ly] :
    (dualLoopXh Lx Ly).card = Lx := by
  rw [dualLoopXh_def, Finset.card_image_of_injective _ fun x₁ x₂ h ↦ by
    simpa [vertEdge_def] using h, Finset.card_univ, Fintype.card_fin]

private lemma configS1_flux_free' (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (f : Fin Lx × Fin Ly) :
    faceFlux f (configS1 Lx Ly) = 1 := by rw [faceFlux_def]; simp [spinAt_def, configS1_apply]

private lemma faceFlux_flipEdges_dualLoopXv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) (f : Fin Lx × Fin Ly) :
    faceFlux f (flipEdges (dualLoopXv Lx Ly) S) = faceFlux f S := by
  rw [faceFlux_def, faceFlux_def]
  simp only [spinAt_def, flipEdges_apply, dualLoopXv_def, Finset.mem_image, Finset.mem_univ,
    true_and, faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def, horizEdge_def,
    vertEdge_def, reduceCtorEq, exists_false, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq,
    exists_eq_right]
  by_cases hx : (0 : Fin Lx) = f.1 <;> simp [hx, bitSpin_not']

private lemma faceFlux_flipEdges_dualLoopXh (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) (f : Fin Lx × Fin Ly) :
    faceFlux f (flipEdges (dualLoopXh Lx Ly) S) = faceFlux f S := by
  rw [faceFlux_def, faceFlux_def]
  simp only [spinAt_def, flipEdges_apply, dualLoopXh_def, Finset.mem_image, Finset.mem_univ,
    true_and, faceEdge1_def, faceEdge2_def, faceEdge3_def, faceEdge4_def, horizEdge_def,
    vertEdge_def, reduceCtorEq, exists_false, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq,
    exists_eq_left]
  by_cases hy : (0 : Fin Ly) = f.2 <;> simp [hy, bitSpin_not']

private lemma configS1_to_S4_flux_free (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∀ f, faceFlux f (configS1 Lx Ly) = 1) ∧ (∀ f, faceFlux f (configS2 Lx Ly) = 1) ∧
    (∀ f, faceFlux f (configS3 Lx Ly) = 1) ∧ (∀ f, faceFlux f (configS4 Lx Ly) = 1) :=
  ⟨configS1_flux_free' Lx Ly,
   fun f ↦ by rw [configS2_def, faceFlux_flipEdges_dualLoopXv, configS1_flux_free'],
   fun f ↦ by rw [configS3_def, faceFlux_flipEdges_dualLoopXh, configS1_flux_free'],
   fun f ↦ by rw [configS4_def, configS2_def, faceFlux_flipEdges_dualLoopXh,
     faceFlux_flipEdges_dualLoopXv, configS1_flux_free']⟩

private lemma prod_bitSpin_flipEdges {Lx Ly : ℕ} (E₀ : Finset (TorusEdge Lx Ly))
    (S : SpinConfig Lx Ly) :
    (∏ i : Fin (numQubits Lx Ly), (bitSpin (flipEdges E₀ S i) : ℂ)) =
      (-1 : ℂ) ^ E₀.card * (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) := by
  rw [← Equiv.prod_comp (edgeEquiv Lx Ly) (fun i ↦ (bitSpin (flipEdges E₀ S i) : ℂ)),
    ← Equiv.prod_comp (edgeEquiv Lx Ly) (fun i ↦ (bitSpin (S i) : ℂ))]
  have hterm (e : TorusEdge Lx Ly) : (bitSpin (flipEdges E₀ S (edgeEquiv Lx Ly e)) : ℂ) =
      (if e ∈ E₀ then (-1 : ℂ) else 1) * (bitSpin (S (edgeEquiv Lx Ly e)) : ℂ) := by
    rw [flipEdges_apply]; by_cases he : e ∈ E₀ <;> cases S (edgeEquiv Lx Ly e) <;> simp [he]
  simp_rw [hterm, Finset.prod_mul_distrib]; congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma prod_bitSpin_configS1 (Lx Ly : ℕ) :
    (∏ i : Fin (numQubits Lx Ly), (bitSpin (configS1 Lx Ly i) : ℂ)) = 1 := by
  rw [← Equiv.prod_comp (edgeEquiv Lx Ly)]
  simp only [configS1_apply, bitSpin_true, Complex.ofReal_neg, Complex.ofReal_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [show Lx * Ly + Lx * Ly = 2 * (Lx * Ly) by omega, pow_mul]; norm_num

/-- Exact isotropic FRRBM amplitude on the all-down sector representative $S_1$. -/
theorem frrbmWave_dengIsotropic_configS1 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) =
      (2 : ℂ) ^ (Lx * Ly) * (-2 : ℂ) ^ (Lx * Ly) := by
  rw [frrbmWave_dengIsotropic_eq,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (configS1_flux_free' Lx Ly))),
    prod_bitSpin_configS1, mul_one]

/-- Exact isotropic FRRBM amplitude on $S_2 = X_v S_1$, picking up $(-1)^{L_y}$ relative to $S_1$
(Section 6 and Appendix C). -/
theorem frrbmWave_dengIsotropic_configS2 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmWave dengIsotropicParams Lx Ly (configS2 Lx Ly) =
      (-1 : ℂ) ^ Ly * frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) := by
  have hflux := (configS1_to_S4_flux_free Lx Ly).2.1
  rw [frrbmWave_dengIsotropic_eq, frrbmWave_dengIsotropic_configS1,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hflux)), configS2_def, prod_bitSpin_flipEdges,
    dualLoopXv_card, prod_bitSpin_configS1, mul_one]; ring

/-- Exact isotropic FRRBM amplitude on $S_3 = X_h S_1$, picking up $(-1)^{L_x}$ relative to $S_1$
(Section 6 and Appendix C). -/
theorem frrbmWave_dengIsotropic_configS3 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmWave dengIsotropicParams Lx Ly (configS3 Lx Ly) =
      (-1 : ℂ) ^ Lx * frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) := by
  have hflux := (configS1_to_S4_flux_free Lx Ly).2.2.1
  rw [frrbmWave_dengIsotropic_eq, frrbmWave_dengIsotropic_configS1,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hflux)), configS3_def, prod_bitSpin_flipEdges,
    dualLoopXh_card, prod_bitSpin_configS1, mul_one]; ring

/-- Exact isotropic FRRBM amplitude on $S_4 = X_h X_v S_1$, picking up $(-1)^{L_x + L_y}$ relative
to $S_1$ (Section 6 and Appendix C). -/
theorem frrbmWave_dengIsotropic_configS4 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmWave dengIsotropicParams Lx Ly (configS4 Lx Ly) =
      (-1 : ℂ) ^ (Lx + Ly) * frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) := by
  have hflux := (configS1_to_S4_flux_free Lx Ly).2.2.2
  rw [frrbmWave_dengIsotropic_eq, frrbmWave_dengIsotropic_configS1,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hflux)), configS4_def, prod_bitSpin_flipEdges,
    dualLoopXh_card, configS2_def, prod_bitSpin_flipEdges, dualLoopXv_card,
    prod_bitSpin_configS1, mul_one, pow_add]; ring

private lemma two_mul_cosh_anisotropic_vertex (b3 b4 : Bool) :
    2 * Complex.cosh ((Real.pi / 2 : ℂ) * Complex.I * (bitSpin b3 : ℂ) +
      (Real.pi / 2 : ℂ) * Complex.I * (bitSpin b4 : ℂ)) =
      (-2 : ℂ) * ((bitSpin b3 : ℂ) * (bitSpin b4 : ℂ)) := by
  rw [show (Real.pi / 2 : ℂ) * Complex.I * (bitSpin b3 : ℂ) +
      (Real.pi / 2 : ℂ) * Complex.I * (bitSpin b4 : ℂ) =
      (((Real.pi / 2) * (bitSpin b3 + bitSpin b4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cosh_mul_I]
  cases b3 <;> cases b4 <;> simp only [bitSpin_false, bitSpin_true] <;> norm_num

private lemma prod_gammaVertex_anisotropicScenarioA (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) :
    (∏ v : Fin Lx × Fin Ly, gammaVertex anisotropicScenarioAParams Lx Ly v S) =
      (-2 : ℂ) ^ (Lx * Ly) * (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) := by
  have hvert (v : Fin Lx × Fin Ly) : gammaVertex anisotropicScenarioAParams Lx Ly v S =
      (-2 : ℂ) * ((bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) *
        (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ)) := by
    rw [gammaVertex_def]
    simp only [anisotropicScenarioAParams_bv, anisotropicScenarioAParams_wv_zero,
      anisotropicScenarioAParams_wv_one, anisotropicScenarioAParams_wv_two,
      anisotropicScenarioAParams_wv_three, zero_mul, add_zero, zero_add, spinAtC_def, spinAt_def]
    exact two_mul_cosh_anisotropic_vertex _ _
  simp_rw [hvert]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; congr 1
  rw [Finset.prod_mul_distrib, ← Equiv.prod_comp (edgeEquiv Lx Ly) (fun i ↦ (bitSpin (S i) : ℂ)),
    Fintype.prod_sum_type]; congr 1
  · refine Fintype.prod_equiv (Equiv.prodCongr (Equiv.subRight (1 : Fin Lx)) (Equiv.refl _))
      _ _ fun v ↦ ?_; simp [vertexEdge3_def, horizEdge_def]; rfl
  · refine Fintype.prod_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _)) _ _ fun v ↦ ?_
    simp [vertexEdge4_def, vertEdge_def]

private lemma prod_gammaVertex_dengIsotropic' (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) :
    (∏ v : Fin Lx × Fin Ly, gammaVertex dengIsotropicParams Lx Ly v S) = (2 : ℂ) ^ (Lx * Ly) := by
  have hvert (v : Fin Lx × Fin Ly) : gammaVertex dengIsotropicParams Lx Ly v S = 2 *
      (spinAtC S (vertexEdge1 v) * spinAtC S (vertexEdge2 v) *
        spinAtC S (vertexEdge3 v) * spinAtC S (vertexEdge4 v)) := by
    rw [gammaVertex_def]
    simp only [dengIsotropicParams_bv, dengIsotropicParams_wv, zero_add, spinAtC_def, spinAt_def]
    rw [show (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ) =
        (((Real.pi / 2) * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v)))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cosh_mul_I]
    cases S (edgeEquiv Lx Ly (vertexEdge1 v)) <;> cases S (edgeEquiv Lx Ly (vertexEdge2 v)) <;>
      cases S (edgeEquiv Lx Ly (vertexEdge3 v)) <;> cases S (edgeEquiv Lx Ly (vertexEdge4 v)) <;>
      simp only [bitSpin_false, bitSpin_true] <;> norm_num <;>
      first | done | (ring_nf; rw [mul_comm (Real.pi : ℂ) 2, Complex.cos_two_pi])
  simp_rw [hvert, mul_assoc]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have he13 : (∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge3 v)) =
      ∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge1 v) := Fintype.prod_equiv
    (Equiv.prodCongr (Equiv.subRight (1 : Fin Lx)) (Equiv.refl _)) _ _
    fun v ↦ by simp [vertexEdge3_def, vertexEdge1_def, horizEdge_def]
  have he24 : (∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge2 v)) =
      ∏ v : Fin Lx × Fin Ly, spinAtC S (vertexEdge4 v) := Fintype.prod_equiv
    (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight (1 : Fin Ly))) _ _
    fun v ↦ by simp [vertexEdge2_def, vertexEdge4_def, vertEdge_def]
  have hsq (g : Fin Lx × Fin Ly → TorusEdge Lx Ly) :
      (∏ v, spinAtC S (g v)) * (∏ v, spinAtC S (g v)) = 1 := by
    rw [← Finset.prod_mul_distrib]; simp [spinAtC_def, ← Complex.ofReal_mul, spinAt_mul_self]
  rw [he13, he24]; linear_combination (2 : ℂ) ^ (Lx * Ly) *
    ((∏ v, spinAtC S (vertexEdge4 v)) ^ 2 * hsq vertexEdge1 + hsq vertexEdge4)

private lemma prod_gammaFace_eq_dengIsotropic (W : FRRBMParams) (Lx Ly : ℕ)
    [NeZero Lx] [NeZero Ly] (hbf : W.bf = 0)
    (hwf : ∀ j : Fin 4, W.wf j = (Real.pi / 4 : ℂ) * Complex.I) (S : SpinConfig Lx Ly) :
    (∏ f : Fin Lx × Fin Ly, gammaFace W Lx Ly f S) =
      ∏ f : Fin Lx × Fin Ly, gammaFace dengIsotropicParams Lx Ly f S :=
  Finset.prod_congr rfl fun f _ ↦ by
    rw [gammaFace_def, gammaFace_def, hbf, hwf 0, hwf 1, hwf 2, hwf 3]; simp

private lemma prod_gammaFace_dengIsotropic_of_flux_free (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) (hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1) :
    (∏ f : Fin Lx × Fin Ly, gammaFace dengIsotropicParams Lx Ly f S) =
      (-2 : ℂ) ^ (Lx * Ly) * (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) := by
  have hdeng := frrbmWave_dengIsotropic_eq Lx Ly S
  rw [frrbmWave_def, dengIsotropicParams_a, zero_mul, Complex.exp_zero, one_mul,
    prod_gammaVertex_dengIsotropic', ite_eq_left_iff.mpr (fun h ↦ False.elim (h hflux)),
    mul_assoc ((2 : ℂ) ^ (Lx * Ly))] at hdeng
  exact mul_left_cancel₀ (pow_ne_zero (Lx * Ly) (by norm_num : (2 : ℂ) ≠ 0)) hdeng

/-- Exact wave function evaluation showing that the trivial vertex-weight FRRBM solution
$(a, b_v, w_{v,j}, b_f, w_{f,j}) = (0, 0, 0, 0, \frac{\pi}{4} i)$ (Section 7) yields the exact
same wave function as the isotropic Deng–Das Sarma–Li FRRBM parameter set on every torus. -/
theorem frrbmWave_trivial_eq_dengIsotropic (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) :
    frrbmWave trivialFRRBMParams Lx Ly S = frrbmWave dengIsotropicParams Lx Ly S := by
  rw [frrbmWave_def, frrbmWave_def, trivialFRRBMParams_a, dengIsotropicParams_a,
    prod_gammaVertex_dengIsotropic']
  have htriv : (∏ v : Fin Lx × Fin Ly, gammaVertex trivialFRRBMParams Lx Ly v S) =
      (2 : ℂ) ^ (Lx * Ly) := by
    have hvert (v : Fin Lx × Fin Ly) : gammaVertex trivialFRRBMParams Lx Ly v S = 2 := by
      rw [gammaVertex_def]
      simp
    simp_rw [hvert, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [htriv, prod_gammaFace_eq_dengIsotropic trivialFRRBMParams Lx Ly
    trivialFRRBMParams_bf trivialFRRBMParams_wf]

/-- The trivial FRRBM state equals `frrbmState dengIsotropicParams Lx Ly` and is a non-zero
ground state of the 2D toric code on any $L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem trivialFRRBMParams_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState trivialFRRBMParams Lx Ly) := by
  have heq : frrbmState trivialFRRBMParams Lx Ly = frrbmState dengIsotropicParams Lx Ly := by
    ext S
    simp [frrbmWave_trivial_eq_dengIsotropic]
  rw [heq]
  exact dengIsotropic_isToricGroundState Lx Ly hLx hLy

/-- The trivial FRRBM state `frrbmState trivialFRRBMParams Lx Ly` is non-zero. -/
theorem trivialFRRBMParams_ne_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmState trivialFRRBMParams Lx Ly ≠ 0 := by
  have heq : frrbmState trivialFRRBMParams Lx Ly = frrbmState dengIsotropicParams Lx Ly := by
    ext S
    simp [frrbmWave_trivial_eq_dengIsotropic]
  rw [heq]
  exact dengIsotropic_ne_zero Lx Ly

/-- On every flux-free configuration $S$, the anisotropic Scenario A parameter set
$w_v = (0, 0, \frac{\pi}{2}i, \frac{\pi}{2}i)$ evaluates to the configuration-independent constant
$(-2)^{L_x L_y} (-2)^{L_x L_y} = 4^{L_x L_y} > 0$. -/
theorem frrbmWave_anisotropicScenarioA_of_flux_free (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) (hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1) :
    frrbmWave anisotropicScenarioAParams Lx Ly S =
      (-2 : ℂ) ^ (Lx * Ly) * (-2 : ℂ) ^ (Lx * Ly) := by
  rw [frrbmWave_def, anisotropicScenarioAParams_a, zero_mul, Complex.exp_zero, one_mul,
    prod_gammaVertex_anisotropicScenarioA, prod_gammaFace_eq_dengIsotropic
      anisotropicScenarioAParams Lx Ly anisotropicScenarioAParams_bf
      anisotropicScenarioAParams_wf, prod_gammaFace_dengIsotropic_of_flux_free Lx Ly S hflux]
  have hsq : (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) *
      (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun i _ ↦ ?_; cases S i <;> simp
  linear_combination (-2 : ℂ) ^ (Lx * Ly) * (-2 : ℂ) ^ (Lx * Ly) * hsq

/-- Exact closed-form evaluation of `frrbmWave anisotropicScenarioAParams Lx Ly S`: equals
$4^{L_x L_y}$ when $S$ is flux-free and $0$ otherwise. -/
theorem frrbmWave_anisotropicScenarioA_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (S : SpinConfig Lx Ly) :
    frrbmWave anisotropicScenarioAParams Lx Ly S =
      if ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1 then (4 : ℂ) ^ (Lx * Ly) else 0 := by
  by_cases hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hflux),
      frrbmWave_anisotropicScenarioA_of_flux_free Lx Ly S hflux, ← mul_pow]
    norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hflux h)]
    have hd0 : frrbmWave dengIsotropicParams Lx Ly S = 0 := by
      rw [frrbmWave_dengIsotropic_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (hflux h)]
    rw [frrbmWave_def, dengIsotropicParams_a, zero_mul, Complex.exp_zero, one_mul,
      prod_gammaVertex_dengIsotropic'] at hd0
    have hfp : (∏ f : Fin Lx × Fin Ly, gammaFace dengIsotropicParams Lx Ly f S) = 0 :=
      mul_left_cancel₀ (pow_ne_zero (Lx * Ly) (by norm_num : (2 : ℂ) ≠ 0))
        (hd0.trans (mul_zero _).symm)
    rw [frrbmWave_def, prod_gammaFace_eq_dengIsotropic anisotropicScenarioAParams Lx Ly
      anisotropicScenarioAParams_bf anisotropicScenarioAParams_wf, hfp, mul_zero]

/-- On any $L_x \times L_y$ torus ($L_x, L_y \ge 2$), the anisotropic Scenario A FRRBM state is a
ground state of the 2D toric code. -/
theorem anisotropicScenarioA_isToricGroundState (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState anisotropicScenarioAParams Lx Ly) := by
  rw [isToricGroundState_iff]
  refine ⟨?_, ?_⟩
  · rw [vertexOp_frrbmState_eq_self_iff]
    intro v S
    rw [frrbmWave_anisotropicScenarioA_eq, frrbmWave_anisotropicScenarioA_eq]
    have hiff : (∀ f : Fin Lx × Fin Ly, faceFlux f (vertexFlip v S) = 1) ↔
        (∀ f : Fin Lx × Fin Ly, faceFlux f S = 1) :=
      forall_congr' fun f ↦ by rw [faceFlux_vertexFlip hLx hLy]
    simp only [hiff]
  · rw [faceOp_frrbmState_eq_self_iff]
    intro S hS f
    rw [frrbmWave_anisotropicScenarioA_eq] at hS
    split_ifs at hS with hflux
    · exact hflux f
    · exact False.elim (hS rfl)

/-- The anisotropic Scenario A FRRBM state is non-zero. -/
theorem anisotropicScenarioA_ne_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmState anisotropicScenarioAParams Lx Ly ≠ 0 := by
  intro h
  have hval := congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp (configS1 Lx Ly)) h
  simp only [frrbmState_apply, WithLp.ofLp_zero, Pi.zero_apply] at hval
  have hflux := configS1_flux_free' Lx Ly
  rw [frrbmWave_anisotropicScenarioA_eq, ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hflux)] at hval
  simp at hval

/-- The anisotropic Scenario A FRRBM ground state assigns identical positive amplitudes to all
four logical sector representatives $S_1, S_2, S_3, S_4$ on every torus (Section 6 and
Figures 17–19). -/
theorem frrbmWave_anisotropicScenarioA_sectors_equal (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    frrbmWave anisotropicScenarioAParams Lx Ly (configS1 Lx Ly) =
      (-2 : ℂ) ^ (Lx * Ly) * (-2 : ℂ) ^ (Lx * Ly) ∧
    frrbmWave anisotropicScenarioAParams Lx Ly (configS2 Lx Ly) =
      frrbmWave anisotropicScenarioAParams Lx Ly (configS1 Lx Ly) ∧
    frrbmWave anisotropicScenarioAParams Lx Ly (configS3 Lx Ly) =
      frrbmWave anisotropicScenarioAParams Lx Ly (configS1 Lx Ly) ∧
    frrbmWave anisotropicScenarioAParams Lx Ly (configS4 Lx Ly) =
      frrbmWave anisotropicScenarioAParams Lx Ly (configS1 Lx Ly) := by
  obtain ⟨h1, h2, h3, h4⟩ := configS1_to_S4_flux_free Lx Ly
  simp only [frrbmWave_anisotropicScenarioA_of_flux_free Lx Ly _ h1,
    frrbmWave_anisotropicScenarioA_of_flux_free Lx Ly _ h2,
    frrbmWave_anisotropicScenarioA_of_flux_free Lx Ly _ h3,
    frrbmWave_anisotropicScenarioA_of_flux_free Lx Ly _ h4, and_self]

/-- **Odd-Lattice Parity Effect (Section 6, Figures 17 & 19)**: when both $L_x$ and $L_y$ are odd
(such as $3 \times 3$ and $5 \times 5$), the isotropic FRRBM ground state has relative sector
signs $(-1, +1, +1, -1)$ on $(|00\rangle, |01\rangle, |10\rangle, |11\rangle)$. -/
theorem frrbmWave_dengIsotropic_odd_lattice_signs (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Odd Lx) (hLy : Odd Ly) :
    frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) = -((4 : ℂ) ^ (Lx * Ly)) ∧
    frrbmWave dengIsotropicParams Lx Ly (configS2 Lx Ly) = (4 : ℂ) ^ (Lx * Ly) ∧
    frrbmWave dengIsotropicParams Lx Ly (configS3 Lx Ly) = (4 : ℂ) ^ (Lx * Ly) ∧
    frrbmWave dengIsotropicParams Lx Ly (configS4 Lx Ly) = -((4 : ℂ) ^ (Lx * Ly)) := by
  have h1 : frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) = -((4 : ℂ) ^ (Lx * Ly)) := by
    rw [frrbmWave_dengIsotropic_configS1, (hLx.mul hLy).neg_pow,
      show (2 : ℂ) ^ (Lx * Ly) * -((2 : ℂ) ^ (Lx * Ly)) = -(((2 : ℂ) * 2) ^ (Lx * Ly)) by
        rw [mul_pow]; ring]; norm_num
  exact ⟨h1, by rw [frrbmWave_dengIsotropic_configS2, hLy.neg_one_pow, h1]; ring,
    by rw [frrbmWave_dengIsotropic_configS3, hLx.neg_one_pow, h1]; ring,
    by rw [frrbmWave_dengIsotropic_configS4, (hLx.add_odd hLy).neg_one_pow, h1]; ring⟩

/-- **Even-Lattice Parity Effect (Appendix C, Figure 18)**: when both $L_x$ and $L_y$ are even
(such as $4 \times 4$), the isotropic FRRBM ground state has uniform positive amplitudes
$(+1, +1, +1, +1)$ across all four logical sectors, matching the anisotropic ground state. -/
theorem frrbmWave_dengIsotropic_even_lattice_signs (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx : Even Lx) (hLy : Even Ly) :
    frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) = (4 : ℂ) ^ (Lx * Ly) ∧
    frrbmWave dengIsotropicParams Lx Ly (configS2 Lx Ly) = (4 : ℂ) ^ (Lx * Ly) ∧
    frrbmWave dengIsotropicParams Lx Ly (configS3 Lx Ly) = (4 : ℂ) ^ (Lx * Ly) ∧
    frrbmWave dengIsotropicParams Lx Ly (configS4 Lx Ly) = (4 : ℂ) ^ (Lx * Ly) := by
  have h1 : frrbmWave dengIsotropicParams Lx Ly (configS1 Lx Ly) = (4 : ℂ) ^ (Lx * Ly) := by
    rw [frrbmWave_dengIsotropic_configS1, (hLx.mul_right Ly).neg_pow, ← mul_pow]; norm_num
  exact ⟨h1, by rw [frrbmWave_dengIsotropic_configS2, hLy.neg_one_pow, h1]; ring,
    by rw [frrbmWave_dengIsotropic_configS3, hLx.neg_one_pow, h1]; ring,
    by rw [frrbmWave_dengIsotropic_configS4, (hLx.add hLy).neg_one_pow, h1]; ring⟩

/-- Full Hilbert-space formula for the odd-lattice isotropic FRRBM ground state (Section 6):
$|\Psi_{\mathrm{iso}}\rangle = 4^{L_x L_y} (-|00\rangle + |01\rangle + |10\rangle - |11\rangle)$.
-/
theorem frrbmState_dengIsotropic_odd_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx2 : 2 ≤ Lx) (hLy2 : 2 ≤ Ly) (hLx : Odd Lx) (hLy : Odd Ly) :
    frrbmState dengIsotropicParams Lx Ly =
      (4 : ℂ) ^ (Lx * Ly) • (-groundBasis00 Lx Ly + groundBasis01 Lx Ly +
        groundBasis10 Lx Ly - groundBasis11 Lx Ly) := by
  have hexp := isToricGroundState_eq_basis_expansion hLx2 hLy2
    (dengIsotropic_isToricGroundState Lx Ly hLx2 hLy2)
  obtain ⟨h1, h2, h3, h4⟩ := frrbmWave_dengIsotropic_odd_lattice_signs Lx Ly hLx hLy
  simp only [frrbmState_apply] at hexp
  rw [h1, h2, h3, h4] at hexp
  rw [hexp]
  ext S
  simp
  ring

/-- Full Hilbert-space formula for the even-lattice isotropic FRRBM ground state (Appendix C):
$|\Psi_{\mathrm{iso}}\rangle = 4^{L_x L_y} (|00\rangle + |01\rangle + |10\rangle + |11\rangle)$.
-/
theorem frrbmState_dengIsotropic_even_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx2 : 2 ≤ Lx) (hLy2 : 2 ≤ Ly) (hLx : Even Lx) (hLy : Even Ly) :
    frrbmState dengIsotropicParams Lx Ly =
      (4 : ℂ) ^ (Lx * Ly) • (groundBasis00 Lx Ly + groundBasis01 Lx Ly +
        groundBasis10 Lx Ly + groundBasis11 Lx Ly) := by
  have hexp := isToricGroundState_eq_basis_expansion hLx2 hLy2
    (dengIsotropic_isToricGroundState Lx Ly hLx2 hLy2)
  obtain ⟨h1, h2, h3, h4⟩ := frrbmWave_dengIsotropic_even_lattice_signs Lx Ly hLx hLy
  simp only [frrbmState_apply] at hexp
  rw [h1, h2, h3, h4] at hexp
  rw [hexp]
  ext S
  simp

/-- Full Hilbert-space formula for the anisotropic Scenario A FRRBM ground state (Section 6):
$|\Psi_{\mathrm{aniso}}\rangle = 4^{L_x L_y} (|00\rangle + |01\rangle + |10\rangle +
|11\rangle)$ on every torus. -/
theorem frrbmState_anisotropicScenarioA_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hLx2 : 2 ≤ Lx) (hLy2 : 2 ≤ Ly) :
    frrbmState anisotropicScenarioAParams Lx Ly =
      (4 : ℂ) ^ (Lx * Ly) • (groundBasis00 Lx Ly + groundBasis01 Lx Ly +
        groundBasis10 Lx Ly + groundBasis11 Lx Ly) := by
  have hexp := isToricGroundState_eq_basis_expansion hLx2 hLy2
    (anisotropicScenarioA_isToricGroundState Lx Ly hLx2 hLy2)
  obtain ⟨h1, h2, h3, h4⟩ := frrbmWave_anisotropicScenarioA_sectors_equal Lx Ly
  have hc : (-2 : ℂ) ^ (Lx * Ly) * (-2 : ℂ) ^ (Lx * Ly) = (4 : ℂ) ^ (Lx * Ly) := by
    rw [← mul_pow]; norm_num
  simp only [frrbmState_apply] at hexp
  rw [h2, h3, h4, h1, hc] at hexp
  rw [hexp]
  ext S
  simp

private lemma cos_add_int_mul_pi' (z : ℂ) (k : ℤ) :
    Complex.cos (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.cos z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show z + (((n : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (z + ((n : ℤ) : ℂ) * Real.pi) + Real.pi
      by push_cast; ring, Complex.cos_add_pi, ih, zpow_add₀ (by norm_num), zpow_one]; ring
  | pred n ih =>
    have h := Complex.cos_add_pi (z + ((-n : ℤ) : ℂ) * Real.pi - Real.pi)
    simp only [sub_add_cancel] at h
    rw [show z + ((-n - 1 : ℤ) : ℂ) * Real.pi = (z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi by
      push_cast; ring, show Complex.cos ((z + ((-n : ℤ) : ℂ) * Real.pi) - Real.pi) =
        -Complex.cos (z + ((-n : ℤ) : ℂ) * Real.pi) by rw [h, neg_neg], ih,
      zpow_sub₀ (by norm_num), zpow_one]; norm_num; ring

private lemma neg_one_zpow_pm {q : ℤ} : (-1 : ℂ) ^ q = 1 ∨ (-1 : ℂ) ^ q = -1 := by
  rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; rw [show k + k = 2 * k by omega, zpow_mul]; norm_num
  · right; rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num

private lemma cosh_int_halfPi_I_mul_add (M : ℤ) (s : Bool) (w3 : ℂ) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      Complex.cosh ((M : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) + w3 * (bitSpin s : ℂ)) =
        ε * (if Even M then Complex.cosh w3 else Complex.I * Complex.sinh w3) := by
  have hI2 : Complex.I * (-Complex.I) = 1 := by simp
  rcases Int.even_or_odd M with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hev : Even M := ⟨q, hq⟩; simp only [hev, ↓reduceIte]
    have hq' : (M : ℂ) = 2 * (q : ℂ) := by exact_mod_cast (by omega : M = 2 * q)
    refine ⟨(-1 : ℂ) ^ q, neg_one_zpow_pm, ?_⟩
    rw [hq', show 2 * (q : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) + w3 * (bitSpin s : ℂ) =
        ((-Complex.I * w3 * (bitSpin s : ℂ)) + (q : ℂ) * Real.pi) * Complex.I by
        linear_combination -(w3 * (bitSpin s : ℂ)) * hI2, Complex.cosh_mul_I,
      cos_add_int_mul_pi']
    congr 1
    cases s <;> simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
      mul_one, mul_neg]
    · rw [show -Complex.I * w3 = -(w3 * Complex.I) by ring, Complex.cos_neg, Complex.cos_mul_I]
    · rw [show -(-Complex.I * w3) = w3 * Complex.I by ring, Complex.cos_mul_I]
  · have hodd : ¬Even M := by rintro ⟨r, hr⟩; omega
    simp only [hodd, ↓reduceIte]; have hq' : (M : ℂ) = 2 * (q : ℂ) + 1 := by exact_mod_cast hq
    have hstep : Complex.cosh ((M : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) +
          w3 * (bitSpin s : ℂ)) =
        (-1 : ℂ) ^ q * Complex.sin (Complex.I * w3 * (bitSpin s : ℂ)) := by
      rw [hq', show (2 * (q : ℂ) + 1) * ((Real.pi / 2 : ℂ) * Complex.I) + w3 * (bitSpin s : ℂ) =
          ((Real.pi / 2 - Complex.I * w3 * (bitSpin s : ℂ)) + (q : ℂ) * Real.pi) * Complex.I by
          linear_combination -(w3 * (bitSpin s : ℂ)) * hI2, Complex.cosh_mul_I,
        cos_add_int_mul_pi', Complex.cos_pi_div_two_sub]
    cases s <;> simp only [bitSpin_false, bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg,
      mul_one, mul_neg] at hstep ⊢
    · refine ⟨(-1 : ℂ) ^ q, neg_one_zpow_pm, ?_⟩
      rw [hstep, mul_comm Complex.I w3, Complex.sin_mul_I]; ring
    · refine ⟨-((-1 : ℂ) ^ q), ?_, ?_⟩
      · rcases neg_one_zpow_pm (q := q) with hq1 | hq1 <;> simp [hq1]
      · rw [hstep, show -(Complex.I * w3) = -(w3 * Complex.I) by ring, Complex.sin_neg,
          Complex.sin_mul_I]; ring

private lemma gammaVertex_three_halfPi_sign (W : FRRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (hbv : W.bv = 0) (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ) (w3 : ℂ)
    (hw0 : W.wv (σ 0) = (m0 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I))
    (hw1 : W.wv (σ 1) = (m1 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I))
    (hw2 : W.wv (σ 2) = (m2 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I))
    (hw3 : W.wv (σ 3) = w3) (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ gammaVertex W Lx Ly v S =
      ε * (if Even (m0 + m1 + m2) then 2 * Complex.cosh w3
        else 2 * Complex.I * Complex.sinh w3) := by
  let edgeAt : Fin 4 → TorusEdge Lx Ly := fun j ↦ match j with
    | 0 => vertexEdge1 v | 1 => vertexEdge2 v | 2 => vertexEdge3 v | 3 => vertexEdge4 v
  have hsum_perm : W.wv 0 * spinAtC S (vertexEdge1 v) + W.wv 1 * spinAtC S (vertexEdge2 v) +
        W.wv 2 * spinAtC S (vertexEdge3 v) + W.wv 3 * spinAtC S (vertexEdge4 v) =
      ∑ j : Fin 4, W.wv (σ j) * spinAtC S (edgeAt (σ j)) := by
    rw [show W.wv 0 * spinAtC S (vertexEdge1 v) + W.wv 1 * spinAtC S (vertexEdge2 v) +
        W.wv 2 * spinAtC S (vertexEdge3 v) + W.wv 3 * spinAtC S (vertexEdge4 v) =
        ∑ j : Fin 4, W.wv j * spinAtC S (edgeAt j) by simp [Fin.sum_univ_four, edgeAt],
      ← Equiv.sum_comp σ (fun j ↦ W.wv j * spinAtC S (edgeAt j))]
  rw [gammaVertex_def, hbv, zero_add, hsum_perm, Fin.sum_univ_four, hw0, hw1, hw2, hw3]
  set b0 : Bool := S (edgeEquiv Lx Ly (edgeAt (σ 0)))
  set b1 : Bool := S (edgeEquiv Lx Ly (edgeAt (σ 1)))
  set b2 : Bool := S (edgeEquiv Lx Ly (edgeAt (σ 2)))
  set b3 : Bool := S (edgeEquiv Lx Ly (edgeAt (σ 3)))
  let M : ℤ := m0 * (if b0 then (-1 : ℤ) else 1) + m1 * (if b1 then (-1 : ℤ) else 1) +
    m2 * (if b2 then (-1 : ℤ) else 1)
  have hs (b : Bool) : (bitSpin b : ℂ) = ((if b then (-1 : ℤ) else 1 : ℤ) : ℂ) := by
    cases b <;> simp
  have harg : (m0 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) * spinAtC S (edgeAt (σ 0)) +
      (m1 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) * spinAtC S (edgeAt (σ 1)) +
      (m2 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) * spinAtC S (edgeAt (σ 2)) +
      w3 * spinAtC S (edgeAt (σ 3)) =
      (M : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) + w3 * (bitSpin b3 : ℂ) := by
    simp only [spinAtC_def, spinAt_def, b0, b1, b2, b3, hs, M, Int.cast_add, Int.cast_mul]; ring
  rw [harg]
  obtain ⟨ε, hε, hcosh⟩ := cosh_int_halfPi_I_mul_add M b3 w3
  have hM : Even M ↔ Even (m0 + m1 + m2) := by
    dsimp only [M]
    cases b0 <;> cases b1 <;> cases b2 <;> simp [Int.even_iff] <;> omega
  refine ⟨ε, hε, ?_⟩
  rw [hcosh]
  by_cases h : Even (m0 + m1 + m2)
  · simp only [h, hM.mpr h, ↓reduceIte]; ring
  · simp only [h, mt hM.mp h, ↓reduceIte]; ring

private lemma prod_pm_one_mul {α : Type*} (T : Finset α) (f : α → ℂ) (c : ℂ)
    (hf : ∀ a ∈ T, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ f a = ε * c) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (∏ a ∈ T, f a) = ε * c ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, Or.inl rfl, by simp⟩
  | @insert a U ha ih =>
    rcases hf a (Finset.mem_insert_self a U) with ⟨εa, hεa, hfa⟩
    rcases ih (fun u hu ↦ hf u (Finset.mem_insert_of_mem hu)) with ⟨εU, hεU, hprod⟩
    refine ⟨εa * εU, ?_, ?_⟩
    · rcases hεa with rfl | rfl <;> rcases hεU with rfl | rfl <;> simp
    · rw [Finset.prod_insert ha, hfa, hprod, Finset.card_insert_of_notMem ha, pow_succ']; ring

private lemma prod_bitSpin_pm {Lx Ly : ℕ} (S : SpinConfig Lx Ly) :
    (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) = 1 ∨
      (∏ i : Fin (numQubits Lx Ly), (bitSpin (S i) : ℂ)) = -1 := by
  obtain ⟨ε, hε, hprod⟩ := prod_pm_one_mul Finset.univ
    (fun i : Fin (numQubits Lx Ly) ↦ (bitSpin (S i) : ℂ)) 1
    (fun i _ ↦ by cases S i <;> [exact ⟨1, Or.inl rfl, by simp⟩; exact ⟨-1, Or.inr rfl, by simp⟩])
  simpa [hprod] using hε

/-- **FRRBM Sign-Only Ground-State Limitation (Section 6)**: for any FRRBM parameter set
$(a, b_v, b_f, w_f) = (0, 0, 0, \frac{\pi}{4}i)$ whose vertex weights $w_v$ belong to Scenario A
or Scenario B (up to any permutation of the four lattice directions), the amplitudes of all four
logical sector representatives $S_1, S_2, S_3, S_4$ differ at most by relative factors of $\pm 1$:
$\Psi(S_k) = \pm \Psi(S_1)$ for $k = 2, 3, 4$. -/
theorem frrbm_sector_sign_ratio (W : FRRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (ha : W.a = 0) (hbv : W.bv = 0) (hbf : W.bf = 0)
    (hwf : ∀ j : Fin 4, W.wf j = (Real.pi / 4 : ℂ) * Complex.I)
    (hwv : (∀ j : Fin 4, ∃ n : ℤ, W.wv j = (n : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I)) ∨
      (∃ (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ) (w3 : ℂ),
        W.wv (σ 0) = (m0 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 1) = (m1 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 2) = (m2 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧ W.wv (σ 3) = w3)) :
    (frrbmWave W Lx Ly (configS2 Lx Ly) = frrbmWave W Lx Ly (configS1 Lx Ly) ∨
      frrbmWave W Lx Ly (configS2 Lx Ly) = -frrbmWave W Lx Ly (configS1 Lx Ly)) ∧
    (frrbmWave W Lx Ly (configS3 Lx Ly) = frrbmWave W Lx Ly (configS1 Lx Ly) ∨
      frrbmWave W Lx Ly (configS3 Lx Ly) = -frrbmWave W Lx Ly (configS1 Lx Ly)) ∧
    (frrbmWave W Lx Ly (configS4 Lx Ly) = frrbmWave W Lx Ly (configS1 Lx Ly) ∨
      frrbmWave W Lx Ly (configS4 Lx Ly) = -frrbmWave W Lx Ly (configS1 Lx Ly)) := by
  obtain ⟨σ, m0, m1, m2, w3, hw0, hw1, hw2, hw3⟩ :
      ∃ (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ) (w3 : ℂ),
        W.wv (σ 0) = (m0 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 1) = (m1 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 2) = (m2 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧ W.wv (σ 3) = w3 := by
    rcases hwv with hA | hB
    · choose n hn using hA; exact ⟨Equiv.refl _, n 0, n 1, n 2, W.wv 3, hn 0, hn 1, hn 2, rfl⟩
    · exact hB
  let C : ℂ := (if Even (m0 + m1 + m2) then 2 * Complex.cosh w3
    else 2 * Complex.I * Complex.sinh w3) ^ (Lx * Ly) * (-2 : ℂ) ^ (Lx * Ly)
  have hwave_pm (S : SpinConfig Lx Ly) (hflux : ∀ f : Fin Lx × Fin Ly, faceFlux f S = 1) :
      ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ frrbmWave W Lx Ly S = ε * C := by
    rw [frrbmWave_def, ha, zero_mul, Complex.exp_zero, one_mul,
      prod_gammaFace_eq_dengIsotropic W Lx Ly hbf hwf,
      prod_gammaFace_dengIsotropic_of_flux_free Lx Ly S hflux]
    obtain ⟨εv, hεv, hv⟩ := prod_pm_one_mul Finset.univ
      (fun v : Fin Lx × Fin Ly ↦ gammaVertex W Lx Ly v S)
      (if Even (m0 + m1 + m2) then 2 * Complex.cosh w3 else 2 * Complex.I * Complex.sinh w3)
      (fun v _ ↦ gammaVertex_three_halfPi_sign W Lx Ly hbv σ m0 m1 m2 w3 hw0 hw1 hw2 hw3 v S)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hv
    obtain hs | hs := prod_bitSpin_pm S
    · refine ⟨εv, hεv, ?_⟩; rw [hv, hs]; dsimp only [C]; ring
    · refine ⟨-εv, by rcases hεv with rfl | rfl <;> simp, ?_⟩
      rw [hv, hs]; dsimp only [C]; ring
  have hcmp (S : SpinConfig Lx Ly) (hflux : ∀ f, faceFlux f S = 1) :
      frrbmWave W Lx Ly S = frrbmWave W Lx Ly (configS1 Lx Ly) ∨
        frrbmWave W Lx Ly S = -frrbmWave W Lx Ly (configS1 Lx Ly) := by
    obtain ⟨ε1, hε1, h1⟩ := hwave_pm (configS1 Lx Ly) (configS1_to_S4_flux_free Lx Ly).1
    obtain ⟨ε, hε, hS⟩ := hwave_pm S hflux
    rcases hε1 with rfl | rfl <;> rcases hε with rfl | rfl <;> simp [h1, hS]
  obtain ⟨_, h2, h3, h4⟩ := configS1_to_S4_flux_free Lx Ly
  exact ⟨hcmp _ h2, hcmp _ h3, hcmp _ h4⟩

/-- Modulus equality across the four logical sector representatives $S_1, S_2, S_3, S_4$,
an immediate corollary of `frrbm_sector_sign_ratio`. -/
theorem frrbm_sector_magnitudes_equal (W : FRRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (ha : W.a = 0) (hbv : W.bv = 0) (hbf : W.bf = 0)
    (hwf : ∀ j : Fin 4, W.wf j = (Real.pi / 4 : ℂ) * Complex.I)
    (hwv : (∀ j : Fin 4, ∃ n : ℤ, W.wv j = (n : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I)) ∨
      (∃ (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ) (w3 : ℂ),
        W.wv (σ 0) = (m0 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 1) = (m1 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 2) = (m2 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧ W.wv (σ 3) = w3)) :
    ‖frrbmWave W Lx Ly (configS1 Lx Ly)‖ = ‖frrbmWave W Lx Ly (configS2 Lx Ly)‖ ∧
    ‖frrbmWave W Lx Ly (configS1 Lx Ly)‖ = ‖frrbmWave W Lx Ly (configS3 Lx Ly)‖ ∧
    ‖frrbmWave W Lx Ly (configS1 Lx Ly)‖ = ‖frrbmWave W Lx Ly (configS4 Lx Ly)‖ := by
  obtain ⟨h2, h3, h4⟩ := frrbm_sector_sign_ratio W Lx Ly ha hbv hbf hwf hwv
  exact ⟨by rcases h2 with h | h <;> simp [h], by rcases h3 with h | h <;> simp [h],
    by rcases h4 with h | h <;> simp [h]⟩

/-- Corollary of `frrbm_sector_sign_ratio`: no Scenario A or Scenario B FRRBM parameter set
can achieve $1 : 2 : 3 : 4$ amplitude ratios across the four topological ground-state sectors. -/
theorem frrbm_no_unequal_sector_ratios (W : FRRBMParams) (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (ha : W.a = 0) (hbv : W.bv = 0) (hbf : W.bf = 0)
    (hwf : ∀ j : Fin 4, W.wf j = (Real.pi / 4 : ℂ) * Complex.I)
    (hwv : (∀ j : Fin 4, ∃ n : ℤ, W.wv j = (n : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I)) ∨
      (∃ (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ) (w3 : ℂ),
        W.wv (σ 0) = (m0 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 1) = (m1 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧
        W.wv (σ 2) = (m2 : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) ∧ W.wv (σ 3) = w3))
    (hne : frrbmWave W Lx Ly (configS1 Lx Ly) ≠ 0) :
    frrbmWave W Lx Ly (configS2 Lx Ly) ≠ 2 * frrbmWave W Lx Ly (configS1 Lx Ly) := by
  intro hratio; have heq := (frrbm_sector_magnitudes_equal W Lx Ly ha hbv hbf hwf hwv).1
  rw [hratio, norm_mul, Complex.norm_ofNat] at heq
  have hpos : 0 < ‖frrbmWave W Lx Ly (configS1 Lx Ly)‖ := norm_pos_iff.mpr hne; linarith

end

end Papers.arxiv_2407_01451
