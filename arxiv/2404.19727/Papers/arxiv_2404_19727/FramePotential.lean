module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Elaine Wong, Caio Alves,
   Sarah Chehade, Ryan Bennink, "Expressiveness of Commutative Quantum Circuits: A Probabilistic
   Approach", arXiv:2404.19727v2, https://arxiv.org/abs/2404.19727, DOI:
   https://doi.org/10.1109/TQE.2024.3488518. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19727.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Frame Potential as Random-Walk Recurrence Probability and Monotonicity

Formalization of Section 2.2 (`sec:FPasProb`) and Section 4 (`eq_compFUP2`) of
*Expressiveness of Commutative Quantum Circuits: A Probabilistic Approach* (`arXiv:2404.19727`):

- Fourier orthogonality on `[-π, π]^N` (`integral_exp_paramBox`) and exact Fourier inversion for
  finitely supported distributions on `ℤ^N` (`pmf_zero_eq_box_integral`).
- **Theorem 1** (`thm_main`, `CommCircuit.framePotential_eq_walkPMF_zero`):
  `ℱ_U(t) = P(W_t = 0)` for all `t : ℕ`, together with the single-box integral formula
  `CommCircuit.framePotential_eq_single_integral`.
- **Equation `eq_compFUP2`** (`CommCircuit.framePotential_eq_tsum_sumPMF_sq`):
  `ℱ_U(t) = ∑' s, P(S_t = s)^2`.
- **Corollary 1** (`cor:monotone`, `CommCircuit.framePotential_antitone_extend` and
  `CommCircuit.expressiveness_monotone_extend`): adding commuting diagonal integer-eigenvalue
  Hamiltonians decreases the frame potential and increases expressiveness.
- **Formalization Note 1** (`def_VU_row_selection_false`): concrete `n = 2, N = 2` counterexample
  showing that a general full-rank lattice `lat(W) = span_ℤ(Δ)` need not admit a `ℤ`-basis
  selected directly from rows of `Δ` (`def_VU`, `main.tex:293-295`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_19727

open scoped BigOperators Matrix
open MeasureTheory

/-- One-dimensional Fourier orthogonality on `[-π, π]`:
`∫ x in [-π, π], exp (i k x) dx = 2π` if `k = 0` and `0` if `k ≠ 0`. -/
theorem integral_exp_Icc_neg_pi_pi (k : ℤ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, mul_one, Complex.real_smul]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hne]
    have hdiff : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hper : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) *
            Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hper, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hdiff, sub_self, zero_div]

/-- Volume of the parameter box `[-π, π]^N`. -/
theorem volume_paramBox (N : ℕ) :
    volume (paramBox N) = ENNReal.ofReal ((2 * Real.pi) ^ N) := by
  rw [paramBox_eq, volume_pi, Measure.pi_pi]
  have h1 : volume (Set.Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- `N`-dimensional Fourier orthogonality on `[-π, π]^N`:
`∫ θ in [-π, π]^N, exp (i ∑ j, θ_j w_j) dθ = (2π)^N` if `w = 0` and `0` otherwise. -/
theorem integral_exp_paramBox {N : ℕ} (w : Fin N → ℤ) :
    ∫ θ in paramBox N, Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) =
      if w = 0 then ((2 * Real.pi : ℂ) ^ N) else 0 := by
  have hmeas : volume.restrict (paramBox N) =
      Measure.pi (fun _ : Fin N ↦ volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    rw [paramBox_eq, volume_pi, ← Measure.restrict_pi_pi]
  have hprod : ∀ θ : Fin N → ℝ,
      Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) =
        ∏ j : Fin N, Complex.exp (Complex.I * (w j : ℂ) * (θ j : ℂ)) := by
    intro θ
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  simp_rw [hprod]
  rw [hmeas]
  have hpi := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin N ↦ volume.restrict (Set.Icc (-Real.pi) Real.pi))
    (fun (j : Fin N) (x : ℝ) ↦ Complex.exp (Complex.I * (w j : ℂ) * (x : ℂ)))
  rw [hpi]
  simp_rw [integral_exp_Icc_neg_pi_pi]
  by_cases hw : w = 0
  · subst hw
    simp [Finset.prod_const]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]
    have hex : ∃ j : Fin N, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [hj₀]

/-- Fourier inversion for any finitely supported probability mass function on `ℤ^N`:
`p(0) = (2π)^(-N) ∫_{[-π, π]^N} (∑' w, p(w) exp(i θ · w)) dθ`. -/
theorem pmf_zero_eq_box_integral {N : ℕ} (p : PMF (Fin N → ℤ)) (hp : p.support.Finite) :
    ((p 0).toReal : ℂ) =
      (((2 * Real.pi) ^ N : ℝ)⁻¹ : ℂ) *
        ∫ θ in paramBox N,
          ∑' w : Fin N → ℤ, ((p w).toReal : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) := by
  have htsum : ∀ θ : Fin N → ℝ,
      (∑' w : Fin N → ℤ, ((p w).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ))) =
      ∑ w ∈ hp.toFinset, ((p w).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) := by
    intro θ
    refine tsum_eq_sum fun w hw ↦ ?_
    have h0 : p w = 0 := by
      by_contra hne
      exact hw (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
    simp [h0]
  simp_rw [htsum]
  have hint : ∀ w ∈ hp.toFinset,
      IntegrableOn (fun θ : Fin N → ℝ ↦ ((p w).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ))) (paramBox N) volume := by
    intro w _
    refine ContinuousOn.integrableOn_compact (isCompact_paramBox N) ?_
    exact (by fun_prop : Continuous fun θ : Fin N → ℝ ↦ ((p w).toReal : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ))).continuousOn
  rw [MeasureTheory.integral_finsetSum hp.toFinset hint]
  have hterm : ∀ w ∈ hp.toFinset,
      ∫ θ in paramBox N, ((p w).toReal : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)) =
      if w = 0 then ((p 0).toReal : ℂ) * ((2 * Real.pi : ℂ) ^ N) else 0 := by
    intro w _
    rw [MeasureTheory.integral_const_mul, integral_exp_paramBox]
    split_ifs with hw
    · subst hw; rfl
    · simp
  rw [Finset.sum_congr rfl hterm]
  have hsum : (∑ w ∈ hp.toFinset,
      if w = 0 then ((p 0).toReal : ℂ) * ((2 * Real.pi : ℂ) ^ N) else 0) =
      ((p 0).toReal : ℂ) * ((2 * Real.pi : ℂ) ^ N) := by
    by_cases h0 : (0 : Fin N → ℤ) ∈ hp.toFinset
    · rw [Finset.sum_ite_eq' hp.toFinset (0 : Fin N → ℤ),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn)]
    · have hp0 : p 0 = 0 := by
        by_contra hne
        exact h0 (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
      rw [Finset.sum_ite_eq' hp.toFinset (0 : Fin N → ℤ),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      simp [hp0]
  rw [hsum]
  have hne : ((2 * Real.pi : ℂ) ^ N) ≠ 0 := by
    exact_mod_cast (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) N).ne'
  push_cast
  field_simp [hne]

namespace CommCircuit

variable {n N : ℕ}

/-- Single-box integral formula for the frame potential:
`ℱ_U(t) = (2π)^(-N) ∫_{[-π, π]^N} F_U(0, θ)^t dθ`. -/
theorem framePotential_eq_single_integral (C : CommCircuit n N) (t : ℕ) :
    framePotential C.unitary C.psi0 t =
      ((2 * Real.pi) ^ N)⁻¹ * ∫ θ in paramBox N, (fidelity C.unitary C.psi0 0 θ) ^ t := by
  have hfin := C.walkPMF_support_finite t
  have hinner : ∀ θ : Fin N → ℝ,
      ∫ θ' in paramBox N, (fidelity C.unitary C.psi0 θ θ') ^ t =
        (C.walkPMF t 0).toReal * (2 * Real.pi) ^ N := by
    intro θ
    apply Complex.ofReal_injective
    have hofReal : ((∫ θ' in paramBox N, (fidelity C.unitary C.psi0 θ θ') ^ t : ℝ) : ℂ) =
        ∫ θ' in paramBox N, (((fidelity C.unitary C.psi0 θ θ') ^ t : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    rw [hofReal]
    have hfun : (fun θ' : Fin N → ℝ ↦ (((fidelity C.unitary C.psi0 θ θ') ^ t : ℝ) : ℂ)) =
        fun θ' : Fin N → ℝ ↦ ∑ w ∈ hfin.toFinset,
          (((C.walkPMF t w).toReal : ℂ) *
            Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)))) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ' j : ℂ) * (w j : ℂ)) := by
      funext θ'
      have hsub : fidelity C.unitary C.psi0 θ θ' = fidelity C.unitary C.psi0 0 (θ' - θ) := by
        rw [C.fidelity_eq_norm_sq_sub, C.fidelity_eq_norm_sq_sub, sub_zero]
      rw [hsub, Complex.ofReal_pow, C.fidelity_pow_eq_charFun_walkPMF]
      rw [tsum_eq_sum (s := hfin.toFinset) (fun w hw ↦ by
        have h0 : C.walkPMF t w = 0 := by
          by_contra hne
          exact hw (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))
        simp [h0])]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hfun]
    have hint : ∀ w ∈ hfin.toFinset,
        IntegrableOn (fun θ' : Fin N → ℝ ↦
          (((C.walkPMF t w).toReal : ℂ) *
            Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)))) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ' j : ℂ) * (w j : ℂ)))
          (paramBox N) volume := fun w _ ↦
      ContinuousOn.integrableOn_compact (isCompact_paramBox N)
        (by fun_prop : Continuous fun θ' : Fin N → ℝ ↦
          (((C.walkPMF t w).toReal : ℂ) *
            Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)))) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ' j : ℂ) * (w j : ℂ))).continuousOn
    rw [MeasureTheory.integral_finsetSum hfin.toFinset hint]
    have hterm : ∀ w ∈ hfin.toFinset,
        ∫ θ' in paramBox N,
          (((C.walkPMF t w).toReal : ℂ) *
            Complex.exp (-(Complex.I * ∑ j : Fin N, (θ j : ℂ) * (w j : ℂ)))) *
            Complex.exp (Complex.I * ∑ j : Fin N, (θ' j : ℂ) * (w j : ℂ)) =
        if w = 0 then ((C.walkPMF t 0).toReal : ℂ) * ((2 * Real.pi : ℂ) ^ N) else 0 := by
      intro w _
      rw [MeasureTheory.integral_const_mul, integral_exp_paramBox]
      split_ifs with hw
      · subst hw
        simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    have h0mem : (0 : Fin N → ℤ) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff]
      intro h0
      have hpos := C.walkPMF_zero_pos t
      rw [h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl _ hpos
    rw [Finset.sum_ite_eq' hfin.toFinset (0 : Fin N → ℤ),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h0mem hn)]
    push_cast
    rfl
  rw [framePotential_eq]
  simp_rw [hinner]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, volume_paramBox,
    ENNReal.toReal_ofReal (by positivity)]
  have hpow : (2 * Real.pi) ^ (2 * N) = (2 * Real.pi) ^ N * (2 * Real.pi) ^ N := by
    rw [show 2 * N = N + N by omega, pow_add]
  have hne : (2 * Real.pi) ^ N ≠ 0 := (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) N).ne'
  rw [hpow]
  field_simp [hne]

/-- **Theorem 1** (`thm_main`, `eq_FPWt0` of `arXiv:2404.19727`):
for any commutative quantum circuit `U` with integer-eigenvalue diagonal Hamiltonians and
associated random walk `W_t = D_1 + ⋯ + D_t`, the frame potential equals the return probability
`ℱ_U(t) = P(W_t = 0)` for all `t : ℕ`. -/
theorem framePotential_eq_walkPMF_zero (C : CommCircuit n N) (t : ℕ) :
    framePotential C.unitary C.psi0 t = (C.walkPMF t 0).toReal := by
  rw [C.framePotential_eq_single_integral]
  apply Complex.ofReal_injective
  have hinv := pmf_zero_eq_box_integral (C.walkPMF t) (C.walkPMF_support_finite t)
  rw [hinv]
  push_cast
  congr 1
  have hofReal : ((∫ θ in paramBox N, (fidelity C.unitary C.psi0 0 θ) ^ t : ℝ) : ℂ) =
      ∫ θ in paramBox N, (((fidelity C.unitary C.psi0 0 θ) ^ t : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hofReal]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_paramBox N) fun θ _ ↦ ?_
  rw [Complex.ofReal_pow, C.fidelity_pow_eq_charFun_walkPMF]

/-- Positivity of the frame potential `ℱ_U(t) > 0` for all `t : ℕ`. -/
theorem framePotential_pos (C : CommCircuit n N) (t : ℕ) :
    0 < framePotential C.unitary C.psi0 t := by
  rw [C.framePotential_eq_walkPMF_zero]
  exact C.walkPMF_zero_pos t

/-- Equation `eq_compFUP2` of `arXiv:2404.19727`:
`ℱ_U(t) = ∑' s, P(S_t = s)^2` where `S_t = K_1 + ⋯ + K_t`. -/
theorem framePotential_eq_tsum_sumPMF_sq (C : CommCircuit n N) (t : ℕ) :
    framePotential C.unitary C.psi0 t = ∑' s : Fin N → ℤ, ((C.sumPMF t s).toReal) ^ 2 := by
  rw [C.framePotential_eq_walkPMF_zero, C.walkPMF_zero_eq_tsum_sumPMF_sq]

/-- Projection of `walkPMF` of an extended circuit onto the first `N` coordinates equals `walkPMF`
of the base circuit. -/
theorem walkPMF_map_castLE {N' : ℕ} (C : CommCircuit n N) (C' : CommCircuit n N')
    (hN : N ≤ N') (hpsi : C'.psi0 = C.psi0)
    (heig : ∀ x (j : Fin N), C'.eigval x (Fin.castLE hN j) = C.eigval x j) (t : ℕ) :
    (C'.walkPMF t).map (fun w j ↦ w (Fin.castLE hN j)) = C.walkPMF t := by
  let proj : (Fin N' → ℤ) → (Fin N → ℤ) := fun w j ↦ w (Fin.castLE hN j)
  have hbasis : C'.basisPMF = C.basisPMF := by
    ext x
    rw [C'.basisPMF_apply, C.basisPMF_apply, C'.basisWeight_eq, C.basisWeight_eq, hpsi]
  have hwave : C'.wavePMF.map proj = C.wavePMF := by
    rw [C'.wavePMF_eq_map, C.wavePMF_eq_map, PMF.map_comp, hbasis]
    congr 1
    funext x j
    exact heig x j
  have hdiff : C'.diffPMF.map proj = C.diffPMF := by
    rw [C'.diffPMF_eq_bind, C.diffPMF_eq_bind, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    rw [← hwave, PMF.bind_map]
    congr 1
    funext k
    simp only [Function.comp_apply, PMF.map_comp]
    rfl
  induction t with
  | zero =>
    ext w
    rw [C'.walkPMF_zero, C.walkPMF_zero, PMF.map_apply, PMF.pure_apply]
    rw [tsum_eq_single (0 : Fin N' → ℤ)]
    · have h0 : (fun _ : Fin N ↦ (0 : ℤ)) = 0 := rfl
      simp [h0]
    · intro a ha
      simp [ha]
  | succ t ih =>
    rw [C'.walkPMF_succ, C.walkPMF_succ, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    rw [← ih, PMF.bind_map]
    congr 1
    funext w
    rw [← hdiff]
    simp only [Function.comp_apply, PMF.map_comp]
    rfl

/-- **Corollary 1** (`cor:monotone` of `arXiv:2404.19727`):
augmenting a commutative circuit `U` with additional commuting diagonal integer-eigenvalue
Hamiltonians decreases (non-strictly) the frame potential `ℱ_{U'}(t) ≤ ℱ_U(t)` for all `t`. -/
theorem framePotential_antitone_extend {N' : ℕ} (C : CommCircuit n N) (C' : CommCircuit n N')
    (hN : N ≤ N') (hpsi : C'.psi0 = C.psi0)
    (heig : ∀ x (j : Fin N), C'.eigval x (Fin.castLE hN j) = C.eigval x j) (t : ℕ) :
    framePotential C'.unitary C'.psi0 t ≤ framePotential C.unitary C.psi0 t := by
  rw [C'.framePotential_eq_walkPMF_zero, C.framePotential_eq_walkPMF_zero]
  have hproj := walkPMF_map_castLE C C' hN hpsi heig t
  have hle : C'.walkPMF t 0 ≤ C.walkPMF t 0 := by
    rw [← hproj, PMF.map_apply]
    have h0 : (0 : Fin N → ℤ) = fun j ↦ (0 : Fin N' → ℤ) (Fin.castLE hN j) := rfl
    have hts := le_tsum (f := fun a : Fin N' → ℤ ↦
      if (0 : Fin N → ℤ) = (fun j ↦ a (Fin.castLE hN j)) then C'.walkPMF t a else 0) 0
    simpa [h0] using hts
  exact ENNReal.toReal_mono ((C.walkPMF t).apply_ne_top 0) hle

/-- Monotonicity of expressiveness under circuit augmentation (immediate consequence of
Corollary 1, `cor:monotone` of `arXiv:2404.19727`): `ℰ_U(t) ≤ ℰ_{U'}(t)`. -/
theorem expressiveness_monotone_extend {N' : ℕ} (C : CommCircuit n N) (C' : CommCircuit n N')
    (hN : N ≤ N') (hpsi : C'.psi0 = C.psi0)
    (heig : ∀ x (j : Fin N), C'.eigval x (Fin.castLE hN j) = C.eigval x j) (t : ℕ) :
    expressiveness C.unitary C.psi0 t ≤ expressiveness C'.unitary C'.psi0 t := by
  rw [expressiveness_eq, expressiveness_eq]
  exact div_le_div_of_nonneg_left (haarFramePotential_pos n t).le
    (C'.framePotential_pos t) (framePotential_antitone_extend C C' hN hpsi heig t)

end CommCircuit

/-! ### Formalization Note 1: Counterexample to `def_VU` Row-Selected Basis Claim -/

/-- Counterexample witness for `def_VU` (`main.tex:293-295`): on `n = 2` qubits with `N = 2`
commuting integer-eigenvalue Hamiltonians `H₁ = diag(0, 2, 5, 0)` and `H₂ = diag(0, 0, 0, 1)`
in the uniform superposition state `|+⟩^{⊗ 2}`, the Hamiltonians are linearly independent, every
computational basis state has positive weight (`∀ x, 0 < C.basisWeight x`), `Var(K)` is positive
definite, and `lat(W) = ℤ²` has lattice volume `V_U = 1`, yet no `2 × 2` matrix whose rows are
selected from `Δ = support(D)` (or from all eigenvalue differences `{k_x - k_y}`) has
`|det(M)| = 1`. -/
theorem def_VU_row_selection_false :
    ∃ C : CommCircuit 2 2,
      LinearIndependent ℂ C.hamiltonian ∧
      (∀ x : QubitBasis 2, 0 < C.basisWeight x) ∧
      C.covMatrixK.PosDef ∧
      C.latticeVolume = 1 ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℤ, (∀ i : Fin 2, M i ∈ C.supportDiff) →
        M.det.natAbs ≠ C.latticeVolume) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℤ,
        (∀ i : Fin 2, ∃ x y : QubitBasis 2, M i = C.eigval x - C.eigval y) →
          M.det.natAbs ≠ C.latticeVolume) := by
  let eig : QubitBasis 2 → Fin 2 → ℤ := fun x j ↦
    match x 0, x 1, j with
    | false, false, 0 => 0
    | false, false, 1 => 0
    | false, true, 0 => 2
    | false, true, 1 => 0
    | true, false, 0 => 5
    | true, false, 1 => 0
    | true, true, 0 => 0
    | true, true, 1 => 1
  let psi : EuclideanSpace ℂ (QubitBasis 2) := WithLp.toLp 2 (fun _ ↦ ((1 / 2 : ℝ) : ℂ))
  have hnorm : ‖psi‖ = 1 := by
    have hsq : ‖psi‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [psi, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    nlinarith [norm_nonneg psi]
  let C : CommCircuit 2 2 := ⟨eig, psi, hnorm⟩
  have hlin : LinearIndependent ℂ C.hamiltonian := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let x1 : QubitBasis 2 := fun i ↦ if i = 0 then false else true
    let x3 : QubitBasis 2 := fun _ ↦ true
    have h1 := congr_fun (congr_fun hg x1) x1
    have h3 := congr_fun (congr_fun hg x3) x3
    simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, C.hamiltonian_apply, ↓reduceIte] at h1 h3
    have he10 : C.eigval x1 0 = 2 := rfl
    have he11 : C.eigval x1 1 = 0 := rfl
    have he30 : C.eigval x3 0 = 0 := rfl
    have he31 : C.eigval x3 1 = 1 := rfl
    rw [he10, he11] at h1
    rw [he30, he31] at h3
    simp only [Int.cast_ofNat, Int.cast_zero, Int.cast_one, mul_zero, add_zero, zero_add,
      mul_one] at h1 h3
    intro j
    fin_cases j
    · change g 0 = 0; linear_combination h1 / 2
    · change g 1 = 0; exact h3
  have hw_pos : ∀ x : QubitBasis 2, 0 < C.basisWeight x := fun x ↦ by
    rw [C.basisWeight_eq]
    change 0 < ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2
    norm_num
  have hmem_diff : ∀ x y : QubitBasis 2, eig x - eig y ∈ C.supportDiff :=
    fun x y ↦ C.mem_supportDiff_of_basisWeight_pos (hw_pos x) (hw_pos y)
  have he1 : (fun j : Fin 2 ↦ if j = 0 then (1 : ℤ) else 0) ∈ C.walkLattice := by
    let x0 : QubitBasis 2 := fun _ ↦ false
    let x1 : QubitBasis 2 := fun i ↦ if i = 0 then false else true
    let x2 : QubitBasis 2 := fun i ↦ if i = 0 then true else false
    have h20 : eig x1 - eig x0 ∈ C.walkLattice :=
      C.mem_walkLattice_of_mem_supportDiff (hmem_diff x1 x0)
    have h30 : eig x2 - eig x1 ∈ C.walkLattice :=
      C.mem_walkLattice_of_mem_supportDiff (hmem_diff x2 x1)
    have hsub : (eig x2 - eig x1) - (eig x1 - eig x0) =
        fun j : Fin 2 ↦ if j = 0 then (1 : ℤ) else 0 := by
      funext j
      fin_cases j <;> rfl
    rw [← hsub]
    exact AddSubgroup.sub_mem _ h30 h20
  have he2 : (fun j : Fin 2 ↦ if j = 1 then (1 : ℤ) else 0) ∈ C.walkLattice := by
    let x0 : QubitBasis 2 := fun _ ↦ false
    let x3 : QubitBasis 2 := fun _ ↦ true
    have h01 : eig x3 - eig x0 ∈ C.walkLattice :=
      C.mem_walkLattice_of_mem_supportDiff (hmem_diff x3 x0)
    have heq : eig x3 - eig x0 = fun j : Fin 2 ↦ if j = 1 then (1 : ℤ) else 0 := by
      funext j
      fin_cases j <;> rfl
    rw [← heq]
    exact h01
  have htop : C.walkLattice = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • (fun j : Fin 2 ↦ if j = 0 then (1 : ℤ) else 0) +
        v 1 • (fun j : Fin 2 ↦ if j = 1 then (1 : ℤ) else 0) := by
      funext j
      fin_cases j <;> simp
    rw [hv]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ he1 _) (AddSubgroup.zsmul_mem _ he2 _)
  have hvol : C.latticeVolume = 1 := by
    rw [C.latticeVolume_eq_index, htop, AddSubgroup.index_top]
  have hposDef : C.covMatrixK.PosDef := by
    rw [C.covMatrixK_posDef_iff_supportDiff_span]
    intro v hv
    let x0 : QubitBasis 2 := fun _ ↦ false
    let x1 : QubitBasis 2 := fun i ↦ if i = 0 then false else true
    let x3 : QubitBasis 2 := fun _ ↦ true
    have hv0 := hv (eig x1 - eig x0) (hmem_diff x1 x0)
    have hv1 := hv (eig x3 - eig x0) (hmem_diff x3 x0)
    simp only [Fin.sum_univ_two, Pi.sub_apply] at hv0 hv1
    have h0 : v 0 = 0 := by
      change v 0 * ((2 : ℤ) - (0 : ℤ) : ℤ) + v 1 * ((0 : ℤ) - (0 : ℤ) : ℤ) = 0 at hv0
      push_cast at hv0
      linarith
    have h1 : v 1 = 0 := by
      change v 0 * ((0 : ℤ) - (0 : ℤ) : ℤ) + v 1 * ((1 : ℤ) - (0 : ℤ) : ℤ) = 0 at hv1
      push_cast at hv1
      linarith
    funext j
    fin_cases j
    · exact h0
    · exact h1
  have hpair : ∀ (a b c d : QubitBasis 2),
      ((eig a 0 - eig b 0) * (eig c 1 - eig d 1) -
        (eig a 1 - eig b 1) * (eig c 0 - eig d 0)).natAbs ≠ 1 := by
    decide
  have hall_diff : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i : Fin 2, ∃ x y : QubitBasis 2, M i = C.eigval x - C.eigval y) →
        M.det.natAbs ≠ C.latticeVolume := by
    intro M hM
    rw [hvol]
    obtain ⟨x0, y0, hrow0⟩ := hM 0
    obtain ⟨x1, y1, hrow1⟩ := hM 1
    rw [Matrix.det_fin_two, hrow0, hrow1]
    exact hpair x0 y0 x1 y1
  refine ⟨C, hlin, hw_pos, hposDef, hvol, ?_, hall_diff⟩
  intro M hM
  refine hall_diff M fun i ↦ ?_
  have hd := hM i
  rw [C.mem_supportDiff_iff, C.diffPMF_apply] at hd
  by_contra hnot
  push Not at hnot
  apply hd
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (hnot x y)

end Papers.arxiv_2404_19727
