module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.Frequencies
public import Papers.arxiv_2401_02628.Spaces

/-!
# Spectral Differential Operators, Constant-Coefficient Inverses, and Anisotropic Smoothing

Spectral differential operators on `BeamZeroMeanSpace` ($\widetilde{H}^{\rho,s}_0$), diagonal
constant-coefficient linearized plate operators $\mathcal{D}$ and $\mathcal{L}_{\varepsilon,\omega}$
with parameters $\lambda > 0$, $\mu \ge 0$, $p > 1/2$, and bounded $O(\delta^{-1})$ inverses, the
anisotropic Banach space `BeamAnisoSpace` with uniform $O(\delta^{-1})$ smoothing lifts for both
$\mathcal{D}^{-1}$ and $\mathcal{L}_{\varepsilon,\omega}^{-1}$ without small-divisor assumptions,
and Case-2 refutations showing non-invertibility on the literal spacetime zero-mean space
$H^{\rho,s}_0$ when $\nu \ge 2$ live in `ConstantCoeffCounterexample` (`arXiv:2401.02628v3`,
Sections 3.1–3.2).

## Main declarations

- `omegaDerivZeroMean`, `omegaDerivSqZeroMean`, `spatialLapZeroMean`,
  `spatialBiharmZeroMean`, `diagBeamSymbol`, `diagBeamOp`,
  `constBeamOp`, `InDiagBeamDomain`, `diagBeamGraphApply`
- `beamDiagInvConst`, `div_beamDiagInvConst_le_norm_diagBeamSymbol`,
  `diagBeamInv`, `norm_diagBeamInv_le`, `constBeamInv`
- `BeamAnisoSpace`, `anisoToZeroMean`, `anisoLap`,
  `anisoOmegaDeriv`, `zeroMeanToAniso`, `anisoGalerkinSubspace`,
  `anisoGalerkinEquiv`, `beamAnisoInvConst`, `anisoFactor_mul_norm_inv_diagBeamSymbol_le`,
  `diagBeamInvAniso`, `constBeamInvAniso`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, Sections 3.1–3.2):
- `\label{Ope:D}` (line 347): `diagBeamSymbol`, `diagBeamOp`,
  `diagBeamOp_eq_sum`, `InDiagBeamDomain`, `diagBeamGraphApply`.
- `\label{le:Dinverse}`, `\label{E:inverse2}` (lines 546–628): `beamDiagInvConst`,
  `div_beamDiagInvConst_le_norm_diagBeamSymbol`, `diagBeamInv`,
  `norm_diagBeamInv_le`, `diagBeamGraphApply_diagBeamInv`,
  `diagBeamInv_diagBeamGraphApply`, `diagBeamInv_diagBeamOp`.
- `\label{Ope:L}`, `\label{E:inverse3}` (lines 631–641): `constBeamOp`,
  `constBeamInv`, `norm_constBeamInv_le`, `constBeamInv_constBeamOp`,
  `diagBeamInvAniso`, `constBeamInvAniso`.

## Formalization Notes

In `arXiv:2401.02628v3` (`main.tex` lines 202–218 vs. line 572), $H^{\rho,s}_0$ is defined by the
spacetime zero-average condition $\int_{\mathbb{T}^{\nu+d}} u(\varphi, x)\,\mathrm{d}\varphi\,
\mathrm{d}x = 0$ ($u_{0,0} = 0$, `HasSpacetimeZeroMean`), yet Lemma 3.3 (`\label{le:Dinverse}`,
line 572) claims that $j \neq 0$ for all modes in $H^{\rho,s}_0$. See
`ConstantCoeffCounterexample` for the Case-2 refutations on $H^{\rho,s}_0$. All positive
invertibility and smoothing theorems here hold unconditionally on the fiberwise zero-spatial-mean
space `BeamZeroMeanSpace` ($\widetilde{H}^{\rho,s}_0$, where $v_{k,0} = 0$ for all $k$).
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics

open scoped ENNReal NNReal

/-! ### Part 1 — Spectral differential operators on `BeamZeroMeanSpace` -/

section SpectralOperators

variable {ν d : ℕ} {ρ s : ℝ}

private lemma abs_freqPairing_le_norm_mul_bracket (ω : EuclideanSpace ℝ (Fin ν))
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    |freqPairing k ω.ofLp| ≤ ‖ω‖ * spatiotemporalBracket k j := by
  have hl1 : |freqPairing k ω.ofLp| ≤ ‖ω‖ * (intL1Norm k : ℝ) := by
    rw [freqPairing_def, cast_intL1Norm, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi_sq : (ω.ofLp i) ^ 2 ≤ ‖ω‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq ω]
      exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (ω.ofLp l)) (Finset.mem_univ i)
    rw [abs_mul, mul_comm ‖ω‖]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (abs_le_of_sq_le_sq' hi_sq (norm_nonneg ω)))
      (abs_nonneg _)
  exact hl1.trans (mul_le_mul_of_nonneg_left (intL1Norm_le_spatiotemporalBracket k j)
    (norm_nonneg ω))

private lemma spaceWeight_add_right (ρ s t : ℝ) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    spaceWeight ρ (s + t) p = spatiotemporalBracket p.1 p.2 ^ t * spaceWeight ρ s p := by
  rw [spaceWeight_def, spaceWeight_def, Real.rpow_add (spatiotemporalBracket_pos p.1 p.2)]; ring

private lemma weighted_mul_norm_le {m c : ℂ} {w₁ w₂ C : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hC : 0 ≤ C) (hc : c = 0 ∨ ‖m‖ * w₂ ≤ C * w₁) :
    ‖(m * c) * (w₂ : ℂ)‖ ≤ ‖(C : ℂ) * (c * (w₁ : ℂ))‖ := by
  rcases hc with rfl | hle
  · simp
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₂, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hC, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hw₁]
    calc (‖m‖ * ‖c‖) * w₂ = ‖c‖ * (‖m‖ * w₂) := by ring
      _ ≤ ‖c‖ * (C * w₁) := mul_le_mul_of_nonneg_left hle (norm_nonneg c)
      _ = C * (‖c‖ * w₁) := by ring

/-- Bounded diagonal Fourier multiplier operator $H^{\rho,s}_0 \to H^{\rho',s'}_0$. -/
noncomputable def fourierMultZeroMean {ρ' s' : ℝ} (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), j ≠ 0 →
      ‖m (k, j)‖ * spaceWeight ρ' s' (k, j) ≤ C * spaceWeight ρ s (k, j)) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ' s' :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ ⟨fun p ↦ m p * v.coeff p,
        fun k j ↦ by rw [hm_conj k j, v.conj_symm k j, star_mul', mul_comm],
        (v.mem_weighted_l2.const_smul C).mono' fun ⟨k, j⟩ ↦ by
          simpa [Complex.real_smul] using weighted_mul_norm_le (spaceWeight_pos _ _ _).le
            (spaceWeight_pos _ _ _).le hC
            (if hj : j = 0 then Or.inl (by subst hj; simp) else Or.inr (hm_bound k j hj)),
        fun k ↦ by simp⟩
       map_add' := fun u v ↦ by ext p; exact mul_add (m p) (u.coeff p) (v.coeff p)
       map_smul' := fun r u ↦ by ext p; simp; ring } :
      BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d ρ' s')
    C fun v ↦ by
      let v_lp := BeamSpace.toLpHom v.toBeamSpace
      calc ‖BeamSpace.toLpHom ⟨fun p ↦ m p * v.coeff p, _, _⟩‖
          ≤ ‖C • v_lp‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun ⟨k, j⟩ ↦
            weighted_mul_norm_le (spaceWeight_pos _ _ _).le (spaceWeight_pos _ _ _).le hC
              (if hj : j = 0 then Or.inl (by subst hj; simp) else Or.inr (hm_bound k j hj))
        _ = C * ‖v‖ := by
            rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) v_lp, Real.norm_of_nonneg hC]; rfl
private lemma norm_fourierMultZeroMean_le {ρ' s' : ℝ} (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), j ≠ 0 →
      ‖m (k, j)‖ * spaceWeight ρ' s' (k, j) ≤ C * spaceWeight ρ s (k, j))
    (v : BeamZeroMeanSpace ν d ρ s) :
    ‖fourierMultZeroMean m C hC hm_conj hm_bound v‖ ≤ C * ‖v‖ :=
  (fourierMultZeroMean m C hC hm_conj hm_bound).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ hC _) v

/-- Directional angle derivative $\omega \cdot \nabla_\varphi : H^{\rho,s+1}_0 \to H^{\rho,s}_0$. -/
noncomputable def omegaDerivZeroMean (ω : EuclideanSpace ℝ (Fin ν)) :
    BeamZeroMeanSpace ν d ρ (s + 1) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  fourierMultZeroMean (fun p ↦ Complex.I * (freqPairing p.1 ω.ofLp : ℂ)) ‖ω‖ (norm_nonneg ω)
    (fun _ _ ↦ by simp) fun k j _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        spaceWeight_add_right ρ s 1, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right (abs_freqPairing_le_norm_mul_bracket ω k j)
        (spaceWeight_pos ρ s (k, j)).le).trans_eq (mul_assoc _ _ _)
@[simp, grind =] lemma coeff_omegaDerivZeroMean (ω : EuclideanSpace ℝ (Fin ν))
    (v : BeamZeroMeanSpace ν d ρ (s + 1)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (omegaDerivZeroMean ω v).coeff p = Complex.I * (freqPairing p.1 ω.ofLp : ℂ) * v.coeff p := rfl
/-- Under `HasUnitFreqBound`, $\omega \cdot \nabla_\varphi$ is norm-nonincreasing. -/
theorem norm_omegaDerivZeroMean_le_of_hasUnitFreqBound {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (v : BeamZeroMeanSpace ν d ρ (s + 1)) :
    ‖omegaDerivZeroMean ω v‖ ≤ ‖v‖ :=
  (norm_fourierMultZeroMean_le _ ‖ω‖ _ _ _ v).trans
    (mul_le_of_le_one_left (norm_nonneg v) (hasUnitFreqBound_iff_norm_le_one.mp hω))
/-- Second directional angle derivative $(\omega \cdot \nabla_\varphi)^2$. -/
noncomputable def omegaDerivSqZeroMean (ω : EuclideanSpace ℝ (Fin ν)) :
    BeamZeroMeanSpace ν d ρ (s + 2) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  ((omegaDerivZeroMean (s := s) ω).comp (omegaDerivZeroMean (s := s + 1) ω)).comp
    (inclusionZeroMean le_rfl (by linarith))
/-- `omegaDerivSqZeroMean` equals the iterate of `omegaDerivZeroMean`. -/
theorem omegaDerivSqZeroMean_eq_comp (ω : EuclideanSpace ℝ (Fin ν)) :
    omegaDerivSqZeroMean (ν := ν) (d := d) (ρ := ρ) (s := s) ω =
      ((omegaDerivZeroMean (s := s) ω).comp (omegaDerivZeroMean (s := s + 1) ω)).comp
        (inclusionZeroMean le_rfl (by linarith)) := rfl
@[simp, grind =] lemma coeff_omegaDerivSqZeroMean (ω : EuclideanSpace ℝ (Fin ν))
    (v : BeamZeroMeanSpace ν d ρ (s + 2)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (omegaDerivSqZeroMean ω v).coeff p = -((freqPairing p.1 ω.ofLp ^ 2 : ℝ) : ℂ) * v.coeff p := by
  rw [omegaDerivSqZeroMean_eq_comp]
  simp only [ContinuousLinearMap.comp_apply, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean,
    Complex.ofReal_pow]
  calc Complex.I * (freqPairing p.1 ω.ofLp : ℂ) *
          (Complex.I * (freqPairing p.1 ω.ofLp : ℂ) * v.coeff p)
      = (Complex.I * Complex.I) * (freqPairing p.1 ω.ofLp : ℂ) ^ 2 * v.coeff p := by ring
    _ = -((freqPairing p.1 ω.ofLp : ℂ) ^ 2) * v.coeff p := by simp
/-- Under `HasUnitFreqBound`, $(\omega \cdot \nabla_\varphi)^2$ is norm-nonincreasing. -/
theorem norm_omegaDerivSqZeroMean_le_of_hasUnitFreqBound {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (v : BeamZeroMeanSpace ν d ρ (s + 2)) :
    ‖omegaDerivSqZeroMean ω v‖ ≤ ‖v‖ :=
  (norm_omegaDerivZeroMean_le_of_hasUnitFreqBound hω _).trans
    ((norm_omegaDerivZeroMean_le_of_hasUnitFreqBound hω _).trans (norm_inclusionZeroMean_le _ _ v))
/-- Spatial Laplacian $\Delta : H^{\rho,s+2}_0 \to H^{\rho,s}_0$. -/
noncomputable def spatialLapZeroMean :
    BeamZeroMeanSpace ν d ρ (s + 2) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  fourierMultZeroMean (fun p ↦ -((spatialFreqSq p.2 : ℝ) : ℂ)) 1 zero_le_one
    (fun _ _ ↦ by simp) fun k j _ ↦ by
      rw [one_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (spatialFreqSq_nonneg j),
        spaceWeight_add_right ρ s 2, Real.rpow_two, ← sq_spatialFreqNorm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spatialFreqNorm_nonneg j)
        (spatialFreqNorm_le_spatiotemporalBracket k j) 2) (spaceWeight_pos ρ s (k, j)).le
@[simp, grind =] lemma coeff_spatialLapZeroMean (v : BeamZeroMeanSpace ν d ρ (s + 2))
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (spatialLapZeroMean v).coeff p = -((spatialFreqSq p.2 : ℝ) : ℂ) * v.coeff p := rfl
/-- `spatialLapZeroMean` is norm-nonincreasing. -/
theorem norm_spatialLapZeroMean_le (v : BeamZeroMeanSpace ν d ρ (s + 2)) :
    ‖spatialLapZeroMean v‖ ≤ ‖v‖ := (norm_fourierMultZeroMean_le _ 1 _ _ _ v).trans_eq (one_mul _)
/-- Spatial biharmonic operator $\Delta^2 : H^{\rho,s+4}_0 \to H^{\rho,s}_0$. -/
noncomputable def spatialBiharmZeroMean :
    BeamZeroMeanSpace ν d ρ (s + 4) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  ((spatialLapZeroMean (s := s)).comp (spatialLapZeroMean (s := s + 2))).comp
    (inclusionZeroMean le_rfl (by linarith))
/-- `spatialBiharmZeroMean` equals the iterate of `spatialLapZeroMean`. -/
theorem spatialBiharmZeroMean_eq_comp :
    spatialBiharmZeroMean (ν := ν) (d := d) (ρ := ρ) (s := s) =
      ((spatialLapZeroMean (s := s)).comp (spatialLapZeroMean (s := s + 2))).comp
        (inclusionZeroMean le_rfl (by linarith)) := rfl
@[simp, grind =] lemma coeff_spatialBiharmZeroMean (v : BeamZeroMeanSpace ν d ρ (s + 4))
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (spatialBiharmZeroMean v).coeff p = ((spatialFreqSq p.2 ^ 2 : ℝ) : ℂ) * v.coeff p := by
  rw [spatialBiharmZeroMean_eq_comp]
  simp only [ContinuousLinearMap.comp_apply, coeff_spatialLapZeroMean, coeff_inclusionZeroMean,
    Complex.ofReal_pow]; ring
/-- `spatialBiharmZeroMean` is norm-nonincreasing. -/
theorem norm_spatialBiharmZeroMean_le (v : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖spatialBiharmZeroMean v‖ ≤ ‖v‖ :=
  (norm_spatialLapZeroMean_le _).trans
    ((norm_spatialLapZeroMean_le _).trans (norm_inclusionZeroMean_le _ _ v))
/-- Diagonal Fourier symbol $\Theta_\varepsilon(\omega, k, j)$ of $\mathcal{D}$. -/
noncomputable def diagBeamSymbol (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) : ℂ :=
  -((freqPairing k ω.ofLp ^ 2 : ℝ) : ℂ) +
    ((lam * spatialFreqSq j ^ 2 + mu * spatialFreqSq j : ℝ) : ℂ) +
    Complex.I * ((ε ^ (2 * p) * ι * freqPairing k ω.ofLp + ε * freqPairing k ω.ofLp : ℝ) : ℂ)

lemma diagBeamSymbol_def (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    diagBeamSymbol lam mu p ε ω ι k j =
      -((freqPairing k ω.ofLp ^ 2 : ℝ) : ℂ) +
        ((lam * spatialFreqSq j ^ 2 + mu * spatialFreqSq j : ℝ) : ℂ) +
        Complex.I * ((ε ^ (2 * p) * ι * freqPairing k ω.ofLp +
          ε * freqPairing k ω.ofLp : ℝ) : ℂ) := rfl

lemma diagBeamSymbol_neg (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    diagBeamSymbol lam mu p ε ω ι (-k) (-j) = star (diagBeamSymbol lam mu p ε ω ι k j) := by
  rw [diagBeamSymbol_def, diagBeamSymbol_def]; apply Complex.ext <;> simp; ring

lemma diagBeamSymbol_iota_zero (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    diagBeamSymbol lam mu p ε ω 0 k j =
      -((freqPairing k ω.ofLp ^ 2 : ℝ) : ℂ) +
        ((lam * spatialFreqSq j ^ 2 + mu * spatialFreqSq j : ℝ) : ℂ) +
        Complex.I * ((ε * freqPairing k ω.ofLp : ℝ) : ℂ) := by
  simp [diagBeamSymbol_def]

lemma diagBeamSymbol_zero_iota_eq (lam mu p p' ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    diagBeamSymbol lam mu p ε ω 0 k j = diagBeamSymbol lam mu p' ε ω 0 k j := by
  simp [diagBeamSymbol_def]

lemma norm_sq_diagBeamSymbol (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    ‖diagBeamSymbol lam mu p ε ω ι k j‖ ^ 2 =
      (lam * spatialFreqSq j ^ 2 + mu * spatialFreqSq j - freqPairing k ω.ofLp ^ 2) ^ 2 +
        (ε ^ (2 * p) * ι * freqPairing k ω.ofLp + ε * freqPairing k ω.ofLp) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, diagBeamSymbol_def]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im,
    Complex.neg_im, neg_zero, Complex.mul_im, zero_add]
  ring

/-- Constant-coefficient reduced plate operator $\mathcal{D} : \widetilde{H}^{\rho,s+4}_0 \to
\widetilde{H}^{\rho,s}_0$. -/
noncomputable def diagBeamOp (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ) :
    BeamZeroMeanSpace ν d ρ (s + 4) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  (omegaDerivSqZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith)) +
    lam • spatialBiharmZeroMean -
    mu • (spatialLapZeroMean.comp (inclusionZeroMean le_rfl (by linarith))) +
    ε • (omegaDerivZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith)) +
    (ε ^ (2 * p) * ι) • (omegaDerivZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith))

/-- Decomposition of `diagBeamOp` into spectral differential operators. -/
theorem diagBeamOp_eq_sum (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ) :
    diagBeamOp (ν := ν) (d := d) (ρ := ρ) (s := s) lam mu p ε ω ι =
      (omegaDerivSqZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith)) +
        lam • spatialBiharmZeroMean -
        mu • (spatialLapZeroMean.comp (inclusionZeroMean le_rfl (by linarith))) +
        ε • (omegaDerivZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith)) +
        (ε ^ (2 * p) * ι) •
          (omegaDerivZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith)) := rfl

@[simp, grind =] lemma coeff_diagBeamOp (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (ι : ℝ) (v : BeamZeroMeanSpace ν d ρ (s + 4)) (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (diagBeamOp lam mu p ε ω ι v).coeff q =
      diagBeamSymbol lam mu p ε ω ι q.1 q.2 * v.coeff q := by
  rw [diagBeamOp_eq_sum]
  simp only [diagBeamSymbol_def, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_sub, BeamZeroMeanSpace.coeff_smul,
    coeff_omegaDerivSqZeroMean, coeff_spatialBiharmZeroMean, coeff_spatialLapZeroMean,
    coeff_omegaDerivZeroMean, coeff_inclusionZeroMean]
  push_cast
  ring

/-- `diagBeamOp` preserves `IsGalerkinSupported`. -/
theorem IsGalerkinSupported.diagBeamOp {N : ℝ} {v : BeamZeroMeanSpace ν d ρ (s + 4)}
    (hv : IsGalerkinSupported N v) (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ) :
    IsGalerkinSupported N (diagBeamOp lam mu p ε ω ι v) :=
  fun k j hN ↦ by simp [hv k j hN]

/-- Unperturbed constant-coefficient damped plate operator $\mathcal{L}_{\varepsilon,\omega}$. -/
noncomputable def constBeamOp (lam mu ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) :
    BeamZeroMeanSpace ν d ρ (s + 4) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  diagBeamOp lam mu (3 / 4) ε ω 0

lemma constBeamOp_def (lam mu ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (p : ℝ) :
    constBeamOp (ν := ν) (d := d) (ρ := ρ) (s := s) lam mu ε ω =
      diagBeamOp lam mu p ε ω 0 := by
  ext ⟨k, j⟩; simp [constBeamOp, diagBeamSymbol_def]

@[simp, grind =] lemma coeff_constBeamOp (lam mu ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (v : BeamZeroMeanSpace ν d ρ (s + 4)) (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (constBeamOp lam mu ε ω v).coeff q =
      diagBeamSymbol lam mu (3 / 4) ε ω 0 q.1 q.2 * v.coeff q :=
  coeff_diagBeamOp lam mu (3 / 4) ε ω 0 v q

lemma coeff_constBeamOp_diagBeamSymbol (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (v : BeamZeroMeanSpace ν d ρ (s + 4)) (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (constBeamOp lam mu ε ω v).coeff q =
      diagBeamSymbol lam mu p ε ω 0 q.1 q.2 * v.coeff q := by
  rw [constBeamOp_def lam mu ε ω p, coeff_diagBeamOp]

/-- `constBeamOp` preserves `IsGalerkinSupported`. -/
theorem IsGalerkinSupported.constBeamOp {N : ℝ} {v : BeamZeroMeanSpace ν d ρ (s + 4)}
    (hv : IsGalerkinSupported N v) (lam mu ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) :
    IsGalerkinSupported N (constBeamOp lam mu ε ω v) :=
  hv.diagBeamOp lam mu (3 / 4) ε ω 0

/-- Maximal graph domain of the unbounded diagonal operator $\mathcal{D}$ on
$\widetilde{H}^{\rho,s}_0$. -/
def InDiagBeamDomain (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι ρ s : ℝ)
    (v : BeamZeroMeanSpace ν d ρ s) : Prop :=
  Memℓp (fun q ↦ diagBeamSymbol lam mu p ε ω ι q.1 q.2 * v.coeff q * (spaceWeight ρ s q : ℂ)) 2

lemma inDiagBeamDomain_def (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι ρ s : ℝ)
    (v : BeamZeroMeanSpace ν d ρ s) :
    InDiagBeamDomain lam mu p ε ω ι ρ s v =
      Memℓp
        (fun q ↦ diagBeamSymbol lam mu p ε ω ι q.1 q.2 * v.coeff q * (spaceWeight ρ s q : ℂ))
        2 := rfl

@[simp, grind =] lemma inDiagBeamDomain_iff {lam mu p ε : ℝ} {ω : EuclideanSpace ℝ (Fin ν)}
    {ι : ℝ} {v : BeamZeroMeanSpace ν d ρ s} :
    InDiagBeamDomain lam mu p ε ω ι ρ s v ↔
      Memℓp
        (fun q ↦ diagBeamSymbol lam mu p ε ω ι q.1 q.2 * v.coeff q * (spaceWeight ρ s q : ℂ))
        2 :=
  Iff.rfl

/-- Action of $\mathcal{D}$ on $v \in \widetilde{H}^{\rho,s}_0$ satisfying `InDiagBeamDomain`. -/
noncomputable def diagBeamGraphApply (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
    (v : BeamZeroMeanSpace ν d ρ s) (hv : InDiagBeamDomain lam mu p ε ω ι ρ s v) :
    BeamZeroMeanSpace ν d ρ s :=
  ⟨fun q ↦ diagBeamSymbol lam mu p ε ω ι q.1 q.2 * v.coeff q,
    fun k j ↦ by rw [diagBeamSymbol_neg, v.conj_symm k j, star_mul', mul_comm],
    hv, fun k ↦ by simp⟩

@[simp, grind =] lemma coeff_diagBeamGraphApply (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (ι : ℝ) (v : BeamZeroMeanSpace ν d ρ s) (hv : InDiagBeamDomain lam mu p ε ω ι ρ s v)
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (diagBeamGraphApply lam mu p ε ω ι v hv).coeff q =
      diagBeamSymbol lam mu p ε ω ι q.1 q.2 * v.coeff q := rfl

/-- Every $v \in \widetilde{H}^{\rho,s+4}_0$ belongs to `InDiagBeamDomain` after inclusion. -/
theorem inDiagBeamDomain_inclusionZeroMean (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (ι : ℝ) (v : BeamZeroMeanSpace ν d ρ (s + 4)) :
    InDiagBeamDomain lam mu p ε ω ι ρ s (inclusionZeroMean le_rfl (by linarith) v) := by
  rw [inDiagBeamDomain_iff]
  convert (diagBeamOp lam mu p ε ω ι v).mem_weighted_l2 using 1
  ext q; simp

/-- On $\widetilde{H}^{\rho,s+4}_0$, `diagBeamGraphApply` agrees with `diagBeamOp`. -/
@[simp] theorem diagBeamGraphApply_inclusionZeroMean (lam mu p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ) (v : BeamZeroMeanSpace ν d ρ (s + 4)) :
    diagBeamGraphApply lam mu p ε ω ι (inclusionZeroMean le_rfl (by linarith) v)
      (inDiagBeamDomain_inclusionZeroMean lam mu p ε ω ι v) =
      diagBeamOp lam mu p ε ω ι v := by
  ext q; simp

end SpectralOperators

/-! ### Part 2 — Invertibility of $\mathcal{D}$ and $\mathcal{L}_{\varepsilon,\omega}$ -/

section ConstantCoeffInverse

/-- Explicit constant $K_0(\lambda,\mu) = \max(8/(\lambda+\mu), 8/\sqrt{\lambda+\mu})$ in
$\|\mathcal{D}^{-1} h\|_{\rho,s} \le K_0(\lambda,\mu) \delta^{-1} \|h\|_{\rho,s}$. -/
noncomputable def beamDiagInvConst (lam mu : ℝ) : ℝ :=
  max (8 / (lam + mu)) (8 / Real.sqrt (lam + mu))

lemma beamDiagInvConst_def (lam mu : ℝ) :
    beamDiagInvConst lam mu = max (8 / (lam + mu)) (8 / Real.sqrt (lam + mu)) := rfl

/-- Strict positivity of `beamDiagInvConst` for $\lambda > 0$ and $\mu \ge 0$. -/
theorem beamDiagInvConst_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    0 < beamDiagInvConst lam mu := by
  rw [beamDiagInvConst_def]
  have hm : 0 < lam + mu := add_pos_of_pos_of_nonneg hlam hmu
  exact lt_max_of_lt_left (div_pos (by norm_num) hm)

variable {ν d : ℕ} {ρ s δ : ℝ}

/-- Uniform lower bound $\delta / K_0(\lambda,\mu) \le \|\Theta_\varepsilon(\omega, k, j)\|$
for $j \ne 0$. -/
theorem div_beamDiagInvConst_le_norm_diagBeamSymbol {lam mu p ε ι : ℝ}
    (ω : EuclideanSpace ℝ (Fin ν)) (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) :
    δ / beamDiagInvConst lam mu ≤ ‖diagBeamSymbol lam mu p ε ω ι k j‖ := by
  have hm_pos : 0 < lam + mu := add_pos_of_pos_of_nonneg hlam hmu
  have hK_pos : 0 < beamDiagInvConst lam mu := beamDiagInvConst_pos hlam hmu
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [norm_sq_diagBeamSymbol]
  set m := lam + mu
  set Q := spatialFreqSq j
  set A := lam * Q ^ 2 + mu * Q
  set ς := freqPairing k ω.ofLp
  have hQ1 : 1 ≤ Q := one_le_spatialFreqSq_of_ne_zero hj
  have hQ2 : Q ≤ Q ^ 2 := by nlinarith
  have hA : m ≤ A := by dsimp only [m, A]; nlinarith
  by_cases hres : m / 2 ≤ |A - ς ^ 2|
  · have h8m : 8 / m ≤ beamDiagInvConst lam mu := le_max_left _ _
    have hdiv : δ / beamDiagInvConst lam mu ≤ δ / (8 / m) :=
      div_le_div_of_nonneg_left hδ.le (div_pos (by norm_num) hm_pos) h8m
    have hdm : δ / (8 / m) ≤ m / 2 := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have hsq : (δ / beamDiagInvConst lam mu) ^ 2 ≤ (A - ς ^ 2) ^ 2 := by
      calc (δ / beamDiagInvConst lam mu) ^ 2
          ≤ (m / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (hdiv.trans hdm) 2
        _ ≤ |A - ς ^ 2| ^ 2 := pow_le_pow_left₀ (by positivity) hres 2
        _ = (A - ς ^ 2) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (ε ^ (2 * p) * ι * ς + ε * ς)]
  · push Not at hres
    have hς_sq : m / 2 ≤ ς ^ 2 := by linarith [le_abs_self (A - ς ^ 2)]
    obtain ⟨hε_lo, hε_hi⟩ := mem_dampingInterval_iff.mp hε
    have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
    have hp2 : 0 < 2 * p - 1 := by linarith
    have hε_rpow : ε ^ (2 * p) = ε * ε ^ (2 * p - 1) := by
      calc ε ^ (2 * p) = ε ^ (1 + (2 * p - 1)) := congrArg (ε ^ ·) (by ring)
        _ = ε * ε ^ (2 * p - 1) := by rw [Real.rpow_add hε_pos, Real.rpow_one]
    have hι_bound : |ε ^ (2 * p - 1) * ι| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hε_pos.le hε_hi hp2.le) (abs_nonneg ι)).trans hι
    have hfactor_sq : 1 / 4 ≤ (1 + ε ^ (2 * p - 1) * ι) ^ 2 := by
      have hneg := (abs_le.mp hι_bound).1; nlinarith
    have him_eq : (ε ^ (2 * p) * ι * ς + ε * ς) ^ 2 =
        ε ^ 2 * ς ^ 2 * (1 + ε ^ (2 * p - 1) * ι) ^ 2 := by
      rw [hε_rpow]; ring
    have h1 : (δ ^ 2 / 4) * (m / 2) ≤ ε ^ 2 * ς ^ 2 :=
      mul_le_mul (by nlinarith) hς_sq (by positivity) (sq_nonneg ε)
    have h2 : (δ ^ 2 * m) / 32 ≤ ε ^ 2 * ς ^ 2 * (1 + ε ^ (2 * p - 1) * ι) ^ 2 := by
      have hmul := mul_le_mul h1 hfactor_sq (by norm_num) (by positivity)
      linarith
    have h8sq : 8 / Real.sqrt m ≤ beamDiagInvConst lam mu := le_max_right _ _
    have hdiv : δ / beamDiagInvConst lam mu ≤ δ / (8 / Real.sqrt m) :=
      div_le_div_of_nonneg_left hδ.le (div_pos (by norm_num) (Real.sqrt_pos.mpr hm_pos)) h8sq
    have hsq_le : (δ / beamDiagInvConst lam mu) ^ 2 ≤ (δ ^ 2 * m) / 32 := by
      have hpow := pow_le_pow_left₀ (by positivity) hdiv 2
      rw [div_div_eq_mul_div] at hpow
      simp only [div_pow, mul_pow, Real.sq_sqrt hm_pos.le] at hpow
      have hnn : 0 ≤ δ ^ 2 * m := by positivity
      rw [div_pow]
      linarith
    linarith [sq_nonneg (A - ς ^ 2), him_eq]

/-- Nonvanishing of `diagBeamSymbol` on nonzero spatial modes $j \ne 0$. -/
theorem diagBeamSymbol_ne_zero {lam mu p ε ι : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) :
    diagBeamSymbol lam mu p ε ω ι k j ≠ 0 :=
  norm_pos_iff.mp <|
    (div_pos hδ (beamDiagInvConst_pos hlam hmu)).trans_le
      (div_beamDiagInvConst_le_norm_diagBeamSymbol ω k hj hlam hmu hp hδ hδ_le hε hι)

/-- Upper bound $\|\Theta_\varepsilon(\omega, k, j)^{-1}\| \le K_0(\lambda,\mu) \delta^{-1}$ for
$j \ne 0$. -/
theorem norm_inv_diagBeamSymbol_le {lam mu p ε ι : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) :
    ‖(diagBeamSymbol lam mu p ε ω ι k j)⁻¹‖ ≤ beamDiagInvConst lam mu * δ⁻¹ := by
  rw [norm_inv]
  exact (inv_anti₀ (div_pos hδ (beamDiagInvConst_pos hlam hmu))
    (div_beamDiagInvConst_le_norm_diagBeamSymbol ω k hj hlam hmu hp hδ hδ_le hε hι)).trans_eq
    (by rw [inv_div, div_eq_mul_inv])

section DiagInvAPI

variable (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ) (hlam : 0 < lam)
  (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
  (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2)

/-- Bounded inverse operator $\mathcal{D}^{-1} : \widetilde{H}^{\rho,s}_0 \to
\widetilde{H}^{\rho,s}_0$. -/
noncomputable def diagBeamInv : BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  fourierMultZeroMean
    (fun q ↦ if q.2 = 0 then 0 else (diagBeamSymbol lam mu p ε ω ι q.1 q.2)⁻¹)
    (beamDiagInvConst lam mu * δ⁻¹)
    (mul_nonneg (beamDiagInvConst_pos hlam hmu).le (inv_nonneg.mpr hδ.le))
    (fun k j ↦ by
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, neg_ne_zero.mpr hj, diagBeamSymbol_neg, star_inv₀])
    fun k j hj ↦ by
      rw [ite_eq_right hj]
      exact mul_le_mul_of_nonneg_right
        (norm_inv_diagBeamSymbol_le ω k hj hlam hmu hp hδ hδ_le hε hι)
        (spaceWeight_pos ρ s (k, j)).le

@[simp, grind =] lemma coeff_diagBeamInv (h : BeamZeroMeanSpace ν d ρ s)
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h).coeff q =
      if q.2 = 0 then 0 else (diagBeamSymbol lam mu p ε ω ι q.1 q.2)⁻¹ * h.coeff q := by
  change (if q.2 = 0 then 0 else (diagBeamSymbol lam mu p ε ω ι q.1 q.2)⁻¹) * h.coeff q = _
  by_cases hq : q.2 = 0 <;> simp [hq]

lemma coeff_diagBeamInv_of_ne_zero (h : BeamZeroMeanSpace ν d ρ s) (k : Fin ν → ℤ)
    {j : Fin d → ℤ} (hj : j ≠ 0) :
    (diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h).coeff (k, j) =
      (diagBeamSymbol lam mu p ε ω ι k j)⁻¹ * h.coeff (k, j) := by
  simp [hj]

/-- Inverse norm estimate $\|\mathcal{D}^{-1} h\|_{\rho,s} \le
K_0(\lambda,\mu) \delta^{-1} \|h\|_{\rho,s}$. -/
theorem norm_diagBeamInv_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h‖ ≤
      beamDiagInvConst lam mu * δ⁻¹ * ‖h‖ :=
  norm_fourierMultZeroMean_le _ _ _ _ _ h

/-- Every image $\mathcal{D}^{-1} h$ belongs to `InDiagBeamDomain`. -/
theorem inDiagBeamDomain_diagBeamInv (h : BeamZeroMeanSpace ν d ρ s) :
    InDiagBeamDomain lam mu p ε ω ι ρ s
      (diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h) := by
  rw [inDiagBeamDomain_iff]; convert h.mem_weighted_l2 using 1; ext ⟨k, j⟩
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, ← mul_assoc,
      mul_inv_cancel₀ (diagBeamSymbol_ne_zero ω k hj hlam hmu hp hδ hδ_le hε hι)]

/-- Right-inverse identity $\mathcal{D}(\mathcal{D}^{-1} h) = h$ on `InDiagBeamDomain`. -/
@[simp] theorem diagBeamGraphApply_diagBeamInv (h : BeamZeroMeanSpace ν d ρ s) :
    diagBeamGraphApply lam mu p ε ω ι
      (diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h)
      (inDiagBeamDomain_diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h) = h := by
  ext ⟨k, j⟩; by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, ← mul_assoc,
      mul_inv_cancel₀ (diagBeamSymbol_ne_zero ω k hj hlam hmu hp hδ hδ_le hε hι)]

/-- Left-inverse identity $\mathcal{D}^{-1}(\mathcal{D} u) = u$ on `InDiagBeamDomain`. -/
@[simp] theorem diagBeamInv_diagBeamGraphApply (u : BeamZeroMeanSpace ν d ρ s)
    (hu : InDiagBeamDomain lam mu p ε ω ι ρ s u) :
    diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι
      (diagBeamGraphApply lam mu p ε ω ι u hu) = u := by
  ext ⟨k, j⟩; by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, ← mul_assoc,
      inv_mul_cancel₀ (diagBeamSymbol_ne_zero ω k hj hlam hmu hp hδ hδ_le hε hι)]

/-- Left-inverse identity $\mathcal{D}^{-1}(\mathcal{D} u) = u$ on
$\widetilde{H}^{\rho,s+4}_0$. -/
@[simp] theorem diagBeamInv_diagBeamOp (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι (diagBeamOp lam mu p ε ω ι u) =
      inclusionZeroMean le_rfl (by linarith) u := by
  rw [← diagBeamGraphApply_inclusionZeroMean lam mu p ε ω ι u, diagBeamInv_diagBeamGraphApply]

end DiagInvAPI

/-- Uniqueness of solutions to $\mathcal{D} u = h$ in `InDiagBeamDomain`. -/
theorem eq_diagBeamInv_of_diagBeamGraphApply_eq {lam mu p ε : ℝ}
    {ω : EuclideanSpace ℝ (Fin ν)} {ι : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) {u h : BeamZeroMeanSpace ν d ρ s}
    (hu : InDiagBeamDomain lam mu p ε ω ι ρ s u)
    (heq : diagBeamGraphApply lam mu p ε ω ι u hu = h) :
    u = diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h := by
  rw [← heq, diagBeamInv_diagBeamGraphApply]

/-- `diagBeamInv` preserves `IsGalerkinSupported`. -/
theorem IsGalerkinSupported.diagBeamInv {N : ℝ} {h : BeamZeroMeanSpace ν d ρ s}
    (hh : IsGalerkinSupported N h) (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) :
    IsGalerkinSupported N (diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h) :=
  fun k j hN ↦ by simp [hh k j hN]

/-- Exact right-inverse identity $\mathcal{D}(\mathcal{D}^{-1} h) = h$ on Galerkin elements. -/
theorem diagBeamOp_galerkinUpgrade_diagBeamInv {N : ℝ} (lam mu p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) (h : BeamZeroMeanSpace ν d ρ s)
    (hh : IsGalerkinSupported N h) :
    diagBeamOp lam mu p ε ω ι (galerkinUpgrade (ρ' := ρ) (s' := s + 4)
      (diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h)
      (hh.diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι)) = h := by
  ext ⟨k, j⟩; by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, ← mul_assoc,
      mul_inv_cancel₀ (diagBeamSymbol_ne_zero ω k hj hlam hmu hp hδ hδ_le hε hι)]

/-- Exact left-inverse identity $\mathcal{D}^{-1}(\mathcal{D} v) = v$ on Galerkin elements. -/
theorem diagBeamInv_diagBeamOp_galerkinUpgrade {N : ℝ} (lam mu p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p)
    (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)
    (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) (v : BeamZeroMeanSpace ν d ρ s)
    (hv : IsGalerkinSupported N v) :
    diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι
      (diagBeamOp lam mu p ε ω ι (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v hv)) = v := by
  rw [diagBeamInv_diagBeamOp]; ext q; simp

section ConstInvAPI

variable (lam mu ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu)
  (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)

/-- Bounded inverse $\mathcal{L}_{\varepsilon,\omega}^{-1} : \widetilde{H}^{\rho,s}_0 \to
\widetilde{H}^{\rho,s}_0$ (independent of $p$). -/
noncomputable def constBeamInv : BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  diagBeamInv lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp)

lemma constBeamInv_def :
    constBeamInv (ν := ν) (d := d) (ρ := ρ) (s := s) lam mu ε ω hlam hmu hδ hδ_le hε =
      diagBeamInv lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp) := rfl

@[simp, grind =] lemma coeff_constBeamInv (h : BeamZeroMeanSpace ν d ρ s)
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε h).coeff q =
      if q.2 = 0 then 0 else (diagBeamSymbol lam mu (3 / 4) ε ω 0 q.1 q.2)⁻¹ * h.coeff q := by
  rw [constBeamInv_def, coeff_diagBeamInv]

/-- Inverse norm estimate $\|\mathcal{L}_{\varepsilon,\omega}^{-1} h\|_{\rho,s} \le
K_0(\lambda,\mu) \delta^{-1} \|h\|_{\rho,s}$. -/
theorem norm_constBeamInv_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε h‖ ≤ beamDiagInvConst lam mu * δ⁻¹ * ‖h‖ :=
  norm_diagBeamInv_le lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp) h

/-- Left-inverse identity $\mathcal{L}_{\varepsilon,\omega}^{-1}(\mathcal{L}_{\varepsilon,\omega} u)
= u$ on $\widetilde{H}^{\rho,s+4}_0$. -/
@[simp] theorem constBeamInv_constBeamOp (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε (constBeamOp lam mu ε ω u) =
      inclusionZeroMean le_rfl (by linarith) u :=
  diagBeamInv_diagBeamOp lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp) u

end ConstInvAPI

/-- `constBeamInv` preserves `IsGalerkinSupported`. -/
theorem IsGalerkinSupported.constBeamInv {N : ℝ} {h : BeamZeroMeanSpace ν d ρ s}
    (hh : IsGalerkinSupported N h) (lam mu ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) :
    IsGalerkinSupported N (constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε h) :=
  hh.diagBeamInv lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp)

/-- Exact Galerkin right-inverse identity
$\mathcal{L}_{\varepsilon,\omega}(\mathcal{L}_{\varepsilon,\omega}^{-1} h) = h$. -/
theorem constBeamOp_galerkinUpgrade_constBeamInv {N : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (h : BeamZeroMeanSpace ν d ρ s)
    (hh : IsGalerkinSupported N h) :
    constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ) (s' := s + 4)
      (constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε h)
      (hh.constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε)) = h :=
  diagBeamOp_galerkinUpgrade_diagBeamInv lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num)
    hδ hδ_le hε (by simp) h hh

/-- Exact Galerkin left-inverse identity
$\mathcal{L}_{\varepsilon,\omega}^{-1}(\mathcal{L}_{\varepsilon,\omega} v) = v$. -/
theorem constBeamInv_constBeamOp_galerkinUpgrade {N : ℝ} (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ) (v : BeamZeroMeanSpace ν d ρ s)
    (hv : IsGalerkinSupported N v) :
    constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε
      (constBeamOp lam mu ε ω (galerkinUpgrade (ρ' := ρ) (s' := s + 4) v hv)) = v :=
  diagBeamInv_diagBeamOp_galerkinUpgrade lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num)
    hδ hδ_le hε (by simp) v hv

end ConstantCoeffInverse

/-! ### Part 3 — Anisotropic space `BeamAnisoSpace` and uniform smoothing of `constBeamInv` -/
section AnisotropicSpace
/-- Anisotropic spectral factor $\sqrt{1 + |j|_2^4 + (\omega \cdot k)^2}$. -/
noncomputable abbrev anisoFactor {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : ℝ :=
  Real.sqrt (1 + spatialFreqSq p.2 ^ 2 + freqPairing p.1 ω.ofLp ^ 2)
/-- Full anisotropic exponential-Sobolev weight. -/
noncomputable abbrev anisoWeight {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (ρ s : ℝ)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : ℝ := anisoFactor ω p * spaceWeight ρ s p
private lemma one_le_anisoFactor {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : 1 ≤ anisoFactor ω p := by
  rw [anisoFactor, Real.le_sqrt zero_le_one (by positivity), one_pow]
  nlinarith [sq_nonneg (spatialFreqSq p.2), sq_nonneg (freqPairing p.1 ω.ofLp)]
private lemma anisoFactor_pos {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : 0 < anisoFactor ω p :=
  zero_lt_one.trans_le (one_le_anisoFactor ω p)
private lemma anisoFactor_sq {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    anisoFactor ω p ^ 2 = 1 + spatialFreqSq p.2 ^ 2 + freqPairing p.1 ω.ofLp ^ 2 :=
  Real.sq_sqrt (by positivity)
private lemma anisoWeight_pos {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (ρ s : ℝ)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : 0 < anisoWeight ω ρ s p :=
  mul_pos (anisoFactor_pos ω p) (spaceWeight_pos ρ s p)
private lemma anisoWeight_neg {ν d : ℕ} (ω : EuclideanSpace ℝ (Fin ν)) (ρ s : ℝ)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) : anisoWeight ω ρ s (-k, -j) = anisoWeight ω ρ s (k, j) := by
  have hfac : anisoFactor ω (-k, -j) = anisoFactor ω (k, j) := by simp [anisoFactor]
  rw [anisoWeight, hfac]; exact congr_arg (anisoFactor ω (k, j) * ·) (spaceWeight_neg ρ s (k, j))
/-- Zero-spatial-mean anisotropic analytic-Sobolev Banach space. -/
@[ext] structure BeamAnisoSpace (ν d : ℕ) (ω : EuclideanSpace ℝ (Fin ν)) (ρ s : ℝ) where
  /-- Complex Fourier coefficients $(v_{k,j})$. -/
  coeff : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ
  /-- Reality condition $v_{-k,-j} = \overline{v_{k,j}}$. -/
  conj_symm : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), coeff (-k, -j) = star (coeff (k, j))
  /-- Zero spatial mean $v_{k,0} = 0$ for all $k \in \mathbb{Z}^\nu$. -/
  zero_spatial_mean : ∀ k : Fin ν → ℤ, coeff (k, 0) = 0
  /-- Square-summability of anisotropically weighted Fourier coefficients. -/
  mem_aniso_l2 : Memℓp (fun p ↦ coeff p *
    ((Real.sqrt (1 + spatialFreqSq p.2 ^ 2 + freqPairing p.1 ω.ofLp ^ 2) *
      spaceWeight ρ s p : ℝ) : ℂ)) 2
namespace BeamAnisoSpace
variable {ν d : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {ρ s : ℝ}

/-- Zero element of `BeamAnisoSpace`. -/
instance : Zero (BeamAnisoSpace ν d ω ρ s) := ⟨⟨0, fun _ _ ↦ by simp, fun _ ↦ rfl, by
  convert zero_memℓp (α := (Fin ν → ℤ) × (Fin d → ℤ)) (E := fun _ ↦ ℂ) (p := 2); simp⟩⟩
/-- Addition on `BeamAnisoSpace`. -/
instance : Add (BeamAnisoSpace ν d ω ρ s) := ⟨fun u v ↦ ⟨u.coeff + v.coeff,
  fun k j ↦ by simp [u.conj_symm k j, v.conj_symm k j],
  fun k ↦ by simp [u.zero_spatial_mean k, v.zero_spatial_mean k],
  memℓp_weighted_add u.mem_aniso_l2 v.mem_aniso_l2⟩⟩
/-- Negation on `BeamAnisoSpace`. -/
instance : Neg (BeamAnisoSpace ν d ω ρ s) := ⟨fun u ↦ ⟨-u.coeff,
  fun k j ↦ by simp [u.conj_symm k j], fun k ↦ by simp [u.zero_spatial_mean k],
  memℓp_weighted_neg u.mem_aniso_l2⟩⟩
/-- Subtraction on `BeamAnisoSpace`. -/
instance : Sub (BeamAnisoSpace ν d ω ρ s) := ⟨fun u v ↦ ⟨u.coeff - v.coeff,
  fun k j ↦ by simp [u.conj_symm k j, v.conj_symm k j],
  fun k ↦ by simp [u.zero_spatial_mean k, v.zero_spatial_mean k],
  memℓp_weighted_sub u.mem_aniso_l2 v.mem_aniso_l2⟩⟩
/-- Natural-number scalar multiplication on `BeamAnisoSpace`. -/
instance : SMul ℕ (BeamAnisoSpace ν d ω ρ s) := ⟨fun n u ↦ ⟨n • u.coeff,
  fun k j ↦ by simp [u.conj_symm k j], fun k ↦ by simp [u.zero_spatial_mean k],
  by simpa [Nat.cast_smul_eq_nsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_aniso_l2⟩⟩
/-- Integer scalar multiplication on `BeamAnisoSpace`. -/
instance : SMul ℤ (BeamAnisoSpace ν d ω ρ s) := ⟨fun n u ↦ ⟨n • u.coeff,
  fun k j ↦ by simp [u.conj_symm k j], fun k ↦ by simp [u.zero_spatial_mean k],
  by simpa [Int.cast_smul_eq_zsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_aniso_l2⟩⟩
/-- Real scalar multiplication on `BeamAnisoSpace`. -/
noncomputable instance : SMul ℝ (BeamAnisoSpace ν d ω ρ s) := ⟨fun r u ↦ ⟨r • u.coeff,
  fun k j ↦ by simp [Complex.real_smul, u.conj_symm k j],
  fun k ↦ by simp [u.zero_spatial_mean k], memℓp_weighted_smul_real r u.mem_aniso_l2⟩⟩
@[simp, grind =] lemma coeff_zero (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (0 : BeamAnisoSpace ν d ω ρ s).coeff p = 0 := rfl
@[simp, grind =] lemma coeff_add (u v : BeamAnisoSpace ν d ω ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (u + v).coeff p = u.coeff p + v.coeff p := rfl
@[simp, grind =] lemma coeff_neg (u : BeamAnisoSpace ν d ω ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (-u).coeff p = -u.coeff p := rfl
@[simp, grind =] lemma coeff_sub (u v : BeamAnisoSpace ν d ω ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (u - v).coeff p = u.coeff p - v.coeff p := rfl
@[simp, grind =] lemma coeff_smul (r : ℝ) (u : BeamAnisoSpace ν d ω ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (r • u).coeff p = (r : ℂ) * u.coeff p := by
  change (r • u.coeff) p = _; simp [Complex.real_smul]
@[simp, grind =] lemma coeff_spatial_zero (v : BeamAnisoSpace ν d ω ρ s) (k : Fin ν → ℤ) :
    v.coeff (k, 0) = 0 := v.zero_spatial_mean k
/-- Additive group structure on `BeamAnisoSpace`. -/
instance : AddCommGroup (BeamAnisoSpace ν d ω ρ s) :=
  Function.Injective.addCommGroup coeff (fun _ _ ↦ BeamAnisoSpace.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `BeamAnisoSpace`. -/
noncomputable instance : Module ℝ (BeamAnisoSpace ν d ω ρ s) :=
  Function.Injective.module ℝ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BeamAnisoSpace.ext)
    fun _ _ ↦ rfl
/-- Linear isometric embedding of `BeamAnisoSpace` into $\ell^2$. -/
noncomputable def toLpHom :
    BeamAnisoSpace ν d ω ρ s →ₗ[ℝ] lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2 where
  toFun v := ⟨fun p ↦ v.coeff p * (anisoWeight ω ρ s p : ℂ), v.mem_aniso_l2⟩
  map_add' u v := by ext p; exact add_mul (u.coeff p) (v.coeff p) _
  map_smul' r u := by ext p; simp [Complex.real_smul, mul_assoc]
lemma injective_toLpHom :
    Function.Injective (toLpHom (ν := ν) (d := d) (ω := ω) (ρ := ρ) (s := s)) := by
  intro u v h; ext p
  have hp : u.coeff p * (anisoWeight ω ρ s p : ℂ) = v.coeff p * (anisoWeight ω ρ s p : ℂ) := by
    simpa [toLpHom] using congr_fun (congr_arg Subtype.val h) p
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (anisoWeight_pos ω ρ s p).ne') hp
/-- Normed group structure on `BeamAnisoSpace`. -/
noncomputable instance : NormedAddCommGroup (BeamAnisoSpace ν d ω ρ s) :=
  NormedAddCommGroup.induced (BeamAnisoSpace ν d ω ρ s)
    (lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2)
    (toLpHom (ν := ν) (d := d) (ω := ω) (ρ := ρ) (s := s)).toAddMonoidHom injective_toLpHom
/-- Normed $\mathbb{R}$-vector space structure on `BeamAnisoSpace`. -/
noncomputable instance : NormedSpace ℝ (BeamAnisoSpace ν d ω ρ s) where
  norm_smul_le r u := by change ‖toLpHom (r • u)‖ ≤ ‖r‖ * ‖toLpHom u‖; rw [map_smul, norm_smul]
/-- Completeness of `BeamAnisoSpace`. -/
instance : CompleteSpace (BeamAnisoSpace ν d ω ρ s) := by
  have hiso : Isometry (toLpHom (ν := ν) (d := d) (ω := ω) (ρ := ρ) (s := s)) := fun _ _ ↦ rfl
  rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
  have hcancel : ∀ (z : ℂ) (p : (Fin ν → ℤ) × (Fin d → ℤ)),
      z * (((anisoWeight ω ρ s p)⁻¹ : ℝ) : ℂ) * (anisoWeight ω ρ s p : ℂ) = z := fun z p ↦ by
    rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (anisoWeight_pos ω ρ s p).ne',
      Complex.ofReal_one, mul_one]
  have hrange : Set.range (toLpHom (ν := ν) (d := d) (ω := ω) (ρ := ρ) (s := s)) =
      {f : lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2 |
        (∀ p, f (-p) = star (f p)) ∧
          ∀ p ∈ {q : (Fin ν → ℤ) × (Fin d → ℤ) | q.2 = 0}, f p = 0} := by
    ext f; simp only [Set.mem_range, Set.mem_ofPred_eq]; refine ⟨?_, fun ⟨hfc, hfz⟩ ↦ ?_⟩
    · rintro ⟨v, rfl⟩; refine ⟨fun ⟨k, j⟩ ↦ ?_, fun ⟨k, j⟩ hj ↦ ?_⟩
      · change v.coeff (-k, -j) * (anisoWeight ω ρ s (-k, -j) : ℂ) =
          star (v.coeff (k, j) * (anisoWeight ω ρ s (k, j) : ℂ))
        rw [v.conj_symm k j, anisoWeight_neg ω ρ s k j, star_mul', Complex.star_def,
          Complex.conj_ofReal]
      · dsimp only at hj; subst hj; change v.coeff (k, 0) * _ = 0; rw [v.zero_spatial_mean k]; simp
    · refine ⟨⟨fun p ↦ f p * (((anisoWeight ω ρ s p)⁻¹ : ℝ) : ℂ), fun k j ↦ ?_, fun k ↦ ?_, ?_⟩,
        by ext p; exact hcancel (f p) p⟩
      · change f (-k, -j) * (((anisoWeight ω ρ s (-k, -j))⁻¹ : ℝ) : ℂ) =
          star (f (k, j) * (((anisoWeight ω ρ s (k, j))⁻¹ : ℝ) : ℂ))
        have hf' : f (-k, -j) = star (f (k, j)) := hfc (k, j)
        rw [hf', anisoWeight_neg ω ρ s k j, star_mul', Complex.star_def, Complex.conj_ofReal]
      · rw [hfz (k, 0) rfl, zero_mul]
      · change Memℓp (fun p ↦ f p * (((anisoWeight ω ρ s p)⁻¹ : ℝ) : ℂ) *
          (anisoWeight ω ρ s p : ℂ)) 2
        rw [show (fun p ↦ f p * (((anisoWeight ω ρ s p)⁻¹ : ℝ) : ℂ) * (anisoWeight ω ρ s p : ℂ)) =
          (f : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) from funext fun p ↦ hcancel (f p) p]
        exact f.2
  rw [hrange]
  exact (isClosed_conjSymm_zeroLocus (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ -p)
    {q | q.2 = 0}).isComplete
end BeamAnisoSpace

section AnisoProjections

variable {ν d : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {ρ s : ℝ}

/-- Bounded diagonal Fourier multiplier `BeamAnisoSpace →L[ℝ] BeamZeroMeanSpace`. -/
noncomputable def anisoMultToZeroMean (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ)
    (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ p, ‖m p‖ ≤ anisoFactor ω p) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ ⟨fun p ↦ m p * v.coeff p,
        fun k j ↦ by rw [hm_conj k j, v.conj_symm k j, star_mul', mul_comm],
        v.mem_aniso_l2.mono' fun p ↦ by
          simpa only [Complex.ofReal_one, one_mul] using weighted_mul_norm_le
            (anisoWeight_pos ω ρ s p).le (spaceWeight_pos ρ s p).le zero_le_one (Or.inr <| by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right (hm_bound p)
                (spaceWeight_pos ρ s p).le),
        fun k ↦ by simp⟩
       map_add' := fun u v ↦ by ext p; exact mul_add (m p) (u.coeff p) (v.coeff p)
       map_smul' := fun r u ↦ by ext p; simp; ring } :
      BeamAnisoSpace ν d ω ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d ρ s)
    1 fun v ↦ by
      rw [one_mul]; refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
      change ‖(m p * v.coeff p) * (spaceWeight ρ s p : ℂ)‖ ≤
        ‖v.coeff p * (anisoWeight ω ρ s p : ℂ)‖
      simpa only [Complex.ofReal_one, one_mul] using weighted_mul_norm_le (c := v.coeff p)
        (anisoWeight_pos ω ρ s p).le (spaceWeight_pos ρ s p).le zero_le_one (Or.inr <| by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (hm_bound p) (spaceWeight_pos ρ s p).le)

private lemma norm_anisoMultToZeroMean_le (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ)
    (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ p, ‖m p‖ ≤ anisoFactor ω p) (v : BeamAnisoSpace ν d ω ρ s) :
    ‖anisoMultToZeroMean m hm_conj hm_bound v‖ ≤ ‖v‖ :=
  ((anisoMultToZeroMean m hm_conj hm_bound).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) v).trans_eq (one_mul _)
/-- Canonical bounded forgetful inclusion `BeamAnisoSpace →L[ℝ] BeamZeroMeanSpace`. -/
noncomputable def anisoToZeroMean : BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  anisoMultToZeroMean (fun _ ↦ 1) (fun _ _ ↦ by simp) fun p ↦ by simpa using one_le_anisoFactor ω p
@[simp, grind =] lemma coeff_anisoToZeroMean (v : BeamAnisoSpace ν d ω ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (anisoToZeroMean v).coeff p = v.coeff p := one_mul _
/-- Injectivity of `anisoToZeroMean`. -/
theorem injective_anisoToZeroMean :
    Function.Injective (anisoToZeroMean (ν := ν) (d := d) (ω := ω) (ρ := ρ) (s := s)) := by
  intro u v h; ext p; simpa using congr_fun (congr_arg BeamZeroMeanSpace.coeff h) p
/-- `anisoToZeroMean` is norm-nonincreasing. -/
theorem norm_anisoToZeroMean_le (v : BeamAnisoSpace ν d ω ρ s) : ‖anisoToZeroMean v‖ ≤ ‖v‖ :=
  norm_anisoMultToZeroMean_le _ _ _ v
/-- Bounded spatial Laplacian $\Delta : \mathrm{BeamAnisoSpace} \to H^{\rho,s}_0$. -/
noncomputable def anisoLap : BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  anisoMultToZeroMean (fun p ↦ -((spatialFreqSq p.2 : ℝ) : ℂ)) (fun _ _ ↦ by simp) fun p ↦ by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (spatialFreqSq_nonneg p.2), anisoFactor,
      Real.le_sqrt (spatialFreqSq_nonneg p.2) (by positivity)]
    nlinarith [sq_nonneg (freqPairing p.1 ω.ofLp)]
@[simp, grind =] lemma coeff_anisoLap (v : BeamAnisoSpace ν d ω ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (anisoLap v).coeff p = -((spatialFreqSq p.2 : ℝ) : ℂ) * v.coeff p := rfl
/-- `anisoLap` has operator norm at most $1$. -/
theorem norm_anisoLap_le (v : BeamAnisoSpace ν d ω ρ s) : ‖anisoLap v‖ ≤ ‖v‖ :=
  norm_anisoMultToZeroMean_le _ _ _ v
/-- Bounded directional angle derivative $\omega \cdot \nabla_\varphi$ on `BeamAnisoSpace`. -/
noncomputable def anisoOmegaDeriv : BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  anisoMultToZeroMean (fun p ↦ Complex.I * (freqPairing p.1 ω.ofLp : ℂ))
    (fun _ _ ↦ by simp) fun p ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, anisoFactor,
        Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
      nlinarith [sq_nonneg (spatialFreqSq p.2)]
@[simp, grind =] lemma coeff_anisoOmegaDeriv (v : BeamAnisoSpace ν d ω ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (anisoOmegaDeriv v).coeff p = Complex.I * (freqPairing p.1 ω.ofLp : ℂ) * v.coeff p := rfl
/-- `anisoOmegaDeriv` has operator norm at most $1$ for all $\omega \in \mathbb{R}^\nu$. -/
theorem norm_anisoOmegaDeriv_le (v : BeamAnisoSpace ν d ω ρ s) : ‖anisoOmegaDeriv v‖ ≤ ‖v‖ :=
  norm_anisoMultToZeroMean_le _ _ _ v
/-- Bounded diagonal Fourier multiplier `BeamZeroMeanSpace →L[ℝ] BeamAnisoSpace`. -/
noncomputable def anisoMultFromZeroMean (ω : EuclideanSpace ℝ (Fin ν)) {s₁ s₂ : ℝ}
    (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), j ≠ 0 →
      ‖m (k, j)‖ * anisoWeight ω ρ s₂ (k, j) ≤ C * spaceWeight ρ s₁ (k, j)) :
    BeamZeroMeanSpace ν d ρ s₁ →L[ℝ] BeamAnisoSpace ν d ω ρ s₂ :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ ⟨fun p ↦ m p * v.coeff p,
        fun k j ↦ by rw [hm_conj k j, v.conj_symm k j, star_mul', mul_comm], fun k ↦ by simp,
        (v.mem_weighted_l2.const_smul C).mono' fun ⟨k, j⟩ ↦ by
          simpa [Complex.real_smul] using weighted_mul_norm_le (spaceWeight_pos _ _ _).le
            (anisoWeight_pos _ _ _ _).le hC
            (if hj : j = 0 then Or.inl (by subst hj; simp) else Or.inr (hm_bound k j hj))⟩
       map_add' := fun u v ↦ by ext p; exact mul_add (m p) (u.coeff p) (v.coeff p)
       map_smul' := fun r u ↦ by ext p; simp; ring } :
      BeamZeroMeanSpace ν d ρ s₁ →ₗ[ℝ] BeamAnisoSpace ν d ω ρ s₂)
    C fun v ↦ by
      let v_lp := BeamSpace.toLpHom v.toBeamSpace
      calc ‖BeamAnisoSpace.toLpHom ⟨fun p ↦ m p * v.coeff p, _, _, _⟩‖
          ≤ ‖C • v_lp‖ := lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun ⟨k, j⟩ ↦
            weighted_mul_norm_le (spaceWeight_pos _ _ _).le (anisoWeight_pos _ _ _ _).le hC
              (if hj : j = 0 then Or.inl (by subst hj; simp) else Or.inr (hm_bound k j hj))
        _ = C * ‖v‖ := by
            rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) v_lp, Real.norm_of_nonneg hC]; rfl
private lemma norm_anisoMultFromZeroMean_le (ω : EuclideanSpace ℝ (Fin ν)) {s₁ s₂ : ℝ}
    (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm_conj : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), m (-k, -j) = star (m (k, j)))
    (hm_bound : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), j ≠ 0 →
      ‖m (k, j)‖ * anisoWeight ω ρ s₂ (k, j) ≤ C * spaceWeight ρ s₁ (k, j))
    (v : BeamZeroMeanSpace ν d ρ s₁) :
    ‖anisoMultFromZeroMean ω m C hC hm_conj hm_bound v‖ ≤ C * ‖v‖ :=
  (anisoMultFromZeroMean ω m C hC hm_conj hm_bound).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ hC _) v
private lemma anisoWeight_le_sqrt_add_norm_sq (ω : EuclideanSpace ℝ (Fin ν)) (ρ s : ℝ)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    anisoWeight ω ρ s p ≤ Real.sqrt (2 + ‖ω‖ ^ 2) * spaceWeight ρ (s + 2) p := by
  set B := spatiotemporalBracket p.1 p.2
  have hB1 : 1 ≤ B := one_le_spatiotemporalBracket p.1 p.2
  have h1 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
  have hj : spatialFreqSq p.2 ^ 2 ≤ B ^ 4 := by
    rw [← sq_spatialFreqNorm, ← pow_mul]
    exact pow_le_pow_left₀ (spatialFreqNorm_nonneg p.2)
      (spatialFreqNorm_le_spatiotemporalBracket p.1 p.2) 4
  have hk_sq : freqPairing p.1 ω.ofLp ^ 2 ≤ ‖ω‖ ^ 2 * B ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_freqPairing_le_norm_mul_bracket ω p.1 p.2) 2
    rwa [sq_abs, mul_pow] at h
  have hk2 := hk_sq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by decide : 2 ≤ 4))
    (sq_nonneg ‖ω‖))
  have hfac : anisoFactor ω p ≤ Real.sqrt (2 + ‖ω‖ ^ 2) * B ^ 2 :=
    (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (2 + ‖ω‖ ^ 2) * (B ^ 2) ^ 2)).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg B)])
  rw [spaceWeight_add_right ρ s 2, Real.rpow_two]
  exact (mul_le_mul_of_nonneg_right hfac (spaceWeight_pos ρ s p).le).trans_eq (mul_assoc _ _ _)
/-- General Sobolev embedding $H^{\rho,s+2}_0 \hookrightarrow \mathrm{BeamAnisoSpace}$. -/
noncomputable def zeroMeanToAnisoGen (ω : EuclideanSpace ℝ (Fin ν)) :
    BeamZeroMeanSpace ν d ρ (s + 2) →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  anisoMultFromZeroMean ω (fun _ ↦ 1) (Real.sqrt (2 + ‖ω‖ ^ 2)) (Real.sqrt_nonneg _)
    (fun _ _ ↦ by simp) fun k j _ ↦ by simpa using anisoWeight_le_sqrt_add_norm_sq ω ρ s (k, j)
@[simp, grind =] lemma coeff_zeroMeanToAnisoGen (ω : EuclideanSpace ℝ (Fin ν))
    (v : BeamZeroMeanSpace ν d ρ (s + 2)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (zeroMeanToAnisoGen ω v).coeff p = v.coeff p := one_mul _
/-- Continuous Sobolev embedding $H^{\rho,s+2}_0 \hookrightarrow \mathrm{BeamAnisoSpace}$ under
`HasUnitFreqBound`, with operator norm at most $\sqrt{3}$. -/
noncomputable def zeroMeanToAniso (hω : HasUnitFreqBound ω) :
    BeamZeroMeanSpace ν d ρ (s + 2) →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  anisoMultFromZeroMean ω (fun _ ↦ 1) (Real.sqrt 3) (Real.sqrt_nonneg 3)
    (fun _ _ ↦ by simp) fun k j _ ↦ by
      have hnorm : ‖ω‖ ^ 2 ≤ 1 := by
        have hn := hasUnitFreqBound_iff_norm_le_one.mp hω; nlinarith [norm_nonneg ω]
      simpa using (anisoWeight_le_sqrt_add_norm_sq ω ρ s (k, j)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith))
          (spaceWeight_pos ρ (s + 2) (k, j)).le)
@[simp, grind =] lemma coeff_zeroMeanToAniso (hω : HasUnitFreqBound ω)
    (v : BeamZeroMeanSpace ν d ρ (s + 2)) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (zeroMeanToAniso hω v).coeff p = v.coeff p := one_mul _
/-- Embedding norm bound $\|\mathrm{zeroMeanToAniso}\,v\| \le \sqrt{3}\|v\|_{\rho,s+2}$. -/
theorem norm_zeroMeanToAniso_le (hω : HasUnitFreqBound ω) (v : BeamZeroMeanSpace ν d ρ (s + 2)) :
    ‖zeroMeanToAniso hω v‖ ≤ Real.sqrt 3 * ‖v‖ :=
  norm_anisoMultFromZeroMean_le ω _ (Real.sqrt 3) _ _ _ v
/-- Predicate stating that `v : BeamAnisoSpace` is supported on modes $\langle k, j \rangle \le
N$. -/
def IsAnisoGalerkinSupported (N : ℝ) (v : BeamAnisoSpace ν d ω ρ s) : Prop :=
  ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), N < spatiotemporalBracket k j → v.coeff (k, j) = 0
lemma isAnisoGalerkinSupported_def (N : ℝ) (v : BeamAnisoSpace ν d ω ρ s) :
    IsAnisoGalerkinSupported N v =
      (∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), N < spatiotemporalBracket k j → v.coeff (k, j) = 0) :=
  rfl
@[simp, grind =] lemma isAnisoGalerkinSupported_iff {N : ℝ} {v : BeamAnisoSpace ν d ω ρ s} :
    IsAnisoGalerkinSupported N v ↔
      ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), N < spatiotemporalBracket k j → v.coeff (k, j) = 0 :=
  Iff.rfl
lemma isGalerkinSupported_anisoToZeroMean_iff {N : ℝ} {v : BeamAnisoSpace ν d ω ρ s} :
    IsGalerkinSupported N (anisoToZeroMean v) ↔ IsAnisoGalerkinSupported N v := by
  simp [isGalerkinSupported_iff, isAnisoGalerkinSupported_iff]
/-- Finite-mode upgrade lifting a Galerkin-supported element into `BeamAnisoSpace`. -/
noncomputable def anisoGalerkinUpgrade (ω : EuclideanSpace ℝ (Fin ν)) {ρ' s' N : ℝ}
    (v : BeamZeroMeanSpace ν d ρ s) (hv : IsGalerkinSupported N v) :
    BeamAnisoSpace ν d ω ρ' s' :=
  zeroMeanToAnisoGen ω (galerkinUpgrade (ρ' := ρ') (s' := s' + 2) v hv)
@[simp, grind =] lemma coeff_anisoGalerkinUpgrade (ω : EuclideanSpace ℝ (Fin ν)) {ρ' s' N : ℝ}
    (v : BeamZeroMeanSpace ν d ρ s) (hv : IsGalerkinSupported N v)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (anisoGalerkinUpgrade (ρ' := ρ') (s' := s') ω v hv).coeff p = v.coeff p := by
  simp [anisoGalerkinUpgrade]
end AnisoProjections

/-- Closed finite-mode Galerkin subspace inside `BeamAnisoSpace`. -/
noncomputable def anisoGalerkinSubspace (ν d : ℕ) (ω : EuclideanSpace ℝ (Fin ν)) (ρ s N : ℝ) :
    Submodule ℝ (BeamAnisoSpace ν d ω ρ s) :=
  (galerkinSubspace ν d ρ s N).comap anisoToZeroMean.toLinearMap
@[simp, grind =] lemma mem_anisoGalerkinSubspace_iff {ν d : ℕ} {ω : EuclideanSpace ℝ (Fin ν)}
    {ρ s N : ℝ} {v : BeamAnisoSpace ν d ω ρ s} :
    v ∈ anisoGalerkinSubspace ν d ω ρ s N ↔ IsAnisoGalerkinSupported N v := by
  change IsGalerkinSupported N (anisoToZeroMean v) ↔ _
  exact isGalerkinSupported_anisoToZeroMean_iff
/-- Every anisotropic Galerkin subspace is closed in `BeamAnisoSpace`. -/
theorem isClosed_anisoGalerkinSubspace (ν d : ℕ) (ω : EuclideanSpace ℝ (Fin ν)) (ρ s N : ℝ) :
    IsClosed (anisoGalerkinSubspace ν d ω ρ s N : Set (BeamAnisoSpace ν d ω ρ s)) :=
  (isClosed_galerkinSubspace ν d ρ s N).preimage anisoToZeroMean.continuous
/-- Completeness of `anisoGalerkinSubspace`. -/
instance instCompleteSpaceAnisoGalerkinSubspace (ν d : ℕ) (ω : EuclideanSpace ℝ (Fin ν))
    (ρ s N : ℝ) : CompleteSpace (anisoGalerkinSubspace ν d ω ρ s N) :=
  (isClosed_anisoGalerkinSubspace ν d ω ρ s N).completeSpace_coe

/-- Linear equivalence between `anisoGalerkinSubspace` and `galerkinSubspace`
induced by `anisoToZeroMean`. -/
noncomputable def anisoGalerkinEquiv (ν d : ℕ) (ω : EuclideanSpace ℝ (Fin ν)) (ρ s N : ℝ) :
    anisoGalerkinSubspace ν d ω ρ s N ≃L[ℝ] galerkinSubspace ν d ρ s N :=
  ContinuousLinearEquiv.equivOfInverse
    (anisoToZeroMean.restrict (p := anisoGalerkinSubspace ν d ω ρ s N)
      (q := galerkinSubspace ν d ρ s N) fun _ hv ↦ hv)
    (LinearMap.mkContinuous
      ({ toFun := fun v ↦
           ⟨anisoGalerkinUpgrade (ρ' := ρ) (s' := s) ω v.1 (mem_galerkinSubspace_iff.mp v.2),
             mem_anisoGalerkinSubspace_iff.mpr fun k j hN ↦ by simp [v.2 k j hN]⟩
         map_add' := fun _ _ ↦ by ext p; simp
         map_smul' := fun _ _ ↦ by ext p; simp } :
        galerkinSubspace ν d ρ s N →ₗ[ℝ] anisoGalerkinSubspace ν d ω ρ s N)
      (Real.sqrt (2 + ‖ω‖ ^ 2) * max 1 N ^ (2 : ℝ)) fun v ↦ by
        have hvM : IsGalerkinSupported (max 1 N) v.1 := v.2.mono (le_max_right 1 N)
        have h0 := norm_galerkinUpgrade_le (ρ := ρ) (ρ_add := 0) le_rfl
          (by norm_num : (0 : ℝ) ≤ 2) (le_max_left 1 N) v.1 hvM
        have heq0 : galerkinUpgrade (ρ' := ρ) (s' := s + 2) v.1 hvM =
            inclusionZeroMean (add_zero ρ).ge le_rfl
              (galerkinUpgrade (ρ' := ρ + 0) (s' := s + 2) v.1 hvM) := by ext p; rfl
        have hup : ‖galerkinUpgrade (ρ' := ρ) (s' := s + 2) v.1 hvM‖ ≤
            max 1 N ^ (2 : ℝ) * ‖v.1‖ := by
          rw [heq0]; exact (norm_inclusionZeroMean_le _ _ _).trans (by simpa using h0)
        have heq : anisoGalerkinUpgrade (ρ' := ρ) (s' := s) ω v.1
            (mem_galerkinSubspace_iff.mp v.2) =
            zeroMeanToAnisoGen ω (galerkinUpgrade (ρ' := ρ) (s' := s + 2) v.1 hvM) := by
          ext p; simp
        change ‖anisoGalerkinUpgrade (ρ' := ρ) (s' := s) ω v.1 _‖ ≤ _
        rw [heq]; exact ((norm_anisoMultFromZeroMean_le ω _ _ _ _ _ _).trans
          (mul_le_mul_of_nonneg_left hup (Real.sqrt_nonneg _))).trans_eq (mul_assoc _ _ _).symm)
    (fun v ↦ by
      ext p; exact (coeff_anisoGalerkinUpgrade _ _ _ p).trans (coeff_anisoToZeroMean v.1 p))
    (fun v ↦ by
      ext p; exact (coeff_anisoToZeroMean _ p).trans (coeff_anisoGalerkinUpgrade _ _ _ p))
@[simp] lemma coe_anisoGalerkinEquiv {ν d : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {ρ s N : ℝ}
    (v : anisoGalerkinSubspace ν d ω ρ s N) :
    (anisoGalerkinEquiv ν d ω ρ s N v : BeamZeroMeanSpace ν d ρ s) = anisoToZeroMean v.1 := rfl
@[simp] lemma coe_anisoGalerkinEquiv_symm {ν d : ℕ} {ω : EuclideanSpace ℝ (Fin ν)} {ρ s N : ℝ}
    (v : galerkinSubspace ν d ρ s N) :
    ((anisoGalerkinEquiv ν d ω ρ s N).symm v : BeamAnisoSpace ν d ω ρ s) =
      anisoGalerkinUpgrade ω v.1 (mem_galerkinSubspace_iff.mp v.2) := rfl
/-- `anisoToZeroMean` maps `anisoGalerkinSubspace` bijectively onto
`galerkinSubspace`. -/
theorem bijOn_anisoToZeroMean_anisoGalerkinSubspace (ν d : ℕ) (ω : EuclideanSpace ℝ (Fin ν))
    (ρ s N : ℝ) :
    Set.BijOn (anisoToZeroMean (ν := ν) (d := d) (ω := ω) (ρ := ρ) (s := s))
      (anisoGalerkinSubspace ν d ω ρ s N : Set (BeamAnisoSpace ν d ω ρ s))
      (galerkinSubspace ν d ρ s N : Set (BeamZeroMeanSpace ν d ρ s)) :=
  ⟨fun _ hv ↦ hv, injective_anisoToZeroMean.injOn, fun u hu ↦ by
    have hu' : IsGalerkinSupported N u := hu
    exact ⟨anisoGalerkinUpgrade (ρ' := ρ) (s' := s) ω u hu',
      mem_anisoGalerkinSubspace_iff.mpr fun k j hN ↦ by simp [hu' k j hN], by ext p; simp⟩⟩

/-- Explicit constant $K_{\mathrm{aniso}}(\lambda,\mu) =
8\sqrt{\max(2/\lambda, 1)\max(1/(\lambda+\mu), 1)}$ in the uniform anisotropic smoothing bound. -/
noncomputable def beamAnisoInvConst (lam mu : ℝ) : ℝ :=
  8 * Real.sqrt (max (2 / lam) 1 * max (1 / (lam + mu)) 1)

lemma beamAnisoInvConst_def (lam mu : ℝ) :
    beamAnisoInvConst lam mu = 8 * Real.sqrt (max (2 / lam) 1 * max (1 / (lam + mu)) 1) := rfl

/-- Strict positivity of `beamAnisoInvConst` for $\lambda > 0$ and $\mu \ge 0$. -/
theorem beamAnisoInvConst_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) :
    0 < beamAnisoInvConst lam mu := by
  rw [beamAnisoInvConst_def]
  have hm : 0 < lam + mu := add_pos_of_pos_of_nonneg hlam hmu
  have h1 : 0 < max (2 / lam) 1 := lt_max_of_lt_right zero_lt_one
  have h2 : 0 < max (1 / (lam + mu)) 1 := lt_max_of_lt_right zero_lt_one
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos h1 h2))

private lemma anisoFactor_alg_bound {Q A B M1 M2 lam mu p δ ε ι ς : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2)
    (hM1_pos : 0 < M1) (hM2_ge : 1 ≤ M2) (hM2_inv : 1 / (lam + mu) ≤ M2)
    (hA_lo : lam + mu ≤ A) (hnum_le : 1 + Q ^ 2 + B ≤ M1 * (A + B))
    (hB_eq : B = ς ^ 2) :
    (1 + Q ^ 2 + B) * δ ^ 2 ≤
      64 * M1 * M2 * ((A - B) ^ 2 + (ε ^ (2 * p) * ι * ς + ε * ς) ^ 2) := by
  have hm_pos : 0 < lam + mu := add_pos_of_pos_of_nonneg hlam hmu
  have hB0 : 0 ≤ B := hB_eq ▸ sq_nonneg ς
  have hδ_sq : δ ^ 2 ≤ 16 := by nlinarith
  have hM1M2 : 0 ≤ 64 * M1 * M2 := by positivity
  by_cases hgap : (A + B) / 2 ≤ |A - B|
  · have h1 : ((A + B) / 2) ^ 2 ≤ |A - B| ^ 2 := pow_le_pow_left₀ (by linarith) hgap 2
    rw [sq_abs] at h1
    have hAB_sq : (lam + mu) * (A + B) ≤ 4 * (A - B) ^ 2 := by
      have hmAB : lam + mu ≤ A + B := by linarith
      nlinarith
    have hAB_M2 : A + B ≤ 4 * M2 * (A - B) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hAB_sq hm_pos.le
      rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
      calc A + B ≤ (4 * (A - B) ^ 2) / (lam + mu) := hdiv
        _ = 4 * (1 / (lam + mu)) * (A - B) ^ 2 := by ring
        _ ≤ 4 * M2 * (A - B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hlhs : (1 + Q ^ 2 + B) * δ ^ 2 ≤ (64 * M1 * M2) * (A - B) ^ 2 := by
      have hM1AB : 0 ≤ M1 * (A + B) := mul_nonneg hM1_pos.le (by linarith)
      calc (1 + Q ^ 2 + B) * δ ^ 2
          ≤ (M1 * (A + B)) * 16 := mul_le_mul hnum_le hδ_sq (sq_nonneg δ) hM1AB
        _ ≤ (M1 * (4 * M2 * (A - B) ^ 2)) * 16 := by nlinarith
        _ = (64 * M1 * M2) * (A - B) ^ 2 := by ring
    exact hlhs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hM1M2)
  · push Not at hgap
    have hAB_B : A + B ≤ 4 * B := by linarith [le_abs_self (A - B)]
    obtain ⟨hε_lo, hε_hi⟩ := mem_dampingInterval_iff.mp hε
    have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
    have hp2 : 0 < 2 * p - 1 := by linarith
    have hε_rpow : ε ^ (2 * p) = ε * ε ^ (2 * p - 1) := by
      calc ε ^ (2 * p) = ε ^ (1 + (2 * p - 1)) := congrArg (ε ^ ·) (by ring)
        _ = ε * ε ^ (2 * p - 1) := by rw [Real.rpow_add hε_pos, Real.rpow_one]
    have hι_bound : |ε ^ (2 * p - 1) * ι| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hε_pos.le hε_hi hp2.le) (abs_nonneg ι)).trans hι
    have hfactor_sq : 1 / 4 ≤ (1 + ε ^ (2 * p - 1) * ι) ^ 2 := by
      have hpos : (1 / 2 : ℝ) ≤ 1 + ε ^ (2 * p - 1) * ι := by linarith [(abs_le.mp hι_bound).1]
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ (1 + ε ^ (2 * p - 1) * ι) ^ 2 := pow_le_pow_left₀ (by norm_num) hpos 2
    have him_eq : (ε ^ (2 * p) * ι * ς + ε * ς) ^ 2 =
        ε ^ 2 * B * (1 + ε ^ (2 * p - 1) * ι) ^ 2 := by
      rw [hB_eq, hε_rpow]; ring
    have hε_sq : δ ^ 2 / 4 ≤ ε ^ 2 := by
      calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε_lo 2
    have hdam_lo : (δ ^ 2 * B) / 16 ≤ ε ^ 2 * B * (1 + ε ^ (2 * p - 1) * ι) ^ 2 := by
      have h1 : (δ ^ 2 / 4) * B ≤ ε ^ 2 * B := mul_le_mul_of_nonneg_right hε_sq hB0
      have hmul := mul_le_mul h1 hfactor_sq (by norm_num) (mul_nonneg (sq_nonneg ε) hB0)
      calc (δ ^ 2 * B) / 16 = (δ ^ 2 / 4) * B * (1 / 4) := by ring
        _ ≤ ε ^ 2 * B * (1 + ε ^ (2 * p - 1) * ι) ^ 2 := hmul
    have hlhs : (1 + Q ^ 2 + B) * δ ^ 2 ≤
        64 * M1 * M2 * (ε ^ 2 * B * (1 + ε ^ (2 * p - 1) * ι) ^ 2) := by
      have hMB : (1 + Q ^ 2 + B) * δ ^ 2 ≤ 64 * M1 * ((δ ^ 2 * B) / 16) := by
        calc (1 + Q ^ 2 + B) * δ ^ 2
            ≤ (M1 * (4 * B)) * δ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (hnum_le.trans (mul_le_mul_of_nonneg_left hAB_B hM1_pos.le)) (sq_nonneg δ)
          _ = (64 * M1) * ((δ ^ 2 * B) / 16) := by ring
      have hM2_le : 64 * M1 * ((δ ^ 2 * B) / 16) ≤ 64 * M1 * M2 * ((δ ^ 2 * B) / 16) := by
        have hfac : 0 ≤ 64 * M1 * ((δ ^ 2 * B) / 16) := by positivity
        calc 64 * M1 * ((δ ^ 2 * B) / 16) = (64 * M1 * ((δ ^ 2 * B) / 16)) * 1 := (mul_one _).symm
          _ ≤ (64 * M1 * ((δ ^ 2 * B) / 16)) * M2 := mul_le_mul_of_nonneg_left hM2_ge hfac
          _ = 64 * M1 * M2 * ((δ ^ 2 * B) / 16) := by ring
      exact hMB.trans (hM2_le.trans (mul_le_mul_of_nonneg_left hdam_lo hM1M2))
    rw [him_eq]
    exact hlhs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hM1M2)

/-- Modewise uniform anisotropic smoothing inequality valid for all $\lambda > 0$, $\mu \ge 0$,
$p > 1/2$, $\omega \in \mathbb{R}^\nu$, $j \ne 0$, $0 < \delta \le 4$, $\varepsilon \in
\Lambda_\delta$, and $\delta^{2p-1}|\iota| \le 1/2$. -/
theorem anisoFactor_mul_norm_inv_diagBeamSymbol_le {ν d : ℕ} {lam mu p δ ε ι : ℝ}
    (ω : EuclideanSpace ℝ (Fin ν)) (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) :
    anisoFactor ω (k, j) * ‖(diagBeamSymbol lam mu p ε ω ι k j)⁻¹‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ := by
  have hK_pos : 0 < beamAnisoInvConst lam mu := beamAnisoInvConst_pos hlam hmu
  have hnorm_pos : 0 < ‖diagBeamSymbol lam mu p ε ω ι k j‖ :=
    norm_pos_iff.mpr (diagBeamSymbol_ne_zero ω k hj hlam hmu hp hδ hδ_le hε hι)
  rw [norm_inv, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hnorm_pos hδ]
  refine (sq_le_sq₀ (mul_nonneg (anisoFactor_pos ω (k, j)).le hδ.le)
    (mul_nonneg hK_pos.le hnorm_pos.le)).mp ?_
  set M1 := max (2 / lam) 1
  set M2 := max (1 / (lam + mu)) 1
  have hM1_pos : 0 < M1 := lt_max_of_lt_right zero_lt_one
  have hM2_ge : 1 ≤ M2 := le_max_right _ _
  have hM2_inv : 1 / (lam + mu) ≤ M2 := le_max_left _ _
  have hK_sq : beamAnisoInvConst lam mu ^ 2 = 64 * M1 * M2 := by
    rw [beamAnisoInvConst_def, mul_pow, Real.sq_sqrt (mul_pos hM1_pos (by linarith)).le]
    ring
  rw [mul_pow, mul_pow, anisoFactor_sq, norm_sq_diagBeamSymbol, hK_sq]
  set Q := spatialFreqSq j
  set A := lam * Q ^ 2 + mu * Q
  set B := freqPairing k ω.ofLp ^ 2
  have hQ1 : 1 ≤ Q := one_le_spatialFreqSq_of_ne_zero hj
  have hQ_sq : 1 ≤ Q ^ 2 := by nlinarith
  have hQ_le_A : Q ^ 2 ≤ A / lam := by
    rw [le_div_iff₀ hlam]; dsimp only [A]; nlinarith [mul_nonneg hmu (spatialFreqSq_nonneg j)]
  have hA_lo : lam + mu ≤ A := by
    have hQ2 : Q ≤ Q ^ 2 := by nlinarith
    dsimp only [A]; nlinarith
  have hnum_le : 1 + Q ^ 2 + B ≤ M1 * (A + B) := by
    have h2lam : 2 / lam ≤ M1 := le_max_left _ _
    have h1M1 : 1 ≤ M1 := le_max_right _ _
    have h1Q : 1 + Q ^ 2 ≤ 2 * Q ^ 2 := by linarith
    have h2A : 2 * Q ^ 2 ≤ M1 * A := by
      calc 2 * Q ^ 2 ≤ 2 * (A / lam) := by linarith
        _ = (2 / lam) * A := by ring
        _ ≤ M1 * A := mul_le_mul_of_nonneg_right h2lam (by dsimp only [A]; positivity)
    nlinarith [sq_nonneg (freqPairing k ω.ofLp)]
  exact anisoFactor_alg_bound hlam hmu hp hδ hδ_le hε hι hM1_pos hM2_ge hM2_inv hA_lo hnum_le rfl

/-- Modewise uniform anisotropic smoothing inequality for $\mathcal{L}_{\varepsilon,\omega}^{-1}$
($\iota = 0$). -/
theorem anisoFactor_mul_norm_inv_constBeamSymbol_le {ν d : ℕ} {lam mu δ ε : ℝ}
    (ω : EuclideanSpace ℝ (Fin ν)) (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) :
    anisoFactor ω (k, j) * ‖(diagBeamSymbol lam mu (3 / 4) ε ω 0 k j)⁻¹‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ :=
  anisoFactor_mul_norm_inv_diagBeamSymbol_le ω k hj hlam hmu (by norm_num) hδ hδ_le hε (by simp)

section DiagInvAnisoAPI

variable {ν d : ℕ} {ρ s δ : ℝ} (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
  (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
  (hε : ε ∈ dampingInterval δ) (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2)

/-- Uniform anisotropic smoothing lift $\mathcal{D}^{-1} : \widetilde{H}^{\rho,s}_0 \to
\mathrm{BeamAnisoSpace}$ without small-divisor assumptions. -/
noncomputable def diagBeamInvAniso :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  anisoMultFromZeroMean ω
    (fun q ↦ if q.2 = 0 then 0 else (diagBeamSymbol lam mu p ε ω ι q.1 q.2)⁻¹)
    (beamAnisoInvConst lam mu * δ⁻¹)
    (mul_nonneg (beamAnisoInvConst_pos hlam hmu).le (inv_nonneg.mpr hδ.le))
    (fun k j ↦ by
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, neg_ne_zero.mpr hj, diagBeamSymbol_neg, star_inv₀])
    fun k j hj ↦ by
      rw [ite_eq_right hj]
      calc ‖(diagBeamSymbol lam mu p ε ω ι k j)⁻¹‖ * anisoWeight ω ρ s (k, j)
          = (anisoFactor ω (k, j) * ‖(diagBeamSymbol lam mu p ε ω ι k j)⁻¹‖) *
              spaceWeight ρ s (k, j) := by rw [anisoWeight]; ring
        _ ≤ (beamAnisoInvConst lam mu * δ⁻¹) * spaceWeight ρ s (k, j) :=
            mul_le_mul_of_nonneg_right
              (anisoFactor_mul_norm_inv_diagBeamSymbol_le ω k hj hlam hmu hp hδ hδ_le hε hι)
              (spaceWeight_pos ρ s (k, j)).le

@[simp, grind =] lemma coeff_diagBeamInvAniso (h : BeamZeroMeanSpace ν d ρ s)
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h).coeff q =
      if q.2 = 0 then 0 else (diagBeamSymbol lam mu p ε ω ι q.1 q.2)⁻¹ * h.coeff q := by
  change (if q.2 = 0 then 0 else (diagBeamSymbol lam mu p ε ω ι q.1 q.2)⁻¹) * h.coeff q = _
  by_cases hq : q.2 = 0 <;> simp [hq]

/-- `diagBeamInvAniso` lifts `diagBeamInv` along `anisoToZeroMean`. -/
@[simp] theorem anisoToZeroMean_diagBeamInvAniso (h : BeamZeroMeanSpace ν d ρ s) :
    anisoToZeroMean (diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h) =
      diagBeamInv lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h := by
  ext q; simp

/-- Uniform anisotropic smoothing estimate $\|\mathcal{D}^{-1} h\|_{\mathrm{aniso}} \le
K_{\mathrm{aniso}}(\lambda,\mu)\,\delta^{-1}\|h\|_{\rho,s}$. -/
theorem norm_diagBeamInvAniso_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖ :=
  norm_anisoMultFromZeroMean_le ω _ (beamAnisoInvConst lam mu * δ⁻¹) _ _ _ h

/-- Uniform $O(\delta^{-1})$ spatial Laplacian smoothing bound for $\mathcal{D}^{-1}$. -/
theorem norm_anisoLap_diagBeamInvAniso_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖anisoLap (diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h)‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖ :=
  (norm_anisoLap_le _).trans (norm_diagBeamInvAniso_le lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h)

/-- Uniform $O(\delta^{-1})$ directional angle derivative smoothing bound for
$\mathcal{D}^{-1}$. -/
theorem norm_anisoOmegaDeriv_diagBeamInvAniso_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖anisoOmegaDeriv (diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h)‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖ :=
  (norm_anisoOmegaDeriv_le _).trans
    (norm_diagBeamInvAniso_le lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h)

end DiagInvAnisoAPI

/-- `diagBeamInvAniso` maps `IsGalerkinSupported` into `IsAnisoGalerkinSupported`. -/
theorem IsGalerkinSupported.diagBeamInvAniso {ν d : ℕ} {ρ s δ N : ℝ}
    {h : BeamZeroMeanSpace ν d ρ s} (hh : IsGalerkinSupported N h)
    (lam mu p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (ι : ℝ)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ_le : δ ≤ 4)
    (hε : ε ∈ dampingInterval δ) (hι : δ ^ (2 * p - 1) * |ι| ≤ 1 / 2) :
    IsAnisoGalerkinSupported N
      (diagBeamInvAniso lam mu p ε ω ι hlam hmu hp hδ hδ_le hε hι h) :=
  fun k j hN ↦ by simp [hh k j hN]

section ConstInvAnisoAPI

variable {ν d : ℕ} {ρ s δ : ℝ} (lam mu ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam)
  (hmu : 0 ≤ mu) (hδ : 0 < δ) (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ)

/-- Uniform anisotropic smoothing lift $\mathcal{L}_{\varepsilon,\omega}^{-1} :
\widetilde{H}^{\rho,s}_0 \to \mathrm{BeamAnisoSpace}$ without small-divisor assumptions. -/
noncomputable def constBeamInvAniso :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamAnisoSpace ν d ω ρ s :=
  diagBeamInvAniso lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp)

lemma constBeamInvAniso_def :
    constBeamInvAniso (ν := ν) (d := d) (ρ := ρ) (s := s) lam mu ε ω hlam hmu hδ hδ_le hε =
      diagBeamInvAniso lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp) := rfl

@[simp, grind =] lemma coeff_constBeamInvAniso (h : BeamZeroMeanSpace ν d ρ s)
    (q : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ_le hε h).coeff q =
      if q.2 = 0 then 0 else (diagBeamSymbol lam mu (3 / 4) ε ω 0 q.1 q.2)⁻¹ * h.coeff q :=
  coeff_diagBeamInvAniso lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp) h q

/-- `constBeamInvAniso` lifts `constBeamInv` along `anisoToZeroMean`. -/
@[simp] theorem anisoToZeroMean_constBeamInvAniso (h : BeamZeroMeanSpace ν d ρ s) :
    anisoToZeroMean (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ_le hε h) =
      constBeamInv lam mu ε ω hlam hmu hδ hδ_le hε h := by
  ext q; simp

/-- Uniform anisotropic smoothing estimate $\|\mathcal{L}_{\varepsilon,\omega}^{-1}
h\|_{\mathrm{aniso}} \le K_{\mathrm{aniso}}(\lambda,\mu)\,\delta^{-1}\|h\|_{\rho,s}$ for all
$\omega \in \mathbb{R}^\nu$. -/
theorem norm_constBeamInvAniso_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖constBeamInvAniso lam mu ε ω hlam hmu hδ hδ_le hε h‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖ :=
  norm_diagBeamInvAniso_le lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp) h

/-- Uniform $O(\delta^{-1})$ spatial Laplacian smoothing bound. -/
theorem norm_anisoLap_constBeamInvAniso_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖anisoLap (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ_le hε h)‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖ :=
  (norm_anisoLap_le _).trans (norm_constBeamInvAniso_le lam mu ε ω hlam hmu hδ hδ_le hε h)

/-- Uniform $O(\delta^{-1})$ directional angle derivative smoothing bound. -/
theorem norm_anisoOmegaDeriv_constBeamInvAniso_le (h : BeamZeroMeanSpace ν d ρ s) :
    ‖anisoOmegaDeriv (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ_le hε h)‖ ≤
      beamAnisoInvConst lam mu * δ⁻¹ * ‖h‖ :=
  (norm_anisoOmegaDeriv_le _).trans (norm_constBeamInvAniso_le lam mu ε ω hlam hmu hδ hδ_le hε h)

end ConstInvAnisoAPI

/-- `constBeamInvAniso` maps `IsGalerkinSupported` into `IsAnisoGalerkinSupported`. -/
theorem IsGalerkinSupported.constBeamInvAniso {ν d : ℕ} {ρ s δ N : ℝ}
    {h : BeamZeroMeanSpace ν d ρ s} (hh : IsGalerkinSupported N h) (lam mu ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hδ : 0 < δ)
    (hδ_le : δ ≤ 4) (hε : ε ∈ dampingInterval δ) :
    IsAnisoGalerkinSupported N (constBeamInvAniso lam mu ε ω hlam hmu hδ hδ_le hε h) :=
  hh.diagBeamInvAniso lam mu (3 / 4) ε ω 0 hlam hmu (by norm_num) hδ hδ_le hε (by simp)

end AnisotropicSpace

end Papers.arxiv_2401_02628
