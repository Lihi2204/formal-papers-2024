module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Michael Herty, Alexander
   Kurganov, "Novel Local Characteristic Decomposition Based Path-Conservative Central-Upwind
   Schemes", arXiv:2405.01929, https://arxiv.org/abs/2405.01929. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01929.FluxGlobalization
public import Papers.arxiv_2405_01929.MultifluidEigensystem

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete 1-D and 2-D Compressible Multifluid LCD-PCCU Schemes and Benchmarks

Under standard Lean axioms, this module combines the local characteristic decomposition
central-upwind flux machinery (`CharacteristicDecomposition`), path-conservative flux globalization
(`FluxGlobalization`), and stiffened-gas compressible multifluid eigensystems
(`MultifluidEigensystem`) to formalize the concrete end-to-end 1-D multifluid LCD-PCCU scheme,
exact zero numerical dissipation across moving material contacts (contrasted with nonzero scalar
PCCU contact diffusion), ideal-gas resting-bubble MUSCL preservation, exponential Schlieren
shading, and all five 1-D/2-D compressible multifluid numerical examples in Section 5.1 of Chu,
Herty, and Kurganov, *Novel Local Characteristic Decomposition Based Path-Conservative
Central-Upwind Schemes* (`arXiv:2405.01929v1`).

## Main declarations

- **Section 5.1 — Concrete Dal Maso–LeFloch–Murat path integrals for 1-D and 2-D multifluids**:
  `pos_linearSegment_zero`, `multifluidVel1D_linearSegment_eq`,
  `dlmPathIntegral_multifluidB1D_linearSegment_of_vel_eq`,
  `dlmPathIntegral_multifluidB1D_linearSegment_of_vel_zero`,
  `dlmPathIntegral_multifluidB1D_conserved_eq_zero`, `multifluidVelX2D_linearSegment_eq`,
  `multifluidVelY2D_linearSegment_eq`, `dlmPathIntegral_multifluidB2D_of_velX_eq`,
  `dlmPathIntegral_multifluidC2D_of_velY_eq`.
- **Section 5.1 — End-to-end 1-D multifluid LCD-PCCU scheme and moving-contact sharpness**:
  `multifluidCellB1D`, `multifluidInterfaceB1D`, `multifluidGlobalFluxMinus1D`,
  `multifluidGlobalFluxPlus1D`, `multifluidInterfaceR1D`, `multifluidInterfaceRInv1D`,
  `multifluidStateEigvals1D`, `multifluidLamMinus1D`, `multifluidLamPlus1D`,
  `multifluidSpeedMinus1D`, `multifluidSpeedPlus1D`, `multifluidLcdPccuFlux1D`,
  `multifluidLcdPccuSemiDiscrete1D`, `multifluidAvg1D_admissible_and_mul_inv`,
  `multifluidLcdPccuSemiDiscrete1D_shift_invariant`, `multifluidLcdPccuSemiDiscrete1D_const`,
  `multifluidRInv1D_contactJump_acoustic_eq_zero`, `charSpeedPlus_sub_charSpeedMinus_self`,
  `multifluid_lcd_contact_dissipation_eq_zero`, `multifluid_pccu_contact_dissipation_ne_zero`,
  `exists_multifluid_subsonic_contact_lcd_zero_pccu_ne_zero`.
- **Section 5.1 — Resting-bubble MUSCL preservation, Schlieren shading, and Examples 1–5**:
  `genMusclRightMinus_mul_of_nonneg`, `genMusclLeftPlus_mul_of_nonneg`,
  `recon_idealGas_resting_admissible_and_pressure`, `schlierenShading`,
  `strictAnti_schlierenShading`, `schlierenShading_mem_Icc`, `multifluidExample1Init`,
  `multifluidExample2Init`, `multifluidExample3InitOf`, `multifluidExample3Init`,
  `multifluidExample4InitOf`, `multifluidExample4Init`, `multifluidExample5Init`,
  `isAdmissibleMultifluid1D_multifluidExample1Init`,
  `isAdmissibleMultifluid1D_multifluidExample2Init`,
  `isAdmissibleMultifluid2D_multifluidExample3InitOf`,
  `isAdmissibleMultifluid2D_multifluidExample3Init`,
  `isAdmissibleMultifluid2D_multifluidExample4InitOf`,
  `isAdmissibleMultifluid2D_multifluidExample4Init`,
  `isAdmissibleMultifluid2D_multifluidExample5Init`.

## Source correspondence

- `CHK.tex`, Section 5.1 (lines 534–724): Remark 5.1 (lines
  548–553), Example 1 (lines 563–583), Example 2 (lines 585–606), Schlieren shading (line 612),
  Example 3 (lines 616–653), Example 4 (lines 655–686), and Example 5 (lines 688–724).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2405_01929

/-! ### 1. Concrete Dal Maso–LeFloch–Murat Path Integrals for 1-D & 2-D Multifluids -/

section MultifluidPathIntegrals

/-- Positive density is preserved at every point $s \in [0, 1]$ along `linearSegment uL uR` whenever
both endpoint densities are strictly positive. -/
theorem pos_linearSegment_zero {d : ℕ} [NeZero d] {uL uR : Fin d → ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < linearSegment uL uR s 0 := by
  rw [linearSegment_apply]
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  rcases eq_or_lt_of_le hs0 with rfl | hspos
  · simp [hL]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 hL.le) (mul_pos hspos hR)

/-- Along `linearSegment uL uR`, a common 1-D velocity $u_0$ at positive-density endpoints `uL` and
`uR` remains strictly constant ($u(\bm{\Psi}(s)) = u_0$) across $s \in [0, 1]$. -/
theorem multifluidVel1D_linearSegment_eq {uL uR : Fin 5 → ℝ} {u₀ : ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0)
    (huL : multifluidVel1D uL = u₀) (huR : multifluidVel1D uR = u₀)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    multifluidVel1D (linearSegment uL uR s) = u₀ := by
  have hseg0 : linearSegment uL uR s 0 ≠ 0 := (pos_linearSegment_zero hL hR hs).ne'
  have hmL : uL 1 = u₀ * uL 0 := (div_eq_iff hL.ne').mp (multifluidVel1D_def uL ▸ huL)
  have hmR : uR 1 = u₀ * uR 0 := (div_eq_iff hR.ne').mp (multifluidVel1D_def uR ▸ huR)
  rw [multifluidVel1D_def, linearSegment_apply, linearSegment_apply, hmL, hmR]
  have hfac : (1 - s) * (u₀ * uL 0) + s * (u₀ * uR 0) =
      u₀ * ((1 - s) * uL 0 + s * uR 0) := by ring
  rw [hfac, mul_div_cancel_right₀ u₀ (by simpa [linearSegment_apply] using hseg0)]

/-- Closed-form Dal Maso–LeFloch–Murat path integral of `multifluidB1D` along `linearSegment uL uR`
between positive-density states sharing velocity $u_0$:
$\int_0^1 B(\bm{\Psi}(s))\,\bm{\Psi}'(s)\,ds = (0, 0, 0, -u_0(\Gamma_R - \Gamma_L),
-u_0(\Pi_R - \Pi_L))^\top$. -/
theorem dlmPathIntegral_multifluidB1D_linearSegment_of_vel_eq {uL uR : Fin 5 → ℝ} {u₀ : ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0)
    (huL : multifluidVel1D uL = u₀) (huR : multifluidVel1D uR = u₀) :
    dlmPathIntegral multifluidB1D (linearSegment uL uR) =
      ![0, 0, 0, -u₀ * (uR 3 - uL 3), -u₀ * (uR 4 - uL 4)] := by
  rw [dlmPathIntegral_linearSegment]
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hEqOn : Set.EqOn (fun s ↦ multifluidB1D (linearSegment uL uR s) *ᵥ (uR - uL))
      (fun _ ↦ ![0, 0, 0, -u₀ * (uR 3 - uL 3), -u₀ * (uR 4 - uL 4)]) (Set.uIcc 0 1) := by
    intro s hs
    rw [huIcc] at hs
    have hvel := multifluidVel1D_linearSegment_eq hL hR huL huR hs
    ext i; dsimp only
    rw [multifluidB1D_def, Matrix.mulVec_diagonal, hvel]
    fin_cases i <;> simp
  rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Across any resting interface ($u_0 = 0$) joining positive-density 1-D multifluid states, the
Dal Maso–LeFloch–Murat path integral of `multifluidB1D` vanishes identically. -/
theorem dlmPathIntegral_multifluidB1D_linearSegment_of_vel_zero {uL uR : Fin 5 → ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0)
    (huL : multifluidVel1D uL = 0) (huR : multifluidVel1D uR = 0) :
    dlmPathIntegral multifluidB1D (linearSegment uL uR) = 0 := by
  rw [dlmPathIntegral_multifluidB1D_linearSegment_of_vel_eq hL hR huL huR]
  ext i; fin_cases i <;> simp

/-- Exact conservation of mass, momentum, and total energy in the 1-D multifluid path integral: for
arbitrary positive-density states `uL, uR` (including shocks with differing velocities), components
`0`, `1`, and `2` of `dlmPathIntegral multifluidB1D (linearSegment uL uR)` vanish identically. -/
theorem dlmPathIntegral_multifluidB1D_conserved_eq_zero {uL uR : Fin 5 → ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0) :
    dlmPathIntegral multifluidB1D (linearSegment uL uR) 0 = 0 ∧
      dlmPathIntegral multifluidB1D (linearSegment uL uR) 1 = 0 ∧
      dlmPathIntegral multifluidB1D (linearSegment uL uR) 2 = 0 := by
  let g : ℝ → Fin 5 → ℝ := fun s ↦ multifluidB1D (linearSegment uL uR s) *ᵥ (uR - uL)
  have hCont0 : ContinuousOn (fun s ↦ linearSegment uL uR s 0) (Set.Icc 0 1) :=
    ((continuous_apply 0).comp (continuous_linearSegment uL uR)).continuousOn
  have hCont1 : ContinuousOn (fun s ↦ linearSegment uL uR s 1) (Set.Icc 0 1) :=
    ((continuous_apply 1).comp (continuous_linearSegment uL uR)).continuousOn
  have hContVel : ContinuousOn (fun s ↦ multifluidVel1D (linearSegment uL uR s)) (Set.Icc 0 1) := by
    simp_rw [multifluidVel1D_def]
    exact hCont1.div hCont0 fun s hs ↦ (pos_linearSegment_zero hL hR hs).ne'
  have hContG : ContinuousOn g (Set.Icc 0 1) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hfun : (fun s ↦ g s i) = fun s ↦
        (![0, 0, 0, -multifluidVel1D (linearSegment uL uR s),
          -multifluidVel1D (linearSegment uL uR s)] : Fin 5 → ℝ) i * (uR - uL) i := by
      ext s; simp [g, multifluidB1D_def, Matrix.mulVec_diagonal]
    rw [hfun]
    fin_cases i
    · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1))
    · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1))
    · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1))
    · exact hContVel.neg.mul continuousOn_const
    · exact hContVel.neg.mul continuousOn_const
  have hInt : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hContG.integrableOn_Icc
  have hCoord : ∀ i : Fin 5, (∀ s : ℝ, g s i = 0) →
      dlmPathIntegral multifluidB1D (linearSegment uL uR) i = 0 := by
    intro i hi
    rw [dlmPathIntegral_linearSegment]
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i)
      (∫ s in (0 : ℝ)..1, g s) = 0
    rw [← (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 5 ↦ ℝ) i).intervalIntegral_comp_comm hInt]
    simp [hi]
  refine ⟨hCoord 0 fun s ↦ ?_, hCoord 1 fun s ↦ ?_, hCoord 2 fun s ↦ ?_⟩ <;>
    simp [g, multifluidB1D_def, Matrix.mulVec_diagonal]

/-- Along `linearSegment uL uR`, a common 2-D $x$-velocity $u_0$ at positive-density endpoints `uL`
and `uR` remains constant across $s \in [0, 1]$. -/
theorem multifluidVelX2D_linearSegment_eq {uL uR : Fin 6 → ℝ} {u₀ : ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0)
    (huL : multifluidVelX2D uL = u₀) (huR : multifluidVelX2D uR = u₀)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    multifluidVelX2D (linearSegment uL uR s) = u₀ := by
  have hseg0 : linearSegment uL uR s 0 ≠ 0 := (pos_linearSegment_zero hL hR hs).ne'
  have hmL : uL 1 = u₀ * uL 0 := (div_eq_iff hL.ne').mp (multifluidVelX2D_def uL ▸ huL)
  have hmR : uR 1 = u₀ * uR 0 := (div_eq_iff hR.ne').mp (multifluidVelX2D_def uR ▸ huR)
  rw [multifluidVelX2D_def, linearSegment_apply, linearSegment_apply, hmL, hmR]
  have hfac : (1 - s) * (u₀ * uL 0) + s * (u₀ * uR 0) =
      u₀ * ((1 - s) * uL 0 + s * uR 0) := by ring
  rw [hfac, mul_div_cancel_right₀ u₀ (by simpa [linearSegment_apply] using hseg0)]

/-- Along `linearSegment uL uR`, a common 2-D $y$-velocity $v_0$ at positive-density endpoints `uL`
and `uR` remains constant across $s \in [0, 1]$. -/
theorem multifluidVelY2D_linearSegment_eq {uL uR : Fin 6 → ℝ} {v₀ : ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0)
    (hvL : multifluidVelY2D uL = v₀) (hvR : multifluidVelY2D uR = v₀)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    multifluidVelY2D (linearSegment uL uR s) = v₀ := by
  have hseg0 : linearSegment uL uR s 0 ≠ 0 := (pos_linearSegment_zero hL hR hs).ne'
  have hmL : uL 2 = v₀ * uL 0 := (div_eq_iff hL.ne').mp (multifluidVelY2D_def uL ▸ hvL)
  have hmR : uR 2 = v₀ * uR 0 := (div_eq_iff hR.ne').mp (multifluidVelY2D_def uR ▸ hvR)
  rw [multifluidVelY2D_def, linearSegment_apply, linearSegment_apply, hmL, hmR]
  have hfac : (1 - s) * (v₀ * uL 0) + s * (v₀ * uR 0) =
      v₀ * ((1 - s) * uL 0 + s * uR 0) := by ring
  rw [hfac, mul_div_cancel_right₀ v₀ (by simpa [linearSegment_apply] using hseg0)]

/-- Closed-form Dal Maso–LeFloch–Murat path integral of `multifluidB2D` along `linearSegment uL uR`
between positive-density 2-D states sharing $x$-velocity $u_0$. -/
theorem dlmPathIntegral_multifluidB2D_of_velX_eq {uL uR : Fin 6 → ℝ} {u₀ : ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0)
    (huL : multifluidVelX2D uL = u₀) (huR : multifluidVelX2D uR = u₀) :
    dlmPathIntegral multifluidB2D (linearSegment uL uR) =
      ![0, 0, 0, 0, -u₀ * (uR 4 - uL 4), -u₀ * (uR 5 - uL 5)] := by
  rw [dlmPathIntegral_linearSegment]
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hEqOn : Set.EqOn (fun s ↦ multifluidB2D (linearSegment uL uR s) *ᵥ (uR - uL))
      (fun _ ↦ ![0, 0, 0, 0, -u₀ * (uR 4 - uL 4), -u₀ * (uR 5 - uL 5)]) (Set.uIcc 0 1) := by
    intro s hs; rw [huIcc] at hs
    have hvel := multifluidVelX2D_linearSegment_eq hL hR huL huR hs
    ext i; dsimp only; rw [multifluidB2D_def, Matrix.mulVec_diagonal, hvel]; fin_cases i <;> simp
  rw [intervalIntegral.integral_congr hEqOn, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Closed-form Dal Maso–LeFloch–Murat path integral of `multifluidC2D` along `linearSegment uL uR`
between positive-density 2-D states sharing $y$-velocity $v_0$. -/
theorem dlmPathIntegral_multifluidC2D_of_velY_eq {uL uR : Fin 6 → ℝ} {v₀ : ℝ}
    (hL : 0 < uL 0) (hR : 0 < uR 0)
    (hvL : multifluidVelY2D uL = v₀) (hvR : multifluidVelY2D uR = v₀) :
    dlmPathIntegral multifluidC2D (linearSegment uL uR) =
      ![0, 0, 0, 0, -v₀ * (uR 4 - uL 4), -v₀ * (uR 5 - uL 5)] := by
  rw [dlmPathIntegral_linearSegment]
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hEqOnC : Set.EqOn (fun s ↦ multifluidC2D (linearSegment uL uR s) *ᵥ (uR - uL))
      (fun _ ↦ ![0, 0, 0, 0, -v₀ * (uR 4 - uL 4), -v₀ * (uR 5 - uL 5)]) (Set.uIcc 0 1) := by
    intro s hs; rw [huIcc] at hs
    have hvel := multifluidVelY2D_linearSegment_eq hL hR hvL hvR hs
    ext i; dsimp only; rw [multifluidC2D_def, Matrix.mulVec_diagonal, hvel]; fin_cases i <;> simp
  rw [intervalIntegral.integral_congr hEqOnC, intervalIntegral.integral_const, sub_zero, one_smul]

end MultifluidPathIntegrals

/-! ### 2. End-to-End 1-D Multifluid LCD-PCCU Scheme & Zero Moving-Contact Dissipation -/

section MultifluidSchemeAndContactSharpness

/-- In-cell Dal Maso–LeFloch–Murat integral of `multifluidB1D` across cell $C_j$. -/
noncomputable def multifluidCellB1D (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) : Fin 5 → ℝ :=
  dlmPathIntegral multifluidB1D (linearSegment (reconPlus θ Ubar (j - 1)) (reconMinus θ Ubar j))
/-- Interface Dal Maso–LeFloch–Murat path integral of `multifluidB1D` across $x_{j+1/2}$. -/
noncomputable def multifluidInterfaceB1D (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) : Fin 5 → ℝ :=
  dlmPathIntegral multifluidB1D (linearSegment (reconMinus θ Ubar j) (reconPlus θ Ubar j))
/-- Left-of-interface discrete global flux $\bm{K}^-_{j+1/2}$ for 1-D compressible multifluids. -/
noncomputable def multifluidGlobalFluxMinus1D (j₀ : ℤ) (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    Fin 5 → ℝ :=
  discreteGlobalFluxMinus j₀ multifluidFlux1D (reconMinus θ Ubar)
    (multifluidCellB1D θ Ubar) (multifluidInterfaceB1D θ Ubar) j
/-- Right-of-interface discrete global flux $\bm{K}^+_{j+1/2}$ for 1-D compressible multifluids. -/
noncomputable def multifluidGlobalFluxPlus1D (j₀ : ℤ) (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    Fin 5 → ℝ :=
  discreteGlobalFluxPlus j₀ multifluidFlux1D (reconPlus θ Ubar)
    (multifluidCellB1D θ Ubar) (multifluidInterfaceB1D θ Ubar) j
/-- Interface right-eigenvector matrix $R_{j+1/2}$ at `multifluidAvg1D` of adjacent cells. -/
noncomputable def multifluidInterfaceR1D (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let avg := multifluidAvg1D (Ubar j) (Ubar (j + 1))
  multifluidR1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2
/-- Interface inverse right-eigenvector matrix $R^{-1}_{j+1/2}$ at `multifluidAvg1D`. -/
noncomputable def multifluidInterfaceRInv1D (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let avg := multifluidAvg1D (Ubar j) (Ubar (j + 1))
  multifluidRInv1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2
/-- Ordered eigenvalue vector $(u - c, u, u, u, u + c)^\top$ at a conservative 1-D multifluid state.
-/
noncomputable def multifluidStateEigvals1D (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  multifluidEigvals1D (multifluidVel1D U) (multifluidSoundSpeed1D U)
/-- Nonpositive left-going characteristic speeds $(\lambda^-_i)_{j+1/2}$ for 1-D multifluids. -/
noncomputable def multifluidLamMinus1D (uMinus uPlus : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  charSpeedMinus (multifluidStateEigvals1D uMinus i) (multifluidStateEigvals1D uPlus i)
/-- Nonnegative right-going characteristic speeds $(\lambda^+_i)_{j+1/2}$ for 1-D multifluids. -/
noncomputable def multifluidLamPlus1D (uMinus uPlus : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  charSpeedPlus (multifluidStateEigvals1D uMinus i) (multifluidStateEigvals1D uPlus i)
/-- Left-going scalar wave-speed estimate $a^-_{j+1/2} = \min(u^- - c^-, u^+ - c^+, 0)$. -/
noncomputable def multifluidSpeedMinus1D (uMinus uPlus : Fin 5 → ℝ) : ℝ :=
  multifluidLamMinus1D uMinus uPlus 0
/-- Right-going scalar wave-speed estimate $a^+_{j+1/2} = \max(u^- + c^-, u^+ + c^+, 0)$. -/
noncomputable def multifluidSpeedPlus1D (uMinus uPlus : Fin 5 → ℝ) : ℝ :=
  multifluidLamPlus1D uMinus uPlus 4

theorem multifluidCellB1D_def (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidCellB1D θ Ubar j = dlmPathIntegral multifluidB1D
      (linearSegment (reconPlus θ Ubar (j - 1)) (reconMinus θ Ubar j)) := rfl
theorem multifluidInterfaceB1D_def (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidInterfaceB1D θ Ubar j = dlmPathIntegral multifluidB1D
      (linearSegment (reconMinus θ Ubar j) (reconPlus θ Ubar j)) := rfl
theorem multifluidGlobalFluxMinus1D_def (j₀ : ℤ) (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidGlobalFluxMinus1D j₀ θ Ubar j = discreteGlobalFluxMinus j₀ multifluidFlux1D
      (reconMinus θ Ubar) (multifluidCellB1D θ Ubar) (multifluidInterfaceB1D θ Ubar) j := rfl
theorem multifluidGlobalFluxPlus1D_def (j₀ : ℤ) (θ : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidGlobalFluxPlus1D j₀ θ Ubar j = discreteGlobalFluxPlus j₀ multifluidFlux1D
      (reconPlus θ Ubar) (multifluidCellB1D θ Ubar) (multifluidInterfaceB1D θ Ubar) j := rfl
theorem multifluidInterfaceR1D_def (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidInterfaceR1D Ubar j = let avg := multifluidAvg1D (Ubar j) (Ubar (j + 1))
      multifluidR1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 := rfl
theorem multifluidInterfaceRInv1D_def (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidInterfaceRInv1D Ubar j = let avg := multifluidAvg1D (Ubar j) (Ubar (j + 1))
      multifluidRInv1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 := rfl
theorem multifluidStateEigvals1D_def (U : Fin 5 → ℝ) :
    multifluidStateEigvals1D U =
      multifluidEigvals1D (multifluidVel1D U) (multifluidSoundSpeed1D U) := rfl
theorem multifluidLamMinus1D_def (uMinus uPlus : Fin 5 → ℝ) (i : Fin 5) :
    multifluidLamMinus1D uMinus uPlus i =
      charSpeedMinus (multifluidStateEigvals1D uMinus i) (multifluidStateEigvals1D uPlus i) := rfl
theorem multifluidLamPlus1D_def (uMinus uPlus : Fin 5 → ℝ) (i : Fin 5) :
    multifluidLamPlus1D uMinus uPlus i =
      charSpeedPlus (multifluidStateEigvals1D uMinus i) (multifluidStateEigvals1D uPlus i) := rfl
theorem multifluidSpeedMinus1D_def (uMinus uPlus : Fin 5 → ℝ) :
    multifluidSpeedMinus1D uMinus uPlus = multifluidLamMinus1D uMinus uPlus 0 := rfl
theorem multifluidSpeedPlus1D_def (uMinus uPlus : Fin 5 → ℝ) :
    multifluidSpeedPlus1D uMinus uPlus = multifluidLamPlus1D uMinus uPlus 4 := rfl

/-- Concrete end-to-end 1-D multifluid LCD-PCCU numerical flux at interface $x_{j+1/2}$ using
conservative MUSCL reconstruction ($\breve{\bm{U}}^\pm = \bm{U}^\pm$), Dal Maso–LeFloch–Murat
global fluxes, and the Roe-like interface eigensystem. -/
noncomputable def multifluidLcdPccuFlux1D (j₀ : ℤ) (θ eps0 : ℝ)
    (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) : Fin 5 → ℝ :=
  let uM := reconMinus θ Ubar j
  let uP := reconPlus θ Ubar j
  let aM := multifluidSpeedMinus1D uM uP
  let aP := multifluidSpeedPlus1D uM uP
  let lamM := multifluidLamMinus1D uM uP
  let lamP := multifluidLamPlus1D uM uP
  lcdPccuFlux1D (multifluidInterfaceR1D Ubar j) (multifluidInterfaceRInv1D Ubar j)
    (lcdDiagP eps0 aM aP lamM lamP) (lcdDiagM eps0 aM aP lamM lamP)
    (lcdDiagQ eps0 aM aP lamM lamP)
    (multifluidGlobalFluxMinus1D j₀ θ Ubar j) (multifluidGlobalFluxPlus1D j₀ θ Ubar j) uM uP

/-- Concrete end-to-end semi-discrete 1-D multifluid LCD-PCCU finite-volume operator. -/
noncomputable def multifluidLcdPccuSemiDiscrete1D (dx : ℝ) (j₀ : ℤ) (θ eps0 : ℝ)
    (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) : Fin 5 → ℝ :=
  lcdPccuSemiDiscrete1D dx (multifluidLcdPccuFlux1D j₀ θ eps0 Ubar) j

theorem multifluidLcdPccuFlux1D_def (j₀ : ℤ) (θ eps0 : ℝ) (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidLcdPccuFlux1D j₀ θ eps0 Ubar j =
      let uM := reconMinus θ Ubar j; let uP := reconPlus θ Ubar j
      let aM := multifluidSpeedMinus1D uM uP; let aP := multifluidSpeedPlus1D uM uP
      let lamM := multifluidLamMinus1D uM uP; let lamP := multifluidLamPlus1D uM uP
      lcdPccuFlux1D (multifluidInterfaceR1D Ubar j) (multifluidInterfaceRInv1D Ubar j)
        (lcdDiagP eps0 aM aP lamM lamP) (lcdDiagM eps0 aM aP lamM lamP)
        (lcdDiagQ eps0 aM aP lamM lamP) (multifluidGlobalFluxMinus1D j₀ θ Ubar j)
        (multifluidGlobalFluxPlus1D j₀ θ Ubar j) uM uP := rfl
theorem multifluidLcdPccuSemiDiscrete1D_def (dx : ℝ) (j₀ : ℤ) (θ eps0 : ℝ)
    (Ubar : ℤ → Fin 5 → ℝ) (j : ℤ) :
    multifluidLcdPccuSemiDiscrete1D dx j₀ θ eps0 Ubar j =
      lcdPccuSemiDiscrete1D dx (multifluidLcdPccuFlux1D j₀ θ eps0 Ubar) j := rfl

/-- Across any interface joining two admissible 1-D multifluid states `UL` and `UR`, the Roe-like
interface average satisfies $1 < \hat\gamma$ and $0 < \hat c$; if in addition
$p(\bm{U}_L) + p(\bm{U}_R) \ne 0$, then $R_{j+1/2} R^{-1}_{j+1/2} = I_5$. -/
theorem multifluidAvg1D_admissible_and_mul_inv {UL UR : Fin 5 → ℝ}
    (hL : IsAdmissibleMultifluid1D UL) (hR : IsAdmissibleMultifluid1D UR) :
    1 < (multifluidAvg1D UL UR).1 ∧ 0 < (multifluidAvg1D UL UR).2.2.2 ∧
      (multifluidPressure1D UL + multifluidPressure1D UR ≠ 0 →
        multifluidR1D (multifluidAvg1D UL UR).1 (multifluidAvg1D UL UR).2.1
            (multifluidAvg1D UL UR).2.2.1 (multifluidAvg1D UL UR).2.2.2 *
          multifluidRInv1D (multifluidAvg1D UL UR).1 (multifluidAvg1D UL UR).2.1
            (multifluidAvg1D UL UR).2.2.1 (multifluidAvg1D UL UR).2.2.2 = 1) := by
  have hγ : 1 < (multifluidAvg1D UL UR).1 := by
    rw [multifluidAvg1D_def]; linarith [hL.one_lt_gammaOf, hR.one_lt_gammaOf]
  have hc : 0 < (multifluidAvg1D UL UR).2.2.2 := by
    rw [multifluidAvg1D_def]; dsimp only; rw [Real.sqrt_pos]
    exact div_pos (mul_pos (by linarith [hL.one_lt_gammaOf, hR.one_lt_gammaOf])
      (by linarith [hL.2.2.1, hR.2.2.1])) (by linarith [hL.rho_pos, hR.rho_pos])
  refine ⟨hγ, hc, fun hpSum ↦ multifluidR1D_mul_multifluidRInv1D hγ.ne' ?_ hc.ne'⟩
  rw [multifluidAvg1D_def]; exact div_ne_zero hpSum two_ne_zero

/-- Reference-interface shift invariance for the concrete 1-D multifluid LCD-PCCU scheme on any
admissible grid state with nonvanishing interface average pressures. -/
theorem multifluidLcdPccuSemiDiscrete1D_shift_invariant (dx : ℝ) (j₀ j₁ : ℤ) (θ : ℝ)
    {eps0 : ℝ} (heps : 0 ≤ eps0) {Ubar : ℤ → Fin 5 → ℝ}
    (hAdm : ∀ j : ℤ, IsAdmissibleMultifluid1D (Ubar j))
    (hpSum : ∀ j : ℤ, multifluidPressure1D (Ubar j) + multifluidPressure1D (Ubar (j + 1)) ≠ 0)
    (j : ℤ) :
    multifluidLcdPccuSemiDiscrete1D dx j₁ θ eps0 Ubar j =
      multifluidLcdPccuSemiDiscrete1D dx j₀ θ eps0 Ubar j := by
  have hR : ∀ k : ℤ, multifluidInterfaceR1D Ubar k * multifluidInterfaceRInv1D Ubar k = 1 :=
    fun k ↦ (multifluidAvg1D_admissible_and_mul_inv (hAdm k) (hAdm (k + 1))).2.2 (hpSum k)
  exact (lcdPccuSemiDiscrete1D_discreteGlobalFlux_shift_invariant dx j₀ j₁ multifluidFlux1D heps
    hR (fun k ↦ multifluidSpeedMinus1D (reconMinus θ Ubar k) (reconPlus θ Ubar k))
    (fun k ↦ multifluidSpeedPlus1D (reconMinus θ Ubar k) (reconPlus θ Ubar k))
    (fun k ↦ multifluidLamMinus1D (reconMinus θ Ubar k) (reconPlus θ Ubar k))
    (fun k ↦ multifluidLamPlus1D (reconMinus θ Ubar k) (reconPlus θ Ubar k))
    (reconMinus θ Ubar) (reconPlus θ Ubar) (reconMinus θ Ubar) (reconPlus θ Ubar)
    (multifluidCellB1D θ Ubar) (multifluidInterfaceB1D θ Ubar) j).2

/-- Exact stationarity and 3-stage SSP-RK3 preservation of the concrete 1-D multifluid LCD-PCCU
scheme on every spatially uniform physically admissible multifluid state `fun _ ↦ U₀`. -/
theorem multifluidLcdPccuSemiDiscrete1D_const (dx dt : ℝ) (j₀ : ℤ) (θ : ℝ)
    {eps0 : ℝ} (heps : 0 ≤ eps0) {U₀ : Fin 5 → ℝ} (hU₀ : IsAdmissibleMultifluid1D U₀) :
    let uConst : ℤ → Fin 5 → ℝ := fun _ ↦ U₀
    (∀ j : ℤ, multifluidLcdPccuFlux1D j₀ θ eps0 uConst j = multifluidFlux1D U₀) ∧
      (∀ j : ℤ, multifluidLcdPccuSemiDiscrete1D dx j₀ θ eps0 uConst j = 0) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (multifluidLcdPccuSemiDiscrete1D dx j₀ θ eps0) dt uConst 3 = uConst := by
  intro uConst
  have hR : ∀ k : ℤ, multifluidInterfaceR1D uConst k * multifluidInterfaceRInv1D uConst k = 1 :=
    fun _ ↦ (multifluidAvg1D_admissible_and_mul_inv hU₀ hU₀).2.2
      (fun h ↦ hU₀.pressure_ne_zero (by linarith))
  have hCell0 : multifluidCellB1D θ uConst = 0 := by ext k i; simp [uConst, multifluidCellB1D_def]
  have hInt0 : multifluidInterfaceB1D θ uConst = 0 := by
    ext k i; simp [uConst, multifluidInterfaceB1D_def]
  have hKm : ∀ k : ℤ, multifluidGlobalFluxMinus1D j₀ θ uConst k = multifluidFlux1D U₀ := fun k ↦
    (discreteGlobalFluxMinus_eq_base j₀ multifluidFlux1D (Uplus := reconPlus θ uConst)
      (fun m ↦ by simp [uConst, hInt0]) (fun m ↦ by simp [uConst, hCell0]) k).trans
      (by simp [uConst])
  have hKp : ∀ k : ℤ, multifluidGlobalFluxPlus1D j₀ θ uConst k = multifluidFlux1D U₀ := fun k ↦
    (discreteGlobalFluxPlus_eq_base j₀ multifluidFlux1D (Uminus := reconMinus θ uConst)
      (fun m ↦ by simp [uConst, hInt0]) (fun m ↦ by simp [uConst, hCell0]) k).trans
      (by simp [uConst])
  have hUb : ∀ k : ℤ, reconPlus θ uConst k = reconMinus θ uConst k := fun k ↦ by
    rw [reconPlus_const, reconMinus_const]
  have hSteady := fun j ↦ lcdPccuSemiDiscrete1D_eq_zero_of_steady dx heps hR
    (fun k ↦ multifluidSpeedMinus1D (reconMinus θ uConst k) (reconPlus θ uConst k))
    (fun k ↦ multifluidSpeedPlus1D (reconMinus θ uConst k) (reconPlus θ uConst k))
    (fun k ↦ multifluidLamMinus1D (reconMinus θ uConst k) (reconPlus θ uConst k))
    (fun k ↦ multifluidLamPlus1D (reconMinus θ uConst k) (reconPlus θ uConst k))
    hKm hKp hUb j
  have hrhs0 : multifluidLcdPccuSemiDiscrete1D dx j₀ θ eps0 uConst = 0 :=
    funext fun j ↦ (hSteady j).2
  exact ⟨fun j ↦ (hSteady j).1, fun j ↦ (hSteady j).2,
    (shuOsherRK3_eq_of_apply_eq_zero hrhs0 dt).2.1⟩

private lemma multifluidState1D_energy_decomp (ρ u₀ p₀ γ πInf : ℝ) :
    multifluidState1D ρ u₀ p₀ γ πInf 2 =
      p₀ * multifluidState1D ρ u₀ p₀ γ πInf 3 + multifluidState1D ρ u₀ p₀ γ πInf 4 +
        ρ * u₀ ^ 2 / 2 := by
  simp only [multifluidState1D_two, multifluidState1D_three, multifluidState1D_four,
    multifluidCapGamma_def, multifluidCapPi_def]; ring

private lemma multifluidRInv1D_row0_mulVec (γHat uHat pHat cHat : ℝ) (v : Fin 5 → ℝ) :
    (multifluidRInv1D γHat uHat pHat cHat *ᵥ v) 0 = (1 / (2 * cHat ^ 2)) *
      (((γHat - 1) * uHat ^ 2 / 2 + uHat * cHat) * v 0 + (-cHat - (γHat - 1) * uHat) * v 1 +
        (γHat - 1) * v 2 + (1 - γHat) * pHat * v 3 + (1 - γHat) * v 4) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  change (1 / (2 * cHat ^ 2)) * ((γHat - 1) * uHat ^ 2 / 2 + uHat * cHat) * v 0 +
    (1 / (2 * cHat ^ 2)) * (-cHat - (γHat - 1) * uHat) * v 1 +
    (1 / (2 * cHat ^ 2)) * (γHat - 1) * v 2 +
    (1 / (2 * cHat ^ 2)) * ((1 - γHat) * pHat) * v 3 +
    (1 / (2 * cHat ^ 2)) * (1 - γHat) * v 4 = _
  ring

private lemma multifluidRInv1D_row4_mulVec (γHat uHat pHat cHat : ℝ) (v : Fin 5 → ℝ) :
    (multifluidRInv1D γHat uHat pHat cHat *ᵥ v) 4 = (1 / (2 * cHat ^ 2)) *
      (((γHat - 1) * uHat ^ 2 / 2 - uHat * cHat) * v 0 + (cHat - (γHat - 1) * uHat) * v 1 +
        (γHat - 1) * v 2 + (1 - γHat) * pHat * v 3 + (1 - γHat) * v 4) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  change (1 / (2 * cHat ^ 2)) * ((γHat - 1) * uHat ^ 2 / 2 - uHat * cHat) * v 0 +
    (1 / (2 * cHat ^ 2)) * (cHat - (γHat - 1) * uHat) * v 1 +
    (1 / (2 * cHat ^ 2)) * (γHat - 1) * v 2 +
    (1 / (2 * cHat ^ 2)) * ((1 - γHat) * pHat) * v 3 +
    (1 / (2 * cHat ^ 2)) * (1 - γHat) * v 4 = _
  ring

/-- Exact vanishing of both left-going (`0`) and right-going (`4`) acoustic characteristic jump
components across any 1-D material contact interface sharing velocity $u_0$ and pressure $p_0$
(including resting bubbles $u_0 = 0$ and stiffened-gas interfaces $\pi_{\infty,L} \ne
\pi_{\infty,R}$). -/
theorem multifluidRInv1D_contactJump_acoustic_eq_zero
    (ρL ρR u₀ p₀ γL πL γR πR γHat cHat : ℝ) :
    let uL := multifluidState1D ρL u₀ p₀ γL πL
    let uR := multifluidState1D ρR u₀ p₀ γR πR
    (multifluidRInv1D γHat u₀ p₀ cHat *ᵥ (uR - uL)) 0 = 0 ∧
      (multifluidRInv1D γHat u₀ p₀ cHat *ᵥ (uR - uL)) 4 = 0 := by
  intro uL uR
  have hv0 : (uR - uL) 0 = ρR - ρL := by simp [uL, uR]
  have hv1 : (uR - uL) 1 = (ρR - ρL) * u₀ := by simp [uL, uR]; ring
  have hv2 : (uR - uL) 2 = p₀ * (uR - uL) 3 + (uR - uL) 4 + (ρR - ρL) * u₀ ^ 2 / 2 := by
    simp only [Pi.sub_apply]; dsimp only [uL, uR]
    rw [multifluidState1D_energy_decomp, multifluidState1D_energy_decomp]; ring
  exact ⟨by rw [multifluidRInv1D_row0_mulVec, hv0, hv1, hv2]; ring,
    by rw [multifluidRInv1D_row4_mulVec, hv0, hv1, hv2]; ring⟩

/-- At equal left and right eigenvalues $u_0$, the one-sided characteristic speed spread equals
$|u_0|$, and at least one of the two one-sided speeds vanishes. -/
theorem charSpeedPlus_sub_charSpeedMinus_self (u₀ : ℝ) :
    charSpeedPlus u₀ u₀ - charSpeedMinus u₀ u₀ = |u₀| ∧
      (charSpeedMinus u₀ u₀ = 0 ∨ charSpeedPlus u₀ u₀ = 0) := by
  rw [charSpeedPlus_def, charSpeedMinus_def, max_self, min_self]
  rcases le_or_gt 0 u₀ with hu | hu
  · rw [max_eq_left hu, min_eq_right hu, abs_of_nonneg hu, sub_zero]; exact ⟨rfl, Or.inl rfl⟩
  · rw [max_eq_right hu.le, min_eq_left hu.le, abs_of_neg hu, zero_sub]; exact ⟨rfl, Or.inr rfl⟩

/-- Zero moving-contact numerical dissipation theorem for the 1-D multifluid LCD-PCCU scheme:
across any admissible material contact jump (`uL`, `uR`) sharing velocity $u_0$ with
$|u_0| > \varepsilon_0$ and nonzero pressure $p_0$, the entire LCD numerical diffusion vector
$(R_{j+1/2} Q^{\mathrm{LCD}}_{j+1/2} R^{-1}_{j+1/2})(\bm{U}_R - \bm{U}_L)$ vanishes identically
both for arbitrary $(\hat\gamma, \hat c)$ and at `multifluidAvg1D uL uR`. -/
theorem multifluid_lcd_contact_dissipation_eq_zero
    {ρL ρR u₀ p₀ γL πL γR πR eps0 : ℝ}
    (hρL : 0 < ρL) (hρR : 0 < ρR) (hγL : 1 < γL) (hγR : 1 < γR)
    (hpL : 0 < p₀ + πL) (hpR : 0 < p₀ + πR) (hp0 : p₀ ≠ 0)
    (hu₀ : |u₀| > eps0) (aMinus aPlus γHat cHat : ℝ) :
    let uL := multifluidState1D ρL u₀ p₀ γL πL
    let uR := multifluidState1D ρR u₀ p₀ γR πR
    let lamM := multifluidLamMinus1D uL uR
    let lamP := multifluidLamPlus1D uL uR
    let avg := multifluidAvg1D uL uR
    multifluidR1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 *
        multifluidRInv1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 = 1 ∧
      (multifluidR1D γHat u₀ p₀ cHat * lcdDiagQ eps0 aMinus aPlus lamM lamP *
          multifluidRInv1D γHat u₀ p₀ cHat) *ᵥ (uR - uL) = 0 ∧
      (multifluidR1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 *
          lcdDiagQ eps0 aMinus aPlus lamM lamP *
          multifluidRInv1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2) *ᵥ (uR - uL) = 0 := by
  intro uL uR lamM lamP avg
  have hAdmL : IsAdmissibleMultifluid1D uL := isAdmissibleMultifluid1D_state1D hρL hγL hpL hp0
  have hAdmR : IsAdmissibleMultifluid1D uR := isAdmissibleMultifluid1D_state1D hρR hγR hpR hp0
  have hvelL : multifluidVel1D uL = u₀ := multifluidVel1D_state1D hρL.ne' u₀ p₀ γL πL
  have hvelR : multifluidVel1D uR = u₀ := multifluidVel1D_state1D hρR.ne' u₀ p₀ γR πR
  have hp_L : multifluidPressure1D uL = p₀ := multifluidPressure1D_state1D hγL.ne' ρL u₀ p₀ πL
  have hp_R : multifluidPressure1D uR = p₀ := multifluidPressure1D_state1D hγR.ne' ρR u₀ p₀ πR
  have hRinv : multifluidR1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 *
      multifluidRInv1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 = 1 :=
    (multifluidAvg1D_admissible_and_mul_inv hAdmL hAdmR).2.2
      (by rw [hp_L, hp_R]; exact fun h ↦ hp0 (by linarith))
  have hSp := charSpeedPlus_sub_charSpeedMinus_self u₀
  have hQ0 : lcdWeightQ eps0 aMinus aPlus (charSpeedMinus u₀ u₀) (charSpeedPlus u₀ u₀) = 0 :=
    lcdWeightQ_eq_zero_of_lamMinus_eq_zero_or_lamPlus_eq_zero (by rw [hSp.1]; exact hu₀) hSp.2
  have hLam_mid : ∀ i : Fin 5, (i = 1 ∨ i = 2 ∨ i = 3) →
      lamM i = charSpeedMinus u₀ u₀ ∧ lamP i = charSpeedPlus u₀ u₀ := by
    intro i hi; rcases hi with rfl | rfl | rfl <;>
      simp [lamM, lamP, multifluidLamMinus1D_def, multifluidLamPlus1D_def,
        multifluidStateEigvals1D_def, multifluidEigvals1D_def, hvelL, hvelR]
  have hMain : ∀ g c : ℝ,
      (multifluidR1D g u₀ p₀ c * lcdDiagQ eps0 aMinus aPlus lamM lamP *
          multifluidRInv1D g u₀ p₀ c) *ᵥ (uR - uL) = 0 := by
    intro g c
    obtain ⟨hac0, hac4⟩ := multifluidRInv1D_contactJump_acoustic_eq_zero
      ρL ρR u₀ p₀ γL πL γR πR g c
    have hmid0 : lcdDiagQ eps0 aMinus aPlus lamM lamP *ᵥ
        (multifluidRInv1D g u₀ p₀ c *ᵥ (uR - uL)) = 0 := by
      ext i; rw [lcdDiagQ_def, Matrix.mulVec_diagonal, Pi.zero_apply]
      fin_cases i
      · change lcdWeightQ eps0 aMinus aPlus (lamM 0) (lamP 0) *
          (multifluidRInv1D g u₀ p₀ c *ᵥ (uR - uL)) 0 = 0; rw [hac0, mul_zero]
      · obtain ⟨hm, hp⟩ := hLam_mid 1 (Or.inl rfl)
        change lcdWeightQ eps0 aMinus aPlus (lamM 1) (lamP 1) * _ = 0; rw [hm, hp, hQ0, zero_mul]
      · obtain ⟨hm, hp⟩ := hLam_mid 2 (Or.inr (Or.inl rfl))
        change lcdWeightQ eps0 aMinus aPlus (lamM 2) (lamP 2) * _ = 0; rw [hm, hp, hQ0, zero_mul]
      · obtain ⟨hm, hp⟩ := hLam_mid 3 (Or.inr (Or.inr rfl))
        change lcdWeightQ eps0 aMinus aPlus (lamM 3) (lamP 3) * _ = 0; rw [hm, hp, hQ0, zero_mul]
      · change lcdWeightQ eps0 aMinus aPlus (lamM 4) (lamP 4) *
          (multifluidRInv1D g u₀ p₀ c *ᵥ (uR - uL)) 4 = 0; rw [hac4, mul_zero]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmid0, Matrix.mulVec_zero]
  have huAvg : avg.2.1 = u₀ := by simp [avg, multifluidAvg1D_def, hvelL, hvelR]
  have hpAvg : avg.2.2.1 = p₀ := by simp [avg, multifluidAvg1D_def, hp_L, hp_R]
  exact ⟨hRinv, hMain γHat cHat, by rw [huAvg, hpAvg]; exact hMain avg.1 avg.2.2.2⟩

/-- Sharp contrast with the scalar-speed PCCU scheme: across any material contact interface with
$\rho_L \ne \rho_R$, whenever $a^- < 0 < a^+$ and $a^+ - a^- > \varepsilon_0$, the scalar PCCU
numerical diffusion vector $Q^{\mathrm{PCCU}}(\bm{U}_R - \bm{U}_L)$ has nonzero density component.
-/
theorem multifluid_pccu_contact_dissipation_ne_zero
    {ρL ρR : ℝ} (hρ : ρL ≠ ρR) {eps0 aMinus aPlus : ℝ}
    (ham : aMinus < 0) (hap : 0 < aPlus) (hgt : aPlus - aMinus > eps0)
    (u₀ p₀ γL πL γR πR : ℝ) :
    let uL := multifluidState1D ρL u₀ p₀ γL πL
    let uR := multifluidState1D ρR u₀ p₀ γR πR
    (pccuWeightQ eps0 aMinus aPlus • (uR - uL)) 0 ≠ 0 ∧
      pccuWeightQ eps0 aMinus aPlus • (uR - uL) ≠ 0 := by
  intro uL uR
  have hQneg : pccuWeightQ eps0 aMinus aPlus < 0 := by
    rw [pccuWeightQ_def, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hap ham) (by linarith)
  have h0ne : (pccuWeightQ eps0 aMinus aPlus • (uR - uL)) 0 ≠ 0 := by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, uL, uR, multifluidState1D_zero]
    exact mul_ne_zero hQneg.ne (sub_ne_zero.mpr hρ.symm)
  exact ⟨h0ne, fun hzero ↦ h0ne (congrFun hzero 0)⟩

/-- Concrete subsonic moving-contact witness (`ρL = 1`, `ρR = 2`, `u₀ = 1 / 2`, `p₀ = 1`,
`γL = 7 / 5`, `γR = 5 / 3`, `πL = πR = 0`, `eps0 = 10⁻¹⁸`) simultaneously satisfying all
hypotheses of `multifluid_lcd_contact_dissipation_eq_zero` and
`multifluid_pccu_contact_dissipation_ne_zero` at the interface speeds. -/
theorem exists_multifluid_subsonic_contact_lcd_zero_pccu_ne_zero :
    let uL := multifluidState1D 1 (1 / 2) 1 (7 / 5) 0
    let uR := multifluidState1D 2 (1 / 2) 1 (5 / 3) 0
    let eps0 : ℝ := (10 : ℝ)⁻¹ ^ 18
    let aM := multifluidSpeedMinus1D uL uR
    let aP := multifluidSpeedPlus1D uL uR
    let lamM := multifluidLamMinus1D uL uR
    let lamP := multifluidLamPlus1D uL uR
    let avg := multifluidAvg1D uL uR
    IsAdmissibleMultifluid1D uL ∧ IsAdmissibleMultifluid1D uR ∧
      aM < 0 ∧ 0 < aP ∧ aP - aM > eps0 ∧
      (multifluidR1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2 *
          lcdDiagQ eps0 aM aP lamM lamP *
          multifluidRInv1D avg.1 avg.2.1 avg.2.2.1 avg.2.2.2) *ᵥ (uR - uL) = 0 ∧
      pccuWeightQ eps0 aM aP • (uR - uL) ≠ 0 := by
  intro uL uR eps0 aM aP lamM lamP avg
  have hAdmL : IsAdmissibleMultifluid1D uL :=
    isAdmissibleMultifluid1D_state1D zero_lt_one (by norm_num) (by norm_num) one_ne_zero
  have hAdmR : IsAdmissibleMultifluid1D uR :=
    isAdmissibleMultifluid1D_state1D zero_lt_two (by norm_num) (by norm_num) one_ne_zero
  have hcL_gt : (1 : ℝ) < multifluidSoundSpeed1D uL := by
    have hs := multifluidSoundSpeed1D_state1D (by norm_num : (7 / 5 : ℝ) ≠ 0)
      (by norm_num : (7 / 5 : ℝ) ≠ 1) 1 (1 / 2) 1 0
    change 1 < multifluidSoundSpeed1D (multifluidState1D 1 (1 / 2) 1 (7 / 5) 0)
    rw [hs]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hvelL : multifluidVel1D uL = 1 / 2 :=
    multifluidVel1D_state1D one_ne_zero (1 / 2) 1 (7 / 5) 0
  have haM : aM < 0 := lt_of_le_of_lt
    (by simp only [aM, multifluidSpeedMinus1D_def, multifluidLamMinus1D_def, charSpeedMinus_def]
        exact (min_le_left _ _).trans (min_le_left _ _))
    (by change multifluidVel1D uL - multifluidSoundSpeed1D uL < 0; linarith)
  have heig4 : (1 : ℝ) < multifluidStateEigvals1D uL 4 := by
    change (1 : ℝ) < multifluidVel1D uL + multifluidSoundSpeed1D uL; linarith
  have hge4 : multifluidStateEigvals1D uL 4 ≤ aP := by
    simp only [aP, multifluidSpeedPlus1D_def, multifluidLamPlus1D_def, charSpeedPlus_def]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have haP : 0 < aP := by linarith
  have hgt : aP - aM > eps0 := by have : eps0 < 1 := by simp only [eps0]; norm_num
                                  linarith
  refine ⟨hAdmL, hAdmR, haM, haP, hgt,
    (multifluid_lcd_contact_dissipation_eq_zero zero_lt_one zero_lt_two (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero
      (by simp only [eps0]; norm_num) aM aP 0 0).2.2,
    (multifluid_pccu_contact_dissipation_ne_zero (by norm_num) haM haP hgt
      (1 / 2) 1 (7 / 5) 0 (5 / 3) 0).2⟩

end MultifluidSchemeAndContactSharpness

/-! ### 3. Ideal-Gas Resting-Bubble MUSCL Preservation, Schlieren Shading & Examples 1–5 -/

section MultifluidReconstructionAndBenchmarks

/-- Positive homogeneity of `genMusclRightMinus` under scaling by $c \ge 0$. -/
theorem genMusclRightMinus_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ uL uC uR : ℝ) :
    NumericalAnalysis.FiniteVolume.genMusclRightMinus θ (c * uL) (c * uC) (c * uR) =
      c * NumericalAnalysis.FiniteVolume.genMusclRightMinus θ uL uC uR := by
  rw [NumericalAnalysis.FiniteVolume.genMusclRightMinus_def,
    NumericalAnalysis.FiniteVolume.genMusclRightMinus_def]
  rw [show θ * (c * uC - c * uL) = c * (θ * (uC - uL)) by ring,
    show (c * uR - c * uL) / 2 = c * ((uR - uL) / 2) by ring,
    show θ * (c * uR - c * uC) = c * (θ * (uR - uC)) by ring,
    NumericalAnalysis.FiniteVolume.minmod3_mul_of_nonneg hc]; ring

/-- Positive homogeneity of `genMusclLeftPlus` under scaling by $c \ge 0$. -/
theorem genMusclLeftPlus_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (θ uL uC uR : ℝ) :
    NumericalAnalysis.FiniteVolume.genMusclLeftPlus θ (c * uL) (c * uC) (c * uR) =
      c * NumericalAnalysis.FiniteVolume.genMusclLeftPlus θ uL uC uR := by
  rw [NumericalAnalysis.FiniteVolume.genMusclLeftPlus_def,
    NumericalAnalysis.FiniteVolume.genMusclLeftPlus_def]
  rw [show θ * (c * uC - c * uL) = c * (θ * (uC - uL)) by ring,
    show (c * uR - c * uL) / 2 = c * ((uR - uL) / 2) by ring,
    show θ * (c * uR - c * uC) = c * (θ * (uR - uC)) by ring,
    NumericalAnalysis.FiniteVolume.minmod3_mul_of_nonneg hc]; ring

/-- Componentwise MUSCL reconstruction of conservative variables on any 1-D ideal-gas
($\pi_\infty = 0$, $\Pi = 0$) resting profile ($(\rho u)_j = 0$) with uniform positive pressure
$p_0 > 0$ ($E_j = p_0 \Gamma_j$, $\rho_j > 0$, $\Gamma_j > 0$) and $0 \le \theta \le 2$ preserves
`IsAdmissibleMultifluid1D`, zero velocity, exact pressure $p_0$, and identical physical flux
$(0, p_0, 0, 0, 0)^\top$ on both sides of every cell interface. -/
theorem recon_idealGas_resting_admissible_and_pressure
    {Ubar : ℤ → Fin 5 → ℝ} {p₀ θ : ℝ} (hp₀ : 0 < p₀) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (hρ : ∀ k : ℤ, 0 < Ubar k 0) (hmom : ∀ k : ℤ, Ubar k 1 = 0)
    (hE : ∀ k : ℤ, Ubar k 2 = p₀ * Ubar k 3) (hΓ : ∀ k : ℤ, 0 < Ubar k 3)
    (hPi : ∀ k : ℤ, Ubar k 4 = 0) (j : ℤ) :
    let uM := reconMinus θ Ubar j
    let uP := reconPlus θ Ubar j
    IsAdmissibleMultifluid1D uM ∧ IsAdmissibleMultifluid1D uP ∧
      multifluidVel1D uM = 0 ∧ multifluidVel1D uP = 0 ∧
      multifluidPressure1D uM = p₀ ∧ multifluidPressure1D uP = p₀ ∧
      multifluidFlux1D uM = ![0, p₀, 0, 0, 0] ∧
      multifluidFlux1D uP = ![0, p₀, 0, 0, 0] := by
  intro uM uP
  have hρM : 0 < uM 0 := lt_of_lt_of_le (lt_min (hρ j) (hρ (j + 1)))
    (reconMinus_apply_mem_Icc hθ0 hθ2 Ubar j 0).1
  have hρP : 0 < uP 0 := lt_of_lt_of_le (lt_min (hρ j) (hρ (j + 1)))
    (reconPlus_apply_mem_Icc hθ0 hθ2 Ubar j 0).1
  have hΓM : 0 < uM 3 := lt_of_lt_of_le (lt_min (hΓ j) (hΓ (j + 1)))
    (reconMinus_apply_mem_Icc hθ0 hθ2 Ubar j 3).1
  have hΓP : 0 < uP 3 := lt_of_lt_of_le (lt_min (hΓ j) (hΓ (j + 1)))
    (reconPlus_apply_mem_Icc hθ0 hθ2 Ubar j 3).1
  have hM1 : uM 1 = 0 := by simp [uM, hmom (j - 1), hmom j, hmom (j + 1),
    NumericalAnalysis.FiniteVolume.genMusclRightMinus_const]
  have hP1 : uP 1 = 0 := by simp [uP, hmom j, hmom (j + 1), hmom (j + 2),
    NumericalAnalysis.FiniteVolume.genMusclLeftPlus_const]
  have hM4 : uM 4 = 0 := by simp [uM, hPi (j - 1), hPi j, hPi (j + 1),
    NumericalAnalysis.FiniteVolume.genMusclRightMinus_const]
  have hP4 : uP 4 = 0 := by simp [uP, hPi j, hPi (j + 1), hPi (j + 2),
    NumericalAnalysis.FiniteVolume.genMusclLeftPlus_const]
  have hM2 : uM 2 = p₀ * uM 3 := by
    simp only [uM, reconMinus_apply, hE (j - 1), hE j, hE (j + 1)]
    exact genMusclRightMinus_mul_of_nonneg hp₀.le θ (Ubar (j - 1) 3) (Ubar j 3) (Ubar (j + 1) 3)
  have hP2 : uP 2 = p₀ * uP 3 := by
    simp only [uP, reconPlus_apply, hE j, hE (j + 1), hE (j + 2)]
    exact genMusclLeftPlus_mul_of_nonneg hp₀.le θ (Ubar j 3) (Ubar (j + 1) 3) (Ubar (j + 2) 3)
  have hpM : multifluidPressure1D uM = p₀ := by
    rw [multifluidPressure1D_def, hM2, hM1, hM4]; have := hΓM.ne'; field_simp [this]; ring
  have hpP : multifluidPressure1D uP = p₀ := by
    rw [multifluidPressure1D_def, hP2, hP1, hP4]; have := hΓP.ne'; field_simp [this]; ring
  refine ⟨?_, ?_, by rw [multifluidVel1D_def, hM1, zero_div],
    by rw [multifluidVel1D_def, hP1, zero_div], hpM, hpP,
    by ext i; fin_cases i <;> simp [multifluidFlux1D_def, hM1, hpM],
    by ext i; fin_cases i <;> simp [multifluidFlux1D_def, hP1, hpP]⟩
  · rw [isAdmissibleMultifluid1D_iff, hpM, hM4, multifluidPiInfOf_zero, add_zero]
    exact ⟨hρM, hΓM, hp₀, hp₀.ne'⟩
  · rw [isAdmissibleMultifluid1D_iff, hpP, hP4, multifluidPiInfOf_zero, add_zero]
    exact ⟨hρP, hΓP, hp₀, hp₀.ne'⟩

/-- Exponential Schlieren shading function $\exp(-80\,|\nabla \rho| / \max(|\nabla \rho|))$. -/
noncomputable def schlierenShading (gradMag maxGrad : ℝ) : ℝ :=
  Real.exp (-80 * gradMag / maxGrad)

theorem schlierenShading_def (gradMag maxGrad : ℝ) :
    schlierenShading gradMag maxGrad = Real.exp (-80 * gradMag / maxGrad) := rfl
@[simp, grind =] theorem schlierenShading_zero (maxGrad : ℝ) : schlierenShading 0 maxGrad = 1 := by
  simp [schlierenShading_def]
@[simp] theorem schlierenShading_self {maxGrad : ℝ} (h : maxGrad ≠ 0) :
    schlierenShading maxGrad maxGrad = Real.exp (-80) := by
  rw [schlierenShading_def, mul_div_cancel_right₀ (-80) h]
theorem schlierenShading_pos (gradMag maxGrad : ℝ) : 0 < schlierenShading gradMag maxGrad :=
  Real.exp_pos _

/-- Strict antitone decrease of `schlierenShading` in `gradMag` whenever `0 < maxGrad`. -/
theorem strictAnti_schlierenShading {maxGrad : ℝ} (hmax : 0 < maxGrad) :
    StrictAnti (fun gradMag ↦ schlierenShading gradMag maxGrad) := by
  intro a b hab; dsimp only; rw [schlierenShading_def, schlierenShading_def, Real.exp_lt_exp]
  exact (div_lt_div_iff_of_pos_right hmax).mpr (by linarith)

/-- For $0 \le |\nabla \rho| \le \max(|\nabla \rho|)$ with $\max(|\nabla \rho|) > 0$,
`schlierenShading` lies in $[e^{-80}, 1]$. -/
theorem schlierenShading_mem_Icc {gradMag maxGrad : ℝ} (h0 : 0 ≤ gradMag)
    (hle : gradMag ≤ maxGrad) (hmax : 0 < maxGrad) :
    schlierenShading gradMag maxGrad ∈ Set.Icc (Real.exp (-80)) 1 :=
  ⟨by rw [← schlierenShading_self hmax.ne']; exact (strictAnti_schlierenShading hmax).antitone hle,
    by rw [← schlierenShading_zero maxGrad]; exact (strictAnti_schlierenShading hmax).antitone h0⟩

/-- Initial conservative state for the 1-D ideal-gas shock-bubble interaction benchmark. -/
noncomputable def multifluidExample1Init (x : ℝ) : Fin 5 → ℝ :=
  if |x| < 0.25 then multifluidState1D 13.1538 0 1 (5 / 3) 0
  else if x > 0.75 then multifluidState1D 1.3333 (-0.3535) 1.5 1.4 0
  else multifluidState1D 1 0 1 1.4 0

/-- Initial conservative state for the 1-D stiffened-gas water-air shock-bubble benchmark. -/
noncomputable def multifluidExample2Init (x : ℝ) : Fin 5 → ℝ :=
  if |x - 6| < 3 then multifluidState1D 0.05 0 1 1.4 0
  else if x > 11.4 then multifluidState1D 1.325 (-68.525) 19153 4.4 6000
  else multifluidState1D 1 0 1 4.4 6000

/-- Region-parametrized initial conservative state for the 2-D shock-helium bubble benchmark. -/
noncomputable def multifluidExample3InitOf (inA inC : ℝ → ℝ → Bool) (x y : ℝ) : Fin 6 → ℝ :=
  if inA x y then multifluidState2D (4 / 29) 0 0 1 (5 / 3) 0
  else if inC x y then multifluidState2D (4 / 3) (-0.3535) 0 1.5 1.4 0
  else multifluidState2D 1 0 0 1 1.4 0

/-- Concrete initial conservative state for the 2-D shock-helium bubble benchmark. -/
noncomputable def multifluidExample3Init (x y : ℝ) : Fin 6 → ℝ :=
  if x ^ 2 + y ^ 2 < 0.25 ^ 2 then multifluidState2D (4 / 29) 0 0 1 (5 / 3) 0
  else if x > 0.75 then multifluidState2D (4 / 3) (-0.3535) 0 1.5 1.4 0
  else multifluidState2D 1 0 0 1 1.4 0

/-- Region-parametrized initial conservative state for the 2-D shock-R22 bubble benchmark. -/
noncomputable def multifluidExample4InitOf (inA inC : ℝ → ℝ → Bool) (x y : ℝ) : Fin 6 → ℝ :=
  if inA x y then multifluidState2D 3.1538 0 0 1 1.249 0
  else if inC x y then multifluidState2D (4 / 3) (-0.3535) 0 1.5 1.4 0
  else multifluidState2D 1 0 0 1 1.4 0

/-- Concrete initial conservative state for the 2-D shock-R22 bubble benchmark. -/
noncomputable def multifluidExample4Init (x y : ℝ) : Fin 6 → ℝ :=
  if x ^ 2 + y ^ 2 < 0.25 ^ 2 then multifluidState2D 3.1538 0 0 1 1.249 0
  else if x > 0.75 then multifluidState2D (4 / 3) (-0.3535) 0 1.5 1.4 0
  else multifluidState2D 1 0 0 1 1.4 0

/-- Initial conservative state for the 2-D underwater cylindrical explosion benchmark. -/
noncomputable def multifluidExample5Init (x y : ℝ) : Fin 6 → ℝ :=
  if (x - 5) ^ 2 + (y - 2) ^ 2 < 1 then multifluidState2D 1.27 0 0 8290 2 0
  else if y > 4 then multifluidState2D 0.02 0 0 1 1.4 0
  else multifluidState2D 1 0 0 1 7.15 3309

theorem multifluidExample1Init_def (x : ℝ) : multifluidExample1Init x =
    if |x| < 0.25 then multifluidState1D 13.1538 0 1 (5 / 3) 0
    else if x > 0.75 then multifluidState1D 1.3333 (-0.3535) 1.5 1.4 0
    else multifluidState1D 1 0 1 1.4 0 := rfl
theorem multifluidExample2Init_def (x : ℝ) : multifluidExample2Init x =
    if |x - 6| < 3 then multifluidState1D 0.05 0 1 1.4 0
    else if x > 11.4 then multifluidState1D 1.325 (-68.525) 19153 4.4 6000
    else multifluidState1D 1 0 1 4.4 6000 := rfl
theorem multifluidExample3Init_def (x y : ℝ) : multifluidExample3Init x y =
    if x ^ 2 + y ^ 2 < 0.25 ^ 2 then multifluidState2D (4 / 29) 0 0 1 (5 / 3) 0
    else if x > 0.75 then multifluidState2D (4 / 3) (-0.3535) 0 1.5 1.4 0
    else multifluidState2D 1 0 0 1 1.4 0 := rfl
theorem multifluidExample4Init_def (x y : ℝ) : multifluidExample4Init x y =
    if x ^ 2 + y ^ 2 < 0.25 ^ 2 then multifluidState2D 3.1538 0 0 1 1.249 0
    else if x > 0.75 then multifluidState2D (4 / 3) (-0.3535) 0 1.5 1.4 0
    else multifluidState2D 1 0 0 1 1.4 0 := rfl
theorem multifluidExample5Init_def (x y : ℝ) : multifluidExample5Init x y =
    if (x - 5) ^ 2 + (y - 2) ^ 2 < 1 then multifluidState2D 1.27 0 0 8290 2 0
    else if y > 4 then multifluidState2D 0.02 0 0 1 1.4 0
    else multifluidState2D 1 0 0 1 7.15 3309 := rfl

/-- Global physical admissibility of `multifluidExample1Init` across all $x \in \mathbb{R}$. -/
theorem isAdmissibleMultifluid1D_multifluidExample1Init (x : ℝ) :
    IsAdmissibleMultifluid1D (multifluidExample1Init x) := by
  rw [multifluidExample1Init_def]; split_ifs <;>
    exact isAdmissibleMultifluid1D_state1D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Global physical admissibility of `multifluidExample2Init` across all $x \in \mathbb{R}$. -/
theorem isAdmissibleMultifluid1D_multifluidExample2Init (x : ℝ) :
    IsAdmissibleMultifluid1D (multifluidExample2Init x) := by
  rw [multifluidExample2Init_def]; split_ifs <;>
    exact isAdmissibleMultifluid1D_state1D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Global physical admissibility of `multifluidExample3InitOf` for arbitrary region indicators. -/
theorem isAdmissibleMultifluid2D_multifluidExample3InitOf (inA inC : ℝ → ℝ → Bool) (x y : ℝ) :
    IsAdmissibleMultifluid2D (multifluidExample3InitOf inA inC x y) := by
  dsimp only [multifluidExample3InitOf]; split_ifs <;>
    exact isAdmissibleMultifluid2D_state2D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Global physical admissibility of `multifluidExample3Init` across all $(x, y) \in \mathbb{R}^2$.
-/
theorem isAdmissibleMultifluid2D_multifluidExample3Init (x y : ℝ) :
    IsAdmissibleMultifluid2D (multifluidExample3Init x y) := by
  rw [multifluidExample3Init_def]; split_ifs <;>
    exact isAdmissibleMultifluid2D_state2D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Global physical admissibility of `multifluidExample4InitOf` for arbitrary region indicators. -/
theorem isAdmissibleMultifluid2D_multifluidExample4InitOf (inA inC : ℝ → ℝ → Bool) (x y : ℝ) :
    IsAdmissibleMultifluid2D (multifluidExample4InitOf inA inC x y) := by
  dsimp only [multifluidExample4InitOf]; split_ifs <;>
    exact isAdmissibleMultifluid2D_state2D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Global physical admissibility of `multifluidExample4Init` across all $(x, y) \in \mathbb{R}^2$.
-/
theorem isAdmissibleMultifluid2D_multifluidExample4Init (x y : ℝ) :
    IsAdmissibleMultifluid2D (multifluidExample4Init x y) := by
  rw [multifluidExample4Init_def]; split_ifs <;>
    exact isAdmissibleMultifluid2D_state2D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Global physical admissibility of `multifluidExample5Init` across all $(x, y) \in \mathbb{R}^2$.
-/
theorem isAdmissibleMultifluid2D_multifluidExample5Init (x y : ℝ) :
    IsAdmissibleMultifluid2D (multifluidExample5Init x y) := by
  rw [multifluidExample5Init_def]; split_ifs <;>
    exact isAdmissibleMultifluid2D_state2D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MultifluidReconstructionAndBenchmarks

end Papers.arxiv_2405_01929
