module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Lozano, I. Ledoino, B. J. Plohr, D.
   Marchesin, "Structure of undercompressive shock waves in three-phase flow in porous media",
   arXiv:2412.04439, https://arxiv.org/abs/2412.04439. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04439.Algorithms
public import Papers.arxiv_2412_04439.IdentitySurfaceBoundaries

/-!
# Section 7.4 Simulation Parameters and Source-Errata Counterexamples

Verifies the numerical Riemann-problem parameters of Section 7.4 (`main.tex` lines 1302–1355),
witnesses joint non-vacuity of Algorithm 2 (`boundaryBisect_undercompressiveDomain`) inside
`satTriangleInterior`, and provides compiling genuine-carrier counterexamples and sharp repairs
for the five mathematical discrepancies in `arXiv:2412.04439`
(`main.tex`):

1. **Section 7.4 simulation parameters**: `(μ_w, μ_o, μ_g) = (1, 2, 3/4)` places the umbilic point
   in `regionIIO` with `1 < ν_G ≤ 8` and `(ν_G^-)^2 / ν_G ≤ 8`, while both `L` and `R` lie in
   `satTriangleInterior` with strictly positive `det B(U)`, symmetrizability `P' B`, and distinct
   characteristic speeds.
2. **Algorithm 2 non-vacuity**: `(μ_w, μ_o, μ_g) = (1, 2, 3/4)` along `[G, D]` yields an interior
   undercompressive left state `U_L^- ∈ satTriangleInterior ∩ undercompressiveDomain` and the
   umbilic interior right state `U_L^+ = umbilicPoint 1 2 (3/4) ∉ undercompressiveDomain`.
3. **Line 375 (`B(U)` non-symmetry)**: `capillaryB 1 1 1 1 1 (1/4, 1/2)` fails `IsHermitian` even
   though `(1/4, 1/2) ∈ int(Ω)`, whereas `P'(U) B(U)` is symmetric positive definite with positive
   determinant and positive real eigenvalues.
4. **Line 435 (`'S_u` characteristic speed)**: every `IsLeftCharUShock` satisfies `σ = λ_f(U⁻) ≠
   λ_s(U⁻)`, realized concretely along `[G, D]` at `(μ_w, μ_o, μ_g) = (2, 2, 1)`.
5. **Line 565 (`\eqref{RankHugParameter}` sign error)**: along `[G, D]` at `(1, 1, 1)` with
   `(s_M, s_N) = (1/4, 3/4)`, `SatisfiesRankineHugoniot` holds at `σ = invShockSpeed 2 (1/4) (3/4)`,
   whereas `-\sigma(s_N - s_M) - f(s_N, ν) - f(s_M, ν) ≠ 0`.
6. **Line 705 (`cor:NuUmbilic` item 4)**: at `(1, 2, 1)`, `umbilicPoint 1 2 1` lies on the closed
   triangle `omegaUmbilic` with `ν_O = 1` (not strictly `> 1`).
7. **Line 1113 (`lem:transnu3bondariesmayor8` item 3)**: at `(5, 5, 1)` (`ν_G = 10 > 8`),
   `(umbilicPoint 5 5 1, 2) ∉ closure (invGUBPlus 5 5 1 .gas)`, whereas the true upper endpoint
   `(invOpposite 5 5 1 .gas, 2)` belongs to `closure (invGUBPlus 5 5 1 .gas)`.

## Main declarations

* `simulationLeftState`, `simulationRightState`, `simulationParams_umbilic_and_capillaryB`,
  `boundaryBisect_undercompressiveDomain_inhabited_witness`.
* `erratum_L375_capillaryB_not_symmetric`, `isLeftCharUShock_speed_ne_slowSpeed`,
  `erratum_L435_leftCharUShock_witness`, `erratum_L565_reducedRankHugParameter_sign`,
  `erratum_L705_omegaUmbilic_boundary_witness`, `erratum_L1113_gubPlus_upper_endpoint`.

## Source correspondence

* `main.tex` Section 7.4 (lines 1302–1355) and lines 375, 435,
  565, 705, 1113.

## Formalization Notes

Documents and witnesses the five mathematical discrepancies listed above.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2412_04439

/-! ### 1. Section 7.4 Simulation Parameters and States -/

section SimulationExample

/-- Left Riemann initial state `L = (0.475708, 0.02608)^T` of Section 7.4 (`main.tex` line 1315).
-/
def simulationLeftState : Fin 2 → ℝ := ![475708 / 1000000, 2608 / 100000]

/-- Right Riemann initial state `R = (0.235578, 0.670876)^T` of Section 7.4 (`main.tex` line
1315). -/
def simulationRightState : Fin 2 → ℝ := ![235578 / 1000000, 670876 / 1000000]

lemma simulationLeftState_def :
    simulationLeftState = ![475708 / 1000000, 2608 / 100000] := (rfl)

lemma simulationRightState_def :
    simulationRightState = ![235578 / 1000000, 670876 / 1000000] := (rfl)

@[simp] lemma simulationLeftState_zero : simulationLeftState 0 = 475708 / 1000000 := (rfl)
@[simp] lemma simulationLeftState_one : simulationLeftState 1 = 2608 / 100000 := (rfl)
@[simp] lemma simulationRightState_zero : simulationRightState 0 = 235578 / 1000000 := (rfl)
@[simp] lemma simulationRightState_one : simulationRightState 1 = 670876 / 1000000 := (rfl)

/-- Verification of the Section 7.4 physical parameters (`μ_w = 1, μ_o = 2, μ_g = 3/4, c_{ow} =
c_{og} = 1`) and initial states `L`, `R`: umbilic classification `II_O`, viscosity ratios
`1 < ν_G ≤ 8` and `(ν_G^-)^2 / ν_G ≤ 8`, interiority `L, R ∈ int(Ω)`, strict hyperbolicity at `L`
and `R`, positive determinant of `B`, and `P'`-symmetrized positive-definiteness of `P' B`. -/
theorem simulationParams_umbilic_and_capillaryB :
    umbilicPoint 1 2 (3 / 4) ∈ regionIIO ∧
      viscRatio 1 2 (3 / 4) .oil = 7 / 8 ∧
      viscRatio 1 2 (3 / 4) .gas = 4 ∧
      viscRatio 1 2 (3 / 4) .water = 11 / 4 ∧
      (viscRatioMinus 1 2 (3 / 4) .gas) ^ 2 / viscRatio 1 2 (3 / 4) .gas = 4 / 9 ∧
      simulationLeftState ∈ satTriangleInterior ∧
      simulationRightState ∈ satTriangleInterior ∧
      0 < (capillaryB 1 2 (3 / 4) 1 1 simulationLeftState).det ∧
      0 < (capillaryB 1 2 (3 / 4) 1 1 simulationRightState).det ∧
      (capillaryP' 1 1 simulationLeftState *
        capillaryB 1 2 (3 / 4) 1 1 simulationLeftState).PosDef ∧
      (capillaryP' 1 1 simulationRightState *
        capillaryB 1 2 (3 / 4) 1 1 simulationRightState).PosDef ∧
      slowSpeed 1 2 (3 / 4) simulationLeftState < fastSpeed 1 2 (3 / 4) simulationLeftState ∧
      slowSpeed 1 2 (3 / 4) simulationRightState < fastSpeed 1 2 (3 / 4) simulationRightState := by
  have hL : simulationLeftState ∈ satTriangleInterior := by
    rw [mem_satTriangleInterior_iff]
    norm_num [simulationLeftState_zero, simulationLeftState_one]
  have hR : simulationRightState ∈ satTriangleInterior := by
    rw [mem_satTriangleInterior_iff]
    norm_num [simulationRightState_zero, simulationRightState_one]
  have humIIO : umbilicPoint 1 2 (3 / 4) ∈ regionIIO := by
    rw [mem_regionIIO_iff]
    refine ⟨satTriangleInterior_subset
      (umbilicPoint_mem_satTriangleInterior (by norm_num) (by norm_num) (by norm_num)), ?_⟩
    rw [umbilicPoint_one]
    norm_num
  have hL_ne : simulationLeftState ≠ umbilicPoint 1 2 (3 / 4) := by
    intro h
    have h0 := congrFun h 0
    rw [simulationLeftState_zero, umbilicPoint_zero] at h0
    norm_num at h0
  have hR_ne : simulationRightState ≠ umbilicPoint 1 2 (3 / 4) := by
    intro h
    have h0 := congrFun h 0
    rw [simulationRightState_zero, umbilicPoint_zero] at h0
    norm_num at h0
  refine ⟨humIIO, ?_, ?_, ?_, ?_, hL, hR,
    capillaryB_det_pos_of_mem_satTriangleInterior (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hL,
    capillaryB_det_pos_of_mem_satTriangleInterior (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR,
    capillaryB_symmetrized_posDef_of_mem_satTriangleInterior (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hL,
    capillaryB_symmetrized_posDef_of_mem_satTriangleInterior (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hR,
    slowSpeed_lt_fastSpeed_of_mem_satTriangleInterior (by norm_num) (by norm_num) (by norm_num)
      hL hL_ne,
    slowSpeed_lt_fastSpeed_of_mem_satTriangleInterior (by norm_num) (by norm_num) (by norm_num)
      hR hR_ne⟩
  · rw [viscRatio_apply, effVisc_oil, gammaVisc_oil]; norm_num
  · rw [viscRatio_apply, effVisc_gas, gammaVisc_gas]; norm_num
  · rw [viscRatio_apply, effVisc_water, gammaVisc_water]; norm_num
  · rw [viscRatioMinus_apply, effViscMinus_gas, gammaVisc_gas, viscRatio_apply, effVisc_gas]
    norm_num

/-- Non-vacuity witness for `boundaryBisect_undercompressiveDomain` (`Alg:2`) with both segment
endpoints strictly inside `satTriangleInterior`: along `[G, D]` at the Section 7.4 parameters
`(μ_w, μ_o, μ_g) = (1, 2, 3/4)` (`ν_G = 4`) with `B = I`, the midpoint state `U_L⁻` between
`s_FB(4, 1)` and `s_S(4, 1)` belongs to `satTriangleInterior ∩ undercompressiveDomain`, while
`U_L⁺ = umbilicPoint 1 2 (3/4)` belongs to `satTriangleInterior` and lies outside
`undercompressiveDomain 1 2 (3/4) B` for every `B`, so every hypothesis of
`boundaryBisect_undercompressiveDomain` holds jointly inside `int(Ω)`. -/
theorem boundaryBisect_undercompressiveDomain_inhabited_witness {δ : ℝ} (hδ : 0 < δ) :
    let UminusL := invState 1 2 (3 / 4) .gas ((sFBState 4 1 + sSState 4 1) / 2)
    let UplusL := umbilicPoint 1 2 (3 / 4)
    let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let hasSS := fun U ↦ U ∈ undercompressiveDomain 1 2 (3 / 4) B
    UminusL ∈ satTriangleInterior ∧
      UplusL ∈ satTriangleInterior ∧
      UminusL ∈ undercompressiveDomain 1 2 (3 / 4) B ∧
      UplusL ∉ undercompressiveDomain 1 2 (3 / 4) B ∧
      (∀ k : ℕ,
        boundaryBisectLeftState hasSS UminusL UplusL k ∈ undercompressiveDomain 1 2 (3 / 4) B ∧
        boundaryBisectRightState hasSS UminusL UplusL k ∉
          undercompressiveDomain 1 2 (3 / 4) B) ∧
      (∃ tStar ∈ Set.Icc (0 : ℝ) 1,
        boundarySegmentState UminusL UplusL tStar ∈
          frontier (undercompressiveDomain 1 2 (3 / 4) B)) ∧
      (∃ k : ℕ,
        ‖boundaryBisectRightState hasSS UminusL UplusL k -
            boundaryBisectLeftState hasSS UminusL UplusL k‖ ≤ δ) := by
  intro UminusL UplusL B hasSS
  have hμw : (0 : ℝ) < 1 := one_pos
  have hμo : (0 : ℝ) < 2 := two_pos
  have hμg : (0 : ℝ) < 3 / 4 := by norm_num
  have hν : viscRatio 1 2 (3 / 4) .gas = 4 := by
    rw [viscRatio_apply, effVisc_gas, gammaVisc_gas]; norm_num
  have hsU : sUmbilic 4 < 1 := (sUmbilic_mem_Ioo (by norm_num : (0 : ℝ) < 4)).2
  have hsFB_pos : 0 < sFBState 4 1 := sFBState_pos (by norm_num) zero_le_one
  have hsFB_lt_S : sFBState 4 1 < sSState 4 1 :=
    sFBState_lt_sSState (by norm_num) hsU (by norm_num)
  have hsS_lt_U : sSState 4 1 < sUmbilic 4 :=
    sSState_lt_sUmbilic (by norm_num) hsU (by norm_num)
  set sL := (sFBState 4 1 + sSState 4 1) / 2 with hsL_eq
  have hsL_pos : 0 < sL := by linarith [hsL_eq]
  have hsL_lt_U : sL < sUmbilic 4 := by linarith [hsL_eq]
  have hsL_lt_S : sL < sSState 4 1 := by linarith [hsL_eq]
  have hsFB_lt_L : sFBState 4 1 < sL := by linarith [hsL_eq]
  have hsL_lt_1 : sL < 1 := hsL_lt_U.trans hsU
  have hUm_int : UminusL ∈ satTriangleInterior :=
    invState_mem_satTriangleInterior hμw hμo hμg .gas ⟨hsL_pos, hsL_lt_1⟩
  have hUp_int : UplusL ∈ satTriangleInterior :=
    umbilicPoint_mem_satTriangleInterior hμw hμo hμg
  have hQ : 0 < polyQ 4 1 := by rw [polyQ_apply]; norm_num
  have hA : 0 < polyA 4 1 sL := polyA_pos_of_polyQ_pos (by norm_num) one_pos hQ sL
  have hB : polyB 4 1 sL < 0 :=
    (polyB_neg_iff (by norm_num) (by norm_num) hsL_lt_1.le).mpr hsFB_lt_L
  have hadm : IsAdmissibleUndercompressiveShock 1 2 (3 / 4) B
      (invShockSpeed 4 sL 1) UminusL (invState 1 2 (3 / 4) .gas 1) := by
    have h := invState_admissible_of_signs hμw hμo hμg .gas hsL_pos.le
      (by rwa [hν]) (by rwa [hν]) le_rfl (by rwa [hν]) (by rwa [hν]) (by rwa [hν])
    rwa [hν] at h
  have hL : UminusL ∈ undercompressiveDomain 1 2 (3 / 4) B := by
    rw [mem_undercompressiveDomain_iff]
    exact ⟨(UminusL, invState 1 2 (3 / 4) .gas 1, invShockSpeed 4 sL 1),
      mem_undercompressiveSurface_iff.mpr hadm, rfl⟩
  have hR : UplusL ∉ undercompressiveDomain 1 2 (3 / 4) B := by
    rw [mem_undercompressiveDomain_iff]
    rintro ⟨p, hpT, hp1⟩
    rw [mem_undercompressiveSurface_iff, isAdmissibleUndercompressiveShock_iff,
      isCrossingDiscontinuity_iff] at hpT
    have hlt : slowSpeed 1 2 (3 / 4) UplusL < fastSpeed 1 2 (3 / 4) UplusL := by
      rw [← hp1]
      exact hpT.2.2.1.2.2.1.trans hpT.2.2.1.2.2.2.1
    have hs : slowSpeed 1 2 (3 / 4) UplusL = 2 :=
      slowSpeed_umbilicPoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hf : fastSpeed 1 2 (3 / 4) UplusL = 2 :=
      fastSpeed_umbilicPoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  obtain ⟨hinv, hfr, hterm⟩ := boundaryBisect_undercompressiveDomain hδ hL hR
  exact ⟨hUm_int, hUp_int, hL, hR, hinv, hfr, hterm⟩

end SimulationExample

/-! ### 2. Compiling Counterexamples and Sharp Repairs for Source Discrepancies -/

section ErrataWitnesses

/-- **Erratum (`main.tex` line 375)**: `capillaryB` is not generally symmetric on `int(Ω)`, e.g. at
`U = (1/4, 1/2)` with unit parameters, whereas `P'(U) B(U)` is symmetric positive definite and
`det B(U) > 0`. -/
theorem erratum_L375_capillaryB_not_symmetric :
    (![(1 / 4 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ satTriangleInterior ∧
      ¬ (capillaryB 1 1 1 1 1 ![(1 / 4 : ℝ), 1 / 2]).IsHermitian ∧
      (capillaryP' 1 1 ![(1 / 4 : ℝ), 1 / 2] *
        capillaryB 1 1 1 1 1 ![(1 / 4 : ℝ), 1 / 2]).PosDef ∧
      0 < (capillaryB 1 1 1 1 1 ![(1 / 4 : ℝ), 1 / 2]).det := by
  obtain ⟨hU, hnotH⟩ := capillaryB_not_isHermitian_witness
  exact ⟨hU, hnotH,
    capillaryB_symmetrized_posDef_of_mem_satTriangleInterior one_pos one_pos one_pos one_pos
      one_pos hU,
    capillaryB_det_pos_of_mem_satTriangleInterior one_pos one_pos one_pos one_pos one_pos hU⟩

/-- **Erratum (`main.tex` line 435, structural implication)**: every left-characteristic `u`-shock
(`def:charequilibium`(3)) has `σ = λ_f(U⁻)` and therefore satisfies `σ ≠ λ_s(U⁻)`. -/
theorem isLeftCharUShock_speed_ne_slowSpeed {μw μo μg σ : ℝ} {Uminus Uplus : Fin 2 → ℝ}
    (h : IsLeftCharUShock μw μo μg σ Uminus Uplus) :
    σ = fastSpeed μw μo μg Uminus ∧ σ ≠ slowSpeed μw μo μg Uminus := by
  rw [isLeftCharUShock_iff] at h
  exact ⟨h.2.2.1, h.2.1.ne'⟩

/-- **Erratum (`main.tex` line 435, concrete witness)**: along `[G, D]` with `(μ_w, μ_o, μ_g) =
(2, 2, 1)` (`ν_G = 4`), `s_M = 1`, and `s_L = sFBState 4 1`, there is an actual left-characteristic
`u`-shock with a 2D viscous profile satisfying `σ = λ_f(U⁻)` and `σ ≠ λ_s(U⁻)`. -/
theorem erratum_L435_leftCharUShock_witness :
    let Uminus := invState 2 2 1 .gas (sFBState 4 1)
    let Uplus := invOpposite 2 2 1 .gas
    let σ := invShockSpeed 4 (sFBState 4 1) 1
    Uminus ∈ satTriangleInterior ∧
      Uplus ∈ satTriangle ∧
      IsLeftCharUShock 2 2 1 σ Uminus Uplus ∧
      (∃ γ : ℝ → Fin 2 → ℝ,
        IsRescaledViscousProfile (coreyFlux 2 2 1) (fun _ ↦ 1) σ Uminus Uplus γ) ∧
      σ = fastSpeed 2 2 1 Uminus ∧
      σ ≠ slowSpeed 2 2 1 Uminus := by
  have hν : viscRatio 2 2 1 .gas = 4 := by
    rw [viscRatio_apply, effVisc_gas, gammaVisc_gas]; norm_num
  have hsMU : sUmbilic 4 < 1 := (sUmbilic_mem_Ioo (by norm_num : (0 : ℝ) < 4)).2
  have hQ : 0 < polyQ 4 1 := by rw [polyQ_apply]; norm_num
  have hsFB_pos : 0 < sFBState 4 1 := sFBState_pos (by norm_num) zero_le_one
  have hsFB_lt : sFBState 4 1 < 1 :=
    (sFBState_lt_sUmbilic (by norm_num : (0 : ℝ) < 4) (by norm_num)).trans hsMU
  have hleft := leftCharUShock_sFBState (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    one_pos .gas (by rwa [hν]) (by norm_num) le_rfl (by rw [hν]; exact hQ)
  rw [hν, invState_one] at hleft
  obtain ⟨hsig, hne⟩ := isLeftCharUShock_speed_ne_slowSpeed hleft.1
  exact ⟨invState_mem_satTriangleInterior (by norm_num) (by norm_num) one_pos .gas
      ⟨hsFB_pos, hsFB_lt⟩,
    invOpposite_mem_satTriangle (by norm_num) (by norm_num) one_pos .gas,
    hleft.1, hleft.2, hsig, hne⟩

/-- **Erratum (`main.tex` line 565, `\eqref{RankHugParameter}`)**: for `(μ_w, μ_o, μ_g) = (1, 1, 1)`
(`ν_G = 2`) and interior states `(s_M, s_N) = (1/4, 3/4)` along `[G, D]`, the Rankine–Hugoniot
condition holds at `σ = invShockSpeed 2 (1/4) (3/4)`, whereas `-σ(s_N - s_M) - f(s_N) - f(s_M) ≠ 0`
(the sharp true balance is `\eqref{identity0}`, `f(s_N) - f(s_M) = σ(s_N - s_M)`). -/
theorem erratum_L565_reducedRankHugParameter_sign :
    let sM : ℝ := 1 / 4
    let sN : ℝ := 3 / 4
    let σ := invShockSpeed 2 sM sN
    invState 1 1 1 .gas sM ∈ satTriangleInterior ∧
      invState 1 1 1 .gas sN ∈ satTriangleInterior ∧
      MeasureTheory.SatisfiesRankineHugoniot (coreyFlux 1 1 1) σ
        (invState 1 1 1 .gas sM) (invState 1 1 1 .gas sN) ∧
      MeasureTheory.SatisfiesRankineHugoniot (reducedFlux 2) σ sM sN ∧
      -σ * (sN - sM) - reducedFlux 2 sN - reducedFlux 2 sM ≠ 0 ∧
      (σ / 2) * reducedDenom 2 sM * reducedDenom 2 sN = sN + sM - 2 * sN * sM := by
  have hν : viscRatio 1 1 1 .gas = 2 := by
    rw [viscRatio_apply, effVisc_gas, gammaVisc_gas]; norm_num
  have hRH1 : MeasureTheory.SatisfiesRankineHugoniot (reducedFlux 2)
      (invShockSpeed 2 (1 / 4) (3 / 4)) (1 / 4) (3 / 4) :=
    satisfiesRankineHugoniot_reducedFlux_invShockSpeed two_pos (1 / 4) (3 / 4)
  have hRH2 : MeasureTheory.SatisfiesRankineHugoniot (coreyFlux 1 1 1)
      (invShockSpeed 2 (1 / 4) (3 / 4)) (invState 1 1 1 .gas (1 / 4))
      (invState 1 1 1 .gas (3 / 4)) := by
    have h := satisfiesRankineHugoniot_invState_invShockSpeed one_pos one_pos one_pos .gas
      (1 / 4) (3 / 4)
    rwa [hν] at h
  have hbad : -invShockSpeed 2 (1 / 4) (3 / 4) * ((3 / 4 : ℝ) - 1 / 4) -
      reducedFlux 2 (3 / 4) - reducedFlux 2 (1 / 4) ≠ 0 := by
    rw [invShockSpeed_apply, reducedFlux_apply, reducedFlux_apply, reducedDenom_apply,
      reducedDenom_apply]
    norm_num
  have hid := (reducedRH_identity_iff two_pos (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4)).mp hRH1
  exact ⟨invState_mem_satTriangleInterior one_pos one_pos one_pos .gas
      ⟨by norm_num, by norm_num⟩,
    invState_mem_satTriangleInterior one_pos one_pos one_pos .gas ⟨by norm_num, by norm_num⟩,
    hRH2, hRH1, hbad, hid⟩

/-- **Erratum (`main.tex` line 705, `cor:NuUmbilic` item 4)**: at `(μ_w, μ_o, μ_g) = (1, 2, 1)`,
`umbilicPoint 1 2 1` lies on the closed triangle `omegaUmbilic` (boundary edge `u_o = 1/2`), with
`ν_O = 1` falsifying strict `1 < ν_O` (whereas `omegaUmbilicInterior` characterizes strict `> 1`).
-/
theorem erratum_L705_omegaUmbilic_boundary_witness :
    umbilicPoint 1 2 1 ∈ omegaUmbilic ∧
      umbilicPoint 1 2 1 ∉ omegaUmbilicInterior ∧
      viscRatio 1 2 1 .oil = 1 ∧
      1 < viscRatio 1 2 1 .gas ∧
      1 < viscRatio 1 2 1 .water := by
  have hcor := cor_nuUmbilic one_pos two_pos one_pos
  have hO : viscRatio 1 2 1 .oil = 1 := by
    rw [viscRatio_apply, effVisc_oil, gammaVisc_oil]; norm_num
  have hG : 1 < viscRatio 1 2 1 .gas := by
    rw [viscRatio_apply, effVisc_gas, gammaVisc_gas]; norm_num
  have hW : 1 < viscRatio 1 2 1 .water := by
    rw [viscRatio_apply, effVisc_water, gammaVisc_water]; norm_num
  refine ⟨hcor.2.2.2.2.mpr ⟨hO.ge, hG.le, hW.le⟩, fun hint ↦ ?_, hO, hG, hW⟩
  have hlt := (hcor.2.2.2.1.mp hint).1
  linarith

/-- **Erratum (`main.tex` line 1113, `lem:transnu3bondariesmayor8` item 3)**: at `(μ_w, μ_o, μ_g) =
(5, 5, 1)` (`ν_G = 10 > 8`), the point `(umbilicPoint 5 5 1, 2)` does not lie in
`closure (invGUBPlus 5 5 1 .gas)`, whereas the true upper endpoint `(invOpposite 5 5 1 .gas, 2)`
belongs to `closure (invGUBPlus 5 5 1 .gas)`. -/
theorem erratum_L1113_gubPlus_upper_endpoint :
    8 < viscRatio 5 5 1 .gas ∧
      (umbilicPoint 5 5 1, (2 : ℝ)) ∉ closure (invGUBPlus 5 5 1 .gas) ∧
      (invOpposite 5 5 1 .gas, (2 : ℝ)) ∈ closure (invGUBPlus 5 5 1 .gas) := by
  have hν : viscRatio 5 5 1 .gas = 10 := by
    rw [viscRatio_apply, effVisc_gas, gammaVisc_gas]; norm_num
  have h8 : 8 < viscRatio 5 5 1 .gas := by rw [hν]; norm_num
  have hlem := lem_transnu3bondariesmayor8 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5)
    one_pos .gas h8
  rcases hlem.2.2.1 with ⟨_, hGUBPlus, hsp_lt⟩
  have hnot := lem_transnu3bondariesmayor8_gubPlus_not_mem_closure_umbilic
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5) one_pos .gas h8
  refine ⟨h8, hnot, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  set a := invShockSpeed (viscRatio 5 5 1 .gas) (sB1 (viscRatio 5 5 1 .gas)) 1
  set δ := min (2 - a) ε / 2
  have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.mpr hsp_lt) hε)
  have hδ_lt_a : δ < 2 - a := by
    have h1 : min (2 - a) ε ≤ 2 - a := min_le_left _ _
    dsimp [δ]; linarith [sub_pos.mpr hsp_lt]
  have hδ_lt_ε : δ < ε := by
    have h1 : min (2 - a) ε ≤ ε := min_le_right _ _
    dsimp [δ]; linarith
  refine ⟨(invOpposite 5 5 1 .gas, 2 - δ), ?_, ?_⟩
  · rw [hGUBPlus]
    exact ⟨rfl, ⟨by linarith, by linarith⟩⟩
  · rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
    rw [show (2 : ℝ) - (2 - δ) = δ by ring, abs_of_pos hδ_pos]
    exact hδ_lt_ε

end ErrataWitnesses

end Papers.arxiv_2412_04439
