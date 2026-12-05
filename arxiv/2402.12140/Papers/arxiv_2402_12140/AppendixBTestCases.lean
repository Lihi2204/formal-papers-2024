module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v1), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12140.PDETestCases

/-!
# Appendix B PDE Test Cases: 1D Shallow Water, 1D Ideal MHD, and 2D CEE Initial Data

Formalization of Appendix B Items 2–4 (`\label{item:ShallowWater}`, `\label{item:MHD}`, and
`\label{item:2D_CEE}`) of *Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
Differential Equations* (`arXiv:2402.12140v1`, `manuscript.tex`).

## Main declarations

- `Papers.«arxiv-2402.12140».NumericalAnalysis`:
  - 1D Shallow Water (`\label{item:ShallowWater}`, `\label{eq:ShallowWater1D}`):
    `shallowWaterResidual`, `shallowWaterResidual_def`, `shallowWater_lakeAtRest_solves`,
    `shallowWaterAppBHeight`, `shallowWaterAppBHeight_def`, `shallowWaterAppBVel`,
    `shallowWaterAppBVel_def`, `shallowWaterAppBHeight_ge`.
  - 1D Ideal MHD & Alfvén Wave (`\label{item:MHD}`): `mhdMagEnergy`, `mhdMagEnergy_def`,
    `mhdKinEnergyPaper`, `mhdKinEnergyPaper_def`, `mhdKinEnergyStd`, `mhdKinEnergyStd_def`,
    `mhdStateFromPrim`, `mhdStateFromPrim_def`, `mhdFlux`, `mhdFlux_def`, `mhdResidual`,
    `mhdResidual_def`, `mhdAccelFlowPrim`, `mhdAccelFlowPrim_def`,
    `erratum_mhd_ev_factor_counterexample`, `mhdAlfvenWavePrim`, `mhdAlfvenWavePrim_def`,
    `mhd_alfvenWave_solves_equations`.
  - 2D Compressible Euler Initial Data (`\label{item:2D_CEE}`): `ceeAppBRho₀`,
    `ceeAppBRho₀_def`, `ceeAppBP₀`, `ceeAppBP₀_def`, `ceeAppBTotalEnergy`,
    `ceeAppBTotalEnergy_def`, `ceeAppBRho₀_ge`, `ceeAppBP₀_ge`, `ceeAppB_eos_consistent`.

## Source correspondence & errata

- Appendix B (`\label{app:SpectraSetup}`, `manuscript.tex` lines 1838–1937).
- Erratum (Appendix B `\label{item:MHD}`, line 1885): defines `e_v = ρ |v|^2` without `0.5`
  (`erratum_mhd_ev_factor_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

namespace NumericalAnalysis

section PrivateHelpers

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_fun_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ -(f t)) (-f') x := hf.neg

private lemma hasDerivAt_sin_linear (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * (t + b))) (a * Real.cos (a * (x + b))) x :=
  ((((hasDerivAt_id' x).add_const b).const_mul a).sin).congr_deriv (by ring)

private lemma hasDerivAt_cos_linear (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (a * (t + b))) (-a * Real.sin (a * (x + b))) x :=
  ((((hasDerivAt_id' x).add_const b).const_mul a).cos).congr_deriv (by ring)

end PrivateHelpers

/-! ### Appendix B Items 2–4: Shallow Water, 1D Ideal MHD, and 2D CEE IC -/

section AppendixBTestCases

/-- 1D shallow water equations residual (`\label{eq:ShallowWater1D}`, lines 1838–1846). -/
noncomputable def shallowWaterResidual (g : ℝ) (b : ℝ → ℝ) (h v : ℝ → ℝ → ℝ) (t x : ℝ) :
    Fin 2 → ℝ
  | 0 => deriv (fun τ ↦ h τ x) t + deriv (fun ξ ↦ h t ξ * v t ξ) x
  | 1 => deriv (fun τ ↦ h τ x * v τ x) t +
      deriv (fun ξ ↦ h t ξ * v t ξ ^ 2 + g / 2 * h t ξ ^ 2) x + g * h t x * deriv b x

/-- Definitional unfolding of `shallowWaterResidual`. -/
lemma shallowWaterResidual_def (g : ℝ) (b : ℝ → ℝ) (h v : ℝ → ℝ → ℝ) (t x : ℝ) :
    shallowWaterResidual g b h v t x = fun
      | 0 => deriv (fun τ ↦ h τ x) t + deriv (fun ξ ↦ h t ξ * v t ξ) x
      | 1 => deriv (fun τ ↦ h τ x * v τ x) t +
          deriv (fun ξ ↦ h t ξ * v t ξ ^ 2 + g / 2 * h t ξ ^ 2) x + g * h t x * deriv b x := rfl

/-- Lake-at-rest equilibrium `h(t, x) = H₀ - sin x`, `v = 0` solves `\label{eq:ShallowWater1D}`. -/
theorem shallowWater_lakeAtRest_solves (g H₀ t x : ℝ) :
    shallowWaterResidual g (fun ξ ↦ Real.sin ξ) (fun _ ξ ↦ H₀ - Real.sin ξ) (fun _ _ ↦ 0)
      t x = 0 := by
  have hb : HasDerivAt (fun ξ ↦ Real.sin ξ) (Real.cos x) x := Real.hasDerivAt_sin x
  have hh : HasDerivAt (fun ξ ↦ H₀ - Real.sin ξ) (-Real.cos x) x := hb.const_sub H₀
  have hflux : HasDerivAt (fun ξ ↦ (H₀ - Real.sin ξ) * (0 : ℝ) ^ 2 + g / 2 * (H₀ - Real.sin ξ) ^ 2)
      (-g * (H₀ - Real.sin x) * Real.cos x) x :=
    (((hasDerivAt_fun_sq hh).const_mul (g / 2)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ by ring)
  ext i; fin_cases i
  · simp [shallowWaterResidual]
  · simp only [shallowWaterResidual, Pi.zero_apply, deriv_const, zero_add]
    rw [hflux.deriv, hb.deriv]; ring

/-- Appendix B Item 2 (`\label{item:ShallowWater}`) initial water height `h₀(x)`. -/
noncomputable def shallowWaterAppBHeight (x : ℝ) : ℝ :=
  -Real.sin x + if |x - 7 / 10| > 1 / 2 then (13 / 4 : ℝ) else 4

/-- Definitional unfolding of `shallowWaterAppBHeight`. -/
lemma shallowWaterAppBHeight_def (x : ℝ) : shallowWaterAppBHeight x =
    -Real.sin x + if |x - 7 / 10| > 1 / 2 then (13 / 4 : ℝ) else 4 := rfl

/-- Appendix B Item 2 (`\label{item:ShallowWater}`) initial velocity `v₀(x)`. -/
noncomputable def shallowWaterAppBVel (x : ℝ) : ℝ :=
  if |x - 7 / 10| > 1 / 2 then 0 else (941 / 5000 : ℝ)

/-- Definitional unfolding of `shallowWaterAppBVel`. -/
lemma shallowWaterAppBVel_def (x : ℝ) :
    shallowWaterAppBVel x = if |x - 7 / 10| > 1 / 2 then 0 else (941 / 5000 : ℝ) := rfl

/-- Appendix B shallow-water initial water depth satisfies `9 / 4 ≤ h₀(x)` (`> 0`) on `ℝ`. -/
theorem shallowWaterAppBHeight_ge (x : ℝ) :
    9 / 4 ≤ shallowWaterAppBHeight x ∧ 0 < shallowWaterAppBHeight x := by
  have hs := Real.sin_le_one x
  have hlow : 9 / 4 ≤ shallowWaterAppBHeight x := by
    rw [shallowWaterAppBHeight_def]; split_ifs <;> linarith
  exact ⟨hlow, lt_of_lt_of_le (by norm_num) hlow⟩

/-- 1D ideal MHD magnetic energy density `e_B = 0.5 * (B₁^2 + B₂^2 + B₃^2)` (line 1885). -/
noncomputable def mhdMagEnergy (B₁ B₂ B₃ : ℝ) : ℝ := (1 / 2 : ℝ) * (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2)

/-- Definitional unfolding of `mhdMagEnergy`. -/
lemma mhdMagEnergy_def (B₁ B₂ B₃ : ℝ) :
    mhdMagEnergy B₁ B₂ B₃ = (1 / 2 : ℝ) * (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2) := rfl

/-- Paper's erroneous MHD kinetic energy `e_v = ρ * (v₁^2 + v₂^2 + v₃^2)` (line 1885). -/
noncomputable def mhdKinEnergyPaper (ρ v₁ v₂ v₃ : ℝ) : ℝ := ρ * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2)

/-- Definitional unfolding of `mhdKinEnergyPaper`. -/
lemma mhdKinEnergyPaper_def (ρ v₁ v₂ v₃ : ℝ) :
    mhdKinEnergyPaper ρ v₁ v₂ v₃ = ρ * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := rfl

/-- Standard MHD kinetic energy `e_v = 0.5 * ρ * (v₁^2 + v₂^2 + v₃^2)`. -/
noncomputable def mhdKinEnergyStd (ρ v₁ v₂ v₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2)

/-- Definitional unfolding of `mhdKinEnergyStd`. -/
lemma mhdKinEnergyStd_def (ρ v₁ v₂ v₃ : ℝ) :
    mhdKinEnergyStd ρ v₁ v₂ v₃ = (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := rfl

/-- Converts primitive MHD fields `(ρ, v₁, v₂, v₃, p, B₁, B₂, B₃)` to conserved variables
`(ρ, ρ v₁, ρ v₂, ρ v₃, E, B₁, B₂, B₃)` with kinetic energy factor `evFactor`. -/
noncomputable def mhdStateFromPrim (evFactor γ : ℝ) (Q : Fin 8 → ℝ) : Fin 8 → ℝ
  | 0 => Q 0 | 1 => Q 0 * Q 1 | 2 => Q 0 * Q 2 | 3 => Q 0 * Q 3
  | 4 => Q 4 / (γ - 1) + evFactor * Q 0 * (Q 1 ^ 2 + Q 2 ^ 2 + Q 3 ^ 2) +
      mhdMagEnergy (Q 5) (Q 6) (Q 7)
  | 5 => Q 5 | 6 => Q 6 | 7 => Q 7

/-- Definitional unfolding of `mhdStateFromPrim`. -/
lemma mhdStateFromPrim_def (evFactor γ : ℝ) (Q : Fin 8 → ℝ) : mhdStateFromPrim evFactor γ Q = fun
    | 0 => Q 0 | 1 => Q 0 * Q 1 | 2 => Q 0 * Q 2 | 3 => Q 0 * Q 3
    | 4 => Q 4 / (γ - 1) + evFactor * Q 0 * (Q 1 ^ 2 + Q 2 ^ 2 + Q 3 ^ 2) +
        mhdMagEnergy (Q 5) (Q 6) (Q 7)
    | 5 => Q 5 | 6 => Q 6 | 7 => Q 7 := rfl

/-- 1D ideal compressible MHD flux (`\label{item:MHD}`, lines 1872–1885). -/
noncomputable def mhdFlux (evFactor γ : ℝ) (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let v₁ := U 1 / U 0; let v₂ := U 2 / U 0; let v₃ := U 3 / U 0
  let e_v := evFactor * (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / U 0
  let e_B := mhdMagEnergy (U 5) (U 6) (U 7); let p := (γ - 1) * (U 4 - e_v - e_B)
  fun
    | 0 => U 1 | 1 => U 1 ^ 2 / U 0 + p + e_B - U 5 ^ 2
    | 2 => U 1 * U 2 / U 0 - U 5 * U 6 | 3 => U 1 * U 3 / U 0 - U 5 * U 7
    | 4 => v₁ * (e_v + γ * (U 4 - e_v - e_B) + 2 * e_B) -
        U 5 * (v₁ * U 5 + v₂ * U 6 + v₃ * U 7)
    | 5 => 0 | 6 => v₁ * U 6 - v₂ * U 5 | 7 => v₁ * U 7 - v₃ * U 5

/-- Definitional unfolding of `mhdFlux`. -/
lemma mhdFlux_def (evFactor γ : ℝ) (U : Fin 8 → ℝ) : mhdFlux evFactor γ U =
    let v₁ := U 1 / U 0; let v₂ := U 2 / U 0; let v₃ := U 3 / U 0
    let e_v := evFactor * (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) / U 0
    let e_B := mhdMagEnergy (U 5) (U 6) (U 7); let p := (γ - 1) * (U 4 - e_v - e_B)
    fun
      | 0 => U 1 | 1 => U 1 ^ 2 / U 0 + p + e_B - U 5 ^ 2
      | 2 => U 1 * U 2 / U 0 - U 5 * U 6 | 3 => U 1 * U 3 / U 0 - U 5 * U 7
      | 4 => v₁ * (e_v + γ * (U 4 - e_v - e_B) + 2 * e_B) -
          U 5 * (v₁ * U 5 + v₂ * U 6 + v₃ * U 7)
      | 5 => 0 | 6 => v₁ * U 6 - v₂ * U 5 | 7 => v₁ * U 7 - v₃ * U 5 := rfl

/-- 1D ideal compressible MHD residual `∂_t U + ∂_x F(U)` (`\label{item:MHD}`). -/
noncomputable def mhdResidual (evFactor γ : ℝ) (U : ℝ → ℝ → Fin 8 → ℝ) (t x : ℝ) : Fin 8 → ℝ :=
  fun i ↦ deriv (fun τ ↦ U τ x i) t + deriv (fun ξ ↦ mhdFlux evFactor γ (U t ξ) i) x

/-- Definitional unfolding of `mhdResidual`. -/
lemma mhdResidual_def (evFactor γ : ℝ) (U : ℝ → ℝ → Fin 8 → ℝ) (t x : ℝ) :
    mhdResidual evFactor γ U t x = fun i ↦
      deriv (fun τ ↦ U τ x i) t + deriv (fun ξ ↦ mhdFlux evFactor γ (U t ξ) i) x := rfl

/-- Pressure-driven accelerating 1D ideal flow `(ρ = 1, v₁ = 1 + t, v₂ = v₃ = 0,
p = 1 + t + t^2 / 2 - x, B = 0)` agreeing with `(1 + t - x)` to first order at `t = 0`. -/
noncomputable def mhdAccelFlowPrim (t x : ℝ) : Fin 8 → ℝ
  | 0 => 1 | 1 => 1 + t | 2 => 0 | 3 => 0 | 4 => 1 + t + t ^ 2 / 2 - x | 5 => 0 | 6 => 0 | 7 => 0

/-- Definitional unfolding of `mhdAccelFlowPrim`. -/
lemma mhdAccelFlowPrim_def (t x : ℝ) : mhdAccelFlowPrim t x = fun
    | 0 => 1 | 1 => 1 + t | 2 => 0 | 3 => 0
    | 4 => 1 + t + t ^ 2 / 2 - x | 5 => 0 | 6 => 0 | 7 => 0 := rfl

private lemma mhd_accel_derivs (evFactor t x : ℝ) :
    HasDerivAt (fun τ ↦ mhdStateFromPrim evFactor (5 / 3) (mhdAccelFlowPrim τ x) 4)
      ((3 / 2 : ℝ) * (1 + t) + 2 * evFactor * (1 + t)) t ∧
    HasDerivAt (fun ξ ↦ mhdFlux evFactor (5 / 3)
      (mhdStateFromPrim evFactor (5 / 3) (mhdAccelFlowPrim t ξ)) 4)
      (-(5 / 2 : ℝ) * (1 + t)) x := by
  have h53 : (5 / 3 : ℝ) - 1 = 2 / 3 := by norm_num
  have he_t : ∀ τ : ℝ, mhdStateFromPrim evFactor (5 / 3) (mhdAccelFlowPrim τ x) 4 =
      (3 / 2 : ℝ) * (1 + τ + τ ^ 2 / 2 - x) + evFactor * (1 + τ) ^ 2 := fun τ ↦ by
    dsimp only [mhdStateFromPrim, mhdAccelFlowPrim, mhdMagEnergy]; rw [h53]; ring
  have hf_x : ∀ ξ : ℝ, mhdFlux evFactor (5 / 3)
      (mhdStateFromPrim evFactor (5 / 3) (mhdAccelFlowPrim t ξ)) 4 =
      (1 + t) * (evFactor * (1 + t) ^ 2 + (5 / 2 : ℝ) * (1 + t + t ^ 2 / 2 - ξ)) := fun ξ ↦ by
    dsimp only [mhdFlux, mhdStateFromPrim, mhdAccelFlowPrim, mhdMagEnergy]; rw [h53]; ring
  refine ⟨?_, ?_⟩
  · simp_rw [he_t]
    have h1 : HasDerivAt (fun τ ↦ 1 + τ + τ ^ 2 / 2 - x) (1 + t) t :=
      ((((hasDerivAt_id' t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub_const
        x).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ ↦ (1 + τ) ^ 2) (2 * (1 + t)) t :=
      (((hasDerivAt_id' t).const_add 1).pow 2).congr_deriv (by ring)
    exact ((h1.const_mul (3 / 2 : ℝ)).add (h2.const_mul evFactor)).congr_deriv (by ring)
  · simp_rw [hf_x]
    have hx : HasDerivAt (fun ξ ↦ 1 + t + t ^ 2 / 2 - ξ) (-1) x :=
      ((hasDerivAt_id' x).const_sub (1 + t + t ^ 2 / 2)).congr_deriv (by ring)
    exact (((hx.const_mul (5 / 2 : ℝ)).const_add (evFactor * (1 + t) ^ 2)).const_mul
      (1 + t)).congr_deriv (by ring)

/-- **Erratum Disproof (Appendix B `\label{item:MHD}`, line 1885)**: `mhdAccelFlowPrim` solves
all 8 ideal MHD equations identically on `ℝ^2` under `evFactor = 1 / 2`, yet gives energy
residual `1 ≠ 0` at `(0, 0)` under the paper's missing-`0.5` formula `evFactor = 1`. -/
theorem erratum_mhd_ev_factor_counterexample :
    (∀ t x : ℝ, mhdResidual (1 / 2) (5 / 3) (fun τ ξ ↦ mhdStateFromPrim (1 / 2) (5 / 3)
      (mhdAccelFlowPrim τ ξ)) t x = 0) ∧
    mhdResidual 1 (5 / 3) (fun τ ξ ↦ mhdStateFromPrim 1 (5 / 3)
      (mhdAccelFlowPrim τ ξ)) 0 0 4 = 1 := by
  refine ⟨fun t x ↦ ?_, ?_⟩
  · obtain ⟨ht4, hx4⟩ := mhd_accel_derivs (1 / 2) t x
    have hf1 : ∀ ξ : ℝ, mhdFlux (1 / 2) (5 / 3)
        (mhdStateFromPrim (1 / 2) (5 / 3) (mhdAccelFlowPrim t ξ)) 1 =
        (1 + t) ^ 2 + (1 + t + t ^ 2 / 2 - ξ) := fun ξ ↦ by
      dsimp only [mhdFlux, mhdStateFromPrim, mhdAccelFlowPrim, mhdMagEnergy]; norm_num; ring
    have hd1_t : HasDerivAt (fun τ ↦ mhdStateFromPrim (1 / 2) (5 / 3)
        (mhdAccelFlowPrim τ x) 1) 1 t := by
      simpa [mhdStateFromPrim, mhdAccelFlowPrim] using (hasDerivAt_id' t).const_add 1
    have hd1_x : HasDerivAt (fun ξ ↦ mhdFlux (1 / 2) (5 / 3)
        (mhdStateFromPrim (1 / 2) (5 / 3) (mhdAccelFlowPrim t ξ)) 1) (-1) x := by
      simp_rw [hf1]
      exact (((hasDerivAt_id' x).const_sub _).const_add _).congr_deriv (by ring)
    have h1 : mhdResidual (1 / 2) (5 / 3) (fun τ ξ ↦ mhdStateFromPrim (1 / 2) (5 / 3)
        (mhdAccelFlowPrim τ ξ)) t x 1 = 0 := by
      simp only [mhdResidual]
      rw [hd1_t.deriv, hd1_x.deriv]; ring
    have h4 : mhdResidual (1 / 2) (5 / 3) (fun τ ξ ↦ mhdStateFromPrim (1 / 2) (5 / 3)
        (mhdAccelFlowPrim τ ξ)) t x 4 = 0 := by
      simp only [mhdResidual]
      rw [ht4.deriv, hx4.deriv]; ring
    ext i; fin_cases i <;>
      first | exact h1 | exact h4 | simp [mhdResidual, mhdFlux, mhdStateFromPrim, mhdAccelFlowPrim]
  · obtain ⟨ht4, hx4⟩ := mhd_accel_derivs 1 0 0
    simp only [mhdResidual]; rw [ht4.deriv, hx4.deriv]; norm_num

/-- Propagated Tóth Alfvén wave (`\label{item:MHD}`, lines 1891–1896) at unit wave speed. -/
noncomputable def mhdAlfvenWavePrim (t x : ℝ) : Fin 8 → ℝ
  | 0 => 1 | 1 => 0 | 2 => (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x + t))
  | 3 => (1 / 10 : ℝ) * Real.cos (2 * Real.pi * (x + t)) | 4 => 1 / 10 | 5 => 1
  | 6 => (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x + t))
  | 7 => (1 / 10 : ℝ) * Real.cos (2 * Real.pi * (x + t))

/-- Definitional unfolding of `mhdAlfvenWavePrim`. -/
lemma mhdAlfvenWavePrim_def (t x : ℝ) : mhdAlfvenWavePrim t x = fun
    | 0 => 1 | 1 => 0 | 2 => (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x + t))
    | 3 => (1 / 10 : ℝ) * Real.cos (2 * Real.pi * (x + t)) | 4 => 1 / 10 | 5 => 1
    | 6 => (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x + t))
    | 7 => (1 / 10 : ℝ) * Real.cos (2 * Real.pi * (x + t)) := rfl

/-- The propagated Tóth Alfvén wave solves all 8 ideal MHD equations identically on `ℝ^2`. -/
theorem mhd_alfvenWave_solves_equations (t x : ℝ) :
    mhdResidual (1 / 2) (5 / 3) (fun τ ξ ↦ mhdStateFromPrim (1 / 2) (5 / 3)
      (mhdAlfvenWavePrim τ ξ)) t x = 0 := by
  have hsin_t : HasDerivAt (fun τ ↦ (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x + τ)))
      ((1 / 5 : ℝ) * Real.pi * Real.cos (2 * Real.pi * (x + t))) t :=
    (((hasDerivAt_sin_linear (2 * Real.pi) x t).const_mul (1 / 10 : ℝ)).congr_deriv
      (by rw [add_comm t x]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by dsimp only; rw [add_comm x τ])
  have hsin_x : HasDerivAt (fun ξ ↦ (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (ξ + t)))
      ((1 / 5 : ℝ) * Real.pi * Real.cos (2 * Real.pi * (x + t))) x :=
    ((hasDerivAt_sin_linear (2 * Real.pi) t x).const_mul (1 / 10 : ℝ)).congr_deriv (by ring)
  have hcos_t : HasDerivAt (fun τ ↦ (1 / 10 : ℝ) * Real.cos (2 * Real.pi * (x + τ)))
      (-(1 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * (x + t))) t :=
    (((hasDerivAt_cos_linear (2 * Real.pi) x t).const_mul (1 / 10 : ℝ)).congr_deriv
      (by rw [add_comm t x]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by dsimp only; rw [add_comm x τ])
  have hcos_x : HasDerivAt (fun ξ ↦ (1 / 10 : ℝ) * Real.cos (2 * Real.pi * (ξ + t)))
      (-(1 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * (x + t))) x :=
    ((hasDerivAt_cos_linear (2 * Real.pi) t x).const_mul (1 / 10 : ℝ)).congr_deriv (by ring)
  have hsc : ∀ θ : ℝ, ((1 / 10 : ℝ) * Real.sin θ) ^ 2 + ((1 / 10 : ℝ) * Real.cos θ) ^ 2 =
      1 / 100 := fun θ ↦ by linear_combination (1 / 100 : ℝ) * Real.sin_sq_add_cos_sq θ
  have hconst1 : ∀ a b : ℝ, mhdFlux (1 / 2) (5 / 3)
      (mhdStateFromPrim (1 / 2) (5 / 3) (mhdAlfvenWavePrim a b)) 1 = -(79 / 200 : ℝ) := by
    intro a b; dsimp only [mhdFlux, mhdStateFromPrim, mhdAlfvenWavePrim, mhdMagEnergy]
    linear_combination (1 / 2 : ℝ) * hsc (2 * Real.pi * (b + a))
  have hconst4_U : ∀ a b : ℝ, mhdStateFromPrim (1 / 2) (5 / 3)
      (mhdAlfvenWavePrim a b) 4 = 33 / 50 := fun a b ↦ by
    dsimp only [mhdStateFromPrim, mhdAlfvenWavePrim, mhdMagEnergy]
    linear_combination hsc (2 * Real.pi * (b + a))
  have hconst4_F : ∀ a b : ℝ, mhdFlux (1 / 2) (5 / 3)
      (mhdStateFromPrim (1 / 2) (5 / 3) (mhdAlfvenWavePrim a b)) 4 = -(1 / 100 : ℝ) := by
    intro a b; dsimp only [mhdFlux, mhdStateFromPrim, mhdAlfvenWavePrim, mhdMagEnergy]
    linear_combination -hsc (2 * Real.pi * (b + a))
  have hnsin1 : HasDerivAt (fun ξ ↦ -(1 / 10 * Real.sin (2 * Real.pi * (ξ + t)) * 1))
      (-(1 / 5 * Real.pi * Real.cos (2 * Real.pi * (x + t)))) x := by
    simpa [mul_one] using hasDerivAt_fun_neg hsin_x
  have hncos1 : HasDerivAt (fun ξ ↦ -(1 / 10 * Real.cos (2 * Real.pi * (ξ + t)) * 1))
      (-(-(1 / 5) * Real.pi * Real.sin (2 * Real.pi * (x + t)))) x := by
    simpa [mul_one] using hasDerivAt_fun_neg hcos_x
  let U := fun τ ξ ↦ mhdStateFromPrim (1 / 2) (5 / 3) (mhdAlfvenWavePrim τ ξ)
  have h1 : mhdResidual (1 / 2) (5 / 3) U t x 1 = 0 := by
    simp only [mhdResidual, U]
    change deriv (fun _ : ℝ ↦ (1 : ℝ) * 0) t + deriv (fun ξ ↦ mhdFlux (1 / 2) (5 / 3)
      (mhdStateFromPrim (1 / 2) (5 / 3) (mhdAlfvenWavePrim t ξ)) 1) x = 0
    simp_rw [hconst1, deriv_const]; norm_num
  have h2 : mhdResidual (1 / 2) (5 / 3) U t x 2 = 0 := by
    simp only [mhdResidual, U, mhdStateFromPrim, mhdAlfvenWavePrim, mhdFlux, one_mul, zero_mul,
      div_one, zero_sub]; rw [hsin_t.deriv, (hasDerivAt_fun_neg hsin_x).deriv]; ring
  have h3 : mhdResidual (1 / 2) (5 / 3) U t x 3 = 0 := by
    simp only [mhdResidual, U, mhdStateFromPrim, mhdAlfvenWavePrim, mhdFlux, one_mul, zero_mul,
      div_one, zero_sub]; rw [hcos_t.deriv, (hasDerivAt_fun_neg hcos_x).deriv]; ring
  have h4 : mhdResidual (1 / 2) (5 / 3) U t x 4 = 0 := by
    simp only [mhdResidual]
    change deriv (fun τ ↦ mhdStateFromPrim (1 / 2) (5 / 3) (mhdAlfvenWavePrim τ x) 4) t +
      deriv (fun ξ ↦ mhdFlux (1 / 2) (5 / 3) (mhdStateFromPrim (1 / 2) (5 / 3)
        (mhdAlfvenWavePrim t ξ)) 4) x = 0
    simp_rw [hconst4_U, hconst4_F, deriv_const]; norm_num
  have h6 : mhdResidual (1 / 2) (5 / 3) U t x 6 = 0 := by
    simp only [mhdResidual, U, mhdStateFromPrim, mhdAlfvenWavePrim, mhdFlux, one_mul, zero_mul,
      div_one, zero_sub]; rw [hsin_t.deriv, hnsin1.deriv]; ring
  have h7 : mhdResidual (1 / 2) (5 / 3) U t x 7 = 0 := by
    simp only [mhdResidual, U, mhdStateFromPrim, mhdAlfvenWavePrim, mhdFlux, one_mul, zero_mul,
      div_one, zero_sub]; rw [hcos_t.deriv, hncos1.deriv]; ring
  ext i; fin_cases i <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h6 | exact h7 |
      simp [mhdResidual, mhdFlux, mhdStateFromPrim, mhdAlfvenWavePrim]

/-- Appendix B Item 4 (`\label{item:2D_CEE}`, line 1931) initial density `ρ₀(x, y)`. -/
noncomputable def ceeAppBRho₀ (x y : ℝ) : ℝ := 2 + (1 / 10 : ℝ) * Real.sin (Real.pi * (x + y))

/-- Definitional unfolding of `ceeAppBRho₀`. -/
lemma ceeAppBRho₀_def (x y : ℝ) :
    ceeAppBRho₀ x y = 2 + (1 / 10 : ℝ) * Real.sin (Real.pi * (x + y)) := rfl

/-- Appendix B Item 4 (`\label{item:2D_CEE}`, line 1931) initial pressure `p₀(x, y)`. -/
noncomputable def ceeAppBP₀ (x y : ℝ) : ℝ :=
  (2 + (1 / 10 : ℝ) * Real.sin (Real.pi * (x + y))) ^ 2

/-- Definitional unfolding of `ceeAppBP₀`. -/
lemma ceeAppBP₀_def (x y : ℝ) :
    ceeAppBP₀ x y = (2 + (1 / 10 : ℝ) * Real.sin (Real.pi * (x + y))) ^ 2 := rfl

/-- Appendix B Item 4 total energy `E₀(x, y)` for `v = (1, 1)` and `γ = 7 / 5`. -/
noncomputable def ceeAppBTotalEnergy (x y : ℝ) : ℝ :=
  eulerTotalEnergyStd (ceeAppBRho₀ x y) 1 1 (ceeAppBP₀ x y) (7 / 5)

/-- Definitional unfolding of `ceeAppBTotalEnergy`. -/
lemma ceeAppBTotalEnergy_def (x y : ℝ) : ceeAppBTotalEnergy x y =
    eulerTotalEnergyStd (ceeAppBRho₀ x y) 1 1 (ceeAppBP₀ x y) (7 / 5) := rfl

/-- Density positivity bound `19 / 10 ≤ ceeAppBRho₀ x y` (`> 0`) everywhere on `ℝ^2`. -/
theorem ceeAppBRho₀_ge (x y : ℝ) : 19 / 10 ≤ ceeAppBRho₀ x y ∧ 0 < ceeAppBRho₀ x y := by
  have hs := Real.neg_one_le_sin (Real.pi * (x + y))
  have hlow : 19 / 10 ≤ ceeAppBRho₀ x y := by rw [ceeAppBRho₀_def]; linarith
  exact ⟨hlow, lt_of_lt_of_le (by norm_num) hlow⟩

/-- Pressure positivity bound `(19 / 10)^2 ≤ ceeAppBP₀ x y` (`> 0`) everywhere on `ℝ^2`. -/
theorem ceeAppBP₀_ge (x y : ℝ) : (19 / 10 : ℝ) ^ 2 ≤ ceeAppBP₀ x y ∧ 0 < ceeAppBP₀ x y := by
  have hρ := (ceeAppBRho₀_ge x y).1
  have hlow : (19 / 10 : ℝ) ^ 2 ≤ ceeAppBP₀ x y := by
    rw [ceeAppBP₀_def]; exact pow_le_pow_left₀ (by norm_num) (by simpa [ceeAppBRho₀] using hρ) 2
  exact ⟨hlow, lt_of_lt_of_le (by norm_num) hlow⟩

/-- Exact EOS consistency of the Appendix B Item 4 initial data (`\label{item:2D_CEE}`). -/
theorem ceeAppB_eos_consistent (x y : ℝ) :
    eulerPressureFromConserved (ceeAppBRho₀ x y) 1 1 (ceeAppBTotalEnergy x y) (7 / 5) =
      ceeAppBP₀ x y := by
  simp only [ceeAppBTotalEnergy_def, eulerPressureFromConserved_def, eulerTotalEnergyStd_def]
  ring

end AppendixBTestCases

end NumericalAnalysis

end Papers.arxiv_2402_12140
