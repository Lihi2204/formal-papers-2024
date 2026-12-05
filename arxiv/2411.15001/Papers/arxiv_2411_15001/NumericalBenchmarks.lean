module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Yongle Liu, Rémi Abgrall,
   "A Positive- And Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions",
   arXiv:2411.15001, https://arxiv.org/abs/2411.15001, DOI: https://doi.org/10.1137/24m1712412.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.15001/README.md.
-/

public import Papers.arxiv_2411_15001.PeriodicTrajectory

/-!
# Section 4 Numerical Benchmarks and Compiled Source Discrepancy Witnesses

Formalizes Section 4 (`main.tex` lines 706–967) and remaining compiled-source discrepancy witnesses
of Wissocq, Liu, and Abgrall (*A positive- and bound-preserving vectorial lattice Boltzmann method
in two dimensions*):

1. **Section 4 setup & primitive-to-conservative map** (`main.tex` lines 708–712):
   `consOfPrimitive2D`, admissibility and pressure/velocity recovery (`consOfPrimitive2D_mem`,
   `eulerPressureOfCons_consOfPrimitive2D`, `velocityOfCons_consOfPrimitive2D`,
   `polytropicSoundSpeedSq_consOfPrimitive2D`), `d2q5Sec4Alpha = 1 / 2`, `d2q5Sec4Speed`, and
   exact CFL relation `cfl_eq_quarter`.
2. **§4.1 Sinusoidal entropy wave** (`\label{sec:sinus_entropy}`, lines 714–788):
   `sinusEntropyWave0`, `sinusEntropyWave`, spatial `1`-periodicity, positivity and admissibility
   for `γ = 1.4`, exact multivariable 2D compressible Euler PDE residual vanishing
   (`sinusEntropyWave_eulerPDE`), strict kinetic speed bound `4 * d2q5LocalWaveSpeed ≤ 107 / 10`
   justifying $a^n = 10.7$, unconditional multi-step preservation for PP, LMP, and RLMP combined
   limiters under dynamic $a^n = 4\lambda^n$ (`sinusEntropyWave_combined_traj`), and constant
   $a^n = 10.7$ preservation (`sinusEntropyWave_constSpeed_oneStep`,
   `sinusEntropyWave_constSpeed_traj`).
3. **§§4.2–4.9 Shock-tube, near-vacuum, Riemann, DMR, and jet setups** (lines 789–967):
   exact initial/boundary data and admissibility, Mach-number, and vacuum-limit properties for
   Sod shock tube, Shu–Osher shock-wave interaction, near-vacuum smooth isentropic wave
   (`γ = 3`, `α = 0.9999995`, vacuum degeneracy at `α = 1`), LeBlanc shock tube (`γ = 5 / 3`),
   Sedov blast wave (`[-1.1, 1.1]²`), Lax–Liu 2D Riemann configuration 3, Double Mach reflection
   (Mach 10 oblique shock), and Mach 80 / Mach 2000 astrophysical jets (`γ = 5 / 3`).
4. **Compiled source discrepancy witnesses**:
   - `d2q5PressureGqlDenom_typo_witness`: `main.tex` line 662 writes `+\Delta F^E` instead of
     `+2\Delta F^E` in the denominator of `\varphi(w_1, w_2)`.
   - `sedov_except_vs_center_energy_counterexample`: `main.tex` lines 892–893 writes *"Except"*
     for *"At"* in the explosion-cell condition and writes `(ρ, v, p)` vs `(ρ, v, e)`.

## Main declarations

- `Papers.«arxiv-2411.15001».consOfPrimitive2D`
- `Papers.«arxiv-2411.15001».sinusEntropyWave0`
- `Papers.«arxiv-2411.15001».sinusEntropyWave`
- `Papers.«arxiv-2411.15001».sinusEntropyWave_eulerPDE`
- `Papers.«arxiv-2411.15001».sinusEntropyWave_four_mul_waveSpeed_le`
- `Papers.«arxiv-2411.15001».sinusEntropyWave_combined_traj`
- `Papers.«arxiv-2411.15001».sinusEntropyWave_constSpeed_oneStep`
- `Papers.«arxiv-2411.15001».sinusEntropyWave_constSpeed_traj`
- `Papers.«arxiv-2411.15001».sodInitial`, `shuOsherInitial`, `nearVacuumIsentropicInitial`
- `Papers.«arxiv-2411.15001».leBlancInitial`, `sedovAmbientState`, `sedovCenterState`,
  `sedovCenterStateLiteral`, `sedovInitial`
- `Papers.«arxiv-2411.15001».laxLiuConfig3Initial`, `dmrShockState`, `astroJetInflow`
- `Papers.«arxiv-2411.15001».d2q5PressureGqlDenom_typo_witness`
- `Papers.«arxiv-2411.15001».sedov_except_vs_center_energy_counterexample`

## Source correspondence

Corresponds to `main.tex` Section 4 (lines 706–967) and
Figures `figs/Sedov.pdf`, `figs/Sedov_diag.pdf`. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators CompressibleEuler Filter Matrix

noncomputable section

namespace Papers.arxiv_2411_15001

open PaperLib VectorialLBM

/-! ### 1. Section 4 Setup: Primitive-to-Conservative Map and CFL Relation -/

section Sec4Setup

/-- Ideal-gas conservative state `U = (ρ, (ρ v₁, ρ v₂), p / (γ - 1) + ½ ρ (v₁² + v₂²))` from
primitive variables `(ρ, v₁, v₂, p)`. -/
def consOfPrimitive2D (γ ρ v₁ v₂ p : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (ρ, WithLp.toLp 2 ![ρ * v₁, ρ * v₂], p / (γ - 1) + (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2))

theorem consOfPrimitive2D_def (γ ρ v₁ v₂ p : ℝ) :
    consOfPrimitive2D γ ρ v₁ v₂ p =
      (ρ, WithLp.toLp 2 ![ρ * v₁, ρ * v₂], p / (γ - 1) + (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2)) := rfl

@[simp, grind =] theorem consOfPrimitive2D_fst (γ ρ v₁ v₂ p : ℝ) :
    (consOfPrimitive2D γ ρ v₁ v₂ p).1 = ρ := rfl

@[simp, grind =] theorem consOfPrimitive2D_momentum_zero (γ ρ v₁ v₂ p : ℝ) :
    (consOfPrimitive2D γ ρ v₁ v₂ p).2.1 0 = ρ * v₁ := rfl

@[simp, grind =] theorem consOfPrimitive2D_momentum_one (γ ρ v₁ v₂ p : ℝ) :
    (consOfPrimitive2D γ ρ v₁ v₂ p).2.1 1 = ρ * v₂ := rfl

@[simp, grind =] theorem consOfPrimitive2D_energy (γ ρ v₁ v₂ p : ℝ) :
    (consOfPrimitive2D γ ρ v₁ v₂ p).2.2 =
      p / (γ - 1) + (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2) := rfl

theorem consOfPrimitive2D_mem {γ ρ v₁ v₂ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    consOfPrimitive2D γ ρ v₁ v₂ p ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [eulerAdmissibleSet_two_iff_velocity, consOfPrimitive2D_fst, consOfPrimitive2D_momentum_zero,
    consOfPrimitive2D_momentum_one, consOfPrimitive2D_energy]
  refine ⟨hρ, ?_⟩
  rw [mul_div_cancel_left₀ v₁ hρ.ne', mul_div_cancel_left₀ v₂ hρ.ne']
  have hden : 0 < γ - 1 := sub_pos.mpr hγ
  linarith [div_pos hp hden]

@[simp] theorem eulerPressureOfCons_consOfPrimitive2D {γ ρ v₁ v₂ p : ℝ}
    (hγ : 1 < γ) (hρ : ρ ≠ 0) :
    CompressibleEuler.eulerPressureOfCons γ (consOfPrimitive2D γ ρ v₁ v₂ p) = p := by
  rw [eulerPressureOfCons_two_eq (γ := γ) hρ, consOfPrimitive2D_fst,
    consOfPrimitive2D_momentum_zero, consOfPrimitive2D_momentum_one, consOfPrimitive2D_energy,
    mul_div_cancel_left₀ v₁ hρ, mul_div_cancel_left₀ v₂ hρ]
  have h1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  field_simp [h1]
  ring

theorem velocityOfCons_consOfPrimitive2D {γ ρ v₁ v₂ p : ℝ} (hρ : ρ ≠ 0) :
    CompressibleEuler.velocityOfCons (consOfPrimitive2D γ ρ v₁ v₂ p) 0 = v₁ ∧
      CompressibleEuler.velocityOfCons (consOfPrimitive2D γ ρ v₁ v₂ p) 1 = v₂ := by
  simp only [CompressibleEuler.velocityOfCons_apply, consOfPrimitive2D_fst,
    consOfPrimitive2D_momentum_zero, consOfPrimitive2D_momentum_one]
  exact ⟨mul_div_cancel_left₀ v₁ hρ, mul_div_cancel_left₀ v₂ hρ⟩

theorem polytropicSoundSpeedSq_consOfPrimitive2D {γ ρ v₁ v₂ p : ℝ}
    (hγ : 1 < γ) (hρ : ρ ≠ 0) :
    CompressibleEuler.polytropicSoundSpeedSq γ (consOfPrimitive2D γ ρ v₁ v₂ p).1
        (CompressibleEuler.eulerPressureOfCons γ (consOfPrimitive2D γ ρ v₁ v₂ p)) =
      γ * p / ρ := by
  rw [CompressibleEuler.polytropicSoundSpeedSq_def, consOfPrimitive2D_fst,
    eulerPressureOfCons_consOfPrimitive2D hγ hρ]

/-- Section 4 rest-weight choice `α = 1 / 2` (`main.tex` line 708), minimal value ensuring the
convex decomposition `1 / 2 ≤ α < 1`. -/
def d2q5Sec4Alpha : ℝ := 1 / 2

theorem d2q5Sec4Alpha_def : d2q5Sec4Alpha = 1 / 2 := rfl

/-- Section 4 kinetic speed $a^n = 4\lambda^n$ (`main.tex` line 710), matching `2 * β * λ / (1 - α)`
at `α = 1 / 2` and `β = 1`. -/
def d2q5Sec4Speed (lam : ℝ) : ℝ := 4 * lam

theorem d2q5Sec4Speed_def (lam : ℝ) : d2q5Sec4Speed lam = 4 * lam := rfl

theorem d2q5Sec4Speed_eq_bouchut (lam : ℝ) :
    d2q5Sec4Speed lam = 2 * 1 * lam / (1 - d2q5Sec4Alpha) := by
  rw [d2q5Sec4Speed_def, d2q5Sec4Alpha_def]; ring

theorem cfl_eq_quarter {lam dt dx : ℝ} (hlam : 0 < lam) (hdx : dx ≠ 0)
    (hstream : dt * (4 * lam) = dx) :
    lam * dt / dx = 1 / 4 := by
  have hdt : dt = dx / (4 * lam) := eq_div_of_mul_eq (by positivity) hstream
  rw [hdt]; field_simp [hlam.ne', hdx]

end Sec4Setup

/-! ### 2. Section 4.1: Sinusoidal Entropy Wave (§4.1, Lines 714–788) -/

section SinusEntropyWave

/-- Adiabatic index $\gamma = 1.4 = 7 / 5$ used in Section 4.1 and standard air cases. -/
def d2q5AirGamma : ℝ := 7 / 5

/-- Initial density $\rho_0(x, y) = 1 + 0.1 \sin(2\pi(x + y))$ of the 2D sinusoidal entropy wave
(`main.tex` line 719). -/
def sinusEntropyRho0 (x y : ℝ) : ℝ := 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x + y))

theorem sinusEntropyRho0_def (x y : ℝ) :
    sinusEntropyRho0 x y = 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (x + y)) := rfl

theorem sinusEntropyRho0_bounds (x y : ℝ) :
    9 / 10 ≤ sinusEntropyRho0 x y ∧ sinusEntropyRho0 x y ≤ 11 / 10 := by
  rw [sinusEntropyRho0_def]
  have h1 := Real.neg_one_le_sin (2 * Real.pi * (x + y))
  have h2 := Real.sin_le_one (2 * Real.pi * (x + y))
  constructor <;> linarith

theorem sinusEntropyRho0_pos (x y : ℝ) : 0 < sinusEntropyRho0 x y := by
  linarith [(sinusEntropyRho0_bounds x y).1]

/-- Initial conservative state $(\rho_0, \mathbf{v}_0, p_0)$ of Section 4.1 (`(1 + 0.1 sin(2π(x+y)),
1, 1, 1)` with $\gamma = 7 / 5$). -/
def sinusEntropyWave0 (x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consOfPrimitive2D d2q5AirGamma (sinusEntropyRho0 x y) 1 1 1

theorem sinusEntropyWave0_def (x y : ℝ) :
    sinusEntropyWave0 x y = consOfPrimitive2D d2q5AirGamma (sinusEntropyRho0 x y) 1 1 1 := rfl

/-- Exact traveling-wave solution $\mathbf{u}(x, y, t) = \mathbf{u}_0(x - t, y - t)$ (`main.tex`
line 721). -/
def sinusEntropyWave (x y t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  sinusEntropyWave0 (x - t) (y - t)

theorem sinusEntropyWave_def (x y t : ℝ) :
    sinusEntropyWave x y t = sinusEntropyWave0 (x - t) (y - t) := rfl

theorem sinusEntropyWave0_periodic (x y : ℝ) :
    sinusEntropyWave0 (x + 1) y = sinusEntropyWave0 x y ∧
      sinusEntropyWave0 x (y + 1) = sinusEntropyWave0 x y := by
  have hx : Real.sin (2 * Real.pi * (x + 1 + y)) = Real.sin (2 * Real.pi * (x + y)) := by
    rw [show 2 * Real.pi * (x + 1 + y) = 2 * Real.pi * (x + y) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hy : Real.sin (2 * Real.pi * (x + (y + 1))) = Real.sin (2 * Real.pi * (x + y)) := by
    rw [show 2 * Real.pi * (x + (y + 1)) = 2 * Real.pi * (x + y) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  constructor
  · simp only [sinusEntropyWave0_def, consOfPrimitive2D_def, sinusEntropyRho0_def, hx]
  · simp only [sinusEntropyWave0_def, consOfPrimitive2D_def, sinusEntropyRho0_def, hy]

theorem sinusEntropyWave_periodic_time (x y : ℝ) :
    sinusEntropyWave x y 1 = sinusEntropyWave0 x y := by
  have hs : Real.sin (2 * Real.pi * ((x - 1) + (y - 1))) =
      Real.sin (2 * Real.pi * (x + y)) := by
    rw [show 2 * Real.pi * ((x - 1) + (y - 1)) = 2 * Real.pi * (x + y) - 2 * (2 * Real.pi) by
      ring, show 2 * Real.pi * (x + y) - 2 * (2 * Real.pi) =
        (2 * Real.pi * (x + y) - 2 * Real.pi) - 2 * Real.pi by ring,
      Real.sin_sub_two_pi, Real.sin_sub_two_pi]
  simp only [sinusEntropyWave_def, sinusEntropyWave0_def, consOfPrimitive2D_def,
    sinusEntropyRho0_def, hs]

theorem sinusEntropyWave0_mem (x y : ℝ) :
    sinusEntropyWave0 x y ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
  consOfPrimitive2D_mem (by dsimp only [d2q5AirGamma]; norm_num)
    (sinusEntropyRho0_pos x y) zero_lt_one

theorem sinusEntropyWave_mem (x y t : ℝ) :
    sinusEntropyWave x y t ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
  sinusEntropyWave0_mem (x - t) (y - t)

private lemma hasDerivAt_sinusRho_arg (f : ℝ → ℝ) {a x : ℝ}
    (hf : HasDerivAt f a x) :
    HasDerivAt (fun s ↦ 1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * f s))
      ((1 / 10 : ℝ) * (2 * Real.pi * a * Real.cos (2 * Real.pi * f x))) x := by
  have h1 : HasDerivAt (fun s ↦ 2 * Real.pi * f s) (2 * Real.pi * a) x := by
    convert hf.const_mul (2 * Real.pi) using 1
  have h2 := HasDerivAt.sin h1
  convert (h2.const_mul (1 / 10 : ℝ)).const_add (1 : ℝ) using 1
  ring

private lemma hasDerivAt_sinusWave_of_arg (f : ℝ → ℝ) {a x : ℝ}
    (hf : HasDerivAt f a x) :
    HasDerivAt (fun s ↦ consOfPrimitive2D d2q5AirGamma
        (1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * f s)) 1 1 1)
      (((1 / 10 : ℝ) * (2 * Real.pi * a * Real.cos (2 * Real.pi * f x))) •
        ((1 : ℝ), WithLp.toLp 2 ![(1 : ℝ), 1], (1 : ℝ))) x := by
  have hr := hasDerivAt_sinusRho_arg f hf
  have hρeq : (fun s ↦ consOfPrimitive2D d2q5AirGamma
        (1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * f s)) 1 1 1) =
      fun s ↦ (1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * f s)) •
        ((1 : ℝ), WithLp.toLp 2 ![(1 : ℝ), 1], (1 : ℝ)) +
        ((0 : ℝ), 0, (1 : ℝ) / (d2q5AirGamma - 1)) := by
    funext s
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [consOfPrimitive2D_def]
    · ext i; fin_cases i <;> simp [consOfPrimitive2D_def]
    · simp only [Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one, consOfPrimitive2D_energy,
        one_pow]
      ring
  rw [hρeq]
  exact (hr.smul_const ((1 : ℝ), WithLp.toLp 2 ![(1 : ℝ), 1], (1 : ℝ))).add_const
    ((0 : ℝ), 0, (1 : ℝ) / (d2q5AirGamma - 1))

private lemma eulerFlux_sinusEntropy (x y t : ℝ) :
    CompressibleEuler.eulerFlux d2q5AirGamma 0 (sinusEntropyWave x y t) =
      sinusEntropyWave x y t + (0, WithLp.toLp 2 ![1, 0], 1) ∧
      CompressibleEuler.eulerFlux d2q5AirGamma 1 (sinusEntropyWave x y t) =
        sinusEntropyWave x y t + (0, WithLp.toLp 2 ![0, 1], 1) := by
  have hρ : (sinusEntropyWave x y t).1 ≠ 0 :=
    (sinusEntropyRho0_pos (x - t) (y - t)).ne'
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  have hp : CompressibleEuler.eulerPressureOfCons d2q5AirGamma (sinusEntropyWave x y t) = 1 := by
    rw [sinusEntropyWave_def, sinusEntropyWave0_def]
    exact eulerPressureOfCons_consOfPrimitive2D hγ hρ
  have hfx := eulerFlux_zero_eq (γ := d2q5AirGamma) hρ
  have hfy := eulerFlux_one_eq (γ := d2q5AirGamma) hρ
  have h1 : (sinusEntropyWave x y t).2.1 0 / (sinusEntropyWave x y t).1 = 1 := by
    rw [sinusEntropyWave_def, sinusEntropyWave0_def, consOfPrimitive2D_momentum_zero,
      consOfPrimitive2D_fst, mul_one]
    rw [sinusEntropyWave_def, sinusEntropyWave0_def, consOfPrimitive2D_fst] at hρ
    exact div_self hρ
  have h2 : (sinusEntropyWave x y t).2.1 1 / (sinusEntropyWave x y t).1 = 1 := by
    rw [sinusEntropyWave_def, sinusEntropyWave0_def, consOfPrimitive2D_momentum_one,
      consOfPrimitive2D_fst, mul_one]
    rw [sinusEntropyWave_def, sinusEntropyWave0_def, consOfPrimitive2D_fst] at hρ
    exact div_self hρ
  constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hfx.1, h1, mul_one]; simp [sinusEntropyWave_def, sinusEntropyWave0_def]
  · ext i; fin_cases i
    · change (CompressibleEuler.eulerFlux d2q5AirGamma 0 (sinusEntropyWave x y t)).2.1 0 =
        (sinusEntropyWave x y t + (0, WithLp.toLp 2 ![1, 0], 1)).2.1 0
      rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, hfx.2.1, h1, hp, one_pow, mul_one]
      simp [sinusEntropyWave_def, sinusEntropyWave0_def]
    · change (CompressibleEuler.eulerFlux d2q5AirGamma 0 (sinusEntropyWave x y t)).2.1 1 =
        (sinusEntropyWave x y t + (0, WithLp.toLp 2 ![1, 0], 1)).2.1 1
      rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, hfx.2.2.1, h1, h2, mul_one, mul_one]
      simp [sinusEntropyWave_def, sinusEntropyWave0_def]
  · rw [Prod.snd_add, Prod.snd_add]
    dsimp only
    rw [hfx.2.2.2, h1, hp, mul_one]
  · rw [hfy.1, h2, mul_one]; simp [sinusEntropyWave_def, sinusEntropyWave0_def]
  · ext i; fin_cases i
    · change (CompressibleEuler.eulerFlux d2q5AirGamma 1 (sinusEntropyWave x y t)).2.1 0 =
        (sinusEntropyWave x y t + (0, WithLp.toLp 2 ![0, 1], 1)).2.1 0
      rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, hfy.2.1, h1, h2, mul_one, mul_one]
      simp [sinusEntropyWave_def, sinusEntropyWave0_def]
    · change (CompressibleEuler.eulerFlux d2q5AirGamma 1 (sinusEntropyWave x y t)).2.1 1 =
        (sinusEntropyWave x y t + (0, WithLp.toLp 2 ![0, 1], 1)).2.1 1
      rw [Prod.snd_add, Prod.fst_add, PiLp.add_apply, hfy.2.2.1, h2, hp, one_pow, mul_one]
      simp [sinusEntropyWave_def, sinusEntropyWave0_def]
  · rw [Prod.snd_add, Prod.snd_add]
    dsimp only
    rw [hfy.2.2.2, h2, hp, mul_one]

/-- **Exact PDE verification for Section 4.1 (`main.tex` line 721)**: `sinusEntropyWave x y t`
has explicit partial derivatives `ut`, `ux`, `uy` satisfying the 2D compressible Euler system
$\partial_t \mathbf{u} + \partial_x \mathbf{f}(\mathbf{u}) + \partial_y \mathbf{g}(\mathbf{u}) =
\mathbf{0}$ everywhere on $\mathbb{R}^3$. -/
theorem sinusEntropyWave_eulerPDE (x y t : ℝ) :
    let d := (1 / 10 : ℝ) * (2 * Real.pi * Real.cos (2 * Real.pi * ((x - t) + (y - t))))
    let v := ((1 : ℝ), WithLp.toLp 2 ![(1 : ℝ), 1], (1 : ℝ))
    let ut := (-2 * d) • v
    let ux := d • v
    let uy := d • v
    HasDerivAt (fun s ↦ sinusEntropyWave x y s) ut t ∧
      HasDerivAt (fun s ↦ CompressibleEuler.eulerFlux d2q5AirGamma 0
        (sinusEntropyWave s y t)) ux x ∧
      HasDerivAt (fun s ↦ CompressibleEuler.eulerFlux d2q5AirGamma 1
        (sinusEntropyWave x s t)) uy y ∧
      ut + ux + uy = 0 := by
  have hft : HasDerivAt (fun s ↦ (x - s) + (y - s)) (-2) t := by
    have ht1 : HasDerivAt (fun s ↦ x - s) (-1) t := by
      simpa [Pi.sub_def] using (hasDerivAt_const t x).sub (hasDerivAt_id t)
    have ht2 : HasDerivAt (fun s ↦ y - s) (-1) t := by
      simpa [Pi.sub_def] using (hasDerivAt_const t y).sub (hasDerivAt_id t)
    convert ht1.add ht2 using 1
    norm_num
  have hfxa : HasDerivAt (fun s ↦ (s - t) + (y - t)) 1 x := by
    simpa [Pi.add_def, Pi.sub_def] using ((hasDerivAt_id x).sub_const t).add_const (y - t)
  have hfya : HasDerivAt (fun s ↦ (x - t) + (s - t)) 1 y := by
    have hy1 : HasDerivAt (fun s ↦ s - t) 1 y := by
      simpa [Pi.sub_def] using (hasDerivAt_id y).sub_const t
    simpa [Pi.add_def] using hy1.const_add (x - t)
  have ht := hasDerivAt_sinusWave_of_arg (fun s ↦ (x - s) + (y - s)) hft
  have hx := hasDerivAt_sinusWave_of_arg (fun s ↦ (s - t) + (y - t)) hfxa
  have hy := hasDerivAt_sinusWave_of_arg (fun s ↦ (x - t) + (s - t)) hfya
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun s ↦ sinusEntropyWave x y s) = fun s ↦ consOfPrimitive2D d2q5AirGamma
        (1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * ((x - s) + (y - s)))) 1 1 1 := rfl
    rw [hfn]
    convert ht using 1
    congr 1; ring
  · have hfx : (fun s ↦ CompressibleEuler.eulerFlux d2q5AirGamma 0 (sinusEntropyWave s y t)) =
        fun s ↦ consOfPrimitive2D d2q5AirGamma
          (1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * ((s - t) + (y - t)))) 1 1 1 +
          (0, WithLp.toLp 2 ![1, 0], 1) := by
      funext s; exact (eulerFlux_sinusEntropy s y t).1
    rw [hfx]
    convert hx.add_const ((0 : ℝ), WithLp.toLp 2 ![(1 : ℝ), 0], (1 : ℝ)) using 1
    simp only [mul_one]
  · have hfy : (fun s ↦ CompressibleEuler.eulerFlux d2q5AirGamma 1 (sinusEntropyWave x s t)) =
        fun s ↦ consOfPrimitive2D d2q5AirGamma
          (1 + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * ((x - t) + (s - t)))) 1 1 1 +
          (0, WithLp.toLp 2 ![0, 1], 1) := by
      funext s; exact (eulerFlux_sinusEntropy x s t).2
    rw [hfy]
    convert hy.add_const ((0 : ℝ), WithLp.toLp 2 ![(0 : ℝ), 1], (1 : ℝ)) using 1
    simp only [mul_one]
  · module

/-- Exact Section 4.1 wave-speed bound `4 * d2q5LocalWaveSpeed d2q5AirGamma (sinusEntropyWave0 x y)
≤ 107 / 10` (`main.tex` line 721: $a^n = 10.7 \ge 4\lambda^n$ everywhere). -/
theorem sinusEntropyWave_four_mul_waveSpeed_le (x y : ℝ) :
    4 * d2q5LocalWaveSpeed d2q5AirGamma (sinusEntropyWave0 x y) ≤ 107 / 10 := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  have hρ := sinusEntropyRho0_pos x y
  have hlo := (sinusEntropyRho0_bounds x y).1
  have hvel : ‖CompressibleEuler.velocityOfCons (sinusEntropyWave0 x y)‖ = Real.sqrt 2 := by
    have hv : CompressibleEuler.velocityOfCons (sinusEntropyWave0 x y) 0 = 1 ∧
        CompressibleEuler.velocityOfCons (sinusEntropyWave0 x y) 1 = 1 := by
      rw [sinusEntropyWave0_def]
      exact velocityOfCons_consOfPrimitive2D (γ := d2q5AirGamma) (v₁ := 1) (v₂ := 1) (p := 1)
        hρ.ne'
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv.1, hv.2]
    norm_num
  have hcsq : CompressibleEuler.polytropicSoundSpeedSq d2q5AirGamma (sinusEntropyWave0 x y).1
      (CompressibleEuler.eulerPressureOfCons d2q5AirGamma (sinusEntropyWave0 x y)) =
      (7 / 5 : ℝ) / sinusEntropyRho0 x y := by
    rw [sinusEntropyWave0_def, polytropicSoundSpeedSq_consOfPrimitive2D hγ hρ.ne']
    dsimp only [d2q5AirGamma]; ring
  have hsq2 : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hcs : Real.sqrt ((7 / 5 : ℝ) / sinusEntropyRho0 x y) ≤ 125 / 100 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hρ]
    nlinarith
  rw [d2q5LocalWaveSpeed_def, hvel, hcsq]
  linarith

/-- Uniform Cartesian mesh `(Nx, Ny)` sampling of `sinusEntropyWave0` over `[0, 1]²`. -/
def sinusEntropyMeshInit (Nx Ny : ℤ) : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  fun p ↦ sinusEntropyWave0 ((p.1 : ℝ) / Nx) ((p.2 : ℝ) / Ny)

theorem sinusEntropyMeshInit_periodic {Nx Ny : ℤ} (hNx : Nx ≠ 0) (hNy : Ny ≠ 0) :
    IsPeriodicGrid Nx Ny (sinusEntropyMeshInit Nx Ny) := fun i j ↦ by
  simp only [sinusEntropyMeshInit]
  have hx : (((i + Nx : ℤ) : ℝ) / Nx) = (i : ℝ) / Nx + 1 := by
    push_cast; field_simp [Int.cast_ne_zero.mpr hNx]
  have hy : (((j + Ny : ℤ) : ℝ) / Ny) = (j : ℝ) / Ny + 1 := by
    push_cast; field_simp [Int.cast_ne_zero.mpr hNy]
  exact ⟨by rw [hx, (sinusEntropyWave0_periodic _ _).1],
    by rw [hy, (sinusEntropyWave0_periodic _ _).2]⟩

private lemma sinusEntropy_beta_le {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny) :
    1 ≤ (107 / 10 : ℝ) /
      (4 * d2q5PeriodicMaxWaveSpeed d2q5AirGamma Nx Ny (sinusEntropyMeshInit Nx Ny) hNx hNy) := by
  have hmax_pos : 0 < d2q5PeriodicMaxWaveSpeed d2q5AirGamma Nx Ny
      (sinusEntropyMeshInit Nx Ny) hNx hNy := by
    have h00 : ((0 : ℤ), (0 : ℤ)) ∈ d2q5PeriodicDomain Nx Ny := by
      simp only [d2q5PeriodicDomain_def, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩
    have h0 : 0 < d2q5LocalWaveSpeed d2q5AirGamma (sinusEntropyMeshInit Nx Ny (0, 0)) := by
      rw [d2q5LocalWaveSpeed_def]
      have hs : 0 < ‖CompressibleEuler.velocityOfCons (sinusEntropyMeshInit Nx Ny (0, 0))‖ := by
        have hρ := sinusEntropyRho0_pos (((0 : ℤ) : ℝ) / Nx) (((0 : ℤ) : ℝ) / Ny)
        have hv : CompressibleEuler.velocityOfCons (sinusEntropyMeshInit Nx Ny (0, 0)) 0 = 1 ∧
            CompressibleEuler.velocityOfCons (sinusEntropyMeshInit Nx Ny (0, 0)) 1 = 1 := by
          dsimp only [sinusEntropyMeshInit]
          rw [sinusEntropyWave0_def]
          exact velocityOfCons_consOfPrimitive2D (γ := d2q5AirGamma) (v₁ := 1) (v₂ := 1)
            (p := 1) hρ.ne'
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hv.1, hv.2]
        exact Real.sqrt_pos.mpr (by norm_num)
      linarith [Real.sqrt_nonneg (CompressibleEuler.polytropicSoundSpeedSq d2q5AirGamma
        (sinusEntropyMeshInit Nx Ny (0, 0)).1
        (CompressibleEuler.eulerPressureOfCons d2q5AirGamma (sinusEntropyMeshInit Nx Ny (0, 0))))]
    exact lt_of_lt_of_le h0 (Finset.le_sup' (fun r ↦ d2q5LocalWaveSpeed d2q5AirGamma
      (sinusEntropyMeshInit Nx Ny r)) h00)
  rw [le_div_iff₀ (by positivity), one_mul]
  rw [d2q5PeriodicMaxWaveSpeed_def, ← Finset.sup'_const
    (d2q5PeriodicDomain_nonempty hNx hNy) (107 / 10 : ℝ)]
  have hle : (d2q5PeriodicDomain Nx Ny).sup' (d2q5PeriodicDomain_nonempty hNx hNy)
      (fun r ↦ d2q5LocalWaveSpeed d2q5AirGamma (sinusEntropyMeshInit Nx Ny r)) ≤
      (107 / 10 : ℝ) / 4 := by
    rw [Finset.sup'_le_iff]
    intro r _
    dsimp only [sinusEntropyMeshInit]
    linarith [sinusEntropyWave_four_mul_waveSpeed_le ((r.1 : ℝ) / Nx) ((r.2 : ℝ) / Ny)]
  rw [Finset.sup'_const]
  linarith

/-- **Section 4.1 unconditional multi-step preservation for `sinusEntropyMeshInit`** (PP, LMP,
RLMP) under dynamic automatic wave-speed selection `a^n = 4 * λ^n` (`main.tex` line 710):
initializing `u^0 = M(u_0)` on any periodic `Nx × Ny` grid preserves periodicity,
$\mathcal{G}_2$-admissibility, positive density and pressure, and the respective LMP/RLMP bounds
for every step $n \in \mathbb{N}$, together with the initial bound $4\lambda^0 \le 10.7$. (See
`sinusEntropyWave_constSpeed_oneStep` and `sinusEntropyWave_constSpeed_traj` for the fixed-speed
`a^n = 10.7` choice of `main.tex` line 721.) -/
theorem sinusEntropyWave_combined_traj {Nx Ny : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {eps a0 : ℝ} (heps : 0 < eps) :
    let γ := d2q5AirGamma
    let α := d2q5Sec4Alpha
    let F0 := CompressibleEuler.eulerFlux γ 0
    let F1 := CompressibleEuler.eulerFlux γ 1
    let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (sinusEntropyMeshInit Nx Ny q)
    let θppX := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterX F0 α a eps uDist q.1 q.2
    let θppY := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterY F1 α a eps uDist q.1 q.2
    let θlmpX := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterX F0 F1 α a eps uDist q.1 q.2
    let θlmpY := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedLmpLimiterY F0 F1 α a eps uDist q.1 q.2
    let θrlmpX := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist q.1 q.2
    let θrlmpY := fun a uDist (q : ℤ × ℤ) ↦ d2q5CombinedRlmpLimiterY F0 F1 α a eps uDist q.1 q.2
    let β1 : ℕ → ℝ := fun _ ↦ 1
    (∀ (n : ℕ) (p : ℤ × ℤ),
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β1 id θppX θppY uDist0
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p)) ∧
    (∀ (n : ℕ) (p : ℤ × ℤ),
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β1 id θlmpX θlmpY uDist0
      let a_n := 2 * β1 n *
        d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α)
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5LmpLower F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5LmpUpper F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2) ∧
    (∀ (n : ℕ) (p : ℤ × ℤ),
      let traj := d2q5BlendedPeriodicTraj γ α Nx Ny hNx hNy β1 id θrlmpX θrlmpY uDist0
      let a_n := 2 * β1 n *
        d2q5PeriodicMaxWaveSpeed γ Nx Ny (d2q5MacroOfDist (traj n)) hNx hNy / (1 - α)
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5RlmpLower F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5RlmpUpper F0 F1 α a_n (d2q5MacroOfDist (traj n)) p.1 p.2) ∧
    (4 * d2q5PeriodicMaxWaveSpeed γ Nx Ny (sinusEntropyMeshInit Nx Ny) hNx hNy ≤ 107 / 10 ∧
      1 ≤ (107 / 10 : ℝ) /
        (4 * d2q5PeriodicMaxWaveSpeed γ Nx Ny (sinusEntropyMeshInit Nx Ny) hNx hNy)) := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  have hαlo : (1 / 2 : ℝ) ≤ d2q5Sec4Alpha := by dsimp only [d2q5Sec4Alpha]; norm_num
  have hαhi : d2q5Sec4Alpha < 1 := by dsimp only [d2q5Sec4Alpha]; norm_num
  have hper := sinusEntropyMeshInit_periodic hNx.ne' hNy.ne'
  have hinit : ∀ p ∈ d2q5PeriodicDomain Nx Ny,
      sinusEntropyMeshInit Nx Ny p ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
    fun p _ ↦ sinusEntropyWave0_mem _ _
  have hmax : 4 * d2q5PeriodicMaxWaveSpeed d2q5AirGamma Nx Ny
      (sinusEntropyMeshInit Nx Ny) hNx hNy ≤ 107 / 10 := by
    have hsup : d2q5PeriodicMaxWaveSpeed d2q5AirGamma Nx Ny (sinusEntropyMeshInit Nx Ny) hNx hNy ≤
        (107 / 10 : ℝ) / 4 := by
      rw [d2q5PeriodicMaxWaveSpeed_def, Finset.sup'_le_iff]
      intro r _
      dsimp only [sinusEntropyMeshInit]
      linarith [sinusEntropyWave_four_mul_waveSpeed_le ((r.1 : ℝ) / Nx) ((r.2 : ℝ) / Ny)]
    linarith
  exact ⟨d2q5BlendedPeriodicTraj_init_eq_combined_pp hNx hNy hγ hαlo hαhi (fun _ ↦ le_rfl)
      heps hper hinit,
    d2q5BlendedPeriodicTraj_init_eq_combined_lmp hNx hNy hγ hαlo hαhi (fun _ ↦ le_rfl)
      heps hper hinit,
    d2q5BlendedPeriodicTraj_init_eq_combined_rlmp hNx hNy hγ hαlo hαhi (fun _ ↦ le_rfl)
      heps hper hinit,
    hmax, sinusEntropy_beta_le hNx hNy⟩

private lemma sinusEntropyMeshInit_wave_le (Nx Ny : ℤ) (q : ℤ × ℤ) (d : Fin 2) :
    |CompressibleEuler.velocityOfCons (sinusEntropyMeshInit Nx Ny q) d| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq d2q5AirGamma
        (sinusEntropyMeshInit Nx Ny q).1
        (CompressibleEuler.eulerPressureOfCons d2q5AirGamma (sinusEntropyMeshInit Nx Ny q))) ≤
      (107 / 10 : ℝ) / 4 := by
  have hloc := abs_velocity_add_soundSpeed_le_d2q5LocalWaveSpeed d2q5AirGamma
    (sinusEntropyMeshInit Nx Ny q) d
  have h4 := sinusEntropyWave_four_mul_waveSpeed_le ((q.1 : ℝ) / Nx) ((q.2 : ℝ) / Ny)
  exact hloc.trans (by dsimp only [sinusEntropyMeshInit]; linarith)

/-- **Section 4.1 unconditional one-step preservation at constant speed `a = 10.7`** (`main.tex`
line 721): starting from `u^0 = M(u_0)` on `sinusEntropyMeshInit`, one step at fixed kinetic speed
`a = 107 / 10` preserves $\mathcal{G}_2$-admissibility, positive density and pressure, and the
LMP/RLMP density bounds unconditionally for all three combined limiters. -/
theorem sinusEntropyWave_constSpeed_oneStep (Nx Ny : ℤ) {eps a0 : ℝ} (heps : 0 < eps)
    (p : ℤ × ℤ) :
    let γ := d2q5AirGamma
    let α := d2q5Sec4Alpha
    let a : ℝ := 107 / 10
    let F0 := CompressibleEuler.eulerFlux γ 0
    let F1 := CompressibleEuler.eulerFlux γ 1
    let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (sinusEntropyMeshInit Nx Ny q)
    let θppX := fun q : ℤ × ℤ ↦ d2q5CombinedPpLimiterX F0 α a eps uDist0 q.1 q.2
    let θppY := fun q : ℤ × ℤ ↦ d2q5CombinedPpLimiterY F1 α a eps uDist0 q.1 q.2
    let θlmpX := fun q : ℤ × ℤ ↦ d2q5CombinedLmpLimiterX F0 F1 α a eps uDist0 q.1 q.2
    let θlmpY := fun q : ℤ × ℤ ↦ d2q5CombinedLmpLimiterY F0 F1 α a eps uDist0 q.1 q.2
    let θrlmpX := fun q : ℤ × ℤ ↦ d2q5CombinedRlmpLimiterX F0 F1 α a eps uDist0 q.1 q.2
    let θrlmpY := fun q : ℤ × ℤ ↦ d2q5CombinedRlmpLimiterY F0 F1 α a eps uDist0 q.1 q.2
    (d2q5BlendedMacroStep F0 F1 α a θppX θppY uDist0 p.1 p.2 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < (d2q5BlendedMacroStep F0 F1 α a θppX θppY uDist0 p.1 p.2).1 ∧
      0 < CompressibleEuler.eulerPressureOfCons γ
        (d2q5BlendedMacroStep F0 F1 α a θppX θppY uDist0 p.1 p.2)) ∧
    (d2q5BlendedMacroStep F0 F1 α a θlmpX θlmpY uDist0 p.1 p.2 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < (d2q5BlendedMacroStep F0 F1 α a θlmpX θlmpY uDist0 p.1 p.2).1 ∧
      0 < CompressibleEuler.eulerPressureOfCons γ
        (d2q5BlendedMacroStep F0 F1 α a θlmpX θlmpY uDist0 p.1 p.2) ∧
      d2q5LmpLower F0 F1 α a (d2q5MacroOfDist uDist0) p.1 p.2 ≤
        (d2q5BlendedMacroStep F0 F1 α a θlmpX θlmpY uDist0 p.1 p.2).1 ∧
      (d2q5BlendedMacroStep F0 F1 α a θlmpX θlmpY uDist0 p.1 p.2).1 ≤
        d2q5LmpUpper F0 F1 α a (d2q5MacroOfDist uDist0) p.1 p.2) ∧
    (d2q5BlendedMacroStep F0 F1 α a θrlmpX θrlmpY uDist0 p.1 p.2 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < (d2q5BlendedMacroStep F0 F1 α a θrlmpX θrlmpY uDist0 p.1 p.2).1 ∧
      0 < CompressibleEuler.eulerPressureOfCons γ
        (d2q5BlendedMacroStep F0 F1 α a θrlmpX θrlmpY uDist0 p.1 p.2) ∧
      d2q5RlmpLower F0 F1 α a (d2q5MacroOfDist uDist0) p.1 p.2 ≤
        (d2q5BlendedMacroStep F0 F1 α a θrlmpX θrlmpY uDist0 p.1 p.2).1 ∧
      (d2q5BlendedMacroStep F0 F1 α a θrlmpX θrlmpY uDist0 p.1 p.2).1 ≤
        d2q5RlmpUpper F0 F1 α a (d2q5MacroOfDist uDist0) p.1 p.2) := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  have hαlo : (1 / 2 : ℝ) ≤ d2q5Sec4Alpha := by dsimp only [d2q5Sec4Alpha]; norm_num
  have hαhi : d2q5Sec4Alpha < 1 := by dsimp only [d2q5Sec4Alpha]; norm_num
  have ha_eq : 2 * (1 : ℝ) * ((107 / 10 : ℝ) / 4) / (1 - d2q5Sec4Alpha) = 107 / 10 := by
    rw [d2q5Sec4Alpha_def]; ring
  have hadm : ∀ q : ℤ × ℤ,
      d2q5MacroOfDist (fun k r ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux d2q5AirGamma 0)
        (CompressibleEuler.eulerFlux d2q5AirGamma 1) d2q5Sec4Alpha a0 k
        (sinusEntropyMeshInit Nx Ny r)) q ∈ CompressibleEuler.eulerAdmissibleSet 2 := fun q ↦ by
    rw [d2q5MacroOfDist_maxwellian]; exact sinusEntropyWave0_mem _ _
  have hw : ∀ (q : ℤ × ℤ) (d : Fin 2),
      |CompressibleEuler.velocityOfCons (d2q5MacroOfDist
        (fun k r ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux d2q5AirGamma 0)
          (CompressibleEuler.eulerFlux d2q5AirGamma 1) d2q5Sec4Alpha a0 k
          (sinusEntropyMeshInit Nx Ny r)) q) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq d2q5AirGamma
          (d2q5MacroOfDist (fun k r ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux d2q5AirGamma 0)
            (CompressibleEuler.eulerFlux d2q5AirGamma 1) d2q5Sec4Alpha a0 k
            (sinusEntropyMeshInit Nx Ny r)) q).1
          (CompressibleEuler.eulerPressureOfCons d2q5AirGamma (d2q5MacroOfDist
            (fun k r ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux d2q5AirGamma 0)
              (CompressibleEuler.eulerFlux d2q5AirGamma 1) d2q5Sec4Alpha a0 k
              (sinusEntropyMeshInit Nx Ny r)) q))) ≤ (107 / 10 : ℝ) / 4 := fun q d ↦ by
    rw [d2q5MacroOfDist_maxwellian]; exact sinusEntropyMeshInit_wave_le Nx Ny q d
  have hpp := d2q5BlendedMacroStep_combined_pp (γ := d2q5AirGamma) (α := d2q5Sec4Alpha)
    (β := 1) (lam := (107 / 10) / 4) (i := p.1) (j := p.2) hγ hαlo hαhi le_rfl heps
    (hadm (p.1, p.2)) (hadm (p.1 - 1, p.2)) (hadm (p.1 + 1, p.2))
    (hadm (p.1, p.2 - 1)) (hadm (p.1, p.2 + 1))
    (hw (p.1, p.2) 0) (hw (p.1, p.2) 1) (hw (p.1 - 1, p.2) 0)
    (hw (p.1 + 1, p.2) 0) (hw (p.1, p.2 - 1) 1) (hw (p.1, p.2 + 1) 1)
  have hlmp := d2q5BlendedMacroStep_combined_lmp (γ := d2q5AirGamma) (α := d2q5Sec4Alpha)
    (β := 1) (lam := (107 / 10) / 4) (i := p.1) (j := p.2) hγ hαlo hαhi le_rfl heps
    (hadm (p.1, p.2)) (hadm (p.1 - 1, p.2)) (hadm (p.1 + 1, p.2))
    (hadm (p.1, p.2 - 1)) (hadm (p.1, p.2 + 1))
    (hw (p.1, p.2) 0) (hw (p.1, p.2) 1) (hw (p.1 - 1, p.2) 0)
    (hw (p.1 + 1, p.2) 0) (hw (p.1, p.2 - 1) 1) (hw (p.1, p.2 + 1) 1)
  have hlow : ∀ r s : ℤ,
      0 ≤ d2q5LmpLower (CompressibleEuler.eulerFlux d2q5AirGamma 0)
        (CompressibleEuler.eulerFlux d2q5AirGamma 1) d2q5Sec4Alpha (107 / 10)
        (d2q5MacroOfDist (fun k r ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux d2q5AirGamma 0)
          (CompressibleEuler.eulerFlux d2q5AirGamma 1) d2q5Sec4Alpha a0 k
          (sinusEntropyMeshInit Nx Ny r))) r s := fun r s ↦ by
    have hs := (d2q5StarStates_mem_eulerAdmissibleSet (γ := d2q5AirGamma) (α := d2q5Sec4Alpha)
      (β := 1) (lam := (107 / 10) / 4) (i := r) (j := s) hγ hαlo hαhi le_rfl
      (hadm (r, s)) (hadm (r - 1, s)) (hadm (r + 1, s)) (hadm (r, s - 1)) (hadm (r, s + 1))
      (hw (r, s) 0) (hw (r, s) 1) (hw (r - 1, s) 0) (hw (r + 1, s) 0)
      (hw (r, s - 1) 1) (hw (r, s + 1) 1)).2.2.2.2.1.le
    simpa only [ha_eq] using hs
  have hrlmp := d2q5BlendedMacroStep_combined_rlmp (γ := d2q5AirGamma) (α := d2q5Sec4Alpha)
    (β := 1) (lam := (107 / 10) / 4) (i := p.1) (j := p.2) hγ hαlo hαhi le_rfl heps
    (hadm (p.1, p.2)) (hadm (p.1 - 1, p.2)) (hadm (p.1 + 1, p.2))
    (hadm (p.1, p.2 - 1)) (hadm (p.1, p.2 + 1))
    (hw (p.1, p.2) 0) (hw (p.1, p.2) 1) (hw (p.1 - 1, p.2) 0)
    (hw (p.1 + 1, p.2) 0) (hw (p.1, p.2 - 1) 1) (hw (p.1, p.2 + 1) 1)
    (by rw [ha_eq]; exact hlow (p.1 - 1) p.2) (by rw [ha_eq]; exact hlow (p.1 + 1) p.2)
    (by rw [ha_eq]; exact hlow p.1 (p.2 - 1)) (by rw [ha_eq]; exact hlow p.1 (p.2 + 1))
  dsimp only at hpp hlmp hrlmp ⊢
  rw [ha_eq] at hpp hlmp hrlmp
  exact ⟨hpp, hlmp, hrlmp⟩

/-- **Section 4.1 multi-step preservation at constant kinetic speed `a^n = 10.7`** (`main.tex`
line 721): starting from `u^0 = M(u_0)` on `sinusEntropyMeshInit` with `a := fun _ ↦ 107 / 10`,
the `n = 0` Bouchut condition holds unconditionally by `sinusEntropyWave_four_mul_waveSpeed_le`;
whenever `4 * (|v_d| + c) ≤ 10.7` continues to hold along steps `n + 1`, PP, LMP, and RLMP
trajectories preserve $\mathcal{G}_2$-admissibility, positive density and pressure, and the
LMP/RLMP density bounds for all $n \in \mathbb{N}$. -/
theorem sinusEntropyWave_constSpeed_traj (Nx Ny : ℤ) {eps a0 : ℝ} (heps : 0 < eps)
    (hlamPp : ∀ (n : ℕ) (p : ℤ × ℤ) (d : Fin 2),
      let γ := d2q5AirGamma
      let α := d2q5Sec4Alpha
      let aConst : ℕ → ℝ := fun _ ↦ 107 / 10
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (sinusEntropyMeshInit Nx Ny q)
      let θx := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterX F0 α (aConst m) eps uDist q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦ d2q5CombinedPpLimiterY F1 α (aConst m) eps uDist q.1 q.2
      let u := d2q5MacroOfDist (d2q5BlendedTraj F0 F1 α aConst θx θy uDist0 (n + 1))
      4 * (|CompressibleEuler.velocityOfCons (u p) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
          (CompressibleEuler.eulerPressureOfCons γ (u p)))) ≤ 107 / 10)
    (hlamLmp : ∀ (n : ℕ) (p : ℤ × ℤ) (d : Fin 2),
      let γ := d2q5AirGamma
      let α := d2q5Sec4Alpha
      let aConst : ℕ → ℝ := fun _ ↦ 107 / 10
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (sinusEntropyMeshInit Nx Ny q)
      let θx := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedLmpLimiterX F0 F1 α (aConst m) eps uDist q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedLmpLimiterY F0 F1 α (aConst m) eps uDist q.1 q.2
      let u := d2q5MacroOfDist (d2q5BlendedTraj F0 F1 α aConst θx θy uDist0 (n + 1))
      4 * (|CompressibleEuler.velocityOfCons (u p) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
          (CompressibleEuler.eulerPressureOfCons γ (u p)))) ≤ 107 / 10)
    (hlamRlmp : ∀ (n : ℕ) (p : ℤ × ℤ) (d : Fin 2),
      let γ := d2q5AirGamma
      let α := d2q5Sec4Alpha
      let aConst : ℕ → ℝ := fun _ ↦ 107 / 10
      let F0 := CompressibleEuler.eulerFlux γ 0
      let F1 := CompressibleEuler.eulerFlux γ 1
      let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (sinusEntropyMeshInit Nx Ny q)
      let θx := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedRlmpLimiterX F0 F1 α (aConst m) eps uDist q.1 q.2
      let θy := fun m uDist (q : ℤ × ℤ) ↦
        d2q5CombinedRlmpLimiterY F0 F1 α (aConst m) eps uDist q.1 q.2
      let u := d2q5MacroOfDist (d2q5BlendedTraj F0 F1 α aConst θx θy uDist0 (n + 1))
      4 * (|CompressibleEuler.velocityOfCons (u p) d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u p).1
          (CompressibleEuler.eulerPressureOfCons γ (u p)))) ≤ 107 / 10) :
    let γ := d2q5AirGamma
    let α := d2q5Sec4Alpha
    let aConst : ℕ → ℝ := fun _ ↦ 107 / 10
    let F0 := CompressibleEuler.eulerFlux γ 0
    let F1 := CompressibleEuler.eulerFlux γ 1
    let uDist0 := fun k q ↦ d2q5Maxwellian F0 F1 α a0 k (sinusEntropyMeshInit Nx Ny q)
    let θppX := fun m uDist (q : ℤ × ℤ) ↦
      d2q5CombinedPpLimiterX F0 α (aConst m) eps uDist q.1 q.2
    let θppY := fun m uDist (q : ℤ × ℤ) ↦
      d2q5CombinedPpLimiterY F1 α (aConst m) eps uDist q.1 q.2
    let θlmpX := fun m uDist (q : ℤ × ℤ) ↦
      d2q5CombinedLmpLimiterX F0 F1 α (aConst m) eps uDist q.1 q.2
    let θlmpY := fun m uDist (q : ℤ × ℤ) ↦
      d2q5CombinedLmpLimiterY F0 F1 α (aConst m) eps uDist q.1 q.2
    let θrlmpX := fun m uDist (q : ℤ × ℤ) ↦
      d2q5CombinedRlmpLimiterX F0 F1 α (aConst m) eps uDist q.1 q.2
    let θrlmpY := fun m uDist (q : ℤ × ℤ) ↦
      d2q5CombinedRlmpLimiterY F0 F1 α (aConst m) eps uDist q.1 q.2
    (∀ (n : ℕ) (p : ℤ × ℤ),
      let traj := d2q5BlendedTraj F0 F1 α aConst θppX θppY uDist0
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p)) ∧
    (∀ (n : ℕ) (p : ℤ × ℤ),
      let traj := d2q5BlendedTraj F0 F1 α aConst θlmpX θlmpY uDist0
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5LmpLower F0 F1 α (aConst n) (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5LmpUpper F0 F1 α (aConst n) (d2q5MacroOfDist (traj n)) p.1 p.2) ∧
    (∀ (n : ℕ) (p : ℤ × ℤ),
      let traj := d2q5BlendedTraj F0 F1 α aConst θrlmpX θrlmpY uDist0
      d2q5MacroOfDist (traj n) p ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
        0 < (d2q5MacroOfDist (traj n) p).1 ∧
        0 < CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist (traj n) p) ∧
        d2q5RlmpLower F0 F1 α (aConst n) (d2q5MacroOfDist (traj n)) p.1 p.2 ≤
          (d2q5MacroOfDist (traj (n + 1)) p).1 ∧
        (d2q5MacroOfDist (traj (n + 1)) p).1 ≤
          d2q5RlmpUpper F0 F1 α (aConst n) (d2q5MacroOfDist (traj n)) p.1 p.2) := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  have hαlo : (1 / 2 : ℝ) ≤ d2q5Sec4Alpha := by dsimp only [d2q5Sec4Alpha]; norm_num
  have hαhi : d2q5Sec4Alpha < 1 := by dsimp only [d2q5Sec4Alpha]; norm_num
  have ha_pt : 2 * (1 : ℝ) * ((107 / 10 : ℝ) / 4) / (1 - d2q5Sec4Alpha) = 107 / 10 := by
    rw [d2q5Sec4Alpha_def]; ring
  have hinit : ∀ p : ℤ × ℤ,
      d2q5MacroOfDist (fun k q ↦ d2q5Maxwellian (CompressibleEuler.eulerFlux d2q5AirGamma 0)
        (CompressibleEuler.eulerFlux d2q5AirGamma 1) d2q5Sec4Alpha a0 k
        (sinusEntropyMeshInit Nx Ny q)) p ∈ CompressibleEuler.eulerAdmissibleSet 2 := fun p ↦ by
    rw [d2q5MacroOfDist_maxwellian]; exact sinusEntropyWave0_mem _ _
  have hpp := d2q5BlendedTraj_combined_pp (γ := d2q5AirGamma) (α := d2q5Sec4Alpha)
    (β := fun _ ↦ 1) (lam := fun _ ↦ (107 / 10) / 4) hγ hαlo hαhi (fun _ ↦ le_rfl) heps hinit
    (fun n p d ↦ by
      dsimp only; simp_rw [ha_pt]
      cases n with
      | zero =>
        rw [d2q5BlendedTraj_zero, d2q5MacroOfDist_maxwellian]
        exact sinusEntropyMeshInit_wave_le Nx Ny p d
      | succ m => linarith [hlamPp m p d])
  have hlmp := d2q5BlendedTraj_combined_lmp (γ := d2q5AirGamma) (α := d2q5Sec4Alpha)
    (β := fun _ ↦ 1) (lam := fun _ ↦ (107 / 10) / 4) hγ hαlo hαhi (fun _ ↦ le_rfl) heps hinit
    (fun n p d ↦ by
      dsimp only; simp_rw [ha_pt]
      cases n with
      | zero =>
        rw [d2q5BlendedTraj_zero, d2q5MacroOfDist_maxwellian]
        exact sinusEntropyMeshInit_wave_le Nx Ny p d
      | succ m => linarith [hlamLmp m p d])
  have hrlmp := d2q5BlendedTraj_combined_rlmp (γ := d2q5AirGamma) (α := d2q5Sec4Alpha)
    (β := fun _ ↦ 1) (lam := fun _ ↦ (107 / 10) / 4) hγ hαlo hαhi (fun _ ↦ le_rfl) heps hinit
    (fun n p d ↦ by
      dsimp only; simp_rw [ha_pt]
      cases n with
      | zero =>
        rw [d2q5BlendedTraj_zero, d2q5MacroOfDist_maxwellian]
        exact sinusEntropyMeshInit_wave_le Nx Ny p d
      | succ m => linarith [hlamRlmp m p d])
  dsimp only at hpp hlmp hrlmp ⊢
  simp_rw [ha_pt] at hpp hlmp hrlmp
  exact ⟨hpp, hlmp, hrlmp⟩

end SinusEntropyWave

/-! ### 3. Sections 4.2–4.9 Benchmark Initial States and Admissibility Properties -/

section OtherBenchmarks

/-- Standard Sod shock tube initial state (`Sod1978`, Section 4.2, `N = 100`, `t = 0.2`, `γ = 1.4`).
-/
def sodInitial (x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if x < 1 / 2 then consOfPrimitive2D d2q5AirGamma 1 0 0 1
  else consOfPrimitive2D d2q5AirGamma (1 / 8) 0 0 (1 / 10)

theorem sodInitial_mem (x : ℝ) : sodInitial x ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  dsimp only [sodInitial]
  split_ifs <;> exact consOfPrimitive2D_mem hγ (by norm_num) (by norm_num)

/-- Shu–Osher shock-entropy interaction initial data (`main.tex` line 817, `N = 800`, `t = 1.8`,
`[-5, 5]`, `γ = 1.4`). -/
def shuOsherInitial (x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if x < -4 then
    consOfPrimitive2D d2q5AirGamma (3857143 / 1000000) (2629369 / 1000000) 0
      (1033333333333 / 10 ^ 11)
  else
    consOfPrimitive2D d2q5AirGamma (1 + (1 / 5 : ℝ) * Real.sin (5 * x)) 0 0 1

theorem shuOsherInitial_mem (x : ℝ) :
    shuOsherInitial x ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  dsimp only [shuOsherInitial]
  split_ifs
  · exact consOfPrimitive2D_mem hγ (by norm_num) (by norm_num)
  · have hs := Real.neg_one_le_sin (5 * x)
    exact consOfPrimitive2D_mem hγ (by linarith) zero_lt_one

/-- Smooth near-vacuum isentropic wave initial data on `[-1, 1]` (`main.tex` line 839, `γ = 3`):
`(ρ, v₁, v₂, p) = (1 + α sin(π x), 0, 0, ρ^γ)`. -/
def nearVacuumIsentropicInitial (α x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let ρ := 1 + α * Real.sin (Real.pi * x)
  consOfPrimitive2D 3 ρ 0 0 (ρ ^ (3 : ℕ))

theorem nearVacuumIsentropicInitial_mem {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x : ℝ) :
    nearVacuumIsentropicInitial α x ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hmin : 1 - α ≤ 1 + α * Real.sin (Real.pi * x) := by
    nlinarith [Real.neg_one_le_sin (Real.pi * x)]
  have hρ : 0 < 1 + α * Real.sin (Real.pi * x) := by linarith
  exact consOfPrimitive2D_mem (by norm_num) hρ (pow_pos hρ 3)

theorem nearVacuumIsentropicInitial_paper_mem (x : ℝ) :
    nearVacuumIsentropicInitial (9999995 / 10000000) x ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
  nearVacuumIsentropicInitial_mem (by norm_num) (by norm_num) x

theorem nearVacuumIsentropicInitial_vacuum_at_one :
    nearVacuumIsentropicInitial 1 (-1 / 2) ∉ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hsin : Real.sin (Real.pi * (-1 / 2)) = -1 := by
    rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  have h0 : (nearVacuumIsentropicInitial 1 (-1 / 2)).1 = 0 := by
    simp only [nearVacuumIsentropicInitial, consOfPrimitive2D_fst, hsin]; norm_num
  intro hmem
  exact hmem.1.ne' h0

/-- LeBlanc strong shock tube initial data on `[0, 9]` (`main.tex` line 861, `γ = 5 / 3`,
`t = 6`, `N = 1000`). -/
def leBlancInitial (x : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let γ : ℝ := 5 / 3
  if x ≤ 3 then consOfPrimitive2D γ 1 0 0 ((1 / 10 : ℝ) * (γ - 1))
  else consOfPrimitive2D γ (1 / 1000) 0 0 ((10 : ℝ) ^ (-7 : ℤ) * (γ - 1))

theorem leBlancInitial_mem (x : ℝ) :
    leBlancInitial x ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only [leBlancInitial]
  split_ifs <;> exact consOfPrimitive2D_mem (by norm_num) (by positivity) (by positivity)

/-- Sedov blast wave ambient state on `[-1.1, 1.1]²` (`main.tex` line 892:
`(ρ, v, p)_0 = (1, 0, e_min / (γ - 1))` with `e_min = 10⁻¹²`, `γ = 1.4`). -/
def sedovAmbientState : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consOfPrimitive2D d2q5AirGamma 1 0 0 ((10 : ℝ) ^ (-12 : ℤ) / (d2q5AirGamma - 1))

/-- Sedov blast wave central explosion state (`ρ = 1`, `v = 0`, `E = 0.979264 / dx²`) matching
the total blast energy for the radius-`1` shock at `t = 1` in `figs/Sedov.pdf` and
`figs/Sedov_diag.pdf`. -/
def sedovCenterState (dx : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, WithLp.toLp 2 ![0, 0], (979264 / 1000000 : ℝ) / dx ^ 2)

/-- Literal energy formula `E = e_max / (γ - 1)` printed on `main.tex` line 893 (`e_max =
0.979264 / Δx²`). -/
def sedovCenterStateLiteral (dx : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, WithLp.toLp 2 ![0, 0], ((979264 / 1000000 : ℝ) / dx ^ 2) / (d2q5AirGamma - 1))

/-- Corrected Sedov blast wave initial field on `[-1.1, 1.1]²`: `sedovCenterState dx` in the
cell centered at `(0, 0)` and `sedovAmbientState` elsewhere. -/
def sedovInitial (dx x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if |x| ≤ dx / 2 ∧ |y| ≤ dx / 2 then sedovCenterState dx else sedovAmbientState

theorem sedovAmbientState_mem :
    sedovAmbientState ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
  consOfPrimitive2D_mem (by dsimp only [d2q5AirGamma]; norm_num) zero_lt_one
    (by dsimp only [d2q5AirGamma]; positivity)

theorem sedovCenterState_mem {dx : ℝ} (hdx : dx ≠ 0) :
    sedovCenterState dx ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, sedovCenterState]
  have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0 := by ext i; fin_cases i <;> simp
  rw [h0, norm_zero]
  exact ⟨zero_lt_one, by norm_num; positivity⟩

theorem sedovCenterStateLiteral_mem {dx : ℝ} (hdx : dx ≠ 0) :
    sedovCenterStateLiteral dx ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, sedovCenterStateLiteral]
  have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0 := by ext i; fin_cases i <;> simp
  rw [h0, norm_zero]
  have hγ : (0 : ℝ) < d2q5AirGamma - 1 := by dsimp only [d2q5AirGamma]; norm_num
  exact ⟨zero_lt_one, by norm_num; positivity⟩

theorem sedovInitial_mem {dx : ℝ} (hdx : dx ≠ 0) (x y : ℝ) :
    sedovInitial dx x y ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only [sedovInitial]
  split_ifs
  · exact sedovCenterState_mem hdx
  · exact sedovAmbientState_mem

/-- Lax–Liu configuration 3 2D Riemann problem on `[0, 1]²` (`Lax1998`, `main.tex` line 918,
`t = 0.8`, `γ = 1.4`). -/
def laxLiuConfig3Initial (x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if x ≤ 4 / 5 then
    if y ≤ 4 / 5 then
      consOfPrimitive2D d2q5AirGamma (138 / 1000) (1206 / 1000) (1206 / 1000) (29 / 1000)
    else consOfPrimitive2D d2q5AirGamma (5323 / 10000) (1206 / 1000) 0 (3 / 10)
  else
    if y ≤ 4 / 5 then consOfPrimitive2D d2q5AirGamma (5323 / 10000) 0 (1206 / 1000) (3 / 10)
    else consOfPrimitive2D d2q5AirGamma (3 / 2) 0 0 (3 / 2)

theorem laxLiuConfig3Initial_mem (x y : ℝ) :
    laxLiuConfig3Initial x y ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  dsimp only [laxLiuConfig3Initial]
  split_ifs <;> exact consOfPrimitive2D_mem hγ (by norm_num) (by norm_num)

/-- Double Mach reflection (Mach 10 oblique shock) on `[0, 3] × [0, 1]` (`main.tex` line 941,
`t = 0.2`, `γ = 1.4`). -/
def dmrPreShock : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consOfPrimitive2D d2q5AirGamma (7 / 5) 0 0 1

/-- Double Mach reflection post-shock state (`ρ = 8`, `v = (8.25 cos(π/6), -8.25 sin(π/6))`,
`p = 116.5`, `γ = 1.4`). -/
def dmrPostShock : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consOfPrimitive2D d2q5AirGamma 8 ((33 / 4) * Real.cos (Real.pi / 6))
    (-(33 / 4) * Real.sin (Real.pi / 6)) (233 / 2)

/-- Double Mach reflection piecewise initial/boundary shock profile at `(x, y, t)`. -/
def dmrShockState (x y t : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if 1 / 6 + (y + 20 * t) / Real.sqrt 3 ≤ x then dmrPreShock else dmrPostShock

theorem dmrPreShock_soundSpeedSq :
    CompressibleEuler.polytropicSoundSpeedSq d2q5AirGamma dmrPreShock.1
      (CompressibleEuler.eulerPressureOfCons d2q5AirGamma dmrPreShock) = 1 := by
  rw [dmrPreShock, polytropicSoundSpeedSq_consOfPrimitive2D (by dsimp [d2q5AirGamma]; norm_num)
    (by norm_num)]
  dsimp only [d2q5AirGamma]; norm_num

theorem dmrShockState_mem (x y t : ℝ) :
    dmrShockState x y t ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hγ : (1 : ℝ) < d2q5AirGamma := by dsimp only [d2q5AirGamma]; norm_num
  dsimp only [dmrShockState]
  split_ifs
  · exact consOfPrimitive2D_mem hγ (by norm_num) zero_lt_one
  · exact consOfPrimitive2D_mem hγ (by norm_num) (by norm_num)

/-- High-Mach astrophysical jet ambient and inflow states (`Zhang2010`, `main.tex` line 958,
`γ = 5 / 3`, ambient `(0.5, 0, 0, 0.4127)`, inflow `(5, v₁, 0, 0.4127)` for `v₁ ∈ {30, 800}`). -/
def astroJetAmbient : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consOfPrimitive2D (5 / 3) (1 / 2) 0 0 (4127 / 10000)

/-- High-Mach astrophysical jet inflow state `(ρ, v₁, v₂, p) = (5, v₁, 0, 0.4127)` for `γ = 5 / 3`.
-/
def astroJetInflow (v₁ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  consOfPrimitive2D (5 / 3) 5 v₁ 0 (4127 / 10000)

theorem astroJet_mem_and_mach :
    astroJetAmbient ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      astroJetInflow 30 ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      astroJetInflow 800 ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      (30 : ℝ) ^ 2 / ((5 / 3 : ℝ) * (4127 / 10000) / 5) > 6500 ∧
      (800 : ℝ) ^ 2 / ((5 / 3 : ℝ) * (4127 / 10000) / 5) > 4000000 := by
  refine ⟨consOfPrimitive2D_mem (by norm_num) (by norm_num) (by norm_num),
    consOfPrimitive2D_mem (by norm_num) (by norm_num) (by norm_num),
    consOfPrimitive2D_mem (by norm_num) (by norm_num) (by norm_num),
    by norm_num, by norm_num⟩

end OtherBenchmarks

/-! ### 4. Compiled-Source Discrepancy Witnesses (§3.4 Line 662 and §4.6 Lines 892–893) -/

section Section4ErrataWitnesses

/-- **Section 3.4 denominator typo (`main.tex` line 662)**: line 662 prints
`\rho^*(w_1^2 + w_2^2) - 2m_1^* w_1 - 2m_2^* w_2 + 2E^*` in the numerator of `\varphi(w_1, w_2)`
divided by `|\Delta F^\rho(w_1^2 + w_2^2) - 2 w_1 \Delta F^{m_1} - 2 w_2 \Delta F^{m_2} +
\Delta F^E|`, omitting the factor `2` in front of `\Delta F^E` that is present in both
`2 (\Delta\mathbf{F} \cdot \mathbf{w})` and the `(3, 3)` entry `2\Delta F^E` of `\mathbf{A}` on
line 674. On the admissible perturbation `(0, 0, 1)` at `w = (0, 0)`, the ratio on line 662
exceeds `2 * |\Delta\mathbf{F} \cdot \mathbf{w}|` by a factor of `2`. -/
theorem d2q5PressureGqlDenom_typo_witness :
    let uStar : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![0, 0], 2)
    let dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (0, WithLp.toLp 2 ![0, 0], 1)
    let w := d2q5GqlVec 0 0
    let z : Fin 2 ⊕ Unit → ℝ := Sum.elim ![0, 0] (fun _ ↦ 1)
    uStar ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z) = 2 * CompressibleEuler.consInner dF w ∧
      |dF.1 * (0 ^ 2 + 0 ^ 2) - 2 * 0 * dF.2.1 0 - 2 * 0 * dF.2.1 1 + dF.2.2| ≠
        |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
    have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0 := by ext i; fin_cases i <;> simp
    rw [h0, norm_zero]
    norm_num
  · exact dotProduct_d2q5EulerBorderMat_mulVec_one _ 0 0
  · rw [dotProduct_d2q5EulerBorderMat_mulVec_one, consInner_d2q5GqlVec]
    norm_num

/-- **Section 4.6 Sedov wording reversal (`main.tex` lines 892–893; `figs/Sedov.pdf`,
`figs/Sedov_diag.pdf`)**: line 892 sets all cells to `(ρ, v, p)_0 = (1, 0, e_min / (γ - 1))`,
and line 893 states *"Except the cell centered around `(0, 0)`, we set
`(ρ, v, e)_0 = (1, 0, e_max / (γ - 1))`"*, writing *"Except"* instead of *"At"* and mixing `p`
vs `e` notation. Literally read at `Δx = 2.2 / 400` on `[-1.1, 1.1]²`, exterior energy exceeds
`sedovAmbientState` by over `10^16` rather than matching the ambient exterior of `figs/Sedov.pdf`.
-/
theorem sedov_except_vs_center_energy_counterexample :
    let dx : ℝ := 22 / 4000
    let uLiteralExterior : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := sedovCenterStateLiteral dx
    let uTrueAmbient := sedovAmbientState
    uLiteralExterior ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      uTrueAmbient ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      sedovInitial dx 1 0 = uTrueAmbient ∧
      10 ^ 16 * uTrueAmbient.2.2 < uLiteralExterior.2.2 ∧
      uLiteralExterior.2.2 ≠ uTrueAmbient.2.2 := by
  refine ⟨sedovCenterStateLiteral_mem (by norm_num), sedovAmbientState_mem, ?_, ?_, ?_⟩
  · dsimp only [sedovInitial]
    split_ifs with h
    · exact False.elim (by norm_num at h)
    · rfl
  · dsimp only [sedovCenterStateLiteral, sedovAmbientState, consOfPrimitive2D, d2q5AirGamma]
    norm_num
  · dsimp only [sedovCenterStateLiteral, sedovAmbientState, consOfPrimitive2D, d2q5AirGamma]
    norm_num

end Section4ErrataWitnesses

end Papers.arxiv_2411_15001

