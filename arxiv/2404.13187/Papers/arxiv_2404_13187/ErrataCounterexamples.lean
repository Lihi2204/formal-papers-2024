module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byron Droguett, Claudio Bórquez, "Casimir
   effect of a rough membrane in an Aether-like Lorentz-violating scenario", arXiv:2404.13187
   (v3), https://arxiv.org/abs/2404.13187v3, DOI: https://doi.org/10.1142/S0217751X24500982.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13187.CasimirForceAndPeriodic
public import Papers.arxiv_2404_13187.FiniteTempCasimir

/-!
# Errata Counterexamples and Sharp Repairs

Genuine-carrier concrete counterexamples and sharp repairs for the four mathematical
discrepancies identified in `main.tex` (`arXiv:2404.13187v3`).

## Main declarations

- `erratum1_standing_assumptions_jointly_hold`: joint satisfiability of all physical, geometric,
  and spectral positivity hypotheses on `L = 10`, `a = 1`, `σ₁ = 1/50`, `σ₂ = 3/100`, `h = 0`.
- `erratum1_par_eigenvalue_counterexample`, `erratum1_perp_eigenvalue_counterexample`,
  `erratum1_energy_and_force_counterexample`: concrete separation of Eq. (2.13) (`(1 - σ₂)^2`)
  from the linear spatial operators Eqs. (2.11)--(2.12) (`(1 - σ₂)`), propagated to Section 3
  energy and force densities.
- `erratum2_cosine_modes_counterexample`: concrete failure of Eq. (2.14) at `m = 1` and `m = 2`
  for `h(x) = (1/20) cos(2π x / 10)` (`θ = 0`) alongside exact validity for all `m ≥ 3` and the
  infinite-length `Tendsto` repair.
- `erratum3_taylor_and_sign_counterexample`: concrete witness for the missing `-(1/2) σ₁ σ₂`
  cross term in Eq. (3.13) and the reversal of `|F_{C,∥}| > |F_{C,⊥}|` at negative `σ₂ = -3/100`.
- `erratum4_finite_temp_zero_mode_counterexample`: concrete separation at `s = 2` of the missing
  `(1 + σ₁)^(-s)` factor in Eq. (4.8), together with identical `s = 0` derivatives and Eq. (4.10)
  Casimir energy recovery.

## Source correspondence

- `main.tex` (`arXiv:2404.13187v3`):
  - Eq. (2.13), propagated to Eqs. (2.16)--(2.17), (3.1)--(3.2),
    (3.4)--(3.5), (3.8)--(3.14): `erratum1_*`.
  - Eq. (2.14): `erratum2_cosine_modes_counterexample`.
  - Eq. (3.13) and Section 3 prose comparison (line 540):
    `erratum3_taylor_and_sign_counterexample`.
  - Eq. (4.8) (lines 654--661): `erratum4_finite_temp_zero_mode_counterexample`.

## Formalization Notes

1. **Erratum #1**: Eq. (2.13) squares `(1 - σ₂)` to `(1 - σ₂)^2` relative to the linear operators
   in Eqs. (2.11)--(2.12); repaired by replacing `(1 - σ₂)^2` with `(1 - σ₂)` in `r2ParCorr` and
   `r1PerpCorr`, yielding `casimirEnergyDensity*Corr` and `casimirForceDensity*Corr`.
2. **Erratum #2**: Eq. (2.14) replaces `2 sin^2(m π u) = 1 - cos(2 m π u)` by `1`; exact for
   `h(x) = ε cos(2π x / L + θ)` when `m ≥ 3` and in the `L → ∞` limit, but false at `m = 1, 2`.
3. **Erratum #3**: Eq. (3.13) omits `-(1/2) σ₁ σ₂` (yielding difference `σ₂ (3 - σ₁)` rather than
   `(3/2) σ₂ (2 - σ₁)`), and line 540 relies tacitly on `σ₂ > 0` (`|F_{C,∥}| < |F_{C,⊥}|` when
   `σ₂ < 0`).
4. **Erratum #4**: The `k = 0` Poisson-resummed term in Eq. (4.8) omits `(1 + σ₁)^(-s)`, causing a
   mismatch for `Re(s) > 1/2` (e.g. `s = 2`) while leaving `ζ'_O(0)` and `E_C` unchanged.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_13187

open scoped Topology

section Erratum1

/-- Joint physical, geometric, and spectral positivity witness for Erratum #1 on the flat
membrane (`L = 10`, `a = 1`, `σ₁ = 1/50`, `σ₂ = 3/100`, `h = 0`). -/
theorem erratum1_standing_assumptions_jointly_hold :
    let L : ℝ := 10
    let a : ℝ := 1
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let h : ℝ → ℝ := fun _ ↦ 0
    let M : ℝ → ℝ := fun _ ↦ 0
    0 < 1 + σ₁ ∧ 0 < σ₂ ∧ σ₂ < 1 ∧ 0 < a ∧ a < L ∧ L ≠ 0 ∧
      Set.BijOn (membraneFlatten a h) (flatMembraneDomain L a) (roughMembraneDomain L a h) ∧
      0 < r1Par M a ∧ 0 < r2ParCorr L σ₂ ∧ 0 < r2ParPaper L σ₂ ∧
      0 < r1PerpCorr σ₂ M a ∧ 0 < r1PerpPaper σ₂ M a ∧ 0 < r2Perp L := by
  intro L a σ₁ σ₂ h M
  have ha : 0 < a := by norm_num [a]
  have hpos : ∀ x : ℝ, 0 < a + h x := fun x ↦ by norm_num [a, h]
  have hM0 : ∫ u in (0 : ℝ)..1, M u = 0 := by simp [M]
  have hM1 : ∫ u in (0 : ℝ)..1, M u < 1 / a ^ 2 := by rw [hM0]; norm_num [a]
  have hM2 : ∫ u in (0 : ℝ)..1, M u < (1 - σ₂) / a ^ 2 := by rw [hM0]; norm_num [σ₂, a]
  exact ⟨by norm_num [σ₁], by norm_num [σ₂], by norm_num [σ₂], ha, by norm_num [a, L],
    by norm_num [L], bijOn_membraneFlatten ha hpos, r1Par_pos hM1,
    r2ParCorr_pos (by norm_num [L]) (by norm_num [σ₂]),
    r2ParPaper_pos (by norm_num [L]) (by norm_num [σ₂]),
    r1PerpCorr_pos (by norm_num [σ₂]) hM1, r1PerpPaper_pos (by norm_num [σ₂]) hM2,
    r2Perp_pos (by norm_num [L])⟩

private lemma dirichletMode_one_one_mid :
    dirichletMode 1 1 ![1 / 2, 1 / 2] = 2 := by
  rw [dirichletMode_apply]
  simp only [Nat.cast_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- Erratum #1 counterexample (parallel operator, Eq. (2.13)): on the nonvanishing eigenmode
`dirichletMode 1 1` at `![1/2, 1/2]`, `spatialOpZeroPar` equals `(1 + σ₁) * zeroOrderEigenParCorr`
and rejects `(1 + σ₁) * zeroOrderEigenParPaper`. -/
theorem erratum1_par_eigenvalue_counterexample :
    let L : ℝ := 10
    let a : ℝ := 1
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let uv : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    dirichletMode 1 1 uv ≠ 0 ∧
      spatialOpZeroPar L a σ₂ (dirichletMode 1 1) uv =
        (1 + σ₁) * zeroOrderEigenParCorr L a σ₁ σ₂ 1 1 * dirichletMode 1 1 uv ∧
      spatialOpZeroPar L a σ₂ (dirichletMode 1 1) uv ≠
        (1 + σ₁) * zeroOrderEigenParPaper L a σ₁ σ₂ 1 1 * dirichletMode 1 1 uv ∧
      zeroOrderEigenParPaper L a σ₁ σ₂ 1 1 ≠ zeroOrderEigenParCorr L a σ₁ σ₂ 1 1 ∧
      totalEigenParPaper L a σ₁ σ₂ (fun _ ↦ 0) 1 1 ≠
        totalEigenParCorr L a σ₁ σ₂ (fun _ ↦ 0) 1 1 := by
  intro L a σ₁ σ₂ uv
  have hmode_eq : dirichletMode 1 1 uv = 2 := dirichletMode_one_one_mid
  have hmode_ne : dirichletMode 1 1 uv ≠ 0 := by rw [hmode_eq]; norm_num
  have hσ₁ : 1 + σ₁ ≠ 0 := by norm_num [σ₁]
  have hop := spatialOpZeroPar_dirichletMode (L := L) (a := a) (σ₂ := σ₂) hσ₁ 1 1 uv
  have hne := zeroOrderEigenParPaper_ne_corr (L := L) (a := a) (σ₁ := σ₁) (σ₂ := σ₂) (n := 1)
    (m := 1) (by norm_num [σ₂]) (by norm_num [σ₂]) one_ne_zero (by norm_num [L]) hσ₁
  refine ⟨hmode_ne, hop, ?_, hne, ?_⟩
  · intro heq
    rw [hop] at heq
    exact hne (mul_left_cancel₀ hσ₁ (mul_right_cancel₀ hmode_ne heq)).symm
  · intro heq; apply hne
    rw [zeroOrderEigenParPaper_apply, zeroOrderEigenParCorr_apply, add_comm ((1 - σ₂) ^ 2 * _),
      add_comm ((1 - σ₂) * _)]
    simpa [totalEigenParPaper_apply, totalEigenParCorr_apply, roughPerturbPar_apply] using heq

/-- Erratum #1 counterexample (perpendicular operator, Eq. (2.13)): on `dirichletMode 1 1` at
`![1/2, 1/2]`, `spatialOpZeroPerp` attains `(1 + σ₁) * zeroOrderEigenPerpCorr` and rejects
`(1 + σ₁) * zeroOrderEigenPerpPaper`. -/
theorem erratum1_perp_eigenvalue_counterexample :
    let L : ℝ := 10
    let a : ℝ := 1
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let uv : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    dirichletMode 1 1 uv ≠ 0 ∧
      spatialOpZeroPerp L a σ₂ (dirichletMode 1 1) uv =
        (1 + σ₁) * zeroOrderEigenPerpCorr L a σ₁ σ₂ 1 1 * dirichletMode 1 1 uv ∧
      spatialOpZeroPerp L a σ₂ (dirichletMode 1 1) uv ≠
        (1 + σ₁) * zeroOrderEigenPerpPaper L a σ₁ σ₂ 1 1 * dirichletMode 1 1 uv ∧
      zeroOrderEigenPerpPaper L a σ₁ σ₂ 1 1 ≠ zeroOrderEigenPerpCorr L a σ₁ σ₂ 1 1 ∧
      totalEigenPerpPaper L a σ₁ σ₂ (fun _ ↦ 0) 1 1 ≠
        totalEigenPerpCorr L a σ₁ σ₂ (fun _ ↦ 0) 1 1 := by
  intro L a σ₁ σ₂ uv
  have hmode_eq : dirichletMode 1 1 uv = 2 := dirichletMode_one_one_mid
  have hmode_ne : dirichletMode 1 1 uv ≠ 0 := by rw [hmode_eq]; norm_num
  have hσ₁ : 1 + σ₁ ≠ 0 := by norm_num [σ₁]
  have hop := spatialOpZeroPerp_dirichletMode (L := L) (a := a) (σ₂ := σ₂) hσ₁ 1 1 uv
  have hne := zeroOrderEigenPerpPaper_ne_corr (L := L) (a := a) (σ₁ := σ₁) (σ₂ := σ₂) (n := 1)
    (m := 1) (by norm_num [σ₂]) (by norm_num [σ₂]) one_ne_zero (by norm_num [a]) hσ₁
  refine ⟨hmode_ne, hop, ?_, hne, ?_⟩
  · intro heq
    rw [hop] at heq
    exact hne (mul_left_cancel₀ hσ₁ (mul_right_cancel₀ hmode_ne heq)).symm
  · intro heq
    apply hne
    rw [zeroOrderEigenPerpPaper_apply, zeroOrderEigenPerpCorr_apply]
    rw [totalEigenPerpPaper_apply, totalEigenPerpCorr_apply] at heq
    simp only [roughPerturbPerp_apply, intervalIntegral.integral_zero, mul_zero, sub_zero] at heq
    linear_combination heq

/-- Erratum #1 propagation counterexample and repair: under all joint standing assumptions,
the paper vs. operator-consistent Casimir energy densities and force densities strictly differ,
while the `L → ∞` limits and `HasDerivAt` laws hold for the repaired `Corr` formulas. -/
theorem erratum1_energy_and_force_counterexample :
    let L : ℝ := 10
    let a : ℝ := 1
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let M : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    (0 < 1 + σ₁ ∧ 0 < σ₂ ∧ σ₂ < 1 ∧ 0 < a ∧ a < L) ∧
      casimirEnergyDensityParPaper σ₁ σ₂ a 0 ≠ casimirEnergyDensityParCorr σ₁ σ₂ a 0 ∧
      casimirEnergyDensityPerpPaper σ₁ σ₂ a 0 ≠ casimirEnergyDensityPerpCorr σ₁ σ₂ a 0 ∧
      casimirForceDensityParPaper σ₁ σ₂ a 0 0 ≠ casimirForceDensityParCorr σ₁ σ₂ a 0 0 ∧
      casimirForceDensityPerpPaper σ₁ σ₂ a 0 0 ≠ casimirForceDensityPerpCorr σ₁ σ₂ a 0 0 ∧
      Filter.Tendsto (fun L' ↦ zeroTempCasimirEnergy σ₁ (r1Par (M L') a) (r2ParCorr L' σ₂) / L')
        Filter.atTop (𝓝 (casimirEnergyDensityParCorr σ₁ σ₂ a 0)) ∧
      Filter.Tendsto
        (fun L' ↦ zeroTempCasimirEnergy σ₁ (r1PerpCorr σ₂ (M L') a) (r2Perp L') / L')
        Filter.atTop (𝓝 (casimirEnergyDensityPerpCorr σ₁ σ₂ a 0)) ∧
      HasDerivAt (fun a' ↦ casimirEnergyDensityParCorr σ₁ σ₂ a' 0)
        (-casimirForceDensityParCorr σ₁ σ₂ a 0 0) a ∧
      HasDerivAt (fun a' ↦ casimirEnergyDensityPerpCorr σ₁ σ₂ a' 0)
        (-casimirForceDensityPerpCorr σ₁ σ₂ a 0 0) a := by
  intro L a σ₁ σ₂ M
  have h1s1 : 0 < 1 + σ₁ := by norm_num [σ₁]
  have hs20 : σ₂ ≠ 0 := by norm_num [σ₂]
  have hs21 : σ₂ < 1 := by norm_num [σ₂]
  have ha : 0 < a := by norm_num [a]
  have hM : Filter.Tendsto (fun L' ↦ ∫ u in (0 : ℝ)..1, M L' u) Filter.atTop (𝓝 0) := by
    simp [M]
  refine ⟨⟨h1s1, by norm_num [σ₂], hs21, ha, by norm_num [a, L]⟩,
    casimirEnergyDensityParPaper_ne_corr h1s1 hs20 hs21 (by norm_num [a]),
    casimirEnergyDensityPerpPaper_ne_corr h1s1 hs20 hs21 ha.ne',
    casimirForceDensityParPaper_ne_corr h1s1 hs20 hs21 (by norm_num [a]),
    casimirForceDensityPerpPaper_ne_corr h1s1 hs20 hs21 ha.ne',
    tendsto_casimirEnergyDensityParCorr h1s1 hs21 (by norm_num [a]) hM,
    tendsto_casimirEnergyDensityPerpCorr h1s1 hs21 (by norm_num [a]) hM, ?_, ?_⟩
  · simpa using hasDerivAt_casimirEnergyDensityParCorr (σ₁ := σ₁) (σ₂ := σ₂) (a := a)
      (I₁ := 0) (I₂ := 0) ha
  · simpa using hasDerivAt_casimirEnergyDensityPerpCorr (σ₁ := σ₁) (σ₂ := σ₂) (a := a)
      (I₁ := 0) (I₂ := 0) h1s1 ha

end Erratum1

section Erratum2

/-- Erratum #2 counterexample and sharp repair (Eq. (2.14) `\label{per1}`): on the periodic
cosine membrane `h(x) = (1/20) cos(2π x / 10)` (`L = 10`, `a = 1`, `σ₁ = 1/50`, `θ = 0`),
all geometric flattening and Taylor truncation hypotheses hold, the exact Rayleigh--Schrödinger
shifts strictly disagree with Eq. (2.14) at `m = 1` and `m = 2`, agree for all `m ≥ 3`, and
converge in the infinite-length limit `L → ∞`. -/
theorem erratum2_cosine_modes_counterexample :
    let L : ℝ := 10
    let a : ℝ := 1
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let ε : ℝ := 1 / 20
    let h : ℝ → ℝ := fun x ↦ ε * Real.cos (2 * Real.pi * x / L)
    (∀ u : ℝ, (∀ x, 0 < a + h x) ∧
      Set.BijOn (membraneFlatten a h) (flatMembraneDomain L a) (roughMembraneDomain L a h) ∧
      |h (u * L) / a| < 1) ∧
    firstOrderShiftExact σ₁ (roughPerturbationPotential L a h) 1 1 ≠
      firstOrderShiftAvg σ₁ (roughPerturbationPotential L a h) 1 ∧
    firstOrderShiftExact σ₁ (roughPerturbationPotential L a h) 1 2 ≠
      firstOrderShiftAvg σ₁ (roughPerturbationPotential L a h) 1 ∧
    (∀ m : ℕ, 3 ≤ m →
      firstOrderShiftExact σ₁ (roughPerturbationPotential L a h) 1 m =
        firstOrderShiftAvg σ₁ (roughPerturbationPotential L a h) 1) ∧
    Filter.Tendsto
      (fun L' ↦ zeroTempCasimirEnergy σ₁
        (r1Par (roughPerturbationPotential L' a (periodicRoughness ε L' 0)) a)
        (r2ParCorr L' σ₂) / L')
      Filter.atTop (𝓝 (casimirEnergyDensityParCorr σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))))) := by
  intro L a σ₁ σ₂ ε h
  have hL : L ≠ 0 := by norm_num [L]
  have hLpos : 0 < L := by norm_num [L]
  have ha : 0 < a := by norm_num [a]
  have hε_lt : |ε| < a := by norm_num [ε, a]
  have hmodes := firstOrderShift_sinusoidal_modes (L := L) (a := a) (σ₁ := σ₁) (ε := ε) (θ := 0)
    (n := 1) hL ha.ne' (by norm_num [σ₁]) one_pos (by norm_num [ε])
  have heq : (fun x ↦ ε * Real.cos (2 * Real.pi * x / L + 0)) = h := by
    ext x; simp [h]
  refine ⟨fun u ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hpos, hbij, _, hδ⟩ := roughMembrane_sinusoidal_witness hLpos ha hε_lt u
    exact ⟨hpos, hbij, hδ⟩
  · exact hmodes.2.1
  · exact hmodes.2.2
  · intro m hm
    simpa [heq] using hmodes.1 m hm
  · exact tendsto_casimirEnergyDensityParCorr_periodic (by norm_num [σ₁]) (by norm_num [σ₂])
      ha.ne'

end Erratum2

section Erratum3

/-- Erratum #3 counterexamples and sharp repairs (Eq. (3.13) and Section 3 prose comparison):
(a) at `σ₁ = 1/50`, `σ₂ = 3/100`, `forceTaylorParPaper` omits `-(1/2) σ₁ σ₂` (`diff = 3/10000`),
separates the periodic approximations `periodicForceApproxParPaper` and
`periodicForceApproxParExact2`, satisfies the full periodic force-density remainder bound, and
shifts the difference with `forceTaylorPerpPaper` away from `σ₂ (3 - σ₁)`; (b) at negative
`σ₂ = -3/100`, the force magnitude ordering reverses (`|F_{C,∥}| < |F_{C,⊥}|`) in both the paper
and operator-consistent formulations, whereas equality holds at `σ₂ = 0` and
`|F_{C,∥}| > |F_{C,⊥}|` holds for `0 < σ₂ < 1`. -/
theorem erratum3_taylor_and_sign_counterexample :
    let σ₁ : ℝ := 1 / 50
    let σ₂_pos : ℝ := 3 / 100
    let σ₂_neg : ℝ := -(3 / 100)
    let ε : ℝ := 1 / 4
    let a : ℝ := 1
    (|σ₁| ≤ 1 / 2 ∧ |σ₂_pos| ≤ 1 / 2 ∧ |σ₂_neg| ≤ 1 / 2 ∧ |ε| < a ∧ 0 < a) ∧
    (forceTaylorParPaper σ₁ σ₂_pos - forceTaylorParExact2 σ₁ σ₂_pos = 3 / 10000 ∧
      forceTaylorParPaper σ₁ σ₂_pos ≠ forceTaylorParExact2 σ₁ σ₂_pos ∧
      forceTaylorParExact2 σ₁ σ₂_pos - forceTaylorPerpPaper σ₁ σ₂_pos ≠ σ₂_pos * (3 - σ₁) ∧
      |(1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂_pos) - forceTaylorParExact2 σ₁ σ₂_pos| ≤
        7 * (|σ₁| ^ 3 + |σ₂_pos| ^ 3) ∧
      periodicForceApproxParPaper σ₁ σ₂_pos a ε ≠
        periodicForceApproxParExact2 σ₁ σ₂_pos a ε ∧
      |casimirForceDensityParPaper σ₁ σ₂_pos a 0 (ε ^ 2 / 2) -
          periodicForceApproxParExact2 σ₁ σ₂_pos a ε| ≤
        ((riemannZeta 3).re / (8 * Real.pi)) *
          (7 * (|σ₁| ^ 3 + |σ₂_pos| ^ 3) / a ^ 3 +
            12 * (|σ₁| + |σ₂_pos|) * ε ^ 2 / a ^ 5)) ∧
    (|casimirForceDensityParPaper σ₁ σ₂_neg a 0 (ε ^ 2 / 2)| <
        |casimirForceDensityPerpPaper σ₁ σ₂_neg a 0 (ε ^ 2 / 2)| ∧
      |casimirForceDensityParCorr σ₁ σ₂_neg a 0 (ε ^ 2 / 2)| <
        |casimirForceDensityPerpCorr σ₁ σ₂_neg a 0 (ε ^ 2 / 2)|) ∧
    (casimirForceDensityParPaper σ₁ 0 a 0 (ε ^ 2 / 2) =
        casimirForceDensityPerpPaper σ₁ 0 a 0 (ε ^ 2 / 2) ∧
      casimirForceDensityParCorr σ₁ 0 a 0 (ε ^ 2 / 2) =
        casimirForceDensityPerpCorr σ₁ 0 a 0 (ε ^ 2 / 2)) ∧
    (|casimirForceDensityPerpPaper σ₁ σ₂_pos a 0 (ε ^ 2 / 2)| <
        |casimirForceDensityParPaper σ₁ σ₂_pos a 0 (ε ^ 2 / 2)| ∧
      |casimirForceDensityPerpCorr σ₁ σ₂_pos a 0 (ε ^ 2 / 2)| <
        |casimirForceDensityParCorr σ₁ σ₂_pos a 0 (ε ^ 2 / 2)|) := by
  intro σ₁ σ₂_pos σ₂_neg ε a
  have h1s1 : 0 < 1 + σ₁ := by norm_num [σ₁]
  have ha : 0 < a := by norm_num [a]
  have hs1 : |σ₁| ≤ 1 / 2 := by norm_num [σ₁]
  have hs2p : |σ₂_pos| ≤ 1 / 2 := by norm_num [σ₂_pos]
  have hs2n : |σ₂_neg| ≤ 1 / 2 := by norm_num [σ₂_neg]
  refine ⟨⟨hs1, hs2p, hs2n, by norm_num [ε, a], ha⟩,
    ⟨?_, ?_, ?_, abs_parPaperFactor_sub_taylorExact2 hs1 hs2p, ?_,
      abs_casimirForceDensityParPaper_periodic_sub_taylorExact2 hs1 hs2p ha⟩,
    ⟨abs_casimirForceDensityParPaper_lt_perpPaper_of_neg h1s1 (by norm_num [σ₂_neg]) ha,
      abs_casimirForceDensityParCorr_lt_perpCorr_of_neg h1s1 (by norm_num [σ₂_neg]) ha⟩,
    ⟨casimirForceDensityParPaper_eq_perpPaper_of_zero h1s1,
      casimirForceDensityParCorr_eq_perpCorr_of_zero h1s1⟩,
    ⟨abs_casimirForceDensityParPaper_gt_perpPaper (by norm_num [σ₁]) (by norm_num [σ₂_pos])
        (by norm_num [σ₂_pos]) ha,
      abs_casimirForceDensityParCorr_gt_perpCorr (by norm_num [σ₁]) (by norm_num [σ₂_pos])
        (by norm_num [σ₂_pos]) ha⟩⟩
  · rw [forceTaylorParPaper_sub_exact2]; norm_num [σ₁, σ₂_pos]
  · rw [forceTaylorParPaper_apply, forceTaylorParExact2_apply]; norm_num [σ₁, σ₂_pos]
  · rw [forceTaylorParExact2_sub_perpPaper]; norm_num [σ₁, σ₂_pos]
  · intro heq
    have hneg : casimirForceDensityParPaper σ₁ σ₂_pos a 0 0 < 0 :=
      casimirForceDensityParPaper_neg h1s1 (by norm_num [σ₂_pos]) (by norm_num [a])
    have hz : (riemannZeta 3).re ≠ 0 := by
      intro h0
      rw [casimirForceDensityParPaper_apply, h0, zero_div, mul_zero, zero_mul] at hneg
      exact lt_irrefl 0 hneg
    have hsub : -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
        (forceTaylorParPaper σ₁ σ₂_pos - forceTaylorParExact2 σ₁ σ₂_pos) = 0 := by
      simp only [periodicForceApproxParPaper_apply, periodicForceApproxParExact2_apply] at heq
      linear_combination heq
    have hc : -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero hz
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 3 ha.ne')))
    have hd : forceTaylorParPaper σ₁ σ₂_pos - forceTaylorParExact2 σ₁ σ₂_pos ≠ 0 := by
      rw [forceTaylorParPaper_sub_exact2]; norm_num [σ₁, σ₂_pos]
    exact mul_ne_zero hc hd hsub

end Erratum3

section Erratum4

/-- Erratum #4 counterexample and downstream recovery (Eq. (4.8)): at `σ₁ = 1/50`,
`r₁ = r1Par (fun _ ↦ 0) 1`, `r₂ = r2ParCorr 10 (3/100)`, `ξ = 1`, the repaired zero-mode part
`finiteTempZetaZeroPart` strictly differs from the paper's `finiteTempZetaZeroPartPaper` at
`s = 2`, while both share the identical `s = 0` derivative
`-(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1/2)` and yield the exact finite-temperature Casimir
energy `(-1/2) ∂_ξ ζ'_O(0) = E_C`. -/
theorem erratum4_finite_temp_zero_mode_counterexample :
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let a : ℝ := 1
    let L : ℝ := 10
    let M : ℝ → ℝ := fun _ ↦ 0
    let r₁ := r1Par M a
    let r₂ := r2ParCorr L σ₂
    let ξ : ℝ := 1
    (0 < 1 + σ₁ ∧ 0 < r₁ ∧ 0 < r₂ ∧ 0 < ξ) ∧
      finiteTempZetaZeroPart σ₁ r₁ r₂ ξ 2 ≠ finiteTempZetaZeroPartPaper σ₁ r₁ r₂ ξ 2 ∧
      HasDerivAt (finiteTempZetaZeroPart σ₁ r₁ r₂ ξ)
        (-(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2)) 0 ∧
      HasDerivAt (finiteTempZetaZeroPartPaper σ₁ r₁ r₂ ξ)
        (-(ξ : ℂ) * spatialSpectralZeta σ₁ r₁ r₂ (-1 / 2)) 0 ∧
      (-1 / 2 : ℝ) * deriv (fun ξ' ↦ finiteTempZetaDerivZero σ₁ r₁ r₂ ξ') ξ =
        finiteTempCasimirEnergy σ₁ r₁ r₂ ξ := by
  intro σ₁ σ₂ a L M r₁ r₂ ξ
  have hσ₁ : 0 < 1 + σ₁ := by norm_num [σ₁]
  have hr₁ : 0 < r₁ := r1Par_pos (by simp [M, a])
  have hr₂ : 0 < r₂ := r2ParCorr_pos (by norm_num [L]) (by norm_num [σ₂])
  have hξ : 0 < ξ := by norm_num [ξ]
  exact ⟨⟨hσ₁, hr₁, hr₂, hξ⟩,
    finiteTempZetaZeroPart_ne_paper (by norm_num [σ₁]) hσ₁ hr₁ hr₂ hξ,
    hasDerivAt_finiteTempZetaZeroPart_zero hσ₁ hr₁ hr₂,
    hasDerivAt_finiteTempZetaZeroPartPaper_zero hσ₁ hr₁ hr₂,
    finiteTempCasimirEnergy_eq_neg_half_deriv hσ₁ hr₁ hr₂ hξ⟩

end Erratum4

end Papers.arxiv_2404_13187
