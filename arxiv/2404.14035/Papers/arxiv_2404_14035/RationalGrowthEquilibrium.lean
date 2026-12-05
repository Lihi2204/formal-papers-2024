module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14035.AsymptoticLimit
public import Papers.arxiv_2404_14035.RationalGrowthCalculus

/-!
# Beverton–Holt Rational-Growth Equilibrium and Large-Area Limit

Explicit transcendental characterizations of the stochastic and deterministic stationary birth
rates, closed-form stationary size inverse and size density, threshold coincidence, and full
large-area convergence package for the Beverton–Holt (rational) hierarchical growth law
$g(z) = g_0 / (1 + z / z_0)$ from Section 4 and Appendix S2 of Carles Barril, Àngel Calsina, and
József Z. Farkas, *A stochastic population model with hierarchic size-structure*
(`arXiv:2404.14035`), proved under standard Lean axioms.

## Main declarations

- Stochastic transcendental birth-rate equation at $z_0 = 1$ and $A = 1$:
  `Papers.«arxiv-2404.14035».stochReproductionNumber_rational_one`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRate_rational_one_iff`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRate_one_div_one_add_iff`,
  `Papers.«arxiv-2404.14035».rationalReproductionKernel_stochStationaryBirthRate`.
- Stochastic stationary size inverse and size density at $z_0 = 1$ and $A = 1$:
  `Papers.«arxiv-2404.14035».exp_neg_mul_stochExpectedSizeInv_rational`,
  `Papers.«arxiv-2404.14035».stochSizeDensity_rational_eq`,
  `Papers.«arxiv-2404.14035».stochSizeDensity_stochStationaryBirthRate_rational`.
- Deterministic equilibrium equation, threshold coincidence, full Beverton–Holt equilibrium
  package, and concrete numerical non-vacuity witness:
  `Papers.«arxiv-2404.14035».detStationaryBirthRate_rationalGrowth_iff`,
  `Papers.«arxiv-2404.14035».exists_pos_det_iff_exists_pos_stoch_rationalGrowth`,
  `Papers.«arxiv-2404.14035».rationalGrowth_equilibrium_and_limit`,
  `Papers.«arxiv-2404.14035».figure3_rationalGrowth_nonvacuous`.

## Source correspondence

`new-arxive-BCF-stochastic.tex` (`arXiv:2404.14035`):
- `\label{BEqSth1}`, `\label{BbarFunctionThm}`, `\label{tildeBeq}`:
  `stochReproductionNumber_rational_one`, `stochStationaryBirthRate_rational_one_iff`,
  `stochStationaryBirthRate_one_div_one_add_iff`,
  `rationalReproductionKernel_stochStationaryBirthRate`.
- `\label{sizeDistSth}`, `\label{sizederivative}`, `\label{inverse}`, `\label{sizedensitystoch}`:
  `exp_neg_mul_stochExpectedSizeInv_rational`, `stochSizeDensity_rational_eq`,
  `stochSizeDensity_stochStationaryBirthRate_rational`.
- `\label{numericalSection}`, `\label{R0eq}`, `\label{bbarDet}`, `\label{ThmAsyLimit}`,
  `\label{figTeoVsSim}`, `\label{HeuVsSim}`:
  `detStationaryBirthRate_rationalGrowth_iff`,
  `exists_pos_det_iff_exists_pos_stoch_rationalGrowth`,
  `rationalGrowth_equilibrium_and_limit`, `figure3_rationalGrowth_nonvacuous`.

-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2404_14035

/-! ### 1. Transcendental Equation for the Stochastic Stationary Birth Rate -/

/-- Exact evaluation of `stochReproductionNumber` for the Beverton–Holt growth law
$g(z) = g_0 / (1 + z)$ at unit area $A = 1$: for $B > 0$ and $\mu > 0$,
$R(B; g(\cdot / 1)) = (\beta_0 g_0 / \mu^2) K(B / \mu)$, where
$K(x) = (\gamma + \ln x + \Gamma(0, x)) / x$. -/
theorem stochReproductionNumber_rational_one {β₀ g₀ mu B : ℝ} (hB : 0 < B) (hmu : 0 < mu) :
    stochReproductionNumber β₀ (fun m : ℕ ↦ rationalGrowth g₀ 1 ((m : ℝ) / 1)) mu B =
      (β₀ * g₀ / mu ^ 2) * rationalReproductionKernel (B / mu) := by
  have hSeq : (fun m : ℕ ↦ rationalGrowth g₀ 1 ((m : ℝ) / 1)) =
      fun m : ℕ ↦ g₀ / (1 + (m : ℝ)) :=
    funext fun m ↦ by rw [div_one, rationalGrowth_one]
  rw [hSeq, stochReproductionNumber_def, integral_stochExpectedSize_rational_mul_exp hB hmu,
    rationalReproductionKernel_def]
  set S := Real.eulerMascheroniConstant + Real.log (B / mu) + Real.upperIncompleteGamma 0 (B / mu)
  have hB_ne := hB.ne'
  have hmu_ne := hmu.ne'
  field_simp [hB_ne, hmu_ne]

/-- Transcendental characterization of `stochStationaryBirthRate` for `rationalGrowth g₀ 1` at
unit area $A = 1$: when $g_0 > 0$, $\mu > 0$, $\beta_0 g_0 / \mu^2 > 1$, and $B > 0$, one has
$B = \bar{B}(1)$ if and only if
$\frac{\gamma + \ln(B / \mu) + \Gamma(0, B / \mu)}{B / \mu} = \frac{1}{\beta_0 g_0 / \mu^2}$. -/
theorem stochStationaryBirthRate_rational_one_iff {β₀ g₀ mu B : ℝ} (hg₀ : 0 < g₀)
    (hmu : 0 < mu) (hR₀ : 1 < β₀ * g₀ / mu ^ 2) (hB : 0 < B) :
    B = stochStationaryBirthRate β₀ (rationalGrowth g₀ 1) mu 1 ↔
      (Real.eulerMascheroniConstant + Real.log (B / mu) +
        Real.upperIncompleteGamma 0 (B / mu)) / (B / mu) = 1 / (β₀ * g₀ / mu ^ 2) := by
  have hAnti : AntitoneOn (rationalGrowth g₀ 1) (Set.Ici 0) :=
    (strictAntiOn_rationalGrowth hg₀ zero_lt_one).antitoneOn
  have hLim : Filter.Tendsto (rationalGrowth g₀ 1) Filter.atTop (nhds 0) :=
    tendsto_rationalGrowth_atTop_zero zero_lt_one
  have hR₀_zero : 1 < β₀ * rationalGrowth g₀ 1 0 / mu ^ 2 := by
    rwa [rationalGrowth_zero_right]
  have hFixed : B = stochStationaryBirthRate β₀ (rationalGrowth g₀ 1) mu 1 ↔
      stochReproductionNumber β₀ (fun m : ℕ ↦ rationalGrowth g₀ 1 ((m : ℝ) / 1)) mu B = 1 :=
    ⟨fun hEq ↦ hEq ▸
        stochReproductionNumber_stochStationaryBirthRate hmu zero_lt_one hAnti hLim hR₀_zero,
      stochStationaryBirthRate_unique hmu zero_lt_one hAnti hLim hR₀_zero hB⟩
  rw [hFixed, stochReproductionNumber_rational_one hB hmu, rationalReproductionKernel_def]
  have hR₀_ne : β₀ * g₀ / mu ^ 2 ≠ 0 := (zero_lt_one.trans hR₀).ne'
  rw [mul_comm, ← eq_div_iff hR₀_ne]

/-- Explicit function-literal form of `stochStationaryBirthRate_rational_one_iff` for
$z \mapsto g_0 / (1 + z)$ at unit area $A = 1$ when $g_0 > 0$, $\mu > 0$,
$\beta_0 g_0 / \mu^2 > 1$, and $B > 0$. -/
theorem stochStationaryBirthRate_one_div_one_add_iff {β₀ g₀ mu B : ℝ} (hg₀ : 0 < g₀)
    (hmu : 0 < mu) (hR₀ : 1 < β₀ * g₀ / mu ^ 2) (hB : 0 < B) :
    B = stochStationaryBirthRate β₀ (fun z ↦ g₀ / (1 + z)) mu 1 ↔
      (Real.eulerMascheroniConstant + Real.log (B / mu) +
        Real.upperIncompleteGamma 0 (B / mu)) / (B / mu) = 1 / (β₀ * g₀ / mu ^ 2) := by
  rw [show (fun z : ℝ ↦ g₀ / (1 + z)) = rationalGrowth g₀ 1 from
    (funext (rationalGrowth_one g₀)).symm]
  exact stochStationaryBirthRate_rational_one_iff hg₀ hmu hR₀ hB

/-- For $g_0 > 0$, $\mu > 0$, and $\beta_0 g_0 / \mu^2 > 1$, the stochastic stationary birth rate
$\bar{B} = \mathrm{stochStationaryBirthRate}\,\beta_0\,(z \mapsto g_0 / (1 + z))\,\mu\,1$ is
strictly positive and satisfies
$\frac{\gamma + \ln(\bar{B} / \mu) + \Gamma(0, \bar{B} / \mu)}{\bar{B} / \mu} =
\frac{1}{\beta_0 g_0 / \mu^2}$. -/
theorem rationalReproductionKernel_stochStationaryBirthRate {β₀ g₀ mu : ℝ} (hg₀ : 0 < g₀)
    (hmu : 0 < mu) (hR₀ : 1 < β₀ * g₀ / mu ^ 2) :
    let BBar := stochStationaryBirthRate β₀ (fun z ↦ g₀ / (1 + z)) mu 1
    0 < BBar ∧
      (Real.eulerMascheroniConstant + Real.log (BBar / mu) +
        Real.upperIncompleteGamma 0 (BBar / mu)) / (BBar / mu) = 1 / (β₀ * g₀ / mu ^ 2) := by
  intro BBar
  have hBBar_eq : BBar = stochStationaryBirthRate β₀ (rationalGrowth g₀ 1) mu 1 :=
    congrArg (fun g ↦ stochStationaryBirthRate β₀ g mu 1) (funext (rationalGrowth_one g₀)).symm
  have hPos : 0 < BBar := by
    rw [hBBar_eq]
    exact stochStationaryBirthRate_pos hmu zero_lt_one
      (strictAntiOn_rationalGrowth hg₀ zero_lt_one).antitoneOn
      (tendsto_rationalGrowth_atTop_zero zero_lt_one)
      (by rwa [rationalGrowth_zero_right])
  exact ⟨hPos, (stochStationaryBirthRate_one_div_one_add_iff hg₀ hmu hR₀ hPos).mp rfl⟩

/-! ### 2. Closed-Form Inverse Expected Size and Stationary Size Density -/

/-- Closed-form exponential-age inverse identity for `stochExpectedSizeInv` with discrete growth
rates $g_m = g_0 / (1 + m)$: when $g_0 > 0$, $\lambda > 0$, $\mu > 0$, and $x \ge 0$,
$e^{-\mu \bar{s}^{-1}(x)} = \frac{\mu}{\lambda}
F^{-1}\!\left(\frac{\mu}{g_0} x + F\!\left(\frac{\lambda}{\mu}\right)\right)$. -/
theorem exp_neg_mul_stochExpectedSizeInv_rational {g₀ lam mu x : ℝ} (hg₀ : 0 < g₀)
    (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 ≤ x) :
    Real.exp (-(mu * stochExpectedSizeInv (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) lam mu x)) =
      (mu / lam) * rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (lam / mu)) := by
  rw [stochExpectedSizeInv_def]
  exact exp_neg_mul_invFunOn_stochExpectedSize_rational hg₀ hlam hmu hx

/-- Closed-form stochastic stationary size density for discrete growth rates $g_m = g_0 / (1 + m)$:
when $g_0 > 0$, $\mu > 0$, $B > 0$, and $x > 0$,
$\bar{U}(x) = \frac{\mu}{g_0} \frac{(F^{-1}((\mu / g_0) x + F(B / \mu)))^2}{1 -
\exp(-F^{-1}((\mu / g_0) x + F(B / \mu)))}$. -/
theorem stochSizeDensity_rational_eq {g₀ mu B x : ℝ} (hg₀ : 0 < g₀) (hmu : 0 < mu)
    (hB : 0 < B) (hx : 0 < x) :
    stochSizeDensity (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) mu B x =
      (mu / g₀) *
        (rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (B / mu))) ^ 2 /
        (1 - Real.exp
          (-rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (B / mu)))) := by
  have hAnti : Antitone (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) := fun m n hmn ↦
    div_le_div_of_nonneg_left hg₀.le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
  have hLim : Filter.Tendsto (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) Filter.atTop (nhds 0) :=
    ((tendsto_rationalGrowth_atTop_zero (g₀ := g₀) zero_lt_one).comp
      tendsto_natCast_atTop_atTop).congr fun m ↦ rationalGrowth_one g₀ (m : ℝ)
  have hg0 : 0 < (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) 0 := by simpa using hg₀
  rw [stochSizeDensity_eq hmu hB hAnti hLim hg0 hx, stochExpectedSizeInv_def]
  exact stochSizeDensity_rational_ratio_eq hg₀ hB hmu hx

/-- Closed-form stochastic stationary size density evaluated at the equilibrium birth rate
$\bar{B} = \mathrm{stochStationaryBirthRate}\,\beta_0\,(z \mapsto g_0 / (1 + z))\,\mu\,1$ when
$g_0 > 0$, $\mu > 0$, $\beta_0 g_0 / \mu^2 > 1$, and $x > 0$. -/
theorem stochSizeDensity_stochStationaryBirthRate_rational {β₀ g₀ mu x : ℝ} (hg₀ : 0 < g₀)
    (hmu : 0 < mu) (hR₀ : 1 < β₀ * g₀ / mu ^ 2) (hx : 0 < x) :
    let BBar := stochStationaryBirthRate β₀ (fun z ↦ g₀ / (1 + z)) mu 1
    stochSizeDensity (fun m : ℕ ↦ g₀ / (1 + (m : ℝ))) mu BBar x =
      (mu / g₀) *
        (rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (BBar / mu))) ^ 2 /
        (1 - Real.exp
          (-rationalSizePrimitiveInv ((mu / g₀) * x + rationalSizePrimitive (BBar / mu)))) := by
  intro BBar
  exact stochSizeDensity_rational_eq hg₀ hmu
    (rationalReproductionKernel_stochStationaryBirthRate hg₀ hmu hR₀).1 hx

/-! ### 3. Deterministic Transcendental Equation, Equilibrium Package, and Non-Vacuity -/

/-- Transcendental characterization of `detStationaryBirthRate` for `rationalGrowth g₀ z₀`: when
$g_0 > 0$, $z_0 > 0$, $\mu > 0$, $\beta_0 g_0 / \mu^2 > 1$, and $b > 0$, one has $b = \bar{b}$ if
and only if $\frac{\ln(1 + b / (\mu z_0))}{b / (\mu z_0)} = \frac{1}{\beta_0 g_0 / \mu^2}$. -/
theorem detStationaryBirthRate_rationalGrowth_iff {β₀ g₀ z₀ mu b : ℝ} (hg₀ : 0 < g₀)
    (hz₀ : 0 < z₀) (hmu : 0 < mu) (hR₀ : 1 < β₀ * g₀ / mu ^ 2) (hb : 0 < b) :
    b = detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu ↔
      Real.log (1 + b / (mu * z₀)) / (b / (mu * z₀)) = 1 / (β₀ * g₀ / mu ^ 2) := by
  have hAnti := (strictAntiOn_rationalGrowth hg₀ hz₀).antitoneOn
  have hCont0 := continuousOn_rationalGrowth (g₀ := g₀) hz₀ 0 le_rfl
  have hLim := tendsto_rationalGrowth_atTop_zero (g₀ := g₀) hz₀
  have hR₀_zero : 1 < β₀ * rationalGrowth g₀ z₀ 0 / mu ^ 2 := by
    rwa [rationalGrowth_zero_right]
  have hFixed : b = detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu ↔
      detReproductionNumber β₀ (rationalGrowth g₀ z₀) mu b = 1 :=
    ⟨fun hEq ↦ hEq ▸ detReproductionNumber_detStationaryBirthRate hmu hAnti hCont0 hLim hR₀_zero,
      detStationaryBirthRate_unique hmu hAnti hCont0 hLim hR₀_zero hb⟩
  rw [hFixed, detReproductionNumber_rationalGrowth hg₀ hz₀ hmu hb]
  have hR₀_ne : β₀ * g₀ / mu ^ 2 ≠ 0 := (zero_lt_one.trans hR₀).ne'
  have hRewrite : (β₀ * g₀ * z₀ / (mu * b)) * Real.log (1 + b / (mu * z₀)) =
      (Real.log (1 + b / (mu * z₀)) / (b / (mu * z₀))) * (β₀ * g₀ / mu ^ 2) := by
    set L := Real.log (1 + b / (mu * z₀))
    have hmu_ne := hmu.ne'
    have hz₀_ne := hz₀.ne'
    have hb_ne := hb.ne'
    field_simp [hmu_ne, hz₀_ne, hb_ne]
  rw [hRewrite, ← eq_div_iff hR₀_ne]

/-- Coincidence of the deterministic and stochastic supercritical existence thresholds for the
Beverton–Holt growth law $g(z) = g_0 / (1 + z / z_0)$ at every $g_0 > 0$, $z_0 > 0$, $\mu > 0$,
$A > 0$, and arbitrary fertility slope $\beta_0 \in \mathbb{R}$. -/
theorem exists_pos_det_iff_exists_pos_stoch_rationalGrowth (β₀ : ℝ) {g₀ z₀ mu A : ℝ}
    (hg₀ : 0 < g₀) (hz₀ : 0 < z₀) (hmu : 0 < mu) (hA : 0 < A) :
    (∃ b : ℝ, 0 < b ∧ detReproductionNumber β₀ (rationalGrowth g₀ z₀) mu b = 1) ↔
      (∃ B : ℝ, 0 < B ∧
        stochReproductionNumber β₀ (fun m ↦ rationalGrowth g₀ z₀ ((m : ℝ) / A)) mu B = 1) :=
  exists_pos_det_iff_exists_pos_stoch hmu hA (strictAntiOn_rationalGrowth hg₀ hz₀)
    (continuousOn_rationalGrowth hz₀ 0 le_rfl) (tendsto_rationalGrowth_atTop_zero hz₀)

/-- Joint equilibrium and large-area convergence package for `rationalGrowth`: for $g_0 > 0$,
$z_0 > 0$, $\mu > 0$, and $\beta_0 g_0 / \mu^2 > 1$, the growth rate $g(z) = g_0 / (1 + z / z_0)$
is strictly antitone and continuous on $[0, \infty)$ with $\lim_{z \to \infty} g(z) = 0$,
satisfies $R_0 > 1$, admits a positive deterministic stationary birth rate $\bar{b} > 0$ solving
the constant-history renewal equation, admits for every area $A > 0$ a positive stochastic
stationary birth rate $\bar{B}(A) > 0$ solving $R(\bar{B}(A)) = 1$, and satisfies
$\lim_{A \to \infty} \bar{B}(A) / A = \bar{b}$. -/
theorem rationalGrowth_equilibrium_and_limit {β₀ g₀ z₀ mu : ℝ} (hg₀ : 0 < g₀)
    (hz₀ : 0 < z₀) (hmu : 0 < mu) (hR₀ : 1 < β₀ * g₀ / mu ^ 2) :
    StrictAntiOn (rationalGrowth g₀ z₀) (Set.Ici 0) ∧
      ContinuousOn (rationalGrowth g₀ z₀) (Set.Ici 0) ∧
      Filter.Tendsto (rationalGrowth g₀ z₀) Filter.atTop (nhds 0) ∧
      1 < basicReproductionNumber (fun x ↦ β₀ * x) (rationalGrowth g₀ z₀) mu 0 ∧
      0 < detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu ∧
      detRenewalRHS (fun x ↦ β₀ * x) (rationalGrowth g₀ z₀) mu 0
        (fun _ ↦ detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu) 0 =
        detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu ∧
      (∀ A : ℝ, 0 < A → 0 < stochStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu A ∧
        stochReproductionNumber β₀ (fun m ↦ rationalGrowth g₀ z₀ ((m : ℝ) / A)) mu
          (stochStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu A) = 1) ∧
      Filter.Tendsto (fun A : ℝ ↦ stochStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu A / A)
        Filter.atTop (nhds (detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu)) := by
  have hStrict := strictAntiOn_rationalGrowth hg₀ hz₀
  have hCont := continuousOn_rationalGrowth (g₀ := g₀) hz₀
  have hLim := tendsto_rationalGrowth_atTop_zero (g₀ := g₀) hz₀
  have hR₀_basic : 1 < basicReproductionNumber (fun x ↦ β₀ * x) (rationalGrowth g₀ z₀) mu 0 := by
    rwa [basicReproductionNumber_rationalGrowth hmu]
  have hR₀_zero : 1 < β₀ * rationalGrowth g₀ z₀ 0 / mu ^ 2 := by
    rwa [rationalGrowth_zero_right]
  have hbBar_pos : 0 < detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu :=
    detStationaryBirthRate_pos hmu hStrict.antitoneOn (hCont 0 le_rfl) hLim hR₀_zero
  have hbBar_fp : detRenewalRHS (fun x ↦ β₀ * x) (rationalGrowth g₀ z₀) mu 0
      (fun _ ↦ detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu) 0 =
      detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu := by
    have hRep := detReproductionNumber_detStationaryBirthRate hmu hStrict.antitoneOn
      (hCont 0 le_rfl) hLim hR₀_zero
    rw [detReproductionNumber_def] at hRep
    rw [detRenewalRHS_const_eq_self_iff 0 hbBar_pos hmu]
    have hInt : (∫ a in Set.Ioi (0 : ℝ),
        β₀ * (0 + detStationarySize (rationalGrowth g₀ z₀) mu
          (detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu) a) * Real.exp (-(mu * a))) =
        β₀ * ∫ a in Set.Ioi (0 : ℝ),
          detStationarySize (rationalGrowth g₀ z₀) mu
            (detStationaryBirthRate β₀ (rationalGrowth g₀ z₀) mu) a * Real.exp (-(mu * a)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring
    rw [hInt, hRep]
  exact ⟨hStrict, hCont, hLim, hR₀_basic, hbBar_pos, hbBar_fp,
    fun A hA ↦ ⟨stochStationaryBirthRate_pos hmu hA hStrict.antitoneOn hLim hR₀_zero,
      stochReproductionNumber_stochStationaryBirthRate hmu hA hStrict.antitoneOn hLim hR₀_zero⟩,
    tendsto_stochStationaryBirthRate_div_area_of_strictAntiOn hmu hStrict hLim hR₀_basic
      hbBar_pos hbBar_fp⟩

/-- Concrete zero-hypothesis instantiation of `rationalGrowth_equilibrium_and_limit` at the
numerical benchmark parameters $\beta_0 = 3$, $g_0 = 10$, $z_0 = 1$, and $\mu = 1$
($R_0 = 30 > 1$). -/
theorem figure3_rationalGrowth_nonvacuous :
    StrictAntiOn (rationalGrowth 10 1) (Set.Ici 0) ∧
      ContinuousOn (rationalGrowth 10 1) (Set.Ici 0) ∧
      Filter.Tendsto (rationalGrowth 10 1) Filter.atTop (nhds 0) ∧
      1 < basicReproductionNumber (fun x ↦ 3 * x) (rationalGrowth 10 1) 1 0 ∧
      0 < detStationaryBirthRate 3 (rationalGrowth 10 1) 1 ∧
      detRenewalRHS (fun x ↦ 3 * x) (rationalGrowth 10 1) 1 0
        (fun _ ↦ detStationaryBirthRate 3 (rationalGrowth 10 1) 1) 0 =
        detStationaryBirthRate 3 (rationalGrowth 10 1) 1 ∧
      (∀ A : ℝ, 0 < A → 0 < stochStationaryBirthRate 3 (rationalGrowth 10 1) 1 A ∧
        stochReproductionNumber 3 (fun m ↦ rationalGrowth 10 1 ((m : ℝ) / A)) 1
          (stochStationaryBirthRate 3 (rationalGrowth 10 1) 1 A) = 1) ∧
      Filter.Tendsto (fun A : ℝ ↦ stochStationaryBirthRate 3 (rationalGrowth 10 1) 1 A / A)
        Filter.atTop (nhds (detStationaryBirthRate 3 (rationalGrowth 10 1) 1)) :=
  rationalGrowth_equilibrium_and_limit (by norm_num) zero_lt_one zero_lt_one (by norm_num)

end Papers.arxiv_2404_14035
