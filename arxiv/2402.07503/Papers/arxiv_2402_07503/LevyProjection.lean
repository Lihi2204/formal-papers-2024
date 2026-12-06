module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.AffineTermStructure.Characterization
public import PaperLib.Probability.LevyProcess.AlphaStableProcess
public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.Probability.Process.LocalProperty
public import Papers.arxiv_2402_07503.MomentCore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Martingale.Local.Dominated

/-!
# Multivariate Lévy Martingales, Noise Projections, and Autonomous Short-Rate SDEs

This module formalizes Section 2.1, the carrier layer of Section 2.2, and the canonical
$\mathbb{A}_g \to \mathrm{CBI}$ bridge of Michał Barski and Rafał Łochowski, *Affine term structure
models driven by independent Lévy processes* (`arXiv:2402.07503v1`):

1. **Multivariate Lévy martingales and Laplace exponents (§2.1, `(2.1)–(2.4)`)**:
   `IsMultivariateLevyMartingale`, `multivariateJumpLaplace`, and `multivariateLevyLaplace`.
2. **Canonical $\alpha$-stable martingales and Pareto right-tail asymptotics (`(2.5)–(2.7)`,
   `\label{tails_Zzz}`)**: `canonicalStableNolanScale`, `canonicalStableMarginalLaw`, the Gamma
   reflection identity `canonicalStableTailConst_eq`
   ($-t c_\alpha / \Gamma(1 - \alpha) = t / \alpha$), and the exact right-tail asymptotic
   `canonicalStableMartingale_tail_asymptotic`
   ($\mathbb{P}(Z^\alpha(t) > z) \sim (-t c_\alpha / \Gamma(1 - \alpha)) z^{-\alpha} =
   (t / \alpha) z^{-\alpha}$ as $z \to +\infty$ for $\alpha \in (1, 2)$, $t > 0$), instantiated on
   `ProbabilityTheory.strictlyAlphaStablePosProcess`.
3. **One-dimensional projections of multivariate Lévy noise (`(2.8)–(2.12)`)**:
   `projectedProcess`, `projectedJumpMeasure`, Lévy-measure and large-jump integrability
   preservation, and the projected Laplace exponent formulas
   `multivariateLevyLaplace_smul_eq_projectedJumpMeasure` and
   `multivariateLevyLaplace_smul_eq_jumpLaplaceExponent`.
4. **Autonomous short-rate SDEs, generating pairs, and canonical $\mathbb{A}_g$ realizations**:
   `sdeGenerator`, `IsAutonomousLevyMartingaleSDESolution`, `GeneratesAffineShortRateSDE` (plus the
   bounded-sensitivity local-martingale bridge
   `martingale_discountedBondProcess_of_locally_nonneg`), `IsGeneratingPair`,
   `HasCBILevySDECoefficients`, `AgParams.toCBIParams`, and `IsAgProcess`.

## Main declarations

- `Papers.«arxiv-2402.07503».IsMultivariateLevyMartingale`,
  `Papers.«arxiv-2402.07503».multivariateJumpLaplace`,
  `Papers.«arxiv-2402.07503».multivariateLevyLaplace`.
- `Papers.«arxiv-2402.07503».canonicalStableNolanScale`,
  `Papers.«arxiv-2402.07503».canonicalStableMarginalLaw`,
  `Papers.«arxiv-2402.07503».canonicalStableTailConst_eq`,
  `Papers.«arxiv-2402.07503».canonicalStableMartingale_tail_asymptotic`,
  `Papers.«arxiv-2402.07503».strictlyAlphaStablePosProcess_tail_asymptotic`.
- `Papers.«arxiv-2402.07503».projectedProcess`,
  `Papers.«arxiv-2402.07503».projectedJumpMeasure`,
  `Papers.«arxiv-2402.07503».multivariateLevyLaplace_smul_eq_projectedJumpMeasure`,
  `Papers.«arxiv-2402.07503».multivariateLevyLaplace_smul_eq_jumpLaplaceExponent`.
- `Papers.«arxiv-2402.07503».sdeGenerator`,
  `Papers.«arxiv-2402.07503».IsAutonomousLevyMartingaleSDESolution`,
  `Papers.«arxiv-2402.07503».GeneratesAffineShortRateSDE`,
  `Papers.«arxiv-2402.07503».IsGeneratingPair`,
  `Papers.«arxiv-2402.07503».HasCBILevySDECoefficients`,
  `Papers.«arxiv-2402.07503».AgParams.toCBIParams`,
  `Papers.«arxiv-2402.07503».IsAgProcess`,
  `Papers.«arxiv-2402.07503».exists_isAgProcess`.

## Source correspondence

Corresponds to `CIR_independent_new12022024.tex`
(`arXiv:2402.07503v1`):
- Section 2.1 (`\eqref{chrakterystyki Z}`--`\eqref{charakterystyki rzutu}`, `\label{tails_Zzz}`).
- Section 2.2 carrier definitions (`\label{prop wstepny}`, Section 2.2.1 problem formulation) and
  Section 3.2 canonical $\mathbb{A}_g$ CBI parameters (`\eqref{podklasy dla rownann}`).

## Formalization notes

See `README.md#formalization-notes` for the boundary drift threshold in Proposition 2.1(A)(d),
recorded in `HasCBILevySDECoefficients` with $b \ge \int_{(0, \infty)} v\,\nu_{G(0)}(\mathrm{d}v)$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Asymptotics BoundedContinuousFunction ENNReal Matrix NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2402_07503

/-! ### 1. Multivariate Lévy Martingales and Laplace Exponents -/

/-- Equivalence between `IsPosMartingaleJumpMeasure` ($\rho((-\infty, 0]) = 0$ and
$\int_{(0, \infty)} (v^2 \wedge v)\,\rho(\mathrm{d}v) < \infty$, `\eqref{war calkowe na mu}`)
and a spectrally positive Lévy measure with integrable large jumps on $(1, \infty)$. -/
theorem isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one {ρ : Measure ℝ} :
    IsPosMartingaleJumpMeasure ρ ↔
      ProbabilityTheory.IsSpectrallyPositiveLevyMeasure ρ ∧
        IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) ρ := by
  rw [isPosMartingaleJumpMeasure_iff, ProbabilityTheory.isSpectrallyPositiveLevyMeasure_iff_Ioi]
  constructor
  · rintro ⟨h0, hfin⟩
    refine ⟨⟨h0, ?_⟩, ?_⟩
    · refine (lintegral_mono_ae ?_).trans_lt hfin
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt v 1 with hv1 | hv1
      · have hv2 : v ^ 2 ≤ v := by nlinarith
        rw [min_eq_right (by nlinarith : v ^ 2 ≤ 1), min_eq_left hv2]
      · rw [min_eq_left (by nlinarith : 1 ≤ v ^ 2), min_eq_right (by nlinarith : v ≤ v ^ 2)]
        exact hv1.le
    · refine ⟨(measurable_id).aestronglyMeasurable, ?_⟩
      have hsub : ∫⁻ v in Ioi (1 : ℝ), ‖v‖ₑ ∂ρ ≤
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ := by
        calc
          ∫⁻ v in Ioi (1 : ℝ), ‖v‖ₑ ∂ρ =
              ∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 1 < v) ↦ ?_
            rw [Real.eNorm_eq_ofReal (by linarith), min_eq_right (by nlinarith : v ≤ v ^ 2)]
          _ ≤ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ :=
            lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
      exact hsub.trans_lt hfin
  · rintro ⟨⟨h0, hlevy⟩, hmom⟩
    refine ⟨h0, ?_⟩
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have hle : ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (min (v ^ 2) v) ∂ρ ≤
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (v ^ 2)) ∂ρ := by
        calc
          ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (min (v ^ 2) v) ∂ρ ≤
              ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal (min 1 (v ^ 2)) ∂ρ := by
            refine (setLIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))
              fun v hv ↦ ?_).le
            rw [min_eq_left (by nlinarith [hv.1, hv.2] : v ^ 2 ≤ v),
              min_eq_right (by nlinarith [hv.1, hv.2] : v ^ 2 ≤ 1)]
          _ ≤ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (v ^ 2)) ∂ρ :=
            lintegral_mono_set Ioc_subset_Ioi_self
      exact hle.trans_lt hlevy
    · have heq : ∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal (min (v ^ 2) v) ∂ρ =
          ∫⁻ v in Ioi (1 : ℝ), ‖v‖ₑ ∂ρ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 1 < v) ↦ ?_
        rw [Real.eNorm_eq_ofReal (by linarith), min_eq_right (by nlinarith : v ≤ v ^ 2)]
      exact heq.trans_lt hmom.hasFiniteIntegral

/-- A $d$-dimensional process $Z$ on $(\Omega, \mathcal{F}, (\mathcal{F}_t), P_0)$ is a
**càdlàg multivariate Lévy martingale** with Gaussian covariance $Q$ and Lévy measure $\nu$
(Section 2.1, `\eqref{chrakterystyki Z}`) if it is a strongly adapted càdlàg Lévy process for a
characteristic triplet with covariance $Q$ and Lévy measure $\nu$, finite large-jump first moment
$\int_{\|y\| > 1} \|y\|\,\nu(\mathrm{d}y) < \infty$, filtration-independent increments, and true
martingale coordinates. -/
structure IsMultivariateLevyMartingale {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P₀ : Measure Ω)
    (Q : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Existence of an underlying Lévy characteristic triplet with covariance `Q` and jump measure
  `ν` under `P₀`. -/
  exists_triplet :
    ∃ τ : ProbabilityTheory.LevyTriplet d,
      τ.cov = Q ∧ τ.levyMeasure = ν ∧ ProbabilityTheory.IsLevyTripletProcess τ Z P₀
  /-- Finite first moment of large jumps $\int_{\|y\| > 1} \|y\|\,\nu(\mathrm{d}y) < \infty$. -/
  integrableOn_largeJumps :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν
  /-- Strong adaptedness of `Z` to `ℱ`. -/
  stronglyAdapted : StronglyAdapted ℱ Z
  /-- Future increments $Z_{s + t} - Z_s$ are independent of $\mathcal{F}_s$. -/
  indep_increment_filtration : ∀ s t : ℝ≥0,
    ProbabilityTheory.Indep (ℱ s)
      (MeasurableSpace.comap (fun ω ↦ Z (s + t) ω - Z s ω) inferInstance) P₀
  /-- Sample-path càdlàg regularity in $\mathbb{R}^d$. -/
  isCadlag : ∀ ω : Ω, IsCadlag (fun t : ℝ≥0 ↦ Z t ω)
  /-- Every coordinate of `Z` is a true `ℱ`-martingale under `P₀`. -/
  martingale_coord : ∀ i : Fin d, Martingale (fun t ω ↦ Z t ω i) ℱ P₀

/-- Positive semidefiniteness of the Gaussian covariance matrix `Q` of a multivariate Lévy
martingale. -/
theorem IsMultivariateLevyMartingale.posSemidef_Q {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z) : Q.PosSemidef := by
  obtain ⟨τ, rfl, -, -⟩ := hZ.exists_triplet
  exact τ.cov_posSemidef

/-- Lévy-measure property of the jump measure `ν` of a multivariate Lévy martingale. -/
theorem IsMultivariateLevyMartingale.isLevyMeasure_ν {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z) : ProbabilityTheory.IsLevyMeasure ν := by
  obtain ⟨τ, -, rfl, -⟩ := hZ.exists_triplet
  exact τ.isLevyMeasure

/-- Probability-measure property of `P₀` for a multivariate Lévy martingale. -/
theorem IsMultivariateLevyMartingale.isProbabilityMeasure {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z) : IsProbabilityMeasure P₀ := by
  obtain ⟨τ, -, -, hproc⟩ := hZ.exists_triplet
  exact hproc.isProbabilityMeasure

/-- Compensated jump Laplace exponent
$J_X(\lambda) = \int_{\mathbb{R}^d} (e^{-\langle \lambda, y \rangle} - 1 +
\langle \lambda, y \rangle)\,\nu(\mathrm{d}y)$ (`\eqref{Jdef}`). -/
def multivariateJumpLaplace {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin d), (Real.exp (-⟪lam, y⟫) - 1 + ⟪lam, y⟫) ∂ν

theorem multivariateJumpLaplace_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (lam : EuclideanSpace ℝ (Fin d)) :
    multivariateJumpLaplace ν lam =
      ∫ y : EuclideanSpace ℝ (Fin d), (Real.exp (-⟪lam, y⟫) - 1 + ⟪lam, y⟫) ∂ν := by
  rfl

@[simp, grind =]
theorem multivariateJumpLaplace_zero_right {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    multivariateJumpLaplace ν 0 = 0 := by
  simp [multivariateJumpLaplace_def]

@[simp, grind =]
theorem multivariateJumpLaplace_zero_measure {d : ℕ} (lam : EuclideanSpace ℝ (Fin d)) :
    multivariateJumpLaplace 0 lam = 0 := by
  simp [multivariateJumpLaplace_def]

/-- Full multivariate Lévy-martingale Laplace exponent
$J_Z(\lambda) = \frac{1}{2}\langle Q \lambda, \lambda \rangle + J_X(\lambda)$
(`\eqref{LaplaceZ}`). -/
def multivariateLevyLaplace {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (lam : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec lam), lam⟫ +
    multivariateJumpLaplace ν lam

theorem multivariateLevyLaplace_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (lam : EuclideanSpace ℝ (Fin d)) :
    multivariateLevyLaplace Q ν lam =
      (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec lam), lam⟫ +
        multivariateJumpLaplace ν lam := by
  rfl

@[simp, grind =]
theorem multivariateLevyLaplace_zero_right {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    multivariateLevyLaplace Q ν 0 = 0 := by
  simp [multivariateLevyLaplace_def]

/-! ### 2. Canonical $\alpha$-Stable Martingales and Pareto Right-Tail Asymptotics -/

/-- Nolan scale factor
$c_0(\alpha) = \frac{\pi}{2 \Gamma(1 + \alpha) \sin(\pi \alpha / 2)}$ matching
`ProbabilityTheory.strictlyAlphaStableLevyMeasure α (canonicalStableNolanScale α)` to the canonical
Lévy density $v^{-(\alpha + 1)} \mathbf{1}_{\{v > 0\}}\,\mathrm{d}v$ of Section 2.1. -/
def canonicalStableNolanScale (α : ℝ) : ℝ :=
  Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2))

theorem canonicalStableNolanScale_def (α : ℝ) :
    canonicalStableNolanScale α =
      Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2)) := by
  rfl

/-- Strict positivity of `canonicalStableNolanScale α` for $\alpha \in (0, 2)$. -/
theorem canonicalStableNolanScale_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < canonicalStableNolanScale α := by
  rw [canonicalStableNolanScale_def]
  have hsin : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hΓ : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Exact match between `strictlyAlphaStableLevyMeasure α (canonicalStableNolanScale α)` and the
canonical stable Lévy measure $v^{-(\alpha + 1)} \mathbf{1}_{\{v > 0\}}\,\mathrm{d}v$
(`alphaStableLevyMeasure α 1`). -/
theorem strictlyAlphaStableLevyMeasure_canonicalStableNolanScale {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    ProbabilityTheory.strictlyAlphaStableLevyMeasure α (canonicalStableNolanScale α) =
      ProbabilityTheory.alphaStableLevyMeasure α 1 := by
  rw [ProbabilityTheory.strictlyAlphaStableLevyMeasure_def,
    ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure hα0 hα2 zero_lt_one,
    canonicalStableNolanScale_def, one_mul]

/-- Marginal distribution at time $t \ge 0$ of a canonical $\alpha$-stable martingale
($\alpha \in (1, 2]$): standard Brownian motion $\mathcal{N}(0, t)$ for $\alpha = 2$, and the
centered totally positively skewed $\alpha$-stable law with Lévy measure
$t v^{-(\alpha + 1)} \mathbf{1}_{\{v > 0\}}\,\mathrm{d}v$ for $\alpha \in (1, 2)$. -/
def canonicalStableMarginalLaw (α t : ℝ) : Measure ℝ :=
  if α = 2 then ProbabilityTheory.gaussianReal 0 (Real.toNNReal t)
  else
    let s : ℝ≥0 := (Real.toNNReal (t * canonicalStableNolanScale α)) ^ α⁻¹
    TauCeti.Probability.stableMeasure α 1 s ((s : ℝ) * Real.tan (Real.pi * α / 2))

theorem canonicalStableMarginalLaw_def (α t : ℝ) :
    canonicalStableMarginalLaw α t =
      if α = 2 then ProbabilityTheory.gaussianReal 0 (Real.toNNReal t)
      else
        let s : ℝ≥0 := (Real.toNNReal (t * canonicalStableNolanScale α)) ^ α⁻¹
        TauCeti.Probability.stableMeasure α 1 s ((s : ℝ) * Real.tan (Real.pi * α / 2)) := by
  rfl

/-- `strictlyAlphaStablePosProcess α (canonicalStableNolanScale α) t` has marginal law
`canonicalStableMarginalLaw α t` for $\alpha \in (1, 2)$ and $t \ge 0$. -/
theorem hasLaw_strictlyAlphaStablePosProcess_canonical {α t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht : 0 ≤ t) :
    ProbabilityTheory.HasLaw
      (ProbabilityTheory.strictlyAlphaStablePosProcess α (canonicalStableNolanScale α) t)
      (canonicalStableMarginalLaw α t)
      (ProbabilityTheory.strictlyAlphaStableLaw α (canonicalStableNolanScale α)) := by
  rw [canonicalStableMarginalLaw_def, ite_eq_right hα2.ne]
  exact ProbabilityTheory.hasLaw_strictlyAlphaStablePosProcess hα1 hα2
    (canonicalStableNolanScale_pos (zero_lt_one.trans hα1) hα2) ht

/-- Zero-mean (martingale centering) property $\mathbb{E}[Z^\alpha(t)] = 0$ of
`canonicalStableMarginalLaw α t` for all $\alpha \in (1, 2]$ and $t \ge 0$. -/
theorem integral_id_canonicalStableMarginalLaw {α t : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∫ x, x ∂(canonicalStableMarginalLaw α t) = 0 := by
  rw [canonicalStableMarginalLaw_def]
  split_ifs with h2
  · simp
  · have hlt : α < 2 := lt_of_le_of_ne hα2 h2
    rw [TauCeti.Probability.integral_id_stableMeasure ⟨hα1, hlt.le⟩ (by norm_num),
      TauCeti.Probability.stableS1Location_of_ne_one hα1.ne']
    ring

/-- Gamma-function identity in `\eqref{tails_Zzz}`: for every $\alpha \in (1, 2)$ and $t \in
\mathbb{R}$, $\frac{-t c_\alpha}{\Gamma(1 - \alpha)} = \frac{t}{\alpha}$. -/
theorem canonicalStableTailConst_eq {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (t : ℝ) :
    -t * canonicalStableConst α / Real.Gamma (1 - α) = t / α := by
  have h1α_ne : 1 - α ≠ 0 := by linarith
  have hΓ_ne : Real.Gamma (1 - α) ≠ 0 := by
    intro h0
    have hpos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α_ne, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [canonicalStableConst_of_ne_two hα2.ne, show (2 : ℝ) - α = (1 - α) + 1 by ring,
    Real.Gamma_add_one h1α_ne]
  have hα_ne : α ≠ 0 := by linarith
  have hα1_ne : α - 1 ≠ 0 := by linarith
  field_simp [hα_ne, hα1_ne, hΓ_ne]
  ring

/-- Pareto right-tail asymptotic `\eqref{tails_Zzz}` (`\label{tails_Zzz}`) for any random variable
$Z_t$ with canonical $\alpha$-stable martingale law ($\alpha \in (1, 2)$, $t > 0$):
$\mathbb{P}(Z_t > z) \sim \frac{-t c_\alpha}{\Gamma(1 - \alpha)} \frac{1}{z^\alpha} =
\frac{t}{\alpha z^\alpha}$ as $z \to +\infty$. -/
theorem canonicalStableMartingale_tail_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z_t : Ω → ℝ} {α t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht : 0 < t)
    (hLaw : ProbabilityTheory.HasLaw Z_t (canonicalStableMarginalLaw α t) P) :
    (fun z : ℝ ↦ P.real {ω | z < Z_t ω}) ~[atTop]
        (fun z : ℝ ↦ (-t * canonicalStableConst α / Real.Gamma (1 - α)) / z ^ α) ∧
      (fun z : ℝ ↦ P.real {ω | z < Z_t ω}) ~[atTop]
        (fun z : ℝ ↦ t / (α * z ^ α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hc₀_pos : 0 < canonicalStableNolanScale α := canonicalStableNolanScale_pos hα0 hα2
  let s : ℝ≥0 := (Real.toNNReal (t * canonicalStableNolanScale α)) ^ α⁻¹
  have hLaw' : ProbabilityTheory.HasLaw Z_t
      (TauCeti.Probability.stableMeasure α 1 s ((s : ℝ) * Real.tan (Real.pi * α / 2))) P := by
    rwa [canonicalStableMarginalLaw_def, ite_eq_right hα2.ne] at hLaw
  have hlim := hLaw'.tendsto_rpow_mul_measureReal_gt_stableMeasure ⟨hα0, hα2⟩ (by norm_num)
  have hs_pow : (s : ℝ) ^ α = t * canonicalStableNolanScale α := by
    have hmul_nn : 0 ≤ t * canonicalStableNolanScale α := mul_nonneg ht.le hc₀_pos.le
    rw [show (s : ℝ) = (t * canonicalStableNolanScale α) ^ α⁻¹ by
      simp [s, NNReal.coe_rpow, Real.coe_toNNReal _ hmul_nn],
      ← Real.rpow_mul hmul_nn, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hconst : TauCeti.Probability.stableTailConstant α * (s : ℝ) ^ α * (1 + 1) = t / α := by
    rw [hs_pow, TauCeti.Probability.stableTailConstant_def, canonicalStableNolanScale_def]
    have hsin : Real.sin (Real.pi * α / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])).ne'
    have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
    rw [add_comm 1 α, Real.Gamma_add_one hα0.ne']
    field_simp [Real.pi_pos.ne', hsin, hΓ, hα0.ne']
    norm_num
  rw [hconst] at hlim
  have htα_ne : t / α ≠ 0 := (div_pos ht hα0).ne'
  have hdiv : Tendsto (fun z : ℝ ↦ P.real {ω | z < Z_t ω} / (t / (α * z ^ α))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ ↦ (z ^ α * P.real {ω | z < Z_t ω}) / (t / α))
        atTop (𝓝 ((t / α) / (t / α))) := hlim.div_const (t / α)
    rw [div_self htα_ne] at h1
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    have hzα : z ^ α ≠ 0 := (Real.rpow_pos_of_pos hz α).ne'
    dsimp only
    field_simp [hzα, hα0.ne']
  have heq_rhs : Asymptotics.IsEquivalent atTop
      (fun z : ℝ ↦ P.real {ω | z < Z_t ω}) (fun z : ℝ ↦ t / (α * z ^ α)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · exact hdiv
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact (div_pos ht (mul_pos hα0 (Real.rpow_pos_of_pos hz α))).ne'
  have hfun : (fun z : ℝ ↦ t / (α * z ^ α)) =
      (fun z : ℝ ↦ (-t * canonicalStableConst α / Real.Gamma (1 - α)) / z ^ α) := by
    ext z
    rw [canonicalStableTailConst_eq hα1 hα2 t, div_div]
  have heq_lhs := heq_rhs
  rw [hfun] at heq_lhs
  exact ⟨heq_lhs, heq_rhs⟩

/-- Instantiation of `\eqref{tails_Zzz}` on the canonical càdlàg $\alpha$-stable Lévy martingale
`strictlyAlphaStablePosProcess α (canonicalStableNolanScale α)`. -/
theorem strictlyAlphaStablePosProcess_tail_asymptotic {α t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (ht : 0 < t) :
    let c₀ := canonicalStableNolanScale α
    (fun z : ℝ ↦ (ProbabilityTheory.strictlyAlphaStableLaw α c₀).real
        {ω | z < ProbabilityTheory.strictlyAlphaStablePosProcess α c₀ t ω}) ~[atTop]
      (fun z : ℝ ↦ (-t * canonicalStableConst α / Real.Gamma (1 - α)) / z ^ α) :=
  (canonicalStableMartingale_tail_asymptotic hα1 hα2 ht
    (hasLaw_strictlyAlphaStablePosProcess_canonical hα1 hα2 ht.le)).1

/-! ### 3. Projections of Multivariate Lévy Noise -/

/-- Projected scalar noise $Z^{G(x)}(t) = \langle G(x), Z(t) \rangle$
(`\eqref{projection of Z}`). -/
def projectedProcess {d : ℕ} {Ω : Type*} (G : ℝ → EuclideanSpace ℝ (Fin d))
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ⟪G x, Z t ω⟫

theorem projectedProcess_def {d : ℕ} {Ω : Type*} (G : ℝ → EuclideanSpace ℝ (Fin d))
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    projectedProcess G Z x t ω = ⟪G x, Z t ω⟫ := by
  rfl

@[simp, grind =]
theorem projectedProcess_apply {d : ℕ} {Ω : Type*} (G : ℝ → EuclideanSpace ℝ (Fin d))
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    projectedProcess G Z x t ω = ⟪G x, Z t ω⟫ := by
  rfl

/-- Projected Lévy measure
$\nu_g = (\nu \circ \langle g, \cdot \rangle^{-1})|_{\mathbb{R} \setminus \{0\}}$
of the scalar projection $\langle g, Z(t) \rangle$ (`\eqref{nu_G}` and
`\eqref{charakterystyki rzutu}`). -/
def projectedJumpMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  (ν.map (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪g, y⟫)).restrict ({0}ᶜ)

theorem projectedJumpMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d)) :
    projectedJumpMeasure ν g =
      (ν.map (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪g, y⟫)).restrict ({0}ᶜ) := by
  rfl

@[simp, grind =]
theorem projectedJumpMeasure_zero_right {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    projectedJumpMeasure ν 0 = 0 := by
  ext s hs
  rw [projectedJumpMeasure_def, Measure.restrict_apply hs,
    Measure.map_apply (by fun_prop) (hs.inter (MeasurableSet.singleton 0).compl)]
  have hempty : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪(0 : EuclideanSpace ℝ (Fin d)), y⟫) ⁻¹'
      (s ∩ {0}ᶜ) = ∅ := by ext y; simp
  rw [hempty, measure_empty, FunLike.coe_zero, Pi.zero_apply]

@[simp, grind =]
theorem projectedJumpMeasure_singleton_zero {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d)) :
    projectedJumpMeasure ν g {0} = 0 := by
  rw [projectedJumpMeasure_def, Measure.restrict_apply (MeasurableSet.singleton 0),
    inter_compl_self, measure_empty]

/-- For every measurable set $s \subseteq \mathbb{R} \setminus \{0\}$,
`projectedJumpMeasure ν g s = ν {y | ⟪g, y⟫ ∈ s}` (`\eqref{nu_G}`). -/
theorem projectedJumpMeasure_apply_of_notMem_zero {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d))
    {s : Set ℝ} (hs : MeasurableSet s) (h0 : (0 : ℝ) ∉ s) :
    projectedJumpMeasure ν g s = ν {y : EuclideanSpace ℝ (Fin d) | ⟪g, y⟫ ∈ s} := by
  rw [projectedJumpMeasure_def, Measure.restrict_apply hs,
    inter_eq_self_of_subset_left fun v hv ↦ ne_of_mem_of_not_mem hv h0,
    Measure.map_apply (by fun_prop) hs]
  rfl

/-- Change-of-variables formula
$\int_{\mathbb{R}^d} \varphi(\langle g, y \rangle)\,\nu(\mathrm{d}y) =
\int_{\mathbb{R}} \varphi(v)\,\nu_g(\mathrm{d}v)$ whenever $\varphi(0) = 0$. -/
theorem integral_comp_inner_eq_projectedJumpMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ0 : φ 0 = 0)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ φ ⟪g, y⟫) ν) :
    ∫ y, φ ⟪g, y⟫ ∂ν = ∫ v, φ v ∂(projectedJumpMeasure ν g) := by
  have hint_map : Integrable φ (ν.map (fun y ↦ ⟪g, y⟫)) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable (by fun_prop)).mpr hint
  rw [← integral_map (by fun_prop) hφ_meas.aestronglyMeasurable, projectedJumpMeasure_def]
  have hdecomp : (univ : Set ℝ) = {0} ∪ ({0}ᶜ : Set ℝ) :=
    (union_compl_self ({0} : Set ℝ)).symm
  have h0 : ∫ v in ({0} : Set ℝ), φ v ∂(ν.map fun y ↦ ⟪g, y⟫) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.singleton 0)] with v hv
    simpa [mem_singleton_iff.mp hv] using hφ0
  rw [← setIntegral_univ, hdecomp, setIntegral_union (disjoint_singleton_left.mpr
    (notMem_compl_iff.mpr rfl)) (MeasurableSet.singleton 0).compl
    hint_map.integrableOn hint_map.integrableOn, h0, zero_add]

/-- Every linear projection of a multivariate Lévy measure is a scalar Lévy measure. -/
theorem isLevyMeasure_projectedJumpMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ProbabilityTheory.IsLevyMeasure ν)
    (g : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsLevyMeasure (projectedJumpMeasure ν g) := by
  refine ProbabilityTheory.isLevyMeasure_iff.mpr ⟨projectedJumpMeasure_singleton_zero ν g, ?_⟩
  have hmap_lin :
      ∫⁻ v, ENNReal.ofReal (min (‖v‖ ^ 2) 1) ∂(projectedJumpMeasure ν g) =
        ∫⁻ y, ENNReal.ofReal (min (‖⟪g, y⟫‖ ^ 2) 1) ∂ν := by
    rw [projectedJumpMeasure_def]
    have hset : ∫⁻ v in ({0}ᶜ : Set ℝ), ENNReal.ofReal (min (‖v‖ ^ 2) 1)
          ∂(ν.map fun y ↦ ⟪g, y⟫) =
        ∫⁻ v, ENNReal.ofReal (min (‖v‖ ^ 2) 1) ∂(ν.map fun y ↦ ⟪g, y⟫) := by
      have h0 : ∫⁻ v in ({0} : Set ℝ), ENNReal.ofReal (min (‖v‖ ^ 2) 1)
          ∂(ν.map fun y ↦ ⟪g, y⟫) = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [ae_restrict_mem (MeasurableSet.singleton 0)] with v hv
        simp [mem_singleton_iff.mp hv]
      conv_rhs =>
        rw [← setLIntegral_univ, ← union_compl_self ({0} : Set ℝ),
          lintegral_union (MeasurableSet.singleton 0).compl
            (disjoint_singleton_left.mpr (notMem_compl_iff.mpr rfl)), h0, zero_add]
    rw [hset]
    exact lintegral_map (by fun_prop) (by fun_prop)
  rw [hmap_lin]
  have hbound : ∫⁻ y, ENNReal.ofReal (min (‖⟪g, y⟫‖ ^ 2) 1) ∂ν ≤
      ENNReal.ofReal (max (‖g‖ ^ 2) 1) * ∫⁻ y, ENNReal.ofReal (min 1 (‖y‖ ^ 2)) ∂ν := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinner : ‖⟪g, y⟫‖ ^ 2 ≤ ‖g‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      calc ⟪g, y⟫ ^ 2 = |⟪g, y⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖g‖ * ‖y‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm g y
        _ = ‖g‖ ^ 2 * ‖y‖ ^ 2 := by ring
    rcases le_total (‖y‖ ^ 2) 1 with hy1 | hy1
    · rw [min_eq_right hy1]
      exact (min_le_left _ _).trans (hinner.trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _)))
    · rw [min_eq_left hy1, mul_one]
      exact (min_le_right _ _).trans (le_max_right _ _)
  have hint_min : ∫⁻ y, ENNReal.ofReal (min 1 (‖y‖ ^ 2)) ∂ν < ∞ :=
    (lintegral_congr fun y ↦
      (Real.eNorm_eq_ofReal (le_min zero_le_one (sq_nonneg _))).symm).trans_lt
      hν.integrable_min_one_norm_sq.hasFiniteIntegral
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_min)

/-- Large-jump first-moment preservation on $(1, \infty)$ under linear projection (used in
Appendix proof `\eqref{cocococ}`). -/
theorem integrableOn_Ioi_one_projectedJumpMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (g : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) (projectedJumpMeasure ν g) := by
  by_cases hg : g = 0
  · subst hg; simp [IntegrableOn]
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hsub : Ioi (1 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun v (hv : 1 < v) ↦ by
    change v ≠ 0; linarith
  rw [IntegrableOn, projectedJumpMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left hsub]
  change IntegrableOn (fun v : ℝ ↦ v) (Ioi 1) (ν.map fun y ↦ ⟪g, y⟫)
  have heq : (((Ioi (1 : ℝ)).indicator (fun v : ℝ ↦ v)) ∘
        fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪g, y⟫) =
      ({y : EuclideanSpace ℝ (Fin d) | 1 < ⟪g, y⟫}).indicator fun y ↦ ⟪g, y⟫ := by
    ext y; simp [Set.indicator]
  have hm_int : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪g, y⟫ := by fun_prop
  have hm_ind : Measurable ((Ioi (1 : ℝ)).indicator (fun v : ℝ ↦ v)) :=
    Measurable.indicator measurable_id measurableSet_Ioi
  rw [← integrable_indicator_iff measurableSet_Ioi,
    integrable_map_measure hm_ind.aestronglyMeasurable hm_int.aemeasurable,
    heq, integrable_indicator_iff (measurableSet_lt measurable_const hm_int)]
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | 1 < ⟪g, y⟫}
  change IntegrableOn (fun y ↦ ⟪g, y⟫) A ν
  have hA_sub : A ⊆ {y | 1 / ‖g‖ ≤ ‖y‖} := fun y (hy : 1 < ⟪g, y⟫) ↦ by
    have h1 : 1 ≤ ‖g‖ * ‖y‖ := by linarith [real_inner_le_norm g y]
    exact (div_le_iff₀ hg_pos).mpr (by linarith)
  have hfin : IsFiniteMeasure (ν.restrict {y | 1 / ‖g‖ ≤ ‖y‖}) :=
    hν.isFiniteMeasure_restrict_norm_ge (div_pos zero_lt_one hg_pos)
  have hmid : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖)
      ({y | 1 / ‖g‖ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 1}) ν := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        ({y | 1 / ‖g‖ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 1}) ν := by
      refine IntegrableOn.mono_set ?_ inter_subset_left
      change Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (ν.restrict {y | 1 / ‖g‖ ≤ ‖y‖})
      exact integrable_const (1 : ℝ)
    exact hconst.mono' (by fun_prop) (ae_restrict_mem ((measurableSet_le measurable_const
      measurable_norm).inter (measurableSet_le measurable_norm measurable_const)) |>.mono
      fun y hy ↦ (norm_norm y).le.trans hy.2)
  have hunion : {y : EuclideanSpace ℝ (Fin d) | 1 / ‖g‖ ≤ ‖y‖} ⊆
      ({y | 1 / ‖g‖ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 1}) ∪ {y | 1 < ‖y‖} := fun y hy ↦ by
    rcases le_or_gt ‖y‖ 1 with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h
  have hnorm_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) A ν :=
    ((hmid.union hmom).mono_set hunion).mono_set hA_sub
  refine (hnorm_int.const_mul ‖g‖).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
    (continuous_const.inner continuous_id).measurable)] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hy)]
  exact real_inner_le_norm g y

/-- When `projectedJumpMeasure ν g (Iio 0) = 0`, `projectedJumpMeasure ν g` is a positive-jump
Lévy-martingale measure (`IsPosMartingaleJumpMeasure`). -/
theorem isPosMartingaleJumpMeasure_projectedJumpMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    {g : EuclideanSpace ℝ (Fin d)} (hpos : projectedJumpMeasure ν g (Iio 0) = 0) :
    IsPosMartingaleJumpMeasure (projectedJumpMeasure ν g) := by
  have hIic : projectedJumpMeasure ν g (Iic 0) = 0 := by
    rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} from Iio_union_right.symm,
      measure_union (disjoint_singleton_right.mpr (lt_irrefl 0)) (MeasurableSet.singleton 0),
      hpos, projectedJumpMeasure_singleton_zero, add_zero]
  refine isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mpr ⟨?_,
    integrableOn_Ioi_one_projectedJumpMeasure hν hmom g⟩
  have hlev := isLevyMeasure_projectedJumpMeasure hν g
  refine ProbabilityTheory.isSpectrallyPositiveLevyMeasure_iff_Ioi.mpr ⟨hIic, ?_⟩
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  refine (lintegral_congr fun v ↦ ?_).trans_lt hlev.integrable_min_one_norm_sq.hasFiniteIntegral
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, Real.eNorm_eq_ofReal (le_min zero_le_one (sq_nonneg v))]

/-- Projected Laplace exponent identity (`\eqref{Laplace ZG do uproszczenia}` and
`\eqref{Laplace ZG}`):
$J_Z(\gamma g) = \frac{1}{2} \gamma^2 \langle Q g, g \rangle +
\int_{\mathbb{R}} (e^{-\gamma v} - 1 + \gamma v)\,\nu_g(\mathrm{d}v)$. -/
theorem multivariateLevyLaplace_smul_eq_projectedJumpMeasure {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-γ * ⟪g, y⟫) - 1 + γ * ⟪g, y⟫) ν) :
    multivariateLevyLaplace Q ν (γ • g) =
      (1 / 2 : ℝ) * γ ^ 2 * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec g), g⟫ +
        ∫ v, (Real.exp (-γ * v) - 1 + γ * v) ∂(projectedJumpMeasure ν g) := by
  rw [multivariateLevyLaplace_def, multivariateJumpLaplace_def]
  congr 1
  · have hmv : (EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (γ • g).ofLp) =
        γ • (EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec g.ofLp) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hmv, real_inner_smul_left, real_inner_smul_right]
    ring
  · have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-⟪γ • g, y⟫) - 1 + ⟪γ • g, y⟫) =
        fun y ↦ Real.exp (-γ * ⟪g, y⟫) - 1 + γ * ⟪g, y⟫ := by
      ext y; rw [real_inner_smul_left]; ring_nf
    rw [hcongr]
    exact integral_comp_inner_eq_projectedJumpMeasure (φ := fun v ↦ Real.exp (-γ * v) - 1 + γ * v)
      (by fun_prop) (by simp) hint

/-- When `projectedJumpMeasure ν g (Iio 0) = 0` and $\gamma \ge 0$, the projected Laplace exponent
equals $\frac{1}{2}\gamma^2 \langle Q g, g \rangle + J_{\nu_g}(\gamma)$. -/
theorem multivariateLevyLaplace_smul_eq_jumpLaplaceExponent {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    {g : EuclideanSpace ℝ (Fin d)} (hpos : projectedJumpMeasure ν g (Iio 0) = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    multivariateLevyLaplace Q ν (γ • g) =
      (1 / 2 : ℝ) * γ ^ 2 * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec g), g⟫ +
        jumpLaplaceExponent (projectedJumpMeasure ν g) γ := by
  have hpm := isPosMartingaleJumpMeasure_projectedJumpMeasure hν hmom hpos
  have hint_pos := integrableOn_jumpLaplaceKernel hpm hγ
  have hnull : (projectedJumpMeasure ν g).restrict (Iic 0) = 0 :=
    Measure.restrict_eq_zero.mpr hpm.1
  have hint_all : Integrable (fun v : ℝ ↦ Real.exp (-γ * v) - 1 + γ * v)
      (projectedJumpMeasure ν g) := by
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
    exact (by simp [IntegrableOn, hnull] :
      IntegrableOn _ (Iic 0) (projectedJumpMeasure ν g)).union hint_pos
  have hint_ν : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-γ * ⟪g, y⟫) - 1 + γ * ⟪g, y⟫) ν := by
    have hmap : Integrable (fun v : ℝ ↦ Real.exp (-γ * v) - 1 + γ * v)
        (ν.map fun y ↦ ⟪g, y⟫) := by
      let φ : ℝ → ℝ := fun v ↦ Real.exp (-γ * v) - 1 + γ * v
      have hφ_ind : ({0}ᶜ : Set ℝ).indicator φ = φ := by
        ext v
        by_cases hv : v = 0
        · subst hv; simp [φ]
        · simp [hv, φ]
      have hint_comp : IntegrableOn φ ({0}ᶜ) (ν.map fun y ↦ ⟪g, y⟫) := by
        rwa [IntegrableOn, ← projectedJumpMeasure_def]
      change Integrable φ (ν.map fun y ↦ ⟪g, y⟫)
      rw [← hφ_ind, integrable_indicator_iff (MeasurableSet.singleton 0).compl]
      exact hint_comp
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hmap
  rw [multivariateLevyLaplace_smul_eq_projectedJumpMeasure Q hint_ν, jumpLaplaceExponent_def]
  congr 1
  rw [← setIntegral_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm,
    setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2) measurableSet_Ioi
      hint_all.integrableOn hint_pos]
  simp [hnull]

/-! ### 4. Autonomous Short-Rate SDEs, Generating Pairs, and Canonical $\mathbb{A}_g$ Bridge -/

/-- Integro-differential generator of the autonomous Lévy-martingale SDE
$\mathrm{d}R(t) = F(R(t-))\,\mathrm{d}t + \langle G(R(t-)), \mathrm{d}Z(t) \rangle$
(Appendix 5.1, lines `1699–1704`), clamping negative inputs to $0$ in $F$ and $G$ so only values of
$F, G$ on $[0, \infty)$ are referenced. -/
def sdeGenerator {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  let x := max z 0
  F x * deriv f z +
    ((1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫) *
      deriv (deriv f) z +
    ∫ y, (f (z + ⟪G x, y⟫) - f z - deriv f z * ⟪G x, y⟫) ∂ν

theorem sdeGenerator_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (z : ℝ) :
    sdeGenerator Q ν F G f z =
      F (max z 0) * deriv f z +
        ((1 / 2 : ℝ) *
          ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G (max z 0))), G (max z 0)⟫) *
          deriv (deriv f) z +
        ∫ y, (f (z + ⟪G (max z 0), y⟫) - f z - deriv f z * ⟪G (max z 0), y⟫) ∂ν := by
  rfl

@[simp, grind =]
theorem sdeGenerator_of_nonneg {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    sdeGenerator Q ν F G f z =
      F z * deriv f z +
        ((1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G z)), G z⟫) *
          deriv (deriv f) z +
        ∫ y, (f (z + ⟪G z, y⟫) - f z - deriv f z * ⟪G z, y⟫) ∂ν := by
  rw [sdeGenerator_def, max_eq_left hz]

/-- Weak Markov solution family of the autonomous Lévy-martingale SDE
$\mathrm{d}R(t) = F(R(t-))\,\mathrm{d}t + \langle G(R(t-)), \mathrm{d}Z(t) \rangle$ on
$[0, \infty)$: a stochastically continuous, Feller nonnegative càdlàg Markov family solving the
Stroock–Varadhan martingale problem on `atsCompactC2` for `sdeGenerator Q ν F G` under each $P_x$
($x \ge 0$). -/
structure IsAutonomousLevyMartingaleSDESolution {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Nonnegative càdlàg Markov family structure. -/
  markov : ProbabilityTheory.IsNonnegCadlagMarkovFamily ℱ P R
  /-- Stochastic continuity at $t = 0^+$. -/
  stochCont : ProbabilityTheory.IsStochasticallyContinuousNonnegMarkov P R
  /-- Half-line Feller regularity. -/
  feller : ProbabilityTheory.IsFellerNonnegMarkov P R
  /-- Stroock–Varadhan martingale-problem realization on `atsCompactC2` under each $P_x$. -/
  martingaleProblem_compactC2 : ∀ ⦃x : ℝ⦄, 0 ≤ x →
    ProbabilityTheory.IsMartingaleProblemSolution
      (sdeGenerator Q ν F G) ProbabilityTheory.atsCompactC2 ℱ R (P x)

/-- Equation `(1.3)` / `(2.1)` **generates an affine short-rate model** (`\label{prop wstepny}`) if
it admits a nonnegative Markov solution family $((\mathcal{F}_t), P, R)$ and $C^1$ bond
exponents $A, B : [0, \infty) \to \mathbb{R}$ with $A(0) = B(0) = 0$ such that the discounted bond
prices `discountedBondProcess R A B T` are $(\mathcal{F}_t)$-martingales under every $P_x$
($x, T \ge 0$). -/
def GeneratesAffineShortRateSDE.{u} {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ),
    IsAutonomousLevyMartingaleSDESolution Q ν F G ℱ P R ∧
    ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
    A 0 = 0 ∧ B 0 = 0 ∧
    ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (ProbabilityTheory.discountedBondProcess R A B T) ℱ (P x)

theorem generatesAffineShortRateSDE_def.{u} {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d)) :
    GeneratesAffineShortRateSDE.{u} Q ν F G =
      ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
          (P : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ),
        IsAutonomousLevyMartingaleSDESolution Q ν F G ℱ P R ∧
        ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
        A 0 = 0 ∧ B 0 = 0 ∧
        ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
          Martingale (ProbabilityTheory.discountedBondProcess R A B T) ℱ (P x) := by
  rfl

/-- Local-martingale-to-martingale upgrade for discounted zero-coupon bonds
(`\eqref{affine model}`): whenever $A$ is continuous on $[0, \infty)$ with $A(0) = 0$ and $B \ge 0$
on $[0, \infty)$ with $B(0) = 0$, any local martingale `discountedBondProcess R A B T` of a
nonnegative càdlàg Markov short-rate family is bounded on $[0, T]$ and hence a true
`Martingale`. -/
theorem martingale_discountedBondProcess_of_locally_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : ProbabilityTheory.IsNonnegCadlagMarkovFamily ℱ P R)
    {A B : ℝ → ℝ} (hA : ContinuousOn A (Ici 0)) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hB_nn : ∀ ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ B v) {x : ℝ} (hx : 0 ≤ x) (T : ℝ≥0)
    (hloc : ProbabilityTheory.Locally (fun M ↦ Martingale M ℱ (P x)) ℱ
      (ProbabilityTheory.discountedBondProcess R A B T) (P x)) :
    Martingale (ProbabilityTheory.discountedBondProcess R A B T) ℱ (P x) := by
  have instProb : IsProbabilityMeasure (P x) := hM.isProbabilityMeasure hx
  have hadp := ProbabilityTheory.stronglyAdapted_discountedBondProcess
    hM.stronglyAdapted hM.isCadlag A B T
  obtain ⟨C_A, hCA⟩ := isCompact_Icc (a := (0 : ℝ)) (b := (T : ℝ)) |>.exists_bound_of_continuousOn
    (hA.mono Icc_subset_Ici_self)
  refine hadp.martingale_of_locally_martingale_of_bounded hloc fun t ↦
    ⟨Real.exp |C_A|, ?_⟩
  filter_upwards [hM.ae_nonneg hx] with ω hω s _
  by_cases hs : s ≤ T
  · have hmem : (T : ℝ) - (s : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) :=
      ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs), sub_le_self _ s.coe_nonneg⟩
    have hI : 0 ≤ ∫ r in (0 : ℝ)..(s : ℝ), R r.toNNReal ω :=
      intervalIntegral.integral_nonneg s.coe_nonneg fun r _ ↦ hω r.toNNReal
    have hBR : 0 ≤ B ((T : ℝ) - (s : ℝ)) * R s ω := mul_nonneg (hB_nn hmem.1) (hω s)
    have hA_bd : -|C_A| ≤ A ((T : ℝ) - (s : ℝ)) := by
      have h1 : |A ((T : ℝ) - (s : ℝ))| ≤ C_A := by simpa [Real.norm_eq_abs] using hCA _ hmem
      have h2 : C_A ≤ |C_A| := le_abs_self C_A
      linarith [neg_abs_le (A ((T : ℝ) - (s : ℝ)))]
    rw [ProbabilityTheory.discountedBondProcess_of_le R A B hs,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hgt : T < s := not_le.mp hs
    have hI : 0 ≤ ∫ r in (0 : ℝ)..(T : ℝ), R r.toNNReal ω :=
      intervalIntegral.integral_nonneg T.coe_nonneg fun r _ ↦ hω r.toNNReal
    rw [ProbabilityTheory.discountedBondProcess_of_gt R A B hgt, hA0, hB0, zero_mul, sub_zero,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [abs_nonneg C_A])

/-- A **generating pair** $(G, (Q, \nu))$ (Section 2.2.1, page 8): continuous diffusion profile
$G : [0, \infty) \to \mathbb{R}^d$ and Lévy-martingale characteristics $(Q, \nu)$ satisfying
conditions `(2.13)–(2.16)` of Proposition 2.1(A). -/
structure IsGeneratingPair {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (G : ℝ → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Positive semidefiniteness of `Q`. -/
  posSemidef_Q : Q.PosSemidef
  /-- `ν` is a Lévy measure on $\mathbb{R}^d$. -/
  isLevyMeasure_ν : ProbabilityTheory.IsLevyMeasure ν
  /-- Finite large-jump first moment of `ν`. -/
  integrableOn_largeJumps :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν
  /-- Continuity of $G$ on $[0, \infty)$. -/
  continuousOn_G : ContinuousOn G (Ici 0)
  /-- `(2.13)` Positive projected jumps: $\nu_{G(x)}((-\infty, 0)) = 0$ for all $x \ge 0$. -/
  no_neg_jumps : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0
  /-- `(2.14)` Finite-variation boundary jumps:
  $\int_{(0, \infty)} v\,\nu_{G(0)}(\mathrm{d}v) < \infty$. -/
  integrableOn_boundary_jumps :
    IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0))
  /-- `(2.15)`–`(2.16)` State-linear projected diffusion and jump intensity with
  `IsPosMartingaleJumpMeasure μ`. -/
  exists_linear_triplet :
    ∃ (c : ℝ) (μ : Measure ℝ), 0 ≤ c ∧ IsPosMartingaleJumpMeasure μ ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x →
        (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ = c * x) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x →
        (projectedJumpMeasure ν (G x)).restrict (Ioi 0) =
          (projectedJumpMeasure ν (G 0)).restrict (Ioi 0) + ENNReal.ofReal x • μ)

/-- Full structural conditions (a)–(d) of Proposition 2.1(A) on $(Q, \nu, F, G)$ with the sharp
nonnegative-process boundary drift inequality
$b \ge \int_{(0, \infty)} v\,\nu_{G(0)}(\mathrm{d}v)$. -/
structure HasCBILevySDECoefficients {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (F : ℝ → ℝ) (G : ℝ → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- `(a)`–`(c)`: $(G, (Q, \nu))$ is a generating pair. -/
  generatingPair : IsGeneratingPair Q ν G
  /-- Continuity of $F$ on $[0, \infty)$. -/
  continuousOn_F : ContinuousOn F (Ici 0)
  /-- `(d)` Affine drift $F(x) = a x + b$ on $[0, \infty)$ with sharp boundary drift compensation
  $b \ge \int_{(0, \infty)} v\,\nu_{G(0)}(\mathrm{d}v)$. -/
  exists_affine_drift :
    ∃ a b : ℝ, (∀ ⦃x : ℝ⦄, 0 ≤ x → F x = a * x + b) ∧
      (∫ v in Ioi 0, v ∂(projectedJumpMeasure ν (G 0))) ≤ b

/-- Subordinator Lévy-measure property of the restricted boundary jump measure
$\nu_{G(0)}|_{(0, \infty)}$ for any `IsGeneratingPair`. -/
theorem IsGeneratingPair.isSubordinator_boundary {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hG : IsGeneratingPair Q ν G) :
    ProbabilityTheory.IsSubordinatorLevyMeasure
      ((projectedJumpMeasure ν (G 0)).restrict (Ioi 0)) := by
  refine ProbabilityTheory.isSubordinatorLevyMeasure_iff_Ioi.mpr ⟨?_, ?_⟩
  · rw [Measure.restrict_apply measurableSet_Iic]
    have hempty : Iic (0 : ℝ) ∩ Ioi 0 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hz ↦ not_lt_of_ge hz.1 hz.2
    rw [hempty, measure_empty]
  · rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
    refine (lintegral_mono_ae ?_).trans_lt hG.integrableOn_boundary_jumps.hasFiniteIntegral
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.eNorm_eq_ofReal hv.le]
    exact ENNReal.ofReal_le_ofReal (min_le_right 1 v)

/-- Canonical `ProbabilityTheory.CBIParams` associated with `P : AgParams`
(`\eqref{podklasy dla rownann}`, `\eqref{wzor na F}`, `\eqref{wzor na R}`). -/
def AgParams.toCBIParams (P : AgParams) : ProbabilityTheory.CBIParams where
  diffCoeff := P.diffCoeff
  diffCoeff_nonneg := P.diffCoeff_nonneg
  linDrift := P.a - ∫ y in Ioi 1, (y - 1) ∂P.jumpMeasure
  immDrift := P.b
  immDrift_nonneg := P.hb
  immMeasure := 0
  branchMeasure := P.jumpMeasure
  isSubordinator_imm := by simp
  isSpectrallyPositive_branch :=
    (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp
      P.isPosMartingaleJumpMeasure_jumpMeasure).1

theorem AgParams.toCBIParams_diffCoeff (P : AgParams) :
    P.toCBIParams.diffCoeff = P.diffCoeff := by
  rfl

theorem AgParams.toCBIParams_immDrift (P : AgParams) :
    P.toCBIParams.immDrift = P.b := by
  rfl

theorem AgParams.toCBIParams_immMeasure (P : AgParams) :
    P.toCBIParams.immMeasure = 0 := by
  rfl

theorem AgParams.toCBIParams_branchMeasure (P : AgParams) :
    P.toCBIParams.branchMeasure = P.jumpMeasure := by
  rfl

/-- Integrability of $y \mapsto y$ on $(1, \infty)$ with respect to `P.jumpMeasure`. -/
theorem AgParams.integrableOn_Ioi_one_jumpMeasure (P : AgParams) :
    IntegrableOn (fun y : ℝ ↦ y) (Ioi 1) P.jumpMeasure :=
  (isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mp
    P.isPosMartingaleJumpMeasure_jumpMeasure).2

/-- Agreement of `P.toCBIParams.branchingMechanism` with `P.branchingMech` on $[0, \infty)$. -/
theorem AgParams.branchingMechanism_toCBIParams (P : AgParams) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.toCBIParams.branchingMechanism lam = P.branchingMech lam := by
  have hmom := P.integrableOn_Ioi_one_jumpMeasure
  rw [ProbabilityTheory.CBIParams.branchingMechanism_eq_linearComp P.toCBIParams hmom hlam,
    P.branchingMech_eq_jumpLaplace hlam, jumpLaplaceExponent_def]
  change -P.diffCoeff * lam ^ 2 +
      (P.a - (∫ y in Ioi 1, (y - 1) ∂P.jumpMeasure) + ∫ y in Ioi 1, (y - 1) ∂P.jumpMeasure) *
        lam -
      ∫ y in Ioi 0, (Real.exp (-lam * y) - 1 + lam * y) ∂P.jumpMeasure =
    P.a * lam - P.diffCoeff * lam ^ 2 -
      ∫ v in Ioi 0, (Real.exp (-lam * v) - 1 + lam * v) ∂P.jumpMeasure
  ring

/-- Agreement of `P.toCBIParams.immigrationMechanism` with `P.immigrationMech` everywhere. -/
@[simp, grind =]
theorem AgParams.immigrationMechanism_toCBIParams (P : AgParams) (lam : ℝ) :
    P.toCBIParams.immigrationMechanism lam = P.immigrationMech lam := by
  rw [ProbabilityTheory.CBIParams.immigrationMechanism_def, P.toCBIParams_immDrift,
    P.toCBIParams_immMeasure, P.immigrationMech_def]
  simp

/-- Kawazu–Watanabe conservativeness of `P.toCBIParams` for every `P : AgParams`. -/
theorem AgParams.isConservative_toCBIParams (P : AgParams) :
    P.toCBIParams.IsConservative :=
  ProbabilityTheory.CBIParams.isConservative_of_integrableOn_Ioi_one P.toCBIParams
    P.integrableOn_Ioi_one_jumpMeasure

/-- A filtered Markov short-rate family $((\mathcal{F}_t), \mathrm{Prob}, R)$ belongs to the
canonical short-rate class $\mathbb{A}_g(P)$ (`\eqref{podklasy dla rownann}`) if it is a
conservative CBI family with parameter tuple `P.toCBIParams`. -/
def IsAgProcess (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Prob : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) : Prop :=
  ProbabilityTheory.IsConservativeCBIFamily P.toCBIParams ℱ Prob R

theorem isAgProcess_def (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Prob : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) :
    IsAgProcess P ℱ Prob R =
      ProbabilityTheory.IsConservativeCBIFamily P.toCBIParams ℱ Prob R := by
  rfl

@[simp, grind =]
theorem isAgProcess_iff {P : AgParams} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ} :
    IsAgProcess P ℱ Prob R ↔
      ProbabilityTheory.IsConservativeCBIFamily P.toCBIParams ℱ Prob R := Iff.rfl

/-- Realization of every canonical class $\mathbb{A}_g(P)$ (`P : AgParams`) by a stochastically
continuous, Feller short-rate family generating an affine bond market with true martingale
discounted bonds. -/
theorem exists_isAgProcess.{u} (P : AgParams) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (Prob : ℝ → Measure Ω) (R : ℝ≥0 → Ω → ℝ) (A B : ℝ → ℝ),
      IsAgProcess P ℱ Prob R ∧
      ProbabilityTheory.IsStochasticallyContinuousNonnegMarkov Prob R ∧
      ProbabilityTheory.IsFellerNonnegMarkov Prob R ∧
      ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
      A 0 = 0 ∧ B 0 = 0 ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (ProbabilityTheory.discountedBondProcess R A B T) ℱ (Prob x) :=
  ProbabilityTheory.exists_martingale_discountedBondProcess_of_cbiParams.{u}
    P.isConservative_toCBIParams

end Papers.arxiv_2402_07503
