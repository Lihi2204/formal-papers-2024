module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.TravelingWave
public import Papers.arxiv_2412_06505.Preliminaries

import Papers.arxiv_2412_06505.TravellingWaveSupersol

/-!
# Existence of Travelling Waves (Theorem `\ref{lin1}` and Section 2)

Formalizes Theorem `\ref{lin1}` (existence of travelling waves with a strictly positive minimal
speed $c^* > 0$ for sub-exponentially bounded kernels with $\beta \ge 1 / (\alpha + 1)$) and the
Section 2 wave-speed positivity lemma (`main-arxiv.tex`, lines 278–285 and 478–480) of Emeric
Bouin, Jérôme Coville, and Xi Zhang, *Acceleration or finite speed propagation in
integro-differential equations with logarithmic Allee effect* (`arXiv:2412.06505v1`), together with
a concrete non-vacuity witness on the canonical logarithmic Allee reaction and canonical
sub-exponential singular kernel.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505»`:

- `exists_pos_lower_bound_travellingWave_speed`, `travellingWave_speed_pos`: Section 2 lemma
  (`main-arxiv.tex`, lines 478–480) establishing a uniform strictly positive lower bound on the
  speed of every $(1 \to 0)$ travelling wave solution.
- `theorem_travelling_wave_existence`: Theorem `\ref{lin1}` (`main-arxiv.tex`, lines 278–285),
  combining the super-solution construction of Lemma `\ref{utr}` (`TravellingWaveSupersol.lean`)
  with `NonlocalPropagation.exists_monostable_travelingWave_of_supersol` to obtain a minimal speed
  $c^* > 0$ such that travelling waves exist for all $c \ge c^*$ and do not exist for any
  $c < c^*$.
- `exists_travelling_wave_witness`: joint non-vacuity instantiation on `canonicalSubexpKernel β`
  and `canonicalLogAllee α r` for any $\alpha > 0$, $r > 0$, and $\beta \ge 1 / (\alpha + 1)$.

## Source correspondence

- `main-arxiv.tex`:
  - Section 2 positivity lemma (lines 478–480):
    `exists_pos_lower_bound_travellingWave_speed`, `travellingWave_speed_pos`.
  - Theorem `\ref{lin1}` (lines 278–285) and Section 2 proof (lines 475–481):
    `theorem_travelling_wave_existence`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set
open scoped Topology

namespace Papers.arxiv_2412_06505

private lemma isSymmetricLevyKernel_of_decayKernelHyp {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) : IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

private lemma isNontrivialSymmetricLevyKernel_of_decayKernelHyp {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (hJ_nt : 0 < ∫ y, min (y ^ 2) 1 * J y) :
    IsNontrivialSymmetricLevyKernel J :=
  isNontrivialSymmetricLevyKernel_iff.mpr ⟨isSymmetricLevyKernel_of_decayKernelHyp hK, hJ_nt⟩

/-! ### Section 2 Positivity Lemma (`main-arxiv.tex`, lines 478–480) -/

/-- Section 2 wave-speed positivity lemma (`main-arxiv.tex`, lines 478–480): under Hypothesis
`\ref{ker}` (for any nontrivial dispersal kernel) and Hypothesis `\ref{fu}`, there exists a uniform
strictly positive constant $c_0 > 0$ such that every $(1 \to 0)$ travelling wave $(c, \varphi)$ has
speed $c \ge c_0$ (and hence $c > 0$). -/
theorem exists_pos_lower_bound_travellingWave_speed {J Z f : ℝ → ℝ} {J₀ J₁ R₀ α r K ξ₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hJ_nt : 0 < ∫ y, min (y ^ 2) 1 * J y)
    (hf : IsLogAlleeReaction f α r K ξ₀) :
    ∃ c₀ > 0, ∀ (c : ℝ) (φ : ℝ → ℝ), IsNonlocalTravelingWave J f c φ → c₀ ≤ c := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  obtain ⟨c₀, hc₀, hbd⟩ := exists_pos_lower_bound_travelingWave_speed
    (isNontrivialSymmetricLevyKernel_of_decayKernelHyp hK hJ_nt)
    hLf hf.2.2.1.1 hf.2.2.1.2.1 hf.2.2.2.1
  refine ⟨c₀, hc₀, fun c φ htw ↦ ?_⟩
  obtain ⟨hmem, hbot, htop, hsol⟩ := isNonlocalTravelingWave_iff.mp htw
  exact hbd c φ hmem hbot htop hsol

/-- Pointwise form of the Section 2 positivity lemma: every $(1 \to 0)$ travelling wave
$(c, \varphi)$ has strictly positive speed $c > 0$. -/
theorem travellingWave_speed_pos {J Z f φ : ℝ → ℝ} {J₀ J₁ R₀ α r K ξ₀ c : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hJ_nt : 0 < ∫ y, min (y ^ 2) 1 * J y)
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (htw : IsNonlocalTravelingWave J f c φ) :
    0 < c := by
  obtain ⟨c₀, hc₀, hbd⟩ := exists_pos_lower_bound_travellingWave_speed hK hJ_nt hf
  exact lt_of_lt_of_le hc₀ (hbd c φ htw)

/-! ### Theorem `\ref{lin1}`: Existence of Travelling Waves for `β ≥ 1 / (α + 1)` -/

/-- Theorem `\ref{lin1}` (`main-arxiv.tex`, lines 278–285): let $\alpha > 0$ and
$\beta \ge 1 / (\alpha + 1)$, suppose the nontrivial dispersal kernel $J$ satisfies Hypothesis
`\ref{ker}` with sub-exponentially bounded tail $\mathcal{Z}(z) \le e^{-z^\beta}$ for $z \ge 1$,
and suppose $f$ satisfies Hypothesis `\ref{fu}`. Then there exists a minimal speed $c^* > 0$ such
that for every $c \ge c^*$ there exists an antitone $(1 \to 0)$ travelling wave $(c, \varphi)$,
whereas for every $c < c^*$ no $(1 \to 0)$ travelling wave exists. -/
theorem theorem_travelling_wave_existence {J Z f : ℝ → ℝ} {J₀ J₁ R₀ α β r K ξ₀ : ℝ}
    (hα : 0 < α) (hβ_lo : 1 / (α + 1) ≤ β)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hJ_nt : 0 < ∫ y, min (y ^ 2) 1 * J y)
    (hZ : ∀ z ≥ 1, Z z ≤ Real.exp (-z ^ β))
    (hf : IsLogAlleeReaction f α r K ξ₀) :
    ∃ cStar > 0,
      (∀ c ≥ cStar, ∃ φ : ℝ → ℝ, Antitone φ ∧ IsNonlocalTravelingWave J f c φ) ∧
      (∀ c < cStar, ¬∃ φ : ℝ → ℝ, IsNonlocalTravelingWave J f c φ) := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  obtain ⟨β', _, p, _, L, _, c₀, _, hanti, hcd, hmem, _, hbot, htop, hpde⟩ :=
    TravellingWave.exists_twSuperW_supersol_of_ge hα hβ_lo hK hZ hf
  have hJ := isSymmetricLevyKernel_of_decayKernelHyp hK
  have hJ_nt' := isNontrivialSymmetricLevyKernel_of_decayKernelHyp hK hJ_nt
  have hw_mem : ∀ x, TravellingWave.twSuperW β' p L x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨(hmem x).1.le, (hmem x).2.le⟩
  have hw_pde0 : ∀ x,
      nonlocalPVOp J (TravellingWave.twSuperW β' p L) x +
        c₀ * deriv (TravellingWave.twSuperW β' p L) x +
        f (TravellingWave.twSuperW β' p L x) ≤ 0 := fun x ↦ by
    simpa using hpde 0 ⟨le_rfl, zero_le_one⟩ x
  obtain ⟨cStar, hcStar_pos, _, hex, hno⟩ :=
    exists_monostable_travelingWave_of_supersol hJ_nt' hLf
      hf.2.2.1.1 hf.2.2.1.2.1 hf.2.2.2.1
      hcd.continuous hanti.antitone hw_mem hbot htop
      (fun T hT ↦ isNonlocalViscositySupersol_travelingWave_of_classical
        hJ hcd hw_mem hw_pde0 hT)
  exact ⟨cStar, hcStar_pos, hex, hno⟩

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Theorem `\ref{lin1}`: for every $\alpha > 0$, $r > 0$, and
$\beta \ge 1 / (\alpha + 1)$, the canonical sub-exponential singular kernel and canonical
logarithmic Allee reaction satisfy all hypotheses of `theorem_travelling_wave_existence`. -/
theorem exists_travelling_wave_witness {α β r : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hβ_lo : 1 / (α + 1) ≤ β) :
    ∃ cStar > 0,
      (∀ c ≥ cStar, ∃ φ : ℝ → ℝ,
        Antitone φ ∧
          IsNonlocalTravelingWave (canonicalSubexpKernel β) (canonicalLogAllee α r) c φ) ∧
      (∀ c < cStar,
        ¬∃ φ : ℝ → ℝ,
          IsNonlocalTravelingWave (canonicalSubexpKernel β) (canonicalLogAllee α r) c φ) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_lo
  have hK := isDecayKernelHyp_canonicalSubexpKernel hβ_pos
  have hJ_nt : 0 < ∫ y, min (y ^ 2) 1 * canonicalSubexpKernel β y :=
    hK.pos_integral_min_sq_one_of_pos_Z fun z _ ↦ Real.exp_pos _
  exact theorem_travelling_wave_existence hα hβ_lo hK hJ_nt (fun _ _ ↦ le_rfl)
    (isLogAlleeReaction_canonicalLogAllee hα hr)

end Papers.arxiv_2412_06505

end
