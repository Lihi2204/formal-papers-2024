module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.CompoundProcessPaths
public import Papers.arxiv_2404_00294.CountingProcessPaths

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2404_00294.PoissonDivergences
import Papers.arxiv_2404_00294.TsallisDisintegration

/-!
# Information Divergences of Poisson Processes, Marked Poisson PPs, and Compound Poisson Processes

This module formalizes the main divergence theorems, disintegrated kernel formulas, location
projection property, order-zero erratum disproof, and infinite-intensity intended-domain witness
for Sections 6.1, 6.3, and 6.4 of Lasse Leskelä, *Information divergences and likelihood ratios of
Poisson processes and point patterns*
(`MemoWithLeftovers-v2.01-clean.tex`, `arXiv:2404.00294v2`).

## Main declarations

- **Section 6.1 — Poisson processes on $\mathbb{R}_+$**:
  - `klDiv_poissonProcessLaw`,
    `renyiDiv_poissonProcessLaw`,
    `renyiDiv_zero_poissonProcessLaw_of_tsallisDiv_lt_top`,
    `ehellingerSq_poissonProcessLaw`,
    `ehellingerDist_poissonProcessLaw`: Kullback–Leibler, Rényi, and Hellinger
    divergences of half-line Poisson counting process laws `poissonProcessLaw la` and
    `poissonProcessLaw μ` for locally finite intensity measures $\lambda, \mu$ on $\mathbb{R}_+$.
  - `klDiv_poissonProcessLaw_of_densities`,
    `renyiDiv_poissonProcessLaw_of_densities`,
    `ehellingerDist_poissonProcessLaw_of_densities`: explicit half-line Lebesgue
    integral formulas for inhomogeneous Poisson processes with locally integrable intensity
    functions $f, g \colon \mathbb{R}_+ \to \mathbb{R}_+$.
  - `exists_locallyIntegrable_renyiDiv_zero_poissonProcessLaw_eq_top`: concrete
    disproof showing that even for positive constant (hence locally integrable) intensity functions
    $f = 1$ and $g = 2$ on $\mathbb{R}_+$, $D_0(\mathrm{Law}(X) \Vert \mathrm{Law}(Y)) = \infty$
    while $T_0(\lambda \Vert \mu) = 0$ and the displayed integral formula at $\alpha = 0$ vanishes.
- **Section 6.3 — Marked Poisson point patterns**:
  - `IsPointPattern.map`, `pointPatternFst`,
    `pointPatternFst_def`, `coe_pointPatternFst`,
    `pointPatternFst_apply_of_measurableSet`,
    `measurable_pointPatternFst`,
    `map_pointPatternFst_poissonPPLaw`: pushforward closure of point patterns,
    the measurable location projection $\xi \mapsto (A \mapsto \xi(A \times S_2))$ from
    $N(S_1 \times S_2)$ to $N(S_1)$, and preservation of the base Poisson point pattern law
    $P_{\lambda \otimes K} \mapsto P_\lambda$.
  - `renyiDiv_markedPoissonPPLaw`,
    `klDiv_markedPoissonPPLaw`,
    `klDiv_markedPoissonPPLaw_of_densities`,
    `klDiv_markedPoissonPPLaw_compProd`,
    `renyiDiv_markedPoissonPPLaw_of_densities`,
    `renyiDiv_markedPoissonPPLaw_compProd`: Rényi and Kullback–Leibler
    divergences of marked Poisson point patterns $P_{\lambda \otimes K}$ and $P_{\mu \otimes L}$
    and their disintegrated decompositions under joint kernel densities or countably generated mark
    spaces.
- **Section 6.4 — Compound Poisson processes on $\mathbb{R}_+ \to \mathbb{R}^d$**:
  - `renyiDiv_compoundPoissonLaw`,
    `klDiv_compoundPoissonLaw`,
    `ehellingerSq_compoundPoissonLaw`,
    `ehellingerDist_compoundPoissonLaw`: Rényi, Kullback–Leibler, and Hellinger
    formulas for compound Poisson processes with diffuse locally finite event intensities and
    zero-free jump Markov kernels.
  - `renyiDiv_compoundPoissonLaw_disintegrated`,
    `klDiv_compoundPoissonLaw_disintegrated`: disintegrated compound Poisson
    divergence formulas separating the jump-instant divergence from the jump-size Tsallis
    information gain without auxiliary dominating-kernel hypotheses.
  - `exists_compoundPoissonLaw_disintegrated_real`: non-vacuity witness on
    $\mathbb{R}_+ \times \mathbb{R}^1$ with infinite-mass inhomogeneous intensities and distinct
    zero-free Markov kernels achieving finite, strictly positive jump-instant and jump-size
    information divergences simultaneously.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex`:
  - Section 6.1 (`\label{sec:PoissonProcesses}`, `\label{the:PoissonProcessRenyi}`,
    `lines 1358–1400`):
    `klDiv_poissonProcessLaw`,
    `renyiDiv_poissonProcessLaw`,
    `renyiDiv_zero_poissonProcessLaw_of_tsallisDiv_lt_top`,
    `ehellingerSq_poissonProcessLaw`,
    `ehellingerDist_poissonProcessLaw`,
    `klDiv_poissonProcessLaw_of_densities`,
    `renyiDiv_poissonProcessLaw_of_densities`,
    `ehellingerDist_poissonProcessLaw_of_densities`.
  - Section 6.3 (`\label{sec:MarkedPPP}`, `\label{the:MarkedPPPRenyi}`, `lines 1445–1490`):
    `pointPatternFst`,
    `map_pointPatternFst_poissonPPLaw`,
    `renyiDiv_markedPoissonPPLaw`,
    `klDiv_markedPoissonPPLaw`,
    `klDiv_markedPoissonPPLaw_of_densities`,
    `klDiv_markedPoissonPPLaw_compProd`,
    `renyiDiv_markedPoissonPPLaw_of_densities`,
    `renyiDiv_markedPoissonPPLaw_compProd`.
  - Section 6.4 (`\label{sec:CompoundPoissonProcesses}`, `\label{the:CompoundPoissonRenyi}`,
    `lines 1542–1635`):
    `renyiDiv_compoundPoissonLaw`,
    `klDiv_compoundPoissonLaw`,
    `ehellingerSq_compoundPoissonLaw`,
    `ehellingerDist_compoundPoissonLaw`,
    `renyiDiv_compoundPoissonLaw_disintegrated`,
    `klDiv_compoundPoissonLaw_disintegrated`,
    `exists_compoundPoissonLaw_disintegrated_real`.

## Formalization notes

- **Section 6.1, Theorem 6.1 (`\label{the:PoissonProcessRenyi}`, lines 1358–1384)**:
  1. *Local integrability of intensity functions (`lines 1358–1384`)*: as documented and refuted in
     `Papers.«arxiv-2404.00294».CountingProcessPaths`
     (`exists_nonLocallyIntegrable_poissonProcessLaw_eq_and_tsallisDiv_pos`),
     local integrability $\int_0^t f(s) \, ds < \infty$ and $\int_0^t g(s) \, ds < \infty$ for all
     $t \in \mathbb{R}_+$ (equivalently local finiteness of $\lambda(dt) = f(t) \, dt$ and
     $\mu(dt) = g(t) \, dt$) is required to prevent immediate explosion on $(0, t]$.
  2. *Missing positivity $\alpha > 0$ at `line 1368`*: `line 1368` states the Rényi integral
     formula for "order $\alpha \ne 1$" without requiring $\alpha > 0$ (unlike Theorem 5.1 at
     `line 942`, Theorem 6.2 at `line 1479`, and Theorem 6.3 at `line 1549`). Even for positive
     constant locally integrable intensities $f(t) = 1$ and $g(t) = 2$ on $\mathbb{R}_+$, the
     infinite-horizon Poisson process laws are mutually singular because
     $H(\lambda, \mu) = \infty$, so $D_0(\mathrm{Law}(X) \Vert \mathrm{Law}(Y)) = \infty$ under
     both `poissonProcessLaw` and `extPoissonProcessLaw`, whereas $T_0(\lambda \Vert \mu) = 0$ and
     the displayed integral $\int_0^\infty (\alpha f_t + (1 - \alpha) g_t -
     f_t^\alpha g_t^{1 - \alpha}) / (1 - \alpha) \, dt$ at $\alpha = 0$ evaluates to $0$
     (`exists_locallyIntegrable_renyiDiv_zero_poissonProcessLaw_eq_top`). We
     formalize both this counterexample and the sharp repaired formulas requiring $0 < \alpha$ (plus
     `renyiDiv_zero_poissonProcessLaw_of_tsallisDiv_lt_top` at $\alpha = 0$ when
     $T_\beta(\lambda \Vert \mu) < \infty$ for some $\beta > 0$).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open Filter Function InformationTheory MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology


/-! ### 1. Divergences of half-line Poisson processes and order-zero erratum disproof -/

section PoissonProcesses

/-- For locally finite intensity measures `la` and `μ` on `ℝ≥0`, the Kullback–Leibler divergence
between the Poisson counting process laws `poissonProcessLaw la` and `poissonProcessLaw μ` equals
the unit-order Tsallis divergence `tsallisDiv 1 la μ`. -/
theorem klDiv_poissonProcessLaw (la μ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    klDiv (poissonProcessLaw la) (poissonProcessLaw μ) = tsallisDiv 1 la μ := by
  rw [klDiv_poissonProcessLaw_eq_klDiv_poissonPPLaw, klDiv_poissonPPLaw]

/-- For locally finite intensity measures `la` and `μ` on `ℝ≥0` and any positive finite order
`0 < α`, the Rényi divergence between `poissonProcessLaw la` and `poissonProcessLaw μ` equals
`tsallisDiv α la μ`. -/
theorem renyiDiv_poissonProcessLaw {la μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] {α : ℝ≥0} (hα : 0 < α) :
    renyiDiv (α : ℝ≥0∞) (poissonProcessLaw la) (poissonProcessLaw μ) = tsallisDiv α la μ := by
  rw [renyiDiv_poissonProcessLaw_eq_renyiDiv_poissonPPLaw, renyiDiv_poissonPPLaw hα]

/-- For locally finite intensity measures `la` and `μ` on `ℝ≥0`, if `tsallisDiv β la μ < ∞` for
some `0 < β`, then the order-zero Rényi divergence between `poissonProcessLaw la` and
`poissonProcessLaw μ` equals `tsallisDiv 0 la μ`. -/
theorem renyiDiv_zero_poissonProcessLaw_of_tsallisDiv_lt_top {la μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] {β : ℝ≥0} (hβ : 0 < β)
    (hfin : tsallisDiv β la μ < ∞) :
    renyiDiv 0 (poissonProcessLaw la) (poissonProcessLaw μ) = tsallisDiv 0 la μ := by
  rw [renyiDiv_poissonProcessLaw_eq_renyiDiv_poissonPPLaw,
    renyiDiv_zero_poissonPPLaw_of_tsallisDiv_lt_top hβ hfin]

/-- For locally finite intensity measures `la` and `μ` on `ℝ≥0`, the squared Hellinger distance
between `poissonProcessLaw la` and `poissonProcessLaw μ` is
`1 - exp(-(1 / 2) * tsallisDiv (1 / 2) la μ)`. -/
theorem ehellingerSq_poissonProcessLaw (la μ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    ehellingerSq (poissonProcessLaw la) (poissonProcessLaw μ) =
      1 - EReal.exp (-(((1 / 2) * tsallisDiv (1 / 2) la μ : ℝ≥0∞) : EReal)) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by norm_num
  rw [ehellingerSq_eq_one_sub_exp_half_renyiDiv, h12,
    renyiDiv_poissonProcessLaw (by norm_num : (0 : ℝ≥0) < 1 / 2), ← h12]

/-- For locally finite intensity measures `la` and `μ` on `ℝ≥0`, the extended Hellinger distance
between `poissonProcessLaw la` and `poissonProcessLaw μ` is
`(1 - exp(-(1 / 2) * tsallisDiv (1 / 2) la μ)) ^ (1 / 2)`. -/
theorem ehellingerDist_poissonProcessLaw (la μ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure la] [IsLocallyFiniteMeasure μ] :
    ehellingerDist (poissonProcessLaw la) (poissonProcessLaw μ) =
      (1 - EReal.exp (-(((1 / 2) * tsallisDiv (1 / 2) la μ : ℝ≥0∞) : EReal))) ^ (1 / 2 : ℝ) := by
  rw [ehellingerDist_def, ehellingerSq_poissonProcessLaw]

/-- Explicit half-line Lebesgue integral formula for the Kullback–Leibler divergence of
inhomogeneous Poisson processes with locally integrable intensity functions `f, g : ℝ≥0 → ℝ≥0`. -/
theorem klDiv_poissonProcessLaw_of_densities {la μ : Measure ℝ≥0}
    [SigmaFinite la] [SigmaFinite μ] {f g : ℝ≥0 → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hg_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hla : la = TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))) :
    klDiv (poissonProcessLaw la) (poissonProcessLaw μ) =
      ∫⁻ t, (if f t = 0 then (g t : ℝ≥0∞) else if g t = 0 then ∞
        else ENNReal.ofReal ((f t : ℝ) * Real.log ((f t : ℝ) / (g t : ℝ)) +
          (g t : ℝ) - (f t : ℝ))) ∂TauCeti.nnvolume := by
  let _ : IsLocallyFiniteMeasure la :=
    hla ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hf_loc
  let _ : IsLocallyFiniteMeasure μ :=
    hmu ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hg_loc
  rw [klDiv_poissonProcessLaw, tsallisDiv_one_of_densities hf hg hla hmu]

/-- Explicit half-line Lebesgue integral formula for the Rényi divergence of order `0 < α` with
`α ≠ 1` between inhomogeneous Poisson processes with locally integrable intensity functions
`f, g : ℝ≥0 → ℝ≥0`. -/
theorem renyiDiv_poissonProcessLaw_of_densities {la μ : Measure ℝ≥0}
    [SigmaFinite la] [SigmaFinite μ] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {f g : ℝ≥0 → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hg_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hla : la = TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))) :
    renyiDiv (α : ℝ≥0∞) (poissonProcessLaw la) (poissonProcessLaw μ) =
      if α < 1 then
        ∫⁻ t, ENNReal.ofReal (((α : ℝ) * (f t : ℝ) + (1 - (α : ℝ)) * (g t : ℝ) -
          (f t : ℝ) ^ (α : ℝ) * (g t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) ∂TauCeti.nnvolume
      else
        ∫⁻ t, (if f t = 0 then (g t : ℝ≥0∞) else if g t = 0 then ∞
          else ENNReal.ofReal (((α : ℝ) * (f t : ℝ) + (1 - (α : ℝ)) * (g t : ℝ) -
            (f t : ℝ) ^ (α : ℝ) * (g t : ℝ) ^ (1 - (α : ℝ))) /
              (1 - (α : ℝ)))) ∂TauCeti.nnvolume := by
  let _ : IsLocallyFiniteMeasure la :=
    hla ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hf_loc
  let _ : IsLocallyFiniteMeasure μ :=
    hmu ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hg_loc
  rw [renyiDiv_poissonProcessLaw hα0,
    tsallisDiv_of_ne_zero_one_of_densities hα0.ne' hα1 hf hg hla hmu]

/-- Extended Hellinger distance and order-`1/2` Tsallis integral representation for inhomogeneous
Poisson processes with locally integrable intensity functions `f, g : ℝ≥0 → ℝ≥0`. -/
theorem ehellingerDist_poissonProcessLaw_of_densities {la μ : Measure ℝ≥0}
    [SigmaFinite la] [SigmaFinite μ] {f g : ℝ≥0 → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hg_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hla : la = TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))) :
    ehellingerDist (poissonProcessLaw la) (poissonProcessLaw μ) =
        (1 - EReal.exp (-(((1 / 2) * tsallisDiv (1 / 2) la μ : ℝ≥0∞) : EReal))) ^ (1 / 2 : ℝ) ∧
      tsallisDiv (1 / 2) la μ =
        ∫⁻ t, ENNReal.ofReal ((Real.sqrt (f t : ℝ) - Real.sqrt (g t : ℝ)) ^ 2)
          ∂TauCeti.nnvolume := by
  let _ : IsLocallyFiniteMeasure la :=
    hla ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hf_loc
  let _ : IsLocallyFiniteMeasure μ :=
    hmu ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hg_loc
  refine ⟨ehellingerDist_poissonProcessLaw la μ, ?_⟩
  rw [tsallisDiv_eq_lintegral_of_densities (1 / 2) hf hg hla hmu]
  simp_rw [tsallisIntegrand_half]

/-- Disproof of the unguarded $\alpha = 0$ case for half-line Poisson processes: taking the
constant locally integrable intensity functions $f = 1$ and $g = 2$ on $\mathbb{R}_+$ yields
locally finite intensity measures $\lambda$ and $\mu$ whose Poisson process laws satisfy
`renyiDiv 0 (poissonProcessLaw la) (poissonProcessLaw μ) = ∞` and
`renyiDiv 0 (extPoissonProcessLaw la) (extPoissonProcessLaw μ) = ∞`, whereas
`tsallisDiv 0 la μ = 0` and the algebraic $\alpha = 0$ integrand vanishes identically. -/
theorem exists_locallyIntegrable_renyiDiv_zero_poissonProcessLaw_eq_top :
    ∃ (f g : ℝ≥0 → ℝ≥0),
      Measurable f ∧ Measurable g ∧
      (∀ t : ℝ≥0, 0 < f t ∧ 0 < g t) ∧
      (∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞) ∧
      (∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞) ∧
      let la := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
      let μ := TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))
      IsLocallyFiniteMeasure la ∧ IsLocallyFiniteMeasure μ ∧
        renyiDiv 0 (poissonProcessLaw la) (poissonProcessLaw μ) = ∞ ∧
        renyiDiv 0 (extPoissonProcessLaw la) (extPoissonProcessLaw μ) = ∞ ∧
        renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ) = ∞ ∧
        tsallisDiv 0 la μ = 0 ∧
        ∫⁻ t, ENNReal.ofReal (((0 : ℝ) * (f t : ℝ) + (1 - (0 : ℝ)) * (g t : ℝ) -
          (f t : ℝ) ^ (0 : ℝ) * (g t : ℝ) ^ (1 - (0 : ℝ))) / (1 - (0 : ℝ)))
            ∂TauCeti.nnvolume = 0 := by
  let f : ℝ≥0 → ℝ≥0 := fun _ ↦ 1
  let g : ℝ≥0 → ℝ≥0 := fun _ ↦ 2
  have hf : Measurable f := measurable_const
  have hg : Measurable g := measurable_const
  have hf_loc (t : ℝ≥0) : ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞ := by
    simp [f, ENNReal.coe_lt_top]
  have hg_loc (t : ℝ≥0) : ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞ := by
    simp [g, ENNReal.mul_lt_top]
  let la : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
  let μ : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))
  let _ : IsLocallyFiniteMeasure la := isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hf_loc
  let _ : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hg_loc
  have hnn_univ : TauCeti.nnvolume Set.univ = ∞ := by
    have hset : (Set.univ : Set ℝ≥0) = {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ∞} := by simp
    rw [hset]
    exact TauCeti.nnvolume_setOf_coe_le ∞
  have hsq_pos : 0 < (Real.sqrt ((1 : ℝ≥0) : ℝ) - Real.sqrt ((2 : ℝ≥0) : ℝ)) ^ 2 := by
    have hne : Real.sqrt ((1 : ℝ≥0) : ℝ) - Real.sqrt ((2 : ℝ≥0) : ℝ) ≠ 0 := by
      rw [sub_ne_zero, NNReal.coe_one, Real.sqrt_one]
      intro h1
      have hsq := congrArg (· ^ 2) h1.symm
      rw [Real.sq_sqrt (by positivity)] at hsq
      norm_num at hsq
    exact sq_pos_of_ne_zero hne
  have hts_half : tsallisDiv (1 / 2) la μ = ∞ := by
    rw [tsallisDiv_eq_lintegral_of_densities (1 / 2) hf hg rfl rfl]
    simp_rw [tsallisIntegrand_half, f, g]
    rw [lintegral_const, hnn_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsq_pos).ne']
  have hsing : poissonPPLaw la ⟂ₘ poissonPPLaw μ := by
    rw [← renyiDiv_eq_top_iff_mutuallySingular (α := ((1 / 2 : ℝ≥0) : ℝ≥0∞)) (by norm_num),
      renyiDiv_poissonPPLaw (by norm_num : (0 : ℝ≥0) < 1 / 2)]
    exact hts_half
  have hren0_pp : renyiDiv 0 (poissonPPLaw la) (poissonPPLaw μ) = ∞ :=
    (renyiDiv_eq_top_iff_mutuallySingular zero_lt_one).mpr hsing
  have hren0_proc : renyiDiv 0 (poissonProcessLaw la) (poissonProcessLaw μ) = ∞ := by
    rw [renyiDiv_poissonProcessLaw_eq_renyiDiv_poissonPPLaw, hren0_pp]
  have hren0_ext : renyiDiv 0 (extPoissonProcessLaw la) (extPoissonProcessLaw μ) = ∞ := by
    rw [renyiDiv_extPoissonProcessLaw_eq_renyiDiv_poissonPPLaw, hren0_pp]
  have hts0 : tsallisDiv 0 la μ = 0 := by
    rw [tsallisDiv_zero_eq_measure hf hg rfl rfl]
    simp [f]
  have hint0 : ∫⁻ t, ENNReal.ofReal (((0 : ℝ) * (f t : ℝ) + (1 - (0 : ℝ)) * (g t : ℝ) -
      (f t : ℝ) ^ (0 : ℝ) * (g t : ℝ) ^ (1 - (0 : ℝ))) / (1 - (0 : ℝ)))
        ∂TauCeti.nnvolume = 0 := by
    simp [f, g]
  exact ⟨f, g, hf, hg, fun _ ↦ ⟨zero_lt_one, by norm_num⟩, hf_loc, hg_loc,
    inferInstance, inferInstance, hren0_proc, hren0_ext, hren0_pp, hts0, hint0⟩

end PoissonProcesses

/-! ### 2. Marked Poisson point patterns and disintegrated divergence corollaries -/

section MarkedPoissonPP

/-- Pushing a point pattern forward along any measurable map yields a point pattern. -/
theorem IsPointPattern.map {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    {η : Measure S₁} (h : IsPointPattern η) {f : S₁ → S₂} (hf : Measurable f) :
    IsPointPattern (η.map f) := by
  rw [isPointPattern_def] at h ⊢
  obtain ⟨ηs, hηs, rfl⟩ := h
  refine ⟨fun n ↦ (ηs n).map f, fun n ↦ ?_, ?_⟩
  · let _ := (hηs n).1
    exact ⟨inferInstance, (hηs n).2.map⟩
  · ext A hA
    rw [Measure.map_apply hf hA, Measure.sum_apply _ (hf hA), Measure.sum_apply _ hA]
    exact tsum_congr fun n ↦ (Measure.map_apply hf hA).symm

/-- Location projection mapping a marked point pattern `ξ` on `S₁ × S₂` to the point pattern
`A ↦ ξ(A × S₂)` of locations on `S₁`. -/
def pointPatternFst {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (ξ : PointPattern (S₁ × S₂)) : PointPattern S₁ :=
  ⟨ξ.1.map Prod.fst, ξ.2.map measurable_fst⟩

/-- Defining equation for `pointPatternFst`. -/
theorem pointPatternFst_def {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (ξ : PointPattern (S₁ × S₂)) :
    pointPatternFst ξ = ⟨ξ.1.map Prod.fst, ξ.2.map measurable_fst⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_pointPatternFst {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (ξ : PointPattern (S₁ × S₂)) :
    (pointPatternFst ξ : Measure S₁) = ξ.1.map Prod.fst :=
  (rfl)

/-- On any measurable set `A : Set S₁`, the projected point pattern `pointPatternFst ξ` evaluates
to `ξ.1 (A ×ˢ Set.univ)`. -/
theorem pointPatternFst_apply_of_measurableSet {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] (ξ : PointPattern (S₁ × S₂))
    {A : Set S₁} (hA : MeasurableSet A) :
    (pointPatternFst ξ).1 A = ξ.1 (A ×ˢ Set.univ) := by
  rw [coe_pointPatternFst, Measure.map_apply measurable_fst hA, Set.prod_univ]

/-- The location projection `pointPatternFst` is measurable from `PointPattern (S₁ × S₂)` to
`PointPattern S₁`. -/
@[fun_prop]
theorem measurable_pointPatternFst {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂] :
    Measurable (pointPatternFst (S₁ := S₁) (S₂ := S₂)) := by
  refine (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_).subtype_mk
  have hcomp :
      (fun ξ : PointPattern (S₁ × S₂) ↦ (ξ.1.map Prod.fst) B) =
        PointPattern.eval (Prod.fst ⁻¹' B) := by
    funext ξ
    exact (Measure.map_apply measurable_fst hB).trans (PointPattern.eval_def _ _).symm
  rw [hcomp]
  exact measurable_eval (measurable_fst hB)

/-- Pushing a marked Poisson point pattern law `poissonPPLaw (la ⊗ₘ K)` forward along
`pointPatternFst` for a $\sigma$-finite base intensity `la` and a Markov kernel `K` recovers the
location Poisson point pattern law `poissonPPLaw la`. -/
theorem map_pointPatternFst_poissonPPLaw {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] (la : Measure S₁) [SigmaFinite la]
    (K : Kernel S₁ S₂) [IsMarkovKernel K] :
    (poissonPPLaw (la ⊗ₘ K)).map pointPatternFst = poissonPPLaw la := by
  apply eq_poissonPPLaw_of_isPoissonRandomMeasure
  have hmap := (isPoissonRandomMeasure_poissonPPLaw (la ⊗ₘ K)).map measurable_fst
  have hfst : (la ⊗ₘ K).map Prod.fst = la := Measure.fst_compProd la K
  rw [hfst] at hmap
  refine hmap.of_identDistrib measurable_subtype_coe
    ⟨hmap.measurable.aemeasurable, measurable_subtype_coe.aemeasurable, ?_⟩
  rw [Measure.map_map measurable_subtype_coe measurable_pointPatternFst]
  rfl

/-- For marked Poisson point patterns with $\sigma$-finite location intensities `la` and `μ` on
`S₁`, mark Markov kernels `K` and `L` into `S₂`, and any positive finite order `0 < α`, the Rényi
divergence of `poissonPPLaw (la ⊗ₘ K)` and `poissonPPLaw (μ ⊗ₘ L)` equals
`tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L)`. -/
theorem renyiDiv_markedPoissonPPLaw {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] {la μ : Measure S₁}
    [SigmaFinite la] [SigmaFinite μ] {K L : Kernel S₁ S₂}
    [IsMarkovKernel K] [IsMarkovKernel L] {α : ℝ≥0} (hα : 0 < α) :
    renyiDiv (α : ℝ≥0∞) (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) =
      tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) :=
  renyiDiv_poissonPPLaw hα

/-- For marked Poisson point patterns with $\sigma$-finite location intensities `la` and `μ` on
`S₁` and mark Markov kernels `K` and `L` into `S₂`, the Kullback–Leibler divergence of
`poissonPPLaw (la ⊗ₘ K)` and `poissonPPLaw (μ ⊗ₘ L)` equals `tsallisDiv 1 (la ⊗ₘ K) (μ ⊗ₘ L)`. -/
theorem klDiv_markedPoissonPPLaw {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] (la μ : Measure S₁)
    [SigmaFinite la] [SigmaFinite μ] (K L : Kernel S₁ S₂)
    [IsMarkovKernel K] [IsMarkovKernel L] :
    klDiv (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) =
      tsallisDiv 1 (la ⊗ₘ K) (μ ⊗ₘ L) :=
  klDiv_poissonPPLaw (la ⊗ₘ K) (μ ⊗ₘ L)

/-- Disintegrated Kullback–Leibler divergence of marked Poisson point patterns under joint
measurable kernel densities `k, ℓ : S₁ × S₂ → ℝ≥0` relative to an arbitrary kernel `M`. -/
theorem klDiv_markedPoissonPPLaw_of_densities {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] (la μ : Measure S₁)
    [SigmaFinite la] [SigmaFinite μ] {K L M : Kernel S₁ S₂}
    [IsMarkovKernel K] [IsMarkovKernel L] {k ℓ : S₁ × S₂ → ℝ≥0}
    (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    klDiv (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) =
      tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la := by
  rw [klDiv_markedPoissonPPLaw, tsallisDiv_one_compProd_of_densities la μ hk hℓ hK hL]

/-- Disintegrated Kullback–Leibler divergence of marked Poisson point patterns when `S₁` is
countable or `S₂` has a countably generated $\sigma$-algebra, requiring no auxiliary dominating
kernel. -/
theorem klDiv_markedPoissonPPLaw_compProd {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MeasurableSpace.CountableOrCountablyGenerated S₁ S₂]
    (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L] :
    klDiv (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) =
      tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la := by
  rw [klDiv_markedPoissonPPLaw, tsallisDiv_one_compProd la μ K L]

/-- Disintegrated Rényi divergence of order `0 < α` for marked Poisson point patterns with base
densities `f, g : S₁ → ℝ≥0` relative to a $\sigma$-finite measure `ν` and joint measurable kernel
densities `k, ℓ : S₁ × S₂ → ℝ≥0` relative to an arbitrary kernel `M`. -/
theorem renyiDiv_markedPoissonPPLaw_of_densities {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂] {α : ℝ≥0} (hα : 0 < α)
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    {K L M : Kernel S₁ S₂} [IsMarkovKernel K] [IsMarkovKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞)))
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    renyiDiv (α : ℝ≥0∞) (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) =
      if α = 1 then
        tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la
      else
        tsallisDiv α la μ +
          ∫⁻ t, tsallisDiv α (K t) (L t) *
            ((f t : ℝ≥0∞) ^ (α : ℝ) * (g t : ℝ≥0∞) ^ (1 - (α : ℝ))) ∂ν := by
  rw [renyiDiv_markedPoissonPPLaw hα,
    tsallisDiv_compProd_of_densities α hf hg hla hmu hk hℓ hK hL, ite_eq_right hα.ne']

/-- Canonical reference-free disintegrated Rényi divergence of order `0 < α` for marked Poisson
point patterns when `S₁` is countable or `S₂` has a countably generated $\sigma$-algebra. -/
theorem renyiDiv_markedPoissonPPLaw_compProd {S₁ S₂ : Type*}
    [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MeasurableSpace.CountableOrCountablyGenerated S₁ S₂]
    {α : ℝ≥0} (hα : 0 < α) (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L] :
    renyiDiv (α : ℝ≥0∞) (poissonPPLaw (la ⊗ₘ K)) (poissonPPLaw (μ ⊗ₘ L)) =
      if α = 1 then
        tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la
      else
        tsallisDiv α la μ +
          ∫⁻ t, tsallisDiv α (K t) (L t) *
            (la.rnDeriv (la + μ) t ^ (α : ℝ) *
              μ.rnDeriv (la + μ) t ^ (1 - (α : ℝ))) ∂(la + μ) := by
  rw [renyiDiv_markedPoissonPPLaw hα, tsallisDiv_compProd α la μ K L, ite_eq_right hα.ne']

end MarkedPoissonPP

/-! ### 3. Compound Poisson processes and disintegrated jump-instant / jump-size formulas -/

section CompoundPoissonProcesses

/-- For compound Poisson processes on `ℝ≥0 → EuclideanSpace ℝ (Fin d)` with diffuse locally finite
event intensity measures `la` and `μ` on `ℝ≥0` and increment Markov kernels `K` and `L` assigning
zero mass to `{0}`, the Rényi divergence of positive finite order `0 < α` equals
`tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L)`. -/
theorem renyiDiv_compoundPoissonLaw {d : ℕ} {la μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    {K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0)
    {α : ℝ≥0} (hα : 0 < α) :
    renyiDiv (α : ℝ≥0∞) (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) := by
  rw [renyiDiv_compoundPoissonLaw_eq_renyiDiv_poissonPPLaw (α : ℝ≥0∞) la μ K L hK0 hL0,
    renyiDiv_markedPoissonPPLaw hα]

/-- For compound Poisson processes on `ℝ≥0 → EuclideanSpace ℝ (Fin d)` with diffuse locally finite
event intensity measures `la` and `μ` on `ℝ≥0` and increment Markov kernels `K` and `L` assigning
zero mass to `{0}`, the Kullback–Leibler divergence equals `tsallisDiv 1 (la ⊗ₘ K) (μ ⊗ₘ L)`. -/
theorem klDiv_compoundPoissonLaw {d : ℕ} {la μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    {K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    klDiv (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      tsallisDiv 1 (la ⊗ₘ K) (μ ⊗ₘ L) := by
  rw [klDiv_compoundPoissonLaw_eq_klDiv_poissonPPLaw la μ K L hK0 hL0, klDiv_markedPoissonPPLaw]

/-- For compound Poisson processes on `ℝ≥0 → EuclideanSpace ℝ (Fin d)` with diffuse locally finite
event intensity measures `la` and `μ` on `ℝ≥0` and increment Markov kernels `K` and `L` assigning
zero mass to `{0}`, the squared Hellinger distance equals
`1 - exp(-ehellingerSq (la ⊗ₘ K) (μ ⊗ₘ L))`. -/
theorem ehellingerSq_compoundPoissonLaw {d : ℕ} {la μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    {K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    ehellingerSq (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      1 - EReal.exp (-(ehellingerSq (la ⊗ₘ K) (μ ⊗ₘ L) : EReal)) := by
  rw [ehellingerSq_compoundPoissonLaw_eq_ehellingerSq_poissonPPLaw la μ K L hK0 hL0,
    ehellingerSq_poissonPPLaw]

/-- For compound Poisson processes on `ℝ≥0 → EuclideanSpace ℝ (Fin d)` with diffuse locally finite
event intensity measures `la` and `μ` on `ℝ≥0` and increment Markov kernels `K` and `L` assigning
zero mass to `{0}`, the extended Hellinger distance equals
`(1 - exp(-ehellingerSq (la ⊗ₘ K) (μ ⊗ₘ L))) ^ (1 / 2)`. -/
theorem ehellingerDist_compoundPoissonLaw {d : ℕ} {la μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    {K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    ehellingerDist (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      (1 - EReal.exp (-(ehellingerSq (la ⊗ₘ K) (μ ⊗ₘ L) : EReal))) ^ (1 / 2 : ℝ) := by
  rw [ehellingerDist_def, ehellingerSq_compoundPoissonLaw hK0 hL0]

/-- Disintegrated Rényi divergence of order `0 < α` with `α ≠ 1` for compound Poisson processes on
`ℝ≥0 → EuclideanSpace ℝ (Fin d)` with locally integrable event intensity functions
`f, g : ℝ≥0 → ℝ≥0` against `TauCeti.nnvolume` and increment Markov kernels `K` and `L` assigning
zero mass to `{0}`, decomposing into the jump-instant Rényi divergence plus the weighted fiberwise
Tsallis jump-size integral without any auxiliary dominating-kernel hypothesis. -/
theorem renyiDiv_compoundPoissonLaw_disintegrated {d : ℕ} {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α ≠ 1) {la μ : Measure ℝ≥0} [SigmaFinite la] [SigmaFinite μ]
    {f g : ℝ≥0 → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hg_loc : ∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞)
    (hla : la = TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞)))
    {K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    renyiDiv (α : ℝ≥0∞) (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      renyiDiv (α : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) +
        ∫⁻ t, tsallisDiv α (K t) (L t) *
          ((f t : ℝ≥0∞) ^ (α : ℝ) * (g t : ℝ≥0∞) ^ (1 - (α : ℝ))) ∂TauCeti.nnvolume := by
  let _ : IsLocallyFiniteMeasure la :=
    hla ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hf_loc
  let _ : IsLocallyFiniteMeasure μ :=
    hmu ▸ isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hg_loc
  let _ : NullSingletonClass la :=
    ⟨fun t ↦ hla ▸ withDensity_absolutelyContinuous TauCeti.nnvolume _ (measure_singleton t)⟩
  let _ : NullSingletonClass μ :=
    ⟨fun t ↦ hmu ▸ withDensity_absolutelyContinuous TauCeti.nnvolume _ (measure_singleton t)⟩
  rw [renyiDiv_compoundPoissonLaw hK0 hL0 hα0,
    tsallisDiv_ne_zero_one_compProd_of_measure_densities hα0.ne' hα1 K L hf hg hla hmu,
    ← renyiDiv_poissonPPLaw hα0]

/-- Disintegrated Kullback–Leibler divergence for compound Poisson processes on
`ℝ≥0 → EuclideanSpace ℝ (Fin d)` with diffuse locally finite event intensity measures `la` and `μ`
on `ℝ≥0` and increment Markov kernels `K` and `L` assigning zero mass to `{0}`, decomposing into
the jump-instant Kullback–Leibler divergence plus `∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la`. -/
theorem klDiv_compoundPoissonLaw_disintegrated {d : ℕ} {la μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure la] [NullSingletonClass la]
    [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    {K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK0 : ∀ t : ℝ≥0, K t {0} = 0) (hL0 : ∀ t : ℝ≥0, L t {0} = 0) :
    klDiv (compoundPoissonLaw la K) (compoundPoissonLaw μ L) =
      klDiv (poissonPPLaw la) (poissonPPLaw μ) + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la := by
  rw [klDiv_compoundPoissonLaw hK0 hL0, tsallisDiv_one_compProd la μ K L, klDiv_poissonPPLaw]

end CompoundPoissonProcesses

/-! ### 4. Intended-domain infinite-intensity compound Poisson witness -/

section Witness

private lemma tsallisDiv_half_dirac_ne {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {x y : E} (hxy : x ≠ y) :
    tsallisDiv (1 / 2) (Measure.dirac x) (Measure.dirac y) = 2 := by
  classical
  let ν₀ : Measure E := Measure.dirac x + Measure.dirac y
  let p₀ : E → ℝ≥0 := fun z ↦ if z = x then 1 else 0
  let p₁ : E → ℝ≥0 := fun z ↦ if z = y then 1 else 0
  have hp₀ : Measurable p₀ :=
    Measurable.ite (measurableSet_singleton x) measurable_const measurable_const
  have hp₁ : Measurable p₁ :=
    Measurable.ite (measurableSet_singleton y) measurable_const measurable_const
  have hd₀ : Measure.dirac x = ν₀.withDensity (fun z ↦ (p₀ z : ℝ≥0∞)) := by
    dsimp only [ν₀]
    rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity]
    simp [p₀, hxy.symm]
  have hd₁ : Measure.dirac y = ν₀.withDensity (fun z ↦ (p₁ z : ℝ≥0∞)) := by
    dsimp only [ν₀]
    rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity]
    simp [p₁, hxy]
  rw [tsallisDiv_eq_lintegral_of_densities (1 / 2) hp₀ hp₁ hd₀ hd₁,
    lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  simp [p₀, p₁, hxy, hxy.symm]
  norm_num

private lemma lintegral_exp_neg_sq_nnvolume_lt_top :
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-((t : ℝ) ^ 2))) ∂TauCeti.nnvolume < ∞ := by
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2)))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp ((continuous_pow 2).neg.measurable))
  have hmap := lintegral_map hm NNReal.continuous_coe.measurable (μ := TauCeti.nnvolume)
  rw [TauCeti.map_coe_nnvolume] at hmap
  rw [← hmap]
  refine (setLIntegral_le_lintegral (Set.Ici 0) _).trans_lt ?_
  have hgauss : Integrable (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq zero_lt_one
  have heq : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2)))) =
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-1 * x ^ 2)) := by
    ext x; ring_nf
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hgauss
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

private lemma witness_base_tsallisDiv_half :
    let f : ℝ≥0 → ℝ≥0 := fun _ ↦ 1
    let g : ℝ≥0 → ℝ≥0 := fun t ↦ ⟨1 + Real.exp (-((t : ℝ) ^ 2)), by positivity⟩
    let la : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
    let μ : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))
    Measurable g ∧ (∀ t : ℝ≥0, (1 : ℝ≥0∞) ≤ (g t : ℝ≥0∞)) ∧
      (∀ t : ℝ≥0, (g t : ℝ≥0∞) ≤ 2) ∧
      (∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞) ∧
      la = TauCeti.nnvolume ∧ la Set.univ = ∞ ∧ μ Set.univ = ∞ ∧
      0 < tsallisDiv (1 / 2) la μ ∧ tsallisDiv (1 / 2) la μ < ∞ := by
  let f : ℝ≥0 → ℝ≥0 := fun _ ↦ 1
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ ⟨1 + Real.exp (-((t : ℝ) ^ 2)), by positivity⟩
  let la : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
  let μ : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))
  have hf : Measurable f := measurable_const
  have hg : Measurable g :=
    (continuous_const.add
      (Real.continuous_exp.comp ((continuous_pow 2).comp NNReal.continuous_coe).neg)
        |>.measurable).subtype_mk
  have hg_ge (t : ℝ≥0) : (1 : ℝ≥0∞) ≤ (g t : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
    change (1 : ℝ) ≤ 1 + Real.exp (-((t : ℝ) ^ 2))
    linarith [(Real.exp_pos (-((t : ℝ) ^ 2))).le]
  have hg_le (t : ℝ≥0) : (g t : ℝ≥0∞) ≤ 2 := by
    rw [← ENNReal.ofReal_coe_nnreal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : Real.exp (-((t : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (t : ℝ)))
    change 1 + Real.exp (-((t : ℝ) ^ 2)) ≤ 2
    linarith
  have hg_loc (t : ℝ≥0) : ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞ := by
    refine (setLIntegral_mono' measurableSet_Iic fun s _ ↦ hg_le s).trans_lt ?_
    simp [ENNReal.mul_lt_top]
  have hla_eq : la = TauCeti.nnvolume := by simp [la, f]
  have hla_univ : la Set.univ = ∞ := by
    rw [hla_eq]
    have hset : (Set.univ : Set ℝ≥0) = {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ∞} := by simp
    rw [hset]
    exact TauCeti.nnvolume_setOf_coe_le ∞
  have hla_le_μ : la ≤ μ := by
    rw [Measure.le_iff]
    intro B hB
    rw [withDensity_apply _ hB, withDensity_apply _ hB]
    exact setLIntegral_mono' hB fun t _ ↦ hg_ge t
  have hμ_univ : μ Set.univ = ∞ := top_le_iff.mp (hla_univ ▸ hla_le_μ Set.univ)
  let _ : IsLocallyFiniteMeasure la :=
    isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr fun t ↦ by simp [f, ENNReal.coe_lt_top]
  let _ : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hg_loc
  have hbase_fin : tsallisDiv (1 / 2) la μ < ∞ := by
    rw [tsallisDiv_eq_lintegral_of_densities (1 / 2) hf hg rfl rfl]
    refine (lintegral_mono fun t ↦ ?_).trans_lt lintegral_exp_neg_sq_nnvolume_lt_top
    rw [tsallisIntegrand_half]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2))) :=
      Real.sqrt_one.symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [(Real.exp_pos (-((t : ℝ) ^ 2))).le]))
    have hprod : (1 - Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2)))) ^ 2 ≤
        (Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2))) - 1) *
          (Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2))) + 1) := by
      rw [show (1 - Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2)))) ^ 2 =
          (Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2))) - 1) *
            (Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2))) - 1) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsqrt_ge)
    change (Real.sqrt ((1 : ℝ≥0) : ℝ) - Real.sqrt (1 + Real.exp (-((t : ℝ) ^ 2)))) ^ 2 ≤
      Real.exp (-((t : ℝ) ^ 2))
    rw [NNReal.coe_one, Real.sqrt_one]
    exact hprod.trans_eq (by
      nlinarith [Real.sq_sqrt (by linarith [(Real.exp_pos (-((t : ℝ) ^ 2))).le] :
        0 ≤ 1 + Real.exp (-((t : ℝ) ^ 2)))])
  have hla_ne_μ : la ≠ μ := fun heq ↦ by
    have hμ_ge : 1 + ENNReal.ofReal (Real.exp (-1)) ≤ μ (Set.Iic 1) := by
      calc
        1 + ENNReal.ofReal (Real.exp (-1)) =
            ∫⁻ _ in Set.Iic (1 : ℝ≥0), 1 + ENNReal.ofReal (Real.exp (-1)) ∂TauCeti.nnvolume := by
          simp
        _ ≤ ∫⁻ t in Set.Iic (1 : ℝ≥0), (g t : ℝ≥0∞) ∂TauCeti.nnvolume :=
          setLIntegral_mono' measurableSet_Iic fun t ht ↦ by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le,
              ← ENNReal.ofReal_coe_nnreal]
            have ht1 : (t : ℝ) ≤ 1 := ht
            have hsq : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.coe_nonneg]
            exact ENNReal.ofReal_le_ofReal
              (by change 1 + Real.exp (-1) ≤ 1 + Real.exp (-((t : ℝ) ^ 2))
                  linarith [Real.exp_le_exp.mpr (neg_le_neg hsq)])
        _ = μ (Set.Iic 1) := (withDensity_apply _ measurableSet_Iic).symm
    rw [← heq, hla_eq, show TauCeti.nnvolume (Set.Iic 1) = 1 by simp] at hμ_ge
    exact not_le_of_gt (ENNReal.lt_add_right ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') hμ_ge
  have hbase_pos : 0 < tsallisDiv (1 / 2) la μ := by
    rw [tsallisDiv_half_eq_two_mul_ehellingerSq]
    exact ENNReal.mul_pos two_ne_zero (mt ehellingerSq_eq_zero_iff.mp hla_ne_μ)
  exact ⟨hg, hg_ge, hg_le, hg_loc, hla_eq, hla_univ, hμ_univ, hbase_pos, hbase_fin⟩

private lemma exists_witness_jump_kernels {g : ℝ≥0 → ℝ≥0}
    (hg1 : ∀ t : ℝ≥0, (1 : ℝ≥0∞) ≤ (g t : ℝ≥0∞))
    (hg2 : ∀ t : ℝ≥0, (g t : ℝ≥0∞) ≤ 2) :
    ∃ (K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin 1)))
      (_ : IsMarkovKernel K) (_ : IsMarkovKernel L),
      K ≠ L ∧ (∀ t : ℝ≥0, K t {0} = 0) ∧ (∀ t : ℝ≥0, L t {0} = 0) ∧
      0 < ∫⁻ t, tsallisDiv (1 / 2) (K t) (L t) *
        (((1 : ℝ≥0) : ℝ≥0∞) ^ ((1 / 2 : ℝ≥0) : ℝ) *
          (g t : ℝ≥0∞) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ))) ∂TauCeti.nnvolume ∧
      ∫⁻ t, tsallisDiv (1 / 2) (K t) (L t) *
        (((1 : ℝ≥0) : ℝ≥0∞) ^ ((1 / 2 : ℝ≥0) : ℝ) *
          (g t : ℝ≥0∞) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ))) ∂TauCeti.nnvolume < ∞ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  have he₀_ne0 : e₀ ≠ 0 := fun h ↦ by
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h
    simp [e₀] at hc
  have he₁_ne0 : e₁ ≠ 0 := fun h ↦ by
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h
    simp [e₁] at hc
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ by
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h
    simp [e₀, e₁] at hc
  let K : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin 1)) := Kernel.const ℝ≥0 (Measure.dirac e₀)
  let L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin 1)) :=
    Kernel.piecewise (s := Set.Iic 1) measurableSet_Iic
      (Kernel.const ℝ≥0 (Measure.dirac e₁)) (Kernel.const ℝ≥0 (Measure.dirac e₀))
  have hK0 (t : ℝ≥0) : K t {0} = 0 := by simp [K, he₀_ne0]
  have hL0 (t : ℝ≥0) : L t {0} = 0 := by
    by_cases ht : t ∈ Set.Iic (1 : ℝ≥0) <;>
      simp [L, Kernel.piecewise_apply, ht, he₀_ne0, he₁_ne0]
  have hKL_ne : K ≠ L := fun hEq ↦ by
    have h0 : K 0 {e₀} = L 0 {e₀} := by rw [hEq]
    have hm0 : (0 : ℝ≥0) ∈ Set.Iic (1 : ℝ≥0) := zero_le_one
    simp [K, L, Kernel.piecewise_apply, hm0, he₀₁] at h0
  let W : ℝ≥0 → ℝ≥0∞ := fun t ↦
    tsallisDiv (1 / 2) (K t) (L t) *
      (((1 : ℝ≥0) : ℝ≥0∞) ^ ((1 / 2 : ℝ≥0) : ℝ) * (g t : ℝ≥0∞) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)))
  have hW_Iic : W = (Set.Iic (1 : ℝ≥0)).indicator
      (fun t ↦ 2 * (g t : ℝ≥0∞) ^ (1 / 2 : ℝ)) := by
    ext t
    have hexp : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    by_cases ht : t ∈ Set.Iic (1 : ℝ≥0)
    · rw [Set.indicator_of_mem ht]
      simp only [W, K, L, Kernel.const_apply, Kernel.piecewise_apply, ht, ↓reduceIte,
        tsallisDiv_half_dirac_ne he₀₁, ENNReal.coe_one, ENNReal.one_rpow, one_mul, hexp]
    · rw [Set.indicator_of_notMem ht]
      dsimp only [W, K, L]
      rw [Kernel.piecewise_apply, ite_eq_right ht, Kernel.const_apply, tsallisDiv_self, zero_mul]
  have hgain_pos : 0 < ∫⁻ t, W t ∂TauCeti.nnvolume := by
    rw [hW_Iic, lintegral_indicator measurableSet_Iic]
    refine zero_lt_two.trans_le ?_
    calc
      (2 : ℝ≥0∞) = ∫⁻ _ in Set.Iic (1 : ℝ≥0), 2 ∂TauCeti.nnvolume := by simp
      _ ≤ ∫⁻ t in Set.Iic (1 : ℝ≥0), 2 * (g t : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂TauCeti.nnvolume :=
        setLIntegral_mono' measurableSet_Iic fun t _ ↦ by
          have hrpow : (1 : ℝ≥0∞) ≤ (g t : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
            simpa using ENNReal.rpow_le_rpow (hg1 t) (by positivity : (0 : ℝ) ≤ 1 / 2)
          simpa using mul_le_mul_of_nonneg_left hrpow zero_le
  have hgain_fin : ∫⁻ t, W t ∂TauCeti.nnvolume < ∞ := by
    rw [hW_Iic, lintegral_indicator measurableSet_Iic]
    refine (setLIntegral_mono' (g := fun _ : ℝ≥0 ↦ (4 : ℝ≥0∞)) measurableSet_Iic
        fun t _ ↦ ?_).trans_lt (by simp [ENNReal.ofNat_lt_top])
    have hg4 : (g t : ℝ≥0∞) ≤ 4 := (hg2 t).trans (by norm_num)
    have hrpow : (g t : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 := by
      refine (ENNReal.rpow_le_rpow hg4 (by positivity)).trans_eq ?_
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) by norm_num,
        ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity)]
      norm_num
    exact (mul_le_mul_of_nonneg_left hrpow zero_le).trans_eq (by norm_num)
  exact ⟨K, L, inferInstance, inferInstance, hKL_ne, hK0, hL0, hgain_pos, hgain_fin⟩

/-- Intended-domain non-vacuity witness on $\mathbb{R}_+ \times \mathbb{R}^1$: taking
$f(t) = 1$, $g(t) = 1 + e^{-t^2}$ against half-line Lebesgue measure `TauCeti.nnvolume`, and
zero-free jump Markov kernels $K_t = \delta_{e_0}$ and
$L_t = \mathbf{1}_{[0, 1]}(t) \delta_{2 e_0} + \mathbf{1}_{(1, \infty)}(t) \delta_{e_0}$ yields
infinite-mass diffuse locally finite event intensities ($\lambda(\mathbb{R}_+) =
\mu(\mathbb{R}_+) = \infty$) for which every hypothesis of `renyiDiv_compoundPoissonLaw` and
`renyiDiv_compoundPoissonLaw_disintegrated` holds and both the jump-instant divergence and the
jump-size information gain are finite and strictly positive:
$0 < D_{1/2}(P_\lambda \Vert P_\mu) < D_{1/2}(\mathrm{Law}(X) \Vert \mathrm{Law}(Y)) < \infty$. -/
theorem exists_compoundPoissonLaw_disintegrated_real :
    ∃ (f g : ℝ≥0 → ℝ≥0) (K L : Kernel ℝ≥0 (EuclideanSpace ℝ (Fin 1)))
      (_ : IsMarkovKernel K) (_ : IsMarkovKernel L),
      Measurable f ∧ Measurable g ∧
      (∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞) ∧
      (∀ t : ℝ≥0, ∫⁻ s in Set.Iic t, (g s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞) ∧
      K ≠ L ∧
      (∀ t : ℝ≥0, K t {0} = 0) ∧ (∀ t : ℝ≥0, L t {0} = 0) ∧
      let la := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
      let μ := TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))
      IsLocallyFiniteMeasure la ∧ NullSingletonClass la ∧
        IsLocallyFiniteMeasure μ ∧ NullSingletonClass μ ∧
        la = TauCeti.nnvolume ∧ la Set.univ = ∞ ∧ μ Set.univ = ∞ ∧
        0 < renyiDiv ((1 / 2 : ℝ≥0) : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) ∧
        renyiDiv ((1 / 2 : ℝ≥0) : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) <
          renyiDiv ((1 / 2 : ℝ≥0) : ℝ≥0∞) (compoundPoissonLaw la K) (compoundPoissonLaw μ L) ∧
        renyiDiv ((1 / 2 : ℝ≥0) : ℝ≥0∞) (compoundPoissonLaw la K) (compoundPoissonLaw μ L) <
          ∞ := by
  let f : ℝ≥0 → ℝ≥0 := fun _ ↦ 1
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ ⟨1 + Real.exp (-((t : ℝ) ^ 2)), by positivity⟩
  have hf : Measurable f := measurable_const
  have hf_loc (t : ℝ≥0) : ∫⁻ s in Set.Iic t, (f s : ℝ≥0∞) ∂TauCeti.nnvolume < ∞ := by
    simp [f, ENNReal.coe_lt_top]
  obtain ⟨hg, hg_ge, hg_le, hg_loc, hla_eq, hla_univ, hμ_univ, hbase_pos, hbase_fin⟩ :=
    witness_base_tsallisDiv_half
  obtain ⟨K, L, hKM, hLM, hKL_ne, hK0, hL0, hgain_pos, hgain_fin⟩ :=
    exists_witness_jump_kernels hg_ge hg_le
  let la : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (f t : ℝ≥0∞))
  let μ : Measure ℝ≥0 := TauCeti.nnvolume.withDensity (fun t ↦ (g t : ℝ≥0∞))
  let _ : IsLocallyFiniteMeasure la := isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hf_loc
  let _ : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_withDensity_nnvolume_iff.mpr hg_loc
  let _ : NullSingletonClass la :=
    ⟨fun t ↦ withDensity_absolutelyContinuous TauCeti.nnvolume _ (measure_singleton t)⟩
  let _ : NullSingletonClass μ :=
    ⟨fun t ↦ withDensity_absolutelyContinuous TauCeti.nnvolume _ (measure_singleton t)⟩
  have hhalf_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hhalf_ne1 : (1 / 2 : ℝ≥0) ≠ 1 := by norm_num
  have hdis := renyiDiv_compoundPoissonLaw_disintegrated hhalf_pos hhalf_ne1
    hf hg hf_loc hg_loc (la := la) (μ := μ) rfl rfl hK0 hL0
  have hpp_eq : renyiDiv ((1 / 2 : ℝ≥0) : ℝ≥0∞) (poissonPPLaw la) (poissonPPLaw μ) =
      tsallisDiv (1 / 2) la μ := renyiDiv_poissonPPLaw hhalf_pos
  refine ⟨f, g, K, L, hKM, hLM, hf, hg, hf_loc, hg_loc, hKL_ne,
    hK0, hL0, inferInstance, inferInstance, inferInstance, inferInstance,
    hla_eq, hla_univ, hμ_univ, ?_, ?_, ?_⟩
  · rw [hpp_eq]; exact hbase_pos
  · rw [hdis, hpp_eq]
    exact ENNReal.lt_add_right hbase_fin.ne hgain_pos.ne'
  · rw [hdis, hpp_eq]
    exact ENNReal.add_lt_top.mpr ⟨hbase_fin, hgain_fin⟩

end Witness

end Papers.arxiv_2404_00294

end
