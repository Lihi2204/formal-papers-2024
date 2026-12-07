module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v3),
   https://arxiv.org/abs/2404.03759v3, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.StochasticGreedy
public import PaperLib.Optimization.Combinatorial.SubmodularCover
public import PaperLib.Optimization.Combinatorial.SubmodularObjectives
public import PaperLib.Optimization.SubmodularityRatio.WeakSubmodularity
public import PaperLib.Probability.Decision.EntropicRisk

/-!
# Definitions for Localized Distributional Robustness in Multi-Task Submodular Selection

Core mathematical definitions for *Localized Distributional Robustness in Submodular Multi-Task
Subset Selection* (`arXiv:2404.03759v3`), built directly on canonical upstream carriers
(`TauCeti.IsSubmodular`, `marginalReturn`, `contractSetFn`, `IsPolymatroidFn`,
`Optimization.weakSubmodularTriples`, `Optimization.sumTruncateSetFn`,
`Optimization.greedyCoverSet`, `StarCone.l1Dist`, `dist`, `ProbabilityTheory.IsProbDist`,
`ProbabilityTheory.finKlDiv`, `ProbabilityTheory.entropicRisk`):

1. **Set-function properties & weak submodularity (`wsc`, `IsWeakSubmodular`)**: exact weak
   submodularity constant $w_f = \sup_{(S, T, e) \in \tilde{\mathcal{N}}}
   \Delta_f(e \mid T) / \Delta_f(e \mid S)$ in $\mathbb{R}_{\ge 0}^\infty$ over
   `Optimization.weakSubmodularTriples D`, together with `IsSubmodular` and
   `Optimization.IsWeaklySubmodular` equivalences.
2. **KL-regularized DRO inner objective, Lagrangian, Gibbs optimizer $P^\ast$, and outer
   reformulation ($G$, $h$, $g$)**: `klInnerObj`, `klInnerLagrangian`, `gibbsDist`, `robustObj`,
   `robustAtomSum`, `outerLogFn`, and the hard-constrained KL DRO inner value
   `hardKlInnerInf`.
3. **$L^\infty$ and $L^1$ inner problems, Saturate with Preference, and Online TR weights**:
   `linfDroInnerObj` (via Mathlib `dist`), `l1DroInnerObj` (via `StarCone.l1Dist`),
   `saturateTruncObj`, `saturateMidpoint`, `saturateStep`, `saturateWithPref` (instantiated via
   `Optimization.greedyCoverSet`), and `onlineGeomWeights`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v3`):
  * Section 2 (Definitions 1–6, `L120–165`): `Optimization.contractSetFn`, `marginalReturn`,
    `IsNormalizedSetFn`, `TauCeti.IsSubmodular`, `Optimization.weakSubmodularTriples`, `wsc`,
    `IsWeakSubmodular`.
  * Section 3 (`\eqref{eq:infty-norm}`, `\eqref{eq:saturate-w-pref}`, Algorithm 1, `L181–229`):
    `dist`, `StarCone.l1Dist`, `linfDroInnerObj`, `l1DroInnerObj`, `saturateTruncObj`,
    `saturateMidpoint`, `saturateStep`, `saturateWithPref`.
  * Section 4 (`\eqref{eq:novel-objective}`, `\eqref{eq:optmalPi}`, `G`, Theorem 2, `L288–437`):
    `klInnerObj`, `klInnerLagrangian`, `gibbsDist`, `robustObj`, `robustAtomSum`, `outerLogFn`,
    `hardKlLagrangian`, `hardKlDualObj`, `hardKlInnerInf`.
  * Section 5 (`L628–643`): `onlineObjSum`, `onlineGeomWeights`.

## Formalization Notes

* `saturateMidpoint` adopts the corrected midpoint `(kM + km) / 2` (while preserving the source
  formula `saturateWrongMidpoint = (kM - km) / 2` for explicit refutation in
  `ErrataAndCounterexamples.lean`).
* `onlineGeomWeights` normalizes the geometric window weights to sum to `1` matching `L631` (while
  preserving `onlinePaperWeights` from `L643` for explicit refutation).
-/

@[expose] public section

open scoped BigOperators ENNReal
open ProbabilityTheory Optimization

namespace Papers.arxiv_2404_03759

/-! ### Set-function normalization, weak-submodularity constant, and weak submodularity -/

section SetFunctionProperties

/-- A real-valued set function `f : Finset E → ℝ` is normalized if `f ∅ = 0`. -/
def IsNormalizedSetFn {E : Type*} (f : Finset E → ℝ) : Prop :=
  f ∅ = 0

lemma isNormalizedSetFn_def {E : Type*} (f : Finset E → ℝ) :
    IsNormalizedSetFn f = (f ∅ = 0) := rfl

@[simp, grind =]
lemma isNormalizedSetFn_iff {E : Type*} {f : Finset E → ℝ} :
    IsNormalizedSetFn f ↔ f ∅ = 0 := Iff.rfl

variable {E : Type*} [DecidableEq E]

/-- Weak-submodularity constant `wsc f D : ℝ≥0∞` of a set function `f : Finset E → ℝ` relative to
ground pool `D` (Definition `\label{def:wsc}`), defined as the `Finset.sup` over
`Optimization.weakSubmodularTriples D` of `ofReal (Δ_f(e | T)) / ofReal (Δ_f(e | S))` in `ℝ≥0∞`.
-/
noncomputable def wsc (f : Finset E → ℝ) (D : Finset E) : ℝ≥0∞ :=
  (weakSubmodularTriples D).sup fun x ↦
    ENNReal.ofReal (marginalReturn f x.2.2 x.2.1) / ENNReal.ofReal (marginalReturn f x.2.2 x.1)

lemma wsc_def (f : Finset E → ℝ) (D : Finset E) :
    wsc f D = (weakSubmodularTriples D).sup fun x ↦
      ENNReal.ofReal (marginalReturn f x.2.2 x.2.1) /
        ENNReal.ofReal (marginalReturn f x.2.2 x.1) := rfl

@[simp]
lemma wsc_le_iff {f : Finset E → ℝ} {D : Finset E} {c : ℝ≥0∞} :
    wsc f D ≤ c ↔
      ∀ {S T : Finset E} {e : E},
        S ⊆ D → T ⊆ D → S ⊆ T → e ∈ D → e ∉ T →
          ENNReal.ofReal (marginalReturn f e T) / ENNReal.ofReal (marginalReturn f e S) ≤ c := by
  rw [wsc_def, Finset.sup_le_iff]
  constructor
  · intro h S T e _ hTD hST heD heT
    have hTD_ssub : T ⊂ D :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTD, fun hEq ↦ heT (hEq ▸ heD)⟩
    exact h (S, T, e)
      (mem_weakSubmodularTriples_iff.mpr ⟨hST, hTD_ssub, Finset.mem_sdiff.mpr ⟨heD, heT⟩⟩)
  · rintro h ⟨S, T, e⟩ hx
    rcases mem_weakSubmodularTriples_iff.mp hx with ⟨hST, hTD, he⟩
    rcases Finset.mem_sdiff.mp he with ⟨heD, heT⟩
    exact h (hST.trans hTD.subset) hTD.subset hST heD heT

/-- A set function `f : Finset E → ℝ` is weak submodular on `D` if it is monotone nondecreasing
and has finite weak-submodularity constant `wsc f D < ⊤` (Definition `\label{def:weaksubmod}`). -/
def IsWeakSubmodular (f : Finset E → ℝ) (D : Finset E) : Prop :=
  Monotone f ∧ wsc f D < ⊤

lemma isWeakSubmodular_def (f : Finset E → ℝ) (D : Finset E) :
    IsWeakSubmodular f D = (Monotone f ∧ wsc f D < ⊤) := rfl

@[simp, grind =]
lemma isWeakSubmodular_iff {f : Finset E → ℝ} {D : Finset E} :
    IsWeakSubmodular f D ↔ Monotone f ∧ wsc f D < ⊤ := Iff.rfl

end SetFunctionProperties

/-! ### Multi-task KL-regularized DRO, Gibbs optimizer, and outer composition -/

section MultiTaskKLDefs

variable {ι E : Type*}

/-- Inner KL-regularized distributionally robust expectation
`∑ i, P i * f i S + λ * finKlDiv P Q` (`\eqref{eq:novel-objective}`). -/
noncomputable def klInnerObj [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) : ℝ :=
  (∑ i : ι, P i * f i S) + lam * finKlDiv P Q

lemma klInnerObj_def [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    klInnerObj f Q P lam S = (∑ i : ι, P i * f i S) + lam * finKlDiv P Q := rfl

@[simp, grind =]
lemma klInnerObj_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    klInnerObj f Q P lam S = (∑ i : ι, P i * f i S) + lam * finKlDiv P Q := rfl

/-- Inner Lagrangian `ℒ(P, S, μ) = ∑ i, P i * f i S + λ * D_KL(P ‖ Q) + μ * ∑ i, P i - μ`
from Section 4 of `arXiv:2404.03759v3`. -/
noncomputable def klInnerLagrangian [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam mu : ℝ) (S : Finset E) : ℝ :=
  (∑ i : ι, P i * f i S) + lam * finKlDiv P Q + mu * (∑ i : ι, P i) - mu

lemma klInnerLagrangian_def [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam mu : ℝ) (S : Finset E) :
    klInnerLagrangian f Q P lam mu S =
      (∑ i : ι, P i * f i S) + lam * finKlDiv P Q + mu * (∑ i : ι, P i) - mu := rfl

@[simp, grind =]
lemma klInnerLagrangian_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam mu : ℝ) (S : Finset E) :
    klInnerLagrangian f Q P lam mu S =
      (∑ i : ι, P i * f i S) + lam * finKlDiv P Q + mu * (∑ i : ι, P i) - mu := rfl

/-- Closed-form Gibbs optimizer `P*(lam, S)` (`\eqref{eq:optmalPi}`):
`Q i * exp (-f i S / lam) / ∑ j, Q j * exp (-f j S / lam)`. -/
noncomputable def gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) (i : ι) : ℝ :=
  Q i * Real.exp (-f i S / lam) / ∑ j : ι, Q j * Real.exp (-f j S / lam)

lemma gibbsDist_def [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    gibbsDist f Q lam S = fun i ↦
      Q i * Real.exp (-f i S / lam) / ∑ j : ι, Q j * Real.exp (-f j S / lam) := rfl

@[simp, grind =]
lemma gibbsDist_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) (i : ι) :
    gibbsDist f Q lam S i =
      Q i * Real.exp (-f i S / lam) / ∑ j : ι, Q j * Real.exp (-f j S / lam) := rfl

/-- Dualized robust set objective `G(S) = -λ * log (∑ i, Q i * exp (-f i S / λ))`
(`\eqref{eq:novel-clean}`). -/
noncomputable def robustObj [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) : ℝ :=
  -lam * Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam))

lemma robustObj_def [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    robustObj f Q lam S = -lam * Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) := rfl

@[simp, grind =]
lemma robustObj_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    robustObj f Q lam S = -lam * Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) := rfl

/-- Inner normalized submodular sum `h(S) = ∑ i, Q i * (1 - exp (-f i S / λ))` from Theorem 2. -/
noncomputable def robustAtomSum [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) : ℝ :=
  ∑ i : ι, Q i * (1 - Real.exp (-f i S / lam))

lemma robustAtomSum_def [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    robustAtomSum f Q lam S = ∑ i : ι, Q i * (1 - Real.exp (-f i S / lam)) := rfl

@[simp, grind =]
lemma robustAtomSum_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    robustAtomSum f Q lam S = ∑ i : ι, Q i * (1 - Real.exp (-f i S / lam)) := rfl

/-- Monotone increasing convex outer function `g(x) = -λ * log (1 - x)` from Theorem 2. -/
noncomputable def outerLogFn (lam x : ℝ) : ℝ :=
  -lam * Real.log (1 - x)

lemma outerLogFn_def (lam x : ℝ) :
    outerLogFn lam x = -lam * Real.log (1 - x) := rfl

@[simp, grind =]
lemma outerLogFn_apply (lam x : ℝ) :
    outerLogFn lam x = -lam * Real.log (1 - x) := rfl

/-- True Lagrangian `ℒ̃(P, S, λ) = ∑ i, P i * f i S + λ * D_KL(P ‖ Q) - λ * R` of the
hard-constrained inner problem (`\eqref{eq:trueLagrange}`). -/
noncomputable def hardKlLagrangian [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam R : ℝ) (S : Finset E) : ℝ :=
  klInnerObj f Q P lam S - lam * R

lemma hardKlLagrangian_def [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam R : ℝ) (S : Finset E) :
    hardKlLagrangian f Q P lam R S = klInnerObj f Q P lam S - lam * R := rfl

@[simp, grind =]
lemma hardKlLagrangian_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam R : ℝ) (S : Finset E) :
    hardKlLagrangian f Q P lam R S = klInnerObj f Q P lam S - lam * R := rfl

/-- Dual objective `G̃(S, λ) = robustObj f Q lam S - lam * R` maximized over `lam ≥ 0` in
`\eqref{eq:isconcave}`. -/
noncomputable def hardKlDualObj [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (R : ℝ) (S : Finset E) (lam : ℝ) : ℝ :=
  robustObj f Q lam S - lam * R

lemma hardKlDualObj_def [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (R : ℝ) (S : Finset E) (lam : ℝ) :
    hardKlDualObj f Q R S lam = robustObj f Q lam S - lam * R := rfl

@[simp, grind =]
lemma hardKlDualObj_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (R : ℝ) (S : Finset E) (lam : ℝ) :
    hardKlDualObj f Q R S lam = robustObj f Q lam S - lam * R := rfl

/-- Derivative/stationarity residual `∂_{λ} G̃(S, λ)` appearing on the LHS of
`\eqref{eq:therelation}`:
`(∑ i, Q i * exp (-f i S / lam) * f i S) / (lam * ∑ i, Q i * exp (-f i S / lam)) +
  log (∑ i, Q i * exp (-f i S / lam)) + R`. -/
noncomputable def hardKlDualDeriv [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (R : ℝ) (S : Finset E) (lam : ℝ) : ℝ :=
  (∑ i : ι, Q i * Real.exp (-f i S / lam) * f i S) /
      (lam * ∑ i : ι, Q i * Real.exp (-f i S / lam)) +
    Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) + R

lemma hardKlDualDeriv_def [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (R : ℝ) (S : Finset E) (lam : ℝ) :
    hardKlDualDeriv f Q R S lam =
      (∑ i : ι, Q i * Real.exp (-f i S / lam) * f i S) /
          (lam * ∑ i : ι, Q i * Real.exp (-f i S / lam)) +
        Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) + R := rfl

/-- Hard-constrained KL DRO inner value `inf_{P ∈ finKlAmbiguitySet Q R} ∑ i, P i * f i S`
from `\eqref{novel-robust}`. -/
noncomputable def hardKlInnerInf [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (R : ℝ) (S : Finset E) : ℝ :=
  sInf ((fun P : ι → ℝ ↦ ∑ i : ι, P i * f i S) '' finKlAmbiguitySet Q R)

lemma hardKlInnerInf_def [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (R : ℝ) (S : Finset E) :
    hardKlInnerInf f Q R S =
      sInf ((fun P : ι → ℝ ↦ ∑ i : ι, P i * f i S) '' finKlAmbiguitySet Q R) := rfl

end MultiTaskKLDefs

namespace StarCone

/-- `L^1` distance `∑ i, |P i - Q i|` on real-valued functions over a finite index type. -/
noncomputable def l1Dist {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  ∑ i : ι, |P i - Q i|

lemma l1Dist_eq_sum {ι : Type*} [Fintype ι] (P Q : ι → ℝ) :
    l1Dist P Q = ∑ i : ι, |P i - Q i| := rfl

lemma l1Dist_nonneg {ι : Type*} [Fintype ι] (P Q : ι → ℝ) :
    0 ≤ l1Dist P Q :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (P i - Q i)

end StarCone

/-! ### $L^p$ DRO inner objectives, Saturate with Preference, and Online weights -/

section LpAndAlgorithms

variable {ι E : Type*}

/-- `L^∞`-regularized DRO inner objective (`\eqref{eq:infty-norm}`):
`∑ i, P i * f i S + lam * dist P Q` using the canonical `L^∞` product metric on `ι → ℝ`. -/
noncomputable def linfDroInnerObj [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) : ℝ :=
  (∑ i : ι, P i * f i S) + lam * dist P Q

lemma linfDroInnerObj_def [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    linfDroInnerObj f Q P lam S = (∑ i : ι, P i * f i S) + lam * dist P Q := rfl

@[simp, grind =]
lemma linfDroInnerObj_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    linfDroInnerObj f Q P lam S = (∑ i : ι, P i * f i S) + lam * dist P Q := rfl

/-- `L^1`-regularized DRO inner objective (Section 3, `L205`):
`∑ i, P i * f i S + lam * StarCone.l1Dist P Q`. -/
noncomputable def l1DroInnerObj [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) : ℝ :=
  (∑ i : ι, P i * f i S) + lam * StarCone.l1Dist P Q

lemma l1DroInnerObj_def [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    l1DroInnerObj f Q P lam S = (∑ i : ι, P i * f i S) + lam * StarCone.l1Dist P Q := rfl

@[simp, grind =]
lemma l1DroInnerObj_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    (lam : ℝ) (S : Finset E) :
    l1DroInnerObj f Q P lam S = (∑ i : ι, P i * f i S) + lam * StarCone.l1Dist P Q := rfl

/-- Average truncated preference objective `f̄_{(k)}(X)` in Line 6 of Algorithm 1:
`(Fintype.card ι : ℝ)⁻¹ * ∑ i, min (f i X - lam * Q i) k`. -/
noncomputable def saturateTruncObj [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam k : ℝ) (X : Finset E) : ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, min (f i X - lam * Q i) k

lemma saturateTruncObj_def [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam k : ℝ) (X : Finset E) :
    saturateTruncObj f Q lam k X =
      ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, min (f i X - lam * Q i) k := rfl

@[simp, grind =]
lemma saturateTruncObj_apply [Fintype ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ)
    (lam k : ℝ) (X : Finset E) :
    saturateTruncObj f Q lam k X =
      ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, min (f i X - lam * Q i) k := rfl

/-- Corrected binary-search midpoint `(km + kM) / 2` for Algorithm 1. -/
noncomputable def saturateMidpoint (km kM : ℝ) : ℝ :=
  (km + kM) / 2

lemma saturateMidpoint_def (km kM : ℝ) :
    saturateMidpoint km kM = (km + kM) / 2 := rfl

/-- Literal midpoint expression `(kM - km) / 2` printed on Line 5 of Algorithm 1
(`main.tex:216`, recorded for explicit counterexample analysis in
`ErrataAndCounterexamples.lean`). -/
noncomputable def saturateWrongMidpoint (km kM : ℝ) : ℝ :=
  (kM - km) / 2

lemma saturateWrongMidpoint_def (km kM : ℝ) :
    saturateWrongMidpoint km kM = (kM - km) / 2 := rfl

/-- One binary-search step of `Saturate with Preference` (Algorithm 1, Line 7) using
`Optimization.greedyCoverSet (saturateTruncObj f Q lam k) (fun _ ↦ 1) k` as `Greedy(f̄_{(k)}, k)`
and threshold budget `cardCap : ℝ` (representing `α * K`), updating state `(km, kM, S)`. -/
noncomputable def saturateStep [Fintype ι] [Fintype E] [DecidableEq E]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ)
    (st : ℝ × ℝ × Finset E) : ℝ × ℝ × Finset E :=
  let km := st.1
  let kM := st.2.1
  let S := st.2.2
  let k := saturateMidpoint km kM
  let S_hat := greedyCoverSet (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k
  if (S_hat.card : ℝ) > cardCap then (km, k, S) else (k, kM, S_hat)

lemma saturateStep_def [Fintype ι] [Fintype E] [DecidableEq E]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ) (st : ℝ × ℝ × Finset E) :
    saturateStep f Q lam cardCap st =
      let k := saturateMidpoint st.1 st.2.1
      let S_hat := greedyCoverSet (saturateTruncObj f Q lam k) (fun _ : E ↦ (1 : ℝ)) k
      if (S_hat.card : ℝ) > cardCap then (st.1, k, st.2.2) else (k, st.2.1, S_hat) := rfl

/-- Finite-step iteration of `Saturate with Preference` (repaired Algorithm 1) for `n`
binary-search steps from initial interval `[0, min_i (f i Finset.univ - lam * Q i)]` and `S = ∅`.
-/
noncomputable def saturateWithPref [Fintype ι] [Nonempty ι] [Fintype E] [DecidableEq E]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ) : ℕ → ℝ × ℝ × Finset E
  | 0 =>
      (0, Finset.univ.inf' Finset.univ_nonempty fun i ↦ f i Finset.univ - lam * Q i, ∅)
  | n + 1 =>
      let st := saturateWithPref f Q lam cardCap n
      if st.2.1 - st.1 ≥ ((Fintype.card ι : ℝ)⁻¹) then
        saturateStep f Q lam cardCap st
      else
        st

lemma saturateWithPref_zero [Fintype ι] [Nonempty ι] [Fintype E] [DecidableEq E]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ) :
    saturateWithPref f Q lam cardCap 0 =
      (0, Finset.univ.inf' Finset.univ_nonempty fun i ↦ f i Finset.univ - lam * Q i, ∅) := rfl

lemma saturateWithPref_succ [Fintype ι] [Nonempty ι] [Fintype E] [DecidableEq E]
    (f : ι → Finset E → ℝ) (Q : ι → ℝ) (lam cardCap : ℝ) (n : ℕ) :
    saturateWithPref f Q lam cardCap (n + 1) =
      let st := saturateWithPref f Q lam cardCap n
      if st.2.1 - st.1 ≥ ((Fintype.card ι : ℝ)⁻¹) then
        saturateStep f Q lam cardCap st
      else
        st := rfl

/-- Online time-window weighted objective from Section 5 (`L631` with 1-based time index
`t = i.val + 1 ∈ {1, ..., tw}`):
`γ ^ tw * f 0 S + (1 - γ) * ∑ i : Fin tw, γ ^ (tw - (i.val + 1)) * f i S`. -/
noncomputable def onlineObjSum (tw : ℕ) [NeZero tw] (f : Fin tw → Finset E → ℝ)
    (gamma : ℝ) (S : Finset E) : ℝ :=
  gamma ^ tw * f ⟨0, Nat.pos_of_ne_zero (NeZero.ne tw)⟩ S +
    (1 - gamma) * ∑ t : Fin tw, gamma ^ (tw - (t.val + 1)) * f t S

lemma onlineObjSum_def (tw : ℕ) [NeZero tw] (f : Fin tw → Finset E → ℝ)
    (gamma : ℝ) (S : Finset E) :
    onlineObjSum tw f gamma S =
      gamma ^ tw * f ⟨0, Nat.pos_of_ne_zero (NeZero.ne tw)⟩ S +
        (1 - gamma) * ∑ t : Fin tw, gamma ^ (tw - (t.val + 1)) * f t S := rfl

/-- Corrected normalized geometric weights matching `onlineObjSum` (`L631`) on `Fin tw`,
assigning `γ ^ tw + (1 - γ) * γ ^ (tw - 1) = γ ^ (tw - 1)` to `t = 0` and `(1 - γ) * γ ^ (tw -
(t + 1))` to `t ≥ 1`. Sums identically to `1` for `[NeZero tw]`. -/
noncomputable def onlineGeomWeights (tw : ℕ) (gamma : ℝ) (t : Fin tw) : ℝ :=
  if t.val = 0 then gamma ^ (tw - 1) else (1 - gamma) * gamma ^ (tw - (t.val + 1))

lemma onlineGeomWeights_def (tw : ℕ) (gamma : ℝ) (t : Fin tw) :
    onlineGeomWeights tw gamma t =
      if t.val = 0 then gamma ^ (tw - 1) else (1 - gamma) * gamma ^ (tw - (t.val + 1)) := rfl

@[simp, grind =]
lemma onlineGeomWeights_apply (tw : ℕ) (gamma : ℝ) (t : Fin tw) :
    onlineGeomWeights tw gamma t =
      if t.val = 0 then gamma ^ (tw - 1) else (1 - gamma) * gamma ^ (tw - (t.val + 1)) := rfl

/-- Literal weight vector `Γ = ((1 - γ) γ^{t_w - 1}, ..., (1 - γ))` written at `L643`
of `main.tex`, preserved for counterexample analysis in `ErrataAndCounterexamples.lean`. -/
noncomputable def onlinePaperWeights (tw : ℕ) (gamma : ℝ) (t : Fin tw) : ℝ :=
  (1 - gamma) * gamma ^ (tw - (t.val + 1))

lemma onlinePaperWeights_def (tw : ℕ) (gamma : ℝ) (t : Fin tw) :
    onlinePaperWeights tw gamma t = (1 - gamma) * gamma ^ (tw - (t.val + 1)) := rfl

end LpAndAlgorithms

end Papers.arxiv_2404_03759
