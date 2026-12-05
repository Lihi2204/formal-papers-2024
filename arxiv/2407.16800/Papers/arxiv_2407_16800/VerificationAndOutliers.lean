module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pallage, Antoine Lesage-Landry,
   "Wasserstein Distributionally Robust Shallow Convex Neural Networks", arXiv:2407.16800 (v1),
   https://arxiv.org/abs/2407.16800. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16800.Defs
public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.MeasureTheory.OptimalTransport.SlicedWasserstein
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Post-Training MICP Stability Certification and Sliced-Wasserstein Outlier Generation

Formalization of Sections 6 and 7 of `arXiv:2407.16800v1`:
1. **Local `ε`-stability and MICP certification (`Section 6`)**: `ValidPerturbationPair`,
   `epsStability`, Big-$M$ branch/epigraph predicates `SatisfiesBranchBigM`, `SatisfiesAbsBigM`,
   `MICPBaseFeasible`, `MICPLinearizedFeasible`, optimal values `micpBaseOptVal` and
   `micpLinearizedOptVal`, continuous-slice convexity, `α`-linearization exactness, conservative
   soundness, exactness away from boundaries and under strict margin `SatisfiesMarginBranchBigM`,
   and a planar boundary counterexample (`epsStability = 1 / 4 < 1 = micpBaseOptVal`).
2. **Sliced-Wasserstein outlier generation (`Section 7`)**: `innerProj`,
   `mcSlicedWassersteinEDist` (finite-average `t`-th power formula and pseudometric laws), and
   empirical acceptance set `swOutlierStepSet` (in-distribution rejection, threshold antitonicity,
   and unconstrained existence).

## Main declarations

- `Papers.arxiv_2407_16800.ValidPerturbationPair`, `Papers.arxiv_2407_16800.epsStability`,
  `Papers.arxiv_2407_16800.epsStability_le_of_lipschitzWith`
- `Papers.arxiv_2407_16800.SatisfiesBranchBigM`, `Papers.arxiv_2407_16800.MICPBaseFeasible`,
  `Papers.arxiv_2407_16800.MICPLinearizedFeasible`, `Papers.arxiv_2407_16800.micpBaseOptVal`,
  `Papers.arxiv_2407_16800.micpLinearizedOptVal`,
  `Papers.arxiv_2407_16800.convex_micpLinearizedContinuousSlice`,
  `Papers.arxiv_2407_16800.micpLinearizedOptVal_eq_micpBaseOptVal`,
  `Papers.arxiv_2407_16800.epsStability_scnnPredict_le_micpBaseOptVal`,
  `Papers.arxiv_2407_16800.epsStability_scnnPredict_le_micpLinearizedOptVal`,
  `Papers.arxiv_2407_16800.satisfiesBranchBigM_unique_of_inner_ne_zero`,
  `Papers.arxiv_2407_16800.micpLinearizedOptVal_eq_epsStability_of_inner_ne_zero`,
  `Papers.arxiv_2407_16800.SatisfiesMarginBranchBigM`,
  `Papers.arxiv_2407_16800.micpMarginOptVal_eq_epsStability`,
  `Papers.arxiv_2407_16800.ceWeights_coneFeasible_and_optimal`,
  `Papers.arxiv_2407_16800.ceEpsStability_eq_one_fourth`,
  `Papers.arxiv_2407_16800.ceMicpOptVal_eq_one`,
  `Papers.arxiv_2407_16800.ceEpsStability_lt_micpOptVal`
- `Papers.arxiv_2407_16800.innerProj`, `Papers.arxiv_2407_16800.mcSlicedWassersteinEDist`,
  `Papers.arxiv_2407_16800.mcSlicedWassersteinEDist_rpow`,
  `Papers.arxiv_2407_16800.refWithOutliers`, `Papers.arxiv_2407_16800.candWithOutliers`,
  `Papers.arxiv_2407_16800.swOutlierStepSet`,
  `Papers.arxiv_2407_16800.zExtra_notMem_swOutlierStepSet`,
  `Papers.arxiv_2407_16800.swOutlierStepSet_antitone_threshold`,
  `Papers.arxiv_2407_16800.swOutlierStepSet_univ_nonempty`

## Source correspondence & errata

`main.tex` (`arXiv:2407.16800v1`), Section 6 (`main.tex:683–736`,
Proposition 5) and Section 7 (`main.tex:737–755`). In `(25)` (`main.tex:706`), `\eta` denotes
`\eta_i`; on `⟪x, s_i⟫ = 0`, `-M(1 - γ_i) ≤ ⟪x, s_i⟫ ≤ M γ_i` admits `γ_i ∈ {0, 1}` while
`scnnPredict` fixes `𝟙(⟪x, s_i⟫ ≥ 0) = 1`, yielding a conservative bound in general and a strict
gap on boundary-meeting domains (`ceEpsStability_lt_micpOptVal`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2407_16800

open MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### 1. Local `ε`-stability (`main.tex:685, 715–716`) -/

section EpsStability

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))}

/-- Admissible input-perturbation pair `(x, ε)` with `x ∈ 𝒳`, `x ∈ Ξ`, `ε ∈ ℰ`, `x + ε ∈ 𝒳`. -/
def ValidPerturbationPair (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d)))
    (x ε : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ∈ 𝒳 ∧ x ∈ Ξ ∧ ε ∈ ℰ ∧ x + ε ∈ 𝒳

@[simp] theorem validPerturbationPair_iff {x ε : EuclideanSpace ℝ (Fin d)} :
    ValidPerturbationPair 𝒳 Ξ ℰ x ε ↔ x ∈ 𝒳 ∧ x ∈ Ξ ∧ ε ∈ ℰ ∧ x + ε ∈ 𝒳 := by rfl

/-- Output deviations `|f x - f (x + ε)|` over valid perturbation pairs (`main.tex:685`). -/
def epsStabilitySet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ |f p.1 - f (p.1 + p.2)|) ''
    {p | ValidPerturbationPair 𝒳 Ξ ℰ p.1 p.2}

lemma epsStabilitySet_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) :
    epsStabilitySet f 𝒳 Ξ ℰ = (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |f p.1 - f (p.1 + p.2)|) '' {p | ValidPerturbationPair 𝒳 Ξ ℰ p.1 p.2} := by rfl

@[simp] theorem mem_epsStabilitySet_iff {v : ℝ} :
    v ∈ epsStabilitySet f 𝒳 Ξ ℰ ↔
      ∃ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε ∧ |f x - f (x + ε)| = v := by
  simp [epsStabilitySet, Prod.exists]

/-- Worst-case local `ε`-stability `L_ε = sup |f x - f (x + ε)|` (`main.tex:685`). -/
def epsStability (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) : ℝ := sSup (epsStabilitySet f 𝒳 Ξ ℰ)

lemma epsStability_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) :
    epsStability f 𝒳 Ξ ℰ = sSup (epsStabilitySet f 𝒳 Ξ ℰ) := by rfl

/-- Non-emptiness of `epsStabilitySet` from existence of a valid perturbation pair. -/
theorem epsStabilitySet_nonempty (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ∃ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε) : (epsStabilitySet f 𝒳 Ξ ℰ).Nonempty :=
  let ⟨x, ε, hxε⟩ := h; ⟨|f x - f (x + ε)|, mem_epsStabilitySet_iff.mpr ⟨x, ε, hxε, rfl⟩⟩

/-- Pointwise bound `|f x| ≤ B` on `𝒳` implies `BddAbove (epsStabilitySet f 𝒳 Ξ ℰ)`. -/
theorem bddAbove_epsStabilitySet_of_bound {B : ℝ} (hf : ∀ x ∈ 𝒳, |f x| ≤ B) :
    BddAbove (epsStabilitySet f 𝒳 Ξ ℰ) :=
  ⟨2 * B, fun _ ⟨⟨x, ε⟩, hxε, hv⟩ ↦ by
    subst hv; linarith [abs_sub (f x) (f (x + ε)), hf x hxε.1, hf (x + ε) hxε.2.2.2]⟩

private lemma abs_sub_le_of_lipschitzWith {K : NNReal} {r : ℝ} (hf : LipschitzWith K f)
    {x ε : EuclideanSpace ℝ (Fin d)} (hε : ‖ε‖ ≤ r) : |f x - f (x + ε)| ≤ (K : ℝ) * r :=
  calc |f x - f (x + ε)| = dist (f x) (f (x + ε)) := (Real.dist_eq _ _).symm
    _ ≤ (K : ℝ) * dist x (x + ε) := hf.dist_le_mul x (x + ε)
    _ = (K : ℝ) * ‖ε‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    _ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hε K.coe_nonneg

/-- Global `K`-Lipschitz continuity and bounded perturbations imply `BddAbove`. -/
theorem bddAbove_epsStabilitySet_of_lipschitzWith {K : NNReal} {r : ℝ}
    (hf : LipschitzWith K f) (hℰ : ∀ ε ∈ ℰ, ‖ε‖ ≤ r) : BddAbove (epsStabilitySet f 𝒳 Ξ ℰ) :=
  ⟨(K : ℝ) * r, fun _ ⟨⟨_, ε⟩, hxε, hv⟩ ↦ hv ▸ abs_sub_le_of_lipschitzWith hf (hℰ ε hxε.2.2.1)⟩

/-- Every valid perturbation pair bounds `epsStability` from below when bounded above. -/
theorem le_epsStability {x ε : EuclideanSpace ℝ (Fin d)}
    (hbdd : BddAbove (epsStabilitySet f 𝒳 Ξ ℰ)) (hxε : ValidPerturbationPair 𝒳 Ξ ℰ x ε) :
    |f x - f (x + ε)| ≤ epsStability f 𝒳 Ξ ℰ :=
  le_csSup hbdd (mem_epsStabilitySet_iff.mpr ⟨x, ε, hxε, rfl⟩)

/-- Non-negativity of `epsStability` when feasible and bounded above. -/
theorem epsStability_nonneg (hne : ∃ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε)
    (hbdd : BddAbove (epsStabilitySet f 𝒳 Ξ ℰ)) : 0 ≤ epsStability f 𝒳 Ξ ℰ :=
  let ⟨_, _, hxε⟩ := hne; (abs_nonneg _).trans (le_epsStability hbdd hxε)

/-- Monotonicity of `epsStability` with respect to perturbation-set inclusion `ℰ₁ ⊆ ℰ₂`. -/
theorem epsStability_mono_perturbation {ℰ₁ ℰ₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : ℰ₁ ⊆ ℰ₂)
    (hne : ∃ x ε, ValidPerturbationPair 𝒳 Ξ ℰ₁ x ε)
    (hbdd : BddAbove (epsStabilitySet f 𝒳 Ξ ℰ₂)) :
    epsStability f 𝒳 Ξ ℰ₁ ≤ epsStability f 𝒳 Ξ ℰ₂ :=
  csSup_le_csSup hbdd (epsStabilitySet_nonempty f hne) fun _ ⟨⟨x, ε⟩, hxε, hv⟩ ↦
    ⟨(x, ε), ⟨hxε.1, hxε.2.1, hsub hxε.2.2.1, hxε.2.2.2⟩, hv⟩

/-- Local-to-global Lipschitz bound (`main.tex:684–686`): `epsStability f 𝒳 Ξ ℰ ≤ K * r`. -/
theorem epsStability_le_of_lipschitzWith {K : NNReal} {r : ℝ} (hf : LipschitzWith K f)
    (hℰ : ∀ ε ∈ ℰ, ‖ε‖ ≤ r) (hne : ∃ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε) :
    epsStability f 𝒳 Ξ ℰ ≤ (K : ℝ) * r :=
  csSup_le (epsStabilitySet_nonempty f hne) fun _ ⟨⟨_, ε⟩, hxε, hv⟩ ↦
    hv ▸ abs_sub_le_of_lipschitzWith hf (hℰ ε hxε.2.2.1)

end EpsStability

/-! ### 2. MICP certification formulations and structural theorems (`main.tex:693–733`) -/

section MICPCertification

variable {P d : ℕ}

/-- Single-branch Big-$M$ SCNN activation constraints (`main.tex:694–702, 703–712`). -/
def SatisfiesBranchBigM (ν ω S : Fin P → EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin P) ℝ)
    (γ : Fin P → ℝ) (ŷ : ℝ) : Prop :=
  ŷ = dotProduct (scnnFeatureWeight ν ω) (pairBlockVec (colVec A) (colVec A)) ∧
  (∀ i, ⟪x, S i⟫_ℝ ≤ M * γ i) ∧ (∀ i, -M * (1 - γ i) ≤ ⟪x, S i⟫_ℝ) ∧
  (∀ i k, x k ≤ A k i + M * (1 - γ i)) ∧ (∀ i k, A k i - M * (1 - γ i) ≤ x k) ∧
  (∀ i k, A k i ≤ M * γ i) ∧ (∀ i k, -M * γ i ≤ A k i) ∧ (∀ i, Optimization.IsBinary (γ i))

@[simp] theorem satisfiesBranchBigM_iff {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin P) ℝ} {γ : Fin P → ℝ} {ŷ : ℝ} :
    SatisfiesBranchBigM ν ω S M x A γ ŷ ↔
      ŷ = dotProduct (scnnFeatureWeight ν ω) (pairBlockVec (colVec A) (colVec A)) ∧
      (∀ i, ⟪x, S i⟫_ℝ ≤ M * γ i) ∧ (∀ i, -M * (1 - γ i) ≤ ⟪x, S i⟫_ℝ) ∧
      (∀ i k, x k ≤ A k i + M * (1 - γ i)) ∧ (∀ i k, A k i - M * (1 - γ i) ≤ x k) ∧
      (∀ i k, A k i ≤ M * γ i) ∧ (∀ i k, -M * γ i ≤ A k i) ∧
      (∀ i, Optimization.IsBinary (γ i)) := by rfl

/-- Auxiliary Big-$M$ linearization of `α = |ŷ - ŷ_ε|` via binary `ζ` (`main.tex:725–731`). -/
def SatisfiesAbsBigM (M ŷ ŷ_ε ζ α : ℝ) : Prop :=
  ŷ_ε - ŷ ≤ M * ζ ∧ M * (ζ - 1) ≤ ŷ_ε - ŷ ∧
  α ≤ ŷ_ε - ŷ + M * (1 - ζ) ∧ ŷ_ε - ŷ - M * (1 - ζ) ≤ α ∧
  α ≤ ŷ - ŷ_ε + M * ζ ∧ ŷ - ŷ_ε - M * ζ ≤ α ∧ Optimization.IsBinary ζ

@[simp] theorem satisfiesAbsBigM_iff {M ŷ ŷ_ε ζ α : ℝ} :
    SatisfiesAbsBigM M ŷ ŷ_ε ζ α ↔
      ŷ_ε - ŷ ≤ M * ζ ∧ M * (ζ - 1) ≤ ŷ_ε - ŷ ∧
      α ≤ ŷ_ε - ŷ + M * (1 - ζ) ∧ ŷ_ε - ŷ - M * (1 - ζ) ≤ α ∧
      α ≤ ŷ - ŷ_ε + M * ζ ∧ ŷ - ŷ_ε - M * ζ ≤ α ∧ Optimization.IsBinary ζ := by rfl

/-- Feasibility predicate of the base MICP certification problem (`main.tex:693–716`). -/
def MICPBaseFeasible (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) (x ε : EuclideanSpace ℝ (Fin d))
    (A B : Matrix (Fin d) (Fin P) ℝ) (γ η : Fin P → ℝ) (ŷ ŷ_ε : ℝ) : Prop :=
  ValidPerturbationPair 𝒳 Ξ ℰ x ε ∧
  SatisfiesBranchBigM ν ω S M x A γ ŷ ∧ SatisfiesBranchBigM ν ω S M (x + ε) B η ŷ_ε

@[simp] theorem micpBaseFeasible_iff {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    {𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ} {x ε : EuclideanSpace ℝ (Fin d)}
    {A B : Matrix (Fin d) (Fin P) ℝ} {γ η : Fin P → ℝ} {ŷ ŷ_ε : ℝ} :
    MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε ↔
      ValidPerturbationPair 𝒳 Ξ ℰ x ε ∧
      SatisfiesBranchBigM ν ω S M x A γ ŷ ∧ SatisfiesBranchBigM ν ω S M (x + ε) B η ŷ_ε := by rfl

/-- Feasibility predicate of the linearized MICP certification problem (`main.tex:724–732`). -/
def MICPLinearizedFeasible (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) (x ε : EuclideanSpace ℝ (Fin d))
    (A B : Matrix (Fin d) (Fin P) ℝ) (γ η : Fin P → ℝ) (ŷ ŷ_ε ζ α : ℝ) : Prop :=
  MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε ∧ SatisfiesAbsBigM M ŷ ŷ_ε ζ α

@[simp] theorem micpLinearizedFeasible_iff {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    {𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ} {x ε : EuclideanSpace ℝ (Fin d)}
    {A B : Matrix (Fin d) (Fin P) ℝ} {γ η : Fin P → ℝ} {ŷ ŷ_ε ζ α : ℝ} :
    MICPLinearizedFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε ζ α ↔
      MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε ∧ SatisfiesAbsBigM M ŷ ŷ_ε ζ α := by rfl

/-- Attainable objective set `{|ŷ - ŷ_ε|}` of `MICPBaseFeasible` (`main.tex:693`). -/
def micpBaseObjSet (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) : Set ℝ :=
  {v | ∃ x ε A B γ η ŷ ŷ_ε, MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε ∧ v = |ŷ - ŷ_ε|}

/-- Optimal value `sup |ŷ - ŷ_ε|` of the base MICP certification problem (`main.tex:693`). -/
def micpBaseOptVal (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) : ℝ := sSup (micpBaseObjSet ν ω S 𝒳 Ξ ℰ M)

lemma micpBaseOptVal_def (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) :
    micpBaseOptVal ν ω S 𝒳 Ξ ℰ M = sSup (micpBaseObjSet ν ω S 𝒳 Ξ ℰ M) := by rfl

/-- Attainable objective set `{α}` of `MICPLinearizedFeasible` (`main.tex:724`). -/
def micpLinearizedObjSet (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) : Set ℝ :=
  {α | ∃ x ε A B γ η ŷ ŷ_ε ζ, MICPLinearizedFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε ζ α}

/-- Optimal value `sup α` of the linearized MICP certification problem (`main.tex:724`). -/
def micpLinearizedOptVal (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) : ℝ :=
  sSup (micpLinearizedObjSet ν ω S 𝒳 Ξ ℰ M)

lemma micpLinearizedOptVal_def (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) :
    micpLinearizedOptVal ν ω S 𝒳 Ξ ℰ M = sSup (micpLinearizedObjSet ν ω S 𝒳 Ξ ℰ M) := by rfl

section MICPTheorems

variable {𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ}

private lemma convex_comb_le {a b x₁ x₂ u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ u) (h₂ : x₂ ≤ u) : a * x₁ + b * x₂ ≤ u :=
  calc a * x₁ + b * x₂ ≤ a * u + b * u :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = u := by linear_combination u * hab

private lemma convex_comb_ge {a b x₁ x₂ l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : l ≤ x₁) (h₂ : l ≤ x₂) : l ≤ a * x₁ + b * x₂ :=
  calc l = a * l + b * l := by linear_combination -l * hab
    _ ≤ a * x₁ + b * x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

private lemma satisfiesBranchBigM_convex_comb {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {A₁ A₂ : Matrix (Fin d) (Fin P) ℝ} {γ : Fin P → ℝ}
    {ŷ₁ ŷ₂ a b : ℝ} (h₁ : SatisfiesBranchBigM ν ω S M x₁ A₁ γ ŷ₁)
    (h₂ : SatisfiesBranchBigM ν ω S M x₂ A₂ γ ŷ₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    SatisfiesBranchBigM ν ω S M (a • x₁ + b • x₂) (a • A₁ + b • A₂) γ (a * ŷ₁ + b * ŷ₂) := by
  rcases h₁ with ⟨hŷ₁, hsU₁, hsL₁, hxU₁, hxL₁, hAU₁, hAL₁, hbin⟩
  rcases h₂ with ⟨hŷ₂, hsU₂, hsL₂, hxU₂, hxL₂, hAU₂, hAL₂, _⟩
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_,
    fun i k ↦ ?_, fun i k ↦ ?_, hbin⟩
  · rw [hŷ₁, hŷ₂, scnnFeatureWeight_def, dotProduct_pairBlockVec, dotProduct_pairBlockVec,
      dotProduct_pairBlockVec]
    simp only [colVec_add, colVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  · rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]
    exact convex_comb_le ha hb hab (hsU₁ i) (hsU₂ i)
  · rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]
    exact convex_comb_ge ha hb hab (hsL₁ i) (hsL₂ i)
  · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hxU₁ i k) ha)
      (mul_le_mul_of_nonneg_left (hxU₂ i k) hb)
    linear_combination h + M * (1 - γ i) * hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hxL₁ i k) ha)
      (mul_le_mul_of_nonneg_left (hxL₂ i k) hb)
    linear_combination h + M * (1 - γ i) * hab
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact convex_comb_le ha hb hab (hAU₁ i k) (hAU₂ i k)
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact convex_comb_ge ha hb hab (hAL₁ i k) (hAL₂ i k)

/-- Continuous-slice convexity of the linearized MICP certification program (`main.tex:688–733`):
for convex `𝒳, Ξ, ℰ` and fixed binary `(γ, η, ζ)`, the continuous slice is convex over `ℝ`. -/
theorem convex_micpLinearizedContinuousSlice (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (h𝒳 : Convex ℝ 𝒳) (hΞ : Convex ℝ Ξ) (hℰ : Convex ℝ ℰ) (M : ℝ) {γ η : Fin P → ℝ} {ζ : ℝ} :
    Convex ℝ {w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        Matrix (Fin d) (Fin P) ℝ × Matrix (Fin d) (Fin P) ℝ × ℝ × ℝ × ℝ |
      MICPLinearizedFeasible ν ω S 𝒳 Ξ ℰ M
        w.1 w.2.1 w.2.2.1 w.2.2.2.1 γ η w.2.2.2.2.1 w.2.2.2.2.2.1 ζ w.2.2.2.2.2.2} := by
  rintro ⟨x₁, ε₁, A₁, B₁, ŷ₁, ŷε₁, α₁⟩ ⟨⟨⟨hx₁, hξ₁, hε₁, hxε₁⟩, hbA₁, hbB₁⟩,
    hζU₁, hζL₁, hαU1₁, hαL1₁, hαU0₁, hαL0₁, hζbin⟩
    ⟨x₂, ε₂, A₂, B₂, ŷ₂, ŷε₂, α₂⟩ ⟨⟨⟨hx₂, hξ₂, hε₂, hxε₂⟩, hbA₂, hbB₂⟩,
    hζU₂, hζL₂, hαU1₂, hαL1₂, hαU0₂, hαL0₂, _⟩ a b ha hb hab
  dsimp only at *; simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hsum : (a • x₁ + b • x₂) + (a • ε₁ + b • ε₂) = a • (x₁ + ε₁) + b • (x₂ + ε₂) := by
    ext k; simp; ring
  refine ⟨⟨⟨h𝒳 hx₁ hx₂ ha hb hab, hΞ hξ₁ hξ₂ ha hb hab, hℰ hε₁ hε₂ ha hb hab,
    hsum ▸ h𝒳 hxε₁ hxε₂ ha hb hab⟩, satisfiesBranchBigM_convex_comb hbA₁ hbA₂ ha hb hab,
    hsum ▸ satisfiesBranchBigM_convex_comb hbB₁ hbB₂ ha hb hab⟩, ?_, ?_, ?_, ?_, ?_, ?_, hζbin⟩
  · have h := add_le_add (mul_le_mul_of_nonneg_left hζU₁ ha) (mul_le_mul_of_nonneg_left hζU₂ hb)
    linear_combination h + M * ζ * hab
  · have h := add_le_add (mul_le_mul_of_nonneg_left hζL₁ ha) (mul_le_mul_of_nonneg_left hζL₂ hb)
    linear_combination h - M * (ζ - 1) * hab
  · have h := add_le_add (mul_le_mul_of_nonneg_left hαU1₁ ha) (mul_le_mul_of_nonneg_left hαU1₂ hb)
    linear_combination h + M * (1 - ζ) * hab
  · have h := add_le_add (mul_le_mul_of_nonneg_left hαL1₁ ha) (mul_le_mul_of_nonneg_left hαL1₂ hb)
    linear_combination h + M * (1 - ζ) * hab
  · have h := add_le_add (mul_le_mul_of_nonneg_left hαU0₁ ha) (mul_le_mul_of_nonneg_left hαU0₂ hb)
    linear_combination h + M * ζ * hab
  · have h := add_le_add (mul_le_mul_of_nonneg_left hαL0₁ ha) (mul_le_mul_of_nonneg_left hαL0₂ hb)
    linear_combination h + M * ζ * hab

/-- Exactness of `SatisfiesAbsBigM` at fixed `(ŷ, ŷ_ε)` (`main.tex:725–731`). -/
theorem exists_satisfiesAbsBigM_iff (M ŷ ŷ_ε α : ℝ) :
    (∃ ζ : ℝ, SatisfiesAbsBigM M ŷ ŷ_ε ζ α) ↔ α = |ŷ - ŷ_ε| ∧ 2 * |ŷ - ŷ_ε| ≤ M := by
  constructor
  · rintro ⟨ζ, h1, h2, h3, h4, h5, h6, rfl | rfl⟩
    · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, hM⟩; by_cases h : 0 ≤ ŷ_ε - ŷ
    · have habs : |ŷ - ŷ_ε| = ŷ_ε - ŷ := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs] at hM ⊢; exact ⟨1, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, Optimization.isBinary_one⟩
    · have habs : |ŷ - ŷ_ε| = ŷ - ŷ_ε := abs_of_nonneg (by linarith)
      rw [habs] at hM ⊢; exact ⟨0, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, Optimization.isBinary_zero⟩

/-- Every feasible linearized MICP value satisfies `α ≤ M / 2`. -/
theorem bddAbove_micpLinearizedObjSet (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ) :
    BddAbove (micpLinearizedObjSet ν ω S 𝒳 Ξ ℰ M) := by
  refine ⟨M / 2, fun α ⟨_, _, _, _, _, _, ŷ, ŷ_ε, ζ, _, habs⟩ ↦ ?_⟩
  obtain ⟨rfl, hM⟩ := (exists_satisfiesAbsBigM_iff M ŷ ŷ_ε α).mp ⟨ζ, habs⟩; linarith

/-- Equality of linearized and base MICP objective sets when `2 * |ŷ - ŷ_ε| ≤ M`. -/
theorem micpLinearizedObjSet_eq_micpBaseObjSet {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ x ε A B γ η ŷ ŷ_ε,
      MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε → 2 * |ŷ - ŷ_ε| ≤ M) :
    micpLinearizedObjSet ν ω S 𝒳 Ξ ℰ M = micpBaseObjSet ν ω S 𝒳 Ξ ℰ M := by
  ext α; constructor
  · rintro ⟨x, ε, A, B, γ, η, ŷ, ŷ_ε, ζ, hbase, habs⟩
    exact ⟨x, ε, A, B, γ, η, ŷ, ŷ_ε, hbase,
      ((exists_satisfiesAbsBigM_iff M ŷ ŷ_ε α).mp ⟨ζ, habs⟩).1⟩
  · rintro ⟨x, ε, A, B, γ, η, ŷ, ŷ_ε, hbase, rfl⟩
    obtain ⟨ζ, habs⟩ := (exists_satisfiesAbsBigM_iff M ŷ ŷ_ε _).mpr ⟨rfl, hM _ _ _ _ _ _ _ _ hbase⟩
    exact ⟨x, ε, A, B, γ, η, ŷ, ŷ_ε, ζ, hbase, habs⟩

/-- Exactness of the `α`-linearization (`main.tex:724–733`). -/
theorem micpLinearizedOptVal_eq_micpBaseOptVal {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ x ε A B γ η ŷ ŷ_ε,
      MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε → 2 * |ŷ - ŷ_ε| ≤ M) :
    micpLinearizedOptVal ν ω S 𝒳 Ξ ℰ M = micpBaseOptVal ν ω S 𝒳 Ξ ℰ M := by
  rw [micpLinearizedOptVal_def, micpBaseOptVal_def, micpLinearizedObjSet_eq_micpBaseObjSet hM]

/-- Every feasible branch satisfies `A k i = x k * γ i` (`main.tex:698–702`). -/
theorem satisfiesBranchBigM_matrix_eq {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin P) ℝ} {γ : Fin P → ℝ} {ŷ : ℝ}
    (h : SatisfiesBranchBigM ν ω S M x A γ ŷ) (k : Fin d) (i : Fin P) : A k i = x k * γ i := by
  rcases h with ⟨_, _, _, hxU, hxL, hAU, hAL, hbin⟩; rcases hbin i with h0 | h1
  · have h1' := hAU i k; have h2' := hAL i k; rw [h0] at h1' h2' ⊢; linarith
  · have h1' := hxU i k; have h2' := hxL i k; rw [h1] at h1' h2' ⊢; linarith

private lemma dotProduct_scnnFeatureWeight_outer (ν ω : Fin P → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin P) ℝ) (γ : Fin P → ℝ)
    (hA : ∀ k i, A k i = x k * γ i) :
    dotProduct (scnnFeatureWeight ν ω) (pairBlockVec (colVec A) (colVec A)) =
      ∑ i : Fin P, γ i * ⟪x, ν i - ω i⟫_ℝ := by
  rw [scnnFeatureWeight_def, dotProduct_pairBlockVec,
    dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flattenNeuronWeights_finProdFinEquiv, colVec_finProdFinEquiv, hA, Pi.neg_apply,
    WithLp.ofLp_neg]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every feasible branch satisfies `ŷ = ∑ i, γ i * ⟪x, ν i - ω i⟫_ℝ`. -/
theorem satisfiesBranchBigM_pred_eq {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin P) ℝ} {γ : Fin P → ℝ} {ŷ : ℝ}
    (h : SatisfiesBranchBigM ν ω S M x A γ ŷ) : ŷ = ∑ i : Fin P, γ i * ⟪x, ν i - ω i⟫_ℝ :=
  h.1.trans (dotProduct_scnnFeatureWeight_outer ν ω x A γ (satisfiesBranchBigM_matrix_eq h))

/-- Canonical SCNN branch witness when `|⟪x, S i⟫_ℝ| ≤ M` and `|x k| ≤ M`. -/
theorem satisfiesBranchBigM_canonical (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hS : ∀ i : Fin P, |⟪x, S i⟫_ℝ| ≤ M)
    (hx : ∀ k : Fin d, |x k| ≤ M) :
    SatisfiesBranchBigM ν ω S M x (featureActMatrix S x) (actVec S x) (scnnPredict S ν ω x) := by
  rw [satisfiesBranchBigM_iff]
  refine ⟨by rw [← expandedFeature_def, ← modifiedFeature_def,
    dotProduct_scnnFeatureWeight_modifiedFeature],
    fun i ↦ ?_, fun i ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_,
    fun i k ↦ ?_, fun i k ↦ ?_, fun i ↦ ?_⟩
  · rw [actVec_apply]; by_cases h : 0 ≤ ⟪x, S i⟫_ℝ
    · rw [actBit_of_nonneg h, mul_one]; exact (le_abs_self _).trans (hS i)
    · rw [actBit_of_neg (lt_of_not_ge h), mul_zero]; linarith
  · rw [actVec_apply]; by_cases h : 0 ≤ ⟪x, S i⟫_ℝ
    · rw [actBit_of_nonneg h, sub_self, mul_zero]; exact h
    · rw [actBit_of_neg (lt_of_not_ge h), sub_zero, mul_one]; linarith [neg_abs_le ⟪x, S i⟫_ℝ, hS i]
  · rw [actVec_apply, featureActMatrix_apply]; by_cases h : 0 ≤ ⟪x, S i⟫_ℝ
    · rw [actBit_of_nonneg h]; linarith
    · rw [actBit_of_neg (lt_of_not_ge h), mul_zero, zero_add, sub_zero, mul_one]
      exact (le_abs_self _).trans (hx k)
  · rw [actVec_apply, featureActMatrix_apply]; by_cases h : 0 ≤ ⟪x, S i⟫_ℝ
    · rw [actBit_of_nonneg h]; linarith
    · rw [actBit_of_neg (lt_of_not_ge h), mul_zero, zero_sub, sub_zero, mul_one]
      linarith [neg_abs_le (x k), hx k]
  · rw [actVec_apply, featureActMatrix_apply]; by_cases h : 0 ≤ ⟪x, S i⟫_ℝ
    · rw [actBit_of_nonneg h, mul_one, mul_one]; exact (le_abs_self _).trans (hx k)
    · rw [actBit_of_neg (lt_of_not_ge h), mul_zero, mul_zero]
  · rw [actVec_apply, featureActMatrix_apply]; by_cases h : 0 ≤ ⟪x, S i⟫_ℝ
    · rw [actBit_of_nonneg h, mul_one, mul_one]; linarith [neg_abs_le (x k), hx k]
    · rw [actBit_of_neg (lt_of_not_ge h), mul_zero, mul_zero]
  · rw [actVec_apply]; rcases actBit_eq_zero_or_one x (S i) with h | h <;> rw [h]
    · exact Optimization.isBinary_zero
    · exact Optimization.isBinary_one

private lemma micpBaseFeasible_canonical (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    {x ε : EuclideanSpace ℝ (Fin d)} (hS : ∀ u ∈ 𝒳, ∀ i, |⟪u, S i⟫_ℝ| ≤ M)
    (hx : ∀ u ∈ 𝒳, ∀ k, |u k| ≤ M) (hxε : ValidPerturbationPair 𝒳 Ξ ℰ x ε) :
    MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε (featureActMatrix S x) (featureActMatrix S (x + ε))
      (actVec S x) (actVec S (x + ε)) (scnnPredict S ν ω x) (scnnPredict S ν ω (x + ε)) :=
  ⟨hxε, satisfiesBranchBigM_canonical ν ω S (hS x hxε.1) (hx x hxε.1),
    satisfiesBranchBigM_canonical ν ω S (hS (x + ε) hxε.2.2.2) (hx (x + ε) hxε.2.2.2)⟩

/-- Coordinate bounds `|u k| ≤ B` on `𝒳` imply `BddAbove (micpBaseObjSet ν ω S 𝒳 Ξ ℰ M)`. -/
theorem bddAbove_micpBaseObjSet_of_coord_bound (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (M : ℝ) {B : ℝ} (hx : ∀ u ∈ 𝒳, ∀ k : Fin d, |u k| ≤ B) :
    BddAbove (micpBaseObjSet ν ω S 𝒳 Ξ ℰ M) := by
  let R : ℝ := ∑ i : Fin P, ∑ k : Fin d, B * |(ν i - ω i) k|
  refine ⟨2 * R, fun v ⟨x, ε, A, Bmat, γ, η, ŷ, ŷ_ε, ⟨hxε, hbA, hbB⟩, hv⟩ ↦ ?_⟩
  have hbr_le : ∀ {u C δ y}, u ∈ 𝒳 → SatisfiesBranchBigM ν ω S M u C δ y → |y| ≤ R := by
    intro u C δ y hu hbr; rw [satisfiesBranchBigM_pred_eq hbr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have hδ : |δ i| ≤ 1 := by rcases hbr.2.2.2.2.2.2.2 i with h0 | h1 <;> [simp [h0]; simp [h1]]
    have hinner : |⟪u, ν i - ω i⟫_ℝ| ≤ ∑ k : Fin d, B * |(ν i - ω i) k| := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hx u hu k) (abs_nonneg _)
    exact (mul_le_mul hδ hinner (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  subst hv; linarith [abs_sub ŷ ŷ_ε, hbr_le hxε.1 hbA, hbr_le hxε.2.2.2 hbB]

/-- Unconditional conservative soundness of the base MICP (`main.tex:688–716`). -/
theorem epsStability_scnnPredict_le_micpBaseOptVal (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (hS : ∀ u ∈ 𝒳, ∀ i, |⟪u, S i⟫_ℝ| ≤ M) (hx : ∀ u ∈ 𝒳, ∀ k, |u k| ≤ M)
    (hne : ∃ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε) :
    epsStability (scnnPredict S ν ω) 𝒳 Ξ ℰ ≤ micpBaseOptVal ν ω S 𝒳 Ξ ℰ M :=
  csSup_le_csSup (bddAbove_micpBaseObjSet_of_coord_bound ν ω S M hx)
    (epsStabilitySet_nonempty _ hne) fun _ ⟨⟨x, ε⟩, hxε, hv⟩ ↦
      ⟨x, ε, _, _, _, _, _, _, micpBaseFeasible_canonical ν ω S hS hx hxε, hv.symm⟩

/-- Unconditional conservative soundness of the linearized MICP (`main.tex:688–733`). -/
theorem epsStability_scnnPredict_le_micpLinearizedOptVal
    (ν ω S : Fin P → EuclideanSpace ℝ (Fin d)) (hS : ∀ u ∈ 𝒳, ∀ i, |⟪u, S i⟫_ℝ| ≤ M)
    (hx : ∀ u ∈ 𝒳, ∀ k, |u k| ≤ M)
    (hdiff : ∀ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε →
      2 * |scnnPredict S ν ω x - scnnPredict S ν ω (x + ε)| ≤ M)
    (hne : ∃ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε) :
    epsStability (scnnPredict S ν ω) 𝒳 Ξ ℰ ≤ micpLinearizedOptVal ν ω S 𝒳 Ξ ℰ M := by
  refine csSup_le_csSup (bddAbove_micpLinearizedObjSet ν ω S 𝒳 Ξ ℰ M)
    (epsStabilitySet_nonempty _ hne) fun v ⟨⟨x, ε⟩, hxε, hv⟩ ↦ ?_
  obtain ⟨ζ, habs⟩ := (exists_satisfiesAbsBigM_iff M _ _ v).mpr ⟨hv.symm, hdiff x ε hxε⟩
  exact ⟨x, ε, _, _, _, _, _, _, ζ, micpBaseFeasible_canonical ν ω S hS hx hxε, habs⟩

/-- Single-branch uniqueness away from boundaries `⟪x, S i⟫_ℝ = 0` (`main.tex:694–702`). -/
theorem satisfiesBranchBigM_unique_of_inner_ne_zero {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin P) ℝ} {γ : Fin P → ℝ} {ŷ : ℝ}
    (h : SatisfiesBranchBigM ν ω S M x A γ ŷ) (hsep : ∀ i, ⟪x, S i⟫_ℝ ≠ 0) :
    γ = actVec S x ∧ A = featureActMatrix S x ∧ ŷ = scnnPredict S ν ω x := by
  have hγ : γ = actVec S x := funext fun i ↦ by
    rw [actVec_apply]; rcases lt_trichotomy ⟪x, S i⟫_ℝ 0 with hlt | heq | hgt
    · rw [actBit_of_neg hlt]; rcases h.2.2.2.2.2.2.2 i with h0 | h1
      · exact h0
      · have hL := h.2.2.1 i; rw [h1] at hL; linarith
    · exact (hsep i heq).elim
    · rw [actBit_of_nonneg hgt.le]; rcases h.2.2.2.2.2.2.2 i with h0 | h1
      · have hU := h.2.1 i; rw [h0] at hU; linarith
      · exact h1
  refine ⟨hγ, Matrix.ext fun k i ↦ ?_, ?_⟩
  · rw [satisfiesBranchBigM_matrix_eq h k i, hγ, actVec_apply, featureActMatrix_apply]
  · rw [satisfiesBranchBigM_pred_eq h, hγ, scnnPredict_def]; simp only [actVec_apply]

/-- Exact MICP certification when feasible inputs avoid `⟪u, S i⟫_ℝ = 0` (`main.tex:688–733`). -/
theorem micpLinearizedOptVal_eq_epsStability_of_inner_ne_zero
    (ν ω S : Fin P → EuclideanSpace ℝ (Fin d)) (hS : ∀ u ∈ 𝒳, ∀ i, |⟪u, S i⟫_ℝ| ≤ M)
    (hx : ∀ u ∈ 𝒳, ∀ k, |u k| ≤ M)
    (hdiff : ∀ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε →
      2 * |scnnPredict S ν ω x - scnnPredict S ν ω (x + ε)| ≤ M)
    (hsep : ∀ u ∈ 𝒳, ∀ i, ⟪u, S i⟫_ℝ ≠ 0) :
    micpLinearizedOptVal ν ω S 𝒳 Ξ ℰ M = micpBaseOptVal ν ω S 𝒳 Ξ ℰ M ∧
      micpBaseOptVal ν ω S 𝒳 Ξ ℰ M = epsStability (scnnPredict S ν ω) 𝒳 Ξ ℰ := by
  have hbase_eq : micpBaseObjSet ν ω S 𝒳 Ξ ℰ M = epsStabilitySet (scnnPredict S ν ω) 𝒳 Ξ ℰ := by
    ext v; constructor
    · rintro ⟨x, ε, A, B, γ, η, ŷ, ŷ_ε, ⟨hxε, hbA, hbB⟩, rfl⟩
      rw [(satisfiesBranchBigM_unique_of_inner_ne_zero hbA (hsep x hxε.1)).2.2,
        (satisfiesBranchBigM_unique_of_inner_ne_zero hbB (hsep (x + ε) hxε.2.2.2)).2.2]
      exact mem_epsStabilitySet_iff.mpr ⟨x, ε, hxε, rfl⟩
    · rintro ⟨⟨x, ε⟩, hxε, rfl⟩
      exact ⟨x, ε, _, _, _, _, _, _, micpBaseFeasible_canonical ν ω S hS hx hxε, rfl⟩
  have hM_all : ∀ x ε A B γ η ŷ ŷ_ε,
      MICPBaseFeasible ν ω S 𝒳 Ξ ℰ M x ε A B γ η ŷ ŷ_ε → 2 * |ŷ - ŷ_ε| ≤ M := by
    intro x ε A B γ η ŷ ŷ_ε ⟨hxε, hbA, hbB⟩
    rw [(satisfiesBranchBigM_unique_of_inner_ne_zero hbA (hsep x hxε.1)).2.2,
      (satisfiesBranchBigM_unique_of_inner_ne_zero hbB (hsep (x + ε) hxε.2.2.2)).2.2]
    exact hdiff x ε hxε
  exact ⟨micpLinearizedOptVal_eq_micpBaseOptVal hM_all,
    by rw [micpBaseOptVal_def, epsStability_def, hbase_eq]⟩

end MICPTheorems

/-- Strict-margin single-branch Big-$M$ system using `Optimization.SatisfiesLowerBigM`. -/
def SatisfiesMarginBranchBigM (ν ω S : Fin P → EuclideanSpace ℝ (Fin d)) (M μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin P) ℝ)
    (γ : Fin P → ℝ) (ŷ : ℝ) : Prop :=
  ŷ = dotProduct (scnnFeatureWeight ν ω) (pairBlockVec (colVec A) (colVec A)) ∧
  (∀ i, Optimization.SatisfiesLowerBigM 0 ⟪x, S i⟫_ℝ μ (M + μ) M (γ i)) ∧
  (∀ i k, x k ≤ A k i + M * (1 - γ i)) ∧ (∀ i k, A k i - M * (1 - γ i) ≤ x k) ∧
  (∀ i k, A k i ≤ M * γ i) ∧ (∀ i k, -M * γ i ≤ A k i) ∧ (∀ i, Optimization.IsBinary (γ i))

@[simp] theorem satisfiesMarginBranchBigM_zero_iff {ν ω S : Fin P → EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin d) (Fin P) ℝ}
    {γ : Fin P → ℝ} {ŷ : ℝ} :
    SatisfiesMarginBranchBigM ν ω S M 0 x A γ ŷ ↔ SatisfiesBranchBigM ν ω S M x A γ ŷ := by
  simp only [SatisfiesMarginBranchBigM, SatisfiesBranchBigM, Optimization.satisfiesLowerBigM_iff,
    sub_zero, add_zero, zero_sub, forall_and]
  exact and_congr_right fun _ ↦ ⟨fun ⟨⟨h1, h2⟩, hr⟩ ↦ ⟨h1, fun i ↦ by linarith [h2 i], hr⟩,
    fun ⟨h1, h2, hr⟩ ↦ ⟨⟨h1, fun i ↦ by linarith [h2 i]⟩, hr⟩⟩

/-- Optimal value of the strict-margin linearized MICP certification problem. -/
def micpMarginLinearizedOptVal (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    (𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))) (M μ : ℝ) : ℝ :=
  sSup {α | ∃ x ε A B γ η ŷ ŷ_ε ζ, ValidPerturbationPair 𝒳 Ξ ℰ x ε ∧
    SatisfiesMarginBranchBigM ν ω S M μ x A γ ŷ ∧
    SatisfiesMarginBranchBigM ν ω S M μ (x + ε) B η ŷ_ε ∧ SatisfiesAbsBigM M ŷ ŷ_ε ζ α}

/-- Exactness of the strict-margin MICP (`0 < μ`) on inputs satisfying
`⟪u, S i⟫_ℝ ≤ -μ ∨ 0 ≤ ⟪u, S i⟫_ℝ` (including `⟪u, S i⟫_ℝ = 0`). -/
theorem micpMarginOptVal_eq_epsStability (ν ω S : Fin P → EuclideanSpace ℝ (Fin d))
    {𝒳 Ξ ℰ : Set (EuclideanSpace ℝ (Fin d))} {M μ : ℝ} (hμ : 0 < μ)
    (hS : ∀ u ∈ 𝒳, ∀ i, |⟪u, S i⟫_ℝ| ≤ M) (hx : ∀ u ∈ 𝒳, ∀ k, |u k| ≤ M)
    (hdiff : ∀ x ε, ValidPerturbationPair 𝒳 Ξ ℰ x ε →
      2 * |scnnPredict S ν ω x - scnnPredict S ν ω (x + ε)| ≤ M)
    (hmargin : ∀ u ∈ 𝒳, ∀ i, ⟪u, S i⟫_ℝ ≤ -μ ∨ 0 ≤ ⟪u, S i⟫_ℝ) :
    micpMarginLinearizedOptVal ν ω S 𝒳 Ξ ℰ M μ = epsStability (scnnPredict S ν ω) 𝒳 Ξ ℰ := by
  have hbr_uniq : ∀ {u A γ ŷ}, SatisfiesMarginBranchBigM ν ω S M μ u A γ ŷ →
      ŷ = scnnPredict S ν ω u := by
    intro u A γ ŷ ⟨hŷ, hlow, hxU, hxL, hAU, hAL, hbin⟩
    have hbase : SatisfiesBranchBigM ν ω S M u A γ ŷ := by
      refine ⟨hŷ, fun i ↦ ?_, fun i ↦ by linarith [(hlow i).2], hxU, hxL, hAU, hAL, hbin⟩
      have h1 := (hlow i).1
      rcases hbin i with h0 | h1' <;> [rw [h0] at h1 ⊢; rw [h1'] at h1 ⊢] <;> linarith
    have hγ : γ = actVec S u := funext fun i ↦ by
      rw [actVec_apply, actBit_def]; exact (hlow i).eq_ite_of_pos hμ (hbin i)
    rw [satisfiesBranchBigM_pred_eq hbase, hγ, scnnPredict_def]; simp only [actVec_apply]
  have hbr_can : ∀ {u}, u ∈ 𝒳 → SatisfiesMarginBranchBigM ν ω S M μ u
      (featureActMatrix S u) (actVec S u) (scnnPredict S ν ω u) := by
    intro u hu; have hc := satisfiesBranchBigM_canonical ν ω S (hS u hu) (hx u hu)
    refine ⟨hc.1, fun i ↦ ?_, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩
    have hsep : ⟪u, S i⟫_ℝ ≤ 0 - μ ∨ 0 ≤ ⟪u, S i⟫_ℝ := by simpa [zero_sub] using hmargin u hu i
    rw [Optimization.satisfiesLowerBigM_iff_eq_one_iff hμ hsep
      (by linarith [le_abs_self ⟪u, S i⟫_ℝ, hS u hu i])
      (by linarith [neg_abs_le ⟪u, S i⟫_ℝ, hS u hu i]) (hc.2.2.2.2.2.2.2 i),
      actVec_apply, actBit_def]
    split_ifs with h <;> simp [h]
  rw [micpMarginLinearizedOptVal, epsStability_def]; congr 1; ext α; constructor
  · rintro ⟨x, ε, A, B, γ, η, ŷ, ŷ_ε, ζ, hxε, hbA, hbB, habs⟩
    obtain ⟨rfl, _⟩ := (exists_satisfiesAbsBigM_iff M ŷ ŷ_ε α).mp ⟨ζ, habs⟩
    rw [hbr_uniq hbA, hbr_uniq hbB]; exact mem_epsStabilitySet_iff.mpr ⟨x, ε, hxε, rfl⟩
  · rintro ⟨⟨x, ε⟩, hxε, hv⟩
    obtain ⟨ζ, habs⟩ := (exists_satisfiesAbsBigM_iff M _ _ α).mpr ⟨hv.symm, hdiff x ε hxε⟩
    exact ⟨x, ε, _, _, _, _, _, _, ζ, hxε, hbr_can hxε.1, hbr_can hxε.2.2.2, habs⟩

end MICPCertification

/-! ### 3. Hyperplane-boundary counterexample (`main.tex:688–702`) -/

section BoundaryCounterexample

/-- Unit square `[0, 1]² ⊆ EuclideanSpace ℝ (Fin 2)` serving as `𝒳 = Ξ`. -/
def ceInputSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Perturbation box `[-1 / 4, 1 / 4]² ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def cePerturbSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ε | ε 0 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) ∧ ε 1 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)}

/-- Single sampling vector `S 0 = (0, 1)` with boundary hyperplane `x_1 = 0`. -/
def ceSampleVec : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]

/-- Positive cone weight `ν 0 = (1, 0)`. -/
def ceNu : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]

/-- Negative cone weight `ω 0 = 0`. -/
def ceOmega : Fin 1 → EuclideanSpace ℝ (Fin 2) := 0

/-- Single-sample training input `X 0 = (1, 1)`. -/
def ceTrainX : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]

/-- Single-sample training target `y 0 = 1`. -/
def ceTrainY : Fin 1 → ℝ := fun _ ↦ 1

/-- Single-sample `ℓ_1` training loss `L(ŷ) = |ŷ 0 - ceTrainY 0|`. -/
def ceLoss (ŷ : Fin 1 → ℝ) : ℝ := |ŷ 0 - ceTrainY 0|

private lemma convex_box2 (l₀ u₀ l₁ u₁ : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc l₀ u₀ ∧ x 1 ∈ Set.Icc l₁ u₁} := by
  rintro x ⟨⟨hx0L, hx0U⟩, hx1L, hx1U⟩ y ⟨⟨hy0L, hy0U⟩, hy1L, hy1U⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨⟨convex_comb_ge ha hb hab hx0L hy0L, convex_comb_le ha hb hab hx0U hy0U⟩,
    ⟨convex_comb_ge ha hb hab hx1L hy1L, convex_comb_le ha hb hab hx1U hy1U⟩⟩

/-- Both `ceInputSet` and `cePerturbSet` are convex subsets of `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_ceInputSet_and_cePerturbSet : Convex ℝ ceInputSet ∧ Convex ℝ cePerturbSet :=
  ⟨convex_box2 0 1 0 1, convex_box2 (-1 / 4) (1 / 4) (-1 / 4) (1 / 4)⟩

private lemma inner_ceSampleVec (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, ceSampleVec 0⟫_ℝ = x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [ceSampleVec, dotProduct, Fin.sum_univ_two]

private lemma inner_ceNu_sub_ceOmega (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, ceNu 0 - ceOmega 0⟫_ℝ = x 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [ceNu, ceOmega, dotProduct, Fin.sum_univ_two]

private lemma scnnPredict_ce_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ceInputSet) :
    scnnPredict ceSampleVec ceNu ceOmega x = x 0 := by
  rw [scnnPredict_def, Fin.sum_univ_one, inner_ceNu_sub_ceOmega,
    actBit_of_nonneg ((inner_ceSampleVec x).symm ▸ hx.2.1), one_mul]

/-- Cone-feasibility and global `SCNNT` optimality of `(ceNu, ceOmega)` (`main.tex:409, 689`). -/
theorem ceWeights_coneFeasible_and_optimal :
    scnnConeFeasible ceTrainX ceSampleVec ceNu ceOmega ∧
      ceLoss (scnnDatasetPredict ceTrainX ceSampleVec ceNu ceOmega) = 0 ∧
      scnnOptVal ceTrainX ceSampleVec ceLoss = 0 := by
  have hfeas : scnnConeFeasible ceTrainX ceSampleVec ceNu ceOmega := by
    rw [scnnConeFeasible_iff]; intro i; refine ⟨?_, zero_mem_activationCone _ _⟩
    rw [mem_activationCone_iff]; intro j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, actDiag_apply_same]
    have hxs : ⟪ceTrainX 0, ceSampleVec 0⟫_ℝ = 1 := by rw [inner_ceSampleVec]; simp [ceTrainX]
    have hxν : ⟪ceTrainX 0, ceNu 0⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [ceTrainX, ceNu, dotProduct]
    rw [actBit_of_nonneg (by linarith), hxν]; norm_num
  have hloss0 : ceLoss (scnnDatasetPredict ceTrainX ceSampleVec ceNu ceOmega) = 0 := by
    have hmem : ceTrainX 0 ∈ ceInputSet := by simp [ceInputSet, ceTrainX]
    rw [ceLoss, scnnDatasetPredict_apply, scnnPredict_ce_of_mem hmem]; simp [ceTrainX, ceTrainY]
  refine ⟨hfeas, hloss0, le_antisymm ?_ ?_⟩
  · rw [scnnOptVal_def, ← hloss0]
    exact csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ abs_nonneg _⟩ ⟨(ceNu, ceOmega), hfeas, rfl⟩
  · rw [scnnOptVal_def]
    exact le_csInf ⟨0, (ceNu, ceOmega), hfeas, hloss0⟩ fun _ ⟨_, _, hv⟩ ↦ hv ▸ abs_nonneg _

/-- On `(ceInputSet, cePerturbSet)`, the true local `ε`-stability equals `1 / 4`. -/
theorem ceEpsStability_eq_one_fourth :
    epsStability (scnnPredict ceSampleVec ceNu ceOmega)
      ceInputSet ceInputSet cePerturbSet = 1 / 4 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let ε₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hv₀ : ValidPerturbationPair ceInputSet ceInputSet cePerturbSet x₀ ε₀ := by
    simp [ValidPerturbationPair, ceInputSet, cePerturbSet, x₀, ε₀]; norm_num
  have hval₀ : |scnnPredict ceSampleVec ceNu ceOmega x₀ -
      scnnPredict ceSampleVec ceNu ceOmega (x₀ + ε₀)| = 1 / 4 := by
    rw [scnnPredict_ce_of_mem hv₀.1, scnnPredict_ce_of_mem hv₀.2.2.2]; simp [x₀, ε₀]
  have hle : ∀ v ∈ epsStabilitySet (scnnPredict ceSampleVec ceNu ceOmega)
      ceInputSet ceInputSet cePerturbSet, v ≤ 1 / 4 := by
    rintro v ⟨⟨x, ε⟩, hxε, hv⟩; subst hv; dsimp only
    rw [scnnPredict_ce_of_mem hxε.1, scnnPredict_ce_of_mem hxε.2.2.2]
    have hsub : x 0 - (x + ε) 0 = -ε 0 := by simp
    rw [hsub, abs_neg]; exact abs_le.mpr ⟨by linarith [hxε.2.2.1.1.1], hxε.2.2.1.1.2⟩
  refine le_antisymm (csSup_le ⟨1 / 4, mem_epsStabilitySet_iff.mpr ⟨x₀, ε₀, hv₀, hval₀⟩⟩ hle) ?_
  rw [← hval₀]; exact le_epsStability ⟨1 / 4, hle⟩ hv₀

/-- For every `2 ≤ M`, both `micpBaseOptVal` and `micpLinearizedOptVal` equal `1`, attained at the
boundary point `x = (1, 0)` with `ε = 0`, `γ 0 = 1`, and `η 0 = 0`. -/
theorem ceMicpOptVal_eq_one {M : ℝ} (hM : 2 ≤ M) :
    micpBaseOptVal ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M = 1 ∧
      micpLinearizedOptVal ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M = 1 := by
  have hupper : ∀ x ε A B γ η ŷ ŷ_ε,
      MICPBaseFeasible ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M
        x ε A B γ η ŷ ŷ_ε → |ŷ - ŷ_ε| ≤ 1 := by
    intro x ε A B γ η ŷ ŷ_ε ⟨hxε, hbA, hbB⟩
    have hy1 : 0 ≤ ŷ ∧ ŷ ≤ 1 := by
      rw [satisfiesBranchBigM_pred_eq hbA, Fin.sum_univ_one, inner_ceNu_sub_ceOmega]
      rcases hbA.2.2.2.2.2.2.2 0 with h0 | h1 <;> [simp [h0]; (rw [h1, one_mul]; exact hxε.1.1)]
    have hy2 : 0 ≤ ŷ_ε ∧ ŷ_ε ≤ 1 := by
      rw [satisfiesBranchBigM_pred_eq hbB, Fin.sum_univ_one, inner_ceNu_sub_ceOmega]
      rcases hbB.2.2.2.2.2.2.2 0 with h0 | h1 <;>
        [simp [h0]; (rw [h1, one_mul]; exact hxε.2.2.2.1)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let xB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ xB k
  have hvB : ValidPerturbationPair ceInputSet ceInputSet cePerturbSet xB 0 := by
    simp [ValidPerturbationPair, ceInputSet, cePerturbSet, xB]; norm_num
  have hbr : ∀ b : ℝ, Optimization.IsBinary b →
      SatisfiesBranchBigM ceNu ceOmega ceSampleVec M xB (b • A₁) (fun _ ↦ b) b := by
    intro b hb
    have hŷ : b = dotProduct (scnnFeatureWeight ceNu ceOmega)
        (pairBlockVec (colVec (b • A₁)) (colVec (b • A₁))) := by
      rw [dotProduct_scnnFeatureWeight_outer ceNu ceOmega xB (b • A₁) (fun _ ↦ b)
        (fun k _ ↦ by simp [A₁, mul_comm]), Fin.sum_univ_one, inner_ceNu_sub_ceOmega]; simp [xB]
    refine ⟨hŷ, fun i ↦ ?_, fun i ↦ ?_, fun _ k ↦ ?_, fun _ k ↦ ?_,
      fun _ k ↦ ?_, fun _ k ↦ ?_, fun _ ↦ hb⟩
    · rw [Subsingleton.elim i 0, inner_ceSampleVec, show xB 1 = 0 from rfl]
      rcases hb with rfl | rfl <;> linarith
    · rw [Subsingleton.elim i 0, inner_ceSampleVec, show xB 1 = 0 from rfl]
      rcases hb with rfl | rfl <;> linarith
    · rcases hb with rfl | rfl <;> fin_cases k <;> simp [A₁, xB] <;> linarith
    · rcases hb with rfl | rfl <;> fin_cases k <;> simp [A₁, xB] <;> linarith
    · rcases hb with rfl | rfl <;> fin_cases k <;> simp [A₁, xB] <;> linarith
    · rcases hb with rfl | rfl <;> fin_cases k <;> simp [A₁, xB] <;> linarith
  have hmem1 : (1 : ℝ) ∈
      micpBaseObjSet ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M :=
    ⟨xB, 0, (1 : ℝ) • A₁, (0 : ℝ) • A₁, fun _ ↦ 1, fun _ ↦ 0, 1, 0,
      ⟨hvB, hbr 1 Optimization.isBinary_one,
        (add_zero xB).symm ▸ hbr 0 Optimization.isBinary_zero⟩, by norm_num⟩
  have hle1 : ∀ v ∈ micpBaseObjSet ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M,
      v ≤ 1 := fun _ ⟨x, ε, A, B, γ, η, ŷ, ŷ_ε, hf, hv⟩ ↦ hv ▸ hupper x ε A B γ η ŷ ŷ_ε hf
  have hbase1 :
      micpBaseOptVal ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M = 1 :=
    le_antisymm (csSup_le ⟨1, hmem1⟩ hle1) (le_csSup ⟨1, hle1⟩ hmem1)
  exact ⟨hbase1, (micpLinearizedOptVal_eq_micpBaseOptVal fun x ε A B γ η ŷ ŷ_ε hf ↦
    by linarith [hupper x ε A B γ η ŷ ŷ_ε hf]).trans hbase1⟩

/-- Hyperplane-boundary strict gap (`main.tex:688–702`): `epsStability = 1 / 4 < 1 = MICP`. -/
theorem ceEpsStability_lt_micpOptVal {M : ℝ} (hM : 2 ≤ M) :
    epsStability (scnnPredict ceSampleVec ceNu ceOmega) ceInputSet ceInputSet cePerturbSet <
        micpBaseOptVal ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M ∧
      epsStability (scnnPredict ceSampleVec ceNu ceOmega) ceInputSet ceInputSet cePerturbSet <
        micpLinearizedOptVal ceNu ceOmega ceSampleVec ceInputSet ceInputSet cePerturbSet M := by
  obtain ⟨hb, hl⟩ := ceMicpOptVal_eq_one hM; rw [ceEpsStability_eq_one_fourth, hb, hl]; norm_num

end BoundaryCounterexample

/-! ### 4. Monte Carlo Sliced-Wasserstein outlier generation (`main.tex:737–755`) -/

section SlicedWassersteinOutliers

variable {L N m d : ℕ}

/-- One-dimensional Radon projection `z ↦ ⟪θ, z⟫_ℝ` along direction `θ` (`main.tex:743–744`). -/
def innerProj (θ z : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪θ, z⟫_ℝ

@[simp] theorem innerProj_apply (θ z : EuclideanSpace ℝ (Fin d)) :
    innerProj θ z = ⟪θ, z⟫_ℝ := by rfl

private lemma measurable_innerProj_uncurry :
    Measurable (Function.uncurry (innerProj (d := d))) := continuous_inner.measurable

private lemma measurable_innerProj (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (innerProj θ) := measurable_innerProj_uncurry.of_uncurry_left

/-- Monte Carlo order-`t` Sliced-Wasserstein extended distance (`main.tex:743`). -/
def mcSlicedWassersteinEDist (t : ℝ≥0∞) (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  MeasureTheory.slicedWassersteinEDist t innerProj
    (TauCeti.Probability.empiricalFiniteMeasure θ) μ ν

lemma mcSlicedWassersteinEDist_def (t : ℝ≥0∞) (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    mcSlicedWassersteinEDist t θ μ ν = MeasureTheory.slicedWassersteinEDist t innerProj
      (TauCeti.Probability.empiricalFiniteMeasure θ) μ ν := by rfl

@[simp] theorem mcSlicedWassersteinEDist_self (t : ℝ≥0∞) (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : mcSlicedWassersteinEDist t θ μ μ = 0 :=
  MeasureTheory.slicedWassersteinEDist_self t innerProj _ μ

/-- Symmetry of `mcSlicedWassersteinEDist`. -/
theorem mcSlicedWassersteinEDist_comm (t : ℝ≥0∞) (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    mcSlicedWassersteinEDist t θ μ ν = mcSlicedWassersteinEDist t θ ν μ :=
  MeasureTheory.slicedWassersteinEDist_comm measurable_edist t innerProj _ μ ν

/-- Minkowski triangle inequality for `mcSlicedWassersteinEDist` (`1 ≤ t`) on probability
measures. -/
theorem mcSlicedWassersteinEDist_triangle {t : ℝ≥0∞} (ht : 1 ≤ t)
    (θ : Fin L → EuclideanSpace ℝ (Fin d)) (μ ρ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    mcSlicedWassersteinEDist t θ μ ν ≤
      mcSlicedWassersteinEDist t θ μ ρ + mcSlicedWassersteinEDist t θ ρ ν :=
  MeasureTheory.slicedWassersteinEDist_triangle measurable_innerProj_uncurry ht _ μ ρ ν

private lemma aestronglyMeasurable_empiricalFiniteMeasure (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    AEStronglyMeasurable g
      (TauCeti.Probability.empiricalFiniteMeasure θ : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  induction (Finset.univ : Finset (Fin L)) using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
      rw [Finset.sum_cons]; exact (aestronglyMeasurable_dirac.smul_measure _).add_measure ih

private lemma lintegral_sum_measure {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫⁻ x, f x ∂(m i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, lintegral_add_measure, ih]

/-- Explicit Monte Carlo `t`-th power average formula (`main.tex:743`) for `0 < L`, `t ≠ 0, ∞`. -/
theorem mcSlicedWassersteinEDist_rpow {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht_top : t ≠ ∞) (hL : 0 < L)
    (θ : Fin L → EuclideanSpace ℝ (Fin d)) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    (mcSlicedWassersteinEDist t θ μ ν) ^ t.toReal = (L : ℝ≥0∞)⁻¹ *
      ∑ l : Fin L,
        (MeasureTheory.projectedWassersteinEDist t (innerProj (θ l)) μ ν) ^ t.toReal := by
  have _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0 ht_top
  rw [mcSlicedWassersteinEDist_def, MeasureTheory.slicedWassersteinEDist_eq_lintegral_rpow ht0
    ht_top (aestronglyMeasurable_empiricalFiniteMeasure θ _), ← ENNReal.rpow_mul,
    one_div_mul_cancel ht_pos.ne', ENNReal.rpow_one,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure, lintegral_sum_measure]
  simp only [Fintype.card_fin, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ← Finset.mul_sum]

/-- Reference combined empirical dataset `P̂_{N+1} ∪ 𝒪_m` (`main.tex:748–750`). -/
def refWithOutliers (zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (outliers : Fin m → EuclideanSpace ℝ (Fin d)) : Fin (N + 1 + m) → EuclideanSpace ℝ (Fin d) :=
  Fin.append zRef outliers

/-- Candidate combined empirical dataset `P̂_N ∪ 𝒪_m ∪ {z̃}` (`main.tex:748–750`). -/
def candWithOutliers (zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (outliers : Fin m → EuclideanSpace ℝ (Fin d)) (zTilde : EuclideanSpace ℝ (Fin d)) :
    Fin (N + m + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.snoc (Fin.append (zRef ∘ Fin.castSucc) outliers) zTilde

/-- Acceptance set of candidate outliers `z̃ ∈ Zset` shifting the combined empirical distribution
by at least `φ` in Monte Carlo order-`t` Sliced-Wasserstein distance (`main.tex:749`). -/
def swOutlierStepSet (t : ℝ≥0∞) (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (outliers : Fin m → EuclideanSpace ℝ (Fin d))
    (Zset : Set (EuclideanSpace ℝ (Fin d))) (φ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {zTilde ∈ Zset | ENNReal.ofReal φ ≤ mcSlicedWassersteinEDist t θ
    (TauCeti.Probability.empiricalFiniteMeasure (refWithOutliers zRef outliers))
    (TauCeti.Probability.empiricalFiniteMeasure (candWithOutliers zRef outliers zTilde))}

@[simp] theorem mem_swOutlierStepSet_iff {t : ℝ≥0∞} {θ : Fin L → EuclideanSpace ℝ (Fin d)}
    {zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {outliers : Fin m → EuclideanSpace ℝ (Fin d)}
    {Zset : Set (EuclideanSpace ℝ (Fin d))} {φ : ℝ} {zTilde : EuclideanSpace ℝ (Fin d)} :
    zTilde ∈ swOutlierStepSet t θ zRef outliers Zset φ ↔
      zTilde ∈ Zset ∧ ENNReal.ofReal φ ≤ mcSlicedWassersteinEDist t θ
        (TauCeti.Probability.empiricalFiniteMeasure (refWithOutliers zRef outliers))
        (TauCeti.Probability.empiricalFiniteMeasure
          (candWithOutliers zRef outliers zTilde)) := by rfl

private def swapSumRight (α β γ : Type*) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β where
  toFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr b) => .inr b | .inr c => .inl (.inr c)
  invFun | .inl (.inl a) => .inl (.inl a) | .inl (.inr c) => .inr c | .inr b => .inl (.inr b)
  left_inv := by rintro ((a | b) | c) <;> rfl
  right_inv := by rintro ((a | c) | b) <;> rfl

private def candToRefEquiv (N m : ℕ) : Fin (N + m + 1) ≃ Fin (N + 1 + m) :=
  finSumFinEquiv.symm.trans <| (finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans <|
    (swapSumRight (Fin N) (Fin m) (Fin 1)).trans <|
      (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

private lemma castAdd_one_eq_castSucc {n : ℕ} (i : Fin n) :
    Fin.castAdd 1 i = Fin.castSucc i := rfl
private lemma natAdd_one_zero_eq_last (n : ℕ) : Fin.natAdd n (0 : Fin 1) = Fin.last n := by
  ext; simp

/-- Evaluating `candWithOutliers` at `zRef (Fin.last N)` yields the same empirical measure as
`refWithOutliers`. -/
theorem empiricalFiniteMeasure_candWithOutliers_zExtra
    (zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (outliers : Fin m → EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.empiricalFiniteMeasure
        (candWithOutliers zRef outliers (zRef (Fin.last N))) =
      TauCeti.Probability.empiricalFiniteMeasure (refWithOutliers zRef outliers) := by
  have hcomp : candWithOutliers zRef outliers (zRef (Fin.last N)) =
      refWithOutliers zRef outliers ∘ candToRefEquiv N m := funext fun idx ↦ by
    obtain ⟨ab | r, rfl⟩ := finSumFinEquiv.surjective idx
    · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective ab
      · have heq : candToRefEquiv N m (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) =
            finSumFinEquiv (.inl (finSumFinEquiv (.inl i))) := by
          simp only [candToRefEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.symm_apply_apply, swapSumRight]; rfl
        rw [Function.comp_apply, heq]; dsimp only [candWithOutliers, refWithOutliers]
        rw [finSumFinEquiv_apply_left, castAdd_one_eq_castSucc, Fin.snoc_castSucc,
          finSumFinEquiv_apply_left, Fin.append_left, finSumFinEquiv_apply_left, Fin.append_left,
          finSumFinEquiv_apply_left, castAdd_one_eq_castSucc]; rfl
      · have heq : candToRefEquiv N m (finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))) =
            finSumFinEquiv (.inr j) := by
          simp only [candToRefEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.symm_apply_apply, swapSumRight]; rfl
        rw [Function.comp_apply, heq]; dsimp only [candWithOutliers, refWithOutliers]
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          castAdd_one_eq_castSucc, Fin.snoc_castSucc, Fin.append_right, Fin.append_right]
    · rw [Subsingleton.elim r 0]
      have heq : candToRefEquiv N m (finSumFinEquiv (.inr 0)) =
          finSumFinEquiv (.inl (finSumFinEquiv (.inr 0))) := by
        simp only [candToRefEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.symm_apply_apply, swapSumRight]; rfl
      rw [Function.comp_apply, heq]; dsimp only [candWithOutliers, refWithOutliers]
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        natAdd_one_zero_eq_last, natAdd_one_zero_eq_last, Fin.snoc_last, Fin.append_left]
  rw [hcomp, TauCeti.Probability.empiricalFiniteMeasure_comp_equiv]

/-- In-distribution rejection (`main.tex:748–751`): for `0 < φ`, `zRef (Fin.last N)` never belongs
to `swOutlierStepSet`. -/
theorem zExtra_notMem_swOutlierStepSet (t : ℝ≥0∞) (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (outliers : Fin m → EuclideanSpace ℝ (Fin d))
    (Zset : Set (EuclideanSpace ℝ (Fin d))) {φ : ℝ} (hφ : 0 < φ) :
    zRef (Fin.last N) ∉ swOutlierStepSet t θ zRef outliers Zset φ := by
  intro hmem; have hle := hmem.2
  rw [empiricalFiniteMeasure_candWithOutliers_zExtra, mcSlicedWassersteinEDist_self] at hle
  exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hφ)

/-- Antitonicity of `swOutlierStepSet` in the distance threshold `φ`. -/
theorem swOutlierStepSet_antitone_threshold (t : ℝ≥0∞) (θ : Fin L → EuclideanSpace ℝ (Fin d))
    (zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (outliers : Fin m → EuclideanSpace ℝ (Fin d))
    (Zset : Set (EuclideanSpace ℝ (Fin d))) {φ₁ φ₂ : ℝ} (hφ : φ₁ ≤ φ₂) :
    swOutlierStepSet t θ zRef outliers Zset φ₂ ⊆ swOutlierStepSet t θ zRef outliers Zset φ₁ :=
  fun _ hz ↦ ⟨hz.1, (ENNReal.ofReal_le_ofReal hφ).trans hz.2⟩

private lemma wasserstein_one_dirac_zero_map_empirical {n : ℕ} [Nonempty (Fin n)]
    (u : EuclideanSpace ℝ (Fin d)) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure
      ((TauCeti.Probability.empiricalFiniteMeasure w : Measure _).map (innerProj u)) ∧
    TauCeti.wassersteinEDist 1 (Measure.dirac 0)
        ((TauCeti.Probability.empiricalFiniteMeasure w : Measure _).map (innerProj u)) =
      ((n : ℕ) : ℝ≥0∞)⁻¹ * ∑ idx : Fin n, ENNReal.ofReal |⟪u, w idx⟫_ℝ| := by
  have hmap : ((TauCeti.Probability.empiricalFiniteMeasure w : Measure _).map (innerProj u)) =
      TauCeti.Probability.empiricalFiniteMeasure (innerProj u ∘ w) := by
    simpa using congrArg FiniteMeasure.toMeasure
      (TauCeti.Probability.map_empiricalFiniteMeasure (measurable_innerProj u) w)
  have hprob : IsProbabilityMeasure
      ((TauCeti.Probability.empiricalFiniteMeasure w : Measure _).map (innerProj u)) := by
    rw [hmap]; infer_instance
  refine ⟨hprob, ?_⟩
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 0 _,
    eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable, hmap]
  simp only [eNorm_eq_self]
  rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right]
  simp only [Fintype.card_fin, Function.comp_apply, innerProj_apply, edist_dist, Real.dist_eq,
    zero_sub, abs_neg]

/-- Unconstrained outlier existence (`main.tex:748–751`): for `1 ≤ t < ∞`, `0 < L` with
`‖θ ⟨0, hL⟩‖ = 1`, and any `φ`, `swOutlierStepSet` on `Set.univ` is nonempty. -/
theorem swOutlierStepSet_univ_nonempty {t : ℝ≥0∞} (ht : 1 ≤ t) (ht_top : t ≠ ∞) (hL : 0 < L)
    (θ : Fin L → EuclideanSpace ℝ (Fin d)) (hθ : ‖θ ⟨0, hL⟩‖ = 1)
    (zRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (outliers : Fin m → EuclideanSpace ℝ (Fin d))
    (φ : ℝ) : (swOutlierStepSet t θ zRef outliers Set.univ φ).Nonempty := by
  let l₀ : Fin L := ⟨0, hL⟩
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
  have ht_pos : 0 < t.toReal := ENNReal.toReal_pos ht0 ht_top
  let M : ℕ := N + m + 1
  let u := refWithOutliers zRef outliers
  let φ' : ℝ := max φ 0
  let B : ℝ := ∑ idx : Fin (N + 1 + m), |⟪θ l₀, u idx⟫_ℝ|
  let K : ℝ := (L : ℝ) ^ (1 / t.toReal) * φ'
  let C : ℝ := (M : ℝ) * (B + K)
  let zTilde : EuclideanSpace ℝ (Fin d) := C • θ l₀
  refine ⟨zTilde, Set.mem_univ _, ?_⟩
  let v := candWithOutliers zRef outliers zTilde
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.Probability.empiricalFiniteMeasure u
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.Probability.empiricalFiniteMeasure v
  have _ : Nonempty (Fin (N + 1 + m)) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨_, hμ₀_W⟩ := wasserstein_one_dirac_zero_map_empirical (θ l₀) u
  obtain ⟨_, hν₀_W⟩ := wasserstein_one_dirac_zero_map_empirical (θ l₀) v
  have hW_μ₀ : TauCeti.wassersteinEDist 1 (Measure.dirac 0) (μ.map (innerProj (θ l₀))) ≤
      ENNReal.ofReal B := by
    rw [hμ₀_W, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
    exact (mul_le_mul' (ENNReal.inv_le_one.mpr (by exact_mod_cast (by omega : 1 ≤ N + 1 + m)))
      le_rfl).trans (one_mul _).le
  have hW_ν₀ : ENNReal.ofReal B + ENNReal.ofReal K ≤
      TauCeti.wassersteinEDist 1 (Measure.dirac 0) (ν.map (innerProj (θ l₀))) := by
    rw [hν₀_W]
    have hinner : ⟪θ l₀, v (Fin.last (N + m))⟫_ℝ = C := by
      dsimp only [v, candWithOutliers, zTilde]
      rw [Fin.snoc_last, inner_smul_right, real_inner_self_eq_norm_sq, hθ]; ring
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hK0 : 0 ≤ K := by positivity
    have hle_sum : ENNReal.ofReal C ≤ ∑ idx : Fin M, ENNReal.ofReal |⟪θ l₀, v idx⟫_ℝ| := by
      have hlast : ENNReal.ofReal |⟪θ l₀, v (Fin.last (N + m))⟫_ℝ| = ENNReal.ofReal C := by
        rw [hinner, abs_of_nonneg (by positivity)]
      exact hlast ▸ Finset.single_le_sum (f := fun idx : Fin M ↦ ENNReal.ofReal |⟪θ l₀, v idx⟫_ℝ|)
        (fun _ _ ↦ bot_le) (Finset.mem_univ (Fin.last (N + m)))
    have hC_eq : ((M : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal C =
        ENNReal.ofReal B + ENNReal.ofReal K := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast,
        ENNReal.ofReal_add hB0 hK0, ENNReal.inv_mul_cancel_left
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (ENNReal.natCast_ne_top M)]
    exact hC_eq.symm.trans_le (mul_le_mul' le_rfl hle_sum)
  have hK_le_proj : ENNReal.ofReal K ≤
      MeasureTheory.projectedWassersteinEDist t (innerProj (θ l₀)) μ ν := by
    have htri := (hW_ν₀.trans (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
      (Measure.dirac 0) (μ.map (innerProj (θ l₀))) (ν.map (innerProj (θ l₀))))).trans
      (add_le_add hW_μ₀ le_rfl)
    rw [MeasureTheory.projectedWassersteinEDist_def]
    exact ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htri).trans
      (TauCeti.wassersteinEDist_mono_exponent ht _ _)
  have hrpow_le :
      (ENNReal.ofReal φ') ^ t.toReal ≤ (mcSlicedWassersteinEDist t θ μ ν) ^ t.toReal := by
    rw [mcSlicedWassersteinEDist_rpow ht0 ht_top hL θ μ ν]
    have hsingle := (ENNReal.rpow_le_rpow hK_le_proj ht_pos.le).trans
      (Finset.single_le_sum (f := fun l : Fin L ↦
        (MeasureTheory.projectedWassersteinEDist t (innerProj (θ l)) μ ν) ^ t.toReal)
        (fun _ _ ↦ bot_le) (Finset.mem_univ l₀))
    have hKrpow : (L : ℝ≥0∞)⁻¹ * (ENNReal.ofReal K) ^ t.toReal =
        (ENNReal.ofReal φ') ^ t.toReal := by
      rw [ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.mpr hL), ENNReal.ofReal_natCast,
        ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel ht_pos.ne', ENNReal.rpow_one,
        ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr hL.ne') (ENNReal.natCast_ne_top L)]
    exact hKrpow ▸ mul_le_mul' le_rfl hsingle
  calc ENNReal.ofReal φ ≤ ENNReal.ofReal φ' := ENNReal.ofReal_le_ofReal (le_max_left φ 0)
    _ = ((ENNReal.ofReal φ') ^ t.toReal) ^ (1 / t.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ht_pos.ne', ENNReal.rpow_one]
    _ ≤ ((mcSlicedWassersteinEDist t θ μ ν) ^ t.toReal) ^ (1 / t.toReal) :=
        ENNReal.rpow_le_rpow hrpow_le (by positivity)
    _ = mcSlicedWassersteinEDist t θ μ ν := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ht_pos.ne', ENNReal.rpow_one]

end SlicedWassersteinOutliers

end

end Papers.arxiv_2407_16800
