module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heyang Gong, Chaochao Lu, Yu Zhang,
   "Distribution-consistency Structural Causal Models", arXiv:2401.15911 (v1),
   https://arxiv.org/abs/2401.15911. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15911.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Distribution-Consistency Structural Causal Models

This module formalizes the structural properties, linear additive counterfactual distribution
identity, distribution-consistency rule, probability of consistency, and surrogate-paradox
analysis for Distribution-consistency Structural Causal Models (`DiscoSCM`) from Heyang Gong,
Chaochao Lu, and Yu Zhang, *Distribution-consistency Structural Causal Models*
(`arXiv:2401.15911v1`), formalized under standard Lean axioms inside `Papers.«arxiv-2401.15911»`:

1. **General `DiscoSCM` properties and causal diagrams**:
   irreflexivity of parent sets (`DiscoSCM.notMem_parents_self`), probability-distribution
   validity of the default uniform unit distribution (`isProbDist_uniformUnitDist`), the induced
   causal diagram `DiscoSCM.causalDiagram` and its directed acyclicity
   (`DiscoSCM.isAcyclic_causalDiagram`), surgical incoming-edge deletion under interventions
   (`DiscoSCM.causalDiagram_intervene_eq_deleteInEdges`), and agreement with the factual solution
   when counterfactual and factual noise realizations coincide
   (`DiscoSCM.counterfactualOutcome_eq_sol_of_eq`).
2. **Linear additive `DiscoSCM` counterfactual distribution identity**:
   factual agreement under shared outcome noise
   (`linearDiscoSCM_counterfactualOutcome_out_eq_sol_out`), measure-theoretic distributional
   equivalence `identDistrib_linearDiscoSCM_counterfactualOutcome` for
   $Y^d_u(x) = x + u + E_2(x)$, and concrete standard normal product-measure instantiation
   (`hasLaw_linearDiscoSCM_counterfactualOutcome_gaussian`, `linearDiscoSCM_gaussian_variance_one`).
3. **Distribution-consistency rule in two-variable `DiscoSCM`s**:
   product factorizations of `TwoVarDiscoSCM.jointFactualProb` and
   `TwoVarDiscoSCM.jointCounterfactualTrtProb`, equality of conditional counterfactual and factual
   outcome probabilities
   (`TwoVarDiscoSCM.condCounterfactualTrtProb_self_eq_condFactualOutcomeProb`), and the bridge
   theorem `TwoVarDiscoSCM.isDistConsistent` (together with
   `TwoVarDiscoSCM.isDistConsistent_counterfactualOutcome`) proving that every normalized
   `TwoVarDiscoSCM` satisfies `IsDistConsistent` on its induced finite sample space.
4. **Probability of consistency (`TwoVarDiscoSCM.probConsistency`)**:
   joint counterfactual-factual factorization
   (`TwoVarDiscoSCM.jointCounterfactualFactualProb_eq_mul`), reduction of $\mathrm{PC}(u)$ to
   `indivOutcomeProb` and `condFactualOutcomeProb` whenever the factual event has nonzero
   probability, and a non-degenerate witness `exists_twoVarDiscoSCM_probConsistency_lt_one` with
   $0 < \mathrm{PC}(u) < 1$.
5. **Surrogate paradox in `DiscoSCM`s**:
   closed-form factual and interventional equations for `surrogateParadoxDiscoSCM`, zero
   individual and population causal effect of treatment $T$ on outcome $Y$ alongside strictly
   positive average causal effects $T \to S$ and $S \to Y$ on complementary unit subpopulations
   (both for fixed exogenous realizations and averaged via `discreteExp` over product
   distributions `P_U * P_XE` as well as arbitrary joint distributions `P`), and the concrete
   two-unit witness `surrogateParadox_bool_witness`.

## Source correspondence

- `main.tex` (`\label{def:discoscm}`, interventions and
  counterfactual outcomes, lines 443–493):
  `DiscoSCM.notMem_parents_self`, `isProbDist_uniformUnitDist`, `DiscoSCM.causalDiagram`,
  `DiscoSCM.causalDiagram_def`, `DiscoSCM.causalDiagram_adj`,
  `DiscoSCM.isAcyclic_causalDiagram`, `DiscoSCM.causalDiagram_intervene_eq_deleteInEdges`,
  `DiscoSCM.counterfactualOutcome_eq_sol_of_eq`.
- `main.tex` (`\label{eq:unit_po}`, lines 495–539):
  `linearDiscoSCM_counterfactualOutcome_out_eq_sol_out`,
  `identDistrib_linearDiscoSCM_counterfactualOutcome`,
  `hasLaw_linearDiscoSCM_counterfactualOutcome_gaussian`,
  `linearDiscoSCM_gaussian_variance_one`.
- `main.tex` (`\label{eq:assump:distri-consist_new}`,
  lines 540–560):
  `TwoVarDiscoSCM.jointFactualProb_eq_mul`, `TwoVarDiscoSCM.jointCounterfactualTrtProb_eq_mul`,
  `TwoVarDiscoSCM.jointCounterfactualTrtProb_self_eq_jointFactualProb`,
  `TwoVarDiscoSCM.condFactualOutcomeProb_eq_indivOutcomeProb`,
  `TwoVarDiscoSCM.condCounterfactualTrtProb_eq_indivOutcomeProb`,
  `TwoVarDiscoSCM.condCounterfactualTrtProb_self_eq_condFactualOutcomeProb`,
  `TwoVarDiscoSCM.isDistConsistent`,
  `TwoVarDiscoSCM.isDistConsistent_counterfactualOutcome`.
- `main.tex` (`\label{def:pc}`, `\label{ps}`, lines 564–575):
  `TwoVarDiscoSCM.jointCounterfactualFactualProb_eq_mul`,
  `TwoVarDiscoSCM.probConsistency_eq_indivOutcomeProb`,
  `TwoVarDiscoSCM.probConsistency_eq_condFactualOutcomeProb`,
  `exists_twoVarDiscoSCM_probConsistency_lt_one`.
- `main.tex` (surrogate paradox in `DiscoSCM`s, lines 576–588):
  `surrogateParadox_sol_surr`, `surrogateParadox_sol_out`,
  `surrogateParadox_counterfactual_trt_surr`, `surrogateParadox_counterfactual_trt_out`,
  `surrogateParadox_counterfactual_out_eq`,
  `surrogateParadox_treatment_to_outcome_effect_eq_zero`,
  `surrogateParadox_indiv_treatment_to_surrogate_effect`,
  `surrogateParadox_ave_treatment_to_surrogate_effect`,
  `surrogateParadox_treatment_to_surrogate_effect_pos`,
  `surrogateParadox_counterfactual_surr_out`,
  `surrogateParadox_indiv_surrogate_to_outcome_effect`,
  `surrogateParadox_ave_surrogate_to_outcome_effect`,
  `surrogateParadox_surrogate_to_outcome_effect_pos`,
  `surrogateParadox_popAve_treatment_to_outcome_effect_eq_zero`,
  `surrogateParadox_popAve_treatment_to_surrogate_effect`,
  `surrogateParadox_popAve_treatment_to_surrogate_effect_pos`,
  `surrogateParadox_popAve_surrogate_to_outcome_effect`,
  `surrogateParadox_popAve_surrogate_to_outcome_effect_pos`,
  `surrogateParadox_jointExp_treatment_to_surrogate_effect`,
  `surrogateParadox_jointExp_treatment_to_surrogate_effect_pos`,
  `surrogateParadox_jointExp_surrogate_to_outcome_effect`,
  `surrogateParadox_jointExp_surrogate_to_outcome_effect_pos`,
  `surrogateParadox_bool_witness`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

universe u

public section

/-! ### General `DiscoSCM` Structural Properties and Causal Diagrams -/

section GeneralDiscoSCM

variable {ι : Type*} {Val : ι → Type*} {U E : Type*}

/-- No endogenous variable in a `DiscoSCM` belongs to its own parent set
($\mathrm{Pa}_i \subseteq \mathbf{V} \setminus \{V_i\}$). -/
theorem DiscoSCM.notMem_parents_self (M : DiscoSCM ι Val U E) (i : ι) :
    i ∉ M.parents i :=
  fun h ↦ (WellFounded.irrefl M.hwf).irrefl i h

/-- On any nonempty finite unit population `U`, the uniform unit distribution `uniformUnitDist U`
satisfies `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_uniformUnitDist [Fintype U] [Nonempty U] :
    IsProbDist (uniformUnitDist U) := by
  rw [isProbDist_iff]
  refine ⟨fun u ↦ by rw [uniformUnitDist_apply]; positivity, ?_⟩
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformUnitDist_apply, hcard]

/-- Induced causal diagram of a `DiscoSCM` `M`, defined as the causal diagram of its canonical
`RecursiveSCM` representation `M.toSCM` with a directed edge $j \to i$ iff
$j \in \mathrm{Pa}_i$. -/
def DiscoSCM.causalDiagram (M : DiscoSCM ι Val U E) : Digraph ι :=
  (M.toSCM).causalDiagram

/-- Definitional unfolding of `DiscoSCM.causalDiagram`. -/
theorem DiscoSCM.causalDiagram_def (M : DiscoSCM ι Val U E) :
    M.causalDiagram = (M.toSCM).causalDiagram := by rfl

/-- Adjacency characterization of `DiscoSCM.causalDiagram`: there is a directed edge $j \to i$ if
and only if $j \in M.\mathrm{parents}\;i$. -/
@[simp, grind =]
theorem DiscoSCM.causalDiagram_adj (M : DiscoSCM ι Val U E) (j i : ι) :
    M.causalDiagram.Adj j i ↔ j ∈ M.parents i := by
  rw [DiscoSCM.causalDiagram_def, RecursiveSCM.causalDiagram_adj, DiscoSCM.toSCM_parents]

/-- The causal diagram `M.causalDiagram` of any `DiscoSCM` is directed acyclic. -/
theorem DiscoSCM.isAcyclic_causalDiagram (M : DiscoSCM ι Val U E) :
    M.causalDiagram.IsAcyclic := by
  rw [DiscoSCM.causalDiagram_def]
  exact (M.toSCM).isAcyclic_causalDiagram

/-- Surgical incoming-edge deletion identity: the causal diagram of `M.intervene X x` equals
`M.causalDiagram.deleteInEdges X`. -/
theorem DiscoSCM.causalDiagram_intervene_eq_deleteInEdges
    (M : DiscoSCM ι Val U E) (X : Set ι) (x : ∀ i : ι, Val i) :
    (M.intervene X x).causalDiagram = M.causalDiagram.deleteInEdges X := by
  classical
  ext j i
  rw [DiscoSCM.causalDiagram_adj, Digraph.deleteInEdges_adj, DiscoSCM.causalDiagram_adj,
    DiscoSCM.intervene_parents]
  by_cases hi : i ∈ X <;> simp [hi]

/-- When the counterfactual noise realization equals the factual noise realization `e` and the
factual solution `M.sol u e` agrees with `x` on `X`, `M.counterfactualOutcome X x u e` coincides
with `M.sol u e`. -/
theorem DiscoSCM.counterfactualOutcome_eq_sol_of_eq (M : DiscoSCM ι Val U E)
    {X : Set ι} {x : ∀ i : ι, Val i} {u : U} {e : E}
    (h : ∀ i ∈ X, M.sol u e i = x i) :
    M.counterfactualOutcome X x u e = M.sol u e := by
  rw [← M.toSCM_potentialOutcome, ← M.toSCM_sol]
  refine (M.toSCM).potentialOutcome_eq_sol_of_eq fun i hi ↦ ?_
  rw [M.toSCM_sol]
  exact h i hi

end GeneralDiscoSCM

/-! ### Linear Additive `DiscoSCM` Counterfactual Distribution Identity -/

section LinearDiscoSCM

/-- When the counterfactual outcome noise coincides with the factual noise ($e_2' = e_2$) and
$x = u + e_1$, the counterfactual outcome $Y^d_u(x)$ in `linearDiscoSCM R` agrees with the factual
outcome $Y(u, (e_1, e_2))$. -/
theorem linearDiscoSCM_counterfactualOutcome_out_eq_sol_out {R : Type u} [Add R]
    (y₀ u e₁ e₁' e₂ : R) :
    (linearDiscoSCM R).counterfactualOutcome {.trt} (TwoVar.mkVal (u + e₁) y₀) u (e₁', e₂) .out =
      (linearDiscoSCM R).sol u (e₁, e₂) .out := by
  simp

/-- Measure-theoretic distributional identity for the unit counterfactual outcome
$Y^d_u(x) = x + u + E_2(x)$ in `linearDiscoSCM R`: whenever the counterfactual noise
$E_{2,\mathrm{cf}}(x)$ is identically distributed with the factual noise $E_2$, the random
counterfactual outcome
$\omega \mapsto Y^d_u(x)(E_{1,\mathrm{cf}}(\omega), E_{2,\mathrm{cf}}(x, \omega))$ has the same
distribution as $\omega \mapsto x + u + E_2(\omega)$. -/
theorem identDistrib_linearDiscoSCM_counterfactualOutcome
    {Ω : Type*} {R : Type u} [MeasurableSpace Ω] [MeasurableSpace R] [Add R] [MeasurableAdd R]
    {μ ν : MeasureTheory.Measure Ω} {E₁_cf : Ω → R} {E₂_cf : R → Ω → R} {E₂ : Ω → R}
    (x y₀ u : R) (hE₂ : IdentDistrib (E₂_cf x) E₂ μ ν) :
    IdentDistrib
      (fun ω ↦ (linearDiscoSCM R).counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) u
        (E₁_cf ω, E₂_cf x ω) .out)
      (fun ω ↦ x + u + E₂ ω) μ ν := by
  simp only [linearDiscoSCM_counterfactualOutcome_out]
  exact hE₂.comp (measurable_const_add (x + u))

/-- Concrete standard-normal product-measure instantiation of Example 2 (`main.tex:514–537`)
for `linearDiscoSCM ℝ`: on `ℝ × ℝ × ℝ × ℝ` with four-fold product measure
`γ.prod (γ.prod (γ.prod γ))` (`γ = gaussianReal 0 1`) representing independent standard normal
variables `(U, E₁, E₂, E₂_cf)`, each coordinate has law `gaussianReal 0 1`, `IdentDistrib` holds
between the counterfactual outcome $Y^d_u(x)$ and $x + u + E_2$, and for any unit `u` and
intervention `x`, $Y^d_u(x)$ has law `gaussianReal (x + u) 1`. -/
theorem hasLaw_linearDiscoSCM_counterfactualOutcome_gaussian (x y₀ u : ℝ) :
    let γ : MeasureTheory.Measure ℝ := gaussianReal 0 1
    let μ : MeasureTheory.Measure (ℝ × ℝ × ℝ × ℝ) := γ.prod (γ.prod (γ.prod γ))
    HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) (gaussianReal 0 1) μ ∧
    HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.1) (gaussianReal 0 1) μ ∧
    HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) (gaussianReal 0 1) μ ∧
    HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.2) (gaussianReal 0 1) μ ∧
    IdentDistrib
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ (linearDiscoSCM ℝ).counterfactualOutcome {.trt}
        (TwoVar.mkVal x y₀) u (ω.2.1, ω.2.2.2) .out)
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ x + u + ω.2.2.1) μ μ ∧
    HasLaw
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ (linearDiscoSCM ℝ).counterfactualOutcome {.trt}
        (TwoVar.mkVal x y₀) u (ω.2.1, ω.2.2.2) .out)
      (gaussianReal (x + u) 1) μ := by
  intro γ μ
  have hU : HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.1) γ μ :=
    (MeasureTheory.measurePreserving_fst (μ := γ) (ν := γ.prod (γ.prod γ))).hasLaw
  have h2 : MeasureTheory.MeasurePreserving
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2) μ (γ.prod (γ.prod γ)) :=
    MeasureTheory.measurePreserving_snd
  have hE₁ : HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.1) γ μ :=
    (MeasureTheory.measurePreserving_fst.comp h2).hasLaw
  have h22 : MeasureTheory.MeasurePreserving
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2) μ (γ.prod γ) :=
    MeasureTheory.measurePreserving_snd.comp h2
  have hE₂ : HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) γ μ :=
    (MeasureTheory.measurePreserving_fst.comp h22).hasLaw
  have hE₂cf : HasLaw (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.2) γ μ :=
    (MeasureTheory.measurePreserving_snd.comp h22).hasLaw
  have hIdent : IdentDistrib
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ (linearDiscoSCM ℝ).counterfactualOutcome {.trt}
        (TwoVar.mkVal x y₀) u (ω.2.1, ω.2.2.2) .out)
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ x + u + ω.2.2.1) μ μ :=
    identDistrib_linearDiscoSCM_counterfactualOutcome
      (E₁_cf := fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.1)
      (E₂_cf := fun _ (ω : ℝ × ℝ × ℝ × ℝ) ↦ ω.2.2.2)
      (E₂ := fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2.1) x y₀ u (hE₂cf.identDistrib hE₂)
  have hLaw : HasLaw
      (fun ω : ℝ × ℝ × ℝ × ℝ ↦ (linearDiscoSCM ℝ).counterfactualOutcome {.trt}
        (TwoVar.mkVal x y₀) u (ω.2.1, ω.2.2.2) .out)
      (gaussianReal (x + u) 1) μ := by
    simp only [linearDiscoSCM_counterfactualOutcome_out]
    simpa only [zero_add] using gaussianReal_const_add hE₂cf (x + u)
  exact ⟨hU, hE₁, hE₂, hE₂cf, hIdent, hLaw⟩

/-- Non-degeneracy of the unit counterfactual outcome in the Gaussian `linearDiscoSCM ℝ`:
$Y^d_u(x)$ has unit variance `1 ≠ 0` under the four-fold standard normal product measure,
confirming that the unit counterfactual outcome remains a non-degenerate random variable. -/
theorem linearDiscoSCM_gaussian_variance_one (x y₀ u : ℝ) :
    let γ : MeasureTheory.Measure ℝ := gaussianReal 0 1
    let μ : MeasureTheory.Measure (ℝ × ℝ × ℝ × ℝ) := γ.prod (γ.prod (γ.prod γ))
    Var[fun ω : ℝ × ℝ × ℝ × ℝ ↦ (linearDiscoSCM ℝ).counterfactualOutcome {.trt}
      (TwoVar.mkVal x y₀) u (ω.2.1, ω.2.2.2) .out; μ] = 1 := by
  intro γ μ
  have hLaw := (hasLaw_linearDiscoSCM_counterfactualOutcome_gaussian x y₀ u).2.2.2.2.2
  have hId := hLaw.identDistrib (MeasureTheory.MeasurePreserving.id (gaussianReal (x + u) 1)).hasLaw
  simpa using hId.variance_eq.trans variance_id_gaussianReal

end LinearDiscoSCM

/-! ### Distribution-Consistency Rule and Probability of Consistency in `TwoVarDiscoSCM` -/

namespace TwoVarDiscoSCM

section DistributionConsistencyAndPC

variable {U E₁ E₂ : Type*} {τ α : Type u}
  [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]

/-- Factorization of the joint factual probability in a two-variable `DiscoSCM`:
$P(Y = y, X = x, U = u) = P(u) P(f_1(E_1; u) = x) P(f_2(x, E_2; u) = y)$. -/
theorem jointFactualProb_eq_mul (D : TwoVarDiscoSCM U E₁ E₂ τ α) (u : U) (x : τ) (y : α) :
    D.jointFactualProb u x y = D.unitDist u * D.trtProb u x * D.indivOutcomeProb u x y := by
  rw [jointFactualProb_def, trtProb_def, indivOutcomeProb_def, mul_assoc]
  congr 1
  have hfilter :
      (Finset.univ : Finset (E₁ × E₂)).filter
        (fun p ↦ D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y) =
      (Finset.univ.filter (fun e₁ : E₁ ↦ D.f₁ e₁ u = x)) ×ˢ
        (Finset.univ.filter (fun e₂ : E₂ ↦ D.f₂ x e₂ u = y)) := by
    ext ⟨e₁, e₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [h₁] at h₂
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁]
      exact ⟨rfl, h₂⟩
  rw [hfilter, Finset.sum_product, ← Finset.sum_mul_sum]

/-- Factorization of the joint counterfactual-treatment probability in a two-variable `DiscoSCM`
when $\sum_{e_2} P(e_2) = 1$:
$P(Y^d(x_{\mathrm{cf}}) = y_{\mathrm{cf}}, X = x_{\mathrm{obs}}, U = u)
  = P(u) P(f_1(E_1; u) = x_{\mathrm{obs}})
    P(f_2(x_{\mathrm{cf}}, E_2(x_{\mathrm{cf}}); u) = y_{\mathrm{cf}})$. -/
theorem jointCounterfactualTrtProb_eq_mul (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hE2 : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1) (u : U) (x_cf x_obs : τ) (y_cf : α) :
    D.jointCounterfactualTrtProb u x_cf x_obs y_cf =
      D.unitDist u * D.trtProb u x_obs * D.indivOutcomeProb u x_cf y_cf := by
  rw [jointCounterfactualTrtProb_def, trtProb_def, indivOutcomeProb_def, mul_assoc]
  congr 1
  have hfilter :
      (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter
        (fun q ↦ D.f₂ x_cf q.2 u = y_cf ∧ D.f₁ q.1.1 u = x_obs) =
      ((Finset.univ.filter (fun e₁ : E₁ ↦ D.f₁ e₁ u = x_obs)) ×ˢ (Finset.univ : Finset E₂)) ×ˢ
        (Finset.univ.filter (fun e₂ : E₂ ↦ D.f₂ x_cf e₂ u = y_cf)) := by
    ext ⟨⟨e₁, e₂⟩, e₂_cf⟩
    simp [and_comm]
  rw [hfilter, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, hE2, mul_one]

/-- When the counterfactual treatment coincides with the observed treatment
($x_{\mathrm{cf}} = x$), the joint counterfactual-treatment probability equals the joint factual
probability: $P(Y^d(x) = y, X = x, U = u) = P(Y = y, X = x, U = u)$. -/
theorem jointCounterfactualTrtProb_self_eq_jointFactualProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hE2 : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1) (u : U) (x : τ) (y : α) :
    D.jointCounterfactualTrtProb u x x y = D.jointFactualProb u x y := by
  rw [D.jointCounterfactualTrtProb_eq_mul hE2, D.jointFactualProb_eq_mul]

/-- When $P(u) \neq 0$ and $P(X = x \mid U = u) \neq 0$, the conditional factual outcome
probability $P(Y = y \mid X = x, U = u)$ equals the unit-level outcome probability
$P(y_x; u) = P(f_2(x, E_2; u) = y)$. -/
theorem condFactualOutcomeProb_eq_indivOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    {u : U} {x : τ} (y : α) (hU : D.unitDist u ≠ 0) (hX : D.trtProb u x ≠ 0) :
    D.condFactualOutcomeProb u x y = D.indivOutcomeProb u x y := by
  rw [condFactualOutcomeProb_def, D.jointFactualProb_eq_mul,
    mul_div_cancel_left₀ _ (mul_ne_zero hU hX)]

/-- When $\sum_{e_2} P(e_2) = 1$, $P(u) \neq 0$, and $P(X = x_{\mathrm{obs}} \mid U = u) \neq 0$,
the conditional counterfactual outcome probability
$P(Y^d(x_{\mathrm{cf}}) = y_{\mathrm{cf}} \mid X = x_{\mathrm{obs}}, U = u)$ equals
$P(y_{\mathrm{cf}, x_{\mathrm{cf}}}; u)$. -/
theorem condCounterfactualTrtProb_eq_indivOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hE2 : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1) {u : U} (x_cf : τ) {x_obs : τ} (y_cf : α)
    (hU : D.unitDist u ≠ 0) (hX : D.trtProb u x_obs ≠ 0) :
    D.condCounterfactualTrtProb u x_cf x_obs y_cf = D.indivOutcomeProb u x_cf y_cf := by
  rw [condCounterfactualTrtProb_def, D.jointCounterfactualTrtProb_eq_mul hE2,
    mul_div_cancel_left₀ _ (mul_ne_zero hU hX)]

/-- Distribution-consistency rule in two-variable `DiscoSCM`s: for any unit $u$, treatment $x$,
and outcome value $y$,
$P(Y^d(x) = y \mid X = x, U = u) = P(Y = y \mid X = x, U = u)$
whenever $\sum_{e_2} P(e_2) = 1$. -/
theorem condCounterfactualTrtProb_self_eq_condFactualOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hE2 : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1) (u : U) (x : τ) (y : α) :
    D.condCounterfactualTrtProb u x x y = D.condFactualOutcomeProb u x y := by
  rw [condCounterfactualTrtProb_def, condFactualOutcomeProb_def,
    D.jointCounterfactualTrtProb_self_eq_jointFactualProb hE2]

private lemma sum_filter_unit_eq [Fintype U] [DecidableEq U]
    (P_U : U → ℝ) (P_N : (E₁ × E₂) × E₂ → ℝ) (u : U)
    (Φ : U × (E₁ × E₂) × E₂ → Prop) [DecidablePred Φ] :
    (∑ q ∈ (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter
        (fun q ↦ Φ q ∧ q.1 = u), P_U q.1 * P_N q.2) =
      P_U u * ∑ r ∈ (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter (fun r ↦ Φ (u, r)),
        P_N r := by
  have hfilt :
      (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter (fun q ↦ Φ q ∧ q.1 = u) =
        ({u} : Finset U) ×ˢ (Finset.univ.filter (fun r ↦ Φ (u, r))) := by
    ext ⟨u', r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    exact ⟨fun ⟨hΦ, hu⟩ ↦ ⟨hu, hu ▸ hΦ⟩, fun ⟨hu, hΦ⟩ ↦ ⟨hu.symm ▸ hΦ, hu⟩⟩
  rw [hfilt, Finset.sum_product, Finset.sum_singleton, Finset.mul_sum]

end DistributionConsistencyAndPC

section SampleSpaceDistributionConsistency

/-- Sample-space distribution-consistency theorem for `TwoVarDiscoSCM`: on the finite product
sample space `U × (E₁ × E₂) × E₂` equipped with the product probability mass function combining
`D.unitDist`, `D.trtNoiseDist`, and independent factual and counterfactual draws from
`D.outNoiseDist`, factual variables `X(q) = D.toDiscoSCM.sol q.1 q.2.1 .trt` and
`Y(q) = D.toDiscoSCM.sol q.1 q.2.1 .out`, and counterfactual outcome
`Y^d(x)(q) = D.f₂ x q.2.2 q.1`, any `TwoVarDiscoSCM` with $\sum_{e_2} P(e_2) = 1$ satisfies
`IsDistConsistent`. -/
theorem isDistConsistent {U E₁ E₂ : Type*} {τ α : Type u}
    [Fintype U] [Fintype E₁] [Fintype E₂] (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hE2 : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1) :
    IsDistConsistent
      (fun q : U × (E₁ × E₂) × E₂ ↦
        D.unitDist q.1 *
          (D.trtNoiseDist q.2.1.1 * D.outNoiseDist q.2.1.2 * D.outNoiseDist q.2.2))
      (fun q ↦ q.1)
      (fun q ↦ D.toDiscoSCM.sol q.1 q.2.1 .trt)
      (fun q ↦ D.toDiscoSCM.sol q.1 q.2.1 .out)
      (fun x q ↦ D.f₂ x q.2.2 q.1) := by
  classical
  rw [isDistConsistent_iff]
  intro u x y
  rw [discreteCondProb_def, discreteCondProb_def]
  congr 1
  have hlhs :
      (∑ q ∈ (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter
          (fun q ↦ D.f₂ x q.2.2 q.1 = y ∧ (D.toDiscoSCM.sol q.1 q.2.1 .trt = x ∧ q.1 = u)),
        D.unitDist q.1 *
          (D.trtNoiseDist q.2.1.1 * D.outNoiseDist q.2.1.2 * D.outNoiseDist q.2.2)) =
      D.jointCounterfactualTrtProb u x x y := by
    have hfilt :
        (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter
          (fun q ↦ D.f₂ x q.2.2 q.1 = y ∧ (D.toDiscoSCM.sol q.1 q.2.1 .trt = x ∧ q.1 = u)) =
        (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter
          (fun q ↦ (D.f₂ x q.2.2 q.1 = y ∧ D.f₁ q.2.1.1 q.1 = x) ∧ q.1 = u) := by
      ext q
      simp [D.toDiscoSCM_def, and_assoc]
    rw [hfilt, sum_filter_unit_eq D.unitDist
      (fun r ↦ D.trtNoiseDist r.1.1 * D.outNoiseDist r.1.2 * D.outNoiseDist r.2) u
      (fun q ↦ D.f₂ x q.2.2 q.1 = y ∧ D.f₁ q.2.1.1 q.1 = x),
      ← D.jointCounterfactualTrtProb_def]
  have hrhs :
      (∑ q ∈ (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter
          (fun q ↦ D.toDiscoSCM.sol q.1 q.2.1 .out = y ∧
            (D.toDiscoSCM.sol q.1 q.2.1 .trt = x ∧ q.1 = u)),
        D.unitDist q.1 *
          (D.trtNoiseDist q.2.1.1 * D.outNoiseDist q.2.1.2 * D.outNoiseDist q.2.2)) =
      D.jointFactualProb u x y := by
    have hfilt :
        (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter
          (fun q ↦ D.toDiscoSCM.sol q.1 q.2.1 .out = y ∧
            (D.toDiscoSCM.sol q.1 q.2.1 .trt = x ∧ q.1 = u)) =
        (Finset.univ : Finset (U × (E₁ × E₂) × E₂)).filter
          (fun q ↦ (D.f₁ q.2.1.1 q.1 = x ∧ D.f₂ (D.f₁ q.2.1.1 q.1) q.2.1.2 q.1 = y) ∧
            q.1 = u) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.toDiscoSCM_def,
        DiscoSCM.sol_ofTwoVar_out, DiscoSCM.sol_ofTwoVar_trt]
      tauto
    rw [hfilt, sum_filter_unit_eq D.unitDist
      (fun r ↦ D.trtNoiseDist r.1.1 * D.outNoiseDist r.1.2 * D.outNoiseDist r.2) u
      (fun q ↦ D.f₁ q.2.1.1 q.1 = x ∧ D.f₂ (D.f₁ q.2.1.1 q.1) q.2.1.2 q.1 = y)]
    have hprod :
        (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter
          (fun r ↦ D.f₁ r.1.1 u = x ∧ D.f₂ (D.f₁ r.1.1 u) r.1.2 u = y) =
        ((Finset.univ : Finset (E₁ × E₂)).filter
          (fun p ↦ D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y)) ×ˢ
          (Finset.univ : Finset E₂) := by
      ext ⟨p, e₂_cf⟩
      simp
    rw [hprod, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, hE2, mul_one, ← D.jointFactualProb_def]
  rw [hlhs, hrhs, D.jointCounterfactualTrtProb_self_eq_jointFactualProb hE2]

/-- Formulation of `TwoVarDiscoSCM.isDistConsistent` directly in terms of
`D.toDiscoSCM.counterfactualOutcome {.trt} (TwoVar.mkVal x y₀)` at counterfactual noise
`(q.2.1.1, q.2.2)`. -/
theorem isDistConsistent_counterfactualOutcome {U E₁ E₂ : Type*} {τ α : Type u}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ τ α) (y₀ : α)
    (hE2 : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1) :
    IsDistConsistent
      (fun q : U × (E₁ × E₂) × E₂ ↦
        D.unitDist q.1 *
          (D.trtNoiseDist q.2.1.1 * D.outNoiseDist q.2.1.2 * D.outNoiseDist q.2.2))
      (fun q ↦ q.1)
      (fun q ↦ D.toDiscoSCM.sol q.1 q.2.1 .trt)
      (fun q ↦ D.toDiscoSCM.sol q.1 q.2.1 .out)
      (fun x q ↦ D.toDiscoSCM.counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) q.1
        (q.2.1.1, q.2.2) .out) := by
  have hcf :
      (fun x (q : U × (E₁ × E₂) × E₂) ↦
        D.toDiscoSCM.counterfactualOutcome {.trt} (TwoVar.mkVal x y₀) q.1
          (q.2.1.1, q.2.2) .out) =
      (fun x q ↦ D.f₂ x q.2.2 q.1) := by
    ext x q
    simp [D.toDiscoSCM_def]
  rw [hcf]
  exact D.isDistConsistent hE2

end SampleSpaceDistributionConsistency

section ProbConsistencyFactorization

variable {U E₁ E₂ : Type*} {τ α : Type u}
  [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]

/-- Factorization of the joint counterfactual-factual probability in a two-variable `DiscoSCM`:
$P(Y^d(x_{\mathrm{cf}}) = y_{\mathrm{cf}}, X = x_{\mathrm{obs}}, Y = y_{\mathrm{obs}}, U = u)
  = P(y_{\mathrm{cf}, x_{\mathrm{cf}}}; u)
    P(Y = y_{\mathrm{obs}}, X = x_{\mathrm{obs}}, U = u)$. -/
theorem jointCounterfactualFactualProb_eq_mul (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (u : U) (x_cf x_obs : τ) (y_cf y_obs : α) :
    D.jointCounterfactualFactualProb u x_cf x_obs y_cf y_obs =
      D.indivOutcomeProb u x_cf y_cf * D.jointFactualProb u x_obs y_obs := by
  rw [jointCounterfactualFactualProb_def, indivOutcomeProb_def, jointFactualProb_def]
  have hfilter :
      (Finset.univ : Finset ((E₁ × E₂) × E₂)).filter
        (fun q ↦ D.f₂ x_cf q.2 u = y_cf ∧ D.f₁ q.1.1 u = x_obs ∧
          D.f₂ (D.f₁ q.1.1 u) q.1.2 u = y_obs) =
      ((Finset.univ : Finset (E₁ × E₂)).filter
        (fun p ↦ D.f₁ p.1 u = x_obs ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y_obs)) ×ˢ
        (Finset.univ.filter (fun e₂ : E₂ ↦ D.f₂ x_cf e₂ u = y_cf)) := by
    ext ⟨⟨e₁, e₂⟩, e₂_cf⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    tauto
  rw [hfilter, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  ring

/-- Whenever the factual observation $(X = x, Y = y, U = u)$ has nonzero probability, the
probability of consistency $\mathrm{PC}(u) = P(Y^d(x) = y \mid X = x, Y = y, U = u)$ equals the
individual counterfactual outcome probability $P(y_x; u) = P(f_2(x, E_2(x); u) = y)$. -/
theorem probConsistency_eq_indivOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    {u : U} {x : τ} {y : α} (h : D.jointFactualProb u x y ≠ 0) :
    D.probConsistency u x y = D.indivOutcomeProb u x y := by
  rw [probConsistency_def, D.jointCounterfactualFactualProb_eq_mul,
    mul_div_cancel_right₀ _ h]

/-- Whenever the factual observation $(X = x, Y = y, U = u)$ has nonzero probability, the
probability of consistency $\mathrm{PC}(u)$ coincides with the conditional factual outcome
probability $P(Y = y \mid X = x, U = u)$. -/
theorem probConsistency_eq_condFactualOutcomeProb (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    {u : U} {x : τ} {y : α} (h : D.jointFactualProb u x y ≠ 0) :
    D.probConsistency u x y = D.condFactualOutcomeProb u x y := by
  have hmul : D.unitDist u * D.trtProb u x * D.indivOutcomeProb u x y ≠ 0 := by
    rwa [← D.jointFactualProb_eq_mul]
  have hUX : D.unitDist u * D.trtProb u x ≠ 0 := left_ne_zero_of_mul hmul
  rw [D.probConsistency_eq_indivOutcomeProb h,
    D.condFactualOutcomeProb_eq_indivOutcomeProb y (left_ne_zero_of_mul hUX)
      (right_ne_zero_of_mul hUX)]

end ProbConsistencyFactorization

end TwoVarDiscoSCM

/-- Non-degeneracy of the probability of consistency in `DiscoSCM`s: there exists a normalized
`TwoVarDiscoSCM` over finite probability spaces (`IsProbDist` on unit and noise distributions)
where the factual observation `(X = true, Y = true, U = ())` has strictly positive probability
$1/4 > 0$ yet $\mathrm{PC}(()) = 1/2 < 1$, contrasting with the degenerate value $1$ in standard
SCMs. -/
theorem exists_twoVarDiscoSCM_probConsistency_lt_one :
    ∃ D : TwoVarDiscoSCM Unit Bool Bool Bool Bool,
      IsProbDist D.unitDist ∧
      IsProbDist D.trtNoiseDist ∧
      IsProbDist D.outNoiseDist ∧
      0 < D.jointFactualProb () true true ∧
      D.probConsistency () true true = 1 / 2 ∧
      D.probConsistency () true true < 1 := by
  let D : TwoVarDiscoSCM Unit Bool Bool Bool Bool :=
    { unitDist := fun _ ↦ 1
      trtNoiseDist := fun _ ↦ 1 / 2
      outNoiseDist := fun _ ↦ 1 / 2
      f₁ := fun e₁ _ ↦ e₁
      f₂ := fun _ e₂ _ ↦ e₂ }
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isProbDist_const_one
  · rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num, by simp [D]⟩
  · rw [isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num, by simp [D]⟩
  · have hfact : D.jointFactualProb () true true = 1 / 4 := by
      rw [D.jointFactualProb_eq_mul, D.trtProb_def, D.indivOutcomeProb_def]
      have h1 : (Finset.univ : Finset Bool).filter (fun e : Bool ↦ e = true) = {true} := by decide
      simp only [D, h1, Finset.sum_singleton]
      norm_num
    linarith
  · have hfact : D.jointFactualProb () true true ≠ 0 := by
      rw [D.jointFactualProb_eq_mul, D.trtProb_def, D.indivOutcomeProb_def]
      have h1 : (Finset.univ : Finset Bool).filter (fun e : Bool ↦ e = true) = {true} := by decide
      simp only [D, h1, Finset.sum_singleton]
      norm_num
    rw [D.probConsistency_eq_indivOutcomeProb hfact, D.indivOutcomeProb_def]
    have h1 : (Finset.univ : Finset Bool).filter (fun e : Bool ↦ e = true) = {true} := by decide
    simp only [D, h1, Finset.sum_singleton]
  · have hfact : D.jointFactualProb () true true ≠ 0 := by
      rw [D.jointFactualProb_eq_mul, D.trtProb_def, D.indivOutcomeProb_def]
      have h1 : (Finset.univ : Finset Bool).filter (fun e : Bool ↦ e = true) = {true} := by decide
      simp only [D, h1, Finset.sum_singleton]
      norm_num
    rw [D.probConsistency_eq_indivOutcomeProb hfact, D.indivOutcomeProb_def]
    have h1 : (Finset.univ : Finset Bool).filter (fun e : Bool ↦ e = true) = {true} := by decide
    simp only [D, h1, Finset.sum_singleton]
    norm_num

/-! ### Interpretation of the Surrogate Paradox in `DiscoSCM`s -/

section SurrogateParadox

variable {U X E₁ E₂ E₃ R : Type*}

/-- Factual surrogate value in `surrogateParadoxDiscoSCM`:
$S = (g_1(x, e_1; u) + g_2(x, e_2)) \mathbf{1}_{u \in A}$. -/
@[simp, grind =]
theorem surrogateParadox_sol_surr [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X) (u : U) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).sol u (e₁, e₂, e₃) .surr =
      if u ∈ A then g₁ x e₁ u + g₂ x e₂ else 0 := by
  rw [DiscoSCM.sol_eq, surrogateParadox_mech_surr, surrogateParadox_sol_trt]

/-- Factual outcome identity in `surrogateParadoxDiscoSCM`: because $A$ and $A' = A^c$ are
disjoint, $Y = ((T + g_2(X, E_2)) \mathbf{1}_{U \in A} + g_3(X, E_3)) \mathbf{1}_{U \notin A}
= g_3(X, E_3) \mathbf{1}_{U \notin A}$, independent of $T$, $g_1$, and $g_2$. -/
@[simp, grind =]
theorem surrogateParadox_sol_out [AddZeroClass R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X) (u : U) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).sol u (e₁, e₂, e₃) .out =
      if u ∈ A then 0 else g₃ x e₃ := by
  rw [DiscoSCM.sol_eq, surrogateParadox_mech_out, surrogateParadox_sol_surr]
  split_ifs with hu
  · rfl
  · exact zero_add (g₃ x e₃)

/-- Under treatment intervention $\mathrm{do}(T = t)$, the counterfactual surrogate in
`surrogateParadoxDiscoSCM` is $S^d_u(t) = (t + g_2(x, e_2)) \mathbf{1}_{u \in A}$. -/
@[simp]
theorem surrogateParadox_counterfactual_trt_surr [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X) (t : R) (u : U) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t) u (e₁, e₂, e₃) .surr =
      if u ∈ A then t + g₂ x e₂ else 0 := by
  have hsurr : (SurrogateVar.surr : SurrogateVar) ∉ ({SurrogateVar.trt} : Set SurrogateVar) := by
    simp
  rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hsurr, surrogateParadox_mech_surr,
    DiscoSCM.counterfactualOutcome_of_mem _ _ _ _ _ (Set.mem_singleton SurrogateVar.trt)]

/-- Under treatment intervention $\mathrm{do}(T = t)$, the counterfactual outcome in
`surrogateParadoxDiscoSCM` is $Y^d_u(t) = g_3(x, e_3) \mathbf{1}_{u \notin A}$, which does not
depend on the intervened treatment value $t$. -/
@[simp]
theorem surrogateParadox_counterfactual_trt_out [AddZeroClass R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X) (t : R) (u : U) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t) u (e₁, e₂, e₃) .out =
      if u ∈ A then 0 else g₃ x e₃ := by
  have hout : (SurrogateVar.out : SurrogateVar) ∉ ({SurrogateVar.trt} : Set SurrogateVar) := by
    simp
  rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hout, surrogateParadox_mech_out,
    surrogateParadox_counterfactual_trt_surr]
  split_ifs with hu
  · rfl
  · exact zero_add (g₃ x e₃)

/-- In `surrogateParadoxDiscoSCM`, the counterfactual outcome $Y^d_u(t)$ under
$\mathrm{do}(T = t)$ is invariant under changes to the treatment level $t$. -/
theorem surrogateParadox_counterfactual_out_eq [AddZeroClass R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) (x : X) (t₁ t₂ : R) (u : U) (e : E₁ × E₂ × E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t₁) u e .out =
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t₂) u e .out := by
  classical
  rcases e with ⟨e₁, e₂, e₃⟩
  simp

/-- In `surrogateParadoxDiscoSCM`, the individual causal effect of treatment $T$ on outcome $Y$ is
identically zero ($Y^d_u(t_2) - Y^d_u(t_1) = 0$) for every unit $u \in U$. -/
@[simp]
theorem surrogateParadox_treatment_to_outcome_effect_eq_zero [AddGroup R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) (x : X) (t₁ t₂ : R) (u : U) (e : E₁ × E₂ × E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t₂) u e .out -
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t₁) u e .out = 0 := by
  rw [surrogateParadox_counterfactual_out_eq g₁ g₂ g₃ A x t₂ t₁ u e, sub_self]

/-- In `surrogateParadoxDiscoSCM`, the individual causal effect of treatment $T$ on surrogate $S$
between levels $t_1$ and $t_2$ is $(t_2 - t_1) \mathbf{1}_{u \in A}$. -/
theorem surrogateParadox_indiv_treatment_to_surrogate_effect [AddCommGroup R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X) (t₁ t₂ : R) (u : U)
    (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t₂) u (e₁, e₂, e₃) .surr -
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.trt} (fun _ ↦ t₁) u (e₁, e₂, e₃) .surr =
      if u ∈ A then t₂ - t₁ else 0 := by
  simp only [surrogateParadox_counterfactual_trt_surr]
  split_ifs with hu
  · abel
  · exact sub_zero 0

/-- The population average causal effect of treatment $T$ on surrogate $S$ across a unit
distribution $P_U$ equals $(t_2 - t_1) P(U \in A)$. -/
theorem surrogateParadox_ave_treatment_to_surrogate_effect [Fintype U]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) [DecidablePred (· ∈ A)] (P_U : U → ℝ) (x : X) (t₁ t₂ : ℝ)
    (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (∑ u : U, P_U u *
      ((surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.trt} (fun _ ↦ t₂) u (e₁, e₂, e₃) .surr -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.trt} (fun _ ↦ t₁) u (e₁, e₂, e₃) .surr)) =
      (t₂ - t₁) * ∑ u ∈ Finset.univ.filter (· ∈ A), P_U u := by
  simp only [surrogateParadox_indiv_treatment_to_surrogate_effect, mul_ite, mul_zero,
    ← Finset.sum_filter, ← Finset.sum_mul, mul_comm]

/-- When $t_1 < t_2$ and the subpopulation $A$ has strictly positive mass $P(U \in A) > 0$,
treatment $T$ has a strictly positive population average causal effect on the surrogate $S$. -/
theorem surrogateParadox_treatment_to_surrogate_effect_pos [Fintype U]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) [DecidablePred (· ∈ A)] (P_U : U → ℝ) (x : X) {t₁ t₂ : ℝ}
    (e₁ : E₁) (e₂ : E₂) (e₃ : E₃)
    (ht : t₁ < t₂) (hA : 0 < ∑ u ∈ Finset.univ.filter (· ∈ A), P_U u) :
    0 < ∑ u : U, P_U u *
      ((surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.trt} (fun _ ↦ t₂) u (e₁, e₂, e₃) .surr -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.trt} (fun _ ↦ t₁) u (e₁, e₂, e₃) .surr) := by
  rw [surrogateParadox_ave_treatment_to_surrogate_effect]
  exact mul_pos (sub_pos.mpr ht) hA

/-- Under surrogate intervention $\mathrm{do}(S = s)$, the counterfactual outcome in
`surrogateParadoxDiscoSCM` is $Y^d_u(S = s) = (s + g_3(x, e_3)) \mathbf{1}_{u \notin A}$. -/
@[simp]
theorem surrogateParadox_counterfactual_surr_out [Add R] [Zero R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X) (s : R) (u : U) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.surr} (fun _ ↦ s) u (e₁, e₂, e₃) .out =
      if u ∈ A then 0 else s + g₃ x e₃ := by
  have hout : (SurrogateVar.out : SurrogateVar) ∉ ({SurrogateVar.surr} : Set SurrogateVar) := by
    simp
  rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hout, surrogateParadox_mech_out,
    DiscoSCM.counterfactualOutcome_of_mem _ _ _ _ _ (Set.mem_singleton SurrogateVar.surr)]

/-- In `surrogateParadoxDiscoSCM`, the individual causal effect of surrogate $S$ on outcome $Y$
between levels $s_1$ and $s_2$ is $(s_2 - s_1) \mathbf{1}_{u \notin A}$. -/
theorem surrogateParadox_indiv_surrogate_to_outcome_effect [AddCommGroup R]
    (g₁ : X → E₁ → U → R) (g₂ : X → E₂ → R) (g₃ : X → E₃ → R)
    (A : Set U) [DecidablePred (· ∈ A)] (x : X) (s₁ s₂ : R) (u : U)
    (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.surr} (fun _ ↦ s₂) u (e₁, e₂, e₃) .out -
    (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
      {.surr} (fun _ ↦ s₁) u (e₁, e₂, e₃) .out =
      if u ∈ A then 0 else s₂ - s₁ := by
  simp only [surrogateParadox_counterfactual_surr_out]
  split_ifs with hu
  · exact sub_zero 0
  · abel

/-- The population average causal effect of surrogate $S$ on outcome $Y$ across a unit
distribution $P_U$ equals $(s_2 - s_1) P(U \notin A)$. -/
theorem surrogateParadox_ave_surrogate_to_outcome_effect [Fintype U]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) [DecidablePred (· ∈ A)] (P_U : U → ℝ) (x : X) (s₁ s₂ : ℝ)
    (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (∑ u : U, P_U u *
      ((surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.surr} (fun _ ↦ s₂) u (e₁, e₂, e₃) .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.surr} (fun _ ↦ s₁) u (e₁, e₂, e₃) .out)) =
      (s₂ - s₁) * ∑ u ∈ Finset.univ.filter (· ∉ A), P_U u := by
  have hite : ∀ u : U, (if u ∈ A then (0 : ℝ) else s₂ - s₁) =
      if u ∉ A then s₂ - s₁ else 0 := fun u ↦ by
    by_cases hu : u ∈ A <;> simp [hu]
  simp only [surrogateParadox_indiv_surrogate_to_outcome_effect, hite, mul_ite, mul_zero,
    ← Finset.sum_filter, ← Finset.sum_mul, mul_comm]

/-- When $s_1 < s_2$ and the complementary subpopulation $A' = A^c$ has strictly positive mass
$P(U \notin A) > 0$, the surrogate $S$ has a strictly positive population average causal effect on
the outcome $Y$. -/
theorem surrogateParadox_surrogate_to_outcome_effect_pos [Fintype U]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) [DecidablePred (· ∈ A)] (P_U : U → ℝ) (x : X) {s₁ s₂ : ℝ}
    (e₁ : E₁) (e₂ : E₂) (e₃ : E₃)
    (hs : s₁ < s₂) (hAc : 0 < ∑ u ∈ Finset.univ.filter (· ∉ A), P_U u) :
    0 < ∑ u : U, P_U u *
      ((surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.surr} (fun _ ↦ s₂) u (e₁, e₂, e₃) .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A x).counterfactualOutcome
        {.surr} (fun _ ↦ s₁) u (e₁, e₂, e₃) .out) := by
  rw [surrogateParadox_ave_surrogate_to_outcome_effect]
  exact mul_pos (sub_pos.mpr hs) hAc

/-- Concrete two-unit (`U = Bool`, `A = {true}`, `uniformUnitDist Bool`) witness of the surrogate
paradox in `surrogateParadoxDiscoSCM`: a unit increase in treatment ($0 \to 1$) produces a
positive population average causal effect of $1/2 > 0$ on the surrogate $S$, a unit increase in
the surrogate ($0 \to 1$) produces a positive population average causal effect of $1/2 > 0$ on the
outcome $Y$, yet a unit increase in treatment ($0 \to 1$) produces a population average causal
effect of $0$ on the outcome $Y$. -/
theorem surrogateParadox_bool_witness
    (g₁ : X → E₁ → Bool → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (x : X) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) :
    (∑ u : Bool, uniformUnitDist Bool u *
      ((surrogateParadoxDiscoSCM g₁ g₂ g₃ ({true} : Set Bool) x).counterfactualOutcome
        {.trt} (fun _ ↦ (1 : ℝ)) u (e₁, e₂, e₃) .surr -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ ({true} : Set Bool) x).counterfactualOutcome
        {.trt} (fun _ ↦ (0 : ℝ)) u (e₁, e₂, e₃) .surr)) = 1 / 2 ∧
    (∑ u : Bool, uniformUnitDist Bool u *
      ((surrogateParadoxDiscoSCM g₁ g₂ g₃ ({true} : Set Bool) x).counterfactualOutcome
        {.surr} (fun _ ↦ (1 : ℝ)) u (e₁, e₂, e₃) .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ ({true} : Set Bool) x).counterfactualOutcome
        {.surr} (fun _ ↦ (0 : ℝ)) u (e₁, e₂, e₃) .out)) = 1 / 2 ∧
    (∑ u : Bool, uniformUnitDist Bool u *
      ((surrogateParadoxDiscoSCM g₁ g₂ g₃ ({true} : Set Bool) x).counterfactualOutcome
        {.trt} (fun _ ↦ (1 : ℝ)) u (e₁, e₂, e₃) .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ ({true} : Set Bool) x).counterfactualOutcome
        {.trt} (fun _ ↦ (0 : ℝ)) u (e₁, e₂, e₃) .out)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [uniformUnitDist_apply]
  · simp [uniformUnitDist_apply]
  · simp

/-- Joint-distribution form of zero treatment-to-outcome causal effect in
`surrogateParadoxDiscoSCM`: across any joint distribution `P` on `(U, X, E₁, E₂, E₃)`, the
expected difference $Y^d(t_2) - Y^d(t_1)$ is identically `0`. -/
theorem surrogateParadox_popAve_treatment_to_outcome_effect_eq_zero
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) (P : U × X × E₁ × E₂ × E₃ → ℝ) (t₁ t₂ : ℝ) :
    discreteExp P (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₂) ω.1 ω.2.2 .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₁) ω.1 ω.2.2 .out) = 0 := by
  rw [discreteExp_def]
  simp [surrogateParadox_treatment_to_outcome_effect_eq_zero]

/-- Joint-distribution population average causal effect of treatment $T$ on surrogate $S$ in
`surrogateParadoxDiscoSCM` under product weight `P_U * P_XE` with `∑ q, P_XE q = 1`:
$\mathbb{E}[S^d(t_2) - S^d(t_1)] = (t_2 - t_1) P_U(A)$. -/
theorem surrogateParadox_popAve_treatment_to_surrogate_effect
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) (P_U : U → ℝ) {P_XE : X × E₁ × E₂ × E₃ → ℝ}
    (hXE : ∑ q : X × E₁ × E₂ × E₃, P_XE q = 1) (t₁ t₂ : ℝ) :
    discreteExp (fun ω : U × X × E₁ × E₂ × E₃ ↦ P_U ω.1 * P_XE ω.2) (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₂) ω.1 ω.2.2 .surr -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₁) ω.1 ω.2.2 .surr) =
      (t₂ - t₁) * discreteProb P_U (· ∈ A) := by
  classical
  rw [discreteExp_def, Fintype.sum_prod_type, discreteProb_def, Finset.sum_filter]
  trans ∑ u : U, (P_U u * if u ∈ A then t₂ - t₁ else 0) * ∑ q : X × E₁ × E₂ × E₃, P_XE q
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨x, e₁, e₂, e₃⟩ _ ↦ ?_
    rw [surrogateParadox_indiv_treatment_to_surrogate_effect]
    ring
  · simp_rw [hXE, mul_one, mul_ite, mul_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring

/-- Under `IsProbDist P_U`, `IsProbDist P_XE`, $t_1 < t_2$, and $0 < P_U(A)$, the joint
population average causal effect of treatment $T$ on surrogate $S$ is strictly positive. -/
theorem surrogateParadox_popAve_treatment_to_surrogate_effect_pos
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) {P_U : U → ℝ} {P_XE : X × E₁ × E₂ × E₃ → ℝ}
    (hU : IsProbDist P_U) (hXE : IsProbDist P_XE) {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) (hA : 0 < discreteProb P_U (· ∈ A)) :
    IsProbDist (fun ω : U × X × E₁ × E₂ × E₃ ↦ P_U ω.1 * P_XE ω.2) ∧
    0 < discreteExp (fun ω : U × X × E₁ × E₂ × E₃ ↦ P_U ω.1 * P_XE ω.2) (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₂) ω.1 ω.2.2 .surr -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₁) ω.1 ω.2.2 .surr) := by
  refine ⟨isProbDist_prod2 hU hXE, ?_⟩
  rw [surrogateParadox_popAve_treatment_to_surrogate_effect g₁ g₂ g₃ A P_U hXE.sum_eq_one]
  exact mul_pos (sub_pos.mpr ht) hA

/-- Joint-distribution population average causal effect of surrogate $S$ on outcome $Y$ in
`surrogateParadoxDiscoSCM` under product weight `P_U * P_XE` with `∑ q, P_XE q = 1`:
$\mathbb{E}[Y^d(S = s_2) - Y^d(S = s_1)] = (s_2 - s_1) P_U(A^c)$. -/
theorem surrogateParadox_popAve_surrogate_to_outcome_effect
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) (P_U : U → ℝ) {P_XE : X × E₁ × E₂ × E₃ → ℝ}
    (hXE : ∑ q : X × E₁ × E₂ × E₃, P_XE q = 1) (s₁ s₂ : ℝ) :
    discreteExp (fun ω : U × X × E₁ × E₂ × E₃ ↦ P_U ω.1 * P_XE ω.2) (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₂) ω.1 ω.2.2 .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₁) ω.1 ω.2.2 .out) =
      (s₂ - s₁) * discreteProb P_U (· ∉ A) := by
  classical
  rw [discreteExp_def, Fintype.sum_prod_type, discreteProb_def, Finset.sum_filter]
  trans ∑ u : U, (P_U u * if u ∉ A then s₂ - s₁ else 0) * ∑ q : X × E₁ × E₂ × E₃, P_XE q
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨x, e₁, e₂, e₃⟩ _ ↦ ?_
    rw [surrogateParadox_indiv_surrogate_to_outcome_effect]
    by_cases hu : u ∈ A
    · simp [hu]
    · simp [hu]; ring
  · simp_rw [hXE, mul_one, mul_ite, mul_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring

/-- Under `IsProbDist P_U`, `IsProbDist P_XE`, $s_1 < s_2$, and $0 < P_U(A^c)$, the joint
population average causal effect of surrogate $S$ on outcome $Y$ is strictly positive. -/
theorem surrogateParadox_popAve_surrogate_to_outcome_effect_pos
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) {P_U : U → ℝ} {P_XE : X × E₁ × E₂ × E₃ → ℝ}
    (hU : IsProbDist P_U) (hXE : IsProbDist P_XE) {s₁ s₂ : ℝ}
    (hs : s₁ < s₂) (hAc : 0 < discreteProb P_U (· ∉ A)) :
    IsProbDist (fun ω : U × X × E₁ × E₂ × E₃ ↦ P_U ω.1 * P_XE ω.2) ∧
    0 < discreteExp (fun ω : U × X × E₁ × E₂ × E₃ ↦ P_U ω.1 * P_XE ω.2) (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₂) ω.1 ω.2.2 .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₁) ω.1 ω.2.2 .out) := by
  refine ⟨isProbDist_prod2 hU hXE, ?_⟩
  rw [surrogateParadox_popAve_surrogate_to_outcome_effect g₁ g₂ g₃ A P_U hXE.sum_eq_one]
  exact mul_pos (sub_pos.mpr hs) hAc

/-- Joint-distribution population average causal effect of treatment $T$ on surrogate $S$ in
`surrogateParadoxDiscoSCM` for an arbitrary joint distribution `P` on `(U, X, E₁, E₂, E₃)`:
$\mathbb{E}_P[S^d(t_2) - S^d(t_1)] = (t_2 - t_1) P(U \in A)$. -/
theorem surrogateParadox_jointExp_treatment_to_surrogate_effect
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) (P : U × X × E₁ × E₂ × E₃ → ℝ) (t₁ t₂ : ℝ) :
    discreteExp P (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₂) ω.1 ω.2.2 .surr -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₁) ω.1 ω.2.2 .surr) =
      (t₂ - t₁) * discreteProb P (fun ω ↦ ω.1 ∈ A) := by
  classical
  rw [discreteExp_def, discreteProb_def, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨u, x, e₁, e₂, e₃⟩ _ ↦ ?_
  rw [surrogateParadox_indiv_treatment_to_surrogate_effect]
  split_ifs <;> ring

/-- For an arbitrary joint distribution `P` on `(U, X, E₁, E₂, E₃)`, whenever $t_1 < t_2$ and
the subpopulation $A$ has strictly positive probability $P(U \in A) > 0$, treatment $T$ has a
strictly positive joint expected causal effect on surrogate $S$. -/
theorem surrogateParadox_jointExp_treatment_to_surrogate_effect_pos
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) (P : U × X × E₁ × E₂ × E₃ → ℝ) {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) (hA : 0 < discreteProb P (fun ω ↦ ω.1 ∈ A)) :
    0 < discreteExp P (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₂) ω.1 ω.2.2 .surr -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.trt} (fun _ ↦ t₁) ω.1 ω.2.2 .surr) := by
  rw [surrogateParadox_jointExp_treatment_to_surrogate_effect]
  exact mul_pos (sub_pos.mpr ht) hA

/-- Joint-distribution population average causal effect of surrogate $S$ on outcome $Y$ in
`surrogateParadoxDiscoSCM` for an arbitrary joint distribution `P` on `(U, X, E₁, E₂, E₃)`:
$\mathbb{E}_P[Y^d(S = s_2) - Y^d(S = s_1)] = (s_2 - s_1) P(U \notin A)$. -/
theorem surrogateParadox_jointExp_surrogate_to_outcome_effect
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) (P : U × X × E₁ × E₂ × E₃ → ℝ) (s₁ s₂ : ℝ) :
    discreteExp P (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₂) ω.1 ω.2.2 .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₁) ω.1 ω.2.2 .out) =
      (s₂ - s₁) * discreteProb P (fun ω ↦ ω.1 ∉ A) := by
  classical
  rw [discreteExp_def, discreteProb_def, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨u, x, e₁, e₂, e₃⟩ _ ↦ ?_
  rw [surrogateParadox_indiv_surrogate_to_outcome_effect]
  split_ifs <;> ring

/-- For an arbitrary joint distribution `P` on `(U, X, E₁, E₂, E₃)`, whenever $s_1 < s_2$ and
the complementary subpopulation $A^c$ has strictly positive probability $P(U \notin A) > 0$,
surrogate $S$ has a strictly positive joint expected causal effect on outcome $Y$. -/
theorem surrogateParadox_jointExp_surrogate_to_outcome_effect_pos
    [Fintype U] [Fintype X] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    (g₁ : X → E₁ → U → ℝ) (g₂ : X → E₂ → ℝ) (g₃ : X → E₃ → ℝ)
    (A : Set U) (P : U × X × E₁ × E₂ × E₃ → ℝ) {s₁ s₂ : ℝ}
    (hs : s₁ < s₂) (hAc : 0 < discreteProb P (fun ω ↦ ω.1 ∉ A)) :
    0 < discreteExp P (fun ω ↦
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₂) ω.1 ω.2.2 .out -
      (surrogateParadoxDiscoSCM g₁ g₂ g₃ A ω.2.1).counterfactualOutcome
        {.surr} (fun _ ↦ s₁) ω.1 ω.2.2 .out) := by
  rw [surrogateParadox_jointExp_surrogate_to_outcome_effect]
  exact mul_pos (sub_pos.mpr hs) hAc

end SurrogateParadox

end

end Papers.arxiv_2401_15911
