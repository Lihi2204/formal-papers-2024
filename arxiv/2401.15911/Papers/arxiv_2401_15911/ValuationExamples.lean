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

public import Papers.arxiv_2401_15911.LayerValuations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Causal Hierarchy Valuation Examples in Distribution-Consistency SCMs

This module formalizes the worked personalized-incentive and 200-unit synthetic valuation examples
of Heyang Gong, Chaochao Lu, and Yu Zhang, *Distribution-consistency Structural Causal Models*
(`arXiv:2401.15911v1`), formalized under standard Lean axioms inside
`namespace Papers.«arxiv-2401.15911»`:

1. **Personalized-incentive probability of consistency**:
   construction of `incentiveAssignmentDiscoSCM` ($S \to T$) across three experiment groups
   (`Fin 3`: uniform random allocation `0`, deterministic pure-strategy policy `1`, and
   feature-guided mixed randomized policy `2`), proving $\mathrm{PC}(u) = P(t \mid s; u)$ and its
   piecewise values $1 / 2$, $1$, and $g(t, x_u) \in (0, 1)$, together with product-Bernoulli
   realizability of arbitrary conditional mixed-strategy tables and a concrete non-vacuous witness
   (`exists_incentiveAssignmentDiscoSCM_witness`) with positive joint factual probability on all
   realized arms and exact consistency probabilities $1 / 2$, $1$, $2 / 3$, and $1 / 3$.
2. **200-unit synthetic model, empirical dataset table, and Pearl Causal Hierarchy valuations**:
   explicit construction of `synthetic200DiscoSCM` on `Fin 200` partitioned into subpopulations
   $S$ (`u.1 < 100`) and $S'$ (`100 ≤ u.1`), the 200-unit observed dataset
   `synthetic200ObservedData` with exact subpopulation cell counts (`20` and `80` in $S$; `25`
   each across four cells in $S'$) and empirical conditional frequency
   $(25 + 20) / (50 + 100) = 3 / 10$, individual-level outcome valuations, heterogeneous
   individual treatment effects ($\mathrm{ITE}(u) = 4$ on $S$ and $2$ on $S'$), population
   associational ($3 / 10$), interventional ($7 / 20$), empty-intervention counterfactual
   ($13 / 60$ vs. $3 / 10$ in `M.toSCM`), and consistency ($11 / 30$ vs. $1$ in `M.toSCM`)
   valuations, the normalized unit posterior $P(u \mid T = -1)$
   (`synthetic200_unitPosterior_given_trt_neg_one`: $1 / 150$ on $S$ and $1 / 300$ on $S'$,
   summing to $2 / 3$ and $1 / 3$ and recovering $3 / 10$), and a counterexample to the literal
   unnormalized posterior formula in the source text
   (`synthetic200_sourcePosteriorFormula_counterexample`: sums to $2 / 3 \ne 1$ and yields
   $7 / 30 \ne 3 / 10$).

## Source correspondence

- `main.tex` (`\label{eg:pc}`, `\label{eq:probconsistz2t}`,
  lines 845–858):
  `incentiveMixedProb`, `incentiveAssignmentDiscoSCM`, `incentivePC_eq_piecewise`,
  `incentivePC_bernoulli_eq_piecewise`, `exists_incentiveAssignmentDiscoSCM_witness`,
  `incentiveAssignment_toSCM_consistency_eq_one`.
- `main.tex` (`\label{tab:eg_200units}`, `\label{eq:synthetic}`,
  lines 866–947, with unit posterior normalization note at line 923):
  `synthetic200DiscoSCM`, `synthetic200ObservedData`, `synthetic200ObservedData_realizable`,
  `synthetic200ObservedData_table_counts`, `synthetic200ObservedData_empiricalCondFreq`,
  `synthetic200_subpop_mechanism_params`, `synthetic200_indivValuation_subpopS`,
  `synthetic200_indivValuation_subpopSPrime`, `synthetic200_indivLayerValuations_eq`,
  `syntheticUnitITE_eq`, `synthetic200_popLayer1_condProb`, `synthetic200_popLayer2_valuation`,
  `synthetic200_popLayer3_emptyIntervention_and_scm_contrast`,
  `synthetic200_popLayer3_consistency_and_scm_contrast`,
  `synthetic200_scm_layer1_layer2_agreement`,
  `synthetic200_unitPosterior_given_trt_neg_one`,
  `synthetic200_sourcePosteriorFormula_counterexample`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

universe u

public section

/-! ### Personalized-Incentive Probability of Consistency Example -/

private theorem twoVar_probConsistency_eq_indiv_and_condFactual
    {U E₁ E₂ : Type*} {τ α : Type u} [Fintype E₁] [Fintype E₂] [DecidableEq τ] [DecidableEq α]
    (D : TwoVarDiscoSCM U E₁ E₂ τ α) {u : U} {x : τ} {y : α}
    (hjoint : D.jointFactualProb u x y ≠ 0) :
    D.probConsistency u x y = D.indivOutcomeProb u x y ∧
    D.probConsistency u x y = D.condFactualOutcomeProb u x y := by
  have hpc : D.probConsistency u x y = D.indivOutcomeProb u x y := by
    rw [TwoVarDiscoSCM.probConsistency_def, TwoVarDiscoSCM.jointCounterfactualFactualProb_def,
      Finset.sum_filter, Fintype.sum_prod_type]
    have hnum : D.unitDist u * (∑ p : E₁ × E₂, ∑ e₂' : E₂,
          if D.f₂ x e₂' u = y ∧ D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y then
            D.trtNoiseDist p.1 * D.outNoiseDist p.2 * D.outNoiseDist e₂' else 0) =
        D.jointFactualProb u x y * D.indivOutcomeProb u x y := by
      rw [TwoVarDiscoSCM.jointFactualProb_def, TwoVarDiscoSCM.indivOutcomeProb_def,
        Finset.sum_filter, Finset.sum_filter, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : D.f₁ p.1 u = x ∧ D.f₂ (D.f₁ p.1 u) p.2 u = y
      · rcases hp with ⟨hp₁, hp₂⟩; rw [hp₁] at hp₂ ⊢
        simp only [hp₂, and_true, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂' _ ↦ by by_cases hy : D.f₂ x e₂' u = y <;> simp [hy]
      · simp [hp]
    rw [hnum, mul_div_cancel_left₀ _ hjoint]
  have hfac := D.jointFactualProb_factor u x y
  have hPu : D.unitDist u ≠ 0 := left_ne_zero_of_mul (hfac ▸ hjoint)
  have htrt : D.trtProb u x ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (hfac ▸ hjoint))
  exact ⟨hpc, by
    rw [hpc, TwoVarDiscoSCM.condFactualOutcomeProb_def, hfac, ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_ne_zero hPu htrt)]⟩

/-- Mixed-strategy treatment assignment probability $g(t, x)$ induced by randomized policy
`mixMech` under noise distribution `P_mix`. -/
def incentiveMixedProb {χ E_mix : Type*} [Fintype E_mix] (P_mix : E_mix → ℝ)
    (mixMech : χ → E_mix → Bool) (t : Bool) (x : χ) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ mixMech x e = t), P_mix e

/-- Definitional unfolding of `incentiveMixedProb`. -/
theorem incentiveMixedProb_def {χ E_mix : Type*} [Fintype E_mix] (P_mix : E_mix → ℝ)
    (mixMech : χ → E_mix → Bool) (t : Bool) (x : χ) :
    incentiveMixedProb P_mix mixMech t x =
      ∑ e ∈ Finset.univ.filter (fun e ↦ mixMech x e = t), P_mix e := by rfl

/-- Personalized-incentive assignment `TwoVarDiscoSCM` ($S \to T$) across three experiment groups
(`Fin 3`): uniform random allocation (`0`), deterministic pure-strategy policy `π` (`1`), and
feature-guided mixed randomized policy `mixMech` (`2`). -/
noncomputable def incentiveAssignmentDiscoSCM {U χ E₁ E_mix : Type*}
    (P_U : U → ℝ) (P_E1 : E₁ → ℝ) (P_mix : E_mix → ℝ)
    (fS : E₁ → U → Fin 3) (feat : U → χ) (π : χ → Bool) (mixMech : χ → E_mix → Bool) :
    TwoVarDiscoSCM U E₁ (Bool × E_mix) (Fin 3) Bool where
  unitDist := P_U
  trtNoiseDist := P_E1
  outNoiseDist p := (1 / 2 : ℝ) * P_mix p.2
  f₁ := fS
  f₂ s p u := match s with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => π (feat u) | ⟨2, _⟩ => mixMech (feat u) p.2

/-- Definitional unfolding of `incentiveAssignmentDiscoSCM`. -/
theorem incentiveAssignmentDiscoSCM_def {U χ E₁ E_mix : Type*}
    (P_U : U → ℝ) (P_E1 : E₁ → ℝ) (P_mix : E_mix → ℝ)
    (fS : E₁ → U → Fin 3) (feat : U → χ) (π : χ → Bool) (mixMech : χ → E_mix → Bool) :
    incentiveAssignmentDiscoSCM P_U P_E1 P_mix fS feat π mixMech =
      { unitDist := P_U, trtNoiseDist := P_E1, outNoiseDist := fun p ↦ (1 / 2 : ℝ) * P_mix p.2
        f₁ := fS
        f₂ := fun s p u ↦
          match s with
          | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => π (feat u) | ⟨2, _⟩ => mixMech (feat u) p.2 } := by rfl

/-- Piecewise probability of consistency $\mathrm{PC}(u) = P(t \mid s; u)$ in
`incentiveAssignmentDiscoSCM`: equals `1 / 2` in the random group (`s = 0`), `1` at the realized
policy value in the pure-strategy group (`s = 1`), and
`incentiveMixedProb P_mix mixMech t (feat u) ∈ (0, 1)` in a genuinely randomized mixed-strategy
group (`s = 2`). -/
theorem incentivePC_eq_piecewise {U χ E₁ E_mix : Type*} [Fintype E₁] [Fintype E_mix]
    (P_U : U → ℝ) (P_E1 : E₁ → ℝ) {P_mix : E_mix → ℝ} (hP_mix : IsProbDist P_mix)
    (fS : E₁ → U → Fin 3) (feat : U → χ) (π : χ → Bool)
    (mixMech : χ → E_mix → Bool) {u : U} {s : Fin 3} {t : Bool}
    (hjoint : (incentiveAssignmentDiscoSCM P_U P_E1 P_mix fS feat π mixMech).jointFactualProb
      u s t ≠ 0) :
    let D := incentiveAssignmentDiscoSCM P_U P_E1 P_mix fS feat π mixMech
    D.probConsistency u s t = D.condFactualOutcomeProb u s t ∧
    (s = 0 → D.probConsistency u s t = 1 / 2) ∧
    (s = 1 → t = π (feat u) ∧ D.probConsistency u s t = 1) ∧
    (s = 2 →
      D.probConsistency u s t = incentiveMixedProb P_mix mixMech t (feat u) ∧
      ((∃ e₁, mixMech (feat u) e₁ = true ∧ 0 < P_mix e₁) →
        (∃ e₀, mixMech (feat u) e₀ = false ∧ 0 < P_mix e₀) →
        D.probConsistency u s t ∈ Set.Ioo 0 1)) := by
  intro D
  have hout : ∑ p : Bool × E_mix, D.outNoiseDist p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [D, incentiveAssignmentDiscoSCM, ← Finset.mul_sum, hP_mix.sum_eq_one, mul_one,
      Fintype.sum_bool]; norm_num
  have ⟨hpc_eq, hpc_cond⟩ := twoVar_probConsistency_eq_indiv_and_condFactual D hjoint
  refine ⟨hpc_cond, ?_, ?_, ?_⟩
  · rintro rfl
    rw [hpc_eq, TwoVarDiscoSCM.indivOutcomeProb_def, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [D, incentiveAssignmentDiscoSCM, Fintype.sum_bool]
    cases t <;> simp [← Finset.mul_sum, hP_mix.sum_eq_one]
  · rintro rfl
    have hindiv : D.indivOutcomeProb u 1 t = if π (feat u) = t then 1 else 0 := by
      rw [TwoVarDiscoSCM.indivOutcomeProb_def, Finset.sum_filter]
      have hf₂ : ∀ p : Bool × E_mix, D.f₂ 1 p u = π (feat u) := fun _ ↦ rfl
      simp_rw [hf₂]; by_cases hπ : π (feat u) = t
      · simp only [hπ, ↓reduceIte]; exact hout
      · simp [hπ]
    have ht : π (feat u) = t := by
      by_contra hne; rw [D.jointFactualProb_factor u 1 t, hindiv] at hjoint; simp [hne] at hjoint
    exact ⟨ht.symm, by rw [hpc_eq, hindiv]; simp [ht]⟩
  · rintro rfl
    have hindiv : D.indivOutcomeProb u 2 t = incentiveMixedProb P_mix mixMech t (feat u) := by
      rw [TwoVarDiscoSCM.indivOutcomeProb_def, incentiveMixedProb_def, Finset.sum_filter,
        Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [D, incentiveAssignmentDiscoSCM]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hm : mixMech (feat u) e = t
      · simp [hm]; ring
      · simp [hm]
    rw [hpc_eq, hindiv]; refine ⟨rfl, fun ⟨e₁, he₁, hpos₁⟩ ⟨e₀, he₀, hpos₀⟩ ↦ ?_⟩
    have hsum_split : incentiveMixedProb P_mix mixMech true (feat u) +
        incentiveMixedProb P_mix mixMech false (feat u) = 1 := by
      rw [incentiveMixedProb_def, incentiveMixedProb_def, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, ← hP_mix.sum_eq_one]
      exact Finset.sum_congr rfl fun e _ ↦ by cases mixMech (feat u) e <;> simp
    have hgt_true : 0 < incentiveMixedProb P_mix mixMech true (feat u) := by
      rw [incentiveMixedProb_def]
      exact lt_of_lt_of_le hpos₁
        (Finset.single_le_sum (fun e _ ↦ hP_mix.nonneg e) (by simp [he₁]))
    have hgt_false : 0 < incentiveMixedProb P_mix mixMech false (feat u) := by
      rw [incentiveMixedProb_def]
      exact lt_of_lt_of_le hpos₀
        (Finset.single_le_sum (fun e _ ↦ hP_mix.nonneg e) (by simp [he₀]))
    cases t <;> constructor <;> linarith

/-- Realization of any conditional Bernoulli mixed-strategy table `g : Bool → χ → ℝ` with
`0 < g b x` and `g true x + g false x = 1` on a finite feature space `χ`, yielding exact
consistency probabilities `1 / 2`, `1`, and `g t (feat u) ∈ (0, 1)`. -/
theorem incentivePC_bernoulli_eq_piecewise {U χ E₁ : Type*}
    [Fintype χ] [Fintype E₁] [DecidableEq χ]
    (P_U : U → ℝ) (P_E1 : E₁ → ℝ) (fS : E₁ → U → Fin 3) (feat : U → χ) (π : χ → Bool)
    (g : Bool → χ → ℝ) (hg_pos : ∀ b x, 0 < g b x) (hg_sum : ∀ x, g true x + g false x = 1) :
    let P_mix : (χ → Bool) → ℝ := fun h ↦ ∏ x : χ, g (h x) x
    let D := incentiveAssignmentDiscoSCM P_U P_E1 P_mix fS feat π (fun x h ↦ h x)
    ∀ u s t, D.jointFactualProb u s t ≠ 0 →
      D.probConsistency u s t = D.condFactualOutcomeProb u s t ∧
      (s = 0 → D.probConsistency u s t = 1 / 2) ∧
      (s = 1 → t = π (feat u) ∧ D.probConsistency u s t = 1) ∧
      (s = 2 → D.probConsistency u s t = g t (feat u) ∧ g t (feat u) ∈ Set.Ioo 0 1) := by
  intro P_mix D u s t hjoint
  have hP_mix : IsProbDist P_mix := by
    refine isProbDist_iff.mpr ⟨fun h ↦ Finset.prod_nonneg fun x _ ↦ le_of_lt (hg_pos (h x) x), ?_⟩
    dsimp only [P_mix]; rw [← Fintype.prod_sum (fun x (b : Bool) ↦ g b x)]
    exact Finset.prod_eq_one fun x _ ↦ by rw [Fintype.sum_bool]; exact hg_sum x
  have hmarg : ∀ x₀ : χ, ∀ b₀ : Bool,
      incentiveMixedProb P_mix (fun x (h : χ → Bool) ↦ h x) b₀ x₀ = g b₀ x₀ := fun x₀ b₀ ↦ by
    rw [incentiveMixedProb_def, Finset.sum_filter]
    let fm : χ → Bool → ℝ := fun x b ↦ if x = x₀ then (if b = b₀ then g b x else 0) else g b x
    have hterm : ∀ h : χ → Bool, (if h x₀ = b₀ then P_mix h else 0) = ∏ x : χ, fm x (h x) :=
      fun h ↦ by
        by_cases hh : h x₀ = b₀
        · simp only [hh, ↓reduceIte, P_mix]; refine Finset.prod_congr rfl fun x _ ↦ ?_
          by_cases hx : x = x₀
          · subst hx; simp [fm, hh]
          · simp [fm, hx]
        · simp only [hh, ↓reduceIte]
          exact (Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [fm, hh])).symm
    simp_rw [hterm, ← Fintype.prod_sum fm]; rw [Finset.prod_eq_single x₀]
    · cases b₀ <;> simp [fm]
    · intro x _ hxx₀; simp only [fm, hxx₀, ↓reduceIte, Fintype.sum_bool]; exact hg_sum x
    · simp
  have hbase := incentivePC_eq_piecewise P_U P_E1 hP_mix fS feat π (fun x h ↦ h x) hjoint
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun hs ↦ ?_⟩
  have hs2 := (hbase.2.2.2 hs).1; rw [hmarg (feat u) t] at hs2
  refine ⟨hs2, hg_pos t (feat u), ?_⟩
  have hsum_u := hg_sum (feat u); have hpt := hg_pos true (feat u)
  have hpf := hg_pos false (feat u); cases t <;> linarith

/-- Concrete non-vacuous witness instantiating `incentiveAssignmentDiscoSCM` on `U = Unit`,
`χ = Unit`, `E₁ = Fin 3`, and `E_mix = Bool` with valid probability distributions (`1`, `1 / 3`,
and `(2 / 3, 1 / 3)`), verifying strict joint factual positivity on all realized arms and exact
piecewise consistency values `1 / 2`, `1`, `2 / 3 ∈ (0, 1)`, and `1 / 3 ∈ (0, 1)`. -/
theorem exists_incentiveAssignmentDiscoSCM_witness :
    let P_U : Unit → ℝ := fun _ ↦ (1 : ℝ)
    let P_E1 : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let P_mix : Bool → ℝ := fun b ↦ if b then 2 / 3 else 1 / 3
    let fS : Fin 3 → Unit → Fin 3 := fun e₁ _ ↦ e₁
    let feat : Unit → Unit := fun _ ↦ ()
    let π : Unit → Bool := fun _ ↦ true
    let mixMech : Unit → Bool → Bool := fun _ b ↦ b
    let D := incentiveAssignmentDiscoSCM (U := Unit) (χ := Unit) (E₁ := Fin 3) (E_mix := Bool)
      P_U P_E1 P_mix fS feat π mixMech
    IsProbDist P_U ∧ IsProbDist P_E1 ∧ IsProbDist P_mix ∧
    0 < D.jointFactualProb () 0 true ∧ 0 < D.jointFactualProb () 1 true ∧
    0 < D.jointFactualProb () 2 true ∧ 0 < D.jointFactualProb () 2 false ∧
    D.probConsistency () 0 true = 1 / 2 ∧ D.probConsistency () 1 true = 1 ∧
    D.probConsistency () 2 true = 2 / 3 ∧ D.probConsistency () 2 true ∈ Set.Ioo (0 : ℝ) 1 ∧
    D.probConsistency () 2 false = 1 / 3 ∧
    D.probConsistency () 2 false ∈ Set.Ioo (0 : ℝ) 1 := by
  intro P_U P_E1 P_mix fS feat π mixMech D
  have hPU : IsProbDist P_U := isProbDist_const_one
  have hPE1 : IsProbDist P_E1 :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [P_E1, Finset.sum_const]⟩
  have hPmix : IsProbDist P_mix := by
    refine isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_mix], ?_⟩
    rw [Fintype.sum_bool]; norm_num [P_mix]
  have htrt : ∀ s : Fin 3, D.trtProb () s = 1 / 3 := fun s ↦ by
    rw [TwoVarDiscoSCM.trtProb_def]
    have hflt : Finset.univ.filter (fun e₁ : Fin 3 ↦ D.f₁ e₁ () = s) = {s} := by
      ext e₁; simp [D, incentiveAssignmentDiscoSCM_def, fS]
    rw [hflt, Finset.sum_singleton]
    rfl
  have hindiv0 : D.indivOutcomeProb () 0 true = 1 / 2 := by
    rw [TwoVarDiscoSCM.indivOutcomeProb_def, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [D, incentiveAssignmentDiscoSCM_def, P_mix]; norm_num
  have hindiv1 : D.indivOutcomeProb () 1 true = 1 := by
    rw [TwoVarDiscoSCM.indivOutcomeProb_def, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [D, incentiveAssignmentDiscoSCM_def, π, feat, P_mix]; norm_num
  have hindiv2t : D.indivOutcomeProb () 2 true = 2 / 3 := by
    rw [TwoVarDiscoSCM.indivOutcomeProb_def, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [D, incentiveAssignmentDiscoSCM_def, mixMech, feat, P_mix]; norm_num
  have hindiv2f : D.indivOutcomeProb () 2 false = 1 / 3 := by
    rw [TwoVarDiscoSCM.indivOutcomeProb_def, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [D, incentiveAssignmentDiscoSCM_def, mixMech, feat, P_mix]; norm_num
  have hpos0 : 0 < D.jointFactualProb () 0 true := by
    rw [D.jointFactualProb_factor, htrt, hindiv0]
    simp only [D, incentiveAssignmentDiscoSCM_def, P_U]; norm_num
  have hpos1 : 0 < D.jointFactualProb () 1 true := by
    rw [D.jointFactualProb_factor, htrt, hindiv1]
    simp only [D, incentiveAssignmentDiscoSCM_def, P_U]; norm_num
  have hpos2t : 0 < D.jointFactualProb () 2 true := by
    rw [D.jointFactualProb_factor, htrt, hindiv2t]
    simp only [D, incentiveAssignmentDiscoSCM_def, P_U]; norm_num
  have hpos2f : 0 < D.jointFactualProb () 2 false := by
    rw [D.jointFactualProb_factor, htrt, hindiv2f]
    simp only [D, incentiveAssignmentDiscoSCM_def, P_U]; norm_num
  have hpc0 := incentivePC_eq_piecewise P_U P_E1 hPmix fS feat π mixMech (ne_of_gt hpos0)
  have hpc1 := incentivePC_eq_piecewise P_U P_E1 hPmix fS feat π mixMech (ne_of_gt hpos1)
  have hpc2t := incentivePC_eq_piecewise P_U P_E1 hPmix fS feat π mixMech (ne_of_gt hpos2t)
  have hpc2f := incentivePC_eq_piecewise P_U P_E1 hPmix fS feat π mixMech (ne_of_gt hpos2f)
  have hmix_t : incentiveMixedProb P_mix mixMech true () = 2 / 3 := by
    rw [incentiveMixedProb_def, Finset.sum_filter, Fintype.sum_bool]
    simp [mixMech, P_mix]
  have hmix_f : incentiveMixedProb P_mix mixMech false () = 1 / 3 := by
    rw [incentiveMixedProb_def, Finset.sum_filter, Fintype.sum_bool]
    simp [mixMech, P_mix]
  have hw1 : ∃ e₁ : Bool, mixMech (feat ()) e₁ = true ∧ 0 < P_mix e₁ :=
    ⟨true, rfl, by norm_num [P_mix]⟩
  have hw0 : ∃ e₀ : Bool, mixMech (feat ()) e₀ = false ∧ 0 < P_mix e₀ :=
    ⟨false, rfl, by norm_num [P_mix]⟩
  have h2t_eq : D.probConsistency () 2 true = 2 / 3 :=
    (hpc2t.2.2.2 rfl).1.trans hmix_t
  have h2f_eq : D.probConsistency () 2 false = 1 / 3 :=
    (hpc2f.2.2.2 rfl).1.trans hmix_f
  exact ⟨hPU, hPE1, hPmix, hpos0, hpos1, hpos2t, hpos2f, hpc0.2.1 rfl, (hpc1.2.2.1 rfl).2,
    h2t_eq, (hpc2t.2.2.2 rfl).2 hw1 hw0, h2f_eq, (hpc2f.2.2.2 rfl).2 hw1 hw0⟩

/-- Classical SCM probability of consistency equals `1` in `(D.toDiscoSCM).toSCM` for any
realized unit `u`, group `s`, and treatment `t` with `D.jointFactualProb u s t ≠ 0`, contrasting
with the nontrivial piecewise values of `D.probConsistency` in `incentiveAssignmentDiscoSCM`. -/
theorem incentiveAssignment_toSCM_consistency_eq_one {U χ E₁ E_mix : Type*}
    [Fintype U] [Fintype E₁] [Fintype E_mix]
    (P_U : U → ℝ) (P_E1 : E₁ → ℝ) (P_mix : E_mix → ℝ)
    (fS : E₁ → U → Fin 3) (feat : U → χ) (π : χ → Bool)
    (mixMech : χ → E_mix → Bool) {u : U} {s : Fin 3} {t : Bool}
    (hjoint : (incentiveAssignmentDiscoSCM P_U P_E1 P_mix fS feat π mixMech).jointFactualProb
      u s t ≠ 0) :
    let D := incentiveAssignmentDiscoSCM P_U P_E1 P_mix fS feat π mixMech
    discreteCondProb (fun ue : U × (E₁ × (Bool × E_mix)) ↦
        D.unitDist ue.1 * (D.trtNoiseDist ue.2.1 * D.outNoiseDist ue.2.2))
      (fun ue ↦ ((D.toDiscoSCM).toSCM).potentialOutcome {.trt} (TwoVar.mkVal s t) ue .out = t)
      (fun ue ↦ ((D.toDiscoSCM).toSCM).sol ue .trt = s ∧
        ((D.toDiscoSCM).toSCM).sol ue .out = t ∧ ue.1 = u) = 1 := by
  classical
  intro D
  let P_ex : U × (E₁ × (Bool × E_mix)) → ℝ := fun ue ↦
    D.unitDist ue.1 * (D.trtNoiseDist ue.2.1 * D.outNoiseDist ue.2.2)
  have hden : discreteProb P_ex
      (fun ue ↦ ((D.toDiscoSCM).toSCM).sol ue .trt = s ∧
        ((D.toDiscoSCM).toSCM).sol ue .out = t ∧ ue.1 = u) = D.jointFactualProb u s t := by
    rw [discreteProb_def, TwoVarDiscoSCM.jointFactualProb_def, Finset.sum_filter,
      Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [P_ex, DiscoSCM.toSCM_sol, TwoVarDiscoSCM.toDiscoSCM_def,
        DiscoSCM.sol_ofTwoVar_trt, DiscoSCM.sol_ofTwoVar_out, and_true]
      split_ifs <;> ring
    · intro u' _ hu'; simp [hu']
    · simp
  have hnum : discreteProb P_ex
        (fun ue ↦ ((D.toDiscoSCM).toSCM).potentialOutcome {.trt}
            (TwoVar.mkVal s t) ue .out = t ∧
          (((D.toDiscoSCM).toSCM).sol ue .trt = s ∧
            ((D.toDiscoSCM).toSCM).sol ue .out = t ∧ ue.1 = u)) =
      discreteProb P_ex
        (fun ue ↦ ((D.toDiscoSCM).toSCM).sol ue .trt = s ∧
          ((D.toDiscoSCM).toSCM).sol ue .out = t ∧ ue.1 = u) := by
    refine discreteProb_congr P_ex fun ue ↦ ⟨fun h ↦ h.2, fun ⟨hs, ht, hu⟩ ↦ ⟨?_, hs, ht, hu⟩⟩
    have hpo := ((D.toDiscoSCM).toSCM).potentialOutcome_eq_sol_of_eq
      (X := {.trt}) (x := TwoVar.mkVal s t) (u := ue)
      (fun i hi ↦ by
        rcases Set.mem_singleton_iff.mp hi with rfl
        simpa [TwoVar.mkVal_trt] using hs)
    rw [hpo, ht]
  rw [discreteCondProb_eq_div_discreteProb, hnum, hden, div_self hjoint]

/-! ### Synthetic 200-Unit Valuation Example and Empirical Dataset Table -/

/-- Fair-coin treatment noise distribution `b ↦ 1 / 2` on `Bool` for the 200-unit synthetic
model. -/
noncomputable def syntheticTrtNoiseDist : Bool → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `syntheticTrtNoiseDist`. -/
theorem syntheticTrtNoiseDist_def : syntheticTrtNoiseDist = fun _ ↦ (1 / 2 : ℝ) := by rfl

/-- Pointwise evaluation of `syntheticTrtNoiseDist`. -/
@[simp, grind =]
theorem syntheticTrtNoiseDist_apply (b : Bool) : syntheticTrtNoiseDist b = 1 / 2 := by rfl

/-- Uniform outcome noise distribution `e₂ ↦ 1 / 10` on `Fin 10` realizing Bernoulli parameters
`0.2` and `0.5` exactly. -/
noncomputable def syntheticOutNoiseDist : Fin 10 → ℝ := fun _ ↦ 1 / 10

/-- Definitional unfolding of `syntheticOutNoiseDist`. -/
theorem syntheticOutNoiseDist_def : syntheticOutNoiseDist = fun _ ↦ (1 / 10 : ℝ) := by rfl

/-- Pointwise evaluation of `syntheticOutNoiseDist`. -/
@[simp, grind =]
theorem syntheticOutNoiseDist_apply (e₂ : Fin 10) : syntheticOutNoiseDist e₂ = 1 / 10 := by rfl

/-- Subpopulation-$S$ Bernoulli($0.2$) outcome noise $E_S(e_2) := \mathbf{1}_{e_2 < 2} \in
\{0, 1\}$. -/
def syntheticNoiseS (e₂ : Fin 10) : ℤ := if e₂.1 < 2 then 1 else 0

/-- Definitional unfolding of `syntheticNoiseS`. -/
theorem syntheticNoiseS_def (e₂ : Fin 10) :
    syntheticNoiseS e₂ = if e₂.1 < 2 then 1 else 0 := by rfl

/-- Subpopulation-$S'$ Bernoulli($0.5$) outcome noise $E_{S'}(e_2) := \mathbf{1}_{e_2 < 5} \in
\{0, 1\}$. -/
def syntheticNoiseSPrime (e₂ : Fin 10) : ℤ := if e₂.1 < 5 then 1 else 0

/-- Definitional unfolding of `syntheticNoiseSPrime`. -/
theorem syntheticNoiseSPrime_def (e₂ : Fin 10) :
    syntheticNoiseSPrime e₂ = if e₂.1 < 5 then 1 else 0 := by rfl

/-- Synthetic 200-unit `TwoVarDiscoSCM` on `Fin 200` partitioned into subpopulation $S$
(`u.1 < 100`, where $T_u = -1$ and $Y_u = 2 T_u + E_S$) and subpopulation $S'$ (`100 ≤ u.1`, where
$P(T_u = 1) = 1/2$ on $\{-1, 1\}$ and $Y_u = T_u + E_{S'}$). -/
noncomputable def synthetic200DiscoSCM : TwoVarDiscoSCM (Fin 200) Bool (Fin 10) ℤ ℤ where
  unitDist := uniformUnitDist (Fin 200)
  trtNoiseDist := syntheticTrtNoiseDist
  outNoiseDist := syntheticOutNoiseDist
  f₁ e₁ u := if u.1 < 100 then -1 else (if e₁ then 1 else -1)
  f₂ t e₂ u := if u.1 < 100 then 2 * t + syntheticNoiseS e₂ else t + syntheticNoiseSPrime e₂

/-- Definitional unfolding of `synthetic200DiscoSCM`. -/
theorem synthetic200DiscoSCM_def :
    synthetic200DiscoSCM =
      { unitDist := uniformUnitDist (Fin 200)
        trtNoiseDist := syntheticTrtNoiseDist
        outNoiseDist := syntheticOutNoiseDist
        f₁ := fun e₁ u ↦ if u.1 < 100 then -1 else (if e₁ then 1 else -1)
        f₂ := fun t e₂ u ↦
          if u.1 < 100 then 2 * t + syntheticNoiseS e₂ else t + syntheticNoiseSPrime e₂ } := by
  rfl

/-- Explicit 200-unit observed treatment-outcome dataset `(t_u, y_u)` over `Fin 200`, comprising
`20` units at `(-1, -1)` and `80` units at `(-1, -2)` in subpopulation $S$ (`u.1 < 100`), together
with `25` units each at `(-1, 0)`, `(-1, -1)`, `(1, 1)`, and `(1, 2)` in subpopulation $S'$
(`100 ≤ u.1`). -/
def synthetic200ObservedData (u : Fin 200) : ℤ × ℤ :=
  if u.1 < 20 then (-1, -1)
  else if u.1 < 100 then (-1, -2)
  else if u.1 < 125 then (-1, 0)
  else if u.1 < 150 then (-1, -1)
  else if u.1 < 175 then (1, 1)
  else (1, 2)

/-- Definitional unfolding of `synthetic200ObservedData`. -/
theorem synthetic200ObservedData_def (u : Fin 200) :
    synthetic200ObservedData u =
      if u.1 < 20 then (-1, -1)
      else if u.1 < 100 then (-1, -2)
      else if u.1 < 125 then (-1, 0)
      else if u.1 < 150 then (-1, -1)
      else if u.1 < 175 then (1, 1)
      else (1, 2) := by rfl

/-- Every observed pair `(t_u, y_u)` in `synthetic200ObservedData` is realized by a concrete
exogenous noise draw `e : Bool × Fin 10` of `synthetic200DiscoSCM` at unit `u`. -/
theorem synthetic200ObservedData_realizable (u : Fin 200) :
    ∃ e : Bool × Fin 10,
      ((synthetic200DiscoSCM.toDiscoSCM).sol u e .trt,
        (synthetic200DiscoSCM.toDiscoSCM).sol u e .out) = synthetic200ObservedData u := by
  simp only [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.sol_ofTwoVar_trt, DiscoSCM.sol_ofTwoVar_out,
    synthetic200DiscoSCM_def, synthetic200ObservedData_def]
  if h20 : u.1 < 20 then
    have h100 : u.1 < 100 := by omega
    exact ⟨(false, ⟨0, by decide⟩), by simp [h20, h100, syntheticNoiseS_def]⟩
  else if h100 : u.1 < 100 then
    exact ⟨(false, ⟨2, by decide⟩), by simp [h20, h100, syntheticNoiseS_def]⟩
  else if h125 : u.1 < 125 then
    exact ⟨(false, ⟨0, by decide⟩), by simp [h20, h100, h125, syntheticNoiseSPrime_def]⟩
  else if h150 : u.1 < 150 then
    exact ⟨(false, ⟨5, by decide⟩), by simp [h20, h100, h125, h150, syntheticNoiseSPrime_def]⟩
  else if h175 : u.1 < 175 then
    exact ⟨(true, ⟨5, by decide⟩),
      by simp [h20, h100, h125, h150, h175, syntheticNoiseSPrime_def]⟩
  else
    exact ⟨(true, ⟨0, by decide⟩),
      by simp [h20, h100, h125, h150, h175, syntheticNoiseSPrime_def]⟩

private theorem card_fin200_Ico {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 200) :
    ((Finset.univ : Finset (Fin 200)).filter (fun u ↦ a ≤ u.1 ∧ u.1 < b)).card = b - a := by
  have hbij : ((Finset.univ : Finset (Fin 200)).filter (fun u ↦ a ≤ u.1 ∧ u.1 < b)).card =
      (Finset.univ : Finset (Fin (b - a))).card := by
    symm
    refine Finset.card_nbij (fun i : Fin (b - a) ↦ (⟨a + i.1, by omega⟩ : Fin 200)) ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i _ j _ hij
      have hv := congrArg Fin.val hij; dsimp only at hv; exact Fin.ext (by omega)
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u.1 - a, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
        Fin.ext (by dsimp; omega)⟩
  simpa using hbij

/-- Exact subpopulation cell counts of `synthetic200ObservedData`: `20` units at `(-1, -1)` and
`80` units at `(-1, -2)` in $S$ (`u.1 < 100`), and `25` units each at `(-1, 0)`, `(-1, -1)`,
`(1, 1)`, and `(1, 2)` in $S'$ (`100 ≤ u.1`). -/
theorem synthetic200ObservedData_table_counts :
    (Finset.univ.filter
      (fun u : Fin 200 ↦ u.1 < 100 ∧ synthetic200ObservedData u = (-1, -1))).card = 20 ∧
    (Finset.univ.filter
      (fun u : Fin 200 ↦ u.1 < 100 ∧ synthetic200ObservedData u = (-1, -2))).card = 80 ∧
    (Finset.univ.filter
      (fun u : Fin 200 ↦ 100 ≤ u.1 ∧ synthetic200ObservedData u = (-1, 0))).card = 25 ∧
    (Finset.univ.filter
      (fun u : Fin 200 ↦ 100 ≤ u.1 ∧ synthetic200ObservedData u = (-1, -1))).card = 25 ∧
    (Finset.univ.filter
      (fun u : Fin 200 ↦ 100 ≤ u.1 ∧ synthetic200ObservedData u = (1, 1))).card = 25 ∧
    (Finset.univ.filter
      (fun u : Fin 200 ↦ 100 ≤ u.1 ∧ synthetic200ObservedData u = (1, 2))).card = 25 := by
  have heq : ∀ (P : Fin 200 → Prop) [DecidablePred P] (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 200),
      (∀ u : Fin 200, P u ↔ a ≤ u.1 ∧ u.1 < b) →
      (Finset.univ.filter P).card = b - a := fun P _ a b hab hb hiff ↦ by
    have hf : Finset.univ.filter P =
        Finset.univ.filter (fun u : Fin 200 ↦ a ≤ u.1 ∧ u.1 < b) := by
      ext u; simp [hiff u]
    rw [hf, card_fin200_Ico hab hb]
  refine ⟨heq _ 0 20 (by omega) (by omega) ?_, heq _ 20 100 (by omega) (by omega) ?_,
    heq _ 100 125 (by omega) (by omega) ?_, heq _ 125 150 (by omega) (by omega) ?_,
    heq _ 150 175 (by omega) (by omega) ?_, heq _ 175 200 (by omega) (by omega) ?_⟩ <;>
  · intro u; simp only [synthetic200ObservedData_def]
    split_ifs <;> simp_all <;> omega

/-- Combined factual noise distribution `(e₁, e₂) ↦ 1 / 20` on `Bool × Fin 10` for
`synthetic200DiscoSCM`. -/
noncomputable def synthetic200NoiseDist (p : Bool × Fin 10) : ℝ :=
  syntheticTrtNoiseDist p.1 * syntheticOutNoiseDist p.2

/-- Definitional unfolding of `synthetic200NoiseDist`. -/
theorem synthetic200NoiseDist_def (p : Bool × Fin 10) :
    synthetic200NoiseDist p = syntheticTrtNoiseDist p.1 * syntheticOutNoiseDist p.2 := by rfl

/-- Joint factual-counterfactual distribution on `Fin 200 × ((Bool × Fin 10) × (Bool × Fin 10))`
for `synthetic200DiscoSCM`. -/
noncomputable def synthetic200JointPMF :
    Fin 200 × ((Bool × Fin 10) × (Bool × Fin 10)) → ℝ :=
  discoProdPMF (uniformUnitDist (Fin 200)) synthetic200NoiseDist

/-- Definitional unfolding of `synthetic200JointPMF`. -/
theorem synthetic200JointPMF_def :
    synthetic200JointPMF = discoProdPMF (uniformUnitDist (Fin 200)) synthetic200NoiseDist := by
  rfl

/-- Unit-level individual treatment effect $\mathrm{ITE}(u) := \mathbb{E}[Y^d_u(1)] -
\mathbb{E}[Y^d_u(-1)]$ in `synthetic200DiscoSCM`. -/
noncomputable def syntheticUnitITE (u : Fin 200) : ℝ :=
  discreteExp synthetic200NoiseDist
    (fun p ↦ (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal 1 0)
      u p .out : ℤ) : ℝ)) -
  discreteExp synthetic200NoiseDist
    (fun p ↦ (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt}
      (TwoVar.mkVal (-1) 0) u p .out : ℤ) : ℝ))

/-- Definitional unfolding of `syntheticUnitITE`. -/
theorem syntheticUnitITE_def (u : Fin 200) :
    syntheticUnitITE u =
      discreteExp synthetic200NoiseDist
        (fun p ↦ (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt}
          (TwoVar.mkVal 1 0) u p .out : ℤ) : ℝ)) -
      discreteExp synthetic200NoiseDist
        (fun p ↦ (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt}
          (TwoVar.mkVal (-1) 0) u p .out : ℤ) : ℝ)) := by rfl

private theorem card_fin200_lt_100 :
    ((Finset.univ : Finset (Fin 200)).filter (fun u ↦ u.1 < 100)).card = 100 := by
  have hf : (Finset.univ : Finset (Fin 200)).filter (fun u ↦ u.1 < 100) =
      Finset.univ.filter (fun u : Fin 200 ↦ 0 ≤ u.1 ∧ u.1 < 100) := by ext u; simp
  rw [hf, card_fin200_Ico (by omega) (by omega)]

private theorem card_fin200_not_lt_100 :
    ((Finset.univ : Finset (Fin 200)).filter (fun u ↦ ¬ u.1 < 100)).card = 100 := by
  have hf : (Finset.univ : Finset (Fin 200)).filter (fun u ↦ ¬ u.1 < 100) =
      Finset.univ.filter (fun u : Fin 200 ↦ 100 ≤ u.1 ∧ u.1 < 200) := by
    ext u; simp
  rw [hf, card_fin200_Ico (by omega) (by omega)]

private theorem sum_fin200_ite (a b : ℝ) :
    (∑ u : Fin 200, if u.1 < 100 then a else b) = 100 * a + 100 * b := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin 200 ↦ u.1 < 100)]
  have h₁ : (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ u.1 < 100),
        if u.1 < 100 then a else b) =
      ∑ _u ∈ Finset.univ.filter (fun u : Fin 200 ↦ u.1 < 100), a :=
    Finset.sum_congr rfl fun u hu ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hu).2 h
  have h₂ : (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ ¬ u.1 < 100),
        if u.1 < 100 then a else b) =
      ∑ _u ∈ Finset.univ.filter (fun u : Fin 200 ↦ ¬ u.1 < 100), b :=
    Finset.sum_congr rfl fun u hu ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hu).2
  rw [h₁, h₂, Finset.sum_const, Finset.sum_const, card_fin200_lt_100, card_fin200_not_lt_100,
    nsmul_eq_mul, nsmul_eq_mul]
  norm_num

private theorem card_fin10_lt_2 :
    ((Finset.univ : Finset (Fin 10)).filter (fun e ↦ e.1 < 2)).card = 2 := by decide

private theorem card_fin10_not_lt_5 :
    ((Finset.univ : Finset (Fin 10)).filter (fun e ↦ ¬ e.1 < 5)).card = 5 := by decide

private theorem sum_syntheticTrtNoiseDist : ∑ b : Bool, syntheticTrtNoiseDist b = 1 := by
  rw [Fintype.sum_bool]; norm_num

private theorem sum_syntheticOutNoiseDist : ∑ e₂ : Fin 10, syntheticOutNoiseDist e₂ = 1 := by
  simp [Finset.sum_const]

private theorem sum_synthetic200NoiseDist : ∑ p : Bool × Fin 10, synthetic200NoiseDist p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [synthetic200NoiseDist_def, ← Finset.mul_sum, sum_syntheticOutNoiseDist, mul_one,
    sum_syntheticTrtNoiseDist]

/-- All three component distributions of `synthetic200DiscoSCM` satisfy `IsProbDist`. -/
theorem isProbDist_synthetic200 :
    IsProbDist (uniformUnitDist (Fin 200)) ∧
    IsProbDist syntheticTrtNoiseDist ∧
    IsProbDist syntheticOutNoiseDist :=
  ⟨isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [Finset.sum_const]⟩,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, sum_syntheticTrtNoiseDist⟩,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, sum_syntheticOutNoiseDist⟩⟩

/-- Subpopulation treatment probabilities ($P(T_u = 1) = 0$ on $S$ vs. $1 / 2$ on $S'$ with
$T_u \in \{-1, 1\}$), Bernoulli outcome noise distributions ($E_S \sim B(0, 1, 0.2)$ and
$E_{S'} \sim B(0, 1, 0.5)$), and structural equations ($Y_u = 2 T_u + E_u$ on $S$ vs.
$Y_u = T_u + E_u$ on $S'$) in `synthetic200DiscoSCM`. -/
theorem synthetic200_subpop_mechanism_params :
    (∀ u : Fin 200, u.1 < 100 →
      synthetic200DiscoSCM.trtProb u 1 = 0 ∧
      synthetic200DiscoSCM.trtProb u (-1) = 1) ∧
    (∀ u : Fin 200, 100 ≤ u.1 →
      synthetic200DiscoSCM.trtProb u 1 = 1 / 2 ∧
      synthetic200DiscoSCM.trtProb u (-1) = 1 / 2) ∧
    (∀ (u : Fin 200) (p : Bool × Fin 10),
      (synthetic200DiscoSCM.toDiscoSCM).sol u p .trt = -1 ∨
      (synthetic200DiscoSCM.toDiscoSCM).sol u p .trt = 1) ∧
    ((∀ e₂ : Fin 10, syntheticNoiseS e₂ = 0 ∨ syntheticNoiseS e₂ = 1) ∧
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseS e₂ = 1) = 1 / 5 ∧
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseS e₂ = 0) = 4 / 5) ∧
    ((∀ e₂ : Fin 10, syntheticNoiseSPrime e₂ = 0 ∨ syntheticNoiseSPrime e₂ = 1) ∧
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseSPrime e₂ = 1) = 1 / 2 ∧
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseSPrime e₂ = 0) = 1 / 2) ∧
    (∀ (u : Fin 200) (p : Bool × Fin 10), u.1 < 100 →
      (synthetic200DiscoSCM.toDiscoSCM).sol u p .out =
        2 * (synthetic200DiscoSCM.toDiscoSCM).sol u p .trt + syntheticNoiseS p.2) ∧
    (∀ (u : Fin 200) (p : Bool × Fin 10), 100 ≤ u.1 →
      (synthetic200DiscoSCM.toDiscoSCM).sol u p .out =
        (synthetic200DiscoSCM.toDiscoSCM).sol u p .trt + syntheticNoiseSPrime p.2) := by
  have hcard_lt2_not :
      ((Finset.univ : Finset (Fin 10)).filter (fun e : Fin 10 ↦ ¬ e.1 < 2)).card = 8 := by decide
  have hcard_lt5 :
      ((Finset.univ : Finset (Fin 10)).filter (fun e : Fin 10 ↦ e.1 < 5)).card = 5 := by decide
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    rw [TwoVarDiscoSCM.trtProb_def, TwoVarDiscoSCM.trtProb_def]
    refine ⟨?_, ?_⟩
    · simp [synthetic200DiscoSCM_def, hu]
    · simp [synthetic200DiscoSCM_def, hu]
  · intro u hu
    have hnot : ¬ u.1 < 100 := Nat.not_lt.mpr hu
    rw [TwoVarDiscoSCM.trtProb_def, TwoVarDiscoSCM.trtProb_def, Finset.sum_filter,
      Finset.sum_filter, Fintype.sum_bool, Fintype.sum_bool]
    refine ⟨?_, ?_⟩ <;> simp [synthetic200DiscoSCM_def, hnot]
  · intro u p
    simp only [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.sol_ofTwoVar_trt, synthetic200DiscoSCM_def]
    by_cases hu : u.1 < 100
    · simp [hu]
    · cases p.1 <;> simp [hu]
  · intro e₂; by_cases he : e₂.1 < 2 <;> simp [syntheticNoiseS_def, he]
  · rw [discreteProb_def]
    have hflt : Finset.univ.filter (fun e₂ : Fin 10 ↦ syntheticNoiseS e₂ = 1) =
        Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 2) := by
      ext e₂; simp [syntheticNoiseS_def]
    rw [hflt]
    have hsum : (∑ e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 2),
          syntheticOutNoiseDist e₂) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 2), (1 / 10 : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ syntheticOutNoiseDist_apply _
    rw [hsum, Finset.sum_const, card_fin10_lt_2, nsmul_eq_mul]; norm_num
  · rw [discreteProb_def]
    have hflt : Finset.univ.filter (fun e₂ : Fin 10 ↦ syntheticNoiseS e₂ = 0) =
        Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 2) := by
      ext e₂; simp [syntheticNoiseS_def]
    rw [hflt]
    have hsum : (∑ e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 2),
          syntheticOutNoiseDist e₂) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 2), (1 / 10 : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ syntheticOutNoiseDist_apply _
    rw [hsum, Finset.sum_const, hcard_lt2_not, nsmul_eq_mul]; norm_num
  · intro e₂; by_cases he : e₂.1 < 5 <;> simp [syntheticNoiseSPrime_def, he]
  · rw [discreteProb_def]
    have hflt : Finset.univ.filter (fun e₂ : Fin 10 ↦ syntheticNoiseSPrime e₂ = 1) =
        Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 5) := by
      ext e₂; by_cases he : e₂.1 < 5 <;> simp [syntheticNoiseSPrime_def, he]
    rw [hflt]
    have hsum : (∑ e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 5),
          syntheticOutNoiseDist e₂) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 5), (1 / 10 : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ syntheticOutNoiseDist_apply _
    rw [hsum, Finset.sum_const, hcard_lt5, nsmul_eq_mul]; norm_num
  · rw [discreteProb_def]
    have hflt : Finset.univ.filter (fun e₂ : Fin 10 ↦ syntheticNoiseSPrime e₂ = 0) =
        Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 5) := by
      ext e₂; simp [syntheticNoiseSPrime_def]
    rw [hflt]
    have hsum : (∑ e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 5),
          syntheticOutNoiseDist e₂) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 5), (1 / 10 : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ syntheticOutNoiseDist_apply _
    rw [hsum, Finset.sum_const, card_fin10_not_lt_5, nsmul_eq_mul]; norm_num
  · intro u p hu
    simp [TwoVarDiscoSCM.toDiscoSCM_def, synthetic200DiscoSCM_def, hu]
  · intro u p hu
    simp [TwoVarDiscoSCM.toDiscoSCM_def, synthetic200DiscoSCM_def, Nat.not_lt.mpr hu]

/-- Individual-level valuation in subpopulation $S$ (`u.1 < 100`): $P(y_t; u) = P(E_S = y - 2t)$,
matching `condFactualOutcomeProb u (-1) y` at realized treatment `t = -1`. -/
theorem synthetic200_indivValuation_subpopS {u : Fin 200} (hu : u.1 < 100) (t y : ℤ) :
    synthetic200DiscoSCM.indivOutcomeProb u t y =
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseS e₂ = y - 2 * t) ∧
    synthetic200DiscoSCM.condFactualOutcomeProb u (-1) y =
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseS e₂ = y - 2 * (-1)) := by
  have hindiv : ∀ t' : ℤ, synthetic200DiscoSCM.indivOutcomeProb u t' y =
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseS e₂ = y - 2 * t') := fun t' ↦ by
    rw [TwoVarDiscoSCM.indivOutcomeProb_def, discreteProb_def]
    congr 1; ext e₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, synthetic200DiscoSCM_def, hu,
      ↓reduceIte]
    omega
  refine ⟨hindiv t, ?_⟩
  have hPu : synthetic200DiscoSCM.unitDist u ≠ 0 := by simp [synthetic200DiscoSCM_def]
  have htrt : synthetic200DiscoSCM.trtProb u (-1) ≠ 0 := by
    rw [TwoVarDiscoSCM.trtProb_def]
    simp [synthetic200DiscoSCM_def, hu]
  rw [TwoVarDiscoSCM.condFactualOutcomeProb_def,
    synthetic200DiscoSCM.jointFactualProb_factor u (-1) y, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero hPu htrt), hindiv (-1)]

/-- Individual-level valuation in subpopulation $S'$ (`100 ≤ u.1`): $P(y_t; u) =
P(E_{S'} = y - t)$, matching `condFactualOutcomeProb u t y` for both treatments `t ∈ {-1, 1}`. -/
theorem synthetic200_indivValuation_subpopSPrime {u : Fin 200} (hu : 100 ≤ u.1) (t y : ℤ) :
    synthetic200DiscoSCM.indivOutcomeProb u t y =
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseSPrime e₂ = y - t) ∧
    ((t = -1 ∨ t = 1) →
      synthetic200DiscoSCM.condFactualOutcomeProb u t y =
        discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseSPrime e₂ = y - t)) := by
  have hnot : ¬ u.1 < 100 := Nat.not_lt.mpr hu
  have hindiv : synthetic200DiscoSCM.indivOutcomeProb u t y =
      discreteProb syntheticOutNoiseDist (fun e₂ ↦ syntheticNoiseSPrime e₂ = y - t) := by
    rw [TwoVarDiscoSCM.indivOutcomeProb_def, discreteProb_def]
    congr 1; ext e₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, synthetic200DiscoSCM_def, hnot,
      ↓reduceIte]
    omega
  refine ⟨hindiv, fun ht ↦ ?_⟩
  have hPu : synthetic200DiscoSCM.unitDist u ≠ 0 := by simp [synthetic200DiscoSCM_def]
  have htrt : synthetic200DiscoSCM.trtProb u t ≠ 0 := by
    rw [TwoVarDiscoSCM.trtProb_def, Finset.sum_filter, Fintype.sum_bool]
    rcases ht with rfl | rfl <;> simp [synthetic200DiscoSCM_def, hnot]
  rw [TwoVarDiscoSCM.condFactualOutcomeProb_def,
    synthetic200DiscoSCM.jointFactualProb_factor u t y, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero hPu htrt), hindiv]

/-- Individual-level Layer 1, 2, and 3 equivalence
$P(y_t \mid \mathrm{ev}; u) = P(y_t; u) = P(y \mid t; u)$ in `synthetic200DiscoSCM` for any
realized evidence `ev` at unit `u` (with $t = -1$ on $S$ and $t \in \{-1, 1\}$ on $S'$). -/
theorem synthetic200_indivLayerValuations_eq
    (ev : (∀ i : TwoVar, TwoVar.Val ℤ ℤ i) → Prop) {u : Fin 200} {t : ℤ} (y₀ y : ℤ)
    (hEvU : discreteProb synthetic200JointPMF
      (fun ω ↦ ev ((synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1) ∧ ω.1 = u) ≠ 0)
    (ht : (u.1 < 100 ∧ t = -1) ∨ (100 ≤ u.1 ∧ (t = -1 ∨ t = 1))) :
    discreteCondProb synthetic200JointPMF
        (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt}
          (TwoVar.mkVal t y₀) ω.1 ω.2.2 .out = y)
        (fun ω ↦ ev ((synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1) ∧ ω.1 = u) =
      synthetic200DiscoSCM.indivOutcomeProb u t y ∧
    synthetic200DiscoSCM.indivOutcomeProb u t y =
      synthetic200DiscoSCM.condFactualOutcomeProb u t y := by
  have hparams := synthetic200_subpop_mechanism_params
  have htrt : synthetic200DiscoSCM.trtProb u t ≠ 0 := by
    rcases ht with ⟨hu, rfl⟩ | ⟨hu, rfl | rfl⟩
    · rw [(hparams.1 u hu).2]; norm_num
    · rw [(hparams.2.1 u hu).2]; norm_num
    · rw [(hparams.2.1 u hu).1]; norm_num
  have hdist := isProbDist_synthetic200
  exact synthetic200DiscoSCM.indivLayerValuations_eq_of_isProbDist
    hdist.2.1 hdist.2.2 ev y₀ y hEvU htrt

/-- Heterogeneous individual treatment effects across subpopulations in `synthetic200DiscoSCM`:
$\mathrm{ITE}(u) = 4$ for $u \in S$ (`u.1 < 100`) and $\mathrm{ITE}(u) = 2$ for $u \in S'$
(`100 ≤ u.1`). -/
theorem syntheticUnitITE_eq (u : Fin 200) :
    syntheticUnitITE u = if u.1 < 100 then 4 else 2 := by
  rw [syntheticUnitITE_def, discreteExp_def, discreteExp_def, ← Finset.sum_sub_distrib]
  have hdiff : ∀ p : Bool × Fin 10,
      (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal 1 0)
          u p .out : ℤ) : ℝ) -
        (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal (-1) 0)
          u p .out : ℤ) : ℝ) =
        if u.1 < 100 then 4 else 2 := fun p ↦ by
    rw [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.counterfactualOutcome_ofTwoVar_out,
      DiscoSCM.counterfactualOutcome_ofTwoVar_out, synthetic200DiscoSCM_def]
    by_cases hu : u.1 < 100 <;> simp [hu] <;> ring
  have hcongr : (∑ p : Bool × Fin 10,
        (synthetic200NoiseDist p *
            (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt} (TwoVar.mkVal 1 0)
              u p .out : ℤ) : ℝ) -
          synthetic200NoiseDist p *
            (((synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt}
              (TwoVar.mkVal (-1) 0) u p .out : ℤ) : ℝ))) =
      (∑ p : Bool × Fin 10, synthetic200NoiseDist p) * (if u.1 < 100 then 4 else 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_sub, hdiff p]
  rw [hcongr, sum_synthetic200NoiseDist, one_mul]

private theorem synthetic200_layer1_trt_neg_one (u : Fin 200) :
    discoLayer1Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist u
        (fun v ↦ v .trt = -1) =
      if u.1 < 100 then 1 else 1 / 2 := by
  rw [discoLayer1Valuation_def, Finset.sum_filter, Fintype.sum_prod_type]
  by_cases hu : u.1 < 100
  · simp only [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.sol_ofTwoVar_trt, synthetic200DiscoSCM_def,
      hu, ↓reduceIte, ← Fintype.sum_prod_type, sum_synthetic200NoiseDist]
  · simp only [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.sol_ofTwoVar_trt, synthetic200DiscoSCM_def,
      hu, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, synthetic200NoiseDist_def,
      syntheticTrtNoiseDist_apply]
    have h₁ : (∑ x : Fin 10, if (1 : ℤ) = -1 then (1 / 2 : ℝ) * syntheticOutNoiseDist x
        else 0) = 0 := by simp
    rw [h₁, zero_add, ← Finset.mul_sum, sum_syntheticOutNoiseDist, mul_one]

private theorem synthetic200_layer1_trt_and_out_neg_one (u : Fin 200) :
    discoLayer1Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist u
        (fun v ↦ v .trt = -1 ∧ v .out = -1) =
      if u.1 < 100 then 1 / 5 else 1 / 4 := by
  rw [discoLayer1Valuation_def, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hu : u.1 < 100
  · simp only [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.sol_ofTwoVar_trt,
      DiscoSCM.sol_ofTwoVar_out, synthetic200DiscoSCM_def, hu, ↓reduceIte, true_and,
      synthetic200NoiseDist_def, syntheticTrtNoiseDist_apply, syntheticOutNoiseDist_apply,
      syntheticNoiseS_def, ← Finset.sum_add_distrib]
    have hsum2 : (∑ e₂ : Fin 10,
        ((if 2 * (-1 : ℤ) + (if e₂.1 < 2 then 1 else 0) = -1 then (1 / 2 : ℝ) * (1 / 10) else 0) +
          if 2 * (-1 : ℤ) + (if e₂.1 < 2 then 1 else 0) = -1 then (1 / 2 : ℝ) * (1 / 10)
          else 0)) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 2), (1 / 10 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      by_cases he : e₂.1 < 2
      · simp [he]; norm_num
      · simp [he]
    rw [hsum2, Finset.sum_const, card_fin10_lt_2, nsmul_eq_mul]; norm_num
  · simp only [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.sol_ofTwoVar_trt,
      DiscoSCM.sol_ofTwoVar_out, synthetic200DiscoSCM_def, hu, ↓reduceIte, Bool.false_eq_true,
      synthetic200NoiseDist_def, syntheticTrtNoiseDist_apply, syntheticOutNoiseDist_apply,
      syntheticNoiseSPrime_def]
    have htrue : (∑ e₂ : Fin 10,
        if ((1 : ℤ) = -1 ∧ (1 : ℤ) + (if e₂.1 < 5 then 1 else 0) = -1) then
          (1 / 2 : ℝ) * (1 / 10) else 0) = 0 := by simp
    rw [htrue, zero_add]
    have hfalse : (∑ e₂ : Fin 10,
        if (True ∧ (-1 : ℤ) + (if e₂.1 < 5 then 1 else 0) = -1) then
          (1 / 2 : ℝ) * (1 / 10) else 0) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 5), (1 / 20 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      by_cases he : e₂.1 < 5
      · simp [he]
      · simp [he]; norm_num
    rw [hfalse, Finset.sum_const, card_fin10_not_lt_5, nsmul_eq_mul]; norm_num

private theorem synthetic200_layer2_neg_one (u : Fin 200) :
    discoLayer2Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist
        {.trt} (TwoVar.mkVal (-1) 0) u (fun v ↦ v .out = -1) =
      if u.1 < 100 then 1 / 5 else 1 / 2 := by
  have hnd : synthetic200NoiseDist =
      fun p : Bool × Fin 10 ↦
        synthetic200DiscoSCM.trtNoiseDist p.1 * synthetic200DiscoSCM.outNoiseDist p.2 := rfl
  rw [hnd, synthetic200DiscoSCM.discoLayer2Valuation_toDiscoSCM_eq_indivOutcomeProb
    sum_syntheticTrtNoiseDist u (-1) 0 (-1), TwoVarDiscoSCM.indivOutcomeProb_def,
    Finset.sum_filter]
  by_cases hu : u.1 < 100
  · simp only [synthetic200DiscoSCM_def, hu, ↓reduceIte, syntheticNoiseS_def,
      syntheticOutNoiseDist_apply]
    have h2 : (∑ e₂ : Fin 10,
        if 2 * (-1 : ℤ) + (if e₂.1 < 2 then 1 else 0) = -1 then (1 / 10 : ℝ) else 0) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 2), (1 / 10 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ ↦ by by_cases he : e₂.1 < 2 <;> simp [he]
    rw [h2, Finset.sum_const, card_fin10_lt_2, nsmul_eq_mul]; norm_num
  · simp only [synthetic200DiscoSCM_def, hu, ↓reduceIte, syntheticNoiseSPrime_def,
      syntheticOutNoiseDist_apply]
    have h5 : (∑ e₂ : Fin 10,
        if (-1 : ℤ) + (if e₂.1 < 5 then 1 else 0) = -1 then (1 / 10 : ℝ) else 0) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 5), (1 / 10 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ ↦ by by_cases he : e₂.1 < 5 <;> simp [he]
    rw [h5, Finset.sum_const, card_fin10_not_lt_5, nsmul_eq_mul]; norm_num

private theorem synthetic200_layer1_out_neg_one (u : Fin 200) :
    discoLayer1Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist u
        (fun v ↦ v .out = -1) =
      if u.1 < 100 then 1 / 5 else 1 / 4 := by
  rw [← synthetic200_layer1_trt_and_out_neg_one u, discoLayer1Valuation_def,
    discoLayer1Valuation_def, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [TwoVarDiscoSCM.toDiscoSCM_def, DiscoSCM.sol_ofTwoVar_trt, DiscoSCM.sol_ofTwoVar_out,
    synthetic200DiscoSCM_def, syntheticNoiseS_def, syntheticNoiseSPrime_def]
  by_cases hu : u.1 < 100
  · simp [hu]
  · cases p.1 <;> by_cases he : p.2.1 < 5 <;> simp [hu, he]

private theorem discreteProb_synthetic200_factual (ev : (∀ i : TwoVar, TwoVar.Val ℤ ℤ i) → Prop)
    [DecidablePred ev] :
    discreteProb synthetic200JointPMF
        (fun ω ↦ ev ((synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1)) =
      discoPopLayer1Valuation synthetic200DiscoSCM.toDiscoSCM (uniformUnitDist (Fin 200))
        synthetic200NoiseDist ev := by
  have hindep : IsIndepCounterfactualNoise synthetic200NoiseDist
      (fun q : (Bool × Fin 10) × (Bool × Fin 10) ↦
        synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2) :=
    isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
  rw [discoPopLayer1Valuation_def]
  have hpart : discreteProb synthetic200JointPMF
        (fun ω ↦ ev ((synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1)) =
      ∑ u : Fin 200, discreteProb synthetic200JointPMF
        (fun ω ↦ ev ((synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1) ∧ ω.1 = u) := by
    simp only [discreteProb_def, Finset.sum_filter]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_eq_single ω.1]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  rw [hpart]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [synthetic200JointPMF_def, discoProdPMF_eq_discoJointPMF,
    discreteProb_evidence_and_unit_eq synthetic200DiscoSCM.toDiscoSCM (uniformUnitDist (Fin 200))
      hindep sum_synthetic200NoiseDist ev u]

private theorem synthetic200_popLayer1_trt_neg_one :
    discoPopLayer1Valuation synthetic200DiscoSCM.toDiscoSCM (uniformUnitDist (Fin 200))
      synthetic200NoiseDist (fun v ↦ v .trt = -1) = 3 / 4 := by
  rw [discoPopLayer1Valuation_def]
  have heq : (∑ u : Fin 200, uniformUnitDist (Fin 200) u *
        discoLayer1Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist u
          (fun v ↦ v .trt = -1)) =
      ∑ u : Fin 200, if u.1 < 100 then (1 / 200 : ℝ) else 1 / 400 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [uniformUnitDist_apply, synthetic200_layer1_trt_neg_one]
    have hc : (Fintype.card (Fin 200) : ℝ) = 200 := by simp
    rw [hc]
    by_cases hu : u.1 < 100
    · simp [hu]
    · simp [hu]; norm_num
  rw [heq, sum_fin200_ite]; norm_num

private theorem synthetic200_popLayer1_trt_and_out_neg_one :
    discoPopLayer1Valuation synthetic200DiscoSCM.toDiscoSCM (uniformUnitDist (Fin 200))
      synthetic200NoiseDist (fun v ↦ v .trt = -1 ∧ v .out = -1) = 9 / 40 := by
  rw [discoPopLayer1Valuation_def]
  have heq : (∑ u : Fin 200, uniformUnitDist (Fin 200) u *
        discoLayer1Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist u
          (fun v ↦ v .trt = -1 ∧ v .out = -1)) =
      ∑ u : Fin 200, if u.1 < 100 then (1 / 1000 : ℝ) else 1 / 800 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [uniformUnitDist_apply, synthetic200_layer1_trt_and_out_neg_one]
    have hc : (Fintype.card (Fin 200) : ℝ) = 200 := by simp
    rw [hc]
    by_cases hu : u.1 < 100 <;> simp [hu] <;> norm_num
  rw [heq, sum_fin200_ite]; norm_num

/-- Population associational conditional probability $P(Y = -1 \mid T = -1) = 3 / 10$ in
`synthetic200DiscoSCM`. -/
theorem synthetic200_popLayer1_condProb :
    discreteCondProb synthetic200JointPMF
      (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .out = -1)
      (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1) = 3 / 10 := by
  rw [discreteCondProb_eq_div_discreteProb,
    discreteProb_congr synthetic200JointPMF (fun ω ↦ and_comm),
    discreteProb_synthetic200_factual (fun v ↦ v .trt = -1 ∧ v .out = -1),
    discreteProb_synthetic200_factual (fun v ↦ v .trt = -1),
    synthetic200_popLayer1_trt_and_out_neg_one, synthetic200_popLayer1_trt_neg_one]
  norm_num

/-- Empirical conditional frequency of $y_u = -1$ given $t_u = -1$ in `synthetic200ObservedData`:
the numerator count is $25 + 20 = 45$, the denominator count is $50 + 100 = 150$, and their ratio
equals $3 / 10$, matching `synthetic200_popLayer1_condProb`. -/
theorem synthetic200ObservedData_empiricalCondFreq :
    (Finset.univ.filter
      (fun u : Fin 200 ↦ synthetic200ObservedData u = (-1, -1))).card = 25 + 20 ∧
    (Finset.univ.filter
      (fun u : Fin 200 ↦ (synthetic200ObservedData u).1 = -1)).card = 50 + 100 ∧
    (((Finset.univ.filter
        (fun u : Fin 200 ↦ synthetic200ObservedData u = (-1, -1))).card : ℝ) /
      ((Finset.univ.filter
        (fun u : Fin 200 ↦ (synthetic200ObservedData u).1 = -1)).card : ℝ)) = 3 / 10 ∧
    (((Finset.univ.filter
        (fun u : Fin 200 ↦ synthetic200ObservedData u = (-1, -1))).card : ℝ) /
      ((Finset.univ.filter
        (fun u : Fin 200 ↦ (synthetic200ObservedData u).1 = -1)).card : ℝ)) =
      discreteCondProb synthetic200JointPMF
        (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .out = -1)
        (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1) := by
  have htc := synthetic200ObservedData_table_counts
  have hnum : (Finset.univ.filter
      (fun u : Fin 200 ↦ synthetic200ObservedData u = (-1, -1))).card = 25 + 20 := by
    have hunion : Finset.univ.filter (fun u : Fin 200 ↦ synthetic200ObservedData u = (-1, -1)) =
        Finset.univ.filter
          (fun u : Fin 200 ↦ 100 ≤ u.1 ∧ synthetic200ObservedData u = (-1, -1)) ∪
        Finset.univ.filter
          (fun u : Fin 200 ↦ u.1 < 100 ∧ synthetic200ObservedData u = (-1, -1)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h ↦ if hu : u.1 < 100 then Or.inr ⟨hu, h⟩ else Or.inl ⟨Nat.not_lt.mp hu, h⟩,
        fun h ↦ h.elim And.right And.right⟩
    have hdisj : Disjoint
        (Finset.univ.filter
          (fun u : Fin 200 ↦ 100 ≤ u.1 ∧ synthetic200ObservedData u = (-1, -1)))
        (Finset.univ.filter
          (fun u : Fin 200 ↦ u.1 < 100 ∧ synthetic200ObservedData u = (-1, -1))) := by
      rw [Finset.disjoint_left]
      intro u h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, htc.2.2.2.1, htc.1]
  have hden : (Finset.univ.filter
      (fun u : Fin 200 ↦ (synthetic200ObservedData u).1 = -1)).card = 50 + 100 := by
    have hf : Finset.univ.filter (fun u : Fin 200 ↦ (synthetic200ObservedData u).1 = -1) =
        Finset.univ.filter (fun u : Fin 200 ↦ 0 ≤ u.1 ∧ u.1 < 150) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, synthetic200ObservedData_def]
      split_ifs <;> simp_all <;> omega
    rw [hf, card_fin200_Ico (by omega) (by omega)]
  refine ⟨hnum, hden, ?_, ?_⟩
  · rw [hnum, hden]; norm_num
  · rw [hnum, hden, synthetic200_popLayer1_condProb]; norm_num

/-- Population interventional valuation $P(Y^d(-1) = -1) = 7 / 20$ in `synthetic200DiscoSCM`. -/
theorem synthetic200_popLayer2_valuation :
    discoPopLayer2Valuation synthetic200DiscoSCM.toDiscoSCM (uniformUnitDist (Fin 200))
      synthetic200NoiseDist {.trt} (TwoVar.mkVal (-1) 0) (fun v ↦ v .out = -1) = 7 / 20 := by
  rw [discoPopLayer2Valuation_def]
  have heq : (∑ u : Fin 200, uniformUnitDist (Fin 200) u *
        discoLayer2Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist {.trt}
          (TwoVar.mkVal (-1) 0) u (fun v ↦ v .out = -1)) =
      ∑ u : Fin 200, if u.1 < 100 then (1 / 1000 : ℝ) else 1 / 400 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [uniformUnitDist_apply, synthetic200_layer2_neg_one]
    have hc : (Fintype.card (Fin 200) : ℝ) = 200 := by simp
    rw [hc]
    by_cases hu : u.1 < 100 <;> simp [hu] <;> norm_num
  rw [heq, sum_fin200_ite]; norm_num

/-- Counterfactual empty-intervention query $P(Y^d = -1 \mid T = -1) = 13 / 60$ in
`synthetic200DiscoSCM`, strictly contrasting with $P^{\mathrm{SCM}}(Y(\emptyset) = -1 \mid
T = -1) = 3 / 10$ in `(synthetic200DiscoSCM.toDiscoSCM).toSCM`. -/
theorem synthetic200_popLayer3_emptyIntervention_and_scm_contrast :
    discreteCondProb synthetic200JointPMF
      (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).emptyInterventionOutcome ω.1 ω.2.2 .out = -1)
      (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1) = 13 / 60 ∧
    discreteCondProb
      (fun ue : Fin 200 × (Bool × Fin 10) ↦
        uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
      (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).potentialOutcome ∅
        (TwoVar.mkVal 0 0) ue .out = -1)
      (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1) = 3 / 10 := by
  have hindep : IsIndepCounterfactualNoise synthetic200NoiseDist
      (fun q : (Bool × Fin 10) × (Bool × Fin 10) ↦
        synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2) :=
    isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
  have hc : (Fintype.card (Fin 200) : ℝ) = 200 := by simp
  refine ⟨?_, ?_⟩
  · rw [discreteCondProb_congr synthetic200JointPMF
        (fun ω ↦ by rw [← DiscoSCM.counterfactualOutcome_empty (x := TwoVar.mkVal 0 0)])
        (fun _ ↦ Iff.rfl),
      synthetic200JointPMF_def, discoProdPMF_eq_discoJointPMF,
      popCounterfactualCondProb_eq_sum_abduction synthetic200DiscoSCM.toDiscoSCM
        (uniformUnitDist (Fin 200)) hindep sum_synthetic200NoiseDist ∅ (TwoVar.mkVal 0 0)
        (fun v ↦ v .out = -1) (fun v ↦ v .trt = -1)]
    have hden : discreteProb
          (discoJointPMF (uniformUnitDist (Fin 200))
            (fun q ↦ synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2))
          (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1) = 3 / 4 := by
      rw [← discoProdPMF_eq_discoJointPMF, ← synthetic200JointPMF_def,
        discreteProb_synthetic200_factual (fun v ↦ v .trt = -1),
        synthetic200_popLayer1_trt_neg_one]
    have heq : (∑ u : Fin 200,
          discoLayer2Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist ∅
              (TwoVar.mkVal 0 0) u (fun v ↦ v .out = -1) *
            discreteCondProb
              (discoJointPMF (uniformUnitDist (Fin 200))
                (fun q ↦ synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2))
              (fun ω ↦ ω.1 = u)
              (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1)) =
        ∑ u : Fin 200, if u.1 < 100 then (1 / 750 : ℝ) else 1 / 1200 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [discoLayer2Valuation_empty_eq_discoLayer1Valuation, synthetic200_layer1_out_neg_one,
        discreteCondProb_eq_div_discreteProb, hden,
        discreteProb_congr _ (fun _ ↦ and_comm),
        discreteProb_evidence_and_unit_eq synthetic200DiscoSCM.toDiscoSCM
          (uniformUnitDist (Fin 200)) hindep sum_synthetic200NoiseDist (fun v ↦ v .trt = -1) u,
        uniformUnitDist_apply, hc, synthetic200_layer1_trt_neg_one]
      by_cases hu : u.1 < 100 <;> simp [hu] <;> norm_num
    rw [heq, sum_fin200_ite]; norm_num
  · rw [discreteCondProb_eq_div_discreteProb]
    have hnum : discreteProb
          (fun ue : Fin 200 × (Bool × Fin 10) ↦
            uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
          (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).potentialOutcome ∅
              (TwoVar.mkVal 0 0) ue .out = -1 ∧
            ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1) = 9 / 40 := by
      rw [discreteProb_congr _ (A' := fun ue ↦
          ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1 ∧
            ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .out = -1)
          (fun ue ↦ by rw [RecursiveSCM.potentialOutcome_empty]; exact and_comm),
        ← synthetic200_popLayer1_trt_and_out_neg_one,
        discoPopLayer1Valuation_eq_scmAssociationalValuation, scmAssociationalValuation_def,
        discreteProb_def]
    have hden : discreteProb
          (fun ue : Fin 200 × (Bool × Fin 10) ↦
            uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
          (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1) = 3 / 4 := by
      rw [← synthetic200_popLayer1_trt_neg_one,
        discoPopLayer1Valuation_eq_scmAssociationalValuation, scmAssociationalValuation_def,
        discreteProb_def]
    rw [hnum, hden]; norm_num

/-- Population consistency query $P(Y^d(-1) = -1 \mid T = -1, Y = -1) = 11 / 30$ in
`synthetic200DiscoSCM`, strictly contrasting with $P^{\mathrm{SCM}}(Y(-1) = -1 \mid T = -1,
Y = -1) = 1$ in `(synthetic200DiscoSCM.toDiscoSCM).toSCM`. -/
theorem synthetic200_popLayer3_consistency_and_scm_contrast :
    discreteCondProb synthetic200JointPMF
      (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).counterfactualOutcome {.trt}
        (TwoVar.mkVal (-1) 0) ω.1 ω.2.2 .out = -1)
      (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1 ∧
        (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .out = -1) = 11 / 30 ∧
    discreteCondProb
      (fun ue : Fin 200 × (Bool × Fin 10) ↦
        uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
      (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).potentialOutcome {.trt}
        (TwoVar.mkVal (-1) 0) ue .out = -1)
      (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1 ∧
        ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .out = -1) = 1 := by
  have hindep : IsIndepCounterfactualNoise synthetic200NoiseDist
      (fun q : (Bool × Fin 10) × (Bool × Fin 10) ↦
        synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2) :=
    isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
  have hc : (Fintype.card (Fin 200) : ℝ) = 200 := by simp
  refine ⟨?_, ?_⟩
  · rw [synthetic200JointPMF_def, discoProdPMF_eq_discoJointPMF,
      popCounterfactualCondProb_eq_sum_abduction synthetic200DiscoSCM.toDiscoSCM
        (uniformUnitDist (Fin 200)) hindep sum_synthetic200NoiseDist {.trt} (TwoVar.mkVal (-1) 0)
        (fun v ↦ v .out = -1) (fun v ↦ v .trt = -1 ∧ v .out = -1)]
    have hden : discreteProb
          (discoJointPMF (uniformUnitDist (Fin 200))
            (fun q ↦ synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2))
          (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1 ∧
            (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .out = -1) = 9 / 40 := by
      rw [← discoProdPMF_eq_discoJointPMF, ← synthetic200JointPMF_def,
        discreteProb_synthetic200_factual (fun v ↦ v .trt = -1 ∧ v .out = -1),
        synthetic200_popLayer1_trt_and_out_neg_one]
    have heq : (∑ u : Fin 200,
          discoLayer2Valuation synthetic200DiscoSCM.toDiscoSCM synthetic200NoiseDist {.trt}
              (TwoVar.mkVal (-1) 0) u (fun v ↦ v .out = -1) *
            discreteCondProb
              (discoJointPMF (uniformUnitDist (Fin 200))
                (fun q ↦ synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2))
              (fun ω ↦ ω.1 = u)
              (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1 ∧
                (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .out = -1)) =
        ∑ u : Fin 200, if u.1 < 100 then (2 / 2250 : ℝ) else 1 / 360 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [synthetic200_layer2_neg_one, discreteCondProb_eq_div_discreteProb, hden,
        discreteProb_congr _ (fun _ ↦ and_comm),
        discreteProb_evidence_and_unit_eq synthetic200DiscoSCM.toDiscoSCM
          (uniformUnitDist (Fin 200)) hindep sum_synthetic200NoiseDist
          (fun v ↦ v .trt = -1 ∧ v .out = -1) u,
        uniformUnitDist_apply, hc, synthetic200_layer1_trt_and_out_neg_one]
      by_cases hu : u.1 < 100 <;> simp [hu] <;> norm_num
    rw [heq, sum_fin200_ite]; norm_num
  · rw [discreteCondProb_eq_div_discreteProb]
    have heq_ev : discreteProb
          (fun ue : Fin 200 × (Bool × Fin 10) ↦
            uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
          (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).potentialOutcome {.trt}
              (TwoVar.mkVal (-1) 0) ue .out = -1 ∧
            (((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1 ∧
              ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .out = -1)) =
        discreteProb
          (fun ue : Fin 200 × (Bool × Fin 10) ↦
            uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
          (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1 ∧
            ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .out = -1) := by
      refine discreteProb_congr _ fun ue ↦ ⟨fun h ↦ h.2, fun ⟨htrt, hout⟩ ↦ ⟨?_, htrt, hout⟩⟩
      have hpo := ((synthetic200DiscoSCM.toDiscoSCM).toSCM).potentialOutcome_eq_sol_of_eq
        (X := {.trt}) (x := TwoVar.mkVal (-1) 0) (u := ue)
        (fun i hi ↦ by
          rcases Set.mem_singleton_iff.mp hi with rfl
          simpa [TwoVar.mkVal_trt] using htrt)
      rw [hpo, hout]
    have hden_val : discreteProb
          (fun ue : Fin 200 × (Bool × Fin 10) ↦
            uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
          (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1 ∧
            ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .out = -1) = 9 / 40 := by
      rw [← synthetic200_popLayer1_trt_and_out_neg_one,
        discoPopLayer1Valuation_eq_scmAssociationalValuation, scmAssociationalValuation_def,
        discreteProb_def]
    rw [heq_ev, hden_val]; norm_num

/-- Layer 1 and Layer 2 agreement between `synthetic200DiscoSCM` and its `RecursiveSCM`
embedding `(synthetic200DiscoSCM.toDiscoSCM).toSCM`: $P^{\mathrm{SCM}}(Y = -1 \mid T = -1) =
3 / 10$ and $P^{\mathrm{SCM}}(Y(-1) = -1) = 7 / 20$. -/
theorem synthetic200_scm_layer1_layer2_agreement :
    discreteCondProb
      (fun ue : Fin 200 × (Bool × Fin 10) ↦
        uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
      (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .out = -1)
      (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1) = 3 / 10 ∧
    scmInterventionalValuation (synthetic200DiscoSCM.toDiscoSCM).toSCM
      (fun ue : Fin 200 × (Bool × Fin 10) ↦
        uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
      {.trt} (TwoVar.mkVal (-1) 0) (fun v ↦ v .out = -1) = 7 / 20 := by
  refine ⟨?_, ?_⟩
  · rw [discreteCondProb_eq_div_discreteProb, discreteProb_congr _ (fun _ ↦ and_comm)]
    have hnum : discreteProb
          (fun ue : Fin 200 × (Bool × Fin 10) ↦
            uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
          (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1 ∧
            ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .out = -1) = 9 / 40 := by
      rw [← synthetic200_popLayer1_trt_and_out_neg_one,
        discoPopLayer1Valuation_eq_scmAssociationalValuation, scmAssociationalValuation_def,
        discreteProb_def]
    have hden : discreteProb
          (fun ue : Fin 200 × (Bool × Fin 10) ↦
            uniformUnitDist (Fin 200) ue.1 * synthetic200NoiseDist ue.2)
          (fun ue ↦ ((synthetic200DiscoSCM.toDiscoSCM).toSCM).sol ue .trt = -1) = 3 / 4 := by
      rw [← synthetic200_popLayer1_trt_neg_one,
        discoPopLayer1Valuation_eq_scmAssociationalValuation, scmAssociationalValuation_def,
        discreteProb_def]
    rw [hnum, hden]; norm_num
  · rw [← discoPopLayer2Valuation_self_eq_scmInterventionalValuation,
      synthetic200_popLayer2_valuation]

private theorem synthetic200_unitPost_apply (u : Fin 200) :
    discreteCondProb synthetic200JointPMF (fun ω ↦ ω.1 = u)
        (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1) =
      if u.1 < 100 then (1 / 150 : ℝ) else 1 / 300 := by
  have hindep : IsIndepCounterfactualNoise synthetic200NoiseDist
      (fun q : (Bool × Fin 10) × (Bool × Fin 10) ↦
        synthetic200NoiseDist q.1 * synthetic200NoiseDist q.2) :=
    isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
  have hden : discreteProb synthetic200JointPMF
      (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1) = 3 / 4 := by
    rw [discreteProb_synthetic200_factual (fun v ↦ v .trt = -1),
      synthetic200_popLayer1_trt_neg_one]
  have hc : (Fintype.card (Fin 200) : ℝ) = 200 := by simp
  rw [discreteCondProb_eq_div_discreteProb, hden, synthetic200JointPMF_def,
    discoProdPMF_eq_discoJointPMF, discreteProb_congr _ (fun _ ↦ and_comm),
    discreteProb_evidence_and_unit_eq synthetic200DiscoSCM.toDiscoSCM
      (uniformUnitDist (Fin 200)) hindep sum_synthetic200NoiseDist (fun v ↦ v .trt = -1) u,
    uniformUnitDist_apply, hc, synthetic200_layer1_trt_neg_one]
  by_cases hu : u.1 < 100 <;> simp [hu] <;> norm_num

private theorem synthetic200_condFactual_neg_one (u : Fin 200) :
    synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) =
      if u.1 < 100 then (1 / 5 : ℝ) else 1 / 2 := by
  by_cases hu : u.1 < 100
  · rw [(synthetic200_indivValuation_subpopS hu (-1) (-1)).2, discreteProb_def,
      Finset.sum_filter]
    have hsum : (∑ e₂ : Fin 10, if syntheticNoiseS e₂ = -1 - 2 * (-1) then
          syntheticOutNoiseDist e₂ else 0) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ e₂.1 < 2), (1 / 10 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [syntheticNoiseS_def, syntheticOutNoiseDist_apply]
      by_cases he : e₂.1 < 2 <;> simp [he]
    rw [hsum, Finset.sum_const, card_fin10_lt_2, nsmul_eq_mul]
    simp [hu]; norm_num
  · rw [(synthetic200_indivValuation_subpopSPrime (Nat.not_lt.mp hu) (-1) (-1)).2 (Or.inl rfl),
      discreteProb_def, Finset.sum_filter]
    have hsum : (∑ e₂ : Fin 10, if syntheticNoiseSPrime e₂ = -1 - (-1) then
          syntheticOutNoiseDist e₂ else 0) =
        ∑ _e₂ ∈ Finset.univ.filter (fun e₂ : Fin 10 ↦ ¬ e₂.1 < 5), (1 / 10 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [syntheticNoiseSPrime_def, syntheticOutNoiseDist_apply]
      by_cases he : e₂.1 < 5 <;> simp [he]
    rw [hsum, Finset.sum_const, card_fin10_not_lt_5, nsmul_eq_mul]
    simp [hu]; norm_num

/-- Exact unit posterior distribution $P(u \mid T = -1)$ in `synthetic200DiscoSCM`: assigns
$1 / 150 = (2 / 3) \cdot (1 / 100)$ to each $u \in S$ (`u.1 < 100`) and
$1 / 300 = (1 / 3) \cdot (1 / 100)$ to each $u \in S'$ (`100 ≤ u.1`), forms a normalized
`IsProbDist` with subpopulation masses $2 / 3$ and $1 / 3$, and recovers the population
conditional probability $3 / 10$. -/
theorem synthetic200_unitPosterior_given_trt_neg_one :
    let unitPost : Fin 200 → ℝ := fun u ↦
      discreteCondProb synthetic200JointPMF (fun ω ↦ ω.1 = u)
        (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1)
    (∀ u : Fin 200, unitPost u = if u.1 < 100 then (1 / 150 : ℝ) else 1 / 300) ∧
    (∀ u : Fin 200,
      unitPost u = if u.1 < 100 then (2 / 3 : ℝ) * (1 / 100) else (1 / 3 : ℝ) * (1 / 100)) ∧
    IsProbDist unitPost ∧
    (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ u.1 < 100), unitPost u) = 2 / 3 ∧
    (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ ¬ u.1 < 100), unitPost u) = 1 / 3 ∧
    (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * unitPost u) =
      3 / 10 := by
  intro unitPost
  have hval : ∀ u : Fin 200, unitPost u = if u.1 < 100 then (1 / 150 : ℝ) else 1 / 300 :=
    fun u ↦ synthetic200_unitPost_apply u
  have hprod : ∀ u : Fin 200,
      unitPost u = if u.1 < 100 then (2 / 3 : ℝ) * (1 / 100) else (1 / 3 : ℝ) * (1 / 100) :=
    fun u ↦ by rw [hval u]; split_ifs <;> norm_num
  have hdist : IsProbDist unitPost := by
    refine isProbDist_iff.mpr ⟨fun u ↦ by rw [hval u]; split_ifs <;> norm_num, ?_⟩
    simp_rw [hval]
    rw [sum_fin200_ite]; norm_num
  have hS : (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ u.1 < 100), unitPost u) = 2 / 3 := by
    have hcongr : (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ u.1 < 100), unitPost u) =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin 200 ↦ u.1 < 100), (1 / 150 : ℝ) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hval u, ite_eq_left (Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, card_fin200_lt_100, nsmul_eq_mul]; norm_num
  have hSp : (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ ¬ u.1 < 100), unitPost u) = 1 / 3 := by
    have hcongr : (∑ u ∈ Finset.univ.filter (fun u : Fin 200 ↦ ¬ u.1 < 100), unitPost u) =
        ∑ _u ∈ Finset.univ.filter (fun u : Fin 200 ↦ ¬ u.1 < 100), (1 / 300 : ℝ) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hval u, ite_eq_right (Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, card_fin200_not_lt_100, nsmul_eq_mul]; norm_num
  have hsum :
      (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * unitPost u) =
        3 / 10 := by
    have heq :
        (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * unitPost u) =
          ∑ u : Fin 200, if u.1 < 100 then (1 / 5 : ℝ) * (1 / 150) else (1 / 2 : ℝ) * (1 / 300) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [synthetic200_condFactual_neg_one u, hval u]
        by_cases hu : u.1 < 100 <;> simp [hu]
    rw [heq, sum_fin200_ite]; norm_num
  exact ⟨hval, hprod, hdist, hS, hSp, hsum⟩

/-- Counterexample refuting the literal unnormalized unit posterior weight formula
$w_{\mathrm{lit}}(u) = \frac{2}{3} \cdot \frac{1}{200}$ on `Fin 200`: its total mass is
$2 / 3 \ne 1$ (violating `IsProbDist`), it disagrees with the true posterior $P(u \mid T = -1)$ on
every unit $u$ with `u.1 < 100`, and substituting it into the population abduction sum yields
$7 / 30 \ne 3 / 10$. -/
theorem synthetic200_sourcePosteriorFormula_counterexample :
    let w_lit : Fin 200 → ℝ :=
      fun u ↦ if u.1 < 100 then (2 / 3 : ℝ) * (1 / 200) else (2 / 3 : ℝ) * (1 / 200)
    (∑ u : Fin 200, w_lit u) = 2 / 3 ∧ (∑ u : Fin 200, w_lit u) ≠ 1 ∧
    ¬ IsProbDist w_lit ∧
    (∀ u : Fin 200, u.1 < 100 →
      w_lit u ≠ discreteCondProb synthetic200JointPMF (fun ω ↦ ω.1 = u)
        (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1)) ∧
    (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * w_lit u) = 7 / 30 ∧
    (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * w_lit u) ≠
      3 / 10 := by
  intro w_lit
  have hsum : (∑ u : Fin 200, w_lit u) = 2 / 3 := by
    dsimp only [w_lit]
    rw [sum_fin200_ite]; norm_num
  have hsum_ne : (∑ u : Fin 200, w_lit u) ≠ 1 := by rw [hsum]; norm_num
  have hnot : ¬ IsProbDist w_lit := fun hp ↦ hsum_ne hp.sum_eq_one
  have hne : ∀ u : Fin 200, u.1 < 100 →
      w_lit u ≠ discreteCondProb synthetic200JointPMF (fun ω ↦ ω.1 = u)
        (fun ω ↦ (synthetic200DiscoSCM.toDiscoSCM).sol ω.1 ω.2.1 .trt = -1) := fun u hu ↦ by
    dsimp only [w_lit]
    rw [synthetic200_unitPost_apply u, ite_eq_left hu, ite_eq_left hu]
    norm_num
  have hwsum :
      (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * w_lit u) =
        7 / 30 := by
    have heq :
        (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * w_lit u) =
          ∑ u : Fin 200, if u.1 < 100 then (1 / 5 : ℝ) * ((2 / 3) * (1 / 200))
            else (1 / 2 : ℝ) * ((2 / 3) * (1 / 200)) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [synthetic200_condFactual_neg_one u]
        dsimp only [w_lit]
        by_cases hu : u.1 < 100 <;> simp [hu]
    rw [heq, sum_fin200_ite]; norm_num
  have hwne :
      (∑ u : Fin 200, synthetic200DiscoSCM.condFactualOutcomeProb u (-1) (-1) * w_lit u) ≠
        3 / 10 := by
    rw [hwsum]; norm_num
  exact ⟨hsum, hsum_ne, hnot, hne, hwsum, hwne⟩

end

end Papers.arxiv_2401_15911
