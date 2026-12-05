module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ghrist, Julian Gould, Miguel Lopez,
   "Lattice-Valued Bottleneck Duality", arXiv:2410.00315, https://arxiv.org/abs/2410.00315.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00315.SurvivalLattice
public import Papers.arxiv_2410_00315.WeightedDilworth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Applications of Lattice-Weighted Bottleneck Dilworth's Theorem

Formalization of Section 4.2 (Weakest-Link Reliability Analysis, Organizational Structure and
Competency Management, and the Organizational Competencies Example) of
*Lattice-Valued Bottleneck Duality* (`arXiv:2410.00315` by Robert Ghrist, Julian Gould, and
Miguel Lopez), developed under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.survivalFunction_inf'_apply`,
  `Papers.arxiv_2410_00315.survivalFunction_sup'_apply`,
  `Papers.arxiv_2410_00315.weakest_link_reliability_transversal_duality`,
  `Papers.arxiv_2410_00315.weakest_link_reliability_duality_of_isNFree`,
  `Papers.arxiv_2410_00315.weakest_link_reliability_nonattainment_example`:
  pointwise min/max evaluation of survival-function meets and joins, weakest-link reliability
  duality on staged assembly posets (both unconditionally over minimal necessary sets and over
  maximal antichains on $N$-free assembly posets), and a concrete two-stage $N$-free assembly
  example with crossing survival curves demonstrating non-attainment by any single assembly.
* `Papers.arxiv_2410_00315.maxChainMinWeight_set_eq`,
  `Papers.arxiv_2410_00315.minAntichainMaxWeight_set_eq`,
  `Papers.arxiv_2410_00315.minTransversalMaxWeight_set_eq`,
  `Papers.arxiv_2410_00315.organizational_competency_transversal_duality`,
  `Papers.arxiv_2410_00315.organizational_competency_duality_of_isNFree`:
  powerset-lattice `⋃`/`⋂` characterizations and organizational competency duality.
* `Papers.arxiv_2410_00315.maxChainsFinset_orgRole`,
  `Papers.arxiv_2410_00315.orgCompetency_maxChainMinWeight`,
  `Papers.arxiv_2410_00315.orgCompetency_minAntichainMaxWeight`,
  `Papers.arxiv_2410_00315.orgCompetency_minTransversalMaxWeight`,
  `Papers.arxiv_2410_00315.orgCompetency_example`,
  `Papers.arxiv_2410_00315.orgRole_exists_competency_duality_failure`:
  full verification of the 9-role software-company competency example and proof that because
  `OrgRole` is not $N$-free, other competency tables on `OrgRole` violate maximal-antichain
  duality.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 4.2.1: `survivalFunction_inf'_apply`,
  `survivalFunction_sup'_apply`, `weakest_link_reliability_transversal_duality`,
  `weakest_link_reliability_duality_of_isNFree`,
  `weakest_link_reliability_nonattainment_example`.
* Section 4.2.2: `maxChainMinWeight_set_eq`,
  `minAntichainMaxWeight_set_eq`, `minTransversalMaxWeight_set_eq`,
  `organizational_competency_transversal_duality`, `organizational_competency_duality_of_isNFree`.
* Section 4.2.2: `maxChainsFinset_orgRole`,
  `orgCompetency_maxChainMinWeight`, `orgCompetency_minAntichainMaxWeight`,
  `orgCompetency_minTransversalMaxWeight`, `orgCompetency_example`,
  `orgRole_exists_competency_duality_failure`.

## Formalization Notes

* Since `\label{thm:LVD}` requires $N$-freeness (`Order.IsNFree`) for maximal-antichain duality,
  `\label{app:weakestlink}` and `\label{app:competency}` hold unconditionally over minimal
  necessary sets (`minChainTransversalsFinset`) and over maximal antichains when the poset is
  $N$-free. In `\label{ex:competencies}`, `OrgRole` is not $N$-free (`not_isNFree_orgRole`), so
  `orgRole_exists_competency_duality_failure` exhibits a competency assignment on `OrgRole` where
  maximal-antichain duality fails, even though the specific table `orgCompetency` satisfies
  `maxChainMinWeight orgCompetency = {Competency.EM} = minAntichainMaxWeight orgCompetency`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_00315

open PaperLib PaperLib.Order Order Relation Set
open scoped NNReal Topology

/-! ### 1. Weakest-Link Reliability Analysis -/

section WeakestLink

/-- Finite meets in `SurvivalFunction` evaluate pointwise as finite minima at every time `t`. -/
theorem survivalFunction_inf'_apply {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → SurvivalFunction) (t : ℝ≥0) :
    (s.inf' hs f) t = s.inf' hs (fun x ↦ f x t) :=
  Finset.apply_inf'_eq_inf'_comp hs (fun g : SurvivalFunction ↦ g t) (fun _ _ ↦ rfl)

/-- Finite joins in `SurvivalFunction` evaluate pointwise as finite maxima at every time `t`. -/
theorem survivalFunction_sup'_apply {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → SurvivalFunction) (t : ℝ≥0) :
    (s.sup' hs f) t = s.sup' hs (fun x ↦ f x t) :=
  Finset.apply_sup'_eq_sup'_comp hs (fun g : SurvivalFunction ↦ g t) (fun _ _ ↦ rfl)

/-- Pointwise evaluation of `maxChainMinWeight` for survival-function weights. -/
theorem maxChainMinWeight_survivalFunction_apply {X : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] (c : X → SurvivalFunction) (t : ℝ≥0) :
    maxChainMinWeight c t = maxChainMinWeight (fun x ↦ c x t) := by
  rw [maxChainMinWeight_def, maxChainMinWeight_def, survivalFunction_sup'_apply]
  refine Finset.sup'_congr (maxChainsFinset_nonempty X).attach rfl fun κ _ ↦ ?_
  exact survivalFunction_inf'_apply (nonempty_of_mem_maxChainsFinset κ.2) c t

/-- Pointwise evaluation of `minAntichainMaxWeight` for survival-function weights. -/
theorem minAntichainMaxWeight_survivalFunction_apply {X : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] (c : X → SurvivalFunction) (t : ℝ≥0) :
    minAntichainMaxWeight c t = minAntichainMaxWeight (fun x ↦ c x t) := by
  rw [minAntichainMaxWeight_def, minAntichainMaxWeight_def, survivalFunction_inf'_apply]
  refine Finset.inf'_congr (maxAntichainsFinset_nonempty X).attach rfl fun A _ ↦ ?_
  exact survivalFunction_sup'_apply (nonempty_of_mem_maxAntichainsFinset A.2) c t

/-- Pointwise evaluation of `minTransversalMaxWeight` for survival-function weights. -/
theorem minTransversalMaxWeight_survivalFunction_apply {X : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] (c : X → SurvivalFunction) (t : ℝ≥0) :
    minTransversalMaxWeight c t = minTransversalMaxWeight (fun x ↦ c x t) := by
  rw [minTransversalMaxWeight_def, minTransversalMaxWeight_def, survivalFunction_inf'_apply]
  refine Finset.inf'_congr (minChainTransversalsFinset_nonempty X).attach rfl fun B _ ↦ ?_
  exact survivalFunction_sup'_apply (nonempty_of_mem_minChainTransversalsFinset B.2) c t

/-- **Weakest-Link Reliability Duality (Unconditional Necessary-Set Form)**: on any nonempty finite
staged assembly poset `(AssemblyItem S, assemblyPartialOrder avail)` with survival-function weights
`c`, the best weakest-link assembly reliability equals the worst strongest-link reliability over
minimal necessary sets (`minChainTransversalsFinset`), and both evaluate pointwise at every time
`t : ℝ≥0`. -/
theorem weakest_link_reliability_transversal_duality {N : ℕ} {S : Fin N → Type*}
    (avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop)
    [Finite (AssemblyItem S)] [Nonempty (AssemblyItem S)]
    (c : AssemblyItem S → SurvivalFunction) :
    let _ := assemblyPartialOrder avail
    maxChainMinWeight c = minTransversalMaxWeight c ∧
      ∀ t : ℝ≥0,
        maxChainMinWeight c t = maxChainMinWeight (fun x ↦ c x t) ∧
        minTransversalMaxWeight c t = minTransversalMaxWeight (fun x ↦ c x t) := by
  let _ := assemblyPartialOrder avail
  exact ⟨weighted_dilworth_transversal_duality c, fun t ↦
    ⟨maxChainMinWeight_survivalFunction_apply c t,
      minTransversalMaxWeight_survivalFunction_apply c t⟩⟩

/-- **Weakest-Link Reliability Duality ($N$-Free Maximal-Antichain Form)**: on any nonempty finite
$N$-free staged assembly poset `(AssemblyItem S, assemblyPartialOrder avail)` with survival-function
weights `c`, the best weakest-link assembly reliability equals the worst strongest-link reliability
over maximal antichains, and both evaluate pointwise at every time `t : ℝ≥0`. -/
theorem weakest_link_reliability_duality_of_isNFree {N : ℕ} {S : Fin N → Type*}
    (avail : ∀ (m n : Fin N), m.1 + 1 = n.1 → S m → S n → Prop)
    [Finite (AssemblyItem S)] [Nonempty (AssemblyItem S)]
    (hN : @IsNFree (AssemblyItem S) (assemblyPartialOrder avail))
    (c : AssemblyItem S → SurvivalFunction) :
    let _ := assemblyPartialOrder avail
    maxChainMinWeight c = minAntichainMaxWeight c ∧
      ∀ t : ℝ≥0,
        maxChainMinWeight c t = maxChainMinWeight (fun x ↦ c x t) ∧
        minAntichainMaxWeight c t = minAntichainMaxWeight (fun x ↦ c x t) := by
  let _ := assemblyPartialOrder avail
  exact ⟨lattice_weighted_dilworth_of_isNFree hN c, fun t ↦
    ⟨maxChainMinWeight_survivalFunction_apply c t,
      minAntichainMaxWeight_survivalFunction_apply c t⟩⟩

/-- Binary stage options `{fast, slow}` used for the concrete two-stage reliability non-attainment
example (avoiding `Bool`'s built-in order on `Sigma`). -/
inductive StageOption : Type
  | fast
  | slow
  deriving DecidableEq, Repr

namespace StageOption

instance instFintype : Fintype StageOption where
  elems := {.fast, .slow}
  complete x := by cases x <;> decide

instance instNonempty : Nonempty StageOption := ⟨.fast⟩

end StageOption

/-- Concrete quadratic survival function `t ↦ 1 / (1 + 2t²)`, incomparable to `1 / (1 + t)`. -/
noncomputable def quadSurvival : SurvivalFunction where
  toFun t :=
    ⟨1 / (1 + 2 * (t : ℝ) ^ 2), by
      constructor
      · positivity
      · exact div_le_one_of_le₀ (by linarith [sq_nonneg (t : ℝ)]) (by positivity)⟩
  antitone s t hst := by
    change 1 / (1 + 2 * (t : ℝ) ^ 2) ≤ 1 / (1 + 2 * (s : ℝ) ^ 2)
    have hsq : (s : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
      pow_le_pow_left₀ s.coe_nonneg (NNReal.coe_le_coe.mpr hst) 2
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  left_continuous t := by
    have hcont : Continuous (fun s : ℝ≥0 ↦ 1 / (1 + 2 * (s : ℝ) ^ 2)) :=
      continuous_const.div
        (continuous_const.add (continuous_const.mul (NNReal.continuous_coe.pow 2)))
        (fun s ↦ ne_of_gt (by positivity))
    exact hcont.continuousAt.continuousWithinAt
  map_zero := by ext; simp
  tendsto_atTop := by
    have h1 : Filter.Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) Filter.atTop Filter.atTop :=
      NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
    have h2 : Filter.Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
    have h3 : Filter.Tendsto (fun t : ℝ≥0 ↦ 2 * (t : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h2
    have h4 : Filter.Tendsto (fun t : ℝ≥0 ↦ 1 + 2 * (t : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 h3
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h4

private lemma quadSurvival_incomparable_rational :
    let f₁ := rationalSurvival (one_pos : (0 : ℝ≥0) < 1)
    let f₂ := quadSurvival
    ¬ f₁ ≤ f₂ ∧ ¬ f₂ ≤ f₁ := by
  intro f₁ f₂
  constructor
  · intro hle
    have h2 : (f₁ 2 : ℝ) ≤ (f₂ 2 : ℝ) := hle 2
    have hv1 : (f₁ 2 : ℝ) = 1 / 3 := by
      simp only [f₁, coe_rationalSurvival_apply, NNReal.coe_one, NNReal.coe_ofNat]; norm_num
    have hv2 : (f₂ 2 : ℝ) = 1 / 9 := by
      change 1 / (1 + 2 * ((2 : ℝ≥0) : ℝ) ^ 2) = 1 / 9
      simp only [NNReal.coe_ofNat]; norm_num
    linarith
  · intro hle
    let t0 : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    have ht : (f₂ t0 : ℝ) ≤ (f₁ t0 : ℝ) := hle t0
    have hv1 : (f₁ t0 : ℝ) = 4 / 5 := by
      simp only [f₁, coe_rationalSurvival_apply, NNReal.coe_one]
      change 1 / (1 + 1 * (1 / 4 : ℝ)) = 4 / 5; norm_num
    have hv2 : (f₂ t0 : ℝ) = 8 / 9 := by
      change 1 / (1 + 2 * (1 / 4 : ℝ) ^ 2) = 8 / 9; norm_num
    linarith

section NonattainmentWitness

local instance instNonemptyTwoStageAssemblyItem :
    Nonempty (AssemblyItem (fun _ : Fin 2 ↦ StageOption)) := ⟨⟨0, .fast⟩⟩

/-- **Concrete Staged-Assembly Non-Vacuity & Non-Attainment Witness**: on the complete 2-stage
assembly poset `AssemblyItem (fun _ : Fin 2 ↦ StageOption)` (which is $N$-free) weighted by two
crossing continuous survival functions `f₁(t) = 1/(1+t)` and `f₂(t) = 1/(1+2t²)`, duality holds
with common value `f₁ ⊔ f₂`, yet no single maximal assembly chain achieves `f₁ ⊔ f₂`. -/
theorem weakest_link_reliability_nonattainment_example :
    let avail : ∀ (m n : Fin 2), m.1 + 1 = n.1 → StageOption → StageOption → Prop :=
      fun _ _ _ _ _ ↦ True
    let _ := assemblyPartialOrder avail
    let f₁ := rationalSurvival (one_pos : (0 : ℝ≥0) < 1)
    let f₂ := quadSurvival
    let c : AssemblyItem (fun _ : Fin 2 ↦ StageOption) → SurvivalFunction :=
      fun x ↦ match x.2 with | .fast => f₁ | .slow => f₂
    IsNFree (AssemblyItem (fun _ : Fin 2 ↦ StageOption)) ∧
      ¬ f₁ ≤ f₂ ∧ ¬ f₂ ≤ f₁ ∧
      maxChainMinWeight c = f₁ ⊔ f₂ ∧
      minAntichainMaxWeight c = f₁ ⊔ f₂ ∧
      ∀ (κ : Finset (AssemblyItem (fun _ : Fin 2 ↦ StageOption)))
        (hκ : κ ∈ maxChainsFinset (AssemblyItem (fun _ : Fin 2 ↦ StageOption))),
        κ.inf' (nonempty_of_mem_maxChainsFinset hκ) c < f₁ ⊔ f₂ := by
  intro avail _ f₁ f₂ c
  have hle_iff : ∀ x y : AssemblyItem (fun _ : Fin 2 ↦ StageOption),
      x ≤ y ↔ x = y ∨ (x.1 = 0 ∧ y.1 = 1) := by
    intro x y
    rw [assemblyPartialOrder_le_iff]
    constructor
    · intro hxy
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxy with rfl | ht
      · exact Or.inl rfl
      · have hlt := stage_lt_of_transGen ht
        exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro (rfl | ⟨hx0, hy1⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ((assemblyStepRel_iff).mpr ⟨by simp [hx0, hy1], trivial⟩)
  have hN : IsNFree (AssemblyItem (fun _ : Fin 2 ↦ StageOption)) := by
    refine ⟨fun e ↦ ?_⟩
    have h02 : e (NPoset.of 0) < e (NPoset.of 2) :=
      lt_of_le_of_ne (e.map_rel_iff.mpr NPoset.of_zero_le_two) (e.injective.ne (by decide))
    have h13 : e (NPoset.of 1) < e (NPoset.of 3) :=
      lt_of_le_of_ne (e.map_rel_iff.mpr NPoset.of_one_le_three) (e.injective.ne (by decide))
    have h0 : (e (NPoset.of 0)).1 = 0 :=
      ((hle_iff _ _).mp h02.le).resolve_left h02.ne |>.1
    have h3 : (e (NPoset.of 3)).1 = 1 :=
      ((hle_iff _ _).mp h13.le).resolve_left h13.ne |>.2
    exact NPoset.not_of_zero_le_three (e.map_rel_iff.mp ((hle_iff _ _).mpr (Or.inr ⟨h0, h3⟩)))
  have ⟨hn12, hn21⟩ := quadSurvival_incomparable_rational
  let κF : Finset (AssemblyItem (fun _ : Fin 2 ↦ StageOption)) := {⟨0, .fast⟩, ⟨1, .fast⟩}
  let κT : Finset (AssemblyItem (fun _ : Fin 2 ↦ StageOption)) := {⟨0, .slow⟩, ⟨1, .slow⟩}
  have hκF : κF ∈ maxChainsFinset (AssemblyItem (fun _ : Fin 2 ↦ StageOption)) := by
    rw [mem_maxChainsFinset_iff]
    refine ⟨?_, fun t ht hsub ↦ hsub.antisymm fun z hzt ↦ ?_⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      exact IsChain.pair ((hle_iff _ _).mpr (Or.inr ⟨rfl, rfl⟩))
    · rcases z with ⟨i, b⟩; fin_cases i
      · cases b
        · simp [κF]
        · exfalso
          have h0mem : (⟨0, .fast⟩ : AssemblyItem (fun _ : Fin 2 ↦ StageOption)) ∈ t :=
            hsub (by simp [κF])
          rcases ht hzt h0mem (by decide) with h | h <;> rw [hle_iff] at h <;> simp at h
      · cases b
        · simp [κF]
        · exfalso
          have h1mem : (⟨1, .fast⟩ : AssemblyItem (fun _ : Fin 2 ↦ StageOption)) ∈ t :=
            hsub (by simp [κF])
          rcases ht hzt h1mem (by decide) with h | h <;> rw [hle_iff] at h <;> simp at h
  have hκT : κT ∈ maxChainsFinset (AssemblyItem (fun _ : Fin 2 ↦ StageOption)) := by
    rw [mem_maxChainsFinset_iff]
    refine ⟨?_, fun t ht hsub ↦ hsub.antisymm fun z hzt ↦ ?_⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      exact IsChain.pair ((hle_iff _ _).mpr (Or.inr ⟨rfl, rfl⟩))
    · rcases z with ⟨i, b⟩; fin_cases i
      · cases b
        · exfalso
          have h0mem : (⟨0, .slow⟩ : AssemblyItem (fun _ : Fin 2 ↦ StageOption)) ∈ t :=
            hsub (by simp [κT])
          rcases ht hzt h0mem (by decide) with h | h <;> rw [hle_iff] at h <;> simp at h
        · simp [κT]
      · cases b
        · exfalso
          have h1mem : (⟨1, .slow⟩ : AssemblyItem (fun _ : Fin 2 ↦ StageOption)) ∈ t :=
            hsub (by simp [κT])
          rcases ht hzt h1mem (by decide) with h | h <;> rw [hle_iff] at h <;> simp at h
        · simp [κT]
  have hle_sup (x : AssemblyItem (fun _ : Fin 2 ↦ StageOption)) : c x ≤ f₁ ⊔ f₂ := by
    dsimp [c]; cases x.2
    · exact le_sup_left
    · exact le_sup_right
  have hmax : maxChainMinWeight c = f₁ ⊔ f₂ := by
    refine le_antisymm (maxChainMinWeight_le_iff.mpr fun κ hκ ↦ ?_) (sup_le ?_ ?_)
    · obtain ⟨x, hx⟩ := nonempty_of_mem_maxChainsFinset hκ
      exact (Finset.inf'_le c hx).trans (hle_sup x)
    · refine le_trans ((Finset.le_inf'_iff _ _).mpr fun x hx ↦ ?_) (le_maxChainMinWeight c hκF)
      simp only [κF, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rfl
    · refine le_trans ((Finset.le_inf'_iff _ _).mpr fun x hx ↦ ?_) (le_maxChainMinWeight c hκT)
      simp only [κT, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rfl
  have hmin : minAntichainMaxWeight c = f₁ ⊔ f₂ :=
    (lattice_weighted_dilworth_of_isNFree hN c).symm.trans hmax
  refine ⟨hN, hn12, hn21, hmax, hmin, fun κ hκ ↦ lt_of_le_of_ne ?_ ?_⟩
  · exact (le_maxChainMinWeight c hκ).trans_eq hmax
  · intro heq
    obtain ⟨x, hx⟩ := nonempty_of_mem_maxChainsFinset hκ
    have hle : f₁ ⊔ f₂ ≤ c x := heq ▸ Finset.inf'_le c hx
    dsimp [c] at hle
    cases hx2 : x.2
    · rw [hx2] at hle; exact hn21 (le_sup_right.trans hle)
    · rw [hx2] at hle; exact hn12 (le_sup_left.trans hle)

end NonattainmentWitness

end WeakestLink

/-! ### 2. Organizational Structure and Competency Management -/

section CompetencyManagement

/-- Set-theoretic union-of-intersections formula for `maxChainMinWeight` in a powerset lattice
`Set Y`. -/
theorem maxChainMinWeight_set_eq {X Y : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    (c : X → Set Y) :
    maxChainMinWeight c = ⋃ κ ∈ maxChainsFinset X, ⋂ x ∈ κ, c x := by
  ext y
  constructor
  · intro hy
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall] at hnot
    have hle : maxChainMinWeight c ≤ {z : Y | z ≠ y} := maxChainMinWeight_le_iff.mpr fun κ hκ ↦ by
      obtain ⟨x, hxκ, hxy⟩ := hnot κ hκ
      exact (Finset.inf'_le c hxκ).trans fun z hz hzy ↦ hxy (hzy ▸ hz)
    exact hle hy rfl
  · simp only [Set.mem_iUnion, Set.mem_iInter]
    rintro ⟨κ, hκ, hyκ⟩
    have hle : {y} ≤ κ.inf' (nonempty_of_mem_maxChainsFinset hκ) c :=
      (Finset.le_inf'_iff _ _).mpr fun x hx _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hyκ x hx
    exact (hle.trans (le_maxChainMinWeight c hκ)) rfl

/-- Set-theoretic intersection-of-unions formula for `minAntichainMaxWeight` in a powerset lattice
`Set Y`. -/
theorem minAntichainMaxWeight_set_eq {X Y : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    (c : X → Set Y) :
    minAntichainMaxWeight c = ⋂ A ∈ maxAntichainsFinset X, ⋃ x ∈ A, c x := by
  ext y
  constructor
  · intro hy
    simp only [Set.mem_iInter, Set.mem_iUnion]
    intro A hA
    have hyA := minAntichainMaxWeight_le c hA hy
    by_contra hnot
    push Not at hnot
    have hle : A.sup' (nonempty_of_mem_maxAntichainsFinset hA) c ≤ {z : Y | z ≠ y} :=
      (Finset.sup'_le_iff _ _).mpr fun x hx _ hz hzy ↦ hnot x hx (hzy ▸ hz)
    exact hle hyA rfl
  · simp only [Set.mem_iInter, Set.mem_iUnion]
    intro hall
    have hle : {y} ≤ minAntichainMaxWeight c := le_minAntichainMaxWeight_iff.mpr fun A hA _ hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      obtain ⟨x, hxA, hyx⟩ := hall A hA
      exact Finset.le_sup' c hxA hyx
    exact hle rfl

/-- Set-theoretic intersection-of-unions formula for `minTransversalMaxWeight` in a powerset
lattice `Set Y`. -/
theorem minTransversalMaxWeight_set_eq {X Y : Type*} [PartialOrder X] [Finite X] [Nonempty X]
    (c : X → Set Y) :
    minTransversalMaxWeight c = ⋂ B ∈ minChainTransversalsFinset X, ⋃ x ∈ B, c x := by
  ext y
  constructor
  · intro hy
    simp only [Set.mem_iInter, Set.mem_iUnion]
    intro B hB
    have hyB := minTransversalMaxWeight_le c hB hy
    by_contra hnot
    push Not at hnot
    have hle : B.sup' (nonempty_of_mem_minChainTransversalsFinset hB) c ≤ {z : Y | z ≠ y} :=
      (Finset.sup'_le_iff _ _).mpr fun x hx _ hz hzy ↦ hnot x hx (hzy ▸ hz)
    exact hle hyB rfl
  · simp only [Set.mem_iInter, Set.mem_iUnion]
    intro hall
    have hle : {y} ≤ minTransversalMaxWeight c :=
      le_minTransversalMaxWeight_iff.mpr fun B hB _ hz ↦ by
        rcases Set.mem_singleton_iff.mp hz with rfl
        obtain ⟨x, hxB, hyx⟩ := hall B hB
        exact Finset.le_sup' c hxB hyx
    exact hle rfl

/-- **Organizational Competency Duality (Unconditional Transversal Form)**: for any nonempty finite
organizational poset `X` and competency assignment `c : X → Set Y`, the union of persistent
hierarchical chain competencies equals the intersection of combined competencies across all minimal
maximal-chain transversals. -/
theorem organizational_competency_transversal_duality {X Y : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] (c : X → Set Y) :
    maxChainMinWeight c = minTransversalMaxWeight c ∧
      (⋃ κ ∈ maxChainsFinset X, ⋂ x ∈ κ, c x) =
        ⋂ B ∈ minChainTransversalsFinset X, ⋃ x ∈ B, c x := by
  have h := weighted_dilworth_transversal_duality c
  exact ⟨h, (maxChainMinWeight_set_eq c).symm.trans (h.trans (minTransversalMaxWeight_set_eq c))⟩

/-- **Organizational Competency Duality ($N$-Free Maximal-Antichain Form)**: for any nonempty
finite $N$-free organizational poset `X` and competency assignment `c : X → Set Y`, the union of
persistent hierarchical chain competencies equals the intersection of combined competencies across
all maximal independent cross-functional teams (maximal antichains). -/
theorem organizational_competency_duality_of_isNFree {X Y : Type*} [PartialOrder X] [Finite X]
    [Nonempty X] (hX : IsNFree X) (c : X → Set Y) :
    maxChainMinWeight c = minAntichainMaxWeight c ∧
      (⋃ κ ∈ maxChainsFinset X, ⋂ x ∈ κ, c x) =
        ⋂ A ∈ maxAntichainsFinset X, ⋃ x ∈ A, c x := by
  have h := lattice_weighted_dilworth_of_isNFree hX c
  exact ⟨h, (maxChainMinWeight_set_eq c).symm.trans (h.trans (minAntichainMaxWeight_set_eq c))⟩

/-! ### 3. Concrete Software-Company Organizational Competencies Example -/

/-- Exact enumeration of `maxChainsFinset OrgRole`: there are precisely the five maximal chains
`orgChain₁` through `orgChain₅`. -/
theorem maxChainsFinset_orgRole :
    maxChainsFinset OrgRole = {orgChain₁, orgChain₂, orgChain₃, orgChain₄, orgChain₅} ∧
      (maxChainsFinset OrgRole).card = 5 := by
  have heq : maxChainsFinset OrgRole = {orgChain₁, orgChain₂, orgChain₃, orgChain₄, orgChain₅} := by
    ext κ
    rw [mem_maxChainsFinset_iff, isMaxChain_orgRole_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.coe_inj]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnd := orgChains_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rw [Finset.card_insert_of_notMem (by simp [hnd.1]),
    Finset.card_insert_of_notMem (by simp [hnd.2.1]),
    Finset.card_insert_of_notMem (by simp [hnd.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hnd.2.2.2.1]),
    Finset.card_singleton]

/-- `maxChainMinWeight orgCompetency = {Competency.EM}`. -/
theorem orgCompetency_maxChainMinWeight :
    maxChainMinWeight orgCompetency = {Competency.EM} := by
  rw [maxChainMinWeight_set_eq]
  ext c
  rw [← iUnion_maxChain_orgCompetency]
  simp only [Set.mem_iUnion, Set.mem_iInter, mem_maxChainsFinset_iff, exists_prop]
  constructor
  · rintro ⟨κ, hκ, hc⟩
    exact ⟨(κ : Set OrgRole), hκ, fun x hx ↦ hc x (Finset.mem_coe.mp hx)⟩
  · rintro ⟨κ, hκ, hc⟩
    refine ⟨(Set.toFinite κ).toFinset, by simpa using hκ, fun x hx ↦ hc x ?_⟩
    exact (Set.Finite.mem_toFinset _).mp hx

/-- `minAntichainMaxWeight orgCompetency = {Competency.EM}`. -/
theorem orgCompetency_minAntichainMaxWeight :
    minAntichainMaxWeight orgCompetency = {Competency.EM} := by
  rw [minAntichainMaxWeight_set_eq]
  ext c
  rw [← iInter_maxAntichain_finset_orgCompetency]
  simp only [Set.mem_iInter, Set.mem_iUnion, mem_maxAntichainsFinset_iff]

/-- `minTransversalMaxWeight orgCompetency = {Competency.EM}`. -/
theorem orgCompetency_minTransversalMaxWeight :
    minTransversalMaxWeight orgCompetency = {Competency.EM} := by
  rw [← weighted_dilworth_transversal_duality orgCompetency, orgCompetency_maxChainMinWeight]

/-- **Complete Verification of the Software-Company Organizational Competencies Example**:
`OrgRole` has 5 maximal chains with intersections `∅, ∅, ∅, {EM}, ∅`, both `maxChainMinWeight` and
`minAntichainMaxWeight` (as well as `minTransversalMaxWeight`) equal `{Competency.EM}`, and `EM` is
the unique competency appearing in every maximal antichain. -/
theorem orgCompetency_example :
    (maxChainsFinset OrgRole).card = 5 ∧
      (⋂ x ∈ (orgChain₁ : Set OrgRole), orgCompetency x) = ∅ ∧
      (⋂ x ∈ (orgChain₂ : Set OrgRole), orgCompetency x) = ∅ ∧
      (⋂ x ∈ (orgChain₃ : Set OrgRole), orgCompetency x) = ∅ ∧
      (⋂ x ∈ (orgChain₄ : Set OrgRole), orgCompetency x) = {Competency.EM} ∧
      (⋂ x ∈ (orgChain₅ : Set OrgRole), orgCompetency x) = ∅ ∧
      maxChainMinWeight orgCompetency = {Competency.EM} ∧
      minAntichainMaxWeight orgCompetency = {Competency.EM} ∧
      minTransversalMaxWeight orgCompetency = {Competency.EM} ∧
      ∀ y : Competency,
        (∀ A ∈ maxAntichainsFinset OrgRole, y ∈ ⋃ x ∈ A, orgCompetency x) ↔ y = Competency.EM := by
  refine ⟨maxChainsFinset_orgRole.2, iInter_orgChain₁, iInter_orgChain₂, iInter_orgChain₃,
    iInter_orgChain₄, iInter_orgChain₅, orgCompetency_maxChainMinWeight,
    orgCompetency_minAntichainMaxWeight, orgCompetency_minTransversalMaxWeight, fun y ↦ ?_⟩
  have hmem : y ∈ minAntichainMaxWeight orgCompetency ↔ y = Competency.EM := by
    rw [orgCompetency_minAntichainMaxWeight, Set.mem_singleton_iff]
  rw [minAntichainMaxWeight_set_eq, Set.mem_iInter] at hmem
  simpa only [Set.mem_iInter] using hmem

/-- **Non-Universality on `OrgRole`**: because `OrgRole` is not $N$-free (`not_isNFree_orgRole`),
there exists a competency assignment `c : OrgRole → Set Competency` for which
`maxChainMinWeight c ≠ minAntichainMaxWeight c`. -/
theorem orgRole_exists_competency_duality_failure :
    ∃ c : OrgRole → Set Competency, maxChainMinWeight c ≠ minAntichainMaxWeight c := by
  have hnot : ¬ ∀ cb : OrgRole → Bool, maxChainMinWeight cb = minAntichainMaxWeight cb :=
    fun hall ↦ not_isNFree_orgRole (lattice_weighted_dilworth_bool_iff_isNFree.mpr hall)
  push Not at hnot
  obtain ⟨cb, hcb⟩ := hnot
  let φ : Bool → Set Competency := fun b ↦ if b then {Competency.EM} else ∅
  have hφ_sup : ∀ a b : Bool, φ (a ⊔ b) = φ a ⊔ φ b := by
    intro a b; cases a <;> cases b <;> simp [φ]
  have hφ_inf : ∀ a b : Bool, φ (a ⊓ b) = φ a ⊓ φ b := by
    intro a b; cases a <;> cases b <;> simp [φ]
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exfalso; exact Set.singleton_ne_empty Competency.EM hab.symm
    · exfalso; exact Set.singleton_ne_empty Competency.EM hab
    · rfl
  refine ⟨φ ∘ cb, fun heq ↦ hcb (hφ_inj ?_)⟩
  have hlhs : φ (maxChainMinWeight cb) = maxChainMinWeight (φ ∘ cb) := by
    rw [maxChainMinWeight_def, maxChainMinWeight_def,
      Finset.apply_sup'_eq_sup'_comp (maxChainsFinset_nonempty OrgRole).attach φ hφ_sup]
    refine Finset.sup'_congr (maxChainsFinset_nonempty OrgRole).attach rfl fun κ _ ↦ ?_
    exact Finset.apply_inf'_eq_inf'_comp (nonempty_of_mem_maxChainsFinset κ.2) φ hφ_inf
  have hrhs : φ (minAntichainMaxWeight cb) = minAntichainMaxWeight (φ ∘ cb) := by
    rw [minAntichainMaxWeight_def, minAntichainMaxWeight_def,
      Finset.apply_inf'_eq_inf'_comp (maxAntichainsFinset_nonempty OrgRole).attach φ hφ_inf]
    refine Finset.inf'_congr (maxAntichainsFinset_nonempty OrgRole).attach rfl fun A _ ↦ ?_
    exact Finset.apply_sup'_eq_sup'_comp (nonempty_of_mem_maxAntichainsFinset A.2) φ hφ_sup
  rw [hlhs, hrhs]
  exact heq

end CompetencyManagement

end Papers.arxiv_2410_00315
end
