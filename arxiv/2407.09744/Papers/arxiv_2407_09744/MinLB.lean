module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "On Lower
   Bounding Minimal Model Count", arXiv:2407.09744, https://arxiv.org/abs/2407.09744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09744.ASP
public import Papers.arxiv_2407_09744.Decomposition
public import Papers.arxiv_2407_09744.HashCount
public import Papers.arxiv_2407_09744.MinimalGenerator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hybrid Algorithm `MinLB`, Main Theorem, Evaluation Metrics, and Witnesses

This module formalizes Algorithm 3 (`MinLB`), **Theorem 1** (`thm:main_theorem`), the
experimental evaluation metrics (`TQP` and `relativeQuality`), and concrete non-degenerate
joint-hypothesis witnesses for every major theorem in Kabir and Meel, *On Lower Bounding Minimal
Model Count* (`arXiv:2407.09744`), Sections 3.3–4 (`main.tex:504-710`) and Appendix B
(`main.tex:832-839`).

## Main definitions

* `Papers.arxiv_2407_09744.minLB`, `Papers.arxiv_2407_09744.minLBWith`: Algorithm 3
  (`MinLB(F, δ)`, `main.tex:505-517`), returning `0` on unsatisfiable formulas, invoking
  `Proj-Enum` when `|Cut(F)| ≤ 50`, and invoking `HashCount` otherwise.
* `Papers.arxiv_2407_09744.tqpScore`: the Time Quality Penalty (`TQP`) score
  (`main.tex:551-561`).
* `Papers.arxiv_2407_09744.relativeQuality`: the relative quality metric `r_{AB}`
  (`eq:relative_quality`, `main.tex:675-680`).

## Main results

* `Papers.arxiv_2407_09744.minLB_lower_bound_prob`,
  `Papers.arxiv_2407_09744.minLBWith_lower_bound_prob`: **Theorem 1** (`thm:main_theorem`,
  `main.tex:522-525`, proof `main.tex:832-839`),
  `Pr[MinLB(F, δ) ≤ |MinModels(F)|] ≥ 1 - δ`.
* `Papers.arxiv_2407_09744.tqpScore_mono_time`,
  `Papers.arxiv_2407_09744.tqpScore_anti_bound`,
  `Papers.arxiv_2407_09744.relativeQuality_gt_one_iff`: monotonicity and comparison properties
  of the evaluation metrics (`main.tex:561`, `680`).
* `Papers.arxiv_2407_09744.witness_projEnum_branch`,
  `Papers.arxiv_2407_09744.witness_hashCount_branch`,
  `Papers.arxiv_2407_09744.witness_minimalGenerator_and_asp`: concrete non-degenerate
  intended-domain witnesses covering both branches of `MinLB`, disjoint-component decomposition,
  independent support, minimal generators, and disjunctive ASP programs.
-/

public section

namespace Papers.arxiv_2407_09744

open Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-! ### Algorithm 3: `MinLB` (`alg:hybrid_algorithm`, `main.tex:505-517`) and Theorem 1 -/

/-- Algorithm 3 (`MinLB`, `main.tex:505-517`): hybrid probabilistic minimal-model lower-bound
estimator selecting `0` on unsatisfiable formulas, `Proj-Enum` when `|cut| ≤ 50`, and
`HashCount` when `|cut| > 50`. -/
noncomputable def minLB (F : CNF V) (cut support : Finset V) (δ : ℝ)
    (projThreshold : Option ℕ := none) (hashBudget : Option ℕ := none) : PMF ℝ :=
  if ¬ (minModels F).Nonempty then
    PMF.pure 0
  else if cut.card ≤ 50 then
    PMF.pure ((projEnum F cut projThreshold : ℕ) : ℝ)
  else
    hashCountDist F support δ hashBudget

/-- Algorithm 3 (`MinLB(F, δ)`) parameterized by cut-computation and independent-support
subroutines `Cut(F)` and `IndependentSupport(F)` (`main.tex:511-514`). -/
noncomputable def minLBWith (computeCut computeSupport : CNF V → Finset V)
    (F : CNF V) (δ : ℝ) (projThreshold : Option ℕ := none)
    (hashBudget : Option ℕ := none) : PMF ℝ :=
  minLB F (computeCut F) (computeSupport F) δ projThreshold hashBudget

/-- Deterministic probability-`1` lower-bound guarantee on the unsatisfiable and `Proj-Enum`
branches of `MinLB`. -/
theorem minLB_prob_eq_one_of_unsat_or_small_cut (F : CNF V) (cut support : Finset V) (δ : ℝ)
    (projThreshold : Option ℕ := none) (hashBudget : Option ℕ := none)
    (h : ¬ (minModels F).Nonempty ∨ cut.card ≤ 50) :
    ((minLB F cut support δ projThreshold hashBudget).toOuterMeasure
      {c : ℝ | c ≤ ((minModels F).card : ℝ)}).toReal = 1 := by
  unfold minLB
  by_cases hnon : (minModels F).Nonempty
  · have hcut : cut.card ≤ 50 := h.resolve_left (not_not.mpr hnon)
    simp only [hnon, not_true_eq_false, hcut, ↓reduceIte]
    have hmem : ((projEnum F cut projThreshold : ℕ) : ℝ) ∈
        {c : ℝ | c ≤ ((minModels F).card : ℝ)} :=
      Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr (projEnum_le_card_minModels F cut projThreshold))
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hmem]
  · simp only [hnon, not_false_eq_true, ↓reduceIte]
    have hmem : (0 : ℝ) ∈ {c : ℝ | c ≤ ((minModels F).card : ℝ)} :=
      Set.mem_ofPred_eq.mpr (by positivity)
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hmem]

/-- **Theorem 1** (`thm:main_theorem`, `main.tex:522-525`, proof `main.tex:832-839`):
for every CNF formula `F`, cut `cut`, support `support`, confidence `δ > 0`, optional
`Proj-Enum` threshold, and optional `HashCount` timeout budget,
`Pr[MinLB(F, δ) ≤ |MinModels(F)|] ≥ 1 - δ`. -/
theorem minLB_lower_bound_prob (F : CNF V) (cut support : Finset V) {δ : ℝ} (hδ : 0 < δ)
    (projThreshold : Option ℕ := none) (hashBudget : Option ℕ := none) :
    1 - δ ≤ ((minLB F cut support δ projThreshold hashBudget).toOuterMeasure
      {c : ℝ | c ≤ ((minModels F).card : ℝ)}).toReal := by
  by_cases hbranch : ¬ (minModels F).Nonempty ∨ cut.card ≤ 50
  · rw [minLB_prob_eq_one_of_unsat_or_small_cut F cut support δ projThreshold hashBudget hbranch]
    linarith
  · push Not at hbranch
    obtain ⟨hnon, hcut⟩ := hbranch
    have hSat : F.Satisfiable := minModels_nonempty_iff_satisfiable.mp hnon
    have hnotUnsat : ¬ ¬ (minModels F).Nonempty := not_not.mpr hnon
    have hnotCut : ¬ cut.card ≤ 50 := not_le.mpr hcut
    unfold minLB
    simp only [hnotUnsat, hnotCut, ↓reduceIte]
    exact hashCount_lower_bound_prob F support hSat hδ hashBudget

/-- **Theorem 1** (`thm:main_theorem`) for `minLBWith computeCut computeSupport`. -/
theorem minLBWith_lower_bound_prob (computeCut computeSupport : CNF V → Finset V)
    (F : CNF V) {δ : ℝ} (hδ : 0 < δ)
    (projThreshold : Option ℕ := none) (hashBudget : Option ℕ := none) :
    1 - δ ≤ ((minLBWith computeCut computeSupport F δ projThreshold hashBudget).toOuterMeasure
      {c : ℝ | c ≤ ((minModels F).card : ℝ)}).toReal :=
  minLB_lower_bound_prob F (computeCut F) (computeSupport F) hδ projThreshold hashBudget

/-! ### Section 4 Evaluation Metrics (`TQP` and Relative Quality, `main.tex:551-561`, `675-680`) -/

/-- The Time Quality Penalty (`TQP`) evaluation metric (`main.tex:553-558`): `2 * T` when no
lower bound is returned (`C = none`), and `t + T * (1 + log(Cmin + 1)) / (1 + log(c + 1))`
when lower bound `c` is returned (`C = some c`). -/
noncomputable def tqpScore (T t Cmin : ℝ) (C : Option ℝ) : ℝ :=
  match C with
  | none => 2 * T
  | some c => t + T * (1 + Real.log (Cmin + 1)) / (1 + Real.log (c + 1))

/-- Lower runtime yields a better (lower or equal) `TQP` score (`main.tex:561`). -/
theorem tqpScore_mono_time {T t₁ t₂ Cmin c : ℝ} (ht : t₁ ≤ t₂) :
    tqpScore T t₁ Cmin (some c) ≤ tqpScore T t₂ Cmin (some c) := by
  unfold tqpScore
  linarith

/-- Higher lower bound yields a better (lower or equal) `TQP` score (`main.tex:561`). -/
theorem tqpScore_anti_bound {T t Cmin c₁ c₂ : ℝ} (hT : 0 ≤ T) (hCmin : 0 ≤ Cmin)
    (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) :
    tqpScore T t Cmin (some c₂) ≤ tqpScore T t Cmin (some c₁) := by
  unfold tqpScore
  have hlogCmin : 0 ≤ Real.log (Cmin + 1) := Real.log_nonneg (by linarith)
  have hlog1 : 0 ≤ Real.log (c₁ + 1) := Real.log_nonneg (by linarith)
  have hden1 : 0 < 1 + Real.log (c₁ + 1) := by linarith
  have hlogLe : Real.log (c₁ + 1) ≤ Real.log (c₂ + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hdenLe : 1 + Real.log (c₁ + 1) ≤ 1 + Real.log (c₂ + 1) := by linarith
  have hnumNonneg : 0 ≤ T * (1 + Real.log (Cmin + 1)) := by positivity
  have hdiv : T * (1 + Real.log (Cmin + 1)) / (1 + Real.log (c₂ + 1)) ≤
      T * (1 + Real.log (Cmin + 1)) / (1 + Real.log (c₁ + 1)) :=
    div_le_div_of_nonneg_left hnumNonneg hden1 hdenLe
  linarith

/-- Relative quality `r_{AB} = (1 + log(C_A + 1)) / (1 + log(C_B + 1))` comparing two lower
bounds `C_A` and `C_B` (`eq:relative_quality`, `main.tex:677`). -/
noncomputable def relativeQuality (cA cB : ℝ) : ℝ :=
  (1 + Real.log (cA + 1)) / (1 + Real.log (cB + 1))

/-- For nonnegative bounds `cA, cB`, `r_{AB} > 1` if and only if `cA > cB` (`main.tex:680`). -/
theorem relativeQuality_gt_one_iff {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) :
    1 < relativeQuality cA cB ↔ cB < cA := by
  unfold relativeQuality
  have hlogB : 0 ≤ Real.log (cB + 1) := Real.log_nonneg (by linarith)
  have hdenB : 0 < 1 + Real.log (cB + 1) := by linarith
  rw [one_lt_div hdenB]
  constructor
  · intro h
    have hlogLt : Real.log (cB + 1) < Real.log (cA + 1) := by linarith
    have hlt := (Real.log_lt_log_iff (by linarith) (by linarith)).mp hlogLt
    linarith
  · intro h
    have hlogLt := Real.log_lt_log (by linarith : 0 < cB + 1) (by linarith : cB + 1 < cA + 1)
    linarith

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Nontrivial two-component CNF formula `(x₀ ∨ x₁) ∧ (x₂ ∨ x₃)` with `4` minimal models. -/
def witnessDecompFormula : CNF (Fin 4) :=
  [[(0, true), (1, true)], [(2, true), (3, true)]]

/-- Witness for the `Proj-Enum` branch of `MinLB`, disjoint-component decomposition (Lemma 2),
and exact counting (Lemma 4 / Algorithm 1) at `δ = 0.2`. -/
theorem witness_projEnum_branch :
    let F := witnessDecompFormula
    let cut : Finset (Fin 4) := {0}
    let support : Finset (Fin 4) := F.vars.toFinset
    F.Satisfiable ∧
      IsCut F cut ∧
      cut.card ≤ 50 ∧
      IsIndependentSupport F support ∧
      (minModels F).card = 4 ∧
      (cnfComponents F).length = 2 ∧
      projEnum F cut none = 4 ∧
      1 - (1 / 5 : ℝ) ≤ ((minLB F cut support (1 / 5 : ℝ)).toOuterMeasure
        {c : ℝ | c ≤ ((minModels F).card : ℝ)}).toReal := by
  intro F cut support
  have hvars : F.vars.toFinset = Finset.univ := by decide
  have heval : ∀ σ : Fin 4 → Bool,
      F.eval σ = true ↔ (σ 0 = true ∨ σ 1 = true) ∧ (σ 2 = true ∨ σ 3 = true) := by
    intro σ
    simp [F, witnessDecompFormula]
  let mkA (a b : Fin 4) : F.vars.toFinset → Bool := fun v ↦ decide (v.1 = a ∨ v.1 = b)
  have hminSet : minModels F = {mkA 0 2, mkA 0 3, mkA 1 2, mkA 1 3} := by
    ext σ
    rw [mem_minModels_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hExt : ∀ (a b : Fin 4) (v : Fin 4),
        F.extendAssignment (mkA a b) v = decide (v = a ∨ v = b) := fun a b v ↦ by
      have hv : v ∈ F.vars := List.mem_toFinset.mp (hvars ▸ Finset.mem_univ v)
      rw [CNF.extendAssignment_of_mem _ hv]
    have hMod : ∀ (a b : Fin 4), (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) → IsModel F (mkA a b) := by
      intro a b ha hb
      rw [isModel_iff, heval, hExt, hExt, hExt, hExt]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hMinOf : ∀ (a b : Fin 4), (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) →
        IsMinimalModel F (mkA a b) := by
      intro a b ha hb
      refine ⟨hMod a b ha hb, fun μ hμ hle ↦ ?_⟩
      have hμE := (heval _).mp hμ
      funext ⟨v, hv⟩
      have hExtμ : ∀ u : Fin 4, F.extendAssignment μ u = μ ⟨u, hvars ▸ Finset.mem_univ u⟩ :=
        fun u ↦ CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp (hvars ▸ Finset.mem_univ u))
      rw [hExtμ 0, hExtμ 1, hExtμ 2, hExtμ 3] at hμE
      by_cases hva : v = a ∨ v = b
      · have htrue : mkA a b ⟨v, hv⟩ = true := by simp [mkA, hva]
        rw [htrue]
        rcases hva with rfl | rfl
        · rcases ha with rfl | rfl
          · rcases hμE.1 with h0 | h1
            · exact h0
            · have hle1 := hle ⟨1, hvars ▸ Finset.mem_univ 1⟩
              rw [h1] at hle1
              have hne : mkA 0 b ⟨1, hvars ▸ Finset.mem_univ 1⟩ = false := by
                rcases hb with rfl | rfl <;> simp [mkA]
              rw [hne] at hle1
              exact absurd (Bool.eq_true_of_true_le hle1) (by decide)
          · rcases hμE.1 with h0 | h1
            · have hle0 := hle ⟨0, hvars ▸ Finset.mem_univ 0⟩
              rw [h0] at hle0
              have hne : mkA 1 b ⟨0, hvars ▸ Finset.mem_univ 0⟩ = false := by
                rcases hb with rfl | rfl <;> simp [mkA]
              rw [hne] at hle0
              exact absurd (Bool.eq_true_of_true_le hle0) (by decide)
            · exact h1
        · rcases hb with rfl | rfl
          · rcases hμE.2 with h2 | h3
            · exact h2
            · have hle3 := hle ⟨3, hvars ▸ Finset.mem_univ 3⟩
              rw [h3] at hle3
              have hne : mkA a 2 ⟨3, hvars ▸ Finset.mem_univ 3⟩ = false := by
                rcases ha with rfl | rfl <;> simp [mkA]
              rw [hne] at hle3
              exact absurd (Bool.eq_true_of_true_le hle3) (by decide)
          · rcases hμE.2 with h2 | h3
            · have hle2 := hle ⟨2, hvars ▸ Finset.mem_univ 2⟩
              rw [h2] at hle2
              have hne : mkA a 3 ⟨2, hvars ▸ Finset.mem_univ 2⟩ = false := by
                rcases ha with rfl | rfl <;> simp [mkA]
              rw [hne] at hle2
              exact absurd (Bool.eq_true_of_true_le hle2) (by decide)
            · exact h3
      · have hfalse : mkA a b ⟨v, hv⟩ = false := by
          simp only [mkA, decide_eq_false_iff_not]
          exact hva
        have hle_v := hle ⟨v, hv⟩
        rw [hfalse] at hle_v ⊢
        cases hval : μ ⟨v, hv⟩
        · rfl
        · rw [hval] at hle_v
          exact (Bool.eq_true_of_true_le hle_v).symm
    constructor
    · rintro ⟨hσMod, hmin⟩
      have hE := (heval _).mp hσMod
      have hleOf : ∀ a b : Fin 4,
          F.extendAssignment σ a = true → F.extendAssignment σ b = true → mkA a b ≤ σ := by
        intro a b ha' hb' ⟨v, hv⟩
        by_cases hva : v = a ∨ v = b
        · rcases hva with rfl | rfl
          · rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at ha'
            simp [mkA, ha']
          · rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at hb'
            simp [mkA, hb']
        · have hfalse : mkA a b ⟨v, hv⟩ = false := by
            simp only [mkA, decide_eq_false_iff_not]
            exact hva
          rw [hfalse]
          exact Bool.false_le _
      rcases hE.1 with h0 | h1 <;> rcases hE.2 with h2 | h3
      · exact Or.inl (hmin _ (hMod 0 2 (Or.inl rfl) (Or.inl rfl)) (hleOf 0 2 h0 h2)).symm
      · exact Or.inr (Or.inl (hmin _ (hMod 0 3 (Or.inl rfl) (Or.inr rfl)) (hleOf 0 3 h0 h3)).symm)
      · exact Or.inr (Or.inr (Or.inl
          (hmin _ (hMod 1 2 (Or.inr rfl) (Or.inl rfl)) (hleOf 1 2 h1 h2)).symm))
      · exact Or.inr (Or.inr (Or.inr
          (hmin _ (hMod 1 3 (Or.inr rfl) (Or.inr rfl)) (hleOf 1 3 h1 h3)).symm))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hMinOf 0 2 (Or.inl rfl) (Or.inl rfl)
      · exact hMinOf 0 3 (Or.inl rfl) (Or.inr rfl)
      · exact hMinOf 1 2 (Or.inr rfl) (Or.inl rfl)
      · exact hMinOf 1 3 (Or.inr rfl) (Or.inr rfl)
  have hcard : (minModels F).card = 4 := by
    rw [hminSet]
    decide
  have hsat : F.Satisfiable :=
    minModels_nonempty_iff_satisfiable.mp (Finset.card_pos.mp (by omega))
  have hcutSub : cut ⊆ F.vars.toFinset := by decide
  have hcutCard : cut.card ≤ 50 := by decide
  have hcomps : (cnfComponents F).length = 2 :=
    cnfComponents_length_two_of_disjoint (by decide)
  refine ⟨hsat, isCut_of_subset hcutSub, hcutCard, isIndependentSupport_vars F, hcard, hcomps,
    (projEnum_eq_card_minModels F cut).trans hcard,
    minLB_lower_bound_prob F cut support (by norm_num)⟩

/-- Nontrivial `51`-variable CNF formula `(x₀ ∨ x₁) ∧ ⋀_{i=2}^{50} (¬x_i ∨ x₀ ∨ x₁)` whose
`51`-variable cut triggers the `HashCount` branch (`|cut| = 51 > 50`) while `{0, 1}` is a
strictly smaller independent support with `2` minimal models. -/
def witnessLargeCutFormula : CNF (Fin 51) :=
  [(0, true), (1, true)] ::
    (List.finRange 51).filterMap fun i ↦
      if 2 ≤ i.1 then some [(i, false), (0, true), (1, true)] else none

/-- Witness for the `HashCount` branch of `MinLB` (`|cut| > 50`), Lemma 5, Lemma 6, and
Theorem 1 at `δ = 0.2` with a proper independent support `{0, 1}` of size `2`. -/
theorem witness_hashCount_branch :
    let F := witnessLargeCutFormula
    let cut : Finset (Fin 51) := F.vars.toFinset
    let support : Finset (Fin 51) := {0, 1}
    F.Satisfiable ∧
      IsCut F cut ∧
      50 < cut.card ∧
      IsIndependentSupport F support ∧
      (minModels F).card = 2 ∧
      1 - (1 / 5 : ℝ) ≤ ((minLB F cut support (1 / 5 : ℝ)).toOuterMeasure
        {c : ℝ | c ≤ ((minModels F).card : ℝ)}).toReal := by
  intro F cut support
  have hvars : F.vars.toFinset = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset, CNF.mem_vars]
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨[(0, true), (1, true)], List.mem_cons_self, true, List.mem_cons_self⟩
    · by_cases hv1 : v = 1
      · subst hv1
        exact ⟨[(0, true), (1, true)], List.mem_cons_self, true,
          List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have hv2 : 2 ≤ v.1 := by omega
        refine ⟨[(v, false), (0, true), (1, true)],
          List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨v, List.mem_finRange v, by simp [hv2]⟩),
          false, List.mem_cons_self⟩
  have hcutCard : 50 < cut.card := by
    change 50 < F.vars.toFinset.card
    rw [hvars, Finset.card_univ, Fintype.card_fin]
    omega
  have heval : ∀ σ : Fin 51 → Bool, F.eval σ = true ↔ σ 0 = true ∨ σ 1 = true := by
    intro σ
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro h
      have h0 := (Clause.eval_eq_true_iff σ [(0, true), (1, true)]).mp (h _ List.mem_cons_self)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with ⟨_, rfl | rfl, hv⟩
      · exact Or.inl hv
      · exact Or.inr hv
    · intro h c hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · rw [Clause.eval_eq_true_iff]
        rcases h with h0 | h1
        · exact ⟨(0, true), List.mem_cons_self, h0⟩
        · exact ⟨(1, true), List.mem_cons_of_mem _ List.mem_cons_self, h1⟩
      · obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp hrest
        split_ifs at hi
        cases Option.some.inj hi
        rw [Clause.eval_eq_true_iff]
        rcases h with h0 | h1
        · exact ⟨(0, true), List.mem_cons_of_mem _ List.mem_cons_self, h0⟩
        · exact ⟨(1, true), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h1⟩
  let σ₀ : F.vars.toFinset → Bool := fun v ↦ decide (v.1 = 0)
  let σ₁ : F.vars.toFinset → Bool := fun v ↦ decide (v.1 = 1)
  have hExt0 : ∀ v : Fin 51, F.extendAssignment σ₀ v = decide (v = 0) := fun v ↦ by
    have hv : v ∈ F.vars := List.mem_toFinset.mp (hvars ▸ Finset.mem_univ v)
    rw [CNF.extendAssignment_of_mem _ hv]
  have hExt1 : ∀ v : Fin 51, F.extendAssignment σ₁ v = decide (v = 1) := fun v ↦ by
    have hv : v ∈ F.vars := List.mem_toFinset.mp (hvars ▸ Finset.mem_univ v)
    rw [CNF.extendAssignment_of_mem _ hv]
  have hσ₀Mod : IsModel F σ₀ := (heval _).mpr (Or.inl (by simp [hExt0]))
  have hσ₁Mod : IsModel F σ₁ := (heval _).mpr (Or.inr (by simp [hExt1]))
  have hminSet : minModels F = {σ₀, σ₁} := by
    ext σ
    rw [mem_minModels_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hσMod, hmin⟩
      rcases (heval _).mp hσMod with h0 | h1
      · left
        have hle : σ₀ ≤ σ := fun ⟨v, hv⟩ ↦ by
          by_cases hv0 : v = 0
          · subst hv0
            rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h0
            simp [σ₀, h0]
          · simp [σ₀, hv0]
        exact (hmin σ₀ hσ₀Mod hle).symm
      · right
        have hle : σ₁ ≤ σ := fun ⟨v, hv⟩ ↦ by
          by_cases hv1 : v = 1
          · subst hv1
            rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h1
            simp [σ₁, h1]
          · simp [σ₁, hv1]
        exact (hmin σ₁ hσ₁Mod hle).symm
    · rintro (rfl | rfl)
      · refine ⟨hσ₀Mod, fun μ hμ hle ↦ ?_⟩
        funext ⟨v, hv⟩
        by_cases hv0 : v = 0
        · subst hv0
          rcases (heval _).mp hμ with h0 | h1
          · rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h0
            simp [σ₀, h0]
          · have hv1 : (1 : Fin 51) ∈ F.vars.toFinset := hvars ▸ Finset.mem_univ 1
            rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv1)] at h1
            have hle1 := hle ⟨1, hv1⟩
            have hσ0f : σ₀ ⟨1, hv1⟩ = false := by simp [σ₀]
            rw [h1, hσ0f] at hle1
            exact absurd (Bool.eq_true_of_true_le hle1) (by decide)
        · have hle_v := hle ⟨v, hv⟩
          have hσ0f : σ₀ ⟨v, hv⟩ = false := by simp [σ₀, hv0]
          rw [hσ0f] at hle_v ⊢
          cases hval : μ ⟨v, hv⟩
          · rfl
          · rw [hval] at hle_v
            exact (Bool.eq_true_of_true_le hle_v).symm
      · refine ⟨hσ₁Mod, fun μ hμ hle ↦ ?_⟩
        funext ⟨v, hv⟩
        by_cases hv1 : v = 1
        · subst hv1
          rcases (heval _).mp hμ with h0 | h1
          · have hv0 : (0 : Fin 51) ∈ F.vars.toFinset := hvars ▸ Finset.mem_univ 0
            rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv0)] at h0
            have hle0 := hle ⟨0, hv0⟩
            have hσ1f : σ₁ ⟨0, hv0⟩ = false := by simp [σ₁]
            rw [h0, hσ1f] at hle0
            exact absurd (Bool.eq_true_of_true_le hle0) (by decide)
          · rw [CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)] at h1
            simp [σ₁, h1]
        · have hle_v := hle ⟨v, hv⟩
          have hσ1f : σ₁ ⟨v, hv⟩ = false := by simp [σ₁, hv1]
          rw [hσ1f] at hle_v ⊢
          cases hval : μ ⟨v, hv⟩
          · rfl
          · rw [hval] at hle_v
            exact (Bool.eq_true_of_true_le hle_v).symm
  have hne : σ₀ ≠ σ₁ := fun heq ↦ by
    have hv0 : (0 : Fin 51) ∈ F.vars.toFinset := hvars ▸ Finset.mem_univ 0
    have hval := congrFun heq ⟨0, hv0⟩
    simp [σ₀, σ₁] at hval
  have hcard : (minModels F).card = 2 := by
    rw [hminSet, Finset.card_pair hne]
  have hsat : F.Satisfiable :=
    minModels_nonempty_iff_satisfiable.mp (Finset.card_pos.mp (by omega))
  have hsupp : IsIndependentSupport F support := by
    rw [isIndependentSupport_iff]
    refine ⟨by rw [hvars]; exact Finset.subset_univ _, fun a b hab ↦ Subtype.ext ?_⟩
    have ha : a.1 = σ₀ ∨ a.1 = σ₁ := by simpa [hminSet] using a.2
    have hb : b.1 = σ₀ ∨ b.1 = σ₁ := by simpa [hminSet] using b.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ha.trans hb.symm
    · exfalso
      have h0 := congrFun hab ⟨0, by simp [support]⟩
      dsimp only at h0
      rw [projectAssignment_apply, projectAssignment_apply, ha, hb, hExt0, hExt1] at h0
      simp at h0
    · exfalso
      have h0 := congrFun hab ⟨0, by simp [support]⟩
      dsimp only at h0
      rw [projectAssignment_apply, projectAssignment_apply, ha, hb, hExt0, hExt1] at h0
      simp at h0
    · exact ha.trans hb.symm
  exact ⟨hsat, isCut_of_subset Finset.Subset.rfl, hcutCard, hsupp, hcard,
    minLB_lower_bound_prob F cut support (by norm_num)⟩

private theorem finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right
    ext x
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hx with rfl | rfl <;> simp [h0, h1]
  · right; left
    ext x
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hx with rfl | rfl <;> simp [h0, h1]
  · right; right; left
    ext x
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hx with rfl | rfl <;> simp [h0, h1]
  · left
    ext x
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hx with rfl | rfl <;> simp [h0, h1]

/-- Concrete non-degenerate database witness for minimal generators (Lemma 1) and the disjunctive
ASP reduction (Appendix Lemma): on 2 items `{0, 1}` and 2 transactions `D 0 = {0}`, `D 1 = {1}`,
there are `4` minimal generators (`∅`, `{0}`, `{1}`, `{0, 1}`), `4` minimal models of `MG(D)`,
and `4` answer sets of the disjunctive program `DLP(MG(D))`. -/
theorem witness_minimalGenerator_and_asp :
    let D : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
    (minimalGenerators D).card = 4 ∧
      (minModels (mgCNF D)).card = 4 ∧
      (dlp (mgCNF D)).answerSets.card = 4 ∧
      (dlp (mgCNF D)).IsDisjunctive := by
  intro D
  have hmgSet : minimalGenerators D = {∅, {0}, {1}, {0, 1}} := by
    ext J
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff_ne_cover]
    have hcov : ∀ S : Finset (Fin 2), cover D S =
        if S = ∅ then {0, 1} else if S = {0} then {0} else if S = {1} then {1} else ∅ := by
      intro S
      rcases finset_fin2_cases S with rfl | rfl | rfl | rfl <;>
        · ext i
          rw [mem_cover_iff]
          have hfin : i = 0 ∨ i = 1 := by omega
          rcases hfin with rfl | rfl <;> decide
    have hcases := finset_fin2_cases J
    constructor
    · intro _
      rcases hcases with rfl | rfl | rfl | rfl <;> simp
    · intro _ K hK
      have hKcases := finset_fin2_cases K
      rw [hcov J, hcov K]
      rcases hcases with rfl | rfl | rfl | rfl <;>
        rcases hKcases with rfl | rfl | rfl | rfl <;>
        first | exact absurd hK (by decide) | decide
  have hmg : (minimalGenerators D).card = 4 := by
    rw [hmgSet]
    decide
  have hmm : (minModels (mgCNF D)).card = 4 := (card_minModels_mgCNF D).trans hmg
  have hasp : (dlp (mgCNF D)).answerSets.card = 4 :=
    (card_minModels_eq_card_answerSets_dlp (mgCNF D)).symm.trans hmm
  have hdisj : (dlp (mgCNF D)).IsDisjunctive := by
    rw [AspProgram.isDisjunctive_iff]
    refine ⟨clauseToRule (mgClause D 0), clauseToRule_mem_dlp (mgClause_mem_mgCNF D 0), ?_⟩
    have hmem1 : Sum.inr (0 : Fin 2) ∈ (clauseToRule (mgClause D 0)).head :=
      mem_head_clauseToRule.mpr (inr_mem_mgClause D 0)
    have hmem2 : Sum.inl (1 : Fin 2) ∈ (clauseToRule (mgClause D 0)).head :=
      mem_head_clauseToRule.mpr (inl_mem_mgClause_of_notMem (by simp [D]))
    have hsub : ({Sum.inr (0 : Fin 2), Sum.inl (1 : Fin 2)} : Finset (Fin 2 ⊕ Fin 2)) ⊆
        (clauseToRule (mgClause D 0)).head := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem1
      · exact hmem2
    calc 2 = ({Sum.inr (0 : Fin 2), Sum.inl (1 : Fin 2)} : Finset (Fin 2 ⊕ Fin 2)).card := by
            decide
      _ ≤ (clauseToRule (mgClause D 0)).head.card := Finset.card_le_card hsub
  exact ⟨hmg, hmm, hasp, hdisj⟩

end Papers.arxiv_2407_09744
