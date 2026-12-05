module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12199.GenWeightTheorem
public import Papers.arxiv_2405_12199.BondWeight
public import Papers.arxiv_2405_12199.ErgodicityEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems, Boundary Regimes, Dobrushin Comparisons, and Non-Vacuity Witnesses

Top-level theorems and corollaries of `arXiv:2405.12199` assembled from the weight-function
theorems (`GenWeightTheorem`, `BondWeight`), diagonal slice stationarity (`GameBridge`), and the
ergodicity equivalence / zero-draw characterization (`ErgodicityEquiv`):

1. **Theorem 1 & Corollary 2.1**: `theorem_three_parameter`,
   `theorem_three_parameter_unique_regime`, `corollary_site_percolation_zero_edge`,
   `site_percolation_exceeds_open_thresholds`.
2. **Theorem 2 & Theorem 3**: `theorem_two_parameter`, `theorem_PCAs_generalized`,
   `theorem_PCAs_bond`, `theorem_PCAs`.
3. **Section 1 & 1.2 Specializations**: boundary laws at $(0,0,0)$, $(0,0)$, $p+q=1$,
   $r=1$, and $r'+s'=1$; simplified sub-regimes `(1.1)`, `(1.2)`, `p = q = r = ε`, and `(B1)`
   simplified (`genSimplifiedSubregime2_boundary_fails_regime4` for the `r = 0, p = q` boundary);
   four-parameter reduction probability bounds and joint-trap independence.
4. **Section 3.4 Dobrushin Comparisons & Non-Vacuity**: `bondRegime2_strictly_improves_dobrushin`,
   `bondRegime3_strictly_improves_dobrushin`, `genRegimes_not_disjoint_on_full_paramSpace`
   (refuting `L316` disjointness outside $[0, 1/50]^3$), and `all_regimes_nonvacuous`.

## Source correspondence

- `Revised_version_25th_August_2025.tex`:
  `\label{thm:three-parameter}`, `\label{thm:two-parameter}`, `\label{thm:PCAs}`,
  `\label{three_cond_1_simplified}`, `\label{three_cond_4_simplified}`,
  `\label{simplified_regime_2_r,s}`, `\label{subsec:relation}`,
  `\label{subsubsec:contribution_PCA}`.
-/

public section

open Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 1. Shared PCA-to-Game Bridges -/

private lemma gen_zero_draw_and_ergodic_of_stationary_D_zero {p q r : ℝ}
    (hpqr : GenProbBounds p q r)
    (hD0 : ∀ (μ : ProbabilityMeasure (ℤ → EnvelopeState)), IsTransReflInvariant μ →
      (genEnvPCA p q r hpqr).IsStationary μ → cylProb μ [.D] = 0) :
    (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | GenIsDraw ω (0, 0)} = 0 ∧
      (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0 ∧
      (genBasePCA p q r hpqr).IsErgodic ∧
      (genEnvPCA p q r hpqr).IsErgodic ∧
      (genBasePCA p q r hpqr).toProbCA.IsErgodic ∧
      (genEnvPCA p q r hpqr).toProbCA.IsErgodic := by
  have hcyl : cylProb (genDiagLaw p q r hpqr 0) [.D] = 0 :=
    hD0 (genDiagLaw p q r hpqr 0) (genDiagLaw_isTransReflInvariant p q r hpqr)
      (genDiagLaw_isStationary p q r hpqr)
  have hdraw0 : (genBoardMeasure p q r hpqr : Measure GenBoard).real
      {ω | GenIsDraw ω (0, 0)} = 0 := by
    rw [genDrawProb_eq_cylProb_D, hcyl]
  have hall : (genBoardMeasure p q r hpqr : Measure GenBoard).real
      {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0 :=
    (genAllVerticesNoDraw_iff_cylProb_D_eq_zero p q r hpqr).mpr hcyl
  have hbase : (genBasePCA p q r hpqr).IsErgodic :=
    (genNoDraw_iff_isErgodic p q r hpqr).mp hdraw0
  have henv : (genEnvPCA p q r hpqr).IsErgodic :=
    (genEnvPCA_isErgodic_iff p q r hpqr).mpr hbase
  exact ⟨hdraw0, hall, hbase, henv,
    (OneDimPCA.isErgodic_toProbCA_iff _).mpr hbase,
    (OneDimPCA.isErgodic_toProbCA_iff _).mpr henv⟩

private lemma bond_zero_draw_and_ergodic_of_stationary_D_zero {r' s' : ℝ}
    (hrs : BondProbBounds r' s')
    (hD0 : ∀ (μ : ProbabilityMeasure (ℤ → EnvelopeState)), IsTransReflInvariant μ →
      (bondEnvPCA r' s' hrs).IsStationary μ → cylProb μ [.D] = 0) :
    (bondBoardMeasure r' s' hrs : Measure BondBoard).real {ω | BondIsDraw ω (0, 0)} = 0 ∧
      (bondBoardMeasure r' s' hrs : Measure BondBoard).real
        {ω | ∃ v : ℤ × ℤ, BondIsDraw ω v} = 0 ∧
      (bondBasePCA r' s' hrs).IsErgodic ∧
      (bondEnvPCA r' s' hrs).IsErgodic ∧
      (bondBasePCA r' s' hrs).toProbCA.IsErgodic ∧
      (bondEnvPCA r' s' hrs).toProbCA.IsErgodic := by
  have hcyl : cylProb (bondDiagLaw r' s' hrs 0) [.D] = 0 :=
    hD0 (bondDiagLaw r' s' hrs 0) (bondDiagLaw_isTransReflInvariant r' s' hrs)
      (bondDiagLaw_isStationary r' s' hrs)
  have hdraw0 : (bondBoardMeasure r' s' hrs : Measure BondBoard).real
      {ω | BondIsDraw ω (0, 0)} = 0 := by
    rw [bondDrawProb_eq_cylProb_D, hcyl]
  have hall : (bondBoardMeasure r' s' hrs : Measure BondBoard).real
      {ω | ∃ v : ℤ × ℤ, BondIsDraw ω v} = 0 :=
    (bondAllVerticesNoDraw_iff_cylProb_D_eq_zero r' s' hrs).mpr hcyl
  have hbase : (bondBasePCA r' s' hrs).IsErgodic :=
    (bondNoDraw_iff_isErgodic r' s' hrs).mp hdraw0
  have henv : (bondEnvPCA r' s' hrs).IsErgodic :=
    (bondEnvPCA_isErgodic_iff r' s' hrs).mpr hbase
  exact ⟨hdraw0, hall, hbase, henv,
    (OneDimPCA.isErgodic_toProbCA_iff _).mpr hbase,
    (OneDimPCA.isErgodic_toProbCA_iff _).mpr henv⟩

private lemma gen_noDraw_at_vertex_of_allVerticesNoDraw {p q r : ℝ}
    (hpqr : GenProbBounds p q r)
    (hall : (genBoardMeasure p q r hpqr : Measure GenBoard).real
      {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0)
    (v₀ : ℤ × ℤ) :
    (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | GenIsDraw ω v₀} = 0 :=
  le_antisymm
    (hall ▸ measureReal_mono (fun _ hω ↦ ⟨v₀, hω⟩))
    measureReal_nonneg

private lemma bond_noDraw_at_vertex_of_allVerticesNoDraw {r' s' : ℝ}
    (hrs : BondProbBounds r' s')
    (hall : (bondBoardMeasure r' s' hrs : Measure BondBoard).real
      {ω | ∃ v : ℤ × ℤ, BondIsDraw ω v} = 0)
    (v₀ : ℤ × ℤ) :
    (bondBoardMeasure r' s' hrs : Measure BondBoard).real {ω | BondIsDraw ω v₀} = 0 :=
  le_antisymm
    (hall ▸ measureReal_mono (fun _ hω ↦ ⟨v₀, hω⟩))
    measureReal_nonneg

/-! ### 2. Main Theorems: Theorems 1, 2, 3 and Corollary 2.1 -/

/-- Exact mutual exclusivity on $[0, 1/50]^3$: satisfying at least one of the four generalized
regimes `GenRegime1`–`GenRegime4` is equivalent to satisfying precisely one of them. -/
theorem genRegime_exists_unique_iff {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50) :
    (GenRegime1 p q r ∨ GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r) ↔
      ∃! i : Fin 4,
        match i with
        | 0 => GenRegime1 p q r | 1 => GenRegime2 p q r
        | 2 => GenRegime3 p q r | 3 => GenRegime4 p q r := by
  constructor
  · intro h
    rcases h with h1 | h2 | h3 | h4
    · refine ⟨0, h1, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exact absurd ⟨h1, hj⟩ genRegime_disjoint_12
      · exact absurd ⟨h1, hj⟩ genRegime_disjoint_13
      · exact absurd ⟨h1, hj⟩ (genRegime_disjoint_14 hp hq hr)
    · refine ⟨1, h2, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd ⟨hj, h2⟩ genRegime_disjoint_12
      · rfl
      · exact absurd ⟨h2, hj⟩ genRegime_disjoint_23
      · exact absurd ⟨h2, hj⟩ (genRegime_disjoint_24 hp hq hr)
    · refine ⟨2, h3, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd ⟨hj, h3⟩ genRegime_disjoint_13
      · exact absurd ⟨hj, h3⟩ genRegime_disjoint_23
      · rfl
      · exact absurd ⟨h3, hj⟩ (genRegime_disjoint_34 hp hq hr)
    · refine ⟨3, h4, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd ⟨hj, h4⟩ (genRegime_disjoint_14 hp hq hr)
      · exact absurd ⟨hj, h4⟩ (genRegime_disjoint_24 hp hq hr)
      · exact absurd ⟨hj, h4⟩ (genRegime_disjoint_34 hp hq hr)
      · rfl
  · rintro ⟨i, hi, _⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))

/-- **Theorem 1** (`\label{thm:three-parameter}`): there exist thresholds
$\varepsilon_1, \varepsilon_2, \varepsilon_3 \in (0, 1)$ (specifically
$\varepsilon_1 = \varepsilon_2 = \varepsilon_3 = 1/50$) such that whenever
$(p, q, r) \in \Theta$ satisfies $p \le \varepsilon_1$, $q \le \varepsilon_2$,
$r \le \varepsilon_3$, `GenUniversalCond`, and one of `GenRegime1`–`GenRegime4`, the
generalized percolation game results in a draw with probability $0$ from $(0, 0)$ (and in fact
almost surely from every initial vertex $v \in \mathbb{Z}^2$). -/
theorem theorem_three_parameter :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {p q r : ℝ} (hΘ : InGenParamSpace p q r),
        p ≤ ε₁ → q ≤ ε₂ → r ≤ ε₃ → GenUniversalCond p q r →
        (GenRegime1 p q r ∨ GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r) →
        (genBoardMeasure p q r hΘ.genProbBounds : Measure GenBoard).real
          {ω | GenIsDraw ω (0, 0)} = 0 ∧
        (genBoardMeasure p q r hΘ.genProbBounds : Measure GenBoard).real
          {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0 := by
  refine ⟨1 / 50, ⟨by norm_num, by norm_num⟩, 1 / 50, ⟨by norm_num, by norm_num⟩,
    1 / 50, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro p q r hΘ hp hq hr huniv hreg
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hΘ.genProbBounds fun μ hTR hstat ↦
    genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ hp hq hr huniv hreg μ hTR hstat
  exact ⟨h.1, h.2.1⟩

/-- Literal "precisely one regime" formulation of **Theorem 1** (`\label{thm:three-parameter}`),
equivalent to `theorem_three_parameter` on $[0, 1/50]^3$ by `genRegime_exists_unique_iff`. -/
theorem theorem_three_parameter_unique_regime :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {p q r : ℝ} (hΘ : InGenParamSpace p q r),
        p ≤ ε₁ → q ≤ ε₂ → r ≤ ε₃ → GenUniversalCond p q r →
        (∃! i : Fin 4,
          match i with
          | 0 => GenRegime1 p q r | 1 => GenRegime2 p q r
          | 2 => GenRegime3 p q r | 3 => GenRegime4 p q r) →
        ∀ v₀ : ℤ × ℤ,
          (genBoardMeasure p q r hΘ.genProbBounds : Measure GenBoard).real
            {ω | GenIsDraw ω v₀} = 0 := by
  refine ⟨1 / 50, ⟨by norm_num, by norm_num⟩, 1 / 50, ⟨by norm_num, by norm_num⟩,
    1 / 50, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro p q r hΘ hp hq hr huniv huniq v₀
  have hreg := (genRegime_exists_unique_iff ⟨hΘ.1, hp⟩ ⟨hΘ.2.2.1, hq⟩ ⟨hΘ.2.2.2.2.1, hr⟩).mpr huniq
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hΘ.genProbBounds fun μ hTR hstat ↦
    genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ hp hq hr huniv hreg μ hTR hstat
  exact gen_noDraw_at_vertex_of_allVerticesNoDraw hΘ.genProbBounds h.2.1 v₀

/-- **Corollary 2.1** (unconditional Holroyd–Marcovici–Martin $r = 0$ site percolation game):
for every $(p, q, 0) \in \Theta$ (i.e. $p, q \ge 0$, $p + q \le 1$, and $p + q > 0$), the draw
probability vanishes from $(0, 0)$ and almost surely from every vertex of $\mathbb{Z}^2$, and
both $G_{p,q,0}$ and $\widehat{G}_{p,q,0}$ are ergodic. Unlike the source proof's invocation of
Theorem 1, this proof holds unconditionally without assuming $p, q \le 1/50$ or $p, q \le 1/2$. -/
theorem corollary_site_percolation_zero_edge {p q : ℝ} (hΘ : InGenParamSpace p q 0) :
    (genBoardMeasure p q 0 hΘ.genProbBounds : Measure GenBoard).real
      {ω | GenIsDraw ω (0, 0)} = 0 ∧
    (genBoardMeasure p q 0 hΘ.genProbBounds : Measure GenBoard).real
      {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0 ∧
    (genBasePCA p q 0 hΘ.genProbBounds).IsErgodic ∧
    (genEnvPCA p q 0 hΘ.genProbBounds).IsErgodic := by
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hΘ.genProbBounds fun μ hTR hstat ↦
    genEnvPCA_zero_edge_stationary_cylProb_D_eq_zero hΘ hTR hstat
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Witness of the proof-threshold gap in the source proof of Corollary 2.1: points such as
$(0, 1, 0) \in \Theta$ and $(1/4, 3/4, 0) \in \Theta$ lie in $\Theta$ with $r = 0$, yet violate
$q \le \varepsilon_2$ for every $\varepsilon_2 \in (0, 1)$ (and $q \le 1/2$). -/
theorem site_percolation_exceeds_open_thresholds :
    (InGenParamSpace 0 1 0 ∧ ∀ ε₂ ∈ Set.Ioo (0 : ℝ) 1, ¬ ((1 : ℝ) ≤ ε₂)) ∧
      (InGenParamSpace (1 / 4) (3 / 4) 0 ∧ ¬ ((3 / 4 : ℝ) ≤ 1 / 2)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [inGenParamSpace_iff]; norm_num
  · intro ε₂ hε₂ hle; linarith [hε₂.2]
  · rw [inGenParamSpace_iff]; norm_num
  · norm_num

/-- **Theorem 2** (`\label{thm:two-parameter}`): across regimes `(B1)` (with $r' \le \varepsilon_1,
s' \le \varepsilon_2$, specifically $\varepsilon_1 = \varepsilon_2 = 1/50$), `(B2)` ($s' = 0$,
$r' > 0.157175$), and `(B3)` ($r' = s' \ge 0.10883$), the bond percolation game on $\mathbb{Z}^2$
results in a draw with probability $0$ from $(0, 0)$ and almost surely from every vertex of
$\mathbb{Z}^2$. -/
theorem theorem_two_parameter :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {r' s' : ℝ} (hΘ' : InBondParamSpace r' s'),
        ((r' ≤ ε₁ ∧ s' ≤ ε₂ ∧ BondRegime1Ineq r' s') ∨
          BondRegime2 r' s' ∨ BondRegime3 r' s') →
        (bondBoardMeasure r' s' hΘ'.bondProbBounds : Measure BondBoard).real
          {ω | BondIsDraw ω (0, 0)} = 0 ∧
        (bondBoardMeasure r' s' hΘ'.bondProbBounds : Measure BondBoard).real
          {ω | ∃ v : ℤ × ℤ, BondIsDraw ω v} = 0 := by
  refine ⟨1 / 50, ⟨by norm_num, by norm_num⟩, 1 / 50, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r' s' hΘ' hreg
  have h := bond_zero_draw_and_ergodic_of_stationary_D_zero hΘ'.bondProbBounds fun μ hTR hstat ↦
    bondEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ' hreg μ hTR hstat
  exact ⟨h.1, h.2.1⟩

/-- Generalized assertion of **Theorem 3** (`\label{thm:PCAs}`): both the elementary PCA
$G_{p,q,r}$ and its envelope $\widehat{G}_{p,q,r}$ (in both 1D and general $d = 1$ CA form) are
ergodic across all parameter triples covered by Theorem 1. -/
theorem theorem_PCAs_generalized :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {p q r : ℝ} (hΘ : InGenParamSpace p q r),
        p ≤ ε₁ → q ≤ ε₂ → r ≤ ε₃ → GenUniversalCond p q r →
        (GenRegime1 p q r ∨ GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r) →
        (genBasePCA p q r hΘ.genProbBounds).IsErgodic ∧
        (genEnvPCA p q r hΘ.genProbBounds).IsErgodic ∧
        (genBasePCA p q r hΘ.genProbBounds).toProbCA.IsErgodic ∧
        (genEnvPCA p q r hΘ.genProbBounds).toProbCA.IsErgodic := by
  refine ⟨1 / 50, ⟨by norm_num, by norm_num⟩, 1 / 50, ⟨by norm_num, by norm_num⟩,
    1 / 50, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro p q r hΘ hp hq hr huniv hreg
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hΘ.genProbBounds fun μ hTR hstat ↦
    genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ hp hq hr huniv hreg μ hTR hstat
  exact h.2.2

/-- Bond assertion of **Theorem 3** (`\label{thm:PCAs}`): both the elementary PCA $E_{r',s'}$
and its envelope $\widehat{E}_{r',s'}$ (in both 1D and general $d = 1$ CA form) are ergodic
across all parameter pairs covered by Theorem 2. -/
theorem theorem_PCAs_bond :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {r' s' : ℝ} (hΘ' : InBondParamSpace r' s'),
        ((r' ≤ ε₁ ∧ s' ≤ ε₂ ∧ BondRegime1Ineq r' s') ∨
          BondRegime2 r' s' ∨ BondRegime3 r' s') →
        (bondBasePCA r' s' hΘ'.bondProbBounds).IsErgodic ∧
        (bondEnvPCA r' s' hΘ'.bondProbBounds).IsErgodic ∧
        (bondBasePCA r' s' hΘ'.bondProbBounds).toProbCA.IsErgodic ∧
        (bondEnvPCA r' s' hΘ'.bondProbBounds).toProbCA.IsErgodic := by
  refine ⟨1 / 50, ⟨by norm_num, by norm_num⟩, 1 / 50, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r' s' hΘ' hreg
  have h := bond_zero_draw_and_ergodic_of_stationary_D_zero hΘ'.bondProbBounds fun μ hTR hstat ↦
    bondEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ' hreg μ hTR hstat
  exact h.2.2

/-- Combined **Theorem 3** (`\label{thm:PCAs}`) bundling ergodicity of $G_{p,q,r}$,
$\widehat{G}_{p,q,r}$, $E_{r',s'}$, and $\widehat{E}_{r',s'}$ in all parameter regimes of
Theorems 1 and 2. -/
theorem theorem_PCAs :
    (∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {p q r : ℝ} (hΘ : InGenParamSpace p q r),
        p ≤ ε₁ → q ≤ ε₂ → r ≤ ε₃ → GenUniversalCond p q r →
        (GenRegime1 p q r ∨ GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r) →
        (genBasePCA p q r hΘ.genProbBounds).IsErgodic ∧
        (genEnvPCA p q r hΘ.genProbBounds).IsErgodic) ∧
    (∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {r' s' : ℝ} (hΘ' : InBondParamSpace r' s'),
        ((r' ≤ ε₁ ∧ s' ≤ ε₂ ∧ BondRegime1Ineq r' s') ∨
          BondRegime2 r' s' ∨ BondRegime3 r' s') →
        (bondBasePCA r' s' hΘ'.bondProbBounds).IsErgodic ∧
        (bondEnvPCA r' s' hΘ'.bondProbBounds).IsErgodic) := by
  obtain ⟨ε₁, h1, ε₂, h2, ε₃, h3, hG⟩ := theorem_PCAs_generalized
  obtain ⟨δ₁, hd1, δ₂, hd2, hB⟩ := theorem_PCAs_bond
  exact ⟨⟨ε₁, h1, ε₂, h2, ε₃, h3, fun hΘ hp hq hr huniv hreg ↦
      ⟨(hG hΘ hp hq hr huniv hreg).1, (hG hΘ hp hq hr huniv hreg).2.1⟩⟩,
    ⟨δ₁, hd1, δ₂, hd2, fun hΘ' hreg ↦ ⟨(hB hΘ' hreg).1, (hB hΘ' hreg).2.1⟩⟩⟩

/-! ### 3. Section 1 Trivial Boundary Cases, Simplified Sub-Regimes, and §1.2 Identities -/

/-- When $p = q = r = 0$, every vertex and edge is almost surely open, so every vertex of
$\mathbb{Z}^2$ results in a draw with probability $1$ (and $G_{0,0,0}$ is non-ergodic). -/
theorem genOrigin_draw_prob_one (h0 : GenProbBounds 0 0 0) :
    (genBoardMeasure 0 0 0 h0 : Measure GenBoard).real {ω | ∀ v : ℤ × ℤ, GenIsDraw ω v} = 1 ∧
      (genBoardMeasure 0 0 0 h0 : Measure GenBoard).real {ω | GenIsDraw ω (0, 0)} = 1 ∧
      ¬ (genBasePCA 0 0 0 h0).IsErgodic := by
  let μ : Measure GenBoard := (genBoardMeasure 0 0 0 h0 : Measure GenBoard)
  let openLbl : GenLocalLabel := (.openSite, .openEdge, .openEdge)
  have h1 : (genLocalPMF 0 0 0 h0).toMeasure {openLbl} = 1 := by
    rw [(genLocalPMF 0 0 0 h0).toMeasure_apply_singleton _ (measurableSet_singleton _),
      genLocalPMF_apply]
    simp [openLbl, siteProb_def, genEdgeProb_def]
  have hnull : ∀ v : ℤ × ℤ, μ {ω : GenBoard | ω v ≠ openLbl} = 0 := fun v ↦ by
    rw [show {ω : GenBoard | ω v ≠ openLbl} = (fun ω : GenBoard ↦ ω v) ⁻¹' {openLbl}ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton openLbl).compl,
      show μ.map (fun ω : GenBoard ↦ ω v) = (genLocalPMF 0 0 0 h0).toMeasure from
        genBoardMeasure_map_eval 0 0 0 h0 v,
      measure_compl (measurableSet_singleton openLbl) (measure_ne_top _ _), h1, measure_univ,
      tsub_self]
  have hae : ∀ᵐ ω ∂μ, ∀ v : ℤ × ℤ, ω v = openLbl := by
    rw [ae_iff, show {ω : GenBoard | ¬ ∀ v, ω v = openLbl} =
        ⋃ v : ℤ × ℤ, {ω | ω v ≠ openLbl} by ext ω; simp]
    exact measure_iUnion_null hnull
  have hall_open_draw : ∀ {ω : GenBoard}, (∀ v : ℤ × ℤ, ω v = openLbl) →
      ∀ v : ℤ × ℤ, GenIsDraw ω v := fun {ω} hω v ↦ by
    have hno : ∀ n : ℕ, ∀ u : ℤ × ℤ, ¬ genWinBy ω u n ∧ ¬ genLoseBy ω u n := fun n ↦ by
      induction n with
      | zero => intro u; simp [genWinBy_zero, genLoseBy_zero, hω u]
      | succ n ih =>
        intro u
        refine ⟨fun hw ↦ ?_, fun hl ↦ ?_⟩
        · rw [genWinBy_succ] at hw
          rcases hw with ht | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
          · simp [hω u] at ht
          · exact (ih _).2 h
          · exact (ih _).2 h
        · rw [genLoseBy_succ] at hl
          rcases hl with ht | ⟨_, hr, _⟩
          · simp [hω u] at ht
          · rcases hr with hr | hw
            · simp [hω u] at hr
            · exact (ih _).1 hw
    rw [GenIsDraw_iff, GenPlayer1Wins_iff_exists_genWinBy, GenPlayer2Wins_iff_exists_genLoseBy]
    exact ⟨fun ⟨n, hn⟩ ↦ (hno n v).1 hn, fun ⟨n, hn⟩ ↦ (hno n v).2 hn⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ v : ℤ × ℤ, GenIsDraw ω v := hae.mono fun _ hω ↦ hall_open_draw hω
  have hae_zero : ∀ᵐ ω ∂μ, GenIsDraw ω (0, 0) := hae_all.mono fun _ hω ↦ hω (0, 0)
  have hp1 : μ.real {ω : GenBoard | ∀ v : ℤ × ℤ, GenIsDraw ω v} = 1 := by
    rw [measureReal_def, measure_congr (ae_eq_univ.2 hae_all), measure_univ, ENNReal.toReal_one]
  have hp2 : μ.real {ω : GenBoard | GenIsDraw ω (0, 0)} = 1 := by
    rw [measureReal_def, measure_congr (ae_eq_univ.2 hae_zero), measure_univ, ENNReal.toReal_one]
  refine ⟨hp1, hp2, fun herg ↦ ?_⟩
  have h0' := (genNoDraw_iff_isErgodic 0 0 0 h0).mpr herg
  change μ.real {ω | GenIsDraw ω (0, 0)} = 0 at h0'
  linarith

/-- In the bond percolation game at $r' = s' = 0$, every edge is almost surely open, so every
vertex of $\mathbb{Z}^2$ results in a draw with probability $1$ (and $E_{0,0}$ is non-ergodic). -/
theorem bondOrigin_draw_prob_one (h0 : BondProbBounds 0 0) :
    (bondBoardMeasure 0 0 h0 : Measure BondBoard).real
        {ω | ∀ v : ℤ × ℤ, BondIsDraw ω v} = 1 ∧
      (bondBoardMeasure 0 0 h0 : Measure BondBoard).real {ω | BondIsDraw ω (0, 0)} = 1 ∧
      ¬ (bondBasePCA 0 0 h0).IsErgodic := by
  let μ : Measure BondBoard := (bondBoardMeasure 0 0 h0 : Measure BondBoard)
  let openLbl : BondLocalLabel := (.openSite, .openSite)
  have h1 : (bondLocalPMF 0 0 h0).toMeasure {openLbl} = 1 := by
    rw [(bondLocalPMF 0 0 h0).toMeasure_apply_singleton _ (measurableSet_singleton _),
      bondLocalPMF_apply]
    simp [openLbl, siteProb_def]
  have hnull : ∀ v : ℤ × ℤ, μ {ω : BondBoard | ω v ≠ openLbl} = 0 := fun v ↦ by
    rw [show {ω : BondBoard | ω v ≠ openLbl} = (fun ω : BondBoard ↦ ω v) ⁻¹' {openLbl}ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton openLbl).compl,
      show μ.map (fun ω : BondBoard ↦ ω v) = (bondLocalPMF 0 0 h0).toMeasure from
        bondBoardMeasure_map_eval 0 0 h0 v,
      measure_compl (measurableSet_singleton openLbl) (measure_ne_top _ _), h1, measure_univ,
      tsub_self]
  have hae : ∀ᵐ ω ∂μ, ∀ v : ℤ × ℤ, ω v = openLbl := by
    rw [ae_iff, show {ω : BondBoard | ¬ ∀ v, ω v = openLbl} =
        ⋃ v : ℤ × ℤ, {ω | ω v ≠ openLbl} by ext ω; simp]
    exact measure_iUnion_null hnull
  have hall_open_draw : ∀ {ω : BondBoard}, (∀ v : ℤ × ℤ, ω v = openLbl) →
      ∀ v : ℤ × ℤ, BondIsDraw ω v := fun {ω} hω v ↦ by
    have hno : ∀ n : ℕ, ∀ u : ℤ × ℤ, ¬ bondWinBy ω u n ∧ ¬ bondLoseBy ω u n := fun n ↦ by
      induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        refine ⟨fun hw ↦ ?_, fun hl ↦ ?_⟩
        · rw [bondWinBy_succ] at hw
          rcases hw with ht | ht | ⟨_, hl⟩ | ⟨_, hl⟩
          · simp [hω u] at ht
          · simp [hω u] at ht
          · exact (ih _).2 hl
          · exact (ih _).2 hl
        · rw [bondLoseBy_succ] at hl
          rcases hl with ⟨hr | ⟨_, hw⟩, _⟩
          · simp [hω u] at hr
          · exact (ih _).1 hw
    rw [BondIsDraw_iff, BondPlayer1Wins_iff_exists_bondWinBy, BondPlayer2Wins_iff_exists_bondLoseBy]
    exact ⟨fun ⟨n, hn⟩ ↦ (hno n v).1 hn, fun ⟨n, hn⟩ ↦ (hno n v).2 hn⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ v : ℤ × ℤ, BondIsDraw ω v := hae.mono fun _ hω ↦ hall_open_draw hω
  have hae_zero : ∀ᵐ ω ∂μ, BondIsDraw ω (0, 0) := hae_all.mono fun _ hω ↦ hω (0, 0)
  have hp1 : μ.real {ω : BondBoard | ∀ v : ℤ × ℤ, BondIsDraw ω v} = 1 := by
    rw [measureReal_def, measure_congr (ae_eq_univ.2 hae_all), measure_univ, ENNReal.toReal_one]
  have hp2 : μ.real {ω : BondBoard | BondIsDraw ω (0, 0)} = 1 := by
    rw [measureReal_def, measure_congr (ae_eq_univ.2 hae_zero), measure_univ, ENNReal.toReal_one]
  refine ⟨hp1, hp2, fun herg ↦ ?_⟩
  have h0' := (bondNoDraw_iff_isErgodic 0 0 h0).mpr herg
  change μ.real {ω | BondIsDraw ω (0, 0)} = 0 at h0'
  linarith

/-- Boundary zero-draw and PCA ergodicity when $p + q = 1$ (every vertex is immediately a trap or
target, so draw probability vanishes and both $G_{p,q,r}$ and $\widehat{G}_{p,q,r}$ are ergodic).
-/
theorem genBoundary_add_eq_one {p q r : ℝ} (hpqr : GenProbBounds p q r) (hpq : p + q = 1) :
    (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | GenIsDraw ω (0, 0)} = 0 ∧
      (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0 ∧
      (genBasePCA p q r hpqr).IsErgodic ∧
      (genEnvPCA p q r hpqr).IsErgodic := by
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hpqr fun μ _ hstat ↦ by
    rw [OneDimPCA.isStationary_iff] at hstat
    rw [← hstat, cylProb_step_singleton]
    refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
    have h1pq : 1 - p - q = 0 := by linarith
    have hφ : (genEnvPCA p q r hpqr).φ b₀ b₁ .D = 0 := by
      cases b₀ <;> cases b₁ <;>
        simp [genEnvPCA_φ, genEnvTrans_W_W_D, genEnvTrans_W_D_D, genEnvTrans_W_L_D,
          genEnvTrans_D_W_D, genEnvTrans_D_D_D, genEnvTrans_D_L_D, genEnvTrans_L_W_D,
          genEnvTrans_L_D_D, genEnvTrans_L_L_D, h1pq]
    rw [hφ, zero_mul]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Boundary zero-draw and PCA ergodicity when $r = 1$ (every edge is a trap, so draw probability
vanishes and both $G_{p,q,1}$ and $\widehat{G}_{p,q,1}$ are ergodic). -/
theorem genBoundary_r_eq_one {p q : ℝ} (hpq1 : GenProbBounds p q 1) :
    (genBoardMeasure p q 1 hpq1 : Measure GenBoard).real {ω | GenIsDraw ω (0, 0)} = 0 ∧
      (genBoardMeasure p q 1 hpq1 : Measure GenBoard).real
        {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0 ∧
      (genBasePCA p q 1 hpq1).IsErgodic ∧
      (genEnvPCA p q 1 hpq1).IsErgodic := by
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hpq1 fun μ _ hstat ↦ by
    rw [OneDimPCA.isStationary_iff] at hstat
    rw [← hstat, cylProb_step_singleton]
    refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
    have hφ : (genEnvPCA p q 1 hpq1).φ b₀ b₁ .D = 0 := by
      cases b₀ <;> cases b₁ <;>
        simp [genEnvPCA_φ, genEnvTrans_W_W_D, genEnvTrans_W_D_D, genEnvTrans_W_L_D,
          genEnvTrans_D_W_D, genEnvTrans_D_D_D, genEnvTrans_D_L_D, genEnvTrans_L_W_D,
          genEnvTrans_L_D_D, genEnvTrans_L_L_D]
    rw [hφ, zero_mul]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Boundary zero-draw and PCA ergodicity in the bond percolation game when $r' + s' = 1$. -/
theorem bondBoundary_add_eq_one {r' s' : ℝ} (hrs : BondProbBounds r' s') (hsum : r' + s' = 1) :
    (bondBoardMeasure r' s' hrs : Measure BondBoard).real {ω | BondIsDraw ω (0, 0)} = 0 ∧
      (bondBoardMeasure r' s' hrs : Measure BondBoard).real
        {ω | ∃ v : ℤ × ℤ, BondIsDraw ω v} = 0 ∧
      (bondBasePCA r' s' hrs).IsErgodic ∧
      (bondEnvPCA r' s' hrs).IsErgodic := by
  have h := bond_zero_draw_and_ergodic_of_stationary_D_zero hrs fun μ _ hstat ↦ by
    rw [OneDimPCA.isStationary_iff] at hstat
    rw [← hstat, cylProb_step_singleton]
    refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
    have h1rs : 1 - r' - s' = 0 := by linarith
    have hφ : (bondEnvPCA r' s' hrs).φ b₀ b₁ .D = 0 := by
      cases b₀ <;> cases b₁ <;>
        simp [bondEnvPCA_φ, bondEnvTrans_W_W_D, bondEnvTrans_W_D_D, bondEnvTrans_W_L_D,
          bondEnvTrans_D_W_D, bondEnvTrans_D_D_D, bondEnvTrans_D_L_D, bondEnvTrans_L_W_D,
          bondEnvTrans_L_D_D, bondEnvTrans_L_L_D, h1rs]
    rw [hφ, zero_mul]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Simplified generalized sub-regime `(1.1)` ($p \le q/2$ and $2r \le p+q$ in $[0, 1/50]^3$ with
$p + q + r > 0$): zero draw probability and ergodicity of $G_{p,q,r}$ and $\widehat{G}_{p,q,r}$. -/
theorem simplified_gen_regime_1 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpos : 0 < p + q + r) (hpq : p ≤ q / 2) (hrpq : 2 * r ≤ p + q) :
    ∃ hΘ : InGenParamSpace p q r,
      (genBoardMeasure p q r hΘ.genProbBounds : Measure GenBoard).real
        {ω | GenIsDraw ω (0, 0)} = 0 ∧
      (genBasePCA p q r hΘ.genProbBounds).IsErgodic ∧
      (genEnvPCA p q r hΘ.genProbBounds).IsErgodic := by
  have hΘ : InGenParamSpace p q r := by
    rw [inGenParamSpace_iff]
    exact ⟨hp.1, by linarith [hp.2], hq.1, by linarith [hq.2], hr.1, by linarith [hr.2], hpos,
      by linarith [hp.2, hq.2]⟩
  obtain ⟨huniv, hreg1⟩ := genSimplifiedSubregime1 hp hq hr hpq hrpq
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hΘ.genProbBounds fun μ hTR hstat ↦
    genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ hp.2 hq.2 hr.2 huniv
      (Or.inl hreg1) μ hTR hstat
  exact ⟨hΘ, h.1, h.2.2.1, h.2.2.2.1⟩

/-- Simplified generalized sub-regime `(1.2)` ($q + r \le p$ and $4r \le 5q$ in $[0, 1/50]^3$ with
$p + q + r > 0$): zero draw probability and ergodicity of $G_{p,q,r}$ and $\widehat{G}_{p,q,r}$. -/
theorem simplified_gen_regime_4 {p q r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1 / 50) (hq : 0 ≤ q ∧ q ≤ 1 / 50) (hr : 0 ≤ r ∧ r ≤ 1 / 50)
    (hpos : 0 < p + q + r) (hqrp : q + r ≤ p) (hrq : 4 * r ≤ 5 * q) :
    ∃ hΘ : InGenParamSpace p q r,
      (genBoardMeasure p q r hΘ.genProbBounds : Measure GenBoard).real
        {ω | GenIsDraw ω (0, 0)} = 0 ∧
      (genBasePCA p q r hΘ.genProbBounds).IsErgodic ∧
      (genEnvPCA p q r hΘ.genProbBounds).IsErgodic := by
  have hΘ : InGenParamSpace p q r := by
    rw [inGenParamSpace_iff]
    exact ⟨hp.1, by linarith [hp.2], hq.1, by linarith [hq.2], hr.1, by linarith [hr.2], hpos,
      by linarith [hp.2, hq.2]⟩
  obtain ⟨huniv, hreg14⟩ := genSimplifiedSubregime2 hp hq hr hpos hqrp hrq
  have hreg : GenRegime1 p q r ∨ GenRegime2 p q r ∨ GenRegime3 p q r ∨ GenRegime4 p q r :=
    hreg14.elim Or.inl fun h4 ↦ Or.inr (Or.inr (Or.inr h4))
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hΘ.genProbBounds fun μ hTR hstat ↦
    genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ hp.2 hq.2 hr.2 huniv hreg μ hTR
      hstat
  exact ⟨hΘ, h.1, h.2.2.1, h.2.2.2.1⟩

/-- Equal-parameter ray $p = q = r = \varepsilon \in (0, 1/50]$ (Section 1): zero draw
probability and ergodicity of $G_{\varepsilon,\varepsilon,\varepsilon}$ and
$\widehat{G}_{\varepsilon,\varepsilon,\varepsilon}$, demonstrating the phase transition at
$(0, 0, 0)$ alongside `genOrigin_draw_prob_one`. -/
theorem simplified_gen_equal_ray {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 50) :
    ∃ hΘ : InGenParamSpace ε ε ε,
      (genBoardMeasure ε ε ε hΘ.genProbBounds : Measure GenBoard).real
        {ω | GenIsDraw ω (0, 0)} = 0 ∧
      (genBasePCA ε ε ε hΘ.genProbBounds).IsErgodic ∧
      (genEnvPCA ε ε ε hΘ.genProbBounds).IsErgodic := by
  have hΘ : InGenParamSpace ε ε ε := by
    rw [inGenParamSpace_iff]
    exact ⟨hε0.le, by linarith, hε0.le, by linarith, hε0.le, by linarith, by linarith, by linarith⟩
  obtain ⟨huniv, hreg2⟩ := genEqualParamRay rfl rfl hε0 hε1
  have h := gen_zero_draw_and_ergodic_of_stationary_D_zero hΘ.genProbBounds fun μ hTR hstat ↦
    genEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ hε1 hε1 hε1 huniv
      (Or.inr (Or.inl hreg2)) μ hTR hstat
  exact ⟨hΘ, h.1, h.2.2.1, h.2.2.2.1⟩

/-- Simplified small-parameter bond regime `(ii)` (`\label{simplified_regime_2_r,s}`,
$4r' \le 3(1-s')(2s' - {s'}^2)^2(1 - 6s' + 3{s'}^2)$ for $r', s' \in [0, 1/50]$, $r' + s' > 0$):
implies `BondRegime1Ineq`, zero draw probability, and ergodicity of $E_{r',s'}$ and
$\widehat{E}_{r',s'}$. -/
theorem simplified_bond_regime_1 {r' s' : ℝ}
    (hr' : 0 ≤ r' ∧ r' ≤ 1 / 50) (hs' : 0 ≤ s' ∧ s' ≤ 1 / 50) (hpos : 0 < r' + s')
    (hsimp : 4 * r' ≤ 3 * (1 - s') * (2 * s' - s' ^ 2) ^ 2 * (1 - 6 * s' + 3 * s' ^ 2)) :
    ∃ hΘ' : InBondParamSpace r' s',
      BondRegime1Ineq r' s' ∧
      (bondBoardMeasure r' s' hΘ'.bondProbBounds : Measure BondBoard).real
        {ω | BondIsDraw ω (0, 0)} = 0 ∧
      (bondBasePCA r' s' hΘ'.bondProbBounds).IsErgodic ∧
      (bondEnvPCA r' s' hΘ'.bondProbBounds).IsErgodic := by
  have hΘ' : InBondParamSpace r' s' := by
    rw [inBondParamSpace_iff]
    exact ⟨hr'.1, by linarith [hr'.2], hs'.1, by linarith [hs'.2], hpos, by linarith [hr'.2, hs'.2]⟩
  have hB1 : BondRegime1Ineq r' s' :=
    (bondRegime1Ineq_iff_transformed r' s').mpr
      (bondSimplifiedRegime_implies_transformed hr' hs' hsimp)
  have h := bond_zero_draw_and_ergodic_of_stationary_D_zero hΘ'.bondProbBounds fun μ hTR hstat ↦
    bondEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ' (Or.inl ⟨hr'.2, hs'.2, hB1⟩)
      μ hTR hstat
  exact ⟨hΘ', hB1, h.1, h.2.2.1, h.2.2.2.1⟩

/-- Section 1.2 & Section 3.3 parameter reduction validity and joint trap-probability
independence identities: $\mathbf{P}[\sigma'(x,y)=\mathrm{trap}, \eta'((x,y),(x+1,y))=
\mathrm{trap}] = p r$ (for general $(p', q', r', s')$ and for $p' = q' = 0$). -/
theorem fourParam_reduction_properties {p' q' r' s' : ℝ}
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (hpq' : p' + q' ≤ 1)
    (hr' : 0 ≤ r') (hs' : 0 ≤ s') (hrs' : r' + s' ≤ 1) (hs1 : s' < 1) :
    GenProbBounds (fourParamP p' q' s') q' (fourParamR r' s') ∧
      (p' * (r' + s' * (r' / (1 - s'))) + (1 - p' - q') * (s' * (r' / (1 - s')) + r' * s') =
        fourParamP p' q' s' * fourParamR r' s') ∧
      s' * (r' / (1 - s')) + r' * s' = (2 * s' - s' ^ 2) * (r' / (1 - s')) := by
  have h1s : 0 < 1 - s' := sub_pos.mpr hs1
  have h1pq : 0 ≤ 1 - p' - q' := by linarith
  have h2s : 0 ≤ 2 * s' - s' ^ 2 := by nlinarith
  have h2s1 : 2 * s' - s' ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - s')]
  have hp_eq : fourParamP p' q' s' = p' + (1 - p' - q') * (2 * s' - s' ^ 2) := rfl
  have hr_eq : fourParamR r' s' = r' / (1 - s') := rfl
  rw [hp_eq, hr_eq]
  refine ⟨⟨by positivity, hq', by nlinarith, div_nonneg hr' h1s.le, ?_⟩, ?_, ?_⟩
  · rw [div_le_one h1s]; linarith
  · field_simp [h1s.ne']; ring
  · field_simp [h1s.ne']; ring

/-! ### 4. Section 3.4 Dobrushin Comparisons and Joint Non-Vacuity Witnesses -/

/-- Section 3.4 strict improvement in `(B2)`: every $(r', 0)$ with
$0.157175 < r' \le \sqrt{2} - 1$ satisfies `BondRegime2` (giving zero draw probability and
ergodicity of $E_{r',0}$ and $\widehat{E}_{r',0}$), yet fails both classical Dobrushin
regimes `InDobrushinRegimeA` and `InDobrushinRegimeB`. -/
theorem bondRegime2_strictly_improves_dobrushin {r' : ℝ}
    (hr_lo : (157175 : ℝ) / 1000000 < r') (hr_hi : r' ≤ Real.sqrt 2 - 1) :
    ∃ hΘ' : InBondParamSpace r' 0,
      BondRegime2 r' 0 ∧
      ¬ InDobrushinRegimeA ((1 - 0) ^ 2) (r' * (1 - 0)) (r' ^ 2) ∧
      ¬ InDobrushinRegimeB 1 r' (r' ^ 2) ∧
      (bondBoardMeasure r' 0 hΘ'.bondProbBounds : Measure BondBoard).real
        {ω | BondIsDraw ω (0, 0)} = 0 ∧
      (bondBasePCA r' 0 hΘ'.bondProbBounds).IsErgodic := by
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < r' := by linarith
  have hr_le1 : r' ≤ 1 := by linarith
  have hΘ' : InBondParamSpace r' 0 := by
    rw [inBondParamSpace_iff]
    exact ⟨hr_pos.le, hr_le1, le_rfl, by norm_num, by linarith, by linarith⟩
  have hB2 : BondRegime2 r' 0 := ⟨rfl, hr_lo⟩
  have hnotA := not_inDobrushinRegimeA_bond_s'_zero r'
  have hnotB : ¬ InDobrushinRegimeB 1 r' (r' ^ 2) := by
    rw [inDobrushinRegimeB_bond_s'_zero_iff hr_pos.le hr_le1]; exact not_lt.mpr hr_hi
  have h := bond_zero_draw_and_ergodic_of_stationary_D_zero hΘ'.bondProbBounds fun μ hTR hstat ↦
    bondEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ' (Or.inr (Or.inl hB2)) μ hTR
      hstat
  exact ⟨hΘ', hB2, hnotA, hnotB, h.1, h.2.2.1⟩

/-- Section 3.4 strict improvement in `(B3)`: every diagonal point $(r', r')$ with
$0.10883 \le r' \le 1 - 1/\sqrt{2}$ fails `InDobrushinRegimeA`, and every point with
$0.10883 \le r' \le (2 - \sqrt{3})/2$ fails both `InDobrushinRegimeA` and
`InDobrushinRegimeB`, while satisfying `BondRegime3` (zero draw probability and ergodicity of
$E_{r',r'}$ and $\widehat{E}_{r',r'}$). -/
theorem bondRegime3_strictly_improves_dobrushin {r' : ℝ}
    (hr_lo : (10883 : ℝ) / 100000 ≤ r') (hr_hi : r' ≤ (2 - Real.sqrt 3) / 2) :
    ∃ hΘ' : InBondParamSpace r' r',
      BondRegime3 r' r' ∧
      ¬ InDobrushinRegimeA ((1 - r') ^ 2) (r' - r' ^ 2) (r' ^ 2) ∧
      ¬ InDobrushinRegimeB ((1 - r') ^ 2) (r' - r' ^ 2) (r' ^ 2) ∧
      (bondBoardMeasure r' r' hΘ'.bondProbBounds : Measure BondBoard).real
        {ω | BondIsDraw ω (0, 0)} = 0 ∧
      (bondBasePCA r' r' hΘ'.bondProbBounds).IsErgodic := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_pos : 0 < r' := by linarith
  have hr_lt_half : r' < 1 / 2 := by
    have : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hΘ' : InBondParamSpace r' r' := by
    rw [inBondParamSpace_iff]
    refine ⟨hr_pos.le, by linarith, hr_pos.le, by linarith, by linarith, by linarith⟩
  have hB3 : BondRegime3 r' r' := ⟨rfl, hr_lo⟩
  have h_gap_AB : (2 - Real.sqrt 3) / 2 ≤ 1 - 1 / Real.sqrt 2 := by
    have h2 : (141 : ℝ) / 100 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h3 : (173 : ℝ) / 100 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hinv : 1 / Real.sqrt 2 < (100 : ℝ) / 141 :=
      (div_lt_div_iff₀ hsqrt2_pos (by norm_num)).mpr (by linarith)
    linarith
  have hnotA : ¬ InDobrushinRegimeA ((1 - r') ^ 2) (r' - r' ^ 2) (r' ^ 2) := by
    rw [inDobrushinRegimeA_bond_diag_iff hr_pos hr_lt_half]
    exact not_lt.mpr (hr_hi.trans h_gap_AB)
  have hnotB : ¬ InDobrushinRegimeB ((1 - r') ^ 2) (r' - r' ^ 2) (r' ^ 2) := by
    rw [inDobrushinRegimeB_bond_diag_iff hr_pos hr_lt_half]
    exact not_lt.mpr hr_hi
  have h := bond_zero_draw_and_ergodic_of_stationary_D_zero hΘ'.bondProbBounds fun μ hTR hstat ↦
    bondEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ' (Or.inr (Or.inr hB3)) μ hTR
      hstat
  exact ⟨hΘ', hB3, hnotA, hnotB, h.1, h.2.2.1⟩

/-- Concrete rational witness strictly inside `(0, 1/50]^3` inhabiting every generalized regime
`GenRegime1`–`GenRegime4` jointly with `InGenParamSpace` and `GenUniversalCond`, along with
rational witnesses inhabiting all three bond regimes `(B1)`, `(B2)`, and `(B3)` inside
`InBondParamSpace`. -/
theorem all_regimes_nonvacuous :
    (∃ (p q r : ℝ), InGenParamSpace p q r ∧ p ≤ 1 / 50 ∧ q ≤ 1 / 50 ∧ r ≤ 1 / 50 ∧
      GenUniversalCond p q r ∧ GenRegime1 p q r) ∧
    (∃ (p q r : ℝ), InGenParamSpace p q r ∧ p ≤ 1 / 50 ∧ q ≤ 1 / 50 ∧ r ≤ 1 / 50 ∧
      GenUniversalCond p q r ∧ GenRegime2 p q r) ∧
    (∃ (p q r : ℝ), InGenParamSpace p q r ∧ p ≤ 1 / 50 ∧ q ≤ 1 / 50 ∧ r ≤ 1 / 50 ∧
      GenUniversalCond p q r ∧ GenRegime3 p q r) ∧
    (∃ (p q r : ℝ), InGenParamSpace p q r ∧ p ≤ 1 / 50 ∧ q ≤ 1 / 50 ∧ r ≤ 1 / 50 ∧
      GenUniversalCond p q r ∧ GenRegime4 p q r) ∧
    (∃ (r' s' : ℝ), InBondParamSpace r' s' ∧ r' ≤ 1 / 50 ∧ s' ≤ 1 / 50 ∧
      BondRegime1Ineq r' s') ∧
    (∃ (r' s' : ℝ), InBondParamSpace r' s' ∧ BondRegime2 r' s') ∧
    (∃ (r' s' : ℝ), InBondParamSpace r' s' ∧ BondRegime3 r' s') := by
  refine ⟨⟨1 / 200, 1 / 100, 1 / 200, ?_⟩,
    ⟨1 / 100, 1 / 100, 1 / 100, ?_⟩,
    ⟨2 / 125, 7 / 1000, 1 / 100, ?_⟩,
    ⟨1 / 100, 1 / 200, 1 / 500, ?_⟩,
    ⟨1 / 10000, 1 / 50, ?_⟩,
    ⟨1 / 5, 0, ?_⟩,
    ⟨1 / 8, 1 / 8, ?_⟩⟩ <;>
    simp only [inGenParamSpace_iff, genUniversalCond_iff, genRegime1_iff, genRegime2_iff,
      genRegime3_iff, genRegime4_iff, inBondParamSpace_iff, bondRegime1Ineq_iff, bondRegime2_iff,
      bondRegime3_iff] <;>
    norm_num

/-- Witness showing that Eq. `(1.2)` ($q + r \le p$ and $5q \ge 4r$,
`Revised_version_25th_August_2025.tex:115–118`) includes the boundary point $(1/100, 1/100, 0)$
lying in `GenRegime1` rather than `GenRegime4` (since Eq. `(2.5)` requires strict
$q + r(1 - p - q) < p$). -/
theorem genSimplifiedSubregime2_boundary_fails_regime4 :
    ∃ (p q r : ℝ), InGenParamSpace p q r ∧ p ≤ 1 / 50 ∧ q ≤ 1 / 50 ∧ r ≤ 1 / 50 ∧
      q + r ≤ p ∧ 4 * r ≤ 5 * q ∧ GenUniversalCond p q r ∧
      GenRegime1 p q r ∧ ¬ GenRegime4 p q r := by
  refine ⟨1 / 100, 1 / 100, 0, ?_⟩
  simp only [inGenParamSpace_iff, genUniversalCond_iff, genRegime1_iff, genRegime4_iff]
  norm_num

/-- Witness showing that outside $[0, 1/50]^3$ (`Revised_version_25th_August_2025.tex:316`),
`GenRegime1`–`GenRegime4` are not pairwise disjoint on all of $\Theta$: $(3/4, 1/4, 0) \in \Theta$
satisfies `GenUniversalCond`, `GenRegime1`, and `GenRegime4` (contrast
`genRegime_exists_unique_iff` on $[0, 1/50]^3$). -/
theorem genRegimes_not_disjoint_on_full_paramSpace :
    ∃ (p q r : ℝ), InGenParamSpace p q r ∧ GenUniversalCond p q r ∧
      GenRegime1 p q r ∧ GenRegime4 p q r := by
  refine ⟨3 / 4, 1 / 4, 0, ?_⟩
  simp only [inGenParamSpace_iff, genUniversalCond_iff, genRegime1_iff, genRegime4_iff]
  norm_num

end Papers.arxiv_2405_12199
