module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamine Diop, Marc Plantevit, Arnaud Soulet,
   "RPS: A Generic Reservoir Patterns Sampler", arXiv:2411.00074 (v1),
   https://arxiv.org/abs/2411.00074. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00074.Utilities
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Batch Pattern Sampler and First-Occurrence Correspondence

Formalizes the batch pattern selection stage of the RPS algorithm (`alg:op-sample`,
`tex/contribution.tex:139-170`), the canonical first-occurrence bijection (`def:first_occ`,
`tex/contribution.tex:141-150`), exact single-draw pattern selection soundness (`prop:step_3`,
`tex/analysis.tex:25-32`), and the i.i.d. factorization and coordinate marginals of the
`nᵣ`-draw sampler (`tex/contribution.tex:150`). Proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_00074.sampleBatchIndex`, `Papers.arxiv_2411_00074.sampleNorm`,
  `Papers.arxiv_2411_00074.samplePatternOfNorm` — the three sub-steps of Algorithm 1.
* `Papers.arxiv_2411_00074.FirstOccSubpattern`,
  `Papers.arxiv_2411_00074.firstOccEquivSubpatternsOfNorm`,
  `Papers.arxiv_2411_00074.sampleFirstOccOfNorm` — canonical first-occurrence correspondence
  preventing multi-occurrence overcounting.
* `Papers.arxiv_2411_00074.sampleOne`, `Papers.arxiv_2411_00074.prop_step3_patternSelection`
  — single-draw pattern selection operator and Property 4 (`prop:step_3`).
* `Papers.arxiv_2411_00074.sampleMulti`, `Papers.arxiv_2411_00074.sampleMulti_apply`,
  `Papers.arxiv_2411_00074.sampleMulti_coord_map_eq_sampleOne` — multi-draw i.i.d. product
  distribution and coordinate marginals.

## Source correspondence

* `tex/contribution.tex:139-170` — Pattern selection, Definition (`def:first_occ`), multi-draw
  equivalence, and Algorithm 1 (`alg:op-sample`).
* `tex/analysis.tex:25-32` — Property 4 (`prop:step_3`, Pattern selection) and proof.
-/

public section

namespace Papers.arxiv_2411_00074

section StepThreeSubsteps

variable {ι : Type*}

/-- Step 3(a) (`alg:op-sample`, line 4): draw a batch instance index `i : Fin B.length`
proportionally to its instance weight $\omega_m(\mathbf{B}[i]) / \omega_m(\mathbf{B})$. -/
noncomputable def sampleBatchIndex [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) : PMF (Fin B.length) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (instanceWeight m B[i] / batchWeight m B)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      div_nonneg (instanceWeight_nonneg m B[i]) hpos.le]
    rw [← Finset.sum_div, ← batchWeight_def, div_self hpos.ne', ENNReal.ofReal_one])

@[simp]
theorem sampleBatchIndex_apply [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (i : Fin B.length) :
    sampleBatchIndex m B hpos i =
      ENNReal.ofReal (instanceWeight m B[i] / batchWeight m B) := by
  rw [sampleBatchIndex, PMF.ofFintype_apply]

theorem mem_support_sampleBatchIndex_iff [DecidableEq ι] {m : NormUtility} {B : Batch ι}
    {hpos : 0 < batchWeight m B} {i : Fin B.length} :
    i ∈ (sampleBatchIndex m B hpos).support ↔ 0 < instanceWeight m B[i] := by
  rw [PMF.mem_support_iff, sampleBatchIndex_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right hpos]

theorem pos_of_mem_support_sampleBatchIndex [DecidableEq ι] {m : NormUtility} {B : Batch ι}
    {hpos : 0 < batchWeight m B} {i : Fin B.length}
    (hi : i ∈ (sampleBatchIndex m B hpos).support) :
    0 < instanceWeight m B[i] :=
  mem_support_sampleBatchIndex_iff.1 hi

/-- Step 3(b) (`alg:op-sample`, lines 5-6): draw a norm `ℓ ∈ [1, ‖γ‖]` proportionally to
$\omega_m^\gamma(\ell) / \omega_m(\gamma)$. -/
noncomputable def sampleNorm [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (hpos : 0 < instanceWeight m γ) : PMF ℕ :=
  PMF.ofFinset
    (fun ℓ ↦
      if ℓ ∈ Finset.Icc 1 γ.toPattern.norm then
        ENNReal.ofReal (instanceWeightOfNorm m γ ℓ / instanceWeight m γ)
      else 0)
    (Finset.Icc 1 γ.toPattern.norm)
    (by
      calc
        ∑ ℓ ∈ Finset.Icc 1 γ.toPattern.norm,
            (if ℓ ∈ Finset.Icc 1 γ.toPattern.norm then
              ENNReal.ofReal (instanceWeightOfNorm m γ ℓ / instanceWeight m γ)
            else 0)
          = ∑ ℓ ∈ Finset.Icc 1 γ.toPattern.norm,
              ENNReal.ofReal (instanceWeightOfNorm m γ ℓ / instanceWeight m γ) := by
            refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
            simp [hℓ]
        _ = ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 γ.toPattern.norm,
              instanceWeightOfNorm m γ ℓ / instanceWeight m γ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦
              div_nonneg (instanceWeightOfNorm_nonneg m γ ℓ) hpos.le]
        _ = 1 := by
            rw [← Finset.sum_div, ← instanceWeight_eq_sum_norm, div_self hpos.ne',
              ENNReal.ofReal_one])
    (fun ℓ hℓ ↦ by simp [hℓ])

@[simp]
theorem sampleNorm_apply [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (hpos : 0 < instanceWeight m γ) (ℓ : ℕ) :
    sampleNorm m γ hpos ℓ =
      if ℓ ∈ Finset.Icc 1 γ.toPattern.norm then
        ENNReal.ofReal (instanceWeightOfNorm m γ ℓ / instanceWeight m γ)
      else 0 := by
  rw [sampleNorm, PMF.ofFinset_apply]

theorem sampleNorm_apply_of_mem [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (hpos : 0 < instanceWeight m γ) {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 γ.toPattern.norm) :
    sampleNorm m γ hpos ℓ =
      ENNReal.ofReal (instanceWeightOfNorm m γ ℓ / instanceWeight m γ) := by
  simp [hℓ]

theorem sampleNorm_apply_of_notMem [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (hpos : 0 < instanceWeight m γ) {ℓ : ℕ} (hℓ : ℓ ∉ Finset.Icc 1 γ.toPattern.norm) :
    sampleNorm m γ hpos ℓ = 0 := by
  simp [hℓ]

theorem mem_support_sampleNorm_iff [DecidableEq ι] {m : NormUtility} {γ : StreamInstance ι}
    {hpos : 0 < instanceWeight m γ} {ℓ : ℕ} :
    ℓ ∈ (sampleNorm m γ hpos).support ↔
      ℓ ∈ Finset.Icc 1 γ.toPattern.norm ∧ 0 < instanceWeightOfNorm m γ ℓ := by
  rw [PMF.mem_support_iff, sampleNorm_apply]
  by_cases hℓ : ℓ ∈ Finset.Icc 1 γ.toPattern.norm
  · simp [hℓ, ENNReal.ofReal_eq_zero, div_pos_iff_of_pos_right hpos]
  · simp [hℓ]

theorem mem_support_sampleNorm_props [DecidableEq ι] {m : NormUtility} {γ : StreamInstance ι}
    {hpos : 0 < instanceWeight m γ} {ℓ : ℕ} (hℓ : ℓ ∈ (sampleNorm m γ hpos).support) :
    ℓ ∈ Finset.Icc 1 γ.toPattern.norm ∧ 0 < instanceWeightOfNorm m γ ℓ :=
  mem_support_sampleNorm_iff.1 hℓ

/-- Step 3(c) (`alg:op-sample`, line 7): draw a generalized pattern `φ ⪯ γ` of norm `ℓ`
proportionally to $m(\varphi, \gamma) / \omega_m^\gamma(\ell)$. -/
noncomputable def samplePatternOfNorm [DecidableEq ι] (m : NormUtility)
    (γ : StreamInstance ι) (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ) :
    PMF (Pattern ι) :=
  PMF.ofFinset
    (fun φ ↦
      if φ ∈ subpatternsOfNorm γ.toPattern ℓ then
        ENNReal.ofReal (m.measure φ γ / instanceWeightOfNorm m γ ℓ)
      else 0)
    (subpatternsOfNorm γ.toPattern ℓ)
    (by
      calc
        ∑ φ ∈ subpatternsOfNorm γ.toPattern ℓ,
            (if φ ∈ subpatternsOfNorm γ.toPattern ℓ then
              ENNReal.ofReal (m.measure φ γ / instanceWeightOfNorm m γ ℓ)
            else 0)
          = ∑ φ ∈ subpatternsOfNorm γ.toPattern ℓ,
              ENNReal.ofReal (m.measure φ γ / instanceWeightOfNorm m γ ℓ) := by
            refine Finset.sum_congr rfl fun φ hφ ↦ ?_
            simp [hφ]
        _ = ENNReal.ofReal (∑ φ ∈ subpatternsOfNorm γ.toPattern ℓ,
              m.measure φ γ / instanceWeightOfNorm m γ ℓ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun φ _ ↦
              div_nonneg (m.measure_nonneg φ γ) hpos.le]
        _ = 1 := by
            rw [← Finset.sum_div, ← instanceWeightOfNorm_def, div_self hpos.ne',
              ENNReal.ofReal_one])
    (fun φ hφ ↦ by simp [hφ])

@[simp]
theorem samplePatternOfNorm_apply [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ) (φ : Pattern ι) :
    samplePatternOfNorm m γ ℓ hpos φ =
      if φ ∈ subpatternsOfNorm γ.toPattern ℓ then
        ENNReal.ofReal (m.measure φ γ / instanceWeightOfNorm m γ ℓ)
      else 0 := by
  rw [samplePatternOfNorm, PMF.ofFinset_apply]

theorem samplePatternOfNorm_apply_of_mem [DecidableEq ι] (m : NormUtility)
    (γ : StreamInstance ι) (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ)
    {φ : Pattern ι} (hφ : φ ∈ subpatternsOfNorm γ.toPattern ℓ) :
    samplePatternOfNorm m γ ℓ hpos φ =
      ENNReal.ofReal (m.measure φ γ / instanceWeightOfNorm m γ ℓ) := by
  simp [hφ]

theorem samplePatternOfNorm_apply_of_notMem [DecidableEq ι] (m : NormUtility)
    (γ : StreamInstance ι) (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ)
    {φ : Pattern ι} (hφ : φ ∉ subpatternsOfNorm γ.toPattern ℓ) :
    samplePatternOfNorm m γ ℓ hpos φ = 0 := by
  simp [hφ]

theorem mem_support_samplePatternOfNorm_iff [DecidableEq ι] {m : NormUtility}
    {γ : StreamInstance ι} {ℓ : ℕ} {hpos : 0 < instanceWeightOfNorm m γ ℓ}
    {φ : Pattern ι} :
    φ ∈ (samplePatternOfNorm m γ ℓ hpos).support ↔
      φ ≤ γ.toPattern ∧ φ.norm = ℓ ∧ 0 < m.measure φ γ := by
  rw [PMF.mem_support_iff, samplePatternOfNorm_apply]
  by_cases hφ : φ ∈ subpatternsOfNorm γ.toPattern ℓ
  · have hmem := mem_subpatternsOfNorm_iff.1 hφ
    simp [hφ, hmem, ENNReal.ofReal_eq_zero, div_pos_iff_of_pos_right hpos]
  · simp only [hφ, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_and]
    intro hle hnorm _
    exact hφ (mem_subpatternsOfNorm_iff.2 ⟨hle, hnorm⟩)

theorem mem_support_samplePatternOfNorm_props [DecidableEq ι] {m : NormUtility}
    {γ : StreamInstance ι} {ℓ : ℕ} {hpos : 0 < instanceWeightOfNorm m γ ℓ}
    {φ : Pattern ι} (hφ : φ ∈ (samplePatternOfNorm m γ ℓ hpos).support) :
    φ ≤ γ.toPattern ∧ φ.norm = ℓ ∧ 0 < m.measure φ γ :=
  mem_support_samplePatternOfNorm_iff.1 hφ

end StepThreeSubsteps

section FirstOccurrenceCorrespondence

variable {ι : Type*}

/-- Canonical first-occurrence subpatterns of norm `ℓ` inside `γ` (`def:first_occ`). -/
abbrev FirstOccSubpattern (γ : Pattern ι) (ℓ : ℕ) : Type _ :=
  {p : (φ : Pattern ι) × Occurrence φ γ //
    p.1.norm = ℓ ∧ p.2 = firstOccurrence p.1 γ (Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩)}

/-- Canonical bijection between generalized subpatterns of norm `ℓ` in `γ` and their unique
first occurrences (`def:first_occ`, `tex/contribution.tex:141-150`). -/
noncomputable def firstOccEquivSubpatternsOfNorm [DecidableEq ι] (γ : Pattern ι) (ℓ : ℕ) :
    {φ : Pattern ι // φ ∈ subpatternsOfNorm γ ℓ} ≃ FirstOccSubpattern γ ℓ where
  toFun φ :=
    have hmem := mem_subpatternsOfNorm_iff.1 φ.2
    ⟨⟨φ.1, firstOccurrence φ.1 γ hmem.1⟩, hmem.2, rfl⟩
  invFun p :=
    ⟨p.1.1, mem_subpatternsOfNorm_iff.2 ⟨Pattern.le_iff_nonempty_occurrence.2 ⟨p.1.2⟩, p.2.1⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    rcases p with ⟨⟨φ, o⟩, hnorm, hocc⟩
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq hocc.symm))

@[simp]
theorem firstOccEquivSubpatternsOfNorm_apply [DecidableEq ι] (γ : Pattern ι) (ℓ : ℕ)
    (x : {φ : Pattern ι // φ ∈ subpatternsOfNorm γ ℓ}) :
    (firstOccEquivSubpatternsOfNorm γ ℓ x).1 =
      ⟨x.1, firstOccurrence x.1 γ (mem_subpatternsOfNorm_iff.1 x.2).1⟩ := by
  rw [firstOccEquivSubpatternsOfNorm]
  rfl

theorem firstOccEquivSubpatternsOfNorm_apply_fst [DecidableEq ι] (γ : Pattern ι) (ℓ : ℕ)
    (x : {φ : Pattern ι // φ ∈ subpatternsOfNorm γ ℓ}) :
    (firstOccEquivSubpatternsOfNorm γ ℓ x).1.1 = x.1 := by
  rw [firstOccEquivSubpatternsOfNorm_apply]

@[simp]
theorem firstOccEquivSubpatternsOfNorm_symm_apply [DecidableEq ι] (γ : Pattern ι) (ℓ : ℕ)
    (p : FirstOccSubpattern γ ℓ) :
    ((firstOccEquivSubpatternsOfNorm γ ℓ).symm p).1 = p.1.1 := by
  rw [firstOccEquivSubpatternsOfNorm]
  rfl

/-- Canonical first-occurrence sampler of norm `ℓ` inside `γ` (`alg:op-sample`, line 7):
pairs each sampled pattern with its canonical `firstOccurrence`. -/
noncomputable def sampleFirstOccOfNorm [DecidableEq ι] (m : NormUtility)
    (γ : StreamInstance ι) (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ) :
    PMF ((φ : Pattern ι) × Occurrence φ γ.toPattern) :=
  (samplePatternOfNorm m γ ℓ hpos).bindOnSupport fun φ hφ ↦
    PMF.pure ⟨φ, firstOccurrence φ γ.toPattern (mem_support_samplePatternOfNorm_props hφ).1⟩

theorem sampleFirstOccOfNorm_def [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ) :
    sampleFirstOccOfNorm m γ ℓ hpos =
      (samplePatternOfNorm m γ ℓ hpos).bindOnSupport fun φ hφ ↦
        PMF.pure
          ⟨φ, firstOccurrence φ γ.toPattern (mem_support_samplePatternOfNorm_props hφ).1⟩ := by
  rw [sampleFirstOccOfNorm]

@[simp]
theorem sampleFirstOccOfNorm_apply [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ)
    (p : (φ : Pattern ι) × Occurrence φ γ.toPattern) :
    sampleFirstOccOfNorm m γ ℓ hpos p =
      if p.2 = firstOccurrence p.1 γ.toPattern (Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩)
      then samplePatternOfNorm m γ ℓ hpos p.1
      else 0 := by
  rw [sampleFirstOccOfNorm_def, PMF.bindOnSupport_apply, tsum_eq_single p.1]
  · by_cases h0 : (samplePatternOfNorm m γ ℓ hpos) p.1 = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte, PMF.pure_apply]
      have hocc : (p = ⟨p.1, firstOccurrence p.1 γ.toPattern
          (mem_support_samplePatternOfNorm_props ((PMF.mem_support_iff _ _).2 h0)).1⟩) ↔
          p.2 = firstOccurrence p.1 γ.toPattern (Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩) := by
        rcases p with ⟨φ, o⟩
        constructor
        · intro heq
          exact eq_of_heq ((Sigma.ext_iff.1 heq).2)
        · intro heq
          exact Sigma.ext rfl (heq_of_eq heq)
      by_cases h1 : p = ⟨p.1, firstOccurrence p.1 γ.toPattern
          (mem_support_samplePatternOfNorm_props ((PMF.mem_support_iff _ _).2 h0)).1⟩
      · have h1_eq : (p = ⟨p.1, firstOccurrence p.1 γ.toPattern
            (mem_support_samplePatternOfNorm_props ((PMF.mem_support_iff _ _).2 h0)).1⟩) = True :=
          eq_true h1
        have h2_eq : (p.2 = firstOccurrence p.1 γ.toPattern
            (Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩)) = True :=
          eq_true (hocc.1 h1)
        simp only [h1_eq, h2_eq, ↓reduceIte, mul_one]
      · have h1_eq : (p = ⟨p.1, firstOccurrence p.1 γ.toPattern
            (mem_support_samplePatternOfNorm_props ((PMF.mem_support_iff _ _).2 h0)).1⟩) =
            False :=
          eq_false h1
        have h2_eq : (p.2 = firstOccurrence p.1 γ.toPattern
            (Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩)) = False :=
          eq_false fun h ↦ h1 (hocc.2 h)
        simp only [h1_eq, h2_eq, ↓reduceIte, mul_zero]
  · intro φ hne
    split_ifs with h0
    · simp
    · rw [PMF.pure_apply]
      split_ifs with heq
      · exact absurd (congrArg Sigma.fst heq).symm hne
      · rw [mul_zero]

theorem sampleFirstOccOfNorm_map_fst [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι)
    (ℓ : ℕ) (hpos : 0 < instanceWeightOfNorm m γ ℓ) :
    (sampleFirstOccOfNorm m γ ℓ hpos).map Sigma.fst = samplePatternOfNorm m γ ℓ hpos := by
  ext ψ
  rw [PMF.map_apply]
  by_cases hle : ψ ≤ γ.toPattern
  · let p₀ : (φ : Pattern ι) × Occurrence φ γ.toPattern :=
      ⟨ψ, firstOccurrence ψ γ.toPattern hle⟩
    rw [tsum_eq_single p₀]
    · simp [p₀]
    · intro p hne
      split_ifs with hfst
      · rw [sampleFirstOccOfNorm_apply]
        split_ifs with hocc
        · exfalso
          apply hne
          rcases p with ⟨φ, o⟩
          dsimp at hfst hocc
          subst hfst
          exact Sigma.ext rfl (heq_of_eq hocc)
        · rfl
      · rfl
  · have hzero_rhs : samplePatternOfNorm m γ ℓ hpos ψ = 0 := by
      rw [samplePatternOfNorm_apply_of_notMem]
      simp [hle]
    rw [hzero_rhs, tsum_eq_zero_iff]
    intro p
    split_ifs with hfst
    · exfalso
      exact hle (hfst ▸ Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩)
    · rfl

theorem mem_support_sampleFirstOccOfNorm_iff [DecidableEq ι] {m : NormUtility}
    {γ : StreamInstance ι} {ℓ : ℕ} {hpos : 0 < instanceWeightOfNorm m γ ℓ}
    {p : (φ : Pattern ι) × Occurrence φ γ.toPattern} :
    p ∈ (sampleFirstOccOfNorm m γ ℓ hpos).support ↔
      p.1 ∈ (samplePatternOfNorm m γ ℓ hpos).support ∧
        p.2 = firstOccurrence p.1 γ.toPattern (Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩) := by
  rw [PMF.mem_support_iff, sampleFirstOccOfNorm_apply]
  split_ifs with hocc
  · simp [hocc, PMF.mem_support_iff]
  · simp [hocc]

theorem mem_support_sampleFirstOccOfNorm_eq_firstOccurrence [DecidableEq ι] {m : NormUtility}
    {γ : StreamInstance ι} {ℓ : ℕ} {hpos : 0 < instanceWeightOfNorm m γ ℓ}
    {p : (φ : Pattern ι) × Occurrence φ γ.toPattern}
    (hp : p ∈ (sampleFirstOccOfNorm m γ ℓ hpos).support) :
    p.2 = firstOccurrence p.1 γ.toPattern (Pattern.le_iff_nonempty_occurrence.2 ⟨p.2⟩) :=
  (mem_support_sampleFirstOccOfNorm_iff.1 hp).2

end FirstOccurrenceCorrespondence

section StepThreeSampler

variable {ι : Type*}

/-- Single-draw Step 3 pattern sampler $\mathrm{Sample}_1(\mathcal{L}, \mathbf{B}, m)$
(`alg:op-sample`, `tex/contribution.tex:153-169`). -/
noncomputable def sampleOne [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) : PMF (Pattern ι) :=
  (sampleBatchIndex m B hpos).bindOnSupport fun i hi ↦
    (sampleNorm m B[i] (pos_of_mem_support_sampleBatchIndex hi)).bindOnSupport fun ℓ hℓ ↦
      samplePatternOfNorm m B[i] ℓ (mem_support_sampleNorm_props hℓ).2

theorem sampleOne_def [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) :
    sampleOne m B hpos =
      (sampleBatchIndex m B hpos).bindOnSupport fun i hi ↦
        (sampleNorm m B[i] (pos_of_mem_support_sampleBatchIndex hi)).bindOnSupport fun ℓ hℓ ↦
          samplePatternOfNorm m B[i] ℓ (mem_support_sampleNorm_props hℓ).2 := by
  rw [sampleOne]

private lemma measure_eq_zero_of_instanceWeight_eq_zero [DecidableEq ι] (m : NormUtility)
    (φ : Pattern ι) (γ : StreamInstance ι) (hw : instanceWeight m γ = 0) :
    m.measure φ γ = 0 := by
  by_cases hle : φ ≤ γ.toPattern
  · rw [instanceWeight_def] at hw
    have hmem : φ ∈ subpatterns γ.toPattern := mem_subpatterns_iff.2 hle
    exact (Finset.sum_eq_zero_iff_of_nonneg fun ψ _ ↦ m.measure_nonneg ψ γ).1 hw φ hmem
  · exact m.measure_eq_zero_of_not_le hle

private lemma measure_eq_zero_of_instanceWeightOfNorm_eq_zero [DecidableEq ι]
    (m : NormUtility) (φ : Pattern ι) (γ : StreamInstance ι)
    (hw : instanceWeightOfNorm m γ φ.norm = 0) :
    m.measure φ γ = 0 := by
  by_cases hle : φ ≤ γ.toPattern
  · rw [instanceWeightOfNorm_def] at hw
    have hmem : φ ∈ subpatternsOfNorm γ.toPattern φ.norm :=
      mem_subpatternsOfNorm_iff.2 ⟨hle, rfl⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun ψ _ ↦ m.measure_nonneg ψ γ).1 hw φ hmem
  · exact m.measure_eq_zero_of_not_le hle

/-- Property 4 (`prop:step_3`, `tex/analysis.tex:25-32`): single-draw pattern selection draws
each pattern `φ` proportionally to its utility $m(\varphi, \mathbf{B}) / \omega_m(\mathbf{B})$.
-/
theorem prop_step3_patternSelection [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (φ : Pattern ι) :
    sampleOne m B hpos φ = ENNReal.ofReal (batchMeasure m φ B / batchWeight m B) := by
  rw [sampleOne_def, PMF.bindOnSupport_apply, tsum_fintype]
  have hterm : ∀ i : Fin B.length,
      (sampleBatchIndex m B hpos) i *
          (if hi : (sampleBatchIndex m B hpos) i = 0 then 0
           else ((sampleNorm m B[i] (pos_of_mem_support_sampleBatchIndex
             ((PMF.mem_support_iff _ _).2 hi))).bindOnSupport
             fun ℓ hℓ ↦ samplePatternOfNorm m B[i] ℓ (mem_support_sampleNorm_props hℓ).2) φ) =
        ENNReal.ofReal (m.measure φ B[i] / batchWeight m B) := by
    intro i
    by_cases hi0 : (sampleBatchIndex m B hpos) i = 0
    · have hi_mem : ¬ 0 < instanceWeight m B[i] := by
        rwa [← mem_support_sampleBatchIndex_iff, PMF.mem_support_iff, not_not]
      have hw0 : instanceWeight m B[i] = 0 :=
        le_antisymm (not_lt.1 hi_mem) (instanceWeight_nonneg m B[i])
      have hm0 : m.measure φ B[i] = 0 :=
        measure_eq_zero_of_instanceWeight_eq_zero m φ B[i] hw0
      split_ifs
      rw [mul_zero, hm0, zero_div, ENNReal.ofReal_zero]
    · simp only [hi0, ↓reduceDIte, PMF.bindOnSupport_apply]
      have hi_pos : 0 < instanceWeight m B[i] :=
        pos_of_mem_support_sampleBatchIndex ((PMF.mem_support_iff _ _).2 hi0)
      have hsingle : ∀ ℓ : ℕ, ℓ ≠ φ.norm →
          (sampleNorm m B[i] hi_pos) ℓ *
            (if hℓ : (sampleNorm m B[i] hi_pos) ℓ = 0 then 0
             else samplePatternOfNorm m B[i] ℓ
               (mem_support_sampleNorm_props ((PMF.mem_support_iff _ _).2 hℓ)).2 φ) = 0 := by
        intro ℓ hne
        split_ifs with hℓ0
        · simp
        · have hnot : φ ∉ subpatternsOfNorm B[i].toPattern ℓ := by
            intro hmem
            exact hne (mem_subpatternsOfNorm_iff.1 hmem).2.symm
          rw [samplePatternOfNorm_apply_of_notMem _ _ _ _ hnot, mul_zero]
      rw [tsum_eq_single φ.norm hsingle]
      by_cases hℓ0 : (sampleNorm m B[i] hi_pos) φ.norm = 0
      · have hnot : ¬ (φ.norm ∈ Finset.Icc 1 B[i].toPattern.norm ∧
            0 < instanceWeightOfNorm m B[i] φ.norm) := by
          rwa [← mem_support_sampleNorm_iff, PMF.mem_support_iff, not_not]
        have hm0 : m.measure φ B[i] = 0 := by
          by_cases hmem : φ.norm ∈ Finset.Icc 1 B[i].toPattern.norm
          · have hle : ¬ 0 < instanceWeightOfNorm m B[i] φ.norm := fun hlt ↦ hnot ⟨hmem, hlt⟩
            exact measure_eq_zero_of_instanceWeightOfNorm_eq_zero m φ B[i]
              (le_antisymm (not_lt.1 hle) (instanceWeightOfNorm_nonneg m B[i] φ.norm))
          · have hnotle : ¬ φ ≤ B[i].toPattern := fun hle ↦
              hmem (Finset.mem_Icc.2 ⟨φ.norm_pos, Pattern.norm_le_of_le hle⟩)
            exact m.measure_eq_zero_of_not_le hnotle
        split_ifs
        rw [mul_zero, mul_zero, hm0, zero_div, ENNReal.ofReal_zero]
      · simp only [hℓ0, ↓reduceDIte]
        have hprops := mem_support_sampleNorm_props ((PMF.mem_support_iff _ _).2 hℓ0)
        by_cases hle : φ ≤ B[i].toPattern
        · have hmem_sub : φ ∈ subpatternsOfNorm B[i].toPattern φ.norm :=
            mem_subpatternsOfNorm_iff.2 ⟨hle, rfl⟩
          rw [samplePatternOfNorm_apply_of_mem _ _ _ _ hmem_sub,
            sampleBatchIndex_apply, sampleNorm_apply_of_mem _ _ _ hprops.1]
          have h1 : 0 ≤ instanceWeight m B[i] / batchWeight m B :=
            div_nonneg hi_pos.le hpos.le
          have h2 : 0 ≤ instanceWeightOfNorm m B[i] φ.norm / instanceWeight m B[i] :=
            div_nonneg hprops.2.le hi_pos.le
          rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h1]
          congr 1
          have hi_ne : instanceWeight m B[i] ≠ 0 := hi_pos.ne'
          have hℓ_ne : instanceWeightOfNorm m B[i] φ.norm ≠ 0 := hprops.2.ne'
          field_simp [hi_ne, hℓ_ne]
        · have hnot_sub : φ ∉ subpatternsOfNorm B[i].toPattern φ.norm := by
            intro hmem
            exact hle (mem_subpatternsOfNorm_iff.1 hmem).1
          rw [samplePatternOfNorm_apply_of_notMem _ _ _ _ hnot_sub,
            m.measure_eq_zero_of_not_le hle, zero_div, ENNReal.ofReal_zero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    div_nonneg (m.measure_nonneg φ B[i]) hpos.le]
  rw [← Finset.sum_div, ← batchMeasure_def]

@[simp]
theorem sampleOne_apply [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (φ : Pattern ι) :
    sampleOne m B hpos φ = ENNReal.ofReal (batchMeasure m φ B / batchWeight m B) :=
  prop_step3_patternSelection m B hpos φ

theorem sampleOne_eq_zero_of_notMem_patterns [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) {φ : Pattern ι} (h : φ ∉ B.patterns) :
    sampleOne m B hpos φ = 0 := by
  rw [sampleOne_apply, batchMeasure_eq_zero_of_notMem m h, zero_div, ENNReal.ofReal_zero]

theorem sampleOne_apply_div_sum_instanceWeight [DecidableEq ι] (m : NormUtility)
    (B : Batch ι) (hpos : 0 < batchWeight m B) (φ : Pattern ι) :
    sampleOne m B hpos φ =
      ENNReal.ofReal (batchMeasure m φ B / ∑ j : Fin B.length, instanceWeight m B[j]) := by
  rw [sampleOne_apply, batchWeight_def]

theorem mem_support_sampleOne_iff [DecidableEq ι] {m : NormUtility} {B : Batch ι}
    {hpos : 0 < batchWeight m B} {φ : Pattern ι} :
    φ ∈ (sampleOne m B hpos).support ↔ 0 < batchMeasure m φ B := by
  rw [PMF.mem_support_iff, sampleOne_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right hpos]

theorem pos_batchMeasure_of_mem_support_sampleOne [DecidableEq ι] {m : NormUtility}
    {B : Batch ι} {hpos : 0 < batchWeight m B} {φ : Pattern ι}
    (hφ : φ ∈ (sampleOne m B hpos).support) :
    0 < batchMeasure m φ B :=
  mem_support_sampleOne_iff.1 hφ

/-- Multi-draw Step 3 pattern sampler $\mathrm{Sample}_{n_r}(\mathcal{L}, \mathbf{B}, m)$
(`alg:op-sample`, `tex/contribution.tex:150-169`), drawing `nᵣ` independent patterns from batch
`B`. -/
noncomputable def sampleMulti [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) : (nᵣ : ℕ) → PMF (Fin nᵣ → Pattern ι)
  | 0 => PMF.pure Fin.elim0
  | n + 1 =>
    (sampleOne m B hpos).bind fun hd ↦ (sampleMulti m B hpos n).map (Fin.cons hd)

theorem sampleMulti_zero [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) :
    sampleMulti m B hpos 0 = PMF.pure Fin.elim0 := by
  rw [sampleMulti]

theorem sampleMulti_succ [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) (n : ℕ) :
    sampleMulti m B hpos (n + 1) =
      (sampleOne m B hpos).bind fun hd ↦ (sampleMulti m B hpos n).map (Fin.cons hd) := by
  rw [sampleMulti]

@[simp]
theorem sampleMulti_apply [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) :
    ∀ (nᵣ : ℕ) (v : Fin nᵣ → Pattern ι),
      sampleMulti m B hpos nᵣ v = ∏ j : Fin nᵣ, sampleOne m B hpos (v j)
  | 0, v => by
    have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
    subst hv
    rw [sampleMulti_zero, PMF.pure_apply_self, Fin.prod_univ_zero]
  | n + 1, v => by
    rw [sampleMulti_succ, PMF.bind_apply]
    have hinner : ∀ hd : Pattern ι,
        ((sampleMulti m B hpos n).map (Fin.cons hd)) v =
          if hd = v 0 then sampleMulti m B hpos n (Fin.tail v) else 0 := by
      intro hd
      rw [PMF.map_apply]
      by_cases hhd : hd = v 0
      · subst hhd
        rw [tsum_eq_single (Fin.tail v)]
        · simp [Fin.cons_self_tail]
        · intro tl hne
          split_ifs with heq
          · exfalso
            apply hne
            funext j
            have hj := congrFun heq j.succ
            simpa [Fin.tail] using hj.symm
          · rfl
      · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hhd), tsum_eq_zero_iff]
        intro tl
        split_ifs with heq
        · exfalso
          apply hhd
          have h0 := congrFun heq 0
          simpa using h0.symm
        · rfl
    rw [tsum_eq_single (v 0)]
    · rw [hinner (v 0),
        show (if v 0 = v 0 then sampleMulti m B hpos n (Fin.tail v) else 0) =
          sampleMulti m B hpos n (Fin.tail v) by simp,
        sampleMulti_apply m B hpos n (Fin.tail v), Fin.prod_univ_succ]
      rfl
    · intro hd hne
      rw [hinner hd, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), mul_zero]

theorem sampleMulti_coord_map_eq_sampleOne [DecidableEq ι] (m : NormUtility) (B : Batch ι)
    (hpos : 0 < batchWeight m B) :
    ∀ (nᵣ : ℕ) (j : Fin nᵣ),
      (sampleMulti m B hpos nᵣ).map (fun v ↦ v j) = sampleOne m B hpos
  | 0, j => j.elim0
  | n + 1, j => by
    rw [sampleMulti_succ, PMF.map_bind]
    have hcomp : ∀ hd : Pattern ι,
        ((sampleMulti m B hpos n).map (Fin.cons hd)).map (fun v : Fin (n + 1) → Pattern ι ↦ v j) =
          (sampleMulti m B hpos n).map
            (fun tl : Fin n → Pattern ι ↦ Fin.cons (α := fun _ ↦ Pattern ι) hd tl j) :=
      fun hd ↦ PMF.map_comp _ _ _
    simp_rw [hcomp]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Fin.cons_zero]
      have hconst : ∀ hd : Pattern ι,
          (sampleMulti m B hpos n).map (fun _ : Fin n → Pattern ι ↦ hd) = PMF.pure hd :=
        fun hd ↦ PMF.map_const _ _
      simp_rw [hconst]
      exact PMF.bind_pure _
    · simp only [Fin.cons_succ]
      have ih := sampleMulti_coord_map_eq_sampleOne m B hpos n k
      simp_rw [ih]
      exact PMF.bind_const _ _

end StepThreeSampler

end Papers.arxiv_2411_00074
