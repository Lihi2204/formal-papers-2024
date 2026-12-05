module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00543.Monotonicity
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Distributions.Binomial
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Expected Number of Triangles in `G(n, p; binom([n], 4))`

Formalizes Section 7.3 of Christos Pelekis,
*A binomial random multigraph* (`arXiv:2401.00543v1`), under standard Lean axioms:
the absorbing Markov chain (`triangleFourMatrix`, `triangleFourChain`), single-triplet
probability (`HypergraphM.binomialMultigraph_real_hasTriangleAt`), and expected triangle
count (`expected_triangleCount_completeUniform_four`,
`expected_triangleCount_completeUniform_four_eq_chain`).

## Main declarations

- `pDivSix`, `triangleFourMatrix`, `triangleFourMatrix_mem_rowStochastic`,
  `triangleFourStochastic`, `triangleFourChain`, `triangleFourChain_real_eval`,
  `triangleFourChain_real_eval_three`.
- `HypergraphM.binomialMultigraph_real_hasTriangleAt`,
  `expected_triangleCount_completeUniform_four`,
  `expected_triangleCount_completeUniform_four_eq_chain`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - Section 1.3 & 7.3 (`\label{thm:triangle_four}`, `main.tex:383-404, 1057-1120`):
    `triangleFourMatrix`, `triangleFourChain`,
    `HypergraphM.binomialMultigraph_real_hasTriangleAt`,
    `expected_triangleCount_completeUniform_four`,
    `expected_triangleCount_completeUniform_four_eq_chain`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-! ### 1. Transition matrix and absorbing Markov chain -/

/-- The edge-selection probability `p / 6` for a fixed pair inside a `4`-element hyperedge. -/
noncomputable def pDivSix (p : I) : I :=
  ⟨(p : ℝ) / 6, div_nonneg p.2.1 (by norm_num),
    (div_le_one (by norm_num)).mpr (p.2.2.trans (by norm_num))⟩

/-- Definitional unfolding of `pDivSix`. -/
lemma pDivSix_def (p : I) :
    pDivSix p =
      ⟨(p : ℝ) / 6, div_nonneg p.2.1 (by norm_num),
        (div_le_one (by norm_num)).mpr (p.2.2.trans (by norm_num))⟩ := by unfold pDivSix; rfl

/-- The real value of `pDivSix p` is `(p : ℝ) / 6`. -/
@[simp] lemma coe_pDivSix (p : I) : ((pDivSix p : I) : ℝ) = (p : ℝ) / 6 := by
  unfold pDivSix; rfl

/-- The `4 × 4` transition matrix of the absorbing homogeneous Markov chain tracking how many
pairs of a fixed triplet have at least one edge after scanning `4`-element hyperedges containing
the triplet. -/
noncomputable def triangleFourMatrix (p : I) : Matrix (Fin 4) (Fin 4) ℝ≥0 :=
  Matrix.of fun (i j : Fin 4) ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => ⟨1 - (p : ℝ) / 2, by linarith [p.2.1, p.2.2]⟩
    | 0, 1 => ⟨(p : ℝ) / 2, by linarith [p.2.1]⟩
    | 1, 1 => ⟨1 - (p : ℝ) / 3, by linarith [p.2.1, p.2.2]⟩
    | 1, 2 => ⟨(p : ℝ) / 3, by linarith [p.2.1]⟩
    | 2, 2 => ⟨1 - (p : ℝ) / 6, by linarith [p.2.1, p.2.2]⟩
    | 2, 3 => ⟨(p : ℝ) / 6, by linarith [p.2.1]⟩
    | 3, 3 => 1
    | _, _ => 0

/-- Definitional unfolding of `triangleFourMatrix`. -/
lemma triangleFourMatrix_def (p : I) :
    triangleFourMatrix p =
      Matrix.of fun (i j : Fin 4) ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 => ⟨1 - (p : ℝ) / 2, by linarith [p.2.1, p.2.2]⟩
        | 0, 1 => ⟨(p : ℝ) / 2, by linarith [p.2.1]⟩
        | 1, 1 => ⟨1 - (p : ℝ) / 3, by linarith [p.2.1, p.2.2]⟩
        | 1, 2 => ⟨(p : ℝ) / 3, by linarith [p.2.1]⟩
        | 2, 2 => ⟨1 - (p : ℝ) / 6, by linarith [p.2.1, p.2.2]⟩
        | 2, 3 => ⟨(p : ℝ) / 6, by linarith [p.2.1]⟩
        | 3, 3 => 1
        | _, _ => 0 := by unfold triangleFourMatrix; rfl

/-- Real value of the `(0, 0)` entry of `triangleFourMatrix p`. -/
@[simp] lemma coe_triangleFourMatrix_0_0 (p : I) :
    ((triangleFourMatrix p 0 0 : ℝ≥0) : ℝ) = 1 - (p : ℝ) / 2 := by unfold triangleFourMatrix; rfl

/-- Real value of the `(0, 1)` entry of `triangleFourMatrix p`. -/
@[simp] lemma coe_triangleFourMatrix_0_1 (p : I) :
    ((triangleFourMatrix p 0 1 : ℝ≥0) : ℝ) = (p : ℝ) / 2 := by unfold triangleFourMatrix; rfl

/-- Real value of the `(1, 1)` entry of `triangleFourMatrix p`. -/
@[simp] lemma coe_triangleFourMatrix_1_1 (p : I) :
    ((triangleFourMatrix p 1 1 : ℝ≥0) : ℝ) = 1 - (p : ℝ) / 3 := by unfold triangleFourMatrix; rfl

/-- Real value of the `(1, 2)` entry of `triangleFourMatrix p`. -/
@[simp] lemma coe_triangleFourMatrix_1_2 (p : I) :
    ((triangleFourMatrix p 1 2 : ℝ≥0) : ℝ) = (p : ℝ) / 3 := by unfold triangleFourMatrix; rfl

/-- Real value of the `(2, 2)` entry of `triangleFourMatrix p`. -/
@[simp] lemma coe_triangleFourMatrix_2_2 (p : I) :
    ((triangleFourMatrix p 2 2 : ℝ≥0) : ℝ) = 1 - (p : ℝ) / 6 := by unfold triangleFourMatrix; rfl

/-- Real value of the `(2, 3)` entry of `triangleFourMatrix p`. -/
@[simp] lemma coe_triangleFourMatrix_2_3 (p : I) :
    ((triangleFourMatrix p 2 3 : ℝ≥0) : ℝ) = (p : ℝ) / 6 := by unfold triangleFourMatrix; rfl

/-- The `(3, 3)` entry of `triangleFourMatrix p` is `1`. -/
@[simp] lemma triangleFourMatrix_3_3 (p : I) :
    triangleFourMatrix p 3 3 = 1 := by unfold triangleFourMatrix; rfl

private lemma triangleFourMatrix_zero_of (p : I) {i j : Fin 4}
    (h1 : (i : ℕ) ≠ j) (h2 : (i : ℕ) + 1 ≠ j) : triangleFourMatrix p i j = 0 := by
  rw [triangleFourMatrix_def]; simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp_all <;> rfl

/-- Off-transition entries of `triangleFourMatrix p` vanish. -/
lemma triangleFourMatrix_castSucc_eq_zero (p : I) (i : Fin 3) {j : Fin 4}
    (hj1 : j ≠ i.castSucc) (hj2 : j ≠ i.succ) :
    triangleFourMatrix p i.castSucc j = 0 :=
  triangleFourMatrix_zero_of p
    (fun h ↦ hj1 (Fin.ext (by simpa [Fin.val_castSucc] using h.symm)))
    (fun h ↦ hj2 (Fin.ext (by simpa [Fin.val_castSucc, Fin.val_succ] using h.symm)))

/-- Entries of row `3` away from column `3` vanish. -/
lemma triangleFourMatrix_three_ne_eq_zero (p : I) {j : Fin 4} (hj : j ≠ 3) :
    triangleFourMatrix p 3 j = 0 :=
  triangleFourMatrix_zero_of p (fun h ↦ hj (Fin.ext (by change (3 : ℕ) = j.1 at h; exact h.symm)))
    (by change (3 : ℕ) + 1 ≠ j.1; omega)

/-- `triangleFourMatrix p` is row-stochastic. -/
theorem triangleFourMatrix_mem_rowStochastic (p : I) :
    triangleFourMatrix p ∈ Matrix.rowStochastic ℝ≥0 (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.coe_injective ?_⟩
  have hz := @triangleFourMatrix_zero_of p
  push_cast; rw [Fin.sum_univ_four]; fin_cases i <;> dsimp
  · rw [coe_triangleFourMatrix_0_0, coe_triangleFourMatrix_0_1,
      hz (by decide) (by decide), hz (by decide) (by decide)]; simp
  · rw [hz (by decide) (by decide), coe_triangleFourMatrix_1_1,
      coe_triangleFourMatrix_1_2, hz (by decide) (by decide)]; simp
  · rw [hz (by decide) (by decide), hz (by decide) (by decide),
      coe_triangleFourMatrix_2_2, coe_triangleFourMatrix_2_3]; simp
  · rw [triangleFourMatrix_three_ne_eq_zero p (by decide),
      triangleFourMatrix_three_ne_eq_zero p (by decide),
      triangleFourMatrix_three_ne_eq_zero p (by decide), triangleFourMatrix_3_3]; simp

/-- The bundled row-stochastic transition matrix of the `4`-state triangle Markov chain. -/
noncomputable def triangleFourStochastic (p : I) : Matrix.rowStochastic ℝ≥0 (Fin 4) :=
  ⟨triangleFourMatrix p, triangleFourMatrix_mem_rowStochastic p⟩

/-- Definitional unfolding of `triangleFourStochastic`. -/
lemma triangleFourStochastic_def (p : I) :
    triangleFourStochastic p =
      ⟨triangleFourMatrix p, triangleFourMatrix_mem_rowStochastic p⟩ := by
  unfold triangleFourStochastic; rfl

/-- The underlying matrix of `triangleFourStochastic p` is `triangleFourMatrix p`. -/
@[simp] lemma triangleFourStochastic_val (p : I) :
    (triangleFourStochastic p).val = triangleFourMatrix p := by unfold triangleFourStochastic; rfl

/-- The homogeneous Markov chain on `Fin 4` started at state `0` with transition matrix
`triangleFourMatrix p`. -/
noncomputable def triangleFourChain (p : I) : Measure (ℕ → Fin 4) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac 0)
    (Matrix.rowStochastic.toKernel (triangleFourStochastic p))

/-- Definitional unfolding of `triangleFourChain`. -/
lemma triangleFourChain_def (p : I) :
    triangleFourChain p =
      TauCeti.Probability.markovChainLaw (Measure.dirac 0)
        (Matrix.rowStochastic.toKernel (triangleFourStochastic p)) := by
  unfold triangleFourChain; rfl

/-- `triangleFourChain p` is a probability measure. -/
instance isProbabilityMeasure_triangleFourChain (p : I) :
    IsProbabilityMeasure (triangleFourChain p) := by rw [triangleFourChain_def]; infer_instance

/-- The marginal distribution of `triangleFourChain p` at time `t` is given by the `0`-th row
of `(triangleFourMatrix p) ^ t`. -/
theorem triangleFourChain_real_eval (p : I) (t : ℕ) (i : Fin 4) :
    (triangleFourChain p).real {x | x t = i} =
      (((triangleFourMatrix p ^ t) 0 i : ℝ≥0) : ℝ) := by
  rw [measureReal_def, triangleFourChain_def, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _),
    ← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, triangleFourStochastic_val, ENNReal.coe_toReal]

/-- Every row of `(triangleFourMatrix p) ^ t` sums to `1`. -/
theorem sum_coe_triangleFourMatrix_pow (p : I) (t : ℕ) (i : Fin 4) :
    ∑ j : Fin 4, (((triangleFourMatrix p ^ t) i j : ℝ≥0) : ℝ) = 1 := by
  have h := Matrix.sum_row_of_mem_rowStochastic (triangleFourStochastic p ^ t).property i
  simp only [SubmonoidClass.coe_pow, triangleFourStochastic_val] at h
  exact_mod_cast h

/-- The absorbing state entry `((triangleFourMatrix p ^ t) 0 3 : ℝ)` equals
`1 - ∑ i : Fin 3, ((triangleFourMatrix p ^ t) 0 i.castSucc : ℝ)`. -/
theorem coe_triangleFourMatrix_pow_three (p : I) (t : ℕ) :
    (((triangleFourMatrix p ^ t) 0 3 : ℝ≥0) : ℝ) =
      1 - ∑ i : Fin 3, (((triangleFourMatrix p ^ t) 0 i.castSucc : ℝ≥0) : ℝ) := by
  have h := sum_coe_triangleFourMatrix_pow p t 0; rw [Fin.sum_univ_castSucc] at h
  change (∑ i : Fin 3, (((triangleFourMatrix p ^ t) 0 i.castSucc : ℝ≥0) : ℝ)) +
      (((triangleFourMatrix p ^ t) 0 3 : ℝ≥0) : ℝ) = 1 at h
  linarith

/-- In `triangleFourChain p`, the probability of being in the absorbing state `3` at time `t`
equals `1 - ∑ i : Fin 3, (triangleFourChain p).real {x | x t = i.castSucc}`. -/
theorem triangleFourChain_real_eval_three (p : I) (t : ℕ) :
    (triangleFourChain p).real {x | x t = 3} =
      1 - ∑ i : Fin 3, (triangleFourChain p).real {x | x t = i.castSucc} := by
  simp_rw [triangleFourChain_real_eval]; exact coe_triangleFourMatrix_pow_three p t

/-! ### 2. Active triangle-pair projections and union convolution on `Finset (Fin 3)` -/

/-- Discrete measurable space on `Finset (Fin 3)`. -/
local instance instMeasurableSpaceFinsetFinThree : MeasurableSpace (Finset (Fin 3)) := ⊤
local instance instDiscreteMeasurableSpaceFinsetFinThree :
    DiscreteMeasurableSpace (Finset (Fin 3)) := ⟨fun _ ↦ trivial⟩

private noncomputable def unionConv (μ ν : Measure (Finset (Fin 3))) :
    Measure (Finset (Fin 3)) :=
  (μ.prod ν).map (fun x : Finset (Fin 3) × Finset (Fin 3) ↦ x.1 ∪ x.2)

private instance isProbabilityMeasure_unionConv (μ ν : Measure (Finset (Fin 3)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (unionConv μ ν) := by rw [unionConv]; infer_instance

private lemma unionConv_add_left (μ₁ μ₂ ν : Measure (Finset (Fin 3))) [SFinite ν] :
    unionConv (μ₁ + μ₂) ν = unionConv μ₁ ν + unionConv μ₂ ν := by
  rw [unionConv, unionConv, unionConv, Measure.add_prod,
    Measure.map_add _ _ Measurable.of_discrete]

private lemma unionConv_smul_left (c : ℝ≥0∞) (μ ν : Measure (Finset (Fin 3))) [SFinite ν] :
    unionConv (c • μ) ν = c • unionConv μ ν := by
  rw [unionConv, unionConv, Measure.prod_smul_left,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable]

private lemma unionConv_sum_left {ι : Type*} (s : Finset ι)
    (μ : ι → Measure (Finset (Fin 3))) (ν : Measure (Finset (Fin 3))) [SFinite ν] :
    unionConv (∑ i ∈ s, μ i) ν = ∑ i ∈ s, unionConv (μ i) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp [unionConv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, unionConv_add_left, ih]

private lemma unionConv_dirac_left (A : Finset (Fin 3)) (ν : Measure (Finset (Fin 3)))
    [SFinite ν] (U : Set (Finset (Fin 3))) :
    unionConv (Measure.dirac A) ν U = ν {B : Finset (Fin 3) | A ∪ B ∈ U} := by
  rw [unionConv, Measure.dirac_prod,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]; rfl

private lemma unionConv_dirac_empty_left (ν : Measure (Finset (Fin 3))) [SFinite ν] :
    unionConv (Measure.dirac ∅) ν = ν := by ext U _; rw [unionConv_dirac_left]; simp

private lemma unionConv_comm (μ ν : Measure (Finset (Fin 3))) [SFinite μ] [SFinite ν] :
    unionConv μ ν = unionConv ν μ := by
  rw [unionConv, unionConv, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
    Measurable.of_discrete]; congr 1; exact funext fun x ↦ Finset.union_comm x.2 x.1

private def activePairs {n : ℕ} (e : Fin 3 → EdgePair n) (G : Multigraph n) : Finset (Fin 3) :=
  Finset.univ.filter fun j ↦ 1 ≤ G (e j)

private lemma activePairs_empty {n : ℕ} (e : Fin 3 → EdgePair n) :
    activePairs e (Multigraph.empty n) = ∅ := by ext j; simp [activePairs]

private lemma activePairs_add {n : ℕ} (e : Fin 3 → EdgePair n) (G₁ G₂ : Multigraph n) :
    activePairs e (G₁ + G₂) = activePairs e G₁ ∪ activePairs e G₂ := by
  ext j; simp [activePairs]; omega

private lemma activePairs_singleEdge_of_eq {n : ℕ} {e : Fin 3 → EdgePair n}
    (he : Function.Injective e) (j : Fin 3) :
    activePairs e (Multigraph.singleEdge (e j)) = {j} := by
  ext k; simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Multigraph.singleEdge_apply, Finset.mem_singleton, he.eq_iff]
  split_ifs with h <;> simp [h]

private lemma activePairs_singleEdge_of_ne {n : ℕ} {e : Fin 3 → EdgePair n}
    {e' : EdgePair n} (hne : ∀ j : Fin 3, e j ≠ e') :
    activePairs e (Multigraph.singleEdge e') = ∅ := by
  ext j; simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Multigraph.singleEdge_apply, Finset.notMem_empty, iff_false]
  exact fun h ↦ hne j (by simp_all)

private lemma map_activePairs_multigraphConv {n : ℕ} (e : Fin 3 → EdgePair n)
    (μ ν : Measure (Multigraph n)) [SFinite ν] :
    (HypergraphM.multigraphConv μ ν).map (activePairs e) =
      unionConv (μ.map (activePairs e)) (ν.map (activePairs e)) := by
  rw [HypergraphM.multigraphConv_def, unionConv,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_prod_map μ ν Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; exact funext fun ⟨G₁, G₂⟩ ↦ activePairs_add e G₁ G₂

private lemma exists_edgePairs_of_card_three {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3) :
    ∃ e : Fin 3 → EdgePair n,
      Function.Injective e ∧
      (∀ j : Fin 3, (e j).toFinset ⊆ T) ∧
      (∀ e' : EdgePair n, e'.toFinset ⊆ T → ∃ j : Fin 3, e j = e') ∧
      (∀ G : Multigraph n, G.HasTriangleAt T ↔ activePairs e G = Finset.univ) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  let e : Fin 3 → EdgePair n := ![EdgePair.mk' hab, EdgePair.mk' hac, EdgePair.mk' hbc]
  have he_surj : ∀ e' : EdgePair n,
      e'.toFinset ⊆ ({a, b, c} : Finset (Fin n)) → ∃ j : Fin 3, e j = e' := by
    intro e' he'
    obtain ⟨u, v, huv, hto⟩ := Finset.card_eq_two.mp e'.card_toFinset
    have hu : u ∈ ({a, b, c} : Finset (Fin n)) := he' (by rw [hto]; simp)
    have hv : v ∈ ({a, b, c} : Finset (Fin n)) := he' (by rw [hto]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact ⟨0, EdgePair.toFinset_injective (by simp [e, hto])⟩
    · exact ⟨1, EdgePair.toFinset_injective (by simp [e, hto])⟩
    · exact ⟨0, EdgePair.toFinset_injective (by rw [hto]; simp [e, Finset.pair_comm])⟩
    · exact (huv rfl).elim
    · exact ⟨2, EdgePair.toFinset_injective (by simp [e, hto])⟩
    · exact ⟨1, EdgePair.toFinset_injective (by rw [hto]; simp [e, Finset.pair_comm])⟩
    · exact ⟨2, EdgePair.toFinset_injective (by rw [hto]; simp [e, Finset.pair_comm])⟩
    · exact (huv rfl).elim
  refine ⟨e, ?_, fun j ↦ by fin_cases j <;> simp [e, Finset.insert_subset_iff], he_surj, ?_⟩
  · intro j₁ j₂ h
    have hset := Finset.ext_iff.mp (congrArg EdgePair.toFinset h)
    have ha := hset a; have hb := hset b; have hc := hset c
    have hab' := hab.symm; have hac' := hac.symm; have hbc' := hbc.symm
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (dsimp only [e] at ha hb hc; simp_all)
  · intro G
    rw [Multigraph.hasTriangleAt_def, Finset.eq_univ_iff_forall]
    refine ⟨fun ⟨_, hG⟩ j ↦ ?_, fun hG ↦ ⟨hT, fun u hu v hv huv ↦ ?_⟩⟩
    · simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and]
      fin_cases j
      · exact hG a (by simp) b (by simp) hab
      · exact hG a (by simp) c (by simp) hac
      · exact hG b (by simp) c (by simp) hbc
    · obtain ⟨j, hj⟩ := he_surj (EdgePair.mk' huv) (by simp [Finset.insert_subset_iff, hu, hv])
      simpa [activePairs, hj] using hG j

/-! ### 3. Partitioning `completeUniform n 4 _` around a triplet `T` -/

private def fourHyperedgesThroughT (n : ℕ) (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 4).filter fun H ↦ T ⊆ H

private def fourHyperedgesAtPair (n : ℕ) (T : Finset (Fin n)) (e₀ : EdgePair n) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 4).filter fun H ↦ H ∩ T = e₀.toFinset

private def fourHyperedgesRest (n : ℕ) (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 4).filter fun H ↦ (H ∩ T).card ≤ 1

private lemma card_sdiff_univ_of_three {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3) :
    (Finset.univ \ T).card = n - 3 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hT]

private lemma card_fourHyperedgesThroughT {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3) :
    (fourHyperedgesThroughT n T).card = n - 3 := by
  rw [← card_sdiff_univ_of_three hT, ← Nat.choose_one_right (Finset.univ \ T).card,
    ← Finset.card_powersetCard 1 (Finset.univ \ T)]
  refine Finset.card_bij (fun (H : Finset (Fin n)) _ ↦ H \ T) ?_ ?_ ?_
  · intro H hH; rw [fourHyperedgesThroughT, Finset.mem_filter, Finset.mem_powersetCard] at hH
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
      Finset.Subset.rfl, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH.2, hH.1.2, hT]⟩
  · intro H₁ h₁ H₂ h₂ heq; rw [fourHyperedgesThroughT, Finset.mem_filter] at h₁ h₂
    rw [← Finset.union_sdiff_of_subset h₁.2, ← Finset.union_sdiff_of_subset h₂.2, heq]
  · intro S hS; rw [Finset.mem_powersetCard] at hS
    have hdisj : Disjoint T S := disjoint_sdiff_self_right.mono_right hS.1
    exact ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint hdisj, hT, hS.2]⟩, Finset.subset_union_left⟩,
      Finset.union_sdiff_cancel_left hdisj⟩

private lemma card_fourHyperedgesAtPair {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3)
    {e₀ : EdgePair n} (he₀ : e₀.toFinset ⊆ T) :
    (fourHyperedgesAtPair n T e₀).card = (n - 3).choose 2 := by
  rw [← card_sdiff_univ_of_three hT, ← Finset.card_powersetCard 2 (Finset.univ \ T)]
  refine Finset.card_bij (fun (H : Finset (Fin n)) _ ↦ H \ T) ?_ ?_ ?_
  · intro H hH; rw [fourHyperedgesAtPair, Finset.mem_filter, Finset.mem_powersetCard] at hH
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
      Finset.Subset.rfl,
      by rw [Finset.card_sdiff, Finset.inter_comm, hH.2, hH.1.2, e₀.card_toFinset]⟩
  · intro H₁ h₁ H₂ h₂ heq; rw [fourHyperedgesAtPair, Finset.mem_filter] at h₁ h₂
    ext x; by_cases hx : x ∈ T
    · simpa [hx] using congrArg (x ∈ ·) (h₁.2.trans h₂.2.symm)
    · simpa [hx] using congrArg (x ∈ ·) heq
  · intro S hS; rw [Finset.mem_powersetCard] at hS
    have hdisjST : Disjoint S T := disjoint_sdiff_self_left.mono_left hS.1
    have hdisjeS : Disjoint e₀.toFinset S := hdisjST.symm.mono_left he₀
    refine ⟨e₀.toFinset ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisjeS, e₀.card_toFinset,
        hS.2]⟩, ?_⟩, ?_⟩
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr he₀,
        Finset.disjoint_iff_inter_eq_empty.mp hdisjST, Finset.union_empty]
    · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr he₀,
        Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hdisjST]

private lemma count_ofFinset {n : ℕ} (S : Finset (Finset (Fin n)))
    (hS : ∀ H ∈ S, 2 ≤ H.card) (H : Finset (Fin n)) :
    (HypergraphM.ofFinset S hS).edges.count H = if H ∈ S then 1 else 0 := by
  classical
  rw [HypergraphM.ofFinset_edges]
  by_cases hH : H ∈ S
  · simp [hH, Multiset.count_eq_one_of_mem S.nodup hH]
  · simp [hH]

private lemma completeUniform_four_eq_add {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 3)
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_surj : ∀ e' : EdgePair n, e'.toFinset ⊆ T → ∃ j : Fin 3, e j = e')
    (hT4 : ∀ H ∈ fourHyperedgesThroughT n T, 2 ≤ H.card)
    (hP4 : ∀ j, ∀ H ∈ fourHyperedgesAtPair n T (e j), 2 ≤ H.card)
    (hR4 : ∀ H ∈ fourHyperedgesRest n T, 2 ≤ H.card) :
    HypergraphM.completeUniform n 4 (by norm_num) =
      (HypergraphM.ofFinset (fourHyperedgesThroughT n T) hT4).add
        ((HypergraphM.ofFinset (fourHyperedgesAtPair n T (e 0)) (hP4 0)).add
          ((HypergraphM.ofFinset (fourHyperedgesAtPair n T (e 1)) (hP4 1)).add
            ((HypergraphM.ofFinset (fourHyperedgesAtPair n T (e 2)) (hP4 2)).add
              (HypergraphM.ofFinset (fourHyperedgesRest n T) hR4)))) := by
  classical
  ext H
  simp only [HypergraphM.completeUniform_def, HypergraphM.add_edges, Multiset.count_add,
    count_ofFinset]
  by_cases hH : H ∈ (Finset.univ : Finset (Fin n)).powersetCard 4
  · have hle : (H ∩ T).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq hT
    rcases lt_or_eq_of_le hle with hlt | h3
    · have hnT : ¬ T ⊆ H := fun h ↦ by have := Finset.inter_eq_right.mpr h ▸ hT; omega
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt2 | h2
      · have hnP : ∀ j, H ∩ T ≠ (e j).toFinset := fun j heq ↦ by
          have := heq ▸ (e j).card_toFinset; omega
        simp [fourHyperedgesThroughT, fourHyperedgesAtPair, fourHyperedgesRest,
          hH, Nat.lt_succ_iff.mp hlt2, hnT, hnP 0, hnP 1, hnP 2]
      · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h2
        obtain ⟨j, hj⟩ := he_surj (EdgePair.mk' huv)
          (by rw [EdgePair.toFinset_mk', ← huv_eq]; exact Finset.inter_subset_right)
        have hinter : H ∩ T = (e j).toFinset := by rw [hj, EdgePair.toFinset_mk', ← huv_eq]
        fin_cases j <;>
          simp [fourHyperedgesThroughT, fourHyperedgesAtPair, fourHyperedgesRest, hH, hnT,
            hinter, EdgePair.toFinset_injective.eq_iff, he_inj.eq_iff, (e _).card_toFinset]
    · have heq : H ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hsub : T ⊆ H := heq ▸ Finset.inter_subset_left
      have hnP : ∀ j, T ≠ (e j).toFinset := fun j h ↦ by
        have := h ▸ (e j).card_toFinset; omega
      simp [fourHyperedgesThroughT, fourHyperedgesAtPair, fourHyperedgesRest,
        hH, hsub, hT, hnP 0, hnP 1, hnP 2]
  · simp [fourHyperedgesThroughT, fourHyperedgesAtPair, fourHyperedgesRest, hH]

/-! ### 4. Step laws, `unionConv` identities, and Markov chain correspondence -/

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction with
  | empty => simp [Measure.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

private noncomputable def repeatUnionConv (ν : Measure (Finset (Fin 3))) :
    ℕ → Measure (Finset (Fin 3))
  | 0 => Measure.dirac ∅
  | m + 1 => unionConv ν (repeatUnionConv ν m)

private instance isProbabilityMeasure_repeatUnionConv (ν : Measure (Finset (Fin 3)))
    [IsProbabilityMeasure ν] : ∀ m : ℕ, IsProbabilityMeasure (repeatUnionConv ν m)
  | 0 => by rw [repeatUnionConv]; infer_instance
  | m + 1 => by
    rw [repeatUnionConv]; have := isProbabilityMeasure_repeatUnionConv ν m; infer_instance

private lemma repeatUnionConv_dirac_empty (m : ℕ) :
    repeatUnionConv (Measure.dirac ∅) m = Measure.dirac ∅ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatUnionConv, ih, unionConv_dirac_empty_left]

private lemma map_activePairs_binomialMultigraph_ofFinset_const {n : ℕ} (p : I)
    (e : Fin 3 → EdgePair n) (ν : Measure (Finset (Fin 3)))
    (S : Finset (Finset (Fin n))) (hS : ∀ H ∈ S, 2 ≤ H.card)
    (hstep : ∀ H ∈ S, (HypergraphM.hyperedgeTrialLaw p H).map (activePairs e) = ν) :
    (HypergraphM.binomialMultigraph p (HypergraphM.ofFinset S hS)).map (activePairs e) =
      repeatUnionConv ν S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [show HypergraphM.ofFinset (∅ : Finset (Finset (Fin n))) hS = HypergraphM.empty n by
        ext; simp, HypergraphM.binomialMultigraph_empty,
      Measure.map_dirac' Measurable.of_discrete (Multigraph.empty n),
      activePairs_empty, Finset.card_empty, repeatUnionConv]
  | @insert H S hHS ih =>
    have hS' : ∀ H' ∈ S, 2 ≤ H'.card := fun H' hH' ↦ hS H' (Finset.mem_insert_of_mem hH')
    have hcons : HypergraphM.ofFinset (insert H S) hS =
        (HypergraphM.ofFinset S hS').cons H (hS H (Finset.mem_insert_self _ _)) := by
      ext H'; simp [HypergraphM.ofFinset_edges, HypergraphM.cons_edges,
        Finset.insert_val_of_notMem hHS]
    have := HypergraphM.isProbabilityMeasure_hyperedgeTrialLaw p
      (hS H (Finset.mem_insert_self _ _))
    rw [hcons, HypergraphM.binomialMultigraph_cons, map_activePairs_multigraphConv,
      hstep H (Finset.mem_insert_self _ _),
      ih hS' (fun H' hH' ↦ hstep H' (Finset.mem_insert_of_mem hH')),
      Finset.card_insert_of_notMem hHS, repeatUnionConv]

private noncomputable def bernoulliSubsetLaw (q : I) (A : Finset (Fin 3)) :
    Measure (Finset (Fin 3)) :=
  ENNReal.ofReal (1 - (q : ℝ)) • Measure.dirac ∅ + ENNReal.ofReal (q : ℝ) • Measure.dirac A

private instance isProbabilityMeasure_bernoulliSubsetLaw (q : I) (A : Finset (Fin 3)) :
    IsProbabilityMeasure (bernoulliSubsetLaw q A) := by
  refine ⟨?_⟩
  simp only [bernoulliSubsetLaw, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr q.2.2) q.2.1, sub_add_cancel, ENNReal.ofReal_one]

private lemma unionConv_bernoulliSubsetLaw_same (q₁ q₂ : I) (A : Finset (Fin 3)) :
    unionConv (bernoulliSubsetLaw q₁ A) (bernoulliSubsetLaw q₂ A) =
      bernoulliSubsetLaw ⟨1 - (1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)),
        sub_nonneg.mpr <| le_trans
          (mul_le_of_le_one_left (sub_nonneg.mpr q₂.2.2) (sub_le_self 1 q₁.2.1))
          (sub_le_self 1 q₂.2.1),
        sub_le_self 1 (mul_nonneg (sub_nonneg.mpr q₁.2.2) (sub_nonneg.mpr q₂.2.2))⟩ A := by
  ext U _
  have h1 : 0 ≤ 1 - (q₁ : ℝ) := sub_nonneg.mpr q₁.2.2
  have h2 : 0 ≤ 1 - (q₂ : ℝ) := sub_nonneg.mpr q₂.2.2
  have hd (B : Finset (Fin 3)) (hB : A ∪ B = A) :
      Measure.dirac B {C | A ∪ C ∈ U} = Measure.dirac A U := by
    simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator,
      Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp_all
  rw [bernoulliSubsetLaw, unionConv_add_left, unionConv_smul_left, unionConv_smul_left,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, unionConv_dirac_left,
    unionConv_dirac_left]
  simp only [bernoulliSubsetLaw, add_apply, smul_apply, smul_eq_mul, Finset.empty_union,
    Set.ofPred_mem_eq, hd ∅ (Finset.union_empty A), hd A (Finset.union_self A), mul_add,
    ← mul_assoc, add_assoc, ← add_mul]
  congr 1
  · congr 1; rw [← ENNReal.ofReal_mul h1]; congr 1; ring
  · congr 1
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul q₁.2.1, ← ENNReal.ofReal_mul q₁.2.1,
      ← add_assoc, ← ENNReal.ofReal_add (mul_nonneg h1 q₂.2.1) (mul_nonneg q₁.2.1 h2),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h1 q₂.2.1) (mul_nonneg q₁.2.1 h2))
        (mul_nonneg q₁.2.1 q₂.2.1)]; congr 1; ring

private noncomputable def binGeOne (m : ℕ) (q : I) : I :=
  ⟨1 - (1 - (q : ℝ)) ^ m,
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.2.2) (sub_le_self 1 q.2.1)),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr q.2.2) m)⟩

private lemma coe_binGeOne_eq_binomial_real_Ici_one (m : ℕ) (q : I) :
    ((binGeOne m q : I) : ℝ) = (ProbabilityTheory.binomial m q).real (Set.Ici 1) := by
  rw [show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
    probReal_compl_eq_one_sub (measurableSet_singleton 0),
    ProbabilityTheory.binomial_real_singleton]; simp [binGeOne]

private lemma repeatUnionConv_bernoulliSubsetLaw (q : I) (A : Finset (Fin 3)) (m : ℕ) :
    repeatUnionConv (bernoulliSubsetLaw q A) m = bernoulliSubsetLaw (binGeOne m q) A := by
  induction m with
  | zero => rw [repeatUnionConv, bernoulliSubsetLaw, binGeOne]; simp
  | succ m ih =>
    rw [repeatUnionConv, ih, unionConv_bernoulliSubsetLaw_same]
    congr 1; apply Subtype.ext
    change 1 - (1 - (q : ℝ)) * (1 - (1 - (1 - (q : ℝ)) ^ m)) = 1 - (1 - (q : ℝ)) ^ (m + 1)
    rw [pow_succ']; ring

private noncomputable def atPairsLaw (q : I) : Measure (Finset (Fin 3)) :=
  unionConv (bernoulliSubsetLaw q {0})
    (unionConv (bernoulliSubsetLaw q {1}) (bernoulliSubsetLaw q {2}))

private instance isProbabilityMeasure_atPairsLaw (q : I) :
    IsProbabilityMeasure (atPairsLaw q) := by rw [atPairsLaw]; infer_instance

private lemma unionConv_bernoulliSubsetLaw_superset (q : I) (j : Fin 3)
    (T₀ : Finset (Fin 3)) (hj : j ∉ T₀) (ρ : Measure (Finset (Fin 3)))
    (hρ : ∀ D : Finset (Fin 3), ρ {B | D ⊆ B} =
      if D ⊆ T₀ then ENNReal.ofReal ((q : ℝ) ^ D.card) else 0) :
    ∀ D : Finset (Fin 3), unionConv (bernoulliSubsetLaw q {j}) ρ {B | D ⊆ B} =
      if D ⊆ insert j T₀ then ENNReal.ofReal ((q : ℝ) ^ D.card) else 0 := by
  intro D
  rw [bernoulliSubsetLaw, unionConv_add_left, unionConv_smul_left, unionConv_smul_left,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, unionConv_dirac_left,
    unionConv_dirac_left, show {B : Finset (Fin 3) | ∅ ∪ B ∈ {B' | D ⊆ B'}} = {B | D ⊆ B} by
      ext B; simp, show {B : Finset (Fin 3) | {j} ∪ B ∈ {B' | D ⊆ B'}} = {B | D.erase j ⊆ B} by
      ext B; simp [Finset.subset_insert_iff], hρ D, hρ (D.erase j)]
  by_cases hsub : D ⊆ insert j T₀
  · have herase : D.erase j ⊆ T₀ := Finset.subset_insert_iff.mp hsub
    simp only [hsub, herase, ↓reduceIte]
    by_cases hjD : j ∈ D
    · simp only [show ¬ D ⊆ T₀ from fun h ↦ hj (h hjD), ↓reduceIte, mul_zero, zero_add]
      rw [← ENNReal.ofReal_mul q.2.1, ← pow_succ', Finset.card_erase_add_one hjD]
    · simp only [Finset.erase_eq_of_notMem hjD, show D ⊆ T₀ from
        Finset.erase_eq_of_notMem hjD ▸ herase, ↓reduceIte, ← add_mul,
        ← ENNReal.ofReal_add (sub_nonneg.mpr q.2.2) q.2.1, sub_add_cancel, ENNReal.ofReal_one,
        one_mul]
  · simp [hsub, show ¬ D ⊆ T₀ from fun h ↦ hsub (h.trans (Finset.subset_insert j T₀)),
      show ¬ D.erase j ⊆ T₀ from fun h ↦ hsub (Finset.subset_insert_iff.mpr h)]

private lemma atPairsLaw_superset (q : I) (D : Finset (Fin 3)) :
    atPairsLaw q {B : Finset (Fin 3) | D ⊆ B} = ENNReal.ofReal ((q : ℝ) ^ D.card) := by
  have hbase : ∀ E : Finset (Fin 3), (Measure.dirac (∅ : Finset (Fin 3))) {B | E ⊆ B} =
      if E ⊆ ∅ then ENNReal.ofReal ((q : ℝ) ^ E.card) else 0 := fun E ↦ by
    by_cases hE : E ⊆ ∅
    · rw [Finset.subset_empty.mp hE]; simp
    · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hE]; simp [hE]
  have h2 : ∀ E : Finset (Fin 3), (bernoulliSubsetLaw q {2}) {B | E ⊆ B} =
      if E ⊆ {2} then ENNReal.ofReal ((q : ℝ) ^ E.card) else 0 := by
    simpa [unionConv_comm, unionConv_dirac_empty_left] using
      unionConv_bernoulliSubsetLaw_superset q 2 ∅ (by simp) (Measure.dirac ∅) hbase
  have h012 := unionConv_bernoulliSubsetLaw_superset q 0 ({1, 2} : Finset (Fin 3)) (by decide) _
    (unionConv_bernoulliSubsetLaw_superset q 1 {2} (by decide) _ h2)
  rw [atPairsLaw, h012 D, show insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = Finset.univ by
    decide]; simp

private noncomputable def throughTStepLaw (p : I) : Measure (Finset (Fin 3)) :=
  ENNReal.ofReal (1 - (p : ℝ) / 2) • Measure.dirac ∅ +
    ENNReal.ofReal ((p : ℝ) / 6) • ∑ k : Fin 3, Measure.dirac {k}

private instance isProbabilityMeasure_throughTStepLaw (p : I) :
    IsProbabilityMeasure (throughTStepLaw p) := by
  refine ⟨?_⟩
  simp only [throughTStepLaw, add_apply, smul_apply, _root_.sum_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast 3, ← ENNReal.ofReal_mul (by linarith [p.2.1]),
    ← ENNReal.ofReal_add (by linarith [p.2.2]) (by linarith [p.2.1]), ← ENNReal.ofReal_one]
  congr 1; ring

private lemma measureReal_finset_three_eq_sum (μ : Measure (Finset (Fin 3)))
    [IsFiniteMeasure μ] (P : Finset (Fin 3) → Prop) [DecidablePred P] :
    μ.real {S | P S} = ∑ S : Finset (Fin 3), if P S then μ.real {S} else 0 := by
  have hμ : μ {S | P S} = ∑ S : Finset (Fin 3), if P S then μ {S} else 0 := by
    rw [show {S : Finset (Fin 3) | P S} =
        ⋃ S ∈ Finset.univ.filter P, ({S} : Set (Finset (Fin 3))) by ext S; simp,
      measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
        (fun _ _ ↦ MeasurableSet.of_discrete), Finset.sum_filter]
  rw [measureReal_def, hμ, ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [measure_ne_top]]
  exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [measureReal_def]

private lemma sum_card_insert_eq (S : Finset (Fin 3)) (i : Fin 4) :
    ∑ k : Fin 3, (if (insert k S).card = (i : ℕ) then (1 : ℝ) else 0) =
      (if S.card = (i : ℕ) then (i : ℝ) else 0) +
        if 1 ≤ (i : ℕ) then (if S.card = (i : ℕ) - 1 then (4 - (i : ℝ)) else 0) else 0 := by
  have h : ∑ k : Fin 3, (if (insert k S).card = (i : ℕ) then (1 : ℕ) else 0) =
      (if S.card = (i : ℕ) then (i : ℕ) else 0) +
        if 1 ≤ (i : ℕ) then (if S.card = (i : ℕ) - 1 then (4 - (i : ℕ)) else 0) else 0 := by
    fin_cases i <;> revert S <;> decide
  simpa [Nat.cast_sub i.isLt.le, apply_ite ((↑) : ℕ → ℝ)] using congrArg ((↑) : ℕ → ℝ) h

private lemma throughTStepLaw_unionConv_real_card (p : I) (μ : Measure (Finset (Fin 3)))
    [IsFiniteMeasure μ] (i : Fin 4) :
    (unionConv (throughTStepLaw p) μ).real {S : Finset (Fin 3) | S.card = (i : ℕ)} =
      (1 - (p : ℝ) / 2 + (i : ℝ) * ((p : ℝ) / 6)) *
          μ.real {S : Finset (Fin 3) | S.card = (i : ℕ)} +
        (if 1 ≤ (i : ℕ) then ((4 - (i : ℝ)) * ((p : ℝ) / 6)) *
          μ.real {S : Finset (Fin 3) | S.card = (i : ℕ) - 1} else 0) := by
  have hreal : (unionConv (throughTStepLaw p) μ).real {S | S.card = (i : ℕ)} =
      (1 - (p : ℝ) / 2) * μ.real {S | S.card = (i : ℕ)} +
        ((p : ℝ) / 6) * ∑ k : Fin 3, μ.real {S | (insert k S).card = (i : ℕ)} := by
    rw [measureReal_def, throughTStepLaw, unionConv_add_left, unionConv_smul_left,
      unionConv_smul_left, unionConv_dirac_empty_left, unionConv_sum_left]
    simp only [add_apply, smul_apply, _root_.sum_apply, smul_eq_mul, unionConv_dirac_left,
      Finset.singleton_union, Set.mem_ofPred_eq]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [p.2.2]),
      ENNReal.toReal_ofReal (by linarith [p.2.1]),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
  have hsum : ∑ k : Fin 3, μ.real {S | (insert k S).card = (i : ℕ)} =
      (i : ℝ) * μ.real {S | S.card = (i : ℕ)} +
        (if 1 ≤ (i : ℕ) then (4 - (i : ℝ)) * μ.real {S | S.card = (i : ℕ) - 1} else 0) := by
    simp_rw [measureReal_finset_three_eq_sum μ (fun S ↦ (insert _ S).card = (i : ℕ))]
    rw [Finset.sum_comm, measureReal_finset_three_eq_sum μ (fun S ↦ S.card = (i : ℕ)),
      measureReal_finset_three_eq_sum μ (fun S ↦ S.card = (i : ℕ) - 1)]
    have hS (S : Finset (Fin 3)) :
        (∑ k : Fin 3, if (insert k S).card = (i : ℕ) then μ.real {S} else 0) =
          μ.real {S} * ((if S.card = (i : ℕ) then (i : ℝ) else 0) +
            if 1 ≤ (i : ℕ) then (if S.card = (i : ℕ) - 1 then 4 - (i : ℝ) else 0) else 0) := by
      rw [← sum_card_insert_eq S i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    simp_rw [hS, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
    · by_cases hi : 1 ≤ (i : ℕ)
      · simp only [hi, ↓reduceIte]; exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
      · simp only [hi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hreal, hsum]; split_ifs <;> ring

private lemma throughTMeasure_real_card_eq (p : I) (t : ℕ) (i : Fin 4) :
    (repeatUnionConv (throughTStepLaw p) t).real {S : Finset (Fin 3) | S.card = (i : ℕ)} =
      (((triangleFourMatrix p ^ t) 0 i : ℝ≥0) : ℝ) := by
  induction t generalizing i with
  | zero =>
    rw [repeatUnionConv, pow_zero, measureReal_def]
    fin_cases i <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Matrix.one_apply]
  | succ t ih =>
    have ih' : ∀ k : ℕ, (hk : k < 4) →
        (repeatUnionConv (throughTStepLaw p) t).real {S : Finset (Fin 3) | S.card = k} =
          (((triangleFourMatrix p ^ t) 0 ⟨k, hk⟩ : ℝ≥0) : ℝ) := fun k hk ↦ ih ⟨k, hk⟩
    have hz := @triangleFourMatrix_zero_of p
    rw [repeatUnionConv, throughTStepLaw_unionConv_real_card, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_four]
    push_cast; fin_cases i <;> dsimp
    · rw [ih' 0 (by decide), coe_triangleFourMatrix_0_0, hz (by decide) (by decide),
        hz (by decide) (by decide), triangleFourMatrix_three_ne_eq_zero p (by decide)]; simp; ring
    · rw [ih' 0 (by decide), ih' 1 (by decide), coe_triangleFourMatrix_0_1,
        coe_triangleFourMatrix_1_1, hz (by decide) (by decide),
        triangleFourMatrix_three_ne_eq_zero p (by decide)]; simp; ring
    · rw [ih' 1 (by decide), ih' 2 (by decide), hz (by decide) (by decide),
        coe_triangleFourMatrix_1_2, coe_triangleFourMatrix_2_2,
        triangleFourMatrix_three_ne_eq_zero p (by decide)]; simp; ring
    · rw [ih' 2 (by decide), ih' 3 (by decide), hz (by decide) (by decide),
        hz (by decide) (by decide), coe_triangleFourMatrix_2_3, triangleFourMatrix_3_3]
      simp; ring

private lemma unionConv_throughT_atPairsLaw_real_univ (p q : I) (t : ℕ) :
    (unionConv (repeatUnionConv (throughTStepLaw p) t) (atPairsLaw q)).real {Finset.univ} =
      (1 - ∑ i : Fin 3, (((triangleFourMatrix p ^ t) 0 i.castSucc : ℝ≥0) : ℝ)) +
        ∑ i : Fin 3, (((triangleFourMatrix p ^ t) 0 i.castSucc : ℝ≥0) : ℝ) *
          (q : ℝ) ^ (3 - (i : ℕ)) := by
  let μ := repeatUnionConv (throughTStepLaw p) t
  have hreal : (unionConv μ (atPairsLaw q)).real {Finset.univ} =
      ∑ S : Finset (Fin 3), μ.real {S} * (q : ℝ) ^ (3 - S.card) := by
    rw [measureReal_def, unionConv, Measure.map_apply Measurable.of_discrete
        MeasurableSet.of_discrete, Measure.prod_apply MeasurableSet.of_discrete,
      lintegral_fintype, ENNReal.toReal_sum fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [show Prod.mk S ⁻¹' ((fun x : Finset (Fin 3) × Finset (Fin 3) ↦ x.1 ∪ x.2) ⁻¹'
        {Finset.univ}) = {B : Finset (Fin 3) | Finset.univ \ S ⊆ B} by
      ext B; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Finset.ext_iff, Finset.mem_union, Finset.mem_univ, iff_true, Finset.subset_iff,
        Finset.mem_sdiff, true_and]
      exact ⟨fun h x hx ↦ (h x).resolve_left hx, fun h x ↦ or_iff_not_imp_left.mpr fun hx ↦ h hx⟩,
      mul_comm, atPairsLaw_superset, ENNReal.toReal_mul, measureReal_def,
      ENNReal.toReal_ofReal (pow_nonneg q.2.1 _), Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let g : Finset (Fin 3) → Fin 4 := fun S ↦
    ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin 3))⟩
  have hgroup (i : Fin 4) :
      (∑ S ∈ Finset.univ with g S = i, μ.real {S} * (q : ℝ) ^ (3 - S.card)) =
        (((triangleFourMatrix p ^ t) 0 i : ℝ≥0) : ℝ) * (q : ℝ) ^ (3 - (i : ℕ)) := by
    rw [show Finset.univ.filter (fun S ↦ g S = i) =
        Finset.univ.filter (fun S : Finset (Fin 3) ↦ S.card = (i : ℕ)) by
        ext S; simp [g, Fin.ext_iff],
      Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]), ← Finset.sum_mul,
      Finset.sum_filter, ← measureReal_finset_three_eq_sum μ (fun S ↦ S.card = (i : ℕ)),
      throughTMeasure_real_card_eq p t i]
  rw [hreal, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin 4))) (fun _ _ ↦ Finset.mem_univ _)
      (fun S ↦ μ.real {S} * (q : ℝ) ^ (3 - S.card)),
    Finset.sum_congr rfl fun i _ ↦ hgroup i, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc]
  rw [show (Fin.last 3 : Fin 4) = 3 from rfl, coe_triangleFourMatrix_pow_three]; ring

private lemma inv_six_eq_ofReal : ((6 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
  rw [← ENNReal.ofReal_natCast 6, ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

private lemma map_activePairs_pairTrialLaw_of_eq {n : ℕ} (p : I) {e : Fin 3 → EdgePair n}
    (he : Function.Injective e) (j : Fin 3) :
    (HypergraphM.pairTrialLaw p (e j)).map (activePairs e) =
      ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac ∅ +
        ENNReal.ofReal (p : ℝ) • Measure.dirac {j} := by
  rw [HypergraphM.pairTrialLaw_def, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
    activePairs_empty, activePairs_singleEdge_of_eq he j]

private lemma map_activePairs_pairTrialLaw_of_ne {n : ℕ} (p : I) {e : Fin 3 → EdgePair n}
    {e' : EdgePair n} (hne : ∀ j : Fin 3, e j ≠ e') :
    (HypergraphM.pairTrialLaw p e').map (activePairs e) = Measure.dirac ∅ := by
  rw [HypergraphM.pairTrialLaw_def, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
    activePairs_empty, activePairs_singleEdge_of_ne hne, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2) p.2.1, sub_add_cancel, ENNReal.ofReal_one,
    one_smul]

private lemma map_activePairs_hyperedgeTrialLaw_rest {n : ℕ} (p : I) {T H : Finset (Fin n)}
    {e : Fin 3 → EdgePair n} (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T)
    (hH : H ∈ fourHyperedgesRest n T) :
    (HypergraphM.hyperedgeTrialLaw p H).map (activePairs e) = Measure.dirac ∅ := by
  rw [fourHyperedgesRest, Finset.mem_filter, Finset.mem_powersetCard] at hH
  have hH2 : 2 ≤ H.card := by omega
  have hterm : ∀ e' ∈ HypergraphM.doubletons H,
      (HypergraphM.pairTrialLaw p e').map (activePairs e) = Measure.dirac ∅ := fun e' he' ↦
    map_activePairs_pairTrialLaw_of_ne p fun j heq ↦ by
      have := (e j).card_toFinset ▸ Finset.card_le_card
        (Finset.subset_inter (heq ▸ (HypergraphM.mem_doubletons H e').mp he') (he_sub j)); omega
  rw [HypergraphM.hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH2,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    map_finset_sum_measure _ _ Measurable.of_discrete, Finset.sum_congr rfl hterm,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, HypergraphM.card_doubletons,
    ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.choose_pos hH2).ne')
      (ENNReal.natCast_ne_top _), one_smul]

private lemma map_activePairs_hyperedgeTrialLaw_atPair {n : ℕ} (p : I) {T H : Finset (Fin n)}
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_sub : ∀ k : Fin 3, (e k).toFinset ⊆ T) {j : Fin 3}
    (hH : H ∈ fourHyperedgesAtPair n T (e j)) :
    (HypergraphM.hyperedgeTrialLaw p H).map (activePairs e) =
      bernoulliSubsetLaw (pDivSix p) {j} := by
  rw [fourHyperedgesAtPair, Finset.mem_filter, Finset.mem_powersetCard] at hH
  have hH2 : 2 ≤ H.card := by omega
  have hej : e j ∈ HypergraphM.doubletons H :=
    (HypergraphM.mem_doubletons H (e j)).mpr (hH.2 ▸ Finset.inter_subset_left)
  have hdbl : (HypergraphM.doubletons H).card = 6 := by
    rw [HypergraphM.card_doubletons, hH.1.2]; rfl
  have hrest : ∀ e' ∈ (HypergraphM.doubletons H).erase (e j),
      (HypergraphM.pairTrialLaw p e').map (activePairs e) = Measure.dirac ∅ := fun e' he' ↦
    map_activePairs_pairTrialLaw_of_ne p fun k heq ↦ by
      have hksub : (e k).toFinset ⊆ H ∩ T := Finset.subset_inter
        (heq ▸ (HypergraphM.mem_doubletons H e').mp (Finset.mem_of_mem_erase he')) (he_sub k)
      rw [hH.2] at hksub
      exact Finset.ne_of_mem_erase he'
        (heq ▸ EdgePair.toFinset_injective (Finset.eq_of_subset_of_card_le hksub (by simp)))
  rw [HypergraphM.hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH2,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    map_finset_sum_measure _ _ Measurable.of_discrete, hdbl,
    ← Finset.add_sum_erase _ _ hej, map_activePairs_pairTrialLaw_of_eq p he_inj j,
    Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hej, hdbl,
    show 6 - 1 = 5 by decide]
  ext U _; simp only [bernoulliSubsetLaw, coe_pDivSix, add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, inv_six_eq_ofReal, show ((5 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
    mul_add, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), add_right_comm _ _ (ENNReal.ofReal (1 / 6 * 5) * _),
    ← add_mul, ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (sub_nonneg.mpr p.2.2))
      (by norm_num)]; congr 1 <;> (congr 2; ring)

private lemma map_activePairs_hyperedgeTrialLaw_throughT {n : ℕ} (p : I) {T H : Finset (Fin n)}
    {e : Fin 3 → EdgePair n} (he_inj : Function.Injective e)
    (he_sub : ∀ j : Fin 3, (e j).toFinset ⊆ T) (hH : H ∈ fourHyperedgesThroughT n T) :
    (HypergraphM.hyperedgeTrialLaw p H).map (activePairs e) = throughTStepLaw p := by
  rw [fourHyperedgesThroughT, Finset.mem_filter, Finset.mem_powersetCard] at hH
  have hH2 : 2 ≤ H.card := by omega
  have hdbl : (HypergraphM.doubletons H).card = 6 := by
    rw [HypergraphM.card_doubletons, hH.1.2]; rfl
  have himg : (Finset.univ : Finset (Fin 3)).image e ⊆ HypergraphM.doubletons H := by
    intro e' he'; rcases Finset.mem_image.mp he' with ⟨j, _, rfl⟩
    exact (HypergraphM.mem_doubletons H (e j)).mpr ((he_sub j).trans hH.2)
  have hrest : ∀ e' ∈ HypergraphM.doubletons H \ (Finset.univ : Finset (Fin 3)).image e,
      (HypergraphM.pairTrialLaw p e').map (activePairs e) = Measure.dirac ∅ := fun e' he' ↦
    map_activePairs_pairTrialLaw_of_ne p fun j hj ↦
      (Finset.mem_sdiff.mp he').2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  rw [HypergraphM.hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH2,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    map_finset_sum_measure _ _ Measurable.of_discrete, hdbl,
    ← Finset.sum_sdiff himg, Finset.sum_image (fun a _ b _ h ↦ he_inj h),
    Finset.sum_congr rfl hrest, Finset.sum_const,
    show (HypergraphM.doubletons H \ (Finset.univ : Finset (Fin 3)).image e).card = 3 by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg, hdbl,
        Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]]
  simp_rw [map_activePairs_pairTrialLaw_of_eq p he_inj]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum]
  ext U _; simp only [throughTStepLaw, add_apply, smul_apply, _root_.sum_apply, smul_eq_mul,
    nsmul_eq_mul, inv_six_eq_ofReal, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    mul_add, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← add_assoc, ← add_mul,
    ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (sub_nonneg.mpr p.2.2))]
  congr 1 <;> (congr 2; ring)

/-! ### 5. Main theorems: single-triplet probability and expected triangle count -/

namespace HypergraphM

/-- Exact probability that a fixed triplet `T : Finset (Fin n)` with `T.card = 3` forms a
triangle in `G ~ G(n, p; binom([n], 4))`. -/
theorem binomialMultigraph_real_hasTriangleAt (n : ℕ) (p : I) {T : Finset (Fin n)}
    (hT : T.card = 3) :
    (binomialMultigraph p (completeUniform n 4 (by norm_num))).real {G | G.HasTriangleAt T} =
      (1 - ∑ i : Fin 3, (((triangleFourMatrix p ^ (n - 3)) 0 i.castSucc : ℝ≥0) : ℝ)) +
        ∑ i : Fin 3, (((triangleFourMatrix p ^ (n - 3)) 0 i.castSucc : ℝ≥0) : ℝ) *
          ((ProbabilityTheory.binomial ((n - 3).choose 2) (pDivSix p)).real
            (Set.Ici 1)) ^ (3 - (i : ℕ)) := by
  obtain ⟨e, he_inj, he_sub, he_surj, he_tri⟩ := exists_edgePairs_of_card_three hT
  have hge2 : ∀ S ⊆ (Finset.univ : Finset (Fin n)).powersetCard 4, ∀ H ∈ S, 2 ≤ H.card :=
    fun S hS H hH ↦ by rw [(Finset.mem_powersetCard.mp (hS hH)).2]; norm_num
  have hsubP : ∀ j, ∀ H ∈ fourHyperedgesAtPair n T (e j), 2 ≤ H.card :=
    fun j ↦ hge2 _ (Finset.filter_subset _ _)
  have hpair (j : Fin 3) :
      (binomialMultigraph p (ofFinset (fourHyperedgesAtPair n T (e j)) (hsubP j))).map
        (activePairs e) = bernoulliSubsetLaw (binGeOne ((n - 3).choose 2) (pDivSix p)) {j} := by
    rw [map_activePairs_binomialMultigraph_ofFinset_const p e _ _ _
        (fun H hH ↦ map_activePairs_hyperedgeTrialLaw_atPair p he_inj he_sub hH),
      card_fourHyperedgesAtPair hT (he_sub j), repeatUnionConv_bernoulliSubsetLaw]
  have hmap : (binomialMultigraph p (completeUniform n 4 (by norm_num))).map (activePairs e) =
      unionConv (repeatUnionConv (throughTStepLaw p) (n - 3))
        (atPairsLaw (binGeOne ((n - 3).choose 2) (pDivSix p))) := by
    rw [completeUniform_four_eq_add hT he_inj he_surj (hge2 _ (Finset.filter_subset _ _))
        hsubP (hge2 _ (Finset.filter_subset _ _)),
      binomialMultigraph_add, binomialMultigraph_add, binomialMultigraph_add,
      binomialMultigraph_add, map_activePairs_multigraphConv, map_activePairs_multigraphConv,
      map_activePairs_multigraphConv, map_activePairs_multigraphConv,
      map_activePairs_binomialMultigraph_ofFinset_const p e (throughTStepLaw p) _ _
        (fun H hH ↦ map_activePairs_hyperedgeTrialLaw_throughT p he_inj he_sub hH),
      card_fourHyperedgesThroughT hT,
      map_activePairs_binomialMultigraph_ofFinset_const p e (Measure.dirac ∅) _ _
        (fun H hH ↦ map_activePairs_hyperedgeTrialLaw_rest p he_sub hH),
      repeatUnionConv_dirac_empty, hpair 0, hpair 1, hpair 2,
      unionConv_comm _ (Measure.dirac ∅), unionConv_dirac_empty_left]; rfl
  rw [show {G : Multigraph n | G.HasTriangleAt T} = activePairs e ⁻¹' {Finset.univ} by
      ext G; exact he_tri G, measureReal_def, ← Measure.map_apply Measurable.of_discrete
      (measurableSet_singleton Finset.univ), ← measureReal_def, hmap,
    unionConv_throughT_atPairsLaw_real_univ, coe_binGeOne_eq_binomial_real_Ici_one]

end HypergraphM

/-- Expected number of triangles in `G(n, p; binom([n], 4))`:
$$\binom{n}{3}\left\{\left(1 - \sum_{i=0}^{2} p_{0i}^{(n-3)}\right) +
  \sum_{i=0}^{2} p_{0i}^{(n-3)} \Pr\left(\mathrm{Bin}\left(\binom{n-3}{2},
    \frac{p}{6}\right) \ge 1\right)^{3-i}\right\},$$
where $p_{0i}^{(n-3)}$ is the `(0, i)`-th entry of `(triangleFourMatrix p) ^ (n - 3)`. -/
theorem expected_triangleCount_completeUniform_four (n : ℕ) (p : I) :
    ∫ G, (G.triangleCount : ℝ) ∂(HypergraphM.binomialMultigraph p
        (HypergraphM.completeUniform n 4 (by norm_num))) =
      (n.choose 3 : ℝ) *
        ((1 - ∑ i : Fin 3, (((triangleFourMatrix p ^ (n - 3)) 0 i.castSucc : ℝ≥0) : ℝ)) +
          ∑ i : Fin 3, (((triangleFourMatrix p ^ (n - 3)) 0 i.castSucc : ℝ≥0) : ℝ) *
            ((ProbabilityTheory.binomial ((n - 3).choose 2) (pDivSix p)).real
              (Set.Ici 1)) ^ (3 - (i : ℕ))) := by
  classical
  have hfun (G : Multigraph n) : (G.triangleCount : ℝ) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        ({G' : Multigraph n | G'.HasTriangleAt T}).indicator (1 : Multigraph n → ℝ) G := by
    rw [Multigraph.triangleCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by by_cases hG : G.HasTriangleAt T <;> simp [hG]
  have hint : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
      Integrable (({G' : Multigraph n | G'.HasTriangleAt T}).indicator (1 : Multigraph n → ℝ))
        (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 4 (by norm_num))) :=
    fun _ _ ↦ (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  simp_rw [hfun]
  rw [integral_finsetSum _ hint, Finset.sum_congr rfl fun T hT ↦ by
      rw [integral_indicator_one MeasurableSet.of_discrete,
        HypergraphM.binomialMultigraph_real_hasTriangleAt n p (Finset.mem_powersetCard.mp hT).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Markov-chain marginal form of `expected_triangleCount_completeUniform_four`, expressing the
weights `p_{0i}^{(n-3)}` directly via `triangleFourChain p`. -/
theorem expected_triangleCount_completeUniform_four_eq_chain (n : ℕ) (p : I) :
    ∫ G, (G.triangleCount : ℝ) ∂(HypergraphM.binomialMultigraph p
        (HypergraphM.completeUniform n 4 (by norm_num))) =
      (n.choose 3 : ℝ) *
        ((1 - ∑ i : Fin 3, (triangleFourChain p).real {x | x (n - 3) = i.castSucc}) +
          ∑ i : Fin 3, (triangleFourChain p).real {x | x (n - 3) = i.castSucc} *
            ((ProbabilityTheory.binomial ((n - 3).choose 2) (pDivSix p)).real
              (Set.Ici 1)) ^ (3 - (i : ℕ))) := by
  rw [expected_triangleCount_completeUniform_four]; simp_rw [triangleFourChain_real_eval]

end Papers.arxiv_2401_00543
