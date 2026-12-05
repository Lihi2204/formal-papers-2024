module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.SubsetSum
public import Papers.arxiv_2410_21942.Unbounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Degenerate Witnesses

Concrete, non-degenerate joint-hypothesis witnesses instantiating every headline theorem and
counterexample of `arXiv:2410.21942` on intended-domain inputs (`d = 1, 2`, multi-element lists
and non-singleton finite sets, strictly positive targets), establishing joint non-vacuity under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-- Concrete 2D vector builder `(a, b) : Fin 2 → ℕ`. -/
def vec2 (a b : ℕ) : Fin 2 → ℕ :=
  ![a, b]

/-- Sample 4-element non-zero 2D list `[(1, 2), (2, 1), (3, 4), (4, 3)]`. -/
def sampleList2D : List (Fin 2 → ℕ) :=
  [vec2 1 2, vec2 2 1, vec2 3 4, vec2 4 3]

/-- Sample 4-element non-zero 1D list `[2, 3, 5, 7]`. -/
def sampleList1D : List ℕ :=
  [2, 3, 5, 7]

/-- Sample 3-element non-degenerate set `A ⊆ [0 .. 10]^2`. -/
def sampleFinsetA2D : Finset (Fin 2 → ℕ) :=
  {vec2 1 2, vec2 3 4, vec2 5 1}

/-- Sample 3-element non-degenerate set `B ⊆ [0 .. 10]^2`. -/
def sampleFinsetB2D : Finset (Fin 2 → ℕ) :=
  {vec2 2 1, vec2 4 3, vec2 1 6}

private theorem vec2_mem_box {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) : vec2 a b ∈ box 2 t := by
  refine mem_box_iff.2 fun i ↦ ?_
  fin_cases i <;> simp [vec2, ha, hb]

/-- Non-degenerate witness for Algorithm 1 (`bellmanAlg_eval` and `bellmanAlg_cost_le`) in `ℕ²`. -/
theorem witness_bellman_2d :
    evalProg (bellmanAlg 2 sampleList2D 10) =
      subsetSumsUpTo 2 (sampleList2D : Multiset (Fin 2 → ℕ)) 10 ∧
    costProg (sumsetWeightOf (lvConvCost 1)) (bellmanAlg 2 sampleList2D 10) ≤
      ((((subsetSumsUpTo 2 (sampleList2D : Multiset (Fin 2 → ℕ)) 10).card + 1) *
        sampleList2D.length : ℕ) : ℝ) :=
  ⟨bellmanAlg_eval 2 sampleList2D 10, bellmanAlg_cost_le 2 (lvConvCost 1) sampleList2D 10⟩

/-- Non-degenerate witness for Lemma 2.1 (`sumset_lower_bound_int` and `sumset_lower_bound_vec`)
with `K = 3` non-singleton sets in `ℤ` and `ℕ²`. -/
theorem witness_sumset_lower_bound :
    let A : Fin 3 → Finset ℤ := ![{-1, 2}, {0, 3, 5}, {1, 4}]
    let B : Fin 3 → Finset (Fin 2 → ℕ) :=
      ![{vec2 1 0, vec2 2 1}, {vec2 0 1, vec2 1 2}, {vec2 2 2, vec2 3 0}]
    (∑ i : Fin 3, (A i).card) ≤ (∑ i : Fin 3, A i).card + 3 - 1 ∧
    (∑ i : Fin 3, (B i).card) ≤ (∑ i : Fin 3, B i).card + 3 - 1 := by
  dsimp only
  refine ⟨sumset_lower_bound_int (K := 3) (by omega) _ fun i ↦ ?_,
    sumset_lower_bound_vec (d := 2) (K := 3) (by omega) _ fun i ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> simp

/-- Non-degenerate witness for Theorem 3.3 (`submultiplicativity_sumsets`) with `K = 3`
non-singleton sets in `ℕ²`. -/
theorem witness_submultiplicativity :
    let A : Fin 3 → Finset (Fin 2 → ℕ) :=
      ![{vec2 1 0, vec2 2 1}, {vec2 0 1, vec2 1 2}, {vec2 2 2, vec2 3 0}]
    ((semigroupSum A).card : ℝ) ≤
      (∏ i : Fin 3, ((semigroupSumErase A i).card : ℝ)) ^ (1 / ((2 : ℕ) : ℝ)) :=
  submultiplicativity_sumsets (n := 1) _

/-- Non-degenerate witness for Theorem 4.1(1) & 4.1(2) (`prefixSumset_det_theorem` and
`prefixSumset_lv_theorem`) in `ℕ²` with non-singleton `A, B ⊆ [0 .. 10]^2`. -/
theorem witness_prefixSumset_2d :
    let C := (sampleFinsetA2D + sampleFinsetB2D) ∩ box 2 10
    (prefixSumsetDetExec 2 1 2 sampleFinsetA2D sampleFinsetB2D 10).1 = some C ∧
    (prefixSumsetLvExec 2 1 sampleFinsetA2D sampleFinsetB2D 10).1 = some C := by
  dsimp only
  have hA : sampleFinsetA2D ⊆ box 2 10 := by
    intro v hv
    simp only [sampleFinsetA2D, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact vec2_mem_box (by omega) (by omega)
  have hB : sampleFinsetB2D ⊆ box 2 10 := by
    intro v hv
    simp only [sampleFinsetB2D, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact vec2_mem_box (by omega) (by omega)
  exact ⟨(prefixSumset_det_theorem 2 1 zero_le_one 2 sampleFinsetA2D sampleFinsetB2D 10 hA hB).1,
    (prefixSumset_lv_theorem 2 1 zero_le_one sampleFinsetA2D sampleFinsetB2D 10).1⟩

/-- Non-degenerate witness for the Reed–Solomon perfect hash family
(`Cslib.IsPerfectHashFamily`). -/
theorem witness_rsHashFamily_perfect :
    Cslib.IsPerfectHashFamily (rsHashFamily 8 3) 3 :=
  rsHashFamily_isPerfectHashFamily 8 3 3 le_rfl

/-- Non-degenerate witness for Lemma 4.2 (`largeItems_lv_theorem`) and Lemma 3.1
(`largeItems_1d_theorem`) on large items with `γ = 1/2` and `t = 10`. -/
theorem witness_largeItems :
    let XL2 : List (Fin 2 → ℕ) := [vec2 6 1, vec2 2 7, vec2 5 5]
    let Z2 : Finset (Fin 2 → ℕ) := {vec2 0 0, vec2 1 2, vec2 3 1}
    let XL1 : List ℕ := [5, 6, 8]
    let Z1 : Finset ℕ := {0, 2, 4}
    (largeItemsLvExec 2 1 (1 / 2) XL2 Z2 10).1 =
      (Z2 + subsetSumsUpTo 2 (XL2 : Multiset (Fin 2 → ℕ)) 10) ∩ box 2 10 ∧
    (largeItems1DLvExec 1 (1 / 2) XL1 Z1 10).1 =
      (Z1 + subsetSumsUpTo1D (XL1 : Multiset ℕ) 10) ∩ Finset.range 11 := by
  dsimp only
  have hZ2 : ({vec2 0 0, vec2 1 2, vec2 3 1} : Finset (Fin 2 → ℕ)) ⊆ box 2 10 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact vec2_mem_box (by omega) (by omega)
  have hXL2 : ∀ x ∈ ([vec2 6 1, vec2 2 7, vec2 5 5] : List (Fin 2 → ℕ)),
      ∃ i : Fin 2, (1 / 2 : ℝ) * (10 : ℝ) ≤ (x i : ℝ) ∧ 0 < x i := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by norm_num [vec2], by decide⟩
    · exact ⟨1, by norm_num [vec2], by decide⟩
    · exact ⟨0, by norm_num [vec2], by decide⟩
  have hZ1 : ∀ z ∈ ({0, 2, 4} : Finset ℕ), z ≤ 10 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    omega
  have hXL1 : ∀ x ∈ ([5, 6, 8] : List ℕ), (1 / 2 : ℝ) * (10 : ℝ) ≤ (x : ℝ) ∧ 0 < x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  exact ⟨(largeItems_lv_theorem 2 1 zero_le_one (1 / 2) (by norm_num) _ _ 10 hZ2 hXL2).1,
    (largeItems_1d_theorem 1 zero_le_one (1 / 2) (by norm_num) _ _ 10 hZ1 hXL1).1⟩

/-- Non-degenerate witness for Lemma 4.3 (`smallItems_highDim_prob`) and Lemma 3.2
(`smallItems_1d_prob`) with `K = 2`, `t = 64`, and 4 small non-zero items. -/
theorem witness_smallItems :
    let XS2 : List (Fin 2 → ℕ) := [vec2 1 1, vec2 2 1, vec2 1 2, vec2 2 2]
    let XS1 : List ℕ := [1, 2, 1, 2]
    let good2 : Set (Fin XS2.length → Fin 2) := {f |
      subsetSumsUpTo 2 (XS2 : Multiset (Fin 2 → ℕ)) 64 =
        (∑ k : Fin 2, subsetSumsUpTo 2
          (partitionPart XS2 f k : Multiset (Fin 2 → ℕ)) (smallTarget 2 64)) ∩ box 2 64}
    let good1 : Set (Fin XS1.length → Fin 2) := {f |
      subsetSumsUpTo1D (XS1 : Multiset ℕ) 64 =
        (∑ k : Fin 2, subsetSumsUpTo1D
          (partitionPart XS1 f k : Multiset ℕ) (smallTarget 2 64)) ∩ Finset.range 65}
    1 - Real.exp (-(2 : ℝ)) *
        ((subsetSumsUpTo 2 (XS2 : Multiset (Fin 2 → ℕ)) 64).card : ℝ) * (2 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin XS2.length → Fin 2)).toOuterMeasure
        good2).toReal ∧
    1 - Real.exp (-(2 : ℝ)) * ((subsetSumsUpTo1D (XS1 : Multiset ℕ) 64).card : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin XS1.length → Fin 2)).toOuterMeasure
        good1).toReal := by
  dsimp only
  have hXS2 : ∀ x ∈ ([vec2 1 1, vec2 2 1, vec2 1 2, vec2 2 2] : List (Fin 2 → ℕ)),
      x ∈ box 2 (64 / 2 ^ 5) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact vec2_mem_box (by omega) (by omega)
  have hXS1 : ∀ x ∈ ([1, 2, 1, 2] : List ℕ), x ≤ 64 / 2 ^ 5 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  exact ⟨smallItems_highDim_prob (d := 2) (K := 2) (by omega) _ 64 hXS2,
    smallItems_1d_prob (K := 2) (by omega) _ 64 hXS1⟩

/-- Non-degenerate witness for Lemmas 4.4, 4.5, and 4.6 (`subsetSum_recCalls_prob`,
`subsetSum_correctness_prob`, `subsetSum_time_prob`) on `sampleList2D` with `t = 10` and
`s = 121 ≥ |S(X, t)|`. -/
theorem witness_subsetSum_core_lemmas :
    let p := fastSubsetSumPMF 2 1 sampleList2D 10 121
    let S := subsetSumsUpTo 2 (sampleList2D : Multiset (Fin 2 → ℕ)) 10
    let M : ℝ := (max (121 : ℕ) sampleList2D.length : ℝ) + 2
    let L : ℝ := Real.log M + Real.log ((2 : ℝ) + 2) + 1
    1 - 1 / (sampleList2D.length : ℝ) ^ 40 ≤
      (p.toOuterMeasure {tr | (tr.depth : ℝ) ≤ 400 * Real.log (sampleList2D.length : ℝ) ∧
        (tr.recCalls : ℝ) ≤ 400 * (sampleList2D.length : ℝ) *
          Real.log (sampleList2D.length : ℝ)}).toReal ∧
    (∀ tr ∈ p.support, tr.output ⊆ S) ∧
    1 - 1 / M ^ 40 ≤
      (p.toOuterMeasure {tr | tr.output = S ∧
        tr.cost ≤ subsetSumTimeConst 2 1 *
          ((sampleList2D.length : ℝ) + ((S.card : ℝ) + 1) *
            ((sampleList2D.length : ℝ) + 1) ^ (1 - 1 / ((2 : ℝ) + 1))) *
          L ^ (2 * 2 + 24)}).toReal := by
  dsimp only
  have hs : (subsetSumsUpTo 2 (sampleList2D : Multiset (Fin 2 → ℕ)) 10).card ≤ 121 := by
    calc
      (subsetSumsUpTo 2 (sampleList2D : Multiset (Fin 2 → ℕ)) 10).card
        ≤ (box 2 10).card := Finset.card_le_card (subsetSumsUpTo_subset_box ..)
      _ = 121 := by simp [card_box]
  exact ⟨subsetSum_recCalls_prob 2 1 zero_le_one sampleList2D (by decide) 10 121,
    (subsetSum_correctness_prob 2 1 zero_le_one sampleList2D 10 121 hs).1,
    subsetSum_time_prob 2 1 zero_le_one sampleList2D 10 121 hs⟩

/-- Non-degenerate witness for Section 4.4's exact cardinality scaling bound
(`scaling_card_bound_of_ge_two`, `main.tex:697`) in `ℕ²`. -/
theorem witness_scaling_card_bound :
    let X₁ : List (Fin 2 → ℕ) := [vec2 1 2, vec2 2 1]
    let X₂ : List (Fin 2 → ℕ) := [vec2 3 4, vec2 4 3]
    (subsetSumsUpTo 2 ((X₁ ++ X₂ : List (Fin 2 → ℕ)) : Multiset (Fin 2 → ℕ)) 10).card ≤
      (subsetSumsUpTo 2 (X₁ : Multiset (Fin 2 → ℕ)) 5).card ^ 8 *
      (subsetSumsUpTo 2 (X₂ : Multiset (Fin 2 → ℕ)) 5).card ^ 8 *
      (X₁ ++ X₂).length ^ 8 :=
  scaling_card_bound_of_ge_two [vec2 1 2, vec2 2 1] [vec2 3 4, vec2 4 3] 10 (by decide)

/-- Non-degenerate witness for Theorem 1.3 (`subsetSum_highDim_theorem`) and Theorem 1.1
(`subsetSum_1d_theorem`) on `sampleList2D` and `sampleList1D` with `C_conv = 1` and `t = 12`. -/
theorem witness_subsetSum_main :
    let p2 := subsetSumHighDimPMF 2 1 sampleList2D 12
    let S2 := subsetSumsUpTo 2 (sampleList2D : Multiset (Fin 2 → ℕ)) 12
    let M2 : ℝ := max (S2.card : ℝ) (sampleList2D.length : ℝ) + 2
    let L2 : ℝ := Real.log M2 + Real.log ((2 : ℝ) + 2) + 1
    let p1 := subsetSum1DPMF 1 sampleList1D 12
    let S1 := subsetSumsUpTo1D (sampleList1D : Multiset ℕ) 12
    let M1 : ℝ := max (S1.card : ℝ) (sampleList1D.length : ℝ) + 2
    let L1 : ℝ := Real.log M1 + Real.log 3 + 1
    1 - 1 / ((sampleList2D.length : ℝ) + 2) ^ 39 ≤
      (p2.toOuterMeasure {r | r.output = S2 ∧
        r.cost ≤ subsetSumHighDimConst 2 1 *
          ((sampleList2D.length : ℝ) + ((S2.card : ℝ) + 1) *
            ((sampleList2D.length : ℝ) + 1) ^ (1 - 1 / ((2 : ℝ) + 1))) *
          L2 ^ 29}).toReal ∧
    1 - 1 / ((sampleList1D.length : ℝ) + 2) ^ 39 ≤
      (p1.toOuterMeasure {r | r.output = S1 ∧
        r.cost ≤ subsetSumHighDimConst 1 1 *
          ((sampleList1D.length : ℝ) + ((S1.card : ℝ) + 1) *
            Real.sqrt ((sampleList1D.length : ℝ) + 1)) *
          L1 ^ 27}).toReal :=
  ⟨(subsetSum_highDim_theorem 2 1 zero_le_one sampleList2D 12).2,
    (subsetSum_1d_theorem 1 zero_le_one sampleList1D 12).2⟩

/-- Non-degenerate witness for the repaired Claim `thm:unbounded-high-dim:clm:small-items`
(`unbounded_smallItems_claim_of_log`) in `ℕ²` with `K = 45`, `t = 45^5`, and 2 small vectors. -/
theorem witness_unbounded_smallItems_claim :
    let X_S : List (Fin 2 → ℕ) := [vec2 1 0, vec2 0 1]
    (∑ _k : Fin 45, unboundedSubsetSumsUpTo 2 (X_S : Multiset (Fin 2 → ℕ))
        (smallTarget 45 (45 ^ 5))) ∩ box 2 (45 ^ 5) =
      unboundedSubsetSumsUpTo 2 (X_S : Multiset (Fin 2 → ℕ)) (45 ^ 5) := by
  dsimp only
  have hXS : ∀ x ∈ ([vec2 1 0, vec2 0 1] : List (Fin 2 → ℕ)), x ∈ box 2 (45 ^ 5 / 45 ^ 5) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact vec2_mem_box (by omega) (by omega)
  have hcard : (unboundedSubsetSumsUpTo 2 (([vec2 1 0, vec2 0 1] : List (Fin 2 → ℕ)) :
      Multiset (Fin 2 → ℕ)) (45 ^ 5)).card ≤ (45 ^ 5 + 1) ^ 2 := by
    calc
      _ ≤ (box 2 (45 ^ 5)).card := Finset.card_le_card (unboundedSubsetSumsUpTo_subset_box ..)
      _ = (45 ^ 5 + 1) ^ 2 := by simp [card_box]
  have hlog : Real.log ((unboundedSubsetSumsUpTo 2 (([vec2 1 0, vec2 0 1] : List (Fin 2 → ℕ)) :
      Multiset (Fin 2 → ℕ)) (45 ^ 5)).card : ℝ) + Real.log (2 : ℝ) < (45 : ℝ) := by
    have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hpow : (5 / 2 : ℝ) ^ 45 ≤ Real.exp (45 : ℝ) := by
      have h1 : (5 / 2 : ℝ) ^ 45 ≤ (Real.exp 1) ^ 45 := pow_le_pow_left₀ (by norm_num) hexp1 45
      rwa [← Real.exp_nat_mul, mul_one] at h1
    have hnum : (((45 ^ 5 + 1) ^ 2 : ℕ) : ℝ) * 2 < (5 / 2 : ℝ) ^ 45 := by norm_num
    have hSpos : (0 : ℝ) < ((unboundedSubsetSumsUpTo 2
        (([vec2 1 0, vec2 0 1] : List (Fin 2 → ℕ)) : Multiset (Fin 2 → ℕ)) (45 ^ 5)).card : ℝ) :=
      Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty ..).card_pos
    have hprod : ((unboundedSubsetSumsUpTo 2
        (([vec2 1 0, vec2 0 1] : List (Fin 2 → ℕ)) : Multiset (Fin 2 → ℕ)) (45 ^ 5)).card : ℝ) *
        (2 : ℝ) < Real.exp (45 : ℝ) := by
      have hcr : ((unboundedSubsetSumsUpTo 2
          (([vec2 1 0, vec2 0 1] : List (Fin 2 → ℕ)) : Multiset (Fin 2 → ℕ)) (45 ^ 5)).card : ℝ) ≤
          (((45 ^ 5 + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
      exact (mul_le_mul_of_nonneg_right hcr (show (0 : ℝ) ≤ 2 by norm_num)).trans_lt
        (hnum.trans_le hpow)
    rw [← Real.log_mul hSpos.ne' (by norm_num)]
    exact (Real.log_lt_iff_lt_exp (mul_pos hSpos (by norm_num))).2 hprod
  exact unbounded_smallItems_claim_of_log (by omega) (by omega) _ hXS hlog

/-- Non-degenerate witness for Theorem 5.1 (`unbounded_highDim_theorem`) and Theorem 1.2
(`unbounded_1d_theorem`) on `sampleList2D` and `sampleList1D` with `C_conv = 1`, `p = 2`,
and `t = 12`. -/
theorem witness_unbounded_main :
    let res2 := fastUnboundedRec 2 1 2 sampleList2D 12
    let S2 := unboundedSubsetSumsUpTo 2 (sampleList2D : Multiset (Fin 2 → ℕ)) 12
    let res1 := fastUnbounded1DExec 1 2 sampleList1D 12
    let S1 := unboundedSubsetSumsUpTo1D (sampleList1D : Multiset ℕ) 12
    res2.1 = S2 ∧ res1.1 = S1 :=
  ⟨(unbounded_highDim_theorem 2 1 zero_le_one 2 sampleList2D 12).1,
    (unbounded_1d_theorem 1 zero_le_one 2 sampleList1D 12).1⟩

/-- Non-degenerate concrete witnesses for both Formalization Notes counterexamples (`main.tex:508`
at `m = 3` and `main.tex:752`). -/
theorem witness_formalization_note_counterexamples :
    (∃ A B : Finset (Fin 2 → ℕ),
      A ⊆ box 2 3 ∧ B ⊆ box 2 3 ∧
      (∀ a ∈ A, ∃ b ∈ B, a + b ∈ box 2 3) ∧
      (∀ b ∈ B, ∃ a ∈ A, a + b ∈ box 2 3) ∧
      A.card = 4 ∧ B.card = 4 ∧
      (prefixRestrict 2 2 3 (A + B)).card = 1 ∧
      (prefixRestrict 2 2 3 (A + B)).card < A.card) ∧
    (let X_S : List (Fin 1 → ℕ) := [vec1Equiv.symm 1]
     let Z₀ := unboundedSubsetSumsUpTo 1 (X_S : Multiset (Fin 1 → ℕ)) (smallTarget 20 (20 ^ 5))
     (∑ _k : Fin 20, Z₀) ≠ unboundedSubsetSumsUpTo 1 (X_S : Multiset (Fin 1 → ℕ)) (20 ^ 5)) :=
  ⟨range_search_not_le_card_C_counterexample 3 (by omega),
    unbounded_small_items_unclipped_counterexample.2.2⟩

end Papers.arxiv_2410_21942
