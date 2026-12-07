module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v3),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Papers.arxiv_2407_19389.SubmodelMasks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Partial Averaging and Uniform Without-Replacement Client Sampling

Formalization of coordinate-wise and block-partitioned partial averaging (`Section 3`,
`Appendix C.1` Eq. (12) `\label{eq:pt_avg}`), the binomial participation probability bounds
(Lemma C.2, `\label{lemma2: 2}`, Eqs. (18)–(27) `\label{eq2:18}`, `\label{eq2:23}`), and the
expectation and second-moment bounds for uniform without-replacement client sampling (Lemma C.1,
`\label{lemma:1}`, Eqs. (13)–(17) and Eqs. (69)–(70)).

## Main declarations

- **Partial averaging operators**: `Papers.«arxiv-2407.19389».coordPartialAgg`,
  `Papers.«arxiv-2407.19389».subsetAvg`, `Papers.«arxiv-2407.19389».blockPartialAgg`,
  `Papers.«arxiv-2407.19389».blockPartialAgg_apply_of_mem`,
  `Papers.«arxiv-2407.19389».coordPartialAgg_eq_blockPartialAgg`.
- **Combinatorial binomial inequalities (Lemma C.2, `\label{lemma2: 2}`)**:
  `Papers.«arxiv-2407.19389».one_add_mul_div_le_prod`,
  `Papers.«arxiv-2407.19389».choose_sub_choose_div_antitone_step`,
  `Papers.«arxiv-2407.19389».choose_sub_choose_div_le_div`,
  `Papers.«arxiv-2407.19389».choose_sub_choose_div_le_div_of_le`,
  `Papers.«arxiv-2407.19389».div_le_choose_sub_choose_div`,
  `Papers.«arxiv-2407.19389».choose_sub_choose_div_le_one`.
- **Uniform subset sampling expectation & second moment (Lemma C.1, `\label{lemma:1}`)**:
  `Papers.«arxiv-2407.19389».sum_powersetCard_inter_singleton_inv_card`,
  `Papers.«arxiv-2407.19389».integral_subsetAvg_uniformSubsetMeasure`,
  `Papers.«arxiv-2407.19389».integral_blockPartialAgg_uniformSubsetMeasure`,
  `Papers.«arxiv-2407.19389».integral_norm_subsetAvg_sq_le`.

## Source correspondence

Formalizes Section 3 (`\label{sec:preliminary}`) and Appendix C.1 (`\label{subap:lemma}`,
Lemma C.1 `\label{lemma:1}`, Lemma C.2 `\label{lemma2: 2}`, Eq. (12) `\label{eq:pt_avg}`,
Eq. (18) `\label{eq2:18}`, Eq. (23) `\label{eq2:23}`) of `arXiv:2407.19389`
(`arXiv:2407.19389v3`), using `ProbabilityTheory.uniformSubsetMeasure` from
`PaperLib.Statistics.SurveySampling.HorvitzThompson`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2407_19389

/-! ### Coordinate-wise and block-partitioned partial averaging -/

section PartialAggDefs

variable {κ ι : Type*}

/-- Coordinate-wise partial averaging: averages client updates at each coordinate `j` over
active clients in `Aset` having `v i j ≠ 0`, returning `0` if none are active. -/
def coordPartialAgg (Aset : Finset κ)
    (v : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦
    let active := ∑ i ∈ Aset, if v i j ≠ 0 then (1 : ℝ) else 0
    if active = 0 then 0 else (∑ i ∈ Aset, v i j) / active

/-- Definitional unfolding of `coordPartialAgg`. -/
theorem coordPartialAgg_def (Aset : Finset κ) (v : κ → EuclideanSpace ℝ ι) :
    coordPartialAgg Aset v =
      WithLp.toLp 2 fun j ↦
        let active := ∑ i ∈ Aset, if v i j ≠ 0 then (1 : ℝ) else 0
        if active = 0 then 0 else (∑ i ∈ Aset, v i j) / active := rfl

/-- Coordinate evaluation of `coordPartialAgg`. -/
@[simp, grind =]
theorem coordPartialAgg_apply (Aset : Finset κ)
    (v : κ → EuclideanSpace ℝ ι) (j : ι) :
    coordPartialAgg Aset v j =
      let active := ∑ i ∈ Aset, if v i j ≠ 0 then (1 : ℝ) else 0
      if active = 0 then 0 else (∑ i ∈ Aset, v i j) / active := rfl

/-- Normalized sample average over a finite subset `S : Finset κ`, returning `0` when `S = ∅`. -/
def subsetAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset κ) (v : κ → E) : E :=
  if S.card = 0 then 0 else ((S.card : ℝ)⁻¹) • ∑ i ∈ S, v i

/-- Definitional unfolding of `subsetAvg`. -/
theorem subsetAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset κ) (v : κ → E) :
    subsetAvg S v = if S.card = 0 then 0 else ((S.card : ℝ)⁻¹) • ∑ i ∈ S, v i := rfl

/-- `subsetAvg` on the empty set vanishes. -/
@[simp]
theorem subsetAvg_empty {E : Type*} [AddCommMonoid E] [Module ℝ E] (v : κ → E) :
    subsetAvg (∅ : Finset κ) v = 0 := by
  simp [subsetAvg_def]

/-- Block-partitioned partial averaging: on each coordinate block `B b` (`b ∈ s`), averages `v i`
over `Aset ∩ Nset b`, returning `0` if `Aset ∩ Nset b = ∅`. -/
def blockPartialAgg {β : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ) (Aset : Finset κ)
    (v : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ b ∈ s, blockRestrict (B b) (subsetAvg (Aset ∩ Nset b) v)

/-- Definitional unfolding of `blockPartialAgg`. -/
theorem blockPartialAgg_def {β : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ) (Aset : Finset κ)
    (v : κ → EuclideanSpace ℝ ι) :
    blockPartialAgg s B Nset Aset v =
      ∑ b ∈ s, blockRestrict (B b) (subsetAvg (Aset ∩ Nset b) v) := rfl

private lemma finset_sum_piLp_apply {β : Type*} (s : Finset β)
    (f : β → EuclideanSpace ℝ ι) (j : ι) :
    (∑ b ∈ s, f b) j = ∑ b ∈ s, f b j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- On block `B b` of a disjoint partition, `blockPartialAgg` evaluates to
`subsetAvg (Aset ∩ Nset b) v`. -/
theorem blockPartialAgg_apply_of_mem {β : Type*} [DecidableEq ι] [DecidableEq κ]
    {s : Finset β} {B : β → Finset ι}
    (hdisj : (s : Set β).Pairwise (Function.onFun Disjoint B))
    (Nset : β → Finset κ) (Aset : Finset κ) (v : κ → EuclideanSpace ℝ ι)
    {b : β} (hb : b ∈ s) {j : ι} (hj : j ∈ B b) :
    blockPartialAgg s B Nset Aset v j = subsetAvg (Aset ∩ Nset b) v j := by
  rw [blockPartialAgg_def, finset_sum_piLp_apply, Finset.sum_eq_single b]
  · simp [hj]
  · intro b' hb' hne
    have hnot : j ∉ B b' := Finset.disjoint_right.mp (hdisj hb' hb hne) hj
    simp [hnot]
  · intro hnot
    exact False.elim (hnot hb)

/-- Equivalence between coordinate-wise partial averaging and block-partitioned partial averaging
when client `i`'s update on each block `B b` (`b ∈ s`) is nonzero iff `i ∈ Nset b`. -/
theorem coordPartialAgg_eq_blockPartialAgg {β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset β) (B : β → Finset ι) (hcov : s.biUnion B = Finset.univ)
    (hdisj : (s : Set β).Pairwise (Function.onFun Disjoint B))
    (Nset : β → Finset κ) (Aset : Finset κ) (v : κ → EuclideanSpace ℝ ι)
    (hsupp : ∀ b ∈ s, ∀ j ∈ B b, ∀ i : κ, v i j ≠ 0 ↔ i ∈ Nset b) :
    coordPartialAgg Aset v = blockPartialAgg s B Nset Aset v := by
  classical
  ext j
  have hj_univ : j ∈ s.biUnion B := hcov ▸ Finset.mem_univ j
  obtain ⟨b, hb, hjb⟩ := Finset.mem_biUnion.mp hj_univ
  rw [coordPartialAgg_apply, blockPartialAgg_apply_of_mem hdisj Nset Aset v hb hjb, subsetAvg_def]
  dsimp only
  have hnum : ∑ i ∈ Aset, v i j = ∑ i ∈ Aset ∩ Nset b, v i j := by
    have hif : (∑ i ∈ Aset, v i j) = ∑ i ∈ Aset, if i ∈ Nset b then v i j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ Nset b
      · simp [hi]
      · have hz : v i j = 0 := by
          by_contra hnz
          exact hi ((hsupp b hb j hjb i).mp hnz)
        simp [hi, hz]
    rw [hif, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
  have hden : (∑ i ∈ Aset, if v i j ≠ 0 then (1 : ℝ) else 0) =
      ((Aset ∩ Nset b).card : ℝ) := by
    have hif : (∑ i ∈ Aset, if v i j ≠ 0 then (1 : ℝ) else 0) =
        ∑ i ∈ Aset, if i ∈ Nset b then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hsupp b hb j hjb i]
    rw [hif, Finset.sum_boole, Finset.filter_mem_eq_inter]
  rw [hnum, hden]
  by_cases hcard : (Aset ∩ Nset b).card = 0
  · simp [hcard]
  · simp [hcard, div_eq_inv_mul]

end PartialAggDefs

/-! ### Combinatorial binomial bounds (`Appendix C.1`, Lemma C.2 / `\label{lemma2: 2}`) -/

section CombinatorialBounds

/-- Elementary product inequality: for integers `1 ≤ c` and `c + A ≤ N`,
`1 + c A / (N - c - A + 1) ≤ ∏_{i=0}^{c-1} (1 + A / (N - A - i))`. -/
theorem one_add_mul_div_le_prod {N A c : ℕ} (hc : 1 ≤ c) (hcAN : c + A ≤ N) :
    1 + ((c : ℝ) * (A : ℝ)) / ((N : ℝ) - c - A + 1) ≤
      ∏ i ∈ Finset.range c, (1 + (A : ℝ) / ((N : ℝ) - A - i)) := by
  induction c with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.succ_le_iff.mp hc)) with rfl | hk
      · simp only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
          Nat.cast_one, one_mul, sub_zero]
        rw [show (N : ℝ) - 1 - A + 1 = N - A by ring]
      · rcases eq_or_lt_of_le (Nat.zero_le A) with rfl | hA
        · simp
        · have hk1 : 1 ≤ k := hk
          have hkAN : k + A ≤ N := by omega
          have ihk := ih hk1 hkAN
          rw [Finset.prod_range_succ]
          have hden1 : (0 : ℝ) < (N : ℝ) - k - A + 1 := by
            have : (k : ℝ) + A ≤ N := by exact_mod_cast hkAN
            linarith
          have hden2 : (0 : ℝ) < (N : ℝ) - A - k := by
            have : (k : ℝ) + 1 + A ≤ N := by exact_mod_cast hcAN
            linarith
          have hfac2 : 0 ≤ 1 + (A : ℝ) / ((N : ℝ) - A - k) := by positivity
          have hmul :
              (1 + ((k : ℝ) * A) / ((N : ℝ) - k - A + 1)) *
                (1 + (A : ℝ) / ((N : ℝ) - A - k)) ≤
                (∏ i ∈ Finset.range k, (1 + (A : ℝ) / ((N : ℝ) - A - i))) *
                  (1 + (A : ℝ) / ((N : ℝ) - A - k)) :=
            mul_le_mul_of_nonneg_right ihk hfac2
          refine le_trans ?_ hmul
          rw [← sub_nonneg]
          have halg :
              (1 + ((k : ℝ) * A) / ((N : ℝ) - k - A + 1)) *
                  (1 + (A : ℝ) / ((N : ℝ) - A - k)) -
                (1 + (((k + 1 : ℕ) : ℝ) * A) / ((N : ℝ) - ((k + 1 : ℕ) : ℝ) - A + 1)) =
              ((k : ℝ) * (A : ℝ) * ((A : ℝ) - 1)) /
                (((N : ℝ) - k - A + 1) * ((N : ℝ) - A - k)) := by
            have h1 : (N : ℝ) - k - A + 1 ≠ 0 := hden1.ne'
            have h2 : (N : ℝ) - A - k ≠ 0 := hden2.ne'
            have h3 : (N : ℝ) - ((k + 1 : ℕ) : ℝ) - A + 1 = (N : ℝ) - A - k := by
              push_cast; ring
            have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            rw [h3, hk1_cast]
            field_simp [h1, h2]
            ring
          rw [halg]
          have hA1 : (0 : ℝ) ≤ (A : ℝ) - 1 := by
            have : (1 : ℝ) ≤ A := by exact_mod_cast hA
            linarith
          positivity

private lemma choose_mul_fac_R (n k : ℕ) (hk : k ≤ n) :
    (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma choose_sub_choose_step_ineq {N A c : ℕ} (hc : 2 ≤ c) (hcAN : c + A ≤ N) :
    (c : ℝ) * (Nat.choose (N - c + 1) A : ℝ) -
        ((c : ℝ) - 1) * (Nat.choose (N - c) A : ℝ) ≤
      (Nat.choose N A : ℝ) := by
  have hc1 : 1 ≤ c := by omega
  have hprod := one_add_mul_div_le_prod hc1 hcAN
  have hNA : A ≤ N := by omega
  have hN_c_A : A ≤ N - c := by omega
  have hN_c1_A : A ≤ N - c + 1 := by omega
  have hden_pos : (0 : ℝ) < (N : ℝ) - c - A + 1 := by
    have : (c : ℝ) + A ≤ N := by exact_mod_cast hcAN
    linarith
  have hprod_eq :
      (∏ i ∈ Finset.range c, (1 + (A : ℝ) / ((N : ℝ) - A - i))) *
        ((Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ)) =
      (Nat.choose N c : ℝ) * (Nat.factorial c : ℝ) := by
    have hdesc_N : (Nat.descFactorial N c : ℝ) =
        (Nat.choose N c : ℝ) * (Nat.factorial c : ℝ) := by
      have h : Nat.descFactorial N c = Nat.choose N c * Nat.factorial c := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      exact_mod_cast h
    have hdesc_NA : (Nat.descFactorial (N - A) c : ℝ) =
        (Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ) := by
      have h : Nat.descFactorial (N - A) c = Nat.choose (N - A) c * Nat.factorial c := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      exact_mod_cast h
    rw [← hdesc_N, ← hdesc_NA, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < c := Finset.mem_range.mp hi
    have hsub_ne : (N : ℝ) - A - i ≠ 0 := by
      have : (i : ℝ) + 1 + A ≤ N := by exact_mod_cast (by omega : i + 1 + A ≤ N)
      linarith
    have hcast1 : ((N - i : ℕ) : ℝ) = (N : ℝ) - i := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((N - A - i : ℕ) : ℝ) = (N : ℝ) - A - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [hcast1, hcast2]
    field_simp [hsub_ne]
    ring
  have hchoose_symm_N : (Nat.choose N A : ℝ) * (Nat.factorial A : ℝ) =
      (Nat.choose N c : ℝ) * ((Nat.factorial c : ℝ) *
        ((Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ))) := by
    have h1 := choose_mul_fac_R N A hNA
    have h2 := choose_mul_fac_R N c (by omega)
    have hfac_ne : (Nat.factorial (N - A) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_ne]
    linarith
  have hchoose_symm_NA : (Nat.choose (N - c) A : ℝ) * (Nat.factorial A : ℝ) =
      (Nat.choose (N - A) c : ℝ) * ((Nat.factorial c : ℝ) *
        ((Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ))) := by
    have h1 := choose_mul_fac_R (N - c) A hN_c_A
    have h2 := choose_mul_fac_R (N - A) c (by omega)
    have hsub_eq : N - c - A = N - A - c := by omega
    rw [hsub_eq] at h1
    have hfac1 : (Nat.factorial (N - A - c) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (Nat.factorial (N - A) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac1, hfac2]
    calc (Nat.choose (N - c) A : ℝ) * (Nat.factorial A : ℝ) * (Nat.factorial (N - A) : ℝ)
        = (Nat.choose (N - c) A : ℝ) * (Nat.factorial A : ℝ) *
            ((Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ) *
              (Nat.factorial (N - A - c) : ℝ)) := by rw [h2]
      _ = ((Nat.choose (N - c) A : ℝ) * (Nat.factorial A : ℝ) *
            (Nat.factorial (N - A - c) : ℝ)) *
            ((Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ)) := by ring
      _ = (Nat.factorial (N - c) : ℝ) *
            ((Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ)) := by rw [h1]
      _ = (Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ) *
            (Nat.factorial (N - c) : ℝ) := by ring
  have hpascal : (Nat.choose (N - c + 1) A : ℝ) * ((N : ℝ) - c - A + 1) =
      (Nat.choose (N - c) A : ℝ) * ((N : ℝ) - c + 1) := by
    have h1 := choose_mul_fac_R (N - c + 1) A hN_c1_A
    have h2 := choose_mul_fac_R (N - c) A hN_c_A
    have hfac_sub : Nat.factorial (N - c + 1 - A) =
        (N - c - A + 1) * Nat.factorial (N - c - A) := by
      rw [show N - c + 1 - A = (N - c - A) + 1 by omega, Nat.factorial_succ]
    have hfac_top : Nat.factorial (N - c + 1) = (N - c + 1) * Nat.factorial (N - c) := by
      rw [show N - c + 1 = (N - c) + 1 by omega, Nat.factorial_succ]
    have hfac_subR : (Nat.factorial (N - c + 1 - A) : ℝ) =
        ((N : ℝ) - c - A + 1) * (Nat.factorial (N - c - A) : ℝ) := by
      have hcast : ((N - c - A + 1 : ℕ) : ℝ) = (N : ℝ) - c - A + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hfac_sub
    have hfac_topR : (Nat.factorial (N - c + 1) : ℝ) =
        ((N : ℝ) - c + 1) * (Nat.factorial (N - c) : ℝ) := by
      have hcast : ((N - c + 1 : ℕ) : ℝ) = (N : ℝ) - c + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hfac_top
    rw [hfac_subR, hfac_topR] at h1
    have hfacA_ne : (Nat.factorial A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacSub_ne : (Nat.factorial (N - c - A) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply mul_right_cancel₀ hfacA_ne
    apply mul_right_cancel₀ hfacSub_ne
    calc (Nat.choose (N - c + 1) A : ℝ) * ((N : ℝ) - c - A + 1) *
            (Nat.factorial A : ℝ) * (Nat.factorial (N - c - A) : ℝ)
        = (Nat.choose (N - c + 1) A : ℝ) * (Nat.factorial A : ℝ) *
            (((N : ℝ) - c - A + 1) * (Nat.factorial (N - c - A) : ℝ)) := by ring
      _ = ((N : ℝ) - c + 1) * (Nat.factorial (N - c) : ℝ) := h1
      _ = ((N : ℝ) - c + 1) *
            ((Nat.choose (N - c) A : ℝ) * (Nat.factorial A : ℝ) *
              (Nat.factorial (N - c - A) : ℝ)) := by rw [h2]
      _ = (Nat.choose (N - c) A : ℝ) * ((N : ℝ) - c + 1) *
            (Nat.factorial A : ℝ) * (Nat.factorial (N - c - A) : ℝ) := by ring
  have hfacA_pos : (0 : ℝ) < (Nat.factorial A : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
  have hscale_nonneg :
      0 ≤ (Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ) *
        ((Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ)) := by positivity
  have hchoose_le :
      (1 + ((c : ℝ) * (A : ℝ)) / ((N : ℝ) - c - A + 1)) * (Nat.choose (N - c) A : ℝ) ≤
        (Nat.choose N A : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hfacA_pos
    rw [mul_assoc, hchoose_symm_N, hchoose_symm_NA]
    have hlhs :
        (1 + ((c : ℝ) * A) / ((N : ℝ) - c - A + 1)) *
          ((Nat.choose (N - A) c : ℝ) * ((Nat.factorial c : ℝ) *
            ((Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ)))) =
        (1 + ((c : ℝ) * A) / ((N : ℝ) - c - A + 1)) *
          ((Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ)) *
            ((Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ)) := by ring
    have hrhs :
        (Nat.choose N c : ℝ) * ((Nat.factorial c : ℝ) *
          ((Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ))) =
        (∏ i ∈ Finset.range c, (1 + (A : ℝ) / ((N : ℝ) - A - i))) *
          ((Nat.choose (N - A) c : ℝ) * (Nat.factorial c : ℝ)) *
            ((Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ)) := by
      rw [hprod_eq]; ring
    have hfac_scale_nonneg : 0 ≤ (Nat.factorial (N - c) : ℝ) / (Nat.factorial (N - A) : ℝ) := by
      positivity
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (by positivity)) hfac_scale_nonneg
  have hrew :
      (1 + ((c : ℝ) * (A : ℝ)) / ((N : ℝ) - c - A + 1)) * (Nat.choose (N - c) A : ℝ) =
        (c : ℝ) * (Nat.choose (N - c + 1) A : ℝ) -
          ((c : ℝ) - 1) * (Nat.choose (N - c) A : ℝ) := by
    have hden_ne : (N : ℝ) - c - A + 1 ≠ 0 := hden_pos.ne'
    calc (1 + ((c : ℝ) * (A : ℝ)) / ((N : ℝ) - c - A + 1)) * (Nat.choose (N - c) A : ℝ)
        = (Nat.choose (N - c) A : ℝ) * (((N : ℝ) - c + 1) + (c - 1) * A) /
            ((N : ℝ) - c - A + 1) := by field_simp [hden_ne]; ring
      _ = ((c : ℝ) * ((Nat.choose (N - c) A : ℝ) * ((N : ℝ) - c + 1)) -
            ((c : ℝ) - 1) * (Nat.choose (N - c) A : ℝ) * ((N : ℝ) - c - A + 1)) /
            ((N : ℝ) - c - A + 1) := by ring
      _ = ((c : ℝ) * ((Nat.choose (N - c + 1) A : ℝ) * ((N : ℝ) - c - A + 1)) -
            ((c : ℝ) - 1) * (Nat.choose (N - c) A : ℝ) * ((N : ℝ) - c - A + 1)) /
            ((N : ℝ) - c - A + 1) := by rw [hpascal]
      _ = (c : ℝ) * (Nat.choose (N - c + 1) A : ℝ) -
            ((c : ℝ) - 1) * (Nat.choose (N - c) A : ℝ) := by field_simp [hden_ne]
  linarith

/-- Monotonicity step: for `2 ≤ c` and `c + A ≤ N`,
`((N choose A) - (N - c choose A)) / (c * (N choose A))` is nonincreasing in `c`. -/
theorem choose_sub_choose_div_antitone_step {N A c : ℕ} (hc : 2 ≤ c) (hcAN : c + A ≤ N) :
    ((Nat.choose N A : ℝ) - (Nat.choose (N - c) A : ℝ)) /
        ((c : ℝ) * (Nat.choose N A : ℝ)) ≤
      ((Nat.choose N A : ℝ) - (Nat.choose (N - (c - 1)) A : ℝ)) /
        (((c - 1 : ℕ) : ℝ) * (Nat.choose N A : ℝ)) := by
  have hstep := choose_sub_choose_step_ineq hc hcAN
  have hsub_eq : N - (c - 1) = N - c + 1 := by omega
  rw [hsub_eq]
  have hNA_pos : (0 : ℝ) < (Nat.choose N A : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc1_pos : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast_c1 : (((c - 1 : ℕ) : ℝ)) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_c1] at hc1_pos ⊢
  rw [div_le_div_iff₀ (mul_pos hc_pos hNA_pos) (mul_pos hc1_pos hNA_pos)]
  nlinarith

private lemma choose_sub_choose_one {N A : ℕ} (hA : 1 ≤ A) (hAN : A ≤ N) :
    (Nat.choose N A : ℝ) - (Nat.choose (N - 1) A : ℝ) =
      (Nat.choose (N - 1) (A - 1) : ℝ) := by
  have hN1 : 1 ≤ N := hA.trans hAN
  have hp := Nat.choose_succ_succ (N - 1) (A - 1)
  rw [show (N - 1).succ = N by omega, show (A - 1).succ = A by omega] at hp
  have hnat : Nat.choose N A - Nat.choose (N - 1) A = Nat.choose (N - 1) (A - 1) := by omega
  have hle : Nat.choose (N - 1) A ≤ Nat.choose N A := by omega
  rw [← Nat.cast_sub hle]
  exact_mod_cast hnat

private lemma choose_one_mul_eq {N A : ℕ} (hA : 1 ≤ A) (hAN : A ≤ N) :
    (N : ℝ) * (Nat.choose (N - 1) (A - 1) : ℝ) = (A : ℝ) * (Nat.choose N A : ℝ) := by
  have hN1 : 1 ≤ N := hA.trans hAN
  have hnat := Nat.add_one_mul_choose_eq (N - 1) (A - 1)
  rw [show N - 1 + 1 = N by omega, show A - 1 + 1 = A by omega] at hnat
  exact_mod_cast (by linarith : N * Nat.choose (N - 1) (A - 1) = A * Nat.choose N A)

/-- Upper bound on normalized hypergeometric inclusion probability: for `1 ≤ c` and `c + A ≤ N`,
`((N choose A) - (N - c choose A)) / (c * (N choose A)) ≤ A / N`. -/
theorem choose_sub_choose_div_le_div {N A c : ℕ} (hc : 1 ≤ c) (hcAN : c + A ≤ N) :
    ((Nat.choose N A : ℝ) - (Nat.choose (N - c) A : ℝ)) /
        ((c : ℝ) * (Nat.choose N A : ℝ)) ≤
      (A : ℝ) / (N : ℝ) := by
  induction c with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.succ_le_iff.mp hc)) with rfl | hk
      · simp only [zero_add, Nat.cast_one, one_mul]
        rcases eq_or_lt_of_le (Nat.zero_le A) with rfl | hA
        · simp
        · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
          have hNA_pos : (0 : ℝ) < (Nat.choose N A : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          rw [choose_sub_choose_one hA (by omega), div_le_div_iff₀ hNA_pos hN_pos,
            mul_comm _ (N : ℝ), choose_one_mul_eq hA (by omega)]
      · have hk1 : 1 ≤ k := hk
        have hk2 : 2 ≤ k + 1 := by omega
        have hkAN : k + A ≤ N := by omega
        have hstep := choose_sub_choose_div_antitone_step hk2 hcAN
        simp only [Nat.add_sub_cancel] at hstep
        exact hstep.trans (ih hk1 hkAN)

/-- Extended upper bound on normalized hypergeometric inclusion probability: when `1 ≤ A ≤ N`
and `1 ≤ c ≤ N`, `((N choose A) - (N - c choose A)) / (c * (N choose A)) ≤ A / N`
(including `c > N - A`, where `Nat.choose (N - c) A = 0`). -/
theorem choose_sub_choose_div_le_div_of_le {N A c : ℕ} (hA : 1 ≤ A) (hAN : A ≤ N)
    (hc : 1 ≤ c) (hcN : c ≤ N) :
    ((Nat.choose N A : ℝ) - (Nat.choose (N - c) A : ℝ)) /
        ((c : ℝ) * (Nat.choose N A : ℝ)) ≤
      (A : ℝ) / (N : ℝ) := by
  by_cases hcAN : c + A ≤ N
  · exact choose_sub_choose_div_le_div hc hcAN
  · have hlt : N - c < A := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, sub_zero]
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hA.trans hAN)
    have hNA_pos : (0 : ℝ) < (Nat.choose N A : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hAN)
    have hdiv_eq : (Nat.choose N A : ℝ) / ((c : ℝ) * (Nat.choose N A : ℝ)) = 1 / (c : ℝ) := by
      field_simp [hNA_pos.ne', hc_pos.ne']
    rw [hdiv_eq, div_le_div_iff₀ hc_pos hN_pos, one_mul]
    have hnat : N ≤ A * c := by
      have h1 : 1 ≤ A := hA
      have h2 : N + 1 ≤ c + A := by omega
      nlinarith
    exact_mod_cast hnat

/-- Upper bound `((N choose A) - (N - c choose A)) / (N choose A) ≤ 1`. -/
theorem choose_sub_choose_div_le_one (N A c : ℕ) :
    ((Nat.choose N A : ℝ) - (Nat.choose (N - c) A : ℝ)) / (Nat.choose N A : ℝ) ≤ 1 := by
  by_cases hNA : Nat.choose N A = 0
  · simp [hNA]
  · have hpos : (0 : ℝ) < (Nat.choose N A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNA)
    rw [div_le_one hpos]
    linarith [(Nat.cast_nonneg (Nat.choose (N - c) A) : (0 : ℝ) ≤ Nat.choose (N - c) A)]

/-- Lower bound `A / N ≤ ((N choose A) - (N - c choose A)) / (N choose A)` for `A ≤ N` and
`1 ≤ c`. -/
theorem div_le_choose_sub_choose_div {N A c : ℕ} (hAN : A ≤ N) (hc : 1 ≤ c) :
    (A : ℝ) / (N : ℝ) ≤
      ((Nat.choose N A : ℝ) - (Nat.choose (N - c) A : ℝ)) / (Nat.choose N A : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le A) with rfl | hA
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hA.trans_le hAN)
    have hNA_pos : (0 : ℝ) < (Nat.choose N A : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hAN)
    have hmono : Nat.choose (N - c) A ≤ Nat.choose (N - 1) A :=
      Nat.choose_le_choose A (by omega)
    have h1 : ((Nat.choose N A : ℝ) - (Nat.choose (N - 1) A : ℝ)) /
        (Nat.choose N A : ℝ) = (A : ℝ) / (N : ℝ) := by
      rw [choose_sub_choose_one hA hAN, div_eq_div_iff hNA_pos.ne' hN_pos.ne',
        mul_comm _ (N : ℝ), choose_one_mul_eq hA hAN]
    rw [← h1]
    refine div_le_div_of_nonneg_right ?_ hNA_pos.le
    linarith [(Nat.cast_le.mpr hmono : (Nat.choose (N - c) A : ℝ) ≤ Nat.choose (N - 1) A)]

end CombinatorialBounds

/-! ### Expectation and second moment of uniform subset partial averaging (`Appendix C.1`,
Lemma C.1) -/

section SamplingExpectation

/-- Combinatorial identity for uniform `A`-subset partial averaging: for any `i₀ ∈ S`, the sum
over all `A`-subsets `Aset` containing `i₀` of `(Aset ∩ S).card⁻¹` equals
`((N choose A) - (N - S.card choose A)) / S.card`. -/
theorem sum_powersetCard_inter_singleton_inv_card {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset κ) (A : ℕ) {i₀ : κ} (hi₀ : i₀ ∈ S) :
    (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
        if i₀ ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) =
      ((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - S.card) A : ℝ)) / (S.card : ℝ) := by
  let term : κ → Finset κ → ℝ := fun i Aset ↦
    if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0
  have hsymm : ∀ i ∈ S, (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, term i Aset) =
      ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, term i₀ Aset := by
    intro i hi
    let φ : Equiv (Finset κ) (Finset κ) :=
      { toFun := fun Aset ↦ Aset.map (Equiv.swap i i₀).toEmbedding
        invFun := fun Aset ↦ Aset.map (Equiv.swap i i₀).toEmbedding
        left_inv := fun Aset ↦ by
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hy hx; simpa using hz,
            fun hx ↦ ⟨Equiv.swap i i₀ x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self _ _ _⟩⟩
        right_inv := fun Aset ↦ by
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hy hx; simpa using hz,
            fun hx ↦ ⟨Equiv.swap i i₀ x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self _ _ _⟩⟩ }
    refine Finset.sum_equiv φ ?_ ?_
    · intro Aset
      simp [φ, Finset.mem_powersetCard]
    · intro Aset _
      have hmem : i₀ ∈ φ Aset ↔ i ∈ Aset := by
        simp [φ]
      have hmapS : S.map (Equiv.swap i i₀).toEmbedding = S := by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rcases eq_or_ne y i with rfl | hyi
          · simpa using hi₀
          · rcases eq_or_ne y i₀ with rfl | hyi₀
            · simpa using hi
            · simpa [Equiv.swap_apply_of_ne_of_ne hyi hyi₀] using hy
        · intro hx
          refine ⟨Equiv.swap i i₀ x, ?_, Equiv.swap_apply_self _ _ _⟩
          rcases eq_or_ne x i with rfl | hxi
          · simpa using hi₀
          · rcases eq_or_ne x i₀ with rfl | hxi₀
            · simpa using hi
            · simpa [Equiv.swap_apply_of_ne_of_ne hxi hxi₀] using hx
      have hcard_inter : (φ Aset ∩ S).card = (Aset ∩ S).card := by
        change (Aset.map (Equiv.swap i i₀).toEmbedding ∩ S).card = (Aset ∩ S).card
        conv_lhs => rw [← hmapS, ← Finset.map_inter, Finset.card_map]
      simp only [term, hmem, hcard_inter]
  have hsum_S :
      (S.card : ℝ) * (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, term i₀ Aset) =
        ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
          if (Aset ∩ S).card = 0 then (0 : ℝ) else 1 := by
    calc (S.card : ℝ) * (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, term i₀ Aset)
        = ∑ _i ∈ S, ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, term i₀ Aset := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ S, ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, term i Aset :=
          Finset.sum_congr rfl fun i hi ↦ (hsymm i hi).symm
      _ = ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, ∑ i ∈ S, term i Aset :=
          Finset.sum_comm
      _ = ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
            if (Aset ∩ S).card = 0 then (0 : ℝ) else 1 := by
          refine Finset.sum_congr rfl fun Aset _ ↦ ?_
          have hfilt : (∑ i ∈ S, term i Aset) =
              ∑ _i ∈ Aset ∩ S, ((Aset ∩ S).card : ℝ)⁻¹ := by
            have h1 : (∑ i ∈ S, term i Aset) =
                ∑ i ∈ S, if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0 := rfl
            rw [h1, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp [Finset.mem_inter, and_comm]) fun _ _ ↦ rfl
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
          by_cases hc : (Aset ∩ S).card = 0
          · simp [hc]
          · have hne : ((Aset ∩ S).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
            simp [hc, hne]
  have hdisj_count :
      (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
        if (Aset ∩ S).card = 0 then (0 : ℝ) else 1) =
      (Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - S.card) A : ℝ) := by
    have hsplit :
        ((Finset.univ : Finset κ).powersetCard A).card =
          (((Finset.univ : Finset κ).powersetCard A).filter
            fun Aset ↦ (Aset ∩ S).card ≠ 0).card +
          (((Finset.univ : Finset κ).powersetCard A).filter
            fun Aset ↦ (Aset ∩ S).card = 0).card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset κ).powersetCard A)
        (p := fun Aset ↦ (Aset ∩ S).card = 0)).symm
    have hsub_sdiff :
        ((Finset.univ : Finset κ).powersetCard A).filter (fun Aset ↦ (Aset ∩ S).card = 0) =
          (Finset.univ \ S).powersetCard A := by
      ext Aset
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.card_eq_zero]
      constructor
      · rintro ⟨hc, hinter⟩
        exact ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          fun hxS ↦ Finset.notMem_empty x (hinter ▸ Finset.mem_inter.mpr ⟨hx, hxS⟩)⟩, hc⟩
      · rintro ⟨hsub, hc⟩
        refine ⟨hc, Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
        obtain ⟨hxA, hxS⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_sdiff.mp (hsub hxA)).2 hxS
    have hcard_all : ((Finset.univ : Finset κ).powersetCard A).card =
        Nat.choose (Fintype.card κ) A := by
      simp [Finset.card_powersetCard]
    have hcard_zero :
        (((Finset.univ : Finset κ).powersetCard A).filter
          fun Aset ↦ (Aset ∩ S).card = 0).card =
        Nat.choose (Fintype.card κ - S.card) A := by
      rw [hsub_sdiff, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ]
    have hcard_nz :
        (((Finset.univ : Finset κ).powersetCard A).filter
          fun Aset ↦ (Aset ∩ S).card ≠ 0).card =
        Nat.choose (Fintype.card κ) A - Nat.choose (Fintype.card κ - S.card) A := by
      omega
    have hle_choose : Nat.choose (Fintype.card κ - S.card) A ≤ Nat.choose (Fintype.card κ) A :=
      Nat.choose_le_choose A (Nat.sub_le _ _)
    have hsum_ind :
        (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
          if (Aset ∩ S).card = 0 then (0 : ℝ) else 1) =
        ((((Finset.univ : Finset κ).powersetCard A).filter
          fun Aset ↦ (Aset ∩ S).card ≠ 0).card : ℝ) := by
      have hite :
          (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
            if (Aset ∩ S).card = 0 then (0 : ℝ) else (1 : ℝ)) =
          ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
            if (Aset ∩ S).card ≠ 0 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun Aset _ ↦ ?_
        by_cases hc : (Aset ∩ S).card = 0 <;> simp [hc]
      rw [hite, Finset.sum_boole]
    rw [hsum_ind, hcard_nz, Nat.cast_sub hle_choose]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  rw [eq_div_iff hS_pos.ne', mul_comm]
  exact hsum_S.trans hdisj_count

private lemma integral_uniformSubsetMeasure_real {κ : Type*} [Fintype κ]
    (A : ℕ) (f : Finset κ → ℝ) :
    ∫ Aset, f Aset ∂(uniformSubsetMeasure κ A) =
      (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ *
        ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, f Aset := by
  classical
  rw [uniformSubsetMeasure_def, integral_fintype Integrable.of_finite]
  have hcard : ((Finset.univ : Finset κ).powersetCard A).card = Nat.choose (Fintype.card κ) A := by
    simp [Finset.card_powersetCard]
  have hmass : ∀ Aset : Finset κ,
      (uniformOn ((Finset.univ : Finset κ).powersetCard A : Set (Finset κ))).real {Aset} =
        if Aset ∈ (Finset.univ : Finset κ).powersetCard A then
          (Nat.choose (Fintype.card κ) A : ℝ)⁻¹
        else 0 := by
    intro Aset
    rw [Measure.real,
      show ({Aset} : Set (Finset κ)) = (({Aset} : Finset (Finset κ)) : Set (Finset κ)) by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hcard]
    by_cases hAset : Aset ∈ (Finset.univ : Finset κ).powersetCard A
    · have hinter : (Finset.univ : Finset κ).powersetCard A ∩ {Aset} = {Aset} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hAset)
      rw [hinter]
      simp [hAset, div_eq_inv_mul]
    · simp [hAset]
  calc ∑ Aset : Finset κ,
          (uniformOn ((Finset.univ : Finset κ).powersetCard A : Set (Finset κ))).real {Aset} •
            f Aset
      = ∑ Aset : Finset κ, if Aset ∈ (Finset.univ : Finset κ).powersetCard A then
          (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ * f Aset else 0 :=
        Finset.sum_congr rfl fun Aset _ ↦ by
          rw [smul_eq_mul, hmass Aset]; split_ifs <;> simp
    _ = ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
          (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ * f Aset := by
        rw [← Finset.sum_filter]; congr 1; ext Aset; simp
    _ = (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ *
          ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, f Aset := by
        rw [Finset.mul_sum]

private lemma integral_uniformSubsetMeasure_vec {κ E : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℕ) (f : Finset κ → E) :
    ∫ Aset, f Aset ∂(uniformSubsetMeasure κ A) =
      (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ •
        ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, f Aset := by
  classical
  rw [uniformSubsetMeasure_def, integral_fintype Integrable.of_finite]
  have hcard : ((Finset.univ : Finset κ).powersetCard A).card = Nat.choose (Fintype.card κ) A := by
    simp [Finset.card_powersetCard]
  have hmass : ∀ Aset : Finset κ,
      (uniformOn ((Finset.univ : Finset κ).powersetCard A : Set (Finset κ))).real {Aset} =
        if Aset ∈ (Finset.univ : Finset κ).powersetCard A then
          (Nat.choose (Fintype.card κ) A : ℝ)⁻¹
        else 0 := by
    intro Aset
    rw [Measure.real,
      show ({Aset} : Set (Finset κ)) = (({Aset} : Finset (Finset κ)) : Set (Finset κ)) by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hcard]
    by_cases hAset : Aset ∈ (Finset.univ : Finset κ).powersetCard A
    · have hinter : (Finset.univ : Finset κ).powersetCard A ∩ {Aset} = {Aset} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hAset)
      rw [hinter]
      simp [hAset, div_eq_inv_mul]
    · simp [hAset]
  calc ∑ Aset : Finset κ,
          (uniformOn ((Finset.univ : Finset κ).powersetCard A : Set (Finset κ))).real {Aset} •
            f Aset
      = ∑ Aset : Finset κ, if Aset ∈ (Finset.univ : Finset κ).powersetCard A then
          (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ • f Aset else 0 :=
        Finset.sum_congr rfl fun Aset _ ↦ by rw [hmass Aset]; split_ifs <;> simp
    _ = ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
          (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ • f Aset := by
        rw [← Finset.sum_filter]; congr 1; ext Aset; simp
    _ = (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ •
          ∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, f Aset := by
        rw [Finset.smul_sum]

/-- Expectation of sample-normalized partial averaging under uniform without-replacement `A`-subset
sampling `uniformSubsetMeasure κ A` (`A ≤ Fintype.card κ`) for any nonempty subset `S : Finset κ`:
the expectation of `subsetAvg (Aset ∩ S) v` equals
`((N choose A - (N - |S|) choose A) / (|S| * (N choose A))) • ∑ i ∈ S, v i`. -/
theorem integral_subsetAvg_uniformSubsetMeasure {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Finset κ} (hS : S.Nonempty) {A : ℕ} (hAN : A ≤ Fintype.card κ)
    (v : κ → E) :
    ∫ Aset, subsetAvg (Aset ∩ S) v ∂(uniformSubsetMeasure κ A) =
      (((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - S.card) A : ℝ)) /
        ((S.card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ))) •
          ∑ i ∈ S, v i := by
  rw [integral_uniformSubsetMeasure_vec]
  have hsum_eq :
      (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, subsetAvg (Aset ∩ S) v) =
        ∑ i ∈ S,
          (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
            if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) • v i := by
    have hpt : ∀ Aset : Finset κ,
        subsetAvg (Aset ∩ S) v =
          ∑ i ∈ S, (if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) • v i := by
      intro Aset
      rw [subsetAvg_def]
      have hfilt : (∑ i ∈ S, (if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) • v i) =
          ∑ i ∈ Aset ∩ S, ((Aset ∩ S).card : ℝ)⁻¹ • v i := by
        have hif : (∑ i ∈ S, (if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) • v i) =
            ∑ i ∈ S, if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ • v i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
        rw [hif, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp [Finset.mem_inter, and_comm]) fun _ _ ↦ rfl
      rw [hfilt, ← Finset.smul_sum]
      by_cases hc : (Aset ∩ S).card = 0
      · have hemp : Aset ∩ S = ∅ := Finset.card_eq_zero.mp hc
        simp [hemp]
      · simp [hc]
    rw [Finset.sum_congr rfl fun Aset _ ↦ hpt Aset, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
  rw [hsum_eq]
  have hcoeff : ∀ i ∈ S,
      (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
        if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) =
      ((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - S.card) A : ℝ)) / (S.card : ℝ) :=
    fun i hi ↦ sum_powersetCard_inter_singleton_inv_card S A hi
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hcoeff i hi], ← Finset.smul_sum, smul_smul]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hNA_pos : (0 : ℝ) < (Nat.choose (Fintype.card κ) A : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hAN)
  have hden_pos : (0 : ℝ) < (S.card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ) :=
    mul_pos hS_pos hNA_pos
  congr 1
  rw [eq_div_iff hden_pos.ne']
  field_simp [hS_pos.ne', hNA_pos.ne']

/-- Vector-concatenated expectation of `blockPartialAgg` under uniform without-replacement
`A`-subset sampling (`A ≤ Fintype.card κ`) when each block's participating client set `Nset b`
(`b ∈ s`) is nonempty. -/
theorem integral_blockPartialAgg_uniformSubsetMeasure {κ ι β : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (s : Finset β) (B : β → Finset ι) (Nset : β → Finset κ)
    (hN : ∀ b ∈ s, (Nset b).Nonempty) {A : ℕ} (hAN : A ≤ Fintype.card κ)
    (v : κ → EuclideanSpace ℝ ι) :
    ∫ Aset, blockPartialAgg s B Nset Aset v ∂(uniformSubsetMeasure κ A) =
      ∑ b ∈ s, blockRestrict (B b)
        ((((Nat.choose (Fintype.card κ) A : ℝ) -
          (Nat.choose (Fintype.card κ - (Nset b).card) A : ℝ)) /
          (((Nset b).card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ))) •
            ∑ i ∈ Nset b, v i) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure κ A) :=
    isProbabilityMeasure_uniformSubsetMeasure hAN
  have hint : ∀ b ∈ s,
      Integrable (fun Aset ↦ blockRestrict (B b) (subsetAvg (Aset ∩ Nset b) v))
        (uniformSubsetMeasure κ A) := fun _ _ ↦ Integrable.of_finite
  simp_rw [blockPartialAgg_def]
  rw [MeasureTheory.integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    { toFun := blockRestrict (B b)
      map_add' := blockRestrict_add (B b)
      map_smul' := blockRestrict_smul (B b)
      cont := (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
        (continuous_pi fun j ↦ by
          by_cases hj : j ∈ B b
          · simpa [hj] using PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j
          · simpa [hj] using continuous_const) }
  change ∫ Aset, L (subsetAvg (Aset ∩ Nset b) v) ∂(uniformSubsetMeasure κ A) = _
  rw [L.integral_comp_comm Integrable.of_finite]
  exact congrArg L (integral_subsetAvg_uniformSubsetMeasure (hN b hb) hAN v)

/-- Second-moment bound for sample-normalized partial averaging under uniform without-replacement
`A`-subset sampling (`A ≤ Fintype.card κ`) for any nonempty subset `S : Finset κ`:
`𝔼[‖subsetAvg (Aset ∩ S) v‖^2] ≤
((N choose A - (N - |S|) choose A) / (|S| * (N choose A))) * ∑ i ∈ S, ‖v i‖^2`. -/
theorem integral_norm_subsetAvg_sq_le {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset κ} (hS : S.Nonempty) {A : ℕ} (hAN : A ≤ Fintype.card κ)
    (v : κ → E) :
    ∫ Aset, ‖subsetAvg (Aset ∩ S) v‖ ^ 2 ∂(uniformSubsetMeasure κ A) ≤
      (((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - S.card) A : ℝ)) /
        ((S.card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ))) *
          ∑ i ∈ S, ‖v i‖ ^ 2 := by
  rw [integral_uniformSubsetMeasure_real]
  have hpt : ∀ Aset : Finset κ,
      ‖subsetAvg (Aset ∩ S) v‖ ^ 2 ≤
        ∑ i ∈ S, (if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) * ‖v i‖ ^ 2 := by
    intro Aset
    rw [subsetAvg_def]
    by_cases hc : (Aset ∩ S).card = 0
    · simp only [hc, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
    · have hc_pos : (0 : ℝ) < ((Aset ∩ S).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      simp only [hc, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), mul_pow]
      have hcs : ‖∑ i ∈ Aset ∩ S, v i‖ ^ 2 ≤
          ((Aset ∩ S).card : ℝ) * ∑ i ∈ Aset ∩ S, ‖v i‖ ^ 2 := by
        have h1 : ‖∑ i ∈ Aset ∩ S, v i‖ ^ 2 ≤ (∑ i ∈ Aset ∩ S, ‖v i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        have h2 : (∑ i ∈ Aset ∩ S, ‖v i‖) ^ 2 ≤
            ((Aset ∩ S).card : ℝ) * ∑ i ∈ Aset ∩ S, ‖v i‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        exact h1.trans h2
      have hdiv : ((Aset ∩ S).card : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ Aset ∩ S, v i‖ ^ 2 ≤
          ((Aset ∩ S).card : ℝ)⁻¹ * ∑ i ∈ Aset ∩ S, ‖v i‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((Aset ∩ S).card : ℝ)⁻¹)
        have hsimp : ((Aset ∩ S).card : ℝ)⁻¹ ^ 2 *
            (((Aset ∩ S).card : ℝ) * ∑ i ∈ Aset ∩ S, ‖v i‖ ^ 2) =
            ((Aset ∩ S).card : ℝ)⁻¹ * ∑ i ∈ Aset ∩ S, ‖v i‖ ^ 2 := by
          field_simp [hc_pos.ne']
        exact hmul.trans_eq hsimp
      refine hdiv.trans_eq ?_
      rw [Finset.mul_sum]
      have hif : (∑ i ∈ S, (if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) * ‖v i‖ ^ 2) =
          ∑ i ∈ S, if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ * ‖v i‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [hif, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp [Finset.mem_inter, and_comm]) fun _ _ ↦ rfl
  have hsum_le :
      (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A, ‖subsetAvg (Aset ∩ S) v‖ ^ 2) ≤
        ∑ i ∈ S,
          (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
            if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) * ‖v i‖ ^ 2 := by
    refine (Finset.sum_le_sum fun Aset _ ↦ hpt Aset).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
  have hcoeff : ∀ i ∈ S,
      (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
        if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) =
      ((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - S.card) A : ℝ)) / (S.card : ℝ) :=
    fun i hi ↦ sum_powersetCard_inter_singleton_inv_card S A hi
  have hsum_coeff :
      (∑ i ∈ S,
        (∑ Aset ∈ (Finset.univ : Finset κ).powersetCard A,
          if i ∈ Aset then ((Aset ∩ S).card : ℝ)⁻¹ else 0) * ‖v i‖ ^ 2) =
      (((Nat.choose (Fintype.card κ) A : ℝ) -
        (Nat.choose (Fintype.card κ - S.card) A : ℝ)) / (S.card : ℝ)) *
          ∑ i ∈ S, ‖v i‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hcoeff i hi], ← Finset.mul_sum]
  rw [hsum_coeff] at hsum_le
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hNA_pos : (0 : ℝ) < (Nat.choose (Fintype.card κ) A : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hAN)
  have hden_pos : (0 : ℝ) < (S.card : ℝ) * (Nat.choose (Fintype.card κ) A : ℝ) :=
    mul_pos hS_pos hNA_pos
  have hchoose_inv_pos : (0 : ℝ) < (Nat.choose (Fintype.card κ) A : ℝ)⁻¹ :=
    inv_pos.mpr hNA_pos
  refine (mul_le_mul_of_nonneg_left hsum_le hchoose_inv_pos.le).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [eq_div_iff hden_pos.ne']
  field_simp [hS_pos.ne', hNA_pos.ne']

end SamplingExpectation

end Papers.arxiv_2407_19389
