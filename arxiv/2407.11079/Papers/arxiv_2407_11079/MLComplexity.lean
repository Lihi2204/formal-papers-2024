module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2407_11079.ProbitLikelihood
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# NP-Hardness of One-Bit Maximum-Likelihood MIMO Detection

This module formalizes Section III-A of Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and
Wing-Kin Ma, *"One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude
Retrieval Approach"* (`arXiv:2407.11079v1`), under standard Lean axioms:

* Symmetric Gaussian CDF product identity
  $\Phi(x)\Phi(-x) = \Phi(0)^2 - \left(\int_0^x \phi(t)\,dt\right)^2 \le \Phi(0)^2$ and unique
  global minimizer $x = 0$ of $-\log \Phi(x) - \log \Phi(-x)$ with minimum value $-2 \log \Phi(0)$.
* Algebraic reduction of the two-antenna ML problem to equal-sum `Partition`.
* Self-delimiting binary tape encoding of finite-precision signed integer MIMO instances and a
  polynomial-time Karp reduction from `Computability.partitionLanguage` and
  `Computability.posPartitionLanguage` to `oneBitMLDecisionLanguage`, proving
  `Computability.IsNPHard` and the $\mathrm{P} = \mathrm{NP}$ collapse consequence.

## Main declarations

* **Symmetric Gaussian CDF product lemma and ML partition reduction**:
  `Papers.arxiv_2407_11079.stdNormalCdf_mul_stdNormalCdf_neg_eq`,
  `Papers.arxiv_2407_11079.stdNormalCdf_mul_stdNormalCdf_neg_le`,
  `Papers.arxiv_2407_11079.stdNormalCdf_mul_stdNormalCdf_neg_eq_sq_iff`,
  `Papers.arxiv_2407_11079.two_mul_negLog_stdNormalCdf_zero_le`,
  `Papers.arxiv_2407_11079.negLog_stdNormalCdf_add_neg_eq_iff`,
  `Papers.arxiv_2407_11079.mlMinVal_mlPartition_eq_iff_hasEqualPartition`,
  `Papers.arxiv_2407_11079.mlMinVal_mlPartition_le_iff_hasEqualPartition`.
* **NP-hardness of One-Bit ML MIMO Detection**:
  `Papers.arxiv_2407_11079.encodeSignedInt`,
  `Papers.arxiv_2407_11079.OneBitMLDecisionInst`,
  `Papers.arxiv_2407_11079.oneBitMLDecisionLanguage`,
  `Papers.arxiv_2407_11079.mem_oneBitMLDecisionLanguage_iff_exists_probit_likelihood_ge`,
  `Papers.arxiv_2407_11079.encodeOneBitMLDecisionInst`,
  `Papers.arxiv_2407_11079.encodeOneBitMLDecisionInst_injective`,
  `Papers.arxiv_2407_11079.partitionToMLDecisionInst`,
  `Papers.arxiv_2407_11079.polyTimeManyOneReducible_posPartition_oneBitML`,
  `Papers.arxiv_2407_11079.isNPHard_oneBitMLDecisionLanguage`,
  `Papers.arxiv_2407_11079.inP_threeSAT_and_partition_of_inP_oneBitML`.

## Source correspondence

`arXiv:2407.11079v1` (`maindraftarxiv.tex`):

* Section III-A (`\label{Lem:ML_NP}`, lines 535–591):
  unique minimum of $-\log \Phi(x) - \log \Phi(-x)$, polynomial-time reduction from `Partition`,
  NP-hardness of One-Bit ML MIMO detection, and $\mathrm{P} = \mathrm{NP}$ consequence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11079

open Computability

/-! ### 1. Symmetric Gaussian CDF product identity and ML partition characterization -/

/-- Exact difference-of-squares identity
$\Phi(x)\Phi(-x) = \Phi(0)^2 - \left(\int_0^x \phi(t)\,dt\right)^2$. -/
theorem stdNormalCdf_mul_stdNormalCdf_neg_eq (x : ℝ) :
    stdNormalCdf x * stdNormalCdf (-x) =
      stdNormalCdf 0 ^ 2 - (∫ t in (0 : ℝ)..x, stdNormalPdf t) ^ 2 := by
  have h1 : stdNormalCdf x = stdNormalCdf 0 + ∫ t in (0 : ℝ)..x, stdNormalPdf t := by
    linarith [stdNormalCdf_sub_stdNormalCdf 0 x]
  have h2 : stdNormalCdf (-x) = stdNormalCdf 0 - ∫ t in (0 : ℝ)..x, stdNormalPdf t := by
    linarith [stdNormalCdf_neg x, stdNormalCdf_zero, stdNormalCdf_sub_stdNormalCdf 0 x]
  rw [h1, h2]
  ring

/-- Upper bound $\Phi(x)\Phi(-x) \le \Phi(0)^2$ for all $x \in \mathbb{R}$. -/
theorem stdNormalCdf_mul_stdNormalCdf_neg_le (x : ℝ) :
    stdNormalCdf x * stdNormalCdf (-x) ≤ stdNormalCdf 0 ^ 2 := by
  rw [stdNormalCdf_mul_stdNormalCdf_neg_eq]
  nlinarith [sq_nonneg (∫ t in (0 : ℝ)..x, stdNormalPdf t)]

/-- Equality $\Phi(x)\Phi(-x) = \Phi(0)^2$ holds if and only if $x = 0$. -/
theorem stdNormalCdf_mul_stdNormalCdf_neg_eq_sq_iff (x : ℝ) :
    stdNormalCdf x * stdNormalCdf (-x) = stdNormalCdf 0 ^ 2 ↔ x = 0 := by
  constructor
  · intro heq
    rw [stdNormalCdf_mul_stdNormalCdf_neg_eq] at heq
    have hsq : (∫ t in (0 : ℝ)..x, stdNormalPdf t) ^ 2 = 0 := by linarith
    have hint : ∫ t in (0 : ℝ)..x, stdNormalPdf t = 0 := sq_eq_zero_iff.mp hsq
    rw [← stdNormalCdf_sub_stdNormalCdf 0 x, sub_eq_zero] at hint
    exact strictMono_stdNormalCdf.injective hint
  · rintro rfl
    rw [neg_zero, sq]

/-- Global lower bound $-2 \log \Phi(0) \le -\log \Phi(x) - \log \Phi(-x)$ on $\mathbb{R}$. -/
theorem two_mul_negLog_stdNormalCdf_zero_le (x : ℝ) :
    -2 * Real.log (stdNormalCdf 0) ≤
      -Real.log (stdNormalCdf x) - Real.log (stdNormalCdf (-x)) := by
  have hpos_prod : 0 < stdNormalCdf x * stdNormalCdf (-x) :=
    mul_pos (stdNormalCdf_pos x) (stdNormalCdf_pos (-x))
  have hlog_le : Real.log (stdNormalCdf x * stdNormalCdf (-x)) ≤ Real.log (stdNormalCdf 0 ^ 2) :=
    Real.log_le_log hpos_prod (stdNormalCdf_mul_stdNormalCdf_neg_le x)
  rw [Real.log_mul (stdNormalCdf_pos x).ne' (stdNormalCdf_pos (-x)).ne', Real.log_pow] at hlog_le
  push_cast at hlog_le
  linarith

/-- Unique minimizer characterization: $-\log \Phi(x) - \log \Phi(-x) = -2 \log \Phi(0)$ iff
$x = 0$. -/
theorem negLog_stdNormalCdf_add_neg_eq_iff (x : ℝ) :
    -Real.log (stdNormalCdf x) - Real.log (stdNormalCdf (-x)) =
      -2 * Real.log (stdNormalCdf 0) ↔ x = 0 := by
  constructor
  · intro heq
    have hlog_eq : Real.log (stdNormalCdf x * stdNormalCdf (-x)) =
        Real.log (stdNormalCdf 0 ^ 2) := by
      rw [Real.log_mul (stdNormalCdf_pos x).ne' (stdNormalCdf_pos (-x)).ne', Real.log_pow]
      push_cast
      linarith
    have hprod_eq : stdNormalCdf x * stdNormalCdf (-x) = stdNormalCdf 0 ^ 2 :=
      Real.log_injOn_pos (mul_pos (stdNormalCdf_pos x) (stdNormalCdf_pos (-x)))
        (sq_pos_of_pos (stdNormalCdf_pos 0)) hlog_eq
    exact (stdNormalCdf_mul_stdNormalCdf_neg_eq_sq_iff x).mp hprod_eq
  · rintro rfl
    rw [neg_zero]
    ring

/-- On the two-row partition reduction instance, `mlMinVal` is bounded below by
`-2 * Real.log (stdNormalCdf 0)`. -/
theorem two_mul_negLog_stdNormalCdf_zero_le_mlMinVal_mlPartition {n : ℕ} (w : Fin n → ℝ) :
    -2 * Real.log (stdNormalCdf 0) ≤ mlMinVal (mlPartitionH w) mlPartitionR 1 := by
  obtain ⟨xStar, hxOpt, hxVal⟩ := exists_isMLOptimal (mlPartitionH w) mlPartitionR 1
  rw [← hxVal, mlObjective_mlPartition]
  exact two_mul_negLog_stdNormalCdf_zero_le (dotProduct w xStar)

/-- `mlMinVal` on the partition reduction instance equals `-2 * Real.log (stdNormalCdf 0)` iff
there exists a binary vector orthogonal to `w`. -/
theorem mlMinVal_mlPartition_eq_iff_exists_dotProduct_eq_zero {n : ℕ} (w : Fin n → ℝ) :
    mlMinVal (mlPartitionH w) mlPartitionR 1 = -2 * Real.log (stdNormalCdf 0) ↔
      ∃ x : Fin n → ℝ, IsBinaryVec x ∧ dotProduct w x = 0 := by
  constructor
  · intro hmin
    obtain ⟨xStar, hxOpt, hxVal⟩ := exists_isMLOptimal (mlPartitionH w) mlPartitionR 1
    rw [hmin, mlObjective_mlPartition] at hxVal
    exact ⟨xStar, (isMLOptimal_iff.mp hxOpt).1, (negLog_stdNormalCdf_add_neg_eq_iff _).mp hxVal⟩
  · rintro ⟨x, hxBin, hdot⟩
    refine le_antisymm ?_ (two_mul_negLog_stdNormalCdf_zero_le_mlMinVal_mlPartition w)
    have hle := mlMinVal_le_of_isBinaryVec (H := mlPartitionH w) (r := mlPartitionR) (σ := 1) hxBin
    rw [mlObjective_mlPartition, hdot, neg_zero] at hle
    linarith

/-- `mlMinVal` on the partition reduction instance equals `-2 * Real.log (stdNormalCdf 0)` iff
`w` admits an equal-sum partition. -/
theorem mlMinVal_mlPartition_eq_iff_hasEqualPartition {n : ℕ} (w : Fin n → ℝ) :
    mlMinVal (mlPartitionH w) mlPartitionR 1 = -2 * Real.log (stdNormalCdf 0) ↔
      HasEqualPartition w := by
  rw [mlMinVal_mlPartition_eq_iff_exists_dotProduct_eq_zero,
    hasEqualPartition_iff_exists_isBinaryVec_dotProduct_eq_zero]

/-- Threshold form of the ML partition reduction:
`mlMinVal ≤ -2 * Real.log (stdNormalCdf 0)` iff `w` admits an equal-sum partition. -/
theorem mlMinVal_mlPartition_le_iff_hasEqualPartition {n : ℕ} (w : Fin n → ℝ) :
    mlMinVal (mlPartitionH w) mlPartitionR 1 ≤ -2 * Real.log (stdNormalCdf 0) ↔
      HasEqualPartition w := by
  rw [← mlMinVal_mlPartition_eq_iff_hasEqualPartition]
  exact ⟨fun hle ↦ le_antisymm hle (two_mul_negLog_stdNormalCdf_zero_le_mlMinVal_mlPartition w),
    fun heq ↦ heq.le⟩

/-! ### 2. Prefix-free binary encoding of signed integer MIMO instances -/

/-- Equivalence between `HasEqualPartition` on `(fun j ↦ (ds[j.1] : ℝ))` and membership in
`Computability.partitionLanguage`. -/
theorem hasEqualPartition_list_iff_mem_partitionLanguage (ds : List ℕ) :
    HasEqualPartition (fun j : Fin ds.length ↦ (ds[j.1] : ℝ)) ↔ ds ∈ partitionLanguage := by
  rw [mem_partitionLanguage_iff_twoWayPartitionImb_eq_zero, Finset.twoWayPartitionImb_eq_zero_iff,
    hasEqualPartition_iff]
  constructor
  · rintro ⟨S₁, S₂, hunion, hdisj, heq⟩
    have hcomp : S₂ = S₁ᶜ := by
      ext i
      simp only [Finset.mem_compl]
      exact ⟨fun hi2 hi1 ↦ Finset.disjoint_left.mp hdisj hi1 hi2, fun hnot ↦ by
        have hu : i ∈ S₁ ∪ S₂ := by rw [hunion]; exact Finset.mem_univ i
        exact (Finset.mem_union.mp hu).resolve_left hnot⟩
    rw [hcomp] at heq
    exact ⟨S₁, heq⟩
  · rintro ⟨E, hE⟩
    exact ⟨E, Eᶜ, Finset.union_compl E, disjoint_compl_right, hE⟩

/-- Self-delimiting binary encoding of a signed integer `z : ℤ`, extending `encodeBinaryNat` on
nonnegative integers (`0 ↦ [false, false]`, `z > 0 ↦ [true, b₀, ...] ++ [false, false]`,
`z < 0 ↦ [false, true, true, b₀, ...] ++ [false, false]`). -/
def encodeSignedInt (z : ℤ) : List Bool :=
  if 0 ≤ z then
    (encodeBinaryNat z.natAbs).flatMap (fun b ↦ [true, b]) ++ [false, false]
  else
    [false, true] ++ (encodeBinaryNat z.natAbs).flatMap (fun b ↦ [true, b]) ++ [false, false]

theorem encodeSignedInt_def (z : ℤ) :
    encodeSignedInt z =
      if 0 ≤ z then
        (encodeBinaryNat z.natAbs).flatMap (fun b ↦ [true, b]) ++ [false, false]
      else
        [false, true] ++ (encodeBinaryNat z.natAbs).flatMap (fun b ↦ [true, b]) ++
          [false, false] := by rfl

private lemma bitPairs_append_inj {bs₁ bs₂ r₁ r₂ : List Bool}
    (h : bs₁.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₁ =
      bs₂.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₂) :
    bs₁ = bs₂ ∧ r₁ = r₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => simpa using h
    | cons _ _ => simp at h
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at h
    | cons b₂ bs₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨hbs, hr⟩ := ih ht
      exact ⟨congrArg (b₁ :: ·) hbs, hr⟩

private lemma encodeBinaryNat_ne_nil_of_pos {n : ℕ} (hn : 0 < n) : encodeBinaryNat n ≠ [] := by
  intro hnil
  have h0 : n = 0 := encodeBinaryNat_injective (hnil.trans encodeBinaryNat_zero.symm)
  omega

/-- Prefix-free unique decodability of `encodeSignedInt`. -/
theorem encodeSignedInt_append_inj {z₁ z₂ : ℤ} {r₁ r₂ : List Bool}
    (h : encodeSignedInt z₁ ++ r₁ = encodeSignedInt z₂ ++ r₂) :
    z₁ = z₂ ∧ r₁ = r₂ := by
  by_cases hz1 : 0 ≤ z₁
  · by_cases hz10 : z₁ = 0
    · subst hz10
      have hlhs : encodeSignedInt 0 ++ r₁ = false :: false :: r₁ := by
        simp [encodeSignedInt_def]
      rw [hlhs] at h
      by_cases hz2 : 0 ≤ z₂
      · by_cases hz20 : z₂ = 0
        · subst hz20
          simpa [encodeSignedInt_def] using h
        · obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil
            (encodeBinaryNat_ne_nil_of_pos (Int.natAbs_pos.mpr hz20))
          simp [encodeSignedInt_def, hz2, hbs] at h
      · simp [encodeSignedInt_def, hz2] at h
    · obtain ⟨b₁, bs₁, hbs₁⟩ := List.exists_cons_of_ne_nil
        (encodeBinaryNat_ne_nil_of_pos (Int.natAbs_pos.mpr hz10))
      by_cases hz2 : 0 ≤ z₂
      · simp only [encodeSignedInt_def, hz1, hz2, ↓reduceIte, List.append_assoc] at h
        obtain ⟨hb, hr⟩ := bitPairs_append_inj (by simpa [List.append_assoc] using h)
        have hnat : z₁.natAbs = z₂.natAbs := encodeBinaryNat_injective hb
        exact ⟨by omega, hr⟩
      · simp [encodeSignedInt_def, hz1, hz2, hbs₁] at h
  · by_cases hz2 : 0 ≤ z₂
    · by_cases hz20 : z₂ = 0
      · subst hz20
        simp [encodeSignedInt_def, hz1] at h
      · obtain ⟨b₂, bs₂, hbs₂⟩ := List.exists_cons_of_ne_nil
          (encodeBinaryNat_ne_nil_of_pos (Int.natAbs_pos.mpr hz20))
        simp [encodeSignedInt_def, hz1, hz2, hbs₂] at h
    · simp only [encodeSignedInt_def, hz1, hz2, ↓reduceIte, List.cons_append,
        List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hb, hr⟩ := bitPairs_append_inj (by simpa [List.append_assoc] using h)
      have hnat : z₁.natAbs = z₂.natAbs := encodeBinaryNat_injective hb
      exact ⟨by omega, hr⟩

/-- Prefix-free decodability of equal-length lists of signed integers under `encodeSignedInt`. -/
theorem encodeSignedInt_list_append_inj {zs₁ zs₂ : List ℤ} {r₁ r₂ : List Bool}
    (hlen : zs₁.length = zs₂.length)
    (h : zs₁.flatMap encodeSignedInt ++ r₁ = zs₂.flatMap encodeSignedInt ++ r₂) :
    zs₁ = zs₂ ∧ r₁ = r₂ := by
  induction zs₁ generalizing zs₂ with
  | nil =>
    cases zs₂ with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons z₁ zs₁ ih =>
    cases zs₂ with
    | nil => simp at hlen
    | cons z₂ zs₂ =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hz, hrest⟩ := encodeSignedInt_append_inj h
      obtain ⟨hzs, hr⟩ := ih (Nat.succ.inj hlen) hrest
      exact ⟨hz ▸ hzs ▸ rfl, hr⟩

/-- Prefix-free decodability of unary headers `List.replicate m true ++ [false]`. -/
theorem replicate_true_false_append_inj {m₁ m₂ : ℕ} {r₁ r₂ : List Bool}
    (h : List.replicate m₁ true ++ [false] ++ r₁ = List.replicate m₂ true ++ [false] ++ r₂) :
    m₁ = m₂ ∧ r₁ = r₂ := by
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero => simpa using h
    | succ m₂ => simp [List.replicate_succ] at h
  | succ m₁ ih =>
    cases m₂ with
    | zero => simp [List.replicate_succ] at h
    | succ m₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hm, hr⟩ := ih h
      exact ⟨congrArg Nat.succ hm, hr⟩

/-- Row-major flattening of integer matrices via `List.ofFn` is injective. -/
theorem flattenMatrixInt_inj {M N : ℕ} {A B : Matrix (Fin M) (Fin N) ℤ}
    (h : ((List.finRange M).flatMap fun i ↦ List.ofFn (A i)) =
      ((List.finRange M).flatMap fun i ↦ List.ofFn (B i))) :
    A = B := by
  have hrows : ∀ L : List (Fin M),
      (L.flatMap fun i ↦ List.ofFn (A i)) = (L.flatMap fun i ↦ List.ofFn (B i)) →
        ∀ i ∈ L, A i = B i := by
    intro L
    induction L with
    | nil => intro _ i hi; cases hi
    | cons i₀ L ih =>
      intro heq i hi
      simp only [List.flatMap_cons] at heq
      obtain ⟨hrow, hrest⟩ := List.append_inj heq (by simp)
      rcases List.mem_cons.mp hi with rfl | hiL
      · exact List.ofFn_injective hrow
      · exact ih hrest i hiL
  ext i j
  exact congrFun (hrows (List.finRange M) h i (List.mem_finRange i)) j

/-- On nonnegative natural-number lists, `encodeSignedInt` agrees identically with
`Computability.encodeBinaryNatList`. -/
theorem encodeSignedInt_natCast_list (ds : List ℕ) :
    (ds.map (Nat.cast : ℕ → ℤ)).flatMap encodeSignedInt = encodeBinaryNatList ds := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.flatMap_cons, encodeBinaryNatList_cons, ← ih]
    simp [encodeSignedInt_def, List.append_assoc]

private lemma flatMap_pair_even_len (bs : List Bool) :
    (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

private lemma encodeBinaryNatList_even_len (ds : List ℕ) :
    ∃ k : ℕ, (encodeBinaryNatList ds).length = 2 * k := by
  induction ds with
  | nil => exact ⟨0, by simp⟩
  | cons d ds ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨(encodeBinaryNat d).length + 1 + k, ?_⟩
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, flatMap_pair_even_len, hk]
    simp
    omega

private lemma count_false_even_append {A R : List Bool} {a b : ℕ}
    (hA : A.length = 2 * a) (hR : R.length = 2 * b) :
    ((List.range ((A ++ R).length / 2)).filter fun p ↦ !(A ++ R).getD (2 * p) false).length =
      ((List.range a).filter fun p ↦ !A.getD (2 * p) false).length +
        ((List.range b).filter fun q ↦ !R.getD (2 * q) false).length := by
  have hdiv : (A ++ R).length / 2 = a + b := by
    rw [List.length_append, hA, hR]; omega
  rw [hdiv, List.range_add, List.filter_append, List.length_append]
  congr 1
  · congr 1
    refine List.filter_congr fun p hp ↦ ?_
    have hp_lt : 2 * p < A.length := by rw [List.mem_range] at hp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hp_lt]
  · rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun q _ ↦ ?_
    have hge : A.length ≤ 2 * (a + q) := by omega
    have hsub : 2 * (a + q) - A.length = 2 * q := by omega
    simp [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub]

private lemma getD_two_mul_flatMap_pair (bs : List Bool) :
    ∀ p < bs.length, ((bs.flatMap fun b ↦ [true, b]) ++ [false, false]).getD (2 * p) false =
      true := by
  induction bs with
  | nil => intro p hp; simp at hp
  | cons b bs ih =>
    intro p hp
    cases p with
    | zero => rfl
    | succ p =>
      simp only [List.length_cons] at hp
      have hp' : p < bs.length := by omega
      simpa [Nat.mul_succ, List.flatMap_cons] using ih p hp'

/-- Counting `[false, false]` delimiter pairs in `encodeBinaryNatList ds` recovers `ds.length`. -/
theorem count_delim_encodeBinaryNatList (ds : List ℕ) :
    ((List.range ((encodeBinaryNatList ds).length / 2)).filter
      fun p ↦ !(encodeBinaryNatList ds).getD (2 * p) false).length = ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    let pre : List Bool := (encodeBinaryNat d).flatMap (fun b ↦ [true, b])
    let tok : List Bool := pre ++ [false, false]
    have hpre_len : pre.length = 2 * (encodeBinaryNat d).length :=
      flatMap_pair_even_len (encodeBinaryNat d)
    have htok_len : tok.length = 2 * ((encodeBinaryNat d).length + 1) := by
      rw [ List.length_append, hpre_len ]; simp; omega
    rcases encodeBinaryNatList_even_len ds with ⟨b, hb⟩
    have hcons : encodeBinaryNatList (d :: ds) = tok ++ encodeBinaryNatList ds := by
      simp [tok, pre, encodeBinaryNatList_cons, List.append_assoc]
    rw [hcons, count_false_even_append htok_len hb]
    have hb_div : (encodeBinaryNatList ds).length / 2 = b := by omega
    rw [← hb_div, ih]
    have htok_cnt : ((List.range ((encodeBinaryNat d).length + 1)).filter
        fun p ↦ !tok.getD (2 * p) false).length = 1 := by
      rw [List.range_succ, List.filter_append, List.length_append]
      have hpre : List.filter (fun p ↦ !tok.getD (2 * p) false)
          (List.range (encodeBinaryNat d).length) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have htrue : tok.getD (2 * p) false = true :=
          getD_two_mul_flatMap_pair (encodeBinaryNat d) p (List.mem_range.mp hp)
        rw [htrue]
        decide
      have hlast : tok.getD (2 * (encodeBinaryNat d).length) false = false := by
        rw [← hpre_len]
        simp [tok, List.getD_eq_getElem?_getD]
      rw [hpre, List.length_nil, zero_add, List.filter_cons_of_pos (by rw [hlast]; decide),
        List.filter_nil, List.length_singleton]
    rw [htok_cnt]
    simp [Nat.add_comm]

/-- Counting `[false, false]` delimiter pairs in a binary list is computable in polynomial time. -/
theorem computableInPolyTime_delimCount :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L : List Bool ↦
        ((List.range (L.length / 2)).filter fun p ↦ !L.getD (2 * p) false).length) := by
  let enc0 := (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  have hB : ComputableInPolyTime enc0 unaryUnit (fun L : List Bool ↦ L.length / 2) :=
    ((computableInPolyTime_length enc0).prodMk
      (computableInPolyTime_const enc0 unaryUnit 2)).comp computableInPolyTime_div_unary
  have hPred : ComputableInPolyTime enc1 encodeBool
      (fun q : List Bool × ℕ ↦ !q.1.getD (2 * q.2) false) := by
    have h2p : ComputableInPolyTime enc1 unaryUnit (fun q : List Bool × ℕ ↦ 2 * q.2) :=
      ((computableInPolyTime_const enc1 unaryUnit 2).prodMk
        (computableInPolyTime_snd enc0 unaryUnit)).comp computableInPolyTime_mul_unary
    have hget : ComputableInPolyTime enc1 encodeBool
        (fun q : List Bool × ℕ ↦ q.1.getD (2 * q.2) false) :=
      ((computableInPolyTime_fst enc0 unaryUnit).prodMk h2p).comp computableInPolyTime_list_getD
    exact hget.not
  exact hB.count_lt hPred

/-- Appending two polynomial-time Boolean list transformations is computable in polynomial time. -/
theorem computableInPolyTime_append_bool {f g : List Bool → List Bool}
    (hf : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ f L ++ g L) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

/-! ### 3. NP-Hardness of One-Bit ML MIMO Detection -/

/-- Discrete finite-precision instance of the One-Bit ML MIMO decision problem: an integer channel
matrix $H \in \mathbb{Z}^{M \times N}$, received sign vector $r \in \{-1, 1\}^M$, positive integer
noise standard deviation $\sigma = \text{noisePos} + 1$, and positive rational probit likelihood
threshold $q = (\text{likNumPos} + 1) / (\text{likDenPos} + 1)$. -/
structure OneBitMLDecisionInst where
  /-- Number of receive antennas $M$. -/
  numRx : ℕ
  /-- Number of transmit users $N$. -/
  numTx : ℕ
  /-- Integer MIMO channel matrix $H \in \mathbb{Z}^{M \times N}$. -/
  channel : Matrix (Fin numRx) (Fin numTx) ℤ
  /-- Received one-bit sign vector (`true` $\mapsto 1$, `false` $\mapsto -1$). -/
  obsSign : Fin numRx → Bool
  /-- Shifted positive integer noise scale ($\sigma = \text{noisePos} + 1$). -/
  noisePos : ℕ
  /-- Shifted numerator of the positive rational likelihood threshold. -/
  likNumPos : ℕ
  /-- Shifted denominator of the positive rational likelihood threshold. -/
  likDenPos : ℕ

/-- Real-valued channel matrix $H \in \mathbb{R}^{M \times N}$ of a discrete ML instance. -/
def OneBitMLDecisionInst.realChannel (inst : OneBitMLDecisionInst) :
    Matrix (Fin inst.numRx) (Fin inst.numTx) ℝ :=
  Matrix.of fun i j ↦ (inst.channel i j : ℝ)

@[simp]
theorem OneBitMLDecisionInst.realChannel_apply (inst : OneBitMLDecisionInst)
    (i : Fin inst.numRx) (j : Fin inst.numTx) :
    inst.realChannel i j = (inst.channel i j : ℝ) := by rfl

/-- Real-valued sign observation vector $r \in \{-1, 1\}^M$ of a discrete ML instance. -/
def OneBitMLDecisionInst.realObs (inst : OneBitMLDecisionInst) : Fin inst.numRx → ℝ :=
  fun i ↦ if inst.obsSign i then 1 else -1

@[simp]
theorem OneBitMLDecisionInst.realObs_apply (inst : OneBitMLDecisionInst) (i : Fin inst.numRx) :
    inst.realObs i = if inst.obsSign i then 1 else -1 := by rfl

/-- Every discrete ML instance has a binary observation vector in `{-1, 1}^M`. -/
theorem OneBitMLDecisionInst.isBinaryVec_realObs (inst : OneBitMLDecisionInst) :
    IsBinaryVec inst.realObs := by
  rw [isBinaryVec_iff]
  intro i
  cases h : inst.obsSign i <;> simp [OneBitMLDecisionInst.realObs_apply, h]

/-- Positive noise standard deviation $\sigma = \text{noisePos} + 1 > 0$. -/
def OneBitMLDecisionInst.realSigma (inst : OneBitMLDecisionInst) : ℝ :=
  (inst.noisePos + 1 : ℝ)

theorem OneBitMLDecisionInst.realSigma_def (inst : OneBitMLDecisionInst) :
    inst.realSigma = (inst.noisePos + 1 : ℝ) := by rfl

theorem OneBitMLDecisionInst.realSigma_pos (inst : OneBitMLDecisionInst) :
    0 < inst.realSigma := by
  rw [OneBitMLDecisionInst.realSigma_def]
  positivity

/-- Positive rational probit likelihood threshold $q \in \mathbb{Q}_{>0}$ cast to $\mathbb{R}$. -/
noncomputable def OneBitMLDecisionInst.likelihoodThreshold (inst : OneBitMLDecisionInst) : ℝ :=
  (inst.likNumPos + 1 : ℝ) / (inst.likDenPos + 1 : ℝ)

theorem OneBitMLDecisionInst.likelihoodThreshold_def (inst : OneBitMLDecisionInst) :
    inst.likelihoodThreshold = (inst.likNumPos + 1 : ℝ) / (inst.likDenPos + 1 : ℝ) := by rfl

theorem OneBitMLDecisionInst.likelihoodThreshold_pos (inst : OneBitMLDecisionInst) :
    0 < inst.likelihoodThreshold := by
  rw [OneBitMLDecisionInst.likelihoodThreshold_def]
  positivity

/-- Equivalent negative log-likelihood threshold $-\log q$. -/
noncomputable def OneBitMLDecisionInst.nllThreshold (inst : OneBitMLDecisionInst) : ℝ :=
  -Real.log inst.likelihoodThreshold

theorem OneBitMLDecisionInst.nllThreshold_def (inst : OneBitMLDecisionInst) :
    inst.nllThreshold = -Real.log inst.likelihoodThreshold := by rfl

/-- Decision language for One-Bit ML MIMO detection: instances admitting a binary transmit vector
$x \in \{-1, 1\}^N$ with negative log-likelihood objective at most $-\log q$ (equivalently,
Gaussian probit likelihood $\mathbb{P}(\mathrm{sgn}(H x + v) = r) \ge q$). -/
def oneBitMLDecisionLanguage : Set OneBitMLDecisionInst :=
  {inst | mlMinVal inst.realChannel inst.realObs inst.realSigma ≤ inst.nllThreshold}

theorem oneBitMLDecisionLanguage_def :
    oneBitMLDecisionLanguage =
      {inst | mlMinVal inst.realChannel inst.realObs inst.realSigma ≤ inst.nllThreshold} := by rfl

theorem mem_oneBitMLDecisionLanguage_iff (inst : OneBitMLDecisionInst) :
    inst ∈ oneBitMLDecisionLanguage ↔
      mlMinVal inst.realChannel inst.realObs inst.realSigma ≤ inst.nllThreshold := by rfl

/-- Equivalence between `oneBitMLDecisionLanguage` and attaining probit likelihood at least
`inst.likelihoodThreshold` under the white Gaussian noise measure `gaussianNoiseMeasure`. -/
theorem mem_oneBitMLDecisionLanguage_iff_exists_probit_likelihood_ge
    (inst : OneBitMLDecisionInst) :
    inst ∈ oneBitMLDecisionLanguage ↔
      ∃ x : Fin inst.numTx → ℝ, IsBinaryVec x ∧
        inst.likelihoodThreshold ≤
          (gaussianNoiseMeasure inst.numRx inst.realSigma).real
            {v : Fin inst.numRx → ℝ | probitObs inst.realChannel x v = inst.realObs} := by
  rw [mem_oneBitMLDecisionLanguage_iff, OneBitMLDecisionInst.nllThreshold_def]
  have hprob_pos : ∀ x : Fin inst.numTx → ℝ,
      0 < (gaussianNoiseMeasure inst.numRx inst.realSigma).real
        {v : Fin inst.numRx → ℝ | probitObs inst.realChannel x v = inst.realObs} := by
    intro x
    rw [measureReal_probitObs_eq_prod_stdNormalCdf inst.realChannel inst.isBinaryVec_realObs
      inst.realSigma_pos x]
    exact Finset.prod_pos fun _ _ ↦ stdNormalCdf_pos _
  constructor
  · intro hle
    obtain ⟨xStar, hxOpt, hxVal⟩ :=
      exists_isMLOptimal inst.realChannel inst.realObs inst.realSigma
    have hxBin : IsBinaryVec xStar := (isMLOptimal_iff.mp hxOpt).1
    refine ⟨xStar, hxBin, ?_⟩
    rw [← hxVal, ← neg_log_measureReal_probitObs_eq_mlObjective inst.realChannel
      inst.isBinaryVec_realObs inst.realSigma_pos xStar] at hle
    exact (Real.log_le_log_iff inst.likelihoodThreshold_pos (hprob_pos xStar)).mp (by linarith)
  · rintro ⟨x, hxBin, hge⟩
    have hle := mlMinVal_le_of_isBinaryVec
      (H := inst.realChannel) (r := inst.realObs) (σ := inst.realSigma) hxBin
    rw [← neg_log_measureReal_probitObs_eq_mlObjective inst.realChannel
      inst.isBinaryVec_realObs inst.realSigma_pos x] at hle
    have hlog := Real.log_le_log inst.likelihoodThreshold_pos hge
    linarith

/-- Self-delimiting binary tape encoding of `OneBitMLDecisionInst`, encoding matrix entries, noise
scale, and likelihood threshold numerator/denominator in compact binary via `encodeSignedInt`. -/
def encodeOneBitMLDecisionInst (inst : OneBitMLDecisionInst) : List Bool :=
  List.replicate inst.numRx true ++ [false] ++
    (List.replicate inst.numTx true ++ [false]) ++
    List.ofFn inst.obsSign ++
    encodeSignedInt inst.noisePos ++
    encodeSignedInt inst.likNumPos ++
    encodeSignedInt inst.likDenPos ++
    (((List.finRange inst.numRx).flatMap fun i ↦ List.ofFn (inst.channel i)).flatMap
      encodeSignedInt)

theorem encodeOneBitMLDecisionInst_def (inst : OneBitMLDecisionInst) :
    encodeOneBitMLDecisionInst inst =
      List.replicate inst.numRx true ++ [false] ++
        (List.replicate inst.numTx true ++ [false]) ++
        List.ofFn inst.obsSign ++
        encodeSignedInt inst.noisePos ++
        encodeSignedInt inst.likNumPos ++
        encodeSignedInt inst.likDenPos ++
        (((List.finRange inst.numRx).flatMap fun i ↦ List.ofFn (inst.channel i)).flatMap
          encodeSignedInt) := by rfl

/-- `encodeOneBitMLDecisionInst` is injective on all discrete ML instances. -/
theorem encodeOneBitMLDecisionInst_injective : Function.Injective encodeOneBitMLDecisionInst := by
  rintro ⟨M₁, N₁, H₁, r₁, σ₁, a₁, b₁⟩ ⟨M₂, N₂, H₂, r₂, σ₂, a₂, b₂⟩ h
  simp only [encodeOneBitMLDecisionInst_def] at h
  obtain ⟨rfl, h⟩ := replicate_true_false_append_inj (by simpa [List.append_assoc] using h)
  obtain ⟨rfl, h⟩ := replicate_true_false_append_inj (by simpa [List.append_assoc] using h)
  obtain ⟨hr_eq, h⟩ := List.append_inj (s₁ := List.ofFn r₁) (s₂ := List.ofFn r₂)
    (by simpa [List.append_assoc] using h) (by simp)
  have hr : r₁ = r₂ := List.ofFn_injective hr_eq
  subst hr
  obtain ⟨hσ, h⟩ := encodeSignedInt_append_inj (z₁ := (σ₁ : ℤ)) (z₂ := (σ₂ : ℤ))
    (by simpa [List.append_assoc] using h)
  obtain ⟨ha, h⟩ := encodeSignedInt_append_inj (z₁ := (a₁ : ℤ)) (z₂ := (a₂ : ℤ))
    (by simpa [List.append_assoc] using h)
  obtain ⟨hb, h⟩ := encodeSignedInt_append_inj (z₁ := (b₁ : ℤ)) (z₂ := (b₂ : ℤ))
    (by simpa [List.append_assoc] using h)
  have hσ' : σ₁ = σ₂ := Int.ofNat.inj hσ
  have ha' : a₁ = a₂ := Int.ofNat.inj ha
  have hb' : b₁ = b₂ := Int.ofNat.inj hb
  subst hσ'; subst ha'; subst hb'
  have hlen : ((List.finRange M₁).flatMap fun i ↦ List.ofFn (H₁ i)).length =
      ((List.finRange M₁).flatMap fun i ↦ List.ofFn (H₂ i)).length := by
    simp [List.length_flatMap]
  obtain ⟨hmat, _⟩ := encodeSignedInt_list_append_inj (r₁ := []) (r₂ := []) hlen (by simpa using h)
  rw [flattenMatrixInt_inj hmat]

/-- Polynomial-time transformation mapping a `Partition` weight list `ds = [w₁, …, wₙ]` to the
two-antenna One-Bit ML MIMO instance with signed rows `b₁ = w`, `b₂ = -w`, `σ = 1`, and rational
probit likelihood threshold `1 / 4 = Φ(0)²`. -/
def partitionToMLDecisionInst (ds : List ℕ) : OneBitMLDecisionInst where
  numRx := 2
  numTx := ds.length
  channel := Matrix.of fun _ j ↦ (ds[j.1] : ℤ)
  obsSign := ![true, false]
  noisePos := 0
  likNumPos := 0
  likDenPos := 3

theorem partitionToMLDecisionInst_def (ds : List ℕ) :
    partitionToMLDecisionInst ds =
      { numRx := 2
        numTx := ds.length
        channel := Matrix.of fun _ j ↦ (ds[j.1] : ℤ)
        obsSign := ![true, false]
        noisePos := 0
        likNumPos := 0
        likDenPos := 3 } := by rfl

/-- Correctness of the `Partition` → One-Bit ML reduction: `partitionToMLDecisionInst ds` belongs
to `oneBitMLDecisionLanguage` iff `ds ∈ partitionLanguage`. -/
theorem partitionToMLDecisionInst_mem_iff (ds : List ℕ) :
    partitionToMLDecisionInst ds ∈ oneBitMLDecisionLanguage ↔ ds ∈ partitionLanguage := by
  rw [partitionToMLDecisionInst_def, mem_oneBitMLDecisionLanguage_iff]
  let inst0 : OneBitMLDecisionInst :=
    { numRx := 2
      numTx := ds.length
      channel := Matrix.of fun _ j ↦ (ds[j.1] : ℤ)
      obsSign := ![true, false]
      noisePos := 0
      likNumPos := 0
      likDenPos := 3 }
  change mlMinVal inst0.realChannel inst0.realObs inst0.realSigma ≤ inst0.nllThreshold ↔
    ds ∈ partitionLanguage
  have hσ : inst0.realSigma = 1 := by simp [inst0, OneBitMLDecisionInst.realSigma_def]
  have hthr : inst0.nllThreshold = -2 * Real.log (stdNormalCdf 0) := by
    rw [OneBitMLDecisionInst.nllThreshold_def, OneBitMLDecisionInst.likelihoodThreshold_def,
      stdNormalCdf_zero]
    have hq : ((0 : ℕ) + 1 : ℝ) / ((3 : ℕ) + 1 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    dsimp only [inst0]
    rw [hq, Real.log_pow]
    push_cast
    ring
  have hsgn : signedRow inst0.realChannel inst0.realObs =
      signedRow (mlPartitionH fun j : Fin ds.length ↦ (ds[j.1] : ℝ)) mlPartitionR := by
    ext i j
    rw [signedRow_apply, signedRow_apply, OneBitMLDecisionInst.realChannel_apply,
      OneBitMLDecisionInst.realObs_apply, mlPartitionH_apply, mlPartitionR_apply]
    fin_cases i <;> simp [inst0]
  have hobj : mlObjective inst0.realChannel inst0.realObs 1 =
      mlObjective (mlPartitionH fun j : Fin ds.length ↦ (ds[j.1] : ℝ)) mlPartitionR 1 := by
    ext x
    rw [mlObjective_def, mlObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mlTermLoss_def, mlTermLoss_def, hsgn]
  have hmin : mlMinVal inst0.realChannel inst0.realObs 1 =
      mlMinVal (mlPartitionH fun j : Fin ds.length ↦ (ds[j.1] : ℝ)) mlPartitionR 1 := by
    rw [mlMinVal_def, mlMinVal_def, hobj]
  rw [hσ, hthr, hmin, mlMinVal_mlPartition_le_iff_hasEqualPartition,
    hasEqualPartition_list_iff_mem_partitionLanguage]

/-- `partitionToMLDecisionInst` is computable in polynomial time on multi-tape Turing machines. -/
theorem computableInPolyTime_partitionToMLDecisionInst :
    ComputableInPolyTime encodeBinaryNatList encodeOneBitMLDecisionInst
      partitionToMLDecisionInst := by
  let enc0 := (id : List Bool → List Bool)
  let repN : List Bool → List Bool := fun L ↦
    List.replicate
      (((List.range (L.length / 2)).filter fun p ↦ !L.getD (2 * p) false).length) true
  have hrepN : ComputableInPolyTime enc0 enc0 repN :=
    (computableInPolyTime_delimCount.prodMk (computableInPolyTime_const enc0 encodeBool true)).comp
      computableInPolyTime_list_replicate
  let midConst : List Bool :=
    [false, true, false] ++ encodeSignedInt 0 ++ encodeSignedInt 0 ++ encodeSignedInt 3
  let g : List Bool → List Bool := fun L ↦
    [true, true, false] ++ repN L ++ midConst ++ L ++ L
  have hg : ComputableInPolyTime enc0 enc0 g :=
    computableInPolyTime_append_bool
      (computableInPolyTime_append_bool
        (computableInPolyTime_append_bool
          (computableInPolyTime_append_bool
            (computableInPolyTime_const enc0 enc0 [true, true, false]) hrepN)
          (computableInPolyTime_const enc0 enc0 midConst))
        (computableInPolyTime_id enc0))
      (computableInPolyTime_id enc0)
  refine ComputableInPolyTime.reencode hg fun ds ↦ ?_
  rw [partitionToMLDecisionInst_def, encodeOneBitMLDecisionInst_def]
  dsimp only
  have hcnt := count_delim_encodeBinaryNatList ds
  have hrow : List.ofFn (fun j : Fin ds.length ↦ (ds[j.1] : ℤ)) = ds.map Nat.cast :=
    List.ext_getElem (by simp) (fun k _ _ ↦ by simp)
  have hmat : (((List.finRange 2).flatMap fun i ↦
      List.ofFn ((Matrix.of fun (_ : Fin 2) (j : Fin ds.length) ↦ (ds[j.1] : ℤ)) i)).flatMap
      encodeSignedInt) = encodeBinaryNatList ds ++ encodeBinaryNatList ds := by
    have hch : ∀ i : Fin 2,
        List.ofFn ((Matrix.of fun (_ : Fin 2) (j : Fin ds.length) ↦ (ds[j.1] : ℤ)) i) =
          ds.map Nat.cast := fun _ ↦ hrow
    rw [show List.finRange 2 = [0, 1] by decide, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hch 0, hch 1, List.flatMap_append,
      encodeSignedInt_natCast_list]
  have hobs : List.ofFn (![true, false] : Fin 2 → Bool) = [true, false] := by decide
  rw [hmat, hobs]
  simp only [g, repN, midConst, hcnt, List.replicate, List.append_assoc, List.cons_append,
    List.nil_append, Nat.cast_zero, Nat.cast_ofNat]

/-- Polynomial-time many-one reduction `partitionLanguage ≤_m^p oneBitMLDecisionLanguage`. -/
theorem polyTimeManyOneReducible_partition_oneBitML :
    PolyTimeManyOneReducible encodeBinaryNatList encodeOneBitMLDecisionInst
      partitionLanguage oneBitMLDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToMLDecisionInst, computableInPolyTime_partitionToMLDecisionInst,
      fun ds ↦ (partitionToMLDecisionInst_mem_iff ds).symm⟩

/-- Polynomial-time many-one reduction `posPartitionLanguage ≤_m^p oneBitMLDecisionLanguage` from
positive integer weights $w_i \in \mathbb{Z}_+$. -/
theorem polyTimeManyOneReducible_posPartition_oneBitML :
    PolyTimeManyOneReducible encodeBinaryNatList encodeOneBitMLDecisionInst
      posPartitionLanguage oneBitMLDecisionLanguage :=
  polyTimeManyOneReducible_posPartition_partition.trans
    polyTimeManyOneReducible_partition_oneBitML

/-- Polynomial-time many-one reduction `threeSATLanguage ≤_m^p oneBitMLDecisionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_oneBitML :
    PolyTimeManyOneReducible encodeThreeSAT encodeOneBitMLDecisionInst
      threeSATLanguage oneBitMLDecisionLanguage :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    polyTimeManyOneReducible_posPartition_oneBitML

/-- The One-Bit ML MIMO detection problem is unconditionally $\mathrm{NP}$-hard. -/
theorem isNPHard_oneBitMLDecisionLanguage :
    IsNPHard encodeOneBitMLDecisionInst oneBitMLDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_oneBitML

/-- $\mathrm{P} = \mathrm{NP}$ collapse consequence: if One-Bit ML MIMO detection belongs to
`InP`, then `P` and `NP` coincide on both `ThreeSATInstance` and binary integer lists. -/
theorem inP_threeSAT_and_partition_of_inP_oneBitML
    (hP : InP encodeOneBitMLDecisionInst oneBitMLDecisionLanguage) :
    ({S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S}) ∧
      ({S : Set (List ℕ) | InP encodeBinaryNatList S} =
        {S : Set (List ℕ) | InNP encodeBinaryNatList S}) :=
  ⟨inP_threeSATLanguage_iff_eq.mp
      (InP.of_manyOneReducible polyTimeManyOneReducible_threeSAT_oneBitML hP),
    partitionLanguage_isNPComplete.inP_iff_eq.mp
      (InP.of_manyOneReducible polyTimeManyOneReducible_partition_oneBitML hP)⟩

end Papers.arxiv_2407_11079
