module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v2),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11883.ComplexityAndMetrics
public import Papers.arxiv_2405_11883.EncodingScheme
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tree-Decoder Erroneous Path Count and Expected Complexity

Formalization of the tree-decoder erroneous-path expectation (`equ-52`, `main.tex:484`),
the expected parity-check complexity formula (`l. 503`, `main.tex:503`), the canonical
random-parity probability space `TreeDecodeSpace` / `treeDecodeMeasure` proving both formulas
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and concrete Scheme 1
and Scheme 2 evaluations from Tianya Li et al., "Asynchronous MIMO-OFDM Massive Unsourced Random
Access with Codeword Collisions" (`arXiv:2405.11883v2`).

## Main results

* `expectedTreeErrPaths`, `expectedTreeErrPaths_succ`, `equ52_expected_treeErrPaths_eq` (`equ-52`).
* `treeComplexityOf`, `l503_expected_treeComplexity_eq_of` (`l. 503`).
* `TreeStageSpace`, `TreeDecodeSpace`, `treeStageMeasure`, `treeDecodeMeasure`,
  `treeNodeSurvives`, `treeDecodeErrPaths`, `treeDecodeMeasure_expected_errPaths`,
  `l503_expected_treeComplexity_eq`.
* `expectedTreeErrPaths_scheme1`, `expectedTreeErrPaths_scheme2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11883

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Section 1: Abstract Recurrences for `equ-52` and `l. 503` -/

/-- Expected number of erroneous surviving paths at 1-based stage `j` of the tree decoder
(`equ-52`, `main.tex:484`):
`∑ q ∈ [2..j], K^(j - q) * (K - 1) * ∏ l ∈ [q..j], 2⁻¹^(p l)`. -/
def expectedTreeErrPaths (K : ℕ) (p : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 j,
    (K : ℝ) ^ (j - q) * ((K : ℝ) - 1) * ∏ l ∈ Finset.Icc q j, (2 : ℝ)⁻¹ ^ (p l)

theorem expectedTreeErrPaths_def (K : ℕ) (p : ℕ → ℕ) (j : ℕ) :
    expectedTreeErrPaths K p j =
      ∑ q ∈ Finset.Icc 2 j,
        (K : ℝ) ^ (j - q) * ((K : ℝ) - 1) * ∏ l ∈ Finset.Icc q j, (2 : ℝ)⁻¹ ^ (p l) := by rfl

@[simp, grind =]
theorem expectedTreeErrPaths_zero (K : ℕ) (p : ℕ → ℕ) :
    expectedTreeErrPaths K p 0 = 0 := by rw [expectedTreeErrPaths_def]; simp

@[simp, grind =]
theorem expectedTreeErrPaths_one (K : ℕ) (p : ℕ → ℕ) :
    expectedTreeErrPaths K p 1 = 0 := by rw [expectedTreeErrPaths_def]; simp

theorem expectedTreeErrPaths_of_le_one (K : ℕ) (p : ℕ → ℕ) {j : ℕ} (hj : j ≤ 1) :
    expectedTreeErrPaths K p j = 0 := by interval_cases j <;> simp

theorem expectedTreeErrPaths_two (K : ℕ) (p : ℕ → ℕ) :
    expectedTreeErrPaths K p 2 = ((K : ℝ) - 1) * (2 : ℝ)⁻¹ ^ (p 2) := by
  rw [expectedTreeErrPaths_def]; simp

theorem expectedTreeErrPaths_nonneg {K : ℕ} (hK : 1 ≤ K) (p : ℕ → ℕ) (j : ℕ) :
    0 ≤ expectedTreeErrPaths K p j := by
  rw [expectedTreeErrPaths_def]
  refine Finset.sum_nonneg fun q _ ↦ ?_
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hK)
  exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hK1)
    (Finset.prod_nonneg fun l _ ↦ by positivity)

theorem expectedTreeErrPaths_pos {K : ℕ} (hK : 2 ≤ K) (p : ℕ → ℕ) {j : ℕ} (hj : 2 ≤ j) :
    0 < expectedTreeErrPaths K p j := by
  rw [expectedTreeErrPaths_def]
  refine Finset.sum_pos' (fun q _ ↦ ?_) ⟨2, Finset.left_mem_Icc.mpr hj, ?_⟩
  · have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ K))
    exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hK1)
      (Finset.prod_nonneg fun l _ ↦ by positivity)
  · have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
    exact mul_pos (mul_pos (pow_pos hKpos _) hK1)
      (Finset.prod_pos fun l _ ↦ pow_pos (by positivity) _)

/-- Fundamental stage recurrence for `expectedTreeErrPaths`:
for `1 ≤ j`, `E[L^{(j+1)}] = (K * E[L^{(j)}] + (K - 1)) * 2⁻¹^{p(j+1)}`. -/
theorem expectedTreeErrPaths_succ (K : ℕ) (p : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    expectedTreeErrPaths K p (j + 1) =
      ((K : ℝ) * expectedTreeErrPaths K p j + ((K : ℝ) - 1)) * (2 : ℝ)⁻¹ ^ (p (j + 1)) := by
  rw [expectedTreeErrPaths_def, expectedTreeErrPaths_def,
    Finset.sum_Icc_succ_top (by omega : 2 ≤ j + 1), Nat.sub_self, pow_zero, one_mul,
    Finset.Icc_self, Finset.prod_singleton]
  have hsum :
      ∑ q ∈ Finset.Icc 2 j,
        (K : ℝ) ^ (j + 1 - q) * ((K : ℝ) - 1) * ∏ l ∈ Finset.Icc q (j + 1), (2 : ℝ)⁻¹ ^ (p l) =
      (K : ℝ) * (∑ q ∈ Finset.Icc 2 j,
        (K : ℝ) ^ (j - q) * ((K : ℝ) - 1) * ∏ l ∈ Finset.Icc q j, (2 : ℝ)⁻¹ ^ (p l)) *
        (2 : ℝ)⁻¹ ^ (p (j + 1)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqj : q ≤ j := (Finset.mem_Icc.mp hq).2
    rw [show j + 1 - q = (j - q) + 1 by omega, pow_succ',
      Finset.prod_Icc_succ_top (by omega : q ≤ j + 1)]; ring
  rw [hsum]; ring

/-- Abstract proof of `equ-52` (`Amal2020TIT`, Prop. 4): any sequence of integer-valued random
variables `L j` with `E[L 1] = 0` satisfying the stage-`j+1` parity-survival recurrence has
expectation equal to `expectedTreeErrPaths K p j` for all `j ≥ 1`. -/
theorem equ52_expected_treeErrPaths_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℕ) (p : ℕ → ℕ) (L : ℕ → Ω → ℕ)
    (hBase : ∫ ω, (L 1 ω : ℝ) ∂P = 0)
    (hStep : ∀ j, 1 ≤ j →
      ∫ ω, (L (j + 1) ω : ℝ) ∂P =
        ((K : ℝ) * (∫ ω, (L j ω : ℝ) ∂P) + ((K : ℝ) - 1)) * (2 : ℝ)⁻¹ ^ (p (j + 1))) :
    ∀ j, 1 ≤ j → ∫ ω, (L j ω : ℝ) ∂P = expectedTreeErrPaths K p j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rw [hBase, expectedTreeErrPaths_one]
  | succ k hk ih => rw [hStep k hk, ih, expectedTreeErrPaths_succ K p hk]

/-- Node parity-check count of the tree decoder (`main.tex:503`):
`C_tree = K + ∑ j ∈ [2..Tp - 1], (1 + L j) * K`. -/
def treeComplexityOf (K Tp : ℕ) (L : ℕ → ℕ) : ℕ :=
  K + ∑ j ∈ Finset.Icc 2 (Tp - 1), (1 + L j) * K

theorem treeComplexityOf_def (K Tp : ℕ) (L : ℕ → ℕ) :
    treeComplexityOf K Tp L = K + ∑ j ∈ Finset.Icc 2 (Tp - 1), (1 + L j) * K := by rfl

@[simp, grind =]
theorem treeComplexityOf_apply (K Tp : ℕ) (L : ℕ → ℕ) :
    treeComplexityOf K Tp L = K + ∑ j ∈ Finset.Icc 2 (Tp - 1), (1 + L j) * K := by rfl

/-- Abstract expectation formula for `C_tree` (`main.tex:503`). -/
theorem l503_expected_treeComplexity_eq_of {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K Tp : ℕ) (p : ℕ → ℕ) (L : ℕ → Ω → ℕ) (hTp : 2 ≤ Tp)
    (hInt : ∀ j ∈ Finset.Icc 2 (Tp - 1), Integrable (fun ω ↦ (L j ω : ℝ)) P)
    (hExp : ∀ j ∈ Finset.Icc 2 (Tp - 1),
      ∫ ω, (L j ω : ℝ) ∂P = expectedTreeErrPaths K p j) :
    ∫ ω, (treeComplexityOf K Tp (fun j ↦ L j ω) : ℝ) ∂P =
      ((Tp : ℝ) - 1) * K +
        ∑ j ∈ Finset.Icc 2 (Tp - 1), expectedTreeErrPaths K p j * K := by
  have hcast : ∀ ω, (treeComplexityOf K Tp (fun j ↦ L j ω) : ℝ) =
      (K : ℝ) + ∑ j ∈ Finset.Icc 2 (Tp - 1), (1 + (L j ω : ℝ)) * K := fun ω ↦ by
    rw [treeComplexityOf_apply]; push_cast; rfl
  have hterm_int : ∀ j ∈ Finset.Icc 2 (Tp - 1), Integrable (fun ω ↦ (1 + (L j ω : ℝ)) * K) P :=
    fun j hj ↦ ((integrable_const (1 : ℝ)).add (hInt j hj)).mul_const (K : ℝ)
  have hterm : ∀ j ∈ Finset.Icc 2 (Tp - 1),
      ∫ ω, (1 + (L j ω : ℝ)) * K ∂P = (K : ℝ) + expectedTreeErrPaths K p j * K := fun j hj ↦ by
    rw [integral_mul_const, integral_add (integrable_const _) (hInt j hj), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hExp j hj]; ring
  simp_rw [hcast]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hterm_int), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_finsetSum _ hterm_int,
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, show ((Tp - 1 + 1 - 2 : ℕ) : ℝ) = (Tp : ℝ) - 2 by
      rw [show Tp - 1 + 1 - 2 = Tp - 2 by omega, Nat.cast_sub hTp]; norm_num]
  ring

/-! ### Section 2: Canonical Tree-Decoder Probability Space (`equ-52` & `l. 503` Realization) -/

/-- 1-based parity bit length function `j ↦ p_{j-1}` extracted from `TreeCodeParams`. -/
def treeCodeParityLen (p : TreeCodeParams) (j : ℕ) : ℕ :=
  if _ : 1 ≤ j ∧ j ≤ p.Tp then p.parityLen ⟨j - 1, by omega⟩ else 0

theorem treeCodeParityLen_def (p : TreeCodeParams) (j : ℕ) :
    treeCodeParityLen p j =
      if _ : 1 ≤ j ∧ j ≤ p.Tp then p.parityLen ⟨j - 1, by omega⟩ else 0 := by rfl

@[simp, grind =]
theorem treeCodeParityLen_apply (p : TreeCodeParams) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ p.Tp) :
    treeCodeParityLen p j = p.parityLen ⟨j - 1, by omega⟩ := by
  rw [treeCodeParityLen_def, dite_eq_left ⟨h1, h2⟩]

/-- Uniform probability mass function on `Fin m → ZMod 2` representing a random `m`-bit parity
syndrome check. -/
def uniformBitsPMF (m : ℕ) : PMF (Fin m → ZMod 2) :=
  PMF.ofFintype (fun _ : Fin m → ZMod 2 ↦ ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹) <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero m (by norm_num)))
      (ENNReal.natCast_ne_top _)

@[simp, grind =]
theorem uniformBitsPMF_apply (m : ℕ) (x : Fin m → ZMod 2) :
    uniformBitsPMF m x = ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by rfl

private theorem uniformBitsPMF_toMeasure_real_zero (m : ℕ) :
    (uniformBitsPMF m).toMeasure.real {(0 : Fin m → ZMod 2)} = (2 : ℝ)⁻¹ ^ m := by
  rw [Measure.real_def, (uniformBitsPMF m).toMeasure_apply_singleton _ (measurableSet_singleton _),
    uniformBitsPMF_apply]
  simp [ENNReal.toReal_inv, inv_pow]

/-- Per-stage parity outcome space at 0-based depth `d` (stage `d + 1`): assigns a random
`p (d + 1)`-bit parity syndrome to each `d`-step prefix `u : Fin d → Fin K`. -/
abbrev TreeStageSpace (K : ℕ) (p : ℕ → ℕ) (d : ℕ) : Type :=
  (Fin d → Fin K) → (Fin (p (d + 1)) → ZMod 2)

/-- Canonical product sample space for a `Tp`-stage tree decoder with `K` nodes per stage. -/
abbrev TreeDecodeSpace (K Tp : ℕ) (p : ℕ → ℕ) : Type :=
  ∀ d : Fin Tp, TreeStageSpace K p d

/-- Uniform independent product probability measure for stage `d` of the tree decoder. -/
def treeStageMeasure (K : ℕ) (p : ℕ → ℕ) (d : ℕ) : Measure (TreeStageSpace K p d) :=
  Measure.pi fun _ : Fin d → Fin K ↦ (uniformBitsPMF (p (d + 1))).toMeasure

theorem treeStageMeasure_def (K : ℕ) (p : ℕ → ℕ) (d : ℕ) :
    treeStageMeasure K p d =
      Measure.pi fun _ : Fin d → Fin K ↦ (uniformBitsPMF (p (d + 1))).toMeasure := by rfl

instance instIsProbabilityMeasureTreeStageMeasure (K : ℕ) (p : ℕ → ℕ) (d : ℕ) :
    IsProbabilityMeasure (treeStageMeasure K p d) := by rw [treeStageMeasure_def]; infer_instance

/-- Canonical independent product probability measure on `TreeDecodeSpace K Tp p`. -/
def treeDecodeMeasure (K Tp : ℕ) (p : ℕ → ℕ) : Measure (TreeDecodeSpace K Tp p) :=
  Measure.pi fun d : Fin Tp ↦ treeStageMeasure K p d

theorem treeDecodeMeasure_def (K Tp : ℕ) (p : ℕ → ℕ) :
    treeDecodeMeasure K Tp p = Measure.pi fun d : Fin Tp ↦ treeStageMeasure K p d := by rfl

instance instIsProbabilityMeasureTreeDecodeMeasure (K Tp : ℕ) (p : ℕ → ℕ) :
    IsProbabilityMeasure (treeDecodeMeasure K Tp p) := by rw [treeDecodeMeasure_def]; infer_instance

private theorem treeStageMeasure_real_eval_zero (K : ℕ) (p : ℕ → ℕ) (d : ℕ)
    (u : Fin d → Fin K) :
    (treeStageMeasure K p d).real {f : TreeStageSpace K p d | f u = 0} =
      (2 : ℝ)⁻¹ ^ (p (d + 1)) := by
  have hset : {f : TreeStageSpace K p d | f u = 0} =
      Set.pi Set.univ fun v : Fin d → Fin K ↦
        if v = u then {(0 : Fin (p (d + 1)) → ZMod 2)} else Set.univ := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hf v ↦ by by_cases hv : v = u <;> simp [hv, hf], fun h ↦ by simpa using h u⟩
  rw [treeStageMeasure_def, Measure.real_def, hset, Measure.pi_pi,
    Finset.prod_eq_single u (fun v _ hv ↦ by simp [hv]) (by simp)]
  simp only [↓reduceIte]
  exact uniformBitsPMF_toMeasure_real_zero (p (d + 1))

private theorem treeDecodeMeasure_real_eval_zero (K Tp : ℕ) (p : ℕ → ℕ) {d : ℕ}
    (hd : d < Tp) (u : Fin d → Fin K) :
    (treeDecodeMeasure K Tp p).real {ω | ω ⟨d, hd⟩ u = 0} = (2 : ℝ)⁻¹ ^ (p (d + 1)) := by
  have hmp : MeasurePreserving (Function.eval (⟨d, hd⟩ : Fin Tp))
      (treeDecodeMeasure K Tp p) (treeStageMeasure K p d) := by
    rw [treeDecodeMeasure_def]; exact measurePreserving_eval _ _
  have hpre : Function.eval (⟨d, hd⟩ : Fin Tp) ⁻¹' {f : TreeStageSpace K p d | f u = 0} =
      {ω : TreeDecodeSpace K Tp p | ω ⟨d, hd⟩ u = 0} := rfl
  rw [Measure.real_def, ← hpre,
    hmp.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet, ← Measure.real_def]
  exact treeStageMeasure_real_eval_zero K p d u

/-- Prefix survival indicator at 0-based depth `d` (stage `d + 1`): the all-zero prefix belongs
to the target user and always survives, while any erroneous continuation `u` survives iff its
parent prefix survives and its `p (d + 1)`-bit parity syndrome is zero. -/
def treeNodeSurvives {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    (ω : TreeDecodeSpace K Tp p) : (d : ℕ) → (Fin d → Fin K) → Bool
  | 0, _ => true
  | d + 1, u =>
      decide (u = fun _ ↦ ⟨0, hK⟩) ||
        if h : d + 1 < Tp then
          treeNodeSurvives hK ω d (Fin.init u) && decide (ω ⟨d + 1, h⟩ u = 0)
        else false

theorem treeNodeSurvives_zero {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    (ω : TreeDecodeSpace K Tp p) (u : Fin 0 → Fin K) :
    treeNodeSurvives hK ω 0 u = true := by rfl

theorem treeNodeSurvives_succ {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    (ω : TreeDecodeSpace K Tp p) (d : ℕ) (u : Fin (d + 1) → Fin K) :
    treeNodeSurvives hK ω (d + 1) u =
      (decide (u = fun _ ↦ ⟨0, hK⟩) ||
        if h : d + 1 < Tp then
          treeNodeSurvives hK ω d (Fin.init u) && decide (ω ⟨d + 1, h⟩ u = 0)
        else false) := by rfl

private theorem treeNodeSurvives_truePrefix {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    (ω : TreeDecodeSpace K Tp p) (d : ℕ) :
    treeNodeSurvives hK ω d (fun _ ↦ ⟨0, hK⟩) = true := by
  cases d with
  | zero => simp [treeNodeSurvives_zero]
  | succ d => simp [treeNodeSurvives_succ]

/-- Number of erroneous surviving prefixes `L^{(j)}` at 1-based stage `j` on `TreeDecodeSpace`. -/
def treeDecodeErrPaths {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K) (j : ℕ)
    (ω : TreeDecodeSpace K Tp p) : ℕ :=
  if _ : 1 ≤ j ∧ j ≤ Tp then
    (Finset.univ.filter fun u : Fin (j - 1) → Fin K ↦
      u ≠ (fun _ ↦ ⟨0, hK⟩) ∧ treeNodeSurvives hK ω (j - 1) u = true).card
  else 0

theorem treeDecodeErrPaths_def {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K) (j : ℕ)
    (ω : TreeDecodeSpace K Tp p) :
    treeDecodeErrPaths hK j ω =
      if _ : 1 ≤ j ∧ j ≤ Tp then
        (Finset.univ.filter fun u : Fin (j - 1) → Fin K ↦
          u ≠ (fun _ ↦ ⟨0, hK⟩) ∧ treeNodeSurvives hK ω (j - 1) u = true).card
      else 0 := by rfl

@[simp, grind =]
theorem treeDecodeErrPaths_one {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K) (hTp : 1 ≤ Tp)
    (ω : TreeDecodeSpace K Tp p) :
    treeDecodeErrPaths hK 1 ω = 0 := by
  rw [treeDecodeErrPaths_def, dite_eq_left ⟨le_rfl, hTp⟩]
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ hu ↦
    hu.1 (funext fun i ↦ i.elim0))

private def treeNodeSurvivesRestrict {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K) :
    (d : ℕ) → (hd : d < Tp) → (Fin d → Fin K) →
      (∀ k : Finset.Iic (⟨d, hd⟩ : Fin Tp), TreeStageSpace K p k.1) → Bool
  | 0, _, _, _ => true
  | d + 1, hd1, u, η =>
      decide (u = fun _ ↦ ⟨0, hK⟩) ||
        (treeNodeSurvivesRestrict hK d (Nat.lt_of_succ_lt hd1) (Fin.init u)
            (fun k ↦ η ⟨k.1, Finset.mem_Iic.mpr
              (le_trans (Finset.mem_Iic.mp k.2) (Fin.le_def.mpr (Nat.le_succ d)))⟩) &&
          decide (η ⟨⟨d + 1, hd1⟩, Finset.mem_Iic.mpr le_rfl⟩ u = 0))

private theorem treeNodeSurvives_eq_restrict {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    (ω : TreeDecodeSpace K Tp p) :
    ∀ (d : ℕ) (hd : d < Tp) (u : Fin d → Fin K),
      treeNodeSurvives hK ω d u = treeNodeSurvivesRestrict hK d hd u (fun k ↦ ω k.1)
  | 0, _, _ => by rw [treeNodeSurvives_zero]; rfl
  | d + 1, hd1, u => by
    rw [treeNodeSurvives_succ, dite_eq_left hd1,
      treeNodeSurvives_eq_restrict hK ω d (Nat.lt_of_succ_lt hd1) (Fin.init u)]; rfl

theorem treeDecodeErrPaths_eq_sum_indicator {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    (d : ℕ) (hd : d < Tp) (ω : TreeDecodeSpace K Tp p) :
    (treeDecodeErrPaths hK (d + 1) ω : ℝ) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin d → Fin K ↦ u ≠ (fun _ ↦ ⟨0, hK⟩)),
        ({ω' | treeNodeSurvives hK ω' d u = true} : Set (TreeDecodeSpace K Tp p)).indicator
          (fun _ ↦ (1 : ℝ)) ω := by
  let S := Finset.univ.filter (fun u : Fin d → Fin K ↦ u ≠ (fun _ ↦ ⟨0, hK⟩))
  rw [treeDecodeErrPaths_def, dite_eq_left ⟨Nat.succ_pos d, hd⟩]
  have hfilt : (Finset.univ.filter fun u : Fin d → Fin K ↦
        u ≠ (fun _ ↦ ⟨0, hK⟩) ∧ treeNodeSurvives hK ω d u = true) =
      S.filter (fun u ↦ treeNodeSurvives hK ω d u = true) := by ext u; simp [S, Finset.mem_filter]
  change ((Finset.univ.filter fun u : Fin d → Fin K ↦
      u ≠ (fun _ ↦ ⟨0, hK⟩) ∧ treeNodeSurvives hK ω d u = true).card : ℝ) = _
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    by_cases hu : treeNodeSurvives hK ω d u = true <;> simp [hu]

theorem treeDecodeErrPaths_expected_eq_sum {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    (d : ℕ) (hd : d < Tp) :
    ∫ ω, (treeDecodeErrPaths hK (d + 1) ω : ℝ) ∂(treeDecodeMeasure K Tp p) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin d → Fin K ↦ u ≠ (fun _ ↦ ⟨0, hK⟩)),
        (treeDecodeMeasure K Tp p).real {ω | treeNodeSurvives hK ω d u = true} := by
  have hmeas (u : Fin d → Fin K) :
      MeasurableSet ({ω' | treeNodeSurvives hK ω' d u = true} : Set (TreeDecodeSpace K Tp p)) :=
    (Set.toFinite _).measurableSet
  simp_rw [treeDecodeErrPaths_eq_sum_indicator hK d hd]
  rw [integral_finsetSum _ fun u _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas u)]
  exact Finset.sum_congr rfl fun u _ ↦ integral_indicator_one (hmeas u)

private theorem treeNodeSurvives_indep_step {K Tp : ℕ} {p : ℕ → ℕ} (hK : 0 < K)
    {d : ℕ} (hd1 : d + 1 < Tp) (v : Fin d → Fin K) (u : Fin (d + 1) → Fin K) :
    (treeDecodeMeasure K Tp p).real
        ({ω | treeNodeSurvives hK ω d v = true} ∩ {ω | ω ⟨d + 1, hd1⟩ u = 0}) =
      (treeDecodeMeasure K Tp p).real {ω | treeNodeSurvives hK ω d v = true} *
        (2 : ℝ)⁻¹ ^ (p (d + 2)) := by
  have hd : d < Tp := Nat.lt_of_succ_lt hd1
  let A : Finset (Fin Tp) := Finset.Iic ⟨d, hd⟩
  let B : Finset (Fin Tp) := {⟨d + 1, hd1⟩}
  have hdisj : Disjoint A B := by
    simp only [A, B, Finset.disjoint_singleton_right, Finset.mem_Iic, Fin.le_def]; omega
  have hindep_all : iIndepFun
      (fun (k : Fin Tp) (ω : TreeDecodeSpace K Tp p) ↦ ω k) (treeDecodeMeasure K Tp p) := by
    rw [treeDecodeMeasure_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hindep := hindep_all.indepFun_finset A B hdisj fun k ↦ measurable_pi_apply k
  let sA : Set (∀ k : A, TreeStageSpace K p k.1) :=
    {η | treeNodeSurvivesRestrict hK d hd v η = true}
  let sB : Set (∀ k : B, TreeStageSpace K p k.1) :=
    {η | η ⟨⟨d + 1, hd1⟩, Finset.mem_singleton_self _⟩ u = 0}
  have hpreA : (fun (ω : TreeDecodeSpace K Tp p) (k : A) ↦ ω k.1) ⁻¹' sA =
      {ω | treeNodeSurvives hK ω d v = true} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, sA,
      treeNodeSurvives_eq_restrict hK ω d hd v]; rfl
  have hpreB : (fun (ω : TreeDecodeSpace K Tp p) (k : B) ↦ ω k.1) ⁻¹' sB =
      {ω | ω ⟨d + 1, hd1⟩ u = 0} := by ext ω; simp [sB]
  have hinter := hindep.measure_inter_preimage_eq_mul sA sB
    (Set.toFinite sA).measurableSet (Set.toFinite sB).measurableSet
  rw [hpreA, hpreB] at hinter
  rw [Measure.real_def, hinter, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    treeDecodeMeasure_real_eval_zero K Tp p hd1 u]

private theorem sum_fin_succ_ne_zero {K : ℕ} (hK : 0 < K) (d : ℕ)
    (f : (Fin (d + 1) → Fin K) → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (d + 1) → Fin K ↦ u ≠ (fun _ ↦ ⟨0, hK⟩)), f u =
      (∑ c ∈ Finset.univ.filter (fun c : Fin K ↦ c ≠ ⟨0, hK⟩),
        f (Fin.snoc (fun _ ↦ ⟨0, hK⟩) c)) +
      ∑ v ∈ Finset.univ.filter (fun v : Fin d → Fin K ↦ v ≠ (fun _ ↦ ⟨0, hK⟩)),
        ∑ c : Fin K, f (Fin.snoc v c) := by
  let v0 : Fin d → Fin K := fun _ ↦ ⟨0, hK⟩
  let c0 : Fin K := ⟨0, hK⟩
  let u0 : Fin (d + 1) → Fin K := fun _ ↦ ⟨0, hK⟩
  let e : (Fin d → Fin K) × Fin K ≃ (Fin (d + 1) → Fin K) :=
    { toFun := fun vc ↦ Fin.snoc vc.1 vc.2, invFun := fun u ↦ (Fin.init u, u (Fin.last d)),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun u ↦ Fin.snoc_init_self u }
  have hsnoc (v : Fin d → Fin K) (c : Fin K) : Fin.snoc v c = u0 ↔ v = v0 ∧ c = c0 := by
    refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, ?_⟩, fun ⟨hv, hc⟩ ↦ ?_⟩
    · simpa [Fin.snoc_castSucc, u0, v0] using congrFun h i.castSucc
    · simpa [Fin.snoc_last, u0, c0] using congrFun h (Fin.last d)
    · rw [hv, hc]; exact funext (Fin.lastCases (by simp [c0, u0]) (by simp [v0, u0]))
  change ∑ u ∈ Finset.univ.filter (· ≠ u0), f u = _
  rw [Finset.sum_filter, ← Fintype.sum_equiv e
      (fun vc ↦ if Fin.snoc vc.1 vc.2 ≠ u0 then f (Fin.snoc vc.1 vc.2) else 0)
      (fun u ↦ if u ≠ u0 then f u else 0) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp_rw [ne_eq, hsnoc]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v0)]
  have h1 : (∑ c : Fin K, if ¬(v0 = v0 ∧ c = c0) then f (Fin.snoc v0 c) else 0) =
      ∑ c ∈ Finset.univ.filter (· ≠ c0), f (Fin.snoc v0 c) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun c _ ↦ by simp [ne_eq]
  have h2 : ∑ v ∈ Finset.univ.erase v0, (∑ c : Fin K, if ¬(v = v0 ∧ c = c0) then
      f (Fin.snoc v c) else 0) =
      ∑ v ∈ Finset.univ.filter (· ≠ v0), ∑ c : Fin K, f (Fin.snoc v c) := by
    rw [show Finset.univ.filter (· ≠ v0) = Finset.univ.erase v0 by ext; simp [Finset.mem_erase]]
    exact Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun c _ ↦ by
      simp [(Finset.mem_erase.mp hv).1]
  rw [h1, h2]

/-- On the canonical tree-decoder probability space `(TreeDecodeSpace K Tp p, treeDecodeMeasure K
Tp p)`, `L^{(j)} = treeDecodeErrPaths` satisfies `equ-52` for all stages `1 ≤ j ≤ Tp`. -/
theorem treeDecodeMeasure_expected_errPaths {K Tp : ℕ} (hK : 0 < K) (p : ℕ → ℕ) :
    ∀ j, 1 ≤ j → j ≤ Tp →
      ∫ ω, (treeDecodeErrPaths hK j ω : ℝ) ∂(treeDecodeMeasure K Tp p) =
        expectedTreeErrPaths K p j := by
  intro j hj hjTp
  induction j, hj using Nat.le_induction with
  | base => simp_rw [treeDecodeErrPaths_one hK hjTp]; simp
  | succ k hk ih =>
    have hkTp : k ≤ Tp := Nat.le_of_succ_le hjTp
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
    have hd1 : d + 1 < Tp := by omega
    have hd : d < Tp := Nat.lt_of_succ_lt hd1
    rw [treeDecodeErrPaths_expected_eq_sum hK (d + 1) hd1,
      sum_fin_succ_ne_zero hK d (fun u ↦
        (treeDecodeMeasure K Tp p).real {ω | treeNodeSurvives hK ω (d + 1) u = true})]
    let v0 : Fin d → Fin K := fun _ ↦ ⟨0, hK⟩
    let c0 : Fin K := ⟨0, hK⟩
    have hterm1 : ∀ c ∈ Finset.univ.filter (fun c : Fin K ↦ c ≠ c0),
        (treeDecodeMeasure K Tp p).real
          {ω | treeNodeSurvives hK ω (d + 1) (Fin.snoc v0 c) = true} =
        (2 : ℝ)⁻¹ ^ (p (d + 2)) := fun c hc ↦ by
      have hne : (Fin.snoc v0 c : Fin (d + 1) → Fin K) ≠ fun _ ↦ ⟨0, hK⟩ := fun h ↦
        (Finset.mem_filter.mp hc).2 (by simpa [Fin.snoc_last] using congrFun h (Fin.last d))
      rw [show {ω : TreeDecodeSpace K Tp p | treeNodeSurvives hK ω (d + 1) (Fin.snoc v0 c) = true} =
          {ω | ω ⟨d + 1, hd1⟩ (Fin.snoc v0 c) = 0} by
        ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, treeNodeSurvives_succ, dite_eq_left hd1,
          Fin.init_snoc, treeNodeSurvives_truePrefix]; simp [hne]]
      exact treeDecodeMeasure_real_eval_zero K Tp p hd1 (Fin.snoc v0 c)
    have hpart1 :
        ∑ c ∈ Finset.univ.filter (fun c : Fin K ↦ c ≠ c0),
          (treeDecodeMeasure K Tp p).real
            {ω | treeNodeSurvives hK ω (d + 1) (Fin.snoc v0 c) = true} =
          ((K : ℝ) - 1) * (2 : ℝ)⁻¹ ^ (p (d + 2)) := by
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul,
        show (Finset.univ.filter (fun c : Fin K ↦ c ≠ c0)).card = K - 1 by
          rw [show Finset.univ.filter (fun c : Fin K ↦ c ≠ c0) = Finset.univ.erase c0 by
            ext; simp [Finset.mem_erase], Finset.card_erase_of_mem (Finset.mem_univ c0),
            Finset.card_fin], Nat.cast_sub hK, Nat.cast_one]
    have hterm2 : ∀ v ∈ Finset.univ.filter (fun v : Fin d → Fin K ↦ v ≠ v0), ∀ c : Fin K,
        (treeDecodeMeasure K Tp p).real
          {ω | treeNodeSurvives hK ω (d + 1) (Fin.snoc v c) = true} =
        (treeDecodeMeasure K Tp p).real {ω | treeNodeSurvives hK ω d v = true} *
          (2 : ℝ)⁻¹ ^ (p (d + 2)) := fun v hv c ↦ by
      have hne : (Fin.snoc v c : Fin (d + 1) → Fin K) ≠ fun _ ↦ ⟨0, hK⟩ := fun h ↦
        (Finset.mem_filter.mp hv).2 (funext fun i ↦ by
          simpa [Fin.snoc_castSucc, v0] using congrFun h i.castSucc)
      rw [show {ω : TreeDecodeSpace K Tp p | treeNodeSurvives hK ω (d + 1) (Fin.snoc v c) = true} =
          {ω | treeNodeSurvives hK ω d v = true} ∩ {ω | ω ⟨d + 1, hd1⟩ (Fin.snoc v c) = 0} by
        ext ω; rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
          treeNodeSurvives_succ, dite_eq_left hd1, Fin.init_snoc]; simp [hne]]
      exact treeNodeSurvives_indep_step hK hd1 v (Fin.snoc v c)
    have hpart2 :
        ∑ v ∈ Finset.univ.filter (fun v : Fin d → Fin K ↦ v ≠ v0),
          ∑ c : Fin K, (treeDecodeMeasure K Tp p).real
            {ω | treeNodeSurvives hK ω (d + 1) (Fin.snoc v c) = true} =
        (K : ℝ) * expectedTreeErrPaths K p (d + 1) * (2 : ℝ)⁻¹ ^ (p (d + 2)) := by
      have hinner : ∀ v ∈ Finset.univ.filter (fun v : Fin d → Fin K ↦ v ≠ v0),
          (∑ c : Fin K, (treeDecodeMeasure K Tp p).real
              {ω | treeNodeSurvives hK ω (d + 1) (Fin.snoc v c) = true}) =
          (K : ℝ) * ((treeDecodeMeasure K Tp p).real {ω | treeNodeSurvives hK ω d v = true} *
            (2 : ℝ)⁻¹ ^ (p (d + 2))) := fun v hv ↦ by
        rw [Finset.sum_congr rfl fun c _ ↦ hterm2 v hv c, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul,
        ← treeDecodeErrPaths_expected_eq_sum hK d hd, ih hkTp]; ring
    rw [hpart1, hpart2, expectedTreeErrPaths_succ K p hk]; ring

/-- Canonical realization of `l. 503` (`main.tex:503`): on `(TreeDecodeSpace K Tp p,
treeDecodeMeasure K Tp p)`, `E[C_tree] = (Tp - 1) K + ∑ j ∈ [2..Tp-1], E[L^{(j)}] K`. -/
theorem l503_expected_treeComplexity_eq {K Tp : ℕ} (hK : 0 < K) (hTp : 2 ≤ Tp) (p : ℕ → ℕ) :
    ∫ ω, (treeComplexityOf K Tp (fun j ↦ treeDecodeErrPaths hK j ω) : ℝ)
        ∂(treeDecodeMeasure K Tp p) =
      ((Tp : ℝ) - 1) * K +
        ∑ j ∈ Finset.Icc 2 (Tp - 1), expectedTreeErrPaths K p j * K :=
  l503_expected_treeComplexity_eq_of (treeDecodeMeasure K Tp p) K Tp p
    (treeDecodeErrPaths hK) hTp (fun _ _ ↦ Integrable.of_finite) fun j hj ↦
    treeDecodeMeasure_expected_errPaths hK p j (by have := (Finset.mem_Icc.mp hj).1; omega)
      (by have := (Finset.mem_Icc.mp hj).2; omega)

/-! ### Section 3: Scheme 1 and Scheme 2 Evaluations (`table1TreeParams`, `main.tex:548`) -/

/-- Scheme 1 (`table1TreeParams`, `K = 10, Tp = 4, p = [0, 0, 7, 7]`) concrete `equ-52` and
`l. 503` evaluations. -/
theorem expectedTreeErrPaths_scheme1 :
    let p := treeCodeParityLen table1TreeParams
    expectedTreeErrPaths 10 p 1 = 0 ∧
      expectedTreeErrPaths 10 p 2 = 9 ∧
      expectedTreeErrPaths 10 p 3 = 99 / 128 ∧
      expectedTreeErrPaths 10 p 4 = 1071 / 8192 ∧
      ((4 : ℝ) - 1) * 10 + ∑ j ∈ Finset.Icc 2 (4 - 1), expectedTreeErrPaths 10 p j * 10 =
        8175 / 64 := by
  dsimp only
  have hp {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 4) :
      treeCodeParityLen table1TreeParams j =
        table1TreeParams.parityLen ⟨j - 1, by rw [table1TreeParams_Tp]; omega⟩ :=
    treeCodeParityLen_apply table1TreeParams h1 (by rw [table1TreeParams_Tp]; exact h2)
  have hp2 : treeCodeParityLen table1TreeParams 2 = 0 := by
    rw [hp (by decide) (by decide), TreeCodeParams.parityLen_apply, table1TreeParams_J,
      table1TreeParams_b]; decide
  have hp3 : treeCodeParityLen table1TreeParams 3 = 7 := by
    rw [hp (by decide) (by decide), TreeCodeParams.parityLen_apply, table1TreeParams_J,
      table1TreeParams_b]; decide
  have hp4 : treeCodeParityLen table1TreeParams 4 = 7 := by
    rw [hp (by decide) le_rfl, TreeCodeParams.parityLen_apply, table1TreeParams_J,
      table1TreeParams_b]; decide
  have h2 : expectedTreeErrPaths 10 (treeCodeParityLen table1TreeParams) 2 = 9 := by
    rw [expectedTreeErrPaths_two, hp2]; norm_num
  have h3 : expectedTreeErrPaths 10 (treeCodeParityLen table1TreeParams) 3 = 99 / 128 := by
    rw [expectedTreeErrPaths_succ 10 _ (by decide : 1 ≤ 2), h2, hp3]; norm_num
  have h4 : expectedTreeErrPaths 10 (treeCodeParityLen table1TreeParams) 4 = 1071 / 8192 := by
    rw [expectedTreeErrPaths_succ 10 _ (by decide : 1 ≤ 3), h3, hp4]; norm_num
  refine ⟨expectedTreeErrPaths_one _ _, h2, h3, h4, ?_⟩
  rw [show Finset.Icc 2 (4 - 1) = {2, 3} by decide, Finset.sum_pair (by decide), h2, h3]
  norm_num

/-- Scheme 2 (`scheme2TreeParams`, `K = 10, Tp = 4, p = [0, 0, 0, 7]`) concrete `equ-52` and
`l. 503` evaluations. -/
theorem expectedTreeErrPaths_scheme2 :
    let p := treeCodeParityLen scheme2TreeParams
    expectedTreeErrPaths 10 p 2 = 9 ∧
      expectedTreeErrPaths 10 p 3 = 99 ∧
      expectedTreeErrPaths 10 p 4 = 999 / 128 ∧
      ((4 : ℝ) - 1) * 10 + ∑ j ∈ Finset.Icc 2 (4 - 1), expectedTreeErrPaths 10 p j * 10 =
        1110 := by
  dsimp only
  have hp {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 4) :
      treeCodeParityLen scheme2TreeParams j =
        scheme2TreeParams.parityLen ⟨j - 1, by rw [scheme2TreeParams_Tp]; omega⟩ :=
    treeCodeParityLen_apply scheme2TreeParams h1 (by rw [scheme2TreeParams_Tp]; exact h2)
  have hp2 : treeCodeParityLen scheme2TreeParams 2 = 0 := by
    rw [hp (by decide) (by decide)]; exact scheme2TreeParams_parityLen ⟨1, by decide⟩
  have hp3 : treeCodeParityLen scheme2TreeParams 3 = 0 := by
    rw [hp (by decide) (by decide)]; exact scheme2TreeParams_parityLen ⟨2, by decide⟩
  have hp4 : treeCodeParityLen scheme2TreeParams 4 = 7 := by
    rw [hp (by decide) le_rfl]; exact scheme2TreeParams_parityLen ⟨3, by decide⟩
  have h2 : expectedTreeErrPaths 10 (treeCodeParityLen scheme2TreeParams) 2 = 9 := by
    rw [expectedTreeErrPaths_two, hp2]; norm_num
  have h3 : expectedTreeErrPaths 10 (treeCodeParityLen scheme2TreeParams) 3 = 99 := by
    rw [expectedTreeErrPaths_succ 10 _ (by decide : 1 ≤ 2), h2, hp3]; norm_num
  have h4 : expectedTreeErrPaths 10 (treeCodeParityLen scheme2TreeParams) 4 = 999 / 128 := by
    rw [expectedTreeErrPaths_succ 10 _ (by decide : 1 ≤ 3), h3, hp4]; norm_num
  refine ⟨h2, h3, h4, ?_⟩
  rw [show Finset.Icc 2 (4 - 1) = {2, 3} by decide, Finset.sum_pair (by decide), h2, h3]
  norm_num

end Papers.arxiv_2405_11883
