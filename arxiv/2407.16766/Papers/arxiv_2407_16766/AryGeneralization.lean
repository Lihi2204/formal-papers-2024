module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2407_16766.Defs

import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Higher-Arity Generalizations and the $d > 2$ Deficient 2-Set Discrepancy

Finite-$n$ union bounds and asymptotic vanishing theorems for $d$-ary operations having $s$-element
deficient sets, specializing to binary groupoids ($d = 2$, $s \ge 3$) and proving that the
2-element deficient-set probability also vanishes for all arities $d > 2$.

## Main declarations

- `Papers.arxiv_2407_16766.binaryOpEquivAry`,
  `Papers.arxiv_2407_16766.binaryOpEquivAry_apply`,
  `Papers.arxiv_2407_16766.binaryOpEquivAry_symm_apply`,
  `Papers.arxiv_2407_16766.aryImage_binaryOpEquivAry`,
  `Papers.arxiv_2407_16766.isDeficientAry_binaryOpEquivAry_iff`,
  `Papers.arxiv_2407_16766.probReal_exists_deficient_eq_ary`: canonical equivalence between binary
  operations and $2$-ary operations and transfer of deficiency probabilities.
- `Papers.arxiv_2407_16766.probReal_exists_deficientAry_le`: finite-$n$ upper bound
  $\binom{n}{s}^2 (s / n)^{s^d}$ on the probability that a random $d$-ary operation on `Fin n`
  admits an $s$-element deficient set.
- `Papers.arxiv_2407_16766.tendsto_probReal_exists_deficientAry_ge_three`,
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_deficient_ge_three`: asymptotic vanishing for
  $s \ge 3$ across all arities $d \ge 2$ and for binary groupoids ($d = 2$).
- `Papers.arxiv_2407_16766.stirlingSecond_two_pow_two`,
  `Papers.arxiv_2407_16766.neg_half_stirlingSecond_two_pow`,
  `Papers.arxiv_2407_16766.one_sub_exp_neg_half_stirlingSecond_two_pow`: closed-form column-$2$
  Stirling identities at $2^d$ for all `d : ℕ`.
- `Papers.arxiv_2407_16766.tendsto_probReal_exists_deficientAry_two_of_gt_two`,
  `Papers.arxiv_2407_16766.paper_ary_two_formula_pos_of_gt_two`,
  `Papers.arxiv_2407_16766.not_tendsto_paper_ary_two_formula`: repaired zero-limit theorem for
  $d > 2$, $s = 2$ and refutation of the positive limiting formula stated in Section 3.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`):
- Abstract / Section 1 (lines 87, 108): `binaryOpEquivAry`, `aryImage_binaryOpEquivAry`,
  `isDeficientAry_binaryOpEquivAry_iff`, `probReal_exists_deficient_eq_ary`,
  `tendsto_probReal_exists_deficient_ge_three`.
- Section 3 (line 321, $s \ge 3$): `probReal_exists_deficientAry_le`,
  `tendsto_probReal_exists_deficientAry_ge_three`.
- Section 3 (lines 322--323, Stirling identity): `stirlingSecond_two_pow_two`,
  `neg_half_stirlingSecond_two_pow`, `one_sub_exp_neg_half_stirlingSecond_two_pow`.
- Section 3 (lines 321--323, $d > 2$ and $s = 2$):
  `tendsto_probReal_exists_deficientAry_two_of_gt_two`,
  `paper_ary_two_formula_pos_of_gt_two`, `not_tendsto_paper_ary_two_formula`.

## Formalization Notes

In `anotedef.tex` (`arXiv:2407.16766v1`), Section 3 (lines
321--323) states that for an operation of arity $d > 2$, the limiting probability of having a
2-element deficient set is $1 - \exp\bigl((1 - 2^{2^d - 1}) / 2\bigr) > 0$. In fact, for each
2-element subset $X$, fixing a partition of its $2^d$ entries into two values occurs with
probability $n(n - 1) / n^{2^d}$, and multiplying by $\binom{n}{2}$ gives $O(n^{4 - 2^d})$, which
tends to $0$ whenever $d > 2$ ($2^d \ge 8 > 4$). This module proves the repaired zero-limit
theorem (`tendsto_probReal_exists_deficientAry_two_of_gt_two`) and refutes the positive formula
(`not_tendsto_paper_ary_two_formula`).
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology

/-! ### Equivalence between binary and $2$-ary operations -/

section BinaryAryBridge

/-- Canonical equivalence between binary operations `A → A → A` and $2$-ary operations
`(Fin 2 → A) → A`. -/
def binaryOpEquivAry (A : Type*) : (A → A → A) ≃ ((Fin 2 → A) → A) where
  toFun op x := op (x 0) (x 1)
  invFun f a b := f ![a, b]
  left_inv _ := rfl
  right_inv f := funext fun x ↦ congrArg f (funext fun i ↦ by fin_cases i <;> rfl)

/-- Forward evaluation of `binaryOpEquivAry`. -/
@[simp]
theorem binaryOpEquivAry_apply (A : Type*) (op : A → A → A) (x : Fin 2 → A) :
    binaryOpEquivAry A op x = op (x 0) (x 1) :=
  rfl

/-- Inverse evaluation of `binaryOpEquivAry`. -/
@[simp]
theorem binaryOpEquivAry_symm_apply (A : Type*) (f : (Fin 2 → A) → A) (a b : A) :
    (binaryOpEquivAry A).symm f a b = f ![a, b] :=
  rfl

/-- Under `binaryOpEquivAry`, the $2$-ary image `aryImage` agrees with `opImage`. -/
theorem aryImage_binaryOpEquivAry {A : Type*} [DecidableEq A] (op : A → A → A) (X : Finset A) :
    aryImage (binaryOpEquivAry A op) X = opImage op X := by
  ext z
  simp only [mem_aryImage_iff, mem_opImage_iff, binaryOpEquivAry_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 0, hx 0, x 1, hx 1, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], fun i ↦ ?_, rfl⟩
    fin_cases i <;> simpa

/-- Under `binaryOpEquivAry`, $2$-ary deficiency coincides with binary deficiency
`IsDeficientOp`. -/
theorem isDeficientAry_binaryOpEquivAry_iff {A : Type*} [DecidableEq A] (op : A → A → A)
    (X : Finset A) :
    IsDeficientAry (binaryOpEquivAry A op) X ↔ IsDeficientOp op X := by
  rw [isDeficientAry_iff, isDeficientOp_iff, aryImage_binaryOpEquivAry]

/-- For every `n s : ℕ`, the probability that a random labelled groupoid of order `n` has an
`s`-element deficient set equals the $d = 2$ case of the $d$-ary probability. -/
theorem probReal_exists_deficient_eq_ary (n s : ℕ) :
    (uniformGroupoidMeasure n).real
        {op : Fin n → Fin n → Fin n | ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientOp op X} =
      (uniformAryOpMeasure 2 n).real
        {f : (Fin 2 → Fin n) → Fin n |
          ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X} := by
  classical
  rw [uniformGroupoidMeasure_real_apply, uniformAryOpMeasure_real_apply]
  congr 1
  rw [Nat.cast_inj]
  refine Finset.card_equiv (binaryOpEquivAry (Fin n)) fun op ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
  exact (isDeficientAry_binaryOpEquivAry_iff op X).symm

end BinaryAryBridge

/-! ### Finite-$n$ union bound and asymptotic vanishing for $d$-ary operations -/

section AryBounds

private lemma card_piFinset_const {d n : ℕ} (X : Finset (Fin n)) :
    (Fintype.piFinset fun _ : Fin d ↦ X).card = X.card ^ d := by
  rw [← Fintype.card_coe]
  let e : {x : Fin d → Fin n // x ∈ Fintype.piFinset fun _ : Fin d ↦ X} ≃
      (Fin d → {y : Fin n // y ∈ X}) :=
    { toFun := fun x i ↦ ⟨x.1 i, (Fintype.mem_piFinset.mp x.2) i⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, Fintype.mem_piFinset.mpr fun i ↦ (g i).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private def aryOpRestrictEquiv {d n : ℕ} (D : Finset (Fin d → Fin n)) (S : Finset (Fin n)) :
    {f : (Fin d → Fin n) → Fin n // ∀ x ∈ D, f x ∈ S} ≃
      ({x : Fin d → Fin n // x ∈ D} → {y : Fin n // y ∈ S}) ×
        ({x : Fin d → Fin n // x ∉ D} → Fin n) where
  toFun f := (fun x ↦ ⟨f.1 x.1, f.2 x.1 x.2⟩, fun x ↦ f.1 x.1)
  invFun p :=
    ⟨fun x ↦ if hx : x ∈ D then (p.1 ⟨x, hx⟩).1 else p.2 ⟨x, hx⟩, fun x hx ↦ by
      simp [hx]⟩
  left_inv f := Subtype.ext (funext fun x ↦ by by_cases hx : x ∈ D <;> simp [hx])
  right_inv p := Prod.ext
    (funext fun ⟨x, hx⟩ ↦ Subtype.ext (by simp [hx]))
    (funext fun ⟨x, hx⟩ ↦ by simp [hx])

private lemma card_filter_aryImage_subset {d n : ℕ} (X S : Finset (Fin n))
    [DecidablePred (fun f : (Fin d → Fin n) → Fin n ↦ aryImage f X ⊆ S)] :
    #{f : (Fin d → Fin n) → Fin n | aryImage f X ⊆ S} =
      S.card ^ (X.card ^ d) * n ^ (n ^ d - X.card ^ d) := by
  classical
  let D : Finset (Fin d → Fin n) := Fintype.piFinset fun _ : Fin d ↦ X
  have hiff (f : (Fin d → Fin n) → Fin n) : aryImage f X ⊆ S ↔ ∀ x ∈ D, f x ∈ S := by
    simp only [Finset.subset_iff, mem_aryImage_iff, D, Fintype.mem_piFinset]
    constructor
    · intro h x hx
      exact h ⟨x, hx, rfl⟩
    · rintro h z ⟨x, hx, rfl⟩
      exact h x hx
  have eSub : {f : (Fin d → Fin n) → Fin n // aryImage f X ⊆ S} ≃
      {f : (Fin d → Fin n) → Fin n // ∀ x ∈ D, f x ∈ S} :=
    { toFun := fun f ↦ ⟨f.1, (hiff f.1).mp f.2⟩
      invFun := fun f ↦ ⟨f.1, (hiff f.1).mpr f.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr eSub,
    Fintype.card_congr (aryOpRestrictEquiv D S), Fintype.card_prod]
  have hD : D.card = X.card ^ d := card_piFinset_const X
  have hIn : Fintype.card ({x : Fin d → Fin n // x ∈ D} → {y : Fin n // y ∈ S}) =
      S.card ^ (X.card ^ d) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hD]
  have hOut : Fintype.card ({x : Fin d → Fin n // x ∉ D} → Fin n) =
      n ^ (n ^ d - X.card ^ d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe, hD]
  rw [hIn, hOut]

/-- Finite-$n$ union bound for $d$-ary operations: for `1 ≤ n` and `s ≤ n`, the probability that a
random $d$-ary operation on `Fin n` has a deficient $s$-element set is at most
$\binom{n}{s}^2 (s / n)^{s^d}$. -/
theorem probReal_exists_deficientAry_le (d : ℕ) {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    (uniformAryOpMeasure d n).real
        {f : (Fin d → Fin n) → Fin n |
          ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X} ≤
      ((n.choose s : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ (s ^ d) / (n : ℝ) ^ (s ^ d) := by
  classical
  rw [uniformAryOpMeasure_real_apply]
  let subs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
  have hsub :
      Finset.univ.filter (· ∈ {f : (Fin d → Fin n) → Fin n |
          ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X}) ⊆
        subs.biUnion fun X ↦ subs.biUnion fun T ↦
          Finset.univ.filter fun f : (Fin d → Fin n) → Fin n ↦ aryImage f X ⊆ T := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    obtain ⟨X, hXc, hdef⟩ := hf
    have hXmem : X ∈ subs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXc⟩
    have hcard_im : (aryImage f X).card ≤ s := (isDeficientAry_iff f).mp hdef |>.trans_eq hXc
    have hcard_univ : s ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hs
    obtain ⟨T, hXT, -, hTc⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hcard_im hcard_univ
    have hTmem : T ∈ subs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩
    exact Finset.mem_biUnion.mpr ⟨X, hXmem, Finset.mem_biUnion.mpr ⟨T, hTmem,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXT⟩⟩⟩
  have hcard_le :
      #(Finset.univ.filter (· ∈ {f : (Fin d → Fin n) → Fin n |
          ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X})) ≤
        n.choose s * n.choose s * (s ^ (s ^ d) * n ^ (n ^ d - s ^ d)) := by
    calc
      #(Finset.univ.filter (· ∈ {f : (Fin d → Fin n) → Fin n |
            ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X}))
          ≤ #(subs.biUnion fun X ↦ subs.biUnion fun T ↦
              Finset.univ.filter fun f : (Fin d → Fin n) → Fin n ↦ aryImage f X ⊆ T) :=
            Finset.card_le_card hsub
      _ ≤ ∑ X ∈ subs, #(subs.biUnion fun T ↦
            Finset.univ.filter fun f : (Fin d → Fin n) → Fin n ↦ aryImage f X ⊆ T) :=
          Finset.card_biUnion_le
      _ ≤ ∑ X ∈ subs, ∑ T ∈ subs,
            #(Finset.univ.filter fun f : (Fin d → Fin n) → Fin n ↦ aryImage f X ⊆ T) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ = ∑ _X ∈ subs, ∑ _T ∈ subs, (s ^ (s ^ d) * n ^ (n ^ d - s ^ d)) := by
          refine Finset.sum_congr rfl fun X hX ↦ Finset.sum_congr rfl fun T hT ↦ ?_
          rw [card_filter_aryImage_subset, (Finset.mem_powersetCard.mp hX).2,
            (Finset.mem_powersetCard.mp hT).2]
      _ = n.choose s * n.choose s * (s ^ (s ^ d) * n ^ (n ^ d - s ^ d)) := by
          simp [subs, mul_assoc]
  have hsd : s ^ d ≤ n ^ d := Nat.pow_le_pow_left hs d
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hden_pos : (0 : ℝ) < ((n ^ (n ^ d) : ℕ) : ℝ) := by positivity
  have hpow : (n : ℝ) ^ (n ^ d) = (n : ℝ) ^ (s ^ d) * (n : ℝ) ^ (n ^ d - s ^ d) := by
    rw [← pow_add, Nat.add_sub_of_le hsd]
  calc
    (#(Finset.univ.filter (· ∈ {f : (Fin d → Fin n) → Fin n |
          ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X})) : ℝ) /
        ((n ^ (n ^ d) : ℕ) : ℝ)
        ≤ ((n.choose s * n.choose s * (s ^ (s ^ d) * n ^ (n ^ d - s ^ d)) : ℕ) : ℝ) /
            ((n ^ (n ^ d) : ℕ) : ℝ) := by gcongr
    _ = ((n.choose s : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ (s ^ d) / (n : ℝ) ^ (s ^ d) := by
        push_cast
        rw [hpow]
        have hpow_ne : (n : ℝ) ^ (n ^ d - s ^ d) ≠ 0 := pow_ne_zero _ hn0
        have hpow2_ne : (n : ℝ) ^ (s ^ d) ≠ 0 := pow_ne_zero _ hn0
        field_simp [hpow_ne, hpow2_ne]

private lemma tendsto_probReal_exists_deficientAry_of_two_mul_lt_pow {d s : ℕ}
    (hs1 : 1 ≤ s) (hexp : 2 * s + 1 ≤ s ^ d) :
    Tendsto
      (fun n : ℕ ↦ (uniformAryOpMeasure d n).real
        {f | ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (s : ℝ) ^ (s ^ d) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat ((s : ℝ) ^ (s ^ d))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  refine eventually_atTop.mpr ⟨s, fun n hs_le ↦ ?_⟩
  have hn : 1 ≤ n := hs1.trans hs_le
  have hbound := probReal_exists_deficientAry_le d hn hs_le
  have hch : ((n.choose s : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * s) := by
    have h1 : ((n.choose s : ℕ) : ℝ) ≤ (n : ℝ) ^ s := by
      exact_mod_cast Nat.choose_le_pow n s
    calc
      ((n.choose s : ℕ) : ℝ) ^ 2 ≤ ((n : ℝ) ^ s) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
  have hpow_le : (n : ℝ) ^ (2 * s + 1) ≤ (n : ℝ) ^ (s ^ d) :=
    pow_le_pow_right₀ (by exact_mod_cast hn) hexp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ (s ^ d) := by positivity
  refine hbound.trans ?_
  calc
    ((n.choose s : ℕ) : ℝ) ^ 2 * (s : ℝ) ^ (s ^ d) / (n : ℝ) ^ (s ^ d)
        ≤ (n : ℝ) ^ (2 * s) * (s : ℝ) ^ (s ^ d) / (n : ℝ) ^ (s ^ d) := by gcongr
    _ ≤ (s : ℝ) ^ (s ^ d) / (n : ℝ) := by
        rw [div_le_div_iff₀ hden_pos hn_pos]
        calc
          (n : ℝ) ^ (2 * s) * (s : ℝ) ^ (s ^ d) * (n : ℝ)
              = (s : ℝ) ^ (s ^ d) * (n : ℝ) ^ (2 * s + 1) := by ring
          _ ≤ (s : ℝ) ^ (s ^ d) * (n : ℝ) ^ (s ^ d) := by gcongr

/-- For every arity `d ≥ 2` and subset size `s ≥ 3`, the probability that a random $d$-ary
operation on `Fin n` admits a deficient $s$-element set tends to $0$ as $n \to \infty$. -/
theorem tendsto_probReal_exists_deficientAry_ge_three {d s : ℕ} (hd : 2 ≤ d) (hs : 3 ≤ s) :
    Tendsto
      (fun n : ℕ ↦ (uniformAryOpMeasure d n).real
        {f | ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientAry f X})
      atTop (𝓝 0) := by
  have hexp : 2 * s + 1 ≤ s ^ d := by
    calc
      2 * s + 1 ≤ s * s := by nlinarith
      _ = s ^ 2 := (sq s).symm
      _ ≤ s ^ d := Nat.pow_le_pow_right (by omega) hd
  exact tendsto_probReal_exists_deficientAry_of_two_mul_lt_pow (by omega) hexp

/-- Binary specialization ($d = 2$): for every `s ≥ 3`, the probability that a random labelled
groupoid of order `n` admits a deficient $s$-element set tends to $0$ as $n \to \infty$. -/
theorem tendsto_probReal_exists_deficient_ge_three {s : ℕ} (hs : 3 ≤ s) :
    Tendsto
      (fun n : ℕ ↦ (uniformGroupoidMeasure n).real
        {op | ∃ X : Finset (Fin n), X.card = s ∧ IsDeficientOp op X})
      atTop (𝓝 0) := by
  simp_rw [probReal_exists_deficient_eq_ary]
  exact tendsto_probReal_exists_deficientAry_ge_three le_rfl hs

end AryBounds

/-! ### Stirling identities and Section 3 $d > 2$, $s = 2$ discrepancy -/

section StirlingAndTwoSetErratum

/-- Closed form for the column-$2$ Stirling number of the second kind at $2^d$:
$\genfrac{\{}{\}}{0pt}{}{2^d}{2} = 2^{2^d - 1} - 1$ for every `d : ℕ`. -/
theorem stirlingSecond_two_pow_two (d : ℕ) :
    (2 ^ d).stirlingSecond 2 = 2 ^ (2 ^ d - 1) - 1 := by
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  nth_rw 1 [← Nat.sub_add_cancel hpow]
  rw [Nat.stirlingSecond_succ_two]

/-- Real exponent identity
$-\frac{1}{2} \genfrac{\{}{\}}{0pt}{}{2^d}{2} = \frac{1 - 2^{2^d - 1}}{2}$
for every `d : ℕ`. -/
theorem neg_half_stirlingSecond_two_pow (d : ℕ) :
    -(1 / 2 : ℝ) * (((2 ^ d).stirlingSecond 2 : ℕ) : ℝ) = (1 - (2 : ℝ) ^ (2 ^ d - 1)) / 2 := by
  have hpow : 1 ≤ 2 ^ (2 ^ d - 1) := Nat.one_le_two_pow
  rw [stirlingSecond_two_pow_two d, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]
  ring

/-- Exponential identity $1 - \exp\bigl(-\frac{1}{2} \genfrac{\{}{\}}{0pt}{}{2^d}{2}\bigr) =
1 - \exp\bigl((1 - 2^{2^d - 1}) / 2\bigr)$ for every `d : ℕ`. -/
theorem one_sub_exp_neg_half_stirlingSecond_two_pow (d : ℕ) :
    1 - Real.exp (-(1 / 2 : ℝ) * (((2 ^ d).stirlingSecond 2 : ℕ) : ℝ)) =
      1 - Real.exp ((1 - (2 : ℝ) ^ (2 ^ d - 1)) / 2) := by
  rw [neg_half_stirlingSecond_two_pow d]

/-- Repaired limit theorem for $d > 2$ and $s = 2$: the probability that a random $d$-ary
operation on `Fin n` admits a deficient $2$-element set tends to $0$ as $n \to \infty$. -/
theorem tendsto_probReal_exists_deficientAry_two_of_gt_two {d : ℕ} (hd : 2 < d) :
    Tendsto
      (fun n : ℕ ↦ (uniformAryOpMeasure d n).real
        {f | ∃ X : Finset (Fin n), X.card = 2 ∧ IsDeficientAry f X})
      atTop (𝓝 0) := by
  have hexp : 2 * 2 + 1 ≤ 2 ^ d := by
    calc
      2 * 2 + 1 ≤ 2 ^ 3 := by decide
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  exact tendsto_probReal_exists_deficientAry_of_two_mul_lt_pow (by decide) hexp

/-- For every `2 < d`, the limiting expression $1 - \exp\bigl((1 - 2^{2^d - 1}) / 2\bigr)$ is
strictly positive. -/
theorem paper_ary_two_formula_pos_of_gt_two {d : ℕ} (hd : 2 < d) :
    0 < 1 - Real.exp ((1 - (2 : ℝ) ^ (2 ^ d - 1)) / 2) := by
  have h1 : 1 ≤ 2 ^ d - 1 := by
    have h8 : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ d - 1) := by
    have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ d - 1) := Nat.pow_le_pow_right (by decide) h1
    exact_mod_cast h2
  have hexp : Real.exp ((1 - (2 : ℝ) ^ (2 ^ d - 1)) / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- For every `2 < d`, the probability of a random $d$-ary operation having a $2$-element
deficient set does not converge to $1 - \exp\bigl((1 - 2^{2^d - 1}) / 2\bigr)$. -/
theorem not_tendsto_paper_ary_two_formula {d : ℕ} (hd : 2 < d) :
    ¬ Tendsto
        (fun n : ℕ ↦ (uniformAryOpMeasure d n).real
          {f | ∃ X : Finset (Fin n), X.card = 2 ∧ IsDeficientAry f X})
        atTop (𝓝 (1 - Real.exp ((1 - (2 : ℝ) ^ (2 ^ d - 1)) / 2))) := by
  intro htend
  have hzero := tendsto_nhds_unique (tendsto_probReal_exists_deficientAry_two_of_gt_two hd) htend
  exact (paper_ary_two_formula_pos_of_gt_two hd).ne hzero

end StirlingAndTwoSetErratum

end Papers.arxiv_2407_16766
