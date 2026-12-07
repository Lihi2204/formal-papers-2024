module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guangping Liang, Yu Zhang, and Haode Zuo, "Additive and subtractive bases of Z_m in average",
arXiv:2407.02344 (v1, 2024-07-02), https://arxiv.org/abs/2407.02344. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.RuzsaNumber
public import PaperLib.Combinatorics.DifferenceSet.Defs

/-!
# Additive and Subtractive Bases of `ZMod m` in Average: Foundations

This module formalizes the foundational objects, representation-sum identities, uniform Euclidean
grid upper bounds, asymptotic lower bound, Ruzsa-number comparison, and Section 1 conjectures
for additive and subtractive bases of `ZMod m` in average from Liang, Zhang, and Zuo,
*Additive and subtractive bases of $\mathbb{Z}_m$ in average* (`arXiv:2407.02344v2`).

## Main declarations

* `Papers.arxiv_2407_02344.addBasisFinsets`, `Papers.arxiv_2407_02344.addBasisFinsets_def`,
  `Papers.arxiv_2407_02344.mem_addBasisFinsets`,
  `Papers.arxiv_2407_02344.mem_addBasisFinsets_iff_addRepCount`,
  `Papers.arxiv_2407_02344.univ_mem_addBasisFinsets`,
  `Papers.arxiv_2407_02344.addBasisFinsets_nonempty`: the family $\mathcal{H}_m$ of additive
  bases of `ZMod m`.
* `Papers.arxiv_2407_02344.sum_addConvolution_self_eq_card_sq`,
  `Papers.arxiv_2407_02344.sum_addRepCount_self_eq_ncard_sq`:
  summing the additive representation count over `ZMod m` equals `(#A) ^ 2`.
* `Papers.arxiv_2407_02344.avgAddRep`, `Papers.arxiv_2407_02344.avgAddRep_def`,
  `Papers.arxiv_2407_02344.avgAddRep_eq_card_sq_div`,
  `Papers.arxiv_2407_02344.one_le_avgAddRep_of_mem`, `Papers.arxiv_2407_02344.minAvgAddRep`,
  `Papers.arxiv_2407_02344.minAvgAddRep_def`,
  `Papers.arxiv_2407_02344.minAvgAddRep_le_of_mem`,
  `Papers.arxiv_2407_02344.exists_mem_addBasisFinsets_minAvgAddRep`,
  `Papers.arxiv_2407_02344.one_le_minAvgAddRep`,
  `Papers.arxiv_2407_02344.minAvgAddRep_le_card_sq_div_of_mem`,
  `Papers.arxiv_2407_02344.minAvgAddRep_le_ruzsaNumber`, `Papers.arxiv_2407_02344.minAvgAddRepSeq`,
  `Papers.arxiv_2407_02344.minAvgAddRepSeq_zero`,
  `Papers.arxiv_2407_02344.minAvgAddRepSeq_succ`,
  `Papers.arxiv_2407_02344.minAvgAddRepSeq_of_neZero`,
  `Papers.arxiv_2407_02344.one_le_minAvgAddRepSeq`:
  mean additive representation count, minimal mean value $\ell_m$, comparison $\ell_m \le R_m$,
  and sequence extension.
* `Papers.arxiv_2407_02344.exists_addBasis_card_le_two_mul_sqrt`,
  `Papers.arxiv_2407_02344.minAvgAddRep_le_sixteen`,
  `Papers.arxiv_2407_02344.isBoundedUnder_le_minAvgAddRepSeq`,
  `Papers.arxiv_2407_02344.isBoundedUnder_ge_minAvgAddRepSeq`,
  `Papers.arxiv_2407_02344.isCoboundedUnder_le_minAvgAddRepSeq`,
  `Papers.arxiv_2407_02344.isCoboundedUnder_ge_minAvgAddRepSeq`:
  uniform Euclidean grid upper bound $\ell_m \le 16$ and boundedness guards.
* `Papers.arxiv_2407_02344.two_sub_le_minAvgAddRep`,
  `Papers.arxiv_2407_02344.two_le_liminf_minAvgAddRepSeq`:
  the Sándor–Yang / Ding–Zhao lower bound $\liminf_{m \to \infty} \ell_m \ge 2$.
* `Papers.arxiv_2407_02344.subBasisFinsets`, `Papers.arxiv_2407_02344.subBasisFinsets_def`,
  `Papers.arxiv_2407_02344.mem_subBasisFinsets`,
  `Papers.arxiv_2407_02344.univ_mem_subBasisFinsets`,
  `Papers.arxiv_2407_02344.subBasisFinsets_nonempty`,
  `Papers.arxiv_2407_02344.sum_addDiffCount_self_eq_card_sq`, `Papers.arxiv_2407_02344.avgDiffRep`,
  `Papers.arxiv_2407_02344.avgDiffRep_def`,
  `Papers.arxiv_2407_02344.avgDiffRep_eq_card_sq_div`,
  `Papers.arxiv_2407_02344.one_le_avgDiffRep_of_mem`, `Papers.arxiv_2407_02344.minAvgDiffRep`,
  `Papers.arxiv_2407_02344.minAvgDiffRep_def`,
  `Papers.arxiv_2407_02344.minAvgDiffRep_le_of_mem`,
  `Papers.arxiv_2407_02344.exists_mem_subBasisFinsets_minAvgDiffRep`,
  `Papers.arxiv_2407_02344.one_le_minAvgDiffRep`,
  `Papers.arxiv_2407_02344.minAvgDiffRep_le_card_sq_div_of_mem`,
  `Papers.arxiv_2407_02344.minAvgDiffRepSeq`,
  `Papers.arxiv_2407_02344.minAvgDiffRepSeq_zero`,
  `Papers.arxiv_2407_02344.minAvgDiffRepSeq_succ`,
  `Papers.arxiv_2407_02344.minAvgDiffRepSeq_of_neZero`,
  `Papers.arxiv_2407_02344.one_le_minAvgDiffRepSeq`: the family $\mathcal{K}_m$ of subtractive
  bases, total difference-count identity, and minimal mean value $g_m$.
* `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul_sqrt`,
  `Papers.arxiv_2407_02344.minAvgDiffRep_le_sixteen`,
  `Papers.arxiv_2407_02344.isBoundedUnder_le_minAvgDiffRepSeq`,
  `Papers.arxiv_2407_02344.isBoundedUnder_ge_minAvgDiffRepSeq`,
  `Papers.arxiv_2407_02344.isCoboundedUnder_le_minAvgDiffRepSeq`,
  `Papers.arxiv_2407_02344.isCoboundedUnder_ge_minAvgDiffRepSeq`:
  uniform subtractive grid upper bound $g_m \le 16$ and boundedness guards.
* `Papers.arxiv_2407_02344.DingZhaoLiminfConjecture`,
  `Papers.arxiv_2407_02344.dingZhaoLiminfConjecture_def`,
  `Papers.arxiv_2407_02344.dingZhaoLiminfConjecture_iff`,
  `Papers.arxiv_2407_02344.AvgDiffRepLimitConjecture`,
  `Papers.arxiv_2407_02344.avgDiffRepLimitConjecture_def`,
  `Papers.arxiv_2407_02344.avgDiffRepLimitConjecture_iff`:
  Section 1 conjectures on $\ell_m$ and $g_m$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02344v2`):

* Abstract and Section 1 ($\sigma_A$, $\mathcal{H}_m$, $\ell_m$, $\ell_m \le R_m$):
  `Papers.arxiv_2407_02344.addBasisFinsets`, `Papers.arxiv_2407_02344.avgAddRep`,
  `Papers.arxiv_2407_02344.minAvgAddRep`, `Papers.arxiv_2407_02344.minAvgAddRep_le_ruzsaNumber`,
  `Papers.arxiv_2407_02344.minAvgAddRepSeq`.
* Section 1 ($\delta_A$, $\mathcal{K}_m$, $g_m$): `Papers.arxiv_2407_02344.subBasisFinsets`,
  `Papers.arxiv_2407_02344.avgDiffRep`, `Papers.arxiv_2407_02344.minAvgDiffRep`,
  `Papers.arxiv_2407_02344.minAvgDiffRepSeq`.
* Section 1, Sándor–Yang / Ding–Zhao lower bound ($\liminf_{m \to \infty} \ell_m \ge 2$):
  `Papers.arxiv_2407_02344.two_sub_le_minAvgAddRep`,
  `Papers.arxiv_2407_02344.two_le_liminf_minAvgAddRepSeq`.
* Section 1 conjectures ($\liminf_{m \to \infty} \ell_m \ge 3$ and $\lim_{m \to \infty} g_m = 1$):
  `Papers.arxiv_2407_02344.DingZhaoLiminfConjecture`,
  `Papers.arxiv_2407_02344.AvgDiffRepLimitConjecture`.
* Section 2, Lemma 2.3: `Papers.arxiv_2407_02344.sum_addConvolution_self_eq_card_sq`,
  `Papers.arxiv_2407_02344.sum_addRepCount_self_eq_ncard_sq`.
* Section 3, Lemma 3.2: `Papers.arxiv_2407_02344.sum_addDiffCount_self_eq_card_sq`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2407_02344

private lemma div_sq_le_sixteen_of_le_two_mul_sqrt {m k : ℕ} (hm : 1 ≤ m)
    (hk : k ≤ 2 * (Nat.sqrt (m - 1) + 1)) : (k : ℝ) ^ 2 / (m : ℝ) ≤ 16 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : k ^ 2 ≤ 16 * m := by
    set s : ℕ := Nat.sqrt (m - 1)
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · have hk2 : k ≤ 2 := by simpa [s, hs0] using hk
      have hk4 : k ^ 2 ≤ 4 := by nlinarith
      omega
    · have hk4 : k ≤ 4 * s := by omega
      have hss : s * s ≤ m - 1 := Nat.sqrt_le (m - 1)
      have hk16 : k ^ 2 ≤ 16 * (s * s) := by nlinarith
      omega
  rw [div_le_iff₀ hm_pos]
  exact_mod_cast hsq

/-! ### 1. Additive Bases of `ZMod m` and Minimal Mean Representation -/

section AdditiveBases

/-- The finite family of subsets `A : Finset (ZMod m)` such that every `n : ZMod m` admits at
least one representation `n = x + y` with `x, y ∈ A`. -/
def addBasisFinsets (m : ℕ) [NeZero m] : Finset (Finset (ZMod m)) :=
  Finset.univ.filter fun A ↦ ∀ n : ZMod m, 1 ≤ A.addConvolution A n

/-- Definitional unfolding of `ZMod.addBasisFinsets`. -/
theorem addBasisFinsets_def (m : ℕ) [NeZero m] :
    addBasisFinsets m = Finset.univ.filter fun A ↦ ∀ n : ZMod m, 1 ≤ A.addConvolution A n :=
  rfl

/-- Membership characterization of `ZMod.addBasisFinsets`. -/
@[simp, grind =]
theorem mem_addBasisFinsets {m : ℕ} [NeZero m] {A : Finset (ZMod m)} :
    A ∈ addBasisFinsets m ↔ ∀ n : ZMod m, 1 ≤ A.addConvolution A n := by
  simp [addBasisFinsets_def]

/-- Characterization of `ZMod.addBasisFinsets` in terms of `Set.addRepCount`. -/
theorem mem_addBasisFinsets_iff_addRepCount {m : ℕ} [NeZero m] {A : Finset (ZMod m)} :
    A ∈ addBasisFinsets m ↔
      ∀ n : ZMod m, 1 ≤ Set.addRepCount (A : Set (ZMod m)) (A : Set (ZMod m)) n := by
  simp [Set.addRepCount_coe]

/-- The whole group `Finset.univ : Finset (ZMod m)` belongs to `ZMod.addBasisFinsets m`. -/
theorem univ_mem_addBasisFinsets (m : ℕ) [NeZero m] :
    (Finset.univ : Finset (ZMod m)) ∈ addBasisFinsets m := by
  rw [mem_addBasisFinsets]
  intro n
  rw [Finset.univ_addConvolution, Finset.card_univ, ZMod.card]
  exact NeZero.pos m

/-- The family `ZMod.addBasisFinsets m` is nonempty for every `m ≥ 1`. -/
theorem addBasisFinsets_nonempty (m : ℕ) [NeZero m] :
    (addBasisFinsets m).Nonempty :=
  ⟨Finset.univ, univ_mem_addBasisFinsets m⟩

/-- Summing `A.addConvolution A n` over all `n : ZMod m` equals `(#A) ^ 2`. -/
theorem sum_addConvolution_self_eq_card_sq (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    ∑ n : ZMod m, A.addConvolution A n = (#A) ^ 2 := by
  simp_rw [← Set.addRepCount_coe]
  simpa [Set.ncard_coe_finset, sq] using
    Set.sum_addRepCount (A : Set (ZMod m)) (A : Set (ZMod m))

/-- Summing `Set.addRepCount A A n` over all `n : ZMod m` equals `A.ncard ^ 2`. -/
theorem sum_addRepCount_self_eq_ncard_sq (m : ℕ) [NeZero m] (A : Set (ZMod m)) :
    ∑ n : ZMod m, Set.addRepCount A A n = A.ncard ^ 2 := by
  simpa [sq] using Set.sum_addRepCount A A

/-- The mean additive representation count `m⁻¹ * ∑ n, A.addConvolution A n` of `A ⊆ ZMod m`. -/
noncomputable def avgAddRep (m : ℕ) [NeZero m] (A : Finset (ZMod m)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ n : ZMod m, (A.addConvolution A n : ℝ)

/-- Definitional unfolding of `ZMod.avgAddRep`. -/
theorem avgAddRep_def (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    avgAddRep m A = (m : ℝ)⁻¹ * ∑ n : ZMod m, (A.addConvolution A n : ℝ) :=
  rfl

/-- Evaluation of `ZMod.avgAddRep m A` as `(#A : ℝ) ^ 2 / (m : ℝ)`. -/
theorem avgAddRep_eq_card_sq_div (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    avgAddRep m A = (#A : ℝ) ^ 2 / (m : ℝ) := by
  rw [avgAddRep_def, ← Nat.cast_sum, sum_addConvolution_self_eq_card_sq, Nat.cast_pow,
    div_eq_inv_mul]

/-- Every additive basis `A ∈ ZMod.addBasisFinsets m` has average representation count at least
`1`. -/
theorem one_le_avgAddRep_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ addBasisFinsets m) : 1 ≤ avgAddRep m A := by
  rw [mem_addBasisFinsets] at hA
  rw [avgAddRep_def]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum : (m : ℝ) ≤ ∑ n : ZMod m, (A.addConvolution A n : ℝ) := by
    calc
      (m : ℝ) = ∑ _n : ZMod m, (1 : ℝ) := by simp [ZMod.card]
      _ ≤ ∑ n : ZMod m, (A.addConvolution A n : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ by exact_mod_cast hA n
  calc
    (1 : ℝ) = (m : ℝ)⁻¹ * m := (inv_mul_cancel₀ hm.ne').symm
    _ ≤ (m : ℝ)⁻¹ * ∑ n : ZMod m, (A.addConvolution A n : ℝ) := by gcongr

/-- The minimal mean additive representation count $\ell_m$ over all additive bases in
`ZMod.addBasisFinsets m`. -/
noncomputable def minAvgAddRep (m : ℕ) [NeZero m] : ℝ :=
  ((addBasisFinsets m).image (avgAddRep m)).min'
    (Finset.image_nonempty.mpr (addBasisFinsets_nonempty m))

/-- Definitional unfolding of `ZMod.minAvgAddRep`. -/
theorem minAvgAddRep_def (m : ℕ) [NeZero m] :
    minAvgAddRep m = ((addBasisFinsets m).image (avgAddRep m)).min'
      (Finset.image_nonempty.mpr (addBasisFinsets_nonempty m)) :=
  rfl

/-- Any additive basis `A ∈ ZMod.addBasisFinsets m` upper-bounds `ZMod.minAvgAddRep m`. -/
theorem minAvgAddRep_le_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ addBasisFinsets m) : minAvgAddRep m ≤ avgAddRep m A := by
  rw [minAvgAddRep_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hA)

/-- There exists an additive basis `A ∈ ZMod.addBasisFinsets m` attaining `ZMod.minAvgAddRep m`. -/
theorem exists_mem_addBasisFinsets_minAvgAddRep (m : ℕ) [NeZero m] :
    ∃ A ∈ addBasisFinsets m, avgAddRep m A = minAvgAddRep m := by
  have hmem : minAvgAddRep m ∈ (addBasisFinsets m).image (avgAddRep m) := by
    rw [minAvgAddRep_def]
    exact Finset.min'_mem _ _
  exact Finset.mem_image.mp hmem

/-- Lower bound `1 ≤ ZMod.minAvgAddRep m` for all `m ≥ 1`. -/
theorem one_le_minAvgAddRep (m : ℕ) [NeZero m] : 1 ≤ minAvgAddRep m := by
  obtain ⟨A, hA, hEq⟩ := exists_mem_addBasisFinsets_minAvgAddRep m
  rw [← hEq]
  exact one_le_avgAddRep_of_mem hA

/-- Any additive basis `A ∈ ZMod.addBasisFinsets m` gives
`ZMod.minAvgAddRep m ≤ (#A : ℝ) ^ 2 / m`. -/
theorem minAvgAddRep_le_card_sq_div_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ addBasisFinsets m) : minAvgAddRep m ≤ (#A : ℝ) ^ 2 / (m : ℝ) := by
  rw [← avgAddRep_eq_card_sq_div]
  exact minAvgAddRep_le_of_mem hA

/-- Comparison between `ZMod.minAvgAddRep m` and `ZMod.ruzsaNumber m` for all `m ≥ 1`. -/
theorem minAvgAddRep_le_ruzsaNumber (m : ℕ) [NeZero m] :
    minAvgAddRep m ≤ (ZMod.ruzsaNumber m : ℝ) := by
  obtain ⟨A, hA⟩ := ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber m
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  have hmem : A ∈ addBasisFinsets m := mem_addBasisFinsets.mpr fun n ↦ (hA n).1
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum : ∑ n : ZMod m, (A.addConvolution A n : ℝ) ≤ m * (ZMod.ruzsaNumber m : ℝ) := by
    calc
      ∑ n : ZMod m, (A.addConvolution A n : ℝ)
        ≤ ∑ _n : ZMod m, (ZMod.ruzsaNumber m : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by exact_mod_cast (hA n).2
      _ = m * (ZMod.ruzsaNumber m : ℝ) := by simp [ZMod.card]
  calc
    minAvgAddRep m ≤ avgAddRep m A := minAvgAddRep_le_of_mem hmem
    _ = (m : ℝ)⁻¹ * ∑ n : ZMod m, (A.addConvolution A n : ℝ) := avgAddRep_def m A
    _ ≤ (m : ℝ)⁻¹ * (m * (ZMod.ruzsaNumber m : ℝ)) := by gcongr
    _ = (ZMod.ruzsaNumber m : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]

/-- Totalized sequence `ℕ → ℝ` extending `ZMod.minAvgAddRep m` with value `0` at `0`. -/
noncomputable def minAvgAddRepSeq : ℕ → ℝ
  | 0 => 0
  | m + 1 => minAvgAddRep (m + 1)

@[simp]
theorem minAvgAddRepSeq_zero : minAvgAddRepSeq 0 = 0 :=
  rfl

@[simp]
theorem minAvgAddRepSeq_succ (m : ℕ) : minAvgAddRepSeq (m + 1) = minAvgAddRep (m + 1) :=
  rfl

/-- On nonzero `m`, `ZMod.minAvgAddRepSeq m` agrees with `ZMod.minAvgAddRep m`. -/
theorem minAvgAddRepSeq_of_neZero (m : ℕ) [NeZero m] :
    minAvgAddRepSeq m = minAvgAddRep m := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne m) with ⟨k, rfl⟩
  rfl

/-- Lower bound `1 ≤ ZMod.minAvgAddRepSeq m` whenever `1 ≤ m`. -/
theorem one_le_minAvgAddRepSeq {m : ℕ} (hm : 1 ≤ m) : 1 ≤ minAvgAddRepSeq m := by
  have hnz : NeZero m := ⟨by omega⟩
  rw [minAvgAddRepSeq_of_neZero m]
  exact one_le_minAvgAddRep m

end AdditiveBases

/-! ### 2. Uniform Additive Grid Bound and Sándor–Yang / Ding–Zhao Lower Bound -/

section AdditiveBounds

/-- Euclidean grid construction of an additive basis of `ZMod m` of size at most
`2 * (Nat.sqrt (m - 1) + 1)`. -/
theorem exists_addBasis_card_le_two_mul_sqrt (m : ℕ) [NeZero m] :
    ∃ A ∈ addBasisFinsets m, #A ≤ 2 * (Nat.sqrt (m - 1) + 1) := by
  let s : ℕ := Nat.sqrt (m - 1) + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hm_le : m ≤ s * s := by
    have hlt : m - 1 < s * s := Nat.lt_succ_sqrt (m - 1)
    have hm_pos : 1 ≤ m := NeZero.pos m
    omega
  let S : Finset ℕ := Finset.range s ∪ (Finset.range s).image (· * s)
  let A : Finset (ZMod m) := S.image ((↑) : ℕ → ZMod m)
  have hS_card : #S ≤ 2 * s := by
    calc
      #S ≤ #(Finset.range s) + #((Finset.range s).image (· * s)) := Finset.card_union_le _ _
      _ ≤ s + s := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left (Finset.card_image_le.trans_eq (Finset.card_range s)) s
      _ = 2 * s := (two_mul s).symm
  have hA_card : #A ≤ 2 * s := Finset.card_image_le.trans hS_card
  refine ⟨A, mem_addBasisFinsets.mpr fun n ↦ ?_, hA_card⟩
  refine Nat.succ_le_of_lt (Finset.addConvolution_pos.mpr (Finset.mem_add.mpr ?_))
  have hn_lt : n.val < s * s := (ZMod.val_lt n).trans_le hm_le
  let q : ℕ := n.val / s
  let r : ℕ := n.val % s
  have hq_lt : q < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr_lt : r < s := Nat.mod_lt n.val hs_pos
  have hqs_mem : ((q * s : ℕ) : ZMod m) ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr hq_lt)))
  have hr_mem : (r : ZMod m) ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_range.mpr hr_lt))
  refine ⟨((q * s : ℕ) : ZMod m), hqs_mem, (r : ZMod m), hr_mem, ?_⟩
  have hdecomp : q * s + r = n.val := by
    rw [mul_comm]
    exact Nat.div_add_mod n.val s
  rw [← Nat.cast_add, hdecomp, ZMod.natCast_zmod_val]

/-- Uniform upper bound `ZMod.minAvgAddRep m ≤ 16` for all `m ≥ 1`. -/
theorem minAvgAddRep_le_sixteen (m : ℕ) [NeZero m] : minAvgAddRep m ≤ 16 := by
  obtain ⟨A, hA, hcard⟩ := exists_addBasis_card_le_two_mul_sqrt m
  exact (minAvgAddRep_le_card_sq_div_of_mem hA).trans
    (div_sq_le_sixteen_of_le_two_mul_sqrt (NeZero.pos m) hcard)

/-- `ZMod.minAvgAddRepSeq` is eventually bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_minAvgAddRepSeq :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop minAvgAddRepSeq := by
  refine Filter.isBoundedUnder_of ⟨16, fun m ↦ ?_⟩
  rcases m with _ | m
  · simp
  · exact minAvgAddRep_le_sixteen (m + 1)

/-- `ZMod.minAvgAddRepSeq` is eventually bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_minAvgAddRepSeq :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop minAvgAddRepSeq :=
  Filter.isBoundedUnder_of_eventually_ge (Filter.eventually_atTop.mpr ⟨1, fun _ hm ↦
    one_le_minAvgAddRepSeq hm⟩)

/-- `ZMod.minAvgAddRepSeq` is cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_le_minAvgAddRepSeq :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop minAvgAddRepSeq :=
  isBoundedUnder_ge_minAvgAddRepSeq.isCoboundedUnder_le

/-- `ZMod.minAvgAddRepSeq` is cobounded below along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_minAvgAddRepSeq :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop minAvgAddRepSeq :=
  isBoundedUnder_le_minAvgAddRepSeq.isCoboundedUnder_ge

/-- Finite-`m` lower bound `2 - √(2 / m) ≤ ZMod.minAvgAddRep m` for all `m ≥ 1`. -/
theorem two_sub_le_minAvgAddRep (m : ℕ) [NeZero m] :
    2 - Real.sqrt (2 / (m : ℝ)) ≤ minAvgAddRep m := by
  obtain ⟨A, hA, hEq⟩ := exists_mem_addBasisFinsets_minAvgAddRep m
  rw [← hEq, avgAddRep_eq_card_sq_div]
  have hm_pos_nat : 1 ≤ m := NeZero.pos m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  have hcov : (Finset.univ : Finset (ZMod m)) ⊆ A + A := by
    intro n _
    exact Finset.addConvolution_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (mem_addBasisFinsets.mp hA n))
  have hm_le_choose : m ≤ (#A + 1).choose 2 := by
    calc
      m = #(Finset.univ : Finset (ZMod m)) := by rw [Finset.card_univ, ZMod.card]
      _ ≤ #(A + A) := Finset.card_le_card hcov
      _ ≤ (#A + 1).choose 2 := Finset.card_add_self_le_choose A
  have h2m_le : 2 * m ≤ (#A + 1) * #A := by
    have hch : (#A + 1).choose 2 = (#A + 1) * #A / 2 := by
      simpa using Nat.choose_two_right (#A + 1)
    omega
  have h2m_real : 2 * (m : ℝ) ≤ (#A : ℝ) ^ 2 + (#A : ℝ) := by
    have h2m' : 2 * m ≤ #A ^ 2 + #A := by rw [sq]; nlinarith
    exact_mod_cast h2m'
  set x : ℝ := (#A : ℝ)
  set y : ℝ := Real.sqrt (2 * (m : ℝ))
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  have hhalf_sq : 2 * (m : ℝ) < (x + 1 / 2) ^ 2 := by linarith
  have hlt_x_half : y < x + 1 / 2 := by
    have hsq_lt : y ^ 2 < (x + 1 / 2) ^ 2 := by linarith
    have hx_half_nonneg : 0 ≤ x + 1 / 2 := by positivity
    nlinarith
  have hy_gt_half : (1 : ℝ) / 2 < y := by
    have h2m_ge : (2 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos_nat
      linarith
    nlinarith
  have hsub_pos : 0 < y - 1 / 2 := sub_pos.mpr hy_gt_half
  have hsq_lower : (y - 1 / 2) ^ 2 < x ^ 2 := by nlinarith
  have hx_sq_ge : 2 * (m : ℝ) - y ≤ x ^ 2 := by linarith
  have hsqrt_div : Real.sqrt (2 / (m : ℝ)) = y / (m : ℝ) := by
    have h1 : 2 / (m : ℝ) = (2 * (m : ℝ)) / (m : ℝ) ^ 2 := by
      field_simp [hm_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le]
  rw [hsqrt_div, le_div_iff₀ hm_pos, sub_mul, div_mul_cancel₀ _ hm_pos.ne']
  linarith

/-- Asymptotic Sándor–Yang / Ding–Zhao lower bound `2 ≤ Filter.liminf minAvgAddRepSeq atTop`. -/
theorem two_le_liminf_minAvgAddRepSeq :
    (2 : ℝ) ≤ Filter.liminf minAvgAddRepSeq Filter.atTop := by
  let u : ℕ → ℝ := fun m ↦ 2 - Real.sqrt (2 / (m : ℝ))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 2) := by
    have hdiv : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have hsqrt : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (2 / (m : ℝ))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hdiv
    simpa [u] using tendsto_const_nhds.sub hsqrt
  have hle : u ≤ᶠ[Filter.atTop] minAvgAddRepSeq := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hnz : NeZero m := ⟨by omega⟩
    rw [minAvgAddRepSeq_of_neZero m]
    exact two_sub_le_minAvgAddRep m
  calc
    (2 : ℝ) = Filter.liminf u Filter.atTop := hu_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf minAvgAddRepSeq Filter.atTop :=
      Filter.liminf_le_liminf hle hu_tendsto.isBoundedUnder_ge isCoboundedUnder_ge_minAvgAddRepSeq

end AdditiveBounds

/-! ### 3. Subtractive Bases of `ZMod m` and Minimal Mean Difference Count -/

section SubtractiveBases

/-- The finite family of subsets `A : Finset (ZMod m)` such that every `n : ZMod m` admits at
least one representation `n = x - y` with `x, y ∈ A`. -/
def subBasisFinsets (m : ℕ) [NeZero m] : Finset (Finset (ZMod m)) :=
  Finset.univ.filter fun A ↦ ∀ n : ZMod m, 1 ≤ A.addDiffCount A n

/-- Definitional unfolding of `ZMod.subBasisFinsets`. -/
theorem subBasisFinsets_def (m : ℕ) [NeZero m] :
    subBasisFinsets m = Finset.univ.filter fun A ↦ ∀ n : ZMod m, 1 ≤ A.addDiffCount A n :=
  rfl

/-- Membership characterization of `ZMod.subBasisFinsets`. -/
@[simp, grind =]
theorem mem_subBasisFinsets {m : ℕ} [NeZero m] {A : Finset (ZMod m)} :
    A ∈ subBasisFinsets m ↔ ∀ n : ZMod m, 1 ≤ A.addDiffCount A n := by
  simp [subBasisFinsets_def]

/-- The whole group `Finset.univ : Finset (ZMod m)` belongs to `ZMod.subBasisFinsets m`. -/
theorem univ_mem_subBasisFinsets (m : ℕ) [NeZero m] :
    (Finset.univ : Finset (ZMod m)) ∈ subBasisFinsets m := by
  rw [mem_subBasisFinsets]
  intro n
  exact Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem (Finset.mem_univ n)
    (Finset.mem_univ (0 : ZMod m)) (by simp))

/-- The family `ZMod.subBasisFinsets m` is nonempty for every `m ≥ 1`. -/
theorem subBasisFinsets_nonempty (m : ℕ) [NeZero m] :
    (subBasisFinsets m).Nonempty :=
  ⟨Finset.univ, univ_mem_subBasisFinsets m⟩

/-- Summing `A.addDiffCount A n` over all `n : ZMod m` equals `(#A) ^ 2`. -/
theorem sum_addDiffCount_self_eq_card_sq (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    ∑ n : ZMod m, A.addDiffCount A n = (#A) ^ 2 := by
  simpa [sq] using Finset.sum_addDiffCount A A

/-- The mean difference representation count `m⁻¹ * ∑ n, A.addDiffCount A n` of `A ⊆ ZMod m`. -/
noncomputable def avgDiffRep (m : ℕ) [NeZero m] (A : Finset (ZMod m)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ n : ZMod m, (A.addDiffCount A n : ℝ)

/-- Definitional unfolding of `ZMod.avgDiffRep`. -/
theorem avgDiffRep_def (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    avgDiffRep m A = (m : ℝ)⁻¹ * ∑ n : ZMod m, (A.addDiffCount A n : ℝ) :=
  rfl

/-- Evaluation of `ZMod.avgDiffRep m A` as `(#A : ℝ) ^ 2 / (m : ℝ)`. -/
theorem avgDiffRep_eq_card_sq_div (m : ℕ) [NeZero m] (A : Finset (ZMod m)) :
    avgDiffRep m A = (#A : ℝ) ^ 2 / (m : ℝ) := by
  rw [avgDiffRep_def, ← Nat.cast_sum, sum_addDiffCount_self_eq_card_sq, Nat.cast_pow,
    div_eq_inv_mul]

/-- Every subtractive basis `A ∈ ZMod.subBasisFinsets m` has average difference count at least
`1`. -/
theorem one_le_avgDiffRep_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ subBasisFinsets m) : 1 ≤ avgDiffRep m A := by
  rw [mem_subBasisFinsets] at hA
  rw [avgDiffRep_def]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum : (m : ℝ) ≤ ∑ n : ZMod m, (A.addDiffCount A n : ℝ) := by
    calc
      (m : ℝ) = ∑ _n : ZMod m, (1 : ℝ) := by simp [ZMod.card]
      _ ≤ ∑ n : ZMod m, (A.addDiffCount A n : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ by exact_mod_cast hA n
  calc
    (1 : ℝ) = (m : ℝ)⁻¹ * m := (inv_mul_cancel₀ hm.ne').symm
    _ ≤ (m : ℝ)⁻¹ * ∑ n : ZMod m, (A.addDiffCount A n : ℝ) := by gcongr

/-- The minimal mean difference representation count $g_m$ over all subtractive bases in
`ZMod.subBasisFinsets m`. -/
noncomputable def minAvgDiffRep (m : ℕ) [NeZero m] : ℝ :=
  ((subBasisFinsets m).image (avgDiffRep m)).min'
    (Finset.image_nonempty.mpr (subBasisFinsets_nonempty m))

/-- Definitional unfolding of `ZMod.minAvgDiffRep`. -/
theorem minAvgDiffRep_def (m : ℕ) [NeZero m] :
    minAvgDiffRep m = ((subBasisFinsets m).image (avgDiffRep m)).min'
      (Finset.image_nonempty.mpr (subBasisFinsets_nonempty m)) :=
  rfl

/-- Any subtractive basis `A ∈ ZMod.subBasisFinsets m` upper-bounds `ZMod.minAvgDiffRep m`. -/
theorem minAvgDiffRep_le_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ subBasisFinsets m) : minAvgDiffRep m ≤ avgDiffRep m A := by
  rw [minAvgDiffRep_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hA)

/-- There exists a subtractive basis `A ∈ ZMod.subBasisFinsets m` attaining
`ZMod.minAvgDiffRep m`. -/
theorem exists_mem_subBasisFinsets_minAvgDiffRep (m : ℕ) [NeZero m] :
    ∃ A ∈ subBasisFinsets m, avgDiffRep m A = minAvgDiffRep m := by
  have hmem : minAvgDiffRep m ∈ (subBasisFinsets m).image (avgDiffRep m) := by
    rw [minAvgDiffRep_def]
    exact Finset.min'_mem _ _
  exact Finset.mem_image.mp hmem

/-- Lower bound `1 ≤ ZMod.minAvgDiffRep m` for all `m ≥ 1`. -/
theorem one_le_minAvgDiffRep (m : ℕ) [NeZero m] : 1 ≤ minAvgDiffRep m := by
  obtain ⟨A, hA, hEq⟩ := exists_mem_subBasisFinsets_minAvgDiffRep m
  rw [← hEq]
  exact one_le_avgDiffRep_of_mem hA

/-- Any subtractive basis `A ∈ ZMod.subBasisFinsets m` gives
`ZMod.minAvgDiffRep m ≤ (#A : ℝ) ^ 2 / m`. -/
theorem minAvgDiffRep_le_card_sq_div_of_mem {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ subBasisFinsets m) : minAvgDiffRep m ≤ (#A : ℝ) ^ 2 / (m : ℝ) := by
  rw [← avgDiffRep_eq_card_sq_div]
  exact minAvgDiffRep_le_of_mem hA

/-- Totalized sequence `ℕ → ℝ` extending `ZMod.minAvgDiffRep m` with value `0` at `0`. -/
noncomputable def minAvgDiffRepSeq : ℕ → ℝ
  | 0 => 0
  | m + 1 => minAvgDiffRep (m + 1)

@[simp]
theorem minAvgDiffRepSeq_zero : minAvgDiffRepSeq 0 = 0 :=
  rfl

@[simp]
theorem minAvgDiffRepSeq_succ (m : ℕ) : minAvgDiffRepSeq (m + 1) = minAvgDiffRep (m + 1) :=
  rfl

/-- On nonzero `m`, `ZMod.minAvgDiffRepSeq m` agrees with `ZMod.minAvgDiffRep m`. -/
theorem minAvgDiffRepSeq_of_neZero (m : ℕ) [NeZero m] :
    minAvgDiffRepSeq m = minAvgDiffRep m := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne m) with ⟨k, rfl⟩
  rfl

/-- Lower bound `1 ≤ ZMod.minAvgDiffRepSeq m` whenever `1 ≤ m`. -/
theorem one_le_minAvgDiffRepSeq {m : ℕ} (hm : 1 ≤ m) : 1 ≤ minAvgDiffRepSeq m := by
  have hnz : NeZero m := ⟨by omega⟩
  rw [minAvgDiffRepSeq_of_neZero m]
  exact one_le_minAvgDiffRep m

end SubtractiveBases

/-! ### 4. Uniform Subtractive Grid Bound and Boundedness Guards -/

section SubtractiveBounds

/-- Euclidean grid construction `{0, ..., s - 1} ∪ {j * s | 1 ≤ j ≤ s}` of a subtractive basis of
`ZMod m` of size at most `2 * (Nat.sqrt (m - 1) + 1)`. -/
theorem exists_subBasis_card_le_two_mul_sqrt (m : ℕ) [NeZero m] :
    ∃ A ∈ subBasisFinsets m, #A ≤ 2 * (Nat.sqrt (m - 1) + 1) := by
  let s : ℕ := Nat.sqrt (m - 1) + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hm_le : m ≤ s * s := by
    have hlt : m - 1 < s * s := Nat.lt_succ_sqrt (m - 1)
    have hm_pos : 1 ≤ m := NeZero.pos m
    omega
  let S : Finset ℕ := Finset.range s ∪ (Finset.Icc 1 s).image (· * s)
  let A : Finset (ZMod m) := S.image ((↑) : ℕ → ZMod m)
  have hS_card : #S ≤ 2 * s := by
    calc
      #S ≤ #(Finset.range s) + #((Finset.Icc 1 s).image (· * s)) := Finset.card_union_le _ _
      _ ≤ s + s := by
        rw [Finset.card_range]
        have hIcc : #(Finset.Icc 1 s) = s := by simp [Nat.card_Icc]
        exact Nat.add_le_add_left (Finset.card_image_le.trans_eq hIcc) s
      _ = 2 * s := (two_mul s).symm
  have hA_card : #A ≤ 2 * s := Finset.card_image_le.trans hS_card
  refine ⟨A, mem_subBasisFinsets.mpr fun n ↦ ?_, hA_card⟩
  have hn_lt : n.val < s * s := (ZMod.val_lt n).trans_le hm_le
  let q : ℕ := n.val / s
  let r : ℕ := n.val % s
  have hq_lt : q < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr_lt : r < s := Nat.mod_lt n.val hs_pos
  have hx_mem : (((q + 1) * s : ℕ) : ZMod m) ∈ A := by
    refine Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_))
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos q, hq_lt⟩
  have hy_mem : ((s - r : ℕ) : ZMod m) ∈ A := by
    refine Finset.mem_image_of_mem _ ?_
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, ?_, ?_⟩)
      · exact Finset.mem_Icc.mpr ⟨le_rfl, hs_pos⟩
      · simp [hr0]
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem hx_mem hy_mem ?_)
  have hsub_nat : (q + 1) * s - (s - r) = n.val := by
    have hdecomp : q * s + r = n.val := by
      rw [mul_comm]
      exact Nat.div_add_mod n.val s
    have hrs : r ≤ s := hr_lt.le
    rw [add_mul, one_mul]
    omega
  have hle_nat : s - r ≤ (q + 1) * s := by
    have h1 : s ≤ (q + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos q)
    omega
  rw [← sub_eq_add_neg, ← Nat.cast_sub hle_nat, hsub_nat, ZMod.natCast_zmod_val]

/-- Uniform upper bound `ZMod.minAvgDiffRep m ≤ 16` for all `m ≥ 1`. -/
theorem minAvgDiffRep_le_sixteen (m : ℕ) [NeZero m] : minAvgDiffRep m ≤ 16 := by
  obtain ⟨A, hA, hcard⟩ := exists_subBasis_card_le_two_mul_sqrt m
  exact (minAvgDiffRep_le_card_sq_div_of_mem hA).trans
    (div_sq_le_sixteen_of_le_two_mul_sqrt (NeZero.pos m) hcard)

/-- `ZMod.minAvgDiffRepSeq` is eventually bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_minAvgDiffRepSeq :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop minAvgDiffRepSeq := by
  refine Filter.isBoundedUnder_of ⟨16, fun m ↦ ?_⟩
  rcases m with _ | m
  · simp
  · exact minAvgDiffRep_le_sixteen (m + 1)

/-- `ZMod.minAvgDiffRepSeq` is eventually bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_minAvgDiffRepSeq :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop minAvgDiffRepSeq :=
  Filter.isBoundedUnder_of_eventually_ge (Filter.eventually_atTop.mpr ⟨1, fun _ hm ↦
    one_le_minAvgDiffRepSeq hm⟩)

/-- `ZMod.minAvgDiffRepSeq` is cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_le_minAvgDiffRepSeq :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop minAvgDiffRepSeq :=
  isBoundedUnder_ge_minAvgDiffRepSeq.isCoboundedUnder_le

/-- `ZMod.minAvgDiffRepSeq` is cobounded below along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_minAvgDiffRepSeq :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop minAvgDiffRepSeq :=
  isBoundedUnder_le_minAvgDiffRepSeq.isCoboundedUnder_ge

end SubtractiveBounds

/-! ### 5. Section 1 Open Conjectures on $\ell_m$ and $g_m$ -/

section Conjectures

/-- Conjecture of Ding and Zhao asserting that `3 ≤ Filter.liminf ZMod.minAvgAddRepSeq Filter.atTop`
($\liminf_{m \to \infty} \ell_m \ge 3$). -/
def DingZhaoLiminfConjecture : Prop :=
  (3 : ℝ) ≤ Filter.liminf minAvgAddRepSeq Filter.atTop

/-- Definitional unfolding of `ZMod.DingZhaoLiminfConjecture`. -/
theorem dingZhaoLiminfConjecture_def :
    DingZhaoLiminfConjecture = ((3 : ℝ) ≤ Filter.liminf minAvgAddRepSeq Filter.atTop) :=
  rfl

/-- Logical characterization of `ZMod.DingZhaoLiminfConjecture`. -/
theorem dingZhaoLiminfConjecture_iff :
    DingZhaoLiminfConjecture ↔ (3 : ℝ) ≤ Filter.liminf minAvgAddRepSeq Filter.atTop :=
  Iff.rfl

/-- Conjecture asserting that `ZMod.minAvgDiffRepSeq` converges to `1` along `Filter.atTop`
($\lim_{m \to \infty} g_m = 1$). -/
def AvgDiffRepLimitConjecture : Prop :=
  Filter.Tendsto minAvgDiffRepSeq Filter.atTop (nhds 1)

/-- Definitional unfolding of `ZMod.AvgDiffRepLimitConjecture`. -/
theorem avgDiffRepLimitConjecture_def :
    AvgDiffRepLimitConjecture = Filter.Tendsto minAvgDiffRepSeq Filter.atTop (nhds 1) :=
  rfl

/-- Logical characterization of `ZMod.AvgDiffRepLimitConjecture`. -/
theorem avgDiffRepLimitConjecture_iff :
    AvgDiffRepLimitConjecture ↔ Filter.Tendsto minAvgDiffRepSeq Filter.atTop (nhds 1) :=
  Iff.rfl

end Conjectures

end Papers.arxiv_2407_02344
