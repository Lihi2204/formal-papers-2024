module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.TransversalCSS
public import Papers.arxiv_2404_07828.CNOTComplete

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Examples 4.3–4.4 and Appendix B: Concrete Codes and `ZMod 8` Transversal Algorithms

This module completes Section 4 and Appendix B of Kissinger and van de Wetering
(`arXiv:2404.07828`) unconditionally under standard Lean axioms:

* **Appendix B (`app:algos`)**:
  * `WeightLeThreeIndex`, `weightLeThreeMatrix` (`K` of `O(k³)` weight-`≤ 3` rows,
    `card_weightLeThreeIndex`), `selectorMatrix`, and `repeatRows`.
  * `exists_weightLeThree_phaseGadgetUnitary`: every `D₃` phase-gadget unitary `D_H` is realized
    as `D_{Q K}` for a weight-`1`-row selector matrix `Q`.
  * `hatMatrix`: the `ZMod 8` check matrix `N̂` indexed by column subsets `S` of size `1, 2, 3`,
    with exact kernel characterisation `isTriorthogonal_repeatRows_iff_hatMatrix_mulVec_eq_zero`
    and end-to-end CSS transversal-kernel theorem `transversal_iff_hatMatrix_kernel`.
* **Example 4.3**: the `[[15, 1, 3]]` quantum Reed–Muller code (`qrm15CSSCode`,
  `qrm15_commutes`, `qrm15_logicalDim`, `qrm15_xDist`, `qrm15_zDist`, `qrm15_dist`) and its
  transversal `T†` implementation (`qrm15_transversal_T_dag`, `qrm15_transversal_zx`).
* **Example 4.4**: the `[[8, 3, 2]]` colour code (`cc8CSSCode`, `cc8_commutes`,
  `cc8_logicalDim`, `cc8_xDist`, `cc8_zDist`, `cc8_dist`), both:
  * the exact displayed unsigned matrix `B_3` with `P = I_8` (`cc8_displayed_transversal`),
    together with the explicit discrepancy proof `cc8_displayed_ne_ccz` and Clifford equivalence
    `cc8_displayed_eq_neg_conj_ccz` showing `D_{B_3}† = -X^{⊗ 3} CCZ X^{⊗ 3} ≠ CCZ`; and
  * the signed transversal `T`/`T†` repair (`cc8P_signed`, `cc8H_ccz`,
    `cc8_signed_transversal_ccz`, `cc8_signed_transversal_zx`) implementing literal `cczGate`.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real QuantumCoding

/-! ### 1. Appendix B (`app:algos`): Weight-`≤ 3` Spanning and the `ZMod 8` Matrix `N̂` -/

/-- Nonempty subsets of `Fin n` of cardinality at most `3`, indexing both the rows of `K`
and the rows of `N̂` (`main.tex`, Appendix B). -/
abbrev WeightLeThreeIndex (n : ℕ) :=
  {S : Finset (Fin n) // 1 ≤ S.card ∧ S.card ≤ 3}

/-- Exact cardinality `C(n, 1) + C(n, 2) + C(n, 3) = O(n³)` of `WeightLeThreeIndex n`. -/
theorem card_weightLeThreeIndex (n : ℕ) :
    Fintype.card (WeightLeThreeIndex n) = n.choose 1 + n.choose 2 + n.choose 3 := by
  rw [Fintype.card_subtype]
  let U : Finset (Fin n) := Finset.univ
  have hU : (Finset.univ.filter fun S : Finset (Fin n) ↦ 1 ≤ S.card ∧ S.card ≤ 3) =
      U.powersetCard 1 ∪ (U.powersetCard 2 ∪ U.powersetCard 3) := by
    ext S
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    omega
  have hd1 : Disjoint (U.powersetCard 1) (U.powersetCard 2 ∪ U.powersetCard 3) := by
    rw [Finset.disjoint_left]
    intro S h1 h23
    rw [Finset.mem_powersetCard] at h1
    rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at h23
    rcases h23 with h2 | h3 <;> omega
  have hd2 : Disjoint (U.powersetCard 2) (U.powersetCard 3) := by
    rw [Finset.disjoint_left]
    intro S h2 h3
    rw [Finset.mem_powersetCard] at h2 h3
    omega
  rw [hU, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- The `O(k³) × k` binary matrix `K` whose rows are all nonempty bitstrings of Hamming weight
at most `3` (`main.tex`, Appendix B). -/
noncomputable def weightLeThreeMatrix (k : ℕ) :
    Matrix (Fin (Fintype.card (WeightLeThreeIndex k))) (Fin k) (ZMod 2) :=
  Matrix.of fun r j ↦
    if j ∈ ((Fintype.equivFin (WeightLeThreeIndex k)).symm r).1 then 1 else 0

/-- Total number of rows when each row `i` is repeated `(mult i).val` times (`0..7`). -/
@[expose] def repeatRowsSize {m : ℕ} (mult : Fin m → ZMod 8) : ℕ :=
  Fintype.card (Σ i : Fin m, Fin (mult i).val)

/-- Weight-`1`-row selector matrix `Q` / `P` selecting `(mult i).val` copies of basis vector
`e_i` for each `i : Fin m`. -/
noncomputable def selectorMatrix {m : ℕ} (mult : Fin m → ZMod 8) :
    Matrix (Fin (repeatRowsSize mult)) (Fin m) (ZMod 2) :=
  Matrix.of fun r j ↦
    if j = ((Fintype.equivFin (Σ i : Fin m, Fin (mult i).val)).symm r).1 then 1 else 0

/-- Repeating each row `i` of `N` with multiplicity `(mult i).val ∈ {0, ..., 7}` (`Q * N`). -/
noncomputable def repeatRows {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) (ZMod 2)) (mult : Fin m → ZMod 8) :
    Matrix (Fin (repeatRowsSize mult)) (Fin n) (ZMod 2) :=
  selectorMatrix mult * N

/-- Every row of `selectorMatrix mult` has Hamming weight `1` (`IsSingleQubitTransversalP`). -/
theorem isSingleQubitTransversalP_selectorMatrix {m : ℕ} (mult : Fin m → ZMod 8) :
    IsSingleQubitTransversalP (selectorMatrix mult) := by
  rw [isSingleQubitTransversalP_iff]
  intro r
  let i₀ := ((Fintype.equivFin (Σ i : Fin m, Fin (mult i).val)).symm r).1
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ selectorMatrix mult r j ≠ 0) = {i₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    simp only [selectorMatrix, Matrix.of_apply, i₀]
    by_cases h : j = ((Fintype.equivFin (Σ i : Fin m, Fin (mult i).val)).symm r).1 <;> simp [h]
  change (Finset.univ.filter fun j : Fin m ↦ selectorMatrix mult r j ≠ 0).card = 1
  rw [hfilt, Finset.card_singleton]

/-- Row lookup formula for `repeatRows N mult`. -/
theorem repeatRows_row {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) (ZMod 2)) (mult : Fin m → ZMod 8)
    (r : Fin (repeatRowsSize mult)) :
    repeatRows N mult r =
      N ((Fintype.equivFin (Σ i : Fin m, Fin (mult i).val)).symm r).1 := by
  ext j
  let i₀ := ((Fintype.equivFin (Σ i : Fin m, Fin (mult i).val)).symm r).1
  rw [repeatRows, Matrix.mul_apply, Finset.sum_eq_single i₀]
  · simp [selectorMatrix, i₀]
  · intro i _ hi; simp [selectorMatrix, i₀, hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Master summation identity for `repeatRows`: summing any function `f` over the rows of
`repeatRows N mult` weights each original row `N i` by `(mult i).val`. -/
theorem sum_repeatRows_fun {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (N : Matrix (Fin m) (Fin n) (ZMod 2)) (mult : Fin m → ZMod 8)
    (f : (Fin n → ZMod 2) → M) :
    ∑ r : Fin (repeatRowsSize mult), f (repeatRows N mult r) =
      ∑ i : Fin m, (mult i).val • f (N i) := by
  let e := Fintype.equivFin (Σ i : Fin m, Fin (mult i).val)
  have hrew : ∀ r : Fin (repeatRowsSize mult), f (repeatRows N mult r) = f (N (e.symm r).1) :=
    fun r ↦ congrArg f (repeatRows_row N mult r)
  simp_rw [hrew]
  change ∑ r : Fin (Fintype.card (Σ i : Fin m, Fin (mult i).val)), f (N (e.symm r).1) = _
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ _ : Fin (mult i).val, f (N i) = (mult i).val • f (N i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

theorem phasePolyWeight_repeatRows {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) (ZMod 2)) (mult : Fin m → ZMod 8) (x : Fin n → ZMod 2) :
    phasePolyWeight (repeatRows N mult) x = ∑ i : Fin m, (mult i).val * (N i ⬝ᵥ x).val := by
  rw [phasePolyWeight_eq_sum]
  simpa only [smul_eq_mul] using
    sum_repeatRows_fun N mult (fun row : Fin n → ZMod 2 ↦ (row ⬝ᵥ x).val)

/-- The `ZMod 8` matrix `N̂` of Appendix B (`main.tex:652-658`): rows indexed by column subsets `S`
of size `1, 2, 3`, columns indexed by rows `i` of `N`, with entry `2^(|S| - 1)` when every column
`j ∈ S` has `N i j = 1`, and `0` otherwise. -/
def hatMatrix {m n : ℕ} (N : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix (WeightLeThreeIndex n) (Fin m) (ZMod 8) :=
  Matrix.of fun S i ↦
    if ∀ j ∈ S.1, N i j = 1 then (2 : ZMod 8) ^ (S.1.card - 1) else 0

private theorem zmod2_eq_one_iff_val (x : ZMod 2) :
    ((if x = 1 then (1 : ZMod 8) else 0)) = (x.val : ZMod 8) := by
  fin_cases x <;> decide

private theorem zmod2_mul_eq_one_iff (x y : ZMod 2) :
    ((if x = 1 ∧ y = 1 then (2 : ZMod 8) else 0)) = 2 * ((x * y).val : ZMod 8) := by
  fin_cases x <;> fin_cases y <;> decide

private theorem zmod2_mul3_eq_one_iff (x y z : ZMod 2) :
    ((if x = 1 ∧ y = 1 ∧ z = 1 then (4 : ZMod 8) else 0)) = 4 * ((x * y * z).val : ZMod 8) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Explicit coordinate decomposition of `hatMatrix N *ᵥ mult = 0` into single-column,
pair-column, and triple-column `ZMod 8` equations (`main.tex`, Appendix B). -/
theorem hatMatrix_mulVec_eq_zero_iff {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) (ZMod 2)) (mult : Fin m → ZMod 8) :
    hatMatrix N *ᵥ mult = 0 ↔
      (∀ a : Fin n, ∑ i : Fin m, ((N i a).val : ZMod 8) * mult i = 0) ∧
      (∀ a b : Fin n, a < b →
        2 * ∑ i : Fin m, ((N i a * N i b).val : ZMod 8) * mult i = 0) ∧
      (∀ a b c : Fin n, a < b → b < c →
        4 * ∑ i : Fin m, ((N i a * N i b * N i c).val : ZMod 8) * mult i = 0) := by
  have h1 : ∀ a : Fin n,
      (hatMatrix N *ᵥ mult) ⟨{a}, by simp⟩ =
        ∑ i : Fin m, ((N i a).val : ZMod 8) * mult i := by
    intro a
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hatMatrix, Matrix.of_apply, Finset.mem_singleton, forall_eq,
      Finset.card_singleton, Nat.sub_self, pow_zero]
    rw [zmod2_eq_one_iff_val]
  have h2 : ∀ (a b : Fin n) (hab : a < b),
      (hatMatrix N *ᵥ mult) ⟨{a, b}, by
        rw [Finset.card_pair (ne_of_lt hab)]; omega⟩ =
        2 * ∑ i : Fin m, ((N i a * N i b).val : ZMod 8) * mult i := by
    intro a b hab
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hatMatrix, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, Finset.card_pair (ne_of_lt hab), Nat.reduceSub, pow_one]
    rw [zmod2_mul_eq_one_iff, mul_assoc]
  have h3 : ∀ (a b c : Fin n) (hab : a < b) (hbc : b < c),
      (hatMatrix N *ᵥ mult) ⟨{a, b, c}, by
        have hab' : a ≠ b := ne_of_lt hab
        have hbc' : b ≠ c := ne_of_lt hbc
        have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
        rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
          Finset.card_pair hbc']; omega⟩ =
        4 * ∑ i : Fin m, ((N i a * N i b * N i c).val : ZMod 8) * mult i := by
    intro a b c hab hbc
    have hab' : a ≠ b := ne_of_lt hab
    have hbc' : b ≠ c := ne_of_lt hbc
    have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab', hac']), Finset.card_pair hbc']
    have h2sq : (2 : ZMod 8) ^ (3 - 1) = 4 := by decide
    simp only [hatMatrix, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, hcard, h2sq]
    rw [zmod2_mul3_eq_one_iff, mul_assoc]
  constructor
  · intro hzero
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun a b c hab hbc ↦ ?_⟩
    · rw [← h1 a]; exact congrFun hzero _
    · rw [← h2 a b hab]; exact congrFun hzero _
    · rw [← h3 a b c hab hbc]; exact congrFun hzero _
  · rintro ⟨hc1, hc2, hc3⟩
    ext S
    rcases S with ⟨T, hlo, hhi⟩
    change (hatMatrix N *ᵥ mult) ⟨T, ⟨hlo, hhi⟩⟩ = 0
    have hcases : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
    rcases hcases with hcard1 | hcard2 | hcard3
    · rcases Finset.card_eq_one.mp hcard1 with ⟨a, rfl⟩
      rw [h1 a]; exact hc1 a
    · rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, rfl⟩
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [h2 x y hlt]; exact hc2 x y hlt
      · have hcomm : ({x, y} : Finset (Fin n)) = {y, x} := Finset.pair_comm x y
        have heq : (⟨{x, y}, ⟨hlo, hhi⟩⟩ : WeightLeThreeIndex n) =
            ⟨{y, x}, by rw [Finset.card_pair (ne_of_lt hgt)]; omega⟩ := Subtype.ext hcomm
        rw [heq, h2 y x hgt]; exact hc2 y x hgt
    · rcases Finset.card_eq_three.mp hcard3 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      have hsort : ∃ a b c : Fin n, a < b ∧ b < c ∧ ({x, y, z} : Finset (Fin n)) = {a, b, c} := by
        rcases lt_or_gt_of_ne hxy with h1' | h1' <;>
          rcases lt_or_gt_of_ne hyz with h2' | h2' <;>
          rcases lt_or_gt_of_ne hxz with h3' | h3'
        · exact ⟨x, y, z, h1', h2', rfl⟩
        · omega
        · exact ⟨x, z, y, h3', h2', by ext w; simp; tauto⟩
        · exact ⟨z, x, y, h3', h1', by ext w; simp; tauto⟩
        · exact ⟨y, x, z, h1', h3', by ext w; simp; tauto⟩
        · exact ⟨y, z, x, h2', h3', by ext w; simp; tauto⟩
        · omega
        · exact ⟨z, y, x, h2', h1', by ext w; simp; tauto⟩
      rcases hsort with ⟨a, b, c, hab, hbc, hT⟩
      have heq : (⟨{x, y, z}, ⟨hlo, hhi⟩⟩ : WeightLeThreeIndex n) =
          ⟨{a, b, c}, by
            have hab' : a ≠ b := ne_of_lt hab
            have hbc' : b ≠ c := ne_of_lt hbc
            have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
            rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
              Finset.card_pair hbc']; omega⟩ := Subtype.ext hT
      rw [heq, h3 a b c hab hbc]; exact hc3 a b c hab hbc

private theorem zmod8_mul2_eq_zero_iff (k : ℕ) : (2 : ZMod 8) * (k : ZMod 8) = 0 ↔ 4 ∣ k := by
  have hk : (k : ZMod 8) = ((k % 8 : ℕ) : ZMod 8) := by
    conv_lhs => rw [← Nat.div_add_mod k 8]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    simp [h8]
  have hdvd : 4 ∣ k ↔ 4 ∣ (k % 8) := by omega
  rw [hk, hdvd]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by omega)
  generalize k % 8 = r at hlt
  interval_cases r <;> decide

private theorem zmod8_mul4_eq_zero_iff (k : ℕ) : (4 : ZMod 8) * (k : ZMod 8) = 0 ↔ 2 ∣ k := by
  have hk : (k : ZMod 8) = ((k % 8 : ℕ) : ZMod 8) := by
    conv_lhs => rw [← Nat.div_add_mod k 8]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    simp [h8]
  have hdvd : 2 ∣ k ↔ 2 ∣ (k % 8) := by omega
  rw [hk, hdvd]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by omega)
  generalize k % 8 = r at hlt
  interval_cases r <;> decide

/-- **Appendix B Exact Kernel Theorem (`main.tex:660-662`)**: repeating the rows of `N` with
multiplicity vector `mult ∈ (ZMod 8)^m` produces a triorthogonal matrix if and only if
`mult ∈ ker(hatMatrix N)` (`hatMatrix N *ᵥ mult = 0`). -/
theorem isTriorthogonal_repeatRows_iff_hatMatrix_mulVec_eq_zero {m n : ℕ}
    (N : Matrix (Fin m) (Fin n) (ZMod 2)) (mult : Fin m → ZMod 8) :
    IsTriorthogonal (repeatRows N mult) ↔ hatMatrix N *ᵥ mult = 0 := by
  rw [isTriorthogonal_iff, hatMatrix_mulVec_eq_zero_iff]
  have hcast_sum : ∀ f : (Fin n → ZMod 2) → ℕ,
      ((∑ r : Fin (repeatRowsSize mult), f (repeatRows N mult r) : ℕ) : ZMod 8) =
        ∑ i : Fin m, (f (N i) : ZMod 8) * mult i := by
    intro f
    rw [sum_repeatRows_fun N mult f]
    simp only [smul_eq_mul, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun a ↦ ?_
    rw [← ZMod.natCast_eq_zero_iff, hcast_sum (fun row ↦ (row a).val)]
  · refine forall_congr' fun a ↦ forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
    rw [← zmod8_mul2_eq_zero_iff, hcast_sum (fun row ↦ (row a * row b).val)]
  · refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    rw [← zmod8_mul4_eq_zero_iff, hcast_sum (fun row ↦ (row a * row b * row c).val)]

/-- Block-matrix equivalence connecting `transversalBlock (repeatRows K multQ)` and
`(selectorMatrix multP)` to `repeatRows (vstack (hstack K 0) (hstack L S))` (`main.tex:645-651`). -/
theorem isTriorthogonal_transversalBlock_repeatRows_iff {n k r m₁ : ℕ}
    (K : Matrix (Fin m₁) (Fin k) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (multQ : Fin m₁ → ZMod 8) (multP : Fin n → ZMod 8) :
    IsTriorthogonal
        (ZXDiagram.transversalBlock (repeatRows K multQ) (selectorMatrix multP) L S) ↔
      hatMatrix (vstack (hstack K (0 : Matrix (Fin m₁) (Fin r) (ZMod 2))) (hstack L S)) *ᵥ
          Fin.append multQ multP = 0 := by
  let N := vstack (hstack K (0 : Matrix (Fin m₁) (Fin r) (ZMod 2))) (hstack L S)
  let M := ZXDiagram.transversalBlock (repeatRows K multQ) (selectorMatrix multP) L S
  rw [← isTriorthogonal_repeatRows_iff_hatMatrix_mulVec_eq_zero N (Fin.append multQ multP)]
  have hsum : ∀ f : (Fin (k + r) → ZMod 2) → ℕ,
      (∑ i, f (M i)) = ∑ i, f (repeatRows N (Fin.append multQ multP) i) := by
    intro f
    rw [sum_repeatRows_fun N (Fin.append multQ multP) f, Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · have htop : ∀ i, M (Fin.castAdd (repeatRowsSize multP) i) =
          repeatRows (hstack K (0 : Matrix (Fin m₁) (Fin r) (ZMod 2))) multQ i := by
        intro i; ext j
        rw [repeatRows_row]
        refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j
        · simp only [M, ZXDiagram.transversalBlock_castAdd, hstack_castAdd]
          exact congrFun (repeatRows_row K multQ i) c
        · simp [M]
      simp_rw [htop]
      rw [sum_repeatRows_fun _ multQ f]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hN : N (Fin.castAdd n i) = hstack K (0 : Matrix (Fin m₁) (Fin r) (ZMod 2)) i := by
        ext j; simp [N, vstack_castAdd]
      simp [hN]
    · have hbot : ∀ i, M (Fin.natAdd (repeatRowsSize multQ) i) =
          repeatRows (hstack L S) multP i := by
        intro i; ext j
        simp only [M, ZXDiagram.transversalBlock_natAdd, repeatRows]
        refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j
        · simp [hstack_castAdd, Matrix.mul_apply]
        · simp [hstack_natAdd, Matrix.mul_apply]
      simp_rw [hbot]
      rw [sum_repeatRows_fun _ multP f]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hN : N (Fin.natAdd m₁ i) = hstack L S i := by
        ext j; simp [N, vstack_natAdd]
      simp [hN]
  rw [isTriorthogonal_iff, isTriorthogonal_iff]
  refine and_congr (forall_congr' fun a ↦ by rw [hsum (fun row ↦ (row a).val)])
    (and_congr (forall_congr' fun a ↦ forall_congr' fun b ↦ imp_congr_right fun _ ↦ by
      rw [hsum (fun row ↦ (row a * row b).val)])
    (forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by
        rw [hsum (fun row ↦ (row a * row b * row c).val)]))

private theorem zmod8_two_mul_prod (u v : ZMod 2) :
    (2 : ZMod 8) * ((u * v).val : ZMod 8) =
      (u.val : ZMod 8) + (v.val : ZMod 8) + 7 * ((u + v).val : ZMod 8) := by
  fin_cases u <;> fin_cases v <;> decide

private theorem zmod8_four_mul_prod3 (u v w : ZMod 2) :
    (4 : ZMod 8) * ((u * v * w).val : ZMod 8) =
      (u.val : ZMod 8) + (v.val : ZMod 8) + (w.val : ZMod 8) +
      7 * ((u + v).val : ZMod 8) + 7 * ((u + w).val : ZMod 8) +
      7 * ((v + w).val : ZMod 8) + ((u + v + w).val : ZMod 8) := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- **Appendix B Weight-`≤ 3` Spanning Theorem (`main.tex:637-643`)**:
every diagonal `D₃` phase-gadget unitary `D_H` on `k` qubits equals `D_{Q K}` for a multiplicity
vector `multQ` (inducing the weight-`1`-row selector matrix `Q = selectorMatrix multQ`) and the
universal `O(k³) × k` matrix `K = weightLeThreeMatrix k`. -/
theorem exists_weightLeThree_phaseGadgetUnitary {h k : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) :
    ∃ multQ : Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8,
      phaseGadgetUnitary H =
        phaseGadgetUnitary (selectorMatrix multQ * weightLeThreeMatrix k) := by
  let e := Fintype.equivFin (WeightLeThreeIndex k)
  let idx1 (a : Fin k) : Fin (Fintype.card (WeightLeThreeIndex k)) := e ⟨{a}, by simp⟩
  let idx2 (a b : Fin k) (hab : a < b) : Fin (Fintype.card (WeightLeThreeIndex k)) :=
    e ⟨{a, b}, by rw [Finset.card_pair (ne_of_lt hab)]; omega⟩
  let idx3 (a b c : Fin k) (hab : a < b) (hbc : b < c) :
      Fin (Fintype.card (WeightLeThreeIndex k)) :=
    e ⟨{a, b, c}, by
      have hab' : a ≠ b := ne_of_lt hab
      have hbc' : b ≠ c := ne_of_lt hbc
      have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
      rw [Finset.card_insert_of_notMem (by simp [hab', hac']), Finset.card_pair hbc']; omega⟩
  let c1 (a : Fin k) : ZMod 8 := ((∑ l : Fin h, (H l a).val : ℕ) : ZMod 8)
  let c2 (a b : Fin k) : ZMod 8 := ((∑ l : Fin h, (H l a * H l b).val : ℕ) : ZMod 8)
  let c3 (a b c : Fin k) : ZMod 8 := ((∑ l : Fin h, (H l a * H l b * H l c).val : ℕ) : ZMod 8)
  let addW (s : Fin (Fintype.card (WeightLeThreeIndex k))) (w : ZMod 8) :
      Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8 :=
    Pi.single s w
  let pairW (a b : Fin k) (w : ZMod 8) :
      Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8 :=
    if hab : a < b then addW (idx2 a b hab) w else 0
  let tripleW (a b c : Fin k) (w : ZMod 8) :
      Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8 :=
    if h : a < b ∧ b < c then addW (idx3 a b c h.1 h.2) w else 0
  let multQ : Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8 :=
    (∑ a : Fin k, addW (idx1 a) (c1 a)) -
    (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·),
      (c2 a b) • (addW (idx1 a) 1 + addW (idx1 b) 1 + pairW a b 7)) +
    (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·),
      ∑ r ∈ Finset.univ.filter (b < ·),
        (c3 a b r) • (addW (idx1 a) 1 + addW (idx1 b) 1 + addW (idx1 r) 1 +
          pairW a b 7 + pairW a r 7 + pairW b r 7 + tripleW a b r 1))
  refine ⟨multQ, ?_⟩
  rw [phaseGadgetUnitary_eq_diagGate, phaseGadgetUnitary_eq_diagGate, diagGate_eq_iff]
  intro x
  have hgoal : (phasePolyWeight H (vecToZMod2 x) : ZMod 8) =
      (phasePolyWeight (selectorMatrix multQ * weightLeThreeMatrix k) (vecToZMod2 x) : ZMod 8) := by
    let v := vecToZMod2 x
    change (phasePolyWeight H v : ZMod 8) =
      (phasePolyWeight (repeatRows (weightLeThreeMatrix k) multQ) v : ZMod 8)
    rw [phasePolyWeight_repeatRows, Nat.cast_sum]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    let g (s : Fin (Fintype.card (WeightLeThreeIndex k))) : ZMod 8 :=
      ((weightLeThreeMatrix k s ⬝ᵥ v).val : ZMod 8)
    have hdot_S : ∀ S : WeightLeThreeIndex k,
        weightLeThreeMatrix k (e S) ⬝ᵥ v = ∑ j ∈ S.1, v j := by
      intro S
      rw [dotProduct]
      have hterm : ∀ j : Fin k, weightLeThreeMatrix k (e S) j * v j =
          if j ∈ S.1 then v j else 0 := by
        intro j
        simp only [weightLeThreeMatrix, Matrix.of_apply]
        change (if j ∈ (e.symm (e S)).1 then (1 : ZMod 2) else 0) * v j = _
        rw [Equiv.symm_apply_apply]
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    have hg1 : ∀ a : Fin k, g (idx1 a) = (v a).val := fun a ↦ by
      simp only [g, idx1, hdot_S, Finset.sum_singleton]
    have hg2 : ∀ a b : Fin k, (hab : a < b) → g (idx2 a b hab) = (v a + v b).val := by
      intro a b hab
      simp only [g, idx2, hdot_S, Finset.sum_pair (ne_of_lt hab)]
    have hg3 : ∀ a b c : Fin k, (hab : a < b) → (hbc : b < c) →
        g (idx3 a b c hab hbc) = (v a + v b + v c).val := by
      intro a b c hab hbc
      have hab' : a ≠ b := ne_of_lt hab
      have hbc' : b ≠ c := ne_of_lt hbc
      have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
      simp only [g, idx3, hdot_S]
      rw [Finset.sum_insert (by simp [hab', hac']), Finset.sum_pair hbc', add_assoc]
    let evalG (f : Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8) : ZMod 8 := ∑ s, f s * g s
    have hlin : ∀ f₁ f₂, evalG (f₁ + f₂) = evalG f₁ + evalG f₂ := fun f₁ f₂ ↦ by
      simp only [evalG, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsub : ∀ f₁ f₂, evalG (f₁ - f₂) = evalG f₁ - evalG f₂ := fun f₁ f₂ ↦ by
      simp only [evalG, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hsmul : ∀ (c : ZMod 8) f, evalG (c • f) = c * evalG f := fun c f ↦ by
      simp only [evalG, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hsum_fn : ∀ (S : Finset (Fin k))
        (F : Fin k → Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8),
        evalG (∑ t ∈ S, F t) = ∑ t ∈ S, evalG (F t) := by
      intro S F
      simp only [evalG, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have haddW : ∀ s₀ w, evalG (addW s₀ w) = w * g s₀ := by
      intro s₀ w
      simp only [evalG]
      rw [Finset.sum_eq_single s₀]
      · simp [addW]
      · intro s _ hs; simp [addW, hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hpairW : ∀ a b : Fin k, a < b → ∀ w,
        evalG (pairW a b w) = w * ((v a + v b).val : ZMod 8) := by
      intro a b hab w
      have hp : pairW a b w = addW (idx2 a b hab) w := by simp [pairW, hab]
      rw [hp, haddW, hg2 a b hab]
    have htripleW : ∀ a b c : Fin k, a < b → b < c → ∀ w,
        evalG (tripleW a b c w) = w * ((v a + v b + v c).val : ZMod 8) := by
      intro a b c hab hbc w
      have ht : tripleW a b c w = addW (idx3 a b c hab hbc) w := by simp [tripleW, hab, hbc]
      rw [ht, haddW, hg3 a b c hab hbc]
    change (phasePolyWeight H v : ZMod 8) = evalG multQ
    rw [phasePolyWeight_mod_eight H v]
    conv_rhs =>
      simp only [multQ]
      rw [hlin, hsub, hsum_fn, hsum_fn, hsum_fn]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [haddW, hg1]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        conv_rhs => rw [hsum_fn]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hab : a < b := (Finset.mem_filter.mp hb).2
        conv_rhs => rw [hsmul, hlin, hlin, haddW, haddW, hpairW a b hab, hg1, hg1]
        have h2 := zmod8_two_mul_prod (v a) (v b)
        calc (2 : ZMod 8) * (c2 a b * ((v a * v b).val : ZMod 8))
            = c2 a b * (2 * ((v a * v b).val : ZMod 8)) := by ring
          _ = c2 a b * (1 * ((v a).val : ZMod 8) + 1 * ((v b).val : ZMod 8) +
                7 * ((v a + v b).val : ZMod 8)) := by rw [h2]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [hsum_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hab : a < b := (Finset.mem_filter.mp hb).2
      conv_rhs => rw [hsum_fn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hbr : b < r := (Finset.mem_filter.mp hr).2
      have har : a < r := lt_trans hab hbr
      conv_rhs =>
        rw [hsmul, hlin, hlin, hlin, hlin, hlin, hlin, haddW, haddW, haddW,
          hpairW a b hab, hpairW a r har, hpairW b r hbr, htripleW a b r hab hbr,
          hg1, hg1, hg1]
      have h4 := zmod8_four_mul_prod3 (v a) (v b) (v r)
      calc (4 : ZMod 8) * (c3 a b r * ((v a * v b * v r).val : ZMod 8))
          = c3 a b r * (4 * ((v a * v b * v r).val : ZMod 8)) := by ring
        _ = c3 a b r * (1 * ((v a).val : ZMod 8) + 1 * ((v b).val : ZMod 8) +
              1 * ((v r).val : ZMod 8) + 7 * ((v a + v b).val : ZMod 8) +
              7 * ((v a + v r).val : ZMod 8) + 7 * ((v b + v r).val : ZMod 8) +
              1 * ((v a + v b + v r).val : ZMod 8)) := by rw [h4]; ring
  have hExp := (exp_pi_div_four_eq_iff (phasePolyWeight H (vecToZMod2 x) : ℤ)
      (phasePolyWeight (selectorMatrix multQ * weightLeThreeMatrix k) (vecToZMod2 x) : ℤ)).mpr
    (by simpa only [Int.cast_natCast] using hgoal)
  simp only [Complex.ofReal_mul, Int.cast_natCast] at hExp ⊢
  exact hExp

/-- **End-to-End Appendix B Transversal-Kernel Characterisation (`main.tex:628-664`)**:
for any full-column-rank CSS code `(L, S)` with `N = [[K, 0], [L, S]]`:
1. `(multQ, multP) ∈ ker(hatMatrix N)` iff the single-qubit transversal gate
   `D_{selectorMatrix multP}` implements `D_{selectorMatrix multQ * K}†` on `cssEncoderMap L S`;
2. every single-qubit transversal `D₃` gate `(H, P)` of `(L, S)` is unitarily equivalent (equal as
   diagonal unitaries `D_H` and `D_P`) to one coming from `ker(hatMatrix N)`. -/
theorem transversal_eq_iff_hatMatrix_kernel {n k r : ℕ}
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (hInj : Function.Injective (hstack L S).mulVec)
    (multQ : Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8) (multP : Fin n → ZMod 8) :
    ((phaseGadgetUnitary (selectorMatrix multP) : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * cssEncoderMap L S =
      cssEncoderMap L S *
        (((phaseGadgetUnitary (selectorMatrix multQ * weightLeThreeMatrix k))⁻¹ :
            unitaryGroup (Fin k → Bool) ℂ) :
          Matrix (Fin k → Bool) (Fin k → Bool) ℂ) ↔
      hatMatrix (vstack (hstack (weightLeThreeMatrix k)
          (0 : Matrix (Fin (Fintype.card (WeightLeThreeIndex k))) (Fin r) (ZMod 2)))
          (hstack L S)) *ᵥ Fin.append multQ multP = 0 := by
  rw [char_transversal_fixed _ _ L S hInj]
  exact isTriorthogonal_transversalBlock_repeatRows_iff
    (weightLeThreeMatrix k) L S multQ multP

/-- Completeness of `ker(hatMatrix N)`: every single-qubit transversal implementation
`D_P * E = E * D_H†` is represented by a kernel vector `(multQ, multP) ∈ ker(hatMatrix N)` with
`D_P = D_{selectorMatrix multP}` and `D_H = D_{selectorMatrix multQ * K}`. -/
theorem exists_hatMatrix_kernel_of_transversal {n k r h p : ℕ}
    (H : Matrix (Fin h) (Fin k) (ZMod 2)) (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (L : Matrix (Fin n) (Fin k) (ZMod 2)) (S : Matrix (Fin n) (Fin r) (ZMod 2))
    (hInj : Function.Injective (hstack L S).mulVec) (hP : IsSingleQubitTransversalP P)
    (hEq : ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * cssEncoderMap L S =
      cssEncoderMap L S *
        (((phaseGadgetUnitary H)⁻¹ : unitaryGroup (Fin k → Bool) ℂ) :
          Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) :
    ∃ (multQ : Fin (Fintype.card (WeightLeThreeIndex k)) → ZMod 8) (multP : Fin n → ZMod 8),
      phaseGadgetUnitary H = phaseGadgetUnitary (selectorMatrix multQ * weightLeThreeMatrix k) ∧
      phaseGadgetUnitary P = phaseGadgetUnitary (selectorMatrix multP) ∧
      hatMatrix (vstack (hstack (weightLeThreeMatrix k)
          (0 : Matrix (Fin (Fintype.card (WeightLeThreeIndex k))) (Fin r) (ZMod 2)))
          (hstack L S)) *ᵥ Fin.append multQ multP = 0 := by
  obtain ⟨multQ, hHQ⟩ := exists_weightLeThree_phaseGadgetUnitary H
  let multP : Fin n → ZMod 8 :=
    fun j ↦ ((Finset.univ.filter fun i : Fin p ↦ P i j ≠ 0).card : ZMod 8)
  have hPP : phaseGadgetUnitary P = phaseGadgetUnitary (selectorMatrix multP) := by
    have hP_wt : ∀ i : Fin p, (Finset.univ.filter fun j : Fin n ↦ P i j ≠ 0).card = 1 :=
      (isSingleQubitTransversalP_iff P).mp hP
    have hP_diag : ∀ x : Fin n → Bool,
        ((phaseGadgetUnitary P : unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) x x =
          ((phaseGadgetUnitary (selectorMatrix multP) : unitaryGroup (Fin n → Bool) ℂ) :
            Matrix _ _ ℂ) x x := by
      intro x
      rw [phaseGadgetUnitary_eq_diagGate, phaseGadgetUnitary_eq_diagGate, diagGate_apply,
        diagGate_apply]
      simp only [↓reduceIte]
      have hwt_P : (phasePolyWeight P (vecToZMod2 x) : ZMod 8) =
          (phasePolyWeight (selectorMatrix multP) (vecToZMod2 x) : ZMod 8) := by
        have hP_row : ∀ i : Fin p, (P i ⬝ᵥ vecToZMod2 x).val =
            ∑ j : Fin n, if P i j ≠ 0 ∧ x j = true then 1 else 0 := by
          intro i
          rcases Finset.card_eq_one.mp (hP_wt i) with ⟨j₀, hj₀⟩
          have hmem : ∀ j : Fin n, P i j ≠ 0 ↔ j = j₀ := fun j ↦ by
            rw [← Finset.mem_singleton, ← hj₀, Finset.mem_filter]; simp
          have hj₀_one : P i j₀ = 1 := by
            have hne : P i j₀ ≠ 0 := (hmem j₀).mpr rfl
            generalize P i j₀ = v at hne; fin_cases v
            · exact absurd rfl hne
            · rfl
          have hdot : P i ⬝ᵥ vecToZMod2 x = boolToZMod2 (x j₀) := by
            rw [dotProduct, Finset.sum_eq_single j₀]
            · simp [hj₀_one, vecToZMod2_apply]
            · intro j _ hj
              have hz : P i j = 0 := by by_contra hne; exact hj ((hmem j).mp hne)
              simp [hz]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          rw [hdot, Finset.sum_eq_single j₀]
          · cases x j₀
            · simp
            · simp only [hj₀_one, ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte,
                boolToZMod2_true]
              decide
          · intro j _ hj
            have hz : ¬ (P i j ≠ 0) := fun h ↦ hj ((hmem j).mp h)
            simp [hz]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        have hsumP : phasePolyWeight P (vecToZMod2 x) =
            ∑ j : Fin n,
              if x j then (Finset.univ.filter fun i : Fin p ↦ P i j ≠ 0).card else 0 := by
          rw [phasePolyWeight_eq_sum]
          simp_rw [hP_row]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hxj : x j = true
          · simp only [hxj, and_true, ↓reduceIte, Finset.card_filter]
          · simp [hxj]
        have hsumS : phasePolyWeight (selectorMatrix multP) (vecToZMod2 x) =
            ∑ j : Fin n, (multP j).val * (vecToZMod2 x j).val := by
          have hsel : selectorMatrix multP =
              repeatRows (1 : Matrix (Fin n) (Fin n) (ZMod 2)) multP := by
            rw [repeatRows, Matrix.mul_one]
          rw [hsel, phasePolyWeight_repeatRows]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) j ⬝ᵥ vecToZMod2 x = vecToZMod2 x j := by
            rw [dotProduct, Finset.sum_eq_single j]
            · simp
            · intro t _ ht; simp [Ne.symm ht]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          rw [h1]
        rw [hsumP, hsumS, Nat.cast_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases hxj : x j
        · simp [vecToZMod2_apply, hxj]
        · simp only [↓reduceIte, vecToZMod2_apply, hxj, boolToZMod2_true, Nat.cast_mul,
            ZMod.natCast_zmod_val, multP]
          have h1 : ((1 : ZMod 2).val : ZMod 8) = 1 := by decide
          rw [h1, mul_one]
      have hExp := (exp_pi_div_four_eq_iff (phasePolyWeight P (vecToZMod2 x) : ℤ)
          (phasePolyWeight (selectorMatrix multP) (vecToZMod2 x) : ℤ)).mpr
        (by simpa only [Int.cast_natCast] using hwt_P)
      simp only [Complex.ofReal_mul, Int.cast_natCast] at hExp ⊢
      exact hExp
    apply Subtype.ext; ext y x
    by_cases hyx : y = x
    · subst hyx; exact hP_diag y
    · rw [phaseGadgetUnitary_eq_diagGate, phaseGadgetUnitary_eq_diagGate, diagGate_apply,
        diagGate_apply]
      simp [hyx]
  refine ⟨multQ, multP, hHQ, hPP, ?_⟩
  rw [← transversal_eq_iff_hatMatrix_kernel L S hInj multQ multP]
  rw [← hPP, ← hHQ]
  exact hEq

/-! ### 2. Example 4.3: The `[[15, 1, 3]]` Quantum Reed–Muller Code -/

/-- Logical-X matrix `L` (all-1s `15 × 1`) of the `[[15, 1, 3]]` quantum Reed–Muller code
(Example 4.3, `main.tex:537-551`). -/
@[expose] def qrm15L : Matrix (Fin 15) (Fin 1) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Stabilizer-X matrix `S` (`15 × 4` nonzero 4-bitstrings) of the `[[15, 1, 3]]` QRM code
(Example 4.3, `main.tex:537-551`). -/
@[expose] def qrm15S : Matrix (Fin 15) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if Nat.testBit (i.val + 1) j.val then 1 else 0

/-- Logical phase-gadget matrix `H = [1]` (`D_H = T`, so `D_H† = T†`) of Example 4.3. -/
@[expose] def qrm15H : Matrix (Fin 1) (Fin 1) (ZMod 2) :=
  (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))

/-- Canonical `QuantumCoding.CSSCode` for the `[[15, 1, 3]]` QRM code (`Example 4.3`). -/
noncomputable def qrm15CSSCode :=
  cssCodeOfLS qrm15L qrm15S

/-- Explicit `5 × 15` left inverse of `hstack qrm15L qrm15S`. -/
private def qrm15LeftInv : Matrix (Fin 5) (Fin 15) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 then 1 else 0
    | 1 => if j.val = 1 ∨ j.val = 2 then 1 else 0
    | 2 => if j.val = 0 ∨ j.val = 2 then 1 else 0
    | 3 => if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 then 1 else 0
    | _ => if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 7 then 1 else 0

private theorem qrm15LeftInv_mul : qrm15LeftInv * hstack qrm15L qrm15S = 1 := by
  decide

theorem qrm15_injective : Function.Injective (hstack qrm15L qrm15S).mulVec := by
  intro v₁ v₂ hv
  have := congrArg qrm15LeftInv.mulVec hv
  simpa [Matrix.mulVec_mulVec, qrm15LeftInv_mul] using this

theorem qrm15_commutes : qrm15CSSCode.Commutes :=
  cssCodeOfLS_commutes qrm15L qrm15S

/-- Example 4.3 parameter `k = 1`: `qrm15CSSCode` encodes `1` logical qubit. -/
theorem qrm15_logicalDim : qrm15CSSCode.logicalDim = 1 :=
  cssCodeOfLS_logicalDim qrm15L qrm15S qrm15_injective

private theorem qrm15_xWeight_ge_seven :
    ∀ c : Fin 4 → ZMod 2,
      7 ≤ (Finset.univ.filter fun i : Fin 15 ↦
        (qrm15L *ᵥ (fun _ ↦ 1) + qrm15S *ᵥ c) i ≠ 0).card := by
  have hdec : ∀ (b0 b1 b2 b3 : ZMod 2),
      7 ≤ (Finset.univ.filter fun i : Fin 15 ↦
        (qrm15L *ᵥ (fun _ ↦ 1) + qrm15S *ᵥ ![b0, b1, b2, b3]) i ≠ 0).card := by
    decide
  intro c
  have hc : c = ![c 0, c 1, c 2, c 3] := by ext j; fin_cases j <;> rfl
  rw [hc]
  exact hdec (c 0) (c 1) (c 2) (c 3)

/-- Example 4.3 `X`-distance `d_X = 7`. -/
theorem qrm15_xDist : qrm15CSSCode.xDist = 7 := by
  have hge : (7 : ℕ∞) ≤ qrm15CSSCode.xDistENat := by
    rw [CSSCode.le_xDistENat_iff]
    intro v hv_norm hv_nsta
    rw [qrm15CSSCode, cssCodeOfLS_xNormalizerCode, Matrix.mem_generatedBy_iff] at hv_norm
    rcases hv_norm with ⟨a, rfl⟩
    let b : Fin 1 → ZMod 2 := fun j ↦ a (Fin.castAdd 4 j)
    let c : Fin 4 → ZMod 2 := fun j ↦ a (Fin.natAdd 1 j)
    have hvec : a ᵥ* (hstack qrm15L qrm15S)ᵀ = qrm15L *ᵥ b + qrm15S *ᵥ c := by
      ext i
      rw [Pi.add_apply, Matrix.vecMul, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        dotProduct, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · simp [b, mul_comm]
      · simp [c, mul_comm]
    have hb0 : b 0 = 1 := by
      by_contra hne
      have hz : b 0 = 0 := by
        generalize b 0 = u at hne; fin_cases u
        · rfl
        · exact absurd rfl hne
      have hb_zero : b = 0 := by ext j; fin_cases j; exact hz
      apply hv_nsta
      rw [qrm15CSSCode, CSSCode.mem_xStabilizerCode_iff, cssCodeOfLS_hX]
      refine ⟨c, ?_⟩
      rw [hvec, hb_zero, Matrix.mulVec_zero, zero_add]
      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    have hb_one : b = fun _ ↦ 1 := by ext j; fin_cases j; exact hb0
    rw [hvec, hb_one]
    exact Nat.cast_le.mpr (qrm15_xWeight_ge_seven c)
  let v₀ : Fin 15 → ZMod 2 := qrm15L *ᵥ (fun _ ↦ 1) + qrm15S *ᵥ Pi.single 0 1
  have hv₀_norm : v₀ ∈ qrm15CSSCode.xNormalizerCode := by
    rw [qrm15CSSCode, cssCodeOfLS_xNormalizerCode, Matrix.mem_generatedBy_iff]
    refine ⟨Fin.append (fun _ ↦ 1) (Pi.single 0 1), ?_⟩
    ext i
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_add]
    simp only [v₀, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      hstack_castAdd, hstack_natAdd, Fin.append_left, Fin.append_right]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hv₀_nsta : v₀ ∉ qrm15CSSCode.xStabilizerCode := by
    rw [qrm15CSSCode, CSSCode.mem_xStabilizerCode_iff, cssCodeOfLS_hX]
    rintro ⟨c', hc'⟩
    have h1 : hstack qrm15L qrm15S *ᵥ Fin.append (fun _ ↦ 1) (Pi.single 0 1) =
        hstack qrm15L qrm15S *ᵥ Fin.append (0 : Fin 1 → ZMod 2) c' := by
      ext i
      have hi := congrFun hc' i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_add, hstack_castAdd, hstack_natAdd, Fin.append_left, Fin.append_right,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hi ⊢
      have hcomm : (∑ j : Fin 4, qrm15S i j * c' j) = ∑ j : Fin 4, c' j * qrm15S i j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, hi]
      simp only [v₀, Pi.add_apply, Matrix.mulVec, dotProduct]
    have heq := congrFun (qrm15_injective h1) (Fin.castAdd 4 0)
    rw [Fin.append_left, Fin.append_left] at heq
    exact absurd heq (by decide)
  have hv₀_wt : (hammingNorm v₀ : ℕ∞) = (7 : ℕ∞) := by
    exact_mod_cast (by decide : hammingNorm v₀ = 7)
  have hle : qrm15CSSCode.xDistENat ≤ (7 : ℕ∞) := by
    rw [← hv₀_wt]; exact CSSCode.xDistENat_le_hammingNorm hv₀_norm hv₀_nsta
  have heq : qrm15CSSCode.xDistENat = (7 : ℕ∞) := le_antisymm hle hge
  rw [CSSCode.xDist_def, heq]; rfl

private theorem qrm15S_row_ne_zero (i : Fin 15) : qrm15S i ≠ 0 := by
  intro h0
  have hlt : i.val + 1 < 2 ^ 4 := by omega
  have hbit : ∀ k : ℕ, Nat.testBit (i.val + 1) k = Nat.testBit 0 k := by
    intro k
    by_cases hk : k < 4
    · have hk0 := congrFun h0 ⟨k, hk⟩
      simp only [qrm15S, Matrix.of_apply, Pi.zero_apply, Nat.zero_testBit] at hk0 ⊢
      cases hb : Nat.testBit (i.val + 1) k
      · rfl
      · simp [hb] at hk0
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  have heq := Nat.eq_of_testBit_eq hbit
  omega

private theorem qrm15S_row_injective : Function.Injective fun i : Fin 15 ↦ qrm15S i := by
  intro i j hij
  have hlti : i.val + 1 < 2 ^ 4 := by omega
  have hltj : j.val + 1 < 2 ^ 4 := by omega
  have hbit : ∀ k : ℕ, Nat.testBit (i.val + 1) k = Nat.testBit (j.val + 1) k := by
    intro k
    by_cases hk : k < 4
    · have hkj := congrFun hij ⟨k, hk⟩
      simp only [qrm15S, Matrix.of_apply] at hkj
      cases hbi : Nat.testBit (i.val + 1) k <;> cases hbj : Nat.testBit (j.val + 1) k <;>
        simp [hbi, hbj] at hkj ⊢
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlti (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hltj (Nat.pow_le_pow_right (by omega) (by omega)))]
  have heq := Nat.eq_of_testBit_eq hbit
  ext; omega

private theorem zmod2_eq_one_of_ne_zero {u : ZMod 2} (h : u ≠ 0) : u = 1 := by
  fin_cases u
  · exact absurd rfl h
  · rfl

/-- Example 4.3 `Z`-distance `d_Z = 3`. -/
theorem qrm15_zDist : qrm15CSSCode.zDist = 3 := by
  have hge : (3 : ℕ∞) ≤ qrm15CSSCode.zDistENat := by
    rw [CSSCode.le_zDistENat_iff]
    intro v hv_norm hv_nsta
    rw [qrm15CSSCode, CSSCode.mem_zNormalizerCode_iff, cssCodeOfLS_hX] at hv_norm
    rw [qrm15CSSCode, cssCodeOfLS_zStabilizerCode, Matrix.mem_checkedBy_iff] at hv_nsta
    have hS0 : qrm15Sᵀ *ᵥ v = 0 := hv_norm
    have hLne : qrm15Lᵀ *ᵥ v ≠ 0 := by
      intro hL0; apply hv_nsta
      ext i
      refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
      · have := congrFun hL0 c
        simpa [Matrix.mulVec, dotProduct] using this
      · have := congrFun hS0 c
        simpa [Matrix.mulVec, dotProduct] using this
    by_contra hlt
    have hlt' : hammingNorm v < 3 := by
      have : ¬ (3 : ℕ) ≤ hammingNorm v := fun h ↦ hlt (Nat.cast_le.mpr h)
      omega
    have hcard : (Finset.univ.filter fun i : Fin 15 ↦ v i ≠ 0).card < 3 := hlt'
    have hcases : (Finset.univ.filter fun i : Fin 15 ↦ v i ≠ 0).card = 0 ∨
        (Finset.univ.filter fun i : Fin 15 ↦ v i ≠ 0).card = 1 ∨
        (Finset.univ.filter fun i : Fin 15 ↦ v i ≠ 0).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hv0 : v = 0 := by
        ext i
        have hemp := Finset.card_eq_zero.mp h0
        simp only [Pi.zero_apply]
        by_contra hne
        have : i ∈ (∅ : Finset (Fin 15)) := by rw [← hemp]; simp [hne]
        exact Finset.notMem_empty i this
      rw [hv0, Matrix.mulVec_zero] at hLne; exact hLne rfl
    · rcases Finset.card_eq_one.mp h1 with ⟨i₀, hi₀⟩
      have hv_eq : ∀ i : Fin 15, v i = if i = i₀ then 1 else 0 := by
        intro i
        have hmem : v i ≠ 0 ↔ i = i₀ := by
          rw [← Finset.mem_singleton, ← hi₀, Finset.mem_filter]; simp
        by_cases h : i = i₀
        · subst h; simp only [↓reduceIte]; exact zmod2_eq_one_of_ne_zero (hmem.mpr rfl)
        · simp only [h, ↓reduceIte]; by_contra hne; exact h (hmem.mp hne)
      have hrow0 : qrm15S i₀ = 0 := by
        ext j
        have hj := congrFun hS0 j
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀] at hj
        · simpa [hv_eq] using hj
        · intro i _ hi; simp [hv_eq, hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact qrm15S_row_ne_zero i₀ hrow0
    · rcases Finset.card_eq_two.mp h2 with ⟨i₁, i₂, hne12, hpair⟩
      have hv_eq : ∀ i : Fin 15, v i = if i = i₁ ∨ i = i₂ then 1 else 0 := by
        intro i
        have hmem : v i ≠ 0 ↔ i = i₁ ∨ i = i₂ := by
          have := Finset.ext_iff.mp hpair i
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] using this
        by_cases h : i = i₁ ∨ i = i₂
        · simp only [h, ↓reduceIte]; exact zmod2_eq_one_of_ne_zero (hmem.mpr h)
        · simp only [h, ↓reduceIte]; by_contra hne; exact h (hmem.mp hne)
      have hrow_eq : qrm15S i₁ = qrm15S i₂ := by
        ext j
        have hj := congrFun hS0 j
        simp only [Pi.zero_apply] at hj
        rw [Matrix.mulVec, dotProduct] at hj
        have hsum : (∑ i : Fin 15, qrm15Sᵀ j i * v i) = qrm15S i₁ j + qrm15S i₂ j := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin 15)))]
          · rw [Finset.sum_pair hne12]; simp [hv_eq]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hv_eq, hi.1, hi.2]
        rw [hsum] at hj
        generalize qrm15S i₁ j = a at hj
        generalize qrm15S i₂ j = b at hj
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hj (by decide)
      exact hne12 (qrm15S_row_injective hrow_eq)
  let v₀ : Fin 15 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1
  have hv₀_norm : v₀ ∈ qrm15CSSCode.zNormalizerCode := by
    rw [qrm15CSSCode, CSSCode.mem_zNormalizerCode_iff, cssCodeOfLS_hX]
    decide
  have hv₀_nsta : v₀ ∉ qrm15CSSCode.zStabilizerCode := by
    rw [qrm15CSSCode, cssCodeOfLS_zStabilizerCode, Matrix.mem_checkedBy_iff]
    intro h0
    have h0' : ((hstack qrm15L qrm15S)ᵀ *ᵥ v₀) 0 = 0 := congrFun h0 0
    exact absurd h0' (by decide)
  have hv₀_wt : (hammingNorm v₀ : ℕ∞) = (3 : ℕ∞) := by
    exact_mod_cast (by decide : hammingNorm v₀ = 3)
  have hle : qrm15CSSCode.zDistENat ≤ (3 : ℕ∞) := by
    rw [← hv₀_wt]; exact CSSCode.zDistENat_le_hammingNorm hv₀_norm hv₀_nsta
  have heq : qrm15CSSCode.zDistENat = (3 : ℕ∞) := le_antisymm hle hge
  rw [CSSCode.zDist_def, heq]; rfl

/-- Example 4.3 code distance `d = min(7, 3) = 3` (`[[15, 1, 3]]`). -/
theorem qrm15_dist : qrm15CSSCode.dist = 3 := by
  rw [CSSCode.dist_def, qrm15_xDist, qrm15_zDist]; rfl

theorem phaseGadgetUnitary_qrm15H : phaseGadgetUnitary qrm15H = phaseTGate := by
  rw [phaseGadgetUnitary_eq_diagGate, phaseTGate_eq_diagGate, diagGate_eq_iff]
  intro x
  have hwt : phasePolyWeight qrm15H (vecToZMod2 x) = if x 0 then 1 else 0 := by
    rw [phasePolyWeight_eq_sum, Fin.sum_univ_one, dotProduct, Fin.sum_univ_one]
    simp only [qrm15H, Matrix.one_apply_eq, one_mul, vecToZMod2_apply]
    cases x 0
    · simp only [boolToZMod2_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [boolToZMod2_true, ↓reduceIte]; decide
  rw [hwt]
  cases x 0 <;> simp

theorem qrm15_triorthogonal :
    IsTriorthogonal (ZXDiagram.transversalBlock qrm15H
      (1 : Matrix (Fin 15) (Fin 15) (ZMod 2)) qrm15L qrm15S) := by
  rw [isTriorthogonal_iff]
  decide

/-- **Example 4.3 (`main.tex:537-551`)**: applying `T^{⊗ 15}` (`P = I_15`) transversally to the
`[[15, 1, 3]]` QRM code implements logical `T†`. -/
theorem qrm15_transversal_T_dag :
    IsSingleQubitTransversalP (1 : Matrix (Fin 15) (Fin 15) (ZMod 2)) ∧
    ((phaseGadgetUnitary (1 : Matrix (Fin 15) (Fin 15) (ZMod 2)) :
        unitaryGroup (Fin 15 → Bool) ℂ) :
        Matrix (Fin 15 → Bool) (Fin 15 → Bool) ℂ) * cssEncoderMap qrm15L qrm15S =
      cssEncoderMap qrm15L qrm15S *
        ((phaseTGate⁻¹ : unitaryGroup (Fin 1 → Bool) ℂ) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  refine ⟨(isSingleQubitTransversalP_iff _).mpr fun i ↦ ?_, ?_⟩
  · change (Finset.univ.filter fun j : Fin 15 ↦
      (1 : Matrix (Fin 15) (Fin 15) (ZMod 2)) i j ≠ 0).card = 1
    fin_cases i <;> decide
  · rw [← phaseGadgetUnitary_qrm15H]
    exact (char_transversal_fixed qrm15H 1 qrm15L qrm15S qrm15_injective).mpr qrm15_triorthogonal

/-- Graphical `CliffordS4Eq` version of Example 4.3. -/
theorem qrm15_transversal_zx :
    ZXDiagram.CliffordS4Eq
      (ZXDiagram.comp (ZXDiagram.phaseGadgetDiag (1 : Matrix (Fin 15) (Fin 15) (ZMod 2)) (π / 4))
        (ZXDiagram.comp (ZXDiagram.cssEncoderZX qrm15L qrm15S)
          (ZXDiagram.phaseGadgetDiag qrm15H (π / 4))))
      (ZXDiagram.cssEncoderZX qrm15L qrm15S) :=
  ZXDiagram.CliffordS4Eq.transversal_push_eq_encoder qrm15H 1 qrm15L qrm15S qrm15_triorthogonal

/-! ### 3. Example 4.4: The `[[8, 3, 2]]` Colour Code, Witness, and Signed `CCZ` Repair -/

/-- Logical-X matrix `L = B_3` (`8 × 3`) of the `[[8, 3, 2]]` colour code (Example 4.4). -/
@[expose] def cc8L : Matrix (Fin 8) (Fin 3) (ZMod 2) :=
  ZXDiagram.bitstringMatrix 3

/-- Stabilizer-X matrix `S` (all-1s `8 × 1`) of the `[[8, 3, 2]]` colour code (Example 4.4). -/
@[expose] def cc8S : Matrix (Fin 8) (Fin 1) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Displayed upper-left matrix `H = B_3` in `main.tex:556-563` (unsigned positive gadgets). -/
@[expose] def cc8H_displayed : Matrix (Fin 8) (Fin 3) (ZMod 2) :=
  ZXDiagram.bitstringMatrix 3

/-- Canonical `QuantumCoding.CSSCode` for the `[[8, 3, 2]]` colour code (`Example 4.4`). -/
noncomputable def cc8CSSCode :=
  cssCodeOfLS cc8L cc8S

private def cc8LeftInv : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 0 ∨ j.val = 1 then 1 else 0
    | 1 => if j.val = 0 ∨ j.val = 2 then 1 else 0
    | 2 => if j.val = 0 ∨ j.val = 4 then 1 else 0
    | _ => if j.val = 0 then 1 else 0

private theorem cc8LeftInv_mul : cc8LeftInv * hstack cc8L cc8S = 1 := by
  decide

theorem cc8_injective : Function.Injective (hstack cc8L cc8S).mulVec := by
  intro v₁ v₂ hv
  have := congrArg cc8LeftInv.mulVec hv
  simpa [Matrix.mulVec_mulVec, cc8LeftInv_mul] using this

theorem cc8_commutes : cc8CSSCode.Commutes :=
  cssCodeOfLS_commutes cc8L cc8S

/-- Example 4.4 parameter `k = 3`: `cc8CSSCode` encodes `3` logical qubits. -/
theorem cc8_logicalDim : cc8CSSCode.logicalDim = 3 :=
  cssCodeOfLS_logicalDim cc8L cc8S cc8_injective

private theorem cc8_xWeight_ge_four :
    ∀ (b : Fin 3 → ZMod 2) (c : Fin 1 → ZMod 2), b ≠ 0 →
      4 ≤ (Finset.univ.filter fun i : Fin 8 ↦ (cc8L *ᵥ b + cc8S *ᵥ c) i ≠ 0).card := by
  intro b c hb
  generalize hb0 : b 0 = x0
  generalize hb1 : b 1 = x1
  generalize hb2 : b 2 = x2
  generalize hc0 : c 0 = y0
  have hb_eq : b = ![x0, x1, x2] := by ext j; fin_cases j <;> simp [hb0, hb1, hb2]
  have hc_eq : c = ![y0] := by ext j; fin_cases j; simp [hc0]
  rw [hb_eq] at hb ⊢
  rw [hc_eq]
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases y0
  · exact absurd (by decide) hb
  · exact absurd (by decide) hb
  all_goals decide

/-- Example 4.4 `X`-distance `d_X = 4`. -/
theorem cc8_xDist : cc8CSSCode.xDist = 4 := by
  have hge : (4 : ℕ∞) ≤ cc8CSSCode.xDistENat := by
    rw [CSSCode.le_xDistENat_iff]
    intro v hv_norm hv_nsta
    rw [cc8CSSCode, cssCodeOfLS_xNormalizerCode, Matrix.mem_generatedBy_iff] at hv_norm
    rcases hv_norm with ⟨a, rfl⟩
    let b : Fin 3 → ZMod 2 := fun j ↦ a (Fin.castAdd 1 j)
    let c : Fin 1 → ZMod 2 := fun j ↦ a (Fin.natAdd 3 j)
    have hvec : a ᵥ* (hstack cc8L cc8S)ᵀ = cc8L *ᵥ b + cc8S *ᵥ c := by
      ext i
      rw [Pi.add_apply, Matrix.vecMul, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        dotProduct, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · simp [b, mul_comm]
      · simp [c, mul_comm]
    have hb_ne : b ≠ 0 := by
      intro hb0
      apply hv_nsta
      rw [cc8CSSCode, CSSCode.mem_xStabilizerCode_iff, cssCodeOfLS_hX]
      refine ⟨c, ?_⟩
      rw [hvec, hb0, Matrix.mulVec_zero, zero_add]
      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec]
    exact Nat.cast_le.mpr (cc8_xWeight_ge_four b c hb_ne)
  let v₀ : Fin 8 → ZMod 2 := cc8L *ᵥ Pi.single 0 1
  have hv₀_norm : v₀ ∈ cc8CSSCode.xNormalizerCode := by
    rw [cc8CSSCode, cssCodeOfLS_xNormalizerCode, Matrix.mem_generatedBy_iff]
    refine ⟨Fin.append (Pi.single 0 1) 0, ?_⟩
    ext i
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_add]
    simp only [v₀, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      hstack_castAdd, hstack_natAdd, Fin.append_left, Fin.append_right, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hv₀_nsta : v₀ ∉ cc8CSSCode.xStabilizerCode := by
    rw [cc8CSSCode, CSSCode.mem_xStabilizerCode_iff, cssCodeOfLS_hX]
    rintro ⟨c', hc'⟩
    have h1 : hstack cc8L cc8S *ᵥ Fin.append (Pi.single 0 1) 0 =
        hstack cc8L cc8S *ᵥ Fin.append (0 : Fin 3 → ZMod 2) c' := by
      ext i
      have hi := congrFun hc' i
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_add, hstack_castAdd, hstack_natAdd, Fin.append_left, Fin.append_right,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero] at hi ⊢
      have hcomm : (∑ j : Fin 1, cc8S i j * c' j) = ∑ j : Fin 1, c' j * cc8S i j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, hi]
      simp only [v₀, Matrix.mulVec, dotProduct]
    have heq := congrFun (cc8_injective h1) (Fin.castAdd 1 0)
    rw [Fin.append_left, Fin.append_left] at heq
    exact absurd heq (by decide)
  have hv₀_wt : (hammingNorm v₀ : ℕ∞) = (4 : ℕ∞) := by
    exact_mod_cast (by decide : hammingNorm v₀ = 4)
  have hle : cc8CSSCode.xDistENat ≤ (4 : ℕ∞) := by
    rw [← hv₀_wt]; exact CSSCode.xDistENat_le_hammingNorm hv₀_norm hv₀_nsta
  have heq : cc8CSSCode.xDistENat = (4 : ℕ∞) := le_antisymm hle hge
  rw [CSSCode.xDist_def, heq]; rfl

/-- Example 4.4 `Z`-distance `d_Z = 2`. -/
theorem cc8_zDist : cc8CSSCode.zDist = 2 := by
  have hge : (2 : ℕ∞) ≤ cc8CSSCode.zDistENat := by
    rw [CSSCode.le_zDistENat_iff]
    intro v hv_norm hv_nsta
    rw [cc8CSSCode, CSSCode.mem_zNormalizerCode_iff, cssCodeOfLS_hX] at hv_norm
    rw [cc8CSSCode, cssCodeOfLS_zStabilizerCode, Matrix.mem_checkedBy_iff] at hv_nsta
    have hS0 : cc8Sᵀ *ᵥ v = 0 := hv_norm
    have hLne : cc8Lᵀ *ᵥ v ≠ 0 := by
      intro hL0; apply hv_nsta
      ext i
      refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) i
      · have := congrFun hL0 c; simpa [Matrix.mulVec, dotProduct] using this
      · have := congrFun hS0 c; simpa [Matrix.mulVec, dotProduct] using this
    by_contra hlt
    have hlt' : hammingNorm v < 2 := by
      have : ¬ (2 : ℕ) ≤ hammingNorm v := fun h ↦ hlt (Nat.cast_le.mpr h)
      omega
    have hcard : (Finset.univ.filter fun i : Fin 8 ↦ v i ≠ 0).card < 2 := hlt'
    have hcases : (Finset.univ.filter fun i : Fin 8 ↦ v i ≠ 0).card = 0 ∨
        (Finset.univ.filter fun i : Fin 8 ↦ v i ≠ 0).card = 1 := by omega
    rcases hcases with h0 | h1
    · have hv0 : v = 0 := by
        ext i
        have hemp := Finset.card_eq_zero.mp h0
        simp only [Pi.zero_apply]
        by_contra hne
        have : i ∈ (∅ : Finset (Fin 8)) := by rw [← hemp]; simp [hne]
        exact Finset.notMem_empty i this
      rw [hv0, Matrix.mulVec_zero] at hLne; exact hLne rfl
    · rcases Finset.card_eq_one.mp h1 with ⟨i₀, hi₀⟩
      have hv_eq : ∀ i : Fin 8, v i = if i = i₀ then 1 else 0 := by
        intro i
        have hmem : v i ≠ 0 ↔ i = i₀ := by
          rw [← Finset.mem_singleton, ← hi₀, Finset.mem_filter]; simp
        by_cases h : i = i₀
        · subst h; simp only [↓reduceIte]; exact zmod2_eq_one_of_ne_zero (hmem.mpr rfl)
        · simp only [h, ↓reduceIte]; by_contra hne; exact h (hmem.mp hne)
      have h0 := congrFun hS0 0
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀] at h0
      · simp [cc8S, hv_eq] at h0
      · intro i _ hi; simp [hv_eq, hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  let v₀ : Fin 8 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1
  have hv₀_norm : v₀ ∈ cc8CSSCode.zNormalizerCode := by
    rw [cc8CSSCode, CSSCode.mem_zNormalizerCode_iff, cssCodeOfLS_hX]
    decide
  have hv₀_nsta : v₀ ∉ cc8CSSCode.zStabilizerCode := by
    rw [cc8CSSCode, cssCodeOfLS_zStabilizerCode, Matrix.mem_checkedBy_iff]
    intro h0
    have h0' : ((hstack cc8L cc8S)ᵀ *ᵥ v₀) 0 = 0 := congrFun h0 0
    exact absurd h0' (by decide)
  have hv₀_wt : (hammingNorm v₀ : ℕ∞) = (2 : ℕ∞) := by
    exact_mod_cast (by decide : hammingNorm v₀ = 2)
  have hle : cc8CSSCode.zDistENat ≤ (2 : ℕ∞) := by
    rw [← hv₀_wt]; exact CSSCode.zDistENat_le_hammingNorm hv₀_norm hv₀_nsta
  have heq : cc8CSSCode.zDistENat = (2 : ℕ∞) := le_antisymm hle hge
  rw [CSSCode.zDist_def, heq]; rfl

/-- Example 4.4 code distance `d = min(4, 2) = 2` (`[[8, 3, 2]]`). -/
theorem cc8_dist : cc8CSSCode.dist = 2 := by
  rw [CSSCode.dist_def, cc8_xDist, cc8_zDist]; rfl

/-- The displayed `16 × 4` matrix of Example 4.4 (`main.tex:556-563`) is indeed triorthogonal. -/
theorem cc8_displayed_triorthogonal :
    IsTriorthogonal
      (ZXDiagram.transversalBlock cc8H_displayed
        (1 : Matrix (Fin 8) (Fin 8) (ZMod 2)) cc8L cc8S) := by
  rw [isTriorthogonal_iff]
  decide

/-- The displayed `P = I_8` (`T^{⊗ 8}`) implements `(phaseGadgetUnitary cc8H_displayed)⁻¹`
on the `[[8, 3, 2]]` colour code. -/
theorem cc8_displayed_transversal :
    IsSingleQubitTransversalP (1 : Matrix (Fin 8) (Fin 8) (ZMod 2)) ∧
    ((phaseGadgetUnitary (1 : Matrix (Fin 8) (Fin 8) (ZMod 2)) :
        unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ) * cssEncoderMap cc8L cc8S =
      cssEncoderMap cc8L cc8S *
        (((phaseGadgetUnitary cc8H_displayed)⁻¹ : unitaryGroup (Fin 3 → Bool) ℂ) :
          Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  refine ⟨(isSingleQubitTransversalP_iff _).mpr fun i ↦ ?_, ?_⟩
  · change (Finset.univ.filter fun j : Fin 8 ↦
      (1 : Matrix (Fin 8) (Fin 8) (ZMod 2)) i j ≠ 0).card = 1
    fin_cases i <;> decide
  · exact (char_transversal_fixed cc8H_displayed 1 cc8L cc8S cc8_injective).mpr
      cc8_displayed_triorthogonal

/-- The `n`-qubit Pauli `X^{⊗ n}` permutation matrix `|x⟩ ↦ |!x⟩`. -/
def xLayerMat (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ if y = (fun i ↦ !(x i)) then 1 else 0

private theorem cczGate_eq_diagGate :
    cczGate = diagGate fun x ↦ if x 0 && x 1 && x 2 then π else 0 := by
  rw [cczGate_eq_phasePoly, diagGate_eq_iff]
  intro x
  have harg : ∀ a b c : Bool,
      let b0 := boolToZMod2 a
      let b1 := boolToZMod2 b
      let b2 := boolToZMod2 c
      (π / 4) * ((b0.val : ℝ) + (b1.val : ℝ) + (b2.val : ℝ) -
        ((b0 + b1).val : ℝ) - ((b1 + b2).val : ℝ) - ((b0 + b2).val : ℝ) +
        ((b0 + b1 + b2).val : ℝ)) =
      if a && b && c then π else 0 := by
    intro a b c
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have h2 : ((1 : ZMod 2) + 1 : ZMod 2) = 0 := by decide
    cases a <;> cases b <;> cases c <;>
      simp only [boolToZMod2_false, boolToZMod2_true, add_zero, zero_add, h2, hv0, hv1,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [harg (x 0) (x 1) (x 2)]

private theorem vecToZMod2_fin3 (a0 a1 a2 : Bool) :
    vecToZMod2 ![a0, a1, a2] =
      ![if a0 then (1 : ZMod 2) else 0, if a1 then 1 else 0, if a2 then 1 else 0] := by
  ext j
  fin_cases j
  · cases a0 <;> simp [vecToZMod2_apply]
  · cases a1 <;> simp [vecToZMod2_apply]
  · cases a2 <;> simp [vecToZMod2_apply]

/-- Exact Clifford equivalence of the displayed Example 4.4 gate:
`D_{B_3}† = -X^{⊗ 3} CCZ X^{⊗ 3} = diag(1, -1, -1, -1, -1, -1, -1, -1)`. -/
theorem cc8_displayed_eq_neg_conj_ccz :
    (((phaseGadgetUnitary cc8H_displayed)⁻¹ : unitaryGroup (Fin 3 → Bool) ℂ) :
        Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      -(xLayerMat 3 * ((cczGate : unitaryGroup (Fin 3 → Bool) ℂ) :
          Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) * xLayerMat 3) := by
  have hwt : ∀ x : Fin 3 → Bool,
      phasePolyWeight cc8H_displayed (vecToZMod2 x) = if x = fun _ ↦ false then 0 else 4 := by
    intro x
    generalize hx0 : x 0 = a0
    generalize hx1 : x 1 = a1
    generalize hx2 : x 2 = a2
    have hx_eq : x = ![a0, a1, a2] := by ext j; fin_cases j <;> simp [hx0, hx1, hx2]
    rw [hx_eq, vecToZMod2_fin3, phasePolyWeight_eq_sum]
    cases a0 <;> cases a1 <;> cases a2 <;> decide
  have hrhs : ∀ y x : Fin 3 → Bool,
      (-(xLayerMat 3 * ((cczGate : unitaryGroup (Fin 3 → Bool) ℂ) :
          Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) * xLayerMat 3)) y x =
        if y = x then -(if (!(x 0) && !(x 1) && !(x 2)) then (-1 : ℂ) else 1) else 0 := by
    intro y x
    rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ !(x i))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ !(y i))]
      · rw [cczGate_eq_diagGate, diagGate_apply]
        have hy_inv : (fun i ↦ !(!(y i))) = y := by ext i; simp
        simp only [xLayerMat, Matrix.of_apply, hy_inv, ↓reduceIte, one_mul, mul_one]
        have hnot_eq : ((fun i ↦ !(y i)) = fun i ↦ !(x i)) ↔ y = x := by
          constructor
          · intro h; ext i; have := congrFun h i
            cases h1 : y i <;> cases h2 : x i <;> simp_all
          · rintro rfl; rfl
        rw [if_congr hnot_eq rfl rfl]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte]
          by_cases hcond : (!(y 0) && !(y 1) && !(y 2)) = true
          · simp only [hcond, ↓reduceIte]
            rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
          · simp [hcond]
        · simp [hyx]
      · intro z _ hz
        have hne : y ≠ fun i ↦ !(z i) := fun h ↦ hz (by
          ext i; have := congrFun h i; cases h1 : y i <;> cases h2 : z i <;> simp_all)
        simp [xLayerMat, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz
      have hx0 : xLayerMat 3 z x = 0 := by
        simp only [xLayerMat, Matrix.of_apply, ite_eq_right_iff]
        intro h; exact absurd h hz
      rw [hx0, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  ext y x
  rw [hrhs y x, phaseGadgetUnitary_eq_diagGate, diagGate_inv, diagGate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, hwt y]
    by_cases hy0 : y = fun _ ↦ false
    · subst hy0; simp
    · have hnot_all : (!(y 0) && !(y 1) && !(y 2)) = false := by
        by_contra htrue
        have ht : (!(y 0) && !(y 1) && !(y 2)) = true := by
          cases h : (!(y 0) && !(y 1) && !(y 2)) <;> simp_all
        apply hy0; ext i
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
        fin_cases i <;> simp [ht.1.1, ht.1.2, ht.2]
      simp only [hy0, ↓reduceIte, hnot_all, Bool.false_eq_true]
      have harg : Complex.I * (-(π / 4 * (4 : ℕ)) : ℝ) = -(Complex.I * ↑π) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, mul_comm Complex.I, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · simp [hyx]

/-- **Example 4.4 Discrepancy Witness (`main.tex:556-565`)**:
the unsigned displayed matrix `H = B_3` gives `D_{B_3}† = -X^{⊗ 3} CCZ X^{⊗ 3} ≠ cczGate`
(witnessed on `|100⟩`, where `D_{B_3}† |100⟩ = -|100⟩` while `CCZ |100⟩ = +|100⟩`). -/
theorem cc8_displayed_ne_ccz :
    (phaseGadgetUnitary cc8H_displayed)⁻¹ ≠ cczGate := by
  intro hEq
  let x₀ : Fin 3 → Bool := ![true, false, false]
  have h1 := congrFun (congrFun (congrArg Subtype.val hEq) x₀) x₀
  rw [cc8_displayed_eq_neg_conj_ccz] at h1
  have hlhs : (-(xLayerMat 3 * ((cczGate : unitaryGroup (Fin 3 → Bool) ℂ) :
      Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) * xLayerMat 3)) x₀ x₀ = -1 := by
    rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ !(x₀ i))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (fun i ↦ !(x₀ i))]
      · rw [cczGate_eq_diagGate, diagGate_apply]
        simp [xLayerMat, x₀]
      · intro z _ hz
        have hne : x₀ ≠ fun i ↦ !(z i) := fun h ↦ hz (by
          ext i; have := congrFun h i; cases h1 : x₀ i <;> cases h2 : z i <;> simp_all)
        simp [xLayerMat, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz; simp [xLayerMat, hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrhs : ((cczGate : unitaryGroup (Fin 3 → Bool) ℂ) :
      Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) x₀ x₀ = 1 := by
    rw [cczGate_eq_diagGate, diagGate_apply]
    simp [x₀]
  rw [hlhs, hrhs] at h1
  norm_num at h1

/-- Signed multiplicity vector on `B_3` implementing literal `cczGate` (Eq. `eq:ccz`):
`0` on `000`, `1` (`+π/4`) on odd-weight bitstrings, and `7` (`-π/4`) on even-weight bitstrings. -/
@[expose] def cc8H_mult : Fin 8 → ZMod 8 :=
  fun r ↦
    if r.val = 0 then 0
    else if (Nat.testBit r.val 0 ^^ Nat.testBit r.val 1 ^^ Nat.testBit r.val 2) then 1 else 7

/-- Signed physical transversal `T`/`T†` multiplicities on `[[8, 3, 2]]`:
`T` (`1`) on even-parity `{0, 3, 5, 6}` and `T†` (`7`) on odd-parity `{1, 2, 4, 7}`. -/
@[expose] def cc8P_mult : Fin 8 → ZMod 8 :=
  fun q ↦ if (Nat.testBit q.val 0 ^^ Nat.testBit q.val 1 ^^ Nat.testBit q.val 2) then 7 else 1

/-- Logical phase-gadget matrix for literal `cczGate` (Eq. `eq:ccz`). -/
noncomputable def cc8H_ccz : Matrix (Fin (repeatRowsSize cc8H_mult)) (Fin 3) (ZMod 2) :=
  repeatRows (ZXDiagram.bitstringMatrix 3) cc8H_mult

/-- Physical single-qubit transversal `T`/`T†` matrix on the `[[8, 3, 2]]` colour code. -/
noncomputable def cc8P_signed : Matrix (Fin (repeatRowsSize cc8P_mult)) (Fin 8) (ZMod 2) :=
  selectorMatrix cc8P_mult

/-- `phaseGadgetUnitary cc8H_ccz` equals literal `cczGate` (and its inverse equals `cczGate`). -/
theorem phaseGadgetUnitary_cc8H_ccz : phaseGadgetUnitary cc8H_ccz = cczGate := by
  rw [phaseGadgetUnitary_eq_diagGate, cczGate_eq_diagGate, diagGate_eq_iff]
  intro x
  have hwt : (phasePolyWeight cc8H_ccz (vecToZMod2 x) : ZMod 8) =
      if x 0 && x 1 && x 2 then 4 else 0 := by
    rw [cc8H_ccz, phasePolyWeight_repeatRows]
    generalize hx0 : x 0 = a0
    generalize hx1 : x 1 = a1
    generalize hx2 : x 2 = a2
    have hx_eq : x = ![a0, a1, a2] := by ext j; fin_cases j <;> simp [hx0, hx1, hx2]
    rw [hx_eq, vecToZMod2_fin3]
    cases a0 <;> cases a1 <;> cases a2 <;> decide
  have hExp := (exp_pi_div_four_eq_iff (phasePolyWeight cc8H_ccz (vecToZMod2 x) : ℤ)
      (if x 0 && x 1 && x 2 then 4 else 0 : ℤ)).mpr (by
        rw [Int.cast_natCast, hwt]
        split_ifs <;> rfl)
  by_cases h : (x 0 && x 1 && x 2) = true
  · simp only [h, ↓reduceIte] at hExp ⊢
    convert hExp using 2
    · simp only [Complex.ofReal_mul, Int.cast_natCast]
    · simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Int.cast_ofNat]
      ring
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hExp ⊢
    convert hExp using 2
    · simp only [Complex.ofReal_mul, Int.cast_natCast]
    · simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Int.cast_zero, Complex.ofReal_zero]
      ring

theorem cczGate_inv : cczGate⁻¹ = cczGate := by
  rw [cczGate_eq_diagGate, diagGate_inv, diagGate_eq_iff]
  intro x
  by_cases h : (x 0 && x 1 && x 2) = true
  · simp only [h, ↓reduceIte, Complex.ofReal_neg]
    rw [show Complex.I * -(π : ℂ) = -(↑π * Complex.I) by ring,
      show Complex.I * (π : ℂ) = ↑π * Complex.I by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · simp [h]

/-- Triorthogonality of the signed `[[8, 3, 2]]` `CCZ` block matrix, verified directly via
Appendix B's `hatMatrix` kernel test (`isTriorthogonal_transversalBlock_repeatRows_iff`). -/
theorem cc8_signed_triorthogonal :
    IsTriorthogonal (ZXDiagram.transversalBlock cc8H_ccz cc8P_signed cc8L cc8S) := by
  rw [cc8H_ccz, cc8P_signed, isTriorthogonal_transversalBlock_repeatRows_iff,
    hatMatrix_mulVec_eq_zero_iff]
  decide

/-- **Sharp Repair of Example 4.4 (`[[8, 3, 2]]` transversal `CCZ`)**:
the signed single-qubit transversal gate `T` on `{0, 3, 5, 6}` and `T†` on `{1, 2, 4, 7}`
(`cc8P_signed`) implements literal `cczGate` on the `[[8, 3, 2]]` colour code. -/
theorem cc8_signed_transversal_ccz :
    IsSingleQubitTransversalP cc8P_signed ∧
    ((phaseGadgetUnitary cc8P_signed : unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ) * cssEncoderMap cc8L cc8S =
      cssEncoderMap cc8L cc8S *
        ((cczGate : unitaryGroup (Fin 3 → Bool) ℂ) :
          Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  refine ⟨isSingleQubitTransversalP_selectorMatrix cc8P_mult, ?_⟩
  have h := (char_transversal_fixed cc8H_ccz cc8P_signed cc8L cc8S cc8_injective).mpr
    cc8_signed_triorthogonal
  rwa [phaseGadgetUnitary_cc8H_ccz, cczGate_inv] at h

/-- Graphical `CliffordS4Eq` version of the signed `[[8, 3, 2]]` transversal `CCZ` identity. -/
theorem cc8_signed_transversal_zx :
    ZXDiagram.CliffordS4Eq
      (ZXDiagram.comp (ZXDiagram.phaseGadgetDiag cc8P_signed (π / 4))
        (ZXDiagram.comp (ZXDiagram.cssEncoderZX cc8L cc8S)
          (ZXDiagram.phaseGadgetDiag cc8H_ccz (π / 4))))
      (ZXDiagram.cssEncoderZX cc8L cc8S) :=
  ZXDiagram.CliffordS4Eq.transversal_push_eq_encoder
    cc8H_ccz cc8P_signed cc8L cc8S cc8_signed_triorthogonal

end Papers.arxiv_2404_07828
