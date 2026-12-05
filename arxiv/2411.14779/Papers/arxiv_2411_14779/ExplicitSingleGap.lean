module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfei Jin, Liming Ma, Chaoping Xing,
   Haiyan Zhou, "New Families of Non-Reed–Solomon MDS Codes", arXiv:2411.14779,
   https://arxiv.org/abs/2411.14779, DOI: https://doi.org/10.1109/tit.2025.3647222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerBasis
public import Papers.arxiv_2411_14779.Framework

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Explicit Non-Reed–Solomon MDS Codes with a Single Exponent Gap

This module formalizes Section 5 and Main Theorem 2 of
`main.tex` — explicit constructions of `[n, k]` non-Reed–Solomon
MDS evaluation codes `C(T, I)` for the single-gap exponent set `I = {0, 1, ..., k - 2, k}`
(`puncturedInterval k 1`).

## Main declarations

* `proposition_4_3`, `counterexample_prop_4_3_zmod_eleven`: nonzero `k`-subset sum criterion for
  `C(T, puncturedInterval k 1)` and the concrete `[6, 3]_11` boundary check
  `T = {1, 2, 4, 7, 9, 10}` showing `dim C^{\star 2} = 5` at `n = 2 * k` when `∑ a ∈ T, a = 0`.
* `corollary_4_4`: prime-field interval construction `T = {0, 1, ..., n - 1} ⊆ ZMod p` for
  `3 ≤ k ≤ n / 2` and `k * n < p + k * (k + 1) / 2`.
* `proposition_4_5`, `exists_extension_nonRS_MDS_of_no_weight_k`, `corollary_4_6`: parity-check
  extension construction lifting an `[n, n - r, d ≥ 3]_q` code with `A_k = 0` (in particular
  `d = k + 1`) to a `q^r`-ary `[n, k]` non-RS MDS code.
* `example_4_7`, `example_4_8_1`, `example_4_8_2`, `example_4_8_3`, `example_4_8_4`,
  `example_4_9`, `example_4_10`, `corollary_4_11`: parameter deductions for BCH, code-table, and
  extended Hamming codes, plus the unconditional binary-extension construction of `[2^r, k]`
  non-RS MDS codes over `𝔽_{2^{r+1}}` for odd `3 ≤ k ≤ 2^{r-1}`.
* `theorem_4_12`: affine hyperplane construction `α = 1 + ∑_{j=1}^{m-1} a_j ζ^j` of length
  `n ≤ p^{m-1}` when `p ∤ k`.
* `hasAvoidedSubsetSum`, `rothLempelMaxLen`, `zeroAvoidedMaxLen`,
  `zeroAvoidedMaxLen_le_rothLempelMaxLen`, `lemma_4_13`, `theorem_4_14_part1`,
  `theorem_4_14_part2`, `theorem_4_14`: Roth–Lempel equivalence `T(k, q) = R(k, q)` for `p ∤ k`
  and characteristic-2 constructions of `[2^{m-1} + 1, 3]` and `[2^{m-1}, k]` non-RS MDS codes.
* `theorem_4_15`, `main_theorem_2`, `main_theorem_2_linearCode`: multi-layer affine construction
  for odd prime characteristic and unified explicit construction for Main Theorem 2.

## Source correspondence

Corresponds to `main.tex`:
* Main Theorem 2 (`\label{main:2}`, lines 318–324): `main_theorem_2`, `main_theorem_2_linearCode`.
* Subsection 5.1 (`\label{sec:5.1}`, Proposition 4.3 `\label{prop:4.3,eq:3}`, lines 593–611;
  Corollary 4.4 `\label{cor:4.4}`, lines 618–628): `proposition_4_3`,
  `counterexample_prop_4_3_zmod_eleven`, `corollary_4_4`.
* Subsection 5.1.1 (`\label{prop:4.5}`–`\label{cor:4.11}`, lines 639–729): `proposition_4_5`,
  `exists_extension_nonRS_MDS_of_no_weight_k`, `corollary_4_6`, `example_4_7`, `example_4_8_1`–
  `example_4_8_4`, `example_4_9`, `example_4_10`, `corollary_4_11`.
* Subsection 5.1.2 (`\label{thm:4.12}`–`\label{thm:4.15}`, lines 738–810): `theorem_4_12`,
  `hasAvoidedSubsetSum`, `rothLempelMaxLen`, `zeroAvoidedMaxLen`, `lemma_4_13`, `theorem_4_14`,
  `theorem_4_15`.
-/

public section
noncomputable section

open Polynomial TauCeti CodingTheory
open scoped Matrix Pointwise

namespace Papers.arxiv_2411_14779

/-! ### Proposition 4.3 and Corollary 4.4: Nonzero `k`-Subset Sums and Prime-Field Intervals -/

section SubsetSumAndPrimeField

/-- **Proposition 4.3**: for `3 ≤ k ≤ n / 2` and `T : Finset F` of cardinality `n` whose
`k`-element subsets all have nonzero sum, `finsetMonomialEvalCode T (puncturedInterval k 1)` has
dimension `k`, is MDS, and is not equivalent to a Reed–Solomon code whenever `2 * k < n` or
`∑ a ∈ T, a ≠ 0`. -/
theorem proposition_4_3 {F : Type*} [Field F] [DecidableEq F]
    {T : Finset F} {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hT : T.card = n)
    (hsum : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0)
    (hsq_cond : 2 * k < n ∨ ∑ a ∈ T, a ≠ 0) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  refine not_isEquivalentReedSolomon_finsetMonomialEvalCode_puncturedInterval
    hk3 hkn le_rfl (by omega) hT
    (fun A hA ↦ (finsetEsymm_one A).symm ▸ hsum A hA) ?_
  rcases hsq_cond with hlt | hTsum
  · exact Or.inl hlt
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hTsum⟩))

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete `[6, 3]_11` boundary check for Proposition 4.3: for `T = {1, 2, 4, 7, 9, 10}` over
`ZMod 11`, every `3`-subset sum is nonzero so `C(T, {0, 1, 3})` is MDS, while `∑ a ∈ T, a = 0` at
`n = 2 * k = 6` forces `dim C^{\star 2} = 5 < 6`. -/
theorem counterexample_prop_4_3_zmod_eleven :
    let T : Finset (ZMod 11) := {1, 2, 4, 7, 9, 10}
    T.card = 6 ∧
      (∀ A ∈ T.powersetCard 3, ∑ a ∈ A, a ≠ 0) ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 1)) ∧
      ∑ a ∈ T, a = 0 ∧
      Module.finrank (ZMod 11) ↥((finsetMonomialEvalCode T (puncturedInterval 3 1)) ^ 2) = 5 := by
  dsimp only
  let S : Finset ℕ := {1, 2, 4, 7, 9, 10}
  have hScard : S.card = 6 := by decide
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod 11) S := by
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    fin_cases ha <;> fin_cases hb <;> first | rfl | exact absurd hab (by decide)
  let T : Finset (ZMod 11) := S.image (Nat.cast : ℕ → ZMod 11)
  have hTeq : ({1, 2, 4, 7, 9, 10} : Finset (ZMod 11)) = T := by
    simp [T, S, Finset.image_insert]
  have hTcard : T.card = 6 := (Finset.card_image_of_injOn hinj).trans hScard
  have hSsum : ∀ B ∈ S.powersetCard 3, (∑ b ∈ B, b) % 11 ≠ 0 := by decide
  have hsum : ∀ A ∈ T.powersetCard 3, ∑ a ∈ A, a ≠ 0 := by
    intro A hA hA0
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨B, hBsub, rfl⟩ := Finset.subset_image_iff.mp hAsub
    have hBcard : B.card = 3 := by
      rwa [Finset.card_image_of_injOn (hinj.mono hBsub)] at hAcard
    have hBmem : B ∈ S.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩
    rw [Finset.sum_image (hinj.mono hBsub), ← Nat.cast_sum, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero] at hA0
    exact hSsum B hBmem hA0
  have hTsum : ∑ a ∈ T, a = 0 := by
    rw [Finset.sum_image hinj, ← Nat.cast_sum]
    decide
  have hMDS : IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 1)) :=
    (isMDS_finsetMonomialEvalCode_puncturedInterval (by decide) (by decide) (by decide) hTcard
      (fun A hA ↦ (finsetEsymm_one A).symm ▸ hsum A hA)).2
  have hnot_le6 : ¬ (6 ≤ Module.finrank (ZMod 11)
      ↥((finsetMonomialEvalCode T (puncturedInterval 3 1)) ^ 2)) := by
    rw [two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff
      (k := 3) (r := 1) (by decide) (by decide) (by decide) (hTcard ▸ by decide)]
    simp [hTcard, hTsum]
  have hge5 : 5 ≤ Module.finrank (ZMod 11)
      ↥((finsetMonomialEvalCode T (puncturedInterval 3 1)) ^ 2) := by
    rw [finsetMonomialEvalCode_sq]
    have hsub : Finset.range 5 ⊆ puncturedInterval 3 1 + puncturedInterval 3 1 := by
      rw [puncturedInterval_one]; decide
    have hdim5 : Module.finrank (ZMod 11) (finsetMonomialEvalCode T (Finset.range 5)) = 5 :=
      (finrank_finsetMonomialEvalCode_of_lt_card fun i hi ↦ by
        rw [hTcard]; exact (Finset.mem_range.mp hi).trans (by decide)).trans (Finset.card_range 5)
    exact hdim5.symm.le.trans (Submodule.finrank_mono (finsetMonomialEvalCode_mono T hsub))
  rw [hTeq]
  exact ⟨hTcard, hsum, hMDS, hTsum, by omega⟩

private lemma sum_range_id_le_of_card_eq {B : Finset ℕ} {k : ℕ} (hB : B.card = k) :
    ∑ i ∈ Finset.range k, i ≤ ∑ b ∈ B, b := by
  let e : Fin k ↪o ℕ := B.orderEmbOfFin hB
  have hsum_e : ∑ i : Fin k, e i = ∑ b ∈ B, b := by
    calc ∑ i : Fin k, e i = ∑ b ∈ Finset.univ.map e.toEmbedding, b :=
          (Finset.sum_map Finset.univ e.toEmbedding id).symm
      _ = ∑ b ∈ B, b := by rw [B.map_orderEmbOfFin_univ hB]
  have hle : ∀ i : Fin k, (i : ℕ) ≤ e i := by
    cases k with
    | zero => intro i; exact Fin.elim0 i
    | succ m =>
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : e j.castSucc < e j.succ := e.strictMono Fin.castSucc_lt_succ
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
  rw [← Fin.sum_univ_eq_sum_range, ← hsum_e]
  exact Finset.sum_le_sum fun i _ ↦ hle i

private lemma two_mul_sum_range_id (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ k => simp; ring

private lemma nat_subset_sum_bounds {B : Finset ℕ} {n k : ℕ}
    (hBsub : B ⊆ Finset.range n) (hBcard : B.card = k) :
    k * (k - 1) ≤ 2 * ∑ b ∈ B, b ∧ 2 * ∑ b ∈ B, b + k * (k + 1) ≤ 2 * k * n := by
  have hlo : k * (k - 1) ≤ 2 * ∑ b ∈ B, b := by
    rw [← two_mul_sum_range_id k]
    exact Nat.mul_le_mul_left 2 (sum_range_id_le_of_card_eq hBcard)
  let f : ℕ → ℕ := fun b ↦ n - 1 - b
  have hinj : Set.InjOn f B := fun a ha b hb hab ↦ by
    have ha' := Finset.mem_range.mp (hBsub ha)
    have hb' := Finset.mem_range.mp (hBsub hb)
    dsimp [f] at hab
    omega
  have hB'card : (B.image f).card = k := (Finset.card_image_of_injOn hinj).trans hBcard
  have hsum_img : ∑ b' ∈ B.image f, b' = ∑ b ∈ B, f b := Finset.sum_image hinj
  have hhi_ref : k * (k - 1) ≤ 2 * ∑ b ∈ B, f b := by
    rw [← two_mul_sum_range_id k, ← hsum_img]
    exact Nat.mul_le_mul_left 2 (sum_range_id_le_of_card_eq hB'card)
  have hpair : ∑ b ∈ B, f b + ∑ b ∈ B, b = k * (n - 1) := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∑ b ∈ B, (f b + b) = ∑ _ ∈ B, (n - 1) :=
      Finset.sum_congr rfl fun b hb ↦ by
        have hb' := Finset.mem_range.mp (hBsub hb)
        dsimp [f]
        omega
    rw [hconst, Finset.sum_const, hBcard, smul_eq_mul]
  have hkn_eq : 2 * (k * (n - 1)) + 2 * k = 2 * k * n := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (hBcard.symm ▸ hkpos)
      have hb_lt := Finset.mem_range.mp (hBsub hb)
      have hn1 : 1 ≤ n := by omega
      calc 2 * (k * (n - 1)) + 2 * k = 2 * k * (n - 1 + 1) := by ring
        _ = 2 * k * n := by rw [Nat.sub_add_cancel hn1]
  have hkk : 2 * k + k * (k - 1) = k * (k + 1) := by
    cases k with
    | zero => rfl
    | succ k => rw [Nat.add_sub_cancel]; ring
  refine ⟨hlo, ?_⟩
  omega

/-- **Corollary 4.4**: over a prime field `ZMod p`, if `3 ≤ k`, `2 * k ≤ n`, and
`k * n < p + k * (k + 1) / 2`, then `T = {0, 1, ..., n - 1} ⊆ ZMod p` has cardinality `n` and
`finsetMonomialEvalCode T (puncturedInterval k 1)` is a `ZMod p`-ary `[n, k]` non-RS MDS code. -/
theorem corollary_4_4 {p n k : ℕ} [Fact (Nat.Prime p)] (hk3 : 3 ≤ k) (h2k : 2 * k ≤ n)
    (hkn_ub : k * n < p + k * (k + 1) / 2) :
    let T : Finset (ZMod p) := (Finset.range n).image (Nat.cast : ℕ → ZMod p)
    T.card = n ∧
      Module.finrank (ZMod p) (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  dsimp only
  have h2kn_lt : 2 * (k * n) < 2 * p + k * (k + 1) := by omega
  have hkk_le : k * (k + 1) ≤ k * n := Nat.mul_le_mul_left k (by omega)
  have hkn_lt_2p : k * n < 2 * p := by omega
  have h3n_le : 3 * n ≤ k * n := Nat.mul_le_mul_right n hk3
  have hnp : n < p := by omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range n) := by
    intro a ha b hb hab
    have hap : a < p := (Finset.mem_range.mp ha).trans hnp
    have hbp : b < p := (Finset.mem_range.mp hb).trans hnp
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] at hval
  let T : Finset (ZMod p) := (Finset.range n).image (Nat.cast : ℕ → ZMod p)
  have hTcard : T.card = n := (Finset.card_image_of_injOn hinj).trans (Finset.card_range n)
  have hsum : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
    intro A hA
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨B, hBsub, rfl⟩ := Finset.subset_image_iff.mp hAsub
    have hBcard : B.card = k := by
      rwa [Finset.card_image_of_injOn (hinj.mono hBsub)] at hAcard
    rw [Finset.sum_image (hinj.mono hBsub), ← Nat.cast_sum, Ne, ZMod.natCast_eq_zero_iff]
    obtain ⟨hlo, hhi⟩ := nat_subset_sum_bounds hBsub hBcard
    have hk1 : 2 ≤ k - 1 := by omega
    have hk_pos : 2 ≤ k * (k - 1) := by nlinarith
    have hpos : 0 < ∑ b ∈ B, b := by omega
    have h2kn_assoc : 2 * (k * n) = 2 * k * n := by ring
    have hlt_p : ∑ b ∈ B, b < p := by omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt_p
  have hsq_cond : 2 * k < n ∨ ∑ a ∈ T, a ≠ 0 := by
    by_cases hlt : 2 * k < n
    · exact Or.inl hlt
    · right
      have hn_eq : n = 2 * k := by omega
      rw [Finset.sum_image hinj, ← Nat.cast_sum, Ne, ZMod.natCast_eq_zero_iff]
      have h2sum : 2 * ∑ b ∈ Finset.range n, b = 2 * (k * (2 * k - 1)) := by
        rw [two_mul_sum_range_id n, hn_eq]
        ring
      have hsum_eq : ∑ b ∈ Finset.range n, b = k * (2 * k - 1) := by omega
      rw [hsum_eq, (Fact.out : Nat.Prime p).dvd_mul, not_or]
      refine ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  obtain ⟨hdim, hMDS, hnonRS⟩ :=
    proposition_4_3 hk3 (by omega) hTcard hsum hsq_cond
  exact ⟨hTcard, hdim, hMDS, hnonRS⟩

end SubsetSumAndPrimeField

/-! ### Proposition 4.5, Corollary 4.6, Examples 4.7–4.10, and Corollary 4.11 -/

section ParityCheckExtension

private lemma norm_le_of_le_hammingMinDist {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {C : LinearCode F (Fin n)} (hd : d ≤ (C : Set (Fin n → F)).hammingMinDist)
    {c : Fin n → F} (hc : c ∈ C) (hc0 : c ≠ 0) : d ≤ hammingNorm c :=
  hd.trans ((Set.hammingMinDist_le hc C.zero_mem hc0).trans_eq (hammingDist_zero_right c))

private lemma exists_parityCheck_fin {F : Type*} [Field F] {n r : ℕ} (hrn : r ≤ n)
    {C : LinearCode F (Fin n)} (hCdim : Module.finrank F C = n - r) :
    ∃ H : Matrix (Fin r) (Fin n) F, C.IsParityCheckMatrix H := by
  obtain ⟨H₀, hH₀, -⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
  have hdim_eq : Fintype.card (Fin n) - Module.finrank F C = r := by
    rw [Fintype.card_fin, hCdim]; omega
  let e : Fin r ≃ Fin (Fintype.card (Fin n) - Module.finrank F C) := finCongr hdim_eq.symm
  let H : Matrix (Fin r) (Fin n) F := Matrix.of fun i j ↦ H₀ (e i) j
  refine ⟨H, ?_⟩
  rw [LinearCode.isParityCheckMatrix_def] at hH₀ ⊢
  ext c
  rw [← hH₀, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro hc
    ext i
    have hi := congrFun hc (e.symm i)
    simpa [H, Matrix.mulVec_apply, dotProduct] using hi
  · intro hc
    ext i₀
    have hi := congrFun hc (e i₀)
    simpa [H, Matrix.mulVec_apply, dotProduct] using hi

/-- **Proposition 4.5**: given an `[n, n - r, d ≥ 3]` linear code `C` over `F` with no codeword of
Hamming weight `k` (`3 ≤ k ≤ n / 2`) and an extension field `E` of degree `r` over `F`, expanding
the columns of a parity-check matrix of `C` in an `F`-basis of `E` yields an `n`-element subset
`T : Finset E` whose `k`-subset sums are all nonzero, so `finsetMonomialEvalCode T
(puncturedInterval k 1)` is an `E`-ary `[n, k]` non-RS MDS code whenever `2 * k < n` or
`∑ a ∈ T, a ≠ 0`. -/
theorem proposition_4_5 {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E]
    {n k r : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hrn : r ≤ n)
    {C : LinearCode F (Fin n)} (hCdim : Module.finrank F C = n - r)
    (hd3 : 3 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hAk : ∀ c ∈ C, hammingNorm c ≠ k)
    (hEr : Module.finrank F E = r) :
    ∃ T : Finset E, T.card = n ∧
      (∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0) ∧
      ((2 * k < n ∨ ∑ a ∈ T, a ≠ 0) →
        Module.finrank E (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
          IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
          ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1))) := by
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hfin : Module.finrank F C = Module.finrank F (Fin n → F) := by
      rw [hCdim, Module.finrank_fin_fun]; omega
    have htop : C = ⊤ := Submodule.eq_top_of_finrank_eq hfin
    have hd1 : (C : Set (Fin n → F)).hammingMinDist = 1 := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [htop, TauCeti.hammingMinDist_top]
    omega
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F E)
  obtain ⟨H, hH⟩ := exists_parityCheck_fin hrn hCdim
  rw [LinearCode.isParityCheckMatrix_def] at hH
  let b : Module.Basis (Fin r) F E := Module.finBasisOfFinrankEq F E hEr
  let φ : Fin n → E := fun j ↦ ∑ i : Fin r, H i j • b i
  have hlin : ∀ c : Fin n → F, ∑ j : Fin n, c j • φ j = 0 ↔ c ∈ C := by
    intro c
    have hswap : ∑ j : Fin n, c j • φ j = ∑ i : Fin r, (∑ j : Fin n, c j * H i j) • b i := by
      calc ∑ j : Fin n, c j • φ j
          = ∑ j : Fin n, ∑ i : Fin r, (c j * H i j) • b i := by
            simp only [φ, Finset.smul_sum, smul_smul]
        _ = ∑ i : Fin r, ∑ j : Fin n, (c j * H i j) • b i := Finset.sum_comm
        _ = ∑ i : Fin r, (∑ j : Fin n, c j * H i j) • b i := by
            simp only [Finset.sum_smul]
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun i ↦ ∑ j : Fin n, c j * H i j)
    rw [hswap]
    refine ⟨fun h0 ↦ ?_, fun hc ↦ ?_⟩
    · rw [← hH, Matrix.mem_checkedBy_iff]
      ext i
      have hi := hli h0 i
      simpa [Matrix.mulVec_apply, dotProduct, mul_comm] using hi
    · rw [← hH, Matrix.mem_checkedBy_iff] at hc
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hi := congrFun hc i
        have hsum0 : ∑ j : Fin n, c j * H i j = 0 := by
          simpa [Matrix.mulVec_apply, dotProduct, mul_comm] using hi
        rw [hsum0, zero_smul]
  have hinj : Function.Injective φ := by
    intro j₁ j₂ hφ
    by_contra hne
    let c : Fin n → F := Pi.single j₁ 1 - Pi.single j₂ 1
    have hsum0 : ∑ j : Fin n, c j • φ j = 0 := by
      simp [c, sub_smul, hφ]
    have hcC : c ∈ C := (hlin c).mp hsum0
    have hc0 : c ≠ 0 := by
      intro h0
      have := congrFun h0 j₁
      simp [c, hne] at this
    have hwt_le : hammingNorm c ≤ 2 := by
      rw [hammingNorm]
      have hsub : Finset.univ.filter (fun j ↦ c j ≠ 0) ⊆ ({j₁, j₂} : Finset (Fin n)) := by
        intro j hj
        have hcj := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        simp [c, hnot.1, hnot.2] at hcj
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hwt_ge := norm_le_of_le_hammingMinDist hd3 hcC hc0
    omega
  let T : Finset E := Finset.univ.image φ
  have hTcard : T.card = n := (Finset.card_image_of_injective _ hinj).trans (Finset.card_fin n)
  have hsum : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
    intro A hA hA0
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨B, -, rfl⟩ := Finset.subset_image_iff.mp hAsub
    have hBcard : B.card = k := by
      rwa [Finset.card_image_of_injective _ hinj] at hAcard
    let c : Fin n → F := fun j ↦ if j ∈ B then 1 else 0
    have hsum_img : ∑ a ∈ B.image φ, a = ∑ j ∈ B, φ j := Finset.sum_image hinj.injOn
    have hsum_c : ∑ j : Fin n, c j • φ j = 0 := by
      have : ∑ j : Fin n, c j • φ j = ∑ j ∈ B, φ j := by simp [c]
      rw [this, ← hsum_img, hA0]
    have hcC : c ∈ C := (hlin c).mp hsum_c
    have hwt : hammingNorm c = k := by
      have hsupp : Finset.univ.filter (fun j ↦ c j ≠ 0) = B := by
        ext j
        simp [c]
      rw [hammingNorm, hsupp, hBcard]
    exact hAk c hcC hwt
  exact ⟨T, hTcard, hsum, fun hsq ↦ proposition_4_3 hk3 hkn hTcard hsum hsq⟩

/-- Pure-existence form of Proposition 4.5 over a finite field `F` when `2 * k < n`: constructs the
degree-`r` extension `E` automatically and produces an `E`-ary `[n, k]` non-RS MDS code. -/
theorem exists_extension_nonRS_MDS_of_no_weight_k {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {n k r : ℕ} (hk3 : 3 ≤ k) (h2k : 2 * k < n) (hrn : r ≤ n)
    {C : LinearCode F (Fin n)} (hCdim : Module.finrank F C = n - r)
    (hd3 : 3 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hAk : ∀ c ∈ C, hammingNorm c ≠ k) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra F E),
      Module.finrank F E = r ∧
      ∃ D : LinearCode E (Fin n),
        Module.finrank E D = k ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hchar, m, hp, _⟩ := FiniteField.card' F
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Algebra (ZMod p) F := ZMod.algebra F p
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hfin : Module.finrank F C = Module.finrank F (Fin n → F) := by
      rw [hCdim, Module.finrank_fin_fun]; omega
    have htop : C = ⊤ := Submodule.eq_top_of_finrank_eq hfin
    have hd1 : (C : Set (Fin n → F)).hammingMinDist = 1 := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [htop, TauCeti.hammingMinDist_top]
    omega
  have : NeZero r := ⟨by omega⟩
  let E := FiniteField.Extension F p r
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.decEq E
  have hEr : Module.finrank F E = r := FiniteField.finrank_extension F p r
  obtain ⟨T, hTcard, -, hcode⟩ :=
    proposition_4_5 (E := E) hk3 (by omega) hrn hCdim hd3 hAk hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl h2k)
  obtain ⟨D, hDdim, hDMDS, hDnonRS⟩ :=
    exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    hEr, D, hDdim, hDMDS, hDnonRS⟩

/-- **Corollary 4.6**: if there exists an `[n, n - r, k + 1]` linear code `C` over `F`
(`3 ≤ k ≤ n / 2`, `r ≤ n`) and `Module.finrank F E = r`, then `C` has no weight-`k` codewords and
minimum distance `k + 1 ≥ 4 ≥ 3`, yielding an `E`-ary `[n, k]` non-RS MDS code whenever `2 * k < n`
or `∑ a ∈ T, a ≠ 0`. -/
theorem corollary_4_6 {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E]
    {n k r : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hrn : r ≤ n)
    {C : LinearCode F (Fin n)} (hCdim : Module.finrank F C = n - r)
    (hdk : (C : Set (Fin n → F)).hammingMinDist = k + 1)
    (hEr : Module.finrank F E = r) :
    ∃ T : Finset E, T.card = n ∧
      (∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0) ∧
      ((2 * k < n ∨ ∑ a ∈ T, a ≠ 0) →
        Module.finrank E (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
          IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
          ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1))) := by
  refine proposition_4_5 hk3 hkn hrn hCdim (by omega) (fun c hc hwt ↦ ?_) hEr
  by_cases hc0 : c = 0
  · subst hc0; simp at hwt; omega
  · have hge := norm_le_of_le_hammingMinDist (le_of_eq hdk.symm) hc hc0
    omega

/-- **Example 4.7**: a `2^m`-ary `[2^m - 1, 2^m - 1 - m * t, 2 * t + 1]` BCH code (`2 ≤ t`,
`4 * t ≤ 2^m - 1`, `m * t ≤ 2^m - 1`) yields a `2^{m*t}`-ary `[2^m - 1, 2 * t]` non-RS MDS code. -/
theorem example_4_7 {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E]
    {m t : ℕ} (ht2 : 2 ≤ t) (h4t : 4 * t ≤ 2 ^ m - 1) (hmt : m * t ≤ 2 ^ m - 1)
    {C : LinearCode F (Fin (2 ^ m - 1))}
    (hCdim : Module.finrank F C = 2 ^ m - 1 - m * t)
    (hd : (C : Set (Fin (2 ^ m - 1) → F)).hammingMinDist = 2 * t + 1)
    (hEr : Module.finrank F E = m * t) :
    ∃ D : LinearCode E (Fin (2 ^ m - 1)),
      Module.finrank E D = 2 * t ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : 2 ^ m - 1 = 0 := by simp [show m = 0 by omega]
    omega
  have hodd_len : (2 ^ m - 1) % 2 = 1 := by
    have hp2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  have hlt : 2 * (2 * t) < 2 ^ m - 1 := by omega
  obtain ⟨T, hTcard, -, hcode⟩ :=
    corollary_4_6 (by omega) (by omega) hmt hCdim hd hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl hlt)
  exact exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS

/-- **Example 4.8 (1)**: a binary `[256, 240, 5]_2` linear code yields a `2^16`-ary `[256, 4]`
non-RS MDS code. -/
theorem example_4_8_1 {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod 2) E]
    {C : LinearCode (ZMod 2) (Fin 256)}
    (hCdim : Module.finrank (ZMod 2) C = 240)
    (hd : (C : Set (Fin 256 → ZMod 2)).hammingMinDist = 5)
    (hEr : Module.finrank (ZMod 2) E = 16) :
    ∃ D : LinearCode E (Fin 256),
      Module.finrank E D = 4 ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  obtain ⟨T, hTcard, -, hcode⟩ :=
    corollary_4_6 (by decide) (by decide) (by decide) hCdim hd hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl (by decide))
  exact exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS

/-- **Example 4.8 (2)**: a binary `[256, 232, 7]_2` linear code yields a `2^24`-ary `[256, 6]`
non-RS MDS code. -/
theorem example_4_8_2 {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod 2) E]
    {C : LinearCode (ZMod 2) (Fin 256)}
    (hCdim : Module.finrank (ZMod 2) C = 232)
    (hd : (C : Set (Fin 256 → ZMod 2)).hammingMinDist = 7)
    (hEr : Module.finrank (ZMod 2) E = 24) :
    ∃ D : LinearCode E (Fin 256),
      Module.finrank E D = 6 ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  obtain ⟨T, hTcard, -, hcode⟩ :=
    corollary_4_6 (by decide) (by decide) (by decide) hCdim hd hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl (by decide))
  exact exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS

/-- **Example 4.8 (3)**: a ternary `[243, 235, 4]_3` linear code yields a `3^8`-ary `[243, 3]`
non-RS MDS code. -/
theorem example_4_8_3 {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod 3) E]
    {C : LinearCode (ZMod 3) (Fin 243)}
    (hCdim : Module.finrank (ZMod 3) C = 235)
    (hd : (C : Set (Fin 243 → ZMod 3)).hammingMinDist = 4)
    (hEr : Module.finrank (ZMod 3) E = 8) :
    ∃ D : LinearCode E (Fin 243),
      Module.finrank E D = 3 ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  obtain ⟨T, hTcard, -, hcode⟩ :=
    corollary_4_6 (by decide) (by decide) (by decide) hCdim hd hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl (by decide))
  exact exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS

/-- **Example 4.8 (4)**: a ternary `[243, 223, 7]_3` linear code yields a `3^20`-ary `[243, 6]`
non-RS MDS code. -/
theorem example_4_8_4 {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod 3) E]
    {C : LinearCode (ZMod 3) (Fin 243)}
    (hCdim : Module.finrank (ZMod 3) C = 223)
    (hd : (C : Set (Fin 243 → ZMod 3)).hammingMinDist = 7)
    (hEr : Module.finrank (ZMod 3) E = 20) :
    ∃ D : LinearCode E (Fin 243),
      Module.finrank E D = 6 ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  obtain ⟨T, hTcard, -, hcode⟩ :=
    corollary_4_6 (by decide) (by decide) (by decide) hCdim hd hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl (by decide))
  exact exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS

/-- **Example 4.9**: for `3 ≤ r`, the extended binary Hamming code `[2^r, 2^r - 1 - r, 4]_2`
yields a `2^{r+1}`-ary `[2^r, 3]` non-RS MDS code via Corollary 4.6. -/
theorem example_4_9 {E : Type*} [Field E] [DecidableEq E] [Algebra (ZMod 2) E]
    {r : ℕ} (hr : 3 ≤ r)
    {C : LinearCode (ZMod 2) (Fin (2 ^ r))}
    (hCdim : Module.finrank (ZMod 2) C = 2 ^ r - (r + 1))
    (hd : (C : Set (Fin (2 ^ r) → ZMod 2)).hammingMinDist = 4)
    (hEr : Module.finrank (ZMod 2) E = r + 1) :
    ∃ D : LinearCode E (Fin (2 ^ r)),
      Module.finrank E D = 3 ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  have h8 : 8 ≤ 2 ^ r := Nat.pow_le_pow_right (n := 2) (by decide) hr
  have hr_le : r + 1 ≤ 2 ^ r := by
    clear hCdim hd C h8 hEr
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r _ ih =>
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      calc r + 1 + 1 ≤ 2 ^ r + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ r + 2 ^ r := Nat.add_le_add_left hpos (2 ^ r)
        _ = 2 ^ r * 2 := (Nat.mul_two (2 ^ r)).symm
        _ = 2 ^ (r + 1) := (pow_succ 2 r).symm
  have hlt : 2 * 3 < 2 ^ r := by omega
  obtain ⟨T, hTcard, -, hcode⟩ :=
    corollary_4_6 (n := 2 ^ r) (k := 3) (r := r + 1) le_rfl (by omega) hr_le hCdim hd hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl hlt)
  exact exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS

private lemma geom_sum_mul_sub_one (q r : ℕ) (hq : 1 ≤ q) :
    (q - 1) * ∑ i ∈ Finset.range r, q ^ i = q ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have hq_pow : 1 ≤ q ^ r := Nat.one_le_pow r q hq
    have hq_le : q ^ r ≤ q * q ^ r := Nat.le_mul_of_pos_left _ hq
    calc q ^ r - 1 + (q - 1) * q ^ r
        = q ^ r - 1 + (q * q ^ r - 1 * q ^ r) := by rw [Nat.sub_mul]
      _ = q * q ^ r - 1 := by omega
      _ = q ^ (r + 1) - 1 := by rw [pow_succ']

/-- **Example 4.10**: for `2 ≤ q` and `3 ≤ r`, a `q`-ary extended Hamming code
`[(q^r - 1)/(q - 1) + 1, (q^r - 1)/(q - 1) - r, 4]_q` yields a `q^{r+1}`-ary `[n, 3]` non-RS MDS
code of length `n = (q^r - 1)/(q - 1) + 1 ≥ q^{r-1}`. -/
theorem example_4_10 {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [DecidableEq E] [Algebra F E]
    {q r : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r)
    {C : LinearCode F (Fin ((q ^ r - 1) / (q - 1) + 1))}
    (hCdim : Module.finrank F C = (q ^ r - 1) / (q - 1) + 1 - (r + 1))
    (hd : (C : Set (Fin ((q ^ r - 1) / (q - 1) + 1) → F)).hammingMinDist = 4)
    (hEr : Module.finrank F E = r + 1) :
    q ^ (r - 1) ≤ (q ^ r - 1) / (q - 1) + 1 ∧
      ∃ D : LinearCode E (Fin ((q ^ r - 1) / (q - 1) + 1)),
        Module.finrank E D = 3 ∧ IsMDS D ∧ ¬ IsEquivalentReedSolomon D := by
  have hgeom : (q ^ r - 1) / (q - 1) = ∑ i ∈ Finset.range r, q ^ i := by
    rw [← geom_sum_mul_sub_one q r (by omega),
      Nat.mul_div_cancel_left (∑ i ∈ Finset.range r, q ^ i) (by omega : 0 < q - 1)]
  have hsum_ge : r + q ^ (r - 1) ≤ ∑ i ∈ Finset.range r, q ^ i := by
    have hr_eq : r = (r - 1) + 1 := by omega
    have hsplit : ∑ i ∈ Finset.range r, q ^ i =
        q ^ (r - 1) + ∑ i ∈ Finset.range (r - 1), q ^ i := by
      conv_lhs => rw [hr_eq]
      rw [Finset.sum_range_succ, add_comm]
    rw [hsplit]
    have hlow : r ≤ ∑ i ∈ Finset.range (r - 1), q ^ i := by
      have hr1_eq : r - 1 = (r - 2) + 1 := by omega
      have hsplit1 : ∑ i ∈ Finset.range (r - 1), q ^ i =
          1 + ∑ i ∈ Finset.Ico 1 (r - 1), q ^ i := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega)]
        simp
      have hico : 2 * (r - 2) ≤ ∑ i ∈ Finset.Ico 1 (r - 1), q ^ i := by
        calc 2 * (r - 2) = ∑ _ ∈ Finset.Ico 1 (r - 1), 2 := by
              rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega
          _ ≤ ∑ i ∈ Finset.Ico 1 (r - 1), q ^ i := Finset.sum_le_sum fun i hi ↦ by
              have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
              calc 2 ≤ q := hq
                _ = q ^ 1 := (pow_one q).symm
                _ ≤ q ^ i := Nat.pow_le_pow_right (by omega) hi1
      omega
    omega
  have h4 : (2 : ℕ) ^ 2 = 4 := by decide
  have hq_pow : 4 ≤ q ^ (r - 1) := by
    calc 4 = 2 ^ 2 := h4.symm
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      _ ≤ q ^ (r - 1) := Nat.pow_le_pow_left hq (r - 1)
  have hlen_ge : r + q ^ (r - 1) + 1 ≤ (q ^ r - 1) / (q - 1) + 1 := by omega
  have hlt : 2 * 3 < (q ^ r - 1) / (q - 1) + 1 := by omega
  obtain ⟨T, hTcard, -, hcode⟩ :=
    corollary_4_6 le_rfl (by omega) (by omega) hCdim hd hEr
  obtain ⟨hdim, hMDS, hnonRS⟩ := hcode (Or.inl hlt)
  exact ⟨by omega, exists_finLinearCode_of_finsetMonomialEvalCode hTcard hdim hMDS hnonRS⟩

/-- **Corollary 4.11** (unconditional construction): for `3 ≤ r`, any finite field `F` of
cardinality `2^(r + 1)`, and any odd integer `k` with `3 ≤ k ≤ 2^(r - 1)`, there exists an
`F`-ary `[2^r, k]` non-RS MDS code. -/
theorem corollary_4_11 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r k : ℕ} (hr : 3 ≤ r) (hF : Fintype.card F = 2 ^ (r + 1))
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkr : k ≤ 2 ^ (r - 1)) :
    ∃ T : Finset F, T.card = 2 ^ r ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  have : CharP F 2 := by
    obtain ⟨p, hchar, m, hp, hcard⟩ := FiniteField.card' F
    have hdvd : p ∣ 2 ^ (r + 1) := hF ▸ hcard ▸ dvd_pow_self p (PNat.ne_zero m)
    have hp2 : p = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
    rwa [hp2] at hchar
  have : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hdim : Module.finrank (ZMod 2) F = r + 1 := by
    apply Nat.pow_right_injective (by omega : 1 < 2)
    dsimp only
    rw [FiniteField.pow_finrank_eq_card 2 F, hF]
  let b : Module.Basis (Fin (r + 1)) (ZMod 2) F := Module.finBasisOfFinrankEq (ZMod 2) F hdim
  let ψ : (Fin r → ZMod 2) → F := fun v ↦ b 0 + ∑ j : Fin r, v j • b j.succ
  have hrepr0 : ∀ v, b.repr (ψ v) 0 = 1 := fun v ↦ by
    simp [ψ, Finsupp.add_apply, Fin.succ_ne_zero]
  have hrepr_succ : ∀ (v : Fin r → ZMod 2) (i : Fin r), b.repr (ψ v) i.succ = v i := fun v i ↦ by
    suffices hsum : (∑ c : Fin r, (Finsupp.single c.succ (v c)) i.succ) = v i by
      simpa [ψ, Finsupp.add_apply] using hsum
    rw [Finset.sum_eq_single (f := fun c : Fin r ↦ (Finsupp.single c.succ (v c)) i.succ) i
      (fun j _ hji ↦ Finsupp.single_eq_of_ne (fun h ↦ hji (Fin.succ_injective _ h.symm)))
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    exact Finsupp.single_eq_same
  have hinj : Function.Injective ψ := fun v₁ v₂ hψ ↦ by
    ext i
    rw [← hrepr_succ v₁ i, hψ, hrepr_succ v₂ i]
  let T : Finset F := (Finset.univ : Finset (Fin r → ZMod 2)).image ψ
  have hTcard : T.card = 2 ^ r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hsum : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
    intro A hA hA0
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have h0 : ∑ a ∈ A, b.repr a 0 = 0 := by
      simpa [map_sum] using congrArg (fun x ↦ b.repr x 0) hA0
    have hall1 : ∀ a ∈ A, b.repr a 0 = 1 := fun a ha ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (hAsub ha)
      exact hrepr0 v
    rw [Finset.sum_congr rfl hall1, Finset.sum_const, hAcard, nsmul_eq_mul, mul_one,
      ZMod.natCast_eq_zero_iff] at h0
    have hmod1 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hmod0 : k % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h0
    omega
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ']
  have h2k_ne : 2 * k ≠ 2 ^ r := by
    intro heq
    have hk_eq : k = 2 ^ (r - 1) := by omega
    have hdvd2 : 2 ∣ k := hk_eq ▸ dvd_pow_self 2 (by omega)
    have hmod1 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hmod0 : k % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd2
    omega
  have h2k_lt : 2 * k < 2 ^ r := by omega
  obtain ⟨hdimC, hMDS, hnonRS⟩ :=
    proposition_4_3 hk3 (by omega) hTcard hsum (Or.inl h2k_lt)
  exact ⟨T, hTcard, hdimC, hMDS, hnonRS⟩

end ParityCheckExtension

/-! ### Theorem 4.12, Lemma 4.13, Theorem 4.14, Theorem 4.15, and Main Theorem 2 -/

section VectorRepresentationsAndMainTheorem2

/-- **Theorem 4.12**: for a prime `p`, a power basis `pb : PowerBasis (ZMod p) F` of dimension `m`,
`3 ≤ k ≤ n / 2`, `n ≤ p^(m - 1)`, and `¬ p ∣ k`, any `n`-element subset `T : Finset F` whose
elements all have constant coordinate `pb.basis.repr α ⟨0, pb.dim_pos⟩ = 1` yields a `[n, k]`
non-RS MDS code `finsetMonomialEvalCode T (puncturedInterval k 1)` whenever `2 * k < n` or
`p ≠ 2`. -/
theorem theorem_4_12 {p m n k : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [DecidableEq F] [Algebra (ZMod p) F]
    (pb : PowerBasis (ZMod p) F) (_hpb : pb.dim = m)
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (_hnm : n ≤ p ^ (m - 1)) (hpk : ¬ p ∣ k)
    {T : Finset F} (hT : T.card = n)
    (hT0 : ∀ α ∈ T, pb.basis.repr α ⟨0, pb.dim_pos⟩ = 1)
    (hsq_cond : 2 * k < n ∨ p ≠ 2) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  have hsum : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
    intro A hA hA0
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have h0 : ∑ a ∈ A, pb.basis.repr a ⟨0, pb.dim_pos⟩ = 0 := by
      simpa [map_sum] using congrArg (fun x ↦ pb.basis.repr x ⟨0, pb.dim_pos⟩) hA0
    rw [Finset.sum_congr rfl (fun a ha ↦ hT0 a (hAsub ha)),
      Finset.sum_const, hAcard, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
    exact hpk h0
  have hsq : 2 * k < n ∨ ∑ a ∈ T, a ≠ 0 := by
    rcases hsq_cond with hlt | hp2
    · exact Or.inl hlt
    · by_cases hlt : 2 * k < n
      · exact Or.inl hlt
      · right
        intro hT0sum
        have hn_eq : n = 2 * k := by omega
        have h0 : ∑ a ∈ T, pb.basis.repr a ⟨0, pb.dim_pos⟩ = 0 := by
          simpa [map_sum] using congrArg (fun x ↦ pb.basis.repr x ⟨0, pb.dim_pos⟩) hT0sum
        rw [Finset.sum_congr rfl hT0, Finset.sum_const, hT, hn_eq, nsmul_eq_mul, mul_one,
          Nat.cast_mul, Nat.cast_ofNat, mul_eq_zero] at h0
        rcases h0 with h2 | hk0
        · rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h2
          exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left
            (Fact.out : Nat.Prime p).ne_one)
        · rw [ZMod.natCast_eq_zero_iff] at hk0
          exact hpk hk0
  exact proposition_4_3 hk3 hkn hT hsum hsq

/-- Existence of an `n`-element subset `T ⊆ F` whose `k`-element subset sums all avoid `δ`. -/
def hasAvoidedSubsetSum (F : Type*) [AddCommMonoid F] (k n : ℕ) (δ : F) : Prop :=
  ∃ T : Finset F, T.card = n ∧ ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ δ

theorem hasAvoidedSubsetSum_def (F : Type*) [AddCommMonoid F] (k n : ℕ) (δ : F) :
    hasAvoidedSubsetSum F k n δ =
      ∃ T : Finset F, T.card = n ∧ ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ δ := (rfl)

/-- Roth–Lempel maximum subset size `R(k, q)`: largest `n` such that some `n`-element subset of `F`
avoids at least one target `δ : F` as a `k`-subset sum. -/
def rothLempelMaxLen (F : Type*) [AddCommMonoid F] (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ δ : F, hasAvoidedSubsetSum F k n δ}

theorem rothLempelMaxLen_def (F : Type*) [AddCommMonoid F] (k : ℕ) :
    rothLempelMaxLen F k = sSup {n : ℕ | ∃ δ : F, hasAvoidedSubsetSum F k n δ} := (rfl)

/-- Zero-avoiding maximum subset size `T(k, q)`: largest `n` such that some `n`-element subset of
`F` has all `k`-subset sums nonzero. -/
def zeroAvoidedMaxLen (F : Type*) [AddCommMonoid F] (k : ℕ) : ℕ :=
  sSup {n : ℕ | hasAvoidedSubsetSum F k n 0}

theorem zeroAvoidedMaxLen_def (F : Type*) [AddCommMonoid F] (k : ℕ) :
    zeroAvoidedMaxLen F k = sSup {n : ℕ | hasAvoidedSubsetSum F k n 0} := (rfl)

private lemma bddAbove_hasAvoidedSubsetSum (F : Type*) [Finite F] [AddCommMonoid F] (k : ℕ) :
    BddAbove {n : ℕ | ∃ δ : F, hasAvoidedSubsetSum F k n δ} := by
  let _ := Fintype.ofFinite F
  exact ⟨Fintype.card F, by rintro n ⟨_, T, rfl, -⟩; exact T.card_le_univ⟩

private lemma zero_mem_zeroAvoided (F : Type*) [AddCommMonoid F] {k : ℕ}
    (hk : 1 ≤ k) : 0 ∈ {n : ℕ | hasAvoidedSubsetSum F k n 0} :=
  ⟨∅, Finset.card_empty, fun A hA ↦ by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
    have hemp : A = ∅ := Finset.subset_empty.mp hsub
    subst hemp
    simp at hcard
    omega⟩

/-- Always `T(k, q) ≤ R(k, q)` for `1 ≤ k`. -/
theorem zeroAvoidedMaxLen_le_rothLempelMaxLen (F : Type*) [Finite F] [AddCommMonoid F]
    {k : ℕ} (hk : 1 ≤ k) :
    zeroAvoidedMaxLen F k ≤ rothLempelMaxLen F k :=
  csSup_le_csSup (bddAbove_hasAvoidedSubsetSum F k) ⟨0, zero_mem_zeroAvoided F hk⟩
    (fun _ hn ↦ ⟨0, hn⟩)

/-- **Lemma 4.13**: when the field characteristic does not divide `k`, translating by `-δ / k`
shows `T(k, q) = R(k, q)`. -/
theorem lemma_4_13 {F : Type*} [Field F] {k : ℕ} (hpk : ¬ ringChar F ∣ k) :
    zeroAvoidedMaxLen F k = rothLempelMaxLen F k := by
  classical
  rw [zeroAvoidedMaxLen_def, rothLempelMaxLen_def]
  congr 1
  ext n
  refine ⟨fun hn ↦ ⟨0, hn⟩, ?_⟩
  rintro ⟨δ, T, hT, havoid⟩
  have hk0 : (k : F) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff F (ringChar F) k]
  let c : F := δ / (k : F)
  let T' : Finset F := T.image (fun x ↦ x - c)
  refine ⟨T', (Finset.card_image_of_injective T (sub_left_injective)).trans hT,
    fun A' hA' hA'0 ↦ ?_⟩
  obtain ⟨hA'sub, hA'card⟩ := Finset.mem_powersetCard.mp hA'
  obtain ⟨A, hAsub, rfl⟩ := Finset.subset_image_iff.mp hA'sub
  have hAcard : A.card = k := by
    rwa [Finset.card_image_of_injective A (sub_left_injective)] at hA'card
  rw [Finset.sum_image (sub_left_injective.injOn), Finset.sum_sub_distrib, Finset.sum_const,
    hAcard, nsmul_eq_mul, mul_div_cancel₀ δ hk0, sub_eq_zero] at hA'0
  exact havoid A (Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩) hA'0

/-- **Theorem 4.14 (Part 1)**: for `4 ≤ m` and `Fintype.card F = 2^m`, taking
`T = {0} ∪ {x ∈ F : φ(x) = 1}` for a nonzero `ZMod 2`-linear functional
`φ : F →ₗ[ZMod 2] ZMod 2` yields an `F`-ary `[2^(m - 1) + 1, 3]` non-RS MDS code. -/
theorem theorem_4_14_part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 4 ≤ m) (hF : Fintype.card F = 2 ^ m) :
    ∃ T : Finset F, T.card = 2 ^ (m - 1) + 1 ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval 3 1)) = 3 ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval 3 1)) := by
  have : CharP F 2 := by
    obtain ⟨p, hchar, r, hp, hcard⟩ := FiniteField.card' F
    have hdvd : p ∣ 2 ^ m := hF ▸ hcard ▸ dvd_pow_self p (PNat.ne_zero r)
    have hp2 : p = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
    rwa [hp2] at hchar
  have : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hdim : Module.finrank (ZMod 2) F = m := by
    apply Nat.pow_right_injective (by omega : 1 < 2)
    dsimp only
    rw [FiniteField.pow_finrank_eq_card 2 F, hF]
  have : NeZero m := ⟨by omega⟩
  let b : Module.Basis (Fin m) (ZMod 2) F := Module.finBasisOfFinrankEq (ZMod 2) F hdim
  let ψ : (Fin (m - 1) → ZMod 2) → F :=
    fun v ↦ b 0 + ∑ j : Fin (m - 1), v j • b ⟨j.1 + 1, by omega⟩
  have hrepr0 : ∀ v, b.repr (ψ v) 0 = 1 := fun v ↦ by
    have hne : ∀ j : Fin (m - 1), (0 : Fin m) ≠ ⟨j.1 + 1, by omega⟩ := fun j h ↦ by
      have := congrArg Fin.val h; simp at this
    simp [ψ, Finsupp.add_apply, hne]
  have hrepr_succ : ∀ (v : Fin (m - 1) → ZMod 2) (i : Fin (m - 1)),
      b.repr (ψ v) ⟨i.1 + 1, by omega⟩ = v i := fun v i ↦ by
    suffices hsum : (∑ c : Fin (m - 1),
        (Finsupp.single (⟨c.1 + 1, by omega⟩ : Fin m) (v c)) ⟨i.1 + 1, by omega⟩) = v i by
      simpa [ψ, Finsupp.add_apply] using hsum
    rw [Finset.sum_eq_single
      (f := fun c : Fin (m - 1) ↦
        (Finsupp.single (⟨c.1 + 1, by omega⟩ : Fin m) (v c)) ⟨i.1 + 1, by omega⟩) i
      (fun j _ hji ↦ Finsupp.single_eq_of_ne (fun h ↦ hji (Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega))))
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    exact Finsupp.single_eq_same
  have hinj : Function.Injective ψ := fun v₁ v₂ hψ ↦ by
    ext i
    rw [← hrepr_succ v₁ i, hψ, hrepr_succ v₂ i]
  let H₁ : Finset F := (Finset.univ : Finset (Fin (m - 1) → ZMod 2)).image ψ
  have hH₁card : H₁.card = 2 ^ (m - 1) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have h0_notMem : (0 : F) ∉ H₁ := by
    intro h0
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h0
    have h1 := hrepr0 v
    simp [hv] at h1
  let T : Finset F := insert 0 H₁
  have hTcard : T.card = 2 ^ (m - 1) + 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem, hH₁card, add_comm]
  have hsum : ∀ A ∈ T.powersetCard 3, ∑ a ∈ A, a ≠ 0 := by
    intro A hA hA0
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    by_cases h0A : (0 : F) ∈ A
    · let B := A.erase 0
      have hBcard : B.card = 2 := by rw [Finset.card_erase_of_mem h0A, hAcard]
      obtain ⟨x, y, hxy, hBeq⟩ := Finset.card_eq_two.mp hBcard
      have hsumB : ∑ a ∈ A, a = x + y := by
        have hsumA := Finset.add_sum_erase A id h0A
        dsimp only [id_eq] at hsumA
        rw [← hsumA, zero_add]
        change ∑ a ∈ B, a = x + y
        rw [hBeq, Finset.sum_pair hxy]
      rw [hsumB] at hA0
      have heq : x = y := by
        calc x = x + 0 := (add_zero x).symm
          _ = x + (x + y) := by rw [hA0]
          _ = (x + x) + y := (add_assoc x x y).symm
          _ = 0 + y := by rw [CharTwo.add_self_eq_zero x]
          _ = y := zero_add y
      exact hxy heq
    · have hAH₁ : A ⊆ H₁ := fun a ha ↦
        (Finset.mem_insert.mp (hAsub ha)).resolve_left (fun h0 ↦ h0A (h0 ▸ ha))
      have h0 : ∑ a ∈ A, b.repr a 0 = 0 := by
        simpa [map_sum] using congrArg (fun x ↦ b.repr x 0) hA0
      have hall1 : ∀ a ∈ A, b.repr a 0 = 1 := fun a ha ↦ by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (hAH₁ ha)
        exact hrepr0 v
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, hAcard] at h0
      exact (by decide : (3 : ZMod 2) ≠ 0) h0
  have h8 : 8 ≤ 2 ^ (m - 1) :=
    (by decide : 8 ≤ 2 ^ 3).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ m - 1))
  have hgt6 : 2 * 3 < 2 ^ (m - 1) + 1 := by omega
  obtain ⟨hdimC, hMDS, hnonRS⟩ :=
    proposition_4_3 (n := 2 ^ (m - 1) + 1) (k := 3) le_rfl (by omega) hTcard hsum (Or.inl hgt6)
  exact ⟨T, hTcard, hdimC, hMDS, hnonRS⟩

/-- **Theorem 4.14 (Part 2)**: for `Fintype.card F = 2^m` and any odd integer `k` with
`5 ≤ k ≤ 2^(m - 2)`, there exists an `F`-ary `[2^(m - 1), k]` non-RS MDS code. -/
theorem theorem_4_14_part2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} (hF : Fintype.card F = 2 ^ m)
    (hk5 : 5 ≤ k) (hk_odd : Odd k) (hkm : k ≤ 2 ^ (m - 2)) :
    ∃ T : Finset F, T.card = 2 ^ (m - 1) ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  have hm5 : 5 ≤ m := by
    by_contra hm4
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    have hle : 2 ^ (m - 2) ≤ 4 := by
      calc 2 ^ (m - 2) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4 := h4
    omega
  have hr_eq : m - 1 + 1 = m := by omega
  have hr2 : m - 1 - 1 = m - 2 := by omega
  exact corollary_4_11 (r := m - 1) (by omega) (hr_eq.symm ▸ hF) hk_odd (by omega) (hr2.symm ▸ hkm)

/-- **Theorem 4.14**: in characteristic `2` (`Fintype.card F = 2^m`), there exist an `F`-ary
`[2^(m - 1) + 1, 3]` non-RS MDS code (for `4 ≤ m`) and an `F`-ary `[2^(m - 1), k]` non-RS MDS code
for every odd `5 ≤ k ≤ 2^(m - 2)`. -/
theorem theorem_4_14 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) :
    (4 ≤ m → ∃ T : Finset F, T.card = 2 ^ (m - 1) + 1 ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval 3 1)) = 3 ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval 3 1))) ∧
    (∀ k : ℕ, 5 ≤ k → Odd k → k ≤ 2 ^ (m - 2) →
      ∃ T : Finset F, T.card = 2 ^ (m - 1) ∧
        Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
        IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
        ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1))) :=
  ⟨fun hm ↦ theorem_4_14_part1 hm hF, fun _ hk5 hk_odd hkm ↦ theorem_4_14_part2 hF hk5 hk_odd hkm⟩

/-- **Theorem 4.15**: for an odd prime `p`, a power basis `pb : PowerBasis (ZMod p) F` of dimension
`m`, `3 ≤ k ≤ p - 1`, and `2 * k ≤ n ≤ (p / k) * p^(m - 1) + (p - k * (p / k) - 1)`, any
`n`-element subset `T : Finset F` whose constant coordinates lie in `{1, ..., p / k + 1}` with at
most `p - k * (p / k) - 1` elements at `p / k + 1` yields a `[n, k]` non-RS MDS code
`finsetMonomialEvalCode T (puncturedInterval k 1)` whenever `2 * k < n` or `∑ a ∈ T, a ≠ 0`. -/
theorem theorem_4_15 {p m n k : ℕ} [Fact (Nat.Prime p)] (_hp2 : p ≠ 2)
    {F : Type*} [Field F] [DecidableEq F] [Algebra (ZMod p) F]
    (pb : PowerBasis (ZMod p) F) (_hpb : pb.dim = m)
    (hk3 : 3 ≤ k) (hkp : k ≤ p - 1)
    (h2k : 2 * k ≤ n) (_hn_ub : n ≤ (p / k) * p ^ (m - 1) + (p - k * (p / k) - 1))
    {T : Finset F} (hT : T.card = n)
    (hT_range : ∀ α ∈ T,
      1 ≤ (pb.basis.repr α ⟨0, pb.dim_pos⟩).val ∧
        (pb.basis.repr α ⟨0, pb.dim_pos⟩).val ≤ p / k + 1)
    (hT_top : (T.filter fun α ↦ (pb.basis.repr α ⟨0, pb.dim_pos⟩).val = p / k + 1).card ≤
      p - k * (p / k) - 1)
    (hsq_cond : 2 * k < n ∨ ∑ a ∈ T, a ≠ 0) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  have hsum : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
    intro A hA hA0
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    let S : ℕ := ∑ α ∈ A, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val
    have hScast : (S : ZMod p) = pb.basis.repr (∑ α ∈ A, α) ⟨0, pb.dim_pos⟩ := by
      simp [S, map_sum]
    have hS0 : (S : ZMod p) = 0 := by rw [hScast, hA0, map_zero]; rfl
    rw [ZMod.natCast_eq_zero_iff] at hS0
    have hS_pos : 0 < S := by
      have hk_le : k ≤ S := by
        calc k = ∑ _ ∈ A, 1 := by simp [hAcard]
          _ ≤ ∑ α ∈ A, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val :=
              Finset.sum_le_sum fun α hα ↦ (hT_range α (hAsub hα)).1
      omega
    let A_top := A.filter fun α ↦ (pb.basis.repr α ⟨0, pb.dim_pos⟩).val = p / k + 1
    let A_low := A.filter fun α ↦ ¬ (pb.basis.repr α ⟨0, pb.dim_pos⟩).val = p / k + 1
    have htop_le : A_top.card ≤ p - k * (p / k) - 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hAsub)).trans hT_top
    have hcard_split : A_top.card + A_low.card = k :=
      (Finset.card_filter_add_card_filter_not _).trans hAcard
    have hS_split : S = ∑ α ∈ A_top, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val +
        ∑ α ∈ A_low, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val :=
      (Finset.sum_filter_add_sum_filter_not A _ _).symm
    have hsum_top : ∑ α ∈ A_top, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val =
        A_top.card * (p / k + 1) := by
      have hconst : ∀ α ∈ A_top, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val = p / k + 1 :=
        fun α hα ↦ (Finset.mem_filter.mp hα).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [hsum_top] at hS_split
    have hsum_low : ∑ α ∈ A_low, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val ≤
        A_low.card * (p / k) := by
      calc ∑ α ∈ A_low, (pb.basis.repr α ⟨0, pb.dim_pos⟩).val
          ≤ ∑ _ ∈ A_low, (p / k) := Finset.sum_le_sum fun α hα ↦ by
              obtain ⟨hαA, hne⟩ := Finset.mem_filter.mp hα
              have hle := (hT_range α (hAsub hαA)).2
              omega
        _ = A_low.card * (p / k) := by simp
    have hnot_dvd : ¬ k ∣ p := fun hdvd ↦ by
      rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd k hdvd with h1 | hp_eq <;> omega
    have hmul_lt : k * (p / k) < p := by
      have hle := Nat.mul_div_le p k
      refine lt_of_le_of_ne hle fun heq ↦ hnot_dvd ⟨p / k, heq.symm⟩
    have hdist : A_top.card * (p / k + 1) + A_low.card * (p / k) =
        (A_top.card + A_low.card) * (p / k) + A_top.card := by ring
    rw [hcard_split] at hdist
    have hS_ub : S ≤ A_top.card * (p / k + 1) + A_low.card * (p / k) := by omega
    have hS_lt : S < p := by omega
    exact Nat.not_dvd_of_pos_of_lt hS_pos hS_lt hS0
  exact proposition_4_3 hk3 (by omega) hT hsum hsq_cond

private def layerSlice {p m : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (pb : PowerBasis (ZMod p) F) (_hpb : pb.dim = m) (c : ZMod p) : Finset F :=
  Finset.univ.filter fun α : F ↦ pb.basis.repr α ⟨0, pb.dim_pos⟩ = c

private lemma card_layerSlice {p m : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (pb : PowerBasis (ZMod p) F) (hpb : pb.dim = m) (c : ZMod p) :
    (layerSlice pb hpb c).card = p ^ (m - 1) := by
  classical
  have hm1 : 1 ≤ m := hpb ▸ pb.dim_pos
  let idx0 : Fin pb.dim := ⟨0, pb.dim_pos⟩
  let ψ : (Fin (m - 1) → ZMod p) → F :=
    fun v ↦ c • pb.basis idx0 + ∑ j : Fin (m - 1), v j • pb.basis ⟨j.1 + 1, by omega⟩
  have hrepr0 : ∀ v, pb.basis.repr (ψ v) idx0 = c := fun v ↦ by
    have hne : ∀ j : Fin (m - 1), idx0 ≠ ⟨j.1 + 1, by omega⟩ := fun j h ↦ by
      have := congrArg Fin.val h; simp [idx0] at this
    simp only [ψ, map_add, map_sum, LinearEquiv.map_smul, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [hne]
  have hrepr_succ : ∀ (v : Fin (m - 1) → ZMod p) (i : Fin (m - 1)),
      pb.basis.repr (ψ v) ⟨i.1 + 1, by omega⟩ = v i := fun v i ↦ by
    have h0i : idx0 ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp [idx0] at this
    simp only [ψ, map_add, map_sum, LinearEquiv.map_smul, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      h0i, ↓reduceIte, smul_eq_mul, mul_zero, zero_add]
    suffices hsum : (∑ c : Fin (m - 1),
        (Finsupp.single (⟨c.1 + 1, by omega⟩ : Fin pb.dim) (v c)) ⟨i.1 + 1, by omega⟩) = v i by
      simpa using hsum
    rw [Finset.sum_eq_single
      (f := fun c : Fin (m - 1) ↦
        (Finsupp.single (⟨c.1 + 1, by omega⟩ : Fin pb.dim) (v c)) ⟨i.1 + 1, by omega⟩) i
      (fun j _ hji ↦ Finsupp.single_eq_of_ne (fun h ↦ hji (Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega))))
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    exact Finsupp.single_eq_same
  have hinj : Function.Injective ψ := fun v₁ v₂ hψ ↦ by
    ext i
    rw [← hrepr_succ v₁ i, hψ, hrepr_succ v₂ i]
  have heq : layerSlice pb hpb c = (Finset.univ : Finset (Fin (m - 1) → ZMod p)).image ψ := by
    ext α
    simp only [layerSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hα0 ↦ ⟨fun j ↦ pb.basis.repr α ⟨j.1 + 1, by omega⟩, ?_⟩,
      fun ⟨v, hv⟩ ↦ hv ▸ hrepr0 v⟩
    apply pb.basis.repr.injective
    ext idx
    rcases idx with ⟨_ | j, hj⟩
    · have h0 : (⟨0, hj⟩ : Fin pb.dim) = idx0 := rfl
      rw [h0, hrepr0, hα0]
    · have hj' : j < m - 1 := by omega
      have hidx : (⟨j + 1, hj⟩ : Fin pb.dim) = ⟨(⟨j, hj'⟩ : Fin (m - 1)).1 + 1, by omega⟩ := rfl
      rw [hidx, hrepr_succ]
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

private lemma ringEquiv_transport_prop_4_3 {F₁ F₂ : Type*}
    [Field F₁] [Field F₂] [DecidableEq F₂]
    (e : F₁ ≃+* F₂) {T₀ : Finset F₁} {n k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hT₀ : T₀.card = n)
    (hsum₀ : ∀ A ∈ T₀.powersetCard k, ∑ a ∈ A, a ≠ 0)
    (hsq₀ : 2 * k < n ∨ ∑ a ∈ T₀, a ≠ 0) :
    let T := T₀.map e.toEquiv.toEmbedding
    T.card = n ∧
      Module.finrank F₂ (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  dsimp only
  let emb : F₁ ↪ F₂ := e.toEquiv.toEmbedding
  let T : Finset F₂ := T₀.map emb
  have hTcard : T.card = n := (Finset.card_map emb).trans hT₀
  have hsum : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
    intro A hA
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨A₀, hA₀sub, rfl⟩ := Finset.subset_map_iff.mp hAsub
    rw [Finset.card_map] at hAcard
    rw [Finset.sum_map]
    change ∑ a ∈ A₀, e a ≠ 0
    rw [← map_sum, Ne, map_eq_zero]
    exact hsum₀ A₀ (Finset.mem_powersetCard.mpr ⟨hA₀sub, hAcard⟩)
  have hsq : 2 * k < n ∨ ∑ a ∈ T, a ≠ 0 := by
    rcases hsq₀ with hlt | hne
    · exact Or.inl hlt
    · right
      rw [Finset.sum_map]
      change ∑ a ∈ T₀, e a ≠ 0
      rw [← map_sum, Ne, map_eq_zero]
      exact hne
  obtain ⟨hdim, hMDS, hnonRS⟩ := proposition_4_3 hk3 hkn hTcard hsum hsq
  exact ⟨hTcard, hdim, hMDS, hnonRS⟩

/-- **Main Theorem 2**: over any finite field `F` of cardinality `q = p^m`
(`p` prime, `1 ≤ m`), for `3 ≤ k ≤ n / 2`, there exists an explicitly constructed evaluation set
`T : Finset F` of cardinality `n` such that `finsetMonomialEvalCode T (puncturedInterval k 1)` is
an `[n, k]` non-RS MDS code whenever either:
1. `m = 1` and `k * n < p + k * (k + 1) / 2`, or
2. `¬ p ∣ k` and `n ≤ max 1 (p / k) * p^(m - 1)`. -/
theorem main_theorem_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p m n k : ℕ} [Fact (Nat.Prime p)] (hm : 1 ≤ m) (hF : Fintype.card F = p ^ m)
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hcond : (m = 1 ∧ k * n < p + k * (k + 1) / 2) ∨
      (¬ p ∣ k ∧ n ≤ max 1 (p / k) * p ^ (m - 1))) :
    ∃ T : Finset F, T.card = n ∧
      Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k 1)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k 1)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k 1)) := by
  have : CharP F p := by
    obtain ⟨p', hchar, r, hp', hcard⟩ := FiniteField.card' F
    have hdvd : p' ∣ p ^ m := hF ▸ hcard ▸ dvd_pow_self p' (PNat.ne_zero r)
    have hp_eq : p' = p :=
      ((Fact.out : Nat.Prime p).eq_one_or_self_of_dvd p' (hp'.dvd_of_dvd_pow hdvd)).resolve_left
        hp'.ne_one
    rwa [hp_eq] at hchar
  have : Algebra (ZMod p) F := ZMod.algebra F p
  rcases hcond with ⟨hm1, hkn_ub⟩ | ⟨hpk, hn_ub⟩
  · have hFp : Fintype.card F = p := by rw [hF, hm1, pow_one]
    let e : ZMod p ≃+* F :=
      (FiniteField.algEquivOfCardEq p ((ZMod.card p).trans hFp.symm)).toRingEquiv
    have h2k : 2 * k ≤ n := by omega
    obtain ⟨hT₀, -, -, -⟩ := corollary_4_4 (p := p) hk3 h2k hkn_ub
    let T₀ : Finset (ZMod p) := (Finset.range n).image (Nat.cast : ℕ → ZMod p)
    have h2kn_lt : 2 * (k * n) < 2 * p + k * (k + 1) := by omega
    have hkk_le : k * (k + 1) ≤ k * n := Nat.mul_le_mul_left k (by omega)
    have hkn_lt_2p : k * n < 2 * p := by omega
    have h3n_le : 3 * n ≤ k * n := Nat.mul_le_mul_right n hk3
    have hnp : n < p := by omega
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range n) := by
      intro a ha b hb hab
      have hap : a < p := (Finset.mem_range.mp ha).trans hnp
      have hbp : b < p := (Finset.mem_range.mp hb).trans hnp
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] at hval
    have hsum₀ : ∀ A ∈ T₀.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
      intro A hA
      obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨B, hBsub, rfl⟩ := Finset.subset_image_iff.mp hAsub
      have hBcard : B.card = k := by
        rwa [Finset.card_image_of_injOn (hinj.mono hBsub)] at hAcard
      rw [Finset.sum_image (hinj.mono hBsub), ← Nat.cast_sum, Ne, ZMod.natCast_eq_zero_iff]
      obtain ⟨hlo, hhi⟩ := nat_subset_sum_bounds hBsub hBcard
      have hk1 : 2 ≤ k - 1 := by omega
      have hk_pos : 2 ≤ k * (k - 1) := by nlinarith
      have hpos : 0 < ∑ b ∈ B, b := by omega
      have h2kn_assoc : 2 * (k * n) = 2 * k * n := by ring
      exact Nat.not_dvd_of_pos_of_lt hpos (by omega)
    have hsq₀ : 2 * k < n ∨ ∑ a ∈ T₀, a ≠ 0 := by
      by_cases hlt : 2 * k < n
      · exact Or.inl hlt
      · right
        have hn_eq : n = 2 * k := by omega
        rw [Finset.sum_image hinj, ← Nat.cast_sum, Ne, ZMod.natCast_eq_zero_iff]
        have h2sum : 2 * ∑ b ∈ Finset.range n, b = 2 * (k * (2 * k - 1)) := by
          rw [two_mul_sum_range_id n, hn_eq]; ring
        have hsum_eq : ∑ b ∈ Finset.range n, b = k * (2 * k - 1) := by omega
        rw [hsum_eq, (Fact.out : Nat.Prime p).dvd_mul, not_or]
        exact ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
          Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    have htr := ringEquiv_transport_prop_4_3 e hk3 hkn hT₀ hsum₀ hsq₀
    dsimp only at htr
    exact ⟨T₀.map e.toEquiv.toEmbedding, htr⟩
  · let pb : PowerBasis (ZMod p) F := Field.powerBasisOfFiniteOfSeparable (ZMod p) F
    have hpb : pb.dim = m := by
      apply Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt
      change p ^ pb.dim = p ^ m
      rw [← pb.finrank, FiniteField.pow_finrank_eq_card p F, hF]
    by_cases hkp : p ≤ k
    · have hdiv0 : p / k = 0 := Nat.div_eq_of_lt (by
        refine lt_of_le_of_ne hkp fun heq ↦ hpk ⟨1, by omega⟩)
      have hn_le : n ≤ p ^ (m - 1) := by simpa [hdiv0] using hn_ub
      let S₁ : Finset F := layerSlice pb hpb 1
      have hS₁card : S₁.card = p ^ (m - 1) := card_layerSlice pb hpb 1
      by_cases hp2 : p = 2
      · subst hp2
        have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
        obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq (hS₁card ▸ hn_le)
        by_cases hlt : 2 * k < n
        · obtain ⟨hdim, hMDS, hnonRS⟩ := theorem_4_12 pb hpb hk3 hkn hn_le hpk hT₀card
            (fun α hα ↦ (Finset.mem_filter.mp (hT₀sub hα)).2) (Or.inl hlt)
          exact ⟨T₀, hT₀card, hdim, hMDS, hnonRS⟩
        · have hn_eq : n = 2 * k := by omega
          by_cases hT₀sum : ∑ a ∈ T₀, a ≠ 0
          · have hsum_k : ∀ A ∈ T₀.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
              intro A hA hA0
              obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
              have h0 : ∑ a ∈ A, pb.basis.repr a ⟨0, pb.dim_pos⟩ = 0 := by
                simpa [map_sum] using congrArg (fun x ↦ pb.basis.repr x ⟨0, pb.dim_pos⟩) hA0
              rw [Finset.sum_congr rfl (fun a ha ↦ (Finset.mem_filter.mp (hT₀sub (hAsub ha))).2),
                Finset.sum_const, hAcard, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
              exact hpk h0
            obtain ⟨hdim, hMDS, hnonRS⟩ :=
              proposition_4_3 hk3 hkn hT₀card hsum_k (Or.inr hT₀sum)
            exact ⟨T₀, hT₀card, hdim, hMDS, hnonRS⟩
          · push Not at hT₀sum
            have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨x₀, hx₀⟩ := hT₀ne
            have hdiff_ne : (S₁ \ T₀).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hsub_eq : S₁ = T₀ := Finset.Subset.antisymm
                (Finset.sdiff_eq_empty_iff_subset.mp hemp) hT₀sub
              have hcard_eq : 2 ^ (m - 1) = 2 * k := by rw [← hS₁card, hsub_eq, hT₀card, hn_eq]
              have hm1_ge : 3 ≤ m - 1 := by
                by_contra hm1_lt
                have h4 : (2 : ℕ) ^ 2 = 4 := by decide
                have hle4 : 2 ^ (m - 1) ≤ 4 :=
                  (Nat.pow_le_pow_right (by decide) (by omega)).trans h4.le
                omega
              have hpow_split : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
                conv_lhs => rw [show m - 1 = m - 2 + 1 by omega, pow_succ']
              have hdvd2 : 2 ∣ k := by
                have hk_eq : k = 2 ^ (m - 2) := by omega
                exact hk_eq ▸ dvd_pow_self 2 (by omega)
              have hmod1 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
              have hmod0 : k % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd2
              omega
            obtain ⟨y₀, hy₀⟩ := hdiff_ne
            obtain ⟨hy₀S₁, hy₀T₀⟩ := Finset.mem_sdiff.mp hy₀
            let T : Finset F := insert y₀ (T₀.erase x₀)
            have hy₀_not_erase : y₀ ∉ T₀.erase x₀ := fun h ↦ hy₀T₀ (Finset.mem_of_mem_erase h)
            have hTcard : T.card = n := by
              rw [Finset.card_insert_of_notMem hy₀_not_erase,
                Finset.card_erase_of_mem hx₀, hT₀card]
              omega
            have hTsub : T ⊆ S₁ := Finset.insert_subset hy₀S₁
              ((Finset.erase_subset x₀ T₀).trans hT₀sub)
            have hTsum : ∑ a ∈ T, a ≠ 0 := by
              intro h0
              rw [Finset.sum_insert hy₀_not_erase] at h0
              have herase : ∑ a ∈ T₀.erase x₀, a = -x₀ := by
                have hsum_T₀ := Finset.add_sum_erase T₀ id hx₀
                dsimp only [id_eq] at hsum_T₀
                rw [hT₀sum] at hsum_T₀
                exact eq_neg_of_add_eq_zero_right hsum_T₀
              rw [herase, add_neg_eq_zero] at h0
              exact hy₀T₀ (h0 ▸ hx₀)
            have hsum_k : ∀ A ∈ T.powersetCard k, ∑ a ∈ A, a ≠ 0 := by
              intro A hA hA0
              obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
              have h0 : ∑ a ∈ A, pb.basis.repr a ⟨0, pb.dim_pos⟩ = 0 := by
                simpa [map_sum] using congrArg (fun x ↦ pb.basis.repr x ⟨0, pb.dim_pos⟩) hA0
              rw [Finset.sum_congr rfl (fun a ha ↦ (Finset.mem_filter.mp (hTsub (hAsub ha))).2),
                Finset.sum_const, hAcard, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
              exact hpk h0
            obtain ⟨hdim, hMDS, hnonRS⟩ :=
              proposition_4_3 hk3 hkn hTcard hsum_k (Or.inr hTsum)
            exact ⟨T, hTcard, hdim, hMDS, hnonRS⟩
      · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hS₁card ▸ hn_le)
        obtain ⟨hdim, hMDS, hnonRS⟩ := theorem_4_12 pb hpb hk3 hkn hn_le hpk hTcard
          (fun α hα ↦ (Finset.mem_filter.mp (hTsub hα)).2) (Or.inr hp2)
        exact ⟨T, hTcard, hdim, hMDS, hnonRS⟩
    · have hkp_le : k ≤ p - 1 := by omega
      have hdiv_pos : 1 ≤ p / k := Nat.div_pos (by omega) (by omega)
      have hmax_eq : max 1 (p / k) = p / k := Nat.max_eq_right hdiv_pos
      have hn_le : n ≤ (p / k) * p ^ (m - 1) := by simpa [hmax_eq] using hn_ub
      have hp2 : p ≠ 2 := by omega
      let c_vals : Finset (ZMod p) :=
        (Finset.Icc 1 (p / k)).image (Nat.cast : ℕ → ZMod p)
      have hdiv_lt : p / k < p := Nat.div_lt_self (by omega) (by omega)
      have hc_inj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 (p / k)) := by
        intro a ha b hb hab
        have hap : a < p := (Finset.mem_Icc.mp ha).2.trans_lt hdiv_lt
        have hbp : b < p := (Finset.mem_Icc.mp hb).2.trans_lt hdiv_lt
        have hval := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt hap, ZMod.val_natCast_of_lt hbp] at hval
      have hc_card : c_vals.card = p / k := by
        rw [Finset.card_image_of_injOn hc_inj, Nat.card_Icc]
        omega
      let S_c : Finset F := c_vals.biUnion (layerSlice pb hpb)
      have hdisj : (c_vals : Set (ZMod p)).PairwiseDisjoint (layerSlice pb hpb) := by
        intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro α h₁ h₂
        have e₁ := (Finset.mem_filter.mp h₁).2
        have e₂ := (Finset.mem_filter.mp h₂).2
        exact hne (e₁.symm.trans e₂)
      have hSc_card : S_c.card = (p / k) * p ^ (m - 1) := by
        rw [Finset.card_biUnion hdisj,
          Finset.sum_congr rfl (fun c _ ↦ card_layerSlice pb hpb c),
          Finset.sum_const, hc_card, smul_eq_mul]
      have hSc_range : ∀ α ∈ S_c,
          1 ≤ (pb.basis.repr α ⟨0, pb.dim_pos⟩).val ∧
            (pb.basis.repr α ⟨0, pb.dim_pos⟩).val ≤ p / k + 1 := by
        intro α hα
        obtain ⟨c, hc, hαc⟩ := Finset.mem_biUnion.mp hα
        obtain ⟨a, haIcc, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨ha1, hadiv⟩ := Finset.mem_Icc.mp haIcc
        have hrepr := (Finset.mem_filter.mp hαc).2
        rw [hrepr, ZMod.val_natCast_of_lt (hadiv.trans_lt hdiv_lt)]
        exact ⟨ha1, by omega⟩
      have hSc_top : ∀ U : Finset F, U ⊆ S_c →
          (U.filter fun α ↦ (pb.basis.repr α ⟨0, pb.dim_pos⟩).val = p / k + 1).card ≤
            p - k * (p / k) - 1 := by
        intro U hUsub
        have hemp : (U.filter fun α ↦ (pb.basis.repr α ⟨0, pb.dim_pos⟩).val = p / k + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro α hα heq
          obtain ⟨c, hc, hαc⟩ := Finset.mem_biUnion.mp (hUsub hα)
          obtain ⟨a, haIcc, rfl⟩ := Finset.mem_image.mp hc
          have hadiv := (Finset.mem_Icc.mp haIcc).2
          have hrepr := (Finset.mem_filter.mp hαc).2
          rw [hrepr, ZMod.val_natCast_of_lt (hadiv.trans_lt hdiv_lt)] at heq
          omega
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq (hSc_card ▸ hn_le)
      by_cases hlt : 2 * k < n
      · obtain ⟨hdim, hMDS, hnonRS⟩ := theorem_4_15 hp2 pb hpb hk3 hkp_le (by omega)
          (hn_le.trans (Nat.le_add_right _ _)) hT₀card
          (fun α hα ↦ hSc_range α (hT₀sub hα)) (hSc_top T₀ hT₀sub) (Or.inl hlt)
        exact ⟨T₀, hT₀card, hdim, hMDS, hnonRS⟩
      · have hn_eq : n = 2 * k := by omega
        by_cases hT₀sum : ∑ a ∈ T₀, a ≠ 0
        · obtain ⟨hdim, hMDS, hnonRS⟩ := theorem_4_15 hp2 pb hpb hk3 hkp_le (by omega)
            (hn_le.trans (Nat.le_add_right _ _)) hT₀card
            (fun α hα ↦ hSc_range α (hT₀sub hα)) (hSc_top T₀ hT₀sub) (Or.inr hT₀sum)
          exact ⟨T₀, hT₀card, hdim, hMDS, hnonRS⟩
        · push Not at hT₀sum
          have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x₀, hx₀⟩ := hT₀ne
          have hnot_dvd : ¬ k ∣ p := fun hdvd ↦ by
            rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd k hdvd with h1 | hp_eq <;> omega
          have hmul_lt : k * (p / k) < p :=
            lt_of_le_of_ne (Nat.mul_div_le p k) fun heq ↦ hnot_dvd ⟨p / k, heq.symm⟩
          have hdiff_ne : (S_c \ T₀).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub_eq : S_c = T₀ := Finset.Subset.antisymm
              (Finset.sdiff_eq_empty_iff_subset.mp hemp) hT₀sub
            by_cases hdiv1 : p / k = 1
            · have h0 : ∑ a ∈ T₀, pb.basis.repr a ⟨0, pb.dim_pos⟩ = 0 := by
                simpa [map_sum] using
                  congrArg (fun x ↦ pb.basis.repr x ⟨0, pb.dim_pos⟩) hT₀sum
              have hall1 : ∀ a ∈ T₀, pb.basis.repr a ⟨0, pb.dim_pos⟩ = 1 := fun a ha ↦ by
                obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp (hT₀sub ha)
                obtain ⟨u, huIcc, rfl⟩ := Finset.mem_image.mp hc
                obtain ⟨hu1, hudiv⟩ := Finset.mem_Icc.mp huIcc
                have hu_eq : u = 1 := by omega
                subst hu_eq
                simpa using (Finset.mem_filter.mp hac).2
              rw [Finset.sum_congr rfl hall1, Finset.sum_const, hT₀card, hn_eq, nsmul_eq_mul,
                mul_one, Nat.cast_mul, Nat.cast_ofNat, mul_eq_zero] at h0
              rcases h0 with h2 | hk0
              · rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h2
                exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left
                  (Fact.out : Nat.Prime p).ne_one)
              · rw [ZMod.natCast_eq_zero_iff] at hk0
                exact hpk hk0
            · by_cases hm1 : m = 1
              · have h0 : ∑ a ∈ S_c, pb.basis.repr a ⟨0, pb.dim_pos⟩ = 0 := by
                  rw [hsub_eq]
                  simpa [map_sum] using
                    congrArg (fun x ↦ pb.basis.repr x ⟨0, pb.dim_pos⟩) hT₀sum
                have hsum_Sc : ∑ a ∈ S_c, pb.basis.repr a ⟨0, pb.dim_pos⟩ =
                    ∑ c ∈ c_vals, c := by
                  rw [Finset.sum_biUnion hdisj]
                  refine Finset.sum_congr rfl fun c _ ↦ ?_
                  have hcard1 : (layerSlice pb hpb c).card = 1 := by
                    rw [card_layerSlice, hm1]; simp
                  have hconst : ∀ a ∈ layerSlice pb hpb c,
                      pb.basis.repr a ⟨0, pb.dim_pos⟩ = c := fun a ha ↦ by
                    simp only [layerSlice, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                    exact ha
                  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard1, one_nsmul]
                rw [hsum_Sc, Finset.sum_image hc_inj, ← Nat.cast_sum,
                  ZMod.natCast_eq_zero_iff] at h0
                have hsum_Icc :
                    ∑ u ∈ Finset.Icc 1 (p / k), u = ∑ u ∈ Finset.range (p / k + 1), u := by
                  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (p / k) := by simp
                  have hins : insert 0 (Finset.Icc 1 (p / k)) = Finset.range (p / k + 1) := by
                    ext x
                    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
                    omega
                  rw [← hins, Finset.sum_insert h0_not, zero_add]
                have h2sum : 2 * ∑ u ∈ Finset.Icc 1 (p / k), u = (p / k + 1) * (p / k) := by
                  rw [hsum_Icc, two_mul_sum_range_id (p / k + 1), Nat.add_sub_cancel]
                have hdvd_prod : p ∣ (p / k + 1) * (p / k) := by
                  rw [← h2sum]
                  exact dvd_mul_of_dvd_right h0 2
                have h3mul : 3 * (p / k) ≤ k * (p / k) := Nat.mul_le_mul_right _ hk3
                rcases (Fact.out : Nat.Prime p).dvd_mul.mp hdvd_prod with hdvd1 | hdvd2
                · have hle := Nat.le_of_dvd (by omega) hdvd1
                  omega
                · have hle := Nat.le_of_dvd (by omega) hdvd2
                  omega
              · have hdiv2 : 2 ≤ p / k := by omega
                have h2k_le_mul : 2 * k ≤ k * (p / k) := by nlinarith
                have hp_le_pow : p ≤ p ^ (m - 1) := by
                  calc p = p ^ 1 := (pow_one p).symm
                    _ ≤ p ^ (m - 1) :=
                        Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos (by omega)
                have hp_le_Sc : p ≤ (p / k) * p ^ (m - 1) := by
                  calc p = 1 * p := (one_mul p).symm
                    _ ≤ (p / k) * p ^ (m - 1) := Nat.mul_le_mul hdiv_pos hp_le_pow
                have hSc_gt : n < S_c.card := by
                  calc n = 2 * k := hn_eq
                    _ ≤ k * (p / k) := h2k_le_mul
                    _ < p := hmul_lt
                    _ ≤ (p / k) * p ^ (m - 1) := hp_le_Sc
                    _ = S_c.card := hSc_card.symm
                rw [hsub_eq, hT₀card] at hSc_gt
                exact lt_irrefl n hSc_gt
          obtain ⟨y₀, hy₀⟩ := hdiff_ne
          obtain ⟨hy₀Sc, hy₀T₀⟩ := Finset.mem_sdiff.mp hy₀
          let T : Finset F := insert y₀ (T₀.erase x₀)
          have hy₀_not_erase : y₀ ∉ T₀.erase x₀ := fun h ↦ hy₀T₀ (Finset.mem_of_mem_erase h)
          have hTcard : T.card = n := by
            rw [Finset.card_insert_of_notMem hy₀_not_erase,
              Finset.card_erase_of_mem hx₀, hT₀card]
            omega
          have hTsub : T ⊆ S_c := Finset.insert_subset hy₀Sc
            ((Finset.erase_subset x₀ T₀).trans hT₀sub)
          have hTsum : ∑ a ∈ T, a ≠ 0 := by
            intro h0
            rw [Finset.sum_insert hy₀_not_erase] at h0
            have herase : ∑ a ∈ T₀.erase x₀, a = -x₀ := by
              have hsum_T₀ := Finset.add_sum_erase T₀ id hx₀
              dsimp only [id_eq] at hsum_T₀
              rw [hT₀sum] at hsum_T₀
              exact eq_neg_of_add_eq_zero_right hsum_T₀
            rw [herase, add_neg_eq_zero] at h0
            exact hy₀T₀ (h0 ▸ hx₀)
          obtain ⟨hdim, hMDS, hnonRS⟩ := theorem_4_15 hp2 pb hpb hk3 hkp_le (by omega)
            (hn_le.trans (Nat.le_add_right _ _)) hTcard
            (fun α hα ↦ hSc_range α (hTsub hα)) (hSc_top T hTsub) (Or.inr hTsum)
          exact ⟨T, hTcard, hdim, hMDS, hnonRS⟩

/-- Coordinate-indexed `LinearCode F (Fin n)` form of Main Theorem 2. -/
theorem main_theorem_2_linearCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p m n k : ℕ} [Fact (Nat.Prime p)] (hm : 1 ≤ m) (hF : Fintype.card F = p ^ m)
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hcond : (m = 1 ∧ k * n < p + k * (k + 1) / 2) ∨
      (¬ p ∣ k ∧ n ≤ max 1 (p / k) * p ^ (m - 1))) :
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ IsMDS C ∧ ¬ IsEquivalentReedSolomon C := by
  obtain ⟨_, hT, hdim, hMDS, hnonRS⟩ := main_theorem_2 hm hF hk3 hkn hcond
  exact exists_finLinearCode_of_finsetMonomialEvalCode hT hdim hMDS hnonRS

end VectorRepresentationsAndMainTheorem2

end Papers.arxiv_2411_14779
