module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2406_19026.Defs
public import Papers.arxiv_2406_19026.WeightDistribution

import all Papers.arxiv_2406_19026.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Papers.arxiv_2406_19026.DirectSumDecomp
import Papers.arxiv_2406_19026.DualSubspaces
import Papers.arxiv_2406_19026.HyperplaneConstructions
import Papers.arxiv_2406_19026.RankCodesGeometry
import Papers.arxiv_2406_19026.SubspaceProduct

/-!
# Extremal Minimum-Weight Counts in Prime Extensions and Geometric-Progression Constructions

Formalization of the prime-extension upper bound, equality characterization, and geometric
progression constructions in Subsection 4.2 (`mainnew2.tex` L1148–1296) of Paolo Santonastaso,
*"Completely decomposable rank-metric codes"* (`arXiv:2406.19026`).

## Source correspondence

* `mainnew2.tex`:
  * Subsection 4.2, `cor:boundminimumprime` / `eq:upperboundminimumprime` (L1148–1169):
    `codeWeightCount_min_bounds_of_prime`.
  * Subsection 4.2, `rk:equalityweightminimum` (L1173–1179):
    `eq_prime_upper_bound_iff_finrank_subspaceMul_eq_sub_one`.
  * Subsection 4.2, `th:charshortnedpunct` (L1185–1232):
    `finrank_subspaceMul_traceDualOne_self_eq_sub_one_of_prime`, `char_max_minWeight_prime`.
  * Subsection 4.2, `cor:maximumnumeberprime` (L1240–1251):
    `char_max_minWeight_equal_blocks_prime`.
  * Subsection 4.2, `prop:numberminimumweight` (L1261–1286) and Remark (L1292–1296):
    `codeWeightCount_min_geomProgCode`, `codeWeightCount_min_geomProgCode_uniform`,
    `exists_mixedBlock_geomProgCode_witness_galoisField_two_six`.

## Formalization Notes

* `prop:numberminimumweight` (L1261–1286) requires `t < e` when `1 < e < m` (`t = e` produces
  `A_e(C) = (q^m - 1) * (q^{(l+1)e} - 1) / (q^e - 1)` instead of
  `(q^m - 1) * (q^{l+1} - 1) / (q - 1)`). The theorem `codeWeightCount_min_geomProgCode` proves the
  repaired mixed-block statement under `1 < e → e < m → t < e`.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Polynomial Submodule TauCeti
open scoped IntermediateField

/-! ### 1. Prime-Degree Upper Bound and Equality Condition (`cor:boundminimumprime`,
`rk:equalityweightminimum`) -/

section PrimeBounds

private lemma geom_sum_mul_sub_one_prime (x n : ℕ) (hx : 1 ≤ x) :
    (x - 1) * ∑ r ∈ Finset.range n, x ^ r = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ x ^ n := Nat.one_le_pow n x hx
    have h2 : 1 ≤ x ^ (n + 1) := Nat.one_le_pow (n + 1) x hx
    zify [hx, h1, h2]
    rw [pow_succ']
    ring

private lemma geom_div_sub_one_prime {q : ℕ} (hq : 2 ≤ q) (l : ℕ) :
    (q ^ (l + 1) - 1) / (q - 1) = ∑ r ∈ Finset.range (l + 1), q ^ r := by
  rw [← geom_sum_mul_sub_one_prime q (l + 1) (by omega), Nat.mul_div_cancel_left _ (by omega)]

private lemma sum_ico_sub_pow_eq (q : ℕ) {k l : ℕ} (hl : l < k) :
    ∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), q ^ (k - 1 - i) =
      ∑ r ∈ Finset.Ico 1 (l + 1), q ^ r := by
  refine Finset.sum_bij (fun i _ ↦ k - 1 - i)
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).2; omega,
      by have := (Finset.mem_Ico.mp hi).1; omega⟩)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := (Finset.mem_Ico.mp hi₁).2; have h2 := (Finset.mem_Ico.mp hi₂).2; omega)
    (fun r hr ↦
      have hr' := Finset.mem_Ico.mp hr
      ⟨k - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma finrank_sub_finrank_subspaceMul_le_one_of_prime {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] (hm : (Module.finrank F E).Prime) {U₁ U₂ : Submodule F E}
    (hU₂ : 1 ≤ Module.finrank F U₂) (hU₁m : Module.finrank F U₁ < Module.finrank F E)
    (heq : Module.finrank F U₁ = Module.finrank F U₂) :
    Module.finrank F E - Module.finrank F (subspaceMul (traceDualOne F U₁) U₂) ≤ 1 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have htr : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finite
  have hdual_cod := finrank_traceDualOne_add_finrank htr U₁
  have hdual_pos : 1 ≤ Module.finrank F (traceDualOne F U₁) := by omega
  by_cases hle : Module.finrank F (subspaceMul (traceDualOne F U₁) U₂) ≤ Module.finrank F E - 1
  · have hcd := finrank_subspaceMul_ge_add_sub_one hm hdual_pos hU₂ hle
    omega
  · have htop : Module.finrank F (subspaceMul (traceDualOne F U₁) U₂) ≤ Module.finrank F E :=
      Submodule.finrank_le _
    omega

/-- **Corollary 4.7 (`cor:boundminimumprime`, `eq:upperboundminimumprime`, L1148–1169)**: when
`m = [E : F]` is prime, any completely decomposable `[n, k]` code `C` of type `ns` with trailing
multiplicity `l + 1` satisfies
`(q^m - 1)(l + 1) ≤ A_{n_k}(C) ≤ (q^m - 1)(q^{l+1} - 1)/(q - 1)`. -/
theorem codeWeightCount_min_bounds_of_prime {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] (hm : (Module.finrank F E).Prime) {n k : ℕ} (hk : 1 ≤ k)
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) {l : ℕ} (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) :
    let q := Nat.card F
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    (q ^ m - 1) * (l + 1) ≤ codeWeightCount F C nk ∧
      codeWeightCount F C nk ≤ (q ^ m - 1) * ((q ^ (l + 1) - 1) / (q - 1)) ∧
      (q - 1) ∣ (q ^ (l + 1) - 1) := by
  dsimp only
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  let q := Nat.card F
  let m := Module.finrank F E
  let nk := ns ⟨k - 1, by omega⟩
  have hdvd : (q - 1) ∣ (q ^ (l + 1) - 1) :=
    ⟨∑ r ∈ Finset.range (l + 1), q ^ r, (geom_sum_mul_sub_one_prime q (l + 1) (by omega)).symm⟩
  have hdiv := geom_div_sub_one_prime hq l
  have hlow := (codeWeightCount_min_bounds F hk hC hl hconst hprev).1
  refine ⟨hlow, ?_, hdvd⟩
  obtain ⟨Us, hUs, hcount⟩ :=
    codeWeightCount_min_of_isCompletelyDecomposableType F hk hC hl hconst hprev
  have hE : Nat.card E = q ^ m := Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [hcount, hE, hdiv]
  split_ifs with hl0
  · subst hl0
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one]
    exact le_rfl
  · refine Nat.mul_le_mul_left _ ?_
    have hj_le : ∀ i h : Fin k, k - 1 - l ≤ i.1 → k - 1 - l ≤ h.1 →
        m - Module.finrank F (subspaceMul (traceDualOne F (Us i)) (Us h)) ≤ 1 := by
      intro i h hi hh
      have hUi : Module.finrank F (Us i) = nk := (hUs i).trans (hconst i hi)
      have hUh : Module.finrank F (Us h) = nk := (hUs h).trans (hconst h hh)
      have hnk1 : 1 ≤ nk := hC.2.1 ⟨k - 1, by omega⟩
      have hnkm : nk < m := hC.2.2.1 ⟨k - 1, by omega⟩
      exact finrank_sub_finrank_subspaceMul_le_one_of_prime hm (by omega) (by omega)
        (hUi.trans hUh.symm)
    have hterm_le : ∀ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
        (∏ h ∈ (Finset.Ioo i.1 k).attach, q ^ (m - Module.finrank F (subspaceMul
          (traceDualOne F (Us ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩))
          (Us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))) ≤ q ^ (k - 1 - i.1) := by
      intro i _
      have hi_ico := Finset.mem_Ico.mp i.2
      calc _ ≤ ∏ _ ∈ (Finset.Ioo i.1 k).attach, q := Finset.prod_le_prod fun h _ ↦ by
            have hh_ioo := Finset.mem_Ioo.mp h.2
            have hle_j := hj_le ⟨i.1, by omega⟩ ⟨h.1, hh_ioo.2⟩ hi_ico.1
              (by change k - 1 - l ≤ h.1; omega)
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ q) hle_j
        _ = q ^ (k - 1 - i.1) := by
            rw [Finset.prod_const, Finset.card_attach, Nat.card_Ioo, Nat.sub_right_comm]
    have hsum_le : (∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
          ∏ h ∈ (Finset.Ioo i.1 k).attach, q ^ (m - Module.finrank F (subspaceMul
            (traceDualOne F (Us ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩))
            (Us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))) + 1 ≤
        (∑ r ∈ Finset.Ico 1 (l + 1), q ^ r) + q ^ 0 := by
      refine Nat.add_le_add ((Finset.sum_le_sum hterm_le).trans_eq ?_) (by simp)
      rw [Finset.sum_attach (Finset.Ico (k - 1 - l) (k - 1)) (fun i ↦ q ^ (k - 1 - i)),
        sum_ico_sub_pow_eq q hl]
    refine hsum_le.trans_eq ?_
    rw [show Finset.range (l + 1) = insert 0 (Finset.Ico 1 (l + 1)) by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), add_comm]

/-- **Remark 4.8 (`rk:equalityweightminimum`, L1173–1179)**: when `[E : F]` is prime and
`1 ≤ l < k`, a block-diagonal code attains the prime upper bound iff
`dim_F (U_i^{⊥*} U_h) = [E : F] - 1` for all `k - 1 - l ≤ i < h < k`. -/
theorem eq_prime_upper_bound_iff_finrank_subspaceMul_eq_sub_one {F E : Type*} [Field F]
    [Finite F] [Field E] [Finite E] [Algebra F E] (hm : (Module.finrank F E).Prime) {k : ℕ}
    (hk : 1 ≤ k) {ns : Fin k → ℕ} (hant : Antitone ns) (hge : ∀ i, 1 ≤ ns i)
    (hlt : ∀ i, ns i < Module.finrank F E) {us : ∀ i : Fin k, Fin (ns i) → E}
    (hus : ∀ i, rankWeight F (us i) = ns i) {l : ℕ} (hl1 : 1 ≤ l) (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) :
    codeWeightCount F (blockDiagMatrix us).generatedBy (ns ⟨k - 1, by omega⟩) =
        (Nat.card F ^ Module.finrank F E - 1) *
          ((Nat.card F ^ (l + 1) - 1) / (Nat.card F - 1)) ↔
      ∀ i h : Fin k, k - 1 - l ≤ i.1 → i < h →
        Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
          (Submodule.span F (Set.range (us h)))) = Module.finrank F E - 1 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let m := Module.finrank F E
  let nk := ns ⟨k - 1, by omega⟩
  let q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  have hdiv := geom_div_sub_one_prime hq l
  have hcount := codeWeightCount_min_of_blockDiagMatrix F hk hant hge hus hl hconst hprev
  have hE : Nat.card E = q ^ m := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hl0 : l ≠ 0 := by omega
  rw [hcount, hE, hdiv]
  split_ifs with h_eq
  · exact absurd h_eq hl0
  let fac : ℕ → ℕ → ℕ := fun i h ↦
    if hi : i < k then if hh : h < k then
      q ^ (m - Module.finrank F (subspaceMul
        (traceDualOne F (Submodule.span F (Set.range (us ⟨i, hi⟩))))
        (Submodule.span F (Set.range (us ⟨h, hh⟩)))))
    else 1 else 1
  have hsum_rew :
      (∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
          ∏ h ∈ (Finset.Ioo i.1 k).attach,
            q ^ (m - Module.finrank F (subspaceMul
              (traceDualOne F (Submodule.span F (Set.range (us ⟨i.1,
                by have := (Finset.mem_Ico.mp i.2).2; omega⟩))))
              (Submodule.span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))))) =
        ∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), ∏ h ∈ Finset.Ioo i k, fac i h := by
    rw [← Finset.sum_attach (Finset.Ico (k - 1 - l) (k - 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_attach (Finset.Ioo i.1 k)]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    have hi_k : i.1 < k := by have := (Finset.mem_Ico.mp i.2).2; omega
    have hh_k : h.1 < k := (Finset.mem_Ioo.mp h.2).2
    simp [fac, hi_k, hh_k, q, m]
  change (q ^ m - 1) * ((∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach, _) + 1) =
    (q ^ m - 1) * ∑ r ∈ Finset.range (l + 1), q ^ r ↔ _
  rw [hsum_rew]
  have hqm : 0 < q ^ m - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) hm.ne_zero)
  have hsum_range : ∑ r ∈ Finset.range (l + 1), q ^ r =
      (∑ r ∈ Finset.Ico 1 (l + 1), q ^ r) + 1 := by
    rw [show Finset.range (l + 1) = insert 0 (Finset.Ico 1 (l + 1)) by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), pow_zero, add_comm]
  rw [hsum_range, ← sum_ico_sub_pow_eq q hl]
  constructor
  · intro heq
    have hsum_eq := Nat.eq_of_mul_eq_mul_left hqm heq
    have hsum_att : (∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), ∏ h ∈ Finset.Ioo i k, fac i h) =
        ∑ i ∈ Finset.Ico (k - 1 - l) (k - 1), q ^ (k - 1 - i) := by omega
    have hj_le : ∀ i h : Fin k, k - 1 - l ≤ i.1 → k - 1 - l ≤ h.1 →
        m - Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
          (Submodule.span F (Set.range (us h)))) ≤ 1 := by
      intro i h hi hh
      have hUi : Module.finrank F (Submodule.span F (Set.range (us i))) = nk := by
        rw [← rankWeight_def, hus i, hconst i hi]
      have hUh : Module.finrank F (Submodule.span F (Set.range (us h))) = nk := by
        rw [← rankWeight_def, hus h, hconst h hh]
      have hnk1 : 1 ≤ nk := hge ⟨k - 1, by omega⟩
      have hnkm : nk < m := hlt ⟨k - 1, by omega⟩
      exact finrank_sub_finrank_subspaceMul_le_one_of_prime hm (by omega) (by omega)
        (hUi.trans hUh.symm)
    have hfac_le : ∀ i h : ℕ, k - 1 - l ≤ i → i < k → k - 1 - l ≤ h → h < k →
        fac i h ≤ q := by
      intro i h hi hik hh hhk
      dsimp only [fac]
      rw [dite_eq_left hik, dite_eq_left hhk]
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ q)
        (hj_le ⟨i, hik⟩ ⟨h, hhk⟩ hi hh)
    have hfac_pos : ∀ i h : ℕ, 1 ≤ fac i h := fun i h ↦ by
      dsimp only [fac]
      split_ifs
      · exact Nat.one_le_pow _ q (by omega)
      · exact le_rfl
      · exact le_rfl
    have hterm_le : ∀ i ∈ Finset.Ico (k - 1 - l) (k - 1),
        (∏ h ∈ Finset.Ioo i k, fac i h) ≤ q ^ (k - 1 - i) := fun i hi ↦ by
      have hi_ico := Finset.mem_Ico.mp hi
      calc ∏ h ∈ Finset.Ioo i k, fac i h
          ≤ ∏ _ ∈ Finset.Ioo i k, q := Finset.prod_le_prod fun h hh ↦
            hfac_le i h hi_ico.1 (by omega) (by have := (Finset.mem_Ioo.mp hh).1; omega)
              (Finset.mem_Ioo.mp hh).2
        _ = q ^ (k - 1 - i) := by
            rw [Finset.prod_const, Nat.card_Ioo, Nat.sub_right_comm]
    have hterm_eq : ∀ i ∈ Finset.Ico (k - 1 - l) (k - 1),
        (∏ h ∈ Finset.Ioo i k, fac i h) = q ^ (k - 1 - i) := by
      intro i hi
      by_contra hlt_i
      have hstrict := lt_of_le_of_ne (hterm_le i hi) hlt_i
      have hlt_sum := Finset.sum_lt_sum (fun j hj ↦ hterm_le j hj) ⟨i, hi, hstrict⟩
      omega
    intro i h hi hih
    have hi_mem : i.1 ∈ Finset.Ico (k - 1 - l) (k - 1) :=
      Finset.mem_Ico.mpr ⟨hi, by have : i.1 < h.1 := hih; omega⟩
    have hh_mem : h.1 ∈ Finset.Ioo i.1 k := Finset.mem_Ioo.mpr ⟨hih, h.2⟩
    have hti := hterm_eq i.1 hi_mem
    rw [show q ^ (k - 1 - i.1) = ∏ _ ∈ Finset.Ioo i.1 k, q by
      rw [Finset.prod_const, Nat.card_Ioo, Nat.sub_right_comm]] at hti
    have hfac_eq : ∀ b ∈ Finset.Ioo i.1 k, fac i.1 b = q := by
      intro b hb
      by_contra hne_b
      have hb_ico := Finset.mem_Ioo.mp hb
      have hle_b := hfac_le i.1 b hi i.2 (by omega) hb_ico.2
      have hstrict_b := lt_of_le_of_ne hle_b hne_b
      have hrem_le : (∏ b' ∈ (Finset.Ioo i.1 k).erase b, fac i.1 b') ≤
          ∏ _ ∈ (Finset.Ioo i.1 k).erase b, q :=
        Finset.prod_le_prod fun b' hb' ↦
          have hb'_mem := Finset.mem_of_mem_erase hb'
          hfac_le i.1 b' hi i.2 (by have := (Finset.mem_Ioo.mp hb'_mem).1; omega)
            (Finset.mem_Ioo.mp hb'_mem).2
      have hrem_pos : 1 ≤ ∏ b' ∈ (Finset.Ioo i.1 k).erase b, fac i.1 b' :=
        Finset.one_le_prod fun b' _ ↦ hfac_pos i.1 b'
      have hlhs : ∏ b' ∈ Finset.Ioo i.1 k, fac i.1 b' =
          fac i.1 b * ∏ b' ∈ (Finset.Ioo i.1 k).erase b, fac i.1 b' :=
        (Finset.mul_prod_erase (Finset.Ioo i.1 k) (fac i.1) hb).symm
      have hrhs : (∏ _ ∈ Finset.Ioo i.1 k, q) =
          q * ∏ _ ∈ (Finset.Ioo i.1 k).erase b, q :=
        (Finset.mul_prod_erase (Finset.Ioo i.1 k) (fun _ ↦ q) hb).symm
      nlinarith
    have heq_pow := hfac_eq h.1 hh_mem
    dsimp only [fac] at heq_pow
    rw [dite_eq_left i.2, dite_eq_left h.2] at heq_pow
    have heq_exp := Nat.pow_right_injective hq (heq_pow.trans (pow_one q).symm)
    simp only [Fin.eta] at heq_exp
    have hm2 : 2 ≤ m := hm.two_le
    have hle_m : Module.finrank F (subspaceMul
        (traceDualOne F (Submodule.span F (Set.range (us i))))
        (Submodule.span F (Set.range (us h)))) ≤ m := Submodule.finrank_le _
    omega
  · intro heq_mul
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ico := Finset.mem_Ico.mp hi
    calc ∏ h ∈ Finset.Ioo i k, fac i h
        = ∏ _ ∈ Finset.Ioo i k, q := Finset.prod_congr rfl fun h hh ↦ by
          have hh_ioo := Finset.mem_Ioo.mp hh
          dsimp only [fac]
          rw [dite_eq_left (by omega : i < k), dite_eq_left hh_ioo.2,
            heq_mul ⟨i, by omega⟩ ⟨h, hh_ioo.2⟩ hi_ico.1 hh_ioo.1,
            Nat.sub_sub_self hm.pos, pow_one]
      _ = q ^ (k - 1 - i) := by rw [Finset.prod_const, Nat.card_Ioo, Nat.sub_right_comm]

end PrimeBounds

/-! ### 2. Prime Characterization & Constant-Block Corollary (`th:charshortnedpunct`,
`cor:maximumnumeberprime`) -/

section PrimeCharacterization

private lemma subspaceStabIntermediateField_eq_bot_of_prime {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hm : (Module.finrank F E).Prime)
    {U : Submodule F E} (hU1 : 1 ≤ Module.finrank F U)
    (hUm : Module.finrank F U < Module.finrank F E) :
    subspaceStabIntermediateField F U = ⊥ := by
  let K := subspaceStabIntermediateField F U
  have hKdvd_m : Module.finrank F K ∣ Module.finrank F E :=
    ⟨Module.finrank K E, (Module.finrank_mul_finrank F K E).symm⟩
  have hKdvd_U : Module.finrank F K ∣ Module.finrank F U := by
    let S' : Submodule K E :=
      { carrier := U
        zero_mem' := U.zero_mem
        add_mem' := U.add_mem
        smul_mem' := fun c _ hu ↦ (mem_subspaceStabIntermediateField_iff F).mp c.2 _ hu }
    let eS : S' ≃ₗ[F] U :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨Module.finrank K S', ?_⟩
    rw [Module.finrank_mul_finrank F K S', eS.finrank_eq]
  rcases hm.eq_one_or_self_of_dvd _ hKdvd_m with hK1 | hKm
  · exact (IntermediateField.eq_of_le_of_finrank_le bot_le
      (by rw [IntermediateField.finrank_bot, hK1])).symm
  · exfalso
    have := Nat.le_of_dvd hU1 hKdvd_U
    omega

/-- In a prime-degree finite-field extension `E / F`, every proper nonzero `F`-subspace `U ≤ E`
satisfies `dim_F (U^{⊥*} U) = [E : F] - 1`. -/
theorem finrank_subspaceMul_traceDualOne_self_eq_sub_one_of_prime {F E : Type*} [Field F]
    [Field E] [Finite E] [Algebra F E] (hm : (Module.finrank F E).Prime)
    {U : Submodule F E} (hU1 : 1 ≤ Module.finrank F U)
    (hUm : Module.finrank F U < Module.finrank F E) :
    Module.finrank F (subspaceMul (traceDualOne F U) U) = Module.finrank F E - 1 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have htr : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finite
  have hstab := subspaceStabIntermediateField_eq_bot_of_prime hm hU1 hUm
  have hdual : traceDualOne F (subspaceMul (traceDualOne F U) U) =
      (⊥ : IntermediateField F E).toSubmodule := by
    ext x
    rw [mem_traceDualOne_subspaceMul_traceDualOne_iff F htr,
      ← mem_subspaceStabIntermediateField_iff, hstab]
    rfl
  have hcod := finrank_traceDualOne_add_finrank htr (subspaceMul (traceDualOne F U) U)
  have hbot_dim : Module.finrank F (⊥ : IntermediateField F E).toSubmodule = 1 := by
    have eK : (⊥ : IntermediateField F E).toSubmodule ≃ₗ[F] (⊥ : IntermediateField F E) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eK.finrank_eq, IntermediateField.finrank_bot]
  rw [hdual, hbot_dim] at hcod
  omega

private lemma map_funCongrLeft_comp_prime {E : Type*} [Field E] {A B C : ℕ}
    (h1 : A = B) (h2 : B = C) (D : TauCeti.LinearCode E (Fin A)) :
    D.map (LinearEquiv.funCongrLeft E E (finCongr (h1.trans h2)).symm).toLinearMap =
      (D.map (LinearEquiv.funCongrLeft E E (finCongr h1).symm).toLinearMap).map
        (LinearEquiv.funCongrLeft E E (finCongr h2).symm).toLinearMap := by
  ext y
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d ∘ (finCongr h1).symm, ⟨d, hd, rfl⟩, funext fun _ ↦ rfl⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨d, hd, funext fun _ ↦ rfl⟩

/-- **Theorem 4.9 (`th:charshortnedpunct`, L1185–1232)**: in a prime-degree extension `E / F`,
a completely decomposable `[n, k]` code `C` of type `ns` (`1 ≤ l < k`, `n_k = ... = n_{k-l} ≠
n_{k-l-1}`) attains `A_{n_k}(C) = (q^m - 1)(q^{l+1} - 1)/(q - 1)` if and only if the last `l + 1`
blocks are up to equivalence identical copies of some `[n_k, 1]` MRD code `⟨u⟩_E` with
`dim_F (U^{⊥*} U) = m - 1` where `U = ⟨u_1, ..., u_{n_k}⟩_F` (equivalently `Π(C, k - 1 - l)` is
equivalent to `⨁_{i=0}^l ⟨u⟩_E`). -/
theorem char_max_minWeight_prime {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] (hm : (Module.finrank F E).Prime) {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) {l : ℕ} (hl1 : 1 ≤ l) (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) :
    let q := Nat.card F
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    codeWeightCount F C nk = (q ^ m - 1) * ((q ^ (l + 1) - 1) / (q - 1)) ↔
      ∃ (u : Fin nk → E) (hn : n = ∑ i : Fin k, ns i) (us : ∀ i : Fin k, Fin (ns i) → E),
        rankWeight F u = nk ∧
        Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range u)))
          (Submodule.span F (Set.range u))) = m - 1 ∧
        (∀ i : Fin k, rankWeight F (us i) = ns i) ∧
        AreRankCodeEquiv F
          (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
          (piDirectSum fun i : Fin k ↦ Submodule.span E {us i}) ∧
        (∀ (i : Fin k) (hi : k - 1 - l ≤ i.1), us i = u ∘ finCongr (hconst i hi)) ∧
        (∃ hn_p : (∑ j : Fin (k - (k - 1 - l)), ns (puncturedBlockIdx k (k - 1 - l) j)) =
            ∑ _ : Fin (l + 1), nk,
          AreRankCodeEquiv F
            ((puncturedBlockCode us (k - 1 - l)).map
              (LinearEquiv.funCongrLeft E E (finCongr hn_p).symm).toLinearMap)
            (piDirectSum fun _ : Fin (l + 1) ↦ Submodule.span E {u})) := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have htr : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finite
  have hk : 1 ≤ k := by omega
  let nk := ns ⟨k - 1, by omega⟩
  constructor
  · intro heq
    obtain ⟨hant, hge, hlt, hn, us₀, hus₀, heqC⟩ := hC
    have hcount_eq : codeWeightCount F (blockDiagMatrix us₀).generatedBy nk =
        codeWeightCount F C nk := by
      rw [generatedBy_blockDiagMatrix, codeWeightCount_eq_of_areRankCodeEquiv F heqC,
        codeWeightCount_map_funCongrLeft]
    have heq_mul := (eq_prime_upper_bound_iff_finrank_subspaceMul_eq_sub_one hm hk hant hge hlt
      hus₀ hl1 hl hconst hprev).mp (hcount_eq.trans heq)
    let i₀ : Fin k := ⟨k - 1 - l, by omega⟩
    let u : Fin nk → E := us₀ i₀ ∘ finCongr (hconst i₀ (by dsimp [i₀]; omega)).symm
    have hu_wt : rankWeight F u = nk := by
      rw [rankWeight_comp_equiv, hus₀ i₀, hconst i₀ (by dsimp [i₀]; omega)]
    have hu_sp : Submodule.span F (Set.range u) = Submodule.span F (Set.range (us₀ i₀)) := by
      dsimp only [u]
      rw [Set.range_comp, (finCongr (hconst i₀ (by dsimp [i₀]; omega)).symm).range_eq_univ,
        Set.image_univ]
    have hblock_rel : ∀ (i : Fin k), k - 1 - l ≤ i.1 →
        ∃ c : E, c ≠ 0 ∧
          Submodule.span F (Set.range (us₀ i)) =
            leftMulSubspace c (Submodule.span F (Set.range u)) :=
      fun i hi ↦ by
        rcases eq_or_lt_of_le hi with heqi | hlti
        · have hii₀ : i = i₀ := Fin.ext heqi.symm
          subst hii₀
          exact ⟨1, one_ne_zero, by rw [leftMulSubspace_one, hu_sp]⟩
        · have hU₀i : Module.finrank F (Submodule.span F (Set.range (us₀ i))) =
              Module.finrank F E -
                Module.finrank F (traceDualOne F (Submodule.span F (Set.range (us₀ i₀)))) := by
            have hcod := finrank_traceDualOne_add_finrank htr
              (Submodule.span F (Set.range (us₀ i₀)))
            have hdim_i₀ : Module.finrank F (Submodule.span F (Set.range (us₀ i₀))) = nk := by
              rw [← rankWeight_def, hus₀ i₀, hconst i₀ (by dsimp [i₀]; omega)]
            have hdim_i : Module.finrank F (Submodule.span F (Set.range (us₀ i))) = nk := by
              rw [← rankWeight_def, hus₀ i, hconst i hi]
            omega
          obtain ⟨c, hc0, hceq⟩ :=
            exists_eq_leftMulSubspace_traceDualOne_of_finrank_subspaceMul_eq_sub_one_of_isSeparable
              hU₀i (heq_mul i₀ i (by dsimp [i₀]; omega) (Fin.lt_def.mpr hlti))
          rw [traceDualOne_traceDualOne htr, ← hu_sp] at hceq
          exact ⟨c, hc0, hceq⟩
    let us : ∀ i : Fin k, Fin (ns i) → E := fun i ↦
      if hi : k - 1 - l ≤ i.1 then u ∘ finCongr (hconst i hi) else us₀ i
    have hus_wt : ∀ i : Fin k, rankWeight F (us i) = ns i := fun i ↦ by
      dsimp only [us]
      split_ifs with hi
      · rw [rankWeight_comp_equiv, hu_wt, hconst i hi]
      · exact hus₀ i
    have hus_sp : ∀ (i : Fin k) (hi : k - 1 - l ≤ i.1),
        Submodule.span F (Set.range (us i)) = Submodule.span F (Set.range u) := fun i hi ↦ by
      dsimp only [us]
      rw [dite_eq_left hi, Set.range_comp, (finCongr (hconst i hi)).range_eq_univ, Set.image_univ]
    choose c_fn hc0_fn hc_eq_fn using fun i : {i : Fin k // k - 1 - l ≤ i.1} ↦ hblock_rel i.1 i.2
    let d : Fin k → E := fun i ↦ if hi : k - 1 - l ≤ i.1 then c_fn ⟨i, hi⟩ else 1
    have hd0 : ∀ i, d i ≠ 0 := fun i ↦ by
      dsimp only [d]
      split_ifs with hi
      · exact hc0_fn ⟨i, hi⟩
      · exact one_ne_zero
    have hu₀_ne : ∀ i, us₀ i ≠ 0 := fun i h0 ↦ by
      have := hus₀ i; simp [h0] at this; have := hge i; omega
    have hspan_rel : ∀ i, Submodule.span F (Set.range (us₀ i)) =
        leftMulSubspace (d i) (Submodule.span F (Set.range (us i))) := fun i ↦ by
      dsimp only [d]
      split_ifs with hi
      · rw [hus_sp i hi]
        exact hc_eq_fn ⟨i, hi⟩
      · have hus_i : us i = us₀ i := dite_eq_right hi
        rw [hus_i, leftMulSubspace_one]
    have heq_C_us : AreRankCodeEquiv F
        (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
        (piDirectSum fun i : Fin k ↦ Submodule.span E {us i}) :=
      areRankCodeEquiv_trans F heqC
        (areRankCodeEquiv_diag_leftMulSubspace F hu₀_ne hd0 hspan_rel)
    have hus_last : ∀ (i : Fin k) (hi : k - 1 - l ≤ i.1), us i = u ∘ finCongr (hconst i hi) :=
      fun i hi ↦ dite_eq_left hi
    have hk_p : k - (k - 1 - l) = l + 1 := by omega
    have hns_p : ∀ j : Fin (k - (k - 1 - l)),
        ns (puncturedBlockIdx k (k - 1 - l) j) = nk := fun j ↦
      hconst (puncturedBlockIdx k (k - 1 - l) j) (by simp)
    have hus_p : ∀ j : Fin (k - (k - 1 - l)),
        us (puncturedBlockIdx k (k - 1 - l) j) = u ∘ finCongr (hns_p j) := fun j ↦
      hus_last (puncturedBlockIdx k (k - 1 - l) j) (by simp)
    obtain ⟨hn_p, e_p, heq_p⟩ := piDirectSum_block_equiv_of_eq hk_p
      (fun j ↦ us (puncturedBlockIdx k (k - 1 - l) j)) (fun _ ↦ u) hns_p hus_p
    have hu_mul : Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range u)))
        (Submodule.span F (Set.range u))) = Module.finrank F E - 1 :=
      finrank_subspaceMul_traceDualOne_self_eq_sub_one_of_prime hm
        (by rw [← rankWeight_def, hu_wt]; exact hge ⟨k - 1, by omega⟩)
        (by rw [← rankWeight_def, hu_wt]; exact hlt ⟨k - 1, by omega⟩)
    refine ⟨u, hn, us, hu_wt, hu_mul, hus_wt, heq_C_us, hus_last, ⟨hn_p, ?_⟩⟩
    rw [puncturedBlockCode_def, ← heq_p]
    exact areRankCodeEquiv_perm_finCongr F e_p hn_p _
  · rintro ⟨u, hn, us, _, hu_mul, hus_wt, heq_C_us, hus_last, _⟩
    have hcount_eq : codeWeightCount F (blockDiagMatrix us).generatedBy nk =
        codeWeightCount F C nk := by
      rw [generatedBy_blockDiagMatrix, codeWeightCount_eq_of_areRankCodeEquiv F heq_C_us,
        codeWeightCount_map_funCongrLeft]
    rw [← hcount_eq]
    refine (eq_prime_upper_bound_iff_finrank_subspaceMul_eq_sub_one hm hk hC.1 hC.2.1 hC.2.2.1
      hus_wt hl1 hl hconst hprev).mpr fun i h hi hih ↦ ?_
    have hh : k - 1 - l ≤ h.1 := by have : i.1 < h.1 := hih; omega
    have hUi : Submodule.span F (Set.range (us i)) = Submodule.span F (Set.range u) := by
      rw [hus_last i hi, Set.range_comp, (finCongr (hconst i hi)).range_eq_univ, Set.image_univ]
    have hUh : Submodule.span F (Set.range (us h)) = Submodule.span F (Set.range u) := by
      rw [hus_last h hh, Set.range_comp, (finCongr (hconst h hh)).range_eq_univ, Set.image_univ]
    rw [hUi, hUh]
    exact hu_mul

/-- **Corollary 4.10 (`cor:maximumnumeberprime`, L1240–1251)**: for prime `m = [E : F]` and all
`k ≥ 1`, a completely decomposable `[n, k]` code `C` of constant type `(n_k, ..., n_k)` attains
`A_{n_k}(C) = (q^m - 1)(q^k - 1)/(q - 1)` if and only if `C` is `GL(n, F)`-equivalent to
`⨁_{i=1}^k ⟨u⟩_E` for some `u : Fin n_k → E` of rank weight `n_k` satisfying
`dim_F (U^{⊥*} U) = m - 1` where `U = ⟨u_1, ..., u_{n_k}⟩_F`. -/
theorem char_max_minWeight_equal_blocks_prime {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] (hm : (Module.finrank F E).Prime) {n k : ℕ} (hk : 1 ≤ k)
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) (hequal : ∀ i j : Fin k, ns i = ns j) :
    let q := Nat.card F
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    codeWeightCount F C nk = (q ^ m - 1) * ((q ^ k - 1) / (q - 1)) ↔
      ∃ (u : Fin nk → E) (hn' : n = ∑ _ : Fin k, nk),
        rankWeight F u = nk ∧
        Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range u)))
          (Submodule.span F (Set.range u))) = m - 1 ∧
        AreRankCodeEquiv F
          (C.map (LinearEquiv.funCongrLeft E E (finCongr hn').symm).toLinearMap)
          (piDirectSum fun _ : Fin k ↦ Submodule.span E {u}) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  let nk := ns ⟨k - 1, by omega⟩
  let q := Nat.card F
  let m := Module.finrank F E
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hconst : ∀ i : Fin 1, 1 - 1 - 0 ≤ i.1 → ns i = nk :=
      fun i _ ↦ hequal i ⟨0, Nat.zero_lt_one⟩
    have hbounds := codeWeightCount_min_bounds_of_prime hm hk hC (l := 0) Nat.zero_lt_one hconst
      (fun i hi ↦ by omega)
    have hdiv1 : (q ^ 1 - 1) / (q - 1) = 1 := by
      rw [pow_one, Nat.div_self (Nat.sub_pos_of_lt hq)]
    have hlhs : codeWeightCount F C nk = (q ^ m - 1) * ((q ^ 1 - 1) / (q - 1)) := by
      dsimp only [q, m, nk] at hbounds ⊢
      rw [hdiv1, mul_one] at hbounds ⊢
      omega
    obtain ⟨_, hge, hlt, hn, us, hus, heqC⟩ := hC
    let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let u : Fin nk → E := us i₀ ∘ finCongr (hequal i₀ i₀).symm
    have hu_wt : rankWeight F u = nk := by
      rw [rankWeight_comp_equiv, hus i₀]
    have hu_mul : Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range u)))
        (Submodule.span F (Set.range u))) = m - 1 :=
      finrank_subspaceMul_traceDualOne_self_eq_sub_one_of_prime hm
        (by rw [← rankWeight_def, hu_wt]; exact hge i₀)
        (by rw [← rankWeight_def, hu_wt]; exact hlt i₀)
    have hns_all : ∀ i : Fin 1, ns i = nk := fun i ↦ hequal i i₀
    have hus_all : ∀ i : Fin 1, us i = u ∘ finCongr (hns_all i) := fun i ↦ by
      have hi : i = i₀ := Subsingleton.elim i i₀
      subst hi
      rfl
    obtain ⟨hn_all, e_all, heq_all⟩ :=
      piDirectSum_block_equiv_of_eq rfl us (fun _ ↦ u) hns_all hus_all
    have hrhs : ∃ (u : Fin nk → E) (hn' : n = ∑ _ : Fin 1, nk),
        rankWeight F u = nk ∧
        Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range u)))
          (Submodule.span F (Set.range u))) = m - 1 ∧
        AreRankCodeEquiv F
          (C.map (LinearEquiv.funCongrLeft E E (finCongr hn').symm).toLinearMap)
          (piDirectSum fun _ : Fin 1 ↦ Submodule.span E {u}) := by
      refine ⟨u, hn.trans hn_all, hu_wt, hu_mul, ?_⟩
      rw [map_funCongrLeft_comp_prime hn hn_all C]
      refine areRankCodeEquiv_trans F
        (areRankCodeEquiv_map_funCongrLeft F (finCongr hn_all).symm heqC) ?_
      rw [← heq_all]
      exact areRankCodeEquiv_perm_finCongr F e_all hn_all _
    exact ⟨fun _ ↦ hrhs, fun _ ↦ hlhs⟩
  · have hconst : ∀ i : Fin k, k - 1 - (k - 1) ≤ i.1 → ns i = nk :=
      fun i _ ↦ hequal i ⟨k - 1, by omega⟩
    have hprev : ∀ i : Fin k, i.1 < k - 1 - (k - 1) → nk < ns i := fun i hi ↦ by omega
    have hsub : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have hchar := char_max_minWeight_prime hm hC (l := k - 1) (by omega) (by omega) hconst hprev
    dsimp only at hchar ⊢
    rw [hsub] at hchar
    rw [hchar]
    constructor
    · rintro ⟨u, hn, us, hu_wt, hu_mul, _, heq_us, hus_last, _⟩
      have hns_all : ∀ i : Fin k, ns i = nk := fun i ↦ hconst i (by omega)
      have hus_all : ∀ i : Fin k, us i = u ∘ finCongr (hns_all i) :=
        fun i ↦ hus_last i (by omega)
      obtain ⟨hn_all, e_all, heq_all⟩ :=
        piDirectSum_block_equiv_of_eq rfl us (fun _ ↦ u) hns_all hus_all
      refine ⟨u, hn.trans hn_all, hu_wt, hu_mul, ?_⟩
      rw [map_funCongrLeft_comp_prime hn hn_all C]
      refine areRankCodeEquiv_trans F
        (areRankCodeEquiv_map_funCongrLeft F (finCongr hn_all).symm heq_us) ?_
      rw [← heq_all]
      exact areRankCodeEquiv_perm_finCongr F e_all hn_all _
    · rintro ⟨u, hn', hu_wt, hu_mul, heq_u⟩
      have hn : n = ∑ i : Fin k, ns i := hC.2.2.2.1
      have hns_all : ∀ i : Fin k, ns i = nk := fun i ↦ hconst i (by omega)
      let us : ∀ i : Fin k, Fin (ns i) → E := fun i ↦ u ∘ finCongr (hns_all i)
      have hus_wt : ∀ i : Fin k, rankWeight F (us i) = ns i := fun i ↦ by
        rw [rankWeight_comp_equiv, hu_wt, hns_all i]
      obtain ⟨hn_all, e_all, heq_all⟩ :=
        piDirectSum_block_equiv_of_eq rfl us (fun _ ↦ u) hns_all (fun _ ↦ rfl)
      have heq_C_us : AreRankCodeEquiv F
          (C.map (LinearEquiv.funCongrLeft E E (finCongr hn).symm).toLinearMap)
          (piDirectSum fun i : Fin k ↦ Submodule.span E {us i}) := by
        have hcomp : hn' = hn.trans hn_all := Subsingleton.elim _ _
        subst hcomp
        rw [map_funCongrLeft_comp_prime hn hn_all C] at heq_u
        have heq_map := areRankCodeEquiv_map_funCongrLeft F (finCongr hn_all) heq_u
        have hback : ∀ D : TauCeti.LinearCode E (Fin (∑ i, ns i)),
            (D.map (LinearEquiv.funCongrLeft E E (finCongr hn_all).symm).toLinearMap).map
              (LinearEquiv.funCongrLeft E E (finCongr hn_all)).toLinearMap = D := fun D ↦ by
          ext y
          simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          exact ⟨fun ⟨_, ⟨d, hd, rfl⟩, hy⟩ ↦ by
              rwa [← hy, show (LinearEquiv.funCongrLeft E E (finCongr hn_all))
                ((LinearEquiv.funCongrLeft E E (finCongr hn_all).symm) d) = d from
                funext fun _ ↦ rfl],
            fun hy ↦ ⟨_, ⟨y, hy, rfl⟩, funext fun _ ↦ rfl⟩⟩
        rw [hback] at heq_map
        have heq_rev : AreRankCodeEquiv F
            ((piDirectSum fun _ : Fin k ↦ Submodule.span E {u}).map
              (LinearEquiv.funCongrLeft E E (finCongr hn_all)).toLinearMap)
            (piDirectSum fun i : Fin k ↦ Submodule.span E {us i}) := by
          rw [← heq_all]
          have h1 := areRankCodeEquiv_symm F (areRankCodeEquiv_perm_finCongr F e_all hn_all
            (piDirectSum fun i : Fin k ↦ Submodule.span E {us i}))
          have h2 := areRankCodeEquiv_map_funCongrLeft F (finCongr hn_all) h1
          rwa [hback] at h2
        exact areRankCodeEquiv_trans F heq_map heq_rev
      have hk_p : k - (k - 1 - (k - 1)) = k := by omega
      have hns_p : ∀ j : Fin (k - (k - 1 - (k - 1))),
          ns (puncturedBlockIdx k (k - 1 - (k - 1)) j) = nk := fun j ↦
        hconst (puncturedBlockIdx k (k - 1 - (k - 1)) j) (by simp)
      have hus_p : ∀ j : Fin (k - (k - 1 - (k - 1))),
          us (puncturedBlockIdx k (k - 1 - (k - 1)) j) = u ∘ finCongr (hns_p j) := fun j ↦ rfl
      obtain ⟨hn_p, e_p, heq_p⟩ := piDirectSum_block_equiv_of_eq hk_p
        (fun j ↦ us (puncturedBlockIdx k (k - 1 - (k - 1)) j)) (fun _ ↦ u) hns_p hus_p
      refine ⟨u, hn, us, hu_wt, hu_mul, hus_wt, heq_C_us, fun i _ ↦ rfl, ⟨hn_p, ?_⟩⟩
      rw [puncturedBlockCode_def, ← heq_p]
      exact areRankCodeEquiv_perm_finCongr F e_p hn_p _

end PrimeCharacterization

/-! ### 3. Minimum-Weight Count for Geometric Progression Codes (`prop:numberminimumweight`) -/

section GeomProgMinWeight

private lemma subspaceMul_geomProgSubspace {F E : Type*} [Field F] [Field E] [Algebra F E]
    (lam : E) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    subspaceMul (geomProgSubspace F lam a) (geomProgSubspace F lam b) =
      geomProgSubspace F lam (a + b - 1) := by
  apply le_antisymm
  · rw [Submodule.subspaceMul_le]
    intro x hx y hy
    rw [geomProgSubspace_def] at hx hy
    refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ geomProgSubspace F lam (a + b - 1))
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
      (fun r _ _ h ↦ by rw [smul_mul_assoc]; exact smul_mem _ r h) hx
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ ↦ geomProgVec lam a i * y ∈ geomProgSubspace F lam (a + b - 1))
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ _ h ↦ by rw [mul_smul_comm]; exact smul_mem _ r h) hy
    rintro _ ⟨j, rfl⟩
    rw [geomProgVec_apply, geomProgVec_apply, ← pow_add]
    exact pow_mem_geomProgSubspace lam (by omega)
  · rw [geomProgSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr⟩
    rw [← hr, geomProgVec_apply]
    by_cases hra : (r : ℕ) < a
    · rw [show lam ^ (r : ℕ) = lam ^ (r : ℕ) * lam ^ 0 by simp]
      exact mul_mem_subspaceMul (pow_mem_geomProgSubspace lam hra)
        (pow_mem_geomProgSubspace lam hb)
    · have hj : (r : ℕ) - (a - 1) < b := by omega
      have hpow : lam ^ (r : ℕ) = lam ^ (a - 1) * lam ^ ((r : ℕ) - (a - 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : a - 1 ≤ r)]
      rw [hpow]
      exact mul_mem_subspaceMul (pow_mem_geomProgSubspace lam (by omega : a - 1 < a))
        (pow_mem_geomProgSubspace lam hj)

private lemma finrank_subspaceMul_traceDualOne_geomProgSubspace_eq_sub_one {F E : Type*} [Field F]
    [Finite F] [Field E] [Finite E] [Algebra F E] {lam : E} {e t : ℕ}
    (he : (minpoly F lam).natDegree = e) (ht1 : 1 ≤ t) (htm : t < Module.finrank F E)
    (hte : t ≤ e) (ht_lt : 1 < e → e < Module.finrank F E → t < e) :
    Module.finrank F (subspaceMul (traceDualOne F (geomProgSubspace F lam t))
      (geomProgSubspace F lam t)) = Module.finrank F E - 1 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have htr : Algebra.trace F E ≠ 0 := trace_ne_zero_of_finite
  let m := Module.finrank F E
  let K := F⟮lam⟯
  have _ : FiniteDimensional F K := FiniteDimensional.left F K E
  have _ : FiniteDimensional K E := FiniteDimensional.right F K E
  have hK_dim : Module.finrank F K = e := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lam), he]
  have hKm : e ≤ m := by
    rw [← hK_dim, show m = Module.finrank F K * Module.finrank K E from
      (Module.finrank_mul_finrank F K E).symm]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  rcases eq_or_lt_of_le (by omega : 1 ≤ e) with rfl | he1
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    rw [geomProgSubspace_one, subspaceMul_comm, subspaceMul_span_one_left]
    have hcod := finrank_traceDualOne_add_finrank htr (Submodule.span F {(1 : E)})
    rw [finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)] at hcod
    omega
  · rcases eq_or_lt_of_le hKm with rfl | hem
    · have hKtop : K = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top
        (by rw [IntermediateField.finrank_top', hK_dim])
      rw [traceDualOne_geomProgSubspace hKtop htm.le, subspaceMul_leftMulSubspace_left,
        finrank_leftMulSubspace (inv_ne_zero (aeval_derivative_minpoly_ne_zero lam)),
        subspaceMul_geomProgSubspace lam (by omega) ht1,
        show Module.finrank F E - t + t - 1 = Module.finrank F E - 1 by omega]
      exact finrank_geomProgSubspace_of_adjoin_eq_top hKtop (Nat.sub_le _ 1)
    · have hte_lt : t < e := ht_lt he1 hem
      obtain ⟨c, hc0, hc_tr, hdual_eq, _⟩ := traceDualOne_geomProgSubspace_subfield he hte
      let kerTr : Submodule F E := (LinearMap.ker (Algebra.trace K E)).restrictScalars F
      have hker_mul : subspaceMul kerTr (geomProgSubspace F lam t) = kerTr := by
        refine le_antisymm ?_ (le_subspaceMul_of_one_mem_right
          (by simpa using pow_mem_geomProgSubspace lam ht1))
        rw [Submodule.subspaceMul_le]
        intro a ha b hb
        rw [Submodule.restrictScalars_mem, LinearMap.mem_ker] at ha ⊢
        have hbK : b ∈ K := geomProgSubspace_le_adjoin lam t hb
        have hmul : a * b = (⟨b, hbK⟩ : K) • a := by
          rw [mul_comm, Algebra.smul_def]
          rfl
        rw [hmul, map_smul, ha, smul_zero]
      have hdisj : Disjoint kerTr (leftMulSubspace c (geomProgSubspace F lam (e - 1))) := by
        rw [Submodule.disjoint_def]
        intro x hxZ hxU
        rw [Submodule.restrictScalars_mem, LinearMap.mem_ker] at hxZ
        rw [mem_leftMulSubspace_iff] at hxU
        obtain ⟨u, hu, rfl⟩ := hxU
        have huK : u ∈ K := geomProgSubspace_le_adjoin lam (e - 1) hu
        have hsmul : c * u = (⟨u, huK⟩ : K) • c := by
          rw [mul_comm, Algebra.smul_def]
          rfl
        rw [hsmul, map_smul, smul_eq_mul] at hxZ
        have hu0 : (⟨u, huK⟩ : K) = 0 := (mul_eq_zero.mp hxZ).resolve_right hc_tr
        have huE : u = 0 := congrArg Subtype.val hu0
        rw [huE, mul_zero]
      rw [hdual_eq, Submodule.sup_subspaceMul, hker_mul, subspaceMul_leftMulSubspace_left,
        subspaceMul_geomProgSubspace lam (by omega) ht1,
        show e - t + t - 1 = e - 1 by omega]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq kerTr
        (leftMulSubspace c (geomProgSubspace F lam (e - 1)))
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
      have hkerK : Module.finrank K (LinearMap.ker (Algebra.trace K E)) + 1 =
          Module.finrank K E := by
        have h := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K E)
        rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K E), finrank_top,
          Module.finrank_self] at h
        omega
      have hkerF : Module.finrank F kerTr =
          Module.finrank K (LinearMap.ker (Algebra.trace K E)) * e := by
        have h := Module.finrank_mul_finrank F K (LinearMap.ker (Algebra.trace K E))
        rw [hK_dim, mul_comm] at h
        exact h.symm
      have htower : e * Module.finrank K E = m := by
        rw [← hK_dim]
        exact Module.finrank_mul_finrank F K E
      have hmul_ker : Module.finrank F kerTr + e = m := by
        calc Module.finrank F kerTr + e
            = (Module.finrank K (LinearMap.ker (Algebra.trace K E)) + 1) * e := by
              rw [hkerF]; ring
          _ = Module.finrank K E * e := by rw [hkerK]
          _ = e * Module.finrank K E := mul_comm _ _
          _ = m := htower
      have hgeom_dim : Module.finrank F (leftMulSubspace c (geomProgSubspace F lam (e - 1))) =
          e - 1 := by
        rw [finrank_leftMulSubspace hc0, finrank_geomProgSubspace lam (by omega)]
      omega

/-- **Proposition 4.11 (`prop:numberminimumweight`, L1261–1286 and Remark L1292–1296, repaired
adding `1 < e → e < m → t < e`)**: given arbitrary `[n_i, 1]` MRD codes `C_i` on `i < k - 1 - l`
and `lam : E` of degree `e` over `F` with `t = n_k = ... = n_{k-l} ≤ e` (and `t < e` whenever
`1 < e < m`), the mixed direct sum
`C = (⨁_{i < k - 1 - l} C_i) ⊕ (⨁_{i ≥ k - 1 - l} C_{lam, e, n_i})`
is completely decomposable of type `ns` and satisfies
`A_{n_k}(C) = (q^m - 1)(q^{l+1} - 1)/(q - 1)`. -/
theorem codeWeightCount_min_geomProgCode {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {k : ℕ} (hk : 1 ≤ k) {ns : Fin k → ℕ} (hant : Antitone ns)
    (hge : ∀ i : Fin k, 1 ≤ ns i) (hlt : ∀ i : Fin k, ns i < Module.finrank F E) {l : ℕ}
    (hl : l < k) (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i)
    (Cs : ∀ i : Fin k, i.1 < k - 1 - l → TauCeti.LinearCode E (Fin (ns i)))
    (hmrd : ∀ (i : Fin k) (hi : i.1 < k - 1 - l),
      IsMRDCode F E (ns i) 1 (rankMinDist F (Cs i hi)) (Cs i hi))
    {lam : E} {e : ℕ} (he : (minpoly F lam).natDegree = e)
    (hnk_le_e : ns ⟨k - 1, by omega⟩ ≤ e)
    (ht_lt : 1 < e → e < Module.finrank F E → ns ⟨k - 1, by omega⟩ < e) :
    let q := Nat.card F
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    let C := piDirectSum fun i : Fin k ↦
      if hi : i.1 < k - 1 - l then Cs i hi else geomProgCode lam (ns i)
    IsCompletelyDecomposableType F C ns ∧
      codeWeightCount F C nk = (q ^ m - 1) * ((q ^ (l + 1) - 1) / (q - 1)) := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let q := Nat.card F
  let m := Module.finrank F E
  let nk := ns ⟨k - 1, by omega⟩
  have hpre_ex : ∀ (i : Fin k) (hi : i.1 < k - 1 - l),
      ∃ c : Fin (ns i) → E, Cs i hi = Submodule.span E {c} ∧ rankWeight F c = ns i :=
    fun i hi ↦ (isMRDCode_one_iff_isNondegenerateCode F (hmrd i hi).1).2.mp
      ((isMRDCode_one_iff_isNondegenerateCode F (hmrd i hi).1).1.mp (hmrd i hi))
  let us : ∀ i : Fin k, Fin (ns i) → E := fun i ↦
    if hi : i.1 < k - 1 - l then Classical.choose (hpre_ex i hi) else geomProgVec lam (ns i)
  let C := piDirectSum fun i : Fin k ↦
    if hi : i.1 < k - 1 - l then Cs i hi else geomProgCode lam (ns i)
  have hus : ∀ i : Fin k, rankWeight F (us i) = ns i := fun i ↦ by
    dsimp only [us]
    split_ifs with hi
    · exact (Classical.choose_spec (hpre_ex i hi)).2
    · rw [rankWeight_def, ← geomProgSubspace_def]
      exact finrank_geomProgSubspace lam (by rw [he, hconst i (by omega)]; exact hnk_le_e)
  have hC_eq : C = (blockDiagMatrix us).generatedBy := by
    rw [generatedBy_blockDiagMatrix]
    dsimp only [C]
    congr 1
    funext i
    dsimp only [us]
    split_ifs with hi
    · exact (Classical.choose_spec (hpre_ex i hi)).1
    · rw [geomProgCode_def]
  have hmap : C.map (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap = C := by
    ext
    simp
  have hC : IsCompletelyDecomposableType F C ns :=
    ⟨hant, hge, hlt, rfl, us, hus, by
      rw [hmap, hC_eq, generatedBy_blockDiagMatrix]
      exact areRankCodeEquiv_refl F _⟩
  refine ⟨hC, ?_⟩
  have hcount := codeWeightCount_min_of_blockDiagMatrix F hk hant hge hus hl hconst hprev
  rw [← hC_eq] at hcount
  have hq : 2 ≤ q := Finite.one_lt_card
  have hE : Nat.card E = q ^ m := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hdiv := geom_div_sub_one_prime hq l
  rw [hcount, hE, hdiv]
  split_ifs with hl0
  · subst hl0
    dsimp only [q, m]
    simp
  · congr 1
    have hmul_dim : ∀ i h : Fin k, k - 1 - l ≤ i.1 → k - 1 - l ≤ h.1 →
        Module.finrank F (subspaceMul (traceDualOne F (Submodule.span F (Set.range (us i))))
          (Submodule.span F (Set.range (us h)))) = m - 1 := fun i h hi hh ↦ by
      have hi_eq : ns i = nk := hconst i hi
      have hh_eq : ns h = nk := hconst h hh
      have hni : ¬ i.1 < k - 1 - l := by omega
      have hnh : ¬ h.1 < k - 1 - l := by omega
      have hus_i : us i = geomProgVec lam (ns i) := dite_eq_right hni
      have hus_h : us h = geomProgVec lam (ns h) := dite_eq_right hnh
      have hUi : Submodule.span F (Set.range (us i)) = geomProgSubspace F lam nk := by
        rw [hus_i, ← geomProgSubspace_def, hi_eq]
      have hUh : Submodule.span F (Set.range (us h)) = geomProgSubspace F lam nk := by
        rw [hus_h, ← geomProgSubspace_def, hh_eq]
      rw [hUi, hUh]
      exact finrank_subspaceMul_traceDualOne_geomProgSubspace_eq_sub_one he
        (hge ⟨k - 1, by omega⟩) (hlt ⟨k - 1, by omega⟩) hnk_le_e ht_lt
    calc (∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
            ∏ h ∈ (Finset.Ioo i.1 k).attach,
              q ^ (m - Module.finrank F (subspaceMul
                (traceDualOne F (Submodule.span F (Set.range (us ⟨i.1,
                  by have := (Finset.mem_Ico.mp i.2).2; omega⟩))))
                (Submodule.span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))))) + 1
        = (∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
            ∏ _ ∈ (Finset.Ioo i.1 k).attach, q) + 1 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun h _ ↦ ?_
          have hi_ico := Finset.mem_Ico.mp i.2
          have hh_ioo := Finset.mem_Ioo.mp h.2
          rw [hmul_dim ⟨i.1, by omega⟩ ⟨h.1, hh_ioo.2⟩ hi_ico.1 (by dsimp; omega),
            Nat.sub_sub_self (by have := hlt ⟨k - 1, by omega⟩; omega), pow_one]
      _ = (∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach, q ^ (k - 1 - i.1)) + 1 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_const, Finset.card_attach, Nat.card_Ioo, Nat.sub_right_comm]
      _ = (∑ r ∈ Finset.Ico 1 (l + 1), q ^ r) + q ^ 0 := by
          rw [Finset.sum_attach (Finset.Ico (k - 1 - l) (k - 1)) (fun i ↦ q ^ (k - 1 - i)),
            sum_ico_sub_pow_eq q hl, pow_zero]
      _ = ∑ r ∈ Finset.range (l + 1), q ^ r := by
          rw [show Finset.range (l + 1) = insert 0 (Finset.Ico 1 (l + 1)) by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
            Finset.sum_insert (by simp), add_comm]

/-- Uniform `geomProgCode` specialization of `codeWeightCount_min_geomProgCode` when `ns i ≤ e`
holds for every block `i : Fin k`. -/
theorem codeWeightCount_min_geomProgCode_uniform {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {k : ℕ} (hk : 1 ≤ k) {ns : Fin k → ℕ} (hant : Antitone ns)
    (hge : ∀ i : Fin k, 1 ≤ ns i) (hlt : ∀ i : Fin k, ns i < Module.finrank F E) {l : ℕ}
    (hl : l < k) (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) {lam : E} {e : ℕ}
    (he : (minpoly F lam).natDegree = e) (hns_le_e : ∀ i : Fin k, ns i ≤ e)
    (ht_lt : 1 < e → e < Module.finrank F E → ns ⟨k - 1, by omega⟩ < e) :
    let q := Nat.card F
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    let C := piDirectSum fun i : Fin k ↦ geomProgCode lam (ns i)
    IsCompletelyDecomposableType F C ns ∧
      codeWeightCount F C nk = (q ^ m - 1) * ((q ^ (l + 1) - 1) / (q - 1)) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let Cs : ∀ i : Fin k, i.1 < k - 1 - l → TauCeti.LinearCode E (Fin (ns i)) :=
    fun i _ ↦ geomProgCode lam (ns i)
  have hmrd : ∀ (i : Fin k) (hi : i.1 < k - 1 - l),
      IsMRDCode F E (ns i) 1 (rankMinDist F (Cs i hi)) (Cs i hi) := fun i hi ↦ by
    have hwt : rankWeight F (geomProgVec lam (ns i)) = ns i := by
      rw [rankWeight_def, ← geomProgSubspace_def]
      exact finrank_geomProgSubspace lam (he ▸ hns_le_e i)
    have hne : geomProgVec lam (ns i) ≠ 0 := fun h0 ↦ by
      simp [h0] at hwt; have := hge i; omega
    have hdim1 : Module.finrank E (Cs i hi) = 1 := by
      change Module.finrank E (Submodule.span E {geomProgVec lam (ns i)}) = 1
      exact finrank_span_singleton hne
    exact (isMRDCode_one_iff_isNondegenerateCode F hdim1).1.mpr
      ((isMRDCode_one_iff_isNondegenerateCode F hdim1).2.mpr
        ⟨geomProgVec lam (ns i), geomProgCode_def lam (ns i), hwt⟩)
  have hmain := codeWeightCount_min_geomProgCode hk hant hge hlt hl hconst hprev Cs hmrd he
    (hns_le_e ⟨k - 1, by omega⟩) ht_lt
  simpa only [show (fun i : Fin k ↦
    if hi : i.1 < k - 1 - l then Cs i hi else geomProgCode lam (ns i)) =
    (fun i : Fin k ↦ geomProgCode lam (ns i)) from funext fun i ↦ by split_ifs <;> rfl]
    using hmain

/-- **Non-vacuity witness for mixed-block `codeWeightCount_min_geomProgCode`**: over
`F = ZMod 2`, `E = GaloisField 2 6`, with `ns = ![3, 1, 1]`, `e = 2`, `l = 1`, there exist a
degree-`2` element `lam : E` and an MRD `[3, 1]` code `C₀ ≠ geomProgCode lam 3` (`ns 0 = 3 > 2`)
forming a completely decomposable `[5, 3, 1]` mixed direct-sum code attaining
`A_1(C) = (2^6 - 1)(2^2 - 1)/(2 - 1) = 189`. -/
theorem exists_mixedBlock_geomProgCode_witness_galoisField_two_six :
    let F := ZMod 2
    let E := GaloisField 2 6
    let ns : Fin 3 → ℕ := ![3, 1, 1]
    ∃ (Cs : ∀ i : Fin 3, i.1 < 3 - 1 - 1 → TauCeti.LinearCode E (Fin (ns i))) (lam : E),
      (∀ (i : Fin 3) (hi : i.1 < 3 - 1 - 1),
        IsMRDCode F E (ns i) 1 (rankMinDist F (Cs i hi)) (Cs i hi)) ∧
      (minpoly F lam).natDegree = 2 ∧
      Cs 0 (by decide) ≠ geomProgCode lam (ns 0) ∧
      (let C := piDirectSum fun i : Fin 3 ↦
         if hi : i.1 < 3 - 1 - 1 then Cs i hi else geomProgCode lam (ns i)
       IsCompletelyDecomposableType F C ns ∧ codeWeightCount F C 1 = 189) := by
  let F := ZMod 2
  let E := GaloisField 2 6
  let ns : Fin 3 → ℕ := ![3, 1, 1]
  have hm : Module.finrank F E = 6 := GaloisField.finrank (p := 2) (n := 6) (by decide : 6 ≠ 0)
  let K := IntermediateField.frobeniusPow F E 2
  have _ : FiniteDimensional F K := FiniteDimensional.left F K E
  have hK_dim : Module.finrank F K = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd ⟨3, hm.trans rfl⟩
  obtain ⟨lamK, hlamK⟩ := Field.exists_primitive_element F K
  let lam : E := (lamK : E)
  have hdeg_lam : (minpoly F lam).natDegree = 2 := by
    rw [show lam = algebraMap K E lamK from rfl, minpoly.algebraMap_eq K.val.injective lamK,
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lamK), hlamK,
      IntermediateField.finrank_top', hK_dim]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have hdeg_α : (minpoly F α).natDegree = 6 := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα,
      IntermediateField.finrank_top', hm]
  let Cs : ∀ i : Fin 3, i.1 < 3 - 1 - 1 → TauCeti.LinearCode E (Fin (ns i)) :=
    fun i _ ↦ geomProgCode α (ns i)
  have hα_wt : rankWeight F (geomProgVec α 3) = 3 := by
    rw [rankWeight_def, ← geomProgSubspace_def]
    exact finrank_geomProgSubspace α (by rw [hdeg_α]; decide)
  have hmrd : ∀ (i : Fin 3) (hi : i.1 < 3 - 1 - 1),
      IsMRDCode F E (ns i) 1 (rankMinDist F (Cs i hi)) (Cs i hi) := fun i hi ↦ by
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have hne : geomProgVec α 3 ≠ 0 := fun h0 ↦ by simp [h0] at hα_wt
    have hdim1 : Module.finrank E (Cs 0 hi) = 1 := by
      change Module.finrank E (Submodule.span E {geomProgVec α 3}) = 1
      exact finrank_span_singleton hne
    exact (isMRDCode_one_iff_isNondegenerateCode F hdim1).1.mpr
      ((isMRDCode_one_iff_isNondegenerateCode F hdim1).2.mpr
        ⟨geomProgVec α 3, geomProgCode_def α 3, hα_wt⟩)
  have hne_gp : Cs 0 (by decide) ≠ geomProgCode lam (ns 0) := by
    intro heq
    have hmem : geomProgVec α 3 ∈ geomProgCode lam 3 := by
      have h0 : geomProgVec α 3 ∈ Cs 0 (by decide) := Submodule.subset_span (Set.mem_singleton _)
      rw [heq] at h0
      exact h0
    rw [geomProgCode_def, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hwt_le : rankWeight F (c • geomProgVec lam 3) ≤ 2 := by
      have h1 : rankWeight F (c • geomProgVec lam 3) ≤ rankWeight F (geomProgVec lam 3) := by
        rcases eq_or_ne c 0 with rfl | hc0
        · simp
        · exact (rankWeight_smul_of_ne_zero F hc0 _).le
      refine h1.trans ?_
      rw [rankWeight_def, ← geomProgSubspace_def]
      have hleK : geomProgSubspace F lam 3 ≤ F⟮lam⟯.toSubmodule :=
        geomProgSubspace_le_adjoin lam 3
      have hfin := Submodule.finrank_mono hleK
      change Module.finrank F (geomProgSubspace F lam 3) ≤ Module.finrank F F⟮lam⟯ at hfin
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lam), hdeg_lam] at hfin
      exact hfin
    rw [hc, hα_wt] at hwt_le
    omega
  have hant : Antitone ns := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ns]
  have hge : ∀ i : Fin 3, 1 ≤ ns i := fun i ↦ by fin_cases i <;> decide
  have hlt : ∀ i : Fin 3, ns i < Module.finrank F E := fun i ↦ by rw [hm]; fin_cases i <;> decide
  have hconst : ∀ i : Fin 3, 3 - 1 - 1 ≤ i.1 → ns i = ns ⟨2, by decide⟩ := fun i hi ↦ by
    fin_cases i <;> simp_all [ns]
  have hprev : ∀ i : Fin 3, i.1 < 3 - 1 - 1 → ns ⟨2, by decide⟩ < ns i := fun i hi ↦ by
    fin_cases i <;> simp_all [ns]
  have hmain := codeWeightCount_min_geomProgCode (k := 3) (by decide) hant hge hlt (l := 1)
    (by decide) hconst hprev Cs hmrd hdeg_lam (by simp [ns]) (fun _ _ ↦ by simp [ns])
  have hcount : codeWeightCount F (piDirectSum fun i : Fin 3 ↦
      if hi : i.1 < 3 - 1 - 1 then Cs i hi else geomProgCode lam (ns i)) 1 = 189 := by
    have h := hmain.2
    rw [hm, Nat.card_zmod] at h
    exact h.trans (by decide)
  exact ⟨Cs, lam, hmrd, hdeg_lam, hne_gp, hmain.1, hcount⟩

end GeomProgMinWeight

end Papers.arxiv_2406_19026
