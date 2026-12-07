module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.Shifted
public import PaperLib.Combinatorics.Matroid.Threshold
public import Papers.arxiv_2408_07810.BlockDecomposition

import PaperLib.Combinatorics.Matroid.BinaryCircuit
import PaperLib.Combinatorics.Matroid.ShiftedDuality
import Papers.arxiv_2408_07810.ShiftedCircuits

/-!
# Boundary-Case Counterexamples for Statement Discrepancies in `arXiv:2408.07810v2`

This module formalizes genuine-carrier counterexamples on finite positive-rank matroids over
nonempty ground sets `Fin n` (`1 ≤ n`) documenting the statement discrepancies in Ethan Partida,
*Shifted and Threshold Matroids*, `arXiv:2408.07810v2`
(`submission.tex`), proved under standard Lean axioms:

1. **Duality at full rank (Lemma 2.16, `submission.tex` L363–366, and
   Remark 2.14, L352–354)**:
   On `Fin 2`, the rank-`2` shifted Boolean matroid `M = lowerSchubertMatroid Finset.univ`
   ($U_{2,2} = \langle 12 \rangle$) is threshold (`w = 1`), whereas its dual `M✶` has rank `0`
   and therefore satisfies `M✶.IsSeparable` (`0 ≤ 0`) but `¬ M✶.IsThreshold` (`0 ≯ 0` on the
   empty base `∅` under Definition 2.13, L347–350).
2. **Coloop contraction at rank one (Lemma 2.17, `submission.tex` L368–371 &
   L382)**:
   On `Fin 2`, the rank-`1` shifted matroid `M = lowerSchubertMatroid {0}` ($\langle 1 \rangle$,
   with coloop `0` and loop `1`) is threshold, whereas `M ／ {0}` has rank `0` and satisfies
   `(M ／ {0}).IsSeparable` but `¬ (M ／ {0}).IsThreshold` (matching the division by `k - 1` on
   `submission.tex` L382, which requires `2 ≤ M.rank`).
3. **Odd uniform asummability, downward monotonicity, and shiftedness (`submission.tex` L445 &
   Lemma 4.8, L484–487)**:
   On `Fin 4`, the rank-`2`, loopless, coloopless matroid `Matroid.u12DisjointSum`
   ($U_{1,2} \oplus U_{1,2}$) satisfies `IsUniformAsummable ℓ` for every odd `ℓ ≥ 1` (in
   particular `ℓ = 3 > 1`), fails `IsUniformAsummable ℓ` for every positive even `ℓ` (in
   particular `ℓ = 2 < 3`), and is not shifted.
4. **Shifted paving classification at rank one (Lemma 6.4, `submission.tex`
   L826–831)**:
   On `Fin 4`, `T = {3}` defines the rank-`1`, loopless, coloopless uniform shifted matroid
   `lowerSchubertMatroid {3}` ($U_{1,4} = \langle 4 \rangle$), which is paving yet cannot be
   written as `insert ℓ (Finset.Ici m)` for any `ℓ < m` in `Fin 4` (since any such set has
   cardinality at least `2`).
5. **Shifted binary classification with coloops and loops (Lemma 6.6, `submission.tex`
   L848–853)**:
   On `Fin 3`, `T = {0, 1}` defines the rank-`2` shifted matroid `lowerSchubertMatroid {0, 1}`
   ($\langle 12 \rangle$ on `[3]`, with coloops `0, 1` and loop circuit `{2}`), which is binary,
   is not the circuit-free Boolean matroid `freeOn Set.univ` of L855, and does not have the
   punctured-prefix-plus-tail form `((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m}` with
   `ℓ.val < T.card ≤ m.val`.
6. **Isomorphism uniqueness proof circuit-count discrepancy (Lemma 6.1, `submission.tex`
   L754)**:
   On `Fin 4`, `T₁ = {0, 2}` ($\langle 13 \rangle$) and `T₂ = {1, 3}` ($\langle 24 \rangle$) have
   rank `2`, two blocks, and rightmost block maxima `t₁ = 2 < 3 = t₂` (`t₂ - t₁ = 1`), yet both
   `lowerSchubertMatroid {0, 2}` and `lowerSchubertMatroid {1, 3}` have exactly `1` circuit of
   size `2` (`{1, 2}` vs `{2, 3}`); moreover, comparing `T₁ = {0, 2}` with `T₃ = {0, 3}`
   ($\langle 14 \rangle$, `t₃ = 3 > 2 = t₁`), `lowerSchubertMatroid {0, 3}` has `3` circuits of
   size `2`, strictly more than the `1` size-`2` circuit of `lowerSchubertMatroid {0, 2}`.

## Main declarations

- `Papers.arxiv_2408_07810.errata_thresh_dual_counterexample`
- `Papers.arxiv_2408_07810.errata_thresh_dual_separable_contrast`
- `Papers.arxiv_2408_07810.errata_not_forall_shifted_isThreshold_dual`
- `Papers.arxiv_2408_07810.errata_thresh_contract_counterexample`
- `Papers.arxiv_2408_07810.errata_thresh_contract_separable_contrast`
- `Papers.arxiv_2408_07810.errata_not_forall_shifted_coloop_contract_isThreshold`
- `Papers.arxiv_2408_07810.errata_odd_uniformAsummable_not_shifted`
- `Papers.arxiv_2408_07810.errata_u12DisjointSum_isUniformAsummable_iff_odd`
- `Papers.arxiv_2408_07810.errata_not_forall_uniformAsummable_mono`
- `Papers.arxiv_2408_07810.errata_not_forall_uniformAsummable_gt_one_isShifted`
- `Papers.arxiv_2408_07810.errata_paving_rank_one_counterexample`
- `Papers.arxiv_2408_07810.errata_not_forall_isPaving_iff_two_block_tail`
- `Papers.arxiv_2408_07810.errata_binary_coloop_loop_counterexample`
- `Papers.arxiv_2408_07810.errata_not_forall_isBinary_iff_freeOn_or_puncturedPrefix`
- `Papers.arxiv_2408_07810.errata_lem_iso_circuit_count_discrepancy`
-/

public section

namespace Papers.arxiv_2408_07810

open Set
open scoped Matroid

/-! ### Section 1: Duality Boundary Counterexample at Full Rank -/

private lemma dual_rank_eq_zero_of_isBase_ground {α : Type*} {M : Matroid α}
    (hB : M.IsBase M.E) : M✶.rank = 0 := by
  have hB0 : M✶.IsBase ∅ := by
    rw [M.dual_isBase_iff (empty_subset M.E), sdiff_empty]
    exact hB
  rw [Matroid.rank_def, ← hB0.encard_eq_eRank, encard_empty, ENat.toNat_zero]

/-- Boundary-case counterexample on `Fin 2` for matroid duality and strict threshold weights:
the rank-`2` shifted Boolean matroid `Matroid.lowerSchubertMatroid Finset.univ` is threshold,
whereas its dual is not threshold because the empty base has weight `0`. -/
theorem errata_thresh_dual_counterexample :
    let M : Matroid (Fin 2) := Matroid.lowerSchubertMatroid Finset.univ
    M.IsShifted ∧ M.rank = 2 ∧ M.IsThreshold ∧ ¬ M✶.IsThreshold := by
  intro M
  have hrk : M.rank = 2 := by
    rw [Matroid.lowerSchubertMatroid_rank]
    decide
  have hthresh : M.IsThreshold := by
    refine Matroid.isThreshold_iff.mpr ⟨fun _ ↦ 1,
      (Matroid.isThresholdWeight_iff_of_rankFinite M _).mpr fun B _ hcard ↦ ?_⟩
    have hBuniv : B = Finset.univ :=
      Finset.eq_univ_of_card B (by rw [hrk] at hcard; exact hcard)
    subst hBuniv
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ Matroid.lowerSchubertMatroid_isBase_self Finset.univ⟩
  have hdual_rk : M✶.rank = 0 := by
    refine dual_rank_eq_zero_of_isBase_ground ?_
    rw [Matroid.lowerSchubertMatroid_ground, ← Finset.coe_univ]
    exact Matroid.lowerSchubertMatroid_isBase_self Finset.univ
  exact ⟨Matroid.isShifted_lowerSchubertMatroid Finset.univ, hrk, hthresh,
    Matroid.not_isThreshold_of_rank_eq_zero hdual_rk⟩

/-- Contrast between strict thresholdness and weak separability on the dual of the rank-`2`
shifted Boolean matroid on `Fin 2`: `M✶` has rank `0` and is separable, yet is not threshold. -/
theorem errata_thresh_dual_separable_contrast :
    let M : Matroid (Fin 2) := Matroid.lowerSchubertMatroid Finset.univ
    M✶.rank = 0 ∧ M✶.IsSeparable ∧ ¬ M✶.IsThreshold := by
  intro M
  have hdual_rk : M✶.rank = 0 := by
    refine dual_rank_eq_zero_of_isBase_ground ?_
    rw [Matroid.lowerSchubertMatroid_ground, ← Finset.coe_univ]
    exact Matroid.lowerSchubertMatroid_isBase_self Finset.univ
  exact ⟨hdual_rk, Matroid.isSeparable_of_rank_eq_zero hdual_rk,
    Matroid.not_isThreshold_of_rank_eq_zero hdual_rk⟩

/-- Without a positive-corank (`0 < M✶.rank`) hypothesis, thresholdness is not preserved under
matroid duality even among positive-rank shifted matroids on `Fin 2`. -/
theorem errata_not_forall_shifted_isThreshold_dual :
    ¬ ∀ M : Matroid (Fin 2), M.IsShifted → 0 < M.rank → (M.IsThreshold ↔ M✶.IsThreshold) := by
  intro hall
  obtain ⟨hsh, hrk, hth, hnd⟩ := errata_thresh_dual_counterexample
  exact hnd ((hall _ hsh (by omega)).mp hth)

/-! ### Section 2: Coloop-Contraction Boundary Counterexample at Rank One -/

private lemma contract_singleton_zero_rank_eq_zero :
    ((Matroid.lowerSchubertMatroid ({0} : Finset (Fin 2))) ／ {(0 : Fin 2)}).rank = 0 := by
  let M : Matroid (Fin 2) := Matroid.lowerSchubertMatroid {0}
  have hB : M.IsBase ({0} : Set (Fin 2)) := by
    rw [← Finset.coe_singleton]
    exact Matroid.lowerSchubertMatroid_isBase_self {0}
  have hB0 : (M ／ {(0 : Fin 2)}).IsBase ∅ := by
    simpa using hB.indep.contract_isBase_iff.mpr (by simpa using hB)
  rw [Matroid.rank_def, ← hB0.encard_eq_eRank, encard_empty, ENat.toNat_zero]

/-- Boundary-case counterexample on `Fin 2` for coloop contraction at rank `1`:
`M = Matroid.lowerSchubertMatroid {0}` is a rank-`1` shifted threshold matroid with coloop `0`,
whereas `M ／ {0}` has rank `0` and is not threshold. -/
theorem errata_thresh_contract_counterexample :
    let M : Matroid (Fin 2) := Matroid.lowerSchubertMatroid {0}
    M.IsShifted ∧ M.rank = 1 ∧ M.IsColoop 0 ∧ M.IsThreshold ∧
      ¬ (M ／ {(0 : Fin 2)}).IsThreshold := by
  intro M
  have hrk : M.rank = 1 := by
    rw [Matroid.lowerSchubertMatroid_rank]
    decide
  have hcoloop : M.IsColoop 0 := by
    rw [Matroid.lowerSchubertMatroid_isColoop_iff, FlaggedWeyl.mem_initialPrefixFinset_iff]
    intro k hk
    fin_cases k <;> simp_all
  have hthresh : M.IsThreshold := by
    refine Matroid.isThreshold_iff.mpr ⟨fun i ↦ if i = 0 then 1 else 0,
      (Matroid.isThresholdWeight_iff_of_rankFinite M _).mpr fun B _ hcard ↦ ?_⟩
    rw [hrk] at hcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Matroid.lowerSchubertMatroid_isBase_coe_iff, Finset.galeLe_singleton_iff,
      Finset.sum_singleton]
    fin_cases x <;> norm_num
  exact ⟨Matroid.isShifted_lowerSchubertMatroid {0}, hrk, hcoloop, hthresh,
    Matroid.not_isThreshold_of_rank_eq_zero contract_singleton_zero_rank_eq_zero⟩

/-- Contrast between strict thresholdness and weak separability after contracting the unique
coloop of `Matroid.lowerSchubertMatroid ({0} : Finset (Fin 2))`: `M ／ {0}` has rank `0` and is
separable, yet is not threshold. -/
theorem errata_thresh_contract_separable_contrast :
    let M : Matroid (Fin 2) := Matroid.lowerSchubertMatroid {0}
    (M ／ {(0 : Fin 2)}).rank = 0 ∧ (M ／ {(0 : Fin 2)}).IsSeparable ∧
      ¬ (M ／ {(0 : Fin 2)}).IsThreshold := by
  intro M
  have hrk0 : (M ／ {(0 : Fin 2)}).rank = 0 := contract_singleton_zero_rank_eq_zero
  exact ⟨hrk0, Matroid.isSeparable_of_rank_eq_zero hrk0,
    Matroid.not_isThreshold_of_rank_eq_zero hrk0⟩

/-- Without the rank guard `2 ≤ M.rank`, thresholdness is not preserved under contracting a
coloop among positive-rank shifted matroids on `Fin 2`. -/
theorem errata_not_forall_shifted_coloop_contract_isThreshold :
    ¬ ∀ (M : Matroid (Fin 2)) (e : Fin 2), M.IsShifted → 0 < M.rank → M.IsColoop e →
      (M.IsThreshold ↔ (M ／ {e}).IsThreshold) := by
  intro hall
  obtain ⟨hsh, hrk, hcol, hth, hnc⟩ := errata_thresh_contract_counterexample
  exact hnc ((hall _ 0 hsh (by omega) hcol).mp hth)

/-! ### Section 3: Odd Uniform Asummability vs. Monotonicity and Shiftedness -/

private lemma u12DisjointSum_isBase_zero_two :
    Matroid.u12DisjointSum.IsBase ({0, 2} : Set (Fin 4)) := by
  rw [Matroid.u12DisjointSum_isBase_iff,
    show ({0, 2} : Set (Fin 4)) ∩ {0, 1} = {0} by ext x; fin_cases x <;> simp,
    show ({0, 2} : Set (Fin 4)) ∩ {2, 3} = {2} by ext x; fin_cases x <;> simp,
    ncard_singleton, ncard_singleton]
  exact ⟨rfl, rfl⟩

private lemma u12DisjointSum_isBase_one_three :
    Matroid.u12DisjointSum.IsBase ({1, 3} : Set (Fin 4)) := by
  rw [Matroid.u12DisjointSum_isBase_iff,
    show ({1, 3} : Set (Fin 4)) ∩ {0, 1} = {1} by ext x; fin_cases x <;> simp,
    show ({1, 3} : Set (Fin 4)) ∩ {2, 3} = {3} by ext x; fin_cases x <;> simp,
    ncard_singleton, ncard_singleton]
  exact ⟨rfl, rfl⟩

private lemma u12DisjointSum_not_isLoop (e : Fin 4) : ¬ Matroid.u12DisjointSum.IsLoop e := by
  intro hloop
  have hni := (Matroid.IsLoop.dep hloop).not_indep
  have hind02 := u12DisjointSum_isBase_zero_two.indep
  have hind13 := u12DisjointSum_isBase_one_three.indep
  fin_cases e
  · exact hni (hind02.subset (by simp))
  · exact hni (hind13.subset (by simp))
  · exact hni (hind02.subset (by simp))
  · exact hni (hind13.subset (by simp))

private lemma u12DisjointSum_not_isColoop (e : Fin 4) : ¬ Matroid.u12DisjointSum.IsColoop e := by
  intro hcol
  have hmem02 := hcol.mem_of_isBase u12DisjointSum_isBase_zero_two
  have hmem13 := hcol.mem_of_isBase u12DisjointSum_isBase_one_three
  fin_cases e <;> simp at hmem02 hmem13

private def leftHalfCount (m : Multiset (Fin 4)) : ℕ :=
  Multiset.count 0 m + Multiset.count 1 m

private lemma leftHalfCount_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (Fin 4)) :
    leftHalfCount (∑ i ∈ s, f i) = ∑ i ∈ s, leftHalfCount (f i) := by
  simp only [leftHalfCount, Multiset.count_sum', Finset.sum_add_distrib]

private lemma u12DisjointSum_isBase_coe_finset_iff (S : Finset (Fin 4)) :
    Matroid.u12DisjointSum.IsBase (S : Set (Fin 4)) ↔
      (S ∩ {0, 1}).card = 1 ∧ (S ∩ {2, 3}).card = 1 := by
  rw [Matroid.u12DisjointSum_isBase_iff,
    show (S : Set (Fin 4)) ∩ {0, 1} = ((S ∩ {0, 1} : Finset (Fin 4)) : Set (Fin 4)) by
      ext x; simp,
    show (S : Set (Fin 4)) ∩ {2, 3} = ((S ∩ {2, 3} : Finset (Fin 4)) : Set (Fin 4)) by
      ext x; simp,
    ncard_coe_finset, ncard_coe_finset]

private lemma leftHalfCount_eq_one_of_inter_card_one :
    ∀ S : Finset (Fin 4), (S ∩ {0, 1}).card = 1 → leftHalfCount S.val = 1 := by
  decide

private lemma even_leftHalfCount_of_card_two_not_base :
    ∀ S : Finset (Fin 4), S.card = 2 →
      ¬ ((S ∩ {0, 1}).card = 1 ∧ (S ∩ {2, 3}).card = 1) → Even (leftHalfCount S.val) := by
  decide

private lemma u12DisjointSum_isUniformAsummable_of_odd {ℓ : ℕ} (hodd : Odd ℓ) :
    Matroid.u12DisjointSum.IsUniformAsummable ℓ := by
  rw [Matroid.isUniformAsummable_iff_of_rankFinite]
  intro B D hB hD heq
  have hB_one : ∀ r : Fin ℓ, leftHalfCount (B r).val = 1 := fun r ↦
    leftHalfCount_eq_one_of_inter_card_one (B r)
      ((u12DisjointSum_isBase_coe_finset_iff (B r)).mp (hB r)).1
  have hD_even : ∀ r : Fin ℓ, Even (leftHalfCount (D r).val) := fun r ↦ by
    obtain ⟨_, hcard, hnb⟩ := hD r
    rw [Matroid.u12DisjointSum_rank] at hcard
    rw [u12DisjointSum_isBase_coe_finset_iff] at hnb
    exact even_leftHalfCount_of_card_two_not_base (D r) hcard hnb
  have hsumB : leftHalfCount (∑ r : Fin ℓ, (B r).val) = ℓ := by
    rw [leftHalfCount_sum]
    simp [hB_one]
  have hsumD : Even (leftHalfCount (∑ r : Fin ℓ, (D r).val)) := by
    rw [leftHalfCount_sum]
    exact Finset.even_sum (f := fun r ↦ leftHalfCount (D r).val) fun r _ ↦ hD_even r
  rw [heq] at hsumB
  rw [hsumB] at hsumD
  exact (Nat.not_even_iff_odd.mpr hodd) hsumD

private lemma u12DisjointSum_not_isUniformAsummable_two :
    ¬ Matroid.u12DisjointSum.IsUniformAsummable 2 :=
  (Matroid.u12DisjointSumIsoSum.isUniformAsummable_iff (ℓ := 2)).not.mpr
    Matroid.not_isThreshold_unif_one_two_sum_witness.2.1

/-- Boundary-case counterexample on `Fin 4`: the rank-`2`, loopless, coloopless matroid
`Matroid.u12DisjointSum` ($U_{1,2} \oplus U_{1,2}$) is `ℓ`-uniform asummable for every odd
`ℓ ≥ 3` (in particular for `ℓ = 3 > 1`), yet is neither `2`-uniform asummable nor shifted. -/
theorem errata_odd_uniformAsummable_not_shifted :
    let M : Matroid (Fin 4) := Matroid.u12DisjointSum
    M.rank = 2 ∧ (∀ e, ¬ M.IsLoop e) ∧ (∀ e, ¬ M.IsColoop e) ∧
      (∀ ℓ : ℕ, 3 ≤ ℓ → Odd ℓ → M.IsUniformAsummable ℓ) ∧
      ¬ M.IsUniformAsummable 2 ∧ ¬ M.IsShifted :=
  ⟨Matroid.u12DisjointSum_rank, u12DisjointSum_not_isLoop, u12DisjointSum_not_isColoop,
    fun _ _ hodd ↦ u12DisjointSum_isUniformAsummable_of_odd hodd,
    u12DisjointSum_not_isUniformAsummable_two, Matroid.not_isShifted_u12DisjointSum⟩

/-- Exact parity classification of `ℓ`-uniform asummability for `Matroid.u12DisjointSum`:
for every `ℓ : ℕ`, `Matroid.u12DisjointSum.IsUniformAsummable ℓ` holds if and only if `ℓ` is
odd. -/
theorem errata_u12DisjointSum_isUniformAsummable_iff_odd (ℓ : ℕ) :
    Matroid.u12DisjointSum.IsUniformAsummable ℓ ↔ Odd ℓ := by
  refine ⟨fun hasum ↦ ?_, u12DisjointSum_isUniformAsummable_of_odd⟩
  by_contra hnotodd
  have heven : Even ℓ := Nat.not_odd_iff_even.mp hnotodd
  exact u12DisjointSum_not_isUniformAsummable_two
    (hasum.of_dvd (by decide : 0 < 2) (even_iff_two_dvd.mp heven))

/-- `ℓ`-uniform asummability is not downward-monotone with respect to `<` (as opposed to
divisibility `k ∣ ℓ`): `Matroid.u12DisjointSum` is `3`-uniform asummable but not `2`-uniform
asummable. -/
theorem errata_not_forall_uniformAsummable_mono :
    ¬ ∀ (M : Matroid (Fin 4)) (k ℓ : ℕ), 0 < k → k < ℓ →
      M.IsUniformAsummable ℓ → M.IsUniformAsummable k := by
  intro hall
  exact u12DisjointSum_not_isUniformAsummable_two
    (hall Matroid.u12DisjointSum 2 3 (by decide) (by decide)
      (u12DisjointSum_isUniformAsummable_of_odd ⟨1, rfl⟩))

/-- `ℓ`-uniform asummability for a single `ℓ > 1` does not imply shiftedness:
`Matroid.u12DisjointSum` is `3`-uniform asummable with `1 < 3`, yet is not shifted. -/
theorem errata_not_forall_uniformAsummable_gt_one_isShifted :
    ¬ ∀ (M : Matroid (Fin 4)) (ℓ : ℕ), 1 < ℓ → M.IsUniformAsummable ℓ → M.IsShifted := by
  intro hall
  exact Matroid.not_isShifted_u12DisjointSum
    (hall Matroid.u12DisjointSum 3 (by decide)
      (u12DisjointSum_isUniformAsummable_of_odd ⟨1, rfl⟩))

/-! ### Section 4: Shifted Paving Classification Boundary at Rank One -/

/-- Boundary-case counterexample on `Fin 4` for the block characterization of shifted paving
matroids at rank `1`: `T = {3}` defines the rank-`1`, loopless, coloopless uniform shifted
matroid `U_{1,4}`, which is paving yet does not have the form `insert ℓ (Finset.Ici m)` for any
`ℓ < m` in `Fin 4`. -/
theorem errata_paving_rank_one_counterexample :
    let T : Finset (Fin 4) := {3}
    T.Nonempty ∧ (Matroid.lowerSchubertMatroid T).rank = 1 ∧
      (∀ e, ¬ (Matroid.lowerSchubertMatroid T).IsLoop e) ∧
      (∀ e, ¬ (Matroid.lowerSchubertMatroid T).IsColoop e) ∧
      (Matroid.lowerSchubertMatroid T).IsPaving ∧
      ¬ ∃ ℓ m : Fin 4, ℓ < m ∧ T = insert ℓ (Finset.Ici m) := by
  intro T
  have hrk : (Matroid.lowerSchubertMatroid T).rank = 1 := by
    rw [Matroid.lowerSchubertMatroid_rank]
    decide
  have hloop : ∀ e : Fin 4, ¬ (Matroid.lowerSchubertMatroid T).IsLoop e := by
    intro e
    rw [Matroid.lowerSchubertMatroid_isLoop_iff]
    fin_cases e <;> decide
  have hcoloop : ∀ e : Fin 4, ¬ (Matroid.lowerSchubertMatroid T).IsColoop e := by
    intro e
    rw [Matroid.lowerSchubertMatroid_isColoop_iff, FlaggedWeyl.mem_initialPrefixFinset_iff]
    push Not
    exact ⟨0, Fin.zero_le e, by decide⟩
  have hpav : (Matroid.lowerSchubertMatroid T).IsPaving := by
    rw [Matroid.eq_unifOn_of_loopless_rank_eq_one (fun e _ ↦ hloop e) hrk]
    exact Matroid.isPaving_unifOn _ _
  have hform : ¬ ∃ ℓ m : Fin 4, ℓ < m ∧ T = insert ℓ (Finset.Ici m) := by
    rintro ⟨ℓ, m, hlm, hT⟩
    have hℓT : ℓ ∈ T := hT ▸ Finset.mem_insert_self ℓ _
    have hmT : m ∈ T := hT ▸ Finset.mem_insert_of_mem (Finset.mem_Ici.mpr le_rfl)
    have hcard : 1 < T.card := Finset.one_lt_card.mpr ⟨ℓ, hℓT, m, hmT, ne_of_lt hlm⟩
    exact absurd hcard (by decide)
  exact ⟨Finset.singleton_nonempty 3, hrk, hloop, hcoloop, hpav, hform⟩

/-- Without excluding rank `1`, pavingness of `Matroid.lowerSchubertMatroid T` on `Fin 4` is not
equivalent to `T = insert ℓ (Finset.Ici m)` with `ℓ < m`. -/
theorem errata_not_forall_isPaving_iff_two_block_tail :
    ¬ ∀ T : Finset (Fin 4), T.Nonempty →
      ((Matroid.lowerSchubertMatroid T).IsPaving ↔
        ∃ ℓ m : Fin 4, ℓ < m ∧ T = insert ℓ (Finset.Ici m)) := by
  intro hall
  obtain ⟨hne, _, _, _, hpav, hform⟩ := errata_paving_rank_one_counterexample
  exact hform ((hall {3} hne).mp hpav)

/-! ### Section 5: Shifted Binary Classification with Coloops and Loops -/

private lemma lowerSchubert_zero_one_fin3_isCircuit_eq_singleton_two {C : Set (Fin 3)}
    (hC : (Matroid.lowerSchubertMatroid ({0, 1} : Finset (Fin 3))).IsCircuit C) :
    C = {2} := by
  let T : Finset (Fin 3) := {0, 1}
  have hloop2 : (Matroid.lowerSchubertMatroid T).IsLoop 2 := by
    rw [Matroid.lowerSchubertMatroid_isLoop_iff]
    decide
  have hbase01 : (Matroid.lowerSchubertMatroid T).IsBase ({0, 1} : Set (Fin 3)) := by
    simpa [T] using Matroid.lowerSchubertMatroid_isBase_self T
  have hnot_sub : ¬ C ⊆ ({0, 1} : Set (Fin 3)) := fun hsub ↦
    hC.not_indep (hbase01.indep.subset hsub)
  obtain ⟨x, hxC, hx01⟩ := not_subset.mp hnot_sub
  have hx2 : x = 2 := by
    fin_cases x <;> simp_all
  subst hx2
  exact (hC.eq_of_dep_subset (Matroid.IsLoop.dep hloop2) (singleton_subset_iff.mpr hxC)).symm

/-- Boundary-case counterexample on `Fin 3` for the defining-basis classification of binary
shifted matroids: `T = {0, 1}` defines a rank-`2` binary shifted matroid with coloops `0, 1` and
loop circuit `{2}`, which is neither the circuit-free Boolean matroid `Matroid.freeOn Set.univ`
nor of punctured-prefix-plus-tail form `((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m}`
with `ℓ.val < T.card ≤ m.val`. -/
theorem errata_binary_coloop_loop_counterexample :
    let T : Finset (Fin 3) := {0, 1}
    let M : Matroid (Fin 3) := Matroid.lowerSchubertMatroid T
    T.Nonempty ∧ M.rank = 2 ∧ M.IsBinary ∧ M ≠ Matroid.freeOn Set.univ ∧
      (∃ C, M.IsCircuit C) ∧
      ¬ ∃ ℓ m : Fin 3, ℓ.val < T.card ∧ T.card ≤ m.val ∧
        T = ((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m} := by
  intro T M
  have hne : T.Nonempty := by simp [T]
  have hrk : M.rank = 2 := by
    rw [Matroid.lowerSchubertMatroid_rank]
    decide
  have hloop2 : M.IsLoop 2 := by
    rw [Matroid.lowerSchubertMatroid_isLoop_iff]
    decide
  have hbin : M.IsBinary :=
    Matroid.isBinary_of_forall_isCircuit_symmDiff_dep fun C₁ C₂ hC₁ hC₂ hneC ↦
      (hneC ((lowerSchubert_zero_one_fin3_isCircuit_eq_singleton_two hC₁).trans
        (lowerSchubert_zero_one_fin3_isCircuit_eq_singleton_two hC₂).symm)).elim
  have hnot_free : M ≠ Matroid.freeOn Set.univ := fun heq ↦ by
    have hind : M.Indep ({2} : Set (Fin 3)) := by
      rw [heq, Matroid.freeOn_indep_iff]
      exact subset_univ _
    exact (Matroid.IsLoop.dep hloop2).not_indep hind
  have hform : ¬ ∃ ℓ m : Fin 3, ℓ.val < T.card ∧ T.card ≤ m.val ∧
      T = ((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m} := by
    rintro ⟨ℓ, m, _, hm, hT⟩
    have hm2 : m = 2 := by
      have : T.card = 2 := by decide
      fin_cases m <;> omega
    have hmT : (2 : Fin 3) ∈ T := by
      rw [hT, ← hm2]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self m)
    exact absurd hmT (by decide)
  exact ⟨hne, hrk, hbin, hnot_free, ⟨{2}, Matroid.IsLoop.isCircuit hloop2⟩, hform⟩

/-- Without accounting for proper initial-prefix defining bases (coloops together with at least
one loop), binarity of `Matroid.lowerSchubertMatroid T` on `Fin 3` is not equivalent to being
`Matroid.freeOn Set.univ` or having punctured-prefix-plus-tail form. -/
theorem errata_not_forall_isBinary_iff_freeOn_or_puncturedPrefix :
    ¬ ∀ T : Finset (Fin 3), T.Nonempty →
      ((Matroid.lowerSchubertMatroid T).IsBinary ↔
        Matroid.lowerSchubertMatroid T = Matroid.freeOn Set.univ ∨
          ∃ ℓ m : Fin 3, ℓ.val < T.card ∧ T.card ≤ m.val ∧
            T = ((Finset.univ.filter (·.val < T.card)).erase ℓ) ∪ {m}) := by
  intro hall
  obtain ⟨hne, _, hbin, hnf, _, hform⟩ := errata_binary_coloop_loop_counterexample
  exact ((hall {0, 1} hne).mp hbin).elim hnf hform

/-! ### Section 6: Proof Discrepancy on Size-2 Circuit Counts in Lemma 6.1 -/

private lemma lowerSchubert_fin4_isCircuit_iff (T C : Finset (Fin 4)) :
    (Matroid.lowerSchubertMatroid T).IsCircuit (C : Set (Fin 4)) ↔
      ¬ (C.card ≤ T.card ∧
          ∀ x : Fin 4, (C.filter (x ≤ ·)).card ≤ (T.filter (x ≤ ·)).card) ∧
        ∀ e ∈ C, (C.erase e).card ≤ T.card ∧
          ∀ x : Fin 4, ((C.erase e).filter (x ≤ ·)).card ≤ (T.filter (x ≤ ·)).card := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep,
    ← Matroid.not_indep_iff (by simp [Matroid.lowerSchubertMatroid_ground]),
    lowerSchubertMatroid_indep_iff_card_filter_ge]
  refine and_congr Iff.rfl ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · have h1 := h e (Finset.mem_coe.mpr he)
    rwa [← Finset.coe_erase, lowerSchubertMatroid_indep_iff_card_filter_ge] at h1
  · have h1 := (lowerSchubertMatroid_indep_iff_card_filter_ge T (C.erase e)).mpr
      (h e (Finset.mem_coe.mp he))
    rwa [Finset.coe_erase] at h1

/-- Counterexample on `Fin 4` to the circuit-count claim in the proof of Lemma 6.1
(`submission.tex`, L754):
1. `T₁ = {0, 2}` (`⟨13⟩`) and `T₂ = {1, 3}` (`⟨24⟩`) both have rank `2` and two blocks, differ
   first (from the right) at the rightmost block (`t₁ = 2 < 3 = t₂`, `t₂ - t₁ = 1`), yet both
   `Matroid.lowerSchubertMatroid {0, 2}` and `Matroid.lowerSchubertMatroid {1, 3}` have
   **exactly `1` circuit of size `2`** (`{1, 2}` vs `{2, 3}`), rather than `M₁` having
   `t₂ - t₁ = 1` more size-`2` circuit than `M₂`.
2. Comparing `T₁ = {0, 2}` (`⟨13⟩`) with `T₃ = {0, 3}` (`⟨14⟩`, `t₁ = 2 < 3 = t₃`),
   `Matroid.lowerSchubertMatroid {0, 3}` has **`3` circuits of size `2`** (`{1, 2}`, `{1, 3}`,
   `{2, 3}`), strictly more than the `1` size-`2` circuit of `Matroid.lowerSchubertMatroid {0, 2}`.
-/
theorem errata_lem_iso_circuit_count_discrepancy :
    (Matroid.lowerSchubertMatroid ({0, 2} : Finset (Fin 4))).rank = 2 ∧
      (Matroid.lowerSchubertMatroid ({1, 3} : Finset (Fin 4))).rank = 2 ∧
      (Matroid.lowerSchubertMatroid ({0, 3} : Finset (Fin 4))).rank = 2 ∧
      blocks ({0, 2} : Finset (Fin 4)) = [{0}, {2}] ∧
      blocks ({1, 3} : Finset (Fin 4)) = [{1}, {3}] ∧
      blocks ({0, 3} : Finset (Fin 4)) = [{0}, {3}] ∧
      {C : Finset (Fin 4) | C.card = 2 ∧
          (Matroid.lowerSchubertMatroid ({0, 2} : Finset (Fin 4))).IsCircuit (C : Set (Fin 4))} =
        ({{1, 2}} : Set (Finset (Fin 4))) ∧
      {C : Finset (Fin 4) | C.card = 2 ∧
          (Matroid.lowerSchubertMatroid ({1, 3} : Finset (Fin 4))).IsCircuit (C : Set (Fin 4))} =
        ({{2, 3}} : Set (Finset (Fin 4))) ∧
      {C : Finset (Fin 4) | C.card = 2 ∧
          (Matroid.lowerSchubertMatroid ({0, 3} : Finset (Fin 4))).IsCircuit (C : Set (Fin 4))} =
        ({{1, 2}, {1, 3}, {2, 3}} : Set (Finset (Fin 4))) ∧
      {C : Finset (Fin 4) | C.card = 2 ∧
          (Matroid.lowerSchubertMatroid ({0, 2} : Finset (Fin 4))).IsCircuit
            (C : Set (Fin 4))}.ncard = 1 ∧
      {C : Finset (Fin 4) | C.card = 2 ∧
          (Matroid.lowerSchubertMatroid ({1, 3} : Finset (Fin 4))).IsCircuit
            (C : Set (Fin 4))}.ncard = 1 ∧
      {C : Finset (Fin 4) | C.card = 2 ∧
          (Matroid.lowerSchubertMatroid ({0, 3} : Finset (Fin 4))).IsCircuit
            (C : Set (Fin 4))}.ncard = 3 := by
  let T₁ : Finset (Fin 4) := {0, 2}
  let T₂ : Finset (Fin 4) := {1, 3}
  let T₃ : Finset (Fin 4) := {0, 3}
  let M₁ := Matroid.lowerSchubertMatroid T₁
  let M₂ := Matroid.lowerSchubertMatroid T₂
  let M₃ := Matroid.lowerSchubertMatroid T₃
  have hr₁ : M₁.rank = 2 := by rw [Matroid.lowerSchubertMatroid_rank]; decide
  have hr₂ : M₂.rank = 2 := by rw [Matroid.lowerSchubertMatroid_rank]; decide
  have hr₃ : M₃.rank = 2 := by rw [Matroid.lowerSchubertMatroid_rank]; decide
  have hb₁ : blocks T₁ = [{0}, {2}] := by rw [blocks_def]; decide
  have hb₂ : blocks T₂ = [{1}, {3}] := by rw [blocks_def]; decide
  have hb₃ : blocks T₃ = [{0}, {3}] := by rw [blocks_def]; decide
  have hc₁ : {C : Finset (Fin 4) | C.card = 2 ∧ M₁.IsCircuit (C : Set (Fin 4))} =
      ({{1, 2}} : Set (Finset (Fin 4))) := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [show M₁ = Matroid.lowerSchubertMatroid T₁ from rfl, lowerSchubert_fin4_isCircuit_iff]
    revert C; decide
  have hc₂ : {C : Finset (Fin 4) | C.card = 2 ∧ M₂.IsCircuit (C : Set (Fin 4))} =
      ({{2, 3}} : Set (Finset (Fin 4))) := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [show M₂ = Matroid.lowerSchubertMatroid T₂ from rfl, lowerSchubert_fin4_isCircuit_iff]
    revert C; decide
  have hc₃ : {C : Finset (Fin 4) | C.card = 2 ∧ M₃.IsCircuit (C : Set (Fin 4))} =
      ({{1, 2}, {1, 3}, {2, 3}} : Set (Finset (Fin 4))) := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show M₃ = Matroid.lowerSchubertMatroid T₃ from rfl, lowerSchubert_fin4_isCircuit_iff]
    revert C; decide
  have hn₁ : {C : Finset (Fin 4) | C.card = 2 ∧ M₁.IsCircuit (C : Set (Fin 4))}.ncard = 1 := by
    rw [hc₁, Set.ncard_singleton]
  have hn₂ : {C : Finset (Fin 4) | C.card = 2 ∧ M₂.IsCircuit (C : Set (Fin 4))}.ncard = 1 := by
    rw [hc₂, Set.ncard_singleton]
  have hn₃ : {C : Finset (Fin 4) | C.card = 2 ∧ M₃.IsCircuit (C : Set (Fin 4))}.ncard = 3 := by
    rw [hc₃, ← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert,
      Set.ncard_coe_finset]
    decide
  exact ⟨hr₁, hr₂, hr₃, hb₁, hb₂, hb₃, hc₁, hc₂, hc₃, hn₁, hn₂, hn₃⟩

end Papers.arxiv_2408_07810
