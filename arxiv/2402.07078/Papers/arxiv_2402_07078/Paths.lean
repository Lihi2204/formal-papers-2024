module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiranmoy Pal, Sarojini Mohapatra, "Quantum
   pair state transfer on isomorphic branches", arXiv:2402.07078,
   https://arxiv.org/abs/2402.07078, DOI: https://doi.org/10.1016/j.laa.2026.03.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.PathSpectrum
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2402_07078.Basic
public import Papers.arxiv_2402_07078.IsomorphicBranches

import PaperLib.Combinatorics.SpectralGraph.PathPGST
import PaperLib.NumberTheory.Cyclotomic.CosineAlgebraic
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2402_07078.BranchFamilies
import Papers.arxiv_2402_07078.Periodicity
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Pair State Transfer on Paths and Graph Products

This module formalizes Section 4.1 (*Paths*) of Hiranmoy Pal and Sarojini Mohapatra, *Quantum
pair state transfer on isomorphic branches* (`arXiv:2402.07078`), proved under standard Lean
axioms.

## Main declarations

- **Eigenvalue support of pairs in `P_n`**:
  `mem_pairEigenvalueSupport_pathEigenvalue_iff`,
  `mem_pairEigenvalueSupport_pathEigenvalue_one_of_even`,
  `mem_pairEigenvalueSupport_pathEigenvalue_one_of_odd`,
  `five_le_card_pairEigenvalueSupport_pathGraph_of_odd`.
- **Complete characterization of PPST on `P_n`**:
  `hasPerfectPairStateTransferAt_pathGraph_three`,
  `hasPerfectPairStateTransferAt_pathGraph_seven`,
  `hasPerfectPairStateTransfer_pathGraph_iff` (using `hasPerfectPairStateTransferAt_pathGraph_five`
  from `Papers.arxiv_2402_07078.BranchFamilies`).
- **Adding edges to `P_6` and `≤ 4` edges on `P_n`**:
  `pathSixPlusOneEdge`, `hasPerfectPairStateTransferAt_pathSixPlusOneEdge`,
  `pathSixPlusTwoEdges`, `hasPerfectPairStateTransferAt_pathSixPlusTwoEdges`,
  `pathSixPlusThreeEdges`, `hasPerfectPairStateTransferAt_pathSixPlusThreeEdges`,
  `exists_supergraph_pathGraph_hasPerfectPairStateTransfer_le_four_edges`.
- **van Bommel PGST and pair-PGST on `P_n`**:
  `hasPrettyGoodStateTransfer_pathGraph_iff_paper`,
  `hasPrettyGoodPairStateTransfer_pathGraph_of_dyadic`.
- **Cartesian product, join, and corona families**:
  `IsIsomorphicBranches.boxProd_right`, `IsIsomorphicBranches.join_right`,
  `IsIsomorphicBranches.corona_right`,
  `hasPrettyGoodPairStateTransfer_pathGraph_three_boxProd_pathGraph`,
  `hasPrettyGoodPairStateTransfer_cycleGraph_four_boxProd_pathGraph`,
  `hasPrettyGoodPairStateTransfer_join_pathGraph`,
  `hasPrettyGoodPairStateTransfer_corona_pathGraph`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`, Section 4.1
(*Paths*, lines 374–503):
- Lines 376–385: `mem_pairEigenvalueSupport_pathEigenvalue_iff`,
  `mem_pairEigenvalueSupport_pathEigenvalue_one_of_even`,
  `mem_pairEigenvalueSupport_pathEigenvalue_one_of_odd`.
- Lines 388–394: `five_le_card_pairEigenvalueSupport_pathGraph_of_odd`.
- Lines 398–410: `hasPerfectPairStateTransferAt_pathGraph_three`,
  `hasPerfectPairStateTransferAt_pathGraph_five` (`BranchFamilies`),
  `hasPerfectPairStateTransferAt_pathGraph_seven`,
  `hasPerfectPairStateTransfer_pathGraph_iff`.
- Lines 412–479: `pathSixPlusOneEdge`, `pathSixPlusTwoEdges`,
  `pathSixPlusThreeEdges`, and
  `exists_supergraph_pathGraph_hasPerfectPairStateTransfer_le_four_edges`.
- Lines 483–501: `hasPrettyGoodStateTransfer_pathGraph_iff_paper`,
  `hasPrettyGoodPairStateTransfer_pathGraph_of_dyadic`.
- Line 502: Cartesian products `P_3 □ P_n`, `C_4 □ P_n`, joins `G + P_n`, and coronas `G ∘ P_n`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2402_07078

/-! ### 1. Eigenvalue Support of Pairs in `P_n` and Lemmas `2l1`–`2l2` -/

section PathSupport

private lemma sin_sub_sin_eq (x y : ℝ) :
    Real.sin x - Real.sin y = 2 * Real.sin ((x - y) / 2) * Real.cos ((x + y) / 2) := by
  have hx : x = (x + y) / 2 + (x - y) / 2 := by ring
  have hy : y = (x + y) / 2 - (x - y) / 2 := by ring
  conv_lhs => rw [hx, hy, Real.sin_add, Real.sin_sub]
  ring

private lemma real_cos_eq_zero_iff (θ : ℝ) :
    Real.cos θ = 0 ↔ ∃ k : ℤ, θ = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  rw [← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩⟩

/-- Membership of `SimpleGraph.pathEigenvalue n j` in `pairEigenvalueSupport (pathGraph n) a b`
in terms of the sine eigenvector entries at `a` and `b`. -/
theorem mem_pairEigenvalueSupport_pathEigenvalue_iff (n : ℕ) (j a b : Fin n) :
    SimpleGraph.pathEigenvalue n j ∈ pairEigenvalueSupport (SimpleGraph.pathGraph n) a b ↔
      Real.sin (((j.1 : ℝ) + 1) * ((a.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) ≠
        Real.sin (((j.1 : ℝ) + 1) * ((b.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rw [mem_pairEigenvalueSupport_iff, pairDiffVec_def]
  exact not_congr
    (SimpleGraph.spectralProj_pathEigenvalue_mulVec_sub_single_eq_zero_iff n j a b)

private lemma notMem_pairEigenvalueSupport_pathEigenvalue_imp {n : ℕ} (j a b : Fin n)
    (hnot : SimpleGraph.pathEigenvalue n j ∉
      pairEigenvalueSupport (SimpleGraph.pathGraph n) a b) :
    (2 * (n + 1) ∣ (j.1 + 1) * Int.natAbs ((a.1 : ℤ) - b.1)) ∨
      ∃ k : ℤ, ((j.1 : ℤ) + 1) * ((a.1 : ℤ) + 1 + ((b.1 : ℤ) + 1)) =
        (2 * k + 1) * ((n : ℤ) + 1) := by
  have heq :
      Real.sin (((j.1 : ℝ) + 1) * ((a.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) =
        Real.sin (((j.1 : ℝ) + 1) * ((b.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
    by_contra hne
    exact hnot ((mem_pairEigenvalueSupport_pathEigenvalue_iff n j a b).mpr hne)
  have hdiff := sub_eq_zero.mpr heq
  rw [sin_sub_sin_eq, mul_assoc] at hdiff
  have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have ha1 :
      (((j.1 : ℝ) + 1) * ((a.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) -
          ((j.1 : ℝ) + 1) * ((b.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) / 2 =
        ((j.1 : ℝ) + 1) * (((a.1 : ℝ) - b.1) * Real.pi) / (2 * ((n : ℝ) + 1)) := by
    field_simp [hn_ne]; ring
  have ha2 :
      (((j.1 : ℝ) + 1) * ((a.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) +
          ((j.1 : ℝ) + 1) * ((b.1 : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) / 2 =
        ((j.1 : ℝ) + 1) * (((a.1 : ℝ) + 1) + ((b.1 : ℝ) + 1)) * Real.pi /
          (2 * ((n : ℝ) + 1)) := by
    field_simp [hn_ne]
  rw [ha1, ha2] at hdiff
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero) with hsin | hcos
  · left
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hreal : (2 * ((n : ℝ) + 1)) * k = ((j.1 : ℝ) + 1) * ((a.1 : ℝ) - b.1) := by
      have hk' := congrArg (· / Real.pi) hk
      field_simp [Real.pi_ne_zero, hn_ne] at hk'
      linarith
    have hint : (2 * ((n : ℤ) + 1)) * k = ((j.1 : ℤ) + 1) * ((a.1 : ℤ) - b.1) :=
      Int.cast_injective (α := ℝ) (by push_cast; exact hreal)
    have habs := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul] at habs
    have h1 : Int.natAbs ((n : ℤ) + 1) = n + 1 := by omega
    have h2 : Int.natAbs ((j.1 : ℤ) + 1) = j.1 + 1 := by omega
    rw [show Int.natAbs 2 = 2 by rfl, h1, h2] at habs
    exact ⟨k.natAbs, habs.symm⟩
  · right
    obtain ⟨k, hk⟩ := (real_cos_eq_zero_iff _).mp hcos
    refine ⟨k, Int.cast_injective (α := ℝ) ?_⟩
    have hreal :
        ((j.1 : ℝ) + 1) * (((a.1 : ℝ) + 1) + ((b.1 : ℝ) + 1)) =
          (2 * (k : ℝ) + 1) * ((n : ℝ) + 1) := by
      have hk' := congrArg (· / Real.pi) hk
      field_simp [Real.pi_ne_zero, hn_ne] at hk'
      linarith
    push_cast; exact hreal

/-- **Lemma `2l1` (even case)**: when `n` is even and `a ≠ b`, the second-largest path eigenvalue
`λ₂ = 2 cos(2π/(n+1))` lies in `pairEigenvalueSupport (pathGraph n) a b`. -/
theorem mem_pairEigenvalueSupport_pathEigenvalue_one_of_even {n : ℕ} (hn : 1 < n)
    (heven : Even n) {a b : Fin n} (hab : a ≠ b) :
    SimpleGraph.pathEigenvalue n ⟨1, hn⟩ ∈
      pairEigenvalueSupport (SimpleGraph.pathGraph n) a b := by
  by_contra hnot
  have hD_pos : 0 < Int.natAbs ((a.1 : ℤ) - b.1) := by
    have hne : (a.1 : ℤ) - b.1 ≠ 0 := fun h ↦ hab (Fin.ext (by omega))
    omega
  have hD_lt : Int.natAbs ((a.1 : ℤ) - b.1) < n + 1 := by
    have := a.isLt; have := b.isLt; omega
  rcases notMem_pairEigenvalueSupport_pathEigenvalue_imp ⟨1, hn⟩ a b hnot with hdvd | ⟨k, hk⟩
  · have hle := Nat.le_of_dvd (by dsimp; positivity) hdvd
    dsimp at hle; omega
  · obtain ⟨m, rfl⟩ := heven
    dsimp at hk
    have hlin : 2 * ((a.1 : ℤ) + 1 + ((b.1 : ℤ) + 1)) = 2 * (2 * k * m + k + m) + 1 := by
      linear_combination hk
    omega

/-- **Lemma `2l1` (odd case)**: when `n` is odd and `a ≠ b` with
`(a + 1) + (b + 1) ∉ {(n + 1)/2, 3(n + 1)/2}`, `λ₂` lies in
`pairEigenvalueSupport (pathGraph n) a b`. -/
theorem mem_pairEigenvalueSupport_pathEigenvalue_one_of_odd {n : ℕ} (hn : 1 < n)
    (hodd : Odd n) {a b : Fin n} (hab : a ≠ b)
    (h1 : (a.1 + 1) + (b.1 + 1) ≠ (n + 1) / 2)
    (h2 : (a.1 + 1) + (b.1 + 1) ≠ 3 * (n + 1) / 2) :
    SimpleGraph.pathEigenvalue n ⟨1, hn⟩ ∈
      pairEigenvalueSupport (SimpleGraph.pathGraph n) a b := by
  by_contra hnot
  have hD_pos : 0 < Int.natAbs ((a.1 : ℤ) - b.1) := by
    have hne : (a.1 : ℤ) - b.1 ≠ 0 := fun h ↦ hab (Fin.ext (by omega))
    omega
  have hD_lt : Int.natAbs ((a.1 : ℤ) - b.1) < n + 1 := by
    have := a.isLt; have := b.isLt; omega
  rcases notMem_pairEigenvalueSupport_pathEigenvalue_imp ⟨1, hn⟩ a b hnot with hdvd | ⟨k, hk⟩
  · have hle := Nat.le_of_dvd (by dsimp; positivity) hdvd
    dsimp at hle; omega
  · obtain ⟨t, rfl⟩ := hodd
    dsimp at hk
    have hs : (a.1 : ℤ) + 1 + ((b.1 : ℤ) + 1) = (2 * k + 1) * ((t : ℤ) + 1) := by linarith
    have hpos : (0 : ℤ) < (a.1 : ℤ) + 1 + ((b.1 : ℤ) + 1) := by omega
    have hlt : (a.1 : ℤ) + 1 + ((b.1 : ℤ) + 1) < 4 * ((t : ℤ) + 1) := by
      have := a.isLt; have := b.isLt; omega
    have hk_cases : k = 0 ∨ k = 1 := by
      have hlo : (0 : ℤ) < 2 * k + 1 := by nlinarith
      have hhi : 2 * k + 1 < 4 := by nlinarith
      omega
    rcases hk_cases with rfl | rfl <;> omega

/-- **Lemma `2l2`**: for odd `n > 8`, any distinct vertices `a, b` with `(a+1)+(b+1) = (n+1)/2`
have eigenvalue support of size at least `5`. -/
theorem five_le_card_pairEigenvalueSupport_pathGraph_of_odd {n : ℕ} (hodd : Odd n)
    (hn : 8 < n) {a b : Fin n} (hab : a ≠ b) (hsum : (a.1 + 1) + (b.1 + 1) = (n + 1) / 2) :
    5 ≤ (pairEigenvalueSupport (SimpleGraph.pathGraph n) a b).card := by
  obtain ⟨t, rfl⟩ := hodd
  let m : ℕ := t + 1
  let D : ℕ := Int.natAbs ((a.1 : ℤ) - b.1)
  have hm5 : 5 ≤ m := by dsimp [m]; omega
  have hD_pos : 1 ≤ D := by
    have hne : (a.1 : ℤ) - b.1 ≠ 0 := fun h ↦ hab (Fin.ext (by omega))
    dsimp [D]; omega
  have hD_le : D + 2 ≤ m := by dsimp [D, m]; omega
  have hdvd_of_notMem :
      ∀ (r : ℕ) (hr_pos : 0 < r) (hr_lt : r - 1 < 2 * t + 1) (_ : r % 4 ≠ 2),
        SimpleGraph.pathEigenvalue (2 * t + 1) ⟨r - 1, hr_lt⟩ ∉
          pairEigenvalueSupport (SimpleGraph.pathGraph (2 * t + 1)) a b →
        4 * m ∣ r * D := by
    intro r hr_pos hr_lt hr_mod hnot
    rcases notMem_pairEigenvalueSupport_pathEigenvalue_imp ⟨r - 1, hr_lt⟩ a b hnot with
      hdvd | ⟨k, hk⟩
    · simpa [m, D, Nat.sub_add_cancel hr_pos, show 2 * (2 * t + 1 + 1) = 4 * (t + 1) by omega]
        using hdvd
    · exfalso
      have h1 : ((⟨r - 1, hr_lt⟩ : Fin (2 * t + 1)).1 : ℤ) + 1 = r := by
        dsimp; exact_mod_cast Nat.sub_add_cancel hr_pos
      have h2 : (a.1 : ℤ) + 1 + ((b.1 : ℤ) + 1) = m := by dsimp [m]; omega
      have h3 : ((2 * t + 1 : ℕ) : ℤ) + 1 = 2 * m := by dsimp [m]; ring
      rw [h1, h2, h3] at hk
      have hr_eq : (r : ℤ) = 2 * (2 * k + 1) := by nlinarith
      omega
  have hmem_le4 :
      ∀ (r : ℕ) (hr_pos : 0 < r) (_ : r ≤ 4) (_ : r % 4 ≠ 2) (hr_lt : r - 1 < 2 * t + 1),
        SimpleGraph.pathEigenvalue (2 * t + 1) ⟨r - 1, hr_lt⟩ ∈
          pairEigenvalueSupport (SimpleGraph.pathGraph (2 * t + 1)) a b := by
    intro r hr_pos hr_le hr_mod hr_lt
    by_contra hnot
    have hdvd := hdvd_of_notMem r hr_pos hr_lt hr_mod hnot
    have hlt : r * D < 4 * m := by nlinarith
    exact absurd (Nat.le_of_dvd (Nat.mul_pos hr_pos hD_pos) hdvd) (by omega)
  have hmem0 := hmem_le4 1 (by norm_num) (by norm_num) (by decide) (by omega)
  have hmem2 := hmem_le4 3 (by norm_num) (by norm_num) (by decide) (by omega)
  have hmem3 := hmem_le4 4 (by norm_num) (by norm_num) (by decide) (by omega)
  let A : Finset (Fin (2 * t + 1)) := {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  let B : Finset (Fin (2 * t + 1)) := {⟨4, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩}
  let P : Fin (2 * t + 1) → Prop := fun j ↦
    SimpleGraph.pathEigenvalue (2 * t + 1) j ∈
      pairEigenvalueSupport (SimpleGraph.pathGraph (2 * t + 1)) a b
  let B_in := B.filter P
  let B_out := B.filter (fun j ↦ ¬ P j)
  have hB_out_eq : ∀ j ∈ B_out, (j.1 + 1) * D = 4 * m := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hB : j = ⟨4, by omega⟩ ∨ j = ⟨6, by omega⟩ ∨ j = ⟨7, by omega⟩ := by
      simpa [B] using hj.1
    have hdvd : 4 * m ∣ (j.1 + 1) * D := by
      rcases hB with rfl | rfl | rfl
      · exact hdvd_of_notMem 5 (by norm_num) (by omega) (by decide) hj.2
      · exact hdvd_of_notMem 7 (by norm_num) (by omega) (by decide) hj.2
      · exact hdvd_of_notMem 8 (by norm_num) (by omega) (by decide) hj.2
    have hj_le8 : j.1 + 1 ≤ 8 := by rcases hB with rfl | rfl | rfl <;> norm_num
    have hlt : (j.1 + 1) * D < 8 * m := by nlinarith
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by nlinarith [Nat.succ_pos j.1]
    rw [hq, hq1, mul_one]
  have hB_out_le1 : B_out.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    have hmul : (j₁.1 + 1) * D = (j₂.1 + 1) * D :=
      (hB_out_eq j₁ hj₁).trans (hB_out_eq j₂ hj₂).symm
    exact Fin.ext (by nlinarith)
  have hB_card : B.card = 3 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  have hB_split : B_in.card + B_out.card = B.card := B.card_filter_add_card_filter_not P
  have hB_in_ge2 : 2 ≤ B_in.card := by omega
  have hA_card : A.card = 3 := by
    dsimp [A]
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  have hdisj : Disjoint A B_in := Finset.disjoint_left.mpr fun j hjA hjB ↦ by
    have hj1 : j = ⟨0, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := by
      simpa [A] using hjA
    have hj2 : j = ⟨4, by omega⟩ ∨ j = ⟨6, by omega⟩ ∨ j = ⟨7, by omega⟩ := by
      simpa [B] using Finset.filter_subset _ _ hjB
    rcases hj1 with rfl | rfl | rfl <;> rcases hj2 with h | h | h <;>
      exact absurd (congrArg Fin.val h) (by dsimp; omega)
  have hsub :
      (A ∪ B_in).image (SimpleGraph.pathEigenvalue (2 * t + 1)) ⊆
        pairEigenvalueSupport (SimpleGraph.pathGraph (2 * t + 1)) a b := by
    intro θ hθ
    rw [Finset.mem_image] at hθ
    obtain ⟨j, hj, rfl⟩ := hθ
    rcases Finset.mem_union.mp hj with hjA | hjB
    · have hj1 : j = ⟨0, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := by
        simpa [A] using hjA
      rcases hj1 with rfl | rfl | rfl
      exacts [hmem0, hmem2, hmem3]
    · exact (Finset.mem_filter.mp hjB).2
  have him_card :
      ((A ∪ B_in).image (SimpleGraph.pathEigenvalue (2 * t + 1))).card = (A ∪ B_in).card :=
    Finset.card_image_of_injective _ (SimpleGraph.pathEigenvalue_injective (2 * t + 1))
  calc 5 ≤ A.card + B_in.card := by omega
    _ = (A ∪ B_in).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((A ∪ B_in).image (SimpleGraph.pathEigenvalue (2 * t + 1))).card := him_card.symm
    _ ≤ (pairEigenvalueSupport (SimpleGraph.pathGraph (2 * t + 1)) a b).card :=
        Finset.card_le_card hsub

end PathSupport

/-! ### 2. Complete Characterization of PPST on `P_n` -/

section PathPPST

private lemma isIsomorphicBranches_pathGraph_of_odd {n m : ℕ} (hn : n = 2 * m + 1) :
    IsIsomorphicBranches (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n)
      (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n - 1 - i.1, by omega⟩) := by
  rw [isIsomorphicBranches_def]
  refine ⟨fun x y h ↦ Fin.ext (Fin.mk.inj h),
    fun x y h ↦ Fin.ext (by have := Fin.mk.inj h; omega),
    fun x y h ↦ by have := Fin.mk.inj h; omega,
    fun x y ↦ by simp [SimpleGraph.pathGraph_adj],
    fun x y ↦ by simp only [SimpleGraph.pathGraph_adj]; omega,
    fun x y ↦ by simp only [SimpleGraph.pathGraph_adj]; omega,
    fun x y hy₁ hy₂ ↦ ?_⟩
  have hym : y.1 = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hy₁ ⟨y.1, hlt⟩ (Fin.ext rfl)
    · exact hy₂ ⟨n - 1 - y.1, by omega⟩ (Fin.ext (by dsimp; omega))
  simp only [SimpleGraph.pathGraph_adj, hym]
  omega

/-- **`P_3` PPST witness**: `(0, 1)` transfers to `(1, 2)` at `π / √2` with phase `1`. -/
theorem hasPerfectPairStateTransferAt_pathGraph_three :
    HasPerfectPairStateTransferAt (SimpleGraph.pathGraph 3) 0 1 1 2 (Real.pi / Real.sqrt 2) := by
  rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def]
  refine ⟨⟨by decide, by decide, fun h ↦ by
    have h0 := Set.ext_iff.mp h 0; simp at h0⟩, 1, ?_⟩
  rw [pairDiffVec_def, pairDiffVec_def, Matrix.mulVec_sub,
    SimpleGraph.quantumWalk_pathGraph_three_mulVec_single_zero,
    SimpleGraph.quantumWalk_pathGraph_three_mulVec_single_one, one_smul]
  ext i
  fin_cases i <;> simp

/-- **`P_7` PPST witness**: `(0, 6)` transfers to `(2, 4)` at `π / √2` via isomorphic `P_3`
branches. -/
theorem hasPerfectPairStateTransferAt_pathGraph_seven :
    HasPerfectPairStateTransferAt (SimpleGraph.pathGraph 7) 0 6 2 4 (Real.pi / Real.sqrt 2) := by
  have hbr := isIsomorphicBranches_pathGraph_of_odd (n := 7) (m := 3) rfl
  simpa using
    hbr.hasPerfectPairStateTransferAt SimpleGraph.hasPerfectStateTransferAt_pathGraph_three

private lemma IsIsomorphicBranches.exists_hasPerfectStateTransfer_of_pair {V₁ V : Type*}
    [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V] {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a : V₁} {c d : V}
    (hppst : HasPerfectPairStateTransfer G (ι₁ a) (ι₂ a) c d) :
    ∃ b : V₁, X₁.HasPerfectStateTransfer a b := by
  obtain ⟨b, hcases, hpgst_b, _⟩ :=
    h.exists_hasPrettyGoodStateTransfer_of_pair hppst.hasPrettyGoodPairStateTransfer
  refine ⟨b, ?_⟩
  rw [hasPrettyGoodPairStateTransfer_def] at hpgst_b
  obtain ⟨γ₀, t₀, hpgst_b'⟩ := hpgst_b
  rw [hasPrettyGoodPairStateTransferWith_def, areLinearlyIndependentPairs_def] at hpgst_b'
  have hab : a ≠ b := fun heq ↦ hpgst_b'.1.2.2 (by rw [heq])
  obtain ⟨τ', hτ'_pos, hτ'_at⟩ :=
    (hasPerfectPairStateTransfer_iff_exists_pos G (ι₁ a) (ι₂ a) c d).mp hppst
  rw [hasPerfectPairStateTransferAt_def] at hτ'_at
  obtain ⟨_, γ, hmul⟩ := hτ'_at
  obtain ⟨γ', hmul'⟩ : ∃ γ' : ℂ,
      G.quantumWalk τ' *ᵥ pairDiffVec (ι₁ a) (ι₂ a) = γ' • pairDiffVec (ι₁ b) (ι₂ b) := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨γ, hmul⟩
    · exact ⟨-γ, by rw [hmul, pairDiffVec_swap (ι₁ b) (ι₂ b), smul_neg, neg_smul]⟩
  have hanti : (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ
      (X₁.quantumWalk τ' *ᵥ Pi.single a 1) =
      (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ (γ' • Pi.single b 1) := by
    have hL := h.quantumWalk_mulVec_pairDiffVec τ' a
    have hR := pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.disj b
    have hcomb := hL.symm.trans (hmul'.trans (by rw [hR, smul_comm, ← Matrix.mulVec_smul]))
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact smul_right_injective _ hsqrt hcomb
  have hBB : ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom)ᵀ *
      (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom = 1 := by
    have hreal := congrArg (Matrix.map · Complex.ofRealHom)
      (transpose_branchAntiMatrix_mul_self (V := V) h.inj₁ h.inj₂ h.disj)
    rw [Matrix.map_mul, Matrix.transpose_map] at hreal
    ext i j
    simpa [Matrix.one_apply] using congrFun (congrFun hreal i) j
  have hwalk := congrArg (((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom)ᵀ *ᵥ ·) hanti
  rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec] at hwalk
  rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec] at hwalk
  rw [X₁.hasPerfectStateTransfer_def]
  exact ⟨τ',
    (X₁.hasPerfectStateTransferAt_iff_exists_mulVec a b τ').mpr ⟨hab, hτ'_pos, γ', hwalk⟩⟩

private lemma pathEigenvalue_four_zero :
    SimpleGraph.pathEigenvalue 4 0 = (Real.sqrt 5 + 1) / 2 := by
  rw [SimpleGraph.pathEigenvalue_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat]
  rw [show ((0 : ℝ) + 1) * Real.pi / (4 + 1) = Real.pi / 5 by ring, Real.cos_pi_div_five]
  ring

private lemma pathEigenvalue_four_one :
    SimpleGraph.pathEigenvalue 4 1 = (Real.sqrt 5 - 1) / 2 := by
  rw [SimpleGraph.pathEigenvalue_apply]
  simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show ((1 : ℝ) + 1) * Real.pi / (4 + 1) = 2 * (Real.pi / 5) by ring,
    Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma pathEigenvalue_four_three :
    SimpleGraph.pathEigenvalue 4 3 = -(Real.sqrt 5 + 1) / 2 := by
  have hrev : (3 : Fin 4) = (0 : Fin 4).rev := by decide
  rw [hrev, SimpleGraph.pathEigenvalue_rev, pathEigenvalue_four_zero]; ring

private lemma not_isPairPeriodic_pathGraph_four_of_sum_ne_five {x y : Fin 4} (hxy : x ≠ y)
    (hsum : (x.1 + 1) + (y.1 + 1) ≠ 5) :
    ¬ IsPairPeriodic (SimpleGraph.pathGraph 4) x y := by
  rw [isPairPeriodic_def]
  rintro ⟨τ, hτ⟩
  have hD_pos : 0 < Int.natAbs ((x.1 : ℤ) - y.1) := by
    have hne : (x.1 : ℤ) - y.1 ≠ 0 := fun h ↦ hxy (Fin.ext (by omega))
    omega
  have hD_le : Int.natAbs ((x.1 : ℤ) - y.1) ≤ 3 := by
    have := x.isLt; have := y.isLt; omega
  have hmem0 :
      SimpleGraph.pathEigenvalue 4 0 ∈ pairEigenvalueSupport (SimpleGraph.pathGraph 4) x y := by
    by_contra hnot
    rcases notMem_pairEigenvalueSupport_pathEigenvalue_imp 0 x y hnot with hdvd | ⟨k, hk⟩
    · have := Nat.le_of_dvd (by dsimp; omega) hdvd; dsimp at this; omega
    · have := x.isLt; have := y.isLt; dsimp at hk; omega
  have hmem1 :
      SimpleGraph.pathEigenvalue 4 1 ∈ pairEigenvalueSupport (SimpleGraph.pathGraph 4) x y :=
    mem_pairEigenvalueSupport_pathEigenvalue_one_of_even (by decide) (by decide) hxy
  have hmem3 :
      SimpleGraph.pathEigenvalue 4 3 ∈ pairEigenvalueSupport (SimpleGraph.pathGraph 4) x y := by
    by_contra hnot
    rcases notMem_pairEigenvalueSupport_pathEigenvalue_imp 3 x y hnot with hdvd | ⟨k, hk⟩
    · have : (10 : ℕ) ∣ 4 * Int.natAbs ((x.1 : ℤ) - y.1) := by simpa using hdvd
      omega
    · dsimp at hk; omega
  have hne01 : SimpleGraph.pathEigenvalue 4 0 ≠ SimpleGraph.pathEigenvalue 4 1 :=
    (SimpleGraph.pathEigenvalue_injective 4).ne (by decide)
  obtain ⟨q, hq⟩ := hτ.ratio_mem_range_ratCast hmem0 hmem3 hmem0 hmem1 hne01
  rw [pathEigenvalue_four_zero, pathEigenvalue_four_three, pathEigenvalue_four_one] at hq
  have hsimp :
      ((Real.sqrt 5 + 1) / 2 - -(Real.sqrt 5 + 1) / 2) /
          ((Real.sqrt 5 + 1) / 2 - (Real.sqrt 5 - 1) / 2) =
        Real.sqrt 5 + 1 := by ring
  rw [hsimp] at hq
  exact (by decide : Nat.Prime 5).irrational_sqrt ⟨q - 1, by push_cast; linarith⟩

private lemma not_hasPerfectPairStateTransfer_pathGraph_four (a b c d : Fin 4) :
    ¬ HasPerfectPairStateTransfer (SimpleGraph.pathGraph 4) a b c d := by
  intro hppst
  have hper1 := hppst.isPairPeriodic
  have hper2 := hppst.symm.isPairPeriodic
  obtain ⟨τ, hτ⟩ := (hasPerfectPairStateTransfer_def (SimpleGraph.pathGraph 4) a b c d).mp hppst
  rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def] at hτ
  obtain ⟨⟨hab, hcd, hne⟩, _⟩ := hτ
  have hab5 : (a.1 + 1) + (b.1 + 1) = 5 := by
    by_contra h; exact not_isPairPeriodic_pathGraph_four_of_sum_ne_five hab h hper1
  have hcd5 : (c.1 + 1) + (d.1 + 1) = 5 := by
    by_contra h; exact not_isPairPeriodic_pathGraph_four_of_sum_ne_five hcd h hper2
  have h2c1 := hppst.arePairStronglyCospectral.card_neighborFinset_union_sub_inter_eq
  have hpair : ∀ {x y : Fin 4}, x ≠ y → (x.1 + 1) + (y.1 + 1) = 5 →
      (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
    intro x y hxy hsum; fin_cases x <;> fin_cases y <;> simp_all
  rcases hpair hab hab5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hpair hcd hcd5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (try exact absurd rfl hne) <;> (try exact absurd (Set.pair_comm _ _) hne) <;>
    exact absurd h2c1 (by decide)

private lemma not_hasPerfectPairStateTransfer_pathGraph_two_mul_add_one (m : ℕ)
    (hno : ∀ x y : Fin m, ¬ (SimpleGraph.pathGraph m).HasPerfectStateTransfer x y)
    (j : Fin (2 * m + 1))
    (hdeg : 2 < Polynomial.natDegree (minpoly ℚ (SimpleGraph.pathEigenvalue (2 * m + 1) j)))
    (hj_dvd : ∀ a b : Fin (2 * m + 1), a ≠ b →
      ¬ 2 * (2 * m + 2) ∣ (j.1 + 1) * Int.natAbs ((a.1 : ℤ) - b.1))
    (hj_cos : ∀ a b : Fin (2 * m + 1), (a.1 + 1) + (b.1 + 1) ≠ 2 * m + 2 →
      ∀ k : ℤ, ((j.1 : ℤ) + 1) * ((a.1 : ℤ) + 1 + ((b.1 : ℤ) + 1)) ≠
        (2 * k + 1) * ((2 * m + 1 : ℤ) + 1))
    (a b c d : Fin (2 * m + 1)) :
    ¬ HasPerfectPairStateTransfer (SimpleGraph.pathGraph (2 * m + 1)) a b c d := by
  intro hppst
  obtain ⟨τ, hτ⟩ := (hasPerfectPairStateTransfer_def (SimpleGraph.pathGraph (2 * m + 1))
    a b c d).mp hppst
  rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def] at hτ
  have hab : a ≠ b := hτ.1.1
  by_cases hrev : b = a.rev
  · subst hrev
    have hbr := isIsomorphicBranches_pathGraph_of_odd (n := 2 * m + 1) (m := m) rfl
    have ham : a.1 ≠ m := fun h ↦ hab (Fin.ext (by simp [Fin.val_rev]; omega))
    rcases lt_or_gt_of_ne ham with hlt | hgt
    · have hpst := hbr.exists_hasPerfectStateTransfer_of_pair (a := ⟨a.1, hlt⟩) <| by
        have ha_eq : (⟨(⟨a.1, hlt⟩ : Fin m).1, by omega⟩ : Fin (2 * m + 1)) = a := Fin.ext rfl
        have hb_eq : (⟨2 * m + 1 - 1 - (⟨a.1, hlt⟩ : Fin m).1, by omega⟩ : Fin (2 * m + 1)) =
            a.rev := Fin.ext (by simp [Fin.val_rev])
        rw [ha_eq, hb_eq]
        exact hppst
      obtain ⟨x, hx⟩ := hpst
      exact hno ⟨a.1, hlt⟩ x hx
    · have ha_rev_lt : a.rev.1 < m := by simp [Fin.val_rev]; omega
      have hpst := hbr.exists_hasPerfectStateTransfer_of_pair (a := ⟨a.rev.1, ha_rev_lt⟩) <| by
        have ha_eq : (⟨(⟨a.rev.1, ha_rev_lt⟩ : Fin m).1, by omega⟩ : Fin (2 * m + 1)) =
            a.rev := Fin.ext rfl
        have hb_eq :
            (⟨2 * m + 1 - 1 - (⟨a.rev.1, ha_rev_lt⟩ : Fin m).1, by omega⟩ : Fin (2 * m + 1)) =
              a := Fin.ext (by simp [Fin.val_rev]; omega)
        rw [ha_eq, hb_eq]
        exact hppst.swap_left
      obtain ⟨x, hx⟩ := hpst
      exact hno ⟨a.rev.1, ha_rev_lt⟩ x hx
  · have hsum_ne : (a.1 + 1) + (b.1 + 1) ≠ 2 * m + 2 := fun h ↦
      hrev (Fin.ext (by simp [Fin.val_rev]; omega))
    have hmem :
        SimpleGraph.pathEigenvalue (2 * m + 1) j ∈
          pairEigenvalueSupport (SimpleGraph.pathGraph (2 * m + 1)) a b := by
      by_contra hnot
      rcases notMem_pairEigenvalueSupport_pathEigenvalue_imp j a b hnot with hdvd | ⟨k, hk⟩
      · exact hj_dvd a b hab hdvd
      · exact hj_cos a b hsum_ne k hk
    have hdeg_le := hppst.isPairPeriodic.natDegree_minpoly_le_two hmem
    omega

private lemma not_hasPerfectPairStateTransfer_pathGraph_nine (a b c d : Fin 9) :
    ¬ HasPerfectPairStateTransfer (SimpleGraph.pathGraph 9) a b c d := by
  refine not_hasPerfectPairStateTransfer_pathGraph_two_mul_add_one 4
    SimpleGraph.not_hasPerfectStateTransfer_pathGraph_four 2 ?_ ?_ ?_ a b c d
  · have hval :
        SimpleGraph.pathEigenvalue 9 2 =
          2 * Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / ((20 : ℕ) : ℝ)) := by
      rw [SimpleGraph.pathEigenvalue_apply, show (2 : Fin 9).1 = 2 by decide]
      push_cast; congr 2; ring
    have hdeg := Real.natDegree_minpoly_two_mul_cos_two_pi_mul_div (k := 3) (m := 20)
      (by norm_num) (by decide)
    rw [hval, hdeg]
    decide
  · intro x y hxy hdvd
    have hD_pos : 0 < Int.natAbs ((x.1 : ℤ) - y.1) := by
      have hne : (x.1 : ℤ) - y.1 ≠ 0 := fun h ↦ hxy (Fin.ext (by omega))
      omega
    have := x.isLt; have := y.isLt
    have : 20 ∣ 3 * Int.natAbs ((x.1 : ℤ) - y.1) := by simpa using hdvd
    omega
  · intro x y hsum k hk
    have := x.isLt; have := y.isLt; dsimp at hk; omega

private lemma not_hasPerfectPairStateTransfer_pathGraph_eleven (a b c d : Fin 11) :
    ¬ HasPerfectPairStateTransfer (SimpleGraph.pathGraph 11) a b c d := by
  refine not_hasPerfectPairStateTransfer_pathGraph_two_mul_add_one 5
    SimpleGraph.not_hasPerfectStateTransfer_pathGraph_five 4 ?_ ?_ ?_ a b c d
  · have hval :
        SimpleGraph.pathEigenvalue 11 4 =
          2 * Real.cos (2 * Real.pi * ((5 : ℕ) : ℝ) / ((24 : ℕ) : ℝ)) := by
      rw [SimpleGraph.pathEigenvalue_apply, show (4 : Fin 11).1 = 4 by decide]
      push_cast; congr 2; ring
    have hdeg := Real.natDegree_minpoly_two_mul_cos_two_pi_mul_div (k := 5) (m := 24)
      (by norm_num) (by decide)
    rw [hval, hdeg]
    decide
  · intro x y hxy hdvd
    have hD_pos : 0 < Int.natAbs ((x.1 : ℤ) - y.1) := by
      have hne : (x.1 : ℤ) - y.1 ≠ 0 := fun h ↦ hxy (Fin.ext (by omega))
      omega
    have := x.isLt; have := y.isLt
    have : 24 ∣ 5 * Int.natAbs ((x.1 : ℤ) - y.1) := by simpa using hdvd
    omega
  · intro x y hsum k hk
    have := x.isLt; have := y.isLt; dsimp at hk; omega

private lemma card_pairEigenvalueSupport_pathGraph_le_four {n : ℕ} {a b c d : Fin n}
    (hppst : HasPerfectPairStateTransfer (SimpleGraph.pathGraph n) a b c d) :
    (pairEigenvalueSupport (SimpleGraph.pathGraph n) a b).card ≤ 4 := by
  refine hppst.isPairPeriodic.card_pairEigenvalueSupport_le_four_of_abs_lt_two fun θ hθ ↦ ?_
  have hs := pairEigenvalueSupport_subset_spectrum (SimpleGraph.pathGraph n) a b hθ
  rw [SimpleGraph.spectrumMultiset_toFinset_pathGraph, Finset.mem_image] at hs
  obtain ⟨j, _, rfl⟩ := hs
  exact SimpleGraph.abs_pathEigenvalue_lt_two j

/-- **Complete characterization of PPST on paths**: `SimpleGraph.pathGraph n` (`2 ≤ n`) admits
perfect pair state transfer if and only if `n ∈ {3, 5, 7}`. -/
theorem hasPerfectPairStateTransfer_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ a b c d : Fin n, HasPerfectPairStateTransfer (SimpleGraph.pathGraph n) a b c d) ↔
      n ∈ ({3, 5, 7} : Finset ℕ) := by
  constructor
  · rintro ⟨a, b, c, d, hppst⟩
    obtain ⟨τ, hτ⟩ := (hasPerfectPairStateTransfer_def (SimpleGraph.pathGraph n) a b c d).mp hppst
    rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def] at hτ
    have hab : a ≠ b := hτ.1.1
    by_cases hn2 : n = 2
    · subst hn2
      have hlin := hτ.1
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [Set.pair_comm]
    have hn1 : 1 < n := by omega
    have hdeg_mem :
        SimpleGraph.pathEigenvalue n ⟨1, hn1⟩ ∈
          pairEigenvalueSupport (SimpleGraph.pathGraph n) a b →
        n + 1 ∈ ({3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
      intro hmem
      have hdeg := hppst.isPairPeriodic.natDegree_minpoly_le_two hmem
      have hval :
          SimpleGraph.pathEigenvalue n ⟨1, hn1⟩ =
            2 * Real.cos (2 * Real.pi / ((n + 1 : ℕ) : ℝ)) := by
        rw [SimpleGraph.pathEigenvalue_apply]
        simp only [Nat.cast_one, Nat.cast_add]
        congr 2; ring
      rw [hval] at hdeg
      exact (Real.natDegree_minpoly_two_mul_cos_two_pi_div_le_two_iff (by omega)).mp hdeg
    rcases Nat.even_or_odd n with hev | hodd
    · have hset := hdeg_mem (mem_pairEigenvalueSupport_pathEigenvalue_one_of_even hn1 hev hab)
      have hn4 : n = 4 := by
        rcases (by simpa using hset : n + 1 = 3 ∨ n + 1 = 4 ∨ n + 1 = 5 ∨ n + 1 = 6 ∨
          n + 1 = 8 ∨ n + 1 = 10 ∨ n + 1 = 12) with h | h | h | h | h | h | h <;>
          [omega; (obtain ⟨k, rfl⟩ := hev; omega); omega; (obtain ⟨k, rfl⟩ := hev; omega);
            (obtain ⟨k, rfl⟩ := hev; omega); (obtain ⟨k, rfl⟩ := hev; omega);
            (obtain ⟨k, rfl⟩ := hev; omega)]
      subst hn4
      exact absurd hppst (not_hasPerfectPairStateTransfer_pathGraph_four a b c d)
    · have hn_mem : n ∈ ({3, 5, 7, 9, 11} : Finset ℕ) := by
        by_cases hsum1 : (a.1 + 1) + (b.1 + 1) = (n + 1) / 2
        · have hn8 : n ≤ 8 := by
            by_contra hgt
            have h5 :=
              five_le_card_pairEigenvalueSupport_pathGraph_of_odd hodd (by omega) hab hsum1
            have h4 := card_pairEigenvalueSupport_pathGraph_le_four hppst
            omega
          obtain ⟨k, rfl⟩ := hodd
          have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk with rfl | rfl | rfl <;> simp
        · by_cases hsum2 : (a.1 + 1) + (b.1 + 1) = 3 * (n + 1) / 2
          · have hn8 : n ≤ 8 := by
              by_contra hgt
              have hppst_rev := hppst.map_aut (TauCeti.pathGraphRevIso n)
              have hsum_rev :
                  ((TauCeti.pathGraphRevIso n a).1 + 1) +
                    ((TauCeti.pathGraphRevIso n b).1 + 1) = (n + 1) / 2 := by
                rw [TauCeti.pathGraphRevIso_apply, TauCeti.pathGraphRevIso_apply,
                  Fin.val_rev, Fin.val_rev]
                obtain ⟨k, rfl⟩ := hodd; omega
              have h5 := five_le_card_pairEigenvalueSupport_pathGraph_of_odd hodd (by omega)
                ((TauCeti.pathGraphRevIso n).injective.ne hab) hsum_rev
              have h4 := card_pairEigenvalueSupport_pathGraph_le_four hppst_rev
              omega
            obtain ⟨k, rfl⟩ := hodd
            have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases hk with rfl | rfl | rfl <;> simp
          · have hset := hdeg_mem
              (mem_pairEigenvalueSupport_pathEigenvalue_one_of_odd hn1 hodd hab hsum1 hsum2)
            obtain ⟨k, rfl⟩ := hodd
            rcases (by simpa using hset : 2 * k + 1 + 1 = 3 ∨ 2 * k + 1 + 1 = 4 ∨
              2 * k + 1 + 1 = 5 ∨ 2 * k + 1 + 1 = 6 ∨ 2 * k + 1 + 1 = 8 ∨
              2 * k + 1 + 1 = 10 ∨ 2 * k + 1 + 1 = 12) with
              h | h | h | h | h | h | h <;> try omega
            · have : k = 1 := by omega
              subst this; simp
            · have : k = 2 := by omega
              subst this; simp
            · have : k = 3 := by omega
              subst this; simp
            · have : k = 4 := by omega
              subst this; simp
            · have : k = 5 := by omega
              subst this; simp
      rcases (by simpa using hn_mem : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11) with
        rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd hppst (not_hasPerfectPairStateTransfer_pathGraph_nine a b c d)
      · exact absurd hppst (not_hasPerfectPairStateTransfer_pathGraph_eleven a b c d)
  · intro hmem
    rcases (by simpa using hmem : n = 3 ∨ n = 5 ∨ n = 7) with rfl | rfl | rfl
    · refine ⟨0, 1, 1, 2, ?_⟩
      rw [hasPerfectPairStateTransfer_def]
      exact ⟨_, hasPerfectPairStateTransferAt_pathGraph_three⟩
    · refine ⟨0, 4, 1, 3, ?_⟩
      rw [hasPerfectPairStateTransfer_def]
      exact ⟨_, hasPerfectPairStateTransferAt_pathGraph_five⟩
    · refine ⟨0, 6, 2, 4, ?_⟩
      rw [hasPerfectPairStateTransfer_def]
      exact ⟨_, hasPerfectPairStateTransferAt_pathGraph_seven⟩

end PathPPST

/-! ### 3. Adding Edges to `P_6` and `≤ 4` Edges on `P_n` -/

section AddingEdges

private lemma hasPerfectPairStateTransferAt_fin6_of_branches {G : SimpleGraph (Fin 6)}
    [DecidableRel G.Adj] (a b c d : Fin 6)
    (h : (∀ x y : Fin 2, ![a, c] x = ![a, c] y → x = y) ∧
      (∀ x y : Fin 2, ![b, d] x = ![b, d] y → x = y) ∧
      (∀ x y : Fin 2, ![a, c] x ≠ ![b, d] y) ∧
      (∀ x y : Fin 2, G.Adj (![a, c] x) (![a, c] y) ↔ (SimpleGraph.pathGraph 2).Adj x y) ∧
      (∀ x y : Fin 2, G.Adj (![b, d] x) (![b, d] y) ↔ (SimpleGraph.pathGraph 2).Adj x y) ∧
      (∀ x y : Fin 2, ¬ G.Adj (![a, c] x) (![b, d] y)) ∧
      (∀ (x : Fin 2) (y : Fin 6),
        (∀ z : Fin 2, y ≠ ![a, c] z) → (∀ z : Fin 2, y ≠ ![b, d] z) →
          (G.Adj (![a, c] x) y ↔ G.Adj (![b, d] x) y))) :
    HasPerfectPairStateTransferAt G a b c d (Real.pi / 2) := by
  have hbr : IsIsomorphicBranches (SimpleGraph.pathGraph 2) G ![a, c] ![b, d] := by
    rw [isIsomorphicBranches_def]
    exact ⟨fun _ _ ↦ h.1 _ _, fun _ _ ↦ h.2.1 _ _, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  simpa using
    hbr.hasPerfectPairStateTransferAt SimpleGraph.hasPerfectStateTransferAt_pathGraph_two

/-- First `P_6` supergraph from Figure `\ref{fig2}` obtained by adding edge `{0, 5}`. -/
def pathSixPlusOneEdge : SimpleGraph (Fin 6) where
  Adj u v := (SimpleGraph.pathGraph 6).Adj u v ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    all_goals simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [exact h.ne rfl; cases h; cases h]⟩

theorem pathSixPlusOneEdge_def :
    pathSixPlusOneEdge.Adj = fun u v ↦
      (SimpleGraph.pathGraph 6).Adj u v ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) := by rfl

@[simp, grind =]
theorem pathSixPlusOneEdge_adj (u v : Fin 6) :
    pathSixPlusOneEdge.Adj u v ↔
      (SimpleGraph.pathGraph 6).Adj u v ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) := by rfl

instance instDecidableRelPathSixPlusOneEdgeAdj : DecidableRel pathSixPlusOneEdge.Adj :=
  fun u v ↦ decidable_of_iff' _ (pathSixPlusOneEdge_adj u v)

/-- PPST in `pathSixPlusOneEdge` between `(1, 5)` and `(2, 4)` at `π / 2`. -/
theorem hasPerfectPairStateTransferAt_pathSixPlusOneEdge :
    HasPerfectPairStateTransferAt pathSixPlusOneEdge 1 5 2 4 (Real.pi / 2) :=
  hasPerfectPairStateTransferAt_fin6_of_branches 1 5 2 4 (by decide)

/-- Second `P_6` supergraph from Figure `\ref{fig2}` obtained by adding edges `{2, 4}` and
`{1, 3}`. -/
def pathSixPlusTwoEdges : SimpleGraph (Fin 6) where
  Adj u v := (SimpleGraph.pathGraph 6).Adj u v ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    all_goals simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h.ne rfl
    all_goals cases h⟩

theorem pathSixPlusTwoEdges_def :
    pathSixPlusTwoEdges.Adj = fun u v ↦
      (SimpleGraph.pathGraph 6).Adj u v ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by rfl

@[simp, grind =]
theorem pathSixPlusTwoEdges_adj (u v : Fin 6) :
    pathSixPlusTwoEdges.Adj u v ↔
      (SimpleGraph.pathGraph 6).Adj u v ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by rfl

instance instDecidableRelPathSixPlusTwoEdgesAdj : DecidableRel pathSixPlusTwoEdges.Adj :=
  fun u v ↦ decidable_of_iff' _ (pathSixPlusTwoEdges_adj u v)

/-- PPST in `pathSixPlusTwoEdges` between `(0, 5)` and `(1, 4)` at `π / 2`. -/
theorem hasPerfectPairStateTransferAt_pathSixPlusTwoEdges :
    HasPerfectPairStateTransferAt pathSixPlusTwoEdges 0 5 1 4 (Real.pi / 2) :=
  hasPerfectPairStateTransferAt_fin6_of_branches 0 5 1 4 (by decide)

/-- Third `P_6` supergraph from Figure `\ref{fig2}` obtained by adding edges `{0, 4}`, `{1, 3}`,
and `{3, 5}`. -/
def pathSixPlusThreeEdges : SimpleGraph (Fin 6) where
  Adj u v := (SimpleGraph.pathGraph 6).Adj u v ∨
    (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    all_goals simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h.ne rfl
    all_goals cases h⟩

theorem pathSixPlusThreeEdges_def :
    pathSixPlusThreeEdges.Adj = fun u v ↦
      (SimpleGraph.pathGraph 6).Adj u v ∨
        (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := by rfl

@[simp, grind =]
theorem pathSixPlusThreeEdges_adj (u v : Fin 6) :
    pathSixPlusThreeEdges.Adj u v ↔
      (SimpleGraph.pathGraph 6).Adj u v ∨
        (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := by rfl

instance instDecidableRelPathSixPlusThreeEdgesAdj : DecidableRel pathSixPlusThreeEdges.Adj :=
  fun u v ↦ decidable_of_iff' _ (pathSixPlusThreeEdges_adj u v)

/-- PPST in `pathSixPlusThreeEdges` between `(1, 4)` and `(2, 5)` at `π / 2`. -/
theorem hasPerfectPairStateTransferAt_pathSixPlusThreeEdges :
    HasPerfectPairStateTransferAt pathSixPlusThreeEdges 1 4 2 5 (Real.pi / 2) :=
  hasPerfectPairStateTransferAt_fin6_of_branches 1 4 2 5 (by decide)

private lemma neighborFinset_card_le_two_pathGraph (n : ℕ) (w : Fin n) :
    ((SimpleGraph.pathGraph n).neighborFinset w).card ≤ 2 := by
  let S : Finset (Fin n) :=
    (if hw0 : 0 < w.1 then {⟨w.1 - 1, by omega⟩} else ∅) ∪
      (if hw1 : w.1 + 1 < n then {⟨w.1 + 1, hw1⟩} else ∅)
  have hsub : (SimpleGraph.pathGraph n).neighborFinset w ⊆ S := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hv
    rw [Finset.mem_union]
    rcases hv with h1 | h2
    · right
      have hw1 : w.1 + 1 < n := by omega
      simp only [hw1, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    · left
      have hw0 : 0 < w.1 := by omega
      simp only [hw0, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
  have hS_le : S.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 :
        (if hw0 : 0 < w.1 then ({⟨w.1 - 1, by omega⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 :
        (if hw1 : w.1 + 1 < n then ({⟨w.1 + 1, hw1⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega
  exact (Finset.card_le_card hsub).trans hS_le

/-- **Achieving PPST in `P_n` (`n ≥ 6`) by adding at most `4` edges**: given two vertex-disjoint
induced copies of `P_2` or `P_3` in `P_n`, equalizing their external neighborhoods produces a
supergraph `G ≥ P_n` with `≤ 4` added edges exhibiting PPST at `π / 2`. -/
theorem exists_supergraph_pathGraph_hasPerfectPairStateTransfer_le_four_edges {n : ℕ}
    (_hn : 6 ≤ n)
    (hsub : Nonempty ((SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2) ↪g
        SimpleGraph.pathGraph n) ∨
      Nonempty ((SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3) ↪g
        SimpleGraph.pathGraph n)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      SimpleGraph.pathGraph n ≤ G ∧
      (G.edgeFinset \ (SimpleGraph.pathGraph n).edgeFinset).card ≤ 4 ∧
      ∃ a b c d : Fin n, HasPerfectPairStateTransferAt G a b c d (Real.pi / 2) := by
  classical
  have he2 :
      Nonempty ((SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2) ↪g
        SimpleGraph.pathGraph n) := by
    rcases hsub with h | h3
    · exact h
    · obtain ⟨e3⟩ := h3
      let f : SimpleGraph.pathGraph 2 ↪g SimpleGraph.pathGraph 3 :=
        { toFun := fun i ↦ ⟨i.1, by omega⟩
          inj' := fun {x y} h ↦ Fin.ext (Fin.mk.inj h)
          map_rel_iff' := fun {x y} ↦ by
            change (SimpleGraph.pathGraph 3).Adj ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ ↔
              (SimpleGraph.pathGraph 2).Adj x y
            simp [SimpleGraph.pathGraph_adj] }
      let e2 : (SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph 2) ↪g
          (SimpleGraph.pathGraph 3 ⊕g SimpleGraph.pathGraph 3) :=
        ⟨⟨Sum.map f f, f.injective.sumMap f.injective⟩, fun {x y} ↦ by
          cases x <;> cases y <;> simp [f.map_rel_iff]⟩
      exact ⟨e3.comp e2⟩
  obtain ⟨e⟩ := he2
  let ι₁ : Fin 2 → Fin n := fun x ↦ e (Sum.inl x)
  let ι₂ : Fin 2 → Fin n := fun x ↦ e (Sum.inr x)
  have hι₁ : Function.Injective ι₁ := e.injective.comp Sum.inl_injective
  have hι₂ : Function.Injective ι₂ := e.injective.comp Sum.inr_injective
  have hdisj : ∀ x y : Fin 2, ι₁ x ≠ ι₂ y := fun x y h ↦ by
    have := e.injective h; cases this
  let Outside : Fin n → Prop := fun v ↦ (∀ z : Fin 2, v ≠ ι₁ z) ∧ (∀ z : Fin 2, v ≠ ι₂ z)
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦
        (SimpleGraph.pathGraph n).Adj u v ∨
          (∃ x : Fin 2, Outside v ∧
            ((u = ι₁ x ∧ (SimpleGraph.pathGraph n).Adj (ι₂ x) v) ∨
              (u = ι₂ x ∧ (SimpleGraph.pathGraph n).Adj (ι₁ x) v))) ∨
          (∃ x : Fin 2, Outside u ∧
            ((v = ι₁ x ∧ (SimpleGraph.pathGraph n).Adj (ι₂ x) u) ∨
              (v = ι₂ x ∧ (SimpleGraph.pathGraph n).Adj (ι₁ x) u)))
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | h | h
        exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with h | ⟨x, hu, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩ | ⟨x, hu, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩
        exacts [h.ne rfl, hu.1 x rfl, hu.2 x rfl, hu.1 x rfl, hu.2 x rfl]⟩ }
  have hle : SimpleGraph.pathGraph n ≤ G := fun _ _ h ↦ Or.inl h
  have hbr : IsIsomorphicBranches (SimpleGraph.pathGraph 2) G ι₁ ι₂ := by
    rw [isIsomorphicBranches_def]
    refine ⟨hι₁, hι₂, hdisj, ?_, ?_, ?_, ?_⟩
    · intro x y
      have hind : (SimpleGraph.pathGraph n).Adj (ι₁ x) (ι₁ y) ↔
          (SimpleGraph.pathGraph 2).Adj x y := by
        simp [ι₁]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (hind.mpr h)⟩
      rcases h with h | ⟨z, hy, _⟩ | ⟨z, hx, _⟩
      · exact hind.mp h
      · exact absurd rfl (hy.1 y)
      · exact absurd rfl (hx.1 x)
    · intro x y
      have hind : (SimpleGraph.pathGraph n).Adj (ι₂ x) (ι₂ y) ↔
          (SimpleGraph.pathGraph 2).Adj x y := by
        simp [ι₂]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (hind.mpr h)⟩
      rcases h with h | ⟨z, hy, _⟩ | ⟨z, hx, _⟩
      · exact hind.mp h
      · exact absurd rfl (hy.2 y)
      · exact absurd rfl (hx.2 x)
    · intro x y h
      have hno : ¬ (SimpleGraph.pathGraph n).Adj (ι₁ x) (ι₂ y) := by
        simp [ι₁, ι₂]
      rcases h with h | ⟨z, hy, _⟩ | ⟨z, hx, _⟩
      exacts [hno h, hy.2 y rfl, hx.1 x rfl]
    · intro x y hy₁ hy₂
      have hy_out : Outside y := ⟨hy₁, hy₂⟩
      have hG1 : G.Adj (ι₁ x) y ↔
          (SimpleGraph.pathGraph n).Adj (ι₁ x) y ∨ (SimpleGraph.pathGraph n).Adj (ι₂ x) y := by
        refine ⟨?_, fun h ↦ h.elim Or.inl fun h2 ↦ Or.inr (Or.inl ⟨x, hy_out, Or.inl ⟨rfl, h2⟩⟩)⟩
        rintro (h | ⟨z, _, ⟨heq, hadj⟩ | ⟨heq, hadj⟩⟩ | ⟨z, hnot, _⟩)
        · exact Or.inl h
        · rw [hι₁ heq]; exact Or.inr hadj
        · exact absurd heq (hdisj x z)
        · exact absurd rfl (hnot.1 x)
      have hG2 : G.Adj (ι₂ x) y ↔
          (SimpleGraph.pathGraph n).Adj (ι₂ x) y ∨ (SimpleGraph.pathGraph n).Adj (ι₁ x) y := by
        refine ⟨?_, fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr (Or.inl ⟨x, hy_out, Or.inr ⟨rfl, h1⟩⟩)⟩
        rintro (h | ⟨z, _, ⟨heq, hadj⟩ | ⟨heq, hadj⟩⟩ | ⟨z, hnot, _⟩)
        · exact Or.inl h
        · exact absurd heq.symm (hdisj z x)
        · rw [hι₂ heq]; exact Or.inr hadj
        · exact absurd rfl (hnot.2 x)
      rw [hG1, hG2, or_comm]
  let sideSet : Bool × Fin 2 → Finset (Sym2 (Fin n)) := fun (side, x) ↦
    let u := if side then ι₁ x else ι₂ x
    let u' := if side then ι₂ x else ι₁ x
    (((SimpleGraph.pathGraph n).neighborFinset u').filter Outside).image (fun v ↦ s(u, v))
  let addedEdges : Finset (Sym2 (Fin n)) := (Finset.univ : Finset (Bool × Fin 2)).biUnion sideSet
  have hsub_edges : G.edgeFinset \ (SimpleGraph.pathGraph n).edgeFinset ⊆ addedEdges := by
    intro s hs
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at hs
    rcases s with ⟨u, v⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet] at hs
    rw [Finset.mem_biUnion]
    rcases hs.1 with h | ⟨x, hv, ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩⟩ |
        ⟨x, hu, ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩⟩
    · exact absurd h hs.2
    · refine ⟨(true, x), Finset.mem_univ _, Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hv⟩
    · refine ⟨(false, x), Finset.mem_univ _, Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hv⟩
    · refine ⟨(true, x), Finset.mem_univ _, Finset.mem_image.mpr ⟨u, ?_, Sym2.eq_swap⟩⟩
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hu⟩
    · refine ⟨(false, x), Finset.mem_univ _, Finset.mem_image.mpr ⟨u, ?_, Sym2.eq_swap⟩⟩
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hu⟩
  have hside_le1 : ∀ p : Bool × Fin 2, (sideSet p).card ≤ 1 := by
    rintro ⟨side, x⟩
    refine Finset.card_image_le.trans ?_
    let u' : Fin n := if side then ι₂ x else ι₁ x
    let partner : Fin n := if side then ι₂ (1 - x) else ι₁ (1 - x)
    have hadj_part : (SimpleGraph.pathGraph n).Adj u' partner := by
      have hx2 : (SimpleGraph.pathGraph 2).Adj x (1 - x) := by fin_cases x <;> decide
      cases side
      · simpa [u', partner, ι₁] using
          (e.map_rel_iff (a := Sum.inl x) (b := Sum.inl (1 - x))).mpr hx2
      · simpa [u', partner, ι₂] using
          (e.map_rel_iff (a := Sum.inr x) (b := Sum.inr (1 - x))).mpr hx2
    have hnot_out : ¬ Outside partner := fun hout ↦ by
      cases side
      · exact hout.1 (1 - x) rfl
      · exact hout.2 (1 - x) rfl
    have hfilt_sub :
        ((SimpleGraph.pathGraph n).neighborFinset u').filter Outside ⊆
          ((SimpleGraph.pathGraph n).neighborFinset u').erase partner := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_erase]
      exact ⟨fun heq ↦ hnot_out (heq ▸ hv.2), hv.1⟩
    have hcard_er :=
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_part)
    have hdeg2 := neighborFinset_card_le_two_pathGraph n u'
    exact (Finset.card_le_card hfilt_sub).trans (by omega)
  have hcard_le4 : (G.edgeFinset \ (SimpleGraph.pathGraph n).edgeFinset).card ≤ 4 := by
    refine (Finset.card_le_card hsub_edges).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ p : Bool × Fin 2, (sideSet p).card
        ≤ ∑ _ : Bool × Fin 2, 1 := Finset.sum_le_sum fun p _ ↦ hside_le1 p
      _ = 4 := by decide
  refine ⟨G, _, hle, hcard_le4, ι₁ 0, ι₂ 0, ι₁ 1, ι₂ 1,
    hbr.hasPerfectPairStateTransferAt SimpleGraph.hasPerfectStateTransferAt_pathGraph_two⟩

end AddingEdges

/-! ### 4. van Bommel PGST and Pair-PGST on `P_n` -/

section PathPGST

/-- **Theorem `bom` (van Bommel's PGST characterization on paths)**: pretty good state transfer
occurs between `a` and `b` in `P_n` iff `a ≠ b`, `(a + 1) + (b + 1) = n + 1`, and either
`n + 1 = 2^k` (`k ≥ 1`) or `n + 1 = 2^k * p` (`p` an odd prime) with `2^(k - 1) ∣ (a + 1)`. -/
theorem hasPrettyGoodStateTransfer_pathGraph_iff_paper {n : ℕ} (a b : Fin n) :
    (SimpleGraph.pathGraph n).HasPrettyGoodStateTransfer a b ↔
      a ≠ b ∧ (a.1 + 1) + (b.1 + 1) = n + 1 ∧
        ((∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k) ∨
          (∃ k p : ℕ, p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 1) ∣ (a.1 + 1))) :=
  SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_iff a b

private lemma pathGraph_dyadic_branches_pgst {n a : ℕ} (ha_pos : 0 < a) (h2a : 2 * a < n + 1)
    (h4a : 4 * a ≠ n + 1)
    (hcond : (∃ k : ℕ, 2 < k ∧ n + 1 = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    let m := (n - 1) / 2
    ∃ (hn : n = 2 * m + 1) (u v : Fin m),
      (⟨a - 1, by omega⟩ : Fin n) = ⟨u.1, by omega⟩ ∧
      (⟨n - a, by omega⟩ : Fin n) = ⟨n - 1 - u.1, by omega⟩ ∧
      (⟨(n + 1) / 2 - a - 1, by omega⟩ : Fin n) = ⟨v.1, by omega⟩ ∧
      (⟨(n + 1) / 2 + a - 1, by omega⟩ : Fin n) = ⟨n - 1 - v.1, by omega⟩ ∧
      (SimpleGraph.pathGraph m).HasPrettyGoodStateTransfer u v := by
  have hev : Even (n + 1) := by
    rcases hcond with ⟨k, hk, h2k⟩ | ⟨k, p, hk, _, _, hkp, _⟩
    · refine h2k ▸ ⟨2 ^ (k - 1), ?_⟩
      cases k with | zero => omega | succ k' => simp [pow_succ']; ring
    · refine hkp ▸ ⟨2 ^ (k - 1) * p, ?_⟩
      cases k with | zero => omega | succ k' => simp [pow_succ']; ring
  obtain ⟨q, hq⟩ := hev
  let m := (n - 1) / 2
  have hn_eq : n = 2 * m + 1 := by dsimp [m]; omega
  have ha_le : a ≤ m := by omega
  let u : Fin m := ⟨a - 1, by omega⟩
  let v : Fin m := ⟨m - a, by omega⟩
  refine ⟨hn_eq, u, v, rfl, Fin.ext (by dsimp [u]; omega),
    Fin.ext (by dsimp [v]; omega), Fin.ext (by dsimp [v]; omega), ?_⟩
  rw [SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_iff]
  refine ⟨Fin.ne_of_val_ne (by dsimp [u, v]; omega), by dsimp [u, v]; omega, ?_⟩
  rcases hcond with ⟨k, hk, h2k⟩ | ⟨k, p, hk, hp, hp_odd, hkp, hdvd⟩
  · left
    refine ⟨k - 1, by omega, ?_⟩
    have hm1 : 2 * (m + 1) = 2 ^ k := by omega
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      cases k with | zero => omega | succ k' => simp [pow_succ']
    omega
  · right
    refine ⟨k - 1, p, hp, hp_odd, ?_, ?_⟩
    · have hm1 : 2 * (m + 1) = 2 ^ k * p := by omega
      have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
        cases k with | zero => omega | succ k' => simp [pow_succ']
      rw [← hpow, mul_assoc] at hm1
      omega
    · simpa only [u, Fin.val_mk, Nat.sub_add_cancel ha_pos,
        show k - 1 - 1 = k - 2 by omega] using hdvd

/-- **Theorem `4c1` (pair-PGST on paths)**: `P_n` exhibits pair-PGST between
`(a, n + 1 - a)` and `((n + 1)/2 - a, (n + 1)/2 + a)` (in 0-indexed `Fin n`) whenever
`0 < a < (n + 1)/2`, `4 * a ≠ n + 1`, and either `n + 1 = 2^k` (`k > 2`) or `n + 1 = 2^k * p`
(`k ≥ 1`, `p` odd prime, `2^(k - 2) ∣ a`). -/
theorem hasPrettyGoodPairStateTransfer_pathGraph_of_dyadic {n a : ℕ} (ha_pos : 0 < a)
    (h2a : 2 * a < n + 1) (h4a : 4 * a ≠ n + 1)
    (hcond : (∃ k : ℕ, 2 < k ∧ n + 1 = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    HasPrettyGoodPairStateTransfer (SimpleGraph.pathGraph n)
      ⟨a - 1, by omega⟩ ⟨n - a, by omega⟩
      ⟨(n + 1) / 2 - a - 1, by omega⟩ ⟨(n + 1) / 2 + a - 1, by omega⟩ := by
  obtain ⟨hn_eq, u, v, h1, h2, h3, h4, hpgst⟩ :=
    pathGraph_dyadic_branches_pgst ha_pos h2a h4a hcond
  rw [h1, h2, h3, h4]
  exact (isIsomorphicBranches_pathGraph_of_odd hn_eq).hasPrettyGoodPairStateTransfer hpgst

end PathPGST

/-! ### 5. Cartesian Product, Join, and Corona Families with `P_n` -/

section ProductFamilies

/-- Lifting non-adjacent twin vertices `ι₁ (), ι₂ ()` in `K` to isomorphic `H`-branches in the
Cartesian product `K □ H`. -/
theorem IsIsomorphicBranches.boxProd_right {U V : Type*} {K : SimpleGraph U} {H : SimpleGraph V}
    {ι₁ ι₂ : Unit → U} (h : IsIsomorphicBranches (⊥ : SimpleGraph Unit) K ι₁ ι₂) :
    IsIsomorphicBranches H (K □ H) (fun w ↦ (ι₁ (), w)) (fun w ↦ (ι₂ (), w)) := by
  rw [isIsomorphicBranches_def] at h ⊢
  refine ⟨fun _ _ hw ↦ (Prod.mk.inj hw).2, fun _ _ hw ↦ (Prod.mk.inj hw).2,
    fun _ _ hw ↦ h.2.2.1 () () (Prod.mk.inj hw).1,
    fun _ _ ↦ SimpleGraph.boxProd_adj_right, fun _ _ ↦ SimpleGraph.boxProd_adj_right,
    fun _ _ hadj ↦ ?_, ?_⟩
  · rw [SimpleGraph.boxProd_adj] at hadj
    rcases hadj with ⟨hK, _⟩ | ⟨_, heq⟩
    · exact h.2.2.2.2.2.1 () () hK
    · exact h.2.2.1 () () heq
  · rintro x ⟨u, z⟩ hy₁ hy₂
    have hu₁ : u ≠ ι₁ () := fun heq ↦ hy₁ z (by ext <;> simp [heq])
    have hu₂ : u ≠ ι₂ () := fun heq ↦ hy₂ z (by ext <;> simp [heq])
    rw [SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj]
    have hK : K.Adj (ι₁ ()) u ↔ K.Adj (ι₂ ()) u :=
      h.2.2.2.2.2.2 () u (fun _ ↦ hu₁) (fun _ ↦ hu₂)
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨_, heq⟩)
      · exact Or.inl ⟨hK.mp h1, rfl⟩
      · exact absurd heq.symm hu₁
    · rintro (⟨h2, rfl⟩ | ⟨_, heq⟩)
      · exact Or.inl ⟨hK.mpr h2, rfl⟩
      · exact absurd heq.symm hu₂

/-- Lifting isomorphic `X₁`-branches of `H` to isomorphic `X₁`-branches of the join `G.join H`. -/
theorem IsIsomorphicBranches.join_right {V₁ V W : Type*} {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} {H : SimpleGraph W} {ι₁ ι₂ : V₁ → W}
    (h : IsIsomorphicBranches X₁ H ι₁ ι₂) :
    IsIsomorphicBranches X₁ (G.join H) (Sum.inr ∘ ι₁) (Sum.inr ∘ ι₂) := by
  rw [isIsomorphicBranches_def] at h ⊢
  refine ⟨Sum.inr_injective.comp h.1, Sum.inr_injective.comp h.2.1,
    fun x y heq ↦ h.2.2.1 x y (Sum.inr.inj heq),
    fun x y ↦ by simpa using h.2.2.2.1 x y, fun x y ↦ by simpa using h.2.2.2.2.1 x y,
    fun x y hadj ↦ h.2.2.2.2.2.1 x y (SimpleGraph.join_adj_inr.mp hadj), ?_⟩
  rintro x (v | w) hy₁ hy₂
  · simp
  · simp only [Function.comp_apply, SimpleGraph.join_adj_inr]
    exact h.2.2.2.2.2.2 x w (fun z heq ↦ hy₁ z (congrArg Sum.inr heq))
      (fun z heq ↦ hy₂ z (congrArg Sum.inr heq))

/-- Lifting isomorphic `X₁`-branches of `H` to isomorphic `X₁`-branches inside the `v₀`-fiber of
the corona product `G.corona H`. -/
theorem IsIsomorphicBranches.corona_right {V₁ V W : Type*} {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} {H : SimpleGraph W} {ι₁ ι₂ : V₁ → W}
    (h : IsIsomorphicBranches X₁ H ι₁ ι₂) (v₀ : V) :
    IsIsomorphicBranches X₁ (G.corona H)
      (fun x ↦ Sum.inr (v₀, ι₁ x)) (fun x ↦ Sum.inr (v₀, ι₂ x)) := by
  rw [isIsomorphicBranches_def] at h ⊢
  refine ⟨fun _ _ heq ↦ h.1 (Prod.mk.inj (Sum.inr.inj heq)).2,
    fun _ _ heq ↦ h.2.1 (Prod.mk.inj (Sum.inr.inj heq)).2,
    fun x y heq ↦ h.2.2.1 x y (Prod.mk.inj (Sum.inr.inj heq)).2,
    fun x y ↦ by simpa [SimpleGraph.corona_adj_inr_inr] using h.2.2.2.1 x y,
    fun x y ↦ by simpa [SimpleGraph.corona_adj_inr_inr] using h.2.2.2.2.1 x y,
    fun x y hadj ↦ h.2.2.2.2.2.1 x y (SimpleGraph.corona_adj_inr_inr.mp hadj).2, ?_⟩
  rintro x (v | ⟨v, w⟩) hy₁ hy₂
  · simp [SimpleGraph.corona_adj_inr_inl]
  · simp only [SimpleGraph.corona_adj_inr_inr]
    by_cases hv : v₀ = v
    · subst hv
      refine and_congr_right fun _ ↦ h.2.2.2.2.2.2 x w ?_ ?_
      · intro z heq; exact hy₁ z (congrArg (fun t ↦ Sum.inr (v₀, t)) heq)
      · intro z heq; exact hy₂ z (congrArg (fun t ↦ Sum.inr (v₀, t)) heq)
    · simp [hv]

private lemma isIsomorphicBranches_bot_pathGraph_three :
    IsIsomorphicBranches (⊥ : SimpleGraph Unit) (SimpleGraph.pathGraph 3)
      (fun _ ↦ 0) (fun _ ↦ 2) := by
  rw [isIsomorphicBranches_def]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ by decide,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by decide, fun _ y hy₁ hy₂ ↦ ?_⟩
  have hy1 : y = 1 := by
    have h0 := hy₁ (); have h2 := hy₂ ()
    fin_cases y <;> simp_all
  subst hy1; decide

private lemma isIsomorphicBranches_bot_cycleGraph_four :
    IsIsomorphicBranches (⊥ : SimpleGraph Unit) (SimpleGraph.cycleGraph 4)
      (fun _ ↦ 0) (fun _ ↦ 2) := by
  rw [isIsomorphicBranches_def]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ by decide,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by decide, fun _ y hy₁ hy₂ ↦ ?_⟩
  have hy13 : y = 1 ∨ y = 3 := by
    have h0 := hy₁ (); have h2 := hy₂ ()
    fin_cases y <;> simp_all
  rcases hy13 with rfl | rfl <;> decide

/-- **Pair-PGST in `P_3 □ P_n`**: under van Bommel's PGST condition on `P_n`, `P_3 □ P_n`
exhibits pair-PGST between `((0, a), (2, a))` and `((0, b), (2, b))`. -/
theorem hasPrettyGoodPairStateTransfer_pathGraph_three_boxProd_pathGraph {n : ℕ}
    [DecidableRel (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n).Adj] {a b : Fin n}
    (hab : a ≠ b) (hsum : (a.1 + 1) + (b.1 + 1) = n + 1)
    (hcond : (∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k) ∨
      (∃ k p : ℕ, p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 1) ∣ (a.1 + 1))) :
    HasPrettyGoodPairStateTransfer (SimpleGraph.pathGraph 3 □ SimpleGraph.pathGraph n)
      (0, a) (2, a) (0, b) (2, b) :=
  isIsomorphicBranches_bot_pathGraph_three.boxProd_right.hasPrettyGoodPairStateTransfer
    ((hasPrettyGoodStateTransfer_pathGraph_iff_paper a b).mpr ⟨hab, hsum, hcond⟩)

/-- **Pair-PGST in `C_4 □ P_n`**: under van Bommel's PGST condition on `P_n`, `C_4 □ P_n`
exhibits pair-PGST between `((0, a), (2, a))` and `((0, b), (2, b))`. -/
theorem hasPrettyGoodPairStateTransfer_cycleGraph_four_boxProd_pathGraph {n : ℕ}
    [DecidableRel (SimpleGraph.cycleGraph 4 □ SimpleGraph.pathGraph n).Adj] {a b : Fin n}
    (hab : a ≠ b) (hsum : (a.1 + 1) + (b.1 + 1) = n + 1)
    (hcond : (∃ k : ℕ, 1 ≤ k ∧ n + 1 = 2 ^ k) ∨
      (∃ k p : ℕ, p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 1) ∣ (a.1 + 1))) :
    HasPrettyGoodPairStateTransfer (SimpleGraph.cycleGraph 4 □ SimpleGraph.pathGraph n)
      (0, a) (2, a) (0, b) (2, b) :=
  isIsomorphicBranches_bot_cycleGraph_four.boxProd_right.hasPrettyGoodPairStateTransfer
    ((hasPrettyGoodStateTransfer_pathGraph_iff_paper a b).mpr ⟨hab, hsum, hcond⟩)

/-- **Pair-PGST in joins `G.join (pathGraph n)`**: for any finite graph `G`, the pair-PGST
conditions of Theorem `4c1` lift to `G.join (pathGraph n)`. -/
theorem hasPrettyGoodPairStateTransfer_join_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n a : ℕ} (ha_pos : 0 < a) (h2a : 2 * a < n + 1)
    (h4a : 4 * a ≠ n + 1)
    (hcond : (∃ k : ℕ, 2 < k ∧ n + 1 = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    HasPrettyGoodPairStateTransfer (G.join (SimpleGraph.pathGraph n))
      (Sum.inr ⟨a - 1, by omega⟩) (Sum.inr ⟨n - a, by omega⟩)
      (Sum.inr ⟨(n + 1) / 2 - a - 1, by omega⟩)
      (Sum.inr ⟨(n + 1) / 2 + a - 1, by omega⟩) := by
  obtain ⟨hn_eq, u, v, h1, h2, h3, h4, hpgst⟩ :=
    pathGraph_dyadic_branches_pgst ha_pos h2a h4a hcond
  rw [h1, h2, h3, h4]
  exact ((isIsomorphicBranches_pathGraph_of_odd hn_eq).join_right
    (G := G)).hasPrettyGoodPairStateTransfer hpgst

/-- **Pair-PGST in coronas `G.corona (pathGraph n)`**: for any finite graph `G` and vertex
`v₀ : V`, the pair-PGST conditions of Theorem `4c1` lift into the `v₀`-fiber of
`G.corona (pathGraph n)`. -/
theorem hasPrettyGoodPairStateTransfer_corona_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) {n a : ℕ} (ha_pos : 0 < a)
    (h2a : 2 * a < n + 1) (h4a : 4 * a ≠ n + 1)
    (hcond : (∃ k : ℕ, 2 < k ∧ n + 1 = 2 ^ k) ∨
      (∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ Odd p ∧ n + 1 = 2 ^ k * p ∧ 2 ^ (k - 2) ∣ a)) :
    HasPrettyGoodPairStateTransfer (G.corona (SimpleGraph.pathGraph n))
      (Sum.inr (v₀, ⟨a - 1, by omega⟩)) (Sum.inr (v₀, ⟨n - a, by omega⟩))
      (Sum.inr (v₀, ⟨(n + 1) / 2 - a - 1, by omega⟩))
      (Sum.inr (v₀, ⟨(n + 1) / 2 + a - 1, by omega⟩)) := by
  obtain ⟨hn_eq, u, v, h1, h2, h3, h4, hpgst⟩ :=
    pathGraph_dyadic_branches_pgst ha_pos h2a h4a hcond
  rw [h1, h2, h3, h4]
  exact ((isIsomorphicBranches_pathGraph_of_odd hn_eq).corona_right
    v₀).hasPrettyGoodPairStateTransfer hpgst

end ProductFamilies

end Papers.arxiv_2402_07078
