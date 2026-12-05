module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.CantorAdmissibility

/-!
# Divergent-Product Sharpness for Cantor Real Base Admissibility

This module formalizes the divergent-product necessity counterexamples for Section 2, Theorem 3
(`\label{thm:admis}`) of `main.tex` (`arXiv:2402.01367`) on top of
the canonical Cantor real base and Charlier–Cisternino admissibility theory in
`PaperLib.Dynamics.IntervalMap.CantorAdmissibility`.

## Main declarations

* `Papers.«arxiv-2402.01367».counterexample_thm_admis_without_divergent_prod`
* `Papers.«arxiv-2402.01367».not_lt_quasiGreedyOne_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 2 (`\label{sec:preli}`)
  and Theorem 3 (`\label{thm:admis}`):
  `Numeration.exists_mem_Ico_greedyDigit_eq_iff` and
  `Numeration.exists_mem_Ico_greedyDigit_intCast_eq_iff` (from
  `PaperLib.Dynamics.IntervalMap.CantorAdmissibility`), together with the counterexamples
  `Papers.«arxiv-2402.01367».counterexample_thm_admis_without_divergent_prod` and
  `Papers.«arxiv-2402.01367».not_lt_quasiGreedyOne_counterexample`.

## Formalization notes

- Section 2 (`main.tex`, `arXiv:2402.01367`, lines 197–215,
  Theorem 3 `\label{thm:admis}`): the paper defines a Cantor real base solely by `∀ k, 1 < β k`
  without stating the divergent infinite-product condition `∏_{k=0}^∞ β_k = +∞`
  (`Numeration.HasDivergentProd β`). Without `Numeration.HasDivergentProd β`, the greedy algorithm
  need not represent `x ∈ [0, 1)`, `1` need not admit any representation with infinitely many
  nonzero digits, and the admissibility equivalence fails; this is formalized in
  `Papers.«arxiv-2402.01367».counterexample_thm_admis_without_divergent_prod` and
  `Papers.«arxiv-2402.01367».not_lt_quasiGreedyOne_counterexample` for
  `β k = 1 + (1 / 2) ^ (k + 2)`, while `Numeration.exists_mem_Ico_greedyDigit_intCast_eq_iff`
  proves the sharp repaired characterization under `Numeration.HasDivergentProd β`.
-/

public section

namespace Papers.arxiv_2402_01367

open Filter Finset Numeration
open scoped Topology

private lemma counterexampleBase_isCantorBase :
    IsCantorBase (fun k : ℕ ↦ 1 + (1 / 2 : ℝ) ^ (k + 2)) := fun k ↦ by
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 2)]

private lemma counterexampleBase_prod_lt_two (n : ℕ) :
    baseProd (fun k : ℕ ↦ 1 + (1 / 2 : ℝ) ^ (k + 2)) n < 2 := by
  let β : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ (k + 2)
  have hprod_le : ∀ m : ℕ, baseProd β m ≤ 2 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [baseProd_succ]
      have hpos_b : 0 ≤ β m := by dsimp [β]; positivity
      have hmul : baseProd β m * β m ≤ (2 - (1 / 2 : ℝ) ^ m) * β m :=
        mul_le_mul_of_nonneg_right ih hpos_b
      set t : ℝ := (1 / 2 : ℝ) ^ m
      have ht1 : (1 / 2 : ℝ) ^ (m + 1) = t / 2 := by dsimp [t]; ring
      have ht2 : β m = 1 + t / 4 := by dsimp [β, t]; ring
      rw [ht1]
      rw [ht2] at hmul
      nlinarith [sq_nonneg t]
  exact lt_of_le_of_lt (hprod_le n) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n])

/-- Counterexample showing the necessity of `HasDivergentProd β`: for
`β k = 1 + (1 / 2) ^ (k + 2)`, `β` is a Cantor real base whose prefix products stay strictly below
`2`, `greedyDigit β (1 / 2) = 0` fails to represent `1 / 2`, and `1` admits no `β`-representation
with infinitely many nonzero digits. -/
theorem counterexample_thm_admis_without_divergent_prod :
    let β : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ (k + 2)
    IsCantorBase β ∧ ¬ HasDivergentProd β ∧ greedyDigit β (1 / 2) = 0 ∧
      ¬ IsCantorRep β (1 / 2) (greedyDigit β (1 / 2)) ∧
      ¬ ∃ b : ℕ → ℕ, IsCantorRep β 1 b ∧ {k : ℕ | b k ≠ 0}.Infinite := by
  intro β
  have hβ : IsCantorBase β := counterexampleBase_isCantorBase
  have hprod_lt_two : ∀ n : ℕ, baseProd β n < 2 := counterexampleBase_prod_lt_two
  have hnot_div : ¬ HasDivergentProd β := by
    intro hdiv
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv 2)
    linarith [hprod_lt_two N, hN N le_rfl]
  have hhalf : ∀ k : ℕ,
      greedyRem β (1 / 2) k = (1 / 2 : ℝ) * baseProd β k ∧ greedyDigit β (1 / 2) k = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [greedyDigit_def, greedyRem_zero]
      exact Nat.floor_eq_zero.mpr (by dsimp [β]; norm_num)
    | succ k ih =>
      have hrem_s : greedyRem β (1 / 2) (k + 1) = (1 / 2 : ℝ) * baseProd β (k + 1) := by
        rw [greedyRem_succ, ih.1, ih.2, Nat.cast_zero, sub_zero, baseProd_succ]
        ring
      refine ⟨hrem_s, ?_⟩
      rw [greedyDigit_def, hrem_s]
      have hmul_eq : β (k + 1) * ((1 / 2 : ℝ) * baseProd β (k + 1)) =
          (1 / 2 : ℝ) * baseProd β (k + 2) := by
        have hbp := baseProd_succ β (k + 1)
        linarith [show baseProd β (k + 2) = baseProd β (k + 1) * β (k + 1) from hbp]
      rw [hmul_eq]
      exact Nat.floor_eq_zero.mpr (by linarith [hprod_lt_two (k + 2)])
  have hd_half : greedyDigit β (1 / 2) = 0 := funext fun k ↦ (hhalf k).2
  have hnot_rep : ¬ IsCantorRep β (1 / 2) (greedyDigit β (1 / 2)) := by
    rw [hd_half, isCantorRep_iff]
    intro hrep
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div] at hrep
    linarith [hrep.unique hasSum_zero]
  have hnot_inf : ¬ ∃ b : ℕ → ℕ, IsCantorRep β 1 b ∧ {k : ℕ | b k ≠ 0}.Infinite := by
    rintro ⟨b, hb, hinf⟩
    have htend : Tendsto (fun k : ℕ ↦ (b k : ℝ) / baseProd β (k + 1)) atTop (𝓝 0) :=
      hb.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp htend).2 (1 / 2 : ℝ) (by norm_num))
    obtain ⟨k, hk_mem, hgt⟩ := hinf.exists_gt N
    have hbk : b k ≠ 0 := hk_mem
    have hlt_half : (b k : ℝ) / baseProd β (k + 1) < 1 / 2 := hN k hgt.le
    have hbk1 : (1 : ℝ) ≤ (b k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hbk)
    have hge_half : (1 / 2 : ℝ) < (b k : ℝ) / baseProd β (k + 1) := by
      rw [lt_div_iff₀ (hβ.baseProd_pos (k + 1))]
      linarith [hprod_lt_two (k + 1)]
    linarith
  exact ⟨hβ, hnot_div, hd_half, hnot_rep, hnot_inf⟩

/-- Failure of the strict lexicographic admissibility inequality without `HasDivergentProd`: for
`β k = 1 + (1 / 2) ^ (k + 2)` and `x = 4 / 5 ∈ [0, 1)`, the greedy expansion `greedyDigit β (4 / 5)`
coincides with `quasiGreedyOne β`, so the Charlier–Cisternino characterization fails even for the
algorithmic quasigreedy sequence `quasiGreedyOne`. -/
theorem not_lt_quasiGreedyOne_counterexample :
    let β : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ (k + 2)
    let a : ℕ → ℤ := fun k ↦ (greedyDigit β (4 / 5) k : ℤ)
    IsCantorBase β ∧ (4 / 5 : ℝ) ∈ Set.Ico 0 1 ∧
      greedyDigit β (4 / 5) = quasiGreedyOne β ∧
      ¬ (toLex (greedyDigit β (4 / 5)) < toLex (quasiGreedyOne β)) ∧
      ¬ ((∃ x ∈ Set.Ico (0 : ℝ) 1, ∀ k, a k = (greedyDigit β x k : ℤ)) ↔
        ∀ i : ℕ, toLex (0 : ℕ → ℤ) ≤ toLex (shiftSeq a i) ∧
          toLex (shiftSeq a i) < toLex (fun k ↦ (quasiGreedyOne (shiftBase β i) k : ℤ))) := by
  intro β a
  have hβ : IsCantorBase β := counterexampleBase_isCantorBase
  have hmem : (4 / 5 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hbp1 : baseProd β 1 = 5 / 4 := by
    rw [baseProd_succ, baseProd_zero, one_mul]
    dsimp [β]
    norm_num
  have h45_eq : (4 / 5 : ℝ) = 1 / baseProd β 1 := by rw [hbp1]; norm_num
  have hg : greedyDigit β (4 / 5) = fun k ↦ if k = 0 then 1 else 0 := by
    ext k
    rw [h45_eq, greedyDigit_inv_baseProd hβ le_rfl k]
  have hq0 : quasiGreedyOne β 0 = 1 := by
    rw [quasiGreedyOne_def, quasiGreedyRem_zero, mul_one]
    have hceil : ⌈β 0⌉₊ = 2 :=
      (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by dsimp [β]; norm_num, by dsimp [β]; norm_num⟩
    rw [hceil]
  have hr1 : quasiGreedyRem β 1 = 1 / 4 := by
    rw [quasiGreedyRem_succ, quasiGreedyRem_zero, mul_one, hq0, Nat.cast_one]
    dsimp [β]
    norm_num
  have hrec : ∀ k : ℕ, quasiGreedyRem β (k + 1) = (1 / 4 : ℝ) * baseProd (shiftBase β 1) k ∧
      quasiGreedyOne β (k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [hr1, baseProd_zero, mul_one], ?_⟩
      rw [quasiGreedyOne_def, hr1]
      have hceil1 : ⌈β 1 * (1 / 4 : ℝ)⌉₊ = 1 :=
        (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by dsimp [β]; norm_num, by dsimp [β]; norm_num⟩
      rw [hceil1]
    | succ k ih =>
      have hr_s : quasiGreedyRem β (k + 2) = (1 / 4 : ℝ) * baseProd (shiftBase β 1) (k + 1) := by
        rw [quasiGreedyRem_succ, ih.1, ih.2, Nat.cast_zero, sub_zero, baseProd_succ,
          shiftBase_apply]
        ring
      refine ⟨hr_s, ?_⟩
      rw [quasiGreedyOne_def]
      have hmul_eq : β (k + 2) * quasiGreedyRem β (k + 2) =
          (1 / 4 : ℝ) * baseProd (shiftBase β 1) (k + 2) := by
        rw [hr_s]
        conv_rhs =>
          rw [show k + 2 = (k + 1) + 1 by omega, baseProd_succ, shiftBase_apply,
            show 1 + (k + 1) = k + 2 by omega]
        ring
      have hbp_mul : (5 / 4 : ℝ) * baseProd (shiftBase β 1) (k + 2) = baseProd β (k + 3) := by
        conv_rhs => rw [show k + 3 = 1 + (k + 2) by omega, baseProd_add, hbp1]
      have hlt2 : baseProd β (k + 3) < 2 := counterexampleBase_prod_lt_two (k + 3)
      have hpos_m : 0 < β (k + 2) * quasiGreedyRem β (k + 2) :=
        mul_pos (hβ.pos (k + 2)) (quasiGreedyRem_mem_Ioc hβ (k + 2)).1
      have hle1 : β (k + 2) * quasiGreedyRem β (k + 2) ≤ 1 := by
        rw [hmul_eq]; linarith
      have hceil_s : ⌈β (k + 2) * quasiGreedyRem β (k + 2)⌉₊ = 1 :=
        (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hpos_m, by simpa using hle1⟩
      rw [hceil_s]
  have hq : quasiGreedyOne β = fun k ↦ if k = 0 then 1 else 0 := by
    ext k
    cases k with
    | zero => simpa using hq0
    | succ k => simpa using (hrec k).2
  have hgq : greedyDigit β (4 / 5) = quasiGreedyOne β := hg.trans hq.symm
  refine ⟨hβ, hmem, hgq, ?_, ?_⟩
  · rw [hgq]; exact lt_irrefl _
  · intro hiff
    have hlex := (hiff.mp ⟨4 / 5, hmem, fun _ ↦ rfl⟩ 0).2
    rw [shiftSeq_zero, shiftBase_zero] at hlex
    have hfun : a = fun k ↦ (quasiGreedyOne β k : ℤ) := by
      ext k; simp [a, hgq]
    rw [hfun] at hlex
    exact lt_irrefl _ hlex

end Papers.arxiv_2402_01367
