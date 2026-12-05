module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Miralaei, Ali Mohammadian, Behruz
   Tayfeh-Rezaie, "Bootstrap percolation on the Hamming graphs", arXiv:2403.05927,
   https://arxiv.org/abs/2403.05927, DOI: https://doi.org/10.1016/j.disc.2025.114713. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_05927/README.md.
-/

public import Papers.arxiv_2403_05927.ExactFormula
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.NeighborBootstrap
public import PaperLib.Combinatorics.SimpleGraph.EdgeBootstrap
public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Formula for Neighbor Bootstrap Percolation on Hamming Graphs

This module formalizes Section 4 (Theorem `\ref{assxxx}`) of Miralaei--Mohammadian--Tayfeh-Rezaie
(`arXiv:2403.05927`), proving that for fixed integers $n \ge 2$ and $r \ge 1$, as $d \to \infty$,
$$m(K_n^d, r) = (1 + o(1))\frac{d^{r-1}}{r!}.$$

## Main declarations

- `Papers.arxiv_2403_05927.choose_le_edgeBootstrapNumber_uniformHammingGraph` and
  `Papers.arxiv_2403_05927.choose_le_mul_neighborBootstrapNumber_uniformHammingGraph`:
  asymptotic lower bound `\eqref{lb}` deduced from Theorem `\ref{sigmaT2}` and `\eqref{m-me}`.
- `Papers.arxiv_2403_05927.exists_covering_family_le`: unconditional elementary covering
  design construction via zero-sum $r$-subsets in $\mathbb{Z}/d\mathbb{Z}$, yielding a family of
  $r$-subsets covering all $(r - 1)$-subsets of `Fin d` of size at most
  $\lfloor \binom{d}{r-1} / r \rfloor + 2\binom{d}{r-2}$.
- `Papers.arxiv_2403_05927.hammingWeight`, `Papers.arxiv_2403_05927.indicatorWord`,
  `Papers.arxiv_2403_05927.isNeighborPercolating_covering_union_weight`, and
  `Papers.arxiv_2403_05927.neighborBootstrapNumber_uniformHammingGraph_le_covering`:
  construction of the $r$-neighbor percolating set $U \cup W$ on $K_n^d$ and the resulting
  upper bound `\eqref{ub}`.
- `Papers.arxiv_2403_05927.neighborBootstrapNumber_uniformHammingGraph_one_le`: the $r = 1$
  bound $m(K_n^d, 1) \le 1$.
- `Papers.arxiv_2403_05927.tendsto_neighborBootstrapNumber_uniformHammingGraph`:
  Theorem `\ref{assxxx}`, proving `m(K_n^d, r) / (d^{r-1} / r!) → 1` as `d → ∞`.

## Source correspondence

Corresponds to `main.tex` lines 209--214 and 804--847:
- `\eqref{lb}` (lines 819--822): `choose_le_edgeBootstrapNumber_uniformHammingGraph`,
  `choose_le_mul_neighborBootstrapNumber_uniformHammingGraph`.
- Covering family replacing `\cite{Rodl}` (lines 826--827, 841--842):
  `exists_covering_family_le`.
- Percolation of $U \cup W$ (lines 828--845, `\eqref{ub}`):
  `isNeighborPercolating_covering_union_weight`,
  `neighborBootstrapNumber_uniformHammingGraph_le_covering`.
- Theorem `\ref{assxxx}` (lines 209--214, 809--847):
  `tendsto_neighborBootstrapNumber_uniformHammingGraph`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function SimpleGraph
open scoped Nat

namespace Papers.arxiv_2403_05927

section LowerBound

private lemma chainBinom_zero_fun (a : ℕ) : ∀ k : ℕ, chainBinom a (fun _ : Fin k ↦ 0) = 1
  | 0 => chainBinom_zero a _
  | k + 1 => by rw [chainBinom_succ, Nat.choose_zero_right, one_mul]; exact chainBinom_zero_fun 0 k

private lemma chainBinom_single_zero {d k : ℕ} (hk : 1 ≤ k) (v : ℕ) :
    chainBinom d (fun j : Fin k ↦ if j.1 = 0 then v else 0) = d.choose v := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [chainBinom_succ]
  have h0 : (if (0 : Fin (m + 1)).1 = 0 then v else 0) = v := rfl
  have htail : (fun j : Fin m ↦ if j.succ.1 = 0 then v else 0) = fun _ ↦ 0 := by ext j; simp
  rw [h0, htail, chainBinom_zero_fun v m, mul_one]

/-- Lower bound on `m_e(K_n^d, r)` extracted from the single term `(r - 1, 0, ..., 0)` of the
exact simplex sum formula. -/
theorem choose_le_edgeBootstrapNumber_uniformHammingGraph
    (n r d : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) (hhi : r ≤ (n - 1) * d) :
    d.choose (r - 1) ≤ (uniformHammingGraph d n).edgeBootstrapNumber r := by
  rw [edgeBootstrapNumber_uniformHammingGraph_exact n d r hn hhi,
    simplexSumNat_eq_sum_filter (by omega : 1 ≤ n - 1)]
  let x₀ : Fin (n - 1) → ℕ := fun j ↦ if j.1 = 0 then r - 1 else 0
  have hx₀_sum : ∑ j : Fin (n - 1), x₀ j = r - 1 := by
    let j₀ : Fin (n - 1) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · simp [x₀, j₀]
    · intro j _ hne
      have hj1 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [x₀, hj1]
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  have hx₀_mem :
      x₀ ∈ (Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.range r)).filter
        (fun x ↦ ∑ j, x j < r) := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, by omega⟩
    dsimp only [x₀]; split_ifs <;> exact Finset.mem_range.mpr (by omega)
  have hterm : (r - ∑ j, x₀ j) * chainBinom d x₀ = d.choose (r - 1) := by
    rw [hx₀_sum, chainBinom_single_zero (by omega : 1 ≤ n - 1) (r - 1)]
    rw [show r - (r - 1) = 1 by omega, one_mul]
  calc d.choose (r - 1)
      = (r - ∑ j, x₀ j) * chainBinom d x₀ := hterm.symm
    _ ≤ ∑ x ∈ (Fintype.piFinset (fun _ : Fin (n - 1) ↦ Finset.range r)).filter
          (fun x ↦ ∑ j, x j < r), (r - ∑ j, x j) * chainBinom d x :=
        Finset.single_le_sum (f := fun x ↦ (r - ∑ j, x j) * chainBinom d x)
          (fun _ _ ↦ Nat.zero_le _) hx₀_mem

/-- Degree-scaled lower bound relating binomial coefficients and neighbor bootstrap percolation:
`choose d (r - 1) ≤ r * m(K_n^d, r)` for `2 ≤ n`, `1 ≤ r`, and `r ≤ (n - 1) * d`. -/
theorem choose_le_mul_neighborBootstrapNumber_uniformHammingGraph
    (n r d : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) (hhi : r ≤ (n - 1) * d) :
    d.choose (r - 1) ≤ r * (uniformHammingGraph d n).neighborBootstrapNumber r :=
  (choose_le_edgeBootstrapNumber_uniformHammingGraph n r d hn hr hhi).trans
    (edgeBootstrapNumber_le_mul_neighborBootstrapNumber _ r)

end LowerBound

section CoveringDesign

private lemma card_filter_two_mul_eq_le (d : ℕ) [NeZero d] (c : ZMod d) :
    #(Finset.univ.filter fun s : ZMod d ↦ 2 * s = c) ≤ 2 := by
  by_cases hne : (Finset.univ.filter fun s : ZMod d ↦ 2 * s = c).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hs₀_eq : 2 * s₀ = c := (Finset.mem_filter.mp hs₀).2
    let half : ZMod d := ((d / 2 : ℕ) : ZMod d)
    have hsub : (Finset.univ.filter fun s : ZMod d ↦ 2 * s = c) ⊆ {s₀, s₀ + half} := by
      intro s hs
      have hs_eq : 2 * s = c := (Finset.mem_filter.mp hs).2
      let t : ZMod d := s - s₀
      have ht2 : 2 * t = 0 := by dsimp only [t]; rw [mul_sub, hs_eq, hs₀_eq, sub_self]
      have hcast : ((2 * t.val : ℕ) : ZMod d) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; exact ht2
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (2 * t.val) d).mp hcast
      have ht_lt : t.val < d := ZMod.val_lt t
      have hd_pos : 0 < d := NeZero.pos d
      have hk_lt : k < 2 := by nlinarith
      have ht_cases : t = 0 ∨ t = half := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · left; rw [← ZMod.natCast_zmod_val t, show t.val = 0 by omega, Nat.cast_zero]
        · right; rw [← ZMod.natCast_zmod_val t, show t.val = d / 2 by omega]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ht_cases.elim (fun h ↦ Or.inl (sub_eq_zero.mp h))
        (fun h ↦ Or.inr (eq_add_of_sub_eq' h))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

private lemma eq_insert_neg_sum_of_zero_sum {d r : ℕ} {A B : Finset (ZMod d)}
    (hA : #A = r) (hB : #B = r - 1) (hsub : B ⊆ A) (hsum : ∑ y ∈ A, y = 0) (hr : 1 ≤ r) :
    A = insert (-∑ y ∈ B, y) B := by
  have hdiff : #(A \ B) = 1 := by rw [Finset.card_sdiff_of_subset hsub, hA, hB]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hx_notB : x ∉ B := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
  have hA_eq : A = insert x B := by
    rw [← Finset.singleton_union, ← hx, Finset.sdiff_union_of_subset hsub]
  have hx_sum : x + ∑ y ∈ B, y = 0 := by
    rw [← Finset.sum_insert (f := fun y : ZMod d ↦ y) hx_notB, ← hA_eq]; exact hsum
  rw [hA_eq, eq_neg_of_add_eq_zero_left hx_sum]

private lemma exists_covering_family_zmod (d r : ℕ) [NeZero d] (hr : 2 ≤ r) (hrd : r ≤ d) :
    ∃ F : Finset (Finset (ZMod d)),
      (∀ A ∈ F, #A = r) ∧
      (∀ B : Finset (ZMod d), #B = r - 1 → ∃ A ∈ F, B ⊆ A) ∧
      #F ≤ d.choose (r - 1) / r + 2 * d.choose (r - 2) := by
  let U_all : Finset (ZMod d) := Finset.univ
  have hcard_U : #U_all = d := by simp [U_all, ZMod.card]
  let F₁ : Finset (Finset (ZMod d)) :=
    Finset.univ.filter fun A ↦ #A = r ∧ ∑ x ∈ A, x = 0
  have hB_unique : ∀ B : Finset (ZMod d), #B = r - 1 →
      #(F₁.filter fun A ↦ B ⊆ A) ≤ 1 := fun B hB ↦ Finset.card_le_one.mpr fun A₁ h₁ A₂ h₂ ↦ by
    have p₁ := Finset.mem_filter.mp h₁
    have p₂ := Finset.mem_filter.mp h₂
    have q₁ := (Finset.mem_filter.mp p₁.1).2
    have q₂ := (Finset.mem_filter.mp p₂.1).2
    exact (eq_insert_neg_sum_of_zero_sum q₁.1 hB p₁.2 q₁.2 (by omega)).trans
      (eq_insert_neg_sum_of_zero_sum q₂.1 hB p₂.2 q₂.2 (by omega)).symm
  have hr_mul_F₁ : r * #F₁ ≤ d.choose (r - 1) := by
    let P₁ := U_all.powersetCard (r - 1)
    have hLHS : ∑ A ∈ F₁, #(A.powersetCard (r - 1)) = r * #F₁ := by
      have hconst : ∀ A ∈ F₁, #(A.powersetCard (r - 1)) = r := fun A hA ↦ by
        rw [Finset.card_powersetCard, (Finset.mem_filter.mp hA).2.1]
        obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, Nat.choose_succ_self_right]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcount :
        ∑ A ∈ F₁, #(A.powersetCard (r - 1)) = ∑ B ∈ P₁, #(F₁.filter fun A ↦ B ⊆ A) := by
      have h1 : ∀ A ∈ F₁, #(A.powersetCard (r - 1)) =
          ∑ B ∈ P₁, if B ⊆ A then 1 else 0 := fun A _ ↦ by
        rw [Finset.sum_boole, Nat.cast_id]
        refine congrArg Finset.card (Finset.ext fun B ↦ ?_)
        simp only [Finset.mem_powersetCard, Finset.mem_filter, P₁, U_all]
        exact ⟨fun ⟨hBA, hBc⟩ ↦ ⟨⟨fun _ _ ↦ Finset.mem_univ _, hBc⟩, hBA⟩,
          fun ⟨⟨_, hBc⟩, hBA⟩ ↦ ⟨hBA, hBc⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun B _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
    have hRHS : ∑ B ∈ P₁, #(F₁.filter fun A ↦ B ⊆ A) ≤ d.choose (r - 1) := by
      calc ∑ B ∈ P₁, #(F₁.filter fun A ↦ B ⊆ A)
          ≤ ∑ _B ∈ P₁, 1 := Finset.sum_le_sum fun B hB ↦
            hB_unique B (Finset.mem_powersetCard.mp hB).2
        _ = #P₁ := by simp
        _ = d.choose (r - 1) := by rw [Finset.card_powersetCard, hcard_U]
    linarith
  have hF₁_le : #F₁ ≤ d.choose (r - 1) / r :=
    (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by linarith)
  let U_B : Finset (Finset (ZMod d)) :=
    (U_all.powersetCard (r - 1)).filter fun B ↦ (-∑ y ∈ B, y) ∈ B
  let T := (U_all.powersetCard (r - 2)).sigma fun B₀ ↦
    Finset.univ.filter fun s : ZMod d ↦ 2 * s = -∑ y ∈ B₀, y
  have hUB_le_T : #U_B ≤ #T := by
    refine Finset.card_le_card_of_injOn (fun B ↦ ⟨B.erase (-∑ y ∈ B, y), -∑ y ∈ B, y⟩)
      (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_)
    · obtain ⟨hB_pow, hs_mem⟩ := Finset.mem_filter.mp hB
      have hB_card : #B = r - 1 := (Finset.mem_powersetCard.mp hB_pow).2
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hs_mem, hB_card]; omega⟩,
        Finset.mem_univ _, ?_⟩
      have hsum := Finset.add_sum_erase B id hs_mem
      dsimp only [id_eq] at hsum
      have h2 : 2 * (-∑ y ∈ B, y) + ∑ y ∈ B.erase (-∑ y ∈ B, y), y = 0 := by
        calc 2 * (-∑ y ∈ B, y) + ∑ y ∈ B.erase (-∑ y ∈ B, y), y
            = -∑ y ∈ B, y + (-∑ y ∈ B, y + ∑ y ∈ B.erase (-∑ y ∈ B, y), y) := by ring
          _ = -∑ y ∈ B, y + ∑ y ∈ B, y := by rw [hsum]
          _ = 0 := neg_add_cancel _
      exact eq_neg_of_add_eq_zero_left h2
    · have hB₁_mem := (Finset.mem_filter.mp hB₁).2
      have hB₂_mem := (Finset.mem_filter.mp hB₂).2
      have h1 : B₁.erase (-∑ y ∈ B₁, y) = B₂.erase (-∑ y ∈ B₂, y) := congrArg Sigma.fst heq
      have h2 : (-∑ y ∈ B₁, y) = (-∑ y ∈ B₂, y) :=
        congrArg (fun p : (B₀ : Finset (ZMod d)) × ZMod d ↦ p.2) heq
      rw [← Finset.insert_erase hB₁_mem, ← Finset.insert_erase hB₂_mem, h1, h2]
  have hT_le : #T ≤ 2 * d.choose (r - 2) := by
    rw [Finset.card_sigma]
    calc ∑ B₀ ∈ U_all.powersetCard (r - 2),
          #(Finset.univ.filter fun s : ZMod d ↦ 2 * s = -∑ y ∈ B₀, y)
        ≤ ∑ _B₀ ∈ U_all.powersetCard (r - 2), 2 :=
          Finset.sum_le_sum fun B₀ _ ↦ card_filter_two_mul_eq_le d (-∑ y ∈ B₀, y)
      _ = 2 * d.choose (r - 2) := by simp [Finset.card_powersetCard, hcard_U, mul_comm]
  have hpick : ∀ B : Finset (ZMod d), #B = r - 1 → ∃ x : ZMod d, x ∉ B := fun B hB ↦ by
    have hlt : #B < #U_all := by rw [hB, hcard_U]; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, hx.2⟩
  let extendB : Finset (ZMod d) → Finset (ZMod d) := fun B ↦
    if h : #B = r - 1 then insert (Classical.choose (hpick B h)) B else B
  let F₂ : Finset (Finset (ZMod d)) := U_B.image extendB
  refine ⟨F₁ ∪ F₂, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA₁ | hA₂
    · exact (Finset.mem_filter.mp hA₁).2.1
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA₂
      have hBcard : #B = r - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
      dsimp only [extendB]
      split_ifs
      rw [Finset.card_insert_of_notMem (Classical.choose_spec (hpick B hBcard)), hBcard]; omega
  · intro B hB
    by_cases hs : (-∑ y ∈ B, y) ∈ B
    · refine ⟨extendB B, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B, ?_, rfl⟩), ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩, hs⟩
      · dsimp only [extendB]; split_ifs; exact Finset.subset_insert _ _
    · refine ⟨insert (-∑ y ∈ B, y) B, Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_, ?_⟩), Finset.subset_insert _ _⟩
      · rw [Finset.card_insert_of_notMem hs, hB]; omega
      · rw [Finset.sum_insert (f := fun y : ZMod d ↦ y) hs, neg_add_cancel]
  · calc #(F₁ ∪ F₂)
        ≤ #F₁ + #F₂ := Finset.card_union_le _ _
      _ ≤ #F₁ + #U_B := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ d.choose (r - 1) / r + 2 * d.choose (r - 2) := by omega

/-- Elementary covering-design upper bound: for `2 ≤ r ≤ d`, there exists a family `F` of
`r`-subsets of `Fin d` covering every `(r - 1)`-subset, with
`#F ≤ d.choose (r - 1) / r + 2 * d.choose (r - 2)`. -/
theorem exists_covering_family_le (d r : ℕ) (hr : 2 ≤ r) (hrd : r ≤ d) :
    ∃ F : Finset (Finset (Fin d)),
      (∀ A ∈ F, #A = r) ∧
      (∀ B : Finset (Fin d), #B = r - 1 → ∃ A ∈ F, B ⊆ A) ∧
      #F ≤ d.choose (r - 1) / r + 2 * d.choose (r - 2) := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨F₀, hF₀_card, hF₀_cov, hF₀_le⟩ := exists_covering_family_zmod d r hr hrd
  let e : Fin d ≃ ZMod d :=
    { toFun := fun i ↦ (i.1 : ZMod d)
      invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  refine ⟨F₀.image (Finset.map e.symm.toEmbedding), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.card_map]; exact hF₀_card A₀ hA₀
  · intro B hB
    have hB' : #(B.map e.toEmbedding) = r - 1 := (Finset.card_map _).trans hB
    obtain ⟨A₀, hA₀, hsub⟩ := hF₀_cov (B.map e.toEmbedding) hB'
    refine ⟨A₀.map e.symm.toEmbedding, Finset.mem_image.mpr ⟨A₀, hA₀, rfl⟩, fun i hi ↦ ?_⟩
    rw [Finset.mem_map]
    exact ⟨e i, hsub (Finset.mem_map.mpr ⟨i, hi, rfl⟩), e.symm_apply_apply i⟩
  · exact Finset.card_image_le.trans hF₀_le

end CoveringDesign

section PercolationConstruction

/-- The Hamming weight of a tuple `x : Fin d → Fin n`, defined as the number of nonzero
coordinates. -/
def hammingWeight {d n : ℕ} (x : Fin d → Fin n) : ℕ :=
  #{i : Fin d | (x i).1 ≠ 0}

/-- Definitional expansion of `hammingWeight`. -/
theorem hammingWeight_def {d n : ℕ} (x : Fin d → Fin n) :
    hammingWeight x = #{i : Fin d | (x i).1 ≠ 0} := by
  rfl

/-- Evaluation lemma for `hammingWeight` when `0 < n`. -/
theorem hammingWeight_eq_card_ne_zero {d n : ℕ} [NeZero n] (x : Fin d → Fin n) :
    hammingWeight x = #{i : Fin d | x i ≠ 0} := by
  rw [hammingWeight_def]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr (by rw [Fin.ext_iff, Fin.val_zero])

private lemma hammingWeight_le {d n : ℕ} (x : Fin d → Fin n) : hammingWeight x ≤ d :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)

private lemma hammingWeight_eq_hammingDist_zero {d n : ℕ} (hn : 1 ≤ n) (x : Fin d → Fin n) :
    hammingWeight x = hammingDist (fun _ : Fin d ↦ (⟨0, hn⟩ : Fin n)) x := by
  rw [hammingWeight_def, hammingDist]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr (by rw [Fin.ext_iff, eq_comm])

private def highWeight {d n : ℕ} (x : Fin d → Fin n) : ℕ :=
  #{i : Fin d | 2 ≤ (x i).1}

private lemma highWeight_le_hammingWeight {d n : ℕ} (x : Fin d → Fin n) :
    highWeight x ≤ hammingWeight x :=
  Finset.card_le_card fun _ hi ↦
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, by have := (Finset.mem_filter.mp hi).2; omega⟩

private lemma hammingWeight_update_of_eq_zero {d n : ℕ} {x : Fin d → Fin n} {i : Fin d}
    {a : Fin n} (hx : (x i).1 = 0) (ha : a.1 ≠ 0) :
    hammingWeight (Function.update x i a) = hammingWeight x + 1 := by
  rw [hammingWeight_def, hammingWeight_def]
  have hEq :
      (Finset.univ.filter fun j ↦ (Function.update x i a j).1 ≠ 0) =
        insert i (Finset.univ.filter fun j ↦ (x j).1 ≠ 0) := by
    ext j; by_cases hj : j = i <;> simp [hj, hx, ha]
  rw [hEq, Finset.card_insert_of_notMem (by simp [hx])]

private lemma hammingWeight_update_zero {d n : ℕ} (hn : 1 ≤ n) {x : Fin d → Fin n} {i : Fin d}
    (hx : (x i).1 ≠ 0) :
    hammingWeight (Function.update x i ⟨0, hn⟩) + 1 = hammingWeight x := by
  rw [hammingWeight_def, hammingWeight_def]
  have hEq :
      (Finset.univ.filter fun j ↦ (Function.update x i ⟨0, hn⟩ j).1 ≠ 0) =
        (Finset.univ.filter fun j ↦ (x j).1 ≠ 0).erase i := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hEq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)

private lemma hammingWeight_update_of_ne_zero {d n : ℕ} {x : Fin d → Fin n} {i : Fin d}
    {a : Fin n} (hx : (x i).1 ≠ 0) (ha : a.1 ≠ 0) :
    hammingWeight (Function.update x i a) = hammingWeight x :=
  congrArg Finset.card (Finset.ext fun j ↦ by by_cases hj : j = i <;> simp [hj, hx, ha])

private lemma highWeight_update_one {d n : ℕ} (hn : 2 ≤ n) {x : Fin d → Fin n} {i : Fin d}
    (hx : 2 ≤ (x i).1) :
    highWeight (Function.update x i ⟨1, by omega⟩) + 1 = highWeight x := by
  rw [highWeight, highWeight]
  have hEq :
      (Finset.univ.filter fun j ↦ 2 ≤ (Function.update x i ⟨1, by omega⟩ j).1) =
        (Finset.univ.filter fun j ↦ 2 ≤ (x j).1).erase i := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hEq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)

/-- Binary `{0, 1}`-characteristic vector of a coordinate subset `A : Finset (Fin d)` in
`Fin d → Fin n` (`2 ≤ n`). -/
def indicatorWord {d n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin d)) : Fin d → Fin n :=
  fun i ↦ if i ∈ A then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Definitional expansion of `indicatorWord`. -/
theorem indicatorWord_def {d n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin d)) :
    indicatorWord hn A = fun i ↦ if i ∈ A then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  rfl

/-- Coordinate evaluation of `indicatorWord`. -/
@[simp, grind =]
theorem indicatorWord_apply {d n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin d)) (i : Fin d) :
    indicatorWord hn A i = if i ∈ A then ⟨1, by omega⟩ else ⟨0, by omega⟩ := by
  rfl

private lemma hammingWeight_indicatorWord {d n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin d)) :
    hammingWeight (indicatorWord hn A) = #A := by
  rw [hammingWeight_def]
  have hEq : (Finset.univ.filter fun i ↦ (indicatorWord hn A i).1 ≠ 0) = A := by
    ext i; by_cases hi : i ∈ A <;> simp [hi]
  rw [hEq]

private lemma card_image_le_ncard_neighbor_inter {d n : ℕ} {S : Set (Fin d → Fin n)}
    {x : Fin d → Fin n} (T : Finset (Fin d → Fin n))
    (hAdj : ∀ y ∈ T, (uniformHammingGraph d n).Adj x y) (hMem : ∀ y ∈ T, y ∈ S) :
    #T ≤ ((uniformHammingGraph d n).neighborSet x ∩ S).ncard := by
  have hsub : (T : Set (Fin d → Fin n)) ⊆ (uniformHammingGraph d n).neighborSet x ∩ S :=
    fun y hy ↦ ⟨hAdj y (Finset.mem_coe.mp hy), hMem y (Finset.mem_coe.mp hy)⟩
  simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma injOn_update_zero {d n : ℕ} (hn : 1 ≤ n) (x : Fin d → Fin n) :
    Set.InjOn (fun i ↦ Function.update x i ⟨0, hn⟩)
      (Finset.univ.filter fun i ↦ (x i).1 ≠ 0) := by
  intro i₁ hi₁ i₂ hi₂ heq
  by_contra hne
  have hval := congrFun heq i₁
  dsimp only at hval
  rw [Function.update_self, Function.update_of_ne hne] at hval
  exact (Finset.mem_filter.mp hi₁).2 (congrArg Fin.val hval).symm

private lemma injOn_update_one {d n : ℕ} (hn : 2 ≤ n) (x : Fin d → Fin n) :
    Set.InjOn (fun i ↦ Function.update x i ⟨1, by omega⟩)
      (Finset.univ.filter fun i ↦ (x i).1 = 0) := by
  intro i₁ hi₁ i₂ hi₂ heq
  by_contra hne
  have hval := congrFun heq i₁
  dsimp only at hval
  rw [Function.update_self, Function.update_of_ne hne] at hval
  have := congrArg Fin.val hval
  simp [(Finset.mem_filter.mp hi₁).2] at this

private lemma zeroUpdate_set_props {d n : ℕ} (hn : 1 ≤ n) (x : Fin d → Fin n) :
    let B : Finset (Fin d) := Finset.univ.filter fun i ↦ (x i).1 ≠ 0
    let T₀ : Finset (Fin d → Fin n) := B.image fun i ↦ Function.update x i ⟨0, hn⟩
    #T₀ = hammingWeight x ∧
      ∀ y ∈ T₀, (uniformHammingGraph d n).Adj x y ∧ hammingWeight y + 1 = hammingWeight x := by
  intro B T₀
  refine ⟨Finset.card_image_of_injOn (injOn_update_zero hn x), fun y hy ↦ ?_⟩
  obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hy
  have hi_nz : (x i).1 ≠ 0 := (Finset.mem_filter.mp hiB).2
  exact ⟨adj_uniformHammingGraph_update x i (fun h ↦ hi_nz (congrArg Fin.val h).symm),
    hammingWeight_update_zero hn hi_nz⟩

private lemma ite_eq_left_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

private lemma ite_eq_right_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun h' ↦ (h h').elim

/-- Percolation of `U ∪ W` on `K_n^d` (`2 ≤ n`, `2 ≤ r`, `2 * r ≤ d`) via three-stage Hamming
weight and high-coordinate component activation. -/
theorem isNeighborPercolating_covering_union_weight
    (n r d : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r) (hd : 2 * r ≤ d)
    (F : Finset (Finset (Fin d))) (hF_card : ∀ A ∈ F, #A = r)
    (hF_cov : ∀ B : Finset (Fin d), #B = r - 1 → ∃ A ∈ F, B ⊆ A) :
    (uniformHammingGraph d n).IsNeighborPercolatingSet r
      ((indicatorWord hn '' (F : Set (Finset (Fin d)))) ∪
        {x : Fin d → Fin n | hammingWeight x = r - 2}) := by
  let U : Set (Fin d → Fin n) := indicatorWord hn '' (F : Set (Finset (Fin d)))
  let W : Set (Fin d → Fin n) := {x : Fin d → Fin n | hammingWeight x = r - 2}
  let C : ℕ → Set (Fin d → Fin n) := fun j ↦
    if j ≤ r - 2 then U ∪ {x | r - 2 - j ≤ hammingWeight x ∧ hammingWeight x ≤ r - 2}
    else if j ≤ 2 * r - 2 then
      U ∪ {x | hammingWeight x ≤ r - 2} ∪
        {x | hammingWeight x = r - 1 ∧ highWeight x ≤ j - (r - 1)}
    else U ∪ {x | hammingWeight x ≤ r - 1 + (j - (2 * r - 2))}
  have hC0 : C 0 ⊆ U ∪ W := fun x hx ↦ by
    dsimp only [C] at hx; rw [ite_eq_left_of (Nat.zero_le _), Nat.sub_zero] at hx
    exact hx.elim Or.inl fun h ↦ Or.inr (le_antisymm h.2 h.1)
  have hCk : C (d + r - 1) = Set.univ := by
    dsimp only [C]
    rw [ite_eq_right_of (by omega : ¬ d + r - 1 ≤ r - 2),
      ite_eq_right_of (by omega : ¬ d + r - 1 ≤ 2 * r - 2),
      show r - 1 + (d + r - 1 - (2 * r - 2)) = d by omega]
    exact Set.eq_univ_iff_forall.mpr fun x ↦ Or.inr (hammingWeight_le x)
  refine IsNeighborPercolatingSet.of_chain C (d + r - 1) hC0 hCk fun j hj x hx ↦ ?_
  by_cases hj1 : j < r - 2
  · dsimp only [C] at hx ⊢
    rw [ite_eq_left_of (by omega : j + 1 ≤ r - 2)] at hx
    rw [ite_eq_left_of (by omega : j ≤ r - 2)]
    rcases hx with hxU | ⟨hlo, hhi⟩
    · exact Or.inl (Or.inl hxU)
    · by_cases hcur : r - 2 - j ≤ hammingWeight x
      · exact Or.inl (Or.inr ⟨hcur, hhi⟩)
      · right
        let Z : Finset (Fin d) := Finset.univ.filter fun i ↦ (x i).1 = 0
        have hZ_card : #Z = d - hammingWeight x := by
          have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun i : Fin d ↦ (x i).1 = 0)
          rw [Finset.card_univ, Fintype.card_fin] at hpart
          change #Z + hammingWeight x = d at hpart; omega
        let T := Z.image fun i ↦ Function.update x i ⟨1, by omega⟩
        have hT_card : #T = #Z := Finset.card_image_of_injOn (injOn_update_one hn x)
        refine le_trans (by omega : r ≤ #T) (card_image_le_ncard_neighbor_inter T ?_ ?_)
        · intro y hy
          obtain ⟨i, hiZ, rfl⟩ := Finset.mem_image.mp hy
          have hi0 : (x i).1 = 0 := (Finset.mem_filter.mp hiZ).2
          exact adj_uniformHammingGraph_update x i fun h ↦ by
            have := congrArg Fin.val h; simp [hi0] at this
        · intro y hy
          obtain ⟨i, hiZ, rfl⟩ := Finset.mem_image.mp hy
          have hi0 : (x i).1 = 0 := (Finset.mem_filter.mp hiZ).2
          have h1 : ((⟨1, by omega⟩ : Fin n).1 ≠ 0) := Nat.one_ne_zero
          have hwt_y := hammingWeight_update_of_eq_zero hi0 h1
          exact Or.inr (show r - 2 - j ≤ hammingWeight _ ∧ hammingWeight _ ≤ r - 2 by omega)
  · by_cases hj2 : j = r - 2
    · subst hj2
      dsimp only [C] at hx ⊢
      rw [ite_eq_right_of (by omega : ¬ r - 2 + 1 ≤ r - 2),
        ite_eq_left_of (by omega : r - 2 + 1 ≤ 2 * r - 2)] at hx
      rw [ite_eq_left_of (le_rfl : r - 2 ≤ r - 2), Nat.sub_self]
      rcases hx with (hxU | hx_lo) | ⟨hwt, hhigh⟩
      · exact Or.inl (Or.inl hxU)
      · exact Or.inl (Or.inr ⟨Nat.zero_le _, hx_lo⟩)
      · have hhigh0 : highWeight x = 0 := by omega
        right
        let B : Finset (Fin d) := Finset.univ.filter fun i ↦ (x i).1 ≠ 0
        obtain ⟨A, hA_mem, hBA⟩ := hF_cov B hwt
        let u : Fin d → Fin n := indicatorWord hn A
        let T₀ : Finset (Fin d → Fin n) := B.image fun i ↦ Function.update x i ⟨0, by omega⟩
        obtain ⟨hT₀_card, hT₀_props⟩ := zeroUpdate_set_props (by omega : 1 ≤ n) x
        have hu_not : u ∉ T₀ := fun hu_mem ↦ by
          have hwt_u : hammingWeight u = r :=
            (hammingWeight_indicatorWord hn A).trans (hF_card A hA_mem)
          have := (hT₀_props u hu_mem).2; omega
        let T := insert u T₀
        have hT_card : #T = r := by
          rw [Finset.card_insert_of_notMem hu_not, hT₀_card, hwt]; omega
        refine le_trans hT_card.ge (card_image_le_ncard_neighbor_inter T ?_ ?_)
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy₀
          · have hdiff_card : #(A \ B) = 1 := by
              rw [Finset.card_sdiff_of_subset hBA, hF_card A hA_mem]
              change r - hammingWeight x = 1; omega
            obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
            have hi₀_mem := Finset.mem_sdiff.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)
            have hx_lt2 : ∀ i, (x i).1 < 2 := fun i ↦ by
              by_contra hge
              have hpos : 0 < highWeight x := Finset.card_pos.mpr
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
              omega
            refine ⟨i₀, ?_, fun k hk ↦ ?_⟩
            · have hx0 : (x i₀).1 = 0 := by
                by_contra hne; exact hi₀_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              intro heq; have := congrArg Fin.val heq; simp [u, hi₀_mem.1, hx0] at this
            · have hk_not_diff : k ∉ A \ B := by rw [hi₀_eq, Finset.mem_singleton]; exact hk
              by_cases hkB : k ∈ B
              · have hkx_one : (x k).1 = 1 := by
                  have := (Finset.mem_filter.mp hkB).2; have := hx_lt2 k; omega
                exact Fin.ext (by simp [u, hBA hkB, hkx_one])
              · have hkA : k ∉ A := fun h ↦ hk_not_diff (Finset.mem_sdiff.mpr ⟨h, hkB⟩)
                have hkx0 : (x k).1 = 0 := by
                  by_contra hne; exact hkB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                exact Fin.ext (by simp [u, hkA, hkx0])
          · exact (hT₀_props y hy₀).1
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy₀
          · exact Or.inl ⟨A, hA_mem, rfl⟩
          · have := (hT₀_props y hy₀).2
            exact Or.inr (show 0 ≤ hammingWeight y ∧ hammingWeight y ≤ r - 2 by omega)
    · by_cases hj3 : j < 2 * r - 2
      · dsimp only [C] at hx ⊢
        rw [ite_eq_right_of (by omega : ¬ j + 1 ≤ r - 2),
          ite_eq_left_of (by omega : j + 1 ≤ 2 * r - 2)] at hx
        rw [ite_eq_right_of (by omega : ¬ j ≤ r - 2),
          ite_eq_left_of (by omega : j ≤ 2 * r - 2)]
        rcases hx with (hxU | hx_lo) | ⟨hwt, hhigh⟩
        · exact Or.inl (Or.inl (Or.inl hxU))
        · exact Or.inl (Or.inl (Or.inr hx_lo))
        · by_cases hhigh_prev : highWeight x ≤ j - (r - 1)
          · exact Or.inl (Or.inr ⟨hwt, hhigh_prev⟩)
          · right
            have hhigh_eq : highWeight x = j + 1 - (r - 1) := by omega
            obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < highWeight x)
            have hi₀_ge : 2 ≤ (x i₀).1 := (Finset.mem_filter.mp hi₀).2
            let B : Finset (Fin d) := Finset.univ.filter fun i ↦ (x i).1 ≠ 0
            let T₀ : Finset (Fin d → Fin n) := B.image fun i ↦ Function.update x i ⟨0, by omega⟩
            obtain ⟨hT₀_card, hT₀_props⟩ := zeroUpdate_set_props (by omega : 1 ≤ n) x
            let z : Fin d → Fin n := Function.update x i₀ ⟨1, by omega⟩
            have hwt_z : hammingWeight z = r - 1 := by
              rw [← hwt]; exact hammingWeight_update_of_ne_zero (by omega) Nat.one_ne_zero
            have hz_not : z ∉ T₀ := fun hz_mem ↦ by have := (hT₀_props z hz_mem).2; omega
            let T := insert z T₀
            have hT_card : #T = r := by
              rw [Finset.card_insert_of_notMem hz_not, hT₀_card, hwt]; omega
            refine le_trans hT_card.ge (card_image_le_ncard_neighbor_inter T ?_ ?_)
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy₀
              · exact adj_uniformHammingGraph_update x i₀ fun h ↦ by
                  have := congrArg Fin.val h; simp at this; omega
              · exact (hT₀_props y hy₀).1
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy₀
              · refine Or.inr ⟨hwt_z, ?_⟩
                have := highWeight_update_one hn hi₀_ge; dsimp only [z]; omega
              · have := (hT₀_props y hy₀).2
                exact Or.inl (Or.inr (show hammingWeight y ≤ r - 2 by omega))
      · dsimp only [C] at hx
        rw [ite_eq_right_of (by omega : ¬ j + 1 ≤ r - 2),
          ite_eq_right_of (by omega : ¬ j + 1 ≤ 2 * r - 2)] at hx
        have hprev_eq : C j = U ∪ {y | hammingWeight y ≤ r - 1 + (j - (2 * r - 2))} := by
          by_cases hjeq : j = 2 * r - 2
          · subst hjeq; dsimp only [C]
            rw [ite_eq_right_of (by omega : ¬ 2 * r - 2 ≤ r - 2),
              ite_eq_left_of (le_rfl : 2 * r - 2 ≤ 2 * r - 2), Nat.sub_self, add_zero]
            ext y; simp only [Set.mem_union, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
            · rintro ((hyU | hy_lo) | ⟨hwt_y, _⟩) <;>
                [exact Or.inl hyU; exact Or.inr (by omega); exact Or.inr (by omega)]
            · rintro (hyU | hy_le)
              · exact Or.inl (Or.inl hyU)
              · by_cases hy2 : hammingWeight y ≤ r - 2
                · exact Or.inl (Or.inr hy2)
                · exact Or.inr ⟨by omega, (highWeight_le_hammingWeight y).trans (by omega)⟩
          · dsimp only [C]
            rw [ite_eq_right_of (by omega : ¬ j ≤ r - 2),
              ite_eq_right_of (by omega : ¬ j ≤ 2 * r - 2)]
        rw [hprev_eq]
        rcases hx with hxU | hx_le
        · exact Or.inl (Or.inl hxU)
        · change hammingWeight x ≤ r - 1 + (j + 1 - (2 * r - 2)) at hx_le
          by_cases hx_prev : hammingWeight x ≤ r - 1 + (j - (2 * r - 2))
          · exact Or.inl (Or.inr hx_prev)
          · right
            have hwt_x : hammingWeight x = r - 1 + (j + 1 - (2 * r - 2)) := by omega
            let B : Finset (Fin d) := Finset.univ.filter fun i ↦ (x i).1 ≠ 0
            let T := B.image fun i ↦ Function.update x i ⟨0, by omega⟩
            obtain ⟨hT_card, hT_props⟩ := zeroUpdate_set_props (by omega : 1 ≤ n) x
            have hT_r : r ≤ #T := by dsimp only [T]; rw [hT_card]; omega
            refine le_trans hT_r (card_image_le_ncard_neighbor_inter T
              (fun y hy ↦ (hT_props y hy).1) fun y hy ↦ Or.inr ?_)
            have := (hT_props y hy).2
            change hammingWeight y ≤ r - 1 + (j - (2 * r - 2)); omega

/-- Covering-design upper bound on `m(K_n^d, r)` for `2 ≤ n`, `2 ≤ r`, and `2 * r ≤ d`. -/
theorem neighborBootstrapNumber_uniformHammingGraph_le_covering
    (n r d : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r) (hd : 2 * r ≤ d) :
    (uniformHammingGraph d n).neighborBootstrapNumber r ≤
      d.choose (r - 1) / r + 2 * d.choose (r - 2) + (n - 1) ^ (r - 2) * d.choose (r - 2) := by
  obtain ⟨F, hF_card, hF_cov, hF_le⟩ := exists_covering_family_le d r hr (by omega)
  let U : Set (Fin d → Fin n) := indicatorWord hn '' (F : Set (Finset (Fin d)))
  let W : Set (Fin d → Fin n) := {x : Fin d → Fin n | hammingWeight x = r - 2}
  have hperc := isNeighborPercolating_covering_union_weight n r d hn hr hd F hF_card hF_cov
  have hU_card : U.ncard ≤ d.choose (r - 1) / r + 2 * d.choose (r - 2) :=
    le_trans Set.ncard_image_le ((Set.ncard_coe_finset F).symm ▸ hF_le)
  have hW_eq :
      W = (TauCeti.hammingSphere (fun _ : Fin d ↦ (⟨0, by omega⟩ : Fin n)) (r - 2) :
        Set (Fin d → Fin n)) := by
    ext x; simp only [W, Set.mem_ofPred_eq, Finset.mem_coe, TauCeti.mem_hammingSphere,
      hammingWeight_eq_hammingDist_zero (by omega : 1 ≤ n) x]
  have hW_card : W.ncard = (n - 1) ^ (r - 2) * d.choose (r - 2) := by
    rw [hW_eq, Set.ncard_coe_finset, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
    simp only [Fintype.card_fin]; ring
  calc (uniformHammingGraph d n).neighborBootstrapNumber r
      ≤ (U ∪ W).ncard := neighborBootstrapNumber_le_ncard hperc
    _ ≤ U.ncard + W.ncard := Set.ncard_union_le U W
    _ ≤ d.choose (r - 1) / r + 2 * d.choose (r - 2) + (n - 1) ^ (r - 2) * d.choose (r - 2) := by
        omega

/-- For `r = 1` and `2 ≤ n`, a single vertex `{0}` is `1`-neighbor percolating on `K_n^d`,
giving `m(K_n^d, 1) ≤ 1`. -/
theorem neighborBootstrapNumber_uniformHammingGraph_one_le (n d : ℕ) (hn : 2 ≤ n) :
    (uniformHammingGraph d n).neighborBootstrapNumber 1 ≤ 1 := by
  let z₀ : Fin d → Fin n := fun _ ↦ ⟨0, by omega⟩
  let C : ℕ → Set (Fin d → Fin n) := fun j ↦ {x | hammingWeight x ≤ j}
  have hC0 : C 0 ⊆ ({z₀} : Set (Fin d → Fin n)) := fun x hx ↦ by
    rw [Set.mem_singleton_iff]; ext i
    have h0 : hammingWeight x = 0 := Nat.eq_zero_of_le_zero hx
    have hnot : i ∉ Finset.univ.filter fun j : Fin d ↦ (x j).1 ≠ 0 := by
      rw [hammingWeight_def, Finset.card_eq_zero] at h0; rw [h0]; exact Finset.notMem_empty i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hnot; exact hnot
  have hCd : C d = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ hammingWeight_le x
  have hperc :
      (uniformHammingGraph d n).IsNeighborPercolatingSet 1 ({z₀} : Set (Fin d → Fin n)) := by
    refine IsNeighborPercolatingSet.of_chain C d hC0 hCd fun j hj x hx ↦ ?_
    change hammingWeight x ≤ j + 1 at hx
    by_cases hx_le : hammingWeight x ≤ j
    · exact Or.inl hx_le
    · right
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < hammingWeight x)
      have hi_nz : (x i).1 ≠ 0 := (Finset.mem_filter.mp hi).2
      let y : Fin d → Fin n := Function.update x i ⟨0, by omega⟩
      have hadj : (uniformHammingGraph d n).Adj x y :=
        adj_uniformHammingGraph_update x i (fun h ↦ hi_nz (congrArg Fin.val h).symm)
      have hwt_y : hammingWeight y + 1 = hammingWeight x :=
        hammingWeight_update_zero (by omega : 1 ≤ n) hi_nz
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hadj, show hammingWeight y ≤ j by omega⟩
  simpa using neighborBootstrapNumber_le_ncard hperc

end PercolationConstruction

section Asymptotics

/-- **Asymptotics of neighbor bootstrap percolation on Hamming graphs**: for fixed `n ≥ 2` and
`r ≥ 1`, `m(K_n^d, r) / (d^{r-1} / r!) → 1` as `d → ∞`. -/
theorem tendsto_neighborBootstrapNumber_uniformHammingGraph
    (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    Tendsto
      (fun d : ℕ ↦
        ((uniformHammingGraph d n).neighborBootstrapNumber r : ℝ) /
          ((d : ℝ) ^ (r - 1) / (r ! : ℝ)))
      atTop (nhds 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd1
    have hlo : 1 ≤ (uniformHammingGraph d n).neighborBootstrapNumber 1 := by
      have h := choose_le_mul_neighborBootstrapNumber_uniformHammingGraph n 1 d hn le_rfl
        (Nat.mul_pos (by omega : 0 < n - 1) hd1)
      simpa using h
    have heq : (uniformHammingGraph d n).neighborBootstrapNumber 1 = 1 :=
      le_antisymm (neighborBootstrapNumber_uniformHammingGraph_one_le n d hn) hlo
    simp [heq]
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hfac1 : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
    let lower : ℕ → ℝ := fun d ↦
      (d.choose (r - 1) : ℝ) / ((d : ℝ) ^ (r - 1) / ((r - 1)! : ℝ))
    let errConst : ℝ := ((2 + (n - 1) ^ (r - 2) : ℕ) : ℝ) * (r ! : ℝ) / ((r - 2)! : ℝ)
    let upper : ℕ → ℝ := fun d ↦
      lower d + errConst *
        ((d.choose (r - 2) : ℝ) / ((d : ℝ) ^ (r - 2) / ((r - 2)! : ℝ))) * (d : ℝ)⁻¹
    have hlow_lim : Tendsto lower atTop (nhds 1) :=
      Real.tendsto_choose_div_pow_div_factorial (r - 1)
    have herr_lim :
        Tendsto (fun d : ℕ ↦ errConst *
          ((d.choose (r - 2) : ℝ) / ((d : ℝ) ^ (r - 2) / ((r - 2)! : ℝ))) * (d : ℝ)⁻¹)
          atTop (nhds 0) := by
      simpa [mul_one, mul_zero] using
        ((tendsto_const_nhds.mul (Real.tendsto_choose_div_pow_div_factorial (r - 2))).mul
          tendsto_inv_atTop_nhds_zero_nat)
    have hup_lim : Tendsto upper atTop (nhds 1) := by simpa using hlow_lim.add herr_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 * r)] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hhi_bnd : r ≤ (n - 1) * d :=
        (by omega : r ≤ d).trans (Nat.le_mul_of_pos_left d (by omega))
      have hreal : (d.choose (r - 1) : ℝ) ≤
          (r : ℝ) * ((uniformHammingGraph d n).neighborBootstrapNumber r : ℝ) := by
        exact_mod_cast choose_le_mul_neighborBootstrapNumber_uniformHammingGraph n r d hn hr hhi_bnd
      have hden_pos : (0 : ℝ) < (d : ℝ) ^ (r - 1) / ((r - 1)! : ℝ) := by positivity
      have hden2_pos : (0 : ℝ) < (d : ℝ) ^ (r - 1) / (r ! : ℝ) := by positivity
      rw [show lower d = (d.choose (r - 1) : ℝ) / ((d : ℝ) ^ (r - 1) / ((r - 1)! : ℝ)) from rfl,
        div_le_div_iff₀ hden_pos hden2_pos]
      calc (d.choose (r - 1) : ℝ) * ((d : ℝ) ^ (r - 1) / (r ! : ℝ))
          ≤ ((r : ℝ) * ((uniformHammingGraph d n).neighborBootstrapNumber r : ℝ)) *
              ((d : ℝ) ^ (r - 1) / (r ! : ℝ)) := by gcongr
        _ = ((uniformHammingGraph d n).neighborBootstrapNumber r : ℝ) *
              ((d : ℝ) ^ (r - 1) / ((r - 1)! : ℝ)) := by rw [hfac1]; field_simp [hr_pos.ne']
    · filter_upwards [eventually_ge_atTop (2 * r)] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hnat := neighborBootstrapNumber_uniformHammingGraph_le_covering n r d hn hr2 hd
      have hdiv_real : ((d.choose (r - 1) / r : ℕ) : ℝ) ≤ (d.choose (r - 1) : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ hr_pos]; exact_mod_cast Nat.div_mul_le_self (d.choose (r - 1)) r
      have hreal : ((uniformHammingGraph d n).neighborBootstrapNumber r : ℝ) ≤
          (d.choose (r - 1) : ℝ) / (r : ℝ) +
            ((2 + (n - 1) ^ (r - 2) : ℕ) : ℝ) * (d.choose (r - 2) : ℝ) := by
        have hnat' : ((uniformHammingGraph d n).neighborBootstrapNumber r : ℝ) ≤
            ((d.choose (r - 1) / r : ℕ) : ℝ) +
              ((2 + (n - 1) ^ (r - 2) : ℕ) : ℝ) * (d.choose (r - 2) : ℝ) := by
          exact_mod_cast (show (uniformHammingGraph d n).neighborBootstrapNumber r ≤
            d.choose (r - 1) / r + (2 + (n - 1) ^ (r - 2)) * d.choose (r - 2) by nlinarith [hnat])
        linarith
      have hden_pos : (0 : ℝ) < (d : ℝ) ^ (r - 1) / (r ! : ℝ) := by positivity
      have hpow : (d : ℝ) ^ (r - 1) = (d : ℝ) ^ (r - 2) * (d : ℝ) := by
        rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      have hterm1 : ((d.choose (r - 1) : ℝ) / (r : ℝ)) / ((d : ℝ) ^ (r - 1) / (r ! : ℝ)) =
          lower d := by dsimp only [lower]; rw [hfac1]; field_simp [hr_pos.ne']
      have hterm2 :
          (((2 + (n - 1) ^ (r - 2) : ℕ) : ℝ) * (d.choose (r - 2) : ℝ)) /
              ((d : ℝ) ^ (r - 1) / (r ! : ℝ)) =
            errConst *
              ((d.choose (r - 2) : ℝ) / ((d : ℝ) ^ (r - 2) / ((r - 2)! : ℝ))) * (d : ℝ)⁻¹ := by
        dsimp only [errConst]; rw [hpow]
        have : ((r - 2)! : ℝ) ≠ 0 := by positivity
        have : (d : ℝ) ^ (r - 2) ≠ 0 := by positivity
        field_simp [hd_pos.ne']
      calc ((uniformHammingGraph d n).neighborBootstrapNumber r : ℝ) /
              ((d : ℝ) ^ (r - 1) / (r ! : ℝ))
          ≤ ((d.choose (r - 1) : ℝ) / (r : ℝ) +
              ((2 + (n - 1) ^ (r - 2) : ℕ) : ℝ) * (d.choose (r - 2) : ℝ)) /
              ((d : ℝ) ^ (r - 1) / (r ! : ℝ)) :=
            div_le_div_of_nonneg_right hreal hden_pos.le
        _ = upper d := by rw [add_div, hterm1, hterm2]

end Asymptotics

end Papers.arxiv_2403_05927
