module

/- Source paper attribution (adapted work):
   Adapted from: Raphael Steiner, "Fractional chromatic number vs. Hall ratio",
   arXiv:2411.16465 (v1), https://arxiv.org/abs/2411.16465 (Combinatorica,
   https://doi.org/10.1007/s00493-025-00164-0). Copyright (c) 2024 Raphael Steiner,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.FractionalColoring.HallRatio
public import Papers.arxiv_2411_16465.RandomBlockGraph
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Exponentially Decreasing Block Random Graphs and Hall Ratio Growth

This module formalizes Problem 1.2, Theorem 1.3, and Section 3 of Raphael Steiner,
*Fractional chromatic number vs. Hall ratio* (`arXiv:2411.16465v1`), under standard Lean axioms.

For the unbalanced block random graph $G_{\mathcal{B}}$ with $k(n) = \lfloor \log_3(n)/2 \rfloor$
exponentially shrinking parts $|B_i| = \lfloor n / 3^{i+1} \rfloor$, Claim 3.2 establishes that
with probability greater than $1/3$, no short consecutive union of blocks contains a small dense
subgraph. Together with the Caro–Wei independence number bound, Lemma 3.1 deduces that
$\rho(G_{\mathcal{B}}) \le 300 (\log \log n)^2$ with probability greater than $1/3$. Combining this
with the fractional chromatic number lower bound
$\chi_f(G_{\mathcal{B}}) \ge \Omega(\log n / \log \log n)$ yields Theorem 1.3:
$g(n) = \Omega(\log n / (\log \log n)^3)$ and $\lim_{n \to \infty} \log g(n) / \log \log n = 1$,
resolving Dvořák–Ossona de Mendez–Wu's Problem 1.2 up to lower-order factors.

## Main declarations

- **Caro–Wei / Turán bound**: `Papers.arxiv_2411_16465.mul_indepNum_ge_sq_card`.
- **Exponential block setup and sparsity (`arXiv:2411.16465v1`, Section 3, Claim 3.2)**:
  `Papers.arxiv_2411_16465.secThreeNumBlocks`, `Papers.arxiv_2411_16465.secThreeBlockSizes`,
  `Papers.arxiv_2411_16465.secThreeNextBlockSize`, `Papers.arxiv_2411_16465.secThreeBandFinsets`
  (and `_def` lemmas), `Papers.arxiv_2411_16465.HasSecThreeSparsity`,
  `Papers.arxiv_2411_16465.hasSecThreeSparsity_def`,
  `Papers.arxiv_2411_16465.eventually_lt_blockRandomMeasure_hasSecThreeSparsity`.
- **Hall ratio upper bound (`arXiv:2411.16465v1`, Section 3, Lemma 3.1)**:
  `Papers.arxiv_2411_16465.hallRatio_le_of_hasSecThreeSparsity`,
  `Papers.arxiv_2411_16465.eventually_lt_blockRandomMeasure_hallRatio_le`.
- **Maximum fractional-to-Hall ratio and asymptotic growth (Problem 1.2, Theorem 1.3)**:
  `Papers.arxiv_2411_16465.maxFractionalHallRatio`,
  `Papers.arxiv_2411_16465.maxFractionalHallRatio_def`,
  `Papers.arxiv_2411_16465.div_hallRatio_le_maxFractionalHallRatio`,
  `Papers.arxiv_2411_16465.maxFractionalHallRatio_le_one_add_log`,
  `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le`,
  `Papers.arxiv_2411_16465.exists_const_mul_log_div_cube_log_log_le_maxFractionalHallRatio`,
  `Papers.arxiv_2411_16465.tendsto_log_maxFractionalHallRatio_div_log_log`.
-/

@[expose] public section

namespace Papers.arxiv_2411_16465

open Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset Topology

/-! ### 1. Caro–Wei / Turán Independence Number Bound -/

section CaroWei

private lemma ncard_neighborSet_eq_degree {W : Type*} [Fintype W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (v : W) : (F.neighborSet v).ncard = F.degree v := by
  rw [Set.ncard_eq_toFinset_card', show (F.neighborSet v).toFinset = F.neighborFinset v by
    ext w; simp [SimpleGraph.mem_neighborFinset], F.card_neighborFinset_eq_degree]

private lemma caroWei_sum_inv_neighbor_ncard_le :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (F : SimpleGraph W),
      Fintype.card W = n →
      ∑ v : W, (1 : ℝ) / (((F.neighborSet v).ncard : ℝ) + 1) ≤ (F.indepNum : ℝ) := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ F hcard
    classical
    simp_rw [ncard_neighborSet_eq_degree]
    by_cases hn : n = 0
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard.trans hn); simp
    · have hne : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ Nat.pos_of_ne_zero hn)
      obtain ⟨v₀, _, hv₀_min⟩ :=
        Finset.exists_min_image Finset.univ (fun v : W ↦ F.degree v) Finset.univ_nonempty
      let closedNb : Finset W := insert v₀ (F.neighborFinset v₀)
      have hv₀_notMem : v₀ ∉ F.neighborFinset v₀ := F.notMem_neighborFinset_self v₀
      have hcard_closed : #closedNb = F.degree v₀ + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_notMem, F.card_neighborFinset_eq_degree]
      let rest : Finset W := Finset.univ \ closedNb
      have hcard_rest_add : #rest + #closedNb = n := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ closedNb), Finset.card_univ,
          hcard]
      let F' : SimpleGraph rest := F.induce (rest : Set W)
      have hind_succ : F'.indepNum + 1 ≤ F.indepNum := by
        obtain ⟨T, hT⟩ := F'.exists_isNIndepSet_indepNum
        let I : Finset W := insert v₀ (T.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hv₀_notMap : v₀ ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
            exists_and_right, exists_eq_right]
          rintro ⟨hx, _⟩; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self v₀ _)
        have hI_indep : F.IsIndepSet (I : Set W) := by
          intro a ha b hb hab hadj
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with ha0 | ha' <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hb0 | hb'
          · exact hab (ha0.trans hb0.symm)
          · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hb'
            rw [ha0] at hadj
            exact (Finset.mem_sdiff.mp x.2).2
              (Finset.mem_insert_of_mem ((F.mem_neighborFinset v₀ x.1).mpr hadj))
          · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha'
            rw [hb0] at hadj
            exact (Finset.mem_sdiff.mp x.2).2
              (Finset.mem_insert_of_mem ((F.mem_neighborFinset v₀ x.1).mpr hadj.symm))
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha'
            obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb'
            exact hT.isIndepSet hx hy (fun h ↦ hab (congrArg Subtype.val h)) hadj
        have hI_card : #I = F'.indepNum + 1 := by
          rw [Finset.card_insert_of_notMem hv₀_notMap, Finset.card_map, hT.card_eq]
        exact hI_card ▸ hI_indep.card_le_indepNum
      have hdeg_le : ∀ x : rest, F'.degree x ≤ F.degree x.1 := fun x ↦ by
        rw [← F'.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree]
        have hsub : (F'.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
            F.neighborFinset x.1 := fun y hy ↦ by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
          exact (F.mem_neighborFinset x.1 z.1).mpr ((F'.mem_neighborFinset x z).mp hz)
        exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
      have hih := ih #rest (by omega) F' (Fintype.card_coe rest)
      simp_rw [ncard_neighborSet_eq_degree] at hih
      have hrest_sum : ∑ w ∈ rest, (1 : ℝ) / ((F.degree w : ℝ) + 1) ≤ (F'.indepNum : ℝ) := by
        rw [← Finset.sum_coe_sort rest (fun w : W ↦ (1 : ℝ) / ((F.degree w : ℝ) + 1))]
        exact (Finset.sum_le_sum fun x _ ↦ one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (hdeg_le x))).trans hih
      have hclosed_sum : ∑ w ∈ closedNb, (1 : ℝ) / ((F.degree w : ℝ) + 1) ≤ 1 := by
        have hterm : ∀ w ∈ closedNb,
            (1 : ℝ) / ((F.degree w : ℝ) + 1) ≤ (1 : ℝ) / ((F.degree v₀ : ℝ) + 1) := fun w _ ↦
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.succ_le_succ (hv₀_min w (Finset.mem_univ w)))
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        rw [Finset.sum_const, hcard_closed, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_one_div_cancel (by positivity)
      have huniv : (Finset.univ : Finset W) = rest ∪ closedNb :=
        (Finset.sdiff_union_of_subset (Finset.subset_univ closedNb)).symm
      rw [huniv, Finset.sum_union Finset.sdiff_disjoint]
      have hind_real : (F'.indepNum : ℝ) + 1 ≤ (F.indepNum : ℝ) := by exact_mod_cast hind_succ
      linarith

/-- **Caro–Wei / Turán lower bound**: every finite simple graph `F` on vertex type `W` satisfies
`|W|^2 ≤ α(F) (2 |E(F)| + |W|)`. -/
theorem mul_indepNum_ge_sq_card {W : Type*} [Fintype W] (F : SimpleGraph W) :
    (Fintype.card W : ℝ) ^ 2 ≤
      (F.indepNum : ℝ) * (2 * (F.edgeSet.ncard : ℝ) + (Fintype.card W : ℝ)) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W)
    (fun w : W ↦ Real.sqrt ((F.degree w : ℝ) + 1))
    (fun w : W ↦ 1 / Real.sqrt ((F.degree w : ℝ) + 1))
  have hlhs : ∑ w : W, Real.sqrt ((F.degree w : ℝ) + 1) *
      (1 / Real.sqrt ((F.degree w : ℝ) + 1)) = (Fintype.card W : ℝ) := by
    have hc : ∀ w : W, Real.sqrt ((F.degree w : ℝ) + 1) *
        (1 / Real.sqrt ((F.degree w : ℝ) + 1)) = 1 := fun w ↦
      mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne'
    simp_rw [hc]; simp
  have hrhs₁ : ∑ w : W, Real.sqrt ((F.degree w : ℝ) + 1) ^ 2 =
      2 * (F.edgeSet.ncard : ℝ) + (Fintype.card W : ℝ) := by
    have hc : ∀ w : W, Real.sqrt ((F.degree w : ℝ) + 1) ^ 2 = (F.degree w : ℝ) + 1 := fun w ↦
      Real.sq_sqrt (by positivity)
    simp_rw [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hdeg : (∑ w : W, (F.degree w : ℝ)) = 2 * (F.edgeSet.ncard : ℝ) := by
      rw [← Nat.cast_sum, F.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat,
        ← Set.ncard_coe_finset, coe_edgeFinset]
    linarith
  have hrhs₂ : ∑ w : W, (1 / Real.sqrt ((F.degree w : ℝ) + 1)) ^ 2 =
      ∑ w : W, (1 : ℝ) / ((F.degree w : ℝ) + 1) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hlhs, hrhs₁, hrhs₂] at hcs
  have hcw := caroWei_sum_inv_neighbor_ncard_le (Fintype.card W) F rfl
  simp_rw [ncard_neighborSet_eq_degree] at hcw
  exact hcs.trans ((mul_le_mul_of_nonneg_left hcw (by positivity)).trans_eq (mul_comm _ _))

end CaroWei

/-! ### 2. Exponential Block Parameters and Sparsity Property -/

section SecThreeSetup

/-- Number of blocks $k(n) = \lfloor \log_3(n) / 2 \rfloor$ in the exponential block
construction. -/
noncomputable def secThreeNumBlocks (n : ℕ) : ℕ :=
  Nat.floor (Real.logb 3 (n : ℝ) / 2)

/-- Definitional characterization of `secThreeNumBlocks`. -/
theorem secThreeNumBlocks_def (n : ℕ) :
    secThreeNumBlocks n = Nat.floor (Real.logb 3 (n : ℝ) / 2) := rfl

/-- Prescribed size $\lfloor n / 3^{i+1} \rfloor$ of the `i`-th block (`0`-indexed). -/
noncomputable def secThreeBlockSizes (n : ℕ) (i : Fin (secThreeNumBlocks n)) : ℕ :=
  Nat.floor ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1))

/-- Definitional characterization of `secThreeBlockSizes`. -/
theorem secThreeBlockSizes_def (n : ℕ) (i : Fin (secThreeNumBlocks n)) :
    secThreeBlockSizes n i = Nat.floor ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1)) := rfl

/-- Prescribed size of the `(i + 1)`-st block (`0` when `i` is the last block). -/
noncomputable def secThreeNextBlockSize (n : ℕ) (i : Fin (secThreeNumBlocks n)) : ℕ :=
  if h : i.1 + 1 < secThreeNumBlocks n then secThreeBlockSizes n ⟨i.1 + 1, h⟩ else 0

/-- Definitional characterization of `secThreeNextBlockSize`. -/
theorem secThreeNextBlockSize_def (n : ℕ) (i : Fin (secThreeNumBlocks n)) :
    secThreeNextBlockSize n i =
      if h : i.1 + 1 < secThreeNumBlocks n then secThreeBlockSizes n ⟨i.1 + 1, h⟩ else 0 := rfl

/-- Dyadic band of block indices $\{\ell \mid i + 1 - 2^{j+1} \le \ell \le i - 2^j\}$
(`0`-indexed). -/
noncomputable def secThreeBandFinsets (n : ℕ) (i : Fin (secThreeNumBlocks n)) (j : ℕ) :
    Finset (Fin (secThreeNumBlocks n)) :=
  Finset.univ.filter fun ℓ ↦ i.1 + 1 - 2 ^ (j + 1) ≤ ℓ.1 ∧ ℓ.1 ≤ i.1 - 2 ^ j

/-- Definitional characterization of `secThreeBandFinsets`. -/
theorem secThreeBandFinsets_def (n : ℕ) (i : Fin (secThreeNumBlocks n)) (j : ℕ) :
    secThreeBandFinsets n i j =
      Finset.univ.filter fun ℓ ↦ i.1 + 1 - 2 ^ (j + 1) ≤ ℓ.1 ∧ ℓ.1 ≤ i.1 - 2 ^ j := rfl

/-- Sparsity property $\mathcal{A}$: for every block index $i$, dyadic scale $j$ with $2^j \le i$,
and integer $s \in (2 |B_{i+1}|, 2 |B_i|]$, no subgraph $H$ inside the band
$\bigcup_{\ell = i + 1 - 2^{j+1}}^{i - 2^j} B_\ell$ has $|V(H)| \le s$ and $|E(H)| \ge 3s$. -/
def HasSecThreeSparsity {α : Type*} {n : ℕ}
    (B : Fin (secThreeNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (G : SimpleGraph ↥(blockUnion B)) : Prop :=
  ∀ (i : Fin (secThreeNumBlocks n)) (j : ℕ), 2 ^ j ≤ i.1 →
    ∀ s : ℕ, 2 * secThreeNextBlockSize n i < s → s ≤ 2 * secThreeBlockSizes n i →
      ¬ ∃ H : G.Subgraph,
        H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j} ∧
        H.verts.ncard ≤ s ∧ 3 * s ≤ H.edgeSet.ncard

/-- Definitional characterization of `HasSecThreeSparsity`. -/
theorem hasSecThreeSparsity_def {α : Type*} {n : ℕ}
    (B : Fin (secThreeNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (G : SimpleGraph ↥(blockUnion B)) :
    HasSecThreeSparsity B hdisj G ↔
      ∀ (i : Fin (secThreeNumBlocks n)) (j : ℕ), 2 ^ j ≤ i.1 →
        ∀ s : ℕ, 2 * secThreeNextBlockSize n i < s → s ≤ 2 * secThreeBlockSizes n i →
          ¬ ∃ H : G.Subgraph,
            H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j} ∧
            H.verts.ncard ≤ s ∧ 3 * s ≤ H.edgeSet.ncard := Iff.rfl

private lemma secThreeBlockSizes_antitone (n : ℕ) : Antitone (secThreeBlockSizes n) :=
  fun _ _ hij ↦ by
    rw [secThreeBlockSizes_def, secThreeBlockSizes_def]
    exact Nat.floor_mono (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hij)))

private lemma secThreeBlockSizes_le_div (n : ℕ) (i : Fin (secThreeNumBlocks n)) :
    (secThreeBlockSizes n i : ℝ) ≤ (n : ℝ) / (3 : ℝ) ^ (i.1 + 1) := by
  rw [secThreeBlockSizes_def]; exact Nat.floor_le (by positivity)

private lemma pow_three_succ_le_sqrt {n : ℕ} (hn : 1 ≤ n) (i : Fin (secThreeNumBlocks n)) :
    (3 : ℝ) ^ (i.1 + 1) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hi_le_k : ((i.1 + 1 : ℕ) : ℝ) ≤ Real.logb 3 (n : ℝ) / 2 :=
    (Nat.le_floor_iff (div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
      (by norm_num))).mp i.2
  have hmul : ((i.1 + 1 : ℕ) : ℝ) * Real.log 3 ≤ Real.log (n : ℝ) / 2 := by
    rw [Real.logb] at hi_le_k
    have h1 := mul_le_mul_of_nonneg_right hi_le_k hlog3_pos.le
    have hrew : Real.log (n : ℝ) / Real.log 3 / 2 * Real.log 3 = Real.log (n : ℝ) / 2 := by
      field_simp [hlog3_pos.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
  rwa [show Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; congr 1; ring] at hexp

private lemma sqrt_le_div_pow_three {n : ℕ} (hn : 1 ≤ n) (i : Fin (secThreeNumBlocks n)) :
    Real.sqrt (n : ℝ) ≤ (n : ℝ) / (3 : ℝ) ^ (i.1 + 1) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  calc
    Real.sqrt (n : ℝ) = (n : ℝ) / Real.sqrt (n : ℝ) := by
      rw [eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt hn_nonneg]
    _ ≤ (n : ℝ) / (3 : ℝ) ^ (i.1 + 1) :=
      div_le_div_of_nonneg_left hn_nonneg (by positivity) (pow_three_succ_le_sqrt hn i)

private lemma ninety_nine_div_hundred_mul_le_secThreeBlockSizes {n : ℕ} (hn : 10000 ≤ n)
    (i : Fin (secThreeNumBlocks n)) :
    (99 / 100 : ℝ) * ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1)) ≤ (secThreeBlockSizes n i : ℝ) := by
  have h100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hge100 : (100 : ℝ) ≤ (n : ℝ) / (3 : ℝ) ^ (i.1 + 1) :=
    h100.trans (sqrt_le_div_pow_three (by omega) i)
  rw [secThreeBlockSizes_def]
  linarith [Nat.sub_one_lt_floor ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1))]

private lemma secThreeBlockSizes_pos {n : ℕ} (hn : 10000 ≤ n) (i : Fin (secThreeNumBlocks n)) :
    0 < secThreeBlockSizes n i := by
  have h := ninety_nine_div_hundred_mul_le_secThreeBlockSizes hn i
  have hpos : (0 : ℝ) < (secThreeBlockSizes n i : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) / (3 : ℝ) ^ (i.1 + 1) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    linarith
  exact_mod_cast hpos

private lemma geom_range_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact div_nonneg zero_le_one h1r.le
  | succ m ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hpow : ∑ k ∈ Finset.range m, r ^ (k + 1) = r * ∑ k ∈ Finset.range m, r ^ k := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_left ih hr0
    have hrew : r * (1 / (1 - r)) + 1 = 1 / (1 - r) := by field_simp [h1r.ne']; ring
    linarith

private lemma geom_third_sum_le (m : ℕ) :
    ∑ r ∈ Finset.range m, (1 / 3 : ℝ) ^ r ≤ 3 / 2 :=
  (geom_range_sum_le (by norm_num) (by norm_num) m).trans_eq (by norm_num)

private lemma secThreeNextBlockSize_of_lt {n : ℕ} {i : Fin (secThreeNumBlocks n)}
    (h : i.1 + 1 < secThreeNumBlocks n) :
    secThreeNextBlockSize n i = secThreeBlockSizes n ⟨i.1 + 1, h⟩ := by
  rw [secThreeNextBlockSize_def]; split_ifs; rfl

private lemma secThreeNextBlockSize_of_not_lt {n : ℕ} {i : Fin (secThreeNumBlocks n)}
    (h : ¬ i.1 + 1 < secThreeNumBlocks n) :
    secThreeNextBlockSize n i = 0 := by
  rw [secThreeNextBlockSize_def]; split_ifs; rfl

private lemma sum_secThreeBlockSizes_le_half {α : Type*} {n : ℕ}
    (B : Fin (secThreeNumBlocks n) → Finset α)
    (hB : ∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i) :
    (∑ i : Fin (secThreeNumBlocks n), (#(B i) : ℝ)) ≤ (n : ℝ) / 2 := by
  let k := secThreeNumBlocks n
  calc
    ∑ i : Fin k, (#(B i) : ℝ)
        ≤ ∑ i : Fin k, (n : ℝ) / (3 : ℝ) ^ (i.1 + 1) :=
      Finset.sum_le_sum fun i _ ↦ by rw [hB i]; exact secThreeBlockSizes_le_div n i
    _ = ∑ r ∈ Finset.range k, ((n : ℝ) / 3) * (1 / 3 : ℝ) ^ r := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (n : ℝ) / (3 : ℝ) ^ (r + 1)) k]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ', one_div, inv_pow]; ring
    _ = ((n : ℝ) / 3) * ∑ r ∈ Finset.range k, (1 / 3 : ℝ) ^ r := by rw [← Finset.mul_sum]
    _ ≤ ((n : ℝ) / 3) * (3 / 2) := mul_le_mul_of_nonneg_left (geom_third_sum_le k) (by positivity)
    _ = (n : ℝ) / 2 := by ring

private lemma sum_tail_secThreeBlockSizes_le {n : ℕ} (hn : 10000 ≤ n)
    (i : Fin (secThreeNumBlocks n)) :
    (∑ ℓ ∈ Finset.univ.filter (i < ·), (secThreeBlockSizes n ℓ : ℝ)) ≤
      (50 / 33 : ℝ) * (secThreeNextBlockSize n i : ℝ) := by
  let k := secThreeNumBlocks n
  by_cases hi : i.1 + 1 < k
  · let inext : Fin k := ⟨i.1 + 1, hi⟩
    have hnext_eq : secThreeNextBlockSize n i = secThreeBlockSizes n inext :=
      secThreeNextBlockSize_of_lt hi
    have hdiv_le : (n : ℝ) / (3 : ℝ) ^ (i.1 + 2) ≤
        (100 / 99 : ℝ) * (secThreeNextBlockSize n i : ℝ) := by
      rw [hnext_eq]
      have h99 := ninety_nine_div_hundred_mul_le_secThreeBlockSizes hn inext
      dsimp only [inext] at h99; linarith
    have hbij : ∑ ℓ ∈ Finset.univ.filter (i < ·), (n : ℝ) / (3 : ℝ) ^ (ℓ.1 + 1) =
        ∑ r ∈ Finset.range (k - (i.1 + 1)), ((n : ℝ) / (3 : ℝ) ^ (i.1 + 2)) * (1 / 3 : ℝ) ^ r := by
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ.1 - (i.1 + 1))
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (by
          have := Fin.lt_def.mp (Finset.mem_filter.mp hℓ).2; have := ℓ.2; omega))
        (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hEq ↦ by
          have h1 := Fin.lt_def.mp (Finset.mem_filter.mp hℓ₁).2
          have h2 := Fin.lt_def.mp (Finset.mem_filter.mp hℓ₂).2
          exact Fin.ext (by omega))
        (fun r hr ↦ ⟨⟨i.1 + 1 + r, by have := Finset.mem_range.mp hr; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp only; omega)⟩,
          Nat.add_sub_cancel_left (i.1 + 1) r⟩)
        (fun ℓ hℓ ↦ by
          have h1 := Fin.lt_def.mp (Finset.mem_filter.mp hℓ).2
          have hpow : ℓ.1 + 1 = (i.1 + 2) + (ℓ.1 - (i.1 + 1)) := by omega
          rw [hpow, pow_add, one_div, inv_pow]; ring)
    calc
      ∑ ℓ ∈ Finset.univ.filter (i < ·), (secThreeBlockSizes n ℓ : ℝ)
          ≤ ∑ ℓ ∈ Finset.univ.filter (i < ·), (n : ℝ) / (3 : ℝ) ^ (ℓ.1 + 1) :=
        Finset.sum_le_sum fun ℓ _ ↦ secThreeBlockSizes_le_div n ℓ
      _ = ((n : ℝ) / (3 : ℝ) ^ (i.1 + 2)) *
          ∑ r ∈ Finset.range (k - (i.1 + 1)), (1 / 3 : ℝ) ^ r := by rw [hbij, ← Finset.mul_sum]
      _ ≤ ((n : ℝ) / (3 : ℝ) ^ (i.1 + 2)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (geom_third_sum_le _) (by positivity)
      _ ≤ ((100 / 99 : ℝ) * (secThreeNextBlockSize n i : ℝ)) * (3 / 2) :=
        mul_le_mul_of_nonneg_right hdiv_le (by norm_num)
      _ = (50 / 33 : ℝ) * (secThreeNextBlockSize n i : ℝ) := by ring
  · have hempty : Finset.univ.filter (i < ·) = ∅ := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      exact Fin.le_def.mpr (by have := ℓ.2; omega)
    rw [hempty, Finset.sum_empty, secThreeNextBlockSize_of_not_lt hi, Nat.cast_zero, mul_zero]

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset β) (f : β → Set α) :
    (⋃ b ∈ s, f b).ncard ≤ ∑ b ∈ s, (f b).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by ext x; simp
    rw [hunion, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_secThreeBand_le {α : Type*} {n : ℕ}
    (B : Fin (secThreeNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i)
    (i : Fin (secThreeNumBlocks n)) (j : ℕ) (hj : 2 ^ j ≤ i.1) :
    ({u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j}.ncard : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) * (3 : ℝ) ^ (2 ^ (j + 1)) / (3 : ℝ) ^ (i.1 + 1) := by
  let k := secThreeNumBlocks n
  let band := secThreeBandFinsets n i j
  have hpart : {u : ↥(blockUnion B) | blockIndex hdisj u ∈ band} =
      ⋃ ℓ ∈ band, {u : ↥(blockUnion B) | blockIndex hdisj u = ℓ} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right']
  have hncard_le : ({u : ↥(blockUnion B) | blockIndex hdisj u ∈ band}.ncard : ℝ) ≤
      ∑ ℓ ∈ band, (secThreeBlockSizes n ℓ : ℝ) := by
    have h1 : {u : ↥(blockUnion B) | blockIndex hdisj u ∈ band}.ncard ≤
        ∑ ℓ ∈ band, {u : ↥(blockUnion B) | blockIndex hdisj u = ℓ}.ncard :=
      hpart ▸ ncard_biUnion_finset_le band _
    have h1r : ({u : ↥(blockUnion B) | blockIndex hdisj u ∈ band}.ncard : ℝ) ≤
        ∑ ℓ ∈ band, ({u : ↥(blockUnion B) | blockIndex hdisj u = ℓ}.ncard : ℝ) := by
      exact_mod_cast h1
    exact h1r.trans_eq (Finset.sum_congr rfl fun ℓ _ ↦ by rw [ncard_blockIndex_eq hdisj ℓ, hB ℓ])
  let a : ℕ := i.1 + 1 - 2 ^ (j + 1)
  let b : ℕ := i.1 - 2 ^ j
  have hab : a ≤ b := by
    have h1le : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    dsimp only [a, b]; rw [h2j]; omega
  have hinj : Set.InjOn (fun ℓ : Fin k ↦ ℓ.1 - a) (band : Set (Fin k)) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hEq
    have hf₁ := (Finset.mem_filter.mp hℓ₁).2; have hf₂ := (Finset.mem_filter.mp hℓ₂).2
    exact Fin.ext (by dsimp only [a] at hf₁ hf₂ hEq; omega)
  have himg_sub : band.image (fun ℓ : Fin k ↦ ℓ.1 - a) ⊆ Finset.range (b - a + 1) := by
    intro r hr; obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hr
    have hf := (Finset.mem_filter.mp hℓ).2
    exact Finset.mem_range.mpr (by dsimp only [a, b] at hf ⊢; omega)
  have hsum_le : ∑ ℓ ∈ band, (secThreeBlockSizes n ℓ : ℝ) ≤
      (3 / 2 : ℝ) * ((n : ℝ) / (3 : ℝ) ^ (a + 1)) := by
    have hbij : ∑ ℓ ∈ band, (n : ℝ) / (3 : ℝ) ^ (ℓ.1 + 1) ≤
        ∑ r ∈ Finset.range (b - a + 1), ((n : ℝ) / (3 : ℝ) ^ (a + 1)) * (1 / 3 : ℝ) ^ r := by
      have hcongr : ∑ ℓ ∈ band, (n : ℝ) / (3 : ℝ) ^ (ℓ.1 + 1) =
          ∑ ℓ ∈ band, ((n : ℝ) / (3 : ℝ) ^ (a + 1)) * (1 / 3 : ℝ) ^ (ℓ.1 - a) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by
          have hf := (Finset.mem_filter.mp hℓ).2
          have hpow : ℓ.1 + 1 = (a + 1) + (ℓ.1 - a) := by dsimp only [a] at hf ⊢; omega
          rw [hpow, pow_add, one_div, inv_pow]; ring
      rw [hcongr,
        ← Finset.sum_image (g := fun ℓ : Fin k ↦ ℓ.1 - a)
          (f := fun r : ℕ ↦ ((n : ℝ) / (3 : ℝ) ^ (a + 1)) * (1 / 3 : ℝ) ^ r) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
    calc
      ∑ ℓ ∈ band, (secThreeBlockSizes n ℓ : ℝ)
          ≤ ∑ ℓ ∈ band, (n : ℝ) / (3 : ℝ) ^ (ℓ.1 + 1) :=
        Finset.sum_le_sum fun ℓ _ ↦ secThreeBlockSizes_le_div n ℓ
      _ ≤ ((n : ℝ) / (3 : ℝ) ^ (a + 1)) * ∑ r ∈ Finset.range (b - a + 1), (1 / 3 : ℝ) ^ r := by
        rw [Finset.mul_sum]; exact hbij
      _ ≤ ((n : ℝ) / (3 : ℝ) ^ (a + 1)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (geom_third_sum_le _) (by positivity)
      _ = (3 / 2 : ℝ) * ((n : ℝ) / (3 : ℝ) ^ (a + 1)) := by ring
  have hexp_ineq : i.1 + 1 ≤ a + 2 ^ (j + 1) := by dsimp only [a]; omega
  have hpow_le : (3 : ℝ) ^ (i.1 + 1) ≤ (3 : ℝ) ^ (a + 2 ^ (j + 1)) :=
    pow_le_pow_right₀ (by norm_num) hexp_ineq
  calc
    ({u : ↥(blockUnion B) | blockIndex hdisj u ∈ band}.ncard : ℝ)
        ≤ (3 / 2 : ℝ) * ((n : ℝ) / (3 : ℝ) ^ (a + 1)) := hncard_le.trans hsum_le
    _ = (1 / 2 : ℝ) * (n : ℝ) * (3 : ℝ) ^ (2 ^ (j + 1)) / (3 : ℝ) ^ (a + 2 ^ (j + 1)) := by
      rw [pow_add, pow_succ]; field_simp; ring
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) * (3 : ℝ) ^ (2 ^ (j + 1)) / (3 : ℝ) ^ (i.1 + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le

private lemma le_ncard_secThreeBand {α : Type*} {n : ℕ} (hn : 10000 ≤ n)
    (B : Fin (secThreeNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i)
    (i : Fin (secThreeNumBlocks n)) (j : ℕ) (hj : 2 ^ j ≤ i.1)
    {s : ℕ} (hs : s ≤ 2 * secThreeBlockSizes n i) :
    s ≤ {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j}.ncard := by
  let m : Fin (secThreeNumBlocks n) := ⟨i.1 - 2 ^ j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  have hm_mem : m ∈ secThreeBandFinsets n i j := by
    rw [secThreeBandFinsets_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ m, ?_, le_rfl⟩
    have h1le : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    dsimp only [m]; rw [h2j]; omega
  have hsub : {u : ↥(blockUnion B) | blockIndex hdisj u = m} ⊆
      {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j} := fun _ hu ↦ by
    rw [Set.mem_ofPred_eq] at hu ⊢; rwa [hu]
  have hm_ncard : {u : ↥(blockUnion B) | blockIndex hdisj u = m}.ncard =
      secThreeBlockSizes n m := by
    rw [ncard_blockIndex_eq hdisj m, hB m]
  have h1le2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hm_succ_le : m.1 + 1 ≤ i.1 := by dsimp only [m]; omega
  have hpow_le : (3 : ℝ) ^ (m.1 + 1) ≤ (3 : ℝ) ^ i.1 := pow_le_pow_right₀ (by norm_num) hm_succ_le
  have hBm_ge := ninety_nine_div_hundred_mul_le_secThreeBlockSizes hn m
  have hBi_le := secThreeBlockSizes_le_div n i
  have h3pow : (3 : ℝ) ^ (i.1 + 1) = 3 * (3 : ℝ) ^ i.1 := by rw [pow_succ]; ring
  have hs_real : (s : ℝ) ≤ (secThreeBlockSizes n m : ℝ) := by
    have hs1 : (s : ℝ) ≤ 2 * (secThreeBlockSizes n i : ℝ) := by exact_mod_cast hs
    have hdiv : (n : ℝ) / (3 : ℝ) ^ i.1 ≤ (n : ℝ) / (3 : ℝ) ^ (m.1 + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hpow_le
    rw [h3pow] at hBi_le
    have hnn : (0 : ℝ) ≤ (n : ℝ) / (3 : ℝ) ^ i.1 := by positivity
    linarith [show (n : ℝ) / (3 * (3 : ℝ) ^ i.1) = (1 / 3 : ℝ) * ((n : ℝ) / (3 : ℝ) ^ i.1) by ring]
  have hs_le_m : s ≤ secThreeBlockSizes n m := by exact_mod_cast hs_real
  exact hs_le_m.trans (hm_ncard ▸ Set.ncard_le_ncard hsub (Set.toFinite _))

end SecThreeSetup

/-! ### 3. Sparsity Event Probability Bound (Claim 3.2) -/

section ClaimThreeTwo

private lemma exists_superset_ncard_eq {V : Type*} [Finite V] {A U : Set V}
    (hAU : A ⊆ U) {s : ℕ} (hAs : A.ncard ≤ s) (hsU : s ≤ U.ncard) :
    ∃ V' : Set V, A ⊆ V' ∧ V' ⊆ U ∧ V'.ncard = s := by
  classical
  let Afin : Finset V := (Set.toFinite A).toFinset
  let Ufin : Finset V := (Set.toFinite U).toFinset
  have hAfin_sub : Afin ⊆ Ufin := fun x hx ↦
    (Set.toFinite U).mem_toFinset.mpr (hAU ((Set.toFinite A).mem_toFinset.mp hx))
  have hAfin_card : #Afin ≤ s := by rwa [← Set.ncard_coe_finset, (Set.toFinite A).coe_toFinset]
  have hsU_card : s ≤ #Ufin := by rwa [← Set.ncard_coe_finset, (Set.toFinite U).coe_toFinset]
  obtain ⟨Bfin, hBfin⟩ := Finset.powersetCard_nonempty.mpr
    (show s - #Afin ≤ #(Ufin \ Afin) by rw [Finset.card_sdiff_of_subset hAfin_sub]; omega)
  obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.mp hBfin
  refine ⟨((Afin ∪ Bfin : Finset V) : Set V),
    fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.toFinite A).mem_toFinset.mpr hx)),
    fun x hx ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxA | hxB
      · exact (Set.toFinite U).mem_toFinset.mp (hAfin_sub hxA)
      · exact (Set.toFinite U).mem_toFinset.mp (Finset.mem_sdiff.mp (hBU hxB)).1, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ hxA hxB ↦ (Finset.mem_sdiff.mp (hBU hxB)).2 hxA), hBcard]
  omega

private lemma exists_exact_subgraph_of_le_ge {V : Type*} [Finite V] {G : SimpleGraph V}
    {U : Set V} {s : ℕ} (hsU : s ≤ U.ncard)
    (H : G.Subgraph) (hH_sub : H.verts ⊆ U) (hH_v : H.verts.ncard ≤ s)
    (hH_e : 3 * s ≤ H.edgeSet.ncard) :
    ∃ H' : G.Subgraph, H'.verts ⊆ U ∧ H'.verts.ncard = s ∧ H'.edgeSet.ncard = 3 * s := by
  obtain ⟨V', hHV', hV'U, hV'_card⟩ := exists_superset_ncard_eq hH_sub hH_v hsU
  obtain ⟨E', hE'_sub, hE'_card⟩ := Set.exists_subset_card_eq hH_e
  let H' : G.Subgraph :=
    { verts := V'
      Adj := fun u v ↦ s(u, v) ∈ E'
      adj_sub := fun hadj ↦ G.mem_edgeSet.mp (H.edgeSet_subset (hE'_sub hadj))
      edge_vert := fun hadj ↦ hHV' (H.mem_verts_of_mem_edge (hE'_sub hadj) (Sym2.mem_mk_left _ _))
      symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
  exact ⟨H', hV'U, hV'_card,
    (show H'.edgeSet = E' by ext e; induction e using Sym2.ind with | _ u v => rfl) ▸ hE'_card⟩

private lemma prob_exists_dense_band_subgraph_le {α : Type*} {n : ℕ} (hn : 10000 ≤ n)
    (B : Fin (secThreeNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i)
    (i : Fin (secThreeNumBlocks n)) (j : ℕ) (hj : 2 ^ j ≤ i.1)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * secThreeBlockSizes n i) :
    (blockRandomMeasure B hdisj).real
        {G : SimpleGraph ↥(blockUnion B) |
          ∃ H : G.Subgraph,
            H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j} ∧
            H.verts.ncard ≤ s ∧ 3 * s ≤ H.edgeSet.ncard} ≤
      (1 / 3 : ℝ) ^ (2 ^ j * s) := by
  let U : Set ↥(blockUnion B) :=
    {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j}
  let m : Fin (secThreeNumBlocks n) := ⟨i.1 - 2 ^ j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  have hanti : Antitone (fun r : Fin (secThreeNumBlocks n) ↦ #(B r)) := fun r₁ r₂ hr ↦ by
    dsimp only; rw [hB r₁, hB r₂]; exact secThreeBlockSizes_antitone n hr
  have hm_pos : 0 < #(B m) := by rw [hB m]; exact secThreeBlockSizes_pos hn m
  have hU_le_m : ∀ u ∈ U, blockIndex hdisj u ≤ m := fun u hu ↦ by
    change blockIndex hdisj u ∈ secThreeBandFinsets n i j at hu
    exact Fin.le_def.mpr (Finset.mem_filter.mp hu).2.2
  have hsU : s ≤ U.ncard := le_ncard_secThreeBand hn B hdisj hB i j hj hs2
  have hsub_ev : {G : SimpleGraph ↥(blockUnion B) |
      ∃ H : G.Subgraph, H.verts ⊆ U ∧ H.verts.ncard ≤ s ∧ 3 * s ≤ H.edgeSet.ncard} ⊆
      {G : SimpleGraph ↥(blockUnion B) |
        ∃ H : G.Subgraph, H.verts ⊆ U ∧ H.verts.ncard = s ∧ H.edgeSet.ncard = 3 * s} :=
    fun _ ⟨H, h1, h2, h3⟩ ↦ exists_exact_subgraph_of_le_ge hsU H h1 h2 h3
  have hub := (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
    (blockRandomMeasure_exists_subgraph_le B hdisj hanti hm_pos hU_le_m s (3 * s))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have h1 : (U.ncard.choose s : ℝ) ≤
      ((Real.exp 1 / 2) * (n : ℝ) * (3 : ℝ) ^ (2 ^ (j + 1)) /
        ((s : ℝ) * (3 : ℝ) ^ (i.1 + 1))) ^ s := by
    refine (nat_choose_le_exp_mul_div_pow hs1).trans (pow_le_pow_left₀ (by positivity) ?_ s)
    have hmul := mul_le_mul_of_nonneg_left (ncard_secThreeBand_le B hdisj hB i j hj)
      (Real.exp_pos 1).le
    exact (div_le_div_of_nonneg_right hmul hs_pos.le).trans_eq (by ring)
  have h2 : ((s.choose 2).choose (3 * s) : ℝ) ≤ (Real.exp 1 * (s : ℝ) / 6) ^ (3 * s) := by
    refine (nat_choose_le_exp_mul_div_pow (by omega : 1 ≤ 3 * s)).trans
      (pow_le_pow_left₀ (by positivity) ?_ (3 * s))
    have hch2_nat : 2 * s.choose 2 ≤ s ^ 2 := by
      rw [Nat.choose_two_right]
      have hdiv := Nat.div_mul_le_self (s * (s - 1)) 2
      have hsub : s * (s - 1) ≤ s ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left s (Nat.sub_le s 1)
      omega
    have hch2 : 2 * (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hch2_nat
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hexp_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hmul : Real.exp 1 * (2 * (s.choose 2 : ℝ)) ≤ Real.exp 1 * (s : ℝ) ^ 2 := by gcongr
    have hcast : ((3 * s : ℕ) : ℝ) = 3 * (s : ℝ) := by push_cast; ring
    rw [hcast]; linarith
  have h3 : (1 / (#(B m) : ℝ)) ^ (3 * s) ≤
      ((100 / 99 : ℝ) * (3 : ℝ) ^ (i.1 + 1) / ((n : ℝ) * (3 : ℝ) ^ (2 ^ j))) ^ (3 * s) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (3 * s)
    have hm_exp : m.1 + 1 + 2 ^ j = i.1 + 1 := by dsimp only [m]; omega
    have hpow_m : (3 : ℝ) ^ (i.1 + 1) = (3 : ℝ) ^ (m.1 + 1) * (3 : ℝ) ^ (2 ^ j) := by
      rw [← hm_exp, pow_add]
    have hBm_ge := ninety_nine_div_hundred_mul_le_secThreeBlockSizes hn m
    rw [hB m, one_div, inv_le_comm₀ (by exact_mod_cast secThreeBlockSizes_pos hn m) (by positivity),
      inv_div, hpow_m]
    have hrew : (n : ℝ) * (3 : ℝ) ^ (2 ^ j) /
        ((100 / 99 : ℝ) * ((3 : ℝ) ^ (m.1 + 1) * (3 : ℝ) ^ (2 ^ j))) =
        (99 / 100 : ℝ) * ((n : ℝ) / (3 : ℝ) ^ (m.1 + 1)) := by field_simp
    linarith
  let A : ℝ := (Real.exp 1 / 2) * (n : ℝ) * (3 : ℝ) ^ (2 ^ (j + 1)) /
    ((s : ℝ) * (3 : ℝ) ^ (i.1 + 1))
  let B' : ℝ := Real.exp 1 * (s : ℝ) / 6
  let C : ℝ := (100 / 99 : ℝ) * (3 : ℝ) ^ (i.1 + 1) / ((n : ℝ) * (3 : ℝ) ^ (2 ^ j))
  have hprod_le : (U.ncard.choose s : ℝ) * ((s.choose 2).choose (3 * s) : ℝ) *
      (1 / (#(B m) : ℝ)) ^ (3 * s) ≤ (A * (B' * C) ^ 3) ^ s := by
    calc
      (U.ncard.choose s : ℝ) * ((s.choose 2).choose (3 * s) : ℝ) *
          (1 / (#(B m) : ℝ)) ^ (3 * s)
          ≤ A ^ s * B' ^ (3 * s) * C ^ (3 * s) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
          h3 (by positivity) (by positivity)
      _ = A ^ s * (B' ^ 3) ^ s * (C ^ 3) ^ s := by rw [pow_mul, pow_mul]
      _ = (A * (B' * C) ^ 3) ^ s := by
        rw [mul_assoc (A ^ s), ← mul_pow (B' ^ 3) (C ^ 3) s, ← mul_pow B' C 3,
          ← mul_pow A ((B' * C) ^ 3) s]
  have hs_sq_le : (s : ℝ) ^ 2 * (3 : ℝ) ^ (2 * (i.1 + 1)) ≤ 4 * (n : ℝ) ^ 2 := by
    have hs_div : (s : ℝ) ≤ 2 * ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1)) := by
      have hs_c : (s : ℝ) ≤ 2 * (secThreeBlockSizes n i : ℝ) := by exact_mod_cast hs2
      linarith [secThreeBlockSizes_le_div n i]
    have hmul : (s : ℝ) * (3 : ℝ) ^ (i.1 + 1) ≤ 2 * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hs_div (show (0 : ℝ) ≤ (3 : ℝ) ^ (i.1 + 1) by positivity)
      have hrew : 2 * ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1)) * (3 : ℝ) ^ (i.1 + 1) = 2 * (n : ℝ) := by
        field_simp
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, ← pow_mul, mul_comm (i.1 + 1) 2, mul_pow] at hsq
    linarith
  have hconst_le : (Real.exp 1) ^ 4 / 108 * (100 / 99 : ℝ) ^ 3 ≤ 1 := by
    have hexp_lt : Real.exp 1 ≤ (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hpow4 : (Real.exp 1) ^ 4 ≤ (27183 / 10000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp_lt 4
    linarith [show (27183 / 10000 : ℝ) ^ 4 / 108 * (100 / 99 : ℝ) ^ 3 ≤ 1 by norm_num]
  have hbase_le : A * (B' * C) ^ 3 ≤ (1 / 3 : ℝ) ^ (2 ^ j) := by
    have hpow_j : (3 : ℝ) ^ (2 ^ (j + 1)) = (3 : ℝ) ^ (2 ^ j) * (3 : ℝ) ^ (2 ^ j) := by
      rw [← pow_add, ← two_mul, ← pow_succ']
    have hpow_i3 : ((3 : ℝ) ^ (i.1 + 1)) ^ 3 =
        (3 : ℝ) ^ (2 * (i.1 + 1)) * (3 : ℝ) ^ (i.1 + 1) := by
      rw [← pow_mul, mul_comm (i.1 + 1) 3,
        show 3 * (i.1 + 1) = 2 * (i.1 + 1) + (i.1 + 1) by omega, pow_add]
    have hid : A * (B' * C) ^ 3 = ((Real.exp 1) ^ 4 / 108 * (100 / 99 : ℝ) ^ 3) *
        ((s : ℝ) ^ 2 * (3 : ℝ) ^ (2 * (i.1 + 1)) / (4 * (n : ℝ) ^ 2)) * (1 / 3 : ℝ) ^ (2 ^ j) := by
      dsimp only [A, B', C]
      rw [mul_pow, div_pow, mul_pow, div_pow, mul_pow, one_div, inv_pow, hpow_j, hpow_i3]
      field_simp; ring
    rw [hid]
    have hs_frac_le : (s : ℝ) ^ 2 * (3 : ℝ) ^ (2 * (i.1 + 1)) / (4 * (n : ℝ) ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr hs_sq_le
    calc
      ((Real.exp 1) ^ 4 / 108 * (100 / 99 : ℝ) ^ 3) *
          ((s : ℝ) ^ 2 * (3 : ℝ) ^ (2 * (i.1 + 1)) / (4 * (n : ℝ) ^ 2)) *
          (1 / 3 : ℝ) ^ (2 ^ j)
          ≤ 1 * 1 * (1 / 3 : ℝ) ^ (2 ^ j) := by gcongr
      _ = (1 / 3 : ℝ) ^ (2 ^ j) := by ring
  refine hub.trans (hprod_le.trans ?_)
  exact (pow_le_pow_left₀ (by positivity) hbase_le s).trans_eq (pow_mul _ _ _).symm

private lemma sum_Icc_one_geom_le (S : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ s ∈ Finset.Icc 1 S, r ^ s ≤ r / (1 - r) := by
  have h1 : ∑ s ∈ Finset.Icc 1 S, r ^ s = ∑ t ∈ Finset.range S, r * r ^ t :=
    Finset.sum_bij (fun s _ ↦ s - 1)
      (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
      (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
        have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; omega)
      (fun t ht ↦ ⟨t + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega),
        Nat.add_sub_cancel t 1⟩)
      (fun s hs ↦ by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hs).1])
  rw [h1, ← Finset.mul_sum]
  have hg := geom_range_sum_le hr0 hr1 S
  rw [one_div] at hg
  exact mul_le_mul_of_nonneg_left hg hr0

private lemma sum_one_third_pow_two_pow_mul_le (S K : ℕ) :
    ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.range K, (1 / 3 : ℝ) ^ (2 ^ j * s) ≤ 41 / 64 := by
  rw [Finset.sum_comm]
  have hsplit : ∑ j ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ j * s) ≤
      (∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ 0 * s)) +
      (∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ 1 * s)) +
      ∑ j ∈ Finset.Ico 2 K, ∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ j * s) := by
    rcases K with _ | _ | K'
    · simp only [Finset.range_zero, Finset.sum_empty,
        Finset.Ico_eq_empty_of_le (Nat.zero_le 2), add_zero]
      positivity
    · have hemp : Finset.Ico 2 1 = ∅ := Finset.Ico_eq_empty (by omega)
      rw [Finset.range_add_one, Finset.range_zero, Finset.sum_insert (by simp),
        Finset.sum_empty, add_zero, hemp, Finset.sum_empty, add_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · have hdecomp : Finset.range (K' + 2) = insert 0 (insert 1 (Finset.Ico 2 (K' + 2))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdecomp, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  have h0 : ∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ 0 * s) ≤ 1 / 2 := by
    simp only [pow_zero, one_mul]
    exact (sum_Icc_one_geom_le S (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h1 : ∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ 1 * s) ≤ 1 / 8 := by
    have hc : ∀ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ 1 * s) = (1 / 9 : ℝ) ^ s := fun s _ ↦ by
      rw [pow_one, pow_mul]; norm_num
    rw [Finset.sum_congr rfl hc]
    exact (sum_Icc_one_geom_le S (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have h2 : ∑ j ∈ Finset.Ico 2 K, ∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ j * s) ≤ 1 / 64 := by
    have h2m : ∀ m : ℕ, 2 ≤ m → 2 * m ≤ 2 ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [pow_succ]
        have : 2 ≤ 2 ^ k := (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hk)
        linarith
    have hterm : ∀ j ∈ Finset.Ico 2 K, ∀ s ∈ Finset.Icc 1 S,
        (1 / 3 : ℝ) ^ (2 ^ j * s) ≤ (1 / 9 : ℝ) ^ j * (1 / 9 : ℝ) ^ (s - 1) := by
      intro j hj s hs
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have h4le : 4 ≤ 2 ^ j :=
        (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hj2)
      have hj_le_pow : 2 * j ≤ 2 ^ j := h2m j hj2
      have hexp : 2 * j + 2 * (s - 1) ≤ 2 ^ j * s := by
        have hmul_s : 2 ^ j * (s - 1) + 2 ^ j = 2 ^ j * s := by
          rw [← mul_add_one, Nat.sub_add_cancel hs1]
        have hmul_4 : 4 * (s - 1) ≤ 2 ^ j * (s - 1) := Nat.mul_le_mul_right (s - 1) h4le
        linarith
      calc
        (1 / 3 : ℝ) ^ (2 ^ j * s)
            ≤ (1 / 3 : ℝ) ^ (2 * j + 2 * (s - 1)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
        _ = (1 / 9 : ℝ) ^ j * (1 / 9 : ℝ) ^ (s - 1) := by rw [pow_add, pow_mul, pow_mul]; norm_num
    have hsum_j : ∑ j ∈ Finset.Ico 2 K, (1 / 9 : ℝ) ^ j ≤ 1 / 72 := by
      have hsub_j : Finset.Ico 2 K ⊆ Finset.Icc 2 (K + 2) := fun j hj ↦
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩
      have hbij : ∑ j ∈ Finset.Icc 2 (K + 2), (1 / 9 : ℝ) ^ j =
          ∑ r ∈ Finset.range (K + 1), (1 / 81 : ℝ) * (1 / 9 : ℝ) ^ r :=
        Finset.sum_bij (fun j _ ↦ j - 2)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
            have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
          (fun r hr ↦ ⟨r + 2, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega),
            Nat.add_sub_cancel r 2⟩)
          (fun j hj ↦ by
            have := Finset.mem_Icc.mp hj; rw [show j = 2 + (j - 2) by omega, pow_add]; norm_num)
      calc
        ∑ j ∈ Finset.Ico 2 K, (1 / 9 : ℝ) ^ j
            ≤ ∑ j ∈ Finset.Icc 2 (K + 2), (1 / 9 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_j (fun _ _ _ ↦ by positivity)
        _ = (1 / 81 : ℝ) * ∑ r ∈ Finset.range (K + 1), (1 / 9 : ℝ) ^ r := by
          rw [hbij, Finset.mul_sum]
        _ ≤ (1 / 81 : ℝ) * (9 / 8) := mul_le_mul_of_nonneg_left
          ((geom_range_sum_le (by norm_num) (by norm_num) (K + 1)).trans_eq (by norm_num))
          (by norm_num)
        _ = 1 / 72 := by norm_num
    have hsum_s : ∑ s ∈ Finset.Icc 1 S, (1 / 9 : ℝ) ^ (s - 1) ≤ 9 / 8 := by
      have hbij : ∑ s ∈ Finset.Icc 1 S, (1 / 9 : ℝ) ^ (s - 1) =
          ∑ r ∈ Finset.range S, (1 / 9 : ℝ) ^ r :=
        Finset.sum_bij (fun s _ ↦ s - 1)
          (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
          (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
            have := Finset.mem_Icc.mp hs₁; have := Finset.mem_Icc.mp hs₂; omega)
          (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega),
            Nat.add_sub_cancel r 1⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]; exact (geom_range_sum_le (by norm_num) (by norm_num) S).trans_eq (by norm_num)
    calc
      ∑ j ∈ Finset.Ico 2 K, ∑ s ∈ Finset.Icc 1 S, (1 / 3 : ℝ) ^ (2 ^ j * s)
          ≤ ∑ j ∈ Finset.Ico 2 K, ∑ s ∈ Finset.Icc 1 S, (1 / 9 : ℝ) ^ j * (1 / 9 : ℝ) ^ (s - 1) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun s hs ↦ hterm j hj s hs
      _ = (∑ j ∈ Finset.Ico 2 K, (1 / 9 : ℝ) ^ j) *
          ∑ s ∈ Finset.Icc 1 S, (1 / 9 : ℝ) ^ (s - 1) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (1 / 72 : ℝ) * (9 / 8) :=
        mul_le_mul hsum_j hsum_s (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
      _ = 1 / 64 := by norm_num
  linarith

private lemma unique_index_of_between_next_and_curr {n : ℕ}
    {i₁ i₂ : Fin (secThreeNumBlocks n)} {s : ℕ}
    (h1_lo : 2 * secThreeNextBlockSize n i₁ < s) (h1_hi : s ≤ 2 * secThreeBlockSizes n i₁)
    (h2_lo : 2 * secThreeNextBlockSize n i₂ < s) (h2_hi : s ≤ 2 * secThreeBlockSizes n i₂) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hi1 : i₁.1 < i₂.1 := Fin.lt_def.mp hlt
    have hsucc : i₁.1 + 1 < secThreeNumBlocks n := lt_of_le_of_lt hi1 i₂.2
    have hnext := secThreeNextBlockSize_of_lt hsucc
    have hle := secThreeBlockSizes_antitone n
      (show (⟨i₁.1 + 1, hsucc⟩ : Fin (secThreeNumBlocks n)) ≤ i₂ from
        Fin.le_def.mpr (Nat.succ_le_of_lt hi1))
    omega
  · rfl
  · have hi2 : i₂.1 < i₁.1 := Fin.lt_def.mp hgt
    have hsucc : i₂.1 + 1 < secThreeNumBlocks n := lt_of_le_of_lt hi2 i₁.2
    have hnext := secThreeNextBlockSize_of_lt hsucc
    have hle := secThreeBlockSizes_antitone n
      (show (⟨i₂.1 + 1, hsucc⟩ : Fin (secThreeNumBlocks n)) ≤ i₁ from
        Fin.le_def.mpr (Nat.succ_le_of_lt hi2))
    omega

/-- **Sparsity event lower bound**: for all sufficiently large `n` and any pairwise disjoint blocks
`B` of sizes `secThreeBlockSizes n`, the random block graph satisfies `HasSecThreeSparsity B hdisj`
with probability strictly greater than `1 / 3`. -/
theorem eventually_lt_blockRandomMeasure_hasSecThreeSparsity :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (B : Fin (secThreeNumBlocks n) → Finset ℕ) (hdisj : Pairwise (Disjoint on B)),
        (∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i) →
        (1 : ℝ) / 3 < (blockRandomMeasure B hdisj).real {G | HasSecThreeSparsity B hdisj G} := by
  filter_upwards [Filter.eventually_ge_atTop 10000] with n hn B hdisj hB
  let k := secThreeNumBlocks n
  let S_max : ℕ := 2 * n
  let triples : Finset (Fin k × ℕ × ℕ) :=
    (Finset.univ ×ˢ (Finset.range k ×ˢ Finset.Icc 1 S_max)).filter fun t ↦
      2 ^ t.2.1 ≤ t.1.1 ∧
      2 * secThreeNextBlockSize n t.1 < t.2.2 ∧ t.2.2 ≤ 2 * secThreeBlockSizes n t.1
  let badEv : (Fin k × ℕ × ℕ) → Set (SimpleGraph ↥(blockUnion B)) := fun t ↦
    {G : SimpleGraph ↥(blockUnion B) |
      ∃ H : G.Subgraph,
        H.verts ⊆ {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n t.1 t.2.1} ∧
        H.verts.ncard ≤ t.2.2 ∧ 3 * t.2.2 ≤ H.edgeSet.ncard}
  have hcompl_sub : {G : SimpleGraph ↥(blockUnion B) | HasSecThreeSparsity B hdisj G}ᶜ ⊆
      ⋃ t ∈ triples, badEv t := by
    intro G hG
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, hasSecThreeSparsity_def] at hG
    push Not at hG
    obtain ⟨i, j, hj, s, hs_lo, hs_hi, H, hH1, hH2, hH3⟩ := hG
    have hj_lt : j < k := lt_of_lt_of_le Nat.lt_two_pow_self (hj.trans (Nat.le_of_lt i.2))
    have hs1 : 1 ≤ s := by omega
    have hs_le_2n : s ≤ S_max := by
      have : secThreeBlockSizes n i ≤ n := by
        exact_mod_cast (secThreeBlockSizes_le_div n i).trans
          (div_le_self (Nat.cast_nonneg n) (one_le_pow₀ (by norm_num)))
      dsimp only [S_max]; omega
    exact Set.mem_iUnion₂.mpr ⟨(i, j, s),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt,
          Finset.mem_Icc.mpr ⟨hs1, hs_le_2n⟩⟩⟩, hj, hs_lo, hs_hi⟩, H, hH1, hH2, hH3⟩
  have hsum_triples : ∑ t ∈ triples, (blockRandomMeasure B hdisj).real (badEv t) ≤ 41 / 64 := by
    have hterm_le : ∀ t ∈ triples,
        (blockRandomMeasure B hdisj).real (badEv t) ≤ (1 / 3 : ℝ) ^ (2 ^ t.2.1 * t.2.2) :=
      fun t ht ↦ by
        have hf := Finset.mem_filter.mp ht
        have hs_mem := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hf.1).2).2
        exact prob_exists_dense_band_subgraph_le hn B hdisj hB t.1 t.2.1 hf.2.1 hs_mem.1 hf.2.2.2
    have hinj : Set.InjOn (fun t : Fin k × ℕ × ℕ ↦ (t.2.2, t.2.1))
        (triples : Set (Fin k × ℕ × ℕ)) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      have hf₁ := (Finset.mem_filter.mp ht₁).2; have hf₂ := (Finset.mem_filter.mp ht₂).2
      have hs_eq : t₁.2.2 = t₂.2.2 := (Prod.mk.inj hEq).1
      have hj_eq : t₁.2.1 = t₂.2.1 := (Prod.mk.inj hEq).2
      have hi_eq : t₁.1 = t₂.1 := unique_index_of_between_next_and_curr
        hf₁.2.1 hf₁.2.2 (hs_eq ▸ hf₂.2.1) (hs_eq ▸ hf₂.2.2)
      exact Prod.ext hi_eq (Prod.ext hj_eq hs_eq)
    have himg_sub : triples.image (fun t : Fin k × ℕ × ℕ ↦ (t.2.2, t.2.1)) ⊆
        Finset.Icc 1 S_max ×ˢ Finset.range k := by
      intro p hp; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      have hp' := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2
      exact Finset.mem_product.mpr ⟨hp'.2, hp'.1⟩
    calc
      ∑ t ∈ triples, (blockRandomMeasure B hdisj).real (badEv t)
          ≤ ∑ t ∈ triples, (1 / 3 : ℝ) ^ (2 ^ t.2.1 * t.2.2) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ p ∈ Finset.Icc 1 S_max ×ˢ Finset.range k, (1 / 3 : ℝ) ^ (2 ^ p.2 * p.1) := by
        rw [← Finset.sum_image (g := fun t : Fin k × ℕ × ℕ ↦ (t.2.2, t.2.1))
          (f := fun p : ℕ × ℕ ↦ (1 / 3 : ℝ) ^ (2 ^ p.2 * p.1)) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
      _ = ∑ s ∈ Finset.Icc 1 S_max, ∑ j ∈ Finset.range k, (1 / 3 : ℝ) ^ (2 ^ j * s) :=
        Finset.sum_product _ _ _
      _ ≤ 41 / 64 := sum_one_third_pow_two_pow_mul_le S_max k
  have hcompl_le : (blockRandomMeasure B hdisj).real
      {G : SimpleGraph ↥(blockUnion B) | HasSecThreeSparsity B hdisj G}ᶜ ≤ 41 / 64 :=
    ((measureReal_mono hcompl_sub (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)).trans hsum_triples
  have hcompl_eq := probReal_compl_eq_one_sub (μ := blockRandomMeasure B hdisj)
    (Set.toFinite {G : SimpleGraph ↥(blockUnion B) | HasSecThreeSparsity B hdisj G}).measurableSet
  linarith [hcompl_le, hcompl_eq]

end ClaimThreeTwo

/-! ### 4. Hall Ratio Upper Bound from Sparsity (Lemma 3.1) -/

section LemmaThreeOne

private lemma ncard_coe_edgeSet_eq {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  refine Set.ncard_congr (fun e _ ↦ Sym2.map Subtype.val e)
    (fun e he ↦ by induction e using Sym2.ind with | _ u v => exact he)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
    (fun e he ↦ ?_)
  induction e using Sym2.ind with | _ u v =>
  exact ⟨s(⟨u, H.edge_vert he⟩, ⟨v, H.edge_vert he.symm⟩), he, rfl⟩

private lemma eventually_secThree_asymptotics :
    ∀ᶠ n : ℕ in Filter.atTop,
      10000 ≤ n ∧ 1 ≤ secThreeNumBlocks n ∧
      (∀ i : Fin (secThreeNumBlocks n),
        (7623 / 64 : ℝ) * (((if i.1 = 0 then 0 else Nat.log 2 i.1 + 1) + 1 : ℕ) : ℝ) ^ 2 ≤
          300 * (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_ll : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp htend_log
  filter_upwards [Filter.eventually_ge_atTop 10000,
    htend_ll.eventually (Filter.eventually_ge_atTop (200 : ℝ))] with n hn hll200
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog3_gt1 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk_ge1 : 1 ≤ secThreeNumBlocks n := by
    rw [secThreeNumBlocks_def, Nat.le_floor_iff (div_nonneg
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))) (by norm_num))]
    have h9 : (3 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast (by omega : 9 ≤ n)
    have hlogb2 : (2 : ℝ) ≤ Real.logb 3 (n : ℝ) :=
      (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mpr h9
    linarith
  refine ⟨hn, hk_ge1, fun i ↦ ?_⟩
  let t : ℕ := if i.1 = 0 then 0 else Nat.log 2 i.1 + 1
  have ht_le : ((t + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) / (693 / 1000 : ℝ) + 2 := by
    by_cases hi0 : i.1 = 0
    · dsimp only [t]; rw [ite_eq_left hi0]; push_cast; linarith
    · dsimp only [t]; rw [ite_eq_right hi0]
      have hi_pos : (0 : ℝ) < (i.1 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hi0)
      have hi_le_logn : (i.1 : ℝ) ≤ Real.log (n : ℝ) := by
        have hi_lt_k : (i.1 : ℝ) ≤ (secThreeNumBlocks n : ℝ) := by exact_mod_cast i.2.le
        have hk_le : (secThreeNumBlocks n : ℝ) ≤ Real.logb 3 (n : ℝ) / 2 :=
          Nat.floor_le (div_nonneg
            (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))) (by norm_num))
        rw [Real.logb] at hk_le
        have hdiv_le : Real.log (n : ℝ) / Real.log 3 / 2 ≤ Real.log (n : ℝ) := by
          have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have hpow2 : (2 : ℝ) ^ (Nat.log 2 i.1) ≤ Real.log (n : ℝ) :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hi0 : (2 : ℝ) ^ (Nat.log 2 i.1) ≤ (i.1 : ℝ)).trans
          hi_le_logn
      have hlog_pow2 := Real.log_le_log (by positivity) hpow2
      rw [Real.log_pow] at hlog_pow2
      have h1 : ((Nat.log 2 i.1 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log 2 :=
        (le_div_iff₀ (by linarith)).mpr hlog_pow2
      have h2 := h1.trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hlog2_gt.le)
      push_cast; linarith
  have ht_mul : ((t + 1 : ℕ) : ℝ) ≤ (1000 / 693 + 1 / 100 : ℝ) * Real.log (Real.log (n : ℝ)) := by
    linarith
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht_mul 2)
    (show (0 : ℝ) ≤ 7623 / 64 by positivity)
  rw [mul_pow, ← mul_assoc] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-- **Deterministic Hall ratio bound under sparsity (Lemma 3.1)**: for all sufficiently large `n`,
any graph `G` on `↥(blockUnion B)` in which every block is independent and `HasSecThreeSparsity`
holds satisfies `G.hallRatio ≤ 300 (log log n)^2`. -/
theorem hallRatio_le_of_hasSecThreeSparsity {α : Type*} :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (B : Fin (secThreeNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B)),
        (∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i) →
        ∀ {G : SimpleGraph ↥(blockUnion B)},
          (∀ i : Fin (secThreeNumBlocks n),
            G.IsIndepSet {u : ↥(blockUnion B) | blockIndex hdisj u = i}) →
          HasSecThreeSparsity B hdisj G →
          G.hallRatio ≤ 300 * (Real.log (Real.log (n : ℝ))) ^ 2 := by
  filter_upwards [eventually_secThree_asymptotics] with n ⟨hn, hk_ge1, hasymp⟩ B hdisj hB G hind hsp
  classical
  let k := secThreeNumBlocks n
  refine G.hallRatio_le_of_forall_subgraph (by positivity) fun H hH ↦ ?_
  let s : ℕ := H.verts.ncard
  have hs_pos : 1 ≤ s := (Set.ncard_pos (Set.toFinite H.verts)).mpr hH
  have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  let i₀ : Fin k := ⟨0, hk_ge1⟩
  have hs_le_2B0 : s ≤ 2 * secThreeBlockSizes n i₀ := by
    have hs_le_card : (s : ℝ) ≤ (Fintype.card ↥(blockUnion B) : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ H.verts) Set.finite_univ).trans_eq
        ((Set.ncard_univ _).trans Nat.card_eq_fintype_card)
    rw [fintypeCard_blockUnion hdisj, Nat.cast_sum] at hs_le_card
    have hhalf := hs_le_card.trans (sum_secThreeBlockSizes_le_half B hB)
    have hB0_ge := ninety_nine_div_hundred_mul_le_secThreeBlockSizes hn i₀
    have hpow0 : (3 : ℝ) ^ (i₀.1 + 1) = 3 := by dsimp only [i₀]; norm_num
    rw [hpow0] at hB0_ge
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact_mod_cast (show (s : ℝ) ≤ 2 * (secThreeBlockSizes n i₀ : ℝ) by linarith)
  let candIdx : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ s ≤ 2 * secThreeBlockSizes n i
  have hcand_ne : candIdx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hs_le_2B0⟩⟩
  let i : Fin k := candIdx.max' hcand_ne
  have hi_upper : s ≤ 2 * secThreeBlockSizes n i :=
    (Finset.mem_filter.mp (Finset.max'_mem candIdx hcand_ne)).2
  have hi_lower : 2 * secThreeNextBlockSize n i < s := by
    by_cases hsucc : i.1 + 1 < k
    · rw [secThreeNextBlockSize_of_lt hsucc]
      let inext : Fin k := ⟨i.1 + 1, hsucc⟩
      by_contra hle
      have hmem : inext ∈ candIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ inext, not_lt.mp hle⟩
      have hle_max := Fin.le_def.mp (Finset.le_max' candIdx inext hmem)
      dsimp only [inext] at hle_max; omega
    · rw [secThreeNextBlockSize_of_not_lt hsucc]; omega
  let X : Set ↥(blockUnion B) := {u ∈ H.verts | blockIndex hdisj u ≤ i}
  have hX_lb : (8 / 33 : ℝ) * (s : ℝ) ≤ (X.ncard : ℝ) := by
    have hcov : H.verts ⊆ X ∪ ⋃ ℓ ∈ Finset.univ.filter (i < ·),
        {u : ↥(blockUnion B) | blockIndex hdisj u = ℓ} := fun u hu ↦ by
      by_cases hle : blockIndex hdisj u ≤ i
      · exact Or.inl ⟨hu, hle⟩
      · exact Or.inr (Set.mem_iUnion₂.mpr
          ⟨blockIndex hdisj u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hle⟩, rfl⟩)
    have hcard_cov : (s : ℝ) ≤ (X.ncard : ℝ) +
        ∑ ℓ ∈ Finset.univ.filter (i < ·), (secThreeBlockSizes n ℓ : ℝ) := by
      have h1r : (s : ℝ) ≤ (X.ncard : ℝ) +
          ∑ ℓ ∈ Finset.univ.filter (i < ·),
            ({u : ↥(blockUnion B) | blockIndex hdisj u = ℓ}.ncard : ℝ) := by
        exact_mod_cast ((Set.ncard_le_ncard hcov (Set.toFinite _)).trans
          (Set.ncard_union_le _ _)).trans (Nat.add_le_add_left (ncard_biUnion_finset_le _ _) _)
      refine h1r.trans_eq ?_
      congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [ncard_blockIndex_eq hdisj ℓ, hB ℓ]
    have htail := sum_tail_secThreeBlockSizes_le hn i
    have hnext_lt : (secThreeNextBlockSize n i : ℝ) ≤ (s : ℝ) / 2 := by
      have : 2 * (secThreeNextBlockSize n i : ℝ) ≤ (s : ℝ) := by exact_mod_cast hi_lower.le
      linarith
    linarith
  let t : ℕ := if i.1 = 0 then 0 else Nat.log 2 i.1 + 1
  let X_piece : ℕ → Set ↥(blockUnion B) := fun m ↦
    if m = 0 then {u ∈ X | blockIndex hdisj u = i}
    else {u ∈ X | blockIndex hdisj u ∈ secThreeBandFinsets n i (m - 1)}
  have hX_cover : X ⊆ ⋃ m ∈ Finset.range (t + 1), X_piece m := by
    intro u hu
    have hle_i : (blockIndex hdisj u).1 ≤ i.1 := Fin.le_def.mp hu.2
    rcases lt_or_eq_of_le hle_i with hlt | heq
    · have hi_ne0 : i.1 ≠ 0 := by omega
      have ht_eq : t = Nat.log 2 i.1 + 1 := by dsimp only [t]; rw [ite_eq_right hi_ne0]
      let d : ℕ := i.1 - (blockIndex hdisj u).1
      let j : ℕ := Nat.log 2 d
      have hd_pos : d ≠ 0 := by dsimp only [d]; omega
      have hj_pow_le : 2 ^ j ≤ d := Nat.pow_log_le_self 2 hd_pos
      have hd_lt_pow : d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
      have hj_le_log : j ≤ Nat.log 2 i.1 := Nat.log_mono_right (by dsimp only [d]; omega)
      refine Set.mem_iUnion₂.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [X_piece]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, secThreeBandFinsets_def, Set.mem_ofPred_eq]
      refine ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · dsimp only [d] at hd_lt_pow; omega
      · dsimp only [d] at hj_pow_le; omega
    · refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [X_piece]; rw [ite_eq_left rfl]; exact ⟨hu, Fin.ext heq⟩
  have hpiece_bound : ∀ m ∈ Finset.range (t + 1),
      ((X_piece m).ncard : ℝ) ^ 2 ≤ 7 * (s : ℝ) * (H.coe.indepNum : ℝ) := by
    intro m hm
    have hm_le_t : m ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hm0 : m = 0
    · have hsub_H : X_piece m ⊆ H.verts := fun u hu ↦ by
        dsimp only [X_piece] at hu; rw [ite_eq_left hm0] at hu; exact hu.1.1
      have hcard_le_s : ((X_piece m).ncard : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub_H (Set.toFinite H.verts)
      let T : Finset H.verts := Finset.univ.filter fun u : H.verts ↦ u.1 ∈ X_piece m
      have hT_ind : H.coe.IsIndepSet (T : Set H.verts) := by
        intro u hu v hv huv hadj
        have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
        have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        dsimp only [X_piece] at hu' hv'; rw [ite_eq_left hm0] at hu' hv'
        exact hind i hu'.2 hv'.2 (Subtype.coe_ne_coe.mpr huv) (H.adj_sub hadj)
      have hT_card : #T = (X_piece m).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_congr (fun u _ ↦ u.1)
          (fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, hsub_H hu⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩), rfl⟩)
      have hcard_le_ind : ((X_piece m).ncard : ℝ) ≤ (H.coe.indepNum : ℝ) := by
        exact_mod_cast hT_card ▸ hT_ind.card_le_indepNum
      have hsq_le : ((X_piece m).ncard : ℝ) ^ 2 ≤ (s : ℝ) * (H.coe.indepNum : ℝ) := by
        rw [sq]; exact mul_le_mul hcard_le_s hcard_le_ind (Nat.cast_nonneg _) hs_rpos.le
      linarith [show (0 : ℝ) ≤ (s : ℝ) * (H.coe.indepNum : ℝ) by positivity]
    · let j : ℕ := m - 1
      have hi_ne0 : i.1 ≠ 0 := fun h0 ↦ by
        dsimp only [t] at hm_le_t; rw [ite_eq_left h0] at hm_le_t; omega
      have hj_le_log : j ≤ Nat.log 2 i.1 := by
        dsimp only [t, j] at hm_le_t ⊢; rw [ite_eq_right hi_ne0] at hm_le_t; omega
      have hj_pow : 2 ^ j ≤ i.1 :=
        (Nat.pow_le_pow_right (by norm_num) hj_le_log).trans (Nat.pow_log_le_self 2 hi_ne0)
      have hpiece_eq : X_piece m = {u ∈ X | blockIndex hdisj u ∈ secThreeBandFinsets n i j} := by
        dsimp only [X_piece, j]; rw [ite_eq_right hm0]
      have hsub_H : X_piece m ⊆ H.verts := fun u hu ↦ by rw [hpiece_eq] at hu; exact hu.1.1
      have hsub_band : X_piece m ⊆
          {u : ↥(blockUnion B) | blockIndex hdisj u ∈ secThreeBandFinsets n i j} := fun u hu ↦ by
        rw [hpiece_eq] at hu; exact hu.2
      let H_j : G.Subgraph :=
        { verts := X_piece m
          Adj := fun u v ↦ u ∈ X_piece m ∧ v ∈ X_piece m ∧ H.Adj u v
          adj_sub := fun h ↦ H.adj_sub h.2.2
          edge_vert := fun h ↦ h.1
          symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, (H.adj_comm _ _).mp h.2.2⟩⟩ }
      have hHj_v_le : H_j.verts.ncard ≤ s := Set.ncard_le_ncard hsub_H (Set.toFinite H.verts)
      have hHj_e_lt : H_j.edgeSet.ncard < 3 * s := by
        by_contra hge
        exact hsp i j hj_pow s hi_lower hi_upper ⟨H_j, hsub_band, hHj_v_le, not_lt.mp hge⟩
      have hHj_ind_le : H_j.coe.indepNum ≤ H.coe.indepNum := by
        obtain ⟨T, hT⟩ := H_j.coe.exists_isNIndepSet_indepNum
        let emb : H_j.verts ↪ H.verts :=
          ⟨fun u ↦ ⟨u.1, hsub_H u.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        have hT'_ind : H.coe.IsIndepSet ((T.map emb : Finset H.verts) : Set H.verts) := by
          intro a ha b hb hab hadj
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
          exact hT.isIndepSet hx hy (fun h ↦ hab (congrArg emb h)) ⟨x.2, y.2, hadj⟩
        exact (Finset.card_map emb ▸ hT.card_eq) ▸ hT'_ind.card_le_indepNum
      have hcw := mul_indepNum_ge_sq_card H_j.coe
      rw [((Set.ncard_eq_toFinset_card' H_j.verts).trans (Set.toFinset_card H_j.verts)).symm,
        ncard_coe_edgeSet_eq] at hcw
      have h7s : 2 * (H_j.edgeSet.ncard : ℝ) + ((X_piece m).ncard : ℝ) ≤ 7 * (s : ℝ) := by
        have h1 : (H_j.edgeSet.ncard : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hHj_e_lt.le
        have h2 : ((X_piece m).ncard : ℝ) ≤ (s : ℝ) := by exact_mod_cast hHj_v_le
        linarith
      have hind_real : (H_j.coe.indepNum : ℝ) ≤ (H.coe.indepNum : ℝ) := by exact_mod_cast hHj_ind_le
      exact hcw.trans ((mul_le_mul hind_real h7s (by positivity) (Nat.cast_nonneg _)).trans_eq
        (by ring))
  have hX_le_sum : (X.ncard : ℝ) ≤ ∑ m ∈ Finset.range (t + 1), ((X_piece m).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hX_cover (Set.toFinite _)).trans
      (ncard_biUnion_finset_le (Finset.range (t + 1)) X_piece)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (t + 1))
    (f := fun m : ℕ ↦ ((X_piece m).ncard : ℝ))
  rw [Finset.card_range] at hcs
  have hsum_sq : ∑ m ∈ Finset.range (t + 1), ((X_piece m).ncard : ℝ) ^ 2 ≤
      ((t + 1 : ℕ) : ℝ) * (7 * (s : ℝ) * (H.coe.indepNum : ℝ)) :=
    (Finset.sum_le_sum hpiece_bound).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hX_sq : (64 / 1089 : ℝ) * (s : ℝ) ^ 2 ≤ (X.ncard : ℝ) ^ 2 := by
    linarith [pow_le_pow_left₀ (by positivity) hX_lb 2,
      show ((8 / 33 : ℝ) * (s : ℝ)) ^ 2 = (64 / 1089 : ℝ) * (s : ℝ) ^ 2 by ring]
  have hX_sum_sq : (X.ncard : ℝ) ^ 2 ≤
      ((t + 1 : ℕ) : ℝ) ^ 2 * (7 * (s : ℝ) * (H.coe.indepNum : ℝ)) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le_sum 2).trans (hcs.trans
      ((mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)).trans_eq (by ring)))
  have : Nonempty H.verts := hH.to_subtype
  have hind_pos : (0 : ℝ) < (H.coe.indepNum : ℝ) :=
    Nat.cast_pos.mpr H.coe.one_le_indepNum_of_nonempty
  have hratio_le : (s : ℝ) / (H.coe.indepNum : ℝ) ≤ (7623 / 64 : ℝ) * ((t + 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_le_iff₀ hind_pos]
    have h1 := hX_sq.trans hX_sum_sq
    have h2 : (s : ℝ) * ((64 / 1089 : ℝ) * (s : ℝ)) ≤
        (s : ℝ) * (((t + 1 : ℕ) : ℝ) ^ 2 * 7 * (H.coe.indepNum : ℝ)) := by linarith
    linarith [le_of_mul_le_mul_left h2 hs_rpos]
  exact hratio_le.trans (hasymp i)

/-- **Lemma 3.1**: for all sufficiently large `n` and any pairwise disjoint blocks `B` of sizes
`secThreeBlockSizes n`, the random block graph satisfies `G.hallRatio ≤ 300 (log log n)^2` with
probability strictly greater than `1 / 3`. -/
theorem eventually_lt_blockRandomMeasure_hallRatio_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (B : Fin (secThreeNumBlocks n) → Finset ℕ) (hdisj : Pairwise (Disjoint on B)),
        (∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i) →
        (1 : ℝ) / 3 < (blockRandomMeasure B hdisj).real
          {G : SimpleGraph ↥(blockUnion B) |
            G.hallRatio ≤ 300 * (Real.log (Real.log (n : ℝ))) ^ 2} := by
  filter_upwards [eventually_lt_blockRandomMeasure_hasSecThreeSparsity,
    hallRatio_le_of_hasSecThreeSparsity] with n hsp_prob hhall_det B hdisj hB
  let E_sp : Set (SimpleGraph ↥(blockUnion B)) := {G | HasSecThreeSparsity B hdisj G}
  let E_ind : Set (SimpleGraph ↥(blockUnion B)) :=
    {G | ∀ i : Fin (secThreeNumBlocks n),
      G.IsIndepSet {u : ↥(blockUnion B) | blockIndex hdisj u = i}}
  let E_hr : Set (SimpleGraph ↥(blockUnion B)) :=
    {G | G.hallRatio ≤ 300 * (Real.log (Real.log (n : ℝ))) ^ 2}
  have hsub : E_sp ∩ E_ind ⊆ E_hr := fun _ ⟨h1, h2⟩ ↦ hhall_det B hdisj hB h2 h1
  have hae : ∀ᵐ G ∂(blockRandomMeasure B hdisj), G ∈ E_ind :=
    ae_isIndepSet_block_blockRandomMeasure B hdisj
  have hcompl_zero : (blockRandomMeasure B hdisj).real E_indᶜ = 0 := by
    rw [measureReal_def, show E_indᶜ = {G | ¬ G ∈ E_ind} from rfl,
      ae_iff.mp hae, ENNReal.toReal_zero]
  have hcov : E_sp ⊆ (E_sp ∩ E_ind) ∪ E_indᶜ := fun G hG ↦ by
    by_cases hi : G ∈ E_ind
    · exact Or.inl ⟨hG, hi⟩
    · exact Or.inr hi
  have hsp_le : (blockRandomMeasure B hdisj).real E_sp ≤
      (blockRandomMeasure B hdisj).real (E_sp ∩ E_ind) := by
    linarith [(measureReal_mono hcov (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := blockRandomMeasure B hdisj) (E_sp ∩ E_ind) E_indᶜ)]
  exact (hsp_prob B hdisj hB).trans_le
    (hsp_le.trans (measureReal_mono hsub (measure_ne_top _ _)))

end LemmaThreeOne

/-! ### 5. Maximum Fractional-to-Hall Ratio (Problem 1.2) and Main Growth Theorem (Theorem 1.3) -/

section MainTheorem

/-- Maximum ratio `g(n) = max_{|V(G)| = n} χ_f(G) / ρ(G)` over `n`-vertex simple graphs
(`0` for `n = 0`). -/
noncomputable def maxFractionalHallRatio (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ G : SimpleGraph (Fin n), r = G.fractionalChromaticNumber / G.hallRatio}

/-- Definitional characterization of `maxFractionalHallRatio`. -/
theorem maxFractionalHallRatio_def (n : ℕ) :
    maxFractionalHallRatio n =
      sSup {r : ℝ | ∃ G : SimpleGraph (Fin n), r = G.fractionalChromaticNumber / G.hallRatio} :=
  rfl

private lemma bddAbove_maxFractionalHallRatio (n : ℕ) :
    BddAbove {r : ℝ |
      ∃ G : SimpleGraph (Fin n), r = G.fractionalChromaticNumber / G.hallRatio} := by
  by_cases hn : n = 0
  · subst hn; refine ⟨0, ?_⟩; rintro r ⟨G, rfl⟩; simp [G.fractionalChromaticNumber_of_isEmpty]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    refine ⟨1 + Real.log (n : ℝ), ?_⟩; rintro r ⟨G, rfl⟩
    refine (div_le_iff₀ (zero_lt_one.trans_le G.one_le_hallRatio)).mpr ?_
    simpa using G.fractionalChromaticNumber_le_one_add_log_mul_hallRatio

/-- Every finite simple graph `G` on `n` vertices satisfies `χ_f(G) / ρ(G) ≤ g(n)`. -/
theorem div_hallRatio_le_maxFractionalHallRatio {V : Type*} [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V) :
    G.fractionalChromaticNumber / G.hallRatio ≤ maxFractionalHallRatio n := by
  let e : Fin n ≃ V := (finCongr hcard.symm).trans (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin n) := G.comap e
  let iso : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  rw [show G.fractionalChromaticNumber / G.hallRatio =
      G'.fractionalChromaticNumber / G'.hallRatio by
    rw [iso.fractionalChromaticNumber_eq, iso.hallRatio_eq], maxFractionalHallRatio_def]
  exact le_csSup (bddAbove_maxFractionalHallRatio n) ⟨G', rfl⟩

/-- Upper bound `g(n) ≤ 1 + log n` for every `n ≥ 1`. -/
theorem maxFractionalHallRatio_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    maxFractionalHallRatio n ≤ 1 + Real.log (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [maxFractionalHallRatio_def]
  refine csSup_le ⟨_, ⊥, rfl⟩ ?_; rintro r ⟨G, rfl⟩
  refine (div_le_iff₀ (zero_lt_one.trans_le G.one_le_hallRatio)).mpr ?_
  simpa using G.fractionalChromaticNumber_le_one_add_log_mul_hallRatio

private lemma tendsto_secThreeNumBlocks :
    Filter.Tendsto secThreeNumBlocks Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.logb 3 (n : ℝ) / 2) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (2 * Real.log 3)⁻¹)
        Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
        (inv_pos.mpr (by positivity))
    refine h1.congr fun n ↦ ?_
    rw [Real.logb, div_div, div_eq_mul_inv, mul_comm (Real.log 3) 2]
  have hfl : Filter.Tendsto (fun x : ℝ ↦ Nat.floor x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  exact hfl.comp hlog

private lemma secThreeNumBlocks_le_secThreeBlockSizes (n : ℕ)
    (i : Fin (secThreeNumBlocks n)) :
    secThreeNumBlocks n ≤ secThreeBlockSizes n i := by
  by_cases hn9 : n < 9
  · have hk0 : secThreeNumBlocks n = 0 := by
      rw [secThreeNumBlocks_def, Nat.floor_eq_zero]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        have hlt9 : (n : ℝ) < (3 : ℝ) ^ (2 : ℝ) := by norm_num; exact_mod_cast hn9
        have hlogb_lt : Real.logb 3 (n : ℝ) < (2 : ℝ) :=
          (Real.logb_lt_iff_lt_rpow (by norm_num) hn_pos).mpr hlt9
        linarith
    exact Fin.elim0 (hk0 ▸ i)
  · have hn_ge9 : 9 ≤ n := not_lt.mp hn9
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog3_gt1 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
    let u : ℝ := Real.sqrt (n : ℝ)
    have hu_ge2 : 2 ≤ u := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ n))
    have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hk_le_u : (secThreeNumBlocks n : ℝ) ≤ u - 1 := by
      have hk_le : (secThreeNumBlocks n : ℝ) ≤ Real.logb 3 (n : ℝ) / 2 :=
        Nat.floor_le (div_nonneg
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))) (by norm_num))
      have hlog_eq : Real.logb 3 (n : ℝ) / 2 = Real.log u / Real.log 3 := by
        rw [Real.logb, ← hu_sq, Real.log_pow]; push_cast; ring
      have hdiv_le : Real.log u / Real.log 3 ≤ u - 1 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)]
      linarith [hlog_eq ▸ hk_le]
    have hsqrt_div := sqrt_le_div_pow_three (by omega : 1 ≤ n) i
    rw [secThreeBlockSizes_def]
    have hfl := Nat.sub_one_lt_floor ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1))
    exact_mod_cast (show (secThreeNumBlocks n : ℝ) ≤
      (Nat.floor ((n : ℝ) / (3 : ℝ) ^ (i.1 + 1)) : ℝ) by dsimp only [u] at hk_le_u; linarith)

private lemma eventually_secThree_params :
    ∀ᶠ n : ℕ in Filter.atTop,
      10000 ≤ n ∧ 3 ≤ secThreeNumBlocks n ∧
      Real.log (n : ℝ) / (300 * Real.log (Real.log (n : ℝ))) ≤
        (secThreeNumBlocks n : ℝ) / (10 * Real.log (secThreeNumBlocks n : ℝ)) := by
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 10000,
    tendsto_secThreeNumBlocks.eventually (Filter.eventually_ge_atTop 3),
    htend_log.eventually (Filter.eventually_ge_atTop (10 : ℝ))] with n hn hk3 hlog10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog3_gt1 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog3_lt : Real.log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]
  have hk_le_logn : (secThreeNumBlocks n : ℝ) ≤ Real.log (n : ℝ) := by
    have hk_le : (secThreeNumBlocks n : ℝ) ≤ Real.logb 3 (n : ℝ) / 2 :=
      Nat.floor_le (div_nonneg
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))) (by norm_num))
    rw [Real.logb, div_div] at hk_le
    refine hk_le.trans ?_; rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨hn, hk3, ?_⟩
  have hk_ge_quarter : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (secThreeNumBlocks n : ℝ) := by
    rw [secThreeNumBlocks_def]
    have hfl := Nat.sub_one_lt_floor (Real.logb 3 (n : ℝ) / 2)
    have hlogb_ge : (5 / 11 : ℝ) * Real.log (n : ℝ) ≤ Real.logb 3 (n : ℝ) / 2 := by
      rw [Real.logb, div_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hk3_r : (3 : ℝ) ≤ (secThreeNumBlocks n : ℝ) := by exact_mod_cast hk3
  have hlogk_pos : 0 < Real.log (secThreeNumBlocks n : ℝ) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) hk3_r)
  have hlogk_le : Real.log (secThreeNumBlocks n : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by positivity) hk_le_logn
  have hlogll_pos : 0 < Real.log (Real.log (n : ℝ)) := hlogk_pos.trans_le hlogk_le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    Real.log (n : ℝ) * (10 * Real.log (secThreeNumBlocks n : ℝ))
        ≤ Real.log (n : ℝ) * (10 * Real.log (Real.log (n : ℝ))) := by gcongr
    _ ≤ (4 * (secThreeNumBlocks n : ℝ)) * (75 * Real.log (Real.log (n : ℝ))) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = (secThreeNumBlocks n : ℝ) * (300 * Real.log (Real.log (n : ℝ))) := by ring

/-- **Theorem 1.3 (graph existence)**: there exists an absolute constant `C > 0` (explicitly
`C = 300`) such that for all sufficiently large `n`, there exists an `n`-vertex graph `G` with
`χ_f(G) ≥ log n / (C log log n)` and `ρ(G) ≤ C (log log n)^2`. -/
theorem exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : SimpleGraph (Fin n),
        Real.log (n : ℝ) / (C * Real.log (Real.log (n : ℝ))) ≤ G.fractionalChromaticNumber ∧
        G.hallRatio ≤ C * (Real.log (Real.log (n : ℝ))) ^ 2 := by
  refine ⟨300, by norm_num, ?_⟩
  let B_choice : ∀ n : ℕ, {B : Fin (secThreeNumBlocks n) → Finset ℕ //
      Pairwise (Disjoint on B) ∧
        ∀ i : Fin (secThreeNumBlocks n), #(B i) = secThreeBlockSizes n i} := fun n ↦
    let h := exists_pairwise_disjoint_finset_of_sizes (secThreeBlockSizes n)
    ⟨h.choose, h.choose_spec⟩
  have htend_chi := tendsto_blockRandomMeasure_fractionalChromaticNumber_gt
    tendsto_secThreeNumBlocks (fun n ↦ (B_choice n).1) (fun n ↦ (B_choice n).2.1)
    (fun n i j hij ↦ by
      dsimp only; have hBeq := (B_choice n).2.2
      rw [hBeq i, hBeq j]; exact secThreeBlockSizes_antitone n hij)
    (fun n i ↦ by
      have hBeq := (B_choice n).2.2
      rw [hBeq i]; exact secThreeNumBlocks_le_secThreeBlockSizes n i)
  filter_upwards [eventually_secThree_params,
    eventually_lt_blockRandomMeasure_hallRatio_le,
    htend_chi.eventually (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num))] with
    n ⟨hn, hk3, hchi_cmp⟩ hhr_prob hchi_prob
  let B := (B_choice n).1
  let hdisj := (B_choice n).2.1
  let hB := (B_choice n).2.2
  let k := secThreeNumBlocks n
  let E₁ : Set (SimpleGraph ↥(blockUnion B)) :=
    {G | (k : ℝ) / (10 * Real.log (k : ℝ)) < G.fractionalChromaticNumber}
  let E₂ : Set (SimpleGraph ↥(blockUnion B)) :=
    {G | G.hallRatio ≤ 300 * (Real.log (Real.log (n : ℝ))) ^ 2}
  have hinter_ne : (E₁ ∩ E₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj_ev : Disjoint E₁ E₂ := Set.disjoint_iff_inter_eq_empty.mpr hemp
    have huniv_le : (blockRandomMeasure B hdisj).real (E₁ ∪ E₂) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    rw [measureReal_union hdisj_ev (Set.toFinite E₂).measurableSet] at huniv_le
    have h1 := hchi_prob; have h2 := hhr_prob B hdisj hB; linarith
  obtain ⟨G₀, hG₀_chi, hG₀_hr⟩ := hinter_ne
  let m : ℕ := Fintype.card ↥(blockUnion B)
  have hm_le_n : m ≤ n := by
    have hcard_r : (m : ℝ) ≤ (n : ℝ) / 2 := by
      dsimp only [m]; rw [fintypeCard_blockUnion hdisj, Nat.cast_sum]
      exact sum_secThreeBlockSizes_le_half B hB
    have hmn : (m : ℝ) ≤ (n : ℝ) :=
      hcard_r.trans (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    exact_mod_cast hmn
  have hm_pos : 1 ≤ m := by
    dsimp only [m]; rw [fintypeCard_blockUnion hdisj]
    let i₀ : Fin k := ⟨0, by omega⟩
    calc
      1 ≤ secThreeBlockSizes n i₀ := secThreeBlockSizes_pos hn i₀
      _ = #(B i₀) := (hB i₀).symm
      _ ≤ ∑ i : Fin k, #(B i) :=
        Finset.single_le_sum (f := fun i : Fin k ↦ #(B i)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀)
  have : Nonempty ↥(blockUnion B) := Fintype.card_pos_iff.mp hm_pos
  let G_pad : SimpleGraph (↥(blockUnion B) ⊕ Fin (n - m)) :=
    G₀ ⊕g (⊥ : SimpleGraph (Fin (n - m)))
  have hcard_sum : Fintype.card (↥(blockUnion B) ⊕ Fin (n - m)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin]; dsimp only [m]; omega
  let e : Fin n ≃ ↥(blockUnion B) ⊕ Fin (n - m) :=
    (finCongr hcard_sum.symm).trans (Fintype.equivFin (↥(blockUnion B) ⊕ Fin (n - m))).symm
  let G : SimpleGraph (Fin n) := G_pad.comap e
  let iso : G ≃g G_pad := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨G, ?_, ?_⟩
  · rw [iso.fractionalChromaticNumber_eq, fractionalChromaticNumber_sum_bot_of_nonempty]
    exact hchi_cmp.trans hG₀_chi.le
  · rw [iso.hallRatio_eq, hallRatio_sum_bot_of_nonempty]
    exact hG₀_hr

/-- **Theorem 1.3 (`g(n)` lower bound)**: `g(n) = Ω(log n / (log log n)^3)`. -/
theorem exists_const_mul_log_div_cube_log_log_le_maxFractionalHallRatio :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      c * (Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 3) ≤ maxFractionalHallRatio n := by
  obtain ⟨C, hC_pos, hev⟩ := exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le
  refine ⟨1 / C ^ 2, by positivity, ?_⟩
  have htend_ll : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hev, Filter.eventually_ge_atTop 16,
    htend_ll.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with n ⟨G, hchi, hhr⟩ hn16 hll1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hll1
  have hhall_pos : 0 < G.hallRatio := zero_lt_one.trans_le G.one_le_hallRatio
  have hdiv : (Real.log (n : ℝ) / (C * Real.log (Real.log (n : ℝ)))) /
      (C * (Real.log (Real.log (n : ℝ))) ^ 2) ≤ G.fractionalChromaticNumber / G.hallRatio :=
    div_le_div₀
      (le_trans (div_nonneg hlog_nn (mul_nonneg hC_pos.le hll_pos.le)) hchi) hchi hhall_pos hhr
  have hrew : (1 / C ^ 2) * (Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ 3) =
      (Real.log (n : ℝ) / (C * Real.log (Real.log (n : ℝ)))) /
        (C * (Real.log (Real.log (n : ℝ))) ^ 2) := by field_simp
  rw [hrew]
  exact hdiv.trans (div_hallRatio_le_maxFractionalHallRatio (Fintype.card_fin n) G)

/-- **Theorem 1.3 (asymptotic exponent)**: `lim_{n → ∞} log g(n) / log log n = 1`, i.e.
`g(n) = (log n)^{1 - o(1)}`. -/
theorem tendsto_log_maxFractionalHallRatio_div_log_log :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (maxFractionalHallRatio n) / Real.log (Real.log (n : ℝ)))
      Filter.atTop (𝓝 1) := by
  obtain ⟨c, hc_pos, hev_lb⟩ := exists_const_mul_log_div_cube_log_log_le_maxFractionalHallRatio
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_ll : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp htend_log
  have htend_log_div : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (𝓝 0) := by
    have hupper : Filter.Tendsto (fun y : ℝ ↦ 2 / Real.sqrt y) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      exact div_nonneg (Real.log_nonneg hy) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      have hy_pos : 0 < y := by linarith
      have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
      have hlog_sqrt : Real.log y ≤ 2 * Real.sqrt y := by
        have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
          rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow, Real.sq_sqrt hy_pos.le]
        linarith [Real.log_le_sub_one_of_pos hsq_pos]
      rw [div_le_div_iff₀ hy_pos hsq_pos]
      exact (mul_le_mul_of_nonneg_right hlog_sqrt hsq_pos.le).trans_eq
        (by rw [mul_assoc, Real.mul_self_sqrt hy_pos.le])
  have htend_lll_div : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
      Filter.atTop (𝓝 0) := htend_log_div.comp htend_ll
  have hlo : Filter.Tendsto (fun n : ℕ ↦ Real.log c / Real.log (Real.log (n : ℝ)) +
      (1 - 3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))))
      Filter.atTop (𝓝 1) := by
    simpa using Filter.Tendsto.add
      (Filter.Tendsto.div_atTop (a := Real.log c) tendsto_const_nhds htend_ll)
      (Filter.Tendsto.sub tendsto_const_nhds (htend_lll_div.const_mul 3))
  have hhi : Filter.Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log (Real.log (n : ℝ)) + 1)
      Filter.atTop (𝓝 1) := by
    simpa using Filter.Tendsto.add
      (Filter.Tendsto.div_atTop (a := Real.log 2) tendsto_const_nhds htend_ll) tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev_lb, Filter.eventually_ge_atTop 1,
      htend_log.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
      htend_ll.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with n hlb _ hlog1 hll1
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hll1
    have hlog_le := Real.log_le_log (show 0 < c * (Real.log (n : ℝ) /
      (Real.log (Real.log (n : ℝ))) ^ 3) by positivity) hlb
    rw [Real.log_mul hc_pos.ne' (by positivity),
      Real.log_div hlog_pos.ne' (by positivity), Real.log_pow] at hlog_le
    push_cast at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hll_pos.le
    rw [add_div, sub_div, div_self hll_pos.ne', mul_div_assoc] at hdiv; exact hdiv
  · filter_upwards [hev_lb, Filter.eventually_ge_atTop 1,
      htend_log.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      htend_ll.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with n hlb hn1 hlog1 hll1
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hll1
    have hlog_le := Real.log_le_log (lt_of_lt_of_le (by positivity) hlb)
      ((maxFractionalHallRatio_le_one_add_log hn1).trans
        (show 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) by linarith))
    rw [Real.log_mul (by norm_num) hlog_pos.ne'] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hll_pos.le
    rw [add_div, div_self hll_pos.ne'] at hdiv; exact hdiv
end MainTheorem

end Papers.arxiv_2411_16465
