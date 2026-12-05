module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Papers.arxiv_2410_23868.DiscretePathPower

import Mathlib.Tactic.Positivity

/-!
# Almost-Subadditivity and Block-Colouring Asymptotic Upper Bound

This module establishes the almost-subadditivity inequality
$f(k, m, n_1 + n_2) \le f(k, m, n_1) + f(k, m, n_2) + \binom{m+1}{2}$, applies positive-index Fekete
subadditivity to obtain the linear asymptotic rate
$\alpha(k, m) = \lim_{n \to \infty} f(k, m, n) / n \in [0, m]$, and constructs periodic
block colourings yielding
$$\limsup_{m \to \infty} \frac{\alpha(k, m)}{m} \le \sqrt{k^2 + 1} - k.$$

## Main declarations

* `minClosePairs_add_le`, `posSubadditive_minClosePairs_add_choose`, `asympClosePairRate`,
  `tendsto_minClosePairs_div`, `asympClosePairRate_eq_of_tendsto`, `asympClosePairRate_zero_right`,
  `asympClosePairRate_nonneg`, `asympClosePairRate_le`: almost-subadditivity and existence and
  bounds for $\alpha(k, m) = \lim_{n \to \infty} f(k, m, n) / n$.
* `asympClosePairRate_le_of_block`, `eventually_asympClosePairRate_div_le`,
  `isBoundedUnder_asympClosePairRate_div`, `isCoboundedUnder_asympClosePairRate_div`,
  `limsup_asympClosePairRate_div_le`: periodic block-colouring upper bound on $\alpha(k, m)$ and
  the asymptotic inequality $\limsup_{m \to \infty} \alpha(k, m) / m \le \sqrt{k^2 + 1} - k$.

## Source correspondence

Reference: Sylwia Antoniuk and Christian Reiher, *Sets and partitions minimising small differences*,
`arXiv:2410.23868` (`main.tex`, `\label{sec:conc}`).

* `main.tex:1324–1333` (subadditivity and $\alpha(k, m)$) — `minClosePairs_add_le`,
  `posSubadditive_minClosePairs_add_choose`, `asympClosePairRate`, `tendsto_minClosePairs_div`,
  `asympClosePairRate_nonneg`, `asympClosePairRate_le`.
* `\label{eq:4100}` (`main.tex:295–302, 1333–1338`) — `asympClosePairRate_le_of_block`,
  `eventually_asympClosePairRate_div_le`, `isBoundedUnder_asympClosePairRate_div`,
  `isCoboundedUnder_asympClosePairRate_div`, `limsup_asympClosePairRate_div_le`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open Finset Function
open scoped Topology

/-! ### 1. Almost-subadditivity and asymptotic rate $\alpha(k, m)$ -/

/-- Triangular sigma-set count $\sum_{a=0}^{m-1} (m - a) = \binom{m+1}{2}$. -/
private lemma card_sigma_range_sub (m : ℕ) :
    ((Finset.range m).sigma fun a ↦ Finset.range (m - a)).card = Nat.choose (m + 1) 2 := by
  rw [card_sigma]
  simp only [card_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ' (fun a ↦ m + 1 - a) m]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    have hch : (m + 1 + 1).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 :=
      Nat.choose_succ_succ (m + 1) 1
    rw [ih, hch, Nat.choose_one_right]
    omega

/-- Concatenating optimal $(k + 1)$-partitions on $\{1, \dots, n_1\}$ and
$\{n_1 + 1, \dots, n_1 + n_2\}$ bounds $f(k, m, n_1 + n_2)$ by
$f(k, m, n_1) + f(k, m, n_2) + \binom{m+1}{2}$ for all $k \ge 0$ and $m, n_1, n_2 \ge 1$. -/
theorem minClosePairs_add_le (k : ℕ) {m n₁ n₂ : ℕ} (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    minClosePairs k m (n₁ + n₂) ≤
      minClosePairs k m n₁ + minClosePairs k m n₂ + Nat.choose (m + 1) 2 := by
  obtain ⟨A, hA, hAsum⟩ := exists_isIntIntervalPartition_eq_minClosePairs k m n₁
  obtain ⟨B, hB, hBsum⟩ := exists_isIntIntervalPartition_eq_minClosePairs k m n₂
  let B' : Fin (k + 1) → Finset ℤ := fun i ↦ (B i).map (addLeftEmbedding (n₁ : ℤ))
  let C : Fin (k + 1) → Finset ℤ := fun i ↦ A i ∪ B' i
  have hB'_sub : ∀ i, B' i ⊆ Finset.Icc ((n₁ : ℤ) + 1) ((n₁ + n₂ : ℕ) : ℤ) := by
    intro i y hy
    rcases mem_map.mp hy with ⟨z, hz, rfl⟩
    have hzI := mem_Icc.mp (hB.subset_Icc i hz)
    simp only [addLeftEmbedding_apply, mem_Icc]
    push_cast
    omega
  have hlt : ∀ i j, ∀ x ∈ A i, ∀ y ∈ B' j, x < y := by
    intro i j x hx y hy
    have hxI := mem_Icc.mp (hA.subset_Icc i hx)
    have hyI := mem_Icc.mp (hB'_sub j hy)
    omega
  have hIcc_union :
      Finset.Icc (1 : ℤ) (n₁ : ℤ) ∪ Finset.Icc ((n₁ : ℤ) + 1) ((n₁ + n₂ : ℕ) : ℤ) =
        Finset.Icc (1 : ℤ) ((n₁ + n₂ : ℕ) : ℤ) := by
    ext z
    simp only [mem_union, mem_Icc, Nat.cast_add]
    omega
  have hC_part : IsIntIntervalPartition (n₁ + n₂) k C := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · simp only [Function.onFun, C, disjoint_union_left, disjoint_union_right]
      refine ⟨⟨hA.1 hij, disjoint_left.mpr fun x hx hy ↦ (hlt j i x hy x hx).ne rfl⟩,
        ⟨disjoint_left.mpr fun x hx hy ↦ (hlt i j x hx x hy).ne rfl,
          (disjoint_map _).mpr (hB.1 hij)⟩⟩
    · have hB'_union : Finset.univ.biUnion B' =
          Finset.Icc ((n₁ : ℤ) + 1) ((n₁ + n₂ : ℕ) : ℤ) := by
        ext y
        simp only [mem_biUnion, mem_univ, true_and, B', mem_map, addLeftEmbedding_apply, mem_Icc]
        constructor
        · rintro ⟨i, z, hz, rfl⟩
          have hzI := mem_Icc.mp (hB.subset_Icc i hz)
          push_cast; omega
        · intro hy
          have hzI : y - (n₁ : ℤ) ∈ Finset.Icc (1 : ℤ) (n₂ : ℤ) := by
            simp only [mem_Icc]; push_cast at hy; omega
          rw [← hB.2, mem_biUnion] at hzI
          rcases hzI with ⟨i, -, hzi⟩
          exact ⟨i, y - (n₁ : ℤ), hzi, by omega⟩
      have hbi : Finset.univ.biUnion C = Finset.univ.biUnion A ∪ Finset.univ.biUnion B' := by
        ext z; simp [C, biUnion_union]
      rw [hbi, hA.2, hB'_union, hIcc_union]
  have hC_sum : (∑ i : Fin (k + 1), closePairCount m (C i)) =
      minClosePairs k m n₁ + minClosePairs k m n₂ +
        ∑ i : Fin (k + 1), ((A i ×ˢ B' i).filter fun p ↦ p.2 ≤ p.1 + (m : ℤ)).card := by
    have hterm : ∀ i : Fin (k + 1), closePairCount m (C i) =
        closePairCount m (A i) + closePairCount m (B i) +
          ((A i ×ˢ B' i).filter fun p ↦ p.2 ≤ p.1 + (m : ℤ)).card := by
      intro i
      rw [closePairCount_union_of_lt (hlt i i), closePairCount_map_addLeft]
    simp only [hterm, sum_add_distrib, hAsum, hBsum]
  let W := ((Finset.Icc (1 : ℤ) (n₁ : ℤ) ×ˢ
    Finset.Icc ((n₁ : ℤ) + 1) ((n₁ + n₂ : ℕ) : ℤ)).filter fun p ↦ p.2 ≤ p.1 + (m : ℤ))
  have hcross_le_W :
      (∑ i : Fin (k + 1), ((A i ×ˢ B' i).filter fun p ↦ p.2 ≤ p.1 + (m : ℤ)).card) ≤ W.card := by
    rw [← card_biUnion]
    · refine card_le_card fun p hp ↦ ?_
      rcases mem_biUnion.mp hp with ⟨i, -, hpi⟩
      rcases mem_filter.mp hpi with ⟨hpAB, hle⟩
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨hA.subset_Icc i (mem_product.mp hpAB).1, hB'_sub i (mem_product.mp hpAB).2⟩, hle⟩
    · intro i _ j _ hij
      refine disjoint_left.mpr fun ⟨x, _⟩ h1 h2 ↦
        disjoint_left.mp (hA.1 hij) (mem_product.mp (mem_filter.mp h1).1).1
          (mem_product.mp (mem_filter.mp h2).1).1
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hW_card : W.card ≤ ((Finset.range (m - 1 + 1)).sigma
      fun a ↦ Finset.range (m - 1 + 1 - a)).card := by
    refine card_le_card_of_injOn
      (fun p ↦ ⟨((n₁ : ℤ) - p.1).toNat, (p.2 - ((n₁ : ℤ) + 1)).toNat⟩) ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [W, mem_coe, mem_filter, mem_product, mem_Icc, mem_sigma, mem_range] at hp ⊢
      omega
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      simp only [W, mem_coe, mem_filter, mem_product, mem_Icc] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      ext <;> dsimp at heq ⊢ <;> omega
  rw [hm_eq, card_sigma_range_sub m] at hW_card
  calc minClosePairs k m (n₁ + n₂)
      ≤ ∑ i : Fin (k + 1), closePairCount m (C i) :=
          minClosePairs_le_of_isIntIntervalPartition hC_part
    _ = minClosePairs k m n₁ + minClosePairs k m n₂ +
          ∑ i : Fin (k + 1), ((A i ×ˢ B' i).filter fun p ↦ p.2 ≤ p.1 + (m : ℤ)).card := hC_sum
    _ ≤ minClosePairs k m n₁ + minClosePairs k m n₂ + Nat.choose (m + 1) 2 :=
          Nat.add_le_add_left (hcross_le_W.trans hW_card) _

/-- Positive-index subadditivity of $n \mapsto f(k, m, n) + \binom{m+1}{2}$ for all
$k, m \in \mathbb{N}$. -/
theorem posSubadditive_minClosePairs_add_choose (k m : ℕ) :
    Subadditive.PosSubadditive
      (fun n : ℕ ↦ (minClosePairs k m n : ℝ) + (Nat.choose (m + 1) 2 : ℝ)) := by
  rw [Subadditive.posSubadditive_iff]
  intro n₁ n₂ hn₁ hn₂
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hle : (minClosePairs k m (n₁ + n₂) : ℝ) ≤
        (minClosePairs k m n₁ : ℝ) + (minClosePairs k m n₂ : ℝ) + (Nat.choose (m + 1) 2 : ℝ) := by
      exact_mod_cast minClosePairs_add_le k hm hn₁ hn₂
    have hc : (0 : ℝ) ≤ (Nat.choose (m + 1) 2 : ℝ) := Nat.cast_nonneg _
    linarith

/-- Existence and $[0, m]$ bounds for the Fekete limit $\lim_{n \to \infty} f(k, m, n) / n$. -/
theorem exists_tendsto_minClosePairs_div (k m : ℕ) :
    ∃ L ∈ Set.Icc (0 : ℝ) (m : ℝ),
      Filter.Tendsto (fun n : ℕ ↦ (minClosePairs k m n : ℝ) / (n : ℝ)) Filter.atTop (nhds L) := by
  let c : ℝ := (Nat.choose (m + 1) 2 : ℝ)
  let u : ℕ → ℝ := fun n ↦ (minClosePairs k m n : ℝ) + c
  have hu : Subadditive.PosSubadditive u := posSubadditive_minClosePairs_add_choose k m
  have hbdd : ∀ n : ℕ, 1 ≤ n → 0 ≤ u n ∧ u n ≤ ((m : ℝ) + c) * (n : ℝ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hmn : (minClosePairs k m n : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      exact_mod_cast minClosePairs_le_mul k m n
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    refine ⟨by dsimp only [u]; positivity, ?_⟩
    dsimp only [u]
    nlinarith
  obtain ⟨L, hL_mem, hL_tend⟩ := Subadditive.tendsto_div_of_pos hu hbdd
  have hc_div : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul c
  have hf_tend : Filter.Tendsto (fun n : ℕ ↦ (minClosePairs k m n : ℝ) / (n : ℝ))
      Filter.atTop (nhds L) := by
    have hsub := hL_tend.sub hc_div
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    dsimp only [u]
    ring
  have hL_le : L ≤ (m : ℝ) := by
    refine le_of_tendsto hf_tend ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    exact_mod_cast minClosePairs_le_mul k m n
  exact ⟨L, ⟨hL_mem.1, hL_le⟩, hf_tend⟩

/-- The asymptotic small-difference rate $\alpha(k, m) = \lim_{n \to \infty} f(k, m, n) / n$,
existing by positive-index Fekete subadditivity of $n \mapsto f(k, m, n) + \binom{m+1}{2}$. -/
noncomputable def asympClosePairRate (k m : ℕ) : ℝ :=
  (exists_tendsto_minClosePairs_div k m).choose

/-- Normalized convergence $\lim_{n \to \infty} f(k, m, n) / n = \alpha(k, m)$. -/
theorem tendsto_minClosePairs_div (k m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (minClosePairs k m n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (asympClosePairRate k m)) :=
  (exists_tendsto_minClosePairs_div k m).choose_spec.2

/-- Uniqueness characterization of `asympClosePairRate` from any limit of
$f(k, m, n) / n$. -/
theorem asympClosePairRate_eq_of_tendsto {k m : ℕ} {L : ℝ}
    (hL : Filter.Tendsto (fun n : ℕ ↦ (minClosePairs k m n : ℝ) / (n : ℝ))
      Filter.atTop (nhds L)) :
    asympClosePairRate k m = L :=
  tendsto_nhds_unique (tendsto_minClosePairs_div k m) hL

@[simp, grind =]
theorem asympClosePairRate_zero_right (k : ℕ) : asympClosePairRate k 0 = 0 := by
  refine asympClosePairRate_eq_of_tendsto ?_
  simp

/-- Nonnegativity $0 \le \alpha(k, m)$ of the asymptotic close-pair rate. -/
theorem asympClosePairRate_nonneg (k m : ℕ) : 0 ≤ asympClosePairRate k m :=
  (exists_tendsto_minClosePairs_div k m).choose_spec.1.1

/-- Linear upper bound $\alpha(k, m) \le m$ on the asymptotic close-pair rate. -/
theorem asympClosePairRate_le (k m : ℕ) : asympClosePairRate k m ≤ (m : ℝ) :=
  (exists_tendsto_minClosePairs_div k m).choose_spec.1.2

/-! ### 2. Periodic block-colouring upper bound on $\limsup_{m \to \infty} \alpha(k, m) / m$ -/

/-- Congruence trichotomy for ordered indices $j_1 \le j_2$ sharing a residue modulo $c$: either
$j_2 = j_1$, $j_2 = j_1 + c$, or $j_1 + 2 c \le j_2$. -/
private lemma eq_or_eq_add_or_le_add_two_mul {j₁ j₂ c : ℕ} (hle : j₁ ≤ j₂)
    (hmod : j₁ % c = j₂ % c) :
    j₂ = j₁ ∨ j₂ = j₁ + c ∨ j₁ + 2 * c ≤ j₂ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.mod_zero] at hmod
    exact Or.inl hmod.symm
  · have hdiv1 := (Nat.div_add_mod j₁ c).symm
    have hdiv2 := (Nat.div_add_mod j₂ c).symm
    have hmul_le : c * (j₁ / c) ≤ c * (j₂ / c) := by omega
    have hq_le : j₁ / c ≤ j₂ / c := Nat.le_of_mul_le_mul_left hmul_le hc
    obtain ⟨d, hd⟩ : ∃ d, j₂ / c = j₁ / c + d := ⟨j₂ / c - j₁ / c, by omega⟩
    rcases d with _ | _ | d
    · left
      rw [hd, add_zero] at hdiv2
      omega
    · right; left
      rw [hd, show (0 : ℕ) + 1 = 1 from rfl, Nat.mul_add, mul_one] at hdiv2
      omega
    · right; right
      have hd2 : 2 * c ≤ c * (d + 2) := by
        calc 2 * c = c * 2 := Nat.mul_comm 2 c
          _ ≤ c * (d + 2) := Nat.mul_le_mul_left c (by omega)
      rw [hd, show d + 1 + 1 = d + 2 from rfl, Nat.mul_add] at hdiv2
      omega

/-- The $j$-th consecutive integer block $\{j b + 1, \dots, (j + 1) b\}$ of length $b$. -/
private def blockSet (b j : ℕ) : Finset ℤ :=
  (Finset.range b).map ⟨fun r : ℕ ↦ ((j * b + 1 + r : ℕ) : ℤ), fun r₁ r₂ h ↦ by
    simp only at h
    omega⟩

private lemma mem_blockSet {b j : ℕ} {z : ℤ} :
    z ∈ blockSet b j ↔ ∃ r < b, z = ((j * b + 1 + r : ℕ) : ℤ) := by
  simp only [blockSet, mem_map, mem_range]
  exact ⟨fun ⟨r, hr, hz⟩ ↦ ⟨r, hr, hz.symm⟩, fun ⟨r, hr, hz⟩ ↦ ⟨r, hr, hz.symm⟩⟩

private lemma blockSet_lt_of_lt {b j₁ j₂ : ℕ} (hj : j₁ < j₂) {x y : ℤ}
    (hx : x ∈ blockSet b j₁) (hy : y ∈ blockSet b j₂) : x < y := by
  obtain ⟨r₁, hr₁, rfl⟩ := mem_blockSet.mp hx
  obtain ⟨r₂, hr₂, rfl⟩ := mem_blockSet.mp hy
  have hmul : (j₁ + 1) * b ≤ j₂ * b := Nat.mul_le_mul_right b hj
  have hexp : (j₁ + 1) * b = j₁ * b + b := Nat.add_one_mul j₁ b
  omega

private lemma blockSet_far_of_le_add_two_mul {k m b j₁ j₂ : ℕ} (hmk : m ≤ (k + 1) * b)
    (hj : j₁ + 2 * (k + 1) ≤ j₂) {x y : ℤ} (hx : x ∈ blockSet b j₁) (hy : y ∈ blockSet b j₂) :
    x + (m : ℤ) < y := by
  obtain ⟨r₁, hr₁, rfl⟩ := mem_blockSet.mp hx
  obtain ⟨r₂, _, rfl⟩ := mem_blockSet.mp hy
  have hmul : (j₁ + 2 * (k + 1)) * b ≤ j₂ * b := Nat.mul_le_mul_right b hj
  have hexp : (j₁ + 2 * (k + 1)) * b = j₁ * b + b + (k + 1) * b + k * b := by ring
  omega

/-- Each block of length $b$ contains at most $\binom{b}{2}$ internal close pairs. -/
private lemma closePairCount_blockSet_le (m b j : ℕ) :
    closePairCount m (blockSet b j) ≤ Nat.choose b 2 := by
  rcases b with _ | b'
  · simp [blockSet]
  · rw [closePairCount_def, ← card_sigma_range_sub b']
    refine card_le_card_of_injOn
      (fun p ↦
        let r₁ := (p.1 - ((j * (b' + 1) + 1 : ℕ) : ℤ)).toNat
        let r₂ := (p.2 - ((j * (b' + 1) + 1 : ℕ) : ℤ)).toNat
        ⟨r₁, r₂ - r₁ - 1⟩)
      ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [mem_coe, mem_filter, mem_product] at hp
      obtain ⟨r₁, hr₁, rfl⟩ := mem_blockSet.mp hp.1.1
      obtain ⟨r₂, hr₂, rfl⟩ := mem_blockSet.mp hp.1.2
      simp only [mem_coe, mem_sigma, mem_range]
      omega
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      simp only [mem_coe, mem_filter, mem_product] at hp₁ hp₂
      obtain ⟨r₁, hr₁, rfl⟩ := mem_blockSet.mp hp₁.1.1
      obtain ⟨s₁, hs₁, rfl⟩ := mem_blockSet.mp hp₁.1.2
      obtain ⟨r₂, hr₂, rfl⟩ := mem_blockSet.mp hp₂.1.1
      obtain ⟨s₂, hs₂, rfl⟩ := mem_blockSet.mp hp₂.1.2
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      ext <;> dsimp at heq ⊢ <;> omega

/-- Adjacent same-colour blocks $B_j$ and $B_{j + k + 1}$ form at most $\binom{m - k b + 1}{2}$
close pairs when $k b \le m \le (k + 1) b$. -/
private lemma card_cross_blockSet_le {k m b : ℕ} (hkm : k * b ≤ m) (hmk : m ≤ (k + 1) * b)
    (j : ℕ) :
    (((blockSet b j ×ˢ blockSet b (j + (k + 1))).filter
      fun p ↦ p.1 < p.2 ∧ p.2 ≤ p.1 + (m : ℤ))).card ≤ Nat.choose (m - k * b + 1) 2 := by
  let t := m - k * b
  have ht_le : t ≤ b := by
    have hexp : (k + 1) * b = k * b + b := Nat.add_one_mul k b
    omega
  have hm_eq : m = k * b + t := by omega
  rw [← card_sigma_range_sub t]
  refine card_le_card_of_injOn
    (fun p ↦
      let r₁ := (p.1 - ((j * b + 1 : ℕ) : ℤ)).toNat
      let r₂ := (p.2 - (((j + (k + 1)) * b + 1 : ℕ) : ℤ)).toNat
      ⟨b - 1 - r₁, r₂⟩)
    ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    obtain ⟨r₁, hr₁, rfl⟩ := mem_blockSet.mp hp.1.1
    obtain ⟨r₂, hr₂, rfl⟩ := mem_blockSet.mp hp.1.2
    have hdiff : ((j + (k + 1)) * b : ℕ) = j * b + k * b + b := by ring
    simp only [mem_coe, mem_sigma, mem_range]
    omega
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    simp only [mem_coe, mem_filter, mem_product] at hp₁ hp₂
    obtain ⟨r₁, hr₁, rfl⟩ := mem_blockSet.mp hp₁.1.1
    obtain ⟨s₁, hs₁, rfl⟩ := mem_blockSet.mp hp₁.1.2
    obtain ⟨r₂, hr₂, rfl⟩ := mem_blockSet.mp hp₂.1.1
    obtain ⟨s₂, hs₂, rfl⟩ := mem_blockSet.mp hp₂.1.2
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    ext <;> dsimp at heq ⊢ <;> omega

/-- Finite periodic block-colouring upper bound on $f(k, m, q b)$ for $q$ consecutive blocks of
length $b \ge 1$ satisfying $k b \le m \le (k + 1) b$. -/
private lemma minClosePairs_mul_block_le {k m b : ℕ} (hb : 1 ≤ b) (hkm : k * b ≤ m)
    (hmk : m ≤ (k + 1) * b) (q : ℕ) :
    minClosePairs k m (q * b) ≤ q * Nat.choose b 2 + q * Nat.choose (m - k * b + 1) 2 := by
  let J : Fin (k + 1) → Finset ℕ := fun i ↦ (Finset.range q).filter fun j ↦ j % (k + 1) = i.val
  let A : Fin (k + 1) → Finset ℤ := fun i ↦ (J i).biUnion (blockSet b)
  have hB_disj : Pairwise (Disjoint on blockSet b) := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact disjoint_left.mpr fun z hz1 hz2 ↦ (blockSet_lt_of_lt hlt hz1 hz2).ne rfl
    · exact disjoint_left.mpr fun z hz1 hz2 ↦ (blockSet_lt_of_lt hgt hz2 hz1).ne rfl
  have hA_part : IsIntIntervalPartition (q * b) k A := by
    refine ⟨fun i₁ i₂ hne ↦ ?_, ?_⟩
    · refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      rcases mem_biUnion.mp hz1 with ⟨j₁, hj₁, hzj₁⟩
      rcases mem_biUnion.mp hz2 with ⟨j₂, hj₂, hzj₂⟩
      by_cases hj : j₁ = j₂
      · subst hj
        have h1 := (mem_filter.mp hj₁).2
        have h2 := (mem_filter.mp hj₂).2
        exact hne (Fin.ext (h1.symm.trans h2))
      · exact disjoint_left.mp (hB_disj hj) hzj₁ hzj₂
    · ext z
      simp only [A, J, mem_biUnion, mem_univ, true_and, mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨i, j, ⟨hjq, _⟩, hz⟩
        obtain ⟨r, hr, rfl⟩ := mem_blockSet.mp hz
        have hmul : (j + 1) * b ≤ q * b := Nat.mul_le_mul_right b hjq
        have hexp : (j + 1) * b = j * b + b := Nat.add_one_mul j b
        omega
      · intro ⟨hz1, hzq⟩
        let t : ℕ := (z - 1).toNat
        have ht_lt : t < q * b := by omega
        let j : ℕ := t / b
        let r : ℕ := t % b
        have hj_lt : j < q := (Nat.div_lt_iff_lt_mul hb).mpr ht_lt
        have hr_lt : r < b := Nat.mod_lt t hb
        have hdiv : j * b + r = t := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod t b
        refine ⟨⟨j % (k + 1), Nat.mod_lt j (Nat.succ_pos k)⟩, j, ⟨hj_lt, rfl⟩,
          mem_blockSet.mpr ⟨r, hr_lt, ?_⟩⟩
        omega
  let P : Finset ℤ → Finset ℤ → Finset (ℤ × ℤ) := fun S T ↦
    (S ×ˢ T).filter fun p ↦ p.1 < p.2 ∧ p.2 ≤ p.1 + (m : ℤ)
  have hsum_eq : (∑ i : Fin (k + 1), closePairCount m (A i)) =
      (Finset.univ.biUnion fun i ↦ P (A i) (A i)).card := by
    rw [card_biUnion]
    · rfl
    · intro i₁ _ i₂ _ hne
      refine disjoint_left.mpr fun ⟨x, _⟩ h1 h2 ↦
        disjoint_left.mp (hA_part.1 hne) (mem_product.mp (mem_filter.mp h1).1).1
          (mem_product.mp (mem_filter.mp h2).1).1
  have hsub : (Finset.univ.biUnion fun i ↦ P (A i) (A i)) ⊆
      ((Finset.range q).biUnion fun j ↦ P (blockSet b j) (blockSet b j)) ∪
        ((Finset.range q).biUnion fun j ↦ P (blockSet b j) (blockSet b (j + (k + 1)))) := by
    intro ⟨x, y⟩ hxy
    rcases mem_biUnion.mp hxy with ⟨i, -, hp⟩
    rcases mem_filter.mp hp with ⟨hpA, hlt, hle⟩
    rcases mem_biUnion.mp (mem_product.mp hpA).1 with ⟨j₁, hj₁, hxB⟩
    rcases mem_biUnion.mp (mem_product.mp hpA).2 with ⟨j₂, hj₂, hyB⟩
    have hj₁_lt : j₁ < q := mem_range.mp (mem_filter.mp hj₁).1
    have hmod : j₁ % (k + 1) = j₂ % (k + 1) :=
      ((mem_filter.mp hj₁).2).trans ((mem_filter.mp hj₂).2).symm
    have hj_le : j₁ ≤ j₂ := by
      by_contra hnot
      exact absurd hlt (not_lt_of_gt (blockSet_lt_of_lt (Nat.lt_of_not_ge hnot) hyB hxB))
    rcases eq_or_eq_add_or_le_add_two_mul hj_le hmod with rfl | rfl | hfar
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j₂, mem_range.mpr hj₁_lt,
        mem_filter.mpr ⟨mem_product.mpr ⟨hxB, hyB⟩, hlt, hle⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j₁, mem_range.mpr hj₁_lt,
        mem_filter.mpr ⟨mem_product.mpr ⟨hxB, hyB⟩, hlt, hle⟩⟩)
    · exact absurd hle (not_le_of_gt (blockSet_far_of_le_add_two_mul hmk hfar hxB hyB))
  have hcard1 : ((Finset.range q).biUnion fun j ↦ P (blockSet b j) (blockSet b j)).card ≤
      q * Nat.choose b 2 := by
    calc ((Finset.range q).biUnion fun j ↦ P (blockSet b j) (blockSet b j)).card
        ≤ ∑ j ∈ Finset.range q, (P (blockSet b j) (blockSet b j)).card := card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range q, Nat.choose b 2 :=
          sum_le_sum fun j _ ↦ closePairCount_blockSet_le m b j
      _ = q * Nat.choose b 2 := by simp
  have hcard2 : ((Finset.range q).biUnion
      fun j ↦ P (blockSet b j) (blockSet b (j + (k + 1)))).card ≤
        q * Nat.choose (m - k * b + 1) 2 := by
    calc ((Finset.range q).biUnion fun j ↦ P (blockSet b j) (blockSet b (j + (k + 1)))).card
        ≤ ∑ j ∈ Finset.range q, (P (blockSet b j) (blockSet b (j + (k + 1)))).card :=
          card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range q, Nat.choose (m - k * b + 1) 2 :=
          sum_le_sum fun j _ ↦ card_cross_blockSet_le hkm hmk j
      _ = q * Nat.choose (m - k * b + 1) 2 := by simp
  calc minClosePairs k m (q * b)
      ≤ ∑ i : Fin (k + 1), closePairCount m (A i) :=
        minClosePairs_le_of_isIntIntervalPartition hA_part
    _ = (Finset.univ.biUnion fun i ↦ P (A i) (A i)).card := hsum_eq
    _ ≤ (((Finset.range q).biUnion fun j ↦ P (blockSet b j) (blockSet b j)) ∪
          ((Finset.range q).biUnion
            fun j ↦ P (blockSet b j) (blockSet b (j + (k + 1))))).card := card_le_card hsub
    _ ≤ ((Finset.range q).biUnion fun j ↦ P (blockSet b j) (blockSet b j)).card +
          ((Finset.range q).biUnion
            fun j ↦ P (blockSet b j) (blockSet b (j + (k + 1)))).card := card_union_le _ _
    _ ≤ q * Nat.choose b 2 + q * Nat.choose (m - k * b + 1) 2 := add_le_add hcard1 hcard2

/-- Natural-number upper bound $2 \binom{d}{2} \le d^2$ for all $d \in \mathbb{N}$. -/
private lemma two_mul_choose_two_le_sq (d : ℕ) : 2 * Nat.choose d 2 ≤ d ^ 2 := by
  rw [Nat.choose_two_right]
  have hmul : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
  have hdiv : 2 * (d * (d - 1) / 2) ≤ d * (d - 1) := Nat.mul_div_le (d * (d - 1)) 2
  rw [sq]
  exact hdiv.trans hmul

/-- Periodic block-colouring upper bound on $\alpha(k, m)$: for any block length $b \ge 1$ with
$k b \le m \le (k + 1) b$,
$$\alpha(k, m) \le \frac{b^2 + (m - k b + 1)^2}{2 b}.$$ -/
theorem asympClosePairRate_le_of_block (k m : ℕ) {b : ℕ} (hb : 1 ≤ b) (hkm : k * b ≤ m)
    (hmk : m ≤ (k + 1) * b) :
    asympClosePairRate k m ≤
      ((b : ℝ) ^ 2 + ((m : ℝ) - (k : ℝ) * (b : ℝ) + 1) ^ 2) / (2 * (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsub_tend : Filter.Tendsto (fun q : ℕ ↦ q * b) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun q ↦ Nat.le_mul_of_pos_right q hb) Filter.tendsto_id
  have hlim : Filter.Tendsto
      (fun q : ℕ ↦ (minClosePairs k m (q * b) : ℝ) / ((q * b : ℕ) : ℝ))
      Filter.atTop (nhds (asympClosePairRate k m)) :=
    (tendsto_minClosePairs_div k m).comp hsub_tend
  refine le_of_tendsto hlim ((Filter.eventually_ge_atTop 1).mono fun q hq ↦ ?_)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqb_pos : (0 : ℝ) < ((q * b : ℕ) : ℝ) := by positivity
  have h1 : 2 * (Nat.choose b 2 : ℝ) ≤ (b : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_le_sq b
  have h2_nat : 2 * (Nat.choose (m - k * b + 1) 2 : ℝ) ≤ ((m - k * b + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast two_mul_choose_two_le_sq (m - k * b + 1)
  have hcast : ((m - k * b + 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) * (b : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_mul, Nat.cast_one]
  rw [hcast] at h2_nat
  have hmin : (minClosePairs k m (q * b) : ℝ) ≤
      (q : ℝ) * (Nat.choose b 2 : ℝ) + (q : ℝ) * (Nat.choose (m - k * b + 1) 2 : ℝ) := by
    exact_mod_cast minClosePairs_mul_block_le hb hkm hmk q
  rw [div_le_div_iff₀ hqb_pos (by positivity), Nat.cast_mul]
  calc (minClosePairs k m (q * b) : ℝ) * (2 * (b : ℝ))
      ≤ ((q : ℝ) * (Nat.choose b 2 : ℝ) + (q : ℝ) * (Nat.choose (m - k * b + 1) 2 : ℝ)) *
          (2 * (b : ℝ)) := mul_le_mul_of_nonneg_right hmin (by positivity)
    _ = ((q : ℝ) * (b : ℝ)) *
          (2 * (Nat.choose b 2 : ℝ) + 2 * (Nat.choose (m - k * b + 1) 2 : ℝ)) := by ring
    _ ≤ ((q : ℝ) * (b : ℝ)) * ((b : ℝ) ^ 2 + ((m : ℝ) - (k : ℝ) * (b : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2_nat) (by positivity)
    _ = ((b : ℝ) ^ 2 + ((m : ℝ) - (k : ℝ) * (b : ℝ) + 1) ^ 2) * ((q : ℝ) * (b : ℝ)) :=
          mul_comm _ _

/-- For every $k \in \mathbb{N}$ and $\varepsilon > 0$, eventually as $m \to \infty$,
$$\frac{\alpha(k, m)}{m} \le \sqrt{k^2 + 1} - k + \varepsilon.$$ -/
theorem eventually_asympClosePairRate_div_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      asympClosePairRate k m / (m : ℝ) ≤ √((k : ℝ) ^ 2 + 1) - (k : ℝ) + ε := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hle1 : asympClosePairRate 0 m / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr (asympClosePairRate_le 0 m)
    have hsqrt : √(((0 : ℕ) : ℝ) ^ 2 + 1) - ((0 : ℕ) : ℝ) = 1 := by simp
    calc asympClosePairRate 0 m / (m : ℝ) ≤ 1 := hle1
      _ ≤ 1 + ε := le_add_of_nonneg_right hε.le
      _ = √(((0 : ℕ) : ℝ) ^ 2 + 1) - ((0 : ℕ) : ℝ) + ε := by rw [hsqrt]
  · set s : ℝ := √((k : ℝ) ^ 2 + 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hs_sq : s ^ 2 = (k : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hks : (k : ℝ) < s := by
      rw [← Real.sqrt_sq hk_pos.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hsk1 : s < (k : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    let b : ℕ → ℕ := fun m ↦ ⌊(m : ℝ) / s⌋₊ + 1
    let r : ℕ → ℝ := fun m ↦ (b m : ℝ) / (m : ℝ)
    have hb_ge_one : ∀ m : ℕ, 1 ≤ b m := fun m ↦ Nat.le_add_left 1 _
    have hb_gt : ∀ m : ℕ, (m : ℝ) / s < (b m : ℝ) := fun m ↦ by
      dsimp only [b]
      exact_mod_cast Nat.lt_floor_add_one ((m : ℝ) / s)
    have hb_le : ∀ m : ℕ, (b m : ℝ) ≤ (m : ℝ) / s + 1 := fun m ↦ by
      dsimp only [b]
      push_cast
      linarith [Nat.floor_le (div_nonneg (Nat.cast_nonneg m) hs_pos.le)]
    have hmk : ∀ m : ℕ, m ≤ (k + 1) * b m := fun m ↦ by
      have hms : (m : ℝ) < (b m : ℝ) * s := (div_lt_iff₀ hs_pos).mp (hb_gt m)
      have hb_nn : (0 : ℝ) ≤ (b m : ℝ) := Nat.cast_nonneg _
      have hmr : (m : ℝ) ≤ (((k + 1) * b m : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact Nat.cast_le.mp hmr
    have hev_kbm : ∀ᶠ m : ℕ in Filter.atTop, k * b m ≤ m := by
      have h_atTop : ∀ᶠ m : ℕ in Filter.atTop,
          (k : ℝ) * s / (s - (k : ℝ)) ≤ (m : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      refine h_atTop.mono fun m hm ↦ ?_
      have hsub_pos : 0 < s - (k : ℝ) := sub_pos.mpr hks
      have h1 : (k : ℝ) * s ≤ (m : ℝ) * (s - (k : ℝ)) := (div_le_iff₀ hsub_pos).mp hm
      have h2 : (k : ℝ) * ((m : ℝ) / s + 1) ≤ (m : ℝ) := by
        rw [← mul_le_mul_iff_left₀ hs_pos]
        have hdiv_s : ((m : ℝ) / s + 1) * s = (m : ℝ) + s := by field_simp [hs_ne]
        calc (k : ℝ) * ((m : ℝ) / s + 1) * s
            = (k : ℝ) * (((m : ℝ) / s + 1) * s) := mul_assoc _ _ _
          _ = (k : ℝ) * ((m : ℝ) + s) := by rw [hdiv_s]
          _ = (k : ℝ) * (m : ℝ) + (k : ℝ) * s := mul_add _ _ _
          _ ≤ (k : ℝ) * (m : ℝ) + (m : ℝ) * (s - (k : ℝ)) := by linarith
          _ = (m : ℝ) * s := by ring
      have h3 : (((k * b m : ℕ) : ℝ)) ≤ (m : ℝ) := by
        push_cast
        exact (mul_le_mul_of_nonneg_left (hb_le m) hk_pos.le).trans h2
      exact Nat.cast_le.mp h3
    have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hr_tend : Filter.Tendsto r Filter.atTop (nhds s⁻¹) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by simpa using tendsto_const_nhds.add hinv) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        dsimp only [r]
        rw [inv_eq_one_div, div_le_div_iff₀ hs_pos hm_pos]
        have hms : (m : ℝ) < (b m : ℝ) * s := by
          linarith [(div_lt_iff₀ hs_pos).mp (hb_gt m)]
        linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        dsimp only [r]
        calc (b m : ℝ) / (m : ℝ) ≤ ((m : ℝ) / s + 1) / (m : ℝ) :=
              div_le_div_of_nonneg_right (hb_le m) hm_pos.le
          _ = s⁻¹ + ((m : ℝ))⁻¹ := by field_simp [hm_pos.ne', hs_ne]
    let g : ℕ → ℝ := fun m ↦
      ((r m) ^ 2 + (1 - (k : ℝ) * r m + ((m : ℝ))⁻¹) ^ 2) / (2 * r m)
    have hg_tend : Filter.Tendsto g Filter.atTop (nhds (s - (k : ℝ))) := by
      have hnum : Filter.Tendsto
          (fun m : ℕ ↦ (r m) ^ 2 + (1 - (k : ℝ) * r m + ((m : ℝ))⁻¹) ^ 2)
          Filter.atTop (nhds ((s⁻¹) ^ 2 + (1 - (k : ℝ) * s⁻¹ + 0) ^ 2)) :=
        (hr_tend.pow 2).add (((tendsto_const_nhds.sub (hr_tend.const_mul (k : ℝ))).add hinv).pow 2)
      have hden : Filter.Tendsto (fun m : ℕ ↦ 2 * r m) Filter.atTop (nhds (2 * s⁻¹)) :=
        hr_tend.const_mul 2
      have hden_ne : 2 * s⁻¹ ≠ 0 := mul_ne_zero two_ne_zero (inv_ne_zero hs_ne)
      have hval : ((s⁻¹) ^ 2 + (1 - (k : ℝ) * s⁻¹ + 0) ^ 2) / (2 * s⁻¹) = s - (k : ℝ) := by
        field_simp [hs_ne]
        linarith [hs_sq]
      rw [← hval]
      exact hnum.div hden hden_ne
    have hg_ev : ∀ᶠ m : ℕ in Filter.atTop, g m < s - (k : ℝ) + ε :=
      (tendsto_order.mp hg_tend).2 _ (by linarith)
    filter_upwards [Filter.eventually_ge_atTop 1, hev_kbm, hg_ev] with m hm hkbm hgm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hb_pos : (0 : ℝ) < (b m : ℝ) := Nat.cast_pos.mpr (hb_ge_one m)
    have hblk := asympClosePairRate_le_of_block k m (hb_ge_one m) hkbm (hmk m)
    have hdiv_le : asympClosePairRate k m / (m : ℝ) ≤
        (((b m : ℝ) ^ 2 + ((m : ℝ) - (k : ℝ) * (b m : ℝ) + 1) ^ 2) / (2 * (b m : ℝ))) /
          (m : ℝ) :=
      div_le_div_of_nonneg_right hblk hm_pos.le
    have heq_g : (((b m : ℝ) ^ 2 + ((m : ℝ) - (k : ℝ) * (b m : ℝ) + 1) ^ 2) /
        (2 * (b m : ℝ))) / (m : ℝ) = g m := by
      dsimp only [g, r]
      field_simp [hm_pos.ne', hb_pos.ne']
    linarith

/-- Uniform boundedness above ($\le 1$) of the sequence $m \mapsto \alpha(k, m) / m$. -/
theorem isBoundedUnder_asympClosePairRate_div (k : ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) := by
  refine ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦ ?_)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hm)).mpr (asympClosePairRate_le k m)

/-- Coboundedness under $\le$ of the nonnegative sequence $m \mapsto \alpha(k, m) / m$. -/
theorem isCoboundedUnder_asympClosePairRate_div (k : ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun m ↦
    div_nonneg (asympClosePairRate_nonneg k m) (Nat.cast_nonneg m)

/-- Periodic block-colouring asymptotic upper bound:
$$\limsup_{m \to \infty} \frac{\alpha(k, m)}{m} \le \sqrt{k^2 + 1} - k.$$ -/
theorem limsup_asympClosePairRate_div_le (k : ℕ) :
    Filter.limsup (fun m : ℕ ↦ asympClosePairRate k m / (m : ℝ)) Filter.atTop ≤
      √((k : ℝ) ^ 2 + 1) - (k : ℝ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le (isCoboundedUnder_asympClosePairRate_div k)
    (eventually_asympClosePairRate_div_le k hε)

end Papers.arxiv_2410_23868
