module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Dirac-type Theorems for
Inhomogenous Random Graphs", arXiv:2404.02267, https://arxiv.org/abs/2404.02267. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02267.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Theorem 2 (Near-Perfect and Perfect Matchings) and Wireless Channel Assignment

This module formalizes Theorem 2 and the Section 3 wireless channel assignment application in
Ghurumuruhan Ganesan, *Dirac-type Theorems for Inhomogenous Random Graphs* (`arXiv:2404.02267`,
Section 2, lines 602–668, and Section 3, lines 673–680):

1. **Empty-crossing bounds and Hall matching criterion (`bipartiteEmptyCrossing`,
   `measureReal_bipartiteEmptyCrossing_le`)**: exponential upper bounds on empty-cut events
   `E(L, R)` between disjoint vertex subsets (Equation (2.17)) and a unified Hall-type balanced
   bipartite bijection bound (`bipartite_hall_perm_prob_ge`).
2. **Theorem 2 (`thm_perfect_matching`, `thm_perfect_matching_even`,
   `tendsto_perfect_matching_one`)**: for constants `0 < β ≤ 1 / 4` and `d₁ > 0` (and any
   `d₂ : ℝ`), there exists `D > 0` such that eventually for all large `n`, whenever
   `p ≥ log n / √n` and `prob` is `(β, d₁, d₂, p)`-nice, the inhomogeneous random graph on `Fin n`
   contains a near-perfect matching with probability at least `1 - exp(-D (log n)²)` (Equation
   (2.16)), hence a spanning `Subgraph.IsPerfectMatching` when `Even n`, and probability `→ 1` as
   `n → ∞`.
3. **Section 3 wireless channel assignment (`exceedanceProb`, `IsNiceChannelProb`,
   `HasValidChannelAssignment`, `channel_assignment_prob_ge`, `tendsto_channel_assignment_one`)**:
   for independent fading gains `{Z(u, v)}_{u, v ∈ Fin n}` and threshold `λ`, if the exceedance
   probabilities `p(u, v) = ℙ(Z(u, v) > λ)` satisfy the bipartite nice condition on `K_{n, n}`
   with `0 < β ≤ 1 / 2`, `d₁ > 0`, and `p ≥ log n / √n`, then with probability at least
   `1 - exp(-D (log n)²)` (and `→ 1` as `n → ∞`) there exists a bijective channel assignment
   giving every user a distinct channel of fading gain strictly above `λ` (hence at least `λ`).

## Main declarations

- `Papers.arxiv_2404_02267.bipartiteEmptyCrossing`,
  `Papers.arxiv_2404_02267.measureReal_bipartiteEmptyCrossing_le`.
- `Papers.arxiv_2404_02267.thm_perfect_matching`,
  `Papers.arxiv_2404_02267.thm_perfect_matching_even`,
  `Papers.arxiv_2404_02267.tendsto_perfect_matching_one`.
- `Papers.arxiv_2404_02267.exceedanceProb`,
  `Papers.arxiv_2404_02267.IsNiceChannelProb`,
  `Papers.arxiv_2404_02267.HasValidChannelAssignment`,
  `Papers.arxiv_2404_02267.channel_assignment_prob_ge`,
  `Papers.arxiv_2404_02267.tendsto_channel_assignment_one`,
  `Papers.arxiv_2404_02267.exists_inhomogeneous_isNiceChannelProb`.

## Source correspondence

- `long_path_inhom_sub.tex` (lines 622–625):
  `bipartiteEmptyCrossing` and `measureReal_bipartiteEmptyCrossing_le`.
- `long_path_inhom_sub.tex` (lines 610–615): `thm_perfect_matching`,
  `thm_perfect_matching_even`, and
  `tendsto_perfect_matching_one`.
- `long_path_inhom_sub.tex` (lines 673–680):
  `exceedanceProb`, `IsNiceChannelProb`, `HasValidChannelAssignment`,
  `channel_assignment_prob_ge`, `tendsto_channel_assignment_one`, and
  `exists_inhomogeneous_isNiceChannelProb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02267

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset Topology

/-! ### 1. Empty-crossing bounds and core Hall bipartite bijection engine -/

section BipartiteHallEngine

/-- Empty-crossing event `E(L, R)` (`arXiv:2404.02267`, line 622): the set of graphs on `V` having
no edge with one endpoint in `L` and the other in `R`. -/
def bipartiteEmptyCrossing {V : Type*} (L R : Finset V) : Set (SimpleGraph V) :=
  {G | ∀ u ∈ L, ∀ v ∈ R, ¬ G.Adj u v}

/-- Definitional unfolding of `bipartiteEmptyCrossing`. -/
theorem bipartiteEmptyCrossing_def {V : Type*} (L R : Finset V) :
    bipartiteEmptyCrossing L R = {G | ∀ u ∈ L, ∀ v ∈ R, ¬ G.Adj u v} := by
  rfl

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a K)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a K)
    have hK0 : 0 ≤ ∏ x ∈ K, f x :=
      Finset.prod_nonneg fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hag
      (ih (fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      hK0 (ha0.trans hag)

/-- Exponential upper bound on `ℙ(E(L, R))` for disjoint vertex sets `L, R` (generalizing Equation
(2.17) of `arXiv:2404.02267`):
`ℙ(E(L, R)) ≤ exp(- ∑_{u ∈ L} ∑_{v ∈ R} prob s(u, v))`. -/
theorem measureReal_bipartiteEmptyCrossing_le {V : Type*} [Fintype V]
    (prob : Sym2 V → unitInterval) {L R : Finset V} (hLR : Disjoint L R) :
    (inhomogeneousRandomMeasure V prob).real (bipartiteEmptyCrossing L R) ≤
      Real.exp (-∑ u ∈ L, ∑ v ∈ R, (prob s(u, v) : ℝ)) := by
  classical
  let B : Finset (Sym2 V) := (L ×ˢ R).image fun x ↦ s(x.1, x.2)
  have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨huL, hvR⟩ := Finset.mem_product.mp huv
    rw [Sym2.mk_isDiag_iff]
    intro hEq
    exact Finset.disjoint_left.mp hLR huL (hEq ▸ hvR)
  have hcyl_eq : bipartiteEmptyCrossing L R =
      {G : SimpleGraph V |
        (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
        (∀ e ∈ B, e ∉ G.edgeSet)} := by
    ext G
    simp only [bipartiteEmptyCrossing, B, Set.mem_ofPred_eq, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, true_and, Finset.mem_image, Finset.mem_product,
      Prod.exists, forall_exists_index, and_imp]
    constructor
    · intro h e u v huL hvR hEq heG
      rw [← hEq] at heG
      exact h u huL v hvR (G.mem_edgeSet.mp heG)
    · intro h u huL v hvR hadj
      exact h s(u, v) u v huL hvR rfl (G.mem_edgeSet.mpr hadj)
  have hcyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder (V := V) prob
    (A := ∅) (B := B) (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB_nd
    (Finset.disjoint_empty_left _)
  have hprod_eq : ∏ e ∈ B, (1 - (prob e : ℝ)) = ∏ x ∈ L ×ˢ R, (1 - (prob s(x.1, x.2) : ℝ)) := by
    refine Finset.prod_image ?_
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨_, hv₂⟩ := Finset.mem_product.mp h₂
    rcases Sym2.eq_iff.mp hEq with ⟨hu, hv⟩ | ⟨huv, _⟩
    · exact Prod.ext hu hv
    · exact False.elim (Finset.disjoint_left.mp hLR hu₁ (huv ▸ hv₂))
  have hnn : 0 ≤ ∏ x ∈ L ×ˢ R, (1 - (prob s(x.1, x.2) : ℝ)) :=
    Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (prob s(x.1, x.2)).2.2
  have hreal :
      (inhomogeneousRandomMeasure V prob).real (bipartiteEmptyCrossing L R) =
        ∏ x ∈ L ×ˢ R, (1 - (prob s(x.1, x.2) : ℝ)) := by
    rw [measureReal_def, hcyl_eq, hcyl, Finset.prod_empty, one_mul, hprod_eq,
      ENNReal.toReal_ofReal hnn]
  rw [hreal, ← Finset.sum_product', ← Finset.sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod_nonneg (L ×ˢ R) _ _ (fun x _ ↦ sub_nonneg.mpr (prob s(x.1, x.2)).2.2)
    fun x _ ↦ by linarith [Real.add_one_le_exp (-(prob s(x.1, x.2) : ℝ))]

private lemma nat_choose_le_pow_pm (m s : ℕ) : m.choose s ≤ m ^ s := by
  induction m generalizing s with
  | zero => cases s <;> simp
  | succ m ih =>
    cases s with
    | zero => simp
    | succ s =>
      rw [Nat.choose_succ_succ]
      cases s with
      | zero => simp; omega
      | succ s' =>
        have h1 := ih (s' + 1)
        have h2 := ih (s' + 2)
        have hpow : m ^ (s' + 1) + m ^ (s' + 2) ≤ (m + 1) ^ (s' + 2) := by
          calc
            m ^ (s' + 1) + m ^ (s' + 2) = m ^ s' * (m + m ^ 2) := by ring
            _ ≤ (m + 1) ^ s' * (m + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ m) s') (by nlinarith)
            _ = (m + 1) ^ (s' + 2) := by ring
        exact (Nat.add_le_add h1 h2).trans hpow

private lemma mul_one_sub_sum_geom_pm {r : ℝ} (k : ℕ) :
    (1 - r) * ∑ a ∈ Finset.Icc 1 (k + 1), r ^ a = r - r ^ (k + 2) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    ring

private lemma sum_geom_Icc_le_two_mul_pm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 m, r ^ a ≤ 2 * r := by
  cases m with
  | zero => simp; linarith
  | succ k =>
    have htel := mul_one_sub_sum_geom_pm (r := r) k
    have hrk : 0 ≤ r ^ (k + 2) := pow_nonneg hr0 _
    nlinarith

private lemma sum_biUnion_nonneg_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ K.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ K.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ t a ∩ K.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

private lemma measureReal_union_le_pm {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (s₁ s₂ : Set Ω) :
    P.real (s₁ ∪ s₂) ≤ P.real s₁ + P.real s₂ := by
  simp only [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P s₁, measure_ne_top P s₂⟩)
    (measure_union_le s₁ s₂)).trans
    (ENNReal.toReal_add (measure_ne_top P s₁) (measure_ne_top P s₂)).le

private lemma measureReal_biUnion_le_pm {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (J : Finset ι) (f : ι → Set Ω) :
    P.real (⋃ x ∈ J, f x) ≤ ∑ x ∈ J, P.real (f x) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le_pm P (f a) (⋃ x ∈ K, f x)).trans (add_le_add le_rfl ih)

private lemma measureReal_le_one_pm {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) : P.real A ≤ 1 := by
  have hle : P A ≤ 1 := (measure_mono (Set.subset_univ A)).trans_eq measure_univ
  simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- One-sided union bound over empty-crossing pairs `(S, T)` with `1 ≤ S.card`,
`S.card + T.card = m + 1`, and `m + 1 ≤ 2 * T.card`. -/
private lemma half_pairs_empty_prob_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] {m : ℕ} (hm1 : 1 ≤ m) (A : Fin m × Fin m → Set Ω) {μ_min : ℝ}
    (hcyl : ∀ S T : Finset (Fin m),
      P.real {ω | ∀ i ∈ S, ∀ j ∈ T, ω ∉ A (i, j)} ≤
        Real.exp (-∑ i ∈ S, ∑ j ∈ T, P.real (A (i, j))))
    (hrow : ∀ T : Finset (Fin m), m + 1 ≤ 2 * T.card → ∀ i : Fin m,
      μ_min ≤ ∑ j ∈ T, P.real (A (i, j)))
    (hlog_m : 4 * Real.log (m : ℝ) ≤ μ_min)
    (hlog2 : 2 * Real.log 2 ≤ μ_min) :
    let Pairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
      Finset.univ.filter fun p ↦
        1 ≤ p.1.card ∧ p.1.card + p.2.card = m + 1 ∧ m + 1 ≤ 2 * p.2.card
    P.real (⋃ p ∈ Pairs, {ω | ∀ i ∈ p.1, ∀ j ∈ p.2, ω ∉ A (i, j)}) ≤
      2 * Real.exp (-μ_min / 2) := by
  intro Pairs
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hterm_le : ∀ p ∈ Pairs,
      P.real {ω | ∀ i ∈ p.1, ∀ j ∈ p.2, ω ∉ A (i, j)} ≤
        Real.exp (-(p.1.card : ℝ) * μ_min) := by
    intro p hp
    obtain ⟨_, _, _, h2T⟩ := Finset.mem_filter.mp hp
    have hsum : (p.1.card : ℝ) * μ_min ≤ ∑ i ∈ p.1, ∑ j ∈ p.2, P.real (A (i, j)) := by
      calc
        (p.1.card : ℝ) * μ_min = ∑ _i ∈ p.1, μ_min := by simp
        _ ≤ ∑ i ∈ p.1, ∑ j ∈ p.2, P.real (A (i, j)) :=
          Finset.sum_le_sum fun i _ ↦ hrow p.2 h2T i
    exact (hcyl p.1 p.2).trans (Real.exp_le_exp.mpr (by linarith))
  let AllSum : Finset (Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ.filter fun p ↦ 1 ≤ p.1.card ∧ p.1.card + p.2.card = m + 1
  have hPairs_sub : Pairs ⊆ AllSum := fun p hp ↦ by
    obtain ⟨_, h1, h2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1, h2⟩
  let Layer : ℕ → Finset (Finset (Fin m) × Finset (Fin m)) := fun a ↦
    ((Finset.univ : Finset (Fin m)).powersetCard a) ×ˢ
      (((Finset.univ : Finset (Fin m)).powersetCard (a - 1)).image fun C ↦ Finset.univ \ C)
  have hAllSum_sub : AllSum ⊆ (Finset.Icc 1 m).biUnion Layer := by
    rintro ⟨S, T⟩ hp
    obtain ⟨_, hS1, hsum_eq⟩ := Finset.mem_filter.mp hp
    dsimp only at hS1 hsum_eq
    have hSm : S.card ≤ m := by simpa using Finset.card_le_univ S
    have hTm : T.card ≤ m := by simpa using Finset.card_le_univ T
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSm⟩, ?_⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨Finset.univ \ T, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin]
      omega
    · ext x; simp
  have hLayer_card : ∀ a ∈ Finset.Icc 1 m, (Layer a).card ≤ m ^ (2 * a) := by
    intro a ha
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
    have hprod_c : (Layer a).card ≤ m.choose a * m.choose (a - 1) := by
      dsimp only [Layer]
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      refine Nat.mul_le_mul_left _ (Finset.card_image_le.trans ?_)
      simp
    have hc1 := nat_choose_le_pow_pm m a
    have hc2 := nat_choose_le_pow_pm m (a - 1)
    have hpow_le : m ^ a * m ^ (a - 1) ≤ m ^ (2 * a) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right hm1 (by omega)
    exact hprod_c.trans ((Nat.mul_le_mul hc1 hc2).trans hpow_le)
  calc
    P.real (⋃ p ∈ Pairs, {ω | ∀ i ∈ p.1, ∀ j ∈ p.2, ω ∉ A (i, j)})
      ≤ ∑ p ∈ Pairs, P.real {ω | ∀ i ∈ p.1, ∀ j ∈ p.2, ω ∉ A (i, j)} :=
        measureReal_biUnion_le_pm P Pairs _
    _ ≤ ∑ p ∈ Pairs, Real.exp (-(p.1.card : ℝ) * μ_min) :=
        Finset.sum_le_sum hterm_le
    _ ≤ ∑ p ∈ (Finset.Icc 1 m).biUnion Layer, Real.exp (-(p.1.card : ℝ) * μ_min) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hPairs_sub.trans hAllSum_sub)
          (fun _ _ _ ↦ (Real.exp_pos _).le)
    _ ≤ ∑ a ∈ Finset.Icc 1 m, ∑ p ∈ Layer a, Real.exp (-(p.1.card : ℝ) * μ_min) :=
        sum_biUnion_nonneg_le (Finset.Icc 1 m) Layer _ fun _ ↦ (Real.exp_pos _).le
    _ ≤ ∑ a ∈ Finset.Icc 1 m, (Real.exp (-μ_min / 2)) ^ a := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hconst : ∑ p ∈ Layer a, Real.exp (-(p.1.card : ℝ) * μ_min) =
            ((Layer a).card : ℝ) * Real.exp (-(a : ℝ) * μ_min) := by
          trans ∑ _p ∈ Layer a, Real.exp (-(a : ℝ) * μ_min)
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [(Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2]
          · simp
        rw [hconst, ← Real.exp_nat_mul]
        have hcard_r : ((Layer a).card : ℝ) ≤ ((m : ℝ) ^ (2 * a)) := by
          exact_mod_cast hLayer_card a ha
        have hpow_exp : (m : ℝ) ^ (2 * a) = Real.exp ((2 * (a : ℝ)) * Real.log (m : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, Nat.cast_mul, Nat.cast_ofNat,
            mul_comm]
        calc
          ((Layer a).card : ℝ) * Real.exp (-(a : ℝ) * μ_min)
            ≤ (m : ℝ) ^ (2 * a) * Real.exp (-(a : ℝ) * μ_min) :=
              mul_le_mul_of_nonneg_right hcard_r (Real.exp_pos _).le
          _ = Real.exp ((2 * (a : ℝ)) * Real.log (m : ℝ) + (-(a : ℝ) * μ_min)) := by
              rw [hpow_exp, Real.exp_add]
          _ ≤ Real.exp ((a : ℝ) * (-μ_min / 2)) := by
              refine Real.exp_le_exp.mpr ?_
              have ha_nn : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
              have hm_log := mul_le_mul_of_nonneg_left hlog_m ha_nn
              linarith
    _ ≤ 2 * Real.exp (-μ_min / 2) := by
        refine sum_geom_Icc_le_two_mul_pm (Real.exp_pos _).le ?_ m
        have hle : Real.exp (-μ_min / 2) ≤ Real.exp (-Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div] at hle

/-- Core Hall bijection bound on `Fin m`: if independent-like bipartite edge events
`A : Fin m × Fin m → Set Ω` satisfy exponential empty-crossing bounds and row/column expectation
sums `≥ μ_min` on subsets of size `≥ ⌈(m + 1) / 2⌉`, then a bijective matching
`perm : Fin m ≃ Fin m` with `∀ i, ω ∈ A (i, perm i)` fails with probability at most
`exp(-μ_min / 4)`. -/
private lemma bipartite_hall_perm_prob_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (hm1 : 1 ≤ m)
    {A : Fin m × Fin m → Set Ω} (hA_meas : ∀ e, MeasurableSet (A e))
    {μ_min : ℝ}
    (hcyl : ∀ S T : Finset (Fin m),
      P.real {ω | ∀ i ∈ S, ∀ j ∈ T, ω ∉ A (i, j)} ≤
        Real.exp (-∑ i ∈ S, ∑ j ∈ T, P.real (A (i, j))))
    (hrow : ∀ T : Finset (Fin m), m + 1 ≤ 2 * T.card → ∀ i : Fin m,
      μ_min ≤ ∑ j ∈ T, P.real (A (i, j)))
    (hcol : ∀ S : Finset (Fin m), m + 1 ≤ 2 * S.card → ∀ j : Fin m,
      μ_min ≤ ∑ i ∈ S, P.real (A (i, j)))
    (hlog_m : 4 * Real.log (m : ℝ) ≤ μ_min)
    (hlog4 : 4 * Real.log 4 ≤ μ_min) :
    1 - Real.exp (-μ_min / 4) ≤
      P.real {ω | ∃ perm : Fin m ≃ Fin m, ∀ i : Fin m, ω ∈ A (i, perm i)} := by
  have hlog2 : 2 * Real.log 2 ≤ μ_min := by
    have h02 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  let Good : Set Ω := {ω | ∃ perm : Fin m ≃ Fin m, ∀ i : Fin m, ω ∈ A (i, perm i)}
  have hGood_meas : MeasurableSet Good := by
    have hEq : Good = ⋃ perm : Fin m ≃ Fin m, ⋂ i : Fin m, A (i, perm i) := by
      ext ω; simp [Good]
    rw [hEq]
    exact MeasurableSet.iUnion fun perm ↦ MeasurableSet.iInter fun i ↦ hA_meas (i, perm i)
  let Pairs₁ : Finset (Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ.filter fun p ↦
      1 ≤ p.1.card ∧ p.1.card + p.2.card = m + 1 ∧ m + 1 ≤ 2 * p.2.card
  let Pairs₂ : Finset (Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ.filter fun p ↦
      1 ≤ p.1.card ∧ p.1.card + p.2.card = m + 1 ∧ m + 1 ≤ 2 * p.2.card
  let A_swap : Fin m × Fin m → Set Ω := fun e ↦ A (e.2, e.1)
  have hcompl_sub : Goodᶜ ⊆
      (⋃ p ∈ Pairs₁, {ω | ∀ i ∈ p.1, ∀ j ∈ p.2, ω ∉ A (i, j)}) ∪
        (⋃ p ∈ Pairs₂, {ω | ∀ j ∈ p.1, ∀ i ∈ p.2, ω ∉ A_swap (j, i)}) := by
    intro ω hω
    classical
    let t : Fin m → Finset (Fin m) := fun i ↦ Finset.univ.filter fun j ↦ ω ∈ A (i, j)
    have hnot_inj : ¬ ∃ f : Fin m → Fin m, Function.Injective f ∧ ∀ i, f i ∈ t i := by
      rintro ⟨f, hfinj, hfmem⟩
      apply hω
      let perm : Fin m ≃ Fin m :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      exact ⟨perm, fun i ↦ (Finset.mem_filter.mp (hfmem i)).2⟩
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨S₀, hlt⟩ := hnot_inj
    let N₀ := S₀.biUnion t
    have hN₀_lt : N₀.card < S₀.card := hlt
    have hS₀_1 : 1 ≤ S₀.card := by omega
    have hS₀_m : S₀.card ≤ m := by simpa using Finset.card_le_univ S₀
    have hcompl_card : m + 1 - S₀.card ≤ (Finset.univ \ N₀).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ N₀),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq hcompl_card
    have hT₀_1 : 1 ≤ T₀.card := by omega
    have hsum_m1 : S₀.card + T₀.card = m + 1 := by omega
    have hno_edge : ∀ i ∈ S₀, ∀ j ∈ T₀, ω ∉ A (i, j) := by
      intro i hiS j hjT hmem
      have hj_notN : j ∉ N₀ := (Finset.mem_sdiff.mp (hT₀_sub hjT)).2
      exact hj_notN
        (Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩⟩)
    by_cases hcmp : m + 1 ≤ 2 * T₀.card
    · left
      exact Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (S₀, T₀), hS₀_1, hsum_m1, hcmp⟩) hno_edge
    · right
      have hcmp2 : m + 1 ≤ 2 * S₀.card := by omega
      refine Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (T₀, S₀), hT₀_1, by dsimp only; omega, hcmp2⟩) ?_
      intro j hjT i hiS
      exact hno_edge i hiS j hjT
  have hb1 := half_pairs_empty_prob_le P hm1 A hcyl hrow hlog_m hlog2
  have hb2 := half_pairs_empty_prob_le P hm1 A_swap
    (fun S T ↦ by
      rw [Finset.sum_comm]
      have hev : {ω | ∀ j ∈ S, ∀ i ∈ T, ω ∉ A_swap (j, i)} =
          {ω | ∀ i ∈ T, ∀ j ∈ S, ω ∉ A (i, j)} := by
        ext ω; simp only [A_swap, Set.mem_ofPred_eq]
        exact ⟨fun h i hi j hj ↦ h j hj i hi, fun h j hj i hi ↦ h i hi j hj⟩
      rw [hev]
      exact hcyl T S)
    hcol hlog_m hlog2
  have hcompl_le : P.real Goodᶜ ≤ Real.exp (-μ_min / 4) := by
    have hu : P.real Goodᶜ ≤ 2 * Real.exp (-μ_min / 2) + 2 * Real.exp (-μ_min / 2) := by
      have hmono : P.real Goodᶜ ≤ _ :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hcompl_sub)
      exact hmono.trans ((measureReal_union_le_pm P _ _).trans (add_le_add hb1 hb2))
    have h4exp : 4 * Real.exp (-μ_min / 2) ≤ Real.exp (-μ_min / 4) := by
      calc
        4 * Real.exp (-μ_min / 2) = Real.exp (Real.log 4 + (-μ_min / 2)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (-μ_min / 4) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsum1 : P.real Good + P.real Goodᶜ = 1 := by
    have hu : P (Good ∪ Goodᶜ) = P Good + P Goodᶜ :=
      measure_union disjoint_compl_right hGood_meas.compl
    rw [Set.union_compl_self, measure_univ] at hu
    have hadd := ENNReal.toReal_add (measure_ne_top P Good) (measure_ne_top P Goodᶜ)
    simp only [measureReal_def]; rw [← hadd, ← hu, ENNReal.toReal_one]
  linarith

private lemma log_le_two_sqrt {n : ℕ} (hn1 : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_sq : Real.log (Real.sqrt (n : ℝ)) = (1 / 2) * Real.log (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hn_pos]
  have hle := Real.log_le_sub_one_of_pos hs_pos
  linarith

private lemma sqrt_mul_log_le_np {n : ℕ} (hn1 : 1 ≤ n) {p : ℝ}
    (hp : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ p) :
    Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * p := by
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hmul := mul_le_mul_of_nonneg_left hp hn_nn
  have hlhs : (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_nn
    calc
      (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
          (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
            rw [hsq]
      _ = Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
            field_simp [hs_pos.ne']
  rwa [hlhs] at hmul

end BipartiteHallEngine

/-! ### 2. Proof of Theorem 2 (`thm_perfect_matching`) -/

section TheoremTwo

private lemma hasNearPerfectMatching_of_bipartite_perm {n : ℕ} {G : SimpleGraph (Fin n)}
    (leftEmb rightEmb : Fin (n / 2) ↪ Fin n)
    (hdisj : Disjoint (Set.range leftEmb) (Set.range rightEmb))
    (hcov : ∀ v : Fin n, v ∉ Set.range leftEmb ∪ Set.range rightEmb → v.1 = 2 * (n / 2))
    (perm : Fin (n / 2) ≃ Fin (n / 2))
    (hadj : ∀ i : Fin (n / 2), G.Adj (leftEmb i) (rightEmb (perm i))) :
    HasNearPerfectMatching G := by
  let m := n / 2
  let M : G.Subgraph :=
    { verts := Set.range leftEmb ∪ Set.range rightEmb
      Adj := fun u v ↦
        (∃ i : Fin m, u = leftEmb i ∧ v = rightEmb (perm i)) ∨
          (∃ i : Fin m, v = leftEmb i ∧ u = rightEmb (perm i))
      adj_sub := by
        rintro u v (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact hadj i
        · exact (hadj i).symm
      edge_vert := by
        rintro u v (⟨i, rfl, _⟩ | ⟨i, _, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨perm i, rfl⟩
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hm_match : M.IsMatching := by
    rintro v (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨rightEmb (perm i), Or.inl ⟨i, rfl, rfl⟩, ?_⟩
      rintro w (⟨i', hi', rfl⟩ | ⟨i', _, hi'⟩)
      · rw [leftEmb.injective hi']
      · exact False.elim (Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨perm i', hi'.symm⟩)
    · refine ⟨leftEmb (perm.symm j), Or.inr ⟨perm.symm j, rfl, by simp⟩, ?_⟩
      rintro w (⟨i', hi', _⟩ | ⟨i', rfl, hj'⟩)
      · exact False.elim (Set.disjoint_left.mp hdisj ⟨i', hi'.symm⟩ ⟨j, rfl⟩)
      · have hperm : perm i' = j := rightEmb.injective hj'.symm
        rw [← hperm, perm.symm_apply_apply]
  rw [hasNearPerfectMatching_iff]
  refine ⟨M, isNearPerfectMatching_iff.mpr ⟨hm_match, ?_⟩⟩
  rw [hm_match.support_eq_verts]
  by_cases hodd : 2 * m < n
  · let rem : Fin n := ⟨2 * m, hodd⟩
    have hsub : Set.univ \ M.verts ⊆ ({rem} : Set (Fin n)) := by
      rintro v ⟨_, hvnot⟩
      exact Set.mem_singleton_iff.mpr (Fin.ext (hcov v hvnot))
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · have hempty : Set.univ \ M.verts = ∅ := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false,
        Decidable.not_not]
      by_contra hvnot
      have hv_eq := hcov v hvnot
      have hv_lt := v.2
      omega
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 1

/-- **Theorem 2** (`\label{thm_match}`, Equation (2.16) of `arXiv:2404.02267`): let
`0 < β ≤ 1 / 4` and `d₁ > 0` be constants (and `d₂ : ℝ` arbitrary). Then there exists a constant
`D > 0` such that eventually for all large `n`, for every `p ≥ log n / √n` and every
`(β, d₁, d₂, p)`-nice edge-probability assignment `prob` on `Fin n`, the inhomogeneous random graph
contains a near-perfect matching with probability at least `1 - exp(-D (log n)²)`. -/
theorem thm_perfect_matching {β d₁ d₂ : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 4) (hd₁ : 0 < d₁) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (p : ℝ) (prob : Sym2 (Fin n) → unitInterval),
        Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ p →
        IsNiceProbAssignment β d₁ d₂ p prob →
          1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2) ≤
            (inhomogeneousRandomMeasure (Fin n) prob).real {G | HasNearPerfectMatching G} := by
  let D : ℝ := d₁ * β / 8
  have hD_pos : 0 < D := by positivity
  refine ⟨D, hD_pos, ?_⟩
  have h_sqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    have hEq : (fun n : ℕ ↦ Real.sqrt (n : ℝ)) = fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) := by
      ext n; exact Real.sqrt_eq_rpow (n : ℝ)
    rw [hEq]
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h_log_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let S_thresh : ℝ := max (4 / (d₁ * β) + 1) (4 * Real.log 4 / (d₁ * β) + 1)
  filter_upwards [eventually_ge_atTop 16,
    h_log_atTop.eventually (eventually_ge_atTop 1),
    h_sqrt_atTop.eventually (eventually_ge_atTop S_thresh)] with n hn16 hlog_ge1 hS
  intro p prob hp hNice
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < p :=
    (div_pos (zero_lt_one.trans_le hlog_ge1) (Real.sqrt_pos.mpr hn_pos)).trans_le hp
  let m : ℕ := n / 2
  have hm1 : 1 ≤ m := by omega
  let leftEmb : Fin m ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, by have := i.2; omega⟩, fun a b h ↦ by
      dsimp only at h
      exact Fin.ext (by simpa using Fin.ext_iff.mp h)⟩
  let rightEmb : Fin m ↪ Fin n :=
    ⟨fun j ↦ ⟨m + j.1, by have := j.2; omega⟩, fun a b h ↦ by
      dsimp only at h
      have hv : m + a.1 = m + b.1 := by simpa using Fin.ext_iff.mp h
      exact Fin.ext (by omega)⟩
  have hLR_disj : Disjoint (Set.range leftEmb) (Set.range rightEmb) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hEq⟩
    have hv : m + j.1 = i.1 := congrArg Fin.val hEq
    have hi2 := i.2
    omega
  let A : Fin m × Fin m → Set (SimpleGraph (Fin n)) :=
    fun e ↦ {G | G.Adj (leftEmb e.1) (rightEmb e.2)}
  set μ := inhomogeneousRandomMeasure (Fin n) prob
  have hA_real : ∀ i j : Fin m, μ.real (A (i, j)) = (prob s(leftEmb i, rightEmb j) : ℝ) := by
    intro i j
    have hnd : ¬ (s(leftEmb i, rightEmb j) : Sym2 (Fin n)).IsDiag := by
      rw [Sym2.mk_isDiag_iff]; intro hEq
      exact Set.disjoint_left.mp hLR_disj ⟨i, rfl⟩ ⟨j, hEq.symm⟩
    have hset : A (i, j) = {G : SimpleGraph (Fin n) | s(leftEmb i, rightEmb j) ∈ G.edgeSet} := by
      ext G; simp [A]
    rw [hset]
    exact SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem prob hnd
  have hcyl : ∀ S T : Finset (Fin m),
      μ.real {G | ∀ i ∈ S, ∀ j ∈ T, G ∉ A (i, j)} ≤
        Real.exp (-∑ i ∈ S, ∑ j ∈ T, μ.real (A (i, j))) := by
    intro S T
    let L := S.map leftEmb
    let R := T.map rightEmb
    have hdisj_LR : Disjoint L R := by
      refine Finset.disjoint_left.mpr fun x hxL hxR ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxL
      obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp hxR
      exact Set.disjoint_left.mp hLR_disj ⟨i, rfl⟩ ⟨j, hEq⟩
    have hev_eq : {G | ∀ i ∈ S, ∀ j ∈ T, G ∉ A (i, j)} = bipartiteEmptyCrossing L R := by
      ext G; simp [A, L, R, bipartiteEmptyCrossing]
    have hsum_eq : ∑ u ∈ L, ∑ v ∈ R, (prob s(u, v) : ℝ) =
        ∑ i ∈ S, ∑ j ∈ T, μ.real (A (i, j)) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ (hA_real i j).symm
    rw [hev_eq, ← hsum_eq]
    exact measureReal_bipartiteEmptyCrossing_le prob hdisj_LR
  let r₀ : ℕ := Nat.ceil (β * (n : ℝ))
  have hr₀_ge : β * (n : ℝ) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hβn_le : β * (n : ℝ) ≤ (n : ℝ) / 4 := by
    linarith [mul_le_mul_of_nonneg_right hβ hn_pos.le]
  have hr₀_lt : (r₀ : ℝ) < (n : ℝ) / 4 + 1 := by
    have hlt := Nat.ceil_lt_add_one (mul_pos hβ0 hn_pos).le
    linarith
  have h2r₀_le : 2 * r₀ + 2 ≤ n := by
    have h4 : 4 * r₀ < n + 4 := by
      have : (4 * (r₀ : ℝ)) < (n : ℝ) + 4 := by linarith
      exact_mod_cast this
    omega
  have hnice_sub : ∀ (u : Fin n) (W : Finset (Fin n)), u ∉ W → m + 1 ≤ 2 * W.card →
      d₁ * β * (n : ℝ) * p ≤ ∑ w ∈ W, (prob s(u, w) : ℝ) := by
    intro u W huW hW_half
    have hW_gt : (n : ℝ) / 4 < (W.card : ℝ) := by
      have h4W : n + 1 ≤ 4 * W.card := by omega
      have h4Wr : (n : ℝ) + 1 ≤ 4 * (W.card : ℝ) := by exact_mod_cast h4W
      linarith
    have hr₀_le_W : r₀ ≤ W.card := Nat.ceil_le.mpr (hβn_le.trans hW_gt.le)
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hr₀_le_W
    have huS₁ : u ∉ S₁ := fun hm ↦ huW (hS₁_sub hm)
    classical
    let Rem₁ := Finset.univ \ insert u S₁
    have hRem₁_card : 1 + r₀ ≤ Rem₁.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem huS₁, hS₁_card]
      omega
    have hRem₁_ne : Rem₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvRem₁⟩ := hRem₁_ne
    have hvu : u ≠ v := fun hEq ↦
      (Finset.mem_sdiff.mp hvRem₁).2 (hEq ▸ Finset.mem_insert_self u S₁)
    have hvS₁ : v ∉ S₁ := fun hm ↦
      (Finset.mem_sdiff.mp hvRem₁).2 (Finset.mem_insert_of_mem hm)
    let Rem₂ := Rem₁.erase v
    have hRem₂_card : r₀ ≤ Rem₂.card := by
      rw [Finset.card_erase_of_mem hvRem₁]; omega
    obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hRem₂_card
    have hdisj12 : Disjoint S₁ S₂ := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hxRem₁ := Finset.mem_of_mem_erase (hS₂_sub hx2)
      exact (Finset.mem_sdiff.mp hxRem₁).2 (Finset.mem_insert_of_mem hx1)
    have huS₂ : u ∉ S₂ := fun hm ↦
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hS₂_sub hm))).2 (Finset.mem_insert_self u S₁)
    have hvS₂ : v ∉ S₂ := fun hm ↦ Finset.ne_of_mem_erase (hS₂_sub hm) rfl
    have h1 := (isNiceProbAssignment_iff.mp hNice u v hvu S₁ S₂ hdisj12 huS₁ huS₂ hvS₁ hvS₂
      (hS₁_card.trans hS₂_card.symm) (by rwa [Fintype.card_fin, hS₁_card])).1
    have hsub_sum : ∑ w ∈ S₁, (prob s(u, w) : ℝ) ≤ ∑ w ∈ W, (prob s(u, w) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun w _ _ ↦ (prob s(u, w)).2.1
    have hd1_mono : d₁ * (β * (n : ℝ)) * p ≤ d₁ * (S₁.card : ℝ) * p := by
      rw [hS₁_card]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr₀_ge hd₁.le) hp_pos.le
    linarith
  set μ_min : ℝ := d₁ * β * (n : ℝ) * p
  have hrow : ∀ T : Finset (Fin m), m + 1 ≤ 2 * T.card → ∀ i : Fin m,
      μ_min ≤ ∑ j ∈ T, μ.real (A (i, j)) := by
    intro T hT i
    have hsum_eq : ∑ j ∈ T, μ.real (A (i, j)) =
        ∑ w ∈ T.map rightEmb, (prob s(leftEmb i, w) : ℝ) := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ hA_real i j
    rw [hsum_eq]
    refine hnice_sub (leftEmb i) (T.map rightEmb) ?_ (by simpa using hT)
    intro hm
    obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp hm
    exact Set.disjoint_left.mp hLR_disj ⟨i, rfl⟩ ⟨j, hEq⟩
  have hcol : ∀ S : Finset (Fin m), m + 1 ≤ 2 * S.card → ∀ j : Fin m,
      μ_min ≤ ∑ i ∈ S, μ.real (A (i, j)) := by
    intro S hS j
    have hsum_eq : ∑ i ∈ S, μ.real (A (i, j)) =
        ∑ w ∈ S.map leftEmb, (prob s(rightEmb j, w) : ℝ) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA_real i j, Sym2.eq_swap]
    rw [hsum_eq]
    refine hnice_sub (rightEmb j) (S.map leftEmb) ?_ (by simpa using hS)
    intro hm
    obtain ⟨i, _, hEq⟩ := Finset.mem_map.mp hm
    exact Set.disjoint_left.mp hLR_disj ⟨i, hEq⟩ ⟨j, rfl⟩
  have hnp_ge : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * p := sqrt_mul_log_le_np hn1 hp
  have hdb_pos : 0 < d₁ * β := mul_pos hd₁ hβ0
  have hlog_m : 4 * Real.log (m : ℝ) ≤ μ_min := by
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
    have hlog_mn : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) hm_le_n
    have hS1 : 4 / (d₁ * β) < Real.sqrt (n : ℝ) :=
      lt_of_lt_of_le ((lt_add_one _).trans_le (le_max_left _ _)) hS
    have h4_lt : 4 < Real.sqrt (n : ℝ) * (d₁ * β) := (div_lt_iff₀ hdb_pos).mp hS1
    have h1 : 4 * Real.log (n : ℝ) ≤ (d₁ * β * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hlog_ge1)
    have h2 : (d₁ * β) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ (d₁ * β) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hnp_ge hdb_pos.le
    dsimp only [μ_min]; linarith
  have hlog4 : 4 * Real.log 4 ≤ μ_min := by
    have hS2 : 4 * Real.log 4 / (d₁ * β) < Real.sqrt (n : ℝ) :=
      lt_of_lt_of_le ((lt_add_one _).trans_le (le_max_right _ _)) hS
    have h1 : 4 * Real.log 4 < Real.sqrt (n : ℝ) * (d₁ * β) := (div_lt_iff₀ hdb_pos).mp hS2
    have h2 : (d₁ * β * Real.sqrt (n : ℝ)) * 1 ≤
        (d₁ * β * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    have h3 : (d₁ * β) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ (d₁ * β) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hnp_ge hdb_pos.le
    dsimp only [μ_min]; linarith
  have hhall := bipartite_hall_perm_prob_ge μ hm1 (fun _ ↦ (Set.toFinite _).measurableSet)
    hcyl hrow hcol hlog_m hlog4
  have hrate : D * (Real.log (n : ℝ)) ^ 2 ≤ μ_min / 4 := by
    have hlog_sq := log_le_two_sqrt hn1
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      have hm_log := mul_le_mul_of_nonneg_right hlog_sq (zero_le_one.trans hlog_ge1)
      linarith [sq (Real.log (n : ℝ))]
    have h1 : (d₁ * β / 8) * (Real.log (n : ℝ)) ^ 2 ≤
        (d₁ * β / 4) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      have hm_db := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ d₁ * β / 8)
      linarith
    have h2 : (d₁ * β / 4) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤
        (d₁ * β / 4) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hnp_ge (by positivity)
    dsimp only [D, μ_min]; linarith
  have hexp_D : 1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2) ≤ 1 - Real.exp (-μ_min / 4) := by
    have := Real.exp_le_exp.mpr (show -μ_min / 4 ≤ -D * (Real.log (n : ℝ)) ^ 2 by linarith)
    linarith
  have hsub_match :
      {G : SimpleGraph (Fin n) | ∃ perm : Fin m ≃ Fin m, ∀ i : Fin m, G ∈ A (i, perm i)} ⊆
        {G : SimpleGraph (Fin n) | HasNearPerfectMatching G} := by
    rintro G ⟨perm, hperm⟩
    refine hasNearPerfectMatching_of_bipartite_perm leftEmb rightEmb hLR_disj ?_ perm hperm
    intro v hvnot
    by_cases hlt : v.1 < m
    · exact False.elim (hvnot (Or.inl ⟨⟨v.1, hlt⟩, Fin.ext rfl⟩))
    · by_cases hlt2 : v.1 < 2 * m
      · exact False.elim
          (hvnot (Or.inr ⟨⟨v.1 - m, by omega⟩, Fin.ext (by change m + (v.1 - m) = v.1; omega)⟩))
      · have hv2 : v.1 < n := v.2
        omega
  exact hexp_D.trans
    (hhall.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_match)))

/-- Spanning perfect matching corollary of Theorem 2 on even vertex counts: when `Even n`, under
the hypotheses of Theorem 2, `G` contains a spanning `Subgraph.IsPerfectMatching` with probability
at least `1 - exp(-D (log n)²)`. -/
theorem thm_perfect_matching_even {β d₁ d₂ : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 4) (hd₁ : 0 < d₁) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop,
      Even n →
      ∀ (p : ℝ) (prob : Sym2 (Fin n) → unitInterval),
        Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ p →
        IsNiceProbAssignment β d₁ d₂ p prob →
          1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2) ≤
            (inhomogeneousRandomMeasure (Fin n) prob).real
              {G | ∃ M : G.Subgraph, M.IsPerfectMatching} := by
  obtain ⟨D, hD_pos, hthm⟩ := thm_perfect_matching (d₂ := d₂) hβ0 hβ hd₁
  refine ⟨D, hD_pos, ?_⟩
  filter_upwards [hthm] with n hn heven p prob hp hNice
  have hev_fin : Even (Fintype.card (Fin n)) := by simpa using heven
  have hset_eq : {G : SimpleGraph (Fin n) | HasNearPerfectMatching G} =
      {G : SimpleGraph (Fin n) | ∃ M : G.Subgraph, M.IsPerfectMatching} := by
    ext G
    exact hasNearPerfectMatching_iff_exists_isPerfectMatching hev_fin
  rw [← hset_eq]
  exact hn p prob hp hNice

/-- High-probability asymptotic limit for Theorem 2 (`arXiv:2404.02267`, line 615): for any
sequence of `(β, d₁, d₂, p_n)`-nice probability assignments with `p_n ≥ log n / √n` and
`0 < β ≤ 1 / 4`, `d₁ > 0`, `ℙ(HasNearPerfectMatching G) → 1` as `n → ∞`. -/
theorem tendsto_perfect_matching_one {β d₁ d₂ : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 4) (hd₁ : 0 < d₁)
    (p : ℕ → ℝ) (prob : ∀ n : ℕ, Sym2 (Fin n) → unitInterval)
    (hp : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ p n)
    (hNice : ∀ᶠ n : ℕ in atTop, IsNiceProbAssignment β d₁ d₂ (p n) (prob n)) :
    Tendsto
      (fun n : ℕ ↦ (inhomogeneousRandomMeasure (Fin n) (prob n)).real
        {G | HasNearPerfectMatching G})
      atTop (nhds 1) := by
  obtain ⟨D, hD_pos, hthm⟩ := thm_perfect_matching (d₂ := d₂) hβ0 hβ hd₁
  have htend_low : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2))
      atTop (nhds 1) := by
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsq_atTop : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp hlog_atTop
    have hD_atTop : Tendsto (fun n : ℕ ↦ D * (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hD_pos hsq_atTop
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-D * (Real.log (n : ℝ)) ^ 2)) atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hD_atTop)).congr fun n ↦ by
        dsimp; ring_nf
    simpa using tendsto_const_nhds.sub hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds ?_ ?_
  · filter_upwards [hthm, hp, hNice] with n hn hpn hNn
    exact hn (p n) (prob n) hpn hNn
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one_pm _ _

end TheoremTwo

/-! ### 3. Wireless Channel Assignment Application -/

section ChannelAssignment

/-- Exceedance probability `p(u, v) = ℙ(Z(u, v) > λ)` for user `u` and channel `v`
(`arXiv:2404.02267`, Section 3, line 678). -/
noncomputable def exceedanceProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {n : ℕ} (Z : Fin n × Fin n → Ω → ℝ) (lam : ℝ) (u v : Fin n) : ℝ :=
  P.real {ω | lam < Z (u, v) ω}

/-- Definitional unfolding of `exceedanceProb`. -/
theorem exceedanceProb_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {n : ℕ} (Z : Fin n × Fin n → Ω → ℝ) (lam : ℝ) (u v : Fin n) :
    exceedanceProb P Z lam u v = P.real {ω | lam < Z (u, v) ω} := by
  rfl

/-- Bipartite `(β, d₁, d₂, p)`-nice condition on `K_{n, n}` (`arXiv:2404.02267`, Section 3,
line 678, adapting Equation (2.15) to exceedance probabilities `q : Fin n → Fin n → ℝ`): for
subsets of size `r ≥ β n`, user-side and channel-side linear degree sums are at least `d₁ r p` and
cross-product sums are at least `d₂ r p²`. -/
def IsNiceChannelProb {n : ℕ} (β d₁ d₂ p : ℝ) (q : Fin n → Fin n → ℝ) : Prop :=
  (∀ (u : Fin n) (T : Finset (Fin n)), β * (n : ℝ) ≤ (T.card : ℝ) →
      d₁ * (T.card : ℝ) * p ≤ ∑ v ∈ T, q u v) ∧
    (∀ (v : Fin n) (S : Finset (Fin n)), β * (n : ℝ) ≤ (S.card : ℝ) →
      d₁ * (S.card : ℝ) * p ≤ ∑ u ∈ S, q u v) ∧
    (∀ (u v : Fin n) (S₁ S₂ : Finset (Fin n)), S₁.card = S₂.card →
      β * (n : ℝ) ≤ (S₁.card : ℝ) →
        d₂ * (S₁.card : ℝ) * p ^ 2 ≤ ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, q u w₁ * q w₂ v)

/-- Definitional unfolding of `IsNiceChannelProb`. -/
theorem isNiceChannelProb_def {n : ℕ} (β d₁ d₂ p : ℝ) (q : Fin n → Fin n → ℝ) :
    IsNiceChannelProb β d₁ d₂ p q ↔
      (∀ (u : Fin n) (T : Finset (Fin n)), β * (n : ℝ) ≤ (T.card : ℝ) →
          d₁ * (T.card : ℝ) * p ≤ ∑ v ∈ T, q u v) ∧
        (∀ (v : Fin n) (S : Finset (Fin n)), β * (n : ℝ) ≤ (S.card : ℝ) →
          d₁ * (S.card : ℝ) * p ≤ ∑ u ∈ S, q u v) ∧
        (∀ (u v : Fin n) (S₁ S₂ : Finset (Fin n)), S₁.card = S₂.card →
          β * (n : ℝ) ≤ (S₁.card : ℝ) →
            d₂ * (S₁.card : ℝ) * p ^ 2 ≤ ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, q u w₁ * q w₂ v) := by
  rfl

/-- Concrete non-vacuity witness on `Fin n` (`n ≥ 2`): for every `β > 0` and `0 < q₀ ≤ 1 / 2`,
there exists a genuinely inhomogeneous (non-constant) matrix `q : Fin n → Fin n → [0, 1]` satisfying
`IsNiceChannelProb β 1 1 q₀ q`. -/
theorem exists_inhomogeneous_isNiceChannelProb {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β)
    {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : 2 * q₀ ≤ 1) :
    ∃ q : Fin n → Fin n → ℝ,
      (∀ u v, q u v ∈ Set.Icc (0 : ℝ) 1) ∧
      IsNiceChannelProb β 1 1 q₀ q ∧
      ∃ u₁ v₁ u₂ v₂ : Fin n, q u₁ v₁ ≠ q u₂ v₂ := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let q : Fin n → Fin n → ℝ := fun u v ↦ if u = u₀ ∧ v = v₀ then q₀ else 2 * q₀
  have hge : ∀ u v : Fin n, q₀ ≤ q u v := fun u v ↦ by
    dsimp only [q]; split_ifs <;> linarith
  refine ⟨q, ?_, ?_, u₀, v₀, u₀, v₁, ?_⟩
  · intro u v
    dsimp only [q]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · refine ⟨fun u T _ ↦ ?_, fun v S _ ↦ ?_, fun u v S₁ S₂ hcard hS₁ ↦ ?_⟩
    · calc
        1 * (T.card : ℝ) * q₀ = ∑ _v ∈ T, q₀ := by simp [mul_comm]
        _ ≤ ∑ v ∈ T, q u v := Finset.sum_le_sum fun v _ ↦ hge u v
    · calc
        1 * (S.card : ℝ) * q₀ = ∑ _u ∈ S, q₀ := by simp [mul_comm]
        _ ≤ ∑ u ∈ S, q u v := Finset.sum_le_sum fun u _ ↦ hge u v
    · have hn_pos : 0 < (n : ℝ) := by positivity
      have hr_pos : 0 < (S₁.card : ℝ) := (mul_pos hβ hn_pos).trans_le hS₁
      have hr1 : (1 : ℝ) ≤ (S₁.card : ℝ) := by
        have hnat : 1 ≤ S₁.card := Nat.succ_le_iff.mpr (Nat.cast_pos.mp hr_pos)
        exact_mod_cast hnat
      calc
        1 * (S₁.card : ℝ) * q₀ ^ 2 ≤ (S₁.card : ℝ) * (S₂.card : ℝ) * q₀ ^ 2 := by
          rw [← hcard]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg q₀)
        _ = ∑ _w₁ ∈ S₁, ∑ _w₂ ∈ S₂, q₀ * q₀ := by
          simp [Finset.sum_const, nsmul_eq_mul, sq, mul_left_comm, mul_comm]
        _ ≤ ∑ w₁ ∈ S₁, ∑ w₂ ∈ S₂, q u w₁ * q w₂ v := by
          refine Finset.sum_le_sum fun w₁ _ ↦ Finset.sum_le_sum fun w₂ _ ↦ ?_
          exact mul_le_mul (hge u w₁) (hge w₂ v) hq0.le (hq0.le.trans (hge u w₁))
  · have hne : v₁ ≠ v₀ := by simp [v₀, v₁]
    simp only [q, and_self, ↓reduceIte, hne, and_false]
    linarith

/-- Valid bijective channel assignment above threshold `lam` (`arXiv:2404.02267`, Section 3,
lines 676–678): a bijection `perm : Fin n ≃ Fin n` assigning each user `u` a distinct channel
`perm u` with fading gain `Z (u, perm u) ω > lam`. -/
def HasValidChannelAssignment {Ω : Type*} {n : ℕ} (Z : Fin n × Fin n → Ω → ℝ) (lam : ℝ)
    (ω : Ω) : Prop :=
  ∃ perm : Fin n ≃ Fin n, ∀ u : Fin n, lam < Z (u, perm u) ω

/-- Definitional unfolding of `HasValidChannelAssignment`. -/
theorem hasValidChannelAssignment_def {Ω : Type*} {n : ℕ} (Z : Fin n × Fin n → Ω → ℝ) (lam : ℝ)
    (ω : Ω) :
    HasValidChannelAssignment Z lam ω ↔
      ∃ perm : Fin n ≃ Fin n, ∀ u : Fin n, lam < Z (u, perm u) ω := by
  rfl

/-- Every strict-threshold channel assignment (`Z (u, perm u) ω > lam`) guarantees fading gain at
least `lam` (`Z (u, perm u) ω ≥ lam`) on every assigned user–channel pair. -/
theorem HasValidChannelAssignment.exists_ge {Ω : Type*} {n : ℕ} {Z : Fin n × Fin n → Ω → ℝ}
    {lam : ℝ} {ω : Ω} (h : HasValidChannelAssignment Z lam ω) :
    ∃ perm : Fin n ≃ Fin n, ∀ u : Fin n, lam ≤ Z (u, perm u) ω := by
  obtain ⟨perm, hperm⟩ := h
  exact ⟨perm, fun u ↦ (hperm u).le⟩

/-- **Section 3 Channel Assignment Theorem** (`\label{sec_rand_env}`, `arXiv:2404.02267`,
lines 673–680): for constants `0 < β ≤ 1 / 2` and `d₁ > 0` (and any `d₂ : ℝ`), there exists `D > 0`
such that eventually for all large `n`, for every probability space `(Ω, P)`, mutually independent
measurable fading gains `Z : Fin n × Fin n → Ω → ℝ`, threshold `lam : ℝ`, and `p ≥ log n / √n`
satisfying `IsNiceChannelProb β d₁ d₂ p (exceedanceProb P Z lam)`, a valid bijective channel
assignment exists with probability at least `1 - exp(-D (log n)²)`. -/
theorem channel_assignment_prob_ge {β d₁ d₂ : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) (hd₁ : 0 < d₁) :
    ∃ D > 0, ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Fin n × Fin n → Ω → ℝ) (lam p : ℝ),
        iIndepFun Z P →
        (∀ e, Measurable (Z e)) →
        Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ p →
        IsNiceChannelProb β d₁ d₂ p (exceedanceProb P Z lam) →
          1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2) ≤
            P.real {ω | HasValidChannelAssignment Z lam ω} := by
  let D : ℝ := d₁ * β / 8
  have hD_pos : 0 < D := by positivity
  refine ⟨D, hD_pos, ?_⟩
  have h_sqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    have hEq : (fun n : ℕ ↦ Real.sqrt (n : ℝ)) = fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) := by
      ext n; exact Real.sqrt_eq_rpow (n : ℝ)
    rw [hEq]
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h_log_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let S_thresh : ℝ := max (4 / (d₁ * β) + 1) (4 * Real.log 4 / (d₁ * β) + 1)
  filter_upwards [eventually_ge_atTop 8,
    h_log_atTop.eventually (eventually_ge_atTop 1),
    h_sqrt_atTop.eventually (eventually_ge_atTop S_thresh)] with n hn8 hlog_ge1 hS
  intro Ω _ P _ Z lam p h_indep h_meas hp hNice
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < p :=
    (div_pos (zero_lt_one.trans_le hlog_ge1) (Real.sqrt_pos.mpr hn_pos)).trans_le hp
  let A : Fin n × Fin n → Set Ω := fun e ↦ {ω | lam < Z e ω}
  have hA_meas : ∀ e, MeasurableSet (A e) := fun e ↦ measurableSet_Ioi.preimage (h_meas e)
  have hcyl : ∀ S T : Finset (Fin n),
      P.real {ω | ∀ i ∈ S, ∀ j ∈ T, ω ∉ A (i, j)} ≤
        Real.exp (-∑ i ∈ S, ∑ j ∈ T, P.real (A (i, j))) := by
    intro S T
    have hset : {ω | ∀ i ∈ S, ∀ j ∈ T, ω ∉ A (i, j)} =
        ⋂ e ∈ S ×ˢ T, Z e ⁻¹' Set.Iic lam := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_product, Prod.forall, and_imp,
        Set.mem_preimage, Set.mem_Iic, not_lt]
      exact ⟨fun h a b ha hb ↦ h a ha b hb, fun h i hi j hj ↦ h i j hi hj⟩
    have hprod_meas := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h_indep)
      (S ×ˢ T) (sets := fun _ ↦ Set.Iic lam) (fun _ _ ↦ measurableSet_Iic)
    have htoReal : P.real (⋂ e ∈ S ×ˢ T, Z e ⁻¹' Set.Iic lam) =
        ∏ e ∈ S ×ˢ T, P.real (Z e ⁻¹' Set.Iic lam) := by
      simp only [measureReal_def]
      rw [hprod_meas, ENNReal.toReal_prod]
    have hcompl_prob : ∀ e : Fin n × Fin n,
        P.real (Z e ⁻¹' Set.Iic lam) = 1 - P.real (A e) := by
      intro e
      have hAe_c : Z e ⁻¹' Set.Iic lam = (A e)ᶜ := by ext ω; simp [A, not_lt]
      rw [hAe_c]
      have hu : P (A e ∪ (A e)ᶜ) = P (A e) + P (A e)ᶜ :=
        measure_union disjoint_compl_right (hA_meas e).compl
      rw [Set.union_compl_self, measure_univ] at hu
      have hadd := ENNReal.toReal_add (measure_ne_top P (A e)) (measure_ne_top P (A e)ᶜ)
      have hsum1 : P.real (A e) + P.real (A e)ᶜ = 1 := by
        simp only [measureReal_def]; rw [← hadd, ← hu, ENNReal.toReal_one]
      linarith
    rw [hset, htoReal, ← Finset.sum_product', ← Finset.sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod_nonneg (S ×ˢ T) _ _ (fun _ _ ↦ measureReal_nonneg) fun e _ ↦ ?_
    rw [hcompl_prob e]
    linarith [Real.add_one_le_exp (-P.real (A e))]
  set μ_min : ℝ := d₁ * β * (n : ℝ) * p
  have hrow : ∀ T : Finset (Fin n), n + 1 ≤ 2 * T.card → ∀ i : Fin n,
      μ_min ≤ ∑ j ∈ T, P.real (A (i, j)) := by
    intro T hT i
    have hT_ge : β * (n : ℝ) ≤ (T.card : ℝ) := by
      have h2Tr : (n : ℝ) + 1 ≤ 2 * (T.card : ℝ) := by exact_mod_cast hT
      have hβn : β * (n : ℝ) ≤ (n : ℝ) / 2 := by
        linarith [mul_le_mul_of_nonneg_right hβ hn_pos.le]
      linarith
    have h1 := hNice.1 i T hT_ge
    have hmono : d₁ * (β * (n : ℝ)) * p ≤ d₁ * (T.card : ℝ) * p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_ge hd₁.le) hp_pos.le
    dsimp only [μ_min, exceedanceProb, A] at h1 ⊢
    linarith
  have hcol : ∀ S : Finset (Fin n), n + 1 ≤ 2 * S.card → ∀ j : Fin n,
      μ_min ≤ ∑ i ∈ S, P.real (A (i, j)) := by
    intro S hS j
    have hS_ge : β * (n : ℝ) ≤ (S.card : ℝ) := by
      have h2Sr : (n : ℝ) + 1 ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS
      have hβn : β * (n : ℝ) ≤ (n : ℝ) / 2 := by
        linarith [mul_le_mul_of_nonneg_right hβ hn_pos.le]
      linarith
    have h1 := hNice.2.1 j S hS_ge
    have hmono : d₁ * (β * (n : ℝ)) * p ≤ d₁ * (S.card : ℝ) * p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_ge hd₁.le) hp_pos.le
    dsimp only [μ_min, exceedanceProb, A] at h1 ⊢
    linarith
  have hnp_ge : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * p := sqrt_mul_log_le_np hn1 hp
  have hdb_pos : 0 < d₁ * β := mul_pos hd₁ hβ0
  have hlog_n : 4 * Real.log (n : ℝ) ≤ μ_min := by
    have hS1 : 4 / (d₁ * β) < Real.sqrt (n : ℝ) :=
      lt_of_lt_of_le ((lt_add_one _).trans_le (le_max_left _ _)) hS
    have h4_lt : 4 < Real.sqrt (n : ℝ) * (d₁ * β) := (div_lt_iff₀ hdb_pos).mp hS1
    have h1 : 4 * Real.log (n : ℝ) ≤ (d₁ * β * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hlog_ge1)
    have h2 : (d₁ * β) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ (d₁ * β) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hnp_ge hdb_pos.le
    dsimp only [μ_min]; linarith
  have hlog4 : 4 * Real.log 4 ≤ μ_min := by
    have hS2 : 4 * Real.log 4 / (d₁ * β) < Real.sqrt (n : ℝ) :=
      lt_of_lt_of_le ((lt_add_one _).trans_le (le_max_right _ _)) hS
    have h1 : 4 * Real.log 4 < Real.sqrt (n : ℝ) * (d₁ * β) := (div_lt_iff₀ hdb_pos).mp hS2
    have h2 : (d₁ * β * Real.sqrt (n : ℝ)) * 1 ≤
        (d₁ * β * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    have h3 : (d₁ * β) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ (d₁ * β) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hnp_ge hdb_pos.le
    dsimp only [μ_min]; linarith
  have hhall := bipartite_hall_perm_prob_ge P hn1 hA_meas hcyl hrow hcol hlog_n hlog4
  have hrate : D * (Real.log (n : ℝ)) ^ 2 ≤ μ_min / 4 := by
    have hlog_sq := log_le_two_sqrt hn1
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      have hm_log := mul_le_mul_of_nonneg_right hlog_sq (zero_le_one.trans hlog_ge1)
      linarith [sq (Real.log (n : ℝ))]
    have h1 : (d₁ * β / 8) * (Real.log (n : ℝ)) ^ 2 ≤
        (d₁ * β / 4) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      have hm_db := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ d₁ * β / 8)
      linarith
    have h2 : (d₁ * β / 4) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤
        (d₁ * β / 4) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hnp_ge (by positivity)
    dsimp only [D, μ_min]; linarith
  have hexp_D : 1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2) ≤ 1 - Real.exp (-μ_min / 4) := by
    have := Real.exp_le_exp.mpr (show -μ_min / 4 ≤ -D * (Real.log (n : ℝ)) ^ 2 by linarith)
    linarith
  exact hexp_D.trans hhall

/-- High-probability asymptotic limit for wireless channel assignment (`arXiv:2404.02267`,
Section 3, line 678): under `IsNiceChannelProb β d₁ d₂ (p n) (exceedanceProb (P n) (Z n) (lam n))`
with `p n ≥ log n / √n`, `ℙ(HasValidChannelAssignment (Z n) (lam n)) → 1` as `n → ∞`. -/
theorem tendsto_channel_assignment_one {β d₁ d₂ : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 2)
    (hd₁ : 0 < d₁) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, Fin n × Fin n → Ω n → ℝ) (lam p : ℕ → ℝ)
    (h_indep : ∀ᶠ n : ℕ in atTop, iIndepFun (Z n) (P n))
    (h_meas : ∀ᶠ n : ℕ in atTop, ∀ e, Measurable (Z n e))
    (hp : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ p n)
    (hNice : ∀ᶠ n : ℕ in atTop,
      IsNiceChannelProb β d₁ d₂ (p n) (exceedanceProb (P n) (Z n) (lam n))) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | HasValidChannelAssignment (Z n) (lam n) ω})
      atTop (nhds 1) := by
  obtain ⟨D, hD_pos, hthm⟩ := channel_assignment_prob_ge (d₂ := d₂) hβ0 hβ hd₁
  have htend_low : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-D * (Real.log (n : ℝ)) ^ 2))
      atTop (nhds 1) := by
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsq_atTop : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp hlog_atTop
    have hD_atTop : Tendsto (fun n : ℕ ↦ D * (Real.log (n : ℝ)) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hD_pos hsq_atTop
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-D * (Real.log (n : ℝ)) ^ 2)) atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hD_atTop)).congr fun n ↦ by
        dsimp; ring_nf
    simpa using tendsto_const_nhds.sub hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds ?_ ?_
  · filter_upwards [hthm, h_indep, h_meas, hp, hNice] with n hn hind hm hpn hNn
    exact hn (P n) (Z n) (lam n) (p n) hind hm hpn hNn
  · exact Eventually.of_forall fun _ ↦ measureReal_le_one_pm _ _

end ChannelAssignment

end Papers.arxiv_2404_02267
