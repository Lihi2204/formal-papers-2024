module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import Papers.arxiv_2409_11811.Defs

/-!
# Deterministically Recurrent Configurations and Linear-Time Burning Check

Characterisation of deterministically recurrent sandpile configurations on $K_{m, n}^0$ and
linear-time threshold-vector, counting-sort, and deterministic recurrence checking algorithms.

## Main declarations

- `IsDetRecBipartite`, `isDetRecBipartite_iff_ae_infinite_visits`, `DetSortedRec`,
  `isDetRecBipartite_sort_iff`, `isDetRecBipartite_iff_forall_thresholdCount_le`,
  `bot_last_eq_of_detSortedRec`, `level_nonneg_of_isDetRecBipartite`,
  `level_bounds_of_isDetRecBipartite`, `minDetSortedRec`, `level_minDetSortedRec`: deterministic
  recurrence on $K_{m, n}^0$, sorted deterministically recurrent configurations
  $\mathrm{DetSortedRec}_{m, n}$, sorting invariance, pointwise threshold-count characterisation,
  terminal bottom value, and sharp level bounds $0 \le \mathrm{level}(c) \le m(n - 1)$.
- `algoK`, `algoKSteps`, `algoK_getElem_eq_thresholdCount`, `countSort`, `countSortSteps`,
  `countSort_eq_ofFn_inc`, `detBurningAlgo`, `detBurningAlgoSteps`, `detBurningAlgo_eq_true_iff`,
  `detBurningAlgoSteps_le`: linear-time threshold-count preprocessing, bounded counting sort, and
  linear-time deterministic recurrence checking on $\mathrm{Config}_{m, n}$.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  - `\label{algo:k}`, `\label{thm:burning}`: `algoK`, `algoKSteps`,
    `algoK_getElem_eq_thresholdCount`, `countSort`, `countSortSteps`, `countSort_eq_ofFn_inc`.
  - `\label{subsec:ASM_charac}`, and the
    unlabelled corollary following `\label{thm:charac_ASM}`: `IsDetRecBipartite`, `DetSortedRec`,
    `isDetRecBipartite_sort_iff`, `isDetRecBipartite_iff_forall_thresholdCount_le`,
    `bot_last_eq_of_detSortedRec`, `level_nonneg_of_isDetRecBipartite`,
    `level_bounds_of_isDetRecBipartite`, `detBurningAlgo`, `detBurningAlgoSteps`,
    `detBurningAlgo_eq_true_iff`, `detBurningAlgoSteps_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. Deterministic recurrence on `K_{m, n}^0` -/

section DetRec

/-- Cardinality of `{r : Fin k | r.1 < b}` for `b ≤ k`. -/
theorem card_fin_filter_lt {k : ℕ} {b : ℕ} (hb : b ≤ k) :
    (Finset.univ.filter fun r : Fin k ↦ r.1 < b).card = b := by
  have hmap : (Finset.univ.filter fun r : Fin k ↦ r.1 < b).map Fin.valEmbedding =
      Finset.range b := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨r, hr, hrv⟩ ↦ hrv ▸ hr, fun hv ↦ ⟨⟨v, hv.trans_le hb⟩, hv, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]

/-- Cardinality of `{r : Fin k | r ≤ j}` for `j : Fin k`. -/
theorem card_fin_filter_le {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun r : Fin k ↦ r ≤ j).card = j.1 + 1 := by
  have heq : (Finset.univ.filter fun r : Fin k ↦ r ≤ j) =
      Finset.univ.filter (fun r : Fin k ↦ r.1 < j.1 + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_iff.symm
  rw [heq, card_fin_filter_lt (Nat.succ_le_of_lt j.2)]

/-- Cardinality of `{r : Fin k | r < j}` for `j : Fin k`. -/
theorem card_fin_filter_lt_fin {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun r : Fin k ↦ r < j).card = j.1 :=
  card_fin_filter_lt j.2.le

/-- Permuting the top and bottom coordinates of `c` independently preserves `IsDharAllowed` on
`completeBipartiteSinkGraph m n`. -/
theorem isDharAllowed_perm_iff {m n : ℕ} (c : BipartiteConfig m n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (completeBipartiteSinkGraph m n).IsDharAllowed
        (BipartiteConfig.mk (c.top ∘ σ) (c.bot ∘ τ)).toVertexFun ↔
      (completeBipartiteSinkGraph m n).IsDharAllowed c.toVertexFun := by
  have haux : ∀ (d : BipartiteConfig m n) (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin n)),
      (completeBipartiteSinkGraph m n).IsDharAllowed d.toVertexFun →
        (completeBipartiteSinkGraph m n).IsDharAllowed
          (BipartiteConfig.mk (d.top ∘ α) (d.bot ∘ β)).toVertexFun := by
    intro d α β hd U hU
    let φ : Equiv.Perm (Fin m ⊕ Fin n) := α.sumCongr β
    obtain ⟨u, huU, hu_le⟩ := hd (U.map φ.toEmbedding) hU.map
    have hu_mem : φ.symm u ∈ U := by
      rcases Finset.mem_map.mp huU with ⟨v, hvU, rfl⟩
      simpa using hvU
    refine ⟨φ.symm u, hu_mem, ?_⟩
    rcases u with i | j
    · have hbot : botSubset (U.map φ.toEmbedding) = (botSubset U).map β.toEmbedding := by
        ext r
        simp only [φ, mem_botSubset, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨w, hwU, hw⟩
          rcases w with i' | r'
          · simp at hw
          · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hw
            exact ⟨r', hwU, hw⟩
        · rintro ⟨r', hr'U, rfl⟩
          exact ⟨.inr r', hr'U, rfl⟩
      simpa [φ, hbot] using hu_le
    · have htop : topSubset (U.map φ.toEmbedding) = (topSubset U).map α.toEmbedding := by
        ext i'
        simp only [φ, mem_topSubset, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨w, hwU, hw⟩
          rcases w with i₀ | r₀
          · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hw
            exact ⟨i₀, hwU, hw⟩
          · simp at hw
        · rintro ⟨i₀, hi₀U, rfl⟩
          exact ⟨.inl i₀, hi₀U, rfl⟩
      simpa [φ, htop] using hu_le
  refine ⟨fun h ↦ ?_, haux c σ τ⟩
  have h' := haux ⟨c.top ∘ σ, c.bot ∘ τ⟩ σ.symm τ.symm h
  have htop_eq : (c.top ∘ σ) ∘ σ.symm = c.top := funext fun i ↦ by simp
  have hbot_eq : (c.bot ∘ τ) ∘ τ.symm = c.bot := funext fun j ↦ by simp
  rwa [htop_eq, hbot_eq] at h'

/-- Componentwise sorting preserves `IsDharAllowed` on `completeBipartiteSinkGraph m n`. -/
@[grind =] theorem isDharAllowed_sort_iff {m n : ℕ} (c : BipartiteConfig m n) :
    (completeBipartiteSinkGraph m n).IsDharAllowed c.sort.toVertexFun ↔
      (completeBipartiteSinkGraph m n).IsDharAllowed c.toVertexFun := by
  rw [BipartiteConfig.sort_def, inc_def c.top, inc_def c.bot]
  exact isDharAllowed_perm_iff c (Tuple.sort c.top) (Tuple.sort c.bot)

/-- Componentwise sorting of a `StableBipartiteConfig m n`. -/
def StableBipartiteConfig.sort {m n : ℕ} (c : StableBipartiteConfig m n) :
    StableBipartiteConfig m n :=
  ⟨c.1.sort, isBipartiteStable_sort_iff.mpr c.2⟩

theorem StableBipartiteConfig.sort_def {m n : ℕ} (c : StableBipartiteConfig m n) :
    c.sort = ⟨c.1.sort, isBipartiteStable_sort_iff.mpr c.2⟩ := rfl

@[simp, grind =] theorem StableBipartiteConfig.sort_val {m n : ℕ} (c : StableBipartiteConfig m n) :
    c.sort.1 = c.1.sort := rfl

/-- A stable configuration $c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is
**deterministically recurrent** ($c \in \mathrm{DetRec}_{m, n}$) if its image under
`stableBipartiteEquiv m n` is deterministically recurrent for the ASM Markov chain on
`completeBipartiteSinkGraph m n`. -/
def IsDetRecBipartite {m n : ℕ} [NeZero n] (c : StableBipartiteConfig m n) : Prop :=
  (completeBipartiteSinkGraph m n).IsDetRecurrent
    (connected_completeBipartiteSinkGraph m n) (stableBipartiteEquiv m n c)

theorem isDetRecBipartite_def {m n : ℕ} [NeZero n] (c : StableBipartiteConfig m n) :
    IsDetRecBipartite c =
      (completeBipartiteSinkGraph m n).IsDetRecurrent
        (connected_completeBipartiteSinkGraph m n) (stableBipartiteEquiv m n c) := rfl

@[grind =] theorem isDetRecBipartite_iff {m n : ℕ} [NeZero n] {c : StableBipartiteConfig m n} :
    IsDetRecBipartite c ↔
      (completeBipartiteSinkGraph m n).IsDetRecurrent
        (connected_completeBipartiteSinkGraph m n) (stableBipartiteEquiv m n c) := Iff.rfl

/-- **Infinite-visit characterisation of `IsDetRecBipartite`**: a stable configuration
$c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is deterministically recurrent if and only
if, from every initial probability measure $\nu$ on `StableSandpile`, almost every trajectory of the
ASM Markov chain visits `stableBipartiteEquiv m n c` infinitely often. -/
theorem isDetRecBipartite_iff_ae_infinite_visits {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsDetRecBipartite c ↔
      ∀ (ν : MeasureTheory.Measure (completeBipartiteSinkGraph m n).StableSandpile)
        [MeasureTheory.IsProbabilityMeasure ν],
        ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν
          ((completeBipartiteSinkGraph m n).asmKernel
            (connected_completeBipartiteSinkGraph m n)),
          {t : ℕ | ω t = stableBipartiteEquiv m n c}.Infinite := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inr ⟨0, NeZero.pos n⟩⟩
  rw [isDetRecBipartite_iff]
  exact (completeBipartiteSinkGraph m n).isDetRecurrent_iff_ae_infinite_visits
    (connected_completeBipartiteSinkGraph m n) (stableBipartiteEquiv m n c)

/-- Dhar's criterion specialised to `IsDetRecBipartite` on $K_{m, n}^0$. -/
theorem isDetRecBipartite_iff_isDharAllowed {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsDetRecBipartite c ↔
      (completeBipartiteSinkGraph m n).IsDharAllowed c.1.toVertexFun := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inr ⟨0, NeZero.pos n⟩⟩
  rw [isDetRecBipartite_iff,
    (completeBipartiteSinkGraph m n).isDetRecurrent_iff_isDharAllowed
      (connected_completeBipartiteSinkGraph m n)]
  rfl

/-- Computable decidability of `IsDetRecBipartite`. -/
instance instDecidablePredIsDetRecBipartite (m n : ℕ) [NeZero n] :
    DecidablePred (IsDetRecBipartite (m := m) (n := n)) :=
  fun c ↦ decidable_of_iff
    ((completeBipartiteSinkGraph m n).IsDharAllowed c.1.toVertexFun)
    (isDetRecBipartite_iff_isDharAllowed c).symm

/-- Componentwise sorting preserves deterministic recurrence on $K_{m, n}^0$. -/
@[simp, grind =] theorem isDetRecBipartite_sort_iff {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsDetRecBipartite c.sort ↔ IsDetRecBipartite c := by
  rw [isDetRecBipartite_iff_isDharAllowed, isDetRecBipartite_iff_isDharAllowed,
    StableBipartiteConfig.sort_val, isDharAllowed_sort_iff]

/-- The maximal stable configuration $c^{\max}$ on $K_{m, n}^0$ is deterministically recurrent. -/
theorem isDetRecBipartite_maxStableBipartiteConfig (m n : ℕ) [NeZero n] :
    IsDetRecBipartite (maxStableBipartiteConfig m n) := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inr ⟨0, NeZero.pos n⟩⟩
  rw [isDetRecBipartite_iff, stableBipartiteEquiv_maxStableBipartiteConfig]
  exact (completeBipartiteSinkGraph m n).isDetRecurrent_maxStableSandpile
    (connected_completeBipartiteSinkGraph m n)

private theorem isDharAllowed_iff_forall_thresholdCount_le_of_isSorted {m n : ℕ}
    {c : BipartiteConfig m n} (hc_sort : IsSorted c) :
    (completeBipartiteSinkGraph m n).IsDharAllowed c.toVertexFun ↔
      ∀ j : Fin n, thresholdCount c.top n j ≤ c.bot j := by
  rw [isSorted_iff] at hc_sort
  constructor
  · intro hdhar j
    by_contra hlt
    push Not at hlt
    let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < thresholdCount c.top n j
    let B : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r ≤ j
    have hA_card : A.card = thresholdCount c.top n j :=
      card_fin_filter_lt (thresholdCount_le c.top n j)
    have hB_card : B.card = j.1 + 1 := card_fin_filter_le j
    obtain ⟨u, huU, hu_deg⟩ := hdhar (bipartiteSubset A B) ⟨.inr j, by simp [B]⟩
    rcases u with i | r
    · rw [card_filter_adj_inl, botSubset_bipartiteSubset, hB_card,
        BipartiteConfig.toVertexFun_inl] at hu_deg
      have hiA := (Finset.mem_filter.mp (inl_mem_bipartiteSubset.mp huU)).2
      have hi_lt := (apply_lt_succ_iff_lt_thresholdCount hc_sort.1 i j).mpr hiA
      omega
    · rw [card_filter_adj_inr, topSubset_bipartiteSubset, hA_card,
        BipartiteConfig.toVertexFun_inr] at hu_deg
      have hbot_le := hc_sort.2 (Finset.mem_filter.mp (inr_mem_bipartiteSubset.mp huU)).2
      omega
  · intro hcond U hU
    by_contra hnot
    push Not at hnot
    set A := topSubset U
    set B := botSubset U
    have hA_top : ∀ i ∈ A, c.top i < B.card := fun i hi ↦ by
      simpa [B] using hnot (.inl i) (mem_topSubset.mp hi)
    have hB_bot : ∀ r ∈ B, c.bot r < A.card := fun r hr ↦ by
      simpa [A] using hnot (.inr r) (mem_botSubset.mp hr)
    have hB_ne : B.Nonempty := by
      by_contra hBe
      rw [Finset.not_nonempty_iff_eq_empty] at hBe
      obtain ⟨u, huU⟩ := hU
      rcases u with i | r
      · have hi0 := hA_top i (mem_topSubset.mpr huU)
        rw [hBe, Finset.card_empty] at hi0
        exact Nat.not_lt_zero _ hi0
      · have hrB : r ∈ B := mem_botSubset.mpr huU
        rw [hBe] at hrB
        exact Finset.notMem_empty r hrB
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
    have hB_le_n : B.card ≤ n := by simpa only [Fintype.card_fin] using B.card_le_univ
    let j : Fin n := ⟨B.card - 1, by omega⟩
    have hj_succ : j.1 + 1 = B.card := by
      dsimp [j]
      omega
    have hA_le_k : A.card ≤ thresholdCount c.top n j := by
      rw [thresholdCount_apply]
      exact Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj_succ.symm ▸ hA_top i hi⟩
    let r_max : Fin n := B.max' hB_ne
    have hB_sub : B ⊆ Finset.univ.filter (fun r : Fin n ↦ r ≤ r_max) := fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, B.le_max' r hr⟩
    have hB_le_rmax : B.card ≤ r_max.1 + 1 :=
      (Finset.card_le_card hB_sub).trans_eq (card_fin_filter_le r_max)
    have hbot_j_le : c.bot j ≤ c.bot r_max := hc_sort.2 (Fin.mk_le_of_le_val (by omega))
    have hbot_lt_A : c.bot r_max < A.card := hB_bot r_max (Finset.max'_mem B hB_ne)
    have hkj_le : thresholdCount c.top n j ≤ c.bot j := hcond j
    omega

/-- **Threshold-count characterisation of deterministic recurrence**: a stable configuration
$c = (c^t; c^b) \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is deterministically
recurrent if and only if $\tilde{c}^b_j \ge k_j$ for every $j \in [n]$, where
$\mathrm{inc}(c^b) = (\tilde{c}^b_1, \dots, \tilde{c}^b_n)$ and
$k_j = |\{i \in [m] : c^t_i < j\}|$. -/
theorem isDetRecBipartite_iff_forall_thresholdCount_le {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsDetRecBipartite c ↔ ∀ j : Fin n, thresholdCount c.1.top n j ≤ inc c.1.bot j := by
  rw [← isDetRecBipartite_sort_iff, isDetRecBipartite_iff_isDharAllowed,
    show c.sort.1 = c.1.sort from rfl,
    isDharAllowed_iff_forall_thresholdCount_le_of_isSorted (isSorted_sort c.1)]
  simp only [BipartiteConfig.sort_top, BipartiteConfig.sort_bot, thresholdCount_inc]

/-- For a sorted stable configuration $c \in \mathrm{Stable}_{m, n}$, deterministic recurrence is
equivalent to $k_j \le c^b_j$ for every $j \in [n]$. -/
theorem isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsSorted c.1) :
    IsDetRecBipartite c ↔ ∀ j : Fin n, thresholdCount c.1.top n j ≤ c.1.bot j := by
  rw [isDetRecBipartite_iff_forall_thresholdCount_le, inc_eq_self_of_monotone hc.2]

/-- Computable decidability of `IsSorted` on `BipartiteConfig m n`. -/
instance instDecidablePredIsSorted (m n : ℕ) :
    DecidablePred (IsSorted (m := m) (n := n)) :=
  fun c ↦ decidable_of_iff (Monotone c.top ∧ Monotone c.bot) isSorted_iff.symm

/-- The finite type $\mathrm{DetSortedRec}_{m, n}$ of sorted deterministically recurrent
configurations on $K_{m, n}^0$ (`n ≥ 1`). -/
def DetSortedRec (m n : ℕ) [NeZero n] : Type :=
  {c : StableBipartiteConfig m n // IsSorted c.1 ∧ IsDetRecBipartite c}
  deriving DecidableEq

/-- Constructor for `DetSortedRec m n`. -/
def DetSortedRec.mk {m n : ℕ} [NeZero n] (c : BipartiteConfig m n) (hstab : IsBipartiteStable c)
    (hsort : IsSorted c) (hrec : IsDetRecBipartite ⟨c, hstab⟩) : DetSortedRec m n :=
  ⟨⟨c, hstab⟩, hsort, hrec⟩

@[simp, grind =] theorem DetSortedRec.mk_top {m n : ℕ} [NeZero n] (c : BipartiteConfig m n)
    (hstab : IsBipartiteStable c) (hsort : IsSorted c) (hrec : IsDetRecBipartite ⟨c, hstab⟩) :
    (DetSortedRec.mk c hstab hsort hrec).1.1.top = c.top := rfl

@[simp, grind =] theorem DetSortedRec.mk_bot {m n : ℕ} [NeZero n] (c : BipartiteConfig m n)
    (hstab : IsBipartiteStable c) (hsort : IsSorted c) (hrec : IsDetRecBipartite ⟨c, hstab⟩) :
    (DetSortedRec.mk c hstab hsort hrec).1.1.bot = c.bot := rfl

@[ext] theorem DetSortedRec.ext {m n : ℕ} [NeZero n] {c₁ c₂ : DetSortedRec m n}
    (h : c₁.1.1 = c₂.1.1) : c₁ = c₂ :=
  Subtype.ext (StableBipartiteConfig.ext h)

/-- Computable `Fintype` instance on `DetSortedRec m n`. -/
instance instFintypeDetSortedRec (m n : ℕ) [NeZero n] : Fintype (DetSortedRec m n) :=
  Subtype.fintype fun c : StableBipartiteConfig m n ↦ IsSorted c.1 ∧ IsDetRecBipartite c

/-- Every `c : DetSortedRec m n` is sorted. -/
theorem DetSortedRec.isSorted {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    IsSorted c.1.1 := c.2.1

/-- Every `c : DetSortedRec m n` is deterministically recurrent. -/
theorem DetSortedRec.isDetRecBipartite {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    IsDetRecBipartite c.1 := c.2.2

/-- Every `c : DetSortedRec m n` satisfies $k_j \le c^b_j$ for all `j : Fin n`. -/
theorem DetSortedRec.thresholdCount_le_bot {m n : ℕ} [NeZero n] (c : DetSortedRec m n)
    (j : Fin n) : thresholdCount c.1.1.top n j ≤ c.1.1.bot j :=
  (isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted c.isSorted).mp
    c.isDetRecBipartite j

/-- For any deterministically recurrent configuration $c$, the largest bottom value
$\tilde{c}^b_n$ equals $m$. -/
theorem inc_bot_last_eq_of_isDetRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsDetRecBipartite c) :
    inc c.1.bot ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = m := by
  have hge : m ≤ inc c.1.bot ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
    have h := (isDetRecBipartite_iff_forall_thresholdCount_le c).mp hc
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    rwa [thresholdCount_last_of_lt c.top_lt] at h
  have hlt : inc c.1.bot ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < m + 1 :=
    (forall_inc_iff (a := c.1.bot) (P := (· < m + 1))).mpr c.bot_lt
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  omega

/-- For any sorted deterministically recurrent configuration $c \in \mathrm{DetSortedRec}_{m, n}$,
the final bottom entry $c^b_n$ (at index `n - 1`) equals $m$. -/
theorem bot_last_eq_of_detSortedRec {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    c.1.1.bot ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = m := by
  have h := inc_bot_last_eq_of_isDetRecBipartite c.isDetRecBipartite
  rwa [inc_eq_self_of_monotone c.isSorted.2] at h

/-- Every deterministically recurrent configuration $c$ on $K_{m, n}^0$ has non-negative level
$0 \le \mathrm{level}(c)$. -/
theorem level_nonneg_of_isDetRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsDetRecBipartite c) :
    0 ≤ level c.1 := by
  rw [← level_sort, level_eq_sum_bot_sub_sum_thresholdCount (isBipartiteStable_sort_iff.mpr c.2)]
  simp only [BipartiteConfig.sort_top, BipartiteConfig.sort_bot, thresholdCount_inc]
  have hle : ∑ j : Fin n, (thresholdCount c.1.top n j : ℤ) ≤
      ∑ j : Fin n, (inc c.1.bot j : ℤ) :=
    Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr
      ((isDetRecBipartite_iff_forall_thresholdCount_le c).mp hc j)
  omega

/-- Every deterministically recurrent configuration $c$ on $K_{m, n}^0$ satisfies
$0 \le \mathrm{level}(c) \le m(n - 1)$. -/
theorem level_bounds_of_isDetRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsDetRecBipartite c) :
    0 ≤ level c.1 ∧ level c.1 ≤ (m : ℤ) * ((n : ℤ) - 1) :=
  ⟨level_nonneg_of_isDetRecBipartite hc, level_le_mul_sub_one_of_stable c.2⟩

/-- Minimal sorted deterministically recurrent configuration
$c^{\min} = (n - 1, \dots, n - 1; 0, \dots, 0, m)$ on $K_{m, n}^0$ (`n ≥ 1`), witnessing sharpness
of the lower bound $0 \le \mathrm{level}(c)$. -/
def minDetSortedRec (m n : ℕ) [NeZero n] : DetSortedRec m n :=
  let raw : BipartiteConfig m n :=
    ⟨fun _ ↦ n - 1, fun j ↦ if j.1 = n - 1 then m else 0⟩
  have hstab : IsBipartiteStable raw :=
    ⟨fun _ ↦ Nat.sub_lt (NeZero.pos n) Nat.one_pos, fun j ↦ by
      dsimp [raw]
      split_ifs <;> omega⟩
  have hsort : IsSorted raw :=
    ⟨monotone_const, fun j₁ j₂ hj ↦ by
      dsimp [raw]
      by_cases h1 : j₁.1 = n - 1
      · have h2 : j₂.1 = n - 1 := by
          have hle : j₁.1 ≤ j₂.1 := hj
          have hlt := j₂.2
          omega
        simp [h1, h2]
      · simp [h1]⟩
  let s : StableBipartiteConfig m n := ⟨raw, hstab⟩
  have hrec : IsDetRecBipartite s := by
    rw [isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted (c := s) hsort]
    intro j
    by_cases hj : j.1 = n - 1
    · have hle := thresholdCount_le s.1.top n j
      simpa [s, raw, hj] using hle
    · have hj_lt : j.1 + 1 < n := by
        have hlt := j.2
        omega
      have hzero : thresholdCount s.1.top n j = 0 := by
        rw [thresholdCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        dsimp [s, raw]
        omega
      simp [s, raw, hj, hzero]
  DetSortedRec.mk raw hstab hsort hrec

/-- `minDetSortedRec m n` attains the minimum possible level `0` on `DetSortedRec m n`. -/
@[simp, grind =] theorem level_minDetSortedRec (m n : ℕ) [NeZero n] :
    level (minDetSortedRec m n).1.1 = 0 := by
  have hn : 1 ≤ n := NeZero.pos n
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have htop : (minDetSortedRec m n).1.1.top = fun _ ↦ n - 1 := rfl
  have hbot : ∑ j : Fin n, ((minDetSortedRec m n).1.1.bot j : ℤ) = m := by
    have hpt : ∀ j : Fin n,
        ((minDetSortedRec m n).1.1.bot j : ℤ) = if j = j_last then (m : ℤ) else 0 := fun j ↦ by
      change ((if j.1 = n - 1 then m else 0 : ℕ) : ℤ) = if j = j_last then (m : ℤ) else 0
      by_cases hj : j = j_last
      · subst hj
        simp [j_last]
      · have hjv : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h)
        simp [hj, hjv]
    simp [hpt]
  rw [level_def, htop, hbot]
  simp [Nat.cast_sub hn]

end DetRec

/-! ### 2. Linear-time `algoK`, `countSort`, and deterministic burning check -/

section Algorithms

/-- Single-pass histogram loop over `List.finRange k`, incrementing `arr[a i]` at each step and
accumulating the number of elementary array updates. -/
def freqPassAux {k : ℕ} (a : Fin k → ℕ) : List (Fin k) → Array ℕ × ℕ → Array ℕ × ℕ
  | [], st => st
  | i :: is, (arr, steps) =>
      let v := a i
      let arr' := if hv : v < arr.size then arr.set v (arr[v]'hv + 1) else arr
      freqPassAux a is (arr', steps + 1)

private theorem freqPassAux_size {k : ℕ} (a : Fin k → ℕ) (xs : List (Fin k)) (arr : Array ℕ)
    (steps : ℕ) : (freqPassAux a xs (arr, steps)).1.size = arr.size := by
  induction xs generalizing arr steps with
  | nil => rfl
  | cons i is ih =>
    simp only [freqPassAux]
    split_ifs <;> simp [ih]

private theorem freqPassAux_steps {k : ℕ} (a : Fin k → ℕ) (xs : List (Fin k)) (arr : Array ℕ)
    (steps : ℕ) : (freqPassAux a xs (arr, steps)).2 = steps + xs.length := by
  induction xs generalizing arr steps with
  | nil => simp [freqPassAux]
  | cons i is ih =>
    simp only [freqPassAux, ih, List.length_cons]
    omega

private theorem freqPassAux_getElem {k : ℕ} (a : Fin k → ℕ) (xs : List (Fin k)) (arr : Array ℕ)
    (steps : ℕ) (j : ℕ) (hj : j < arr.size) :
    (freqPassAux a xs (arr, steps)).1[j]'(by
      rw [freqPassAux_size]
      exact hj) =
      arr[j] + (xs.filter fun i ↦ a i == j).length := by
  induction xs generalizing arr steps with
  | nil => simp [freqPassAux]
  | cons i is ih =>
    simp only [freqPassAux]
    set arr' : Array ℕ := if hv : a i < arr.size then arr.set (a i) (arr[a i]'hv + 1) else arr
    have hj' : j < arr'.size := by
      dsimp [arr']
      split_ifs <;> simp [hj]
    rw [ih arr' (steps + 1) hj']
    by_cases hij : a i = j
    · subst hij
      have hset : arr'[a i]'hj' = arr[a i] + 1 := by simp [arr', hj]
      rw [hset, List.filter_cons_of_pos (by simp), List.length_cons]
      omega
    · have hset : arr'[j]'hj' = arr[j] := by
        dsimp [arr']
        split_ifs with hv
        · exact Array.getElem_set_ne hv hj hij
        · rfl
      rw [hset, List.filter_cons_of_neg (by simp [beq_false_of_ne hij])]

/-- Single-pass histogram of `a : Fin k → ℕ` into `B` buckets `{0, …, B - 1}` together with its
exact elementary step count `k`. -/
def freqPass {k : ℕ} (B : ℕ) (a : Fin k → ℕ) : Array ℕ × ℕ :=
  freqPassAux a (List.finRange k) (Array.replicate B 0, 0)

theorem freqPass_size {k : ℕ} (B : ℕ) (a : Fin k → ℕ) :
    (freqPass B a).1.size = B := by simp [freqPass, freqPassAux_size]

theorem freqPass_steps {k : ℕ} (B : ℕ) (a : Fin k → ℕ) :
    (freqPass B a).2 = k := by simp [freqPass, freqPassAux_steps]

theorem freqPass_getElem {k : ℕ} (B : ℕ) (a : Fin k → ℕ) (j : ℕ) (hj : j < B) :
    (freqPass B a).1[j]'(by
      rw [freqPass_size]
      exact hj) =
      (Finset.univ.filter fun i : Fin k ↦ a i = j).card := by
  have hraw := freqPassAux_getElem a (List.finRange k) (Array.replicate B 0) 0 j (by simp [hj])
  simp only [freqPass, Array.getElem_replicate, zero_add] at hraw ⊢
  rw [hraw, ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
  congr 1
  ext i
  simp

/-- Prefix-sum tail list `[acc + x_0, acc + x_0 + x_1, …]` computed directly by recursion. -/
def prefixTail : ℕ → List ℕ → List ℕ
  | _, [] => []
  | acc, x :: xs => (acc + x) :: prefixTail (acc + x) xs

@[simp] private theorem prefixTail_length (acc : ℕ) (xs : List ℕ) :
    (prefixTail acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [prefixTail, ih]

private theorem prefixTail_getElem (acc : ℕ) (xs : List ℕ) (r : ℕ) (hr : r < xs.length) :
    (prefixTail acc xs)[r]'(by
      rw [prefixTail_length]
      exact hr) =
      acc + (xs.take (r + 1)).sum := by
  induction xs generalizing acc r with
  | nil => cases hr
  | cons x xs ih =>
    cases r with
    | zero => simp [prefixTail]
    | succ r =>
      have hr' : r < xs.length := by
        simp at hr
        omega
      simpa [prefixTail, List.take_succ_cons, add_assoc] using ih (acc + x) r hr'

/-- Prefix-sum pass over a frequency array `freq`, producing `(k_1, …, k_n)` and counting one
elementary step per bucket. -/
def prefixSumPassAux : List ℕ → ℕ → Array ℕ → ℕ → Array ℕ × ℕ
  | [], _, out, steps => (out, steps)
  | x :: xs, acc, out, steps =>
      let acc' := acc + x
      prefixSumPassAux xs acc' (out.push acc') (steps + 1)

private theorem prefixSumPassAux_size (xs : List ℕ) (acc : ℕ) (out : Array ℕ) (steps : ℕ) :
    (prefixSumPassAux xs acc out steps).1.size = out.size + xs.length := by
  induction xs generalizing acc out steps with
  | nil => simp [prefixSumPassAux]
  | cons x xs ih =>
    simp only [prefixSumPassAux, ih, Array.size_push, List.length_cons]
    omega

private theorem prefixSumPassAux_steps (xs : List ℕ) (acc : ℕ) (out : Array ℕ) (steps : ℕ) :
    (prefixSumPassAux xs acc out steps).2 = steps + xs.length := by
  induction xs generalizing acc out steps with
  | nil => simp [prefixSumPassAux]
  | cons x xs ih =>
    simp only [prefixSumPassAux, ih, List.length_cons]
    omega

private theorem prefixSumPassAux_toList (xs : List ℕ) (acc : ℕ) (out : Array ℕ) (steps : ℕ) :
    (prefixSumPassAux xs acc out steps).1.toList = out.toList ++ prefixTail acc xs := by
  induction xs generalizing acc out steps with
  | nil => simp [prefixSumPassAux, prefixTail]
  | cons x xs ih => simp [prefixSumPassAux, prefixTail, ih]

/-- Linear-time execution of the two-pass preprocessing algorithm computing the threshold vector
$k = (k_1, \dots, k_n)$ paired with its elementary step count. -/
def algoKRun {m : ℕ} (n : ℕ) (ct : Fin m → ℕ) : Vector ℕ n × ℕ :=
  let fp := freqPass n ct
  let ps := prefixSumPassAux fp.1.toList 0 #[] fp.2
  (⟨ps.1, by simp [ps, fp, prefixSumPassAux_size, freqPass_size]⟩, ps.2)

/-- Linear-time threshold-count vector $k = (k_1, \dots, k_n) \in \mathbb{N}^n$ computed in two
passes over `ct : Fin m → ℕ` and `{0, …, n - 1}`. -/
def algoK {m : ℕ} (n : ℕ) (ct : Fin m → ℕ) : Vector ℕ n :=
  (algoKRun n ct).1

theorem algoK_def {m : ℕ} (n : ℕ) (ct : Fin m → ℕ) :
    algoK n ct = (algoKRun n ct).1 := rfl

/-- Elementary step count of `algoK n ct`. -/
def algoKSteps {m : ℕ} (n : ℕ) (ct : Fin m → ℕ) : ℕ :=
  (algoKRun n ct).2

theorem algoKSteps_def {m : ℕ} (n : ℕ) (ct : Fin m → ℕ) :
    algoKSteps n ct = (algoKRun n ct).2 := rfl

/-- `algoK n ct` performs exactly `m + n` elementary loop steps ($O(m + n)$ time). -/
@[simp, grind =] theorem algoKSteps_eq {m : ℕ} (n : ℕ) (ct : Fin m → ℕ) :
    algoKSteps n ct = m + n := by
  simp [algoKSteps, algoKRun, prefixSumPassAux_steps, freqPass_steps, freqPass_size]

private theorem sum_range_card_filter_eq {k : ℕ} (a : Fin k → ℕ) (B : ℕ) :
    ((List.range B).map fun v ↦ (Finset.univ.filter fun i : Fin k ↦ a i = v).card).sum =
      (Finset.univ.filter fun i : Fin k ↦ a i < B).card := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin k ↦ a i < B)
        (Finset.univ.filter fun i : Fin k ↦ a i = B) :=
      Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
        have := (Finset.mem_filter.mp h₁).2
        have := (Finset.mem_filter.mp h₂).2
        omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- **Correctness of the linear-time threshold-vector preprocessing**: `(algoK n ct)[j]` equals
`thresholdCount ct n j` for every `j : Fin n`. -/
theorem algoK_getElem_eq_thresholdCount {m n : ℕ} (ct : Fin m → ℕ) (j : Fin n) :
    (algoK n ct)[j.1] = thresholdCount ct n j := by
  have hlist : (algoK n ct).toList = prefixTail 0 (freqPass n ct).1.toList := by
    simp [algoK, algoKRun, Vector.toList, prefixSumPassAux_toList]
  have hlen : (freqPass n ct).1.toList.length = n := by simp [freqPass_size]
  have hget : (algoK n ct)[j.1] = ((freqPass n ct).1.toList.take (j.1 + 1)).sum := by
    have h1 : (algoK n ct).toList[j.1]? = some (algoK n ct)[j.1] := by simp
    have h2 : (prefixTail 0 (freqPass n ct).1.toList)[j.1]? =
        some (((freqPass n ct).1.toList.take (j.1 + 1)).sum) := by
      rw [List.getElem?_eq_getElem (by simp [hlen, j.2]),
        prefixTail_getElem 0 _ j.1 (by omega), zero_add]
    rw [hlist] at h1
    exact Option.some.inj (h1.symm.trans h2)
  rw [hget]
  have htake : (freqPass n ct).1.toList.take (j.1 + 1) =
      (List.range (j.1 + 1)).map (fun v ↦
        (Finset.univ.filter fun i : Fin m ↦ ct i = v).card) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro r hr₁ hr₂
      rw [List.getElem_take, List.getElem_map, List.getElem_range]
      have hr_lt : r < n := by
        simp [hlen] at hr₁
        omega
      simpa using freqPass_getElem n ct r hr_lt
  rw [htake, sum_range_card_filter_eq, thresholdCount_apply]

/-- Inner loop of counting sort emitting `cnt` copies of `val` onto `out` in `cnt` elementary
steps. -/
def emitCopiesAux (val : ℕ) : ℕ → Array ℕ → ℕ → Array ℕ × ℕ
  | 0, out, steps => (out, steps)
  | cnt + 1, out, steps => emitCopiesAux val cnt (out.push val) (steps + 1)

private theorem emitCopiesAux_toList (val cnt : ℕ) (out : Array ℕ) (steps : ℕ) :
    (emitCopiesAux val cnt out steps).1.toList = out.toList ++ List.replicate cnt val := by
  induction cnt generalizing out steps with
  | zero => simp [emitCopiesAux]
  | succ cnt ih =>
    rw [emitCopiesAux, ih, Array.toList_push, List.replicate_succ, List.append_assoc]
    rfl

private theorem emitCopiesAux_steps (val cnt : ℕ) (out : Array ℕ) (steps : ℕ) :
    (emitCopiesAux val cnt out steps).2 = steps + cnt := by
  induction cnt generalizing out steps with
  | zero => simp [emitCopiesAux]
  | succ cnt ih =>
    simp only [emitCopiesAux, ih]
    omega

/-- Pure specification of `countSortEmitAux` on bucket list `cs` starting at `val`. -/
def emitBucketsSpec : ℕ → List ℕ → List ℕ
  | _, [] => []
  | val, c :: cs => List.replicate c val ++ emitBucketsSpec (val + 1) cs

private theorem emitBucketsSpec_map_range (val B : ℕ) (f : ℕ → ℕ) :
    emitBucketsSpec val ((List.range B).map (fun idx ↦ f (val + idx))) =
      ((List.range B).map (fun idx ↦ List.replicate (f (val + idx)) (val + idx))).flatten := by
  induction B generalizing val with
  | zero => simp [emitBucketsSpec]
  | succ B ih =>
    rw [List.range_succ_eq_map, List.map_cons, emitBucketsSpec, Nat.add_zero, List.map_cons,
      List.flatten_cons, List.map_map, List.map_map]
    congr 1
    have hfn1 : ((fun idx ↦ f (val + idx)) ∘ Nat.succ) = fun idx ↦ f ((val + 1) + idx) :=
      funext fun idx ↦ congrArg f (by omega)
    have hfn2 : ((fun idx ↦ List.replicate (f (val + idx)) (val + idx)) ∘ Nat.succ) =
        fun idx ↦ List.replicate (f ((val + 1) + idx)) ((val + 1) + idx) :=
      funext fun idx ↦ by
        dsimp
        rw [show val + (idx + 1) = val + 1 + idx by omega]
    rw [hfn1, hfn2, ih (val + 1)]

/-- Second pass of counting sort iterating through buckets `(val, freq[val])` in ascending order,
counting `1` bucket inspection step plus `freq[val]` push steps per bucket. -/
def countSortEmitAux : List ℕ → ℕ → Array ℕ → ℕ → Array ℕ × ℕ
  | [], _, out, steps => (out, steps)
  | c :: cs, val, out, steps =>
      let em := emitCopiesAux val c out (steps + 1)
      countSortEmitAux cs (val + 1) em.1 em.2

private theorem countSortEmitAux_toList (cs : List ℕ) (val : ℕ) (out : Array ℕ) (steps : ℕ) :
    (countSortEmitAux cs val out steps).1.toList = out.toList ++ emitBucketsSpec val cs := by
  induction cs generalizing val out steps with
  | nil => simp [countSortEmitAux, emitBucketsSpec]
  | cons c cs ih => simp [countSortEmitAux, emitBucketsSpec, ih, emitCopiesAux_toList]

private theorem countSortEmitAux_steps (cs : List ℕ) (val : ℕ) (out : Array ℕ) (steps : ℕ) :
    (countSortEmitAux cs val out steps).2 = steps + cs.length + cs.sum := by
  induction cs generalizing val out steps with
  | nil => simp [countSortEmitAux]
  | cons c cs ih =>
    simp only [countSortEmitAux, ih, emitCopiesAux_steps, List.length_cons, List.sum_cons]
    omega

/-- Linear-time bounded counting sort on `a : Fin k → ℕ` over `{0, …, M}`, returning the sorted
output array paired with its exact elementary step count. -/
def countSortRun {k : ℕ} (M : ℕ) (a : Fin k → ℕ) : Array ℕ × ℕ :=
  let fp := freqPass (M + 1) a
  countSortEmitAux fp.1.toList 0 #[] fp.2

/-- Output list of linear-time bounded counting sort on `a : Fin k → ℕ` over `{0, …, M}`. -/
def countSort {k : ℕ} (M : ℕ) (a : Fin k → ℕ) : List ℕ :=
  (countSortRun M a).1.toList

theorem countSort_def {k : ℕ} (M : ℕ) (a : Fin k → ℕ) :
    countSort M a = (countSortRun M a).1.toList := rfl

/-- Elementary step count of `countSort M a`. -/
def countSortSteps {k : ℕ} (M : ℕ) (a : Fin k → ℕ) : ℕ :=
  (countSortRun M a).2

theorem countSortSteps_def {k : ℕ} (M : ℕ) (a : Fin k → ℕ) :
    countSortSteps M a = (countSortRun M a).2 := rfl

private theorem freqPass_toList_eq {k : ℕ} (B : ℕ) (a : Fin k → ℕ) :
    (freqPass B a).1.toList =
      (List.range B).map fun v ↦ (Finset.univ.filter fun i : Fin k ↦ a i = v).card := by
  apply List.ext_getElem
  · simp [freqPass_size]
  · intro r hr₁ hr₂
    rw [List.getElem_map, List.getElem_range]
    simpa using freqPass_getElem B a r (by simpa [freqPass_size] using hr₁)

private theorem pairwise_le_flatten_replicate (B : ℕ) (f : ℕ → ℕ) :
    (((List.range B).map fun v ↦ List.replicate (f v) v).flatten).Pairwise (· ≤ ·) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy ↦ ?_⟩
    rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
    rcases List.mem_map.mp hl with ⟨v, hv, rfl⟩
    have hx_eq : x = v := List.eq_of_mem_replicate hxl
    have hy_eq : y = B := List.eq_of_mem_replicate hy
    have hv_lt : v < B := List.mem_range.mp hv
    omega

/-- When every entry of `a : Fin k → ℕ` satisfies `a r ≤ M`, `countSort M a` performs exactly
`2 * k + M + 1` elementary steps ($O(k + M)$ time). -/
theorem countSortSteps_eq {k M : ℕ} {a : Fin k → ℕ} (ha : ∀ r : Fin k, a r ≤ M) :
    countSortSteps M a = 2 * k + M + 1 := by
  simp only [countSortSteps, countSortRun, countSortEmitAux_steps, freqPass_steps,
    Array.length_toList, freqPass_size]
  rw [freqPass_toList_eq, sum_range_card_filter_eq]
  have hfilt : (Finset.univ.filter fun r : Fin k ↦ a r < M + 1) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hr := ha r
    omega
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Correctness of bounded counting sort**: when every entry of `a : Fin k → ℕ` satisfies
`a r ≤ M`, `countSort M a` equals `List.ofFn (inc a)`. -/
theorem countSort_eq_ofFn_inc {k M : ℕ} {a : Fin k → ℕ} (ha : ∀ r : Fin k, a r ≤ M) :
    countSort M a = List.ofFn (inc a) := by
  have hcs : countSort M a =
      (((List.range (M + 1)).map fun v ↦
        List.replicate (Finset.univ.filter fun i : Fin k ↦ a i = v).card v).flatten) := by
    simp only [countSort, countSortRun, countSortEmitAux_toList, List.nil_append]
    rw [freqPass_toList_eq]
    simpa [zero_add] using emitBucketsSpec_map_range 0 (M + 1)
      (fun v ↦ (Finset.univ.filter fun i : Fin k ↦ a i = v).card)
  have hperm : (countSort M a).Perm (List.ofFn (inc a)) := by
    rw [List.perm_iff_count]
    intro v
    have hrhs : (List.ofFn (inc a)).count v =
        (Finset.univ.filter fun i : Fin k ↦ a i = v).card := by
      rw [List.count_ofFn]
      simpa [eq_comm] using card_filter_inc a (fun x ↦ x = v)
    rw [hrhs, hcs, List.count_flatten, List.map_map]
    have hcomp : (List.count v ∘ fun w ↦
        List.replicate (Finset.univ.filter fun i : Fin k ↦ a i = w).card w) =
          fun w ↦ List.count v
            (List.replicate (Finset.univ.filter fun i : Fin k ↦ a i = w).card w) := rfl
    rw [hcomp]
    by_cases hv : v < M + 1
    · have hterm : ∀ w ∈ List.range (M + 1),
          (List.replicate (Finset.univ.filter fun i : Fin k ↦ a i = w).card w).count v =
            if w = v then (Finset.univ.filter fun i : Fin k ↦ a i = v).card else 0 := by
        intro w _
        rw [List.count_replicate]
        by_cases hwv : w = v
        · subst hwv
          simp
        · simp [beq_false_of_ne hwv, hwv]
      rw [List.map_congr_left hterm, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      simp [Finset.mem_range.mpr hv]
    · have hemp : (Finset.univ.filter fun i : Fin k ↦ a i = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have := ha i
        omega
      rw [hemp, Finset.card_empty]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      have hw_lt : w < M + 1 := List.mem_range.mp hw
      rw [List.count_replicate]
      simp [beq_false_of_ne (by omega : w ≠ v)]
  exact List.Perm.eq_of_pairwise' (hcs ▸ pairwise_le_flatten_replicate (M + 1) _)
    (List.pairwise_ofFn.mpr fun i j hij ↦ monotone_inc a hij.le) hperm

/-- Linear-time loop checking `∀ r, a r < B` over `List.finRange k` in at most `k` steps. -/
def checkAllLtAux {k : ℕ} (B : ℕ) (a : Fin k → ℕ) : List (Fin k) → ℕ → Bool × ℕ
  | [], steps => (true, steps)
  | i :: is, steps =>
      if a i < B then checkAllLtAux B a is (steps + 1)
      else (false, steps + 1)

private theorem checkAllLtAux_eq_true {k : ℕ} (B : ℕ) (a : Fin k → ℕ) (xs : List (Fin k))
    (steps : ℕ) : (checkAllLtAux B a xs steps).1 = true ↔ ∀ i ∈ xs, a i < B := by
  induction xs generalizing steps with
  | nil => simp [checkAllLtAux]
  | cons i is ih =>
    simp only [checkAllLtAux, List.mem_cons]
    by_cases h : a i < B <;> simp [h, ih]

private theorem checkAllLtAux_steps_le {k : ℕ} (B : ℕ) (a : Fin k → ℕ) (xs : List (Fin k))
    (steps : ℕ) : (checkAllLtAux B a xs steps).2 ≤ steps + xs.length := by
  induction xs generalizing steps with
  | nil => simp [checkAllLtAux]
  | cons i is ih =>
    simp only [checkAllLtAux, List.length_cons]
    by_cases h : a i < B
    · simp only [h, ↓reduceIte]
      have := ih (steps + 1)
      omega
    · simp only [h, ↓reduceIte]
      omega

/-- Linear-time pairwise comparison loop checking `ks[r] ≤ bs[r]` across two lists in at most
`ks.length` steps. -/
def checkPointwiseLeAux : List ℕ → List ℕ → ℕ → Bool × ℕ
  | [], [], steps => (true, steps)
  | k :: ks, b :: bs, steps =>
      if k ≤ b then checkPointwiseLeAux ks bs (steps + 1)
      else (false, steps + 1)
  | _, _, steps => (false, steps + 1)

private theorem checkPointwiseLeAux_ofFn {n : ℕ} (f g : Fin n → ℕ) (steps : ℕ) :
    (checkPointwiseLeAux (List.ofFn f) (List.ofFn g) steps).1 = true ↔
      ∀ j : Fin n, f j ≤ g j := by
  induction n generalizing steps with
  | zero => simp [checkPointwiseLeAux]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, checkPointwiseLeAux]
    by_cases h0 : f 0 ≤ g 0 <;> simp [h0, ih, Fin.forall_fin_succ]

private theorem checkPointwiseLeAux_steps_le (ks bs : List ℕ) (steps : ℕ)
    (hlen : ks.length = bs.length) :
    (checkPointwiseLeAux ks bs steps).2 ≤ steps + ks.length := by
  induction ks generalizing bs steps with
  | nil =>
    cases bs with
    | nil => simp [checkPointwiseLeAux]
    | cons _ _ => cases hlen
  | cons k ks ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs =>
      simp only [checkPointwiseLeAux, List.length_cons] at hlen ⊢
      by_cases h : k ≤ b
      · simp only [h, ↓reduceIte]
        have := ih bs (steps + 1) (Nat.succ.inj hlen)
        omega
      · simp only [h, ↓reduceIte]
        omega

/-- Linear-time execution of the deterministic sandpile burning/recurrence check on arbitrary
configurations $c \in \mathrm{Config}_{m, n}$, paired with its elementary step count. -/
def detBurningAlgoRun {m n : ℕ} (c : BipartiteConfig m n) : Bool × ℕ :=
  let chkTop := checkAllLtAux n c.top (List.finRange m) 0
  if !chkTop.1 then (false, chkTop.2)
  else
    let chkBot := checkAllLtAux (m + 1) c.bot (List.finRange n) chkTop.2
    if !chkBot.1 then (false, chkBot.2)
    else
      let kRes := algoKRun n c.top
      let bRes := countSortRun m c.bot
      checkPointwiseLeAux kRes.1.toList bRes.1.toList (chkBot.2 + kRes.2 + bRes.2)

/-- **Linear-time deterministic recurrence checking algorithm** on $\mathrm{Config}_{m, n}$:
verifies stability ($c^t_i < n$ and $c^b_j < m + 1$), computes $k = (k_1, \dots, k_n)$ via `algoK`,
sorts $c^b$ via `countSort`, and checks $k_j \le \tilde{c}^b_j$ for all $j \in [n]$. -/
def detBurningAlgo {m n : ℕ} (c : BipartiteConfig m n) : Bool :=
  (detBurningAlgoRun c).1

theorem detBurningAlgo_def {m n : ℕ} (c : BipartiteConfig m n) :
    detBurningAlgo c = (detBurningAlgoRun c).1 := rfl

/-- Elementary step count of `detBurningAlgo c`. -/
def detBurningAlgoSteps {m n : ℕ} (c : BipartiteConfig m n) : ℕ :=
  (detBurningAlgoRun c).2

theorem detBurningAlgoSteps_def {m n : ℕ} (c : BipartiteConfig m n) :
    detBurningAlgoSteps c = (detBurningAlgoRun c).2 := rfl

/-- **Correctness of `detBurningAlgo`**: on $K_{m, n}^0$ (`n ≥ 1`), `detBurningAlgo c = true` holds
if and only if `c` is bipartite-stable and deterministically recurrent. -/
theorem detBurningAlgo_eq_true_iff {m n : ℕ} [NeZero n] (c : BipartiteConfig m n) :
    detBurningAlgo c = true ↔ ∃ hc : IsBipartiteStable c, IsDetRecBipartite ⟨c, hc⟩ := by
  simp only [detBurningAlgo, detBurningAlgoRun]
  have htop_iff : (checkAllLtAux n c.top (List.finRange m) 0).1 = true ↔
      ∀ i : Fin m, c.top i < n := by
    rw [checkAllLtAux_eq_true]
    simp [List.mem_finRange]
  by_cases htop : (checkAllLtAux n c.top (List.finRange m) 0).1 = true
  · simp only [htop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set s₁ := (checkAllLtAux n c.top (List.finRange m) 0).2
    have hbot_iff : (checkAllLtAux (m + 1) c.bot (List.finRange n) s₁).1 = true ↔
        ∀ j : Fin n, c.bot j < m + 1 := by
      rw [checkAllLtAux_eq_true]
      simp [List.mem_finRange]
    by_cases hbot : (checkAllLtAux (m + 1) c.bot (List.finRange n) s₁).1 = true
    · simp only [hbot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hc_stab : IsBipartiteStable c := ⟨htop_iff.mp htop, hbot_iff.mp hbot⟩
      have hk_list : (algoKRun n c.top).1.toList = List.ofFn (thresholdCount c.top n) := by
        apply List.ext_getElem
        · simp
        · intro r hr₁ hr₂
          rw [List.getElem_ofFn]
          simpa [algoK] using algoK_getElem_eq_thresholdCount c.top ⟨r, by simpa using hr₂⟩
      have hb_le : ∀ j : Fin n, c.bot j ≤ m := fun j ↦ by
        have := hc_stab.2 j
        omega
      have hb_list : (countSortRun m c.bot).1.toList = List.ofFn (inc c.bot) :=
        countSort_eq_ofFn_inc hb_le
      rw [hk_list, hb_list, checkPointwiseLeAux_ofFn]
      exact ⟨fun hrec ↦ ⟨hc_stab,
          (isDetRecBipartite_iff_forall_thresholdCount_le ⟨c, hc_stab⟩).mpr hrec⟩,
        fun ⟨_, hrec⟩ ↦ (isDetRecBipartite_iff_forall_thresholdCount_le ⟨c, hc_stab⟩).mp hrec⟩
    · simp only [Bool.eq_false_iff.mpr hbot, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        false_iff]
      exact fun ⟨hc_stab, _⟩ ↦ hbot (hbot_iff.mpr hc_stab.2)
  · simp only [Bool.eq_false_iff.mpr htop, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      false_iff]
    exact fun ⟨hc_stab, _⟩ ↦ htop (htop_iff.mpr hc_stab.1)

/-- **Linear $O(m + n)$ step bound for `detBurningAlgo`**: for every configuration
$c \in \mathrm{Config}_{m, n}$, `detBurningAlgoSteps c ≤ 3 * m + 5 * n + 1`. -/
theorem detBurningAlgoSteps_le {m n : ℕ} (c : BipartiteConfig m n) :
    detBurningAlgoSteps c ≤ 3 * m + 5 * n + 1 := by
  simp only [detBurningAlgoSteps, detBurningAlgoRun]
  have hs₁ : (checkAllLtAux n c.top (List.finRange m) 0).2 ≤ m := by
    simpa using checkAllLtAux_steps_le n c.top (List.finRange m) 0
  by_cases htop : (checkAllLtAux n c.top (List.finRange m) 0).1 = true
  · simp only [htop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set s₁ := (checkAllLtAux n c.top (List.finRange m) 0).2
    have hs₂ : (checkAllLtAux (m + 1) c.bot (List.finRange n) s₁).2 ≤ s₁ + n := by
      simpa using checkAllLtAux_steps_le (m + 1) c.bot (List.finRange n) s₁
    by_cases hbot : (checkAllLtAux (m + 1) c.bot (List.finRange n) s₁).1 = true
    · simp only [hbot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hbot_lt : ∀ j : Fin n, c.bot j ≤ m := fun j ↦ by
        have h := (checkAllLtAux_eq_true (m + 1) c.bot (List.finRange n) s₁).mp hbot j
          (List.mem_finRange j)
        omega
      have hs₃ : (algoKRun n c.top).2 = m + n := algoKSteps_eq n c.top
      have hs₄ : (countSortRun m c.bot).2 = 2 * n + m + 1 := countSortSteps_eq hbot_lt
      have hk_len : (algoKRun n c.top).1.toList.length = n := by simp
      have hb_len : (countSortRun m c.bot).1.toList.length = n := by
        simpa [countSort] using congrArg List.length (countSort_eq_ofFn_inc hbot_lt)
      have hchk := checkPointwiseLeAux_steps_le (algoKRun n c.top).1.toList
        (countSortRun m c.bot).1.toList
        ((checkAllLtAux (m + 1) c.bot (List.finRange n) s₁).2 + (algoKRun n c.top).2 +
          (countSortRun m c.bot).2) (hk_len.trans hb_len.symm)
      omega
    · simp only [Bool.eq_false_iff.mpr hbot, Bool.not_false, ↓reduceIte]
      omega
  · simp only [Bool.eq_false_iff.mpr htop, Bool.not_false, ↓reduceIte]
    omega

/-- Uniform linear-time bound $O(m + n)$ for `detBurningAlgoSteps` across all dimensions $m, n$
and inputs $c \in \mathrm{Config}_{m, n}$. -/
theorem exists_linear_bound_detBurningAlgoSteps :
    ∃ C₁ C₀ : ℕ, ∀ (m n : ℕ) (c : BipartiteConfig m n),
      detBurningAlgoSteps c ≤ C₁ * (m + n) + C₀ :=
  ⟨5, 1, fun _ _ c ↦ (detBurningAlgoSteps_le c).trans (by omega)⟩

end Algorithms

end Papers.arxiv_2409_11811
