
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16405.GreedyDecomposition
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2.2 Foundation: Suffix-Decomposition Infrastructure for $C_n(p,k)$

This module develops the real-parameter suffix-decomposition infrastructure for the greedy Gray
code algorithm on $C_n(p,k)$ for $p \in \mathbb{R}_+$ (Section 3.2 of Hassler, Vajnovszki, and
Wong, *Greedy Gray Codes for some Restricted Classes of Binary Words*, `arXiv:2406.16405`,
EPTCS 403, 2024, pp. 117–120), including `greedyRealC`, `genRealC`, `betaC`, `gammaC`,
`minPrefixLen`, `stepZeros`, `ceil_mul_mono`, `gammaLastReal`, phase-decomposition lemmas,
`RealGreedyProp`, `realGreedyProp_of_eq`, and `realGreedyProp_one_of_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16405

open Finset

/-! ## Decidability, $\textit{Gen}_p(n,k)$, $\beta_{n,k}^i$, and $\gamma_{n,k}$ -/

/-- The list $\mathcal{D}_p(\alpha)$ for $C_n(p,k)$ with real parameter $p \in \mathbb{R}$. -/
noncomputable def greedyRealC (n : ℕ) (p : ℝ) (k : ℕ) (α : List Bool) : List (List Bool) :=
  greedyList (realPrefixConstrainedWords n p k) α

lemma greedyRealC_def (n : ℕ) (p : ℝ) (k : ℕ) (α : List Bool) :
    greedyRealC n p k α = greedyList (realPrefixConstrainedWords n p k) α := rfl

noncomputable instance instDecidableIsHomogeneousGrayCodeGreedyRealC
    (n : ℕ) (p : ℝ) (k : ℕ) (α : List Bool) :
    Decidable (IsHomogeneousGrayCode (realPrefixConstrainedWords n p k) (greedyRealC n p k α)) :=
  instDecidableIsHomogeneousGrayCodeGreedyList (realPrefixConstrainedWords n p k) α

/-- The generator set $\textit{Gen}_p(n,k)$ for $C_n(p,k)$ with $p \in \mathbb{R}$. -/
noncomputable def genRealC (n : ℕ) (p : ℝ) (k : ℕ) : Finset (List Bool) :=
  (realPrefixConstrainedWords n p k).filter
    (fun α => IsHomogeneousGrayCode (realPrefixConstrainedWords n p k) (greedyRealC n p k α))

lemma mem_genRealC_iff {n k : ℕ} {p : ℝ} {α : List Bool} :
    α ∈ genRealC n p k ↔ α ∈ realPrefixConstrainedWords n p k ∧
      ∀ w ∈ realPrefixConstrainedWords n p k, w ∈ greedyRealC n p k α := by
  rw [genRealC, mem_filter, greedyRealC, isHomogeneousGrayCode_greedyList_iff]

/-- The word $\beta_{n,k}^i = 0^i 1^k 0^{n-i-k}$. -/
def betaC (n k i : ℕ) : List Bool :=
  List.replicate i false ++ List.replicate k true ++ List.replicate (n - i - k) false
lemma betaC_def (n k i : ℕ) : betaC n k i =
    List.replicate i false ++ List.replicate k true ++ List.replicate (n - i - k) false := rfl

/-- The word $\gamma_{n,k} = \beta_{n,k}^{n-k} = 0^{n-k}1^k$. -/
def gammaC (n k : ℕ) : List Bool :=
  List.replicate (n - k) false ++ List.replicate k true
lemma gammaC_def (n k : ℕ) :
    gammaC n k = List.replicate (n - k) false ++ List.replicate k true := rfl

@[simp] lemma betaC_sub_self (n k : ℕ) : betaC n k (n - k) = gammaC n k := by
  simp [betaC, gammaC, show n - (n - k) - k = 0 by omega]
@[simp] lemma length_gammaC {n k : ℕ} (h : k ≤ n) : (gammaC n k).length = n := by
  simp [gammaC]; omega
@[simp] lemma weight_gammaC (n k : ℕ) : weight (gammaC n k) = k := by simp [gammaC]
@[simp] lemma length_betaC {n k i : ℕ} (h : i + k ≤ n) : (betaC n k i).length = n := by
  simp [betaC]; omega
@[simp] lemma weight_betaC (n k i : ℕ) : weight (betaC n k i) = k := by simp [betaC]

lemma gammaC_eq_append_true {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    gammaC n k = gammaC (n - 1) (k - 1) ++ [true] := by
  unfold gammaC
  conv_lhs => rw [show n - k = (n - 1) - (k - 1) by omega,
    show k = (k - 1) + 1 by omega, List.replicate_succ']
  simp [List.append_assoc]

lemma gammaC_append_false_eq_betaC {n k : ℕ} (hk : k + 1 ≤ n) :
    gammaC (n - 1) k ++ [false] = betaC n k (n - 1 - k) := by
  unfold gammaC betaC; rw [show n - (n - 1 - k) - k = 1 by omega]; rfl

lemma betaC_eq_append_false {n k i : ℕ} (hi : i + k < n) :
    betaC n k i = betaC (n - 1) k i ++ [false] := by
  unfold betaC
  conv_lhs => rw [show n - i - k = (n - 1 - i - k) + 1 by omega, List.replicate_succ']
  simp [List.append_assoc]

/-! ## Minimum Prefix Length and Suffix Decompositions for $p \in \mathbb{R}_+$ -/

/-- Minimum length $\lceil p k \rceil + k$ of a prefix of weight $k$ in $C_n(p,\cdot)$. -/
noncomputable def minPrefixLen (p : ℝ) (k : ℕ) : ℕ := ⌈p * (k : ℝ)⌉₊ + k
lemma minPrefixLen_def (p : ℝ) (k : ℕ) : minPrefixLen p k = ⌈p * (k : ℝ)⌉₊ + k := rfl

/-- Number of additional $0$'s required between the $(k-1)$-st and $k$-th $1$ in $C_n(p,\cdot)$. -/
noncomputable def stepZeros (p : ℝ) (k : ℕ) : ℕ := ⌈p * (k : ℝ)⌉₊ - ⌈p * ((k - 1 : ℕ) : ℝ)⌉₊

@[simp] lemma minPrefixLen_zero (p : ℝ) : minPrefixLen p 0 = 0 := by simp [minPrefixLen]
@[simp] lemma minPrefixLen_one (p : ℝ) : minPrefixLen p 1 = ⌈p⌉₊ + 1 := by simp [minPrefixLen]

lemma ceil_mul_mono {p : ℝ} (hp : 0 ≤ p) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ⌈p * (k₁ : ℝ)⌉₊ ≤ ⌈p * (k₂ : ℝ)⌉₊ :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hp)

lemma minPrefixLen_eq_add_stepZeros {p : ℝ} (hp : 0 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    minPrefixLen p k = minPrefixLen p (k - 1) + stepZeros p k + 1 := by
  unfold minPrefixLen stepZeros; have := ceil_mul_mono hp (by omega : k - 1 ≤ k); omega
lemma le_minPrefixLen {p : ℝ} (k : ℕ) : k ≤ minPrefixLen p k := by unfold minPrefixLen; omega

lemma minPrefixLen_le_iff {p : ℝ} (hp : 0 ≤ p) {k n : ℕ} :
    minPrefixLen p k ≤ n ↔ (p + 1) * (k : ℝ) ≤ (n : ℝ) := by
  unfold minPrefixLen; constructor
  · intro h; have hk : k ≤ n := by omega
    have h2 : p * (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := (Nat.ceil_le).mp (by omega)
    rw [Nat.cast_sub hk] at h2; linarith
  · intro h; have hpk : 0 ≤ p * (k : ℝ) := mul_nonneg hp (Nat.cast_nonneg k)
    have hk : k ≤ n := Nat.cast_le.mp (by linarith : (k : ℝ) ≤ (n : ℝ))
    have h1 : ⌈p * (k : ℝ)⌉₊ ≤ n - k := (Nat.ceil_le).mpr (by rw [Nat.cast_sub hk]; linarith)
    omega

lemma isRealPrefixConstrained_iff_forall_minPrefixLen {p : ℝ} (hp : 0 ≤ p) (w : List Bool) :
    IsRealPrefixConstrained p w ↔
      ∀ u : List Bool, u <+: w → minPrefixLen p (weight u) ≤ u.length := by
  rw [isRealPrefixConstrained_iff_forall_prefix_length]
  exact forall_congr' fun _ => imp_congr_right fun _ => (minPrefixLen_le_iff hp).symm

@[simp] lemma isRealPrefixConstrained_replicate_false (p : ℝ) (n : ℕ) :
    IsRealPrefixConstrained p (List.replicate n false) := by
  intro u ⟨t, ht⟩
  have hwt : weight (List.replicate n false) = 0 := weight_replicate_false n
  rw [← ht, weight_append] at hwt
  have hu0 : u.count true = 0 := by rw [← weight_eq_count_true]; omega
  simp [hu0]

@[simp] lemma realPrefixConstrainedWords_zero_weight (n : ℕ) (p : ℝ) :
    realPrefixConstrainedWords n p 0 = {List.replicate n false} := by
  ext w; simp only [mem_realPrefixConstrainedWords, mem_singleton]
  refine ⟨fun ⟨hlen, hwt, _⟩ => ?_, fun h => h ▸ ⟨List.length_replicate,
    weight_replicate_false n, isRealPrefixConstrained_replicate_false p n⟩⟩
  have hmem : w ∈ weightWords n 0 := mem_weightWords.mpr ⟨hlen, hwt⟩
  rwa [weightWords_zero_right n, mem_singleton] at hmem

lemma isRealPrefixConstrained_append_false_iff {p : ℝ} (hp : 0 ≤ p) (w : List Bool) :
    IsRealPrefixConstrained p (w ++ [false]) ↔ IsRealPrefixConstrained p w := by
  rw [isRealPrefixConstrained_iff_forall_minPrefixLen hp,
    isRealPrefixConstrained_iff_forall_minPrefixLen hp]
  refine ⟨fun h u hu => h u (hu.trans (List.prefix_append w [false])), fun h u ⟨t, ht⟩ => ?_⟩
  rcases List.eq_nil_or_concat t with rfl | ⟨t', c, rfl⟩
  · simp only [List.append_nil] at ht; subst ht
    have hw := h w List.prefix_rfl
    simp only [weight_append, weight_cons_false, weight_nil, Nat.add_zero, List.length_append,
      List.length_singleton]; omega
  · rw [List.concat_eq_append, ← List.append_assoc] at ht
    exact h u ⟨t', List.append_inj_left' ht rfl⟩

lemma isRealPrefixConstrained_append_true_iff {p : ℝ} (hp : 0 ≤ p) {w : List Bool}
    (hfull : minPrefixLen p (weight w + 1) ≤ w.length + 1) :
    IsRealPrefixConstrained p (w ++ [true]) ↔ IsRealPrefixConstrained p w := by
  rw [isRealPrefixConstrained_iff_forall_minPrefixLen hp,
    isRealPrefixConstrained_iff_forall_minPrefixLen hp]
  refine ⟨fun h u hu => h u (hu.trans (List.prefix_append w [true])), fun h u ⟨t, ht⟩ => ?_⟩
  rcases List.eq_nil_or_concat t with rfl | ⟨t', c, rfl⟩
  · simp only [List.append_nil] at ht; subst ht; simpa [weight_append] using hfull
  · rw [List.concat_eq_append, ← List.append_assoc] at ht
    exact h u ⟨t', List.append_inj_left' ht rfl⟩

lemma minPrefixLen_le_of_mem_realPrefixConstrainedWords {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {w : List Bool} (hw : w ∈ realPrefixConstrainedWords n p k) : minPrefixLen p k ≤ n := by
  rcases mem_realPrefixConstrainedWords.mp hw with ⟨hlen, hwt, hpc⟩
  simpa [hlen, hwt] using
    (isRealPrefixConstrained_iff_forall_minPrefixLen hp w).mp hpc w List.prefix_rfl

lemma mem_realPrefixConstrainedWords_append_false_iff {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hn : 1 ≤ n) {u : List Bool} (hu : u.length = n - 1) :
    u ++ [false] ∈ realPrefixConstrainedWords n p k ↔
      u ∈ realPrefixConstrainedWords (n - 1) p k := by
  simp only [mem_realPrefixConstrainedWords, isRealPrefixConstrained_append_false_iff hp,
    List.length_append, List.length_singleton, weight_append, weight_cons_false, weight_nil,
    Nat.add_zero, hu]
  exact ⟨fun ⟨_, hwt, hpc⟩ => ⟨trivial, hwt, hpc⟩, fun ⟨_, hwt, hpc⟩ => ⟨by omega, hwt, hpc⟩⟩

lemma mem_realPrefixConstrainedWords_append_true_iff {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hk : 1 ≤ k) (hn : minPrefixLen p k ≤ n) {u : List Bool} (hu : u.length = n - 1) :
    u ++ [true] ∈ realPrefixConstrainedWords n p k ↔
      u ∈ realPrefixConstrainedWords (n - 1) p (k - 1) := by
  have hn_pos : 1 ≤ n := by have := le_minPrefixLen (p := p) k; omega
  simp only [mem_realPrefixConstrainedWords, List.length_append, List.length_singleton,
    weight_append, weight_cons_true, weight_nil, Nat.zero_add, hu]
  refine ⟨fun ⟨_, hwt, hpc⟩ => ⟨trivial, by omega,
    (isRealPrefixConstrained_append_true_iff hp (by rw [hwt, hu]; omega)).mp hpc⟩,
    fun ⟨_, hwt, hpc⟩ => ?_⟩
  have hk1 : weight u + 1 = k := by omega
  exact ⟨by omega, hk1,
    (isRealPrefixConstrained_append_true_iff hp (by rw [hk1, hu]; omega)).mpr hpc⟩

lemma notMem_realPrefixConstrainedWords_append_false_of_eq {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hk : 1 ≤ k) (hn : n = minPrefixLen p k) (u : List Bool) :
    u ++ [false] ∉ realPrefixConstrainedWords n p k := by
  intro hmem
  have hn_pos : 1 ≤ n := by have := le_minPrefixLen (p := p) k; omega
  have hu_len : u.length = n - 1 := by
    have := (mem_realPrefixConstrainedWords.mp hmem).1; simp at this; omega
  have hu_mem := (mem_realPrefixConstrainedWords_append_false_iff hp hn_pos hu_len).mp hmem
  have := minPrefixLen_le_of_mem_realPrefixConstrainedWords hp hu_mem; omega

lemma eq_append_false_or_true_of_mem_realPrefixConstrainedWords {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hk : 1 ≤ k) {w : List Bool} (hw : w ∈ realPrefixConstrainedWords n p k) :
    (∃ u ∈ realPrefixConstrainedWords (n - 1) p k, w = u ++ [false]) ∨
      (∃ u ∈ realPrefixConstrainedWords (n - 1) p (k - 1), w = u ++ [true]) := by
  have hn : minPrefixLen p k ≤ n := minPrefixLen_le_of_mem_realPrefixConstrainedWords hp hw
  have hn_pos : 1 ≤ n := by have := le_minPrefixLen (p := p) k; omega
  have hlen : w.length = n := (mem_realPrefixConstrainedWords.mp hw).1
  have hne : w.reverse ≠ [] := by
    intro hnil; have : w.reverse.length = 0 := by simp [hnil]
    rw [List.length_reverse] at this; omega
  rcases List.exists_cons_of_ne_nil hne with ⟨b, u, hrev⟩
  have hw_eq : w = u.reverse ++ [b] := by simpa using congrArg List.reverse hrev
  have hu_len : u.reverse.length = n - 1 := by
    have := congrArg List.length hw_eq
    simp only [List.length_append, List.length_singleton] at this; omega
  subst hw_eq; cases b
  · exact Or.inl ⟨u.reverse,
      (mem_realPrefixConstrainedWords_append_false_iff hp hn_pos hu_len).mp hw, rfl⟩
  · exact Or.inr ⟨u.reverse,
      (mem_realPrefixConstrainedWords_append_true_iff hp hk hn hu_len).mp hw, rfl⟩

lemma isRealPrefixConstrained_replicate_false_append {p : ℝ} (hp : 0 ≤ p)
    {m : ℕ} {t : List Bool} (hm : ⌈p * (weight t : ℝ)⌉₊ ≤ m) :
    IsRealPrefixConstrained p (List.replicate m false ++ t) := by
  rw [isRealPrefixConstrained_iff_forall_minPrefixLen hp]; intro u ⟨s, hs⟩
  rcases List.append_eq_append_iff.mp hs with ⟨v, h1, rfl⟩ | ⟨c, rfl, h2⟩
  · have hu_wt : weight u = 0 := by
      have := congrArg weight h1; simp only [weight_append, weight_replicate_false] at this; omega
    simp [hu_wt]
  · have hwt : weight c ≤ weight t := by
      have := congrArg weight h2; simp only [weight_append] at this; omega
    have hceil : ⌈p * (weight c : ℝ)⌉₊ ≤ m := (ceil_mul_mono hp hwt).trans hm
    have hc_len : weight c ≤ c.length := weight_le_length c
    simp only [weight_append, weight_replicate_false, Nat.zero_add, List.length_append,
      List.length_replicate, minPrefixLen]; omega

lemma betaC_mem_realPrefixConstrainedWords {n k i : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hi1 : ⌈p * (k : ℝ)⌉₊ ≤ i) (hi2 : i + k ≤ n) :
    betaC n k i ∈ realPrefixConstrainedWords n p k := by
  rw [mem_realPrefixConstrainedWords]; refine ⟨length_betaC hi2, weight_betaC n k i, ?_⟩
  unfold betaC; rw [List.append_assoc]
  exact isRealPrefixConstrained_replicate_false_append hp (by simpa using hi1)

lemma gammaC_mem_realPrefixConstrainedWords {n k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hn : minPrefixLen p k ≤ n) : gammaC n k ∈ realPrefixConstrainedWords n p k := by
  rw [← betaC_sub_self]; unfold minPrefixLen at hn
  exact betaC_mem_realPrefixConstrainedWords hp (by omega) (by omega)

/-! ## Greedy Transition and Suffix-Lifting Helper Lemmas -/

lemma IsSuffixPartitioned.map_append_of_ne {L₁ L₂ : List (List Bool)} {b₁ b₂ : Bool}
    (h₁ : IsSuffixPartitioned L₁) (h₂ : IsSuffixPartitioned L₂) (hne : b₁ ≠ b₂) :
    IsSuffixPartitioned (L₁.map (· ++ [b₁]) ++ L₂.map (· ++ [b₂])) := by
  refine IsSuffixPartitioned.append_of_last_bit_ne (h₁.map_append_suffix [b₁])
    (h₂.map_append_suffix [b₂]) ?_ ?_ hne
  · intro w hw; rcases List.mem_map.mp hw with ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨z, _, rfl⟩; exact ⟨z, rfl⟩

lemma greedyNext_eq_none_of_forall_mem {S : Finset (List Bool)} {visited : List (List Bool)}
    (h : ∀ u ∈ S, u ∈ visited) (w : List Bool) : greedyNext S visited w = none :=
  greedyNext_eq_none_iff.mpr fun _ _ _ hs => h _ hs

lemma greedyNext_eq_none_mono {S : Finset (List Bool)} {L L' : List (List Bool)} {w : List Bool}
    (h : greedyNext S L w = none) (hsub : ∀ u ∈ L, u ∈ L') : greedyNext S L' w = none :=
  greedyNext_eq_none_iff.mpr fun i j hm hs => hsub _ ((greedyNext_eq_none_iff.mp h) i j hm hs)

lemma greedyList_append_eq_map_of_forall_suffix {S₁ S : Finset (List Bool)} {b : Bool} {m₁ : ℕ}
    (hS₁_len : ∀ u ∈ S₁, u.length = m₁)
    (h_mem₁ : ∀ u : List Bool, u.length = m₁ → (u ++ [b] ∈ S ↔ u ∈ S₁))
    (h_all_b : ∀ w ∈ S, [b] <:+ w) {α₁ : List Bool} (hα₁ : α₁ ∈ S₁) :
    greedyList S (α₁ ++ [b]) = (greedyList S₁ α₁).map (· ++ [b]) := by
  apply greedyList_append_eq_map hS₁_len h_mem₁ hα₁
  set w₁ := (greedyList S₁ α₁).getLast (greedyList_ne_nil hα₁)
  have hw₁_len : w₁.length = m₁ :=
    hS₁_len w₁ (mem_S_of_mem_greedyList (List.getLast_mem (greedyList_ne_nil hα₁)))
  have hnone := greedyNext_getLast_greedyList_eq_none hα₁
  rw [greedyNext_eq_none_iff]; intro i j hm hs
  have hlt := lt_length_of_isHomogeneousMove_append_of_suffix hm (h_all_b _ hs)
  rw [swapBits_append_of_lt hlt.1 hlt.2] at hs ⊢
  have hm' := (isHomogeneousMove_append_iff_of_lt hlt.1 hlt.2).mp hm
  have hs' := (h_mem₁ (swapBits w₁ i j) (by simp [hw₁_len])).mp hs
  exact List.mem_map.mpr ⟨swapBits w₁ i j, (greedyNext_eq_none_iff.mp hnone) i j hm' hs', rfl⟩

lemma greedyNext_append_true_bridge {S : Finset (List Bool)} {V₁ : List (List Bool)}
    {z : List Bool} {a d : ℕ} (hz : z = [] ∨ [true] <:+ z)
    (hV₁ : ∀ v ∈ S, ¬ [false] <:+ v → v ∈ V₁)
    (hv : (z ++ List.replicate a false) ++ [true] ++ List.replicate d false ++ [false] ∈ S)
    (hnv : (z ++ List.replicate a false) ++ [true] ++ List.replicate d false ++ [false] ∉ V₁)
    (h_no_early : ∀ a₁ a₂ : ℕ, a = a₁ + 1 + a₂ →
      (z ++ List.replicate a₁ false ++ [true] ++
        List.replicate (a₂ + 1 + d) false ++ [false]) ∉ S) :
    greedyNext S V₁
      ((z ++ List.replicate a false) ++ [false] ++ List.replicate d false ++ [true]) =
      some ((z ++ List.replicate a false) ++ [true] ++ List.replicate d false ++ [false]) := by
  set y := z ++ List.replicate a false
  set u₀ := y ++ [true] ++ List.replicate d false
  set w := y ++ [false] ++ List.replicate d false ++ [true]
  rcases isHomogeneousMove_rightmost_true_to_end y d with ⟨hm₀, hswap₀⟩
  have hm_w : IsHomogeneousMove w u₀.length y.length := by have := hm₀.symm; rwa [hswap₀] at this
  have hswap_w : swapBits w u₀.length y.length = u₀ ++ [false] := by
    have := swapBits_swapBits hm₀; rwa [hswap₀] at this
  have hu₀_len : u₀.length = z.length + a + 1 + d := by simp [u₀, y]; omega
  have hy_len : y.length = z.length + a := by simp [y]
  have hw_len : w.length = u₀.length + 1 := by simp [w, u₀]; omega
  rw [greedyNext_eq_some_iff]; refine ⟨u₀.length, y.length, hswap_w.symm, ?_, ?_⟩
  · rw [isValidGreedyPair_eq_true_iff, hswap_w]; exact ⟨hm_w, hv, hnv⟩
  · intro i j hval
    rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨hm, hs, hnv'⟩
    have hi_lt1 : i < u₀.length + 1 := by simpa [hw_len] using hm.1
    have hj_lt1 : j < u₀.length + 1 := by simpa [hw_len] using hm.2.1
    have hj_lt : j < u₀.length := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt1) with hlt | rfl
      · exact hlt
      · have hbit := hm.2.2.2.1; rw [hm_w.2.2.1] at hbit; cases hbit
    have hi_eq : i = u₀.length := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi_lt1) with hi_lt | rfl
      · exfalso; set w₁ := y ++ [false] ++ List.replicate d false
        have hw₁_len : w₁.length = u₀.length := by simp [w₁, u₀]
        have hswap' : swapBits w i j = swapBits w₁ i j ++ [true] :=
          swapBits_append_of_lt (w := w₁) (s := [true])
            (hw₁_len.symm ▸ hi_lt) (hw₁_len.symm ▸ hj_lt)
        refine hnv' (hV₁ _ hs ?_); rw [hswap']; rintro ⟨t, ht⟩
        have h := List.append_inj_right' ht rfl; simp at h
      · rfl
    subst hi_eq; refine Or.inr ⟨rfl, ?_⟩
    by_contra hlt_y; have hj_lt_y : j < y.length := by omega
    have hz_le : z.length ≤ j := by
      by_contra hlt_z; have hj_lt_z : j < z.length := by omega
      rcases hz with rfl | ⟨z', rfl⟩
      · simp at hj_lt_z
      · have hz'_len : (z' ++ [true]).length = z'.length + 1 := by simp
        have h_at_z' : w[z'.length]? = some true := by
          have hw_split : w = z' ++ ([true] ++ List.replicate a false ++ [false] ++
              List.replicate d false ++ [true]) := by simp [w, y, List.append_assoc]
          rw [hw_split, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hj_le_z' : j ≤ z'.length := Nat.le_of_lt_succ (by simpa [hz'_len] using hj_lt_z)
        rcases lt_or_eq_of_le hj_le_z' with hlt' | rfl
        · have hmid := hm.2.2.2.2 z'.length (by omega) (by omega); rw [h_at_z'] at hmid; cases hmid
        · have hbit := hm.2.2.2.1; rw [h_at_z'] at hbit; cases hbit
    set a₁ := j - z.length; set a₂ := z.length + a - 1 - j
    have ha_eq : a = a₁ + 1 + a₂ := by omega
    set y' := z ++ List.replicate a₁ false; set d' := a₂ + 1 + d
    have hy'_len : y'.length = j := by simp [y']; omega
    have hw_eq : w = y' ++ [false] ++ List.replicate d' false ++ [true] := by
      have hrep : List.replicate a false ++ [false] ++ List.replicate d false =
          List.replicate a₁ false ++ [false] ++ List.replicate d' false := by
        rw [← List.replicate_succ', ← List.replicate_add,
          ← List.replicate_succ', ← List.replicate_add]
        exact congrArg (List.replicate · false) (by omega)
      simpa [w, y, y', List.append_assoc] using congrArg (fun l => z ++ l ++ [true]) hrep
    rcases isHomogeneousMove_rightmost_true_to_end y' d' with ⟨hm', hswap'⟩
    have hu'_len : (y' ++ [true] ++ List.replicate d' false).length = u₀.length := by
      simp [y', d', hu₀_len]; omega
    have hswap_j : swapBits w u₀.length j = y' ++ [true] ++ List.replicate d' false ++ [false] := by
      rw [hw_eq, ← hu'_len, ← hy'_len, ← hswap']; exact swapBits_swapBits hm'
    rw [hswap_j] at hs; exact h_no_early a₁ a₂ ha_eq hs

/-! ## Terminal Word of $\mathcal{D}_p(\gamma_{n,k})$ and Phase-Decomposition Lemmas -/

/-- The last word of $\mathcal{D}_p(\gamma_{n,k})$ for $p \in \mathbb{R}_+$, $k \ge 1$, and
$n \ge \lceil p k \rceil + k$. -/
noncomputable def gammaLastReal (p : ℝ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | n, 1 => if n = minPrefixLen p 1 then gammaC n 1 else gammaC (n - 1) 1 ++ [false]
  | n, k + 2 =>
    if n = minPrefixLen p (k + 2) then gammaLastReal p (n - 1) (k + 1) ++ [true]
    else if Odd (k + 2) then gammaC (n - 1) (k + 2) ++ [false]
    else gammaLastReal p (minPrefixLen p (k + 2) - 1) (k + 1) ++ [true] ++
      List.replicate (n - minPrefixLen p (k + 2)) false

lemma gammaLastReal_one_of_eq {p : ℝ} {n : ℕ} (hn : n = minPrefixLen p 1) :
    gammaLastReal p n 1 = gammaC n 1 := by simp [gammaLastReal, hn]

lemma gammaLastReal_eq_append_true {p : ℝ} {n k : ℕ} (hk : 2 ≤ k) (hn : n = minPrefixLen p k) :
    gammaLastReal p n k = gammaLastReal p (n - 1) (k - 1) ++ [true] := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩; simp [gammaLastReal, hn]

lemma gammaLastReal_odd_of_lt {p : ℝ} {n k : ℕ} (hodd : Odd k) (hn : minPrefixLen p k < n) :
    gammaLastReal p n k = gammaC (n - 1) k ++ [false] := by
  have hne : n ≠ minPrefixLen p k := Nat.ne_of_gt hn
  cases k with
  | zero => rcases hodd with ⟨m, hm⟩; omega
  | succ k₁ =>
    cases k₁ with
    | zero => simp only [gammaLastReal, hne, ↓reduceIte]
    | succ m => simp only [gammaLastReal, hne, hodd, ↓reduceIte]

lemma gammaLastReal_even_eq {p : ℝ} {n k : ℕ} (hk : 1 ≤ k) (heven : Even k)
    (hn : minPrefixLen p k ≤ n) :
    gammaLastReal p n k = gammaLastReal p (minPrefixLen p k - 1) (k - 1) ++ [true] ++
      List.replicate (n - minPrefixLen p k) false := by
  have hk2 : 2 ≤ k := by rcases heven with ⟨m, rfl⟩; omega
  rcases Nat.exists_eq_add_of_le' hk2 with ⟨m, rfl⟩
  have hnot_odd : ¬ Odd (m + 2) := Nat.not_odd_iff_even.mpr heven
  by_cases heq : n = minPrefixLen p (m + 2) <;> simp [gammaLastReal, heq, hnot_odd]

lemma gammaLastReal_even_of_lt {p : ℝ} {n k : ℕ} (hk : 1 ≤ k) (heven : Even k)
    (hn : minPrefixLen p k < n) :
    gammaLastReal p n k = gammaLastReal p (n - 1) k ++ [false] := by
  rw [gammaLastReal_even_eq hk heven (Nat.le_of_lt hn), gammaLastReal_even_eq hk heven (by omega)]
  rw [show n - minPrefixLen p k = (n - 1 - minPrefixLen p k) + 1 by omega, List.replicate_succ']
  simp [List.append_assoc]
lemma greedyRealC_zero_weight (n : ℕ) (p : ℝ) :
    greedyRealC n p 0 (List.replicate n false) = [List.replicate n false] := by
  have hmem : List.replicate n false ∈ realPrefixConstrainedWords n p 0 := by simp
  simp only [greedyRealC, greedyList_def, hmem, ↓reduceIte]
  refine greedyAux_of_greedyNext_eq_none _ (greedyNext_eq_none_of_forall_mem (fun u hu => ?_) _)
  rw [realPrefixConstrainedWords_zero_weight, mem_singleton] at hu; simp [hu]
lemma greedyRealC_eq_map_of_eq {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hn : n = minPrefixLen p k) {u : List Bool}
    (hu : u ∈ realPrefixConstrainedWords (n - 1) p (k - 1)) :
    greedyRealC n p k (u ++ [true]) = (greedyRealC (n - 1) p (k - 1) u).map (· ++ [true]) := by
  refine greedyList_append_eq_map_of_forall_suffix (m₁ := n - 1)
    (fun v hv => (mem_realPrefixConstrainedWords.mp hv).1)
    (fun v hv => mem_realPrefixConstrainedWords_append_true_iff hp hk (by omega) hv) ?_ hu
  intro w hw
  rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk hw with
    ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
  · exact False.elim (notMem_realPrefixConstrainedWords_append_false_of_eq hp hk hn v hw)
  · exact ⟨v, rfl⟩

lemma greedyRealC_append_true_of_getLast_eq_gammaC {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 2 ≤ k)
    (hn : minPrefixLen p k ≤ n) {u : List Bool}
    (hu : u ∈ realPrefixConstrainedWords (n - 1) p (k - 1))
    (hlast : (greedyRealC (n - 1) p (k - 1) u).getLast (greedyList_ne_nil hu) =
      gammaC (n - 1) (k - 1)) :
    greedyRealC n p k (u ++ [true]) = (greedyRealC (n - 1) p (k - 1) u).map (· ++ [true]) := by
  have hk1 : 1 ≤ k := by omega
  have hle_n : k ≤ n := le_trans (le_minPrefixLen k) hn
  unfold greedyRealC at hlast ⊢
  refine greedyList_append_eq_map (m₁ := n - 1)
    (fun v hv => (mem_realPrefixConstrainedWords.mp hv).1)
    (fun v hv => mem_realPrefixConstrainedWords_append_true_iff hp hk1 hn hv) hu ?_
  have hnone := greedyNext_getLast_greedyList_eq_none hu
  rw [hlast] at hnone ⊢
  have hgamma_split : gammaC (n - 1) (k - 1) = gammaC (n - 2) (k - 2) ++ [true] :=
    gammaC_eq_append_true (by omega) (by omega)
  rw [hgamma_split] at hnone ⊢
  exact greedyNext_append_true_true_eq_none (m₁ := n - 1)
    (fun v hv => mem_realPrefixConstrainedWords_append_true_iff hp hk1 hn hv)
    (by rw [← hgamma_split, length_gammaC (by omega)]) hnone

lemma greedyRealC_append_false_of_last_split {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hn : minPrefixLen p k < n) {u x : List Bool} {r : ℕ}
    (hu : u ∈ realPrefixConstrainedWords (n - 1) p k)
    (hlast₁ : (greedyRealC (n - 1) p k u).getLast (greedyList_ne_nil hu) =
      x ++ [true] ++ List.replicate r false)
    (hδ : x ++ [false] ++ List.replicate r false ∈ realPrefixConstrainedWords (n - 1) p (k - 1))
    (hlast₂ : (greedyRealC (n - 1) p (k - 1) (x ++ [false] ++ List.replicate r false)).getLast
      (greedyList_ne_nil hδ) = gammaC (n - 1) (k - 1))
    (hstop : 2 ≤ k ∨ k = 1 ∧ u ∈ genRealC (n - 1) p k) :
    greedyRealC n p k (u ++ [false]) =
      (greedyRealC (n - 1) p k u).map (· ++ [false]) ++
        (greedyRealC (n - 1) p (k - 1) (x ++ [false] ++ List.replicate r false)).map
          (· ++ [true]) := by
  have hlt_n : k < n := lt_of_le_of_lt (le_minPrefixLen k) hn
  have hn_pos : 1 ≤ n := by omega
  unfold greedyRealC at hlast₁ hlast₂ ⊢
  refine greedyList_append_eq_map_append_map (m₁ := n - 1) (m₂ := n - 1)
    (fun v hv => (mem_realPrefixConstrainedWords.mp hv).1)
    (fun v hv => mem_realPrefixConstrainedWords_append_false_iff hp hn_pos hv)
    (fun v hv => (mem_realPrefixConstrainedWords.mp hv).1)
    (fun v hv => mem_realPrefixConstrainedWords_append_true_iff hp hk (Nat.le_of_lt hn) hv)
    (fun v _ ⟨t, ht⟩ => by have h := List.append_inj_right' ht rfl; simp at h) hu hδ ?_ ?_
  · have hnone₁ := greedyNext_getLast_greedyList_eq_none hu
    have hw₁_mem := mem_S_of_mem_greedyList (List.getLast_mem (greedyList_ne_nil hu))
    have hw₁_len : (x ++ [true] ++ List.replicate r false).length = n - 1 := by
      rw [← hlast₁]; exact (mem_realPrefixConstrainedWords.mp hw₁_mem).1
    rw [hlast₁] at hnone₁ ⊢
    exact greedyNext_append_false_of_none (m₁ := n - 1)
      (fun v hv => mem_realPrefixConstrainedWords_append_false_iff hp hn_pos hv) hw₁_len hnone₁
      ((mem_realPrefixConstrainedWords_append_true_iff hp hk (Nat.le_of_lt hn)
        (mem_realPrefixConstrainedWords.mp hδ).1).mpr hδ)
  · rcases hstop with hk2 | ⟨rfl, hu_gen⟩
    · have hnone₂ := greedyNext_getLast_greedyList_eq_none hδ
      rw [hlast₂] at hnone₂ ⊢
      have hgamma_split : gammaC (n - 1) (k - 1) = gammaC (n - 2) (k - 2) ++ [true] :=
        gammaC_eq_append_true (by omega) (by omega)
      rw [hgamma_split] at hnone₂ ⊢
      have hnone_suffix := greedyNext_append_true_true_eq_none (m₁ := n - 1)
        (fun v hv => mem_realPrefixConstrainedWords_append_true_iff hp hk (Nat.le_of_lt hn) hv)
        (by rw [← hgamma_split, length_gammaC (by omega)]) hnone₂
      exact greedyNext_eq_none_mono hnone_suffix (fun v hv => List.mem_append_right _ hv)
    · apply greedyNext_eq_none_of_forall_mem; intro w hw
      rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk hw with
        ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact List.mem_append_left _
          (List.mem_map.mpr ⟨v, (mem_genRealC_iff.mp hu_gen).2 v hv, rfl⟩)
      · have hδ_mem' := hδ
        simp only [Nat.sub_self, realPrefixConstrainedWords_zero_weight, mem_singleton] at hδ hv
        rw [hv, ← hδ]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_greedyList_self hδ_mem', rfl⟩)

lemma greedyRealC_gammaC_of_bridge {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hn : minPrefixLen p k < n) {z : List Bool} {a d : ℕ} (hz : z = [] ∨ [true] <:+ z)
    (ha_spec : a = 0 ∨ z.length = minPrefixLen p (k - 1) ∧ weight z = k - 1 ∧ a = stepZeros p k)
    (hγ₁ : ∀ v ∈ realPrefixConstrainedWords (n - 1) p (k - 1),
      v ∈ greedyRealC (n - 1) p (k - 1) (gammaC (n - 1) (k - 1)))
    (hlast₁ : (greedyRealC (n - 1) p (k - 1) (gammaC (n - 1) (k - 1))).getLast
      (greedyList_ne_nil (by
        have : minPrefixLen p (k - 1) ≤ n - 1 := by
          have := minPrefixLen_eq_add_stepZeros hp hk; omega
        exact gammaC_mem_realPrefixConstrainedWords hp this)) =
      (z ++ List.replicate a false) ++ [false] ++ List.replicate d false)
    (hη : (z ++ List.replicate a false) ++ [true] ++ List.replicate d false ∈
      genRealC (n - 1) p k) :
    greedyRealC n p k (gammaC n k) =
      (greedyRealC (n - 1) p (k - 1) (gammaC (n - 1) (k - 1))).map (· ++ [true]) ++
        (greedyRealC (n - 1) p k
          ((z ++ List.replicate a false) ++ [true] ++ List.replicate d false)).map
          (· ++ [false]) := by
  have hle_n : k ≤ n := le_trans (le_minPrefixLen k) (Nat.le_of_lt hn)
  have hn_pos : 1 ≤ n := by omega
  have hmin₁ : minPrefixLen p (k - 1) ≤ n - 1 := by
    have := minPrefixLen_eq_add_stepZeros hp hk; omega
  have hγ_mem := gammaC_mem_realPrefixConstrainedWords hp hmin₁
  rcases mem_genRealC_iff.mp hη with ⟨hη_mem, hη_all⟩
  rw [gammaC_eq_append_true hk hle_n]
  unfold greedyRealC at hlast₁ hγ₁ hη_all ⊢
  refine greedyList_append_eq_map_append_map (m₁ := n - 1) (m₂ := n - 1)
    (fun v hv => (mem_realPrefixConstrainedWords.mp hv).1)
    (fun v hv => mem_realPrefixConstrainedWords_append_true_iff hp hk (Nat.le_of_lt hn) hv)
    (fun v hv => (mem_realPrefixConstrainedWords.mp hv).1)
    (fun v hv => mem_realPrefixConstrainedWords_append_false_iff hp hn_pos hv)
    (fun v _ ⟨t, ht⟩ => by have h := List.append_inj_right' ht rfl; simp at h)
    hγ_mem hη_mem ?_ (greedyNext_eq_none_of_forall_mem (fun w hw => ?_) _)
  · rw [hlast₁]; refine greedyNext_append_true_bridge hz ?_ ?_ ?_ ?_
    · intro v hv hnf
      rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk hv with
        ⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩
      · exact False.elim (hnf ⟨u, rfl⟩)
      · exact List.mem_map.mpr ⟨u, hγ₁ u hu, rfl⟩
    · exact (mem_realPrefixConstrainedWords_append_false_iff hp hn_pos
        (mem_realPrefixConstrainedWords.mp hη_mem).1).mpr hη_mem
    · rintro hmem; rcases List.mem_map.mp hmem with ⟨u, _, heq⟩
      have h := List.append_inj_right' heq rfl; simp at h
    · intro a₁ a₂ ha hmem
      rcases ha_spec with rfl | ⟨hz_len, hz_wt, ha_eq⟩
      · omega
      · rcases mem_realPrefixConstrainedWords.mp hmem with ⟨_, _, hpc⟩
        have hpref : z ++ List.replicate a₁ false ++ [true] <+:
            (z ++ List.replicate a₁ false ++ [true] ++
              List.replicate (a₂ + 1 + d) false ++ [false]) := by
          rw [List.append_assoc (z ++ List.replicate a₁ false ++ [true])]
          exact List.prefix_append _ _
        have hle := (isRealPrefixConstrained_iff_forall_minPrefixLen hp _).mp hpc _ hpref
        simp only [weight_append, weight_replicate_false, weight_cons_true, weight_nil,
          Nat.zero_add, Nat.add_zero, hz_wt, List.length_append, List.length_replicate,
          List.length_singleton, hz_len] at hle
        have hk_sub : k - 1 + 1 = k := by omega
        have hstep := minPrefixLen_eq_add_stepZeros hp hk
        rw [hk_sub] at hle; omega
  · rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk hw with
      ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, hη_all v hv, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hγ₁ v hv, rfl⟩)

/-! ## Structural Induction Invariant and Base Inductive Steps -/

/-- Combined structural invariant of $\mathcal{D}_p(\alpha)$ and $\textit{Gen}_p(n,k)$ for
$p \in \mathbb{R}_+$, $1 \le k$, and $\lceil p k \rceil + k \le n$. -/
def RealGreedyProp (p : ℝ) (n k : ℕ) : Prop :=
  (∀ α ∈ realPrefixConstrainedWords n p k, IsSuffixPartitioned (greedyRealC n p k α)) ∧
  (∀ α (hα : α ∈ realPrefixConstrainedWords n p k), α ≠ gammaC n k →
    (greedyRealC n p k α).getLast (greedyList_ne_nil hα) = gammaC n k) ∧
  (∀ (hγ : gammaC n k ∈ realPrefixConstrainedWords n p k),
    (greedyRealC n p k (gammaC n k)).getLast (greedyList_ne_nil hγ) = gammaLastReal p n k) ∧
  gammaC n k ∈ genRealC n p k ∧
  gammaLastReal p n k ∈ genRealC n p k ∧
  (k = 1 → ∀ u ∈ realPrefixConstrainedWords n p 1, u ∈ genRealC n p 1) ∧
  (n = minPrefixLen p k → 2 ≤ k →
    ∀ u ∈ realPrefixConstrainedWords (n - 1) p (k - 1),
      u ++ [true] ∈ genRealC n p k ↔ u ∈ genRealC (n - 1) p (k - 1)) ∧
  (minPrefixLen p k < n →
    (∀ u ∈ realPrefixConstrainedWords (n - 1) p k,
      u ++ [false] ∈ genRealC n p k ↔ u ∈ genRealC (n - 1) p k) ∧
    (∀ u ∈ realPrefixConstrainedWords (n - 1) p (k - 1),
      u ≠ gammaC (n - 1) (k - 1) → u ++ [true] ∉ genRealC n p k))

lemma append_replicate_false_mem_genRealC {p : ℝ} {k m₀ : ℕ}
    (hm₀ : minPrefixLen p k ≤ m₀) {x : List Bool} (hx : x ∈ genRealC m₀ p k) :
    ∀ s : ℕ, (∀ m, m₀ < m → m ≤ m₀ + s → RealGreedyProp p m k) →
      x ++ List.replicate s false ∈ genRealC (m₀ + s) p k
  | 0, _ => by simpa using hx
  | s + 1, hIH => by
    have ih := append_replicate_false_mem_genRealC hm₀ hx s (fun m hm1 _ => hIH m hm1 (by omega))
    have hmem := (mem_genRealC_iff.mp ih).1
    have hprop := (hIH (m₀ + s + 1) (by omega) le_rfl).2.2.2.2.2.2.2 (by omega)
    rw [List.replicate_succ', ← List.append_assoc]
    exact (hprop.1 (x ++ List.replicate s false) hmem).mpr ih

lemma realGreedyProp_of_eq {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k) (hn : n = minPrefixLen p k)
    (ih : 2 ≤ k → RealGreedyProp p (n - 1) (k - 1)) : RealGreedyProp p n k := by
  have hle_n : k ≤ n := hn ▸ le_minPrefixLen k
  have hγ_mem : gammaC n k ∈ realPrefixConstrainedWords n p k :=
    gammaC_mem_realPrefixConstrainedWords hp (by omega)
  have h_all_true : ∀ w ∈ realPrefixConstrainedWords n p k,
      ∃ u ∈ realPrefixConstrainedWords (n - 1) p (k - 1), w = u ++ [true] := by
    intro w hw
    rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp hk hw with
      ⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩
    · exact False.elim (notMem_realPrefixConstrainedWords_append_false_of_eq hp hk hn u hw)
    · exact ⟨u, hu, rfl⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h_eq_gamma : ∀ w ∈ realPrefixConstrainedWords n p 1, w = gammaC n 1 := by
      intro w hw; rcases h_all_true w hw with ⟨u, hu, rfl⟩
      rw [Nat.sub_self, realPrefixConstrainedWords_zero_weight, mem_singleton] at hu
      rw [hu, gammaC_eq_append_true le_rfl hle_n]; simp [gammaC]
    have hD_gamma : greedyRealC n p 1 (gammaC n 1) = [gammaC n 1] := by
      rw [gammaC_eq_append_true le_rfl hle_n,
        greedyRealC_eq_map_of_eq hp le_rfl hn (by simp [gammaC])]
      simp [gammaC, greedyRealC_zero_weight]
    have hγ_gen : gammaC n 1 ∈ genRealC n p 1 := by
      rw [mem_genRealC_iff]; refine ⟨hγ_mem, fun w hw => ?_⟩; rw [h_eq_gamma w hw, hD_gamma]; simp
    refine ⟨fun α hα => ?_, fun α hα hne => False.elim (hne (h_eq_gamma α hα)),
      fun _ => by simp [hD_gamma, gammaLastReal_one_of_eq hn], hγ_gen,
      by simpa [gammaLastReal_one_of_eq hn] using hγ_gen,
      fun _ u hu => (h_eq_gamma u hu) ▸ hγ_gen, fun _ h2 => by omega, fun hlt => by omega⟩
    rw [h_eq_gamma α hα, hD_gamma]; exact isSuffixPartitioned_singleton _
  · rcases ih hk2 with ⟨ih_sp, ih_last, ih_glast, ih_γ, ih_gl, _, _, _⟩
    have h_gen_iff : ∀ u ∈ realPrefixConstrainedWords (n - 1) p (k - 1),
        u ++ [true] ∈ genRealC n p k ↔ u ∈ genRealC (n - 1) p (k - 1) := by
      intro u hu
      have hu_len : u.length = n - 1 := (mem_realPrefixConstrainedWords.mp hu).1
      have hu_mem := (mem_realPrefixConstrainedWords_append_true_iff hp hk (by omega) hu_len).mpr hu
      rw [mem_genRealC_iff, mem_genRealC_iff, greedyRealC_eq_map_of_eq hp hk hn hu]
      refine ⟨fun ⟨_, hall⟩ => ⟨hu, fun v hv => ?_⟩, fun ⟨_, hall⟩ => ⟨hu_mem, fun w hw => ?_⟩⟩
      · have hv_len : v.length = n - 1 := (mem_realPrefixConstrainedWords.mp hv).1
        have hv_mem :=
          (mem_realPrefixConstrainedWords_append_true_iff hp hk (by omega) hv_len).mpr hv
        rcases List.mem_map.mp (hall _ hv_mem) with ⟨z, hz, heq⟩
        exact (List.append_inj_left' heq rfl) ▸ hz
      · rcases h_all_true w hw with ⟨v, hv, rfl⟩; exact List.mem_map.mpr ⟨v, hall v hv, rfl⟩
    have hmin₁ : minPrefixLen p (k - 1) ≤ n - 1 := by
      have := minPrefixLen_eq_add_stepZeros hp hk; omega
    have hγ₁_mem := gammaC_mem_realPrefixConstrainedWords hp hmin₁
    refine ⟨fun α hα => ?_, fun α hα hne => ?_, fun _ => ?_, ?_, ?_,
      fun hk1 => by omega, fun _ _ => h_gen_iff, fun hlt => by omega⟩
    · rcases h_all_true α hα with ⟨u, hu, rfl⟩
      rw [greedyRealC_eq_map_of_eq hp hk hn hu]; exact (ih_sp u hu).map_append_suffix [true]
    · rcases h_all_true α hα with ⟨u, hu, rfl⟩
      have hu_ne : u ≠ gammaC (n - 1) (k - 1) := by
        rintro rfl; exact hne (gammaC_eq_append_true hk hle_n).symm
      simp only [greedyRealC_eq_map_of_eq hp hk hn hu, List.getLast_map, ih_last u hu hu_ne,
        ← gammaC_eq_append_true hk hle_n]
    · simp only [gammaC_eq_append_true hk hle_n, greedyRealC_eq_map_of_eq hp hk hn hγ₁_mem,
        List.getLast_map, ih_glast hγ₁_mem, gammaLastReal_eq_append_true hk2 hn]
    · rw [gammaC_eq_append_true hk hle_n, h_gen_iff _ hγ₁_mem]; exact ih_γ
    · rw [gammaLastReal_eq_append_true hk2 hn,
        h_gen_iff _ (mem_genRealC_iff.mp ih_gl).1]; exact ih_gl

lemma realGreedyProp_one_of_lt {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hn : minPrefixLen p 1 < n)
    (ih : RealGreedyProp p (n - 1) 1) : RealGreedyProp p n 1 := by
  rcases ih with ⟨ih_sp, ih_last, ih_glast, ih_γ, _, ih_all₁, _, _⟩
  have hmin₁ : minPrefixLen p 1 ≤ n - 1 := by omega
  have hle_n : 1 ≤ n := by have := le_minPrefixLen (p := p) 1; omega
  have hn2 : 2 ≤ n := by have := le_minPrefixLen (p := p) 1; omega
  have hγ_mem := gammaC_mem_realPrefixConstrainedWords hp (Nat.le_of_lt hn)
  have hγ₁_mem := gammaC_mem_realPrefixConstrainedWords hp hmin₁
  have hG0 := greedyRealC_zero_weight (n - 1) p
  have h_cases : ∀ w ∈ realPrefixConstrainedWords n p 1,
      (∃ u ∈ realPrefixConstrainedWords (n - 1) p 1, w = u ++ [false]) ∨ w = gammaC n 1 := by
    intro w hw
    rcases eq_append_false_or_true_of_mem_realPrefixConstrainedWords hp le_rfl hw with
      h | ⟨u, hu, rfl⟩
    · exact Or.inl h
    · rw [realPrefixConstrainedWords_zero_weight, mem_singleton] at hu
      exact Or.inr (by simp [hu, gammaC])
  have h_false : ∀ u ∈ realPrefixConstrainedWords (n - 1) p 1,
      greedyRealC n p 1 (u ++ [false]) =
        (greedyRealC (n - 1) p 1 u).map (· ++ [false]) ++ [gammaC n 1] := by
    intro u hu
    have hw₁_split : ∃ x r,
        (greedyRealC (n - 1) p 1 u).getLast (greedyList_ne_nil hu) =
          x ++ [true] ++ List.replicate r false ∧
        x ++ [false] ++ List.replicate r false = List.replicate (n - 1) false := by
      by_cases hcase : u = gammaC (n - 1) 1 ∧ minPrefixLen p 1 < n - 1
      · rcases hcase with ⟨rfl, hlt⟩
        rw [ih_glast hγ₁_mem, gammaLastReal_odd_of_lt (by decide) hlt]
        have h3 : 3 ≤ n := by have := le_minPrefixLen (p := p) 1; omega
        refine ⟨List.replicate (n - 1 - 1 - 1) false, 1, by simp [gammaC], ?_⟩
        rw [← List.replicate_succ', ← List.replicate_add]
        exact congrArg (List.replicate · false) (by omega)
      · have h_eq_γ : (greedyRealC (n - 1) p 1 u).getLast (greedyList_ne_nil hu) =
            gammaC (n - 1) 1 := by
          by_cases hne : u = gammaC (n - 1) 1
          · have heq1 : n - 1 = minPrefixLen p 1 := by
              by_contra hne1; exact hcase ⟨hne, by omega⟩
            subst hne; rw [ih_glast hγ₁_mem]; exact gammaLastReal_one_of_eq heq1
          · exact ih_last u hu hne
        rw [h_eq_γ]
        refine ⟨List.replicate (n - 1 - 1) false, 0, by simp [gammaC], ?_⟩
        simpa [← List.replicate_succ'] using
          congrArg (List.replicate · false) (by omega : (n - 1 - 1) + 1 = n - 1)
    rcases hw₁_split with ⟨x, r, hlast₁, hδ_eq⟩
    have hδ_mem : x ++ [false] ++ List.replicate r false ∈
        realPrefixConstrainedWords (n - 1) p 0 := by simp [hδ_eq]
    have hlast₂ : (greedyRealC (n - 1) p 0 (x ++ [false] ++ List.replicate r false)).getLast
        (greedyList_ne_nil hδ_mem) = gammaC (n - 1) 0 := by simp [hδ_eq, hG0, gammaC]
    rw [greedyRealC_append_false_of_last_split hp le_rfl hn hu hlast₁ hδ_mem hlast₂
      (Or.inr ⟨rfl, ih_all₁ rfl u hu⟩), hδ_eq, hG0]; simp [gammaC]
  set η := betaC (n - 1) 1 ⌈p⌉₊
  have hη_mem : η ∈ realPrefixConstrainedWords (n - 1) p 1 := by
    apply betaC_mem_realPrefixConstrainedWords hp (by simp)
    unfold minPrefixLen at hmin₁; simp at hmin₁; omega
  have hη_gen : η ∈ genRealC (n - 1) p 1 := ih_all₁ rfl η hη_mem
  have hD_gamma : greedyRealC n p 1 (gammaC n 1) =
      [gammaC n 1] ++ (greedyRealC (n - 1) p 1 η).map (· ++ [false]) := by
    have h0_all : ∀ v ∈ realPrefixConstrainedWords (n - 1) p 0,
        v ∈ greedyRealC (n - 1) p 0 (gammaC (n - 1) 0) := by
      intro v hv; rw [realPrefixConstrainedWords_zero_weight, mem_singleton] at hv
      subst hv; simp [gammaC, greedyRealC_zero_weight]
    set a := ⌈p⌉₊; set d := n - 2 - a
    have hη_eq : ([] ++ List.replicate a false) ++ [true] ++ List.replicate d false = η := by
      unfold η betaC
      have hd_eq : n - 1 - ⌈p⌉₊ - 1 = d := by
        unfold minPrefixLen at hn; simp [a, d] at hn ⊢; omega
      rw [hd_eq]; simp [a]
    have hlast₁ : (greedyRealC (n - 1) p 0 (gammaC (n - 1) 0)).getLast
        (greedyList_ne_nil (by simp [gammaC])) =
        ([] ++ List.replicate a false) ++ [false] ++ List.replicate d false := by
      simp only [gammaC, Nat.sub_zero, List.replicate_zero, List.append_nil, hG0,
        List.getLast_singleton, List.nil_append, ← List.replicate_succ', ← List.replicate_add]
      unfold minPrefixLen at hn; simp at hn
      exact congrArg (List.replicate · false) (by omega)
    have hres := greedyRealC_gammaC_of_bridge hp le_rfl hn (Or.inl rfl)
      (Or.inr ⟨by simp, rfl, by simp [a, stepZeros]⟩) h0_all hlast₁ (hη_eq.symm ▸ hη_gen)
    have hG0' : greedyRealC (n - 1) p 0 (gammaC (n - 1) 0) = [List.replicate (n - 1) false] := by
      simpa [gammaC] using hG0
    have hγ_rep : List.replicate (n - 1) false ++ [true] = gammaC n 1 := by simp [gammaC]
    rw [hres, hG0', List.map_singleton, hγ_rep, hη_eq]
  have hη_last : (greedyRealC (n - 1) p 1 η).getLast (greedyList_ne_nil hη_mem) =
      gammaC (n - 1) 1 := by
    by_cases hne : η = gammaC (n - 1) 1
    · have heq1 : n - 1 = minPrefixLen p 1 := by
        by_contra hne1
        have hlt1 : ⌈p⌉₊ + 1 < n - 1 := by
          unfold minPrefixLen at hmin₁ hne1; simp at hmin₁ hne1; omega
        have hlast := congrArg List.getLast? hne; dsimp only [η] at hlast
        rw [betaC_eq_append_false hlt1, gammaC_eq_append_true le_rfl (by omega)] at hlast
        simp at hlast
      unfold greedyRealC at ih_glast ⊢; apply Option.some.inj
      rw [← List.getLast?_eq_some_getLast, hne,
        List.getLast?_eq_some_getLast (greedyList_ne_nil hγ₁_mem),
        ih_glast hγ₁_mem, gammaLastReal_one_of_eq heq1]
    · exact ih_last η hη_mem hne
  have h_all_gen : ∀ w ∈ realPrefixConstrainedWords n p 1, w ∈ genRealC n p 1 := by
    intro w hw; rw [mem_genRealC_iff]; refine ⟨hw, fun v hv => ?_⟩
    rcases h_cases w hw with ⟨u, hu, rfl⟩ | rfl
    · rw [h_false u hu]; rcases h_cases v hv with ⟨z, hz, rfl⟩ | rfl
      · exact List.mem_append_left _
          (List.mem_map.mpr ⟨z, (mem_genRealC_iff.mp (ih_all₁ rfl u hu)).2 z hz, rfl⟩)
      · simp
    · rw [hD_gamma]; rcases h_cases v hv with ⟨z, hz, rfl⟩ | rfl
      · exact List.mem_append_right _
          (List.mem_map.mpr ⟨z, (mem_genRealC_iff.mp hη_gen).2 z hz, rfl⟩)
      · simp
  refine ⟨fun α hα => ?_, fun α hα hne => ?_, fun _ => ?_, h_all_gen _ hγ_mem, ?_,
    fun _ => h_all_gen, fun heq => by omega, fun _ => ⟨fun u hu => ?_, fun u hu hne => ?_⟩⟩
  · have hγ_map : [gammaC n 1] = ([List.replicate (n - 1) false]).map (· ++ [true]) := by
      simp [gammaC]
    rcases h_cases α hα with ⟨u, hu, rfl⟩ | rfl
    · rw [h_false u hu, hγ_map]
      exact (ih_sp u hu).map_append_of_ne (isSuffixPartitioned_singleton _) Bool.false_ne_true
    · rw [hD_gamma, hγ_map]
      exact (isSuffixPartitioned_singleton _).map_append_of_ne (ih_sp η hη_mem)
        Bool.false_ne_true.symm
  · rcases h_cases α hα with ⟨u, hu, rfl⟩ | rfl
    · simp [h_false u hu]
    · exact False.elim (hne rfl)
  · have hne_map : (greedyRealC (n - 1) p 1 η).map (· ++ [false]) ≠ [] := by
      simp [greedyRealC, greedyList_ne_nil hη_mem]
    simp only [hD_gamma, List.getLast_append_of_ne_nil _ hne_map, List.getLast_map,
      hη_last, gammaLastReal_odd_of_lt (by decide) hn]
  · rw [gammaLastReal_odd_of_lt (by decide) hn]
    exact h_all_gen _ ((mem_realPrefixConstrainedWords_append_false_iff hp hle_n
      (mem_realPrefixConstrainedWords.mp hγ₁_mem).1).mpr hγ₁_mem)
  · have hu_mem := (mem_realPrefixConstrainedWords_append_false_iff hp hle_n
      (mem_realPrefixConstrainedWords.mp hu).1).mpr hu
    exact ⟨fun _ => ih_all₁ rfl u hu, fun _ => h_all_gen _ hu_mem⟩
  · rw [Nat.sub_self, realPrefixConstrainedWords_zero_weight, mem_singleton] at hu
    exact False.elim (hne (by simp [hu, gammaC]))

end Papers.arxiv_2406_16405
