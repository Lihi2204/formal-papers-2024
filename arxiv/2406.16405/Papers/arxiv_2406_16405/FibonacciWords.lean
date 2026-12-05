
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

/-!
# Section 3.1: Greedy Gray Codes for Fibonacci Words `F_n(2, k)`

This module formalizes Section 3.1 of Hassler, Vajnovszki, and Wong (*Greedy Gray Codes for some
Restricted Classes of Binary Words*, `arXiv:2406.16405`, EPTCS 403, 2024, pp. 113–115):
Fact 3.1, candidate generators `alphaFib` and `gammaFib`, greedy lists `greedyFib`, generator set
`genF`, Theorem 3.2, Lemma 3.3, Lemma 3.4, and Proposition 3.5.
-/

@[expose] public section

namespace Papers.arxiv_2406_16405

open Finset

/-- The alternating binary word $(01)^m$ of length $2m$ and weight $m$. -/
def altZeroOne (m : ℕ) : List Bool := (List.replicate m [false, true]).flatten
@[simp] lemma altZeroOne_zero : altZeroOne 0 = [] := rfl
lemma altZeroOne_succ (m : ℕ) : altZeroOne (m + 1) = false :: true :: altZeroOne m := rfl
lemma altZeroOne_succ' (m : ℕ) : altZeroOne (m + 1) = altZeroOne m ++ [false, true] := by
  simp [altZeroOne, List.replicate_succ']
@[simp] lemma length_altZeroOne (m : ℕ) : (altZeroOne m).length = 2 * m := by
  induction m with | zero => rfl | succ m ih => simp [altZeroOne_succ, ih]; omega
@[simp] lemma weight_altZeroOne (m : ℕ) : weight (altZeroOne m) = m := by
  induction m with | zero => rfl | succ m ih => simp [altZeroOne_succ, ih]
lemma isSolus_true_cons_altZeroOne (m : ℕ) : (true :: altZeroOne m).IsSolus := by induction m with
  | zero => exact List.isSolus_singleton true
  | succ m ih => rw [altZeroOne_succ, List.isSolus_cons_true_cons_false]; exact ih
lemma isSolus_altZeroOne (m : ℕ) : (altZeroOne m).IsSolus := by cases m with
  | zero => exact List.isSolus_nil
  | succ m => rw [altZeroOne_succ, List.isSolus_cons_false]; exact isSolus_true_cons_altZeroOne m
private lemma two_mul_weight_le : ∀ {w : List Bool}, w.IsSolus → 2 * weight w ≤ w.length + 1
  | [], _ | [true], _ => by simp
  | false :: w, h => by
    have := two_mul_weight_le ((List.isSolus_cons_false w).mp h); simp; omega
  | true :: false :: w, h => by
    have := two_mul_weight_le ((List.isSolus_cons_true_cons_false w).mp h); simp; omega
  | true :: true :: w, h => absurd h (List.not_isSolus_cons_true_cons_true w)
private lemma eq_true_cons_altZeroOne : ∀ {k : ℕ} {w : List Bool}, 1 ≤ k → w.IsSolus → w.length = 2
    * k - 1 → weight w = k → w = true :: altZeroOne (k - 1)
  | _, [], _, _, hlen, _ => by simp at hlen; omega
  | k, [true], _, _, hlen, _ => by have hk : k = 1 := (by simp at hlen; omega); subst hk; rfl
  | k, false :: w, _, hsol, hlen, hwt => by
    have := two_mul_weight_le ((List.isSolus_cons_false w).mp hsol)
    simp only [List.length_cons] at hlen; simp only [weight_cons_false] at hwt; omega
  | k, true :: false :: w, _, hsol, hlen, hwt => by
    have hsol' := (List.isSolus_cons_true_cons_false w).mp hsol
    simp only [List.length_cons] at hlen; simp only [weight_cons_true, weight_cons_false] at hwt
    have hw := eq_true_cons_altZeroOne (k := k - 1) (by omega) hsol' (by omega) (by omega)
    rw [hw, show k - 1 = (k - 2) + 1 by omega, altZeroOne_succ]; rfl
  | _, true :: true :: w, _, hsol, _, _ => absurd hsol (List.not_isSolus_cons_true_cons_true w)

/-- For $n < 2k - 1$ (written $n + 1 < 2k$ in $\mathbb{N}$), $F_n(2,k)$ is empty. -/
theorem fibWeightWords_two_eq_empty_of_lt {n k : ℕ} (h : n + 1 < 2 * k) :
    fibWeightWords n 2 k = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro w hw; rcases mem_fibWeightWords_two_iff_isSolus.mp hw with
    ⟨hlen, hsol, hwt⟩; have := two_mul_weight_le hsol; omega

/-- **Fact 3.1 (first part)**: If $k = 0$, then $F_n(2,0) = \{0^n\}$. -/
theorem fibWeightWords_two_zero (n : ℕ) : fibWeightWords n 2 0 = {List.replicate n false} := by
  ext w; rw [mem_fibWeightWords_two_iff_isSolus, mem_singleton]
  refine ⟨fun ⟨hlen, _, hwt⟩ => ?_, fun h => h ▸
    ⟨List.length_replicate, List.isSolus_replicate_false n, weight_replicate_false n⟩⟩
  have hmem : w ∈ weightWords n 0 := mem_weightWords.mpr ⟨hlen, hwt⟩
  rwa [weightWords_zero_right n, mem_singleton] at hmem

/-- **Fact 3.1 (second part)**: If $n = 2k - 1$ ($k \ge 1$), then
$F_{2k-1}(2,k) = \{1(01)^{k-1}\}$. -/
theorem fibWeightWords_two_odd_singleton {k : ℕ} (hk : 1 ≤ k) :
    fibWeightWords (2 * k - 1) 2 k = {true :: altZeroOne (k - 1)} := by
  ext w; rw [mem_fibWeightWords_two_iff_isSolus, mem_singleton]
  refine ⟨fun ⟨hlen, hsol, hwt⟩ => eq_true_cons_altZeroOne hk hsol hlen hwt, ?_⟩
  rintro rfl; exact ⟨by simp; omega, isSolus_true_cons_altZeroOne (k - 1), by simp; omega⟩

/-- The list $\mathcal{F}(\alpha)$ obtained by applying the greedy Gray code algorithm for
$F_n(2,k)$ to $\alpha$. -/
def greedyFib (n k : ℕ) (α : List Bool) : List (List Bool) := greedyList (fibWeightWords n 2 k) α

/-- The word $\alpha_{n,k}^i = 0^i 1 (01)^{k-1} 0^{n-2k+1-i}$. -/
def alphaFib (n k i : ℕ) : List Bool := List.replicate i false ++ [true] ++ altZeroOne (k - 1) ++
    List.replicate (n + 1 - 2 * k - i) false

/-- The word $\gamma_{n,k} = 0^{n-2k}(01)^k$. -/
def gammaFib (n k : ℕ) : List Bool := List.replicate (n - 2 * k) false ++ altZeroOne k

/-- For $k \ge 1$ and $n \ge 2k$, $\alpha_{n,k}^{n-2k+1} = \gamma_{n,k}$. -/
lemma alphaFib_last_eq_gammaFib {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    alphaFib n k (n + 1 - 2 * k) = gammaFib n k := by
  unfold alphaFib gammaFib; rw [Nat.sub_self, List.replicate_zero, List.append_nil,
    show n + 1 - 2 * k = (n - 2 * k) + 1 by omega, List.replicate_succ', List.append_assoc,
    List.append_assoc]; congr 1; rw [← show (k - 1) + 1 = k by omega, altZeroOne_succ]; rfl
lemma alphaFib_append_false {n k i : ℕ} (hn : 1 ≤ n) (hi : i + 2 * k ≤ n) :
    alphaFib (n - 1) k i ++ [false] = alphaFib n k i := by
  unfold alphaFib; rw [show n - 1 + 1 - 2 * k - i = n - 2 * k - i by omega,
    show n + 1 - 2 * k - i = (n - 2 * k - i) + 1 by omega, List.replicate_succ', List.append_assoc]
lemma gammaFib_append_false_true {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    gammaFib (n - 2) (k - 1) ++ [false, true] = gammaFib n k := by
  unfold gammaFib; rw [show n - 2 - 2 * (k - 1) = n - 2 * k by omega, List.append_assoc, ←
    altZeroOne_succ', show (k - 1) + 1 = k by omega]
lemma alphaFib_two_mul_sub_one_zero {k : ℕ} (hk : 1 ≤ k) :
    alphaFib (2 * k - 1) k 0 = true :: altZeroOne (k - 1) := by
  unfold alphaFib; simp [show 2 * k - 1 + 1 - 2 * k - 0 = 0 by omega]
lemma isSolus_append_false_cons_iff :
    ∀ (u v : List Bool), (u ++ false :: v).IsSolus ↔ u.IsSolus ∧ v.IsSolus
  | [], _ | [true], _ | true :: true :: _, _ => by simp
  | false :: u', v => by simpa using isSolus_append_false_cons_iff u' v
  | true :: false :: u', v => by simpa using isSolus_append_false_cons_iff u' v
private lemma isSolus_append_false_iff (u : List Bool) : (u ++ [false]).IsSolus ↔ u.IsSolus := by
  simpa using isSolus_append_false_cons_iff u []
private lemma isSolus_append_false_true_iff (u : List Bool) :
    (u ++ [false, true]).IsSolus ↔ u.IsSolus := by
  simpa using isSolus_append_false_cons_iff u [true]
private lemma isSolus_rep_append (m : ℕ) (w : List Bool) :
    (List.replicate m false ++ w).IsSolus ↔ w.IsSolus := by
  induction m with | zero => simp | succ m ih => simp [List.replicate_succ, ih]
private lemma isSolus_append_rep (w : List Bool) (m : ℕ) :
    (w ++ List.replicate m false).IsSolus ↔ w.IsSolus := by induction m generalizing w with
  | zero => simp
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, isSolus_append_false_iff, ih]
lemma alphaFib_mem_fibWeightWords {n k i : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n + 1)
    (hi : i ≤ n + 1 - 2 * k) : alphaFib n k i ∈ fibWeightWords n 2 k := by
  rw [mem_fibWeightWords_two_iff_isSolus]; unfold alphaFib
  refine ⟨by simp; omega, ?_, by simp; omega⟩
  rw [isSolus_append_rep, List.append_assoc, isSolus_rep_append]
  exact isSolus_true_cons_altZeroOne (k - 1)
lemma gammaFib_mem_fibWeightWords {n k : ℕ} (hn : 2 * k ≤ n) :
    gammaFib n k ∈ fibWeightWords n 2 k := by
  rw [mem_fibWeightWords_two_iff_isSolus]; unfold gammaFib
  exact ⟨by simp; omega, (isSolus_rep_append _ _).mpr (isSolus_altZeroOne k), by simp⟩
instance instDecidableIsHomogeneousGrayCodeGreedyFib (n k : ℕ) (α : List Bool) :
    Decidable (IsHomogeneousGrayCode (fibWeightWords n 2 k) (greedyFib n k α)) :=
  instDecidableIsHomogeneousGrayCodeGreedyList (fibWeightWords n 2 k) α

/-- The set $\textit{GenF}(n,k)$ of words $\alpha \in F_n(2,k)$ such that $\mathcal{F}(\alpha)$ is
a homogeneous Gray code for $F_n(2,k)$. -/
def genF (n k : ℕ) : Finset (List Bool) := (fibWeightWords n 2 k).filter (fun α =>
    IsHomogeneousGrayCode (fibWeightWords n 2 k) (greedyFib n k α))
lemma mem_genF_iff {n k : ℕ} {α : List Bool} :
    α ∈ genF n k ↔ α ∈ fibWeightWords n 2 k ∧ ∀ w ∈ fibWeightWords n 2 k, w ∈ greedyFib n k α := by
  rw [genF, mem_filter, greedyFib, isHomogeneousGrayCode_greedyList_iff]
lemma leadingRun_false_alphaFib (n k i : ℕ) : (alphaFib n k i).leadingRun false = i := by
  unfold alphaFib
  suffices ∀ (m : ℕ) (w : List Bool), (List.replicate m false ++ true :: w).leadingRun false = m by
    simpa [List.append_assoc] using
      this i (altZeroOne (k - 1) ++ List.replicate (n + 1 - 2 * k - i) false)
  intro m w; induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, ih]
lemma alphaFib_injective (n k : ℕ) : Function.Injective (alphaFib n k) := fun _ _ h => by
  simpa [leadingRun_false_alphaFib] using congrArg (List.leadingRun false) h

/-! ## Suffix Decomposition and Boundary Transitions on $F_n(2,k)$ -/
lemma append_false_mem_fibWeightWords_iff {n k : ℕ} (hn : 1 ≤ n) {u : List Bool} (hu : u.length = n
    - 1) : u ++ [false] ∈ fibWeightWords n 2 k ↔ u ∈ fibWeightWords (n - 1) 2 k := by
  rw [mem_fibWeightWords_two_iff_isSolus, mem_fibWeightWords_two_iff_isSolus,
    isSolus_append_false_iff]; simp only [List.length_append, List.length_singleton, weight_append,
    weight_cons_false, weight_nil, Nat.add_zero, hu]
  exact ⟨fun ⟨_, h2, h3⟩ => ⟨trivial, h2, h3⟩, fun ⟨_, h2, h3⟩ => ⟨by omega, h2, h3⟩⟩
lemma append_false_true_mem_fibWeightWords_iff {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    {u : List Bool} (hu : u.length = n - 2) :
    u ++ [false, true] ∈ fibWeightWords n 2 k ↔ u ∈ fibWeightWords (n - 2) 2 (k - 1) := by
  rw [mem_fibWeightWords_two_iff_isSolus, mem_fibWeightWords_two_iff_isSolus,
    isSolus_append_false_true_iff]; simp only [List.length_append, List.length_cons,
    List.length_nil, weight_append, weight_cons_false, weight_cons_true, weight_nil, hu]
  exact ⟨fun ⟨_, h2, h3⟩ => ⟨trivial, h2, by omega⟩, fun ⟨_, h2, h3⟩ => ⟨by omega, h2, by omega⟩⟩
private lemma not_isSolus_adj_true {w : List Bool} {m : ℕ}
    (h1 : w[m]? = some true) (h2 : w[m + 1]? = some true) : ¬ w.IsSolus := fun hsol => by
  rcases List.getElem?_eq_some_iff.mp h2 with ⟨hm1, hval2⟩; have hm0 : m < w.length := by omega
  have hval1 : w[m] = true := by rwa [List.getElem?_eq_getElem hm0, Option.some.injEq] at h1
  exact hsol m hm1 ⟨hval1, hval2⟩
lemma mem_fibWeightWords_suffix_cases {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {w : List Bool} (hw : w ∈
    fibWeightWords n 2 k) : (∃ u ∈ fibWeightWords (n - 1) 2 k, w = u ++ [false]) ∨ (∃ u ∈
    fibWeightWords (n - 2) 2 (k - 1), w = u ++ [false, true]) := by
  rcases mem_fibWeightWords_two_iff_isSolus.mp hw with ⟨hlen, hsol, _⟩
  rcases List.eq_nil_or_concat w with rfl | ⟨v, b, hvb⟩
  · simp at hlen; omega
  · rw [List.concat_eq_append] at hvb; subst hvb
    have hv_len : v.length = n - 1 := (by simp at hlen; omega); cases b with
    | false => exact Or.inl ⟨v, (append_false_mem_fibWeightWords_iff (by omega) hv_len).mp hw, rfl⟩
    | true =>
      rcases List.eq_nil_or_concat v with rfl | ⟨u, c, huc⟩
      · simp at hv_len; omega
      · rw [List.concat_eq_append] at huc; subst huc
        have hu_len : u.length = n - 2 := (by simp at hv_len; omega); cases c with
        | false =>
          rw [List.append_assoc] at hw; exact Or.inr ⟨u, (append_false_true_mem_fibWeightWords_iff
            hk hn hu_len).mp hw, List.append_assoc u [false] [true]⟩
        | true =>
          exfalso; apply not_isSolus_adj_true (m := u.length) _ _ hsol
          · rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
          · rw [List.getElem?_append_right (by simp)]; simp
private lemma eq_alphaFib_one {n : ℕ} (hn : 1 ≤ n)
    {w : List Bool} (hw : w ∈ fibWeightWords n 2 1) : ∃ i ≤ n - 1, w = alphaFib n 1 i := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [show (1 : ℕ) = 2 * 1 - 1 by rfl, fibWeightWords_two_odd_singleton le_rfl, mem_singleton]
        at hw; exact ⟨0, le_rfl, hw.trans (alphaFib_two_mul_sub_one_zero le_rfl).symm⟩
    · rcases mem_fibWeightWords_suffix_cases le_rfl hgt hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rcases ih (n - 1) (by omega) (by omega) hu with ⟨i, hi, rfl⟩
        exact ⟨i, by omega, alphaFib_append_false (by omega) (by omega)⟩
      · rw [fibWeightWords_two_zero, mem_singleton] at hu; subst hu; refine ⟨n - 1, le_rfl, ?_⟩
        rw [show n - 1 = n + 1 - 2 * 1 by omega, alphaFib_last_eq_gammaFib le_rfl hgt]
        simp [gammaFib, altZeroOne]
private lemma eq_alphaFib_one_of_ne {n : ℕ} (hn : 2 ≤ n) {w : List Bool} (hw : w ∈ fibWeightWords n
    2 1) (hne : w ≠ gammaFib n 1) : ∃ i ≤ n - 2 * 1, w = alphaFib n 1 i := by
  rcases eq_alphaFib_one (by omega) hw with ⟨i, hi, rfl⟩; rcases lt_or_eq_of_le hi with hlt | rfl
  · exact ⟨i, by omega, rfl⟩
  · exfalso; apply hne
    rw [show n - 1 = n + 1 - 2 * 1 by omega, alphaFib_last_eq_gammaFib le_rfl hn]
private lemma move_append_false_true_cases {u : List Bool} {i j : ℕ} (hm : IsHomogeneousMove (u ++
    [false, true]) i j) (hsol : (swapBits (u ++ [false, true]) i j).IsSolus) : (i < u.length ∧ j <
    u.length) ∨ i = u.length + 1 := by
  have hi_lt : i < u.length + 2 := (by simpa using hm.1); have hj_lt : j < u.length + 2 := by
    simpa using hm.2.1
  have hu_false : (u ++ [false, true])[u.length]? = some false := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hu_true : (u ++ [false, true])[u.length + 1]? = some true := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
  have hi_ne : i ≠ u.length := fun h => by have b := hm.2.2.1; rw [h, hu_false] at b; cases b
  have hj_ne1 : j ≠ u.length + 1 := fun h => by have b := hm.2.2.2.1; rw [h, hu_true] at b; cases b
  rcases lt_or_gt_of_ne hi_ne with hi_u | hi_gt
  · left; refine ⟨hi_u, ?_⟩; rcases lt_or_eq_of_le (by omega : j ≤ u.length) with hj_u | rfl
    · exact hj_u
    · exfalso; apply not_isSolus_adj_true (m := u.length) _ _ hsol
      · exact getElem?_swapBits_second hm
      · rw [getElem?_swapBits_of_ne (by omega) (by omega), hu_true]
  · exact Or.inr (by omega)
private lemma move_append_true_false_true_lt {z : List Bool} {i j : ℕ} (hm : IsHomogeneousMove ((z
    ++ [true]) ++ [false, true]) i j) (hsol : (swapBits ((z ++ [true]) ++ [false, true]) i
    j).IsSolus) : i < (z ++ [true]).length ∧ j < (z ++ [true]).length := by
  rcases move_append_false_true_cases hm hsol with hlt | hi_eq
  · exact hlt
  · exfalso; have hz_len : (z ++ [true]).length = z.length + 1 := (by simp); have hi : i =
      z.length + 2 := (by omega); have hj_lt : j < z.length + 3 := by simpa [hz_len] using hm.2.1
    have hz_true : ((z ++ [true]) ++ [false, true])[z.length]? = some true := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have hj_ne2 : j ≠ z.length + 2 := (by have := hm.ne; omega); have hj_gt : ¬ j < z.length :=
      fun hlt => by
        have hmid := hm.2.2.2.2 z.length (by omega) (by omega); rw [hz_true] at hmid; cases hmid
    have hj_ne0 : j ≠ z.length := fun h => by have b := hm.2.2.2.1; rw [h, hz_true] at b; cases b
    have hj : j = z.length + 1 := (by omega); subst hi hj
    apply not_isSolus_adj_true (m := z.length) _ _ hsol
    · rw [getElem?_swapBits_of_ne (by omega) (by omega), hz_true]
    · exact getElem?_swapBits_second hm
private lemma move_last_true_to_y (y : List Bool) (r : ℕ) :
    let z := y ++ [false] ++ List.replicate r false
    IsHomogeneousMove (z ++ [true]) z.length y.length ∧ swapBits (z ++ [true]) z.length y.length =
      (y ++ [true] ++ List.replicate r false) ++ [false] := by
  intro z; have hz_len : z.length = y.length + 1 + r := by simp [z]; omega
  have h_at_z : (z ++ [true])[z.length]? = some true := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have h_at_y : (z ++ [true])[y.length]? = some false := by
    have : z ++ [true] = y ++ (false :: (List.replicate r false ++ [true])) := by
      simp [z, List.append_assoc]
    rw [this, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have h_mid : ∀ m, min z.length y.length < m → m < max z.length y.length →
      (z ++ [true])[m]? = some false := by
    intro m hmin hmax; have hle_yz : y.length ≤ z.length := by omega
    rw [min_eq_right hle_yz] at hmin; rw [max_eq_left hle_yz] at hmax
    have hsplit : z ++ [true] = (y ++ [false]) ++ (List.replicate r false ++ [true]) := by
      simp [z, List.append_assoc]
    have hlen1 : (y ++ [false]).length = y.length + 1 := by simp
    rw [hsplit, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by simp [hlen1]; omega), hlen1, List.getElem?_replicate]
    simp [show m - (y.length + 1) < r by omega]
  refine ⟨⟨by simp, by simp [hz_len]; omega, h_at_z, h_at_y, h_mid⟩, ?_⟩
  have hset1 : (z ++ [true]).set z.length false = z ++ [false] := by
    rw [List.set_append_right _ _ le_rfl, Nat.sub_self]; rfl
  have h1 : z ++ [false] = y ++ (false :: (List.replicate r false ++ [false])) := by
    simp [z, List.append_assoc]
  have hset2 : (z ++ [false]).set y.length true =
      (y ++ [true] ++ List.replicate r false) ++ [false] := by
    rw [h1, List.set_append_right _ _ le_rfl, Nat.sub_self]; simp [List.append_assoc]
  simp only [swapBits_def, hset1, hset2]
private lemma append_ft_ne_append_f (u v : List Bool) : u ++ [false, true] ≠ v ++ [false] :=
  fun h => by have := congrArg List.getLast? h; simp [List.getLast?_append] at this
private lemma greedyNext_gammaFib_one {n : ℕ} (hn : 2 ≤ n) : greedyNext (fibWeightWords n 2 1)
    [gammaFib n 1] (gammaFib n 1) = some (alphaFib (n - 1) 1 0 ++ [false]) := by
  set z := ([] : List Bool) ++ [false] ++ List.replicate (n - 2) false
  have hz_rep : z = List.replicate ((n - 2) + 1) false := rfl
  have hgamma : gammaFib n 1 = z ++ [true] := by
    unfold gammaFib; rw [altZeroOne_succ, altZeroOne_zero, hz_rep, List.replicate_succ',
      List.append_assoc]; rfl
  have htarget : (([] : List Bool) ++ [true] ++ List.replicate (n - 2) false) ++ [false] =
      alphaFib (n - 1) 1 0 ++ [false] := by
    unfold alphaFib; rw [show n - 1 + 1 - 2 * 1 - 0 = n - 2 by omega]; simp
  rcases move_last_true_to_y [] (n - 2) with ⟨hm₀, hswap₀⟩
  rw [← hgamma] at hm₀ hswap₀; rw [htarget] at hswap₀; rw [greedyNext_eq_some_iff]
  refine ⟨z.length, ([] : List Bool).length, hswap₀.symm, ?_, ?_⟩
  · rw [isValidGreedyPair_eq_true_iff, hswap₀]; refine ⟨hm₀, ?_, ?_⟩
    · rw [alphaFib_append_false (by omega) (by omega)]
      exact alphaFib_mem_fibWeightWords le_rfl (by omega) (by omega)
    · rw [List.mem_singleton]; intro heq
      have hlast := congrArg List.getLast? (heq.trans hgamma); simp [List.getLast?_append] at hlast
  · intro i' j' hval; rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨hm, _, _⟩
    have hi'_lt : i' < z.length + 1 := by simpa [hgamma] using hm.1
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi'_lt) with hlt | rfl
    · exfalso; have hbit := hm.2.2.1; rw [hgamma, List.getElem?_append_left hlt, hz_rep,
        List.getElem?_replicate] at hbit; split_ifs at hbit; cases hbit
    · exact Or.inr ⟨rfl, Nat.zero_le _⟩
private lemma greedyNext_ft_of_none {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {L₁ : List (List Bool)} {w₁
    v x : List Bool} {r : ℕ} (hw₁ : x ++ [true] ++ List.replicate (r + 1) false = w₁) (htarget : (x
    ++ [true, false, true] ++ List.replicate r false) ++ [false] = v) (hw₁_mem : w₁ ∈ fibWeightWords
    (n - 2) 2 (k - 1)) (hv : v ∈ fibWeightWords n 2 k) (hnone : greedyNext (fibWeightWords (n - 2) 2
    (k - 1)) L₁ w₁ = none) : greedyNext (fibWeightWords n 2 k) (L₁.map (· ++ [false, true])) (w₁ ++
    [false, true]) = some v := by
  subst hw₁ htarget; have hw₁_len := (mem_fibWeightWords.mp hw₁_mem).1; set w₁ := x ++ [true] ++
    List.replicate (r + 1) false; set y := x ++ [true, false]; set z := y ++ [false] ++
    List.replicate r false; have hrep : List.replicate (r + 1) false ++ [false] =
      [false, false] ++ List.replicate r false := by
    rw [← List.replicate_succ', List.replicate_succ, List.replicate_succ]; rfl
  have hw_eq : w₁ ++ [false, true] = z ++ [true] := by
    simpa [w₁, z, y, List.append_assoc] using congrArg (fun t => x ++ [true] ++ t ++ [true]) hrep
  have htarget_eq : (y ++ [true] ++ List.replicate r false) ++ [false] =
      (x ++ [true, false, true] ++ List.replicate r false) ++ [false] := by
    simp [y, List.append_assoc]
  rcases move_last_true_to_y y r with ⟨hm₀, hswap₀⟩; rw [← hw_eq] at hm₀ hswap₀
  rw [htarget_eq] at hswap₀; rw [greedyNext_eq_some_iff]
  refine ⟨z.length, y.length, hswap₀.symm, ?_, ?_⟩
  · rw [isValidGreedyPair_eq_true_iff, hswap₀]; refine ⟨hm₀, hv, ?_⟩
    rw [List.mem_map]; rintro ⟨u, _, heq⟩; exact append_ft_ne_append_f u _ heq
  · intro i' j' hval; rcases isValidGreedyPair_eq_true_iff.mp hval with ⟨hm, hs, hnv⟩
    dsimp only at hm hs hnv; have hsol := (mem_fibWeightWords_two_iff_isSolus.mp hs).2.1
    rcases move_append_false_true_cases hm hsol with ⟨hi_lt, hj_lt⟩ | hi_eq
    · exfalso; rw [swapBits_append_of_lt hi_lt hj_lt] at hs hnv
      have hm' := (isHomogeneousMove_append_iff_of_lt hi_lt hj_lt).mp hm
      have hs' := (append_false_true_mem_fibWeightWords_iff hk hn
        ((length_swapBits w₁ i' j').trans hw₁_len)).mp hs; exact hnv (List.mem_map.mpr
        ⟨swapBits w₁ i' j', (greedyNext_eq_none_iff.mp hnone) i' j' hm' hs', rfl⟩)
    · have hz_len : z.length = x.length + 3 + r := by simp [z, y]; omega
      have hw₁_eq : w₁.length = x.length + 2 + r := by simp [w₁]; omega
      have hy_eq : y.length = x.length + 2 := (by simp [y]); obtain rfl : i' = z.length := by omega
      refine Or.inr ⟨rfl, ?_⟩
      have : w₁ ++ [false, true] =
          x ++ (true :: (List.replicate (r + 1) false ++ [false, true])) := by
        simp [w₁, List.append_assoc]
      have hx_true : (w₁ ++ [false, true])[x.length]? = some true := by
        rw [this, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have h_not_lt : ¬ j' < x.length := fun hlt => by
        have hmid := hm.2.2.2.2 x.length (by omega) (by omega); rw [hx_true] at hmid; cases hmid
      have h_ne0 : j' ≠ x.length := fun h => by have b := hm.2.2.2.1; rw [h, hx_true] at b; cases b
      have h_ne1 : j' ≠ x.length + 1 := by
        rintro rfl; apply not_isSolus_adj_true (m := x.length) _ _ hsol
        · rw [getElem?_swapBits_of_ne (by omega) (by omega), hx_true]
        · exact getElem?_swapBits_second hm
      omega
private lemma greedyNext_append_f_eq_some {n k : ℕ} (hn : 1 ≤ n) {L₁ : List (List Bool)} {w₁ v x :
    List Bool} {r : ℕ} (hw₁ : x ++ [true] ++ List.replicate r false = w₁) (htarget : x ++ [false] ++
    List.replicate r false ++ [true] = v) (hw₁_mem : w₁ ∈ fibWeightWords (n - 1) 2 k) (hv : v ∈
    fibWeightWords n 2 k) (hnone : greedyNext (fibWeightWords (n - 1) 2 k) L₁ w₁ = none) :
    greedyNext (fibWeightWords n 2 k) (L₁.map (· ++ [false])) (w₁ ++ [false]) = some v := by
  subst hw₁ htarget; exact greedyNext_append_false_of_none (fun u hu =>
    append_false_mem_fibWeightWords_iff hn hu) (mem_fibWeightWords.mp hw₁_mem).1 hnone hv
private lemma greedyNext_alpha_f_one {n i' : ℕ} (hn : 2 ≤ n) (hi' : i' ≤ n - 2) {L₁ : List (List
    Bool)} (hnone : greedyNext (fibWeightWords (n - 1) 2 1) L₁ (alphaFib (n - 1) 1 i') = none) :
    greedyNext (fibWeightWords n 2 1) (L₁.map (· ++ [false])) (alphaFib (n - 1) 1 i' ++ [false]) =
    some (gammaFib (n - 2) 0 ++ [false, true]) := by
  refine greedyNext_append_f_eq_some (x := List.replicate i' false) (r := n - 2 - i')
    (by omega) ?_ ?_ (alphaFib_mem_fibWeightWords le_rfl (by omega) (by omega)) ?_ hnone
  · unfold alphaFib; rw [show n - 1 + 1 - 2 * 1 - i' = n - 2 - i' by omega]; simp
  · unfold gammaFib altZeroOne
    have h1 : List.replicate i' false ++ [false] ++ List.replicate (n - 2 - i') false =
        List.replicate ((n - 2) + 1) false := by
      rw [← List.replicate_succ', ← List.replicate_add]; congr 1; omega
    rw [h1, List.replicate_succ']; simp [List.append_assoc]
  · rw [gammaFib_append_false_true le_rfl hn]; exact gammaFib_mem_fibWeightWords hn
private lemma greedyNext_alpha_f {n k i' : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (hi' : i' ≤ n - 2 * k)
    {L₁ : List (List Bool)} (hnone : greedyNext (fibWeightWords (n - 1) 2 k) L₁ (alphaFib (n - 1) k
    i') = none) : greedyNext (fibWeightWords n 2 k) (L₁.map (· ++ [false])) (alphaFib (n - 1) k i'
    ++ [false]) = some (alphaFib (n - 2) (k - 1) i' ++ [false, true]) := by
  set x := List.replicate i' false ++ [true] ++ altZeroOne (k - 2) ++ [false]
  set r := n - 2 * k - i'; have hmem2 := alphaFib_mem_fibWeightWords (n := n - 2) (k := k - 1) (i :=
    i') (by omega) (by omega) (by omega)
  refine greedyNext_append_f_eq_some (x := x) (r := r) (by omega) ?_ ?_ (alphaFib_mem_fibWeightWords
    (by omega) (by omega) (by omega)) ((append_false_true_mem_fibWeightWords_iff (by omega) (by
    omega) (mem_fibWeightWords.mp hmem2).1).mpr hmem2) hnone
  · unfold alphaFib; rw [show n - 1 + 1 - 2 * k - i' = r by omega, show k - 1 = (k - 2) + 1 by
      omega, altZeroOne_succ']; simp [x, List.append_assoc]
  · unfold alphaFib; have h3 : false :: (false :: List.replicate r false) =
        List.replicate (r + 1) false ++ [false] := by
      rw [← List.replicate_succ, ← List.replicate_succ, List.replicate_succ']
    rw [show n - 2 + 1 - 2 * (k - 1) - i' = r + 1 by omega, show k - 1 - 1 = k - 2 by omega]
    simpa [x, List.append_assoc] using
      congrArg (fun t => List.replicate i' false ++ [true] ++ altZeroOne (k - 2) ++ t ++ [true]) h3
private lemma greedyNext_alpha_ft {n k i₀ : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (hi₀ : i₀ ≤ n - 2 * k)
    {L₁ : List (List Bool)} (hnone : greedyNext (fibWeightWords (n - 2) 2 (k - 1)) L₁ (alphaFib (n -
    2) (k - 1) i₀) = none) : greedyNext (fibWeightWords n 2 k) (L₁.map (· ++ [false, true]))
    (alphaFib (n - 2) (k - 1) i₀ ++ [false, true]) = some (alphaFib (n - 1) k i₀ ++ [false]) := by
  have hx : ∃ x : List Bool,
      List.replicate i₀ false ++ [true] ++ altZeroOne (k - 2) = x ++ [true] := by cases k - 2 with
    | zero => exact ⟨List.replicate i₀ false, by simp [altZeroOne]⟩
    | succ m => exact ⟨List.replicate i₀ false ++ [true] ++ altZeroOne m ++ [false],
        by simp [altZeroOne_succ', List.append_assoc]⟩
  rcases hx with ⟨x, hx⟩; refine greedyNext_ft_of_none (x := x) (r := n - 2 * k - i₀) (by omega) (by
    omega) ?_ ?_ (alphaFib_mem_fibWeightWords (by omega) (by omega) (by omega)) ?_ hnone
  · unfold alphaFib; rw [show n - 2 + 1 - 2 * (k - 1) - i₀ = (n - 2 * k - i₀) + 1 by omega,
      show k - 1 - 1 = k - 2 by omega, hx]
  · congr 1; unfold alphaFib
    have h3 : x ++ [true, false, true] = (x ++ [true]) ++ [false, true] := by simp
    rw [show n - 1 + 1 - 2 * k - i₀ = n - 2 * k - i₀ by omega, show k - 1 = (k - 2) + 1 by omega,
      altZeroOne_succ', ← List.append_assoc, hx, h3]
  · rw [alphaFib_append_false (by omega) (by omega)]
    exact alphaFib_mem_fibWeightWords (by omega) (by omega) (by omega)

/-! ## Inductive Decompositions of `greedyFib` and Main Results of Section 3.1 -/
private lemma greedyList_singleton {S : Finset (List Bool)} {α : List Bool} (hS : S = {α}) :
    greedyList S α = [α] := by
  have hα : α ∈ S := (by simp [hS]); have hnone : greedyNext S [α] α = none :=
    greedyNext_eq_none_iff.mpr fun _ _ _ hs => by simp [hS] at hs; simp [hs]
  simp [greedyList_def, hα, greedyAux_of_greedyNext_eq_none _ hnone]
private lemma greedyFib_zero_eq (n : ℕ) : greedyFib n 0 (gammaFib n 0) = [gammaFib n 0] := by
  have h : gammaFib n 0 = List.replicate n false := by simp [gammaFib, altZeroOne]
  rw [greedyFib, h]; exact greedyList_singleton (fibWeightWords_two_zero n)
private lemma getLast?_greedyFib_zero (n : ℕ) :
    (greedyFib n 0 (gammaFib n 0)).getLast? = some (gammaFib n 0) := by simp [greedyFib_zero_eq]
private lemma isSP_greedyFib_zero (n : ℕ) : IsSuffixPartitioned (greedyFib n 0 (gammaFib n 0)) := by
  rw [greedyFib_zero_eq]; exact isSuffixPartitioned_singleton _
private lemma mem_greedyFib_zero {m : ℕ} {u : List Bool} (hu : u ∈ fibWeightWords m 2 0) :
    u ∈ greedyFib m 0 (gammaFib m 0) := by
  rw [fibWeightWords_two_zero, mem_singleton] at hu; rw [greedyFib_zero_eq, List.mem_singleton, hu]
  simp [gammaFib, altZeroOne]
private lemma greedyFib_odd_singleton_eq {k : ℕ} (hk : 1 ≤ k) :
    greedyFib (2 * k - 1) k (alphaFib (2 * k - 1) k 0) = [alphaFib (2 * k - 1) k 0] := by
  rw [greedyFib, alphaFib_two_mul_sub_one_zero hk]
  exact greedyList_singleton (fibWeightWords_two_odd_singleton hk)
private lemma getLast?_append_map {L₁ L₂ : List (List Bool)} {s w : List Bool}
    (h : L₂.getLast? = some w) : (L₁ ++ L₂.map (· ++ s)).getLast? = some (w ++ s) := by
  simp [List.getLast?_append, List.getLast?_map, h]
private lemma getLast_of_getLast? {L : List (List Bool)} {w : List Bool} (hne : L ≠ [])
    (h : L.getLast? = some w) : L.getLast hne = w :=
  Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h)
private lemma greedyNext_of_getLast? {n k : ℕ} {α w : List Bool} (hα : α ∈ fibWeightWords n 2 k)
    (hlast : (greedyFib n k α).getLast? = some w) :
    greedyNext (fibWeightWords n 2 k) (greedyFib n k α) w = none := by
  rw [greedyFib, ← getLast_of_getLast? (greedyList_ne_nil hα) hlast]
  exact greedyNext_getLast_greedyList_eq_none hα
private lemma greedyFib_map_append_of_getLast? {n k m₁ k₁ m₂ k₂ : ℕ} {s₁ s₂ : List Bool} (h_mem₁ : ∀
    u : List Bool, u.length = m₁ → (u ++ s₁ ∈ fibWeightWords n 2 k ↔ u ∈ fibWeightWords m₁ 2 k₁))
    (h_mem₂ : ∀ u : List Bool, u.length = m₂ → (u ++ s₂ ∈ fibWeightWords n 2 k ↔ u ∈ fibWeightWords
    m₂ 2 k₂)) (h_disj : ∀ u : List Bool, u.length = m₁ → ¬ s₂ <:+ u ++ s₁) {α₁ w₁ α₂ w₂ : List Bool}
    (hα₁ : α₁ ∈ fibWeightWords m₁ 2 k₁) (hα₂ : α₂ ∈ fibWeightWords m₂ 2 k₂) (hlast₁ : (greedyFib m₁
    k₁ α₁).getLast? = some w₁) (hlast₂ : (greedyFib m₂ k₂ α₂).getLast? = some w₂) (h_bridge :
    greedyNext (fibWeightWords n 2 k) ((greedyFib m₁ k₁ α₁).map (· ++ s₁)) (w₁ ++ s₁) = some (α₂ ++
    s₂)) (h_stop : greedyNext (fibWeightWords n 2 k) ((greedyFib m₁ k₁ α₁).map (· ++ s₁) ++
    (greedyFib m₂ k₂ α₂).map (· ++ s₂)) (w₂ ++ s₂) = none) : greedyFib n k (α₁ ++ s₁) = (greedyFib
    m₁ k₁ α₁).map (· ++ s₁) ++ (greedyFib m₂ k₂ α₂).map (· ++ s₂) := by
  have hw₁ := getLast_of_getLast? (greedyList_ne_nil hα₁) hlast₁; have hw₂ := getLast_of_getLast?
    (greedyList_ne_nil hα₂) hlast₂; unfold greedyFib at h_bridge h_stop ⊢; exact
    greedyList_append_eq_map_append_map (fun w hw => (mem_fibWeightWords.mp hw).1) h_mem₁ (fun w hw
    => (mem_fibWeightWords.mp hw).1) h_mem₂ h_disj hα₁ hα₂ (by rwa [hw₁]) (by rwa [hw₂])
private lemma isSP_map_f_append_ft {L₁ L₂ : List (List Bool)}
    (h₁ : IsSuffixPartitioned L₁) (h₂ : IsSuffixPartitioned L₂) :
    IsSuffixPartitioned (L₁.map (· ++ [false]) ++ L₂.map (· ++ [false, true])) := by
  refine IsSuffixPartitioned.append_of_last_bit_ne (b₁ := false) (b₂ := true)
    (h₁.map_append_suffix [false]) (h₂.map_append_suffix [false, true]) ?_ ?_ (by decide)
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact ⟨u ++ [false], by simp⟩
private lemma isSP_map_ft_append_f {L₁ L₂ : List (List Bool)}
    (h₁ : IsSuffixPartitioned L₁) (h₂ : IsSuffixPartitioned L₂) :
    IsSuffixPartitioned (L₁.map (· ++ [false, true]) ++ L₂.map (· ++ [false])) := by
  refine IsSuffixPartitioned.append_of_last_bit_ne (b₁ := true) (b₂ := false)
    (h₁.map_append_suffix [false, true]) (h₂.map_append_suffix [false]) ?_ ?_ (by decide)
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact ⟨u ++ [false], by simp⟩
  · intro w hw; rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
private lemma mem_map_f_append_ft {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {L₁ L₂ : List (List Bool)} (h₁
    : ∀ u ∈ fibWeightWords (n - 1) 2 k, u ∈ L₁) (h₂ : ∀ u ∈ fibWeightWords (n - 2) 2 (k - 1), u ∈
    L₂) {w : List Bool} (hw : w ∈ fibWeightWords n 2 k) : w ∈ L₁.map (· ++ [false]) ++ L₂.map (· ++
    [false, true]) := by
  rcases mem_fibWeightWords_suffix_cases hk hn hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, h₁ u hu, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨u, h₂ u hu, rfl⟩)
private lemma mem_map_ft_append_f {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {L₁ L₂ : List (List Bool)} (h₁
    : ∀ u ∈ fibWeightWords (n - 1) 2 k, u ∈ L₁) (h₂ : ∀ u ∈ fibWeightWords (n - 2) 2 (k - 1), u ∈
    L₂) {w : List Bool} (hw : w ∈ fibWeightWords n 2 k) : w ∈ L₂.map (· ++ [false, true]) ++ L₁.map
    (· ++ [false]) := by
  rcases mem_fibWeightWords_suffix_cases hk hn hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨u, h₁ u hu, rfl⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, h₂ u hu, rfl⟩)
private lemma greedyNext_gamma_ft_none {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) {V₀ L₁ : List (List
    Bool)} (hnone : greedyNext (fibWeightWords (n - 2) 2 (k - 1)) L₁ (gammaFib (n - 2) (k - 1)) =
    none) : greedyNext (fibWeightWords n 2 k) (V₀ ++ L₁.map (· ++ [false, true])) (gammaFib (n - 2)
    (k - 1) ++ [false, true]) = none := by
  set z := List.replicate (n - 2 * k) false ++ altZeroOne (k - 2) ++ [false]
  have hz : gammaFib (n - 2) (k - 1) = z ++ [true] := by
    unfold gammaFib; rw [show n - 2 - 2 * (k - 1) = n - 2 * k by omega, show k - 1 = (k - 2) + 1 by
      omega, altZeroOne_succ']; simp [z, List.append_assoc]
  have hw₁_len : (z ++ [true]).length = n - 2 := by
    rw [← hz]; exact (mem_fibWeightWords.mp (gammaFib_mem_fibWeightWords (by omega))).1
  rw [hz] at hnone ⊢; set w₁ := z ++ [true]; rw [greedyNext_eq_none_iff]; intro i j hm hs
  rcases move_append_true_false_true_lt hm (mem_fibWeightWords_two_iff_isSolus.mp hs).2.1 with
    ⟨hi, hj⟩
  rw [swapBits_append_of_lt hi hj] at hs ⊢; have hm' := (isHomogeneousMove_append_iff_of_lt hi
    hj).mp hm; have hs' := (append_false_true_mem_fibWeightWords_iff (by omega) (by omega)
    ((length_swapBits w₁ i j).trans hw₁_len)).mp hs; exact List.mem_append_right _ (List.mem_map.mpr
    ⟨swapBits w₁ i j, (greedyNext_eq_none_iff.mp hnone) i j hm' hs', rfl⟩)
private lemma greedyFib_append_f_eq {n k i' : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) {u : List Bool} (hu :
    u ∈ fibWeightWords (n - 1) 2 k) (hi' : i' ≤ n - 2 * k) (hlast₁ : (greedyFib (n - 1) k
    u).getLast? = some (alphaFib (n - 1) k i')) (hlast₂ : (greedyFib (n - 2) (k - 1) (alphaFib (n -
    2) (k - 1) i')).getLast? = some (gammaFib (n - 2) (k - 1))) : greedyFib n k (u ++ [false]) =
    (greedyFib (n - 1) k u).map (· ++ [false]) ++ (greedyFib (n - 2) (k - 1) (alphaFib (n - 2) (k -
    1) i')).map (· ++ [false, true]) := by
  have hα₂ := alphaFib_mem_fibWeightWords (n := n - 2) (k := k - 1) (i := i')
    (by omega) (by omega) (by omega)
  exact greedyFib_map_append_of_getLast? (fun w hw => append_false_mem_fibWeightWords_iff (by omega)
    hw) (fun w hw => append_false_true_mem_fibWeightWords_iff (by omega) (by omega) hw) (fun w _ ⟨v,
    hv⟩ => append_ft_ne_append_f v w hv) hu hα₂ hlast₁ hlast₂ (greedyNext_alpha_f hk hn hi'
    (greedyNext_of_getLast? hu hlast₁)) (greedyNext_gamma_ft_none hk hn (greedyNext_of_getLast? hα₂
    hlast₂))
private lemma greedyFib_append_ft_eq {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) {u : List Bool} (hu : u
    ∈ fibWeightWords (n - 2) 2 (k - 1)) (hlast₁ : (greedyFib (n - 2) (k - 1) u).getLast? = some
    (gammaFib (n - 2) (k - 1))) : greedyFib n k (u ++ [false, true]) = (greedyFib (n - 2) (k - 1)
    u).map (· ++ [false, true]) := by
  have h_stop := greedyNext_gamma_ft_none hk hn (V₀ := []) (greedyNext_of_getLast? hu hlast₁)
  have hw₁ := getLast_of_getLast? (greedyList_ne_nil hu) hlast₁; unfold greedyFib at h_stop ⊢
  exact greedyList_append_eq_map (fun w hw => (mem_fibWeightWords.mp hw).1) (fun w hw =>
    append_false_true_mem_fibWeightWords_iff (by omega) (by omega) hw) hu (by rwa [hw₁])
private lemma alphaFib_odd_mem_genF {k : ℕ} (hk : 1 ≤ k) : alphaFib (2 * k - 1) k 0 ∈ genF (2 * k -
    1) k ∧ IsSuffixPartitioned (greedyFib (2 * k - 1) k (alphaFib (2 * k - 1) k 0)) := by
  have hsingle := greedyFib_odd_singleton_eq hk
  refine ⟨mem_genF_iff.mpr ⟨alphaFib_mem_fibWeightWords hk (by omega) (by omega), fun w hw => ?_⟩,
    by rw [hsingle]; exact isSuffixPartitioned_singleton _⟩
  rw [fibWeightWords_two_odd_singleton hk, mem_singleton] at hw
  rw [hsingle, alphaFib_two_mul_sub_one_zero hk, List.mem_singleton]; exact hw
private lemma theorem_3_2_combined (n : ℕ) : (∀ k i, 1 ≤ k → 2 * k ≤ n → i ≤ n - 2 * k → alphaFib n
      k i ∈ genF n k ∧ IsSuffixPartitioned (greedyFib n k (alphaFib n k i)) ∧ (greedyFib n k
      (alphaFib n k i)).getLast? = some (gammaFib n k)) ∧ (∀ k, 1 ≤ k → 2 * k ≤ n → gammaFib n k ∈
      genF n k ∧ IsSuffixPartitioned (greedyFib n k (gammaFib n k)) ∧ (greedyFib n k (gammaFib n
      k)).getLast? = some (if Even k then alphaFib n k 0 else alphaFib n k (n - 2 * k))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h_prev : ∀ (k i : ℕ), 1 ≤ k → 2 * k ≤ n → i ≤ n - 2 * k → alphaFib (n - 1) k i ∈ genF (n -
        1) k ∧ IsSuffixPartitioned (greedyFib (n - 1) k (alphaFib (n - 1) k i)) ∧ (greedyFib (n - 1)
        k (alphaFib (n - 1) k i)).getLast? = some (alphaFib (n - 1) k (if i < n - 2 * k then n - 2 *
        k else if Even k then 0 else n - 1 - 2 * k)) := by
      intro k i hk hn hi; rcases eq_or_lt_of_le hn with rfl | hgt
      · obtain rfl : i = 0 := (by omega); have hidx : (if 0 < 2 * k - 2 * k then 2 * k - 2 * k
            else if Even k then 0 else 2 * k - 1 - 2 * k) = 0 := by split_ifs <;> omega
        exact ⟨(alphaFib_odd_mem_genF hk).1, (alphaFib_odd_mem_genF hk).2,
          by rw [greedyFib_odd_singleton_eq hk, hidx]; rfl⟩
      · rcases lt_or_eq_of_le hi with hlt | rfl
        · rcases (ih (n - 1) (by omega)).1 k i hk (by omega) (by omega) with ⟨hgen, hsp, hlast⟩
          refine ⟨hgen, hsp, ?_⟩; simp only [hlt, ↓reduceIte]
          rw [hlast, ← alphaFib_last_eq_gammaFib hk (by omega)]; congr 2; omega
        · have heq : alphaFib (n - 1) k (n - 2 * k) = gammaFib (n - 1) k := by
            rw [← alphaFib_last_eq_gammaFib hk (by omega)]; congr 1; omega
          rcases (ih (n - 1) (by omega)).2 k hk (by omega) with ⟨hgen, hsp, hlast⟩; exact ⟨heq.symm
            ▸ hgen, heq.symm ▸ hsp, by simpa [heq, apply_ite (alphaFib (n - 1) k)] using hlast⟩
    constructor
    · intro k i hk hn hi
      set i' := if i < n - 2 * k then n - 2 * k else if Even k then 0 else n - 1 - 2 * k
      have hi' : i' ≤ n - 2 * k := by dsimp [i']; split_ifs <;> omega
      rcases h_prev k i hk hn hi with ⟨hgen₁, hsp₁, hlast₁⟩; have hα₁ := (mem_genF_iff.mp hgen₁).1
      have h₂ : ∃ L₂ : List (List Bool), (∀ u ∈ fibWeightWords (n - 2) 2 (k - 1), u ∈ L₂) ∧
          IsSuffixPartitioned L₂ ∧ L₂.getLast? = some (gammaFib (n - 2) (k - 1)) ∧ greedyFib n k
          (alphaFib n k i) = (greedyFib (n - 1) k (alphaFib (n - 1) k i)).map (· ++ [false]) ++
          L₂.map (· ++ [false, true]) := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · refine ⟨_, fun _ => mem_greedyFib_zero, isSP_greedyFib_zero (n - 2),
            getLast?_greedyFib_zero (n - 2), ?_⟩
          rw [← alphaFib_append_false (by omega) (by omega)]; exact greedyFib_map_append_of_getLast?
            (fun w hw => append_false_mem_fibWeightWords_iff (by omega) hw) (fun w hw =>
            append_false_true_mem_fibWeightWords_iff le_rfl (by omega) hw) (fun w _ ⟨v, hv⟩ =>
            append_ft_ne_append_f v w hv) hα₁ (gammaFib_mem_fibWeightWords (by omega)) hlast₁
            (getLast?_greedyFib_zero (n - 2)) (greedyNext_alpha_f_one (by omega) (by omega)
            (greedyNext_of_getLast? hα₁ hlast₁)) (greedyNext_eq_none_iff.mpr fun _ _ _ hs =>
              mem_map_f_append_ft le_rfl (by omega)
                (mem_genF_iff.mp hgen₁).2 (fun _ => mem_greedyFib_zero) hs)
        · rcases (ih (n - 2) (by omega)).1 (k - 1) i' (by omega) (by omega) (by omega) with
            ⟨hgen₂, hsp₂, hlast₂⟩
          refine ⟨_, (mem_genF_iff.mp hgen₂).2, hsp₂, hlast₂, ?_⟩
          rw [← alphaFib_append_false (by omega) (by omega)]
          exact greedyFib_append_f_eq hk2 hn hα₁ hi' hlast₁ hlast₂
      rcases h₂ with ⟨L₂, hall₂, hsp₂, hlast₂, hdecomp⟩
      rw [mem_genF_iff, hdecomp]; exact ⟨⟨alphaFib_mem_fibWeightWords hk (by omega) (by omega),
        fun w hw => mem_map_f_append_ft hk (by omega) (mem_genF_iff.mp hgen₁).2 hall₂ hw⟩,
        isSP_map_f_append_ft hsp₁ hsp₂,
        by rw [getLast?_append_map hlast₂, gammaFib_append_false_true hk hn]⟩
    · intro k hk hn; set i₀ := if Even k then n - 2 * k else 0
      have hi₀ : i₀ ≤ n - 2 * k := (by dsimp [i₀]; split_ifs <;> omega)
      rcases h_prev k i₀ hk hn hi₀ with ⟨hgen₂, hsp₂, hlast₂⟩
      have hi₀_last : (if i₀ < n - 2 * k then n - 2 * k else if Even k then 0 else n - 1 - 2 * k) =
          if Even k then 0 else n - 2 * k := by dsimp [i₀]; split_ifs <;> omega
      rw [hi₀_last] at hlast₂; have hα₂ := (mem_genF_iff.mp hgen₂).1
      have h₁ : ∃ L₁ : List (List Bool), (∀ u ∈ fibWeightWords (n - 2) 2 (k - 1), u ∈ L₁) ∧
          IsSuffixPartitioned L₁ ∧ greedyFib n k (gammaFib n k) = L₁.map (· ++ [false, true]) ++
          (greedyFib (n - 1) k (alphaFib (n - 1) k i₀)).map (· ++ [false]) := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · have hi₀_zero : i₀ = 0 := by simp [i₀, Nat.not_even_one]
          refine ⟨_, fun _ => mem_greedyFib_zero, isSP_greedyFib_zero (n - 2), ?_⟩
          rw [hi₀_zero] at hgen₂ hsp₂ hlast₂ hα₂ ⊢; rw [← gammaFib_append_false_true le_rfl hn]
          exact greedyFib_map_append_of_getLast? (fun w hw =>
            append_false_true_mem_fibWeightWords_iff le_rfl (by omega) hw) (fun w hw =>
            append_false_mem_fibWeightWords_iff (by omega) hw) (fun w _ ⟨v, hv⟩ =>
            append_ft_ne_append_f w v hv.symm) (gammaFib_mem_fibWeightWords (by omega)) hα₂
            (getLast?_greedyFib_zero (n - 2)) hlast₂ (by
              rw [Nat.sub_self, greedyFib_zero_eq, List.map_cons, List.map_nil,
                gammaFib_append_false_true le_rfl hn]; exact greedyNext_gammaFib_one hn)
            (greedyNext_eq_none_iff.mpr fun _ _ _ hs =>
              mem_map_ft_append_f le_rfl (by omega)
                (mem_genF_iff.mp hgen₂).2 (fun _ => mem_greedyFib_zero) hs)
        · rcases (ih (n - 2) (by omega)).2 (k - 1) (by omega) (by omega) with ⟨hgen₁, hsp₁, hlast₁⟩
          have hα₁ := (mem_genF_iff.mp hgen₁).1
          have hlast₁' : (greedyFib (n - 2) (k - 1) (gammaFib (n - 2) (k - 1))).getLast? =
              some (alphaFib (n - 2) (k - 1) i₀) := by
            rw [hlast₁]; congr 1; dsimp [i₀]
            have hpar : Even k ↔ ¬ Even (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.even_add_one]
            by_cases hev : Even (k - 1)
            · have hne : ¬ Even k := (by rwa [hpar, not_not]); simp [hev, hne]
            · have hev0 : Even k := hpar.mpr hev
              simp [hev, hev0, show n - 2 - 2 * (k - 1) = n - 2 * k by omega]
          refine ⟨_, (mem_genF_iff.mp hgen₁).2, hsp₁, ?_⟩
          rw [← gammaFib_append_false_true (by omega) hn]; exact greedyFib_map_append_of_getLast?
            (fun w hw => append_false_true_mem_fibWeightWords_iff (by omega) (by omega) hw) (fun w
            hw => append_false_mem_fibWeightWords_iff (by omega) hw) (fun w _ ⟨v, hv⟩ =>
            append_ft_ne_append_f w v hv.symm) hα₁ hα₂ hlast₁' hlast₂ (greedyNext_alpha_ft hk2 hn
            hi₀ (greedyNext_of_getLast? hα₁ hlast₁')) (greedyNext_eq_none_iff.mpr fun _ _ _ hs =>
              mem_map_ft_append_f (by omega) (by omega)
                (mem_genF_iff.mp hgen₂).2 (mem_genF_iff.mp hgen₁).2 hs)
      rcases h₁ with ⟨L₁, hall₁, hsp₁, hdecomp⟩
      rw [mem_genF_iff, hdecomp]; refine ⟨⟨gammaFib_mem_fibWeightWords hn,
        fun w hw => mem_map_ft_append_f hk (by omega) (mem_genF_iff.mp hgen₂).2 hall₁ hw⟩,
        isSP_map_ft_append_f hsp₁ hsp₂, ?_⟩
      rw [getLast?_append_map hlast₂]; congr 1
      rw [alphaFib_append_false (by omega) (by split_ifs <;> omega)]
      exact apply_ite (alphaFib n k) (Even k) 0 (n - 2 * k)

/-- **Theorem 3.2 (Part 1)**: For $k \ge 1$, $n \ge 2k$, and $0 \le i \le n - 2k$,
$\alpha_{n,k}^i \in \textit{GenF}(n,k)$, $\mathcal{F}(\alpha_{n,k}^i)$ is suffix partitioned, and
its last word is $\gamma_{n,k}$. -/
theorem theorem_3_2_part1 {n k i : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (hi : i ≤ n - 2 * k) :
    alphaFib n k i ∈ genF n k ∧ IsSuffixPartitioned (greedyFib n k (alphaFib n k i)) ∧
      (greedyFib n k (alphaFib n k i)).getLast
        (greedyList_ne_nil (alphaFib_mem_fibWeightWords hk (by omega) (by omega))) = gammaFib n k :=
  ((theorem_3_2_combined n).1 k i hk hn hi).imp_right (And.imp_right (getLast_of_getLast? _))

/-- **Theorem 3.2 (Part 2)**: For $k \ge 1$ and $n \ge 2k$, $\gamma_{n,k} \in \textit{GenF}(n,k)$,
$\mathcal{F}(\gamma_{n,k})$ is suffix partitioned, and its last word is $\alpha_{n,k}^0$ if $k$ is
even and $\alpha_{n,k}^{n-2k}$ if $k$ is odd. -/
theorem theorem_3_2_part2 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) : gammaFib n k ∈ genF n k ∧
      IsSuffixPartitioned (greedyFib n k (gammaFib n k)) ∧ (greedyFib n k (gammaFib n k)).getLast
        (greedyList_ne_nil (gammaFib_mem_fibWeightWords hn)) =
        if Even k then alphaFib n k 0 else alphaFib n k (n - 2 * k) :=
  ((theorem_3_2_combined n).2 k hk hn).imp_right (And.imp_right (getLast_of_getLast? _))
private lemma exists_alphaFib_getLast? {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {u : List Bool} (hu : u ∈ fibWeightWords (n - 1) 2 k) (h : 2 * k < n → u ≠ gammaFib (n - 1) k →
      (greedyFib (n - 1) k u).getLast? = some (gammaFib (n - 1) k)) :
    ∃ i' ≤ n - 2 * k, (greedyFib (n - 1) k u).getLast? = some (alphaFib (n - 1) k i') := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [fibWeightWords_two_odd_singleton hk, mem_singleton,
      ← alphaFib_two_mul_sub_one_zero hk] at hu
    subst hu; exact ⟨0, Nat.zero_le _, by simp [greedyFib_odd_singleton_eq hk]⟩
  · by_cases hug : u = gammaFib (n - 1) k
    · subst hug; have hlast := ((theorem_3_2_combined (n - 1)).2 k hk (by omega)).2.2
      refine ⟨if Even k then 0 else n - 1 - 2 * k, by split_ifs <;> omega, ?_⟩
      simpa [apply_ite (alphaFib (n - 1) k)] using hlast
    · refine ⟨n - 2 * k, le_rfl, ?_⟩
      rw [h hgt hug, ← alphaFib_last_eq_gammaFib hk (by omega)]; congr 2; omega
private lemma getLast?_greedyFib_eq_gammaFib {n k : ℕ} (hn : 2 * k ≤ n) {α : List Bool}
    (hα : α ∈ fibWeightWords n 2 k) (hne : α ≠ gammaFib n k) :
    (greedyFib n k α).getLast? = some (gammaFib n k) := by
  induction n using Nat.strongRecOn generalizing k α with
  | ind n ih =>
    rcases k with _ | _ | m'
    · rw [fibWeightWords_two_zero, mem_singleton] at hα
      exact False.elim (hne (by simp [hα, gammaFib, altZeroOne]))
    · rcases eq_alphaFib_one_of_ne (by omega) hα hne with ⟨i, hi, rfl⟩
      exact ((theorem_3_2_combined n).1 1 i le_rfl hn hi).2.2
    · set k := m' + 2; have hk2 : 2 ≤ k := by omega
      rcases mem_fibWeightWords_suffix_cases (by omega) (by omega) hα with
        ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rcases exists_alphaFib_getLast? (by omega) hn hu (fun _ hug => ih (n - 1) (by omega)
          (by omega) hu hug) with ⟨i', hi', hlast₁⟩
        have hlast₂ := ((theorem_3_2_combined (n - 2)).1 (k - 1) i'
          (by omega) (by omega) (by omega)).2.2
        rw [greedyFib_append_f_eq hk2 hn hu hi' hlast₁ hlast₂, getLast?_append_map hlast₂,
          gammaFib_append_false_true (by omega) hn]
      · have hug : u ≠ gammaFib (n - 2) (k - 1) := fun h =>
          hne (h ▸ gammaFib_append_false_true (by omega) hn)
        have hlast₁ := ih (n - 2) (by omega) (by omega) hu hug
        rw [greedyFib_append_ft_eq hk2 hn hu hlast₁, List.getLast?_map, hlast₁,
          Option.map_some, gammaFib_append_false_true (by omega) hn]

/-- **Lemma 3.3**: For $n \ge 2k$ and any $\alpha \in F_n(2,k)$ with $\alpha \ne \gamma_{n,k}$,
the last word of $\mathcal{F}(\alpha)$ is $\gamma_{n,k}$. -/
theorem getLast_greedyFib_eq_gammaFib {n k : ℕ} (hn : 2 * k ≤ n) {α : List Bool} (hα : α ∈
    fibWeightWords n 2 k) (hne : α ≠ gammaFib n k) : (greedyFib n k α).getLast (greedyList_ne_nil
    hα) = gammaFib n k := getLast_of_getLast? _ (getLast?_greedyFib_eq_gammaFib hn hα hne)

/-- **Lemma 3.4**: For $n \ge 2k - 1$ and any $\alpha \in F_n(2,k)$, $\mathcal{F}(\alpha)$ is a
suffix-partitioned list. -/
theorem isSuffixPartitioned_greedyFib {n k : ℕ} (hn : 2 * k ≤ n + 1) {α : List Bool}
    (hα : α ∈ fibWeightWords n 2 k) : IsSuffixPartitioned (greedyFib n k α) := by
  induction n using Nat.strongRecOn generalizing k α with
  | ind n ih =>
    rcases k with _ | m
    · rw [fibWeightWords_two_zero, mem_singleton] at hα; subst hα
      have : List.replicate n false = gammaFib n 0 := by simp [gammaFib, altZeroOne]
      rw [this]; exact isSP_greedyFib_zero n
    · rcases eq_or_lt_of_le hn with heq | hgt
      · obtain rfl : n = 2 * (m + 1) - 1 := by omega
        rw [fibWeightWords_two_odd_singleton (by omega), mem_singleton,
          ← alphaFib_two_mul_sub_one_zero (by omega)] at hα
        subst hα; exact (alphaFib_odd_mem_genF (by omega)).2
      · by_cases hγ : α = gammaFib n (m + 1)
        · subst hγ; exact (theorem_3_2_part2 (by omega) (by omega)).2.1
        · rcases m with _ | m'
          · rcases eq_alphaFib_one_of_ne (by omega) hα hγ with ⟨i, hi, rfl⟩
            exact (theorem_3_2_part1 le_rfl (by omega) hi).2.1
          · set k := m' + 2; have hk2 : 2 ≤ k := by omega
            rcases mem_fibWeightWords_suffix_cases (by omega) (by omega) hα with
              ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
            · rcases exists_alphaFib_getLast? (by omega) (by omega) hu
                (fun _ hug => getLast?_greedyFib_eq_gammaFib (by omega) hu hug) with
                ⟨i', hi', hlast₁⟩
              rcases (theorem_3_2_combined (n - 2)).1 (k - 1) i' (by omega) (by omega) (by omega)
                with ⟨_, hsp₂, hlast₂⟩; rw [greedyFib_append_f_eq hk2 (by omega) hu hi' hlast₁
                hlast₂]; exact isSP_map_f_append_ft (ih (n - 1) (by omega) (by omega) hu) hsp₂
            · have hug : u ≠ gammaFib (n - 2) (k - 1) := fun h =>
                hγ (h ▸ gammaFib_append_false_true (by omega) (by omega))
              rw [greedyFib_append_ft_eq hk2 (by omega) hu
                (getLast?_greedyFib_eq_gammaFib (by omega) hu hug)]
              exact (ih (n - 2) (by omega) (by omega) hu).map_append_suffix [false, true]
private lemma mem_of_append_false_mem_append_map {L₁ L₂ : List (List Bool)} {w : List Bool}
    (h : w ++ [false] ∈ L₁.map (· ++ [false]) ++ L₂.map (· ++ [false, true])) : w ∈ L₁ := by
  rcases List.mem_append.mp h with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨v, hv, heq⟩; exact (List.append_inj_left' heq rfl) ▸ hv
  · rcases List.mem_map.mp h2 with ⟨v, _, heq⟩; exact False.elim (append_ft_ne_append_f v w heq)

/-- **Proposition 3.5 (set equality)**: For $k \ge 1$ and $n \ge 2k - 1$,
$\textit{GenF}(n,k) = \{\alpha_{n,k}^i \mid 0 \le i \le n - 2k + 1\}$. -/
theorem genF_eq_image_alphaFib {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n + 1) :
    genF n k = (Finset.range (n + 2 - 2 * k)).image (alphaFib n k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    ext α; rw [mem_image]; constructor
    · intro hα_gen; have hα := (mem_genF_iff.mp hα_gen).1; rcases eq_or_lt_of_le hn with heq | hgt
      · obtain rfl : n = 2 * k - 1 := by omega
        rw [fibWeightWords_two_odd_singleton hk, mem_singleton] at hα
        exact ⟨0, mem_range.mpr (by omega), (alphaFib_two_mul_sub_one_zero hk).trans hα.symm⟩
      · by_cases hγ : α = gammaFib n k
        · subst hγ
          exact ⟨n + 1 - 2 * k, mem_range.mpr (by omega), alphaFib_last_eq_gammaFib hk (by omega)⟩
        · rcases eq_or_lt_of_le hk with rfl | hk2
          · rcases eq_alphaFib_one (by omega) hα with ⟨i, hi, rfl⟩
            exact ⟨i, mem_range.mpr (by omega), rfl⟩
          · rcases mem_fibWeightWords_suffix_cases hk (by omega) hα with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
            · rcases exists_alphaFib_getLast? hk (by omega) hu
                (fun _ hug => getLast?_greedyFib_eq_gammaFib (by omega) hu hug) with
                ⟨i', hi', hlast₁⟩
              have hlast₂ := ((theorem_3_2_combined (n - 2)).1 (k - 1) i'
                (by omega) (by omega) (by omega)).2.2
              have hdecomp := greedyFib_append_f_eq hk2 (by omega) hu hi' hlast₁ hlast₂
              have hu_gen : u ∈ genF (n - 1) k := mem_genF_iff.mpr ⟨hu, fun w hw => by
                have hmem := (mem_genF_iff.mp hα_gen).2 (w ++ [false])
                  ((append_false_mem_fibWeightWords_iff (by omega) (mem_fibWeightWords.mp hw).1).mpr
                  hw); rw [hdecomp] at hmem; exact mem_of_append_false_mem_append_map hmem⟩
              rw [ih (n - 1) (by omega) (by omega), mem_image] at hu_gen
              rcases hu_gen with ⟨i, hi, rfl⟩; rw [mem_range] at hi; refine ⟨i, ?_, ?_⟩
              · exact mem_range.mpr (by omega)
              · exact (alphaFib_append_false (by omega) (by omega)).symm
            · exfalso; have hug : u ≠ gammaFib (n - 2) (k - 1) := fun h =>
                hγ (h ▸ gammaFib_append_false_true hk (by omega))
              have hdecomp := greedyFib_append_ft_eq hk2 (by omega) hu
                (getLast?_greedyFib_eq_gammaFib (by omega) hu hug); have hmem := (mem_genF_iff.mp
                hα_gen).2 (alphaFib n k 0) (alphaFib_mem_fibWeightWords hk hn (by omega))
              rw [hdecomp, ← alphaFib_append_false (by omega) (by omega), List.mem_map] at hmem
              rcases hmem with ⟨v, _, heq⟩; exact append_ft_ne_append_f v _ heq
    · rintro ⟨i, hi, rfl⟩; rw [mem_range] at hi; rcases eq_or_lt_of_le hn with heq | hgt
      · obtain rfl : n = 2 * k - 1 := by omega
        obtain rfl : i = 0 := by omega
        exact (alphaFib_odd_mem_genF hk).1
      · rcases lt_or_eq_of_le (by omega : i ≤ n + 1 - 2 * k) with hlt | rfl
        · exact (theorem_3_2_part1 hk (by omega) (by omega)).1
        · rw [alphaFib_last_eq_gammaFib hk (by omega)]; exact (theorem_3_2_part2 hk (by omega)).1

/-- **Proposition 3.5 (cardinality)**: For $k \ge 1$ and $n \ge 2k - 1$,
$|\textit{GenF}(n,k)| = n - 2k + 2$. -/
theorem card_genF {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n + 1) :
    (genF n k).card = n + 2 - 2 * k := by
  rw [genF_eq_image_alphaFib hk hn, card_image_of_injective _ (alphaFib_injective n k), card_range]

end Papers.arxiv_2406_16405
