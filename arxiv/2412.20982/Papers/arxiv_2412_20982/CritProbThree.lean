module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs
public import Papers.arxiv_2412_20982.CritProbTwo
public import Papers.arxiv_2412_20982.TriangleCases
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Moments.Variance

/-!
# Critical Probability for the 3-Neighbor Process and `r ≥ 4` Obstruction on `Q_{n,k}`

This module establishes the asymptotic critical probability for 3-neighbor bootstrap percolation on
the generalized Hamming cube $Q_{n,k}$ ($k \ge 2$) and the counterexample to pairwise-distance
characterizations for $r \ge 4$, proved under standard Lean axioms:

* `Papers.arxiv_2412_20982.thm_critProb_three_k_two`: tight threshold bounds
  $\omega(n)^{-1} 2^{-n/3} n^{-2} \le p_c(Q_{n,2}, 3) \le \omega(n) 2^{-n/3} n^{-2}$ for
  $k = 2$ (Lemma `\label{thm:k=2}`).
* `Papers.arxiv_2412_20982.thm_critProb_three_ge_three`: tight threshold bounds
  $\omega(n)^{-1} 2^{-n/3} n^{-k} \le p_c(Q_{n,k}, 3) \le \omega(n) 2^{-n/3} n^{-k}$ for
  $k \ge 3$.
* `Papers.arxiv_2412_20982.thm_critProb_three`: unified 3-neighbor threshold lemma for all
  $k \ge 2$ (Lemma `\label{thm: k>=2}`).
* `Papers.arxiv_2412_20982.exists_good_tuple_not_isNeighborPercolating_of_four_le`: for
  $r \ge 4$ and $r k \le n$ ($k \ge 1$), construction of an $r$-element subset of $Q_{n,k}$ with
  all pairwise Hamming distances at most $2k$ that fails to $r$-percolate.

## Source correspondence

Corresponds to Lemma `\label{thm:k=2}` and its remark (`main.tex`,
L703–763), Lemma `\label{thm: k>=2}` (L1026–1081), and the unnumbered `r ≥ 4` non-percolation
lemma (L1178–1197) of `arXiv:2412.20982v4` ("Bootstrap percolation on a generalized Hamming cube",
Fengxing Zhu).

## Formalization notes

None (in `\eqref{eq:p2k}` of Lemma `\label{thm:k=2}`, $p_c(Q_{n,k}, 3)$ is a display typo for
$p_c(Q_{n,2}, 3)$, as confirmed by the lemma heading and following remark).
-/

public section

namespace Papers.arxiv_2412_20982

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Topology

/-! ### Counting good triples for 3-neighbor percolation -/

/-- Finset of 3-element vertex subsets in `Fin n → Bool` with all pairwise Hamming distances at
most `2 * k`. -/
noncomputable def goodTriples (n k : ℕ) : Finset (Finset (Fin n → Bool)) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Bool)).powersetCard 3).filter fun T ↦
    ∀ x ∈ T, ∀ y ∈ T, hammingDist x y ≤ 2 * k

/-- Definitional expansion of `goodTriples`. -/
theorem goodTriples_def (n k : ℕ) :
    goodTriples n k =
      ((Finset.univ : Finset (Fin n → Bool)).powersetCard 3).filter fun T ↦
        ∀ x ∈ T, ∀ y ∈ T, hammingDist x y ≤ 2 * k := by
  ext T; classical simp [goodTriples]

/-- Every member of `goodTriples n k` has cardinality `3`. -/
theorem card_eq_three_of_mem_goodTriples {n k : ℕ} {T : Finset (Fin n → Bool)}
    (hT : T ∈ goodTriples n k) : T.card = 3 := by
  classical
  simp only [goodTriples, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
  exact hT.1

/-- Pairwise Hamming distance bound for elements of `T ∈ goodTriples n k`. -/
theorem hammingDist_le_of_mem_goodTriples {n k : ℕ} {T : Finset (Fin n → Bool)}
    (hT : T ∈ goodTriples n k) {x y : Fin n → Bool} (hx : x ∈ T) (hy : y ∈ T) :
    hammingDist x y ≤ 2 * k := by
  classical
  simp only [goodTriples, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
  exact hT.2 x hx y hy

/-- Three pairwise distinct vertices with pairwise Hamming distances at most `2 * k` form an
element of `goodTriples n k`. -/
theorem triple_mem_goodTriples {n k : ℕ} {x₁ x₂ x₃ : Fin n → Bool}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hd12 : hammingDist x₁ x₂ ≤ 2 * k) (hd13 : hammingDist x₁ x₃ ≤ 2 * k)
    (hd23 : hammingDist x₂ x₃ ≤ 2 * k) :
    ({x₁, x₂, x₃} : Finset (Fin n → Bool)) ∈ goodTriples n k := by
  classical
  simp only [goodTriples, mem_filter, mem_powersetCard, subset_univ, true_and]
  have hcard : ({x₁, x₂, x₃} : Finset (Fin n → Bool)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
  refine ⟨hcard, fun u hu v hv ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | simp | exact hd12 | exact hd13 | exact hd23 | rwa [hammingDist_comm]

/-- Bitwise flip of `x` on the coordinate indices in `D`. -/
def flipMask {n : ℕ} (x : Fin n → Bool) (D : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ if i ∈ D then !x i else x i

/-- Definitional expansion of `flipMask`. -/
theorem flipMask_def {n : ℕ} (x : Fin n → Bool) (D : Finset (Fin n)) :
    flipMask x D = fun i ↦ if i ∈ D then !x i else x i := by
  unfold flipMask; rfl

/-- Coordinate evaluation of `flipMask`. -/
@[simp]
theorem flipMask_apply {n : ℕ} (x : Fin n → Bool) (D : Finset (Fin n)) (i : Fin n) :
    flipMask x D i = if i ∈ D then !x i else x i := by
  rw [flipMask_def]

private lemma filter_flipMask_ne {n : ℕ} (x : Fin n → Bool) (D : Finset (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ flipMask x D i ≠ x i) = D := by
  ext i
  by_cases hi : i ∈ D <;> simp [hi]

/-- Hamming distance from `x` to `flipMask x D` equals `D.card`. -/
theorem hammingDist_flipMask_left {n : ℕ} (x : Fin n → Bool) (D : Finset (Fin n)) :
    hammingDist x (flipMask x D) = D.card := by
  rw [hammingDist_comm, hammingDist, filter_flipMask_ne]

/-- Hamming distance between `flipMask x D₁` and `flipMask x D₂` equals `(symmDiff D₁ D₂).card`. -/
theorem hammingDist_flipMask_flipMask {n : ℕ} (x : Fin n → Bool)
    (D₁ D₂ : Finset (Fin n)) :
    hammingDist (flipMask x D₁) (flipMask x D₂) = (symmDiff D₁ D₂).card := by
  rw [hammingDist]; congr 1; ext i
  rw [Finset.mem_filter, mem_symmDiff]
  by_cases h1 : i ∈ D₁ <;> by_cases h2 : i ∈ D₂ <;> simp [Finset.mem_univ, h1, h2]

/-- `flipMask x` is injective on coordinate subsets `D : Finset (Fin n)`. -/
theorem flipMask_injective {n : ℕ} (x : Fin n → Bool) :
    Function.Injective (flipMask x) := by
  intro D₁ D₂ h
  have := congrArg (fun f : Fin n → Bool ↦ Finset.univ.filter fun i ↦ f i ≠ x i) h
  simpa only [filter_flipMask_ne] using this

/-- Finset covering all triples in `goodTriples n k` containing `x₁`. -/
noncomputable def goodTriplesCover (n k : ℕ) (x₁ : Fin n → Bool) :
    Finset (Finset (Fin n → Bool)) := by
  classical
  exact (TauCeti.hammingBall x₁ (3 * k)).biUnion fun y ↦
    let S := Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i
    (S.powerset ×ˢ S.powerset).image fun p ↦
      ({x₁, flipMask x₁ p.1, flipMask x₁ p.2} : Finset (Fin n → Bool))

/-- Definitional expansion of `goodTriplesCover`. -/
theorem goodTriplesCover_def (n k : ℕ) (x₁ : Fin n → Bool) :
    goodTriplesCover n k x₁ =
      (TauCeti.hammingBall x₁ (3 * k)).biUnion fun y ↦
        let S := Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i
        (S.powerset ×ˢ S.powerset).image fun p ↦
          ({x₁, flipMask x₁ p.1, flipMask x₁ p.2} : Finset (Fin n → Bool)) := by
  ext T; classical simp [goodTriplesCover]

/-- Every triple `T ∈ goodTriples n k` containing `x₁` lies in `goodTriplesCover n k x₁`. -/
theorem subset_goodTriplesCover {n k : ℕ} {T : Finset (Fin n → Bool)}
    (hT : T ∈ goodTriples n k) {x₁ : Fin n → Bool} (hx₁ : x₁ ∈ T) :
    T ∈ goodTriplesCover n k x₁ := by
  classical
  have hcard := card_eq_three_of_mem_goodTriples hT
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ x₂ x₃ : Fin n → Bool,
      T = {x₁, x₂, x₃} → T ∈ goodTriplesCover n k x₁ := by
    intro x₂ x₃ hT_eq
    have hx₂ : x₂ ∈ T := hT_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hx₃ : x₃ ∈ T := hT_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hd12 : hammingDist x₁ x₂ ≤ 2 * k := hammingDist_le_of_mem_goodTriples hT hx₁ hx₂
    have hd13 : hammingDist x₁ x₃ ≤ 2 * k := hammingDist_le_of_mem_goodTriples hT hx₁ hx₃
    have hd23 : hammingDist x₂ x₃ ≤ 2 * k := hammingDist_le_of_mem_goodTriples hT hx₂ hx₃
    let A₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ x₂ i ≠ x₁ i ∧ x₃ i = x₁ i
    let A₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ x₂ i ≠ x₁ i ∧ x₃ i ≠ x₁ i
    let A₃ : Finset (Fin n) := Finset.univ.filter fun i ↦ x₂ i = x₁ i ∧ x₃ i ≠ x₁ i
    have hdisj12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
      (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have hdisj13 : Disjoint A₁ A₃ := Finset.disjoint_left.mpr fun i h1 h3 ↦
      (mem_filter.mp h1).2.1 (mem_filter.mp h3).2.1
    have hdisj23 : Disjoint A₂ A₃ := Finset.disjoint_left.mpr fun i h2 h3 ↦
      (mem_filter.mp h2).2.1 (mem_filter.mp h3).2.1
    have hc12 : A₁.card + A₂.card ≤ 2 * k := by
      have heq : A₁ ∪ A₂ = Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ x₂ i := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, ne_eq, A₁, A₂]
        cases x₁ i <;> cases x₂ i <;> cases x₃ i <;> decide
      rw [← Finset.card_union_of_disjoint hdisj12, heq]; exact hd12
    have hc23 : A₂.card + A₃.card ≤ 2 * k := by
      have heq : A₂ ∪ A₃ = Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ x₃ i := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, ne_eq, A₂, A₃]
        cases x₁ i <;> cases x₂ i <;> cases x₃ i <;> decide
      rw [← Finset.card_union_of_disjoint hdisj23, heq]; exact hd13
    have hc13 : A₁.card + A₃.card ≤ 2 * k := by
      have heq : A₁ ∪ A₃ = Finset.univ.filter fun i : Fin n ↦ x₂ i ≠ x₃ i := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, ne_eq, A₁, A₃]
        cases x₁ i <;> cases x₂ i <;> cases x₃ i <;> decide
      rw [← Finset.card_union_of_disjoint hdisj13, heq]; exact hd23
    let S : Finset (Fin n) := A₁ ∪ A₂ ∪ A₃
    have hS_eq : S = Finset.univ.filter fun i : Fin n ↦ x₂ i ≠ x₁ i ∨ x₃ i ≠ x₁ i := by
      ext i; simp only [S, mem_union, mem_filter, mem_univ, true_and, ne_eq, A₁, A₂, A₃]
      cases x₁ i <;> cases x₂ i <;> cases x₃ i <;> decide
    have hS_card : S.card ≤ 3 * k := by
      have h12_3 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
      rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint hdisj12]; omega
    let y : Fin n → Bool := flipMask x₁ S
    have hy_ball : y ∈ TauCeti.hammingBall x₁ (3 * k) := by
      rw [TauCeti.mem_hammingBall, hammingDist_flipMask_left]; exact hS_card
    have hy_filt : (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i) = S :=
      filter_flipMask_ne x₁ S
    let D₂ : Finset (Fin n) := Finset.univ.filter fun i ↦ x₂ i ≠ x₁ i
    let D₃ : Finset (Fin n) := Finset.univ.filter fun i ↦ x₃ i ≠ x₁ i
    have hD₂ : D₂ ∈ S.powerset := by
      rw [mem_powerset, hS_eq]
      exact fun i hi ↦ mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hi).2⟩
    have hD₃ : D₃ ∈ S.powerset := by
      rw [mem_powerset, hS_eq]
      exact fun i hi ↦ mem_filter.mpr ⟨mem_univ _, Or.inr (mem_filter.mp hi).2⟩
    have hx₂_eq : flipMask x₁ D₂ = x₂ := by
      ext i; simp only [flipMask_apply, mem_filter, mem_univ, true_and, ne_eq, D₂]
      cases x₁ i <;> cases x₂ i <;> decide
    have hx₃_eq : flipMask x₁ D₃ = x₃ := by
      ext i; simp only [flipMask_apply, mem_filter, mem_univ, true_and, ne_eq, D₃]
      cases x₁ i <;> cases x₃ i <;> decide
    simp only [goodTriplesCover, mem_biUnion, mem_image, mem_product]
    exact ⟨y, hy_ball, (D₂, D₃), ⟨hy_filt ▸ hD₂, hy_filt ▸ hD₃⟩, by rw [hx₂_eq, hx₃_eq, ← hT_eq]⟩
  have hx₁' : x₁ ∈ ({a, b, c} : Finset (Fin n → Bool)) := hTeq ▸ hx₁
  simp only [mem_insert, mem_singleton] at hx₁'
  rcases hx₁' with rfl | rfl | rfl
  · exact hmem b c hTeq
  · exact hmem a c (by rw [hTeq]; ext z; simp only [mem_insert, mem_singleton]; tauto)
  · exact hmem a b (by rw [hTeq]; ext z; simp only [mem_insert, mem_singleton]; tauto)

/-- Upper bound on `(goodTriplesCover n k x₁).card` for `1 ≤ n`. -/
theorem card_goodTriplesCover_le {n k : ℕ} (hn : 1 ≤ n) (x₁ : Fin n → Bool) :
    (goodTriplesCover n k x₁).card ≤ (3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k) := by
  classical
  have h1 : (goodTriplesCover n k x₁).card ≤
      ∑ y ∈ TauCeti.hammingBall x₁ (3 * k),
        ((Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset ×ˢ
          (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset).card := by
    calc
      (goodTriplesCover n k x₁).card
          ≤ ∑ y ∈ TauCeti.hammingBall x₁ (3 * k),
              (((Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset ×ˢ
                (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset).image fun p ↦
                ({x₁, flipMask x₁ p.1, flipMask x₁ p.2} : Finset (Fin n → Bool))).card :=
        Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun y _ ↦ Finset.card_image_le
  have hterm : ∀ y ∈ TauCeti.hammingBall x₁ (3 * k),
      ((Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset ×ˢ
        (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset).card ≤ 4 ^ (3 * k) := by
    intro y hy
    rw [Finset.card_product, Finset.card_powerset]
    have hfilt_card : (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).card ≤ 3 * k := by
      have hd : hammingDist x₁ y ≤ 3 * k := TauCeti.mem_hammingBall.mp hy
      rwa [hammingDist_comm, hammingDist] at hd
    have hpow : 2 ^ (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).card ≤ 2 ^ (3 * k) :=
      Nat.pow_le_pow_right (by omega) hfilt_card
    calc
      2 ^ (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).card *
          2 ^ (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).card
          ≤ 2 ^ (3 * k) * 2 ^ (3 * k) := Nat.mul_le_mul hpow hpow
      _ = 4 ^ (3 * k) := by rw [← Nat.mul_pow]
  have h2 : ∑ y ∈ TauCeti.hammingBall x₁ (3 * k),
      ((Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset ×ˢ
        (Finset.univ.filter fun i : Fin n ↦ y i ≠ x₁ i).powerset).card ≤
      TauCeti.hammingBallVolume 2 n (3 * k) * 4 ^ (3 * k) := by
    calc
      _ ≤ ∑ _y ∈ TauCeti.hammingBall x₁ (3 * k), 4 ^ (3 * k) := Finset.sum_le_sum hterm
      _ = (TauCeti.hammingBall x₁ (3 * k)).card * 4 ^ (3 * k) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ = TauCeti.hammingBallVolume 2 n (3 * k) * 4 ^ (3 * k) := by
        rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin]
  have h3 : TauCeti.hammingBallVolume 2 n (3 * k) * 4 ^ (3 * k) ≤
      (3 * k + 1) * n ^ (3 * k) * 4 ^ (3 * k) :=
    Nat.mul_le_mul_right _ (hammingBallVolume_two_le hn)
  exact h1.trans (h2.trans (h3.trans_eq (by ring)))

/-- Upper bound on `(goodTriples n k).card` for `1 ≤ n`. -/
theorem card_goodTriples_le {n k : ℕ} (hn : 1 ≤ n) :
    (goodTriples n k).card ≤ 2 ^ n * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k)) := by
  classical
  let U : Finset (Finset (Fin n → Bool)) :=
    (Finset.univ : Finset (Fin n → Bool)).biUnion (goodTriplesCover n k)
  have hsub : goodTriples n k ⊆ U := by
    intro T hT
    have hcard := card_eq_three_of_mem_goodTriples hT
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact Finset.mem_biUnion.mpr ⟨x₁, mem_univ x₁, subset_goodTriplesCover hT hx₁⟩
  calc
    (goodTriples n k).card ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ x₁ : Fin n → Bool, (goodTriplesCover n k x₁).card := Finset.card_biUnion_le
    _ ≤ ∑ _x₁ : Fin n → Bool, (3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k) :=
      Finset.sum_le_sum fun x₁ _ ↦ card_goodTriplesCover_le hn x₁
    _ = 2 ^ n * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k)) := by
      simp [Finset.sum_const, Fintype.card_pi, smul_eq_mul]

private lemma card_goodTriples_inter_one_le {n k : ℕ} (hn : 1 ≤ n)
    {T₁ : Finset (Fin n → Bool)} (hT₁ : T₁ ∈ goodTriples n k) :
    ((goodTriples n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 1).card ≤
      3 * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k)) := by
  classical
  let U : Finset (Finset (Fin n → Bool)) := T₁.biUnion (goodTriplesCover n k)
  have hsub : (goodTriples n k).filter (fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 1) ⊆ U := by
    intro T₂ hT₂
    simp only [mem_filter] at hT₂
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (T₁ ∩ T₂).card)
    rw [mem_inter] at hx₁
    exact Finset.mem_biUnion.mpr ⟨x₁, hx₁.1, subset_goodTriplesCover hT₂.1 hx₁.2⟩
  calc
    ((goodTriples n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 1).card ≤ U.card :=
      Finset.card_le_card hsub
    _ ≤ ∑ x₁ ∈ T₁, (goodTriplesCover n k x₁).card := Finset.card_biUnion_le
    _ ≤ ∑ _x₁ ∈ T₁, (3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k) :=
      Finset.sum_le_sum fun x₁ _ ↦ card_goodTriplesCover_le hn x₁
    _ = 3 * ((3 * k + 1) * 4 ^ (3 * k) * n ^ (3 * k)) := by
      rw [Finset.sum_const, card_eq_three_of_mem_goodTriples hT₁, smul_eq_mul]

private lemma card_goodTriples_inter_two_le {n k : ℕ} (hn : 1 ≤ n)
    {T₁ : Finset (Fin n → Bool)} (hT₁ : T₁ ∈ goodTriples n k) :
    ((goodTriples n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2).card ≤
      9 * ((2 * k + 1) * n ^ (2 * k)) := by
  classical
  let U : Finset (Finset (Fin n → Bool)) :=
    (T₁ ×ˢ T₁).biUnion fun p ↦
      (TauCeti.hammingBall p.1 (2 * k)).image fun w ↦ ({p.1, p.2, w} : Finset (Fin n → Bool))
  have hsub : (goodTriples n k).filter (fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2) ⊆ U := by
    intro T₂ hT₂
    simp only [mem_filter] at hT₂
    have hgt : 1 < (T₁ ∩ T₂).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
    rw [mem_inter] at hu hv
    have hT₂_card : T₂.card = 3 := card_eq_three_of_mem_goodTriples hT₂.1
    have hsub_uv : {u, v} ⊆ T₂ := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu.2
      · exact hv.2
    have hsdiff_card : (T₂ \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_uv, hT₂_card, Finset.card_pair huv]
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (T₂ \ {u, v}).card)
    rw [Finset.mem_sdiff, mem_insert, mem_singleton] at hw_mem
    have hwu : w ≠ u := fun h ↦ hw_mem.2 (Or.inl h)
    have hwv : w ≠ v := fun h ↦ hw_mem.2 (Or.inr h)
    have hw_ball : w ∈ TauCeti.hammingBall u (2 * k) :=
      TauCeti.mem_hammingBall.mpr (hammingDist_le_of_mem_goodTriples hT₂.1 hu.2 hw_mem.1)
    have hTeq : ({u, v, w} : Finset (Fin n → Bool)) = T₂ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hu.2
        · exact hv.2
        · exact hw_mem.1
      · have hc : ({u, v, w} : Finset (Fin n → Bool)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
          simp [huv, hwu.symm]
        rw [hc, hT₂_card]
    exact Finset.mem_biUnion.mpr ⟨(u, v), mem_product.mpr ⟨hu.1, hv.1⟩,
      Finset.mem_image.mpr ⟨w, hw_ball, hTeq⟩⟩
  calc
    ((goodTriples n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2).card ≤ U.card :=
      Finset.card_le_card hsub
    _ ≤ ∑ p ∈ T₁ ×ˢ T₁,
        ((TauCeti.hammingBall p.1 (2 * k)).image fun w ↦
          ({p.1, p.2, w} : Finset (Fin n → Bool))).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ T₁ ×ˢ T₁, (TauCeti.hammingBall p.1 (2 * k)).card :=
      Finset.sum_le_sum fun p _ ↦ Finset.card_image_le
    _ = ∑ _p ∈ T₁ ×ˢ T₁, TauCeti.hammingBallVolume 2 n (2 * k) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin]
    _ = 9 * TauCeti.hammingBallVolume 2 n (2 * k) := by
      rw [Finset.sum_const, Finset.card_product, card_eq_three_of_mem_goodTriples hT₁, smul_eq_mul]
    _ ≤ 9 * ((2 * k + 1) * n ^ (2 * k)) :=
      Nat.mul_le_mul_left _ (hammingBallVolume_two_le hn)

private lemma choose_ge_div_pow_factorial {n m k : ℕ} (hmn : 2 * m + 2 * k ≤ n) :
    ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ ((n - m).choose k : ℝ) := by
  have hpow := Nat.pow_le_choose (α := ℝ) k (n - m)
  have hsub_ge : (n : ℝ) / 2 ≤ ((n - m + 1 - k : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n - m + 1 - k) := by omega
    have hreal : (n : ℝ) ≤ 2 * ((n - m + 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_le : ((n : ℝ) / 2) ^ k ≤ ((n - m + 1 - k : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hsub_ge k
  exact (div_le_div_of_nonneg_right hpow_le (by positivity)).trans hpow

private lemma card_goodTriples_ge {n k : ℕ} (hk : 2 ≤ k) (hn : 6 * k ≤ n) :
    ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) /
        (27 * (2 : ℝ) ^ (3 * k) * ((k.factorial : ℝ) ^ 3)) ≤
      ((goodTriples n k).card : ℝ) := by
  classical
  let W := (Finset.univ : Finset (Fin n → Bool)).sigma fun _x₁ ↦
    ((Finset.univ : Finset (Fin n)).powersetCard k).sigma fun A₁ ↦
      ((Finset.univ \ A₁).powersetCard k).sigma fun A₂ ↦
        (Finset.univ \ (A₁ ∪ A₂)).powersetCard k
  have hW_card : W.card = 2 ^ n * (n.choose k * ((n - k).choose k * (n - 2 * k).choose k)) := by
    simp only [W, Finset.card_sigma]
    have hinner1 : ∀ A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ A₂ ∈ (Finset.univ \ A₁).powersetCard k,
          ((Finset.univ \ (A₁ ∪ A₂)).powersetCard k).card) =
        (n - k).choose k * (n - 2 * k).choose k := by
      intro A₁ hA₁
      have hA₁_card : A₁.card = k := (Finset.mem_powersetCard.mp hA₁).2
      have hsub_card : (Finset.univ \ A₁).card = n - k := by
        rw [Finset.card_sdiff_of_subset (subset_univ A₁), Finset.card_univ, Fintype.card_fin,
          hA₁_card]
      have hterm : ∀ A₂ ∈ (Finset.univ \ A₁).powersetCard k,
          ((Finset.univ \ (A₁ ∪ A₂)).powersetCard k).card = (n - 2 * k).choose k := by
        intro A₂ hA₂
        rw [Finset.mem_powersetCard, subset_sdiff] at hA₂
        have hdisj : Disjoint A₁ A₂ := hA₂.1.2.symm
        have hU_card : (A₁ ∪ A₂).card = 2 * k := by
          rw [Finset.card_union_of_disjoint hdisj, hA₁_card, hA₂.2]
          ring
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ _),
          Finset.card_univ, Fintype.card_fin, hU_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hsub_card,
        smul_eq_mul]
    have hinner2 : (∑ A₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ A₂ ∈ (Finset.univ \ A₁).powersetCard k,
          ((Finset.univ \ (A₁ ∪ A₂)).powersetCard k).card) =
        n.choose k * ((n - k).choose k * (n - 2 * k).choose k) := by
      rw [Finset.sum_congr rfl hinner1, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hinner2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
    simp
  let WTy := Σ _ : Fin n → Bool, Σ _ : Finset (Fin n), Σ _ : Finset (Fin n), Finset (Fin n)
  let toTriple (w : WTy) : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) :=
    (w.1, flipMask w.1 (w.2.1 ∪ w.2.2.1), flipMask w.1 (w.2.2.1 ∪ w.2.2.2))
  let toFinset (w : WTy) : Finset (Fin n → Bool) := let t := toTriple w; {t.1, t.2.1, t.2.2}
  have hmaps : ∀ w ∈ W, toFinset w ∈ goodTriples n k := by
    rintro ⟨x₁, A₁, A₂, A₃⟩ hw
    simp only [W, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      subset_sdiff] at hw
    rcases hw with ⟨⟨_, hA₁c⟩, ⟨⟨_, hA₁₂⟩, hA₂c⟩, ⟨⟨_, hA₁₂₃⟩, hA₃c⟩⟩
    have hdisj12 : Disjoint A₁ A₂ := hA₁₂.symm
    have hdisj13 : Disjoint A₁ A₃ := (Finset.disjoint_union_left.mp hA₁₂₃.symm).1
    have hdisj23 : Disjoint A₂ A₃ := (Finset.disjoint_union_left.mp hA₁₂₃.symm).2
    have h12_card : (A₁ ∪ A₂).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hdisj12, hA₁c, hA₂c]; ring
    have h23_card : (A₂ ∪ A₃).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hdisj23, hA₂c, hA₃c]; ring
    have hsymm : symmDiff (A₁ ∪ A₂) (A₂ ∪ A₃) = A₁ ∪ A₃ := by
      ext i; simp only [mem_symmDiff, mem_union]
      have h12i : i ∈ A₁ → i ∉ A₂ := fun h ↦ Finset.disjoint_left.mp hdisj12 h
      have h13i : i ∈ A₁ → i ∉ A₃ := fun h ↦ Finset.disjoint_left.mp hdisj13 h
      have h23i : i ∈ A₂ → i ∉ A₃ := fun h ↦ Finset.disjoint_left.mp hdisj23 h
      tauto
    have h13_card : (A₁ ∪ A₃).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hdisj13, hA₁c, hA₃c]; ring
    have hd12 : hammingDist x₁ (flipMask x₁ (A₁ ∪ A₂)) = 2 * k := by
      rw [hammingDist_flipMask_left, h12_card]
    have hd13 : hammingDist x₁ (flipMask x₁ (A₂ ∪ A₃)) = 2 * k := by
      rw [hammingDist_flipMask_left, h23_card]
    have hd23 : hammingDist (flipMask x₁ (A₁ ∪ A₂)) (flipMask x₁ (A₂ ∪ A₃)) = 2 * k := by
      rw [hammingDist_flipMask_flipMask, hsymm, h13_card]
    have hne12 : x₁ ≠ flipMask x₁ (A₁ ∪ A₂) := fun h ↦ by rw [← h, hammingDist_self] at hd12; omega
    have hne13 : x₁ ≠ flipMask x₁ (A₂ ∪ A₃) := fun h ↦ by rw [← h, hammingDist_self] at hd13; omega
    have hne23 : flipMask x₁ (A₁ ∪ A₂) ≠ flipMask x₁ (A₂ ∪ A₃) :=
      fun h ↦ by rw [h, hammingDist_self] at hd23; omega
    exact triple_mem_goodTriples hne12 hne13 hne23 hd12.le hd13.le hd23.le
  have hinj : Set.InjOn toTriple (W : Set _) := by
    rintro ⟨x₁, A₁, A₂, A₃⟩ hw ⟨x₁', A₁', A₂', A₃'⟩ hw' heq
    simp only [toTriple, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, h12eq, h23eq⟩
    change (⟨x₁, ⟨A₁, ⟨A₂, A₃⟩⟩⟩ : Σ _ : Fin n → Bool,
        Σ _ : Finset (Fin n), Σ _ : Finset (Fin n), Finset (Fin n)) ∈ W at hw
    change (⟨x₁, ⟨A₁', ⟨A₂', A₃'⟩⟩⟩ : Σ _ : Fin n → Bool,
        Σ _ : Finset (Fin n), Σ _ : Finset (Fin n), Finset (Fin n)) ∈ W at hw'
    simp only [W, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      subset_sdiff] at hw hw'
    have hdisj12 : Disjoint A₁ A₂ := hw.2.1.1.2.symm
    have hdisj13 : Disjoint A₁ A₃ := (Finset.disjoint_union_left.mp hw.2.2.1.2.symm).1
    have hdisj23 : Disjoint A₂ A₃ := (Finset.disjoint_union_left.mp hw.2.2.1.2.symm).2
    have hdisj12' : Disjoint A₁' A₂' := hw'.2.1.1.2.symm
    have hdisj13' : Disjoint A₁' A₃' := (Finset.disjoint_union_left.mp hw'.2.2.1.2.symm).1
    have hdisj23' : Disjoint A₂' A₃' := (Finset.disjoint_union_left.mp hw'.2.2.1.2.symm).2
    have hU12 : A₁ ∪ A₂ = A₁' ∪ A₂' := flipMask_injective x₁ h12eq
    have hU23 : A₂ ∪ A₃ = A₂' ∪ A₃' := flipMask_injective x₁ h23eq
    have hA₂_eq : A₂ = A₂' := by
      have h1 : (A₁ ∪ A₂) ∩ (A₂ ∪ A₃) = A₂ := by
        ext i; have hi13 : i ∈ A₁ → i ∉ A₃ := fun h ↦ Finset.disjoint_left.mp hdisj13 h
        simp only [mem_inter, mem_union]; tauto
      have h2 : (A₁' ∪ A₂') ∩ (A₂' ∪ A₃') = A₂' := by
        ext i; have hi13' : i ∈ A₁' → i ∉ A₃' := fun h ↦ Finset.disjoint_left.mp hdisj13' h
        simp only [mem_inter, mem_union]; tauto
      rw [← h1, ← h2, hU12, hU23]
    have hA₁_eq : A₁ = A₁' := by
      have h1 : (A₁ ∪ A₂) \ A₂ = A₁ := by
        ext i; have hi12 : i ∈ A₁ → i ∉ A₂ := fun h ↦ Finset.disjoint_left.mp hdisj12 h
        simp only [Finset.mem_sdiff, mem_union]; tauto
      have h2 : (A₁' ∪ A₂') \ A₂' = A₁' := by
        ext i; have hi12' : i ∈ A₁' → i ∉ A₂' := fun h ↦ Finset.disjoint_left.mp hdisj12' h
        simp only [Finset.mem_sdiff, mem_union]; tauto
      rw [← h1, ← h2, hU12, hA₂_eq]
    have hA₃_eq : A₃ = A₃' := by
      have h1 : (A₂ ∪ A₃) \ A₂ = A₃ := by
        ext i; have hi23 : i ∈ A₂ → i ∉ A₃ := fun h ↦ Finset.disjoint_left.mp hdisj23 h
        simp only [Finset.mem_sdiff, mem_union]; tauto
      have h2 : (A₂' ∪ A₃') \ A₂' = A₃' := by
        ext i; have hi23' : i ∈ A₂' → i ∉ A₃' := fun h ↦ Finset.disjoint_left.mp hdisj23' h
        simp only [Finset.mem_sdiff, mem_union]; tauto
      rw [← h1, ← h2, hU23, hA₂_eq]
    subst hA₁_eq hA₂_eq hA₃_eq; rfl
  have hfib : ∀ T ∈ goodTriples n k, #{w ∈ W | toFinset w = T} ≤ 27 := by
    intro T hT
    have hcard_prod : (T ×ˢ (T ×ˢ T)).card = 27 := by
      simp [Finset.card_product, card_eq_three_of_mem_goodTriples hT]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn toTriple ?_ (hinj.mono (Finset.filter_subset _ _))
    intro w hw
    rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_product, mem_product]
    have ht1 : (toTriple w).1 ∈ T := hw.2 ▸ mem_insert_self _ _
    have ht2 : (toTriple w).2.1 ∈ T := hw.2 ▸ mem_insert_of_mem (mem_insert_self _ _)
    have ht3 : (toTriple w).2.2 ∈ T :=
      hw.2 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact ⟨ht1, ht2, ht3⟩
  have hW_le : W.card ≤ 27 * (goodTriples n k).card := by
    calc
      W.card = ∑ T ∈ goodTriples n k, #{w ∈ W | toFinset w = T} :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _T ∈ goodTriples n k, 27 := Finset.sum_le_sum fun T hT ↦ hfib T hT
      _ = 27 * (goodTriples n k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hc0 : ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) := by
    simpa using choose_ge_div_pow_factorial (n := n) (m := 0) (k := k) (by omega)
  have hc1 : ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ ((n - k).choose k : ℝ) :=
    choose_ge_div_pow_factorial (n := n) (m := k) (k := k) (by omega)
  have hc2 : ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ ((n - 2 * k).choose k : ℝ) :=
    choose_ge_div_pow_factorial (n := n) (m := 2 * k) (k := k) (by omega)
  have hprod_ge : (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ^ 3 ≤
      (n.choose k : ℝ) * ((n - k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) := by
    have hnn : 0 ≤ ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by positivity
    have h12 : (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) *
        (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ≤
        (n.choose k : ℝ) * ((n - k).choose k : ℝ) := mul_le_mul hc0 hc1 hnn (by positivity)
    calc
      (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ^ 3
          = (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) *
              (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) *
              (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ (n.choose k : ℝ) * ((n - k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) :=
        mul_le_mul h12 hc2 hnn (by positivity)
  have hW_real : (2 ^ n : ℝ) * (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ^ 3 ≤
      27 * ((goodTriples n k).card : ℝ) := by
    have h1 : (W.card : ℝ) ≤ 27 * ((goodTriples n k).card : ℝ) := by exact_mod_cast hW_le
    rw [hW_card] at h1; push_cast at h1; rw [← mul_assoc (n.choose k : ℝ)] at h1
    exact (mul_le_mul_of_nonneg_left hprod_ge (by positivity)).trans h1
  have hdiv : ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) /
      (27 * (2 : ℝ) ^ (3 * k) * ((k.factorial : ℝ) ^ 3)) =
      ((2 ^ n : ℝ) * (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ^ 3) / 27 := by
    rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k 3]; ring
  rw [hdiv]; linarith

/-! ### Moment bounds and asymptotic limits for 3-neighbor percolation -/

/-- Number of good triples in `goodTriples n k` whose vertices are all initially infected
under `ω`. -/
noncomputable def goodTripleCount (n k : ℕ) (ω : (Fin n → Bool) → Bool) : ℕ := by
  classical
  exact ∑ T ∈ goodTriples n k, if ω ∈ subsetInfectedEvent T then 1 else 0

/-- Definitional expansion of `goodTripleCount`. -/
theorem goodTripleCount_def (n k : ℕ) (ω : (Fin n → Bool) → Bool) :
    goodTripleCount n k ω =
      ∑ T ∈ goodTriples n k,
        (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℕ) ω := by
  classical
  unfold goodTripleCount
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : ω ∈ subsetInfectedEvent T <;> simp [h]

/-- Real-cast expansion of `goodTripleCount n k ω` as a sum of event indicators. -/
theorem goodTripleCount_cast_eq {n k : ℕ} (ω : (Fin n → Bool) → Bool) :
    (goodTripleCount n k ω : ℝ) =
      ∑ T ∈ goodTriples n k,
        (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℝ) ω := by
  classical
  simp only [goodTripleCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : ω ∈ subsetInfectedEvent T <;> simp [h]

/-- Characterization of `goodTripleCount n k ω = 0` as non-percolation given `hchar`. -/
theorem goodTripleCount_eq_zero_iff_of_char {n k : ℕ}
    (hchar : ∀ {A₀ : Finset (Fin n → Bool)},
      (qnkGraph n k).IsNeighborPercolating 3 A₀ ↔
        ∃ x₁ ∈ A₀, ∃ x₂ ∈ A₀, ∃ x₃ ∈ A₀,
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
          hammingDist x₁ x₂ ≤ 2 * k ∧ hammingDist x₁ x₃ ≤ 2 * k ∧
          hammingDist x₂ x₃ ≤ 2 * k)
    (ω : (Fin n → Bool) → Bool) :
    goodTripleCount n k ω = 0 ↔ ω ∉ percolationEvent n k 3 := by
  classical
  rw [mem_percolationEvent, hchar]
  simp only [goodTripleCount, Finset.sum_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false]
  constructor
  · rintro h ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23, hd12, hd13, hd23⟩
    refine h {x₁, x₂, x₃} (triple_mem_goodTriples h12 h13 h23 hd12 hd13 hd23) ?_
    rw [mem_subsetInfectedEvent]
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact mem_infectedSet.mp (by assumption)
  · intro hno T hT hωT
    have hcard := card_eq_three_of_mem_goodTriples hT
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [mem_subsetInfectedEvent] at hωT
    have hx₁ : x₁ ∈ infectedSet ω := mem_infectedSet.mpr (hωT x₁ (mem_insert_self _ _))
    have hx₂ : x₂ ∈ infectedSet ω :=
      mem_infectedSet.mpr (hωT x₂ (mem_insert_of_mem (mem_insert_self _ _)))
    have hx₃ : x₃ ∈ infectedSet ω :=
      mem_infectedSet.mpr (hωT x₃ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    have hd12 : hammingDist x₁ x₂ ≤ 2 * k :=
      hammingDist_le_of_mem_goodTriples hT (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _))
    have hd13 : hammingDist x₁ x₃ ≤ 2 * k :=
      hammingDist_le_of_mem_goodTriples hT (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hd23 : hammingDist x₂ x₃ ≤ 2 * k :=
      hammingDist_le_of_mem_goodTriples hT (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    exact hno ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23, hd12, hd13, hd23⟩

/-- Square-integrability of `goodTripleCount n k` under `bernoulliHomMeasure`. -/
theorem memLp_goodTripleCount (n k : ℕ) (p : unitInterval) :
    MemLp (fun ω ↦ (goodTripleCount n k ω : ℝ)) 2 (bernoulliHomMeasure (Fin n → Bool) p) := by
  simp_rw [goodTripleCount_cast_eq]
  exact memLp_finsetSum (goodTriples n k) fun T _ ↦
    (memLp_const (μ := bernoulliHomMeasure (Fin n → Bool) p) (p := 2) (1 : ℝ)).indicator
      (measurableSet_configEvent _).nullMeasurableSet

/-- Expectation of `goodTripleCount n k` under `bernoulliHomMeasure`. -/
theorem integral_goodTripleCount (n k : ℕ) (p : unitInterval) :
    ∫ ω, (goodTripleCount n k ω : ℝ) ∂bernoulliHomMeasure (Fin n → Bool) p =
      ((goodTriples n k).card : ℝ) * (p : ℝ) ^ 3 := by
  simp_rw [goodTripleCount_cast_eq]
  rw [ProbabilityTheory.integral_sum_indicator_one _ (goodTriples n k)
    (fun T ↦ subsetInfectedEvent T) (fun _ _ ↦ measurableSet_configEvent _)]
  have hsum : ∑ T ∈ goodTriples n k,
      (bernoulliHomMeasure (Fin n → Bool) p).real (subsetInfectedEvent T) =
      ∑ _T ∈ goodTriples n k, (p : ℝ) ^ 3 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_three_of_mem_goodTriples hT]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- Upper bound on the variance of `goodTripleCount n k` under `bernoulliHomMeasure`. -/
theorem variance_goodTripleCount_le {n k : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    Var[fun ω ↦ (goodTripleCount n k ω : ℝ); bernoulliHomMeasure (Fin n → Bool) p] ≤
      ((goodTriples n k).card : ℝ) * (p : ℝ) ^ 3 +
        ((goodTriples n k).card : ℝ) *
          (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k))) * (p : ℝ) ^ 5 +
        ((goodTriples n k).card : ℝ) * (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) *
          (p : ℝ) ^ 4 := by
  classical
  let μ := bernoulliHomMeasure (Fin n → Bool) p
  have hvar := ProbabilityTheory.variance_sum_indicator_one_le (P := μ) (goodTriples n k)
    (A := fun T ↦ subsetInfectedEvent T) (fun _ _ ↦ measurableSet_configEvent _)
  have hfunc : (fun ω ↦ (goodTripleCount n k ω : ℝ)) =
      fun ω ↦ ∑ T ∈ goodTriples n k,
        (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℝ) ω :=
    funext goodTripleCount_cast_eq
  change Var[fun ω ↦ (goodTripleCount n k ω : ℝ); μ] ≤ _
  rw [hfunc]
  refine hvar.trans ?_
  have hdiag : ∑ T ∈ goodTriples n k, μ.real (subsetInfectedEvent T) =
      ((goodTriples n k).card : ℝ) * (p : ℝ) ^ 3 := by
    have hcongr : ∑ T ∈ goodTriples n k, μ.real (subsetInfectedEvent T) =
        ∑ _T ∈ goodTriples n k, (p : ℝ) ^ 3 := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_three_of_mem_goodTriples hT]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  let C₁ : ℝ := 3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k))
  let C₂ : ℝ := 9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))
  have hoff : ∑ T₁ ∈ goodTriples n k, ∑ T₂ ∈ goodTriples n k with T₂ ≠ T₁,
      (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
        μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂)) ≤
      ((goodTriples n k).card : ℝ) * C₁ * (p : ℝ) ^ 5 +
        ((goodTriples n k).card : ℝ) * C₂ * (p : ℝ) ^ 4 := by
    have hrow : ∀ T₁ ∈ goodTriples n k,
        ∑ T₂ ∈ goodTriples n k with T₂ ≠ T₁,
          (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
            μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂)) ≤
          C₁ * (p : ℝ) ^ 5 + C₂ * (p : ℝ) ^ 4 := by
      intro T₁ hT₁
      have hterm : ∀ T₂ ∈ (goodTriples n k).filter (· ≠ T₁),
          μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
            μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂) ≤
            (if (T₁ ∩ T₂).card = 1 then (p : ℝ) ^ 5 else 0) +
              (if (T₁ ∩ T₂).card = 2 then (p : ℝ) ^ 4 else 0) := by
        intro T₂ hT₂
        simp only [mem_filter] at hT₂
        have h1 : T₁.card = 3 := card_eq_three_of_mem_goodTriples hT₁
        have h2 : T₂.card = 3 := card_eq_three_of_mem_goodTriples hT₂.1
        rw [subsetInfectedEvent_inter, bernoulliHomMeasure_real_subsetInfectedEvent,
          bernoulliHomMeasure_real_subsetInfectedEvent,
          bernoulliHomMeasure_real_subsetInfectedEvent, h1, h2]
        have hinter_le : (T₁ ∩ T₂).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq h1
        have hinter_ne3 : (T₁ ∩ T₂).card ≠ 3 := by
          intro heq3
          have heq1 : T₁ ∩ T₂ = T₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have heq2 : T₁ ∩ T₂ = T₂ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hT₂.2 (heq2.symm.trans heq1)
        have hunion : (T₁ ∪ T₂).card + (T₁ ∩ T₂).card = 6 := by
          have := Finset.card_union_add_card_inter T₁ T₂; omega
        rcases Nat.lt_trichotomy (T₁ ∩ T₂).card 1 with h0 | h1_eq | h2_eq
        · have h0_eq : (T₁ ∩ T₂).card = 0 := by omega
          have hu6 : (T₁ ∪ T₂).card = 6 := by omega
          simp [h0_eq, hu6]; ring_nf; exact le_rfl
        · have hu5 : (T₁ ∪ T₂).card = 5 := by omega
          simp only [h1_eq, ↓reduceIte, show (1 : ℕ) ≠ 2 by omega, add_zero, hu5]
          linarith [pow_nonneg p.2.1 6]
        · have h2_eq' : (T₁ ∩ T₂).card = 2 := by omega
          have hu4 : (T₁ ∪ T₂).card = 4 := by omega
          simp only [h2_eq', show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, zero_add, hu4]
          linarith [pow_nonneg p.2.1 6]
      have hs1 : ∑ T₂ ∈ (goodTriples n k).filter (· ≠ T₁),
            (if (T₁ ∩ T₂).card = 1 then (p : ℝ) ^ 5 else 0) ≤ C₁ * (p : ℝ) ^ 5 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
        have hcard : (((goodTriples n k).filter
            fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 1).card : ℝ) ≤ C₁ := by
          dsimp only [C₁]
          exact_mod_cast card_goodTriples_inter_one_le hn hT₁
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg p.2.1 5)
      have hs2 : ∑ T₂ ∈ (goodTriples n k).filter (· ≠ T₁),
            (if (T₁ ∩ T₂).card = 2 then (p : ℝ) ^ 4 else 0) ≤ C₂ * (p : ℝ) ^ 4 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
        have hcard : (((goodTriples n k).filter
            fun T₂ ↦ T₂ ≠ T₁ ∧ (T₁ ∩ T₂).card = 2).card : ℝ) ≤ C₂ := by
          dsimp only [C₂]
          exact_mod_cast card_goodTriples_inter_two_le hn hT₁
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg p.2.1 4)
      calc
        ∑ T₂ ∈ (goodTriples n k).filter (· ≠ T₁),
            (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
              μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂))
            ≤ ∑ T₂ ∈ (goodTriples n k).filter (· ≠ T₁),
                ((if (T₁ ∩ T₂).card = 1 then (p : ℝ) ^ 5 else 0) +
                  (if (T₁ ∩ T₂).card = 2 then (p : ℝ) ^ 4 else 0)) :=
          Finset.sum_le_sum hterm
        _ = (∑ T₂ ∈ (goodTriples n k).filter (· ≠ T₁),
              if (T₁ ∩ T₂).card = 1 then (p : ℝ) ^ 5 else 0) +
            (∑ T₂ ∈ (goodTriples n k).filter (· ≠ T₁),
              if (T₁ ∩ T₂).card = 2 then (p : ℝ) ^ 4 else 0) :=
          Finset.sum_add_distrib
        _ ≤ C₁ * (p : ℝ) ^ 5 + C₂ * (p : ℝ) ^ 4 := add_le_add hs1 hs2
    calc
      ∑ T₁ ∈ goodTriples n k, ∑ T₂ ∈ goodTriples n k with T₂ ≠ T₁,
          (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
            μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂))
          ≤ ∑ _T₁ ∈ goodTriples n k, (C₁ * (p : ℝ) ^ 5 + C₂ * (p : ℝ) ^ 4) :=
        Finset.sum_le_sum hrow
      _ = ((goodTriples n k).card : ℝ) * C₁ * (p : ℝ) ^ 5 +
            ((goodTriples n k).card : ℝ) * C₂ * (p : ℝ) ^ 4 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hdiag]
  refine (add_le_add le_rfl (le_trans (le_of_eq ?_) hoff)).trans_eq (by ring)
  exact Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_congr (by ext T₂; simp) fun _ _ ↦ rfl

/-- Union bound for 3-neighbor percolation probability in terms of `(goodTriples n k).card`
given the good-triple percolation characterization `hchar`. -/
theorem percolationProb_three_le_card_mul_cube {n k : ℕ}
    (hchar : ∀ {A₀ : Finset (Fin n → Bool)},
      (qnkGraph n k).IsNeighborPercolating 3 A₀ ↔
        ∃ x₁ ∈ A₀, ∃ x₂ ∈ A₀, ∃ x₃ ∈ A₀,
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
          hammingDist x₁ x₂ ≤ 2 * k ∧ hammingDist x₁ x₃ ≤ 2 * k ∧
          hammingDist x₂ x₃ ≤ 2 * k)
    (p : unitInterval) :
    percolationProb n k 3 p ≤ ((goodTriples n k).card : ℝ) * (p : ℝ) ^ 3 := by
  classical
  rw [percolationProb_def]
  let μ := bernoulliHomMeasure (Fin n → Bool) p
  have hsub : percolationEvent n k 3 ⊆ ⋃ T ∈ goodTriples n k, subsetInfectedEvent T := by
    intro ω hω
    have hne0 : goodTripleCount n k ω ≠ 0 := by
      intro h0
      exact (goodTripleCount_eq_zero_iff_of_char hchar ω).mp h0 hω
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have h0 : goodTripleCount n k ω = 0 := by
      simp only [goodTripleCount, Finset.sum_eq_zero_iff, ite_eq_right_iff, one_ne_zero,
        imp_false]
      exact hnot
    exact hne0 h0
  have hmono : μ.real (percolationEvent n k 3) ≤
      μ.real (⋃ T ∈ goodTriples n k, subsetInfectedEvent T) :=
    MeasureTheory.measureReal_mono hsub (measure_ne_top μ _)
  have hunion : μ.real (⋃ T ∈ goodTriples n k, subsetInfectedEvent T) ≤
      ∑ T ∈ goodTriples n k, μ.real (subsetInfectedEvent T) :=
    MeasureTheory.measureReal_biUnion_finset_le (goodTriples n k) _
  have hsum : ∑ T ∈ goodTriples n k, μ.real (subsetInfectedEvent T) =
      ((goodTriples n k).card : ℝ) * (p : ℝ) ^ 3 := by
    have hcongr : ∑ T ∈ goodTriples n k, μ.real (subsetInfectedEvent T) =
        ∑ _T ∈ goodTriples n k, (p : ℝ) ^ 3 := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_three_of_mem_goodTriples hT]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  exact hmono.trans (hunion.trans_eq hsum)

/-- Cancellation identity `(2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 3 = 1`. -/
theorem rpow_neg_third_cube_mul_two_pow {n : ℕ} :
    (2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 3 = 1 := by
  have h1 : ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 3 = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num
  rw [h1, ← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]; simp

/-- Cancellation identity `(n : ℝ) ^ (3 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 3 = 1` for `1 ≤ n`. -/
theorem rpow_neg_k_cube_mul_pow {n k : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (3 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 3 = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ((n : ℝ) ^ (-(k : ℝ))) ^ 3 = (n : ℝ) ^ (-(3 * k : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(k : ℝ))) 3, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  rw [h1, ← Real.rpow_natCast (n : ℝ) (3 * k), ← Real.rpow_add hn_pos]; simp

private lemma tendsto_two_pow_mul_rpow_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (c * (n : ℝ)) * (n : ℝ) ^ (-(k : ℝ))) atTop atTop := by
  let r : ℝ := (2 : ℝ) ^ (-c)
  have hr0 : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hc)
  have hlim0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k hr0.le hr1
  have hlim_pos : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨hlim0, tendsto_principal.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hn) k) (pow_pos hr0 n)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ k * r ^ n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hlim_pos
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn : r ^ n = (2 : ℝ) ^ (-(c * (n : ℝ))) := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c)) n, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [hrn, mul_inv, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_neg hn_pos.le,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]

private lemma tendsto_min_atTop {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  tendsto_atTop.mpr fun b ↦
    ((tendsto_atTop.mp hf b).and (tendsto_atTop.mp hg b)).mono fun _ h ↦ le_min h.1 h.2

private lemma critProb_three_of_char {k : ℕ} (hk : 2 ≤ k)
    (hchar : ∀ {n : ℕ}, 2 ≤ n → ∀ {A₀ : Finset (Fin n → Bool)},
      (qnkGraph n k).IsNeighborPercolating 3 A₀ ↔
        ∃ x₁ ∈ A₀, ∃ x₂ ∈ A₀, ∃ x₃ ∈ A₀,
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
          hammingDist x₁ x₂ ≤ 2 * k ∧ hammingDist x₁ x₃ ≤ 2 * k ∧
          hammingDist x₂ x₃ ≤ 2 * k)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop,
      (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) ≤ critProb n k 3 ∧
      critProb n k 3 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by
  have hω_gt1 : ∀ᶠ n in atTop, 1 < ω n := hω.eventually (eventually_gt_atTop 1)
  have hω_pos : ∀ᶠ n in atTop, 0 < ω n := hω.eventually (eventually_gt_atTop 0)
  have hlower : ∀ᶠ n in atTop,
      (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) ≤ critProb n k 3 := by
    let C_up : ℝ := (3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k)
    have hdiv_tend : Tendsto (fun n : ℕ ↦ C_up / (ω n) ^ 3) atTop (nhds 0) := by
      have hcu : Tendsto (fun n : ℕ ↦ (ω n) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hω
      simpa using tendsto_const_nhds.div_atTop hcu
    have hsmall : ∀ᶠ n in atTop, C_up / (ω n) ^ 3 ≤ 1 / 2 :=
      hdiv_tend.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 2, hω_gt1, hsmall] with n hn hω1 hsm
    have hn1 : 1 ≤ n := by omega
    let p₁Val : ℝ := (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))
    have hp₁_pos : 0 < p₁Val := by
      have h1 : 0 < 1 / ω n := div_pos zero_lt_one (by linarith)
      have h2 : 0 < (2 : ℝ) ^ (-(n : ℝ) / 3) := Real.rpow_pos_of_pos zero_lt_two _
      have h3 : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
      positivity
    have hp₁_lt1 : p₁Val < 1 := by
      have h1 : 1 / ω n < 1 := (div_lt_one (by linarith)).mpr hω1
      have h2 : (2 : ℝ) ^ (-(n : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h3 : (n : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hp3 : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
      calc
        p₁Val = (1 / ω n) * ((2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) := by ring
        _ ≤ (1 / ω n) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (mul_le_of_le_one_left hp3.le h2).trans h3
        _ < 1 := by simpa using h1
    let p₁ : unitInterval := ⟨p₁Val, hp₁_pos.le, hp₁_lt1.le⟩
    have hprob : percolationProb n k 3 p₁ ≤ 1 / 2 := by
      have h1 := percolationProb_three_le_card_mul_cube (hchar hn) p₁
      have hcard : ((goodTriples n k).card : ℝ) ≤
          (2 ^ n : ℝ) * (C_up * (n : ℝ) ^ (3 * k)) := by
        dsimp only [C_up]
        exact_mod_cast card_goodTriples_le (k := k) hn1
      have hcalc : (2 ^ n : ℝ) * (C_up * (n : ℝ) ^ (3 * k)) * p₁Val ^ 3 =
          C_up / (ω n) ^ 3 := by
        dsimp only [p₁Val]
        calc
          (2 ^ n : ℝ) * (C_up * (n : ℝ) ^ (3 * k)) *
              ((1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) ^ 3
              = C_up / (ω n) ^ 3 *
                  ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 3) *
                  ((n : ℝ) ^ (3 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 3) := by ring
          _ = C_up / (ω n) ^ 3 := by
            rw [rpow_neg_third_cube_mul_two_pow, rpow_neg_k_cube_mul_pow hn1, mul_one, mul_one]
      have hmul := mul_le_mul_of_nonneg_right hcard (pow_nonneg hp₁_pos.le 3)
      exact h1.trans (hmul.trans (hcalc ▸ hsm))
    exact le_critProb_of_percolationProb_le hp₁_pos hp₁_lt1 hprob
  have hupper : ∀ᶠ n in atTop,
      critProb n k 3 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by
    let p₂Val : ℕ → ℝ := fun n ↦
      max 0 (min (1 / 2 : ℝ) (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))))
    have hp₂_mem : ∀ n, p₂Val n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨le_max_left _ _, max_le zero_le_one ((min_le_left _ _).trans (by norm_num))⟩
    let p₂ : ℕ → unitInterval := fun n ↦ ⟨p₂Val n, hp₂_mem n⟩
    let μ : ∀ n, Measure ((Fin n → Bool) → Bool) :=
      fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p₂ n)
    let X : ∀ n, ((Fin n → Bool) → Bool) → ℕ := fun n ↦ goodTripleCount n k
    have hLp : ∀ n, MemLp (fun x ↦ (X n x : ℝ)) 2 (μ n) := fun n ↦ memLp_goodTripleCount n k (p₂ n)
    let c_k : ℝ := (27 * (2 : ℝ) ^ (3 * k) * ((k.factorial : ℝ) ^ 3))⁻¹
    have hc_k : 0 < c_k := by positivity
    have hcube_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (p₂ n : ℝ) ^ 3)
        atTop atTop := by
      have hleft : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) * (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k))
          atTop atTop := by
        have h2n : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ)) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        have hnk : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 * k)) atTop atTop :=
          (tendsto_pow_atTop (by omega : 3 * k ≠ 0)).comp tendsto_natCast_atTop_atTop
        have hprod := h2n.atTop_mul_atTop₀ hnk
        simpa only [mul_assoc] using hprod.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8)
      have hright : Tendsto (fun n : ℕ ↦ (ω n) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hω
      refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop hleft hright)
      filter_upwards [eventually_ge_atTop 1, hω_pos] with n hn hωn
      have harg_nn : 0 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by positivity
      have hp₂_eq : (p₂ n : ℝ) =
          min (1 / 2 : ℝ) (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :=
        max_eq_right (le_min (by norm_num) harg_nn)
      rw [hp₂_eq]
      rcases le_total (1 / 2 : ℝ)
          (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) with hmin | hmin
      · rw [min_eq_left hmin]
        refine (min_le_left _ _).trans_eq ?_
        ring
      · rw [min_eq_right hmin]
        refine (min_le_right _ _).trans_eq ?_
        calc
          (ω n) ^ 3 = (ω n) ^ 3 * ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 3) *
              ((n : ℝ) ^ (3 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 3) := by
            rw [rpow_neg_third_cube_mul_two_pow, rpow_neg_k_cube_mul_pow hn, mul_one, mul_one]
          _ = (2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) *
              (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) ^ 3 := by ring
    have hmean : Tendsto (fun n ↦ ∫ x, (X n x : ℝ) ∂μ n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hcube_tend.const_mul_atTop hc_k)
      filter_upwards [eventually_ge_atTop (6 * k)] with n hn
      rw [integral_goodTripleCount]
      have hcard := card_goodTriples_ge hk hn
      have hdiv_eq : ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) /
          (27 * (2 : ℝ) ^ (3 * k) * ((k.factorial : ℝ) ^ 3)) =
          c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) := by dsimp only [c_k]; ring
      rw [hdiv_eq] at hcard
      calc
        c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (p₂ n : ℝ) ^ 3)
            = c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) * (p₂ n : ℝ) ^ 3 := by ring
        _ ≤ ((goodTriples n k).card : ℝ) * (p₂ n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hcard (pow_nonneg (p₂ n).2.1 3)
    have hlin_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (p₂ n : ℝ)) atTop atTop := by
      have hleft : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (2 ^ n : ℝ)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
      have hright : Tendsto (fun n : ℕ ↦
          ω n * ((2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (-(k : ℝ)))) atTop atTop :=
        hω.atTop_mul_atTop₀ (tendsto_two_pow_mul_rpow_neg (by norm_num : (0 : ℝ) < 2 / 3) k)
      refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop hleft hright)
      filter_upwards [eventually_ge_atTop 1, hω_pos] with n hn hωn
      have harg_nn : 0 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by positivity
      have hp₂_eq : (p₂ n : ℝ) =
          min (1 / 2 : ℝ) (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :=
        max_eq_right (le_min (by norm_num) harg_nn)
      rw [hp₂_eq]
      rcases le_total (1 / 2 : ℝ)
          (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) with hmin | hmin
      · rw [min_eq_left hmin]
        refine (min_le_left _ _).trans_eq (by ring)
      · rw [min_eq_right hmin]
        refine (min_le_right _ _).trans_eq ?_
        have h2pow : (2 ^ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 3) =
            (2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) := by
          rw [← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]; congr 1; ring
        calc
          ω n * ((2 : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (-(k : ℝ)))
              = ω n * (((2 ^ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 3)) * (n : ℝ) ^ (-(k : ℝ))) := by
            rw [h2pow]
          _ = (2 ^ n : ℝ) * (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) := by ring
    have hsq_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (n : ℝ) ^ k * (p₂ n : ℝ) ^ 2)
        atTop atTop := by
      have hleft : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (2 ^ n : ℝ) * (n : ℝ) ^ k)
          atTop atTop := by
        have h2n : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ)) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        have hnk : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k) atTop atTop :=
          (tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_natCast_atTop_atTop
        have hprod := h2n.atTop_mul_atTop₀ hnk
        simpa only [mul_assoc] using hprod.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      have hright : Tendsto (fun n : ℕ ↦
          (ω n) ^ 2 * ((2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (-(k : ℝ))))
          atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hω).atTop_mul_atTop₀
          (tendsto_two_pow_mul_rpow_neg (by norm_num : (0 : ℝ) < 1 / 3) k)
      refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop hleft hright)
      filter_upwards [eventually_ge_atTop 1, hω_pos] with n hn hωn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have harg_nn : 0 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by positivity
      have hp₂_eq : (p₂ n : ℝ) =
          min (1 / 2 : ℝ) (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :=
        max_eq_right (le_min (by norm_num) harg_nn)
      rw [hp₂_eq]
      rcases le_total (1 / 2 : ℝ)
          (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) with hmin | hmin
      · rw [min_eq_left hmin]
        refine (min_le_left _ _).trans_eq (by ring)
      · rw [min_eq_right hmin]
        refine (min_le_right _ _).trans_eq ?_
        have h2pow : (2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 2 =
            (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ)) := by
          have hsq : ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 2 = (2 : ℝ) ^ (-(n : ℝ) / 3 * 2) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 3)) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [hsq, ← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]; congr 1; ring
        have hnpow : (n : ℝ) ^ k * ((n : ℝ) ^ (-(k : ℝ))) ^ 2 = (n : ℝ) ^ (-(k : ℝ)) := by
          have hsq : ((n : ℝ) ^ (-(k : ℝ))) ^ 2 = (n : ℝ) ^ (-(k : ℝ) * 2) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-(k : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
            norm_num
          rw [hsq, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn_pos]; congr 1; ring
        calc
          (ω n) ^ 2 * ((2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ)) * (n : ℝ) ^ (-(k : ℝ)))
              = (ω n) ^ 2 *
                  (((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 3)) ^ 2) *
                    ((n : ℝ) ^ k * ((n : ℝ) ^ (-(k : ℝ))) ^ 2)) := by
            rw [h2pow, hnpow]
          _ = (2 ^ n : ℝ) * (n : ℝ) ^ k *
              (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) ^ 2 := by ring
    have hvar : (fun n ↦ Var[fun x ↦ (X n x : ℝ); μ n]) =o[atTop]
        fun n ↦ (∫ x, (X n x : ℝ) ∂μ n) ^ 2 := by
      let C₁ : ℝ := 3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k)) / c_k
      let C₂ : ℝ := 9 * (2 * k + 1 : ℝ) / c_k
      have hmean_pos : ∀ᶠ n in atTop, 0 < ∫ x, (X n x : ℝ) ∂μ n :=
        hmean.eventually (eventually_gt_atTop 0)
      have hbound_tend : Tendsto (fun n : ℕ ↦
          (∫ x, (X n x : ℝ) ∂μ n)⁻¹ +
            C₁ / ((2 ^ n : ℝ) * (p₂ n : ℝ)) +
            C₂ / ((2 ^ n : ℝ) * (n : ℝ) ^ k * (p₂ n : ℝ) ^ 2)) atTop (nhds 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ (∫ x, (X n x : ℝ) ∂μ n)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hmean
        have h1 : Tendsto (fun n : ℕ ↦ C₁ / ((2 ^ n : ℝ) * (p₂ n : ℝ))) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hlin_tend
        have h2 : Tendsto (fun n : ℕ ↦
            C₂ / ((2 ^ n : ℝ) * (n : ℝ) ^ k * (p₂ n : ℝ) ^ 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hsq_tend
        simpa using (h0.add h1).add h2
      have hratio_tend : Tendsto (fun n : ℕ ↦
          Var[fun x ↦ (X n x : ℝ); μ n] / (∫ x, (X n x : ℝ) ∂μ n) ^ 2) atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
          (Eventually.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
        filter_upwards [eventually_ge_atTop (max 2 (6 * k)), hω_pos, hmean_pos] with
            n hn hωn hm_pos
        have hn1 : 1 ≤ n := by omega
        have hn6k : 6 * k ≤ n := le_trans (le_max_right _ _) hn
        have hp₂_pos : 0 < (p₂ n : ℝ) := by
          have harg : 0 < ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by
            have h2 := Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) / 3)
            have h3 := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) (-(k : ℝ))
            positivity
          have hmin_pos : 0 < min (1 / 2 : ℝ)
              (ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ))) :=
            lt_min (by norm_num) harg
          exact lt_of_lt_of_le hmin_pos (le_max_right _ _)
        have hvar_le : Var[fun x ↦ (X n x : ℝ); μ n] ≤
            (∫ x, (X n x : ℝ) ∂μ n) +
              (∫ x, (X n x : ℝ) ∂μ n) *
                (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
                  (p₂ n : ℝ) ^ 2) +
              (∫ x, (X n x : ℝ) ∂μ n) *
                (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ)) := by
          have hv := variance_goodTripleCount_le (k := k) hn1 (p₂ n)
          have hint : ((goodTriples n k).card : ℝ) * (p₂ n : ℝ) ^ 3 =
              ∫ x, (X n x : ℝ) ∂μ n :=
            (integral_goodTripleCount n k (p₂ n)).symm
          calc
            Var[fun x ↦ (X n x : ℝ); μ n] ≤
                ((goodTriples n k).card : ℝ) * (p₂ n : ℝ) ^ 3 +
                  ((goodTriples n k).card : ℝ) *
                    (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k))) *
                    (p₂ n : ℝ) ^ 5 +
                  ((goodTriples n k).card : ℝ) * (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) *
                    (p₂ n : ℝ) ^ 4 := hv
            _ = (((goodTriples n k).card : ℝ) * (p₂ n : ℝ) ^ 3) +
                  (((goodTriples n k).card : ℝ) * (p₂ n : ℝ) ^ 3) *
                    (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
                      (p₂ n : ℝ) ^ 2) +
                  (((goodTriples n k).card : ℝ) * (p₂ n : ℝ) ^ 3) *
                    (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ)) := by ring
            _ = _ := by rw [hint]
        have hcard := card_goodTriples_ge hk hn6k
        have hdiv_eq : ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) /
            (27 * (2 : ℝ) ^ (3 * k) * ((k.factorial : ℝ) ^ 3)) =
            c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) := by dsimp only [c_k]; ring
        rw [hdiv_eq] at hcard
        have hm_ge : c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (p₂ n : ℝ) ^ 3) ≤
            ∫ x, (X n x : ℝ) ∂μ n := by
          rw [integral_goodTripleCount]
          calc
            c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (p₂ n : ℝ) ^ 3)
                = c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k)) * (p₂ n : ℝ) ^ 3 := by ring
            _ ≤ ((goodTriples n k).card : ℝ) * (p₂ n : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hcard (pow_nonneg hp₂_pos.le 3)
        have hden_pos : 0 < c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (p₂ n : ℝ) ^ 3) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          positivity
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hterm1 : (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
              (p₂ n : ℝ) ^ 2) / (∫ x, (X n x : ℝ) ∂μ n) ≤
            C₁ / ((2 ^ n : ℝ) * (p₂ n : ℝ)) := by
          calc
            (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) * (p₂ n : ℝ) ^ 2) /
                (∫ x, (X n x : ℝ) ∂μ n)
                ≤ (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
                    (p₂ n : ℝ) ^ 2) /
                    (c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (p₂ n : ℝ) ^ 3)) :=
                  div_le_div_of_nonneg_left (by positivity) hden_pos hm_ge
            _ = C₁ / ((2 ^ n : ℝ) * (p₂ n : ℝ)) := by
              dsimp only [C₁]; field_simp [hc_k.ne', hn_ne, hp₂_pos.ne']
        have hterm2 : (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ)) /
              (∫ x, (X n x : ℝ) ∂μ n) ≤
            C₂ / ((2 ^ n : ℝ) * (n : ℝ) ^ k * (p₂ n : ℝ) ^ 2) := by
          calc
            (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ)) /
                (∫ x, (X n x : ℝ) ∂μ n)
                ≤ (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ)) /
                    (c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (3 * k) * (p₂ n : ℝ) ^ 3)) :=
                  div_le_div_of_nonneg_left (by positivity) hden_pos hm_ge
            _ = C₂ / ((2 ^ n : ℝ) * (n : ℝ) ^ k * (p₂ n : ℝ) ^ 2) := by
              dsimp only [C₂]
              have hkpow : (n : ℝ) ^ (3 * k) = (n : ℝ) ^ (2 * k) * (n : ℝ) ^ k := by
                rw [← pow_add]; congr 1; omega
              rw [hkpow]; field_simp [hc_k.ne', hn_ne, hp₂_pos.ne']
        have hstep1 : Var[fun x ↦ (X n x : ℝ); μ n] / (∫ x, (X n x : ℝ) ∂μ n) ^ 2 ≤
            (∫ x, (X n x : ℝ) ∂μ n)⁻¹ +
              (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
                (p₂ n : ℝ) ^ 2) / (∫ x, (X n x : ℝ) ∂μ n) +
              (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ)) /
                (∫ x, (X n x : ℝ) ∂μ n) := by
          have hsplit : ((∫ x, (X n x : ℝ) ∂μ n) +
                (∫ x, (X n x : ℝ) ∂μ n) *
                  (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
                    (p₂ n : ℝ) ^ 2) +
                (∫ x, (X n x : ℝ) ∂μ n) *
                  (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ))) /
                (∫ x, (X n x : ℝ) ∂μ n) ^ 2 =
              (∫ x, (X n x : ℝ) ∂μ n)⁻¹ +
                (3 * ((3 * k + 1 : ℝ) * (4 : ℝ) ^ (3 * k) * (n : ℝ) ^ (3 * k)) *
                  (p₂ n : ℝ) ^ 2) / (∫ x, (X n x : ℝ) ∂μ n) +
                (9 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ)) /
                  (∫ x, (X n x : ℝ) ∂μ n) := by
            field_simp [hm_pos.ne']
          rw [← hsplit]
          exact div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
        exact hstep1.trans (add_le_add (add_le_add le_rfl hterm1) hterm2)
      refine Asymptotics.isLittleO_of_tendsto' ?_ hratio_tend
      filter_upwards [hmean_pos] with n hm_pos hsq0
      exact False.elim ((pow_pos hm_pos 2).ne' hsq0)
    have hsec := (second_moment_asymptotic μ X hLp hmean hvar).1
    have hperc_tend : Tendsto (fun n ↦ percolationProb n k 3 (p₂ n)) atTop (nhds 1) := by
      have hcongr : (fun n ↦ percolationProb n k 3 (p₂ n)) =ᶠ[atTop]
          fun n ↦ 1 - (μ n).real {x | X n x = 0} := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hcompl : {x | X n x = 0} = (percolationEvent n k 3)ᶜ := by
          ext ω
          exact goodTripleCount_eq_zero_iff_of_char (hchar hn) ω
        rw [percolationProb_def, hcompl,
          probReal_compl_eq_one_sub (measurableSet_percolationEvent n k 3)]
        ring
      have hlim : Tendsto (fun n ↦ 1 - (μ n).real {x | X n x = 0}) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsec
      exact hlim.congr' hcongr.symm
    have hgt_half : ∀ᶠ n in atTop, 1 / 2 < percolationProb n k 3 (p₂ n) :=
      hperc_tend.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hgt_half, hω_pos] with n hprob hωn
    have hle_p₂ : critProb n k 3 ≤ (p₂ n : ℝ) :=
      critProb_le_of_lt_percolationProb (by norm_num) hprob
    have harg_nn : 0 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by positivity
    have hp₂_le : (p₂ n : ℝ) ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by
      change p₂Val n ≤ _
      dsimp only [p₂Val]
      exact max_le harg_nn (min_le_right _ _)
    exact hle_p₂.trans hp₂_le
  exact hlower.and hupper

/-! ### Main 3-neighbor critical probability theorems -/

/-- Asymptotic critical probability bounds for $3$-neighbor bootstrap percolation on $Q_{n,2}$:
for any function $\omega(n) \to \infty$,
$$\omega(n)^{-1} 2^{-n/3} n^{-2} \le p_c(Q_{n,2}, 3) \le \omega(n) 2^{-n/3} n^{-2}$$
for all sufficiently large $n$. -/
theorem thm_critProb_three_k_two {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop,
      (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ)) ≤ critProb n 2 3 ∧
      critProb n 2 3 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ)) := by
  simpa using critProb_three_of_char (k := 2) (by omega)
    (fun hn ↦ isNeighborPercolating_three_k_two_iff hn) hω

/-- Asymptotic critical probability bounds for $3$-neighbor bootstrap percolation on $Q_{n,k}$:
for fixed $k \ge 3$ and any function $\omega(n) \to \infty$,
$$\omega(n)^{-1} 2^{-n/3} n^{-k} \le p_c(Q_{n,k}, 3) \le \omega(n) 2^{-n/3} n^{-k}$$
for all sufficiently large $n$. -/
theorem thm_critProb_three_ge_three {k : ℕ} (hk : 3 ≤ k) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop,
      (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) ≤ critProb n k 3 ∧
      critProb n k 3 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) :=
  critProb_three_of_char (by omega) (fun hn ↦ isNeighborPercolating_three_iff hk hn) hω

/-- Asymptotic critical probability bounds for $3$-neighbor bootstrap percolation on $Q_{n,k}$:
for fixed $k \ge 2$ and any function $\omega(n) \to \infty$,
$$\omega(n)^{-1} 2^{-n/3} n^{-k} \le p_c(Q_{n,k}, 3) \le \omega(n) 2^{-n/3} n^{-k}$$
for all sufficiently large $n$. -/
theorem thm_critProb_three {k : ℕ} (hk : 2 ≤ k) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop,
      (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) ≤ critProb n k 3 ∧
      critProb n k 3 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 3) * (n : ℝ) ^ (-(k : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simpa using thm_critProb_three_k_two hω
  · exact thm_critProb_three_ge_three hk3 hω

/-! ### Failure of the pairwise-distance characterization for `r ≥ 4` -/

/-- **Counterexample to pairwise-distance percolation for $r \ge 4$**: for $k \ge 1$, $r \ge 4$,
and $r k \le n$, there exists an $r$-element subset $\mathcal{A}_0 \subseteq Q_{n,k}$ whose
vertices all have pairwise Hamming distance at most $2k$, yet $\mathcal{A}_0$ does not
$r$-percolate on $Q_{n,k}$. -/
theorem exists_good_tuple_not_isNeighborPercolating_of_four_le {n k r : ℕ}
    (hk : 1 ≤ k) (hr : 4 ≤ r) (hrkn : r * k ≤ n) :
    ∃ A₀ : Finset (Fin n → Bool),
      A₀.card = r ∧
      (∀ x ∈ A₀, ∀ y ∈ A₀, hammingDist x y ≤ 2 * k) ∧
      ¬ (qnkGraph n k).IsNeighborPercolating r A₀ := by
  classical
  let xOf : Fin (r - 1) → Fin n → Bool := fun j ↦ intervalVec n (j.1 * k) ((j.1 + 1) * k)
  let A₀ : Finset (Fin n → Bool) := insert (zeroVec n) (Finset.univ.image xOf)
  have hbound : ∀ j : Fin (r - 1), (j.1 + 1) * k ≤ n := fun j ↦ by
    have hj1 : j.1 + 1 ≤ r - 1 := j.2
    have hle1 : (j.1 + 1) * k ≤ (r - 1) * k := Nat.mul_le_mul_right k hj1
    have hle2 : (r - 1) * k ≤ r * k := Nat.mul_le_mul_right k (Nat.sub_le r 1)
    exact hle1.trans (hle2.trans hrkn)
  have hxOf_inj : Function.Injective xOf := by
    intro j₁ j₂ heq
    by_contra hne
    have hj₁_step : j₁.1 * k < (j₁.1 + 1) * k := by nlinarith
    have hj₁_lt : j₁.1 * k < n := hj₁_step.trans_le (hbound j₁)
    have hval := congrFun heq ⟨j₁.1 * k, hj₁_lt⟩
    simp only [xOf, intervalVec_apply] at hval
    have hleft : decide (j₁.1 * k ≤ j₁.1 * k ∧ j₁.1 * k < (j₁.1 + 1) * k) = true :=
      decide_eq_true ⟨le_rfl, hj₁_step⟩
    have hnot : ¬ (j₂.1 * k ≤ j₁.1 * k ∧ j₁.1 * k < (j₂.1 + 1) * k) := by
      have hne_val : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : j₁.1 * k < j₂.1 * k := hj₁_step.trans_le (Nat.mul_le_mul_right k hlt)
        omega
      · have h2 : (j₂.1 + 1) * k ≤ j₁.1 * k := Nat.mul_le_mul_right k hgt
        omega
    have hright : decide (j₂.1 * k ≤ j₁.1 * k ∧ j₁.1 * k < (j₂.1 + 1) * k) = false :=
      decide_eq_false hnot
    rw [hleft, hright] at hval
    exact Bool.noConfusion hval
  have h0_not_mem : zeroVec n ∉ Finset.univ.image xOf := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    have hj_step : j.1 * k < (j.1 + 1) * k := by nlinarith
    have hj_lt : j.1 * k < n := hj_step.trans_le (hbound j)
    have hval := congrFun heq ⟨j.1 * k, hj_lt⟩
    simp only [xOf, intervalVec_apply, zeroVec_apply] at hval
    have hleft : decide (j.1 * k ≤ j.1 * k ∧ j.1 * k < (j.1 + 1) * k) = true :=
      decide_eq_true ⟨le_rfl, hj_step⟩
    rw [hleft] at hval
    exact Bool.noConfusion hval
  have hA₀_card : A₀.card = r := by
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hxOf_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hwt_le : ∀ x ∈ A₀, boolWeight x ≤ k := by
    intro x hx
    simp only [A₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨j, rfl⟩
    · simp [boolWeight_def, zeroVec_apply]
    · rw [boolWeight_intervalVec (hbound j)]
      have heq : (j.1 + 1) * k - j.1 * k = k := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      omega
  have hdist : ∀ x ∈ A₀, ∀ y ∈ A₀, hammingDist x y ≤ 2 * k := by
    intro x hx y hy
    have htri := hammingDist_triangle x (zeroVec n) y
    rw [hammingDist_right_zeroVec, hammingDist_zeroVec] at htri
    exact htri.trans (by linarith [hwt_le x hx, hwt_le y hy])
  have hno_common : ∀ v : Fin n → Bool,
      #{w ∈ A₀ | w ≠ v ∧ hammingDist w v ≤ k} < r := by
    intro v
    by_contra hge
    have hge' : r ≤ #{w ∈ A₀ | w ≠ v ∧ hammingDist w v ≤ k} := by omega
    have hsub_eq : A₀.filter (fun w ↦ w ≠ v ∧ hammingDist w v ≤ k) = A₀ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hA₀_card ▸ hge')
    have hall : ∀ w ∈ A₀, w ≠ v ∧ hammingDist w v ≤ k := fun w hw ↦ by
      have hw' : w ∈ A₀.filter (fun w ↦ w ≠ v ∧ hammingDist w v ≤ k) := by
        rw [hsub_eq]; exact hw
      exact (Finset.mem_filter.mp hw').2
    have h0_adj := hall (zeroVec n) (Finset.mem_insert_self _ _)
    have hwt_pos : 0 < boolWeight v := by
      rw [← hammingDist_zeroVec]
      exact Nat.pos_of_ne_zero (hammingDist_eq_zero.not.mpr h0_adj.1)
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i = true
    have hT_card : T.card = boolWeight v := by rw [boolWeight_def]
    let B : Fin (r - 1) → Finset (Fin n) :=
      fun j ↦ Finset.univ.filter fun i : Fin n ↦ j.1 * k ≤ i.1 ∧ i.1 < (j.1 + 1) * k
    have hB_card : ∀ j : Fin (r - 1), (B j).card = k := fun j ↦ by
      have heq : B j = (Finset.Ico (j.1 * k) ((j.1 + 1) * k)).attachFin
          (fun m hm ↦ (Finset.mem_Ico.mp hm).2.trans_le (hbound j)) := by
        ext ⟨i, hi⟩
        simp [B, Finset.mem_Ico]
      rw [heq, Finset.card_attachFin, Nat.card_Ico, Nat.add_mul, Nat.one_mul,
        Nat.add_sub_cancel_left]
    have hB_disj : Pairwise fun j₁ j₂ : Fin (r - 1) ↦ Disjoint (B j₁) (B j₂) := by
      intro j₁ j₂ hne
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hne_val : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : (j₁.1 + 1) * k ≤ j₂.1 * k := Nat.mul_le_mul_right k hlt; omega
      · have h2 : (j₂.1 + 1) * k ≤ j₁.1 * k := Nat.mul_le_mul_right k hgt; omega
    let a : Fin (r - 1) → ℕ := fun j ↦ (T ∩ B j).card
    have hblock_ineq : ∀ j : Fin (r - 1), boolWeight v ≤ 2 * a j := by
      intro j
      have hj_mem : xOf j ∈ A₀ :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem xOf (Finset.mem_univ j))
      have hj_dist : hammingDist (xOf j) v ≤ k := (hall (xOf j) hj_mem).2
      have hsdiff : (Finset.univ.filter fun i : Fin n ↦ xOf j i ≠ v i) =
          (B j \ T) ∪ (T \ B j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_union,
          Finset.mem_sdiff, T, B, xOf, intervalVec_apply]
        cases hv : v i <;> by_cases hmem : j.1 * k ≤ i.1 ∧ i.1 < (j.1 + 1) * k <;>
          simp [hmem]
      have hdisj_sd : Disjoint (B j \ T) (T \ B j) := Finset.disjoint_left.mpr fun i h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hhd_eq : hammingDist (xOf j) v = (k - a j) + (boolWeight v - a j) := by
        rw [hammingDist, hsdiff, Finset.card_union_of_disjoint hdisj_sd,
          Finset.card_sdiff, Finset.card_sdiff,
          hB_card j, hT_card, Finset.inter_comm (B j) T]
      have ha_le_k : a j ≤ k := (Finset.card_le_card Finset.inter_subset_right).trans_eq (hB_card j)
      have ha_le_wt : a j ≤ boolWeight v :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hT_card
      omega
    have hsum_ge : (r - 1) * boolWeight v ≤ 2 * ∑ j : Fin (r - 1), a j := by
      have h1 : ∑ _j : Fin (r - 1), boolWeight v ≤ ∑ j : Fin (r - 1), 2 * a j :=
        Finset.sum_le_sum fun j _ ↦ hblock_ineq j
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using h1
    have hsum_le : ∑ j : Fin (r - 1), a j ≤ boolWeight v := by
      have hU_sub : (Finset.univ : Finset (Fin (r - 1))).biUnion (fun j ↦ T ∩ B j) ⊆ T := by
        intro i hi
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
        exact (Finset.mem_inter.mp hj).1
      have hU_disj : (Set.univ : Set (Fin (r - 1))).PairwiseDisjoint (fun j ↦ T ∩ B j) :=
        fun j₁ _ j₂ _ hne ↦
          (hB_disj hne).mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard_bi : ((Finset.univ : Finset (Fin (r - 1))).biUnion (fun j ↦ T ∩ B j)).card =
          ∑ j : Fin (r - 1), a j :=
        Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hU_disj trivial trivial hne)
      rw [← hcard_bi, ← hT_card]
      exact Finset.card_le_card hU_sub
    have h3 : 3 * boolWeight v ≤ (r - 1) * boolWeight v :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  let B : Finset (Fin n → Bool) := Finset.univ \ A₀
  have hB : B.Nonempty := by
    have hA_lt : A₀.card < (Finset.univ : Finset (Fin n → Bool)).card := by
      rw [Finset.card_univ, Fintype.card_pi, hA₀_card]
      simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
      have hrn : r ≤ n := (Nat.le_mul_of_pos_right r hk).trans hrkn
      exact hrn.trans_lt Nat.lt_two_pow_self
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hBempty
    have hle := Finset.card_le_card hBempty
    omega
  have hlt : ∀ v ∈ B, #{w ∈ Finset.univ \ B | w ≠ v ∧ hammingDist w v ≤ k} < r := by
    intro v _
    have hsub : ((Finset.univ \ B).filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k) ⊆
        A₀.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
      intro w hw
      rw [mem_filter] at hw ⊢
      have hwA : w ∈ A₀ := by
        by_contra hwn
        exact (mem_sdiff.mp hw.1).2 (mem_sdiff.mpr ⟨mem_univ w, hwn⟩)
      exact ⟨hwA, hw.2⟩
    exact (Finset.card_le_card hsub).trans_lt (hno_common v)
  exact ⟨A₀, hA₀_card, hdist,
    not_isNeighborPercolating_qnk_of_closed_compl hB disjoint_sdiff_self_right hlt⟩

end Papers.arxiv_2412_20982
