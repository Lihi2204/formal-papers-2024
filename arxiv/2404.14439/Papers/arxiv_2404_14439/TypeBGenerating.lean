module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Combinatorics.TypeBStirling.QStirling
public import Papers.arxiv_2404_14439.TypeBSingletonInsertion

/-!
# Type B Partition Generating Functions, Bijections, and Disproofs

This module formalizes the type B generating-function theorems of Section 2 of Amrita Acharyya,
*"Type B Set partitions, an analogue of restricted growth functions"* (`arXiv:2404.14439v1`,
lines 240--253, 296--357, 375--379), under standard Lean axioms:

- Sagan--Swanson generating functions for $\mathrm{inv}$ and $ros_B$ on standard and ordered
  signed set partitions (`StandardSignedPartition.sum_pow_inv`,
  `OrderedSignedPartition.sum_pow_inv`, and `q = 1` cardinality corollaries).
- Acharyya's generating functions for $los_{B'}$ on standard and ordered signed set partitions
  (`StandardSignedPartition.sum_pow_losB'`, `OrderedSignedPartition.sum_pow_losB'`).
- The $lob_B(\rho) = k$ identity on $S_B(\langle n \rangle, k)$ and the pair-swap bijection
  `equivZeroLobB` between $A_k = S_B(\langle n \rangle, k)$ and
  $Z_k = \{\pi \in S_B^o(\langle n \rangle, k) \mid lob_{B'}(\pi) = 0\}$.
- Repaired classical generating functions for the $lob_{B'}$ corollary together with concrete
  counterexamples disproving all three printed $q$-Stirling equations.
- Formal statements of Acharyya's standard-complement $rcb_B$ conjectures, a concrete
  `n = 3, k = 1` disproof of the pointwise conjecture
  (`not_rcbStandardComplementPointwiseConjecture`), and the generating-function conjecture
  `RcbStandardComplementGFConjecture`.

## Main declarations

- `Papers.arxiv_2404_14439.StandardSignedPartition.sum_pow_inv`, `sum_pow_rosB`, `card_eq`,
  `sum_pow_losB'`, `lobB'_eq`, `lobB_eq`, `sum_pow_lobB'`.
- `OrderedSignedPartition.sum_pow_inv`, `sum_pow_rosB`, `card_eq`, `sum_pow_losB'`,
  `swapPairs`, `swapPairsEquiv`, `sum_zeroLobB'_pow`, `sum_pow_lobB'_one`.
- `equivZeroLobB`, `RcbStandardComplementPointwiseConjecture`,
  `not_rcbStandardComplementPointwiseConjecture`, `RcbStandardComplementGFConjecture`.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 240--253,
296--357, 375--379):
- Sagan--Swanson $\mathrm{inv}$ theorems (Theorems 9 and 11, lines 240--242, 251--253):
  `StandardSignedPartition.sum_pow_inv`, `OrderedSignedPartition.sum_pow_inv`.
- $los_{B'}$ theorems (Theorems 14 and 15, lines 296--325): `StandardSignedPartition.sum_pow_losB'`,
  `OrderedSignedPartition.sum_pow_losB'`.
- $A_k \simeq Z_k$ & $lob_B = k$ lemma (Lemma 16, lines 327--348): `equivZeroLobB`,
  `StandardSignedPartition.lobB_eq`.
- $lob_{B'}$ corollary (Corollary 17, lines 350--357): repaired
  `StandardSignedPartition.sum_pow_lobB'`, `OrderedSignedPartition.sum_zeroLobB'_pow`,
  `OrderedSignedPartition.sum_pow_lobB'_one`.
- Conjecture 20 (lines 375--379): `RcbStandardComplementPointwiseConjecture`,
  `not_rcbStandardComplementPointwiseConjecture`, `RcbStandardComplementGFConjecture`.

## Formalization notes

- **Corollary 17 (lines 350--357)**: All three printed equations replace the classical Stirling
  numbers $S_B(n, k)$ and $S_B(n, 1)$ with the $q$-Stirling numbers $S_B[n, k]$ and $S_B[n, 1]$
  (and line 354 uses ordered-partition notation over the sum that equals $S_B(n, k)$ on $Z_k$);
  refuted by `standard_sum_pow_lobB'_ne_qStirling_witness`,
  `ordered_sum_pow_lobB'_ne_qStirling_witness`, `ordered_sum_pow_lobB'_ne_stirling_witness`,
  `zeroLobB'_sum_pow_ne_qStirling_witness`, and `ordered_sum_pow_lobB'_one_ne_qStirling_witness`.
- **Conjecture 20 (lines 375--376, pointwise part)**: Claimed $rcb_B(\mathrm{std}(\pi^c)) =
  ros_B(\pi) + k(k - 1)$ fails at $n = 3, k = 1$ on $0 / \bar{1}\bar{2}3 / 12\bar{3}$
  (`not_rcbStandardComplementPointwiseConjecture`, $2 \ne 1$).
-/

public section

namespace Papers.arxiv_2404_14439

open scoped Finset Polynomial
open OrderedSignedPartition (partner partner_zero partner_odd partner_even partner_partner)

/-! ### 1. Inductive Recurrences and Sagan--Swanson / Acharyya Generating Functions -/

private lemma inv_zero_block_ordered {n : ℕ} (ω : OrderedSignedPartition n 0) : ω.inv = 0 :=
  OrderedSignedPartition.inv_def ω ▸ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hi ↦ by
    have := Finset.mem_Iio.mp hi; omega

private lemma losB'_zero_block_ordered {n : ℕ} (ω : OrderedSignedPartition n 0) : ω.losB' = 0 :=
  OrderedSignedPartition.losB'_def ω ▸ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hi ↦ by
    have := Finset.mem_Ioi.mp hi; omega

private lemma sum_standard_of_rec {A : Type*} [CommSemiring A] (q : A)
    (stat : ∀ {m r}, OrderedSignedPartition m r → ℕ) (c_sing : ℕ → ℕ)
    (c_nonsing : ∀ k, Fin (2 * (k + 1) + 1) → ℕ)
    (hsing : ∀ n k (ρ' : StandardSignedPartition n k),
      stat (insertSingletonPair (Fin.last k) true ρ'.toOrderedSignedPartition) =
        stat ρ'.1 + c_sing k)
    (hnonsing : ∀ n k (r : Fin (2 * (k + 1) + 1)) (ρ' : StandardSignedPartition n (k + 1)),
      stat (insertIntoBlock r ρ'.toOrderedSignedPartition) = stat ρ'.1 + c_nonsing k r)
    (hzero : ∀ n (ω : OrderedSignedPartition n 0), stat ω = 0) (f : ℕ → ℕ → A)
    (hf00 : f 0 0 = 1) (hfn0 : ∀ n, f (n + 1) 0 = 1) (hf0k : ∀ k, f 0 (k + 1) = 0)
    (hfsucc : ∀ n k,
      f (n + 1) (k + 1) = q ^ c_sing k * f n k +
        (∑ r : Fin (2 * (k + 1) + 1), q ^ c_nonsing k r) * f n (k + 1))
    (n k : ℕ) : ∑ ρ : StandardSignedPartition n k, q ^ stat ρ.1 = f n k := by
  have hcol0 : ∀ m, ∑ ρ : StandardSignedPartition m 0, q ^ stat ρ.1 = 1 := fun m ↦ by
    rw [show (Finset.univ : Finset (StandardSignedPartition m 0)) = {standardZeroDefault m} by
      ext ρ; simp [standardZero_eq_default ρ], Finset.sum_singleton, hzero, pow_zero]
  induction n generalizing k with
  | zero => cases k with
    | zero => rw [hcol0, hf00]
    | succ k =>
      have : IsEmpty (StandardSignedPartition 0 (k + 1)) :=
        ⟨fun ρ ↦ (isEmpty_ordered_zero_succ k).false ρ.toOrderedSignedPartition⟩
      simp [hf0k]
  | succ n ih => cases k with
    | zero => rw [hcol0, hfn0]
    | succ k =>
      rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (StandardSignedPartition (n + 1) (k + 1)))
          (fun ρ ↦ IsSingletonTop ρ.toOrderedSignedPartition),
        sum_standard_singletonTop q n k (@stat) (c_sing k) (hsing n k),
        sum_standard_nonSingletonTop q n k (@stat) (c_nonsing k) (hnonsing n k),
        ih k, ih (k + 1), hfsucc]

private lemma sum_ordered_of_rec {A : Type*} [CommSemiring A] (q : A)
    (stat : ∀ {m r}, OrderedSignedPartition m r → ℕ)
    (c_sing : ∀ k, Fin (k + 1) × Bool → ℕ) (c_nonsing : ∀ k, Fin (2 * (k + 1) + 1) → ℕ)
    (hsing : ∀ n k (p : Fin (k + 1) × Bool) (π' : OrderedSignedPartition n k),
      stat (insertSingletonPair p.1 p.2 π') = stat π' + c_sing k p)
    (hnonsing : ∀ n k (r : Fin (2 * (k + 1) + 1)) (π' : OrderedSignedPartition n (k + 1)),
      stat (insertIntoBlock r π') = stat π' + c_nonsing k r)
    (hzero : ∀ n (ω : OrderedSignedPartition n 0), stat ω = 0) (f : ℕ → ℕ → A)
    (hf00 : f 0 0 = 1) (hfn0 : ∀ n, f (n + 1) 0 = 1) (hf0k : ∀ k, f 0 (k + 1) = 0)
    (hfsucc : ∀ n k,
      f (n + 1) (k + 1) = (∑ p : Fin (k + 1) × Bool, q ^ c_sing k p) * f n k +
        (∑ r : Fin (2 * (k + 1) + 1), q ^ c_nonsing k r) * f n (k + 1))
    (n k : ℕ) : ∑ ω : OrderedSignedPartition n k, q ^ stat ω = f n k := by
  have hcol0 : ∀ m, ∑ ω : OrderedSignedPartition m 0, q ^ stat ω = 1 := fun m ↦ by
    rw [show (Finset.univ : Finset (OrderedSignedPartition m 0)) = {orderedZeroDefault m} by
      ext ω; simp [orderedZero_eq_default ω], Finset.sum_singleton, hzero, pow_zero]
  induction n generalizing k with
  | zero => cases k with
    | zero => rw [hcol0, hf00]
    | succ k => have := isEmpty_ordered_zero_succ k; simp [hf0k]
  | succ n ih => cases k with
    | zero => rw [hcol0, hfn0]
    | succ k =>
      rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (OrderedSignedPartition (n + 1) (k + 1))) IsSingletonTop,
        sum_ordered_singletonTop q n k (@stat) (c_sing k) (hsing n k),
        sum_ordered_nonSingletonTop q n k (@stat) (c_nonsing k) (hnonsing n k),
        ih k, ih (k + 1), hfsucc]

namespace StandardSignedPartition

/-- Sagan--Swanson generating function for the inversion statistic on standard signed set
partitions: $\sum_{\rho \in S_B(\langle n \rangle, k)} q^{\mathrm{inv}(\rho)} = S_B[n, k]$. -/
theorem sum_pow_inv {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ρ : StandardSignedPartition n k, q ^ ρ.inv = QAnalogue.qStirlingSecondB q n k :=
  sum_standard_of_rec q (@OrderedSignedPartition.inv) (fun _ ↦ 0) (fun k r ↦ 2 * (k + 1) - r.1)
    (fun _ _ ρ' ↦ by rw [inv_insertSingletonPair]; simp)
    (fun _ _ r ρ' ↦ inv_insertIntoBlock r ρ'.1) (fun _ ω ↦ inv_zero_block_ordered ω)
    (QAnalogue.qStirlingSecondB q) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by
      rw [pow_zero, one_mul, sum_fin_pow_sub, QAnalogue.qStirlingSecondB_succ_succ]) n k

/-- Sagan--Swanson generating function for $ros_B$ on standard signed set partitions:
$\sum_{\rho \in S_B(\langle n \rangle, k)} q^{ros_B(\rho)} = S_B[n, k]$. -/
theorem sum_pow_rosB {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ρ : StandardSignedPartition n k, q ^ ρ.rosB = QAnalogue.qStirlingSecondB q n k := by
  simp_rw [OrderedSignedPartition.rosB_def]; exact sum_pow_inv q n k

/-- Cardinality of standard signed set partitions: $|S_B(\langle n \rangle, k)| = S_B(n, k)$. -/
theorem card_eq (n k : ℕ) : Fintype.card (StandardSignedPartition n k) = Nat.stirlingSecondB n k :=
  by simpa using sum_pow_inv (1 : ℕ) n k

/-- Acharyya's generating function for $los_{B'}$ on standard signed set partitions:
$\sum_{\rho \in S_B(\langle n \rangle, k)} q^{los_{B'}(\rho)} = q^{k(k+1)} S_B[n, k]$. -/
theorem sum_pow_losB' {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ρ : StandardSignedPartition n k, q ^ ρ.losB' =
      q ^ (k * (k + 1)) * QAnalogue.qStirlingSecondB q n k :=
  sum_standard_of_rec q (@OrderedSignedPartition.losB') (fun k ↦ 2 * (k + 1))
    (fun _ r ↦ r.1) (fun _ _ ρ' ↦ by rw [losB'_insertSingletonPair]; simp [Fin.val_last]; omega)
    (fun _ _ r ρ' ↦ losB'_insertIntoBlock r ρ'.1) (fun _ ω ↦ losB'_zero_block_ordered ω)
    (fun n k ↦ q ^ (k * (k + 1)) * QAnalogue.qStirlingSecondB q n k)
    (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun n k ↦ by
      rw [sum_fin_pow, QAnalogue.qStirlingSecondB_succ_succ, ← mul_assoc, ← pow_add,
        show 2 * (k + 1) + k * (k + 1) = (k + 1) * (k + 1 + 1) by ring]; ring) n k

end StandardSignedPartition

namespace OrderedSignedPartition

/-- Sagan--Swanson generating function for the inversion statistic on ordered signed set
partitions:
$\sum_{\omega \in S_B^o(\langle n \rangle, k)} q^{\mathrm{inv}(\omega)} = S_B^o[n, k]$. -/
theorem sum_pow_inv {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ω : OrderedSignedPartition n k, q ^ ω.inv = QAnalogue.orderedQStirlingSecondB q n k :=
  sum_ordered_of_rec q (@inv) (fun k p ↦ 2 * (k - p.1.1) + if p.2 then 0 else 1)
    (fun k r ↦ 2 * (k + 1) - r.1) (fun _ _ p π' ↦ inv_insertSingletonPair p.1 p.2 π')
    (fun _ _ r π' ↦ inv_insertIntoBlock r π') (fun _ ω ↦ inv_zero_block_ordered ω)
    (QAnalogue.orderedQStirlingSecondB q) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ ↦ by
      rw [sum_pairBool_inv, sum_fin_pow_sub, QAnalogue.orderedQStirlingSecondB_succ_succ]) n k

/-- Sagan--Swanson generating function for $ros_B$ on ordered signed set partitions:
$\sum_{\omega \in S_B^o(\langle n \rangle, k)} q^{ros_B(\omega)} = S_B^o[n, k]$. -/
theorem sum_pow_rosB {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ω : OrderedSignedPartition n k, q ^ ω.rosB = QAnalogue.orderedQStirlingSecondB q n k := by
  simp_rw [rosB_def]; exact sum_pow_inv q n k

/-- Cardinality of ordered signed set partitions:
$|S_B^o(\langle n \rangle, k)| = S_B^o(n, k)$. -/
theorem card_eq (n k : ℕ) :
    Fintype.card (OrderedSignedPartition n k) = Nat.orderedStirlingSecondB n k := by
  simpa using sum_pow_inv (1 : ℕ) n k

/-- Acharyya's generating function for $los_{B'}$ on ordered signed set partitions:
$\sum_{\omega \in S_B^o(\langle n \rangle, k)} q^{los_{B'}(\omega)} = q^k S_B^o[n, k]$. -/
theorem sum_pow_losB' {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ω : OrderedSignedPartition n k, q ^ ω.losB' =
      q ^ k * QAnalogue.orderedQStirlingSecondB q n k :=
  sum_ordered_of_rec q (@losB') (fun _ p ↦ 2 * p.1.1 + if p.2 then 2 else 1) (fun _ r ↦ r.1)
    (fun _ _ p π' ↦ losB'_insertSingletonPair p.1 p.2 π')
    (fun _ _ r π' ↦ losB'_insertIntoBlock r π') (fun _ ω ↦ losB'_zero_block_ordered ω)
    (fun n k ↦ q ^ k * QAnalogue.orderedQStirlingSecondB q n k)
    (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by
      rw [sum_pairBool_losB', sum_fin_pow, QAnalogue.orderedQStirlingSecondB_succ_succ, pow_succ']
      ring) n k

end OrderedSignedPartition

/-! ### 2. Pair-Swap Bijection $A_k \simeq Z_k$ and $lob_B = k$ -/

namespace OrderedSignedPartition

/-- Swap every odd/even block pair $S_{2i+1} \leftrightarrow S_{2i+2}$ ($0 \le i < k$) of an
ordered signed partition in $S_B^o(\langle n \rangle, k)$. -/
def swapPairs {n k : ℕ} (π : OrderedSignedPartition n k) : OrderedSignedPartition n k :=
  { blocks := fun b ↦ π.blocks (partner b), nonempty := fun b ↦ π.nonempty (partner b),
    pairwiseDisjoint := fun _ _ hne ↦
      π.pairwiseDisjoint (Function.Involutive.injective partner_partner |>.ne hne),
    biUnion_eq := by
      rw [← π.biUnion_eq]; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨partner b, hb⟩,
        fun ⟨b, hb⟩ ↦ ⟨partner b, by rw [partner_partner]; exact hb⟩⟩,
    zero_mem_zeroBlock := by rw [partner_zero]; exact π.zero_mem_zeroBlock,
    neg_mem_zeroBlock := fun hx ↦ by rw [partner_zero] at hx ⊢; exact π.neg_mem_zeroBlock hx,
    pair_neg_eq := fun i ↦ by
      rw [partner_even i, partner_odd i, π.pair_neg_eq i, Finset.image_image]; ext x; simp }

lemma swapPairs_def {n k : ℕ} (π : OrderedSignedPartition n k) :
    π.swapPairs.blocks = fun b ↦ π.blocks (partner b) := by rfl

@[simp, grind =] lemma swapPairs_blocks {n k : ℕ} (π : OrderedSignedPartition n k)
    (b : Fin (2 * k + 1)) : π.swapPairs.blocks b = π.blocks (partner b) := by rfl

@[simp, grind =] lemma swapPairs_swapPairs {n k : ℕ} (π : OrderedSignedPartition n k) :
    π.swapPairs.swapPairs = π := by
  ext b x; rw [swapPairs_blocks, swapPairs_blocks, partner_partner]

@[simp, grind =] lemma minAbs_swapPairs {n k : ℕ} (π : OrderedSignedPartition n k)
    (b : Fin (2 * k + 1)) : π.swapPairs.minAbs b = π.minAbs b := by
  simp only [minAbs_def, swapPairs_blocks]; exact minAbs_partner π b

/-- Involutive pair-swap self-equivalence on $S_B^o(\langle n \rangle, k)$. -/
def swapPairsEquiv (n k : ℕ) : OrderedSignedPartition n k ≃ OrderedSignedPartition n k :=
  ⟨swapPairs, swapPairs, swapPairs_swapPairs, swapPairs_swapPairs⟩

@[simp, grind =] lemma swapPairsEquiv_apply (n k : ℕ) (π : OrderedSignedPartition n k) :
    swapPairsEquiv n k π = π.swapPairs := by rfl

@[simp, grind =] lemma swapPairsEquiv_symm_apply (n k : ℕ) (π : OrderedSignedPartition n k) :
    (swapPairsEquiv n k).symm π = π.swapPairs := by rfl

end OrderedSignedPartition

namespace StandardSignedPartition

private lemma pos_mem_minAbs_le {n k : ℕ} (ρ : StandardSignedPartition n k) {i : Fin (2 * k + 1)}
    (hi : i ≠ 0) {s : ℤ} (hs : s ∈ ρ.blocks i) (hspos : 0 < s) :
    (ρ.minAbs ⟨2 * ((i.1 - 1) / 2) + 2, by omega⟩ : ℤ) ≤ s := by
  have hm := ρ.minAbs_le_natAbs_of_mem hs
  rw [minAbs_nonzero_pair ρ.toOrderedSignedPartition hi] at hm; omega

/-- On any standard signed partition $\rho \in S_B(\langle n \rangle, k)$, $lob_{B'}(\rho) = k$. -/
theorem lobB'_eq {n k : ℕ} (ρ : StandardSignedPartition n k) : ρ.lobB' = k := by
  rw [OrderedSignedPartition.lobB'_def, sum_fin_odd_even k]
  have h0 : ∑ i ∈ Finset.Ioi (0 : Fin (2 * k + 1)),
      #((ρ.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (ρ.minAbs 0 : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s _; rw [ρ.minAbs_zero]; omega
  rw [h0, zero_add]
  have hp : ∀ p : Fin k,
      (∑ i ∈ Finset.Ioi (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)),
        #((ρ.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (ρ.minAbs ⟨2 * p.1 + 1, by omega⟩ : ℤ))) +
      (∑ i ∈ Finset.Ioi (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)),
        #((ρ.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ : ℤ))) = 1 :=
    fun p ↦ by
    have hev : ∀ j, j = ⟨2 * p.1 + 1, by omega⟩ ∨ j = ⟨2 * p.1 + 2, by omega⟩ → ∀ i,
        (⟨2 * p.1 + 2, by omega⟩ : Fin (2 * k + 1)) < i →
        #((ρ.blocks i).filter fun s ↦ 0 < s ∧ s ≤ (ρ.minAbs j : ℤ)) = 0 := fun j hj i hi ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s hs ⟨hspos, hsle⟩
      have hi1 : 2 * p.1 + 2 < i.1 := Fin.lt_def.mp hi
      have hm_lt := ρ.minAbs_pair_lt_of_lt (Fin.mk_lt_mk.mpr (by omega) :
        p < ⟨(i.1 - 1) / 2, by omega⟩)
      dsimp only at hm_lt
      have hs_ge := ρ.pos_mem_minAbs_le (Fin.ne_of_val_ne (by dsimp; omega)) hs hspos
      rcases hj with rfl | rfl <;> [rw [← ρ.minAbs_pair_even p] at hsle; skip] <;> omega
    have hsplit : Finset.Ioi (⟨2 * p.1 + 1, by omega⟩ : Fin (2 * k + 1)) =
        insert ⟨2 * p.1 + 2, by omega⟩ (Finset.Ioi ⟨2 * p.1 + 2, by omega⟩) := by
      ext i; simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    rw [Finset.sum_eq_zero (fun i hi ↦ hev _ (Or.inr rfl) i (Finset.mem_Ioi.mp hi)), add_zero,
      hsplit, Finset.sum_insert (by simp),
      Finset.sum_eq_zero (fun i hi ↦ hev _ (Or.inl rfl) i (Finset.mem_Ioi.mp hi)),
      add_zero, ← ρ.minAbs_pair_even p]
    have hfilt : (ρ.blocks ⟨2 * p.1 + 2, by omega⟩).filter
        (fun s ↦ 0 < s ∧ s ≤ (ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ : ℤ)) =
        {(ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ : ℤ)} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hs, hspos, hsle⟩ ↦ ?_, ?_⟩
      · have hge := ρ.pos_mem_minAbs_le (Fin.ne_of_val_ne (by dsimp; omega)) hs hspos
        rw [show (⟨2 * ((2 * p.1 + 2 - 1) / 2) + 2, by omega⟩ : Fin (2 * k + 1)) =
          ⟨2 * p.1 + 2, by omega⟩ from Fin.ext (by dsimp; omega)] at hge
        omega
      · rintro rfl
        exact ⟨ρ.minAbs_mem_even p,
          Int.natCast_pos.mpr
            (ρ.minAbs_pos_of_ne_zero (Fin.ne_of_val_ne (show (2 * p.1 + 2 : ℕ) ≠ 0 by omega))),
          le_rfl⟩
    rw [hfilt, Finset.card_singleton]
  simp_rw [hp, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

/-- On any standard signed partition $\rho \in S_B(\langle n \rangle, k)$, $lob_B(\rho) = k$. -/
theorem lobB_eq {n k : ℕ} (ρ : StandardSignedPartition n k) : ρ.lobB = k :=
  ρ.lobB'_eq_lobB ▸ ρ.lobB'_eq

end StandardSignedPartition

/-- Swapping every odd/even block pair of a standard signed partition yields $lob_{B'} = 0$. -/
theorem StandardSignedPartition.lobB'_swapPairs_eq_zero {n k : ℕ}
    (ρ : StandardSignedPartition n k) : ρ.toOrderedSignedPartition.swapPairs.lobB' = 0 := by
  let π := ρ.toOrderedSignedPartition.swapPairs; rw [OrderedSignedPartition.lobB'_def]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s hs ⟨hspos, hsle⟩
  have hij := Finset.mem_Ioi.mp hi
  have hj0 : j ≠ 0 := fun h0 ↦ by subst h0; rw [π.minAbs_zero] at hsle; omega
  have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
  have hj_lt_i := Fin.lt_def.mp hij; have hj_pos := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
  have hi_pos := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
  let q : Fin k := ⟨(j.1 - 1) / 2, by omega⟩; let p : Fin k := ⟨(i.1 - 1) / 2, by omega⟩
  have hm_j : π.minAbs j = ρ.minAbs ⟨2 * q.1 + 2, by omega⟩ :=
    (OrderedSignedPartition.minAbs_swapPairs _ _).trans (minAbs_nonzero_pair ρ.1 hj0)
  have hm_i : π.minAbs i = ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ :=
    (OrderedSignedPartition.minAbs_swapPairs _ _).trans (minAbs_nonzero_pair ρ.1 hi0)
  have hs_ge : (π.minAbs i : ℤ) ≤ s := by
    have hm := Int.ofNat_le.mpr (π.minAbs_le_natAbs_of_mem hs)
    rwa [Int.natAbs_of_nonneg (le_of_lt hspos)] at hm
  dsimp only [q, p] at hm_j hm_i; rw [hm_j] at hsle; rw [hm_i] at hs_ge
  rcases eq_or_lt_of_le (show q.1 ≤ p.1 by dsimp [q, p]; omega) with hqp_eq | hqp_lt
  · have hqp' : (j.1 - 1) / 2 = (i.1 - 1) / 2 := hqp_eq
    have hi_eq : i = ⟨2 * p.1 + 2, by omega⟩ := Fin.ext
      (by change i.1 = 2 * ((i.1 - 1) / 2) + 2; omega)
    rw [hi_eq, OrderedSignedPartition.swapPairs_blocks, partner_even p] at hs
    have hs_eq : s = (ρ.minAbs ⟨2 * p.1 + 2, by omega⟩ : ℤ) := by
      dsimp only [p]; simp only [hqp'] at hsle; omega
    have hneg_min := hs_eq ▸ (ρ.mem_pair_odd_iff_neg_mem_even p s).mp hs
    rw [ρ.minAbs_pair_even p] at hneg_min
    have hmem_odd := (ρ.mem_pair_odd_iff_neg_mem_even p
      (ρ.minAbs ⟨2 * p.1 + 1, by omega⟩ : ℤ)).mpr hneg_min
    rw [← ρ.minAbs_pair_even p] at hmem_odd
    exact Finset.disjoint_left.mp (ρ.pairwiseDisjoint (Fin.ne_of_val_ne (by dsimp; omega)))
      hmem_odd (ρ.minAbs_mem_even p)
  · have hm_lt := ρ.minAbs_pair_lt_of_lt (Fin.mk_lt_mk.mpr hqp_lt : q < p)
    dsimp only [q, p] at hm_lt; omega

/-- If an ordered signed partition satisfies $lob_{B'}(\pi) = 0$, swapping every odd/even block
pair produces a standard signed partition. -/
theorem OrderedSignedPartition.isStandard_swapPairs_of_lobB'_eq_zero {n k : ℕ}
    (π : OrderedSignedPartition n k) (h0 : π.lobB' = 0) : π.swapPairs.IsStandard := by
  have hno : ∀ (j i : Fin (2 * k + 1)),
      j < i → ∀ s ∈ π.blocks i, ¬ (0 < s ∧ s ≤ (π.minAbs j : ℤ)) := fun j i hji s hs hcond ↦ by
    rw [OrderedSignedPartition.lobB'_def, Finset.sum_eq_zero_iff] at h0
    have hj := Finset.sum_eq_zero_iff.mp (h0 j (Finset.mem_univ j)) i (Finset.mem_Ioi.mpr hji)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hj; exact hj hs hcond
  have hmem : ∀ i : Fin k, (π.minAbs ⟨2 * i.1 + 2, by omega⟩ : ℤ) ∈
      π.blocks ⟨2 * i.1 + 1, by omega⟩ := fun i ↦ by
    rcases π.minAbs_even_mem_or_neg i with hm | hm
    · exact absurd
        ⟨Int.natCast_pos.mpr (π.minAbs_pos_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))),
         by rw [π.minAbs_pair_even i]⟩
        (hno ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1 + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) _ hm)
    · simpa using (π.mem_pair_even_iff_neg_mem_odd i _).mp hm
  rw [OrderedSignedPartition.isStandard_iff]; refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [OrderedSignedPartition.minAbs_swapPairs, OrderedSignedPartition.swapPairs_blocks,
      partner_even i]; exact hmem i
  · dsimp only
    rw [OrderedSignedPartition.minAbs_swapPairs, OrderedSignedPartition.minAbs_swapPairs]
    rcases a with ⟨_ | a, ha⟩ <;> rcases b with ⟨_ | b, hb⟩
    · exact absurd hab (lt_irrefl _)
    · rw [show (⟨2 * 0, by omega⟩ : Fin (2 * k + 1)) = 0 from rfl, π.minAbs_zero]
      exact π.minAbs_pos_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))
    · exact absurd (Fin.lt_def.mp hab) (Nat.not_lt_zero _)
    · by_contra hle; have hle' := Nat.le_of_not_lt hle
      have hab' := Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hab)
      rw [show (⟨2 * (a + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * a + 2, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * (b + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * b + 2, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hle'
      exact hno ⟨2 * a + 2, by omega⟩ ⟨2 * b + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (π.minAbs ⟨2 * b + 2, by omega⟩ : ℤ) (hmem ⟨b, by omega⟩)
        ⟨Int.natCast_pos.mpr (π.minAbs_pos_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega))),
         by omega⟩

/-- Bijection between standard signed partitions $A_k = S_B(\langle n \rangle, k)$ and ordered
signed partitions $Z_k = \{\pi \in S_B^o(\langle n \rangle, k) \mid lob_{B'}(\pi) = 0\}$ via
swapping every odd/even pair $S_{2i+1} \leftrightarrow S_{2i+2}$. -/
def equivZeroLobB (n k : ℕ) :
    StandardSignedPartition n k ≃ {π : OrderedSignedPartition n k // π.lobB' = 0} :=
  ⟨fun ρ ↦ ⟨ρ.toOrderedSignedPartition.swapPairs, ρ.lobB'_swapPairs_eq_zero⟩,
   fun π ↦ ⟨π.1.swapPairs, π.1.isStandard_swapPairs_of_lobB'_eq_zero π.2⟩,
   fun _ ↦ StandardSignedPartition.ext (congrArg OrderedSignedPartition.blocks
     (OrderedSignedPartition.swapPairs_swapPairs _)),
   fun _ ↦ Subtype.ext (OrderedSignedPartition.swapPairs_swapPairs _)⟩

@[simp, grind =] lemma equivZeroLobB_apply (n k : ℕ) (ρ : StandardSignedPartition n k) :
    (equivZeroLobB n k ρ).1 = ρ.toOrderedSignedPartition.swapPairs := by rfl

@[simp, grind =] lemma equivZeroLobB_symm_apply (n k : ℕ)
    (π : {π : OrderedSignedPartition n k // π.lobB' = 0}) :
    ((equivZeroLobB n k).symm π).toOrderedSignedPartition = π.1.swapPairs := by rfl

/-! ### 3. Repaired Classical $lob_{B'}$ Generating Functions and Literal Disproofs -/

namespace StandardSignedPartition

/-- Repaired $lob_{B'}$ generating function over standard signed partitions:
$\sum_{\rho \in S_B(\langle n \rangle, k)} q^{lob_{B'}(\rho)} = S_B(n, k)\, q^k$. -/
theorem sum_pow_lobB' {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ρ : StandardSignedPartition n k, q ^ ρ.lobB' = (Nat.stirlingSecondB n k : A) * q ^ k := by
  simp_rw [lobB'_eq]; rw [Finset.sum_const, Finset.card_univ, card_eq, nsmul_eq_mul]

end StandardSignedPartition

namespace OrderedSignedPartition

/-- Repaired $lob_{B'}$ generating function over
$Z_k = \{\pi \in S_B^o(\langle n \rangle, k) \mid lob_{B'}(\pi) = 0\}$:
$\sum_{\pi \in Z_k} q^{lob_{B'}(\pi)} = S_B(n, k)$. -/
theorem sum_zeroLobB'_pow {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ π : {π : OrderedSignedPartition n k // π.lobB' = 0}, q ^ π.1.lobB' =
      (Nat.stirlingSecondB n k : A) := by
  rw [← (equivZeroLobB n k).sum_comp]; simp_rw [(equivZeroLobB n k _).2, pow_zero]
  rw [Finset.sum_const, Finset.card_univ, StandardSignedPartition.card_eq, nsmul_eq_mul, mul_one]

/-- Repaired $lob_{B'}$ generating function over $S_B^o(\langle n \rangle, 1)$:
$\sum_{\pi \in S_B^o(\langle n \rangle, 1)} q^{lob_{B'}(\pi)} = S_B(n, 1) q + S_B(n, 1)$. -/
theorem sum_pow_lobB'_one {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    ∑ π : OrderedSignedPartition n 1, q ^ π.lobB' =
      (Nat.stirlingSecondB n 1 : A) * q + (Nat.stirlingSecondB n 1 : A) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (OrderedSignedPartition n 1))
    IsStandard]
  have h1 : ∑ π ∈ (Finset.univ : Finset (OrderedSignedPartition n 1)).filter IsStandard,
      q ^ π.lobB' = (Nat.stirlingSecondB n 1 : A) * q := by
    rw [sum_filter_bij IsStandard (fun π ↦ q ^ π.lobB')
        (fun ρ : StandardSignedPartition n 1 ↦ ρ.toOrderedSignedPartition)
        (fun π hπ ↦ ⟨π, hπ⟩) (fun ρ ↦ ρ.isStandard)
        (fun _ _ h ↦ StandardSignedPartition.ext (congrArg blocks h)) (fun _ _ ↦ rfl),
      StandardSignedPartition.sum_pow_lobB', pow_one]
  have hstrict : ∀ (ω : OrderedSignedPartition n 1),
      StrictMono (fun i : Fin 2 ↦ ω.minAbs ⟨2 * i.1, by omega⟩) := fun ω a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
      (dsimp only; rw [show (⟨2 * 0, by omega⟩ : Fin 3) = 0 from rfl, ω.minAbs_zero];
       exact ω.minAbs_pos_of_ne_zero (Fin.ne_of_val_ne (by dsimp; omega)))
  have hnot_iff : ∀ π : OrderedSignedPartition n 1, ¬ π.IsStandard ↔ π.lobB' = 0 := fun π ↦ by
    refine ⟨fun hns ↦ ?_, fun h0 hs ↦ ?_⟩
    · have hswap : π.swapPairs.IsStandard := by
        refine (isStandard_iff π.swapPairs).mpr ⟨fun i ↦ ?_, hstrict _⟩
        obtain rfl : i = (0 : Fin 1) := Fin.ext (by omega)
        rw [minAbs_swapPairs, swapPairs_blocks, partner_even 0]
        rcases π.minAbs_even_mem_or_neg 0 with hm | hm
        · exact absurd ((isStandard_iff π).mpr
            ⟨fun j ↦ (Fin.ext (by omega) : j = (0 : Fin 1)) ▸ hm, hstrict π⟩) hns
        · exact (π.mem_pair_odd_iff_neg_mem_even (0 : Fin 1) (π.minAbs 2 : ℤ)).mpr
            (by simpa using hm)
      simpa using (⟨π.swapPairs, hswap⟩ : StandardSignedPartition n 1).lobB'_swapPairs_eq_zero
    · have := (⟨π, hs⟩ : StandardSignedPartition n 1).lobB'_eq; change π.lobB' = 1 at this; omega
  have h2 : ∑ π ∈ (Finset.univ : Finset (OrderedSignedPartition n 1)).filter
      (fun π ↦ ¬ IsStandard π), q ^ π.lobB' = (Nat.stirlingSecondB n 1 : A) := by
    rw [sum_filter_bij (fun π ↦ ¬ IsStandard π) (fun π ↦ q ^ π.lobB')
        (fun π : {π : OrderedSignedPartition n 1 // π.lobB' = 0} ↦ π.1)
        (fun π hπ ↦ ⟨π, (hnot_iff π).mp hπ⟩) (fun π ↦ (hnot_iff π.1).mpr π.2)
        (fun _ _ h ↦ Subtype.ext h) (fun _ _ ↦ rfl), sum_zeroLobB'_pow]
  rw [h1, h2]

end OrderedSignedPartition

/-- Concrete witness refuting the printed $q$-Stirling formula for $lob_{B'}$ over
$S_B(\langle n \rangle, k)$ at $(n, k, q) = (2, 1, 2)$ ($8 \ne 16$). -/
theorem standard_sum_pow_lobB'_ne_qStirling_witness :
    ∑ ρ : StandardSignedPartition 2 1, (2 : ℕ) ^ ρ.lobB' ≠
      QAnalogue.qStirlingSecondB (2 : ℕ) 2 1 * (2 : ℕ) ^ 1 := by
  rw [StandardSignedPartition.sum_pow_lobB', QAnalogue.qStirlingSecondB_two_one]; decide

/-- Concrete witness refuting the printed $q$-Stirling formula for $lob_{B'}$ over
$S_B^o(\langle n \rangle, k)$ at $(n, k, q) = (1, 1, 2)$ ($3 \ne 1$). -/
theorem ordered_sum_pow_lobB'_ne_qStirling_witness :
    ∑ π : OrderedSignedPartition 1 1, (2 : ℕ) ^ π.lobB' ≠
      QAnalogue.qStirlingSecondB (2 : ℕ) 1 1 := by
  rw [OrderedSignedPartition.sum_pow_lobB'_one, QAnalogue.qStirlingSecondB_self]; decide

/-- Concrete witness refuting the classical Stirling formula for $lob_{B'}$ over the full set
$S_B^o(\langle n \rangle, k)$ at $(n, k, q) = (1, 1, 2)$ ($3 \ne 1$). -/
theorem ordered_sum_pow_lobB'_ne_stirling_witness :
    ∑ π : OrderedSignedPartition 1 1, (2 : ℕ) ^ π.lobB' ≠ Nat.stirlingSecondB 1 1 := by
  rw [OrderedSignedPartition.sum_pow_lobB'_one]; decide

/-- Concrete witness refuting the printed $q$-Stirling formula even when restricted to $Z_k$, at
$(n, k, q) = (2, 1, 2)$ ($4 \ne 8$). -/
theorem zeroLobB'_sum_pow_ne_qStirling_witness :
    ∑ π : {π : OrderedSignedPartition 2 1 // π.lobB' = 0}, (2 : ℕ) ^ π.1.lobB' ≠
      QAnalogue.qStirlingSecondB (2 : ℕ) 2 1 := by
  rw [OrderedSignedPartition.sum_zeroLobB'_pow, QAnalogue.qStirlingSecondB_two_one]; decide

/-- Concrete witness refuting the printed $k = 1$ $q$-Stirling formula for $lob_{B'}$ over
$S_B^o(\langle n \rangle, 1)$ at $(n, q) = (2, 2)$ ($12 \ne 24$). -/
theorem ordered_sum_pow_lobB'_one_ne_qStirling_witness :
    ∑ π : OrderedSignedPartition 2 1, (2 : ℕ) ^ π.lobB' ≠
      QAnalogue.qStirlingSecondB (2 : ℕ) 2 1 * 2 + QAnalogue.qStirlingSecondB (2 : ℕ) 2 1 := by
  rw [OrderedSignedPartition.sum_pow_lobB'_one, QAnalogue.qStirlingSecondB_two_one]; decide

/-! ### 4. Standard-Complement $rcb_B$ Conjectures and Pointwise Disproof -/

/-- Acharyya's pointwise standard-complement conjecture: for every standard signed partition
$\rho \in S_B(\langle n \rangle, k)$, $rcb_B(f(\rho)) = ros_B(\rho) + k(k - 1)$, where
$f(\rho) = \mathrm{std}(\rho^c)$. -/
def RcbStandardComplementPointwiseConjecture : Prop :=
  ∀ (n k : ℕ) (ρ : StandardSignedPartition n k), ρ.standardComplement.rcbB = ρ.rosB + k * (k - 1)

lemma rcbStandardComplementPointwiseConjecture_def :
    RcbStandardComplementPointwiseConjecture ↔
      ∀ (n k : ℕ) (ρ : StandardSignedPartition n k),
        ρ.standardComplement.rcbB = ρ.rosB + k * (k - 1) := by exact Iff.rfl

@[simp, grind =] lemma rcbStandardComplementPointwiseConjecture_iff :
    RcbStandardComplementPointwiseConjecture ↔
      ∀ (n k : ℕ) (ρ : StandardSignedPartition n k),
        ρ.standardComplement.rcbB = ρ.rosB + k * (k - 1) := by exact Iff.rfl

private def cexPartition : StandardSignedPartition 3 1 :=
  { blocks := ![({0} : Finset ℤ), {-1, -2, 3}, {1, 2, -3}], nonempty := by decide,
    biUnion_eq := by decide, zero_mem_zeroBlock := by decide, neg_mem_zeroBlock := by decide,
    isStandard := by decide,
    pairwiseDisjoint := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide,
    pair_neg_eq := fun i ↦ by fin_cases i; decide }

private def cexComplement : StandardSignedPartition 3 1 :=
  { blocks := ![({0} : Finset ℤ), {-1, 2, 3}, {1, -2, -3}], nonempty := by decide,
    biUnion_eq := by decide, zero_mem_zeroBlock := by decide, neg_mem_zeroBlock := by decide,
    isStandard := by decide,
    pairwiseDisjoint := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide,
    pair_neg_eq := fun i ↦ by fin_cases i; decide }

private lemma standardComplement_cexPartition :
    cexPartition.standardComplement = cexComplement := by
  refine StandardSignedPartition.eq_of_toFinpartition_eq (Finpartition.ext ?_)
  rw [StandardSignedPartition.toFinpartition_standardComplement]
  ext B; simp only [OrderedSignedPartition.parts_toFinpartition, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    fin_cases b <;> [exact ⟨0, by decide⟩; exact ⟨2, by decide⟩; exact ⟨1, by decide⟩]
  · rintro ⟨b, rfl⟩
    fin_cases b <;> [exact ⟨{0}, ⟨0, rfl⟩, by decide⟩;
      exact ⟨{1, 2, -3}, ⟨2, rfl⟩, by decide⟩;
      exact ⟨{-1, -2, 3}, ⟨1, rfl⟩, by decide⟩]

/-- Disproof of `RcbStandardComplementPointwiseConjecture` via the `n = 3, k = 1` partition
`0 / -1 -2 3 / 1 2 -3`, which has `rosB = 1` while `rcbB(f(π)) = 2 ≠ 1 + 0`. -/
theorem not_rcbStandardComplementPointwiseConjecture :
    ¬ RcbStandardComplementPointwiseConjecture := fun h ↦ by
  have hcex := h 3 1 cexPartition; rw [standardComplement_cexPartition] at hcex
  have : cexComplement.rcbB = 2 := by decide
  have : cexPartition.rosB = 1 := by decide
  omega

/-- Acharyya's generating-function conjecture for $rcb_B$ over standard signed set partitions,
formulated universally in $\mathbb{N}[X]$:
$\sum_{\rho \in S_B(\langle n \rangle, k)} X^{rcb_B(\rho)} = X^{k(k - 1)} S_B[n, k]$. -/
def RcbStandardComplementGFConjecture : Prop :=
  ∀ (n k : ℕ), ∑ ρ : StandardSignedPartition n k, (Polynomial.X : ℕ[X]) ^ ρ.rcbB =
    (Polynomial.X : ℕ[X]) ^ (k * (k - 1)) * QAnalogue.qStirlingSecondB (Polynomial.X : ℕ[X]) n k

lemma rcbStandardComplementGFConjecture_def :
    RcbStandardComplementGFConjecture ↔
      ∀ (n k : ℕ), ∑ ρ : StandardSignedPartition n k, (Polynomial.X : ℕ[X]) ^ ρ.rcbB =
        (Polynomial.X : ℕ[X]) ^ (k * (k - 1)) *
          QAnalogue.qStirlingSecondB (Polynomial.X : ℕ[X]) n k := by exact Iff.rfl

@[simp, grind =] lemma rcbStandardComplementGFConjecture_iff :
    RcbStandardComplementGFConjecture ↔
      ∀ (n k : ℕ), ∑ ρ : StandardSignedPartition n k, (Polynomial.X : ℕ[X]) ^ ρ.rcbB =
        (Polynomial.X : ℕ[X]) ^ (k * (k - 1)) *
          QAnalogue.qStirlingSecondB (Polynomial.X : ℕ[X]) n k := by exact Iff.rfl

/-- Specialization of `RcbStandardComplementGFConjecture` to any parameter `q : A` in an
arbitrary commutative semiring `A`. -/
theorem rcbStandardComplementGFConjecture_spec (h : RcbStandardComplementGFConjecture)
    {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ ρ : StandardSignedPartition n k, q ^ ρ.rcbB =
      q ^ (k * (k - 1)) * QAnalogue.qStirlingSecondB q n k := by
  have heq := congrArg (Polynomial.aeval q).toRingHom (h n k)
  simpa only [map_sum, map_pow, map_mul, QAnalogue.map_qStirlingSecondB, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Polynomial.aeval_X] using heq

/-- Equivalence between the polynomial formulation `RcbStandardComplementGFConjecture` and
quantification over all commutative semirings in `Type`. -/
theorem rcbStandardComplementGFConjecture_iff_forall_commSemiring :
    RcbStandardComplementGFConjecture ↔
      ∀ {A : Type} [CommSemiring A] (q : A) (n k : ℕ),
        ∑ ρ : StandardSignedPartition n k, q ^ ρ.rcbB =
          q ^ (k * (k - 1)) * QAnalogue.qStirlingSecondB q n k :=
  ⟨fun h {_} _ q n k ↦ rcbStandardComplementGFConjecture_spec h q n k,
   fun h n k ↦ h (Polynomial.X : ℕ[X]) n k⟩

end Papers.arxiv_2404_14439
