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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2404_14439.TypeBPartition
import Mathlib.Algebra.BigOperators.Fin

/-!
# Type B Major Index and Foata Involution

This module formalizes the matrix-style major index $\mathrm{maj}(\pi)$ on ordered and standard
type B set partitions $S_B^o(\langle n \rangle, k)$ and $S_B(\langle n \rangle, k)$, together
with Acharyya's type B analogue of the Foata bijection
$F : S_B(\langle n \rangle, k) \to S_B(\langle n \rangle, k)$ (`arXiv:2404.14439v1`, Section 3,
lines 421--465 and 610).

## Main declarations

- `Papers.arxiv_2404_14439.OrderedSignedPartition.maj`: matrix-style major index
  $\mathrm{maj}(\pi)$, summing $(b(x) + 1)$ over $x \in \{1, \dots, n\}$ having some
  $y \in \{1, \dots, x - 1\}$ in a strictly later block $b(y) > b(x)$.
- `OrderedSignedPartition.maj_eq_sum_Icc`: equivalent `Finset.Icc 1 n` / `Finset.Ico 1 x` sum.
- `foataTarget`, `pairPartner`: unified block-target involution for non-singleton $n + 1$.
- `foataB`, `foataBEquiv`: Type B Foata involution on $S_B(\langle n \rangle, k)$ (identity
  on edge cases $n = 0$ and $k = 0$).
- `foataB_foataB`, `inv_foataB`, `maj_foataB`: involution theorem $F^2 = \mathrm{id}$ and
  bi-Mahonian identities $\mathrm{inv}(F(\pi)) = \mathrm{maj}(\pi)$ and
  $\mathrm{maj}(F(\pi)) = \mathrm{inv}(\pi)$.
- `examplePi`, `exampleSigma`, `foataB_example`: 7-element table benchmark verification.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 421--465, 610):
- Matrix major index (line 610): `OrderedSignedPartition.maj`, `maj_eq_sum_Icc`.
- Type B Foata map $F$ (lines 423--430): `foataB`, `foataTarget`, `foataB_zero`,
  `foataB_zero_right`, `foataB_succ_singleton`, `foataB_succ_nonSingleton`.
- Table benchmark (lines 431--459): `examplePi`, `exampleSigma`, `foataB_example`,
  `examplePi_inv`, `exampleSigma_maj`, `exampleSigma_inv`, `examplePi_maj`.
- Theorem 23 (lines 460--465): `foataB_foataB`, `foataBEquiv`, `inv_foataB`, `maj_foataB`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14439

open scoped Finset

/-! ### 1. Matrix-Style Major Index on Signed Partitions -/

/-- Any positive index `x.1 + 1` for `x : Fin n` lies in `signedRange n`. -/
lemma pos_succ_mem_signedRange {n : ℕ} (x : Fin n) : ((x.1 + 1 : ℕ) : ℤ) ∈ signedRange n := by
  rw [mem_signedRange_iff]; omega

/-- The top positive element `(n + 1 : ℤ)` lies in `signedRange (n + 1)`. -/
lemma top_mem_signedRange (n : ℕ) : (n + 1 : ℤ) ∈ signedRange (n + 1) := by
  rw [mem_signedRange_iff]; omega

/-- Casting a `signedRange n` membership along `n ≤ m`. -/
lemma mem_signedRange_mono {n m : ℕ} (hnm : n ≤ m) {x : ℤ} (hx : x ∈ signedRange n) :
    x ∈ signedRange m := by
  rw [mem_signedRange_iff] at hx ⊢; omega

namespace OrderedSignedPartition
section MajAPI
variable {n k : ℕ}

/-- Matrix-style major index $\mathrm{maj}(\pi)$ on $S_B^o(\langle n \rangle, k)$: sum over
$x \in \{1, \dots, n\}$ having some $y \in \{1, \dots, x - 1\}$ in a strictly later block
($b(y) > b(x)$) of the 1-indexed row $(b(x) + 1)$. -/
def maj (π : OrderedSignedPartition n k) : ℕ :=
  ∑ x : Fin n,
    if ∃ y : Fin n, y < x ∧
        π.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x) <
          π.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)
    then (π.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x)).1 + 1 else 0

/-- Definitional expansion of `OrderedSignedPartition.maj`. -/
lemma maj_def (π : OrderedSignedPartition n k) :
    π.maj = ∑ x : Fin n,
      if ∃ y : Fin n, y < x ∧
          π.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x) <
            π.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)
      then (π.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x)).1 + 1 else 0 := rfl

/-- Equivalence of `OrderedSignedPartition.maj` with the `Finset.Icc (1 : ℤ) n` matrix-row
sum counting 1-entries having another 1 strictly to their southwest. -/
theorem maj_eq_sum_Icc (π : OrderedSignedPartition n k) :
    π.maj = ∑ x ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      if hx : x ∈ signedRange n then
        if (∃ y ∈ Finset.Ico (1 : ℤ) x, ∃ hy : y ∈ signedRange n,
            π.blockOf x hx < π.blockOf y hy)
        then (π.blockOf x hx).1 + 1 else 0
      else 0 := by
  rw [maj_def]
  refine Finset.sum_nbij (fun x : Fin n ↦ ((x.1 + 1 : ℕ) : ℤ))
    (fun x _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ hxy ↦ Fin.ext (Nat.succ.inj (Int.ofNat.inj hxy))) ?_ ?_
  · intro z hz; rw [Finset.mem_coe, Finset.mem_Icc] at hz
    exact ⟨⟨z.toNat - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩
  · intro x _; have hx := pos_succ_mem_signedRange x
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    have hiff : (∃ y : Fin n, y < x ∧
        π.blockOf ((x.1 + 1 : ℕ) : ℤ) hx <
          π.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)) ↔
        (∃ y ∈ Finset.Ico (1 : ℤ) ((x.1 + 1 : ℕ) : ℤ), ∃ hy : y ∈ signedRange n,
          π.blockOf ((x.1 + 1 : ℕ) : ℤ) hx < π.blockOf y hy) := by
      refine ⟨fun ⟨y, hyx, hlt⟩ ↦ ?_, fun ⟨y, hyIco, hy, hlt⟩ ↦ ?_⟩
      · have := Fin.lt_def.mp hyx
        exact ⟨((y.1 + 1 : ℕ) : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          pos_succ_mem_signedRange y, hlt⟩
      · rcases Finset.mem_Ico.mp hyIco with ⟨hy1, hyx⟩
        let y' : Fin n := ⟨y.toNat - 1, by omega⟩
        have hy' : ((y'.1 + 1 : ℕ) : ℤ) = y := by change ((y.toNat - 1 + 1 : ℕ) : ℤ) = y; omega
        have hmem : ((y'.1 + 1 : ℕ) : ℤ) ∈ π.blocks (π.blockOf y hy) := by
          rw [hy']; exact π.mem_blocks_blockOf y hy
        refine ⟨y', Fin.mk_lt_mk.mpr (by omega), ?_⟩
        rwa [(π.blockOf_eq_iff (pos_succ_mem_signedRange y')).mpr hmem]
    simp only [hiff]

/-- On $\langle 0 \rangle$, the matrix major index vanishes identically. -/
@[simp, grind =] lemma maj_zero (π : OrderedSignedPartition 0 k) : π.maj = 0 := by simp [maj_def]

/-- On a 1-block partition ($k = 0$), the matrix major index vanishes identically. -/
@[simp, grind =] lemma maj_zero_right (π : OrderedSignedPartition n 0) : π.maj = 0 := by
  rw [maj_def]; refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr ?_
  rintro ⟨y, _, hlt⟩
  have hx0 : π.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x) = 0 := Fin.ext (by omega)
  have hy0 : π.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) = 0 := Fin.ext (by omega)
  rw [hx0, hy0] at hlt; exact absurd hlt (lt_irrefl 0)

/-- On $\langle 0 \rangle$, the inversion statistic vanishes identically. -/
@[simp, grind =] lemma inv_zero (π : OrderedSignedPartition 0 k) : π.inv = 0 := by
  rw [inv_def]; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have hj : j ≠ 0 := fun h0 ↦ absurd (h0 ▸ Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
  have hm := π.minAbs_pos_of_ne_zero hj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs; have hr := (mem_signedRange_iff 0 s).mp (π.subset_signedRange i hs); omega

/-- On a 1-block partition ($k = 0$), the inversion statistic vanishes identically. -/
@[simp, grind =] lemma inv_zero_right (π : OrderedSignedPartition n 0) : π.inv = 0 := by
  rw [inv_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj0 : j = 0 := Fin.ext (by omega); subst hj0; simp

end MajAPI
end OrderedSignedPartition

/-! ### 2. Block-Index Involution and Recursive Insertion/Erasure Helpers -/

/-- Unified target block index for $n + 1$ under the Type B Foata step on
$S_B(\langle n + 1 \rangle, k + 1)$ when $n + 1$ is non-singleton: fixes the top block
$2(k + 1)$ and reverses $0, 1, \dots, 2k + 1$. -/
def foataTarget (k : ℕ) (b : Fin (2 * (k + 1) + 1)) : Fin (2 * (k + 1) + 1) :=
  if b.1 = 2 * (k + 1) then ⟨2 * (k + 1), by omega⟩ else ⟨2 * k + 1 - b.1, by omega⟩

/-- Definitional expansion of `foataTarget`. -/
lemma foataTarget_def (k : ℕ) (b : Fin (2 * (k + 1) + 1)) :
    foataTarget k b =
      if b.1 = 2 * (k + 1) then ⟨2 * (k + 1), by omega⟩ else ⟨2 * k + 1 - b.1, by omega⟩ := rfl

/-- `foataTarget` fixes the top block `2 * (k + 1)`. -/
@[simp, grind =] lemma foataTarget_last (k : ℕ) :
    foataTarget k ⟨2 * (k + 1), by omega⟩ = ⟨2 * (k + 1), by omega⟩ := by simp [foataTarget_def]

/-- Value of `foataTarget k b` for `b.1 < 2 * (k + 1)`. -/
lemma foataTarget_of_lt {k : ℕ} {b : Fin (2 * (k + 1) + 1)} (hb : b.1 < 2 * (k + 1)) :
    foataTarget k b = ⟨2 * k + 1 - b.1, by omega⟩ := by
  rw [foataTarget_def]; split_ifs with h <;> [omega; rfl]

/-- `foataTarget` sends `0` to `2 * k + 1`. -/
@[simp, grind =] lemma foataTarget_zero (k : ℕ) : foataTarget k 0 = ⟨2 * k + 1, by omega⟩ := by
  rw [foataTarget_of_lt (b := 0) (by dsimp; omega)]; ext; simp

/-- `foataTarget` sends `2 * k + 1` to `0`. -/
@[simp, grind =] lemma foataTarget_penult (k : ℕ) :
    foataTarget k ⟨2 * k + 1, by omega⟩ = 0 := by
  rw [foataTarget_of_lt (b := ⟨2 * k + 1, by omega⟩) (by dsimp; omega)]; ext; simp

/-- `foataTarget k` is an involution on `Fin (2 * (k + 1) + 1)`. -/
@[simp, grind =] lemma foataTarget_foataTarget (k : ℕ) (b : Fin (2 * (k + 1) + 1)) :
    foataTarget k (foataTarget k b) = b := by
  dsimp only [foataTarget]; split_ifs <;> ext <;> dsimp at * <;> omega

/-- `foataTarget k b` equals the top block iff `b` equals the top block. -/
@[simp, grind =] lemma foataTarget_eq_last_iff (k : ℕ) (b : Fin (2 * (k + 1) + 1)) :
    (foataTarget k b).1 = 2 * (k + 1) ↔ b.1 = 2 * (k + 1) := by
  dsimp only [foataTarget]; split_ifs <;> dsimp <;> omega

/-- Arithmetic bridge: major-index contribution of `foataTarget k b` equals `2 * (k + 1) - b.1`.
-/
lemma foataTarget_maj_cost (k : ℕ) (b : Fin (2 * (k + 1) + 1)) :
    (if (foataTarget k b).1 = 2 * (k + 1) then 0 else (foataTarget k b).1 + 1) =
      2 * (k + 1) - b.1 := by
  dsimp only [foataTarget]; split_ifs <;> dsimp at * <;> omega

/-- Partner block index under sign-pair symmetry: fixes `0` and swaps `2i + 1 ↔ 2i + 2`. -/
def pairPartner {m : ℕ} (b : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h0 : b.1 = 0 then 0 else if h : b.1 % 2 = 1 then ⟨b.1 + 1, by omega⟩ else ⟨b.1 - 1, by omega⟩

/-- Definitional expansion of `pairPartner`. -/
lemma pairPartner_def {m : ℕ} (b : Fin (2 * m + 1)) :
    pairPartner b = if h0 : b.1 = 0 then 0
      else if h : b.1 % 2 = 1 then ⟨b.1 + 1, by omega⟩ else ⟨b.1 - 1, by omega⟩ := rfl

/-- `pairPartner` fixes `0`. -/
@[simp, grind =] lemma pairPartner_zero (m : ℕ) : pairPartner (0 : Fin (2 * m + 1)) = 0 := by
  simp [pairPartner_def]

/-- `pairPartner` sends `2i + 1` to `2i + 2`. -/
@[simp, grind =] lemma pairPartner_odd {m : ℕ} (i : Fin m) :
    pairPartner (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1 + 2, by omega⟩ := by
  dsimp only [pairPartner]; split_ifs <;> ext <;> dsimp at * <;> omega

/-- `pairPartner` sends `2i + 2` to `2i + 1`. -/
@[simp, grind =] lemma pairPartner_even {m : ℕ} (i : Fin m) :
    pairPartner (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1 + 1, by omega⟩ := by
  dsimp only [pairPartner]; split_ifs <;> ext <;> dsimp at * <;> omega

/-- `pairPartner` is an involution. -/
@[simp, grind =] lemma pairPartner_pairPartner {m : ℕ} (b : Fin (2 * m + 1)) :
    pairPartner (pairPartner b) = b := by
  rcases b with ⟨_ | m', hm⟩
  · simp
  · rcases Nat.mod_two_eq_zero_or_one m' with hm0 | hm1
    · have hbe : (⟨m' + 1, hm⟩ : Fin (2 * m + 1)) = ⟨2 * (m' / 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hbe, pairPartner_odd ⟨m' / 2, by omega⟩, pairPartner_even ⟨m' / 2, by omega⟩]
    · have hbe : (⟨m' + 1, hm⟩ : Fin (2 * m + 1)) = ⟨2 * (m' / 2) + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hbe, pairPartner_even ⟨m' / 2, by omega⟩, pairPartner_odd ⟨m' / 2, by omega⟩]

/-- Equivalence `pairPartner b = c ↔ b = pairPartner c`. -/
lemma pairPartner_eq_iff {m : ℕ} (b c : Fin (2 * m + 1)) :
    pairPartner b = c ↔ b = pairPartner c :=
  ⟨by rintro rfl; exact (pairPartner_pairPartner b).symm,
   by rintro rfl; exact pairPartner_pairPartner c⟩

/-- When the top even block is `{n + 1}`, the penultimate block is `{-(n + 1)}`. -/
lemma blocks_penult_eq_neg_singleton {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) :
    π.blocks ⟨2 * k + 1, by omega⟩ = {-(n + 1 : ℤ)} := by
  have hp := π.pair_neg_eq ⟨k, by omega⟩; dsimp only at hp; rw [h] at hp
  ext x; simp only [Finset.mem_singleton]
  refine ⟨fun hx ↦ by
      have hm := Finset.mem_singleton.mp (hp ▸ Finset.mem_image_of_mem _ hx); omega, ?_⟩
  rintro rfl; obtain ⟨y, hy⟩ := π.nonempty ⟨2 * k + 1, by omega⟩
  have hm := Finset.mem_singleton.mp (hp ▸ Finset.mem_image_of_mem _ hy)
  rwa [show y = -(n + 1 : ℤ) by omega] at hy

/-- Erase the top singleton pair `S_{2k+1} = {-(n+1)}`, `S_{2k+2} = {n+1}` from a standard
signed partition on `⟨n + 1⟩` with `k + 1` positive block pairs. -/
def eraseTopSingleton {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) : StandardSignedPartition n k where
  blocks b := π.blocks ⟨b.1, by omega⟩
  nonempty b := π.nonempty ⟨b.1, by omega⟩
  pairwiseDisjoint i j hij := π.pairwiseDisjoint (fun heq ↦ hij (Fin.ext (Fin.mk.inj heq)))
  biUnion_eq := by
    have hodd := blocks_penult_eq_neg_singleton π h
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_signedRange_iff]
    refine ⟨fun ⟨b, hxb⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hsr := (mem_signedRange_iff (n + 1) x).mp (π.subset_signedRange _ hxb)
      have hne1 : x ≠ (n + 1 : ℤ) := fun heq ↦ Finset.disjoint_left.mp (π.pairwiseDisjoint
        (Fin.ne_of_val_ne (by dsimp; omega) :
          (⟨b.1, by omega⟩ : Fin (2 * (k + 1) + 1)) ≠ ⟨2 * k + 2, by omega⟩))
        (heq ▸ hxb) (h ▸ Finset.mem_singleton_self _)
      have hne2 : x ≠ -(n + 1 : ℤ) := fun heq ↦ Finset.disjoint_left.mp (π.pairwiseDisjoint
        (Fin.ne_of_val_ne (by dsimp; omega) :
          (⟨b.1, by omega⟩ : Fin (2 * (k + 1) + 1)) ≠ ⟨2 * k + 1, by omega⟩))
        (heq ▸ hxb) (hodd ▸ Finset.mem_singleton_self _)
      omega
    · obtain ⟨b', _, hxb'⟩ := Finset.mem_biUnion.mp
        (π.biUnion_eq.symm ▸ (mem_signedRange_iff (n + 1) x).mpr (by omega))
      have hb' : b'.1 < 2 * k + 1 := by
        by_contra hge
        rcases (by omega : b'.1 = 2 * k + 1 ∨ b'.1 = 2 * k + 2) with hb1 | hb2
        · rw [show b' = ⟨2 * k + 1, by omega⟩ from Fin.ext hb1, hodd, Finset.mem_singleton] at hxb'
          omega
        · rw [show b' = ⟨2 * k + 2, by omega⟩ from Fin.ext hb2, h, Finset.mem_singleton] at hxb'
          omega
      exact ⟨⟨b'.1, hb'⟩, hxb'⟩
  zero_mem_zeroBlock := π.zero_mem_zeroBlock
  neg_mem_zeroBlock hx := π.neg_mem_zeroBlock hx
  pair_neg_eq i := π.pair_neg_eq ⟨i.1, by omega⟩
  isStandard := by
    rw [OrderedSignedPartition.isStandard_def]
    exact ⟨fun i ↦ π.isStandard.1 ⟨i.1, by omega⟩, fun a b hab ↦
      π.strictMono_evenMinAbs (show (⟨a.1, by omega⟩ : Fin (k + 2)) < ⟨b.1, by omega⟩ from hab)⟩

/-- Block-access simplification for `eraseTopSingleton`. -/
@[simp, grind =] lemma eraseTopSingleton_blocks {n k : ℕ}
    (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) (b : Fin (2 * k + 1)) :
    (eraseTopSingleton π h).blocks b = π.blocks ⟨b.1, by omega⟩ := rfl

/-- `minAbs` is preserved under `eraseTopSingleton`. -/
@[simp, grind =] lemma eraseTopSingleton_minAbs {n k : ℕ}
    (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) (b : Fin (2 * k + 1)) :
    (eraseTopSingleton π h).minAbs b = π.minAbs ⟨b.1, by omega⟩ := by
  simp [OrderedSignedPartition.minAbs_def]

/-- Block assignment for `insertTopSingleton`: keeps lower blocks and appends `{-(n+1)}, {n+1}`.
-/
def insertTopBlock {n k : ℕ} (σ : StandardSignedPartition n k)
    (b : Fin (2 * (k + 1) + 1)) : Finset ℤ :=
  if hb : b.1 < 2 * k + 1 then σ.blocks ⟨b.1, hb⟩
  else if b.1 = 2 * k + 1 then {-(n + 1 : ℤ)} else {(n + 1 : ℤ)}

/-- Nonemptiness of `insertTopBlock`. -/
lemma insertTopBlock_nonempty {n k : ℕ} (σ : StandardSignedPartition n k)
    (b : Fin (2 * (k + 1) + 1)) : (insertTopBlock σ b).Nonempty := by
  dsimp only [insertTopBlock]; split_ifs <;> simp [σ.nonempty]

/-- Lower-block value of `insertTopBlock`. -/
lemma insertTopBlock_lt {n k : ℕ} (σ : StandardSignedPartition n k)
    {b : Fin (2 * (k + 1) + 1)} (hb : b.1 < 2 * k + 1) :
    insertTopBlock σ b = σ.blocks ⟨b.1, hb⟩ := dite_eq_left_of_eq_true (eq_true hb)

/-- Top-block value of `insertTopBlock`. -/
lemma insertTopBlock_top {n k : ℕ} (σ : StandardSignedPartition n k) :
    insertTopBlock σ ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)} := by
  dsimp only [insertTopBlock]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), ite_eq_right_iff.mpr (by omega)]

/-- `min'` of `insertTopBlock` on lower blocks agrees with `σ.minAbs`. -/
lemma min'_insertTopBlock_lt {n k : ℕ} (σ : StandardSignedPartition n k)
    {b : Fin (2 * (k + 1) + 1)} (hb : b.1 < 2 * k + 1) :
    ((insertTopBlock σ b).image Int.natAbs).min'
      ((insertTopBlock_nonempty σ b).image Int.natAbs) = σ.minAbs ⟨b.1, hb⟩ := by
  simp only [insertTopBlock_lt σ hb, OrderedSignedPartition.minAbs_def]

/-- `min'` of `insertTopBlock` on the top block `2 * k + 2` is `n + 1`. -/
lemma min'_insertTopBlock_top {n k : ℕ} (σ : StandardSignedPartition n k) :
    ((insertTopBlock σ ⟨2 * k + 2, by omega⟩).image Int.natAbs).min'
      ((insertTopBlock_nonempty σ ⟨2 * k + 2, by omega⟩).image Int.natAbs) = n + 1 := by
  simp only [insertTopBlock_top, Finset.image_singleton, Finset.min'_singleton]; omega

/-- Append the singleton pair `S_{2k+1} = {-(n+1)}`, `S_{2k+2} = {n+1}` to a standard signed
partition on `⟨n⟩` with `k` positive block pairs. -/
def insertTopSingleton {n k : ℕ} (σ : StandardSignedPartition n k) :
    StandardSignedPartition (n + 1) (k + 1) where
  blocks := insertTopBlock σ
  nonempty := insertTopBlock_nonempty σ
  pairwiseDisjoint i j hij := by
    dsimp only [insertTopBlock]; rw [Finset.disjoint_left]; intro x hxi hxj
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    split_ifs at hxi hxj with hi1 hi2 hj1 hj2 hj1' hj2' hj1'' hj2''
    · exact Finset.disjoint_left.mp
        (σ.pairwiseDisjoint (Fin.ne_of_val_ne (by dsimp; omega))) hxi hxj
    all_goals
      try rw [Finset.mem_singleton] at hxi
      try rw [Finset.mem_singleton] at hxj
      try have hri := (mem_signedRange_iff n x).mp (σ.subset_signedRange _ hxi)
      try have hrj := (mem_signedRange_iff n x).mp (σ.subset_signedRange _ hxj)
      omega
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_signedRange_iff,
      insertTopBlock]
    refine ⟨fun ⟨b, hxb⟩ ↦ ?_, fun hx ↦ ?_⟩
    · split_ifs at hxb
      · have hxr := (mem_signedRange_iff n x).mp (σ.subset_signedRange _ hxb); omega
      · rw [Finset.mem_singleton] at hxb; omega
      · rw [Finset.mem_singleton] at hxb; omega
    · by_cases hxp : x = (n + 1 : ℤ)
      · exact ⟨⟨2 * k + 2, by omega⟩, by simp [hxp]⟩
      · by_cases hxn : x = -(n + 1 : ℤ)
        · exact ⟨⟨2 * k + 1, by omega⟩, by simp [hxn]⟩
        · obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp
            (σ.biUnion_eq.symm ▸ (mem_signedRange_iff n x).mpr (by omega))
          exact ⟨⟨b.1, by omega⟩, by simp [b.2, hxb]⟩
  zero_mem_zeroBlock := by simp [insertTopBlock, σ.zero_mem_zeroBlock]
  neg_mem_zeroBlock {x} hx := by
    simp only [insertTopBlock, Fin.val_zero, Nat.zero_lt_succ, Fin.zero_eta, ↓reduceDIte] at hx ⊢
    exact σ.neg_mem_zeroBlock hx
  pair_neg_eq i := by
    dsimp only [insertTopBlock]; by_cases hi : i.1 < k
    · rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 * i.1 + 2 < 2 * k + 1)),
        dite_eq_left_of_eq_true (eq_true (by omega : 2 * i.1 + 1 < 2 * k + 1))]
      exact σ.pair_neg_eq ⟨i.1, hi⟩
    · rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ 2 * i.1 + 2 < 2 * k + 1)),
        ite_eq_right_iff.mpr (by omega),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬ 2 * i.1 + 1 < 2 * k + 1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp
  isStandard := by
    rw [OrderedSignedPartition.isStandard_def]; refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
    · by_cases hi : i.1 < k
      · simp only [OrderedSignedPartition.minAbs_def]
        rw [min'_insertTopBlock_lt σ (by dsimp; omega), insertTopBlock_lt σ (by dsimp; omega)]
        exact σ.isStandard.1 ⟨i.1, hi⟩
      · have hie : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * k + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [OrderedSignedPartition.minAbs_def, hie, insertTopBlock_top, Finset.mem_singleton,
          Finset.image_singleton, Finset.min'_singleton]; norm_cast
    · simp only [OrderedSignedPartition.minAbs_def]
      have ha1 : 2 * a.1 < 2 * k + 1 := by have := Fin.lt_def.mp hab; omega
      rw [min'_insertTopBlock_lt σ ha1]; by_cases hb_top : b.1 = k + 1
      · have hbe : (⟨2 * b.1, by omega⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * k + 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hbe]; rw [min'_insertTopBlock_top]
        exact Nat.lt_succ_of_le (σ.minAbs_le ⟨2 * a.1, ha1⟩)
      · rw [min'_insertTopBlock_lt σ (by dsimp; omega)]
        exact σ.strictMono_evenMinAbs
          (show (⟨a.1, by omega⟩ : Fin (k + 1)) < ⟨b.1, by omega⟩ from hab)

/-- Top even block of `insertTopSingleton σ` is `{(n + 1 : ℤ)}`. -/
@[simp, grind =] lemma insertTopSingleton_blocks_last {n k : ℕ} (σ : StandardSignedPartition n k) :
    (insertTopSingleton σ).blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)} := insertTopBlock_top σ

/-- Top odd block of `insertTopSingleton σ` is `{-(n + 1 : ℤ)}`. -/
@[simp, grind =] lemma insertTopSingleton_blocks_penult {n k : ℕ}
    (σ : StandardSignedPartition n k) :
    (insertTopSingleton σ).blocks ⟨2 * k + 1, by omega⟩ = {-(n + 1 : ℤ)} := by
  dsimp only [insertTopSingleton, insertTopBlock]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Lower blocks of `insertTopSingleton σ` agree with `σ.blocks`. -/
@[simp, grind =] lemma insertTopSingleton_blocks_lt {n k : ℕ} (σ : StandardSignedPartition n k)
    (b : Fin (2 * k + 1)) : (insertTopSingleton σ).blocks ⟨b.1, by omega⟩ = σ.blocks b :=
  insertTopBlock_lt σ b.2

/-- `eraseTopSingleton` is a left inverse to `insertTopSingleton`. -/
@[simp, grind =] lemma eraseTopSingleton_insertTopSingleton {n k : ℕ}
    (σ : StandardSignedPartition n k)
    (h : (insertTopSingleton σ).blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) :
    eraseTopSingleton (insertTopSingleton σ) h = σ := by ext b x; simp

/-- `insertTopSingleton` is a right inverse to `eraseTopSingleton`. -/
lemma insertTopSingleton_eraseTopSingleton {n k : ℕ}
    (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) :
    insertTopSingleton (eraseTopSingleton π h) = π := by
  have hodd := blocks_penult_eq_neg_singleton π h; ext b x
  by_cases hb : b.1 < 2 * k + 1
  · have hbe : b = ⟨(⟨b.1, hb⟩ : Fin (2 * k + 1)).1, by omega⟩ := Fin.ext rfl
    conv_lhs => rw [hbe, insertTopSingleton_blocks_lt, eraseTopSingleton_blocks]
  · rcases (by omega : b.1 = 2 * k + 1 ∨ b.1 = 2 * k + 2) with hb1 | hb2
    · rw [show b = ⟨2 * k + 1, by omega⟩ from Fin.ext hb1, insertTopSingleton_blocks_penult, hodd]
    · rw [show b = ⟨2 * k + 2, by omega⟩ from Fin.ext hb2, insertTopSingleton_blocks_last, h]

/-- If `n + 1` does not form `{n + 1}` in `π`, every block minimum magnitude is at most `n`. -/
lemma minAbs_le_of_ne_singleton {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)})
    (b : Fin (2 * (k + 1) + 1)) : π.minAbs b ≤ n := by
  have hlast : π.minAbs ⟨2 * k + 2, by omega⟩ ≤ n := by
    have hle := π.minAbs_le ⟨2 * k + 2, by omega⟩
    by_contra hgt; have heq : π.minAbs ⟨2 * k + 2, by omega⟩ = n + 1 := by omega
    apply h; ext x; simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hmin := π.minAbs_le_natAbs_of_mem hx
      have hmax := natAbs_le_of_mem_signedRange (π.subset_signedRange _ hx)
      rcases Int.natAbs_eq x with hxpos | hxneg
      · omega
      · have hmem_odd := (π.mem_pair_even_iff_neg_mem_odd ⟨k, by omega⟩ x).mp hx
        rw [show -x = (n + 1 : ℤ) by omega] at hmem_odd
        have hmem_even := π.isStandard.1 ⟨k, by omega⟩; dsimp only at hmem_even
        rw [heq] at hmem_even
        exact absurd (Finset.disjoint_left.mp (π.pairwiseDisjoint
          (Fin.ne_of_val_ne (by dsimp; omega) :
            (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) ≠ ⟨2 * k + 2, by omega⟩))
          hmem_odd hmem_even) False.elim
    · rw [hx]; have hmem_even := π.isStandard.1 ⟨k, by omega⟩
      dsimp only at hmem_even; rwa [heq] at hmem_even
  rcases b with ⟨_ | m, hm⟩
  · simp [π.minAbs_zero]
  · have hm_le : π.minAbs ⟨2 * (m / 2) + 2, by omega⟩ ≤ n := by
      by_cases hmk : m / 2 = k
      · rw [show (⟨2 * (m / 2) + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * k + 2, by omega⟩
          from Fin.ext (by dsimp; omega)]; exact hlast
      · exact le_trans (le_of_lt (π.minAbs_pair_lt_of_lt (a := ⟨m / 2, by omega⟩)
          (b := ⟨k, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)))) hlast
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · rw [show (⟨m + 1, hm⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * (m / 2) + 1, by omega⟩ from
        Fin.ext (by dsimp; omega), ← π.minAbs_pair_even ⟨m / 2, by omega⟩]; exact hm_le
    · rw [show (⟨m + 1, hm⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * (m / 2) + 2, by omega⟩ from
        Fin.ext (by dsimp; omega)]; exact hm_le

/-- Nonemptiness of blocks after erasing `±(n + 1)` in a non-singleton partition. -/
lemma erasePair_block_nonempty {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) (b : Fin (2 * (k + 1) + 1)) :
    (((π.blocks b).erase (n + 1 : ℤ)).erase (-(n + 1 : ℤ))).Nonempty := by
  obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_minAbs b
  have hle := minAbs_le_of_ne_singleton π h b
  exact ⟨x, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hx⟩⟩⟩

/-- Erasing `±(n + 1)` preserves block minimum magnitudes `minAbs`. -/
lemma min'_erase_top_eq {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) (b : Fin (2 * (k + 1) + 1)) :
    ((((π.blocks b).erase (n + 1 : ℤ)).erase (-(n + 1 : ℤ))).image Int.natAbs).min'
      ((erasePair_block_nonempty π h b).image Int.natAbs) = π.minAbs b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hax⟩ := π.exists_mem_natAbs_eq_minAbs b
    have hle := minAbs_le_of_ne_singleton π h b; rw [← hax]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Int.natAbs
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hx⟩⟩))
  · rw [Finset.le_min'_iff]; rintro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    exact π.minAbs_le_natAbs_of_mem (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2

/-- Erase `(n + 1)` and `-(n + 1)` from all blocks of a non-singleton partition in
$S_B(\langle n + 1 \rangle, k + 1)$, yielding a partition in $S_B(\langle n \rangle, k + 1)$. -/
def erasePair {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) :
    StandardSignedPartition n (k + 1) where
  blocks b := ((π.blocks b).erase (n + 1 : ℤ)).erase (-(n + 1 : ℤ))
  nonempty := erasePair_block_nonempty π h
  pairwiseDisjoint i j hij := Finset.disjoint_left.mpr fun x hxi hxj ↦
    Finset.disjoint_left.mp (π.pairwiseDisjoint hij)
      (Finset.mem_erase.mp (Finset.mem_erase.mp hxi).2).2
      (Finset.mem_erase.mp (Finset.mem_erase.mp hxj).2).2
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_signedRange_iff]
    refine ⟨fun ⟨b, _, _, hxb⟩ ↦ by
        have hxr := (mem_signedRange_iff (n + 1) x).mp (π.subset_signedRange b hxb); omega,
      fun hx ↦ ?_⟩
    obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp
      (π.biUnion_eq.symm ▸ (mem_signedRange_iff (n + 1) x).mpr (by omega))
    exact ⟨b, by omega, by omega, hxb⟩
  zero_mem_zeroBlock :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, π.zero_mem_zeroBlock⟩⟩
  neg_mem_zeroBlock {x} hx := by
    rcases Finset.mem_erase.mp hx with ⟨_, hx'⟩
    rcases Finset.mem_erase.mp hx' with ⟨_, hx0⟩
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, π.neg_mem_zeroBlock hx0⟩⟩
  pair_neg_eq i := by
    ext x; simp only [Finset.mem_erase, Finset.mem_image, π.mem_pair_even_iff_neg_mem_odd i x]
    exact ⟨fun ⟨_, _, hx⟩ ↦ ⟨-x, ⟨by omega, by omega, by simpa using hx⟩, neg_neg x⟩,
      fun ⟨_, ⟨_, _, hy⟩, hye⟩ ↦ by subst hye; exact ⟨by omega, by omega, by simpa using hy⟩⟩
  isStandard := by
    rw [OrderedSignedPartition.isStandard_def]; refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
    · simp only [OrderedSignedPartition.minAbs_def]
      rw [min'_erase_top_eq π h ⟨2 * i.1 + 2, by omega⟩]
      have hle := minAbs_le_of_ne_singleton π h ⟨2 * i.1 + 2, by omega⟩
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, π.minAbs_mem_even i⟩⟩
    · simp only [OrderedSignedPartition.minAbs_def]
      rw [min'_erase_top_eq π h ⟨2 * a.1, by omega⟩, min'_erase_top_eq π h ⟨2 * b.1, by omega⟩]
      exact π.strictMono_evenMinAbs hab

/-- Block-access simplification for `erasePair`. -/
@[simp, grind =] lemma erasePair_blocks {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) (b : Fin (2 * (k + 1) + 1)) :
    (erasePair π h).blocks b = ((π.blocks b).erase (n + 1 : ℤ)).erase (-(n + 1 : ℤ)) := rfl

/-- `minAbs` is preserved under `erasePair`. -/
@[simp, grind =] lemma erasePair_minAbs {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) (b : Fin (2 * (k + 1) + 1)) :
    (erasePair π h).minAbs b = π.minAbs b := by
  simp only [OrderedSignedPartition.minAbs_def, erasePair_blocks]; exact min'_erase_top_eq π h b

/-- Membership expansion for the block expression used in `insertPair`. -/
lemma mem_insertPair_aux {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c j : Fin (2 * (k + 1) + 1)) (x : ℤ) :
    x ∈ σ.blocks j ∪ (if j = c then {(n + 1 : ℤ)} else ∅) ∪
        (if j = pairPartner c then {-(n + 1 : ℤ)} else ∅) ↔
      x ∈ σ.blocks j ∨ (x = (n + 1 : ℤ) ∧ j = c) ∨
        (x = -(n + 1 : ℤ) ∧ j = pairPartner c) := by
  simp only [Finset.mem_union]; refine ⟨?_, ?_⟩
  · rintro ((h | h) | h)
    · exact Or.inl h
    · split_ifs at h with hc <;> [rw [Finset.mem_singleton] at h; simp at h]
      exact Or.inr (Or.inl ⟨h, hc⟩)
    · split_ifs at h with hp <;> [rw [Finset.mem_singleton] at h; simp at h]
      exact Or.inr (Or.inr ⟨h, hp⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inr (by simp)

/-- Nonemptiness of blocks after inserting `±(n + 1)`. -/
lemma insertPair_block_nonempty {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c j : Fin (2 * (k + 1) + 1)) :
    (σ.blocks j ∪ (if j = c then {(n + 1 : ℤ)} else ∅) ∪
      (if j = pairPartner c then {-(n + 1 : ℤ)} else ∅)).Nonempty :=
  let ⟨x, hx⟩ := σ.nonempty j; ⟨x, (mem_insertPair_aux σ c j x).mpr (Or.inl hx)⟩

/-- Inserting `±(n + 1)` preserves block minimum magnitudes `minAbs`. -/
lemma min'_insert_top_eq {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c b : Fin (2 * (k + 1) + 1)) :
    ((σ.blocks b ∪ (if b = c then {(n + 1 : ℤ)} else ∅) ∪
      (if b = pairPartner c then {-(n + 1 : ℤ)} else ∅)).image Int.natAbs).min'
      ((insertPair_block_nonempty σ c b).image Int.natAbs) = σ.minAbs b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hax⟩ := σ.exists_mem_natAbs_eq_minAbs b; rw [← hax]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Int.natAbs
      ((mem_insertPair_aux σ c b x).mpr (Or.inl hx)))
  · rw [Finset.le_min'_iff]; rintro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    rcases (mem_insertPair_aux σ c b x).mp hx with hx' | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact σ.minAbs_le_natAbs_of_mem hx'
    · have hle := σ.minAbs_le b; omega
    · have hle := σ.minAbs_le b; omega

/-- Insert `n + 1` into block `c` and `-(n + 1)` into `pairPartner c` of a partition
`σ : StandardSignedPartition n (k + 1)`. -/
def insertPair {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1)) : StandardSignedPartition (n + 1) (k + 1) where
  blocks j := σ.blocks j ∪ (if j = c then {(n + 1 : ℤ)} else ∅) ∪
    (if j = pairPartner c then {-(n + 1 : ℤ)} else ∅)
  nonempty := insertPair_block_nonempty σ c
  pairwiseDisjoint i j hij := by
    dsimp only; rw [Finset.disjoint_left]; intro x hxi hxj
    rw [mem_insertPair_aux] at hxi hxj
    have hsr : ∀ b {z}, z ∈ σ.blocks b → z.natAbs ≤ n := fun b z hz ↦
      natAbs_le_of_mem_signedRange (σ.subset_signedRange b hz)
    rcases hxi with hxi | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hxj with hxj | ⟨hx, hj⟩ | ⟨hx, hj⟩
    · exact Finset.disjoint_left.mp (σ.pairwiseDisjoint hij) hxi hxj
    · have := hsr i hxi; omega
    · have := hsr i hxi; omega
    · have := hsr j hxj; omega
    · exact hij hj.symm
    · omega
    · have := hsr j hxj; omega
    · omega
    · exact hij hj.symm
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_insertPair_aux,
      mem_signedRange_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨j, hxj | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · have hxr := (mem_signedRange_iff n x).mp (σ.subset_signedRange j hxj); omega
      · omega
      · omega
    · by_cases hxp : x = (n + 1 : ℤ)
      · exact ⟨c, Or.inr (Or.inl ⟨hxp, rfl⟩)⟩
      · by_cases hxn : x = -(n + 1 : ℤ)
        · exact ⟨pairPartner c, Or.inr (Or.inr ⟨hxn, rfl⟩)⟩
        · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp
            (σ.biUnion_eq.symm ▸ (mem_signedRange_iff n x).mpr (by omega))
          exact ⟨j, Or.inl hxj⟩
  zero_mem_zeroBlock := (mem_insertPair_aux σ c 0 0).mpr (Or.inl σ.zero_mem_zeroBlock)
  neg_mem_zeroBlock {x} hx := by
    rw [mem_insertPair_aux] at hx ⊢
    rcases hx with hx | ⟨rfl, hc⟩ | ⟨rfl, hp⟩
    · exact Or.inl (σ.neg_mem_zeroBlock hx)
    · exact Or.inr (Or.inr ⟨rfl, by rw [← hc, pairPartner_zero]⟩)
    · exact Or.inr (Or.inl ⟨by simp, by simpa using ((pairPartner_eq_iff c 0).mp hp.symm).symm⟩)
  pair_neg_eq i := by
    ext x; simp only [mem_insertPair_aux, Finset.mem_image, σ.mem_pair_even_iff_neg_mem_odd i x]
    have h1 : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = pairPartner c ↔
        ⟨2 * i.1 + 1, by omega⟩ = c := by
      rw [eq_comm, pairPartner_eq_iff, pairPartner_even, eq_comm]
    have h2 : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (k + 1) + 1)) = c ↔
        ⟨2 * i.1 + 1, by omega⟩ = pairPartner c := by
      rw [eq_comm, ← pairPartner_eq_iff, pairPartner_odd, eq_comm]
    refine ⟨?_, ?_⟩
    · rintro (hx | ⟨rfl, hce⟩ | ⟨rfl, hpe⟩)
      · exact ⟨-x, Or.inl (by simpa using hx), neg_neg x⟩
      · exact ⟨-(n + 1 : ℤ), Or.inr (Or.inr ⟨rfl, h2.mp hce⟩), by omega⟩
      · exact ⟨(n + 1 : ℤ), Or.inr (Or.inl ⟨rfl, h1.mp hpe⟩), by omega⟩
    · rintro ⟨y, hy | ⟨rfl, hco⟩ | ⟨rfl, hpo⟩, rfl⟩
      · exact Or.inl (by simpa using hy)
      · exact Or.inr (Or.inr ⟨rfl, h1.mpr hco⟩)
      · exact Or.inr (Or.inl ⟨by simp, h2.mpr hpo⟩)
  isStandard := by
    rw [OrderedSignedPartition.isStandard_def]; refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
    · simp only [OrderedSignedPartition.minAbs_def, min'_insert_top_eq]
      exact (mem_insertPair_aux σ c _ _).mpr (Or.inl (σ.minAbs_mem_even i))
    · simp only [OrderedSignedPartition.minAbs_def, min'_insert_top_eq]
      exact σ.strictMono_evenMinAbs hab

/-- Block membership equivalence for `insertPair`. -/
@[simp, grind =] lemma mem_insertPair_blocks_iff {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c j : Fin (2 * (k + 1) + 1)) (x : ℤ) :
    x ∈ (insertPair σ c).blocks j ↔
      x ∈ σ.blocks j ∨ (x = (n + 1 : ℤ) ∧ j = c) ∨
        (x = -(n + 1 : ℤ) ∧ j = pairPartner c) := mem_insertPair_aux σ c j x

/-- `minAbs` is preserved under `insertPair`. -/
@[simp, grind =] lemma insertPair_minAbs {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c j : Fin (2 * (k + 1) + 1)) : (insertPair σ c).minAbs j = σ.minAbs j := by
  simp only [OrderedSignedPartition.minAbs_def]; exact min'_insert_top_eq σ c j

/-- `insertPair σ c` never produces `{n + 1}` as its top block. -/
lemma insertPair_ne_singleton {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1)) :
    (insertPair σ c).blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)} := by
  intro heq; obtain ⟨z, hz⟩ := σ.nonempty ⟨2 * k + 2, by omega⟩
  have hzr := (mem_signedRange_iff n z).mp (σ.subset_signedRange _ hz)
  have hz' := (mem_insertPair_blocks_iff σ c _ z).mpr (Or.inl hz)
  rw [heq, Finset.mem_singleton] at hz'; omega

/-- In `insertPair σ c`, `n + 1` resides in block `c`. -/
@[simp, grind =] lemma insertPair_blockOf_top {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1)) :
    (insertPair σ c).blockOf (n + 1 : ℤ) (top_mem_signedRange n) = c :=
  ((insertPair σ c).blockOf_eq_iff _).mpr
    ((mem_insertPair_blocks_iff σ c c _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- For `x ∈ signedRange n`, `blockOf x` agrees in `insertPair σ c` and `σ`. -/
lemma insertPair_blockOf_of_mem {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1)) {x : ℤ} (hx : x ∈ signedRange n) :
    (insertPair σ c).blockOf x (mem_signedRange_mono n.le_succ hx) = σ.blockOf x hx :=
  ((insertPair σ c).blockOf_eq_iff _).mpr
    ((mem_insertPair_blocks_iff σ c _ x).mpr (Or.inl (σ.mem_blocks_blockOf x hx)))

/-- `erasePair` is a left inverse to `insertPair`. -/
@[simp, grind =] lemma erasePair_insertPair {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1))
    (h : (insertPair σ c).blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) :
    erasePair (insertPair σ c) h = σ := by
  ext j x; rw [erasePair_blocks, Finset.mem_erase, Finset.mem_erase, mem_insertPair_blocks_iff]
  refine ⟨fun ⟨hx1, hx2, hx⟩ ↦ by rcases hx with h' | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto, fun hx ↦ ?_⟩
  have hxr := (mem_signedRange_iff n x).mp (σ.subset_signedRange j hx)
  exact ⟨by omega, by omega, Or.inl hx⟩

/-- `insertPair` is a right inverse to `erasePair`. -/
lemma insertPair_erasePair {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) :
    insertPair (erasePair π h) (π.blockOf (n + 1 : ℤ) (top_mem_signedRange n)) = π := by
  let b := π.blockOf (n + 1 : ℤ) (top_mem_signedRange n)
  have hb : (n + 1 : ℤ) ∈ π.blocks b := π.mem_blocks_blockOf _ _
  have hpb : -(n + 1 : ℤ) ∈ π.blocks (pairPartner b) := by
    rcases b with ⟨_ | m, hm⟩
    · rw [show (⟨0, hm⟩ : Fin (2 * (k + 1) + 1)) = 0 from rfl, pairPartner_zero]
      exact π.neg_mem_zeroBlock hb
    · let j : Fin (k + 1) := ⟨m / 2, by omega⟩
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have hbr : (⟨m + 1, hm⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        rw [hbr, pairPartner_odd j]; exact (π.mem_pair_odd_iff_neg_mem_even j _).mp (hbr ▸ hb)
      · have hbr : (⟨m + 1, hm⟩ : Fin (2 * (k + 1) + 1)) = ⟨2 * j.1 + 2, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        rw [hbr, pairPartner_even j]; exact (π.mem_pair_even_iff_neg_mem_odd j _).mp (hbr ▸ hb)
  ext j x; rw [mem_insertPair_blocks_iff, erasePair_blocks, Finset.mem_erase, Finset.mem_erase]
  refine ⟨fun h' ↦ by rcases h' with ⟨_, _, hx⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption, ?_⟩
  intro hx; by_cases hxp : x = (n + 1 : ℤ)
  · exact Or.inr (Or.inl ⟨hxp, ((π.blockOf_eq_iff _).mpr (hxp ▸ hx)).symm⟩)
  · by_cases hxn : x = -(n + 1 : ℤ)
    · have hjp : j = pairPartner b := by
        by_contra hne; exact Finset.disjoint_left.mp (π.pairwiseDisjoint hne) (hxn ▸ hx) hpb
      exact Or.inr (Or.inr ⟨hxn, hjp⟩)
    · exact Or.inl ⟨hxn, hxp, hx⟩

/-! ### 3. Statistic Transition Identities (`inv` and `maj`) -/

private lemma maj_prefix_congr {n m₁ m₂ : ℕ}
    (ρ : OrderedSignedPartition (n + 1) m₁) (σ : OrderedSignedPartition n m₂)
    (hblk : ∀ x : Fin n,
      (ρ.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x.castSucc)).1 =
        (σ.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x)).1) :
    (∑ x : Fin n,
      if ∃ y : Fin (n + 1), y < x.castSucc ∧
          ρ.blockOf ((x.castSucc.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x.castSucc) <
            ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)
      then (ρ.blockOf ((x.castSucc.1 + 1 : ℕ) : ℤ)
        (pos_succ_mem_signedRange x.castSucc)).1 + 1 else 0) = σ.maj := by
  rw [OrderedSignedPartition.maj_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : (∃ y : Fin (n + 1), y < x.castSucc ∧
        ρ.blockOf ((x.castSucc.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x.castSucc) <
          ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)) ↔
      (∃ y : Fin n, y < x ∧
        σ.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x) <
          σ.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)) := by
    refine ⟨fun ⟨y, hyx, hlt⟩ ↦ ?_, fun ⟨y, hyx, hlt⟩ ↦ ?_⟩
    · let y' : Fin n := ⟨y.1, lt_trans (Fin.lt_def.mp hyx) x.2⟩
      refine ⟨y', Fin.mk_lt_mk.mpr (Fin.lt_def.mp hyx), ?_⟩
      change (σ.blockOf ((x.1 + 1 : ℕ) : ℤ) _).1 < (σ.blockOf ((y'.1 + 1 : ℕ) : ℤ) _).1
      rw [← hblk x, ← hblk y']; exact hlt
    · refine ⟨y.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hyx, ?_⟩
      change (ρ.blockOf ((x.1 + 1 : ℕ) : ℤ) _).1 < (ρ.blockOf ((y.1 + 1 : ℕ) : ℤ) _).1
      rw [hblk x, hblk y]; exact hlt
  have hbx : (ρ.blockOf ((x.castSucc.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x.castSucc)).1 =
      (σ.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x)).1 := hblk x
  simp only [hiff, hbx]

/-- `inv` is preserved by `eraseTopSingleton`. -/
lemma inv_eraseTopSingleton {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) :
    (eraseTopSingleton π h).inv = π.inv := by
  have hodd := blocks_penult_eq_neg_singleton π h
  have hmin_last : π.minAbs ⟨2 * k + 2, by omega⟩ = n + 1 := by
    simp only [OrderedSignedPartition.minAbs_def, h, Finset.image_singleton,
      Finset.min'_singleton]; omega
  have hmin_pen : π.minAbs ⟨2 * k + 1, by omega⟩ = n + 1 := by
    rw [← π.minAbs_pair_even ⟨k, by omega⟩]; exact hmin_last
  let g : Fin (2 * k + 3) → ℕ := fun j ↦
    ∑ i ∈ Finset.Iio j, #((π.blocks i).filter fun s ↦ (π.minAbs j : ℤ) ≤ s)
  have hzero_top : ∀ j : Fin (2 * k + 3), 2 * k + 1 ≤ j.1 → g j = 0 := by
    intro j hj; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s hs
    have hj_bd := j.2
    have hmj : π.minAbs j = n + 1 := by
      rcases (by omega : j.1 = 2 * k + 1 ∨ j.1 = 2 * k + 2) with hj1 | hj2
      · rw [show j = ⟨2 * k + 1, by omega⟩ from Fin.ext hj1, hmin_pen]
      · rw [show j = ⟨2 * k + 2, by omega⟩ from Fin.ext hj2, hmin_last]
    have hij := Fin.lt_def.mp (Finset.mem_Iio.mp hi); rw [hmj]
    by_cases hi1 : i.1 < 2 * k + 1
    · have hsr := (mem_signedRange_iff n s).mp
        ((eraseTopSingleton π h).subset_signedRange ⟨i.1, hi1⟩ hs); push_cast at *; omega
    · have hieq : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hieq, hodd, Finset.mem_singleton] at hs; push_cast at *; omega
  rw [OrderedSignedPartition.inv_def, OrderedSignedPartition.inv_def]
  change (∑ j : Fin (2 * k + 1), _) = ∑ j : Fin (2 * k + 3), g j
  conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    hzero_top (Fin.last (2 * k + 2)) (by simp),
    hzero_top (Fin.last (2 * k + 1)).castSucc (by simp), add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; have := j.2; dsimp only [g]
  refine Finset.sum_nbij (fun i : Fin (2 * k + 1) ↦ (⟨i.1, by omega⟩ : Fin (2 * k + 3)))
    (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_Iio.mpr
      (Fin.lt_def.mpr (by dsimp; exact Fin.lt_def.mp (Finset.mem_Iio.mp hi)))))
    (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab)) ?_ ?_
  · intro i hi; have hij := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
    dsimp only [Fin.val_castSucc] at hij
    exact ⟨⟨i.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_Iio.mpr
      (Fin.lt_def.mpr (by dsimp; exact hij))), rfl⟩
  · intro i _; rw [eraseTopSingleton_blocks, eraseTopSingleton_minAbs]
    have hje : (⟨j.1, by omega⟩ : Fin (2 * k + 3)) = j.castSucc.castSucc := Fin.ext rfl
    rw [hje]

/-- `maj` is preserved by `eraseTopSingleton`. -/
lemma maj_eraseTopSingleton {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) :
    (eraseTopSingleton π h).maj = π.maj := by
  have hblk_lt : ∀ x : Fin n,
      (π.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x.castSucc)).1 =
        ((eraseTopSingleton π h).blockOf ((x.1 + 1 : ℕ) : ℤ)
          (pos_succ_mem_signedRange x)).1 := fun x ↦ by
    let b := (eraseTopSingleton π h).blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x)
    have hmem : ((x.1 + 1 : ℕ) : ℤ) ∈ π.blocks ⟨b.1, by omega⟩ :=
      (eraseTopSingleton π h).mem_blocks_blockOf _ _
    rw [(π.blockOf_eq_iff _).mpr hmem]
  have hblk_top : π.blockOf (((Fin.last n).1 + 1 : ℕ) : ℤ)
      (pos_succ_mem_signedRange (Fin.last n)) = ⟨2 * k + 2, by omega⟩ := by
    rw [π.blockOf_eq_iff, h, Finset.mem_singleton]; simp
  rw [OrderedSignedPartition.maj_def (π := π.toOrderedSignedPartition), Fin.sum_univ_castSucc]
  have hno : ¬ ∃ y : Fin (n + 1), y < Fin.last n ∧
      π.blockOf (((Fin.last n).1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange (Fin.last n)) <
        π.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) := by
    rintro ⟨y, _, hlt⟩; rw [hblk_top] at hlt
    have hle := (π.blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)).2
    exact absurd (Fin.lt_def.mp hlt) (by dsimp; omega)
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hno, add_zero]
  exact (maj_prefix_congr π.toOrderedSignedPartition
    (eraseTopSingleton π h).toOrderedSignedPartition hblk_lt).symm

/-- Inserting `n + 1` into block `c` (and `-(n + 1)` into `pairPartner c`) of
`σ : StandardSignedPartition n (k + 1)` increases `inv` by `2 * (k + 1) - c.1`. -/
lemma inv_insertPair {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1)) :
    (insertPair σ c).inv = σ.inv + (2 * (k + 1) - c.1) := by
  have hterm : ∀ j : Fin (2 * (k + 1) + 1), ∀ i ∈ Finset.Iio j,
      #(((insertPair σ c).blocks i).filter fun s ↦ ((insertPair σ c).minAbs j : ℤ) ≤ s) =
        #((σ.blocks i).filter fun s ↦ (σ.minAbs j : ℤ) ≤ s) + if i = c then 1 else 0 := by
    intro j i _; rw [insertPair_minAbs]; have hmin_le := σ.minAbs_le j
    by_cases hic : i = c
    · subst hic
      have hfilt : ((insertPair σ i).blocks i).filter (fun s ↦ (σ.minAbs j : ℤ) ≤ s) =
          insert (n + 1 : ℤ) ((σ.blocks i).filter fun s ↦ (σ.minAbs j : ℤ) ≤ s) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_insert, mem_insertPair_blocks_iff]
        refine ⟨fun ⟨hs, hle⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hs with hs | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inr ⟨hs, hle⟩
          · exact Or.inl rfl
          · omega
        · rcases h with rfl | ⟨hs, hle⟩ <;> [exact ⟨Or.inr (Or.inl ⟨rfl, trivial⟩), by omega⟩;
            exact ⟨Or.inl hs, hle⟩]
      have hnot : (n + 1 : ℤ) ∉ (σ.blocks i).filter (fun s ↦ (σ.minAbs j : ℤ) ≤ s) := fun hm ↦ by
        have hsr := (mem_signedRange_iff n (n + 1 : ℤ)).mp
          (σ.subset_signedRange i (Finset.mem_filter.mp hm).1); omega
      rw [hfilt, Finset.card_insert_of_notMem hnot]; simp
    · have hfilt : ((insertPair σ c).blocks i).filter (fun s ↦ (σ.minAbs j : ℤ) ≤ s) =
          (σ.blocks i).filter (fun s ↦ (σ.minAbs j : ℤ) ≤ s) := by
        ext s; simp only [Finset.mem_filter, mem_insertPair_blocks_iff]
        exact ⟨fun ⟨hs, hle⟩ ↦ by rcases hs with hs | ⟨rfl, heq⟩ | ⟨rfl, _⟩ <;>
            [exact ⟨hs, hle⟩; exact absurd heq hic; omega], fun ⟨hs, hle⟩ ↦ ⟨Or.inl hs, hle⟩⟩
      rw [hfilt]; simp [hic]
  rw [OrderedSignedPartition.inv_def, OrderedSignedPartition.inv_def]
  have hsum_j : ∀ j : Fin (2 * (k + 1) + 1),
      ∑ i ∈ Finset.Iio j,
          #(((insertPair σ c).blocks i).filter fun s ↦ ((insertPair σ c).minAbs j : ℤ) ≤ s) =
        (∑ i ∈ Finset.Iio j, #((σ.blocks i).filter fun s ↦ (σ.minAbs j : ℤ) ≤ s)) +
          if c < j then 1 else 0 := fun j ↦ by
    rw [Finset.sum_congr rfl (fun i hi ↦ hterm j i hi), Finset.sum_add_distrib]
    congr 1; simp only [Finset.sum_ite_eq', Finset.mem_Iio]
  rw [Finset.sum_congr rfl (fun j _ ↦ hsum_j j), Finset.sum_add_distrib]
  congr 1
  have hcard : (∑ j : Fin (2 * (k + 1) + 1), if c < j then 1 else 0) = #(Finset.Ioi c) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext j; simp
  rw [hcard, Fin.card_Ioi]; omega

/-- Inserting `n + 1` into block `c` (and `-(n + 1)` into `pairPartner c`) of
`σ : StandardSignedPartition n (k + 1)` increases `maj` by
`if c.1 = 2 * (k + 1) then 0 else c.1 + 1`. -/
lemma maj_insertPair {n k : ℕ} (σ : StandardSignedPartition n (k + 1))
    (c : Fin (2 * (k + 1) + 1)) :
    (insertPair σ c).maj = σ.maj + if c.1 = 2 * (k + 1) then 0 else c.1 + 1 := by
  have hblk_mem : ∀ x : Fin n,
      ((insertPair σ c).blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x.castSucc)).1 =
        (σ.blockOf ((x.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange x)).1 := fun x ↦ by
    rw [insertPair_blockOf_of_mem σ c (pos_succ_mem_signedRange x)]
  rw [OrderedSignedPartition.maj_def, Fin.sum_univ_castSucc,
    maj_prefix_congr (insertPair σ c).toOrderedSignedPartition σ.toOrderedSignedPartition hblk_mem]
  congr 1
  have htop : (insertPair σ c).blockOf (((Fin.last n).1 + 1 : ℕ) : ℤ)
      (pos_succ_mem_signedRange (Fin.last n)) = c := by
    convert insertPair_blockOf_top σ c; simp
  rw [htop]
  by_cases hc : c.1 = 2 * (k + 1)
  · have hno : ¬ ∃ y : Fin (n + 1), y < Fin.last n ∧
        c < (insertPair σ c).blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) := by
      rintro ⟨y, _, hlt⟩
      have hle := ((insertPair σ c).blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y)).2
      exact absurd (Fin.lt_def.mp hlt) (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  · let m := σ.minAbs ⟨2 * (k + 1), by omega⟩
    have hm_pos := σ.minAbs_pos_of_ne_zero
      (show (⟨2 * (k + 1), by omega⟩ : Fin (2 * (k + 1) + 1)) ≠ 0 from
        Fin.ne_of_val_ne (by dsimp; omega))
    have hm_le := σ.minAbs_le ⟨2 * (k + 1), by omega⟩
    let y0 : Fin (n + 1) := ⟨m - 1, by omega⟩
    have hm_mem : ((y0.1 + 1 : ℕ) : ℤ) ∈ (insertPair σ c).blocks ⟨2 * (k + 1), by omega⟩ := by
      rw [mem_insertPair_blocks_iff]; refine Or.inl ?_
      have hstd := σ.minAbs_mem_even ⟨k, by omega⟩; dsimp only at hstd
      rwa [show ((y0.1 + 1 : ℕ) : ℤ) = (m : ℤ) by change ((m - 1 + 1 : ℕ) : ℤ) = (m : ℤ); omega]
    have hblk_y0 := ((insertPair σ c).blockOf_eq_iff (pos_succ_mem_signedRange y0)).mpr hm_mem
    have := c.2
    have hyes : ∃ y : Fin (n + 1), y < Fin.last n ∧
        c < (insertPair σ c).blockOf ((y.1 + 1 : ℕ) : ℤ) (pos_succ_mem_signedRange y) :=
      ⟨y0, Fin.mk_lt_mk.mpr (by omega),
        by rw [hblk_y0]; exact Fin.lt_def.mpr (by dsimp; omega)⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hyes h, ite_eq_right_iff.mpr fun h ↦ absurd h hc]

/-! ### 4. Type B Foata Involution and Main Bi-Mahonian Theorems -/

/-- Type B Foata involution $F : S_B(\langle n \rangle, k) \to S_B(\langle n \rangle, k)$.
Defined recursively on $n$: acts as the identity for $n = 0$ or $k = 0$; on
$S_B(\langle n + 1 \rangle, k + 1)$, if $S_{2(k+1)} = \{n + 1\}$, acts recursively on
$S_B(\langle n \rangle, k)$ and re-appends $\{-(n + 1)\}, \{n + 1\}$; otherwise erases
$\pm(n + 1)$, applies $F$ recursively on $S_B(\langle n \rangle, k + 1)$, and inserts $n + 1$
into `foataTarget k b` (with $-(n + 1)$ in its partner block), where $b$ is the block of $n + 1$
in $\pi$. -/
def foataB : {n k : ℕ} → StandardSignedPartition n k → StandardSignedPartition n k
  | 0, _, π => π
  | _ + 1, 0, π => π
  | n + 1, k + 1, π =>
    if h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)} then
      insertTopSingleton (foataB (eraseTopSingleton π h))
    else
      let b := π.blockOf (n + 1 : ℤ) (top_mem_signedRange n)
      insertPair (foataB (erasePair π h)) (foataTarget k b)

/-- `foataB` is the identity on $\langle 0 \rangle$. -/
@[simp, grind =] lemma foataB_zero {k : ℕ} (π : StandardSignedPartition 0 k) : foataB π = π := rfl

/-- `foataB` is the identity on 1-block partitions ($k = 0$). -/
@[simp, grind =] lemma foataB_zero_right {n : ℕ} (π : StandardSignedPartition n 0) :
    foataB π = π := by cases n <;> rfl

/-- Recursive unfolding of `foataB` in the top-singleton case. -/
lemma foataB_succ_singleton {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}) :
    foataB π = insertTopSingleton (foataB (eraseTopSingleton π h)) := by
  rw [foataB, dite_eq_left_of_eq_true (eq_true h)]

/-- Recursive unfolding of `foataB` in the non-singleton case. -/
lemma foataB_succ_nonSingleton {n k : ℕ} (π : StandardSignedPartition (n + 1) (k + 1))
    (h : π.blocks ⟨2 * k + 2, by omega⟩ ≠ {(n + 1 : ℤ)}) :
    foataB π = insertPair (foataB (erasePair π h))
      (foataTarget k (π.blockOf (n + 1 : ℤ) (top_mem_signedRange n))) := by
  rw [foataB, dite_eq_right_of_eq_false (eq_false h)]

/-- The Type B Foata map `foataB` is an involution ($F(F(\pi)) = \pi$) on
$S_B(\langle n \rangle, k)$. -/
@[simp, grind =] theorem foataB_foataB :
    ∀ {n k : ℕ} (π : StandardSignedPartition n k), foataB (foataB π) = π
  | 0, _, π => rfl
  | _ + 1, 0, π => by simp [foataB_zero_right]
  | n + 1, k + 1, π => by
    by_cases h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}
    · rw [foataB_succ_singleton π h]
      let σ' := foataB (eraseTopSingleton π h)
      have h' := insertTopSingleton_blocks_last σ'
      rw [foataB_succ_singleton (insertTopSingleton σ') h',
        eraseTopSingleton_insertTopSingleton σ' h']
      dsimp only [σ']
      rw [foataB_foataB (eraseTopSingleton π h), insertTopSingleton_eraseTopSingleton π h]
    · rw [foataB_succ_nonSingleton π h]
      let b := π.blockOf (n + 1 : ℤ) (top_mem_signedRange n)
      let σ' := foataB (erasePair π h)
      have h' := insertPair_ne_singleton σ' (foataTarget k b)
      rw [foataB_succ_nonSingleton (insertPair σ' (foataTarget k b)) h',
        erasePair_insertPair σ' (foataTarget k b) h',
        insertPair_blockOf_top σ' (foataTarget k b), foataTarget_foataTarget k b]
      dsimp only [σ']; rw [foataB_foataB (erasePair π h)]; exact insertPair_erasePair π h

/-- The Type B Foata involution as an explicit self-equivalence of $S_B(\langle n \rangle, k)$.
-/
def foataBEquiv (n k : ℕ) : StandardSignedPartition n k ≃ StandardSignedPartition n k where
  toFun := foataB
  invFun := foataB
  left_inv := foataB_foataB
  right_inv := foataB_foataB

/-- Forward application of `foataBEquiv`. -/
@[simp, grind =] lemma foataBEquiv_apply (n k : ℕ) (π : StandardSignedPartition n k) :
    foataBEquiv n k π = foataB π := rfl

/-- Inverse application of `foataBEquiv`. -/
@[simp, grind =] lemma foataBEquiv_symm_apply (n k : ℕ) (π : StandardSignedPartition n k) :
    (foataBEquiv n k).symm π = foataB π := rfl

/-- The Type B Foata involution sends inversion count to matrix major index:
$\mathrm{maj}(F(\pi)) = \mathrm{inv}(\pi)$. -/
@[simp, grind =] theorem maj_foataB :
    ∀ {n k : ℕ} (π : StandardSignedPartition n k), (foataB π).maj = π.inv
  | 0, _, π => by simp
  | _ + 1, 0, π => by simp
  | n + 1, k + 1, π => by
    by_cases h : π.blocks ⟨2 * k + 2, by omega⟩ = {(n + 1 : ℤ)}
    · rw [foataB_succ_singleton π h]
      let σ' := foataB (eraseTopSingleton π h)
      have h' := insertTopSingleton_blocks_last σ'
      have hmaj : (insertTopSingleton σ').maj = σ'.maj := by
        have h1 := maj_eraseTopSingleton (insertTopSingleton σ') h'
        rw [eraseTopSingleton_insertTopSingleton] at h1; exact h1.symm
      rw [hmaj]; dsimp only [σ']
      rw [maj_foataB (eraseTopSingleton π h), inv_eraseTopSingleton π h]
    · rw [foataB_succ_nonSingleton π h]
      let b := π.blockOf (n + 1 : ℤ) (top_mem_signedRange n)
      let σ' := foataB (erasePair π h)
      rw [maj_insertPair σ' (foataTarget k b)]; dsimp only [σ']
      rw [maj_foataB (erasePair π h), foataTarget_maj_cost k b]
      have hinv := inv_insertPair (erasePair π h) b
      rw [insertPair_erasePair π h] at hinv; exact hinv.symm

/-- The Type B Foata involution sends matrix major index to inversion count:
$\mathrm{inv}(F(\pi)) = \mathrm{maj}(\pi)$. -/
@[simp, grind =] theorem inv_foataB {n k : ℕ} (π : StandardSignedPartition n k) :
    (foataB π).inv = π.maj := by
  have h := maj_foataB (foataB π); rw [foataB_foataB] at h; exact h.symm

/-! ### 5. Table Benchmark Verification (`arXiv:2404.14439v1`, lines 431--459) -/

/-- Source benchmark input $\pi = 02\bar{2}/\bar{1}7/1\bar{7}/\bar{3}\bar{6}/36/\bar{4}5/4\bar{5}
\in S_B(\langle 7 \rangle, 3)$. -/
def examplePi : StandardSignedPartition 7 3 where
  blocks := ![{0, 2, -2}, {-1, 7}, {1, -7}, {-3, -6}, {3, 6}, {-4, 5}, {4, -5}]
  nonempty := by decide
  pairwiseDisjoint := fun i j hij ↦ by revert i j hij; decide
  biUnion_eq := by decide
  zero_mem_zeroBlock := by decide
  neg_mem_zeroBlock := by decide
  pair_neg_eq := by decide
  isStandard := by decide

/-- Source benchmark output $\sigma = F(\pi) =
05\bar{5}/\bar{1}26/1\bar{2}\bar{6}/\bar{3}\bar{7}/37/\bar{4}/4 \in S_B(\langle 7 \rangle, 3)$. -/
def exampleSigma : StandardSignedPartition 7 3 where
  blocks := ![{0, 5, -5}, {-1, 2, 6}, {1, -2, -6}, {-3, -7}, {3, 7}, {-4}, {4}]
  nonempty := by decide
  pairwiseDisjoint := fun i j hij ↦ by revert i j hij; decide
  biUnion_eq := by decide
  zero_mem_zeroBlock := by decide
  neg_mem_zeroBlock := by decide
  pair_neg_eq := by decide
  isStandard := by decide

/-- Verification of $F(\pi) = \sigma$ on the 7-element benchmark table. -/
theorem foataB_example : foataB examplePi = exampleSigma :=
  StandardSignedPartition.ext (funext fun i ↦ by fin_cases i <;> decide)

/-- Benchmark verification $\mathrm{inv}(\pi) = 10$. -/
theorem examplePi_inv : examplePi.inv = 10 := by decide

/-- Benchmark verification $\mathrm{maj}(F(\pi)) = 10$. -/
theorem exampleSigma_maj : exampleSigma.maj = 10 := by
  rw [← foataB_example, maj_foataB]; exact examplePi_inv

/-- Benchmark verification $\mathrm{inv}(F(\pi)) = 14$. -/
theorem exampleSigma_inv : exampleSigma.inv = 14 := by decide

/-- Benchmark verification $\mathrm{maj}(\pi) = 14$. -/
theorem examplePi_maj : examplePi.maj = 14 := by
  rw [← inv_foataB, foataB_example]; exact exampleSigma_inv

end Papers.arxiv_2404_14439
