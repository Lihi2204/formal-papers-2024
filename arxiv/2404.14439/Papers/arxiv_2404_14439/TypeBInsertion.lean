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

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2404_14439.TypeBSymmetry
import Mathlib.Algebra.BigOperators.Fin

/-!
# Type B Non-Singleton Top-Element Insertion and Block-Pair Helpers

This module provides the block-pair involution `partner`, boundary signed-partition defaults,
finite $q$-sum helpers, and the non-singleton top-element insertion/erasure equivalence used for
the inductive proofs of the type B generating functions in `arXiv:2404.14439v1` (Section 2,
lines 240--253 and 296--325).

## Main declarations

- `Papers.arxiv_2404_14439.OrderedSignedPartition.partner`: block-pair partner involution
  on `Fin (2 * K + 1)` fixing `0` and swapping `2i + 1 ↔ 2i + 2`.
- `topEl`, `IsSingletonTop`, `insertIntoBlock`: non-singleton top-element insertion adding
  `±(n + 1)` to an existing block pair of an ordered or standard signed partition.
- `inv_insertIntoBlock`, `losB'_insertIntoBlock`, `sum_ordered_nonSingletonTop`,
  `sum_standard_nonSingletonTop`: $\mathrm{inv}$ and $los_{B'}$ increments and factored sums over
  non-singleton-top partitions.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 240--253,
296--325):
- Non-singleton insertion/erasure infrastructure for the Sagan--Swanson $\mathrm{inv}$ and
  Acharyya $los_{B'}$ recurrences: `insertIntoBlock`, `inv_insertIntoBlock`,
  `losB'_insertIntoBlock`, `sum_ordered_nonSingletonTop`, `sum_standard_nonSingletonTop`.
-/

public section

namespace Papers.arxiv_2404_14439

open scoped Finset

/-! ### 1. Block-Pair Helpers, Boundary Cases, and $q$-Sum Identities -/

namespace OrderedSignedPartition

/-- Block-pair partner involution on `Fin (2 * K + 1)`: fixes `0` and swaps `2i + 1 ↔ 2i + 2`. -/
def partner {K : ℕ} : Fin (2 * K + 1) → Fin (2 * K + 1)
  | ⟨0, h⟩ => ⟨0, h⟩
  | ⟨m + 1, hm⟩ => if hm0 : m % 2 = 0 then ⟨m + 2, by omega⟩ else ⟨m, by omega⟩

@[simp, grind =] lemma partner_zero {K : ℕ} : partner (0 : Fin (2 * K + 1)) = 0 := by rfl

lemma partner_odd {K : ℕ} (i : Fin K) :
    partner (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * K + 1)) = ⟨2 * i.1 + 2, by omega⟩ := by
  have := i.isLt; dsimp only [partner]; split_ifs <;> first | rfl | omega

lemma partner_even {K : ℕ} (i : Fin K) :
    partner (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * K + 1)) = ⟨2 * i.1 + 1, by omega⟩ := by
  have := i.isLt; dsimp only [partner]; split_ifs <;> first | rfl | omega

end OrderedSignedPartition

open OrderedSignedPartition (partner partner_zero partner_odd partner_even)

/-- Every nonzero block index in `Fin (2 * K + 1)` is either `2q + 1` or `2q + 2`. -/
lemma nonzero_block_pair_cases {K : ℕ} {b : Fin (2 * K + 1)} (hb : b ≠ 0) :
    let q : Fin K := ⟨(b.1 - 1) / 2, by omega⟩
    b = ⟨2 * q.1 + 1, by omega⟩ ∨ b = ⟨2 * q.1 + 2, by omega⟩ := by
  rcases b with ⟨_ | m, hm⟩
  · exact absurd rfl hb
  · rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1 <;>
      [(exact .inl (Fin.ext (by dsimp; omega))); (exact .inr (Fin.ext (by dsimp; omega)))]

@[simp, grind =] lemma OrderedSignedPartition.partner_partner {K : ℕ} (b : Fin (2 * K + 1)) :
    partner (partner b) = b := by
  by_cases hb : b = 0
  · subst hb; rw [partner_zero, partner_zero]
  · rcases nonzero_block_pair_cases hb with h | h <;> rw [h] <;>
      [rw [partner_odd, partner_even]; rw [partner_even, partner_odd]]

open OrderedSignedPartition (partner_partner)

private lemma partner_eq_zero_iff {K : ℕ} (b : Fin (2 * K + 1)) : partner b = 0 ↔ b = 0 :=
  ⟨fun h ↦ by simpa [partner_partner] using congrArg partner h,
   fun h ↦ by subst h; rw [partner_zero]⟩

private lemma partner_ne_self {K : ℕ} {b : Fin (2 * K + 1)} (hb : b ≠ 0) : partner b ≠ b := by
  rcases nonzero_block_pair_cases hb with h | h <;> rw [h] <;>
    [(rw [partner_odd]; exact Fin.ne_of_val_ne (by dsimp; omega));
     (rw [partner_even]; exact Fin.ne_of_val_ne (by dsimp; omega))]

/-- Membership in `π.blocks (partner b)` is equivalent to negated membership in `π.blocks b`. -/
lemma mem_blocks_partner_iff {n K : ℕ} (π : OrderedSignedPartition n K) (b : Fin (2 * K + 1))
    (x : ℤ) : x ∈ π.blocks (partner b) ↔ -x ∈ π.blocks b := by
  by_cases hb : b = 0
  · subst hb; rw [partner_zero, π.neg_mem_zeroBlock_iff]
  · rcases nonzero_block_pair_cases hb with h | h <;> rw [h] <;>
      [rw [partner_odd, π.mem_pair_even_iff_neg_mem_odd];
       rw [partner_even, π.mem_pair_odd_iff_neg_mem_even]]

/-- Minimal absolute value is invariant under `partner`. -/
lemma minAbs_partner {n K : ℕ} (π : OrderedSignedPartition n K) (b : Fin (2 * K + 1)) :
    π.minAbs (partner b) = π.minAbs b := by
  by_cases hb : b = 0
  · subst hb; rw [partner_zero]
  · rcases nonzero_block_pair_cases hb with h | h <;> rw [h] <;>
      [rw [partner_odd, π.minAbs_pair_even]; rw [partner_even, ← π.minAbs_pair_even]]

/-- Minimal absolute value of any nonzero block equals that of its even pair partner. -/
lemma minAbs_nonzero_pair {n K : ℕ} (π : OrderedSignedPartition n K) {b : Fin (2 * K + 1)}
    (hb : b ≠ 0) : π.minAbs b = π.minAbs ⟨2 * ((b.1 - 1) / 2) + 2, by omega⟩ := by
  rcases nonzero_block_pair_cases hb with h | h <;>
    [exact (congrArg π.minAbs h).trans (π.minAbs_pair_even _).symm; exact congrArg π.minAbs h]

/-- Odd block index of pair `(r.1 - 1) / 2` equals `r` or `partner r`. -/
lemma odd_eq_block_or_partner {K : ℕ} {r : Fin (2 * K + 1)} (hr0 : r ≠ 0) :
    let i : Fin K := ⟨(r.1 - 1) / 2, by omega⟩
    (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * K + 1)) = r ∨
      (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * K + 1)) = partner r := by
  rcases nonzero_block_pair_cases hr0 with hr | hr <;>
    [exact .inl hr.symm; exact .inr ((partner_even _).symm.trans (congrArg partner hr.symm))]

/-- Even block index of pair `(r.1 - 1) / 2` equals `r` or `partner r`. -/
lemma even_eq_block_or_partner {K : ℕ} {r : Fin (2 * K + 1)} (hr0 : r ≠ 0) :
    let i : Fin K := ⟨(r.1 - 1) / 2, by omega⟩
    (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * K + 1)) = r ∨
      (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * K + 1)) = partner r := by
  rcases nonzero_block_pair_cases hr0 with hr | hr <;>
    [exact .inr ((partner_odd _).symm.trans (congrArg partner hr.symm)); exact .inl hr.symm]

/-- No ordered signed partition of `⟨0⟩` has `k + 1 ≥ 1` nonzero block pairs. -/
lemma isEmpty_ordered_zero_succ (k : ℕ) : IsEmpty (OrderedSignedPartition 0 (k + 1)) :=
  ⟨fun π ↦ by
    obtain ⟨x, hx⟩ := π.nonempty ⟨1, by omega⟩
    have hx0 := π.subset_signedRange ⟨1, by omega⟩ hx
    rw [signedRange_zero, Finset.mem_singleton] at hx0
    exact π.zero_notMem_of_ne_zero (Fin.ne_of_val_ne (Nat.succ_ne_zero 0)) (hx0 ▸ hx)⟩

/-- Unique ordered signed partition of `⟨n⟩` with 1 block (`k = 0`). -/
def orderedZeroDefault (n : ℕ) : OrderedSignedPartition n 0 :=
  { blocks := fun _ ↦ signedRange n, nonempty := fun _ ↦ ⟨0, zero_mem_signedRange n⟩,
    pairwiseDisjoint := fun _ _ _ ↦ by omega, biUnion_eq := by ext x; simp,
    zero_mem_zeroBlock := zero_mem_signedRange n,
    neg_mem_zeroBlock := fun hx ↦ (neg_mem_signedRange_iff n _).mpr hx,
    pair_neg_eq := fun i ↦ i.elim0 }

/-- Uniqueness of `OrderedSignedPartition n 0`. -/
lemma orderedZero_eq_default {n : ℕ} (π : OrderedSignedPartition n 0) :
    π = orderedZeroDefault n := by
  ext i x; obtain rfl : i = 0 := Fin.ext (by omega); dsimp [orderedZeroDefault]
  rw [← π.biUnion_eq]; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨j, hj⟩ ↦ (Fin.ext (by omega) : j = 0) ▸ hj⟩

/-- Unique standard signed partition of `⟨n⟩` with 1 block (`k = 0`). -/
def standardZeroDefault (n : ℕ) : StandardSignedPartition n 0 :=
  ⟨orderedZeroDefault n, ⟨fun i ↦ i.elim0, fun _ _ hab ↦ absurd (Fin.lt_def.mp hab) (by omega)⟩⟩

/-- Uniqueness of `StandardSignedPartition n 0`. -/
lemma standardZero_eq_default {n : ℕ} (ρ : StandardSignedPartition n 0) :
    ρ = standardZeroDefault n :=
  StandardSignedPartition.ext
    (congrArg OrderedSignedPartition.blocks (orderedZero_eq_default ρ.toOrderedSignedPartition))

/-- Sum of `q ^ r` over `r : Fin m` equals `[m]_q`. -/
lemma sum_fin_pow {A : Type*} [Semiring A] (q : A) (m : ℕ) :
    ∑ r : Fin m, q ^ r.1 = QAnalogue.qInt q m :=
  QAnalogue.qInt_def q m ▸ Finset.sum_nbij Fin.val (fun r _ ↦ Finset.mem_range.mpr r.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, Finset.mem_range.mp hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Reversed sum of `q ^ (m - r)` over `r : Fin (m + 1)` equals `[m + 1]_q`. -/
lemma sum_fin_pow_sub {A : Type*} [Semiring A] (q : A) (m : ℕ) :
    ∑ r : Fin (m + 1), q ^ (m - r.1) = QAnalogue.qInt q (m + 1) :=
  QAnalogue.qInt_def q (m + 1) ▸ Finset.sum_nbij (fun r : Fin (m + 1) ↦ m - r.1)
    (fun _ _ ↦ Finset.mem_range.mpr (by omega))
    (fun _ _ _ _ h ↦ Fin.ext (by dsimp only at h; omega))
    (fun x hx ↦ ⟨⟨m - x, by have := Finset.mem_range.mp hx; omega⟩,
      Finset.mem_univ _, by have := Finset.mem_range.mp hx; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Sum of `q ^ g p` over a bijection `g : Fin (k + 1) × Bool → Fin (2 * k + 2)` equals
`[2 * k + 2]_q`. -/
lemma sum_pairBool_eq {A : Type*} [Semiring A] (q : A) (k : ℕ) (g : Fin (k + 1) × Bool → ℕ)
    (hg : ∀ p, g p < 2 * k + 2) (hinj : Function.Injective g)
    (hsurj : ∀ x < 2 * k + 2, ∃ p, g p = x) :
    ∑ p : Fin (k + 1) × Bool, q ^ g p = QAnalogue.qInt q (2 * k + 2) :=
  QAnalogue.qInt_def q (2 * k + 2) ▸ Finset.sum_nbij g
    (fun p _ ↦ Finset.mem_range.mpr (hg p)) (fun _ _ _ _ h ↦ hinj h)
    (fun x hx ↦ let ⟨p, hp⟩ := hsurj x (Finset.mem_range.mp hx); ⟨p, Finset.mem_univ _, hp⟩)
    (fun _ _ ↦ rfl)

/-- Split a sum over `Fin (2 * k + 1)` into index `0` and adjacent `(2p + 1, 2p + 2)` pairs. -/
lemma sum_fin_odd_even {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Fin (2 * k + 1) → M) :
    ∑ b : Fin (2 * k + 1), f b =
      f 0 + ∑ p : Fin k, (f ⟨2 * p.1 + 1, by omega⟩ + f ⟨2 * p.1 + 2, by omega⟩) := by
  induction k with
  | zero =>
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by ext b; simp [Fin.ext_iff],
      Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  | succ k ih =>
    let emb : Fin (2 * k + 1) → Fin (2 * (k + 1) + 1) := fun b ↦ ⟨b.1, by omega⟩
    let a1 : Fin (2 * (k + 1) + 1) := ⟨2 * k + 1, by omega⟩
    let a2 : Fin (2 * (k + 1) + 1) := ⟨2 * k + 2, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (2 * (k + 1) + 1))) =
        insert a1 (insert a2 (Finset.univ.image emb)) := by
      ext ⟨v, hv⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and,
        Fin.ext_iff, emb, a1, a2, true_iff]
      rcases lt_or_ge v (2 * k + 1) with hlt | hge
      · exact .inr (.inr ⟨⟨v, hlt⟩, rfl⟩)
      · rcases show v = 2 * k + 1 ∨ v = 2 * k + 2 by omega with rfl | rfl <;> simp
    have ha1 : a1 ∉ insert a2 (Finset.univ.image emb) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, emb,
        a1, a2]
      rintro (h | ⟨b, hb⟩) <;> omega
    have ha2 : a2 ∉ Finset.univ.image emb := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, emb, a2]; omega
    rw [huniv, Finset.sum_insert ha1, Finset.sum_insert ha2,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)),
      ih (fun b ↦ f (emb b)), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.mk_zero, emb, a1, a2]; ac_rfl

/-- Number of elements `j : Fin m` with `j.1 < k` (for `k ≤ m`) equals `k`. -/
lemma card_filter_lt_fin {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    #(Finset.univ.filter fun j : Fin m ↦ j.1 < k) = k := by
  conv_rhs => rw [← Finset.card_fin k]
  exact Finset.card_bij (fun (j : Fin m) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun a _ ↦ ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)

/-- Number of elements `j : Fin m` with `k < j.1` (for `k < m`) equals `m - (k + 1)`. -/
lemma card_filter_gt_fin {m : ℕ} (k : ℕ) (hk : k < m) :
    #(Finset.univ.filter fun j : Fin m ↦ k < j.1) = m - (k + 1) := by
  conv_rhs => rw [← Finset.card_fin (m - (k + 1))]
  exact Finset.card_bij
    (fun (j : Fin m) hj ↦ (⟨j.1 - (k + 1), by
      have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (m - (k + 1))))
    (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
      have := Fin.mk.inj h; exact Fin.ext (by omega))
    (fun a _ ↦ ⟨⟨k + 1 + a.1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)

/-- Reindex a filtered finite sum along a constructive bijection `fwd : β ≃ {a // P a}`. -/
lemma sum_filter_bij {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (w : α → M) (fwd : β → α) (inv : ∀ a, P a → β)
    (hfwd_P : ∀ b, P (fwd b)) (hfwd_inj : ∀ b₁ b₂, fwd b₁ = fwd b₂ → b₁ = b₂)
    (hfwd_inv : ∀ a ha, fwd (inv a ha) = a) :
    ∑ a ∈ Finset.univ.filter P, w a = ∑ b : β, w (fwd b) :=
  (Finset.sum_nbij fwd (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd_P b⟩)
    (fun _ _ _ _ h ↦ hfwd_inj _ _ h)
    (fun a ha ↦ ⟨inv a (Finset.mem_filter.mp ha).2, Finset.mem_univ _, hfwd_inv a _⟩)
    (fun _ _ ↦ rfl)).symm

/-! ### 2. Non-Singleton Top-Element Insertion / Erasure -/

/-- Top positive integer `((n + 1 : ℕ) : ℤ)` inserted when passing from `⟨n⟩` to `⟨n + 1⟩`. -/
def topEl (n : ℕ) : ℤ := ((n + 1 : ℕ) : ℤ)

/-- Definitional expansion of `topEl`. -/
lemma topEl_def (n : ℕ) : topEl n = ((n + 1 : ℕ) : ℤ) := by rfl

/-- `topEl n` lies in `signedRange (n + 1)`. -/
lemma topEl_mem_signedRange (n : ℕ) : topEl n ∈ signedRange (n + 1) := by
  rw [mem_signedRange_iff, topEl_def]; omega

/-- `topEl n` cannot lie in any block of a partition of `⟨n⟩`. -/
lemma topEl_notMem_blocks {n K : ℕ} (π' : OrderedSignedPartition n K) (b : Fin (2 * K + 1)) :
    topEl n ∉ π'.blocks b := fun h ↦ by
  have := (mem_signedRange_iff n (topEl n)).mp (π'.subset_signedRange b h)
  rw [topEl_def] at this; omega

/-- `-topEl n` cannot lie in any block of a partition of `⟨n⟩`. -/
lemma neg_topEl_notMem_blocks {n K : ℕ} (π' : OrderedSignedPartition n K) (b : Fin (2 * K + 1)) :
    -topEl n ∉ π'.blocks b := fun h ↦ by
  have := (mem_signedRange_iff n (-topEl n)).mp (π'.subset_signedRange b h)
  rw [topEl_def] at this; omega

/-- Predicate holding when `n + 1` forms a singleton block `{n + 1}` in `π`. -/
def IsSingletonTop {n k : ℕ} (π : OrderedSignedPartition (n + 1) (k + 1)) : Prop :=
  π.blocks (π.blockOf (topEl n) (topEl_mem_signedRange n)) = {topEl n}

/-- Definitional expansion of `IsSingletonTop`. -/
lemma isSingletonTop_def {n k : ℕ} (π : OrderedSignedPartition (n + 1) (k + 1)) :
    IsSingletonTop π ↔ π.blocks (π.blockOf (topEl n) (topEl_mem_signedRange n)) = {topEl n} :=
  Iff.rfl

@[simp, grind =] lemma isSingletonTop_iff {n k : ℕ} (π : OrderedSignedPartition (n + 1) (k + 1)) :
    IsSingletonTop π ↔ π.blocks (π.blockOf (topEl n) (topEl_mem_signedRange n)) = {topEl n} :=
  Iff.rfl

/-- Extract the singleton-block equality from `IsSingletonTop`. -/
lemma IsSingletonTop.blocks_blockOf {n k : ℕ} {π : OrderedSignedPartition (n + 1) (k + 1)}
    (h : IsSingletonTop π) :
    π.blocks (π.blockOf (topEl n) (topEl_mem_signedRange n)) = {topEl n} :=
  (isSingletonTop_iff π).mp h

/-- Computable decidability of `IsSingletonTop`. -/
instance instDecidablePredIsSingletonTop {n k : ℕ} : DecidablePred (@IsSingletonTop n k) :=
  fun π ↦ decidable_of_iff
    (π.blocks (π.blockOf (topEl n) (topEl_mem_signedRange n)) = {topEl n})
    (isSingletonTop_iff π).symm

private def insertIntoBlockFun {n K : ℕ} (r : Fin (2 * K + 1)) (π' : OrderedSignedPartition n K)
    (b : Fin (2 * K + 1)) : Finset ℤ :=
  let s1 := if b = r then insert (topEl n) (π'.blocks b) else π'.blocks b
  if b = partner r then insert (-topEl n) s1 else s1

private lemma mem_insertIntoBlockFun_iff {n K : ℕ} (r : Fin (2 * K + 1))
    (π' : OrderedSignedPartition n K) (b : Fin (2 * K + 1)) (x : ℤ) :
    x ∈ insertIntoBlockFun r π' b ↔
      x ∈ π'.blocks b ∨ (b = r ∧ x = topEl n) ∨ (b = partner r ∧ x = -topEl n) := by
  dsimp only [insertIntoBlockFun]; split_ifs <;> simp <;> tauto

/-- Insert `n + 1` into block `r` and `-(n + 1)` into `partner r` of an ordered signed partition
`π' : OrderedSignedPartition n K`. -/
def insertIntoBlock {n K : ℕ} (r : Fin (2 * K + 1)) (π' : OrderedSignedPartition n K) :
    OrderedSignedPartition (n + 1) K where
  blocks := insertIntoBlockFun r π'
  nonempty b :=
    let ⟨y, hy⟩ := π'.nonempty b; ⟨y, (mem_insertIntoBlockFun_iff r π' b y).mpr (.inl hy)⟩
  pairwiseDisjoint b₁ b₂ hne := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases (mem_insertIntoBlockFun_iff r π' b₁ x).mp hx₁ with h₁ | ⟨hb1, hx1⟩ | ⟨hb1, hx1⟩ <;>
      rcases (mem_insertIntoBlockFun_iff r π' b₂ x).mp hx₂ with h₂ | ⟨hb2, hx2⟩ | ⟨hb2, hx2⟩
    · exact Finset.disjoint_left.mp (π'.pairwiseDisjoint hne) h₁ h₂
    · exact topEl_notMem_blocks π' b₁ (hx2 ▸ h₁)
    · exact neg_topEl_notMem_blocks π' b₁ (hx2 ▸ h₁)
    · exact topEl_notMem_blocks π' b₂ (hx1 ▸ h₂)
    · exact hne (hb1.trans hb2.symm)
    · rw [hx1, topEl] at hx2; omega
    · exact neg_topEl_notMem_blocks π' b₂ (hx1 ▸ h₂)
    · rw [hx1, topEl] at hx2; omega
    · exact hne (hb1.trans hb2.symm)
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_signedRange_iff,
      mem_insertIntoBlockFun_iff]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hb with hb | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        [(have := (mem_signedRange_iff n x).mp (π'.subset_signedRange b hb); omega);
         (rw [topEl]; omega); (rw [topEl]; omega)]
    · by_cases htop : x = topEl n
      · exact ⟨r, .inr (.inl ⟨rfl, htop⟩)⟩
      · by_cases hntop : x = -topEl n
        · exact ⟨partner r, .inr (.inr ⟨rfl, hntop⟩)⟩
        · have hxn : x ∈ signedRange n := by
            rw [mem_signedRange_iff]; rw [topEl] at htop hntop; omega
          obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp (π'.biUnion_eq.symm ▸ hxn)
          exact ⟨b, .inl hxb⟩
  zero_mem_zeroBlock := (mem_insertIntoBlockFun_iff r π' 0 0).mpr (.inl π'.zero_mem_zeroBlock)
  neg_mem_zeroBlock {x} hx := by
    rw [mem_insertIntoBlockFun_iff] at hx ⊢
    rcases hx with hx' | ⟨h0r, rfl⟩ | ⟨h0p, rfl⟩ <;>
      [exact .inl (π'.neg_mem_zeroBlock hx');
       exact .inr (.inr ⟨by rw [← h0r, partner_zero], rfl⟩);
       exact .inr (.inl ⟨((partner_eq_zero_iff r).mp h0p.symm).symm, neg_neg _⟩)]
  pair_neg_eq i := by
    ext x; simp only [Finset.mem_image, mem_insertIntoBlockFun_iff]
    let e : Fin (2 * K + 1) := ⟨2 * i.1 + 2, by omega⟩
    let o : Fin (2 * K + 1) := ⟨2 * i.1 + 1, by omega⟩
    have hpe : partner e = o := partner_even i; have hpo : partner o = e := partner_odd i
    refine ⟨?_, ?_⟩
    · rintro (hx' | ⟨rfl, rfl⟩ | ⟨hr, rfl⟩)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (π'.pair_neg_eq i ▸ hx')
        exact ⟨y, .inl hy, rfl⟩
      · exact ⟨-topEl n, .inr (.inr ⟨hpe.symm, rfl⟩), neg_neg _⟩
      · have hr' := congrArg partner hr; rw [partner_partner, hpe] at hr'
        exact ⟨topEl n, .inr (.inl ⟨hr', rfl⟩), rfl⟩
    · rintro ⟨y, hy' | ⟨rfl, rfl⟩ | ⟨hr, rfl⟩, rfl⟩
      · exact .inl (π'.pair_neg_eq i ▸ Finset.mem_image_of_mem _ hy')
      · exact .inr (.inr ⟨hpo.symm, rfl⟩)
      · have hr' := congrArg partner hr; rw [partner_partner, hpo] at hr'
        exact .inr (.inl ⟨hr', neg_neg _⟩)

private lemma blockOf_top_insertIntoBlock {n K : ℕ} (r : Fin (2 * K + 1))
    (π' : OrderedSignedPartition n K) :
    (insertIntoBlock r π').blockOf (topEl n) (topEl_mem_signedRange n) = r :=
  (OrderedSignedPartition.blockOf_eq_iff _ _).mpr
    ((mem_insertIntoBlockFun_iff r π' r (topEl n)).mpr (.inr (.inl ⟨rfl, rfl⟩)))

private lemma not_isSingletonTop_insertIntoBlock {n k : ℕ} (r : Fin (2 * (k + 1) + 1))
    (π' : OrderedSignedPartition n (k + 1)) : ¬ IsSingletonTop (insertIntoBlock r π') := by
  rw [isSingletonTop_iff, blockOf_top_insertIntoBlock]
  intro hsing; obtain ⟨y, hy⟩ := π'.nonempty r
  have hy' : y ∈ (insertIntoBlock r π').blocks r :=
    (mem_insertIntoBlockFun_iff r π' r y).mpr (.inl hy)
  rw [hsing, Finset.mem_singleton] at hy'; exact topEl_notMem_blocks π' r (hy' ▸ hy)

private lemma minAbs_insertIntoBlock {n K : ℕ} (r : Fin (2 * K + 1))
    (π' : OrderedSignedPartition n K) (j : Fin (2 * K + 1)) :
    (insertIntoBlock r π').minAbs j = π'.minAbs j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hax⟩ := π'.exists_mem_natAbs_eq_minAbs j
    exact hax ▸ (insertIntoBlock r π').minAbs_le_natAbs_of_mem
      ((mem_insertIntoBlockFun_iff r π' j x).mpr (.inl hx))
  · obtain ⟨x, hx, hax⟩ := (insertIntoBlock r π').exists_mem_natAbs_eq_minAbs j
    rcases (mem_insertIntoBlockFun_iff r π' j x).mp hx with hx' | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      [exact hax ▸ π'.minAbs_le_natAbs_of_mem hx';
       (have := π'.minAbs_le j; rw [← hax, topEl]; omega);
       (have := π'.minAbs_le j; rw [← hax, topEl]; omega)]

private lemma isStandard_insertIntoBlock_iff {n K : ℕ} (r : Fin (2 * K + 1))
    (π' : OrderedSignedPartition n K) : (insertIntoBlock r π').IsStandard ↔ π'.IsStandard := by
  simp only [OrderedSignedPartition.isStandard_iff, minAbs_insertIntoBlock]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  change _ ∈ insertIntoBlockFun r π' _ ↔ _; rw [mem_insertIntoBlockFun_iff]
  refine ⟨?_, .inl⟩; rintro (h | ⟨_, hm⟩ | ⟨_, hm⟩)
  · exact h
  · exfalso; have := π'.minAbs_le ⟨2 * i.1 + 2, by omega⟩; rw [topEl] at hm; omega
  · exfalso; have := π'.minAbs_le ⟨2 * i.1 + 2, by omega⟩; rw [topEl] at hm; omega

private lemma card_filter_le_insertIntoBlock {n K : ℕ} (r : Fin (2 * K + 1))
    (π' : OrderedSignedPartition n K) (i j : Fin (2 * K + 1)) :
    #(((insertIntoBlock r π').blocks i).filter fun s ↦
        ((insertIntoBlock r π').minAbs j : ℤ) ≤ s) =
      #((π'.blocks i).filter fun s ↦ (π'.minAbs j : ℤ) ≤ s) + if i = r then 1 else 0 := by
  rw [minAbs_insertIntoBlock]
  have hm_le : (π'.minAbs j : ℤ) ≤ topEl n := by have := π'.minAbs_le j; rw [topEl]; omega
  have hneg_lt : ¬ (π'.minAbs j : ℤ) ≤ -topEl n := by rw [topEl]; omega
  by_cases hir : i = r
  · subst hir
    have hfilt : ((insertIntoBlock i π').blocks i).filter (fun s ↦ (π'.minAbs j : ℤ) ≤ s) =
        insert (topEl n) ((π'.blocks i).filter fun s ↦ (π'.minAbs j : ℤ) ≤ s) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_insert]
      change s ∈ insertIntoBlockFun i π' i ∧ _ ↔ _; rw [mem_insertIntoBlockFun_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hs | ⟨_, rfl⟩ | ⟨_, rfl⟩, hle⟩
        · exact .inr ⟨hs, hle⟩
        · exact .inl rfl
        · exact absurd hle hneg_lt
      · rintro (rfl | ⟨hs, hle⟩)
        · exact ⟨.inr (.inl ⟨rfl, rfl⟩), hm_le⟩
        · exact ⟨.inl hs, hle⟩
    rw [hfilt, Finset.card_insert_of_notMem fun hm ↦
      topEl_notMem_blocks π' i (Finset.mem_filter.mp hm).1]
    simp only [↓reduceIte]
  · have hfilt : ((insertIntoBlock r π').blocks i).filter (fun s ↦ (π'.minAbs j : ℤ) ≤ s) =
        (π'.blocks i).filter fun s ↦ (π'.minAbs j : ℤ) ≤ s := by
      ext s; simp only [Finset.mem_filter]
      change s ∈ insertIntoBlockFun r π' i ∧ _ ↔ _; rw [mem_insertIntoBlockFun_iff]
      refine ⟨?_, fun ⟨hs, hle⟩ ↦ ⟨.inl hs, hle⟩⟩; rintro ⟨hs | ⟨hi, _⟩ | ⟨_, rfl⟩, hle⟩
      · exact ⟨hs, hle⟩
      · exact absurd hi hir
      · exact absurd hle hneg_lt
    rw [hfilt, ite_eq_right_iff.mpr fun h ↦ absurd h hir, add_zero]

/-- Increment of `inv` under inserting `±(n + 1)` into block pair `(r, partner r)`. -/
lemma inv_insertIntoBlock {n K : ℕ} (r : Fin (2 * K + 1)) (π' : OrderedSignedPartition n K) :
    (insertIntoBlock r π').inv = π'.inv + (2 * K - r.1) := by
  rw [OrderedSignedPartition.inv_def, OrderedSignedPartition.inv_def]
  simp_rw [card_filter_le_insertIntoBlock, Finset.sum_add_distrib]; congr 1
  have hcount : ∑ j : Fin (2 * K + 1), ∑ i ∈ Finset.Iio j, (if i = r then 1 else 0) =
      #(Finset.univ.filter fun j : Fin (2 * K + 1) ↦ r.1 < j.1) := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hrj : r < j <;> simp [hrj, Finset.mem_Iio]
  rw [hcount, card_filter_gt_fin r.1 r.isLt]; omega

/-- Increment of `losB'` under inserting `±(n + 1)` into block pair `(r, partner r)`. -/
lemma losB'_insertIntoBlock {n K : ℕ} (r : Fin (2 * K + 1)) (π' : OrderedSignedPartition n K) :
    (insertIntoBlock r π').losB' = π'.losB' + r.1 := by
  rw [OrderedSignedPartition.losB'_def, OrderedSignedPartition.losB'_def]
  simp_rw [card_filter_le_insertIntoBlock, Finset.sum_add_distrib]; congr 1
  have hcount : ∑ j : Fin (2 * K + 1), ∑ i ∈ Finset.Ioi j, (if i = r then 1 else 0) =
      #(Finset.univ.filter fun j : Fin (2 * K + 1) ↦ j.1 < r.1) := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjr : j < r <;> simp [hjr, Finset.mem_Ioi]
  rw [hcount]; exact card_filter_lt_fin r.1 (Nat.le_of_lt r.isLt)

private def eraseFromBlock {n k : ℕ} (π : OrderedSignedPartition (n + 1) (k + 1))
    (h : ¬ IsSingletonTop π) : OrderedSignedPartition n (k + 1) where
  blocks b := ((π.blocks b).erase (topEl n)).erase (-topEl n)
  nonempty b := by
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨0, Finset.mem_erase.mpr
        ⟨by rw [topEl]; omega, Finset.mem_erase.mpr ⟨by rw [topEl]; omega, π.zero_mem_zeroBlock⟩⟩⟩
    · by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨x, hx⟩ := π.nonempty b
      have hsing : ∀ y ∈ π.blocks b, y = topEl n ∨ y = -topEl n := fun y hy ↦ by
        by_contra hny; have hy' : y ∈ ((π.blocks b).erase (topEl n)).erase (-topEl n) :=
          Finset.mem_erase.mpr ⟨by tauto, Finset.mem_erase.mpr ⟨by tauto, hy⟩⟩
        rw [hempty] at hy'; exact Finset.notMem_empty _ hy'
      have hn_both : ¬ (topEl n ∈ π.blocks b ∧ -topEl n ∈ π.blocks b) := by
        rintro ⟨ht, hnt⟩
        have ht' := (mem_blocks_partner_iff π b _).mpr (by simpa using hnt)
        exact Finset.disjoint_left.mp (π.pairwiseDisjoint (partner_ne_self hb0)) ht' ht
      rcases hsing x hx with rfl | rfl
      · have hnt : -topEl n ∉ π.blocks b := fun hm ↦ hn_both ⟨hx, hm⟩
        have hEq : π.blocks b = {topEl n} := Finset.ext fun y ↦
          ⟨fun hy ↦ Finset.mem_singleton.mpr
            ((hsing y hy).resolve_right fun heq ↦ hnt (heq ▸ hy)),
           fun hy ↦ Finset.mem_singleton.mp hy ▸ hx⟩
        exact h (by rw [isSingletonTop_iff, (π.blockOf_eq_iff _).mpr hx, hEq])
      · have htp : topEl n ∈ π.blocks (partner b) :=
          (mem_blocks_partner_iff π b _).mpr (by simpa using hx)
        have hEqp : π.blocks (partner b) = {topEl n} := by
          ext y; simp only [Finset.mem_singleton, mem_blocks_partner_iff]
          refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ by simpa using hx⟩
          have ht : topEl n ∉ π.blocks b := fun hm ↦ hn_both ⟨hm, hx⟩
          have hy' := (hsing (-y) hy).resolve_left fun heq ↦ ht (heq ▸ hy); omega
        exact h (by rw [isSingletonTop_iff, (π.blockOf_eq_iff _).mpr htp, hEqp])
  pairwiseDisjoint _ _ hne := (π.pairwiseDisjoint hne).mono
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  biUnion_eq := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
      mem_signedRange_iff]
    refine ⟨fun ⟨b, h1, h2, hxb⟩ ↦ ?_, fun ⟨hx1, hxn⟩ ↦ ?_⟩
    · have := (mem_signedRange_iff (n + 1) x).mp (π.subset_signedRange b hxb)
      rw [topEl] at h1 h2; omega
    · have hx' : x ∈ signedRange (n + 1) := (mem_signedRange_iff (n + 1) x).mpr (by omega)
      exact ⟨π.blockOf x hx', by rw [topEl]; omega, by rw [topEl]; omega,
        π.mem_blocks_blockOf x hx'⟩
  zero_mem_zeroBlock := Finset.mem_erase.mpr
    ⟨by rw [topEl]; omega, Finset.mem_erase.mpr ⟨by rw [topEl]; omega, π.zero_mem_zeroBlock⟩⟩
  neg_mem_zeroBlock {x} hx := by
    simp only [Finset.mem_erase] at hx ⊢; exact ⟨by omega, by omega, π.neg_mem_zeroBlock hx.2.2⟩
  pair_neg_eq i := by
    ext x; simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨_, _, hx⟩ ↦ ?_, fun ⟨y, ⟨_, _, hy⟩, hyx⟩ ↦ ?_⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (π.pair_neg_eq i ▸ hx)
      exact ⟨y, ⟨by omega, by omega, hy⟩, hyx⟩
    · exact ⟨by omega, by omega, hyx ▸ π.pair_neg_eq i ▸ Finset.mem_image_of_mem _ hy⟩

private lemma insertIntoBlock_eraseFromBlock {n k : ℕ}
    (π : OrderedSignedPartition (n + 1) (k + 1)) (h : ¬ IsSingletonTop π) :
    insertIntoBlock (π.blockOf (topEl n) (topEl_mem_signedRange n)) (eraseFromBlock π h) = π := by
  ext b x; change x ∈ insertIntoBlockFun _ (eraseFromBlock π h) b ↔ x ∈ π.blocks b
  rw [mem_insertIntoBlockFun_iff]; dsimp only [eraseFromBlock]; simp only [Finset.mem_erase]
  have htr := π.mem_blocks_blockOf (topEl n) (topEl_mem_signedRange n)
  have hntr : -topEl n ∈ π.blocks (partner (π.blockOf (topEl n) (topEl_mem_signedRange n))) := by
    rw [mem_blocks_partner_iff]; simp [htr]
  refine ⟨?_, fun hxb ↦ ?_⟩
  · rintro (⟨_, _, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hb
    · exact htr
    · exact hntr
  · by_cases h1 : x = topEl n
    · subst h1; exact .inr (.inl ⟨((π.blockOf_eq_iff _).mpr hxb).symm, rfl⟩)
    · by_cases h2 : x = -topEl n
      · subst h2
        have hpr : π.blockOf (topEl n) (topEl_mem_signedRange n) = partner b :=
          (π.blockOf_eq_iff _).mpr (by rw [mem_blocks_partner_iff]; simpa using hxb)
        exact .inr (.inr ⟨by rw [hpr, partner_partner], rfl⟩)
      · exact .inl ⟨h2, h1, hxb⟩

private lemma eraseFromBlock_insertIntoBlock {n k : ℕ} (r : Fin (2 * (k + 1) + 1))
    (π' : OrderedSignedPartition n (k + 1)) :
    eraseFromBlock (insertIntoBlock r π') (not_isSingletonTop_insertIntoBlock r π') = π' := by
  ext b x; dsimp only [eraseFromBlock, insertIntoBlock]
  simp only [Finset.mem_erase, mem_insertIntoBlockFun_iff]
  refine ⟨?_, fun hx ↦ ⟨fun h ↦ neg_topEl_notMem_blocks π' b (h ▸ hx),
    fun h ↦ topEl_notMem_blocks π' b (h ▸ hx), .inl hx⟩⟩
  rintro ⟨h1, h2, hx | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact hx
  · exact absurd rfl h2
  · exact absurd rfl h1

private lemma nonSingletonTop_inj {n k : ℕ} {r₁ r₂ : Fin (2 * (k + 1) + 1)}
    {π₁ π₂ : OrderedSignedPartition n (k + 1)}
    (h : insertIntoBlock r₁ π₁ = insertIntoBlock r₂ π₂) : r₁ = r₂ ∧ π₁ = π₂ := by
  have hr : r₁ = r₂ := by
    rw [← blockOf_top_insertIntoBlock r₁ π₁, ← blockOf_top_insertIntoBlock r₂ π₂, h]
  subst hr; refine ⟨rfl, ?_⟩
  rw [← eraseFromBlock_insertIntoBlock r₁ π₁, ← eraseFromBlock_insertIntoBlock r₁ π₂]; congr 1

/-- Factorization of `∑ q ^ stat π` over non-singleton-top ordered signed partitions in
`OrderedSignedPartition (n + 1) (k + 1)`. -/
lemma sum_ordered_nonSingletonTop {A : Type*} [CommSemiring A] (q : A) (n k : ℕ)
    (stat : ∀ {m r}, OrderedSignedPartition m r → ℕ) (c : Fin (2 * (k + 1) + 1) → ℕ)
    (hstat : ∀ (r : Fin (2 * (k + 1) + 1)) (π' : OrderedSignedPartition n (k + 1)),
      stat (insertIntoBlock r π') = stat π' + c r) :
    ∑ π ∈ (Finset.univ : Finset (OrderedSignedPartition (n + 1) (k + 1))).filter
        (fun π ↦ ¬ IsSingletonTop π), q ^ stat π =
      (∑ r : Fin (2 * (k + 1) + 1), q ^ c r) *
        ∑ π' : OrderedSignedPartition n (k + 1), q ^ stat π' := by
  rw [sum_filter_bij (fun π ↦ ¬ IsSingletonTop π) (fun π ↦ q ^ stat π)
    (fun p : Fin (2 * (k + 1) + 1) × OrderedSignedPartition n (k + 1) ↦ insertIntoBlock p.1 p.2)
    (fun π hns ↦ (π.blockOf (topEl n) (topEl_mem_signedRange n), eraseFromBlock π hns))
    (fun p ↦ not_isSingletonTop_insertIntoBlock p.1 p.2)
    (by rintro ⟨r₁, π₁⟩ ⟨r₂, π₂⟩ h; rcases nonSingletonTop_inj h with ⟨rfl, rfl⟩; rfl)
    (fun π hns ↦ insertIntoBlock_eraseFromBlock π hns), Fintype.sum_prod_type]
  simp_rw [hstat, pow_add, ← Finset.sum_mul]; rw [← Finset.mul_sum, mul_comm]

private lemma isStandard_eraseFromBlock {n k : ℕ}
    (ρ : StandardSignedPartition (n + 1) (k + 1))
    (h : ¬ IsSingletonTop ρ.toOrderedSignedPartition) :
    (eraseFromBlock ρ.toOrderedSignedPartition h).IsStandard := by
  refine (isStandard_insertIntoBlock_iff
    (ρ.toOrderedSignedPartition.blockOf (topEl n) (topEl_mem_signedRange n))
    (eraseFromBlock ρ.toOrderedSignedPartition h)).mp ?_
  rw [insertIntoBlock_eraseFromBlock]
  exact ρ.isStandard

/-- Factorization of `∑ q ^ stat ρ` over non-singleton-top standard signed partitions in
`StandardSignedPartition (n + 1) (k + 1)`. -/
lemma sum_standard_nonSingletonTop {A : Type*} [CommSemiring A] (q : A) (n k : ℕ)
    (stat : ∀ {m r}, OrderedSignedPartition m r → ℕ) (c : Fin (2 * (k + 1) + 1) → ℕ)
    (hstat : ∀ (r : Fin (2 * (k + 1) + 1)) (ρ' : StandardSignedPartition n (k + 1)),
      stat (insertIntoBlock r ρ'.toOrderedSignedPartition) = stat ρ'.1 + c r) :
    ∑ ρ ∈ (Finset.univ : Finset (StandardSignedPartition (n + 1) (k + 1))).filter
        (fun ρ ↦ ¬ IsSingletonTop ρ.toOrderedSignedPartition), q ^ stat ρ.1 =
      (∑ r : Fin (2 * (k + 1) + 1), q ^ c r) *
        ∑ ρ' : StandardSignedPartition n (k + 1), q ^ stat ρ'.1 := by
  rw [sum_filter_bij
    (fun ρ : StandardSignedPartition (n + 1) (k + 1) ↦
      ¬ IsSingletonTop ρ.toOrderedSignedPartition)
    (fun ρ ↦ q ^ stat ρ.1)
    (fun p : Fin (2 * (k + 1) + 1) × StandardSignedPartition n (k + 1) ↦
      ⟨insertIntoBlock p.1 p.2.toOrderedSignedPartition,
       (isStandard_insertIntoBlock_iff p.1 _).mpr p.2.isStandard⟩)
    (fun ρ hns ↦
      (ρ.blockOf (topEl n) (topEl_mem_signedRange n),
        ⟨eraseFromBlock ρ.toOrderedSignedPartition hns, isStandard_eraseFromBlock ρ hns⟩))
    (fun p ↦ not_isSingletonTop_insertIntoBlock p.1 p.2.toOrderedSignedPartition)
    (by
      rintro ⟨r₁, ρ₁⟩ ⟨r₂, ρ₂⟩ h
      rcases nonSingletonTop_inj (congrArg StandardSignedPartition.toOrderedSignedPartition h)
        with ⟨rfl, hord⟩
      exact Prod.ext rfl
        (StandardSignedPartition.ext (congrArg OrderedSignedPartition.blocks hord)))
    (fun ρ hns ↦ StandardSignedPartition.ext
      (congrArg OrderedSignedPartition.blocks
        (insertIntoBlock_eraseFromBlock ρ.toOrderedSignedPartition hns))),
    Fintype.sum_prod_type]
  simp_rw [hstat, pow_add, ← Finset.sum_mul]; rw [← Finset.mul_sum, mul_comm]

end Papers.arxiv_2404_14439
