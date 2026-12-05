module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_08274.KeyLemma

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Counting Pairwise Non-Orthogonal Non-Self-Orthogonal Sets

This module formalizes Section 4.2 Part 3 of Dror Chawin and Ishay
Haviv, *Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v1`), under standard Lean
axioms:

1. **Isotropic sets in $\mathbb{F}_p^n$ (`\cite{Zame70}`)**:
   `Papers.arxiv_2402_08274.exists_isotropic_finset_zmod` and
   `Papers.arxiv_2402_08274.exists_isotropic_finset_card_ge_rpow`, constructing a self-orthogonal
   pairwise orthogonal set $A \subseteq \mathbb{F}_p^{t-1}$ of size $|A| \ge p^{t/2 - 2}$ via
   four-coordinate blocks using $a^2 + b^2 = -1$ (`ZMod.sq_add_sq`).
2. **Counting pairwise non-orthogonal non-self-orthogonal sets**:
   `Papers.arxiv_2402_08274.IsPairwiseNonOrthogonalFinset`,
   `Papers.arxiv_2402_08274.pairwiseNonOrthogonalFamily`,
   `Papers.arxiv_2402_08274.pairwiseNonOrthogonalFamilyCard`, the $t = 0$ base evaluation
   `Papers.arxiv_2402_08274.pairwiseNonOrthogonalFamilyCard_zero`, the lower bound
   `Papers.arxiv_2402_08274.two_rpow_le_pairwiseNonOrthogonalFamilyCard`, the key-lemma upper
   bound `Papers.arxiv_2402_08274.pairwiseNonOrthogonalFamilyCard_le_of_keyLemma`, and the
   asymptotic two-sided bound
   `Papers.arxiv_2402_08274.exists_consts_pairwiseNonOrthogonalFamilyCard_bounds`
   ($2^{c_1 p^{t/2}} \le N_{p, t} \le 2^{c_2 p^{t/2}}$ for all $t \ge 1$).

## Source correspondence

Corresponds to `nearly.tex` (`arXiv:2402.08274v1`), Section 4.2,
Theorem 4.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### Counting Pairwise Non-Orthogonal Non-Self-Orthogonal Sets -/

section Counting

private def fourBlockVec {p m : ℕ} (a b : ZMod p) (c : Fin m → ZMod p × ZMod p) :
    Fin (m * 4) → ZMod p :=
  fun idx ↦
    let k := (finProdFinEquiv.symm idx).1
    let r := (finProdFinEquiv.symm idx).2
    match r with
    | ⟨0, _⟩ => (c k).1
    | ⟨1, _⟩ => (c k).2
    | ⟨2, _⟩ => a * (c k).1 - b * (c k).2
    | ⟨3, _⟩ => b * (c k).1 + a * (c k).2

private lemma fourBlockVec_injective {p m : ℕ} (a b : ZMod p) :
    Function.Injective (fourBlockVec a b : (Fin m → ZMod p × ZMod p) → Fin (m * 4) → ZMod p) := by
  intro c₁ c₂ h
  ext k : 1
  refine Prod.ext ?_ ?_
  · have h0 := congrFun h (finProdFinEquiv (k, (0 : Fin 4)))
    simpa [fourBlockVec] using h0
  · have h1 := congrFun h (finProdFinEquiv (k, (1 : Fin 4)))
    simpa [fourBlockVec] using h1

private lemma dotProduct_fourBlockVec {p m : ℕ} {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    (c₁ c₂ : Fin m → ZMod p × ZMod p) :
    fourBlockVec a b c₁ ⬝ᵥ fourBlockVec a b c₂ = 0 := by
  simp only [dotProduct]
  rw [Fintype.sum_equiv finProdFinEquiv.symm
    (fun idx ↦ fourBlockVec a b c₁ idx * fourBlockVec a b c₂ idx)
    (fun qr : Fin m × Fin 4 ↦
      fourBlockVec a b c₁ (finProdFinEquiv qr) * fourBlockVec a b c₂ (finProdFinEquiv qr))
    (fun idx ↦ by rw [Equiv.apply_symm_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Fin.sum_univ_four]
  simp only [fourBlockVec, Equiv.symm_apply_apply]
  have h1 : (1 : ZMod p) + (a ^ 2 + b ^ 2) = 0 := by
    rw [hab, add_neg_cancel]
  calc (c₁ k).1 * (c₂ k).1 + (c₁ k).2 * (c₂ k).2 +
        (a * (c₁ k).1 - b * (c₁ k).2) * (a * (c₂ k).1 - b * (c₂ k).2) +
        (b * (c₁ k).1 + a * (c₁ k).2) * (b * (c₂ k).1 + a * (c₂ k).2)
      = ((1 : ZMod p) + (a ^ 2 + b ^ 2)) * ((c₁ k).1 * (c₂ k).1 + (c₁ k).2 * (c₂ k).2) := by
        ring
    _ = 0 := by rw [h1, zero_mul]

/-- For any prime `p` and dimension `n : ℕ`, there exists a finite set `A : Finset (Fin n → ZMod p)`
of pairwise orthogonal self-orthogonal vectors (`∀ x ∈ A, ∀ y ∈ A, x ⬝ᵥ y = 0`) of cardinality
`A.card = p ^ (2 * (n / 4))`. -/
theorem exists_isotropic_finset_zmod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ A : Finset (Fin n → ZMod p),
      A.card = p ^ (2 * (n / 4)) ∧ ∀ x ∈ A, ∀ y ∈ A, x ⬝ᵥ y = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  let m := n / 4
  have hm_le : m * 4 ≤ n := Nat.div_mul_le_self n 4
  let emb : (Fin m → ZMod p × ZMod p) ↪ (Fin n → ZMod p) :=
    ⟨fun c ↦ padZeroVec hm_le (fourBlockVec a b c),
      (padZeroVec_injective hm_le).comp (fourBlockVec_injective a b)⟩
  let A : Finset (Fin n → ZMod p) := Finset.univ.map emb
  refine ⟨A, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, ZMod.card, ← sq, ← pow_mul]
  · intro x hx y hy
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_map.mp hy
    change padZeroVec hm_le (fourBlockVec a b c₁) ⬝ᵥ
      padZeroVec hm_le (fourBlockVec a b c₂) = 0
    rw [dotProduct_padZeroVec, dotProduct_fourBlockVec hab]

/-- For any prime `p` and integer `t ≥ 1`, there exists a finite set
`A : Finset (Fin (t - 1) → ZMod p)` of pairwise orthogonal self-orthogonal vectors with
`(p : ℝ) ^ ((t : ℝ) / 2 - 2) ≤ (A.card : ℝ)`. -/
theorem exists_isotropic_finset_card_ge_rpow (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 1 ≤ t) :
    ∃ A : Finset (Fin (t - 1) → ZMod p),
      (p : ℝ) ^ ((t : ℝ) / 2 - 2) ≤ (A.card : ℝ) ∧ ∀ x ∈ A, ∀ y ∈ A, x ⬝ᵥ y = 0 := by
  obtain ⟨A, hcard, horth⟩ := exists_isotropic_finset_zmod p (t - 1)
  refine ⟨A, ?_, horth⟩
  rw [hcard, Nat.cast_pow, ← Real.rpow_natCast]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hdiv : t - 1 ≤ 4 * ((t - 1) / 4) + 3 := by
    have hmod : (t - 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have heq := Nat.div_add_mod (t - 1) 4
    omega
  have hnat : (t : ℝ) - 4 ≤ ((4 * ((t - 1) / 4) : ℕ) : ℝ) := by
    have hle : t ≤ 4 * ((t - 1) / 4) + 4 := by omega
    have hleR : (t : ℝ) ≤ ((4 * ((t - 1) / 4) + 4 : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hleR ⊢
    linarith
  push_cast at hnat ⊢
  linarith

/-- A finite set of vectors `S : Finset (Fin d → F)` consists of non-self-orthogonal vectors that
are pairwise non-orthogonal when `u ⬝ᵥ v ≠ 0` for all `u ∈ S` and `v ∈ S`. -/
def IsPairwiseNonOrthogonalFinset {d : ℕ} {F : Type*} [Semiring F]
    (S : Finset (Fin d → F)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ v ≠ 0

/-- Definitional unfolding of `IsPairwiseNonOrthogonalFinset`. -/
lemma isPairwiseNonOrthogonalFinset_def {d : ℕ} {F : Type*} [Semiring F]
    (S : Finset (Fin d → F)) :
    IsPairwiseNonOrthogonalFinset S = (∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ v ≠ 0) := by
  rfl

/-- Characterization of `IsPairwiseNonOrthogonalFinset`. -/
@[simp, grind =]
lemma isPairwiseNonOrthogonalFinset_iff {d : ℕ} {F : Type*} [Semiring F]
    (S : Finset (Fin d → F)) :
    IsPairwiseNonOrthogonalFinset S ↔ ∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ v ≠ 0 := by
  rfl

/-- The family of all subsets `S : Finset (Fin t → ZMod p)` of non-self-orthogonal vectors that
are pairwise non-orthogonal (`∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ v ≠ 0`). -/
noncomputable def pairwiseNonOrthogonalFamily (p t : ℕ) [NeZero p] :
    Finset (Finset (Fin t → ZMod p)) := by
  classical
  exact Finset.univ.filter IsPairwiseNonOrthogonalFinset

/-- Membership characterization for `pairwiseNonOrthogonalFamily`. -/
@[simp, grind =]
lemma mem_pairwiseNonOrthogonalFamily_iff {p t : ℕ} [NeZero p] {S : Finset (Fin t → ZMod p)} :
    S ∈ pairwiseNonOrthogonalFamily p t ↔ ∀ u ∈ S, ∀ v ∈ S, u ⬝ᵥ v ≠ 0 := by
  classical
  simp [pairwiseNonOrthogonalFamily]

/-- The number `N_{p, t}` of subsets of `Fin t → ZMod p` consisting of non-self-orthogonal vectors
that are pairwise non-orthogonal. -/
noncomputable def pairwiseNonOrthogonalFamilyCard (p t : ℕ) [NeZero p] : ℕ :=
  (pairwiseNonOrthogonalFamily p t).card

/-- Definitional unfolding of `pairwiseNonOrthogonalFamilyCard`. -/
lemma pairwiseNonOrthogonalFamilyCard_def (p t : ℕ) [NeZero p] :
    pairwiseNonOrthogonalFamilyCard p t = (pairwiseNonOrthogonalFamily p t).card := by
  rfl

/-- For `t = 0`, the empty subset is the unique pairwise non-orthogonal subset of `Fin 0 → ZMod p`,
so `pairwiseNonOrthogonalFamilyCard p 0 = 1`. -/
theorem pairwiseNonOrthogonalFamilyCard_zero (p : ℕ) [NeZero p] :
    pairwiseNonOrthogonalFamilyCard p 0 = 1 := by
  rw [pairwiseNonOrthogonalFamilyCard_def, Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext S
  simp only [mem_pairwiseNonOrthogonalFamily_iff, Finset.mem_singleton]
  refine ⟨fun hS ↦ Finset.eq_empty_of_forall_notMem fun v hv ↦ hS v hv v hv (by simp), ?_⟩
  rintro rfl u hu
  exact (Finset.notMem_empty u hu).elim

private def snocOneVec {p t : ℕ} (ht : 1 ≤ t) (v : Fin (t - 1) → ZMod p) :
    Fin t → ZMod p :=
  fun i ↦ Fin.snoc (α := fun _ ↦ ZMod p) v (1 : ZMod p) (Fin.cast (Nat.sub_add_cancel ht).symm i)

private lemma snocOneVec_injective {p t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (snocOneVec ht : (Fin (t - 1) → ZMod p) → Fin t → ZMod p) := by
  intro u v h
  ext j
  have hj := congrFun h (Fin.cast (Nat.sub_add_cancel ht) j.castSucc)
  simpa [snocOneVec] using hj

private lemma dotProduct_snocOneVec {p t : ℕ} (ht : 1 ≤ t)
    (u v : Fin (t - 1) → ZMod p) :
    snocOneVec ht u ⬝ᵥ snocOneVec ht v = u ⬝ᵥ v + 1 := by
  simp only [dotProduct, snocOneVec]
  rw [Fintype.sum_equiv (finCongr (Nat.sub_add_cancel ht).symm)
    (fun i : Fin t ↦
      Fin.snoc (α := fun _ ↦ ZMod p) u (1 : ZMod p) (Fin.cast (Nat.sub_add_cancel ht).symm i) *
        Fin.snoc (α := fun _ ↦ ZMod p) v (1 : ZMod p) (Fin.cast (Nat.sub_add_cancel ht).symm i))
    (fun j : Fin (t - 1 + 1) ↦
      Fin.snoc (α := fun _ ↦ ZMod p) u (1 : ZMod p) j *
        Fin.snoc (α := fun _ ↦ ZMod p) v (1 : ZMod p) j)
    (fun _ ↦ rfl)]
  rw [Fin.sum_univ_castSucc]
  simp

/-- For any prime `p` and integer `t ≥ 1`, the number `pairwiseNonOrthogonalFamilyCard p t` of
pairwise non-orthogonal sets of non-self-orthogonal vectors in `Fin t → ZMod p` satisfies
`(2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 - 2)) ≤ (pairwiseNonOrthogonalFamilyCard p t : ℝ)`. -/
theorem two_rpow_le_pairwiseNonOrthogonalFamilyCard (p : ℕ) [Fact p.Prime] {t : ℕ}
    (ht : 1 ≤ t) :
    (2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 - 2)) ≤ (pairwiseNonOrthogonalFamilyCard p t : ℝ) := by
  classical
  obtain ⟨A, hAcard, hAorth⟩ := exists_isotropic_finset_card_ge_rpow p ht
  let emb : (Fin (t - 1) → ZMod p) ↪ (Fin t → ZMod p) :=
    ⟨snocOneVec ht, snocOneVec_injective ht⟩
  let B : Finset (Fin t → ZMod p) := A.map emb
  have hBpow_sub : B.powerset ⊆ pairwiseNonOrthogonalFamily p t := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [mem_pairwiseNonOrthogonalFamily_iff]
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (hS hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (hS hv)
    change snocOneVec ht x ⬝ᵥ snocOneVec ht y ≠ 0
    rw [dotProduct_snocOneVec, hAorth x hx y hy, zero_add]
    exact one_ne_zero
  have hcard_le : 2 ^ A.card ≤ pairwiseNonOrthogonalFamilyCard p t := by
    have hBcard : B.card = A.card := Finset.card_map emb
    rw [← hBcard, ← Finset.card_powerset, pairwiseNonOrthogonalFamilyCard_def]
    exact Finset.card_le_card hBpow_sub
  calc (2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 - 2))
      ≤ (2 : ℝ) ^ (A.card : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hAcard
    _ = ((2 ^ A.card : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (pairwiseNonOrthogonalFamilyCard p t : ℝ) := by exact_mod_cast hcard_le

/-- For any prime `p` and integer `t ≥ 2`, the key subspace-pair lemma yields the upper bound
`(pairwiseNonOrthogonalFamilyCard p t : ℝ) ≤ 2 * (p : ℝ) ^ (2 * t * (t ^ (p - 1) + (p - 1))) *
(2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 + 1))`. -/
theorem pairwiseNonOrthogonalFamilyCard_le_of_keyLemma (p : ℕ) [Fact p.Prime] {t : ℕ}
    (ht : 2 ≤ t) :
    (pairwiseNonOrthogonalFamilyCard p t : ℝ) ≤
      2 * (p : ℝ) ^ (2 * t * (t ^ (p - 1) + (p - 1))) *
        (2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) := by
  classical
  obtain ⟨C, hC_card, hC_prod, hC_cover⟩ := exists_pair_collection_zmod p ht
  let D : Finset (Fin t → ZMod p) × Finset (Fin t → ZMod p) → Finset (Fin t → ZMod p) :=
    fun c ↦ if c.1.card ≤ c.2.card then c.1 else c.2
  have hD_card_sq : ∀ c ∈ C, (D c).card * (D c).card ≤ p ^ (t + 2) := by
    intro c hc
    dsimp only [D]
    split_ifs with hle
    · exact (Nat.mul_le_mul_left _ hle).trans (hC_prod c hc)
    · have hle' : c.2.card ≤ c.1.card := Nat.le_of_not_le hle
      exact (Nat.mul_le_mul_right _ hle').trans (hC_prod c hc)
  have hD_card_rpow : ∀ c ∈ C, ((D c).card : ℝ) ≤ (p : ℝ) ^ ((t : ℝ) / 2 + 1) := by
    intro c hc
    have hsq_nat := hD_card_sq c hc
    have hsqR : ((D c).card : ℝ) ^ 2 ≤ ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) ^ 2 := by
      have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hrhs : ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) ^ 2 = (p : ℝ) ^ (t + 2) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) 2,
          ← Real.rpow_mul hp_nonneg]
        have hexp : ((t : ℝ) / 2 + 1) * ((2 : ℕ) : ℝ) = ((t + 2 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_natCast]
      rw [hrhs, sq]
      exact_mod_cast hsq_nat
    exact le_of_sq_le_sq hsqR (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hsub : pairwiseNonOrthogonalFamily p t ⊆ C.biUnion (fun c ↦ (D c).powerset) := by
    intro S hS
    rw [mem_pairwiseNonOrthogonalFamily_iff] at hS
    obtain ⟨c, hcC, hS1, hS2⟩ := hC_cover S S hS
    rw [Finset.mem_biUnion]
    refine ⟨c, hcC, Finset.mem_powerset.mpr ?_⟩
    dsimp only [D]
    split_ifs <;> assumption
  have hnat_bound : pairwiseNonOrthogonalFamilyCard p t ≤ ∑ c ∈ C, 2 ^ (D c).card := by
    rw [pairwiseNonOrthogonalFamilyCard_def]
    calc (pairwiseNonOrthogonalFamily p t).card
        ≤ (C.biUnion (fun c ↦ (D c).powerset)).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ C, ((D c).powerset).card := Finset.card_biUnion_le
      _ = ∑ c ∈ C, 2 ^ (D c).card := by simp [Finset.card_powerset]
  have hreal_sum : (pairwiseNonOrthogonalFamilyCard p t : ℝ) ≤
      (C.card : ℝ) * (2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) := by
    calc (pairwiseNonOrthogonalFamilyCard p t : ℝ)
        ≤ ((∑ c ∈ C, 2 ^ (D c).card : ℕ) : ℝ) := by exact_mod_cast hnat_bound
      _ = ∑ c ∈ C, (2 : ℝ) ^ ((D c).card : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Real.rpow_natCast]
      _ ≤ ∑ _c ∈ C, (2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) :=
          Finset.sum_le_sum fun c hc ↦
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (hD_card_rpow c hc)
      _ = (C.card : ℝ) * (2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hC_real : (C.card : ℝ) ≤ 2 * (p : ℝ) ^ (2 * t * (t ^ (p - 1) + (p - 1))) := by
    have h1 : (C.card : ℝ) ≤ (p : ℝ) ^ (2 * t * (t ^ (p - 1) + (p - 1))) := by
      exact_mod_cast hC_card
    have hnn : (0 : ℝ) ≤ (p : ℝ) ^ (2 * t * (t ^ (p - 1) + (p - 1))) := by positivity
    linarith
  exact hreal_sum.trans
    (mul_le_mul_of_nonneg_right hC_real (Real.rpow_nonneg (by norm_num) _))

private lemma pow_le_factorial_mul_two_pow (n k : ℕ) :
    n ^ k ≤ k.factorial * 2 ^ (n + k) := by
  have h1 : ∀ m : ℕ, n ^ m ≤ (n + 1).ascFactorial m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  calc n ^ k ≤ (n + 1).ascFactorial k := h1 k
    _ = k.factorial * (n + k).choose k := Nat.ascFactorial_eq_factorial_mul_choose n k
    _ ≤ k.factorial * 2 ^ (n + k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (n + k) k)

/-- For any fixed prime `p`, there exist positive constants `c₁ ≤ c₂` such that for all integers
`t ≥ 1`, the number `pairwiseNonOrthogonalFamilyCard p t` of pairwise non-orthogonal sets of
non-self-orthogonal vectors in `Fin t → ZMod p` satisfies
`2 ^ (c₁ * p ^ (t / 2)) ≤ pairwiseNonOrthogonalFamilyCard p t ≤ 2 ^ (c₂ * p ^ (t / 2))`. -/
theorem exists_consts_pairwiseNonOrthogonalFamilyCard_bounds (p : ℕ) [Fact p.Prime] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ t : ℕ, 1 ≤ t →
        (2 : ℝ) ^ (c₁ * (p : ℝ) ^ ((t : ℝ) / 2)) ≤
          (pairwiseNonOrthogonalFamilyCard p t : ℝ) ∧
        (pairwiseNonOrthogonalFamilyCard p t : ℝ) ≤
          (2 : ℝ) ^ (c₂ * (p : ℝ) ^ ((t : ℝ) / 2)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  let c₁ : ℝ := ((p : ℝ) ^ (2 : ℕ))⁻¹
  let K : ℕ := 2 * p * (p + 1) * p.factorial * 2 ^ (2 * p + 1) + 1
  let c₂ : ℝ := (K : ℝ) + (p : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have hc₁_le1 : c₁ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1)
    have h1_le_c₂ : (1 : ℝ) ≤ c₂ := by
      dsimp only [c₂]
      linarith [Nat.cast_nonneg (α := ℝ) K]
    exact hc₁_le1.trans h1_le_c₂
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hlow := two_rpow_le_pairwiseNonOrthogonalFamilyCard p ht
    have hexp : c₁ * (p : ℝ) ^ ((t : ℝ) / 2) = (p : ℝ) ^ ((t : ℝ) / 2 - 2) := by
      dsimp only [c₁]
      rw [Real.rpow_sub hp_pos, Real.rpow_two]
      ring
    rw [hexp]
    exact hlow
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · have hsub : pairwiseNonOrthogonalFamily p 1 ⊆
          (Finset.univ : Finset (Fin 1 → ZMod p)).powerset :=
        fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
      have hcard_le : pairwiseNonOrthogonalFamilyCard p 1 ≤ 2 ^ p := by
        rw [pairwiseNonOrthogonalFamilyCard_def]
        calc (pairwiseNonOrthogonalFamily p 1).card
            ≤ (Finset.univ : Finset (Fin 1 → ZMod p)).powerset.card :=
              Finset.card_le_card hsub
          _ = 2 ^ p := by
              rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, ZMod.card, pow_one]
      have h1_le_rpow : (1 : ℝ) ≤ (p : ℝ) ^ (((1 : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow hp1 (by positivity)
      have hp_le_c₂ : (p : ℝ) ≤ c₂ * (p : ℝ) ^ (((1 : ℕ) : ℝ) / 2) := by
        calc (p : ℝ) ≤ c₂ * 1 := by
              dsimp only [c₂]
              linarith [Nat.cast_nonneg (α := ℝ) K]
          _ ≤ c₂ * (p : ℝ) ^ (((1 : ℕ) : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left h1_le_rpow (hc₁_pos.le.trans hc₁_le_c₂)
      calc (pairwiseNonOrthogonalFamilyCard p 1 : ℝ)
          ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = (2 : ℝ) ^ (p : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ (c₂ * (p : ℝ) ^ (((1 : ℕ) : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_le_c₂
    · have hkey := pairwiseNonOrthogonalFamilyCard_le_of_keyLemma p ht2
      set M : ℕ := 2 * t * (t ^ (p - 1) + (p - 1))
      have hp_lt_two : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
      have hM_pow : (p : ℝ) ^ M ≤ (2 : ℝ) ^ ((p * M : ℕ) : ℝ) := by
        have hnat : p ^ M ≤ 2 ^ (p * M) := by
          rw [pow_mul 2 p M]
          exact Nat.pow_le_pow_left hp_lt_two M
        calc (p : ℝ) ^ M = ((p ^ M : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ((2 ^ (p * M) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          _ = (2 : ℝ) ^ ((p * M : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have hM_bound_nat : 1 + p * M ≤ K * 2 ^ (t / 2) := by
        have ht_pos : 1 ≤ t ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
        have h1 : t ^ (p - 1) + (p - 1) ≤ (p + 1) * t ^ (p - 1) := by
          have : p - 1 ≤ p * t ^ (p - 1) := by
            calc p - 1 ≤ p * 1 := by omega
              _ ≤ p * t ^ (p - 1) := Nat.mul_le_mul_left p ht_pos
          linarith
        have h2 : p * M ≤ 2 * p * (p + 1) * t ^ p := by
          calc p * M = 2 * p * t * (t ^ (p - 1) + (p - 1)) := by dsimp only [M]; ring
            _ ≤ 2 * p * t * ((p + 1) * t ^ (p - 1)) := Nat.mul_le_mul_left _ h1
            _ = 2 * p * (p + 1) * (t * t ^ (p - 1)) := by ring
            _ = 2 * p * (p + 1) * t ^ p := by
                rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
        let n := t / 2
        have ht_le : t ≤ 2 * (n + 1) := by
          have := Nat.div_add_mod t 2
          have := Nat.mod_lt t (by decide : 0 < 2)
          omega
        have htp : t ^ p ≤ (p.factorial * 2 ^ (2 * p + 1)) * 2 ^ n := by
          calc t ^ p ≤ (2 * (n + 1)) ^ p := Nat.pow_le_pow_left ht_le p
            _ = 2 ^ p * (n + 1) ^ p := Nat.mul_pow 2 (n + 1) p
            _ ≤ 2 ^ p * (p.factorial * 2 ^ (n + 1 + p)) :=
                Nat.mul_le_mul_left _ (pow_le_factorial_mul_two_pow (n + 1) p)
            _ = (p.factorial * 2 ^ (2 * p + 1)) * 2 ^ n := by
                have hexp : p + (n + 1 + p) = (2 * p + 1) + n := by omega
                calc 2 ^ p * (p.factorial * 2 ^ (n + 1 + p))
                    = p.factorial * (2 ^ p * 2 ^ (n + 1 + p)) := by ring
                  _ = p.factorial * 2 ^ (p + (n + 1 + p)) := by rw [← pow_add]
                  _ = p.factorial * 2 ^ ((2 * p + 1) + n) := by rw [hexp]
                  _ = (p.factorial * 2 ^ (2 * p + 1)) * 2 ^ n := by rw [pow_add]; ring
        have h1_le_2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
        calc 1 + p * M
            ≤ 2 ^ n + 2 * p * (p + 1) * ((p.factorial * 2 ^ (2 * p + 1)) * 2 ^ n) :=
              Nat.add_le_add h1_le_2n (h2.trans (Nat.mul_le_mul_left _ htp))
          _ = K * 2 ^ n := by dsimp only [K]; ring
      have h2n_le : ((2 ^ (t / 2) : ℕ) : ℝ) ≤ (p : ℝ) ^ ((t : ℝ) / 2) := by
        have h2_le_p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hpow_le : (2 : ℝ) ^ (t / 2) ≤ (p : ℝ) ^ (t / 2) :=
          pow_le_pow_left₀ (by norm_num) h2_le_p (t / 2)
        have hexp_le : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
          have hmul : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
          have hmulR : ((2 * (t / 2) : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmul
          push_cast at hmulR
          linarith
        calc ((2 ^ (t / 2) : ℕ) : ℝ)
            = (2 : ℝ) ^ (t / 2) := by push_cast; rfl
          _ ≤ (p : ℝ) ^ (t / 2) := hpow_le
          _ = (p : ℝ) ^ ((t / 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (p : ℝ) ^ ((t : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hp1 hexp_le
      have h1_plus_pM : (1 : ℝ) + ((p * M : ℕ) : ℝ) ≤ (K : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2) := by
        have hcast : (1 : ℝ) + ((p * M : ℕ) : ℝ) ≤ (K : ℝ) * ((2 ^ (t / 2) : ℕ) : ℝ) := by
          exact_mod_cast hM_bound_nat
        exact hcast.trans (mul_le_mul_of_nonneg_left h2n_le (Nat.cast_nonneg K))
      have hprpow : (p : ℝ) ^ ((t : ℝ) / 2 + 1) = (p : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one, mul_comm]
      calc (pairwiseNonOrthogonalFamilyCard p t : ℝ)
          ≤ 2 * (p : ℝ) ^ M * (2 : ℝ) ^ ((p : ℝ) ^ ((t : ℝ) / 2 + 1)) := hkey
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((p * M : ℕ) : ℝ) *
              (2 : ℝ) ^ ((p : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2)) := by
            rw [Real.rpow_one, hprpow]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_pow (by norm_num))
              (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((1 : ℝ) + ((p * M : ℕ) : ℝ) + (p : ℝ) * (p : ℝ) ^ ((t : ℝ) / 2)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (c₂ * (p : ℝ) ^ ((t : ℝ) / 2)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            dsimp only [c₂]
            linarith

end Counting

end Papers.arxiv_2402_08274
