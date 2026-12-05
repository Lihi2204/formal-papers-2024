module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, symmetry, smoothing: I", arXiv:2405.13143,
   https://arxiv.org/abs/2405.13143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13143.SmallBiasLowerBounds
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Probability.IID
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.ShallowSymmetric
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Small-Space Computation and Constant-Depth Circuits

This module formalizes the two complexity-theoretic corollaries of `thm:sbpn-vs-uniform` in
Section 1 of `arXiv:2405.13143`:

- **Block-product with uniform padding** (`blockPadDist`, `isSmallBias_blockPadDist`,
  `convolve_blockPadDist_noiseDist`): partitioning `n` bits into `m` independent blocks of length
  `b` plus `n - m * b` independent uniform padding bits preserves small bias and commutes with
  coordinatewise noise `N_ρ`.
- **`cor:thr-thr-const-advant`**:
  - `thr_thr_const_advant`: for every `ρ ∈ (0, 1]` and sufficiently large `n`, there exists a
    `n ^ (-(1 / 2400) * Real.logb (2 / ρ) n)`-biased distribution `D` on `BitString n` and a
    threshold-of-thresholds `T : BooleanFunction n` (realized by a `ReadOnceProgram` of width
    at most `n ^ 2`) with `𝔼[T(U)] - 𝔼[T(D · N_ρ)] ≥ 1 / 3`.
  - `thr_thr_const_advant_literal_half`: for every `ρ ∈ (0, 1 / 2]`, the bias simplifies to the
    exact literal `n ^ (-(1 / 4800) * Real.logb (1 / ρ) n)`.
  - `thr_thr_rho_near_one_counterexample`: for any `c > 0` and `n ≥ 4`, as `ρ → 1⁻` the literal
    bias `n ^ (-c * Real.logb (1 / ρ) n)` falls below `2 ^ (-n)` so Vazirani's XOR lemma rules
    out any Boolean distinguisher of advantage `1 / 3`.
- **`cor:ac0-const-advant`** (`ac0_const_advant`): for every `ρ ∈ (0, 1]`, there exists
  `c_ρ > 0` and a universal constant `C_sz : ℕ` such that for all sufficiently large `n`, there is
  a `n ^ (-c_ρ * Real.logb 2 (Real.logb 2 n))`-biased distribution `D` on `BitString n` and an
  unbounded fan-in circuit `C : Circuit Unbounded.signature n 1` of AND/OR depth at most `3`
  (total depth at most `4`) and size at most `n ^ C_sz` with `𝔼[C(U)] - 𝔼[C(D · N_ρ)] ≥ 1 / 3`.
-/

public section

namespace Papers.arxiv_2405_13143

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open Cslib.BranchingPrograms Cslib.Circuits.Boolean
open scoped BigOperators Cslib.Probability.PMF

/-! ### Block-product distributions with uniform tail padding -/

/-- Position `i * b + j` of bit `j` inside block `i` for `m * b ≤ n`. -/
@[expose] def blockPos {m b n : ℕ} (hmb : m * b ≤ n) (i : Fin m) (j : Fin b) : Fin n :=
  ⟨i.1 * b + j.1, by
    have hi : i.1 + 1 ≤ m := i.2
    have hj : j.1 < b := j.2
    have h1 : (i.1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b hi
    nlinarith⟩

/-- Position `m * b + r` of padding bit `r : Fin (n - m * b)`. -/
@[expose] def tailPos {m b n : ℕ} (hmb : m * b ≤ n) (r : Fin (n - m * b)) : Fin n :=
  ⟨m * b + r.1, by omega⟩

/-- Extract block `i : Fin m` of length `b` from `x : BitString n`. -/
@[expose] def sliceBlock {m b n : ℕ} (hmb : m * b ≤ n) (x : BitString n) (i : Fin m) :
    BitString b :=
  fun j => x (blockPos hmb i j)

/-- Coordinate evaluation of `sliceBlock`. -/
theorem sliceBlock_apply {m b n : ℕ} (hmb : m * b ≤ n) (x : BitString n) (i : Fin m) (j : Fin b) :
    sliceBlock hmb x i j = x (blockPos hmb i j) := rfl

/-- Equivalence splitting `Fin n` into `Fin m × Fin b` and `Fin (n - m * b)`. -/
def blockIdxEquiv {m b n : ℕ} (hmb : m * b ≤ n) :
    Fin n ≃ (Fin m × Fin b) ⊕ Fin (n - m * b) where
  toFun t :=
    if ht : t.1 < m * b then
      have hb : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        subst hb0; simp at ht
      Sum.inl (⟨t.1 / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
        ⟨t.1 % b, Nat.mod_lt t.1 hb⟩)
    else
      Sum.inr ⟨t.1 - m * b, by omega⟩
  invFun s :=
    match s with
    | Sum.inl (i, j) => blockPos hmb i j
    | Sum.inr r => tailPos hmb r
  left_inv t := by
    by_cases ht : t.1 < m * b
    · simp only [ht, ↓reduceDIte, blockPos]
      ext; dsimp only
      rw [Nat.mul_comm, Nat.div_add_mod]
    · simp only [ht, ↓reduceDIte, tailPos]
      ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl p =>
      rcases p with ⟨i, j⟩
      have hb : 0 < b := Nat.pos_of_ne_zero (by intro h0; subst h0; exact j.elim0)
      have hlt : i.1 * b + j.1 < m * b := by
        have hi : i.1 + 1 ≤ m := i.2
        have hj : j.1 < b := j.2
        have h1 : (i.1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b hi
        nlinarith
      simp only [blockPos, hlt, ↓reduceDIte]
      congr 1
      ext
      · dsimp only
        rw [Nat.mul_comm i.1 b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.2, add_zero]
      · dsimp only
        rw [Nat.mul_comm i.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    | inr r =>
      have hnot : ¬(m * b + r.1 < m * b) := by omega
      simp only [tailPos, hnot, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

/-- Equivalence splitting `BitString n` into `m` blocks of length `b` plus `n - m * b` tail bits. -/
def blockSplitEquiv {m b n : ℕ} (hmb : m * b ≤ n) :
    BitString n ≃ (Fin m → BitString b) × BitString (n - m * b) where
  toFun x := (sliceBlock hmb x, fun r => x (tailPos hmb r))
  invFun p t :=
    match blockIdxEquiv hmb t with
    | Sum.inl (i, j) => p.1 i j
    | Sum.inr r => p.2 r
  left_inv x := by
    funext t
    dsimp only
    cases h : blockIdxEquiv hmb t with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      have ht : blockPos hmb i j = t := by
        have := (blockIdxEquiv hmb).symm_apply_apply t
        rw [h] at this
        exact this
      simp only [sliceBlock, ht]
    | inr r =>
      have ht : tailPos hmb r = t := by
        have := (blockIdxEquiv hmb).symm_apply_apply t
        rw [h] at this
        exact this
      simp only [ht]
  right_inv p := by
    ext i j
    · simp only [sliceBlock]
      have h : blockIdxEquiv hmb (blockPos hmb i j) = Sum.inl (i, j) :=
        (blockIdxEquiv hmb).apply_symm_apply (Sum.inl (i, j))
      simp [h]
    · have h : blockIdxEquiv hmb (tailPos hmb i) = Sum.inr i :=
        (blockIdxEquiv hmb).apply_symm_apply (Sum.inr i)
      simp [h]

/-- Independent `m`-fold block product of `D_blk` padded with `n - m * b` independent
uniform bits. -/
noncomputable def blockPadDist {m b n : ℕ} (hmb : m * b ≤ n) (D_blk : PMF (BitString b)) :
    PMF (BitString n) :=
  ((iid D_blk m).bind fun xs =>
    (uniformOfFintype (BitString (n - m * b))).map fun r =>
      (blockSplitEquiv hmb).symm (xs, r))

/-- Pointwise mass of `blockPadDist`. -/
theorem blockPadDist_apply_toReal {m b n : ℕ} (hmb : m * b ≤ n) (D_blk : PMF (BitString b))
    (x : BitString n) :
    (blockPadDist hmb D_blk x).toReal =
      (∏ i : Fin m, (D_blk (sliceBlock hmb x i)).toReal) *
        ((uniformOfFintype (BitString (n - m * b))) (blockSplitEquiv hmb x).2).toReal := by
  classical
  have h1 : blockPadDist hmb D_blk x =
      (iid D_blk m (blockSplitEquiv hmb x).1) *
        (uniformOfFintype (BitString (n - m * b)) (blockSplitEquiv hmb x).2) := by
    rw [blockPadDist, PMF.bind_apply, tsum_eq_single (blockSplitEquiv hmb x).1]
    · rw [PMF.map_apply, tsum_eq_single (blockSplitEquiv hmb x).2]
      · simp
      · intro r hr
        have hne : x ≠ (blockSplitEquiv hmb).symm ((blockSplitEquiv hmb x).1, r) := by
          intro heq
          have := congrArg (blockSplitEquiv hmb) heq.symm
          rw [Equiv.apply_symm_apply] at this
          exact hr (congrArg Prod.snd this)
        simp only [hne, ↓reduceIte]
    · intro xs hxs
      rw [PMF.map_apply, mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro r
      have hne : x ≠ (blockSplitEquiv hmb).symm (xs, r) := fun heq => by
        have := congrArg (blockSplitEquiv hmb) heq.symm
        rw [Equiv.apply_symm_apply] at this
        exact hxs (congrArg Prod.fst this)
      simp only [hne, ↓reduceIte]
  rw [h1, ENNReal.toReal_mul, iid_apply, ENNReal.toReal_prod]
  rfl

/-- `blockPadDist` applied to uniform on `BitString b` recovers uniform on `BitString n`. -/
theorem blockPadDist_uniform {m b n : ℕ} (hmb : m * b ≤ n) :
    blockPadDist hmb (uniformOfFintype (BitString b)) = uniformOfFintype (BitString n) := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  rw [blockPadDist_apply_toReal]
  simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    prod_const, card_univ]
  rw [inv_pow, ← pow_mul, ← mul_inv, ← pow_add, mul_comm b m, Nat.add_sub_of_le hmb]

/-- Restriction of `S ⊆ Fin n` to block `i : Fin m`. -/
def blockSliceSet {m b n : ℕ} (hmb : m * b ≤ n) (S : Finset (Fin n)) (i : Fin m) :
    Finset (Fin b) :=
  univ.filter fun j => blockPos hmb i j ∈ S

/-- Restriction of `S ⊆ Fin n` to the tail `Fin (n - m * b)`. -/
def tailSliceSet {m b n : ℕ} (hmb : m * b ≤ n) (S : Finset (Fin n)) :
    Finset (Fin (n - m * b)) :=
  univ.filter fun r => tailPos hmb r ∈ S

private def blockPosEmb {m b n : ℕ} (hmb : m * b ≤ n) (i : Fin m) : Fin b ↪ Fin n :=
  ⟨blockPos hmb i, fun j₁ j₂ h => by
    have := congrArg (blockIdxEquiv hmb) h
    have h1 : blockIdxEquiv hmb (blockPos hmb i j₁) = Sum.inl (i, j₁) :=
      (blockIdxEquiv hmb).apply_symm_apply (Sum.inl (i, j₁))
    have h2 : blockIdxEquiv hmb (blockPos hmb i j₂) = Sum.inl (i, j₂) :=
      (blockIdxEquiv hmb).apply_symm_apply (Sum.inl (i, j₂))
    rw [h1, h2] at this
    exact (Prod.mk.inj (Sum.inl.inj this)).2⟩

private def tailPosEmb {m b n : ℕ} (hmb : m * b ≤ n) : Fin (n - m * b) ↪ Fin n :=
  ⟨tailPos hmb, fun r₁ r₂ h => by
    have := congrArg (blockIdxEquiv hmb) h
    have h1 : blockIdxEquiv hmb (tailPos hmb r₁) = Sum.inr r₁ :=
      (blockIdxEquiv hmb).apply_symm_apply (Sum.inr r₁)
    have h2 : blockIdxEquiv hmb (tailPos hmb r₂) = Sum.inr r₂ :=
      (blockIdxEquiv hmb).apply_symm_apply (Sum.inr r₂)
    rw [h1, h2] at this
    exact Sum.inr.inj this⟩

private theorem blockSplit_eq {m b n : ℕ} (hmb : m * b ≤ n) (S : Finset (Fin n)) :
    S = (univ.biUnion fun i : Fin m => (blockSliceSet hmb S i).map (blockPosEmb hmb i)) ∪
        (tailSliceSet hmb S).map (tailPosEmb hmb) := by
  classical
  ext t
  simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_map, blockPosEmb, tailPosEmb,
    blockSliceSet, tailSliceSet, mem_filter]
  constructor
  · intro ht
    cases h : blockIdxEquiv hmb t with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      have hteq : blockPos hmb i j = t := by
        have := (blockIdxEquiv hmb).symm_apply_apply t
        rw [h] at this; exact this
      exact Or.inl ⟨i, j, hteq.symm ▸ ht, hteq⟩
    | inr r =>
      have hteq : tailPos hmb r = t := by
        have := (blockIdxEquiv hmb).symm_apply_apply t
        rw [h] at this; exact this
      exact Or.inr ⟨r, hteq.symm ▸ ht, hteq⟩
  · rintro (⟨i, j, hj, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact hj
    · exact hr

private theorem blockSplit_disjoint {m b n : ℕ} (hmb : m * b ≤ n) (S : Finset (Fin n)) :
    Disjoint (univ.biUnion fun i : Fin m => (blockSliceSet hmb S i).map (blockPosEmb hmb i))
      ((tailSliceSet hmb S).map (tailPosEmb hmb)) := by
  refine disjoint_left.2 fun t ht1 ht2 => ?_
  rcases mem_biUnion.1 ht1 with ⟨i, _, hi⟩
  rcases mem_map.1 hi with ⟨j, _, rfl⟩
  rcases mem_map.1 ht2 with ⟨r, _, hr⟩
  have h1 := congrArg (blockIdxEquiv hmb) hr
  change blockIdxEquiv hmb (tailPos hmb r) = blockIdxEquiv hmb (blockPos hmb i j) at h1
  have hL : blockIdxEquiv hmb (tailPos hmb r) = Sum.inr r :=
    (blockIdxEquiv hmb).apply_symm_apply (Sum.inr r)
  have hR : blockIdxEquiv hmb (blockPos hmb i j) = Sum.inl (i, j) :=
    (blockIdxEquiv hmb).apply_symm_apply (Sum.inl (i, j))
  rw [hL, hR] at h1
  cases h1

private theorem blockSplit_pairwiseDisjoint {m b n : ℕ} (hmb : m * b ≤ n) (S : Finset (Fin n)) :
    (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun i => (blockSliceSet hmb S i).map (blockPosEmb hmb i)) := by
  intro i₁ _ i₂ _ hne
  refine disjoint_left.2 fun t ht1 ht2 => ?_
  rcases mem_map.1 ht1 with ⟨j₁, _, rfl⟩
  rcases mem_map.1 ht2 with ⟨j₂, _, h2⟩
  have h1 := congrArg (blockIdxEquiv hmb) h2
  change blockIdxEquiv hmb (blockPos hmb i₂ j₂) = blockIdxEquiv hmb (blockPos hmb i₁ j₁) at h1
  have hL : blockIdxEquiv hmb (blockPos hmb i₂ j₂) = Sum.inl (i₂, j₂) :=
    (blockIdxEquiv hmb).apply_symm_apply (Sum.inl (i₂, j₂))
  have hR : blockIdxEquiv hmb (blockPos hmb i₁ j₁) = Sum.inl (i₁, j₁) :=
    (blockIdxEquiv hmb).apply_symm_apply (Sum.inl (i₁, j₁))
  rw [hL, hR] at h1
  exact hne (Prod.mk.inj (Sum.inl.inj h1)).1.symm

private theorem chi_blockSplit {m b n : ℕ} (hmb : m * b ≤ n) (S : Finset (Fin n))
    (x : BitString n) :
    chi ℝ S x =
      (∏ i : Fin m, chi ℝ (blockSliceSet hmb S i) (sliceBlock hmb x i)) *
        chi ℝ (tailSliceSet hmb S) (blockSplitEquiv hmb x).2 := by
  conv_lhs => rw [chi, blockSplit_eq hmb S]
  rw [prod_union (blockSplit_disjoint hmb S),
    prod_biUnion (blockSplit_pairwiseDisjoint hmb S)]
  simp only [prod_map]
  rfl

private theorem card_blockSplit {m b n : ℕ} (hmb : m * b ≤ n) (S : Finset (Fin n)) :
    #S = (∑ i : Fin m, #(blockSliceSet hmb S i)) + #(tailSliceSet hmb S) := by
  conv_lhs => rw [blockSplit_eq hmb S]
  rw [card_union_of_disjoint (blockSplit_disjoint hmb S),
    card_biUnion (blockSplit_pairwiseDisjoint hmb S)]
  simp only [card_map]

/-- Exact parity bias factorization of `blockPadDist`. -/
theorem bias_blockPadDist {m b n : ℕ} (hmb : m * b ≤ n) (D_blk : PMF (BitString b))
    (S : Finset (Fin n)) :
    bias (blockPadDist hmb D_blk) S =
      (∏ i : Fin m, bias D_blk (blockSliceSet hmb S i)) *
        bias (uniformOfFintype (BitString (n - m * b))) (tailSliceSet hmb S) := by
  rw [bias]
  have h1 : ∑ x : BitString n, (blockPadDist hmb D_blk x).toReal * chi ℝ S x =
      ∑ p : (Fin m → BitString b) × BitString (n - m * b),
        (∏ i : Fin m, (D_blk (p.1 i)).toReal * chi ℝ (blockSliceSet hmb S i) (p.1 i)) *
          (((uniformOfFintype (BitString (n - m * b))) p.2).toReal *
            chi ℝ (tailSliceSet hmb S) p.2) := by
    refine Fintype.sum_equiv (blockSplitEquiv hmb) _ _ fun x => ?_
    rw [blockPadDist_apply_toReal, chi_blockSplit hmb S x, prod_mul_distrib]
    dsimp [blockSplitEquiv]; ring
  rw [h1, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, ← Fintype.prod_sum (fun (i : Fin m) (y : BitString b) =>
    (D_blk y).toReal * chi ℝ (blockSliceSet hmb S i) y)]
  rfl

/-- `blockPadDist` preserves `IsSmallBias ε` whenever `0 ≤ ε`. -/
theorem isSmallBias_blockPadDist {m b n : ℕ} (hmb : m * b ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {D_blk : PMF (BitString b)} (hD : IsSmallBias ε D_blk) :
    IsSmallBias ε (blockPadDist hmb D_blk) := by
  intro S hS
  rw [bias_blockPadDist]
  rcases hS with ⟨t, ht⟩
  cases h : blockIdxEquiv hmb t with
  | inr r =>
    have hr : r ∈ tailSliceSet hmb S := by
      simp only [tailSliceSet, mem_filter, mem_univ, true_and]
      have hinv := (blockIdxEquiv hmb).symm_apply_apply t
      rw [h] at hinv; change tailPos hmb r = t at hinv; rw [hinv]; exact ht
    have hne : tailSliceSet hmb S ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨r, hr⟩
    simp only [bias_uniformOfFintype, hne, ↓reduceIte, mul_zero, abs_zero]
    exact hε
  | inl ij =>
    rcases ij with ⟨i₀, j₀⟩
    have hj : j₀ ∈ blockSliceSet hmb S i₀ := by
      simp only [blockSliceSet, mem_filter, mem_univ, true_and]
      have hinv := (blockIdxEquiv hmb).symm_apply_apply t
      rw [h] at hinv; change blockPos hmb i₀ j₀ = t at hinv; rw [hinv]; exact ht
    rw [abs_mul, abs_prod]
    have htail : |bias (uniformOfFintype (BitString (n - m * b))) (tailSliceSet hmb S)| ≤ 1 :=
      abs_bias_le_one _ _
    have hprod : ∏ i : Fin m, |bias D_blk (blockSliceSet hmb S i)| ≤ ε := by
      rw [← mul_prod_erase univ (fun i => |bias D_blk (blockSliceSet hmb S i)|) (mem_univ i₀)]
      have h1 : |bias D_blk (blockSliceSet hmb S i₀)| ≤ ε := hD _ ⟨j₀, hj⟩
      have h2 : ∏ i ∈ univ.erase i₀, |bias D_blk (blockSliceSet hmb S i)| ≤ 1 :=
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => abs_bias_le_one D_blk _)).trans_eq prod_const_one
      calc |bias D_blk (blockSliceSet hmb S i₀)| *
              ∏ i ∈ univ.erase i₀, |bias D_blk (blockSliceSet hmb S i)|
          ≤ ε * 1 := mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) hε
        _ = ε := mul_one ε
    calc (∏ i : Fin m, |bias D_blk (blockSliceSet hmb S i)|) *
            |bias (uniformOfFintype (BitString (n - m * b))) (tailSliceSet hmb S)|
        ≤ ε * 1 := mul_le_mul hprod htail (abs_nonneg _) hε
      _ = ε := mul_one ε

/-- Coordinatewise noise commutes with `blockPadDist`. -/
theorem convolve_blockPadDist_noiseDist {m b n : ℕ} (hmb : m * b ≤ n) (D_blk : PMF (BitString b))
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    convolve (blockPadDist hmb D_blk) (noiseDist (Fin n) ρ hρ0 hρ1) =
      blockPadDist hmb (convolve D_blk (noiseDist (Fin b) ρ hρ0 hρ1)) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
  have h1 := sum_bias_mul_chi (convolve (blockPadDist hmb D_blk) (noiseDist (Fin n) ρ hρ0 hρ1)) z
  have h2 := sum_bias_mul_chi (blockPadDist hmb (convolve D_blk (noiseDist (Fin b) ρ hρ0 hρ1))) z
  have hbias_eq : ∀ S : Finset (Fin n),
      bias (convolve (blockPadDist hmb D_blk) (noiseDist (Fin n) ρ hρ0 hρ1)) S =
      bias (blockPadDist hmb (convolve D_blk (noiseDist (Fin b) ρ hρ0 hρ1))) S := by
    intro S
    rw [bias_convolve_noiseDist, bias_blockPadDist, bias_blockPadDist]
    simp_rw [bias_convolve_noiseDist, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [card_blockSplit hmb S, pow_add]
    by_cases ht : tailSliceSet hmb S = ∅
    · rw [ht, card_empty, pow_zero, mul_one]; ring
    · simp only [bias_uniformOfFintype, ht, ↓reduceIte]; ring
  have heq : (2 : ℝ) ^ n *
      (convolve (blockPadDist hmb D_blk) (noiseDist (Fin n) ρ hρ0 hρ1) z).toReal =
      (2 : ℝ) ^ n *
        (blockPadDist hmb (convolve D_blk (noiseDist (Fin b) ρ hρ0 hρ1)) z).toReal := by
    simpa only [Fintype.card_fin] using
      h1.symm.trans ((sum_congr rfl fun S _ => by rw [hbias_eq S]).trans h2)
  exact mul_left_cancel₀ (by positivity) heq

/-- Pushing `blockPadDist` forward along block extraction yields `iid D_blk m`. -/
theorem blockPadDist_map_sliceBlock {m b n : ℕ} (hmb : m * b ≤ n) (D_blk : PMF (BitString b)) :
    (blockPadDist hmb D_blk).map (sliceBlock hmb) = iid D_blk m := by
  rw [blockPadDist, PMF.map_bind]
  have hinner (xs : Fin m → BitString b) :
      ((uniformOfFintype (BitString (n - m * b))).map
        (fun r => (blockSplitEquiv hmb).symm (xs, r))).map (sliceBlock hmb) = PMF.pure xs := by
    rw [PMF.map_comp]
    have hcomp : sliceBlock hmb ∘ (fun r => (blockSplitEquiv hmb).symm (xs, r)) =
        Function.const _ xs := by
      funext r
      change (blockSplitEquiv hmb ((blockSplitEquiv hmb).symm (xs, r))).1 = xs
      rw [Equiv.apply_symm_apply]
    rw [hcomp, PMF.map_const]
  simp_rw [hinner, PMF.bind_pure]

/-! ### Chebyshev boosting for independent Bernoulli block tests -/

/-- Exact variance of the sum of `m` independent Bernoulli(`p`) random variables is
`m * p * (1 - p)`. -/
private theorem iid_bool_variance_le {m : ℕ} (B : PMF Bool) :
    ∑ v : Fin m → Bool, (iid B m v).toReal *
        ((∑ i : Fin m, bitVal ℝ (v i)) - (m : ℝ) * (B true).toReal) ^ 2 ≤ (m : ℝ) / 4 := by
  classical
  set p : ℝ := (B true).toReal
  have hsum_B : (B true).toReal + (B false).toReal = 1 := by
    have := sum_toReal B
    rwa [Fintype.sum_bool] at this
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 := by
    have : 0 ≤ (B false).toReal := ENNReal.toReal_nonneg
    linarith
  have hmean_i (i : Fin m) : ∑ v : Fin m → Bool, (iid B m v).toReal * (bitVal ℝ (v i) - p) = 0 := by
    have hmap := sum_map_mul (iid B m) (fun v : Fin m → Bool => v i) (fun b => bitVal ℝ b - p)
    rw [← piFin_const, piFin_map_eval, piFin_const] at hmap
    rw [← hmap, Fintype.sum_bool]
    simp only [bitVal, p, ↓reduceIte, Bool.false_eq_true]; nlinarith
  have hcross (i j : Fin m) (hij : i ≠ j) :
      ∑ v : Fin m → Bool, (iid B m v).toReal *
        ((bitVal ℝ (v i) - p) * (bitVal ℝ (v j) - p)) = 0 := by
    -- Factor sum over `v` via `Fintype.prod_sum`
    have hterm (v : Fin m → Bool) :
        (iid B m v).toReal * ((bitVal ℝ (v i) - p) * (bitVal ℝ (v j) - p)) =
        ∏ k : Fin m, (B (v k)).toReal *
          (if k = i then bitVal ℝ (v k) - p else if k = j then bitVal ℝ (v k) - p else 1) := by
      rw [iid_apply, ENNReal.toReal_prod, prod_mul_distrib]
      congr 1
      rw [← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
      simp only [hij.symm, ↓reduceIte]
      have hrest : ∏ k ∈ (univ.erase i).erase j,
          (if k = i then bitVal ℝ (v k) - p else if k = j then bitVal ℝ (v k) - p else 1) = 1 :=
        prod_eq_one fun k hk => by
          simp only [ne_of_mem_erase (mem_of_mem_erase hk), ne_of_mem_erase hk, ↓reduceIte]
      rw [hrest, mul_one]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (k : Fin m) (b : Bool) =>
      (B b).toReal * (if k = i then bitVal ℝ b - p else if k = j then bitVal ℝ b - p else 1))]
    refine prod_eq_zero (mem_univ i) ?_
    simp only [↓reduceIte, Fintype.sum_bool, bitVal, p, Bool.false_eq_true]
    nlinarith
  have hdiag (i : Fin m) :
      ∑ v : Fin m → Bool, (iid B m v).toReal * (bitVal ℝ (v i) - p) ^ 2 = p * (1 - p) := by
    have hmap := sum_map_mul (iid B m) (fun v : Fin m → Bool => v i) (fun b => (bitVal ℝ b - p) ^ 2)
    rw [← piFin_const, piFin_map_eval, piFin_const] at hmap
    rw [← hmap, Fintype.sum_bool]
    simp only [bitVal, p, ↓reduceIte, Bool.false_eq_true]; nlinarith
  have hexpand : ∑ v : Fin m → Bool, (iid B m v).toReal *
      ((∑ i : Fin m, bitVal ℝ (v i)) - (m : ℝ) * p) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, ∑ v : Fin m → Bool, (iid B m v).toReal *
        ((bitVal ℝ (v i) - p) * (bitVal ℝ (v j) - p)) := by
    have h1 (v : Fin m → Bool) :
        ((∑ i : Fin m, bitVal ℝ (v i)) - (m : ℝ) * p) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (bitVal ℝ (v i) - p) * (bitVal ℝ (v j) - p) := by
      have hsub : (∑ i : Fin m, bitVal ℝ (v i)) - (m : ℝ) * p =
          ∑ i : Fin m, (bitVal ℝ (v i) - p) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsub, sq, sum_mul_sum]
    simp_rw [h1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_comm
  rw [hexpand]
  have hinner (i : Fin m) :
      ∑ j : Fin m, ∑ v : Fin m → Bool, (iid B m v).toReal *
        ((bitVal ℝ (v i) - p) * (bitVal ℝ (v j) - p)) = p * (1 - p) := by
    rw [sum_eq_single i]
    · simp_rw [← sq]; exact hdiag i
    · intro j _ hji; exact hcross i j hji.symm
    · intro hi; exact absurd (mem_univ i) hi
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Chebyshev threshold boosting for two Bernoulli block distributions with gap `p₁ - p₀ ≥ Δ > 0`:
taking outer threshold `K = ⌈m * (p₀ + Δ / 2)⌉`, if `m * Δ^2 ≥ 3`, then
`Pr[count(B₀) < K] - Pr[count(B₁) < K] ≥ 1 / 3`. -/
theorem iid_bool_threshold_boost {m : ℕ} (B₀ B₁ : PMF Bool) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : (B₀ true).toReal + Δ ≤ (B₁ true).toReal)
    (hmΔ : 3 ≤ (m : ℝ) * Δ ^ 2) :
    let K : ℕ := Nat.ceil ((m : ℝ) * ((B₀ true).toReal + Δ / 2))
    let T : (Fin m → Bool) → Bool := fun v => decide (#(univ.filter fun i => v i = true) < K)
    (1 / 3 : ℝ) ≤ (∑ v, (iid B₀ m v).toReal * bitVal ℝ (T v)) -
      (∑ v, (iid B₁ m v).toReal * bitVal ℝ (T v)) := by
  classical
  set p₀ : ℝ := (B₀ true).toReal
  set p₁ : ℝ := (B₁ true).toReal
  set θ : ℝ := (m : ℝ) * (p₀ + Δ / 2)
  set K : ℕ := Nat.ceil θ
  let T : (Fin m → Bool) → Bool := fun v => decide (#(univ.filter fun i => v i = true) < K)
  have hm_pos : (0 : ℝ) < m := by
    by_contra h
    have hm0 : (m : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg m)
    rw [hm0, zero_mul] at hmΔ; linarith
  have hc_pos : 0 < (m : ℝ) * Δ / 2 := by positivity
  have hsum_eq (v : Fin m → Bool) :
      ∑ i : Fin m, bitVal ℝ (v i) = (#(univ.filter fun i => v i = true) : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun i _ => by cases v i <;> simp [bitVal]
  -- Under `B₀`, `T v = false` implies `count ≥ K ≥ θ`, hence `|count - m p₀| ≥ m Δ / 2`
  have hfail₀ : ∑ v, (iid B₀ m v).toReal * (if T v = false then 1 else 0) ≤
      1 / ((m : ℝ) * Δ ^ 2) := by
    have hch := sum_mul_ite_le_sum_mul_sq_div (iid B₀ m)
      (fun v => ∑ i : Fin m, bitVal ℝ (v i)) ((m : ℝ) * p₀) hc_pos
      (fun v => T v = false) (fun v hv => by
        simp only [T, decide_eq_false_iff_not, not_lt] at hv
        rw [hsum_eq v]
        have hK : θ ≤ (K : ℝ) := Nat.le_ceil θ
        have hcnt : (K : ℝ) ≤ (#(univ.filter fun i => v i = true) : ℝ) := Nat.cast_le.2 hv
        have hdiff : (m : ℝ) * Δ / 2 ≤ (#(univ.filter fun i => v i = true) : ℝ) - (m : ℝ) * p₀ := by
          simp only [θ] at hK; linarith
        exact hdiff.trans (le_abs_self _))
    refine hch.trans ?_
    calc (∑ v, (iid B₀ m v).toReal * ((∑ i, bitVal ℝ (v i)) - (m : ℝ) * p₀) ^ 2) /
            ((m : ℝ) * Δ / 2) ^ 2
        ≤ ((m : ℝ) / 4) / ((m : ℝ) * Δ / 2) ^ 2 :=
          div_le_div_of_nonneg_right (iid_bool_variance_le B₀) (by positivity)
      _ = 1 / ((m : ℝ) * Δ ^ 2) := by field_simp [hm_pos.ne', hΔ.ne']; ring
  -- Under `B₁`, `T v = true` implies `count < K`, hence integer `count ≤ θ`, hence `m p₁ - count ≥
  -- m Δ / 2`
  have hfail₁ : ∑ v, (iid B₁ m v).toReal * (if T v = true then 1 else 0) ≤
      1 / ((m : ℝ) * Δ ^ 2) := by
    have hch := sum_mul_ite_le_sum_mul_sq_div (iid B₁ m)
      (fun v => ∑ i : Fin m, bitVal ℝ (v i)) ((m : ℝ) * p₁) hc_pos
      (fun v => T v = true) (fun v hv => by
        simp only [T, decide_eq_true_eq] at hv
        rw [hsum_eq v]
        have hle_θ : (#(univ.filter fun i => v i = true) : ℝ) ≤ θ := by
          by_contra hgt
          have hlt : θ < (#(univ.filter fun i => v i = true) : ℝ) := not_le.1 hgt
          have hceil : K ≤ #(univ.filter fun i => v i = true) := Nat.ceil_le.2 hlt.le
          omega
        have hdiff : (m : ℝ) * Δ / 2 ≤ (m : ℝ) * p₁ - (#(univ.filter fun i => v i = true) : ℝ) := by
          simp only [θ] at hle_θ; nlinarith
        rw [abs_sub_comm]
        exact hdiff.trans (le_abs_self _))
    refine hch.trans ?_
    calc (∑ v, (iid B₁ m v).toReal * ((∑ i, bitVal ℝ (v i)) - (m : ℝ) * p₁) ^ 2) /
            ((m : ℝ) * Δ / 2) ^ 2
        ≤ ((m : ℝ) / 4) / ((m : ℝ) * Δ / 2) ^ 2 :=
          div_le_div_of_nonneg_right (iid_bool_variance_le B₁) (by positivity)
      _ = 1 / ((m : ℝ) * Δ ^ 2) := by field_simp [hm_pos.ne', hΔ.ne']; ring
  have hbit₀ : ∑ v, (iid B₀ m v).toReal * bitVal ℝ (T v) =
      1 - ∑ v, (iid B₀ m v).toReal * (if T v = false then 1 else 0) := by
    have hsum1 : ∑ v, (iid B₀ m v).toReal * bitVal ℝ (T v) +
        ∑ v, (iid B₀ m v).toReal * (if T v = false then 1 else 0) =
        ∑ v, (iid B₀ m v).toReal := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => by cases T v <;> simp [bitVal]
    rw [sum_toReal] at hsum1
    linarith
  have hbit₁ : ∑ v, (iid B₁ m v).toReal * bitVal ℝ (T v) =
      ∑ v, (iid B₁ m v).toReal * (if T v = true then 1 else 0) :=
    sum_congr rfl fun v _ => by cases T v <;> simp [bitVal]
  have hinv : 1 / ((m : ℝ) * Δ ^ 2) ≤ 1 / 3 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hmΔ
  dsimp only
  rw [hbit₀, hbit₁]
  linarith

/-! ### Threshold-of-thresholds as a two-counter `ReadOnceProgram` -/

/-- A threshold-of-thresholds Boolean function on `BitString n`: counts how many of the `m`
disjoint blocks of length `b` have Hamming weight at most `w_max`, and accepts iff that count is
strictly less than `K`. -/
@[expose] def thrThrFun {m b n : ℕ} (hmb : m * b ≤ n) (w_max K : ℕ) : BooleanFunction n :=
  fun x => decide (#(univ.filter fun i : Fin m => weight (sliceBlock hmb x i) ≤ w_max) < K)

/-- Pointwise evaluation of `thrThrFun`. -/
theorem thrThrFun_eq {m b n : ℕ} (hmb : m * b ≤ n) (w_max K : ℕ) (x : BitString n) :
    thrThrFun hmb w_max K x =
      decide (#(univ.filter fun i : Fin m => weight (sliceBlock hmb x i) ≤ w_max) < K) := rfl

/-- Two-counter `ReadOnceProgram` of length `n` and state space `Fin (m + 1) × Fin (b + 1)`
computing `thrThrFun hmb w_max K` (width `(m + 1) * (b + 1)`). -/
def thrThrProgram {m b n : ℕ} (_hmb : m * b ≤ n) (_hb : 0 < b) (w_max K : ℕ) :
    ReadOnceProgram n (Fin (m + 1) × Fin (b + 1)) Bool where
  start := (⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ b⟩)
  step t s bit :=
    if t.1 < m * b then
      let w' : ℕ := s.2.1 + if bit then 1 else 0
      if t.1 % b + 1 < b then
        (s.1, ⟨min w' b, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      else
        let c' : ℕ := s.1.1 + if w' ≤ w_max then 1 else 0
        (⟨min c' m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ⟨0, Nat.zero_lt_succ b⟩)
    else
      s
  accept s := decide (s.1.1 < K)

/-- `thrThrProgram` computes `thrThrFun` exactly on every input string `x : BitString n`. -/
theorem thrThrProgram_eval {m b n : ℕ} (hmb : m * b ≤ n) (hb : 0 < b) (w_max K : ℕ)
    (x : BitString n) :
    (thrThrProgram hmb hb w_max K).eval x = thrThrFun hmb w_max K x := by
  classical
  let P := thrThrProgram hmb hb w_max K
  -- Track prefix fold state at step `t ≤ n`
  let stateAt (t : ℕ) (ht : t ≤ n) : Fin (m + 1) × Fin (b + 1) :=
    Fin.foldl t (fun s i => P.step ⟨i.1, lt_of_lt_of_le i.2 ht⟩ s (x ⟨i.1, lt_of_lt_of_le i.2 ht⟩))
      P.start
  have hstep (t : ℕ) (ht : t + 1 ≤ n) :
      stateAt (t + 1) ht = P.step ⟨t, ht⟩ (stateAt t (Nat.le_of_succ_le ht)) (x ⟨t, ht⟩) := by
    simp only [stateAt, Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
  -- Loop invariant for `t ≤ m * b`:
  -- `c = #{i : Fin m | i.1 < t / b ∧ weight (sliceBlock x i) ≤ w_max}`
  -- `w = #{j : Fin b | j.1 < t % b ∧ x (blockPos (t / b) j) = true}` (or `0` when `t = m * b`)
  have hinv : ∀ t : ℕ, (ht : t ≤ m * b) →
      (stateAt t (ht.trans hmb)).1.1 =
        #(univ.filter fun i : Fin m => i.1 < t / b ∧ weight (sliceBlock hmb x i) ≤ w_max) ∧
      (stateAt t (ht.trans hmb)).2.1 =
        if hlt : t < m * b then
          #(univ.filter fun j : Fin b =>
            j.1 < t % b ∧ sliceBlock hmb x ⟨t / b, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ j =
              true)
        else 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [stateAt, P, thrThrProgram, Fin.foldl_zero, Nat.zero_div, Nat.zero_mod,
        Nat.not_lt_zero, false_and, filter_false, card_empty, dite_eq_ite, ite_self, and_self]
    | succ t ih =>
      intro hts
      have ht_lt : t < m * b := Nat.lt_of_succ_le hts
      obtain ⟨ih1, ih2⟩ := ih ht_lt.le
      rw [hstep t (hts.trans hmb)]
      simp only [P, thrThrProgram, ht_lt, ↓reduceIte]
      set q : ℕ := t / b
      set r : ℕ := t % b
      have hq_lt : q < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hr_lt : r < b := Nat.mod_lt t hb
      have ht_eq : q * b + r = t := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod t b
      have hx_eq : x ⟨t, hts.trans hmb⟩ = sliceBlock hmb x ⟨q, hq_lt⟩ ⟨r, hr_lt⟩ := by
        simp only [sliceBlock, blockPos]
        congr 1; ext; exact ht_eq.symm
      simp only [ht_lt, ↓reduceDIte] at ih2
      have hwt_succ : (stateAt t (ht_lt.le.trans hmb)).2.1 +
        (if x ⟨t, hts.trans hmb⟩ then 1 else 0) =
          #(univ.filter fun j : Fin b =>
            j.1 < r + 1 ∧ sliceBlock hmb x ⟨q, hq_lt⟩ j = true) := by
        rw [ih2, hx_eq]
        have hpart : (univ.filter fun j : Fin b =>
            j.1 < r + 1 ∧ sliceBlock hmb x ⟨q, hq_lt⟩ j = true) =
            (univ.filter fun j : Fin b =>
              j.1 < r ∧ sliceBlock hmb x ⟨q, hq_lt⟩ j = true) ∪
            (if sliceBlock hmb x ⟨q, hq_lt⟩ ⟨r, hr_lt⟩ = true then {⟨r, hr_lt⟩} else ∅) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_union]
          by_cases hjr : j.1 < r
          · split_ifs <;> simp [hjr, Nat.lt_succ_of_lt hjr, Fin.ext_iff, ne_of_lt hjr]
          · by_cases hjeq : j = ⟨r, hr_lt⟩
            · subst hjeq; split_ifs with hval <;> simp [hval]
            · have hne : j.1 ≠ r := fun h => hjeq (Fin.ext h)
              have hnot : ¬j.1 < r + 1 := by omega
              split_ifs <;> simp [hjr, hnot, hjeq]
        rw [hpart]
        split_ifs with hval
        · rw [card_union_of_disjoint (disjoint_singleton_right.2 (by simp)), card_singleton]
        · rw [union_empty, add_zero]
      have hwt_le_b : #(univ.filter fun j : Fin b =>
          j.1 < r + 1 ∧ sliceBlock hmb x ⟨q, hq_lt⟩ j = true) ≤ b :=
        (card_le_univ _).trans (by simp)
      by_cases hr1 : r + 1 < b
      · simp only [hr1, ↓reduceIte]
        have hdiv : (t + 1) / b = q := by
          rw [show t + 1 = b * q + (r + 1) by rw [Nat.mul_comm b q]; omega,
            Nat.mul_add_div hb, Nat.div_eq_of_lt hr1, add_zero]
        have hmod : (t + 1) % b = r + 1 := by
          rw [show t + 1 = b * q + (r + 1) by rw [Nat.mul_comm b q]; omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
        have hlt_succ : t + 1 < m * b := by
          have : (q + 1) * b ≤ m * b := Nat.mul_le_mul_right b hq_lt
          nlinarith
        refine ⟨?_, ?_⟩
        · rw [hdiv]; exact ih1
        · rw [hwt_succ, Nat.min_eq_left hwt_le_b]
          simp only [hlt_succ, ↓reduceDIte]
          congr 1; ext j; simp [hdiv, hmod]
      · simp only [hr1, ↓reduceIte]
        have hr_last : r + 1 = b := by omega
        have hdiv : (t + 1) / b = q + 1 := by
          rw [show t + 1 = b * (q + 1) by nlinarith, Nat.mul_div_cancel_left _ hb]
        have hmod : (t + 1) % b = 0 := by
          rw [show t + 1 = b * (q + 1) by nlinarith, Nat.mul_mod_right]
        have hfull_wt : #(univ.filter fun j : Fin b =>
            j.1 < r + 1 ∧ sliceBlock hmb x ⟨q, hq_lt⟩ j = true) =
            weight (sliceBlock hmb x ⟨q, hq_lt⟩) := by
          rw [hr_last, weight]
          congr 1; ext j; simp
        rw [hwt_succ, hfull_wt]
        have hcnt_succ : (stateAt t (ht_lt.le.trans hmb)).1.1 +
            (if weight (sliceBlock hmb x ⟨q, hq_lt⟩) ≤ w_max then 1 else 0) =
            #(univ.filter fun i : Fin m =>
              i.1 < q + 1 ∧ weight (sliceBlock hmb x i) ≤ w_max) := by
          rw [ih1]
          have hpart : (univ.filter fun i : Fin m =>
              i.1 < q + 1 ∧ weight (sliceBlock hmb x i) ≤ w_max) =
              (univ.filter fun i : Fin m =>
                i.1 < q ∧ weight (sliceBlock hmb x i) ≤ w_max) ∪
              (if weight (sliceBlock hmb x ⟨q, hq_lt⟩) ≤ w_max then {⟨q, hq_lt⟩} else ∅) := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_union]
            by_cases hiq : i.1 < q
            · split_ifs <;> simp [hiq, Nat.lt_succ_of_lt hiq, Fin.ext_iff, ne_of_lt hiq]
            · by_cases hieq : i = ⟨q, hq_lt⟩
              · subst hieq; split_ifs with hval <;> simp [hval]
              · have hne : i.1 ≠ q := fun h => hieq (Fin.ext h)
                have hnot : ¬i.1 < q + 1 := by omega
                split_ifs <;> simp [hiq, hnot, hieq]
          rw [hpart]
          split_ifs with hval
          · rw [card_union_of_disjoint (disjoint_singleton_right.2 (by simp)), card_singleton]
          · rw [union_empty, add_zero]
        have hcnt_le_m : #(univ.filter fun i : Fin m =>
            i.1 < q + 1 ∧ weight (sliceBlock hmb x i) ≤ w_max) ≤ m :=
          (card_le_univ _).trans (by simp)
        refine ⟨?_, ?_⟩
        · rw [hcnt_succ, Nat.min_eq_left hcnt_le_m, hdiv]
        · split_ifs with hlt'
          · simp [hmod]
          · rfl
  -- For `m * b ≤ t ≤ n`, the state stays constant
  have htail : ∀ d : ℕ, (hd : m * b + d ≤ n) → stateAt (m * b + d) hd = stateAt (m * b) hmb := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h1 := hstep (m * b + d) hd
      have hnot : ¬(m * b + d < m * b) := by omega
      simp only [P, thrThrProgram, hnot, ↓reduceIte] at h1
      exact h1.trans (ih (by omega))
  have hfinal : P.finalState x = stateAt n le_rfl := rfl
  have hn_eq : stateAt n le_rfl = stateAt (m * b) hmb := by
    have := htail (n - m * b) (by omega)
    simpa [Nat.add_sub_of_le hmb] using this
  have hmb_res := (hinv (m * b) le_rfl).1
  rw [Nat.mul_div_cancel _ hb] at hmb_res
  change P.accept (P.finalState x) = thrThrFun hmb w_max K x
  rw [hfinal, hn_eq]
  simp only [P, thrThrProgram, thrThrFun, hmb_res]
  congr 1; congr 1; congr 1
  ext i; simp


end Papers.arxiv_2405_13143
