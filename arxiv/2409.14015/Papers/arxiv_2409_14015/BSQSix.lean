module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasong Liu and Huazhong Lü,
   "The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of
   the balanced shuffle-cube", arXiv:2409.14015 (v1), https://arxiv.org/abs/2409.14015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.VertexBipancyclicity
public import Papers.arxiv_2409_14015.Defs

/-!
# Balanced Shuffle-Cube $BSQ_6$: Base Case Cycles

This module formalizes the base case $n = 6$ of the vertex-bipancyclicity theorem for the
balanced shuffle-cube $BSQ_6$ (`balancedShuffleCube 6`) from Section 4 of Yasong Liu and
Huazhong Lü, *The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity
of the balanced shuffle-cube* (`arXiv:2409.14015v1`, 2024), proving under standard Lean axioms the
existence of simple cycles of every even length $4 \le \ell \le 64$ passing through the all-false
vertex `bsqZeroVertex 6`.

## Main declarations

* `bsqZeroVertex`, `bsqZeroVertex_def`, `bsqZeroVertex_apply`:
  the all-false `n`-bit vertex `00...0`.
* `bsqSixEquivFin64`, `bsqSixEquivFin64_apply`,
  `bsqSixEquivFin64_symm_apply`, `bsqSixEquivFin64_bsqZeroVertex`,
  `bsqSixEquivFin64_symm_zero`: canonical binary equivalence `(Fin 6 → Bool) ≃ Fin 64`.
* `bsqSixFin64AdjBool`, `bsqSixFin64AdjBool_def`,
  `bsqSixFin64`, `bsqSixFin64_def`, `bsqSixFin64_adj`,
  `instDecidableRelBsqSixFin64Adj`: fast decidable `Fin 64` realization of $BSQ_6$
  via 4-bit prefix `x.val / 4` and 2-bit suffix `x.val % 4`.
* `bsqSixIsoFin64`, `bsqSixIsoFin64_apply`,
  `bsqSixIsoFin64_symm_apply`, `bsqSixIsoFin64_zero`,
  `bsqSixIsoFin64_symm_zero`: graph isomorphism
  `balancedShuffleCube 6 (by decide) ≃g bsqSixFin64`.
* `bsqSixCycleList`, `balancedShuffleCube_six_exists_cycle_at_zero`:
  verified even-length cycles of lengths `4, 6, ..., 64` at `bsqZeroVertex 6`.

## Source correspondence

* Section 4, Lemma 9 and Table 2 of Yasong Liu and Huazhong Lü (`arXiv:2409.14015v1`, 2024):
  `balancedShuffleCube_six_exists_cycle_at_zero`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2409_14015

open SimpleGraph

/-! ### All-false base vertex -/

section ZeroVertex

/-- The all-false `n`-bit vertex `00...0` in `balancedShuffleCube n hn`. -/
def bsqZeroVertex (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional expansion of `bsqZeroVertex`. -/
theorem bsqZeroVertex_def (n : ℕ) : bsqZeroVertex n = fun _ ↦ false := rfl

@[simp, grind =]
theorem bsqZeroVertex_apply (n : ℕ) (i : Fin n) : bsqZeroVertex n i = false := rfl

end ZeroVertex

/-! ### Binary encoding and fast `Fin 64` realization of $BSQ_6$ -/

section Fin64Model

private def bits4ToNat (p : Fin 4 → Bool) : ℕ :=
  ∑ i : Fin 4, if p i then 2 ^ i.val else 0

private def bits2ToNat (s : Fin 2 → Bool) : ℕ :=
  ∑ i : Fin 2, if s i then 2 ^ i.val else 0

private lemma bits4ToNat_lt : ∀ p : Fin 4 → Bool, bits4ToNat p < 16 := by
  decide

private lemma bits2ToNat_lt : ∀ s : Fin 2 → Bool, bits2ToNat s < 4 := by
  decide

private lemma bit_bits4ToNat (p : Fin 4 → Bool) (k : Fin 4) :
    ((bits4ToNat p / 2 ^ k.val) % 2 == 1) = p k := by
  fin_cases k <;> revert p <;> decide

private lemma bit_bits2ToNat :
    ∀ (s : Fin 2 → Bool) (k : Fin 2), ((bits2ToNat s / 2 ^ k.val) % 2 == 1) = s k := by
  decide

private lemma bits4ToNat_of_bits :
    ∀ a : Fin 16, bits4ToNat (fun i : Fin 4 ↦ (a.val / 2 ^ i.val) % 2 == 1) = a.val := by
  decide

private lemma bits2ToNat_of_bits :
    ∀ b : Fin 4, bits2ToNat (fun i : Fin 2 ↦ (b.val / 2 ^ i.val) % 2 == 1) = b.val := by
  decide

private lemma bits4ToNat_injective : Function.Injective bits4ToNat := by
  intro p q hpq
  funext k
  rw [← bit_bits4ToNat p k, ← bit_bits4ToNat q k, hpq]

private lemma bits2ToNat_injective : Function.Injective bits2ToNat := by
  intro s t hst
  funext k
  rw [← bit_bits2ToNat s k, ← bit_bits2ToNat t k, hst]

private lemma sum_bits6_eq (u : Fin 6 → Bool) :
    (∑ i : Fin 6, if u i then 2 ^ i.val else 0) =
      bits4ToNat (prefixBits 4 (by omega) u) * 4 +
        bits2ToNat (suffixBits 2 (by omega) u) := by
  simp only [bits4ToNat, bits2ToNat, Fin.sum_univ_six, Fin.sum_univ_four, Fin.sum_univ_two,
    prefixBits_apply, suffixBits_apply, Nat.add_mul]
  norm_num
  ring

private lemma sum_bits6_lt (u : Fin 6 → Bool) :
    (∑ i : Fin 6, if u i then 2 ^ i.val else 0) < 64 := by
  rw [sum_bits6_eq u]
  have h4 := bits4ToNat_lt (prefixBits 4 (by omega) u)
  have h2 := bits2ToNat_lt (suffixBits 2 (by omega) u)
  omega

private lemma div_pow_four_mul_add_lt {a b : ℕ} (hb : b < 4) :
    ∀ i : Fin 6,
      ((a * 4 + b) / 2 ^ i.val) % 2 =
        if i.val < 2 then (b / 2 ^ i.val) % 2 else (a / 2 ^ (i.val - 2)) % 2 := by
  intro i
  fin_cases i <;>
    simp only [Nat.reducePow, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, Nat.div_one] <;>
    omega

/-- Canonical binary equivalence `(Fin 6 → Bool) ≃ Fin 64` sending `u` to
`∑ i : Fin 6, if u i then 2 ^ i.val else 0`. -/
def bsqSixEquivFin64 : (Fin 6 → Bool) ≃ Fin 64 where
  toFun u := ⟨∑ i : Fin 6, if u i then 2 ^ i.val else 0, by exact sum_bits6_lt u⟩
  invFun x i := (x.val / 2 ^ i.val) % 2 == 1
  left_inv u := by
    funext i
    dsimp only
    rw [sum_bits6_eq u]
    have hb : bits2ToNat (suffixBits 2 (by omega) u) < 4 := bits2ToNat_lt _
    rw [div_pow_four_mul_add_lt hb i]
    split_ifs with hi
    · exact bit_bits2ToNat (suffixBits 2 (by omega) u) ⟨i.val, hi⟩
    · have h := bit_bits4ToNat (prefixBits 4 (by omega) u) ⟨i.val - 2, by omega⟩
      rw [prefixBits_apply] at h
      convert h using 3
      dsimp only; omega
  right_inv x := by
    ext
    dsimp only
    rw [sum_bits6_eq]
    let a : Fin 16 := ⟨x.val / 4, by omega⟩
    let b : Fin 4 := ⟨x.val % 4, by omega⟩
    have hpre : prefixBits 4 (by omega) (fun i : Fin 6 ↦ (x.val / 2 ^ i.val) % 2 == 1) =
        fun j : Fin 4 ↦ (a.val / 2 ^ j.val) % 2 == 1 := by
      funext j
      simp only [prefixBits_apply]
      congr 1
      fin_cases j <;> simp only [Nat.reducePow, Nat.div_one, a] <;> omega
    have hsuf : suffixBits 2 (by omega) (fun i : Fin 6 ↦ (x.val / 2 ^ i.val) % 2 == 1) =
        fun j : Fin 2 ↦ (b.val / 2 ^ j.val) % 2 == 1 := by
      funext j
      simp only [suffixBits_apply]
      congr 1
      fin_cases j <;> simp only [Nat.pow_zero, Nat.pow_one, Nat.div_one, b] <;> omega
    rw [hpre, hsuf, bits4ToNat_of_bits a, bits2ToNat_of_bits b]
    dsimp only [a, b]
    omega

@[simp, grind =]
theorem bsqSixEquivFin64_apply (u : Fin 6 → Bool) :
    bsqSixEquivFin64 u = ⟨∑ i : Fin 6, if u i then 2 ^ i.val else 0, by exact sum_bits6_lt u⟩ :=
  rfl

@[simp, grind =]
theorem bsqSixEquivFin64_symm_apply (x : Fin 64) (i : Fin 6) :
    bsqSixEquivFin64.symm x i = ((x.val / 2 ^ i.val) % 2 == 1) := rfl

/-- `bsqSixEquivFin64` maps `bsqZeroVertex 6` to `0`. -/
theorem bsqSixEquivFin64_bsqZeroVertex : bsqSixEquivFin64 (bsqZeroVertex 6) = 0 := by
  ext
  simp [bsqSixEquivFin64_apply, bsqZeroVertex_apply]

/-- `bsqSixEquivFin64.symm` maps `0` to `bsqZeroVertex 6`. -/
theorem bsqSixEquivFin64_symm_zero : bsqSixEquivFin64.symm 0 = bsqZeroVertex 6 := by
  rw [← bsqSixEquivFin64_bsqZeroVertex, Equiv.symm_apply_apply]

/-- Fast Boolean adjacency test on `Fin 64` for $BSQ_6$, expressed directly via the `Fin 16`
4-bit prefix `x.val / 4` and the `Fin 4` 2-bit suffix `x.val % 4`. -/
def bsqSixFin64AdjBool (x y : Fin 64) : Bool :=
  let px := x.val / 4
  let sx := x.val % 4
  let py := y.val / 4
  let sy := y.val % 4
  (px == py &&
    ((sx / 2 == sy / 2 && sx % 2 != sy % 2) || (sx % 2 == sy % 2 && sx / 2 != sy / 2))) ||
  (sx == sy &&
    ((px / 4) % 2 != (py / 4) % 2 &&
      (py / 4 == (px / 4 + 1) % 4 || px / 4 == (py / 4 + 1) % 4) &&
      (py % 4 == px % 4 ||
        if (px / 4) % 2 == 1 then (py % 4 + 1) % 4 == px % 4 else (px % 4 + 1) % 4 == py % 4)))

/-- Definitional expansion of `bsqSixFin64AdjBool`. -/
theorem bsqSixFin64AdjBool_def (x y : Fin 64) :
    bsqSixFin64AdjBool x y =
      ((x.val / 4 == y.val / 4 &&
          (((x.val % 4) / 2 == (y.val % 4) / 2 && (x.val % 4) % 2 != (y.val % 4) % 2) ||
            ((x.val % 4) % 2 == (y.val % 4) % 2 && (x.val % 4) / 2 != (y.val % 4) / 2))) ||
        (x.val % 4 == y.val % 4 &&
          ((x.val / 4 / 4) % 2 != (y.val / 4 / 4) % 2 &&
            (y.val / 4 / 4 == (x.val / 4 / 4 + 1) % 4 ||
              x.val / 4 / 4 == (y.val / 4 / 4 + 1) % 4) &&
            (y.val / 4 % 4 == x.val / 4 % 4 ||
              if (x.val / 4 / 4) % 2 == 1 then (y.val / 4 % 4 + 1) % 4 == x.val / 4 % 4
              else (x.val / 4 % 4 + 1) % 4 == y.val / 4 % 4)))) := rfl

private lemma bsqPrefixAux_symm (ahi alo bhi blo : ℕ) :
    ((ahi % 2 != bhi % 2 &&
        (bhi == (ahi + 1) % 4 || ahi == (bhi + 1) % 4) &&
        (blo == alo ||
          if ahi % 2 == 1 then (blo + 1) % 4 == alo else (alo + 1) % 4 == blo)) = true) →
      ((bhi % 2 != ahi % 2 &&
        (ahi == (bhi + 1) % 4 || bhi == (ahi + 1) % 4) &&
        (alo == blo ||
          if bhi % 2 == 1 then (alo + 1) % 4 == blo else (blo + 1) % 4 == alo)) = true) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  rintro ⟨⟨hpar, hhi⟩, hlo⟩
  refine ⟨⟨hpar.symm, hhi.symm⟩, ?_⟩
  rcases hlo with h | h
  · exact Or.inl h.symm
  · right
    have ha : ahi % 2 = 0 ∨ ahi % 2 = 1 := Nat.mod_two_eq_zero_or_one ahi
    have hb : bhi % 2 = 0 ∨ bhi % 2 = 1 := Nat.mod_two_eq_zero_or_one bhi
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1 <;> simp_all

private lemma bsqSixFin64AdjBool_symm (x y : Fin 64)
    (h : bsqSixFin64AdjBool x y = true) : bsqSixFin64AdjBool y x = true := by
  rw [bsqSixFin64AdjBool_def] at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1 ⊢
    rcases h1 with ⟨hp, hs⟩
    refine ⟨hp.symm, ?_⟩
    rcases hs with ⟨hdiv, hmod⟩ | ⟨hmod, hdiv⟩
    · exact Or.inl ⟨hdiv.symm, hmod.symm⟩
    · exact Or.inr ⟨hmod.symm, hdiv.symm⟩
  · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
    rw [Bool.and_eq_true] at h2 ⊢
    rcases h2 with ⟨hs, hrest⟩
    refine ⟨beq_iff_eq.mpr (beq_iff_eq.mp hs).symm, ?_⟩
    exact bsqPrefixAux_symm (x.val / 4 / 4) (x.val / 4 % 4) (y.val / 4 / 4) (y.val / 4 % 4) hrest

private lemma bsqSixFin64AdjBool_irrefl (x : Fin 64) : ¬ bsqSixFin64AdjBool x x = true := by
  simp [bsqSixFin64AdjBool]

/-- Explicit `Fin 64` realization of the 6-dimensional balanced shuffle-cube $BSQ_6$. -/
def bsqSixFin64 : SimpleGraph (Fin 64) where
  Adj x y := bsqSixFin64AdjBool x y = true
  symm.symm x y h := by exact bsqSixFin64AdjBool_symm x y h
  loopless.irrefl x h := by exact bsqSixFin64AdjBool_irrefl x h

/-- Definitional expansion of `bsqSixFin64`. -/
theorem bsqSixFin64_def :
    bsqSixFin64 =
      { Adj := fun x y ↦ bsqSixFin64AdjBool x y = true
        symm := ⟨fun x y h ↦ by exact bsqSixFin64AdjBool_symm x y h⟩
        loopless := ⟨fun x h ↦ by exact bsqSixFin64AdjBool_irrefl x h⟩ } := rfl

@[simp, grind =]
theorem bsqSixFin64_adj {x y : Fin 64} :
    bsqSixFin64.Adj x y ↔ bsqSixFin64AdjBool x y = true := Iff.rfl

/-- Decidable adjacency instance for `bsqSixFin64`. -/
instance instDecidableRelBsqSixFin64Adj : DecidableRel bsqSixFin64.Adj := fun x y ↦
  decidable_of_iff (bsqSixFin64AdjBool x y = true) bsqSixFin64_adj.symm

private lemma hypercubeTwo_adj_iff_bits2ToNat :
    ∀ s t : Fin 2 → Bool,
      (hypercubeGraph 2).Adj s t ↔
        (((bits2ToNat s / 2 == bits2ToNat t / 2 && bits2ToNat s % 2 != bits2ToNat t % 2) ||
          (bits2ToNat s % 2 == bits2ToNat t % 2 &&
            bits2ToNat s / 2 != bits2ToNat t / 2)) = true) := by
  decide

private lemma bits4_two_eq :
    ∀ p : Fin 4 → Bool, p 2 = ((bits4ToNat p / 4) % 2 == 1) := by
  decide

private lemma bits4_bsqTwoBitsVal_hi :
    ∀ p : Fin 4 → Bool, bsqTwoBitsVal (p 3) (p 2) = ((bits4ToNat p / 4 : ℕ) : ZMod 4) := by
  decide

private lemma bits4_bsqTwoBitsVal_lo :
    ∀ p : Fin 4 → Bool, bsqTwoBitsVal (p 1) (p 0) = ((bits4ToNat p % 4 : ℕ) : ZMod 4) := by
  decide

private lemma fin4_parity_ne_iff :
    ∀ a b : Fin 4, ((a.val % 2 == 1) ≠ (b.val % 2 == 1)) ↔ (a.val % 2 != b.val % 2) = true := by
  decide

private lemma fin4_zmod_step_iff :
    ∀ a b : Fin 4,
      ((b.val : ZMod 4) = (a.val : ZMod 4) + 1 ∨ (b.val : ZMod 4) = (a.val : ZMod 4) - 1) ↔
        (b.val == (a.val + 1) % 4 || a.val == (b.val + 1) % 4) = true := by
  decide

private lemma fin4_zmod_lo_step_iff :
    ∀ (c : Bool) (a b : Fin 4),
      ((b.val : ZMod 4) = (a.val : ZMod 4) + (if c then -1 else 1) ∨
          (b.val : ZMod 4) = (a.val : ZMod 4)) ↔
        (b.val == a.val ||
          if c then (b.val + 1) % 4 == a.val else (a.val + 1) % 4 == b.val) = true := by
  decide

private lemma bsqBaseGraph_adj_iff_bits4ToNat (p q : Fin 4 → Bool) :
    bsqBaseGraph.Adj p q ↔
      (((bits4ToNat p / 4) % 2 != (bits4ToNat q / 4) % 2 &&
        (bits4ToNat q / 4 == (bits4ToNat p / 4 + 1) % 4 ||
          bits4ToNat p / 4 == (bits4ToNat q / 4 + 1) % 4) &&
        (bits4ToNat q % 4 == bits4ToNat p % 4 ||
          if (bits4ToNat p / 4) % 2 == 1 then
            (bits4ToNat q % 4 + 1) % 4 == bits4ToNat p % 4
          else (bits4ToNat p % 4 + 1) % 4 == bits4ToNat q % 4)) = true) := by
  have hp16 := bits4ToNat_lt p
  have hq16 := bits4ToNat_lt q
  let phi : Fin 4 := ⟨bits4ToNat p / 4, by omega⟩
  let plo : Fin 4 := ⟨bits4ToNat p % 4, by omega⟩
  let qhi : Fin 4 := ⟨bits4ToNat q / 4, by omega⟩
  let qlo : Fin 4 := ⟨bits4ToNat q % 4, by omega⟩
  rw [bsqBaseGraph_adj, bits4_bsqTwoBitsVal_hi p, bits4_bsqTwoBitsVal_hi q,
    bits4_bsqTwoBitsVal_lo p, bits4_bsqTwoBitsVal_lo q, bits4_two_eq p, bits4_two_eq q]
  change ((phi.val % 2 == 1) ≠ (qhi.val % 2 == 1) ∧
      ((qhi.val : ZMod 4) = (phi.val : ZMod 4) + 1 ∨
        (qhi.val : ZMod 4) = (phi.val : ZMod 4) - 1) ∧
      ((qlo.val : ZMod 4) = (plo.val : ZMod 4) + (if phi.val % 2 == 1 then -1 else 1) ∨
        (qlo.val : ZMod 4) = (plo.val : ZMod 4))) ↔
    ((phi.val % 2 != qhi.val % 2 &&
        (qhi.val == (phi.val + 1) % 4 || phi.val == (qhi.val + 1) % 4) &&
        (qlo.val == plo.val ||
          if phi.val % 2 == 1 then (qlo.val + 1) % 4 == plo.val
          else (plo.val + 1) % 4 == qlo.val)) = true)
  rw [fin4_parity_ne_iff phi qhi, fin4_zmod_step_iff phi qhi,
    fin4_zmod_lo_step_iff (phi.val % 2 == 1) plo qlo]
  simp only [Bool.and_eq_true, and_assoc]

/-- Canonical graph isomorphism `balancedShuffleCube 6 (by decide) ≃g bsqSixFin64` induced by
`bsqSixEquivFin64`. -/
def bsqSixIsoFin64 : balancedShuffleCube 6 (by decide) ≃g bsqSixFin64 where
  toEquiv := bsqSixEquivFin64
  map_rel_iff' {u v} := by
    rw [bsqSixFin64_adj, bsqSixFin64AdjBool_def, balancedShuffleCube_adj_of_six_le (by decide)
      (by decide), balancedShuffleCube_adj_two]
    have hx := sum_bits6_eq u
    have hy := sum_bits6_eq v
    have hsx_lt : bits2ToNat (suffixBits 2 (by omega) u) < 4 := bits2ToNat_lt _
    have hsy_lt : bits2ToNat (suffixBits 2 (by omega) v) < 4 := bits2ToNat_lt _
    have hpx : (bsqSixEquivFin64 u).val / 4 = bits4ToNat (prefixBits 4 (by omega) u) := by
      dsimp only [bsqSixEquivFin64_apply]; omega
    have hpy : (bsqSixEquivFin64 v).val / 4 = bits4ToNat (prefixBits 4 (by omega) v) := by
      dsimp only [bsqSixEquivFin64_apply]; omega
    have hsx : (bsqSixEquivFin64 u).val % 4 = bits2ToNat (suffixBits 2 (by omega) u) := by
      dsimp only [bsqSixEquivFin64_apply]; omega
    have hsy : (bsqSixEquivFin64 v).val % 4 = bits2ToNat (suffixBits 2 (by omega) v) := by
      dsimp only [bsqSixEquivFin64_apply]; omega
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      hpx, hpy, hsx, hsy, ← hypercubeTwo_adj_iff_bits2ToNat, ← bsqBaseGraph_adj_iff_bits4ToNat,
      bits4ToNat_injective.eq_iff, bits2ToNat_injective.eq_iff]

@[simp, grind =]
theorem bsqSixIsoFin64_apply (u : Fin 6 → Bool) :
    bsqSixIsoFin64 u = bsqSixEquivFin64 u := rfl

@[simp, grind =]
theorem bsqSixIsoFin64_symm_apply (x : Fin 64) :
    bsqSixIsoFin64.symm x = bsqSixEquivFin64.symm x := rfl

/-- `bsqSixIsoFin64` maps `bsqZeroVertex 6` to `0`. -/
theorem bsqSixIsoFin64_zero : bsqSixIsoFin64 (bsqZeroVertex 6) = 0 :=
  bsqSixEquivFin64_bsqZeroVertex

/-- `bsqSixIsoFin64.symm` maps `0` to `bsqZeroVertex 6`. -/
theorem bsqSixIsoFin64_symm_zero : bsqSixIsoFin64.symm 0 = bsqZeroVertex 6 :=
  bsqSixEquivFin64_symm_zero

end Fin64Model

/-! ### Base $n = 6$ cycle witnesses -/

section BaseCycles

/-- Explicit vertex list in `Fin 64` for a simple cycle of even length `ℓ` (`4 ≤ ℓ ≤ 64`)
passing through `000000` in $BSQ_6$. -/
def bsqSixCycleList : ℕ → List (Fin 64)
  | 4 => [0, 1, 3, 2]
  | 6 => [0, 1, 3, 23, 22, 2]
  | 8 => [0, 1, 3, 23, 21, 20, 22, 2]
  | 10 => [0, 1, 3, 23, 21, 37, 36, 20, 22, 2]
  | 12 => [0, 1, 3, 23, 21, 37, 39, 38, 36, 20, 22, 2]
  | 14 => [0, 1, 3, 23, 21, 37, 39, 55, 54, 38, 36, 20, 22, 2]
  | 16 => [0, 1, 3, 23, 21, 37, 39, 55, 53, 52, 54, 38, 36, 20, 22, 2]
  | 18 => [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 12, 48, 50, 34, 32, 16, 18, 2]
  | 20 => [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 22 => [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 24 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 26 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16,
       18, 2]
  | 28 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 46, 44, 28, 30, 14, 12, 48, 50, 34,
       32, 16, 18, 2]
  | 30 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 62, 46, 44, 28, 30, 14, 12, 48,
       50, 34, 32, 16, 18, 2]
  | 32 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 60, 62, 46, 44, 28, 30, 14,
       12, 48, 50, 34, 32, 16, 18, 2]
  | 34 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 8, 60, 62, 46, 44, 28,
       30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 36 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 10, 8, 60, 62, 46,
       44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 38 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 26, 10, 8, 60,
       62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 40 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 24, 26, 10,
       8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 42 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 40, 24,
       26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 44 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 42,
       40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 46 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 48 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 50 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16,
       18, 2]
  | 52 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 7, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34,
       32, 16, 18, 2]
  | 54 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 7, 23, 22, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48,
       50, 34, 32, 16, 18, 2]
  | 56 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 7, 23, 21, 20, 22, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14,
       12, 48, 50, 34, 32, 16, 18, 2]
  | 58 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 7, 23, 21, 37, 36, 20, 22, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28,
       30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 60 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 7, 23, 21, 37, 39, 38, 36, 20, 22, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46,
       44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 62 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 7, 23, 21, 37, 39, 55, 54, 38, 36, 20, 22, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60,
       62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | 64 =>
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43, 59,
       57, 5, 7, 23, 21, 37, 39, 55, 53, 52, 54, 38, 36, 20, 22, 6, 4, 56, 58, 42, 40, 24, 26, 10,
       8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32, 16, 18, 2]
  | _ => []

private lemma bsqSixCycleList_valid_all :
    (List.range 31).all (fun k ↦
      let ℓ := 2 * k + 4
      let L := bsqSixCycleList ℓ
      bsqSixFin64.isCycleList L && (L.length == ℓ) && (L.head? == some (0 : Fin 64))) = true := by
  decide

/-- Base case $n = 6$ of vertex-bipancyclicity at `bsqZeroVertex 6`: for every even length `ℓ` with
`4 ≤ ℓ ≤ Fintype.card (Fin 6 → Bool)`, `balancedShuffleCube 6 hn` admits a simple cycle of length
`ℓ` based at `bsqZeroVertex 6`. -/
theorem balancedShuffleCube_six_exists_cycle_at_zero (hn : 6 % 4 = 2) {ℓ : ℕ} (h4 : 4 ≤ ℓ)
    (hℓ : ℓ ≤ Fintype.card (Fin 6 → Bool)) (heven : Even ℓ) :
    ∃ c : (balancedShuffleCube 6 hn).Walk (bsqZeroVertex 6) (bsqZeroVertex 6),
      c.IsCycle ∧ c.length = ℓ := by
  have hcard : Fintype.card (Fin 6 → Bool) = 64 := by simp
  rw [hcard] at hℓ
  obtain ⟨t, ht⟩ := heven
  let k : ℕ := (ℓ - 4) / 2
  have hk_lt : k < 31 := by omega
  have hℓ_eq : 2 * k + 4 = ℓ := by omega
  have hall := List.all_eq_true.mp bsqSixCycleList_valid_all k (List.mem_range.mpr hk_lt)
  rw [hℓ_eq] at hall
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨⟨hcyc_list, hlen_list⟩, hhead_list⟩ := hall
  have hzero_mem : (0 : Fin 64) ∈ bsqSixCycleList ℓ := by
    cases hL : bsqSixCycleList ℓ with
    | nil => rw [hL] at hhead_list; cases hhead_list
    | cons a as =>
      rw [hL, List.head?_cons, Option.some.injEq] at hhead_list
      subst hhead_list
      exact List.mem_cons_self
  obtain ⟨c₆₄, hc₆₄_cyc, hc₆₄_len⟩ :=
    exists_isCycle_of_isCycleList_at (G := bsqSixFin64) hcyc_list hzero_mem
  obtain ⟨c₀, hc₀_cyc, hc₀_len⟩ :
      ∃ c : (balancedShuffleCube 6 (by decide)).Walk (bsqZeroVertex 6) (bsqZeroVertex 6),
        c.IsCycle ∧ c.length = ℓ := by
    refine ⟨(c₆₄.map bsqSixIsoFin64.symm.toHom).copy bsqSixIsoFin64_symm_zero
      bsqSixIsoFin64_symm_zero, ?_, ?_⟩
    · rw [Walk.isCycle_copy]
      exact hc₆₄_cyc.map bsqSixIsoFin64.symm.injective
    · rw [Walk.length_copy, Walk.length_map, hc₆₄_len, hlen_list]
  exact ⟨c₀, hc₀_cyc, hc₀_len⟩

end BaseCycles

end Papers.arxiv_2409_14015
