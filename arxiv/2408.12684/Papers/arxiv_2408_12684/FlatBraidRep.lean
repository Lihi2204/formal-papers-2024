module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Egorov, "Virtual Braids and Cluster
   Algebras", arXiv:2408.12684v1 (https://arxiv.org/abs/2408.12684). Copyright © 2024 Andrey
   Egorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12684.RatFunBirational
public import PaperLib.GroupTheory.Braid.FlatBraid
public import PaperLib.GroupTheory.Braid.FlatVirtualBraid

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Birational Representations of Flat Braid and Flat Virtual Braid Groups

This module formalizes Sections 5 and 6 of Andrey Egorov, *"Virtual braids and cluster algebras"*
(`arXiv:2408.12684v1`), constructing the birational representations $F_{FB} : FB_n \to \Omega_n$
and $F_{FVB} : FVB_n \to \Delta_n$ on `RatFun K n` over an arbitrary field `K` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2408_12684.opR`, `OmegaGroup`, `fbRepHom`, `fbOmegaHom`: flat crossing operators
  $R_i$, group $\Omega_n$, surjective representation $F_{FB} : FB_n \to \Omega_n$, regularity at
  $(-1, \dots, -1)$ (`fbRepHom_coord_ne_zero_and_regular`), and $FB_3$ witness `exampleFlatBraidW4`.
- `Papers.arxiv_2408_12684.opV`, `DeltaGroup`, `fvbRepHom`, `fvbDeltaHom`: virtual transposition
  operators $V_i$, group $\Delta_n$, surjective representation $F_{FVB} : FVB_n \to \Delta_n$,
  compatibility with `ofFlatBraid`, regularity (`fvbRepHom_coord_ne_zero_and_regular`), and $FVB_3$
  witness `exampleFlatVirtualBraidW5`.

## Source correspondence

- Section 5 (`arXiv:2408.12684v1`, lines 678–751): $R_i$ (`opR`), $\Omega_n$ (`OmegaGroup`),
  Lemma 5.1 (`\label{l2}`, `mapsPoint_fbRepHom_negOne`, `fbRepHom_coord_ne_zero_and_regular`),
  Theorem 5.1 (`\label{th3}`, `opR_mul_self`, `opR_braid`, `opR_comm`, `fbOmegaHom`), and
  Example 5.1 (`exampleFlatBraidW4`, `mapsPoint_fbRepHom_exampleFlatBraidW4`,
  `exampleFlatBraidW4_ne_one`).
- Section 6 (`arXiv:2408.12684v1`, lines 759–841): $V_i$ (`opV`), $\Delta_n$ (`DeltaGroup`),
  Lemma 6.1 (`\label{l3}`, `mapsPoint_fvbRepHom_negOne`, `fvbRepHom_coord_ne_zero_and_regular`),
  Theorem 6.1 (`\label{th4}`, `opV_braid`, `opV_comm`, `opV_mul_self`, `opV_opR_mixed`,
  `opR_opV_comm`, `fvbDeltaHom`), and Example 6.1 (`exampleFlatVirtualBraidW5`,
  `mapsPoint_fvbRepHom_exampleFlatVirtualBraidW5`, `exampleFlatVirtualBraidW5_ne_one`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_12684

open PaperLib
open TauCeti.BraidGroup

section Helpers

private noncomputable abbrev pX {K : Type*} [Field K] {n : ℕ} (m : Fin n) :
    MvPolynomial (Fin n) K := MvPolynomial.X m
private noncomputable abbrev sX {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) : RatFun K n :=
  rfX K n (strand i)
private noncomputable abbrev sX' {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) : RatFun K n :=
  rfX K n (strandSucc i)
private lemma algebraMap_X {K : Type*} [Field K] {n : ℕ} (m : Fin n) :
    algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (MvPolynomial.X m) = rfX K n m :=
  (MvPolynomial.fractionRingX_apply K (Fin n) m).symm
private lemma algebraMap_ne_zero_of_aeval_zero {K : Type*} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (hP : MvPolynomial.aeval (0 : Fin n → K) P ≠ 0) :
    algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (RatFun K n))).mpr
    fun h0 ↦ hP (by simp [h0])
private lemma coord_algebraicIndependent {K : Type*} [Field K] {n : ℕ} (Φ : BirationalOp K n) :
    AlgebraicIndependent K Φ.coord := by
  rw [algebraicIndependent_iff_injective_aeval]; intro P Q hPQ
  have h1 : Φ.toEquiv (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) P) =
      Φ.toEquiv (algebraMap (MvPolynomial (Fin n) K) (RatFun K n) Q) := by
    rw [BirationalOp.apply_algebraMap, BirationalOp.apply_algebraMap, hPQ]
  exact IsFractionRing.injective (MvPolynomial (Fin n) K) (RatFun K n) (Φ.toEquiv.injective h1)
private lemma denom_one_add_ne_zero (K : Type*) [Field K] {n : ℕ} (a b : Fin n) :
    1 + rfX K n b + rfX K n a * rfX K n b ≠ 0 := by
  have h := algebraMap_ne_zero_of_aeval_zero (K := K) (n := n)
    (P := 1 + pX b + pX a * pX b) (by simp)
  simpa only [map_add, map_mul, map_one, algebraMap_X] using h
private lemma mul_toEquiv_apply {K : Type*} [Field K] {n : ℕ}
    (Φ Ψ : BirationalOp K n) (f : RatFun K n) :
    (Φ * Ψ).toEquiv f = Ψ.toEquiv (Φ.toEquiv f) := by rw [BirationalOp.mul_toEquiv]; rfl

end Helpers

/-! ### Flat Braid Operators $R_i$ and Representation $F_{FB} : FB_n \to \Omega_n$ -/

section FlatBraidRep

private noncomputable def opRNum (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1))
    (k : Fin n) : MvPolynomial (Fin n) K :=
  if k = strand i then -(pX (strand i) * pX (strandSucc i))
  else if k = strandSucc i then -(1 + pX (strandSucc i) + pX (strand i) * pX (strandSucc i))
  else pX k
private noncomputable def opRDenom (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1))
    (k : Fin n) : MvPolynomial (Fin n) K :=
  if k = strand i then 1 + pX (strandSucc i) + pX (strand i) * pX (strandSucc i) else 1
private noncomputable def opRCoord (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1))
    (k : Fin n) : RatFun K n :=
  if k = strand i then -(sX i * sX' i) / (1 + sX' i + sX i * sX' i)
  else if k = strandSucc i then -(1 + sX' i + sX i * sX' i) else rfX K n k
private lemma opRDenom_ne_zero {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    opRDenom K n i k ≠ 0 := by
  dsimp only [opRDenom]; split_ifs
  · exact fun h0 ↦ by have h := congrArg (MvPolynomial.aeval (0 : Fin n → K)) h0; simp at h
  · exact one_ne_zero
private lemma opRCoord_eq_div {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    opRCoord K n i k = algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (opRNum K n i k) /
      algebraMap (MvPolynomial (Fin n) K) (RatFun K n) (opRDenom K n i k) := by
  dsimp only [opRCoord, opRNum, opRDenom]
  split_ifs <;> simp [map_add, map_mul, map_neg, map_one, algebraMap_X]
private lemma opRCoord_strand {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) :
    opRCoord K n i (strand i) = -(sX i * sX' i) / (1 + sX' i + sX i * sX' i) := by simp [opRCoord]
private lemma opRCoord_strandSucc {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) :
    opRCoord K n i (strandSucc i) = -(1 + sX' i + sX i * sX' i) := by
  simp [opRCoord, (strand_ne_strandSucc i).symm]
private lemma aeval_opRCoord_denom_eq {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) :
    MvPolynomial.aeval (opRCoord K n i)
      ((1 : MvPolynomial (Fin n) K) + pX (strandSucc i) + pX (strand i) * pX (strandSucc i)) =
      -sX' i := by
  simp only [map_add, map_mul, map_one, MvPolynomial.aeval_X, opRCoord_strand, opRCoord_strandSucc]
  rw [neg_div, neg_mul_neg, div_mul_cancel₀ _ (denom_one_add_ne_zero K (strand i) (strandSucc i))]
  ring
private lemma aeval_opRDenom_ne_zero {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    MvPolynomial.aeval (opRCoord K n i) (opRDenom K n i k) ≠ 0 := by
  dsimp only [opRDenom]; split_ifs
  · rw [aeval_opRCoord_denom_eq i]; exact neg_ne_zero.mpr (rfX_ne_zero K n _)
  · simp
private lemma aeval_opR_div_eq_rfX {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    MvPolynomial.aeval (opRCoord K n i) (opRNum K n i k) /
      MvPolynomial.aeval (opRCoord K n i) (opRDenom K n i k) = rfX K n k := by
  have hd := denom_one_add_ne_zero K (strand i) (strandSucc i)
  have hxb : sX' (K := K) i ≠ 0 := rfX_ne_zero K n (strandSucc i)
  dsimp only [opRNum, opRDenom]; split_ifs with hka hkb
  · subst hka; rw [aeval_opRCoord_denom_eq i]
    simp only [map_neg, map_mul, MvPolynomial.aeval_X, opRCoord_strand, opRCoord_strandSucc]
    field_simp [hd, hxb]
  · subst hkb; simp only [map_neg, map_one, div_one, aeval_opRCoord_denom_eq i, neg_neg]
  · simp [opRCoord, hka, hkb]
/-- The flat braid birational involution $R_i$ (`i : Fin (n - 1)`) on `RatFun K n`, sending
$t_i \mapsto -t_i t_{i+1} / (1 + t_{i+1} + t_i t_{i+1})$,
$t_{i+1} \mapsto -(1 + t_{i+1} + t_i t_{i+1})$, and fixing all other coordinates. -/
noncomputable def opR (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) : BirationalOp K n :=
  BirationalOp.ofInverseFractions
    (opRNum K n i) (opRDenom K n i) (opRNum K n i) (opRDenom K n i)
    (opRDenom_ne_zero i) (opRDenom_ne_zero i) (opRCoord K n i) (opRCoord K n i)
    (opRCoord_eq_div i) (opRCoord_eq_div i) (aeval_opRDenom_ne_zero i) (aeval_opRDenom_ne_zero i)
    (aeval_opR_div_eq_rfX i) (aeval_opR_div_eq_rfX i)
private lemma opR_toEquiv_strand {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) :
    (opR K n i).toEquiv (sX i) = -(sX i * sX' i) / (1 + sX' i + sX i * sX' i) := by
  rw [← BirationalOp.coord_def, opR, BirationalOp.ofInverseFractions_coord, opRCoord_strand]
private lemma opR_toEquiv_strandSucc {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) :
    (opR K n i).toEquiv (sX' i) = -(1 + sX' i + sX i * sX' i) := by
  rw [← BirationalOp.coord_def, opR, BirationalOp.ofInverseFractions_coord, opRCoord_strandSucc]
private lemma opR_toEquiv_other {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    (opR K n i).toEquiv (rfX K n k) = rfX K n k := by
  rw [← BirationalOp.coord_def, opR, BirationalOp.ofInverseFractions_coord]
  simp [opRCoord, hk1, hk2]
/-- Explicit coordinate formula for `opR K n i` on any coordinate `k : Fin n`. -/
theorem opR_coord (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    (opR K n i).coord k =
      if k.1 = i.1 then -(rfX K n ⟨i.1, by omega⟩ * rfX K n ⟨i.1 + 1, by omega⟩) /
        (1 + rfX K n ⟨i.1 + 1, by omega⟩ + rfX K n ⟨i.1, by omega⟩ * rfX K n ⟨i.1 + 1, by omega⟩)
      else if k.1 = i.1 + 1 then
        -(1 + rfX K n ⟨i.1 + 1, by omega⟩ + rfX K n ⟨i.1, by omega⟩ * rfX K n ⟨i.1 + 1, by omega⟩)
      else rfX K n k := by
  have hl : (⟨i.1, by omega⟩ : Fin n) = strand i := by ext; simp
  have hr : (⟨i.1 + 1, by omega⟩ : Fin n) = strandSucc i := by ext; simp
  rw [opR, BirationalOp.ofInverseFractions_coord, opRCoord, hl, hr]
  simp only [Fin.ext_iff, val_strand, val_strandSucc]
/-- Lower active coordinate formula for `opR K n i` at index `i.1`. -/
@[simp] theorem opR_coord_left (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    (opR K n i).coord ⟨i.1, by omega⟩ = -(rfX K n ⟨i.1, by omega⟩ * rfX K n ⟨i.1 + 1, by omega⟩) /
      (1 + rfX K n ⟨i.1 + 1, by omega⟩ +
        rfX K n ⟨i.1, by omega⟩ * rfX K n ⟨i.1 + 1, by omega⟩) := by rw [opR_coord]; simp
/-- Upper active coordinate formula for `opR K n i` at index `i.1 + 1`. -/
@[simp] theorem opR_coord_right (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    (opR K n i).coord ⟨i.1 + 1, by omega⟩ = -(1 + rfX K n ⟨i.1 + 1, by omega⟩ +
      rfX K n ⟨i.1, by omega⟩ * rfX K n ⟨i.1 + 1, by omega⟩) := by
  rw [opR_coord]; split_ifs with h1 h2 <;> simp at *
/-- Inactive coordinate formula for `opR K n i` away from `i.1` and `i.1 + 1`. -/
theorem opR_coord_other (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k.1 ≠ i.1) (hk2 : k.1 ≠ i.1 + 1) : (opR K n i).coord k = rfX K n k := by
  rw [opR_coord]; simp [hk1, hk2]
/-- Point specialization of `opR K n i` on `u : Fin n → L` when `1 + u_{i+1} + u_i u_{i+1} ≠ 0`. -/
theorem mapsPoint_opR (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (i : Fin (n - 1)) (u : Fin n → L)
    (hd : 1 + u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩ ≠ 0) :
    MapsPoint (opR K n i) u fun k : Fin n ↦
      if k.1 = i.1 then -(u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩) /
        (1 + u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩)
      else if k.1 = i.1 + 1 then
        -(1 + u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩)
      else u k := by
  rw [mapsPoint_def]; intro k
  have h1 : EvalAt u (1 : RatFun K n) (1 : L) := by simpa using evalAt_scalar (K := K) (L := L) u 1
  have ha : EvalAt u (rfX K n ⟨i.1, by omega⟩) (u ⟨i.1, by omega⟩) := evalAt_rfX u _
  have hb : EvalAt u (rfX K n ⟨i.1 + 1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) := evalAt_rfX u _
  have hden := (h1.add hb).add (ha.mul hb)
  rw [opR_coord]; split_ifs
  · exact (ha.mul hb).neg.div hden hd
  · exact hden.neg
  · exact evalAt_rfX u k
/-- The subgroup $\Omega_n \le \mathrm{BirationalOp}(K, n)$ generated by `opR K n i`. -/
noncomputable def OmegaGroup (K : Type*) [Field K] (n : ℕ) : Subgroup (BirationalOp K n) :=
  Subgroup.closure (Set.range (opR K n))
lemma omegaGroup_def (K : Type*) [Field K] (n : ℕ) :
    OmegaGroup K n = Subgroup.closure (Set.range (opR K n)) := by rfl
/-- Every generator `opR K n i` belongs to `OmegaGroup K n`. -/
theorem opR_mem_omegaGroup (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    opR K n i ∈ OmegaGroup K n := Subgroup.subset_closure ⟨i, rfl⟩
@[simp] theorem opR_inv (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    (opR K n i)⁻¹ = opR K n i := by
  ext k; rw [opR, BirationalOp.ofInverseFractions_inv_coord, BirationalOp.ofInverseFractions_coord]
/-- Every flat crossing operator `opR K n i` is an involution in `BirationalOp K n`. -/
@[simp] theorem opR_mul_self (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    opR K n i * opR K n i = 1 := by nth_rw 1 [← opR_inv K n i]; exact inv_mul_cancel (opR K n i)
private lemma opR_apply_mul_pair {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) :
    (opR K n i).toEquiv (sX i * sX' i) = sX i * sX' i := by
  have hd := denom_one_add_ne_zero K (strand i) (strandSucc i)
  rw [map_mul, opR_toEquiv_strand, opR_toEquiv_strandSucc]; field_simp [hd]
/-- Adjacent flat crossing operators satisfy the braid relation when `i.1 + 1 = j.1`. -/
theorem opR_braid (K : Type*) [Field K] (n : ℕ) {i j : Fin (n - 1)} (h : i.1 + 1 = j.1) :
    opR K n i * opR K n j * opR K n i = opR K n j * opR K n i * opR K n j := by
  have hbj : strand j = strandSucc i := strand_eq_strandSucc_of_succ h
  have hsxj : sX (K := K) j = sX' i := congrArg (rfX K n) hbj
  have hac : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ h
  have hbc : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have hd2 := denom_one_add_ne_zero K (strandSucc i) (strandSucc j)
  have hf1 : 1 + sX' (K := K) j - sX i * sX' i * sX' j ≠ 0 := by
    have hp := algebraMap_ne_zero_of_aeval_zero (K := K) (n := n)
      (P := 1 + pX (strandSucc j) - pX (strand i) * pX (strandSucc i) * pX (strandSucc j)) (by simp)
    simpa only [map_sub, map_add, map_mul, map_one, algebraMap_X] using hp
  have he1 : -1 + sX' (K := K) i * sX' j + sX i * sX' i * sX' j ≠ 0 := by
    have hp := algebraMap_ne_zero_of_aeval_zero (K := K) (n := n)
      (P := -1 + pX (strandSucc i) * pX (strandSucc j) +
        pX (strand i) * pX (strandSucc i) * pX (strandSucc j)) (by simp)
    simpa only [map_add, map_neg, map_mul, map_one, algebraMap_X] using hp
  have hRi_c : (opR K n i).toEquiv (sX' j) = sX' j := opR_toEquiv_other i hac.symm hbc.symm
  have hRj_a : (opR K n j).toEquiv (sX i) = sX i :=
    opR_toEquiv_other j (hbj ▸ strand_ne_strandSucc i) hac
  have hRj_b : (opR K n j).toEquiv (sX' i) = -(sX' i * sX' j) / (1 + sX' j + sX' i * sX' j) := by
    rw [← hsxj, opR_toEquiv_strand, hsxj]
  have hRj_c : (opR K n j).toEquiv (sX' j) = -(1 + sX' j + sX' i * sX' j) :=
    (opR_toEquiv_strandSucc j).trans (by rw [hsxj])
  have hinv_ij := opR_apply_mul_pair (K := K) i
  have hinv_ji : (opR K n j).toEquiv (sX' i * sX' j) = sX' i * sX' j := by
    simpa only [hsxj] using opR_apply_mul_pair (K := K) j
  have hmul_abc : (opR K n j).toEquiv (sX i * sX' i * sX' j) = sX i * sX' i * sX' j := by
    rw [mul_assoc, map_mul, hRj_a, hinv_ji, ← mul_assoc]
  have hmul_ij_c : (opR K n i).toEquiv (sX i * sX' i * sX' j) = sX i * sX' i * sX' j := by
    rw [map_mul, hinv_ij, hRi_c]
  have hden1 : 1 + -(sX' (K := K) i * sX' j) / (1 + sX' j + sX' i * sX' j) +
      sX i * (-(sX' i * sX' j) / (1 + sX' j + sX' i * sX' j)) =
      (1 + sX' j - sX i * sX' i * sX' j) / (1 + sX' j + sX' i * sX' j) := by field_simp [hd2]; ring
  have hden2 : 1 + sX' (K := K) j + -(1 + sX' i + sX i * sX' i) * sX' j =
      -(-1 + sX' i * sX' j + sX i * sX' i * sX' j) := by ring
  have hij_a : (opR K n i * opR K n j).coord (strand i) =
      sX i * sX' i * sX' j / (1 + sX' j - sX i * sX' i * sX' j) := by
    rw [BirationalOp.coord_mul, BirationalOp.coord_def, opR_toEquiv_strand]
    simp only [map_div₀, map_neg, map_add, map_mul, map_one, hRj_a, hRj_b]
    rw [hden1]; field_simp [hd2, hf1]
  have hij_b : (opR K n i * opR K n j).coord (strandSucc i) =
      -(1 + sX' j - sX i * sX' i * sX' j) / (1 + sX' j + sX' i * sX' j) := by
    rw [BirationalOp.coord_mul, BirationalOp.coord_def, opR_toEquiv_strandSucc]
    simp only [map_neg, map_add, map_mul, map_one, hRj_a, hRj_b]; rw [hden1, neg_div]
  have hij_c : (opR K n i * opR K n j).coord (strandSucc j) = -(1 + sX' j + sX' i * sX' j) := by
    rw [BirationalOp.coord_mul, BirationalOp.coord_def, hRi_c, hRj_c]
  have hji_a : (opR K n j * opR K n i).coord (strand i) =
      -(sX i * sX' i) / (1 + sX' i + sX i * sX' i) := by
    rw [BirationalOp.coord_mul, BirationalOp.coord_def, hRj_a, opR_toEquiv_strand]
  have hji_b : (opR K n j * opR K n i).coord (strandSucc i) =
      -(sX' j + sX' i * sX' j + sX i * sX' i * sX' j) /
        (-1 + sX' i * sX' j + sX i * sX' i * sX' j) := by
    rw [BirationalOp.coord_mul, BirationalOp.coord_def, hRj_b]
    simp only [map_div₀, map_neg, map_add, map_mul, map_one, opR_toEquiv_strandSucc, hRi_c]
    rw [hden2]; field_simp [he1]
  have hji_c : (opR K n j * opR K n i).coord (strandSucc j) =
      -1 + sX' i * sX' j + sX i * sX' i * sX' j := by
    rw [BirationalOp.coord_mul, BirationalOp.coord_def, hRj_c]
    simp only [map_neg, map_add, map_mul, map_one, opR_toEquiv_strandSucc, hRi_c]; ring
  ext k; rw [BirationalOp.coord_mul (opR K n i * opR K n j),
    BirationalOp.coord_mul (opR K n j * opR K n i)]
  by_cases hka : k = strand i
  · subst hka; rw [hij_a, hji_a]
    simp only [map_div₀, map_neg, map_sub, map_add, map_one, hmul_ij_c, hRi_c]
    rw [map_mul, hRj_a, hRj_b, hden1]; field_simp [hd2, hf1]
  by_cases hkb : k = strandSucc i
  · subst hkb; rw [hij_b, hji_b]
    simp only [map_div₀, map_neg, map_sub, map_add, map_one, hmul_ij_c, hRi_c, hinv_ji, hmul_abc]
    rw [map_mul, opR_toEquiv_strandSucc, hRi_c, hRj_c, hden2]; field_simp [he1]; ring
  by_cases hkc : k = strandSucc j
  · subst hkc; rw [hij_c, hji_c]; simp only [map_neg, map_add, map_one]
    rw [map_mul, opR_toEquiv_strandSucc, hRi_c, hinv_ji, hmul_abc]; ring
  · simp only [BirationalOp.coord_def, mul_toEquiv_apply,
      opR_toEquiv_other i hka hkb, opR_toEquiv_other j (hbj.symm ▸ hkb) hkc]
/-- Distant flat crossing operators commute whenever `i.1 + 1 < j.1`. -/
theorem opR_comm (K : Type*) [Field K] (n : ℕ) {i j : Fin (n - 1)} (h : i.1 + 1 < j.1) :
    opR K n i * opR K n j = opR K n j * opR K n i := by
  have hRj_ai : (opR K n j).toEquiv (sX i) = sX i :=
    opR_toEquiv_other j (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have hRj_bi : (opR K n j).toEquiv (sX' i) = sX' i :=
    opR_toEquiv_other j (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have hRi_aj : (opR K n i).toEquiv (sX j) = sX j :=
    opR_toEquiv_other i (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  have hRi_bj : (opR K n i).toEquiv (sX' j) = sX' j :=
    opR_toEquiv_other i (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  ext k; simp only [BirationalOp.coord_def, mul_toEquiv_apply]
  by_cases hka : k = strand i
  · subst hka; rw [opR_toEquiv_strand, hRj_ai, opR_toEquiv_strand]
    simp only [map_div₀, map_neg, map_add, map_mul, map_one, hRj_ai, hRj_bi]
  by_cases hkb : k = strandSucc i
  · subst hkb; rw [opR_toEquiv_strandSucc, hRj_bi, opR_toEquiv_strandSucc]
    simp only [map_neg, map_add, map_mul, map_one, hRj_ai, hRj_bi]
  by_cases hkc : k = strand j
  · subst hkc; rw [hRi_aj, opR_toEquiv_strand]
    simp only [map_div₀, map_neg, map_add, map_mul, map_one, hRi_aj, hRi_bj]
  by_cases hkd : k = strandSucc j
  · subst hkd; rw [hRi_bj, opR_toEquiv_strandSucc]
    simp only [map_neg, map_add, map_mul, map_one, hRi_aj, hRi_bj]
  · rw [opR_toEquiv_other i hka hkb, opR_toEquiv_other j hkc hkd, opR_toEquiv_other i hka hkb]
/-- The flat braid group representation `FB_n →* BirationalOp K n` sending `sigma i ↦ opR K n i`. -/
noncomputable def fbRepHom (K : Type*) [Field K] (n : ℕ) :
    Braid.FlatBraidGroup n →* BirationalOp K n :=
  Braid.FlatBraidGroup.lift (opR K n)
    (opR_mul_self K n) (fun h ↦ opR_comm K n h) (fun h ↦ opR_braid K n h)
@[simp, grind =] theorem fbRepHom_sigma (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    fbRepHom K n (Braid.FlatBraidGroup.sigma i) = opR K n i := by
  rw [fbRepHom, Braid.FlatBraidGroup.lift_sigma]
/-- Every image `fbRepHom K n w` belongs to `OmegaGroup K n`. -/
theorem fbRepHom_mem_omegaGroup (K : Type*) [Field K] (n : ℕ) (w : Braid.FlatBraidGroup n) :
    fbRepHom K n w ∈ OmegaGroup K n := by
  induction w using Braid.FlatBraidGroup.gen_induction_on with
  | one => rw [map_one]; exact (OmegaGroup K n).one_mem
  | sigma i => rw [fbRepHom_sigma]; exact opR_mem_omegaGroup K n i
  | mul a b ha hb => rw [map_mul]; exact (OmegaGroup K n).mul_mem ha hb
  | inv a ha => rw [map_inv]; exact (OmegaGroup K n).inv_mem ha
@[simp] theorem fbRepHom_range (K : Type*) [Field K] (n : ℕ) :
    (fbRepHom K n).range = OmegaGroup K n := by
  refine le_antisymm (by rintro _ ⟨w, rfl⟩; exact fbRepHom_mem_omegaGroup K n w) ?_
  rw [omegaGroup_def, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩; exact ⟨Braid.FlatBraidGroup.sigma i, fbRepHom_sigma K n i⟩
/-- Surjective group homomorphism $F_{FB} : FB_n \to \Omega_n$ sending $\sigma_i \mapsto R_i$. -/
noncomputable def fbOmegaHom (K : Type*) [Field K] (n : ℕ) :
    Braid.FlatBraidGroup n →* OmegaGroup K n :=
  (fbRepHom K n).codRestrict (OmegaGroup K n) (fbRepHom_mem_omegaGroup K n)
@[simp, grind =] theorem coe_fbOmegaHom (K : Type*) [Field K] (n : ℕ)
    (w : Braid.FlatBraidGroup n) :
    ((fbOmegaHom K n w : OmegaGroup K n) : BirationalOp K n) = fbRepHom K n w := by rfl
@[simp, grind =] theorem fbOmegaHom_sigma (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    fbOmegaHom K n (Braid.FlatBraidGroup.sigma i) =
      ⟨opR K n i, opR_mem_omegaGroup K n i⟩ := by ext; simp
/-- The homomorphism `fbOmegaHom K n : FB_n →* OmegaGroup K n` is surjective. -/
theorem fbOmegaHom_surjective (K : Type*) [Field K] (n : ℕ) :
    Function.Surjective (fbOmegaHom K n) := by
  rintro ⟨g, hg⟩; rw [← fbRepHom_range] at hg; rcases hg with ⟨w, rfl⟩; exact ⟨w, by ext; rfl⟩
/-- Every flat crossing operator `opR K n i` fixes `(-1, …, -1)` over any field `K`. -/
theorem mapsPoint_opR_negOne (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    MapsPoint (opR K n i) (fun _ : Fin n ↦ (-1 : K)) (fun _ : Fin n ↦ (-1 : K)) := by
  have hd : (1 : K) + (-1) + (-1) * (-1) ≠ 0 := by norm_num
  convert mapsPoint_opR K n i (fun _ : Fin n ↦ (-1 : K)) hd using 1; ext k; split_ifs <;> ring
/-- Every image `fbRepHom K n w` fixes the constant tuple `(-1, …, -1)` over any field `K`. -/
theorem mapsPoint_fbRepHom_negOne (K : Type*) [Field K] (n : ℕ) (w : Braid.FlatBraidGroup n) :
    MapsPoint (fbRepHom K n w) (fun _ : Fin n ↦ (-1 : K)) (fun _ : Fin n ↦ (-1 : K)) := by
  let u : Fin n → K := fun _ ↦ -1
  suffices h : MapsPoint (fbRepHom K n w) u u ∧ MapsPoint (fbRepHom K n w)⁻¹ u u from h.1
  induction w using Braid.FlatBraidGroup.gen_induction_on with
  | one => simp [MapsPoint.one]
  | sigma i => simp [mapsPoint_opR_negOne K n i, u]
  | mul a b ha hb => rw [map_mul, mul_inv_rev]; exact ⟨ha.1.mul_self hb.1, hb.2.mul_self ha.2⟩
  | inv a ha => rw [map_inv, inv_inv]; exact ⟨ha.2, ha.1⟩
/-- Regularity of `fbRepHom K n w` at `(-1, …, -1)`: no coordinate vanishes and all coordinates
are algebraically independent over `K`. -/
theorem fbRepHom_coord_ne_zero_and_regular (K : Type*) [Field K] (n : ℕ)
    (w : Braid.FlatBraidGroup n) :
    MapsPoint (fbRepHom K n w) (fun _ : Fin n ↦ (-1 : K)) (fun _ : Fin n ↦ (-1 : K)) ∧
      (∀ j : Fin n, (fbRepHom K n w).coord j ≠ 0) ∧
      AlgebraicIndependent K (fbRepHom K n w).coord := by
  have hneg := mapsPoint_fbRepHom_negOne K n w
  refine ⟨hneg, fun j ↦ ?_, coord_algebraicIndependent (fbRepHom K n w)⟩
  rw [mapsPoint_def] at hneg
  exact ne_zero_of_evalAt_ne_zero (hneg j) (neg_ne_zero.mpr one_ne_zero)
/-- The 3-strand flat braid word $w_4 = (\sigma_1 \sigma_2)^2 \in FB_3$. -/
def exampleFlatBraidW4 : Braid.FlatBraidGroup 3 :=
  (Braid.FlatBraidGroup.sigma 0 * Braid.FlatBraidGroup.sigma 1) ^ 2
lemma exampleFlatBraidW4_def :
    exampleFlatBraidW4 = (Braid.FlatBraidGroup.sigma 0 * Braid.FlatBraidGroup.sigma 1) ^ 2 := by
  rfl
private lemma mapsPoint_opR_fin3 {K : Type*} [Field K] (i : Fin 2) (u v : Fin 3 → K)
    (hd : 1 + u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩ ≠ 0)
    (hv : ∀ k : Fin 3, v k =
      if k.1 = i.1 then -(u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩) /
        (1 + u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩)
      else if k.1 = i.1 + 1 then
        -(1 + u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩ * u ⟨i.1 + 1, by omega⟩)
      else u k) : MapsPoint (opR K 3 i) u v := by
  convert mapsPoint_opR K 3 i u hd using 1; exact funext hv
/-- Over any characteristic-zero field `K`, `fbRepHom K 3 exampleFlatBraidW4` maps `(1, 2, 2)` to
`(-2/5, -10/7, 7)`. -/
theorem mapsPoint_fbRepHom_exampleFlatBraidW4 (K : Type*) [Field K] [CharZero K] :
    MapsPoint (fbRepHom K 3 exampleFlatBraidW4) (![1, 2, 2] : Fin 3 → K)
      (![-2 / 5, -10 / 7, 7] : Fin 3 → K) := by
  rw [exampleFlatBraidW4_def, sq, map_mul, map_mul, fbRepHom_sigma, fbRepHom_sigma]
  refine ((mapsPoint_opR_fin3 0 (![-4, -1 / 7, 7] : Fin 3 → K) _ (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num).mul
    (mapsPoint_opR_fin3 1 (![-4, 1 / 7, -7] : Fin 3 → K) _ (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num)).mul
    ((mapsPoint_opR_fin3 0 (![1, -4 / 7, -7] : Fin 3 → K) _ (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num).mul
    (mapsPoint_opR_fin3 1 (![1, 2, 2] : Fin 3 → K) _ (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num))
/-- Over any characteristic-zero field `K`, `fbRepHom K 3 exampleFlatBraidW4 ≠ 1`. -/
theorem fbRepHom_exampleFlatBraidW4_ne_one (K : Type*) [Field K] [CharZero K] :
    fbRepHom K 3 exampleFlatBraidW4 ≠ 1 :=
  (mapsPoint_fbRepHom_exampleFlatBraidW4 K).ne_of_coord_ne (MapsPoint.one _) (i := 2) (by norm_num)
/-- Over any characteristic-zero field `K`, `fbOmegaHom K 3 exampleFlatBraidW4 ≠ 1`. -/
theorem fbOmegaHom_exampleFlatBraidW4_ne_one (K : Type*) [Field K] [CharZero K] :
    fbOmegaHom K 3 exampleFlatBraidW4 ≠ 1 :=
  fun h ↦ fbRepHom_exampleFlatBraidW4_ne_one K (congrArg Subtype.val h)
/-- The flat braid $w_4 = (\sigma_1 \sigma_2)^2 \in FB_3$ is nontrivial. -/
theorem exampleFlatBraidW4_ne_one : exampleFlatBraidW4 ≠ 1 :=
  fun h ↦ fbOmegaHom_exampleFlatBraidW4_ne_one ℚ (by rw [h, map_one])

end FlatBraidRep

/-! ### Flat Virtual Braid Operators $V_i$ and Representation $F_{FVB} : FVB_n \to \Delta_n$ -/

section FlatVirtualBraidRep

private lemma aeval_swap_div {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    MvPolynomial.aeval (fun m ↦ rfX K n (transposition i m)) (pX (K := K) (transposition i k)) /
      MvPolynomial.aeval (fun m ↦ rfX K n (transposition i m))
        (1 : MvPolynomial (Fin n) K) = rfX K n k := by
  have hsq : transposition i (transposition i k) = k :=
    congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ k) (transposition_mul_self i)
  simp [pX, hsq]

/-- The virtual crossing birational operator $V_i$ (`i : Fin (n - 1)`) on `RatFun K n`, swapping
coordinates $t_i \leftrightarrow t_{i+1}$ and fixing all other coordinates. -/
noncomputable def opV (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) : BirationalOp K n :=
  BirationalOp.ofInverseFractions
    (fun k ↦ pX (transposition i k)) (fun _ ↦ 1) (fun k ↦ pX (transposition i k)) (fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
    (fun k ↦ rfX K n (transposition i k)) (fun k ↦ rfX K n (transposition i k))
    (fun _ ↦ by simp [pX, algebraMap_X]) (fun _ ↦ by simp [pX, algebraMap_X])
    (fun _ ↦ by simp) (fun _ ↦ by simp) (aeval_swap_div i) (aeval_swap_div i)
private lemma opV_toEquiv_rfX {K : Type*} [Field K] {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    (opV K n i).toEquiv (rfX K n k) = rfX K n (transposition i k) := by
  rw [← BirationalOp.coord_def, opV, BirationalOp.ofInverseFractions_coord]

@[simp, grind =] theorem opV_coord (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    (opV K n i).coord k = rfX K n (Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ k) := by
  have hl : (⟨i.1, by omega⟩ : Fin n) = strand i := by ext; simp
  have hr : (⟨i.1 + 1, by omega⟩ : Fin n) = strandSucc i := by ext; simp
  rw [BirationalOp.coord_def, opV_toEquiv_rfX, transposition_eq_swap, hl, hr]
/-- Lower active coordinate formula for `opV K n i` at index `i.1`. -/
theorem opV_coord_left (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    (opV K n i).coord ⟨i.1, by omega⟩ = rfX K n ⟨i.1 + 1, by omega⟩ := by
  rw [opV_coord, Equiv.swap_apply_left]
/-- Upper active coordinate formula for `opV K n i` at index `i.1 + 1`. -/
theorem opV_coord_right (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    (opV K n i).coord ⟨i.1 + 1, by omega⟩ = rfX K n ⟨i.1, by omega⟩ := by
  rw [opV_coord, Equiv.swap_apply_right]
/-- Inactive coordinate formula for `opV K n i` away from `i.1` and `i.1 + 1`. -/
theorem opV_coord_other (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k.1 ≠ i.1) (hk2 : k.1 ≠ i.1 + 1) : (opV K n i).coord k = rfX K n k := by
  rw [opV_coord, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk1 (congrArg Fin.val h))
    (fun h ↦ hk2 (congrArg Fin.val h))]
/-- Point specialization of `opV K n i` on any tuple `u : Fin n → L`. -/
theorem mapsPoint_opV (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (i : Fin (n - 1)) (u : Fin n → L) :
    MapsPoint (opV K n i) u
      (fun k : Fin n ↦ u (Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ k)) := by
  rw [mapsPoint_def]; intro k; rw [opV_coord]; exact evalAt_rfX u _

/-- The subgroup $\Delta_n \le \mathrm{BirationalOp}(K, n)$ generated by all `opR` and `opV`. -/
noncomputable def DeltaGroup (K : Type*) [Field K] (n : ℕ) : Subgroup (BirationalOp K n) :=
  Subgroup.closure (Set.range (opR K n) ∪ Set.range (opV K n))
lemma deltaGroup_def (K : Type*) [Field K] (n : ℕ) :
    DeltaGroup K n = Subgroup.closure (Set.range (opR K n) ∪ Set.range (opV K n)) := by rfl
/-- Every flat crossing operator `opR K n i` belongs to `DeltaGroup K n`. -/
theorem opR_mem_deltaGroup (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    opR K n i ∈ DeltaGroup K n := Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
/-- Every virtual crossing operator `opV K n i` belongs to `DeltaGroup K n`. -/
theorem opV_mem_deltaGroup (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    opV K n i ∈ DeltaGroup K n := Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
/-- `OmegaGroup K n` is a subgroup of `DeltaGroup K n`. -/
theorem omegaGroup_le_deltaGroup (K : Type*) [Field K] (n : ℕ) :
    OmegaGroup K n ≤ DeltaGroup K n := Subgroup.closure_mono Set.subset_union_left
@[simp] theorem opV_inv (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    (opV K n i)⁻¹ = opV K n i := by
  ext k; rw [opV, BirationalOp.ofInverseFractions_inv_coord, BirationalOp.ofInverseFractions_coord]
/-- Every virtual crossing operator `opV K n i` is an involution in `BirationalOp K n`. -/
@[simp] theorem opV_mul_self (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    opV K n i * opV K n i = 1 := by nth_rw 1 [← opV_inv K n i]; exact inv_mul_cancel (opV K n i)

/-- Adjacent virtual crossing operators satisfy the braid relation when `i.1 + 1 = j.1`. -/
theorem opV_braid (K : Type*) [Field K] (n : ℕ) {i j : Fin (n - 1)} (h : i.1 + 1 = j.1) :
    opV K n i * opV K n j * opV K n i = opV K n j * opV K n i * opV K n j := by
  ext k; simp only [BirationalOp.coord_def, mul_toEquiv_apply, opV_toEquiv_rfX]
  exact congrArg (rfX K n)
    (congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ k) (transposition_braid (Or.inl h)))
/-- Distant virtual crossing operators commute whenever `i.1 + 1 < j.1`. -/
theorem opV_comm (K : Type*) [Field K] (n : ℕ) {i j : Fin (n - 1)} (h : i.1 + 1 < j.1) :
    opV K n i * opV K n j = opV K n j * opV K n i := by
  ext k; simp only [BirationalOp.coord_def, mul_toEquiv_apply, opV_toEquiv_rfX]
  exact congrArg (rfX K n) (congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ k)
    (transposition_mul_transposition_comm (i := i) (j := j) (Or.inl (by omega)))).symm
/-- Distant flat and virtual crossing operators commute when `i.1 + 1 < j.1` or `j.1 + 1 < i.1`. -/
theorem opR_opV_comm (K : Type*) [Field K] (n : ℕ) {i j : Fin (n - 1)}
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    opR K n i * opV K n j = opV K n j * opR K n i := by
  have hsj_ai : transposition j (strand i) = strand i := by
    rw [transposition_eq_swap]; apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega
  have hsj_bi : transposition j (strandSucc i) = strandSucc i := by
    rw [transposition_eq_swap]; apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega
  ext k; simp only [BirationalOp.coord_def, mul_toEquiv_apply]
  by_cases hka : k = strand i
  · subst hka; rw [opR_toEquiv_strand, opV_toEquiv_rfX, hsj_ai, opR_toEquiv_strand]
    simp only [map_div₀, map_neg, map_add, map_mul, map_one, opV_toEquiv_rfX, hsj_ai, hsj_bi]
  by_cases hkb : k = strandSucc i
  · subst hkb; rw [opR_toEquiv_strandSucc, opV_toEquiv_rfX, hsj_bi, opR_toEquiv_strandSucc]
    simp only [map_neg, map_add, map_mul, map_one, opV_toEquiv_rfX, hsj_ai, hsj_bi]
  · have hsjk_a : transposition j k ≠ strand i := fun hk ↦
      hka ((transposition j).injective (hk.trans hsj_ai.symm))
    have hsjk_b : transposition j k ≠ strandSucc i := fun hk ↦
      hkb ((transposition j).injective (hk.trans hsj_bi.symm))
    rw [opR_toEquiv_other i hka hkb, opV_toEquiv_rfX, opR_toEquiv_other i hsjk_a hsjk_b]
/-- Adjacent flat and virtual operators satisfy the mixed detour relation when `i.1 + 1 = j.1`. -/
theorem opV_opR_mixed (K : Type*) [Field K] (n : ℕ) {i j : Fin (n - 1)} (h : i.1 + 1 = j.1) :
    opV K n i * opV K n j * opR K n i = opR K n j * opV K n i * opV K n j := by
  have hbj : strand j = strandSucc i := strand_eq_strandSucc_of_succ h
  have hsxj : sX (K := K) j = sX' i := congrArg (rfX K n) hbj
  have hac : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ h
  have hbc : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have hRj_b : (opR K n j).toEquiv (rfX K n (strandSucc i)) =
      -(sX' i * sX' j) / (1 + sX' j + sX' i * sX' j) := by
    rw [← hbj]; exact (opR_toEquiv_strand j).trans (by rw [hsxj])
  have hRj_c : (opR K n j).toEquiv (rfX K n (strandSucc j)) = -(1 + sX' j + sX' i * sX' j) :=
    (opR_toEquiv_strandSucc j).trans (by rw [hsxj])
  have hsi_c : transposition i (strandSucc j) = strandSucc j := by
    rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have hsj_a : transposition j (strand i) = strand i := by
    rw [transposition_eq_swap, hbj]; exact Equiv.swap_apply_of_ne_of_ne (strand_ne_strandSucc i) hac
  have hs_a : transposition j (transposition i (strand i)) = strandSucc j := by
    rw [transposition_apply_strand, ← hbj, transposition_apply_strand]
  have hs_b : transposition j (transposition i (strandSucc i)) = strand i := by
    rw [transposition_apply_strandSucc, hsj_a]
  have hs_c : transposition j (transposition i (strandSucc j)) = strandSucc i := by
    rw [hsi_c, transposition_apply_strandSucc, hbj]
  ext k; simp only [BirationalOp.coord_def, mul_toEquiv_apply, opV_toEquiv_rfX]
  by_cases hka : k = strand i
  · subst hka; rw [hs_a, opR_toEquiv_other i hac.symm hbc.symm,
      opR_toEquiv_other j (hbj ▸ strand_ne_strandSucc i) hac, opV_toEquiv_rfX,
      opV_toEquiv_rfX, hs_a]
  by_cases hkb : k = strandSucc i
  · subst hkb; rw [hs_b, opR_toEquiv_strand, hRj_b]; dsimp only [sX, sX']
    simp only [map_div₀, map_neg, map_add, map_mul, map_one, opV_toEquiv_rfX, hs_b, hs_c]
  by_cases hkc : k = strandSucc j
  · subst hkc; rw [hs_c, opR_toEquiv_strandSucc, hRj_c]; dsimp only [sX, sX']
    simp only [map_neg, map_add, map_mul, map_one, opV_toEquiv_rfX, hs_b, hs_c]
  · have hsi_k : transposition i k = k := by
      rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hka hkb
    have hsj_k : transposition j k = k := by
      rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne (hbj.symm ▸ hkb) hkc
    rw [hsi_k, hsj_k, opR_toEquiv_other i hka hkb, opR_toEquiv_other j (hbj.symm ▸ hkb) hkc,
      opV_toEquiv_rfX, hsi_k, opV_toEquiv_rfX, hsj_k]
/-- The flat virtual braid group representation `FVB_n →* BirationalOp K n` sending
`sigma i ↦ opR K n i` and `rho i ↦ opV K n i`. -/
noncomputable def fvbRepHom (K : Type*) [Field K] (n : ℕ) :
    Braid.FlatVirtualBraidGroup n →* BirationalOp K n :=
  Braid.FlatVirtualBraidGroup.lift (opR K n) (opV K n)
    (opR_mul_self K n) (fun h ↦ opR_comm K n h) (fun h ↦ opR_braid K n h)
    (opV_mul_self K n) (fun h ↦ opV_comm K n h) (fun h ↦ opV_braid K n h)
    (fun h ↦ opR_opV_comm K n h) (fun h ↦ opV_opR_mixed K n h)
@[simp, grind =] theorem fvbRepHom_sigma (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    fvbRepHom K n (Braid.FlatVirtualBraidGroup.sigma i) = opR K n i := by
  rw [fvbRepHom, Braid.FlatVirtualBraidGroup.lift_sigma]
@[simp, grind =] theorem fvbRepHom_rho (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    fvbRepHom K n (Braid.FlatVirtualBraidGroup.rho i) = opV K n i := by
  rw [fvbRepHom, Braid.FlatVirtualBraidGroup.lift_rho]
/-- Restricting `fvbRepHom K n` along `ofFlatBraid n` recovers `fbRepHom K n`. -/
@[simp] theorem fvbRepHom_comp_ofFlatBraid (K : Type*) [Field K] (n : ℕ) :
    (fvbRepHom K n).comp (Braid.FlatVirtualBraidGroup.ofFlatBraid n) = fbRepHom K n :=
  Braid.FlatBraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, Braid.FlatVirtualBraidGroup.ofFlatBraid_sigma, fvbRepHom_sigma,
      fbRepHom_sigma]
@[simp, grind =] theorem fvbRepHom_ofFlatBraid (K : Type*) [Field K] (n : ℕ)
    (w : Braid.FlatBraidGroup n) :
    fvbRepHom K n (Braid.FlatVirtualBraidGroup.ofFlatBraid n w) = fbRepHom K n w :=
  DFunLike.congr_fun (fvbRepHom_comp_ofFlatBraid K n) w
/-- Every image `fvbRepHom K n w` belongs to `DeltaGroup K n`. -/
theorem fvbRepHom_mem_deltaGroup (K : Type*) [Field K] (n : ℕ)
    (w : Braid.FlatVirtualBraidGroup n) : fvbRepHom K n w ∈ DeltaGroup K n := by
  induction w using Braid.FlatVirtualBraidGroup.gen_induction_on with
  | one => rw [map_one]; exact (DeltaGroup K n).one_mem
  | sigma i => rw [fvbRepHom_sigma]; exact opR_mem_deltaGroup K n i
  | rho i => rw [fvbRepHom_rho]; exact opV_mem_deltaGroup K n i
  | mul a b ha hb => rw [map_mul]; exact (DeltaGroup K n).mul_mem ha hb
  | inv a ha => rw [map_inv]; exact (DeltaGroup K n).inv_mem ha
@[simp] theorem fvbRepHom_range (K : Type*) [Field K] (n : ℕ) :
    (fvbRepHom K n).range = DeltaGroup K n := by
  refine le_antisymm (by rintro _ ⟨w, rfl⟩; exact fvbRepHom_mem_deltaGroup K n w) ?_
  rw [deltaGroup_def, Subgroup.closure_le]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨Braid.FlatVirtualBraidGroup.sigma i, fvbRepHom_sigma K n i⟩
  · exact ⟨Braid.FlatVirtualBraidGroup.rho i, fvbRepHom_rho K n i⟩
/-- Surjective group homomorphism $F_{FVB} : FVB_n \to \Delta_n$ sending $\sigma_i \mapsto R_i$
and $\rho_i \mapsto V_i$. -/
noncomputable def fvbDeltaHom (K : Type*) [Field K] (n : ℕ) :
    Braid.FlatVirtualBraidGroup n →* DeltaGroup K n :=
  (fvbRepHom K n).codRestrict (DeltaGroup K n) (fvbRepHom_mem_deltaGroup K n)
@[simp, grind =] theorem coe_fvbDeltaHom (K : Type*) [Field K] (n : ℕ)
    (w : Braid.FlatVirtualBraidGroup n) :
    ((fvbDeltaHom K n w : DeltaGroup K n) : BirationalOp K n) = fvbRepHom K n w := by rfl
@[simp, grind =] theorem fvbDeltaHom_sigma (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    fvbDeltaHom K n (Braid.FlatVirtualBraidGroup.sigma i) =
      ⟨opR K n i, opR_mem_deltaGroup K n i⟩ := by ext; simp
@[simp, grind =] theorem fvbDeltaHom_rho (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    fvbDeltaHom K n (Braid.FlatVirtualBraidGroup.rho i) =
      ⟨opV K n i, opV_mem_deltaGroup K n i⟩ := by ext; simp
/-- The homomorphism `fvbDeltaHom K n : FVB_n →* DeltaGroup K n` is surjective. -/
theorem fvbDeltaHom_surjective (K : Type*) [Field K] (n : ℕ) :
    Function.Surjective (fvbDeltaHom K n) := by
  rintro ⟨g, hg⟩; rw [← fvbRepHom_range] at hg; rcases hg with ⟨w, rfl⟩; exact ⟨w, by ext; rfl⟩
/-- Every virtual crossing operator `opV K n i` fixes `(-1, …, -1)` over any field `K`. -/
theorem mapsPoint_opV_negOne (K : Type*) [Field K] (n : ℕ) (i : Fin (n - 1)) :
    MapsPoint (opV K n i) (fun _ : Fin n ↦ (-1 : K)) (fun _ : Fin n ↦ (-1 : K)) :=
  mapsPoint_opV K n i (fun _ : Fin n ↦ (-1 : K))
/-- Every image `fvbRepHom K n w` fixes the constant tuple `(-1, …, -1)` over any field `K`. -/
theorem mapsPoint_fvbRepHom_negOne (K : Type*) [Field K] (n : ℕ)
    (w : Braid.FlatVirtualBraidGroup n) :
    MapsPoint (fvbRepHom K n w) (fun _ : Fin n ↦ (-1 : K)) (fun _ : Fin n ↦ (-1 : K)) := by
  let u : Fin n → K := fun _ ↦ -1
  suffices h : MapsPoint (fvbRepHom K n w) u u ∧ MapsPoint (fvbRepHom K n w)⁻¹ u u from h.1
  induction w using Braid.FlatVirtualBraidGroup.gen_induction_on with
  | one => simp [MapsPoint.one]
  | sigma i => simp [mapsPoint_opR_negOne K n i, u]
  | rho i => simp [mapsPoint_opV_negOne K n i, u]
  | mul a b ha hb => rw [map_mul, mul_inv_rev]; exact ⟨ha.1.mul_self hb.1, hb.2.mul_self ha.2⟩
  | inv a ha => rw [map_inv, inv_inv]; exact ⟨ha.2, ha.1⟩
/-- Regularity of `fvbRepHom K n w` at `(-1, …, -1)`: no coordinate vanishes and all coordinates
are algebraically independent over `K`. -/
theorem fvbRepHom_coord_ne_zero_and_regular (K : Type*) [Field K] (n : ℕ)
    (w : Braid.FlatVirtualBraidGroup n) :
    MapsPoint (fvbRepHom K n w) (fun _ : Fin n ↦ (-1 : K)) (fun _ : Fin n ↦ (-1 : K)) ∧
      (∀ j : Fin n, (fvbRepHom K n w).coord j ≠ 0) ∧
      AlgebraicIndependent K (fvbRepHom K n w).coord := by
  have hneg := mapsPoint_fvbRepHom_negOne K n w
  refine ⟨hneg, fun j ↦ ?_, coord_algebraicIndependent (fvbRepHom K n w)⟩
  rw [mapsPoint_def] at hneg
  exact ne_zero_of_evalAt_ne_zero (hneg j) (neg_ne_zero.mpr one_ne_zero)
/-- The 3-strand flat virtual braid word $w_5 = \sigma_2 \rho_1 \sigma_1 \rho_2 \in FVB_3$. -/
def exampleFlatVirtualBraidW5 : Braid.FlatVirtualBraidGroup 3 :=
  Braid.FlatVirtualBraidGroup.sigma 1 * Braid.FlatVirtualBraidGroup.rho 0 *
    Braid.FlatVirtualBraidGroup.sigma 0 * Braid.FlatVirtualBraidGroup.rho 1
lemma exampleFlatVirtualBraidW5_def :
    exampleFlatVirtualBraidW5 =
      Braid.FlatVirtualBraidGroup.sigma 1 * Braid.FlatVirtualBraidGroup.rho 0 *
        Braid.FlatVirtualBraidGroup.sigma 0 * Braid.FlatVirtualBraidGroup.rho 1 := by rfl
private lemma mapsPoint_opV_fin3 {K : Type*} [Field K] (i : Fin 2) (u v : Fin 3 → K)
    (hv : ∀ k : Fin 3, v k = u (Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ k)) :
    MapsPoint (opV K 3 i) u v := by
  convert mapsPoint_opV K 3 i u using 1; exact funext hv
/-- Over any characteristic-zero field `K`, `fvbRepHom K 3 exampleFlatVirtualBraidW5` maps
`(1, 2, 2)` to `(-5, 4/11, -11/5)`. -/
theorem mapsPoint_fvbRepHom_exampleFlatVirtualBraidW5 (K : Type*) [Field K] [CharZero K] :
    MapsPoint (fvbRepHom K 3 exampleFlatVirtualBraidW5) (![1, 2, 2] : Fin 3 → K)
      (![-5, 4 / 11, -11 / 5] : Fin 3 → K) := by
  rw [exampleFlatVirtualBraidW5_def]; simp only [map_mul, fvbRepHom_sigma, fvbRepHom_rho]
  refine (((mapsPoint_opR_fin3 1 (![-5, -2 / 5, 2] : Fin 3 → K) _ (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num).mul
    (mapsPoint_opV_fin3 0 (![-2 / 5, -5, 2] : Fin 3 → K) _
      fun k ↦ by fin_cases k <;> rfl)).mul
    (mapsPoint_opR_fin3 0 (![1, 2, 2] : Fin 3 → K) _ (by norm_num)
      fun k ↦ by fin_cases k <;> norm_num)).mul
    (mapsPoint_opV_fin3 1 (![1, 2, 2] : Fin 3 → K) _ fun k ↦ by fin_cases k <;> rfl)
/-- Over any characteristic-zero field `K`, `fvbRepHom K 3 exampleFlatVirtualBraidW5 ≠ 1`. -/
theorem fvbRepHom_exampleFlatVirtualBraidW5_ne_one (K : Type*) [Field K] [CharZero K] :
    fvbRepHom K 3 exampleFlatVirtualBraidW5 ≠ 1 :=
  (mapsPoint_fvbRepHom_exampleFlatVirtualBraidW5 K).ne_of_coord_ne (MapsPoint.one _)
    (i := 0) (by norm_num)
/-- Over any characteristic-zero field `K`, `fvbDeltaHom K 3 exampleFlatVirtualBraidW5 ≠ 1`. -/
theorem fvbDeltaHom_exampleFlatVirtualBraidW5_ne_one (K : Type*) [Field K] [CharZero K] :
    fvbDeltaHom K 3 exampleFlatVirtualBraidW5 ≠ 1 :=
  fun h ↦ fvbRepHom_exampleFlatVirtualBraidW5_ne_one K (congrArg Subtype.val h)
/-- The flat virtual braid $w_5 = \sigma_2 \rho_1 \sigma_1 \rho_2 \in FVB_3$ is nontrivial. -/
theorem exampleFlatVirtualBraidW5_ne_one : exampleFlatVirtualBraidW5 ≠ 1 :=
  fun h ↦ fvbDeltaHom_exampleFlatVirtualBraidW5_ne_one ℚ (by rw [h, map_one])

end FlatVirtualBraidRep

end Papers.arxiv_2408_12684
