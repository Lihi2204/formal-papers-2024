module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyan Wan, "A matrix solution to any
   polygon equation", arXiv:2407.07131, https://arxiv.org/abs/2407.07131, DOI:
   https://doi.org/10.4310/ATMP.251120034604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2407_07131.Combinatorics

import Mathlib.LinearAlgebra.Lagrange

/-!
# Matrices Associated to Pachner Moves

Vandermonde determinants, elementary Pachner move matrices, Lagrange interpolation identities,
odd-$n$ matrix invertibility, and triangulation-extended move matrices for the $n$-gon equation:
- Vandermonde determinants `vandermondeDet` on indexed vertex tuples, product expansion,
  nonvanishing on injective node tuples, and signed column-insertion / update ratios;
- Elementary Pachner move matrices `pachnerMatrix` unifying odd and even $n$, paper-indexed
  $(n - 1)$-gon specializations, and the Lagrange product representation;
- Polynomial and monomial reproduction by `pachnerMatrix`, row-sum-one identities, and odd-$n$
  square invertibility via the reverse Pachner move `PachnerMove.symmOdd`;
- Triangulation-level `extendedPachnerMatrix` and sequential left-acting `extendedMoveSeqMatrix`,
  together with their module and matrix intertwining theorems.

## Main declarations

- `Papers.arxiv_2407_07131.vandermondeDet`, `Papers.arxiv_2407_07131.vandermondeDet_eq_prod`,
  `Papers.arxiv_2407_07131.vandermondeDet_ne_zero`, `Papers.arxiv_2407_07131.prependOmit`,
  `Papers.arxiv_2407_07131.sign_mul_vandermondeDet_cons_succAbove`,
  `Papers.arxiv_2407_07131.vandermondeDet_update_div`
- `Papers.arxiv_2407_07131.pachnerMatrix`, `Papers.arxiv_2407_07131.pachnerMatrix_apply_odd`,
  `Papers.arxiv_2407_07131.pachnerMatrix_apply_even`,
  `Papers.arxiv_2407_07131.pachnerMatrix_eq_lagrangeProd`
- `Papers.arxiv_2407_07131.sum_pachnerMatrix_mul_pow`,
  `Papers.arxiv_2407_07131.sum_pachnerMatrix_mul_eval`,
  `Papers.arxiv_2407_07131.row_sum_pachnerMatrix`, `Papers.arxiv_2407_07131.PachnerMove.symmOdd`,
  `Papers.arxiv_2407_07131.oddPachnerMatrixSquare`,
  `Papers.arxiv_2407_07131.oddPachnerMatrixSquare_mul_symmOdd`,
  `Papers.arxiv_2407_07131.symmOdd_mul_oddPachnerMatrixSquare`,
  `Papers.arxiv_2407_07131.isUnit_det_oddPachnerMatrixSquare`
- `Papers.arxiv_2407_07131.PachnerMove.inSimplexEquiv`,
  `Papers.arxiv_2407_07131.PachnerMove.outSimplexEquiv`,
  `Papers.arxiv_2407_07131.extendedPachnerMatrix`,
  `Papers.arxiv_2407_07131.sum_extendedPachnerMatrix_smul_eq`,
  `Papers.arxiv_2407_07131.extendedPachnerMatrix_inFinset_submatrix`,
  `Papers.arxiv_2407_07131.extendedMoveSeqMatrix`,
  `Papers.arxiv_2407_07131.sum_extendedMoveSeqMatrix_smul_eq`

## Source correspondence

- `\label{sec:matrices}`, `\label{eq:Vandermonde}`, `\label{eq:P-odd}`, `\label{eq:P-even}`
  (`polygon.tex`, lines 442–495).
- `\label{matrix}` Lagrange product rewrites and extended matrix action
  (`polygon.tex`, lines 572–575, 760–810, 828–831).
- `\label{eq:P-2-2}`, `\label{eq:P}`, and odd-$n$ invertibility / left-acting product order
  (`polygon.tex`, lines 908–916, 965, 1000–1007, 1078, 1125–1135).
-/

@[expose] public section

namespace Papers.arxiv_2407_07131

/-! ### 1. Vandermonde determinants and column-replacement ratios -/

/-- Vandermonde determinant on a $k$-tuple of vertex indices `idx : Fin k → Fin n`, defined as the
determinant of the $k \times k$ matrix with $(r, c)$-entry `ζ (idx c) ^ r`. -/
def vandermondeDet {n k : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F) (idx : Fin k → Fin n) : F :=
  (Matrix.of fun r c : Fin k ↦ ζ (idx c) ^ (r : ℕ)).det

theorem vandermondeDet_def {n k : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F)
    (idx : Fin k → Fin n) :
    vandermondeDet ζ idx = (Matrix.of fun r c : Fin k ↦ ζ (idx c) ^ (r : ℕ)).det := rfl

private lemma vandermondeMatrix_eq_transpose {n k : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F)
    (idx : Fin k → Fin n) :
    (Matrix.of fun r c : Fin k ↦ ζ (idx c) ^ (r : ℕ)) =
      (Matrix.vandermonde (ζ ∘ idx)).transpose := by
  ext r c; rfl

/-- Product expansion of `vandermondeDet` over strictly ordered index pairs `i < j`. -/
theorem vandermondeDet_eq_prod {n k : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F)
    (idx : Fin k → Fin n) :
    vandermondeDet ζ idx = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (ζ (idx j) - ζ (idx i)) := by
  rw [vandermondeDet_def, vandermondeMatrix_eq_transpose, Matrix.det_transpose,
    Matrix.det_vandermonde]
  rfl

/-- Over an integral domain, `vandermondeDet ζ idx` is nonzero if and only if `ζ ∘ idx` is
injective. -/
@[simp, grind =] theorem vandermondeDet_ne_zero_iff {n k : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    {ζ : Fin n → F} {idx : Fin k → Fin n} :
    vandermondeDet ζ idx ≠ 0 ↔ Function.Injective (ζ ∘ idx) := by
  rw [vandermondeDet_def, vandermondeMatrix_eq_transpose, Matrix.det_transpose,
    Matrix.det_vandermonde_ne_zero_iff]

/-- Over an integral domain, `vandermondeDet ζ idx ≠ 0` when `ζ ∘ idx` is injective. -/
theorem vandermondeDet_ne_zero {n k : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    {ζ : Fin n → F} {idx : Fin k → Fin n} (h : Function.Injective (ζ ∘ idx)) :
    vandermondeDet ζ idx ≠ 0 :=
  vandermondeDet_ne_zero_iff.mpr h

/-- Over an integral domain, `vandermondeDet ζ idx ≠ 0` when both `ζ` and `idx` are injective. -/
theorem vandermondeDet_ne_zero_of_injective {n k : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    {ζ : Fin n → F} {idx : Fin k → Fin n} (hζ : Function.Injective ζ)
    (hidx : Function.Injective idx) : vandermondeDet ζ idx ≠ 0 :=
  vandermondeDet_ne_zero (hζ.comp hidx)

/-- Tuple `(x, b 0, …, b̂ r, …, b (d - 1)) : Fin d → α` obtained by omitting index `r` from `b` and
prepending `x` at index `0`. -/
def prependOmit {d : ℕ} {α : Type*} (x : α) (b : Fin d → α) (r : Fin d) : Fin d → α :=
  have hr : d - 1 + 1 = d := Nat.sub_add_cancel r.pos
  Fin.cons x (b ∘ Fin.cast hr ∘ (r.cast hr.symm).succAbove) ∘ Fin.cast hr.symm

theorem prependOmit_def {d : ℕ} {α : Type*} (x : α) (b : Fin d → α) (r : Fin d) :
    prependOmit x b r =
      Fin.cons x (b ∘ Fin.cast (Nat.sub_add_cancel r.pos) ∘
        (r.cast (Nat.sub_add_cancel r.pos).symm).succAbove) ∘
          Fin.cast (Nat.sub_add_cancel r.pos).symm := rfl

@[simp, grind =] theorem prependOmit_succ {d : ℕ} {α : Type*} (x : α) (b : Fin (d + 1) → α)
    (r : Fin (d + 1)) : prependOmit x b r = Fin.cons x (b ∘ r.succAbove) := rfl

/-- `prependOmit x b r` agrees with permuting `Function.update b r x` by `r.cycleRange.symm`. -/
theorem prependOmit_eq_update_comp_cycleRange_symm {d : ℕ} {α : Type*} (x : α) (b : Fin d → α)
    (r : Fin d) : prependOmit x b r = Function.update b r x ∘ r.cycleRange.symm := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  ext t
  cases t using Fin.cases with
  | zero => simp
  | succ s => simp [Fin.succAbove_ne]

theorem prependOmit_zero {d : ℕ} {α : Type*} (x : α) (b : Fin d → α) (r : Fin d) :
    prependOmit x b r ⟨0, r.pos⟩ = x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  rfl

/-- Prepending `x` at index `0` after omitting `r` from `b : Fin (d + 1) → Fin n` differs from
replacing slot `r` by `x` in `vandermondeDet` by the sign `(-1) ^ (r : ℕ)`. -/
theorem sign_mul_vandermondeDet_cons_succAbove {n d : ℕ} {F : Type*} [CommRing F]
    (ζ : Fin n → F) (x : Fin n) (b : Fin (d + 1) → Fin n) (r : Fin (d + 1)) :
    (-1 : F) ^ (r : ℕ) * vandermondeDet ζ (Fin.cons x (b ∘ r.succAbove)) =
      vandermondeDet ζ (Function.update b r x) := by
  have hcons : Fin.cons x (b ∘ r.succAbove) = Function.update b r x ∘ r.cycleRange.symm :=
    prependOmit_eq_update_comp_cycleRange_symm x b r
  rw [hcons, vandermondeDet_def, vandermondeDet_def, vandermondeMatrix_eq_transpose,
    vandermondeMatrix_eq_transpose, Matrix.det_transpose, Matrix.det_transpose]
  have hsub : Matrix.vandermonde (ζ ∘ (Function.update b r x ∘ r.cycleRange.symm)) =
      (Matrix.vandermonde (ζ ∘ Function.update b r x)).submatrix r.cycleRange.symm id := rfl
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- General-dimension signed column-replacement identity for `prependOmit` in `vandermondeDet`. -/
theorem sign_mul_vandermondeDet_prependOmit {n d : ℕ} {F : Type*} [CommRing F]
    (ζ : Fin n → F) (x : Fin n) (b : Fin d → Fin n) (r : Fin d) :
    (-1 : F) ^ (r : ℕ) * vandermondeDet ζ (prependOmit x b r) =
      vandermondeDet ζ (Function.update b r x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  exact sign_mul_vandermondeDet_cons_succAbove ζ x b r

private lemma vandermondeDet_cons {n d : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F) (x : Fin n)
    (w : Fin d → Fin n) :
    vandermondeDet ζ (Fin.cons x w) =
      (∏ s : Fin d, (ζ (w s) - ζ x)) * vandermondeDet ζ w := by
  rw [vandermondeDet_eq_prod, vandermondeDet_eq_prod, Fin.prod_univ_succ]
  congr 1
  · simp [Fin.Ioi_zero_eq_map]
  · simp [Fin.prod_Ioi_succ]

/-- Ratio of Vandermonde determinants when slot `r` of an injective node tuple `ζ ∘ b` is replaced
by `x`, expressed as a Lagrange product over `Finset.univ.erase r`. -/
theorem vandermondeDet_update_div {n d : ℕ} {F : Type*} [Field F] {ζ : Fin n → F}
    {b : Fin d → Fin n} (hb : Function.Injective (ζ ∘ b)) (x : Fin n) (r : Fin d) :
    vandermondeDet ζ (Function.update b r x) / vandermondeDet ζ b =
      ∏ s ∈ Finset.univ.erase r, (ζ x - ζ (b s)) / (ζ (b r) - ζ (b s)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  have hnum := (sign_mul_vandermondeDet_cons_succAbove ζ x b r).symm
  have hden := (sign_mul_vandermondeDet_cons_succAbove ζ (b r) b r).symm
  rw [Function.update_eq_self] at hden
  rw [hnum, hden, vandermondeDet_cons, vandermondeDet_cons]
  have hsign : (-1 : F) ^ (r : ℕ) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hminor : vandermondeDet ζ (b ∘ r.succAbove) ≠ 0 :=
    vandermondeDet_ne_zero (hb.comp (Fin.succAbove_right_injective))
  rw [mul_div_mul_left _ _ hsign, mul_div_mul_right _ _ hminor, ← Finset.prod_div_distrib]
  have herase : (Finset.univ : Finset (Fin (k + 1))).erase r = Finset.univ.map r.succAboveEmb := by
    ext y; simp [Fin.exists_succAbove_eq_iff]
  rw [herase, Finset.prod_map]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp only [Fin.succAboveEmb_apply, Function.comp_apply]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-! ### 2. Matrices associated to Pachner moves and Lagrange form -/

/-- The `(n / 2) × ((n - 1) / 2)` matrix associated to an elementary Pachner move `m` and vertex
parameters `ζ : Fin n → F`, defined directly via signed ratios of Vandermonde determinants. -/
noncomputable def pachnerMatrix {n : ℕ} {F : Type*} [Field F] (m : PachnerMove n)
    (ζ : Fin n → F) : Matrix (Fin (n / 2)) (Fin ((n - 1) / 2)) F :=
  Matrix.of fun i j ↦
    (-1 : F) ^ ((j : ℕ) + 1 + (n - 1) / 2) *
      vandermondeDet ζ (prependOmit (m.cEnum i.rev) m.bEnum j.rev) /
      vandermondeDet ζ m.bEnum

theorem pachnerMatrix_def {n : ℕ} {F : Type*} [Field F] (m : PachnerMove n) (ζ : Fin n → F) :
    pachnerMatrix m ζ = Matrix.of fun (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) ↦
      (-1 : F) ^ ((j : ℕ) + 1 + (n - 1) / 2) *
        vandermondeDet ζ (prependOmit (m.cEnum i.rev) m.bEnum j.rev) /
        vandermondeDet ζ m.bEnum := rfl

@[simp, grind =] theorem pachnerMatrix_apply {n : ℕ} {F : Type*} [Field F] (m : PachnerMove n)
    (ζ : Fin n → F) (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    pachnerMatrix m ζ i j =
      (-1 : F) ^ ((j : ℕ) + 1 + (n - 1) / 2) *
        vandermondeDet ζ (prependOmit (m.cEnum i.rev) m.bEnum j.rev) /
        vandermondeDet ζ m.bEnum := rfl

private lemma neg_one_pow_pachner_sign {d : ℕ} {R : Type*} [Ring R] (j : Fin d) :
    (-1 : R) ^ ((j : ℕ) + 1 + d) = (-1 : R) ^ (j.rev : ℕ) := by
  have hj : (j : ℕ) + 1 + d = (j.rev : ℕ) + 2 * ((j : ℕ) + 1) := by
    rw [Fin.val_rev]; have := j.isLt; omega
  rw [hj, pow_add, pow_mul]
  simp

/-- Column-update ratio form of `pachnerMatrix`: replacing slot `j.rev` of `m.bEnum` in place by
`m.cEnum i.rev` absorbs the alternating sign factor `(-1) ^ (j + 1 + (n - 1) / 2)`. -/
theorem pachnerMatrix_apply_eq_vandermondeDet_update {n : ℕ} {F : Type*} [Field F]
    (m : PachnerMove n) (ζ : Fin n → F) (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    pachnerMatrix m ζ i j =
      vandermondeDet ζ (Function.update m.bEnum j.rev (m.cEnum i.rev)) /
        vandermondeDet ζ m.bEnum := by
  rw [pachnerMatrix_apply, neg_one_pow_pachner_sign j, sign_mul_vandermondeDet_prependOmit]

/-- Unified Lagrange product formula for `pachnerMatrix` when `ζ` is injective. -/
theorem pachnerMatrix_eq_lagrangeProd {n : ℕ} {F : Type*} [Field F] (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    pachnerMatrix m ζ i j =
      ∏ j' ∈ Finset.univ.erase j,
        (ζ (m.cEnum i.rev) - ζ (m.bEnum j'.rev)) /
          (ζ (m.bEnum j.rev) - ζ (m.bEnum j'.rev)) := by
  rw [pachnerMatrix_apply_eq_vandermondeDet_update,
    vandermondeDet_update_div (hζ.comp m.bEnum.injective)]
  have herase : (Finset.univ : Finset (Fin ((n - 1) / 2))).erase j.rev =
      (Finset.univ.erase j).map Fin.revPerm.toEmbedding := by
    ext s; simp
  rw [herase, Finset.prod_map]
  rfl

/-- Strictly increasing enumeration `Fin (n - 1) ↪o Fin n` of the $(n - 1)$-gon vertices
`Finset.univ.erase m.q` involved in `m : PachnerMove n`. -/
noncomputable def PachnerMove.polygonVerts {n : ℕ} (m : PachnerMove n) : Fin (n - 1) ↪o Fin n :=
  (Finset.univ.erase m.q).orderEmbOfFin (by simp)

theorem PachnerMove.polygonVerts_def {n : ℕ} (m : PachnerMove n) :
    m.polygonVerts = (Finset.univ.erase m.q).orderEmbOfFin (by simp) := rfl

@[grind =] theorem PachnerMove.mem_range_polygonVerts_iff {n : ℕ} (m : PachnerMove n)
    {x : Fin n} : x ∈ Set.range m.polygonVerts ↔ x ≠ m.q := by
  rw [PachnerMove.polygonVerts_def, Finset.range_orderEmbOfFin]; simp

private lemma orderEmb_eq_of_mem_iff {n k : ℕ} {s : Set.powersetCard (Fin n) k}
    (e : Fin k ↪o Fin n) (h : ∀ x, x ∈ s ↔ x ∈ Set.range e) :
    Set.powersetCard.ofFinEmbEquiv.symm s = e := by
  have hs : s = Set.powersetCard.ofFinEmbEquiv e :=
    SetLike.ext fun x ↦ (h x).trans (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range e x).symm
  rw [hs, Equiv.symm_apply_apply]

/-- Odd-$n$ paper-indexed specialization of `m.bEnum` and `m.cEnum` for an $(n - 1)$-gon vertex
enumeration `a : Fin (n - 1) ↪o Fin n` partitioned into odd-indexed `beforeVerts` (`1`-based
`a_2, a_4, …, a_{n - 1}`) and even-indexed `afterVerts` (`1`-based `a_1, a_3, …, a_{n - 2}`). -/
theorem pachnerMatrix_apply_odd {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) (a : Fin (n - 1) ↪o Fin n)
    (hb : ∀ x, x ∈ m.beforeVerts ↔
      ∃ t : Fin ((n - 1) / 2), x = a ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩)
    (ha : ∀ x, x ∈ m.afterVerts ↔
      ∃ t : Fin (n / 2), x = a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩)
    (ζ : Fin n → F) (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    let bSeq : Fin ((n - 1) / 2) → Fin n :=
      fun t ↦ a ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩
    m.cEnum i.rev = a ⟨n - 3 - 2 * (i : ℕ), by have := i.isLt; omega⟩ ∧
      m.bEnum j.rev = a ⟨n - 2 - 2 * (j : ℕ), by have := j.isLt; omega⟩ ∧
      pachnerMatrix m ζ i j =
        (-1 : F) ^ ((j : ℕ) + 1 + (n - 1) / 2) *
          vandermondeDet ζ
            (prependOmit (a ⟨n - 3 - 2 * (i : ℕ), by have := i.isLt; omega⟩) bSeq j.rev) /
          vandermondeDet ζ bSeq := by
  let eb : Fin ((n - 1) / 2) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun t : Fin ((n - 1) / 2) ↦ a ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩)
    (fun t₁ t₂ ht ↦ a.strictMono (by rw [Fin.lt_def] at ht ⊢; dsimp; omega))
  let ec : Fin (n / 2) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun t : Fin (n / 2) ↦ a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩)
    (fun t₁ t₂ ht ↦ a.strictMono (by rw [Fin.lt_def] at ht ⊢; dsimp; omega))
  have hbe : m.bEnum = eb := by
    rw [PachnerMove.bEnum_def]
    exact orderEmb_eq_of_mem_iff eb fun x ↦ (hb x).trans
      ⟨fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩, fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩⟩
  have hce : m.cEnum = ec := by
    rw [PachnerMove.cEnum_def]
    exact orderEmb_eq_of_mem_iff ec fun x ↦ (ha x).trans
      ⟨fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩, fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩⟩
  have hc_rev : m.cEnum i.rev = a ⟨n - 3 - 2 * (i : ℕ), by have := i.isLt; omega⟩ := by
    rw [hce]
    exact congr_arg a (Fin.ext (by dsimp; have := i.isLt; omega))
  have hb_rev : m.bEnum j.rev = a ⟨n - 2 - 2 * (j : ℕ), by have := j.isLt; omega⟩ := by
    rw [hbe]
    exact congr_arg a (Fin.ext (by dsimp; have := j.isLt; omega))
  have hb_fun : (m.bEnum : Fin ((n - 1) / 2) → Fin n) =
      fun (t : Fin ((n - 1) / 2)) ↦ a ⟨2 * (t : ℕ) + 1, by have := t.isLt; omega⟩ := by
    rw [hbe]; rfl
  refine ⟨hc_rev, hb_rev, ?_⟩
  rw [pachnerMatrix_apply, hc_rev, hb_fun]

/-- Even-$n$ paper-indexed specialization of `m.bEnum`, `m.cEnum`, and the piecewise entry formula
of `pachnerMatrix` (`4 ≤ n`, `n % 2 = 0`) when `beforeVerts` consists of `1`-based
`a_1, a_3, …, a_{n - 3}` and `afterVerts` consists of `1`-based `a_2, a_4, …, a_{n - 2}, a_{n - 1}`,
splitting into `i = 0` (`1`-based `i = 1`, numerator head `a_{n - 1}`) and `i ≠ 0` (`1`-based
`i > 1`, numerator head `a_{n + 2 - 2i}`). -/
theorem pachnerMatrix_apply_even {n : ℕ} {F : Type*} [Field F] (hn : 4 ≤ n) (heven : n % 2 = 0)
    (m : PachnerMove n) (a : Fin (n - 1) ↪o Fin n)
    (hb : ∀ x, x ∈ m.beforeVerts ↔
      ∃ t : Fin ((n - 1) / 2), x = a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩)
    (ha : ∀ x, x ∈ m.afterVerts ↔
      ∃ t : Fin (n / 2), x = a ⟨if (t : ℕ) = n / 2 - 1 then n - 2 else 2 * (t : ℕ) + 1,
        by have := t.isLt; split_ifs <;> omega⟩)
    (ζ : Fin n → F) (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    let bSeq : Fin ((n - 1) / 2) → Fin n :=
      fun t ↦ a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩
    m.cEnum i.rev = (if hi : (i : ℕ) = 0 then a ⟨n - 2, by omega⟩
        else a ⟨n - 1 - 2 * (i : ℕ), by have := i.isLt; omega⟩) ∧
      m.bEnum j.rev = a ⟨n - 4 - 2 * (j : ℕ), by have := j.isLt; omega⟩ ∧
      pachnerMatrix m ζ i j =
        if hi : (i : ℕ) = 0 then
          (-1 : F) ^ ((j : ℕ) + 1 + (n / 2 - 1)) *
            vandermondeDet ζ (prependOmit (a ⟨n - 2, by omega⟩) bSeq j.rev) /
            vandermondeDet ζ bSeq
        else
          (-1 : F) ^ ((j : ℕ) + 1 + (n / 2 - 1)) *
            vandermondeDet ζ
              (prependOmit (a ⟨n - 1 - 2 * (i : ℕ), by have := i.isLt; omega⟩) bSeq j.rev) /
            vandermondeDet ζ bSeq := by
  let eb : Fin ((n - 1) / 2) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun t : Fin ((n - 1) / 2) ↦ a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩)
    (fun t₁ t₂ ht ↦ a.strictMono (by rw [Fin.lt_def] at ht ⊢; dsimp; omega))
  let ec : Fin (n / 2) ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun t : Fin (n / 2) ↦ a ⟨if (t : ℕ) = n / 2 - 1 then n - 2 else 2 * (t : ℕ) + 1,
      by have := t.isLt; split_ifs <;> omega⟩)
    (fun t₁ t₂ ht ↦ a.strictMono (by
      rw [Fin.lt_def] at ht ⊢; have := t₁.isLt; have := t₂.isLt; dsimp; split_ifs <;> omega))
  have hbe : m.bEnum = eb := by
    rw [PachnerMove.bEnum_def]
    exact orderEmb_eq_of_mem_iff eb fun x ↦ (hb x).trans
      ⟨fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩, fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩⟩
  have hce : m.cEnum = ec := by
    rw [PachnerMove.cEnum_def]
    exact orderEmb_eq_of_mem_iff ec fun x ↦ (ha x).trans
      ⟨fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩, fun ⟨t, hx⟩ ↦ ⟨t, hx.symm⟩⟩
  have hc_rev : m.cEnum i.rev = (if hi : (i : ℕ) = 0 then a ⟨n - 2, by omega⟩
      else a ⟨n - 1 - 2 * (i : ℕ), by have := i.isLt; omega⟩) := by
    rw [hce]
    change a ⟨if (i.rev : ℕ) = n / 2 - 1 then n - 2 else 2 * (i.rev : ℕ) + 1, _⟩ = _
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceDIte]
      exact congr_arg a (Fin.ext (by dsimp; split_ifs <;> omega))
    · simp only [hi, ↓reduceDIte]
      exact congr_arg a (Fin.ext (by have := i.isLt; dsimp; split_ifs <;> omega))
  have hb_rev : m.bEnum j.rev = a ⟨n - 4 - 2 * (j : ℕ), by have := j.isLt; omega⟩ := by
    rw [hbe]
    exact congr_arg a (Fin.ext (by dsimp; have := j.isLt; omega))
  have hb_fun : (m.bEnum : Fin ((n - 1) / 2) → Fin n) =
      fun (t : Fin ((n - 1) / 2)) ↦ a ⟨2 * (t : ℕ), by have := t.isLt; omega⟩ := by
    rw [hbe]; rfl
  have hexp : (-1 : F) ^ ((j : ℕ) + 1 + (n - 1) / 2) =
      (-1 : F) ^ ((j : ℕ) + 1 + (n / 2 - 1)) := by
    congr 2; omega
  refine ⟨hc_rev, hb_rev, ?_⟩
  rw [pachnerMatrix_apply, hc_rev, hb_fun, hexp]
  split_ifs <;> rfl

/-! ### 3. Lagrange polynomial reproduction, row sum, and odd-$n$ invertibility -/

private lemma pachnerMatrix_eq_eval_lagrangeBasis {n : ℕ} {F : Type*} [Field F]
    (m : PachnerMove n) {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2))
    (j : Fin ((n - 1) / 2)) :
    pachnerMatrix m ζ i j =
      (Lagrange.basis Finset.univ (fun k : Fin ((n - 1) / 2) ↦ ζ (m.bEnum k.rev)) j).eval
        (ζ (m.cEnum i.rev)) := by
  rw [pachnerMatrix_eq_lagrangeProd m hζ i j, Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j' _ ↦ ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul]

/-- Lagrange polynomial reproduction for `pachnerMatrix` under `P.degree < (n - 1) / 2`. -/
theorem sum_pachnerMatrix_mul_eval_of_degree_lt {n : ℕ} {F : Type*} [Field F] (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2)) {P : Polynomial F}
    (hP : P.degree < ((n - 1) / 2 : ℕ)) :
    ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j * P.eval (ζ (m.bEnum j.rev)) =
      P.eval (ζ (m.cEnum i.rev)) := by
  let s : Finset (Fin ((n - 1) / 2)) := Finset.univ
  let v : Fin ((n - 1) / 2) → F := fun j ↦ ζ (m.bEnum j.rev)
  have hv : Set.InjOn v ↑s := (hζ.comp (m.bEnum.injective.comp Fin.rev_injective)).injOn
  have hdeg : P.degree < (s.card : WithBot ℕ) := by simpa [s] using hP
  have hinterp := congr_arg (Polynomial.eval (ζ (m.cEnum i.rev))) (Lagrange.eq_interpolate hv hdeg)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
  rw [hinterp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pachnerMatrix_eq_eval_lagrangeBasis m hζ i j, Polynomial.eval_mul, Polynomial.eval_C,
    mul_comm]

/-- Lagrange polynomial reproduction for `pachnerMatrix` when `P.natDegree < (n - 1) / 2`
(note that `P.natDegree < (n - 1) / 2` automatically entails `0 < (n - 1) / 2`, i.e., `3 ≤ n`,
and includes `P = 0`). -/
theorem sum_pachnerMatrix_mul_eval {n : ℕ} {F : Type*} [Field F] (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2)) {P : Polynomial F}
    (hP : P.natDegree < (n - 1) / 2) :
    ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j * P.eval (ζ (m.bEnum j.rev)) =
      P.eval (ζ (m.cEnum i.rev)) :=
  sum_pachnerMatrix_mul_eval_of_degree_lt m hζ i
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP))

/-- Monomial power reproduction by `pachnerMatrix` for exponents `r < (n - 1) / 2`. -/
theorem sum_pachnerMatrix_mul_pow {n : ℕ} {F : Type*} [Field F] (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2)) {r : ℕ}
    (hr : r < (n - 1) / 2) :
    ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j * ζ (m.bEnum j.rev) ^ r =
      ζ (m.cEnum i.rev) ^ r := by
  have h := sum_pachnerMatrix_mul_eval_of_degree_lt m hζ i
    (P := Polynomial.X ^ r) (by rw [Polynomial.degree_X_pow]; exact_mod_cast hr)
  simpa using h

/-- Every row of `pachnerMatrix m ζ` sums to `1` when `3 ≤ n` and `ζ` is injective. -/
theorem row_sum_pachnerMatrix {n : ℕ} {F : Type*} [Field F] (hn : 3 ≤ n) (m : PachnerMove n)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (i : Fin (n / 2)) :
    ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j = 1 := by
  simpa using sum_pachnerMatrix_mul_pow m hζ i (r := 0) (by omega)

/-- Reverse elementary Pachner move for odd `n`, swapping `beforeVerts` and `afterVerts`. -/
def PachnerMove.symmOdd {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n) : PachnerMove n where
  q := m.q
  beforeVerts := Set.powersetCard.ofCard (s := m.afterVerts.val) (by rw [m.afterVerts.prop]; omega)
  afterVerts := Set.powersetCard.ofCard (s := m.beforeVerts.val) (by rw [m.beforeVerts.prop]; omega)
  hq_before := m.hq_after
  hq_after := m.hq_before
  hdisj := m.hdisj.symm

theorem PachnerMove.symmOdd_def {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n) :
    m.symmOdd hodd =
      { q := m.q
        beforeVerts := Set.powersetCard.ofCard (s := m.afterVerts.val)
          (by rw [m.afterVerts.prop]; omega)
        afterVerts := Set.powersetCard.ofCard (s := m.beforeVerts.val)
          (by rw [m.beforeVerts.prop]; omega)
        hq_before := m.hq_after
        hq_after := m.hq_before
        hdisj := m.hdisj.symm } := rfl

@[simp, grind =] theorem PachnerMove.symmOdd_q {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n) :
    (m.symmOdd hodd).q = m.q := rfl

@[simp, grind =] theorem PachnerMove.mem_beforeVerts_symmOdd {n : ℕ} (hodd : n % 2 = 1)
    (m : PachnerMove n) {x : Fin n} : x ∈ (m.symmOdd hodd).beforeVerts ↔ x ∈ m.afterVerts := .rfl

/-- Membership in `(m.symmOdd hodd).afterVerts` coincides with membership in `m.beforeVerts`. -/
@[grind =] theorem PachnerMove.mem_afterVerts_symmOdd {n : ℕ} (hodd : n % 2 = 1)
    (m : PachnerMove n) {x : Fin n} : x ∈ (m.symmOdd hodd).afterVerts ↔ x ∈ m.beforeVerts := .rfl

@[simp, grind =] theorem PachnerMove.symmOdd_symmOdd {n : ℕ} (hodd : n % 2 = 1)
    (m : PachnerMove n) : (m.symmOdd hodd).symmOdd hodd = m := by
  ext <;> rfl

theorem PachnerMove.bEnum_symmOdd {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n)
    (j : Fin ((n - 1) / 2)) :
    (m.symmOdd hodd).bEnum j = m.cEnum (finCongr (by omega) j) := by
  let hd : (n - 1) / 2 = n / 2 := by omega
  let e : Fin ((n - 1) / 2) ↪o Fin n := (Fin.castOrderIso hd).toOrderEmbedding.trans m.cEnum
  have he : (m.symmOdd hodd).bEnum = e := by
    rw [PachnerMove.bEnum_def]
    refine orderEmb_eq_of_mem_iff e fun x ↦ ?_
    rw [PachnerMove.mem_beforeVerts_symmOdd]
    refine ⟨fun hx ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ m.cEnum_mem_afterVerts (finCongr hd t)⟩
    obtain ⟨i, rfl⟩ :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem m.afterVerts x).mpr hx
    refine ⟨finCongr hd.symm i, ?_⟩
    exact congr_arg m.cEnum (Fin.ext rfl)
  exact DFunLike.congr_fun he j

theorem PachnerMove.cEnum_symmOdd {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n)
    (i : Fin (n / 2)) :
    (m.symmOdd hodd).cEnum i = m.bEnum (finCongr (by omega) i) := by
  have h := PachnerMove.bEnum_symmOdd hodd (m.symmOdd hodd) (finCongr (by omega) i)
  rw [PachnerMove.symmOdd_symmOdd] at h
  simpa using h.symm

/-- Square `((n - 1) / 2) × ((n - 1) / 2)` matrix view of `pachnerMatrix m ζ` for odd `n`. -/
noncomputable def oddPachnerMatrixSquare {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) (ζ : Fin n → F) :
    Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) F :=
  (pachnerMatrix m ζ).submatrix (finCongr (by omega)) id

theorem oddPachnerMatrixSquare_def {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) (ζ : Fin n → F) :
    oddPachnerMatrixSquare hodd m ζ = (pachnerMatrix m ζ).submatrix (finCongr (by omega)) id := rfl

@[simp, grind =] theorem oddPachnerMatrixSquare_apply {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) (m : PachnerMove n) (ζ : Fin n → F) (i j : Fin ((n - 1) / 2)) :
    oddPachnerMatrixSquare hodd m ζ i j = pachnerMatrix m ζ (finCongr (by omega) i) j := rfl

/-- For odd `n` and injective `ζ`, multiplying `oddPachnerMatrixSquare hodd m ζ` on the right by
the matrix of the reverse Pachner move `m.symmOdd hodd` yields the identity matrix. -/
theorem oddPachnerMatrixSquare_mul_symmOdd {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    oddPachnerMatrixSquare hodd m ζ * oddPachnerMatrixSquare hodd (m.symmOdd hodd) ζ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  let hd : (n - 1) / 2 = n / 2 := by omega
  let m' := m.symmOdd hodd
  let s : Finset (Fin ((n - 1) / 2)) := Finset.univ
  let v' : Fin ((n - 1) / 2) → F := fun t ↦ ζ (m'.bEnum t.rev)
  have hv' : Set.InjOn v' ↑s :=
    (hζ.comp (m'.bEnum.injective.comp Fin.rev_injective)).injOn
  let P : Polynomial F := Lagrange.basis s v' k
  have hdeg : P.degree < ((n - 1) / 2 : ℕ) := by
    rw [Lagrange.degree_basis hv' (Finset.mem_univ k)]
    have hc : s.card = (n - 1) / 2 := by simp [s]
    rw [hc]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt k.pos Nat.one_pos)
  have hrev : ∀ t : Fin ((n - 1) / 2), (finCongr hd t).rev = finCongr hd t.rev := fun t ↦ by
    ext; simp [Fin.val_rev, hd]
  have hterm : ∀ j : Fin ((n - 1) / 2),
      oddPachnerMatrixSquare hodd m' ζ j k = P.eval (ζ (m.bEnum j.rev)) := fun j ↦ by
    rw [oddPachnerMatrixSquare_apply, pachnerMatrix_eq_eval_lagrangeBasis m' hζ _ k]
    congr 1
    rw [hrev j, PachnerMove.cEnum_symmOdd hodd m (finCongr hd j.rev)]
    exact congr_arg (fun t ↦ ζ (m.bEnum t)) (Fin.ext rfl)
  have hsum : ∑ j : Fin ((n - 1) / 2),
      oddPachnerMatrixSquare hodd m ζ i j * oddPachnerMatrixSquare hodd m' ζ j k =
        ∑ j : Fin ((n - 1) / 2),
          pachnerMatrix m ζ (finCongr hd i) j * P.eval (ζ (m.bEnum j.rev)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [oddPachnerMatrixSquare_apply, hterm j]
  rw [hsum, sum_pachnerMatrix_mul_eval_of_degree_lt m hζ (finCongr hd i) hdeg]
  have hvi : ζ (m.cEnum (finCongr hd i).rev) = v' i := by
    dsimp [v', m']
    rw [hrev i, PachnerMove.bEnum_symmOdd hodd m i.rev]
  rw [hvi]
  by_cases hik : i = k
  · subst hik; simp [P, s, Lagrange.eval_basis_self hv' (Finset.mem_univ i)]
  · simp [hik, P, s, Lagrange.eval_basis_of_ne (Ne.symm hik) (Finset.mem_univ i)]

/-- For odd `n` and injective `ζ`, multiplying the reverse Pachner matrix on the left of
`oddPachnerMatrixSquare hodd m ζ` yields the identity matrix. -/
theorem symmOdd_mul_oddPachnerMatrixSquare {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    oddPachnerMatrixSquare hodd (m.symmOdd hodd) ζ * oddPachnerMatrixSquare hodd m ζ = 1 := by
  have h := oddPachnerMatrixSquare_mul_symmOdd hodd (m.symmOdd hodd) hζ
  rwa [PachnerMove.symmOdd_symmOdd] at h

/-- For odd `n` and injective `ζ`, the determinant of `oddPachnerMatrixSquare hodd m ζ` is a
unit (nonzero). -/
theorem isUnit_det_oddPachnerMatrixSquare {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    IsUnit (oddPachnerMatrixSquare hodd m ζ).det := by
  have h := congr_arg Matrix.det (oddPachnerMatrixSquare_mul_symmOdd hodd m hζ)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- For odd `n` and injective `ζ`, `oddPachnerMatrixSquare hodd m ζ` is invertible as a square
matrix. -/
theorem isUnit_oddPachnerMatrixSquare {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    IsUnit (oddPachnerMatrixSquare hodd m ζ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_oddPachnerMatrixSquare hodd m hζ)

/-! ### 4. Extended Pachner matrices and sequential move-product matrices -/

namespace PachnerMove

/-- Canonical equivalence `Fin ((n - 1) / 2) ≃ m.inFinset hn` enumerating the input simplices of
`m` via `m.inSimplex hn`. -/
noncomputable def inSimplexEquiv {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    Fin ((n - 1) / 2) ≃ m.inFinset hn :=
  Equiv.ofBijective (fun j ↦ ⟨m.inSimplex hn j, m.inSimplex_mem_inFinset hn j⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ (m.strictMono_simplexLexKey_inSimplex hn).injective
          (congr_arg simplexLexKey (Subtype.mk.inj h)),
        by rw [Fintype.card_fin, Fintype.card_coe, m.card_inFinset hn]⟩

theorem inSimplexEquiv_apply {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (j : Fin ((n - 1) / 2)) :
    m.inSimplexEquiv hn j = ⟨m.inSimplex hn j, m.inSimplex_mem_inFinset hn j⟩ := rfl

@[simp, grind =] theorem coe_inSimplexEquiv {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (j : Fin ((n - 1) / 2)) : (m.inSimplexEquiv hn j : Simplex n) = m.inSimplex hn j := rfl

@[simp, grind =] theorem inSimplex_inSimplexEquiv_symm {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (s : m.inFinset hn) : m.inSimplex hn ((m.inSimplexEquiv hn).symm s) = s.1 :=
  congr_arg Subtype.val ((m.inSimplexEquiv hn).apply_symm_apply s)

@[simp, grind =] theorem inSimplexEquiv_symm_inSimplex {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (j : Fin ((n - 1) / 2)) (hj : m.inSimplex hn j ∈ m.inFinset hn) :
    (m.inSimplexEquiv hn).symm ⟨m.inSimplex hn j, hj⟩ = j :=
  (m.inSimplexEquiv hn).symm_apply_apply j

theorem inSimplexEquiv_eq_triangulationEnum {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (j : Fin ((n - 1) / 2)) :
    m.inSimplexEquiv hn j =
      triangulationEnum (m.inFinset hn) (finCongr (m.card_inFinset hn).symm j) := by
  have hsm : StrictMono (fun k : Fin ((n - 1) / 2) ↦ simplexLexKey (m.inSimplexEquiv hn k).1) :=
    fun a b hab ↦ by
      dsimp only
      rw [coe_inSimplexEquiv, coe_inSimplexEquiv]
      exact m.strictMono_simplexLexKey_inSimplex hn hab
  exact triangulationEnum_eq_of_strictMono (m.inSimplexEquiv hn) hsm (m.card_inFinset hn).symm j

/-- Canonical equivalence `Fin (n / 2) ≃ m.outFinset hn` enumerating the output simplices of `m`
via `m.outSimplex hn`. -/
noncomputable def outSimplexEquiv {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    Fin (n / 2) ≃ m.outFinset hn :=
  Equiv.ofBijective (fun i ↦ ⟨m.outSimplex hn i, m.outSimplex_mem_outFinset hn i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ (m.strictMono_simplexLexKey_outSimplex hn).injective
          (congr_arg simplexLexKey (Subtype.mk.inj h)),
        by rw [Fintype.card_fin, Fintype.card_coe, m.card_outFinset hn]⟩

theorem outSimplexEquiv_apply {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) (i : Fin (n / 2)) :
    m.outSimplexEquiv hn i = ⟨m.outSimplex hn i, m.outSimplex_mem_outFinset hn i⟩ := rfl

@[simp, grind =] theorem coe_outSimplexEquiv {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (i : Fin (n / 2)) : (m.outSimplexEquiv hn i : Simplex n) = m.outSimplex hn i := rfl

@[simp, grind =] theorem outSimplex_outSimplexEquiv_symm {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (s : m.outFinset hn) : m.outSimplex hn ((m.outSimplexEquiv hn).symm s) = s.1 :=
  congr_arg Subtype.val ((m.outSimplexEquiv hn).apply_symm_apply s)

@[simp, grind =] theorem outSimplexEquiv_symm_outSimplex {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (i : Fin (n / 2)) (hi : m.outSimplex hn i ∈ m.outFinset hn) :
    (m.outSimplexEquiv hn).symm ⟨m.outSimplex hn i, hi⟩ = i :=
  (m.outSimplexEquiv hn).symm_apply_apply i

theorem outSimplexEquiv_eq_triangulationEnum {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n)
    (i : Fin (n / 2)) :
    m.outSimplexEquiv hn i =
      triangulationEnum (m.outFinset hn) (finCongr (m.card_outFinset hn).symm i) := by
  have hsm : StrictMono (fun k : Fin (n / 2) ↦ simplexLexKey (m.outSimplexEquiv hn k).1) :=
    fun a b hab ↦ by
      dsimp only
      rw [coe_outSimplexEquiv, coe_outSimplexEquiv]
      exact m.strictMono_simplexLexKey_outSimplex hn hab
  exact triangulationEnum_eq_of_strictMono (m.outSimplexEquiv hn) hsm (m.card_outFinset hn).symm i

/-- Every Pachner move `m` is applicable to its own input triangulation `m.inFinset hn`. -/
theorem isApplicable_inFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    m.IsApplicable hn (m.inFinset hn) :=
  (m.isApplicable_iff hn).mpr ⟨Finset.Subset.refl _, m.disjoint_inFinset_outFinset hn⟩

/-- Applying `m` to `m.inFinset hn` produces `m.outFinset hn`. -/
@[simp, grind =] theorem apply_inFinset {n : ℕ} (m : PachnerMove n) (hn : 2 ≤ n) :
    m.apply hn (m.inFinset hn) = m.outFinset hn := by
  rw [m.apply_def hn, sdiff_self, Finset.bot_eq_empty, Finset.empty_union]

end PachnerMove

/-- Extended Pachner move matrix from `T` to `m.apply hn T` (indexed in canonical lexicographical
order `triangulationEnum`), acting as `pachnerMatrix m ζ` from `m.inFinset hn` to `m.outFinset hn`
and as the identity on all fixed simplices. -/
noncomputable def extendedPachnerMatrix {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (m : PachnerMove n) (T : Finset (Simplex n)) (ζ : Fin n → F) :
    Matrix (Fin (m.apply hn T).card) (Fin T.card) F :=
  Matrix.of fun r c ↦
    let s_out := (triangulationEnum (m.apply hn T) r).1
    let s_in := (triangulationEnum T c).1
    if hout : s_out ∈ m.outFinset hn then
      if hin : s_in ∈ m.inFinset hn then
        pachnerMatrix m ζ ((m.outSimplexEquiv hn).symm ⟨s_out, hout⟩)
          ((m.inSimplexEquiv hn).symm ⟨s_in, hin⟩)
      else 0
    else
      if s_in ∉ m.inFinset hn ∧ s_out = s_in then 1 else 0

theorem extendedPachnerMatrix_def {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (m : PachnerMove n) (T : Finset (Simplex n)) (ζ : Fin n → F) :
    extendedPachnerMatrix hn m T ζ = Matrix.of fun r c ↦
      let s_out := (triangulationEnum (m.apply hn T) r).1
      let s_in := (triangulationEnum T c).1
      if hout : s_out ∈ m.outFinset hn then
        if hin : s_in ∈ m.inFinset hn then
          pachnerMatrix m ζ ((m.outSimplexEquiv hn).symm ⟨s_out, hout⟩)
            ((m.inSimplexEquiv hn).symm ⟨s_in, hin⟩)
        else 0
      else
        if s_in ∉ m.inFinset hn ∧ s_out = s_in then 1 else 0 := rfl

theorem extendedPachnerMatrix_apply {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (m : PachnerMove n) (T : Finset (Simplex n)) (ζ : Fin n → F)
    (r : Fin (m.apply hn T).card) (c : Fin T.card) :
    extendedPachnerMatrix hn m T ζ r c =
      if hout : (triangulationEnum (m.apply hn T) r).1 ∈ m.outFinset hn then
        if hin : (triangulationEnum T c).1 ∈ m.inFinset hn then
          pachnerMatrix m ζ
            ((m.outSimplexEquiv hn).symm ⟨(triangulationEnum (m.apply hn T) r).1, hout⟩)
            ((m.inSimplexEquiv hn).symm ⟨(triangulationEnum T c).1, hin⟩)
        else 0
      else
        if (triangulationEnum T c).1 ∉ m.inFinset hn ∧
          (triangulationEnum (m.apply hn T) r).1 = (triangulationEnum T c).1 then 1 else 0 := rfl

@[simp, grind =] theorem extendedPachnerMatrix_apply_of_mem_outFinset_of_mem_inFinset
    {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) (m : PachnerMove n) (T : Finset (Simplex n))
    (ζ : Fin n → F) {r : Fin (m.apply hn T).card} {c : Fin T.card}
    (hout : (triangulationEnum (m.apply hn T) r).1 ∈ m.outFinset hn)
    (hin : (triangulationEnum T c).1 ∈ m.inFinset hn) :
    extendedPachnerMatrix hn m T ζ r c =
      pachnerMatrix m ζ
        ((m.outSimplexEquiv hn).symm ⟨(triangulationEnum (m.apply hn T) r).1, hout⟩)
        ((m.inSimplexEquiv hn).symm ⟨(triangulationEnum T c).1, hin⟩) := by
  simp only [extendedPachnerMatrix_apply, hout, hin, ↓reduceDIte]

@[simp, grind =] theorem extendedPachnerMatrix_apply_of_mem_outFinset_of_notMem_inFinset
    {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) (m : PachnerMove n) (T : Finset (Simplex n))
    (ζ : Fin n → F) {r : Fin (m.apply hn T).card} {c : Fin T.card}
    (hout : (triangulationEnum (m.apply hn T) r).1 ∈ m.outFinset hn)
    (hin : (triangulationEnum T c).1 ∉ m.inFinset hn) :
    extendedPachnerMatrix hn m T ζ r c = 0 := by
  simp only [extendedPachnerMatrix_apply, hout, hin, ↓reduceDIte]

@[simp, grind =] theorem extendedPachnerMatrix_apply_of_notMem_outFinset_of_mem_inFinset
    {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) (m : PachnerMove n) (T : Finset (Simplex n))
    (ζ : Fin n → F) {r : Fin (m.apply hn T).card} {c : Fin T.card}
    (hout : (triangulationEnum (m.apply hn T) r).1 ∉ m.outFinset hn)
    (hin : (triangulationEnum T c).1 ∈ m.inFinset hn) :
    extendedPachnerMatrix hn m T ζ r c = 0 := by
  rw [extendedPachnerMatrix_apply]; split_ifs <;> tauto

/-- Diagonal fixed-simplex entry of `extendedPachnerMatrix` equals `1`. -/
@[grind =] theorem extendedPachnerMatrix_apply_of_notMem_outFinset_of_notMem_inFinset_of_eq
    {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) (m : PachnerMove n) (T : Finset (Simplex n))
    (ζ : Fin n → F) {r : Fin (m.apply hn T).card} {c : Fin T.card}
    (hout : (triangulationEnum (m.apply hn T) r).1 ∉ m.outFinset hn)
    (hin : (triangulationEnum T c).1 ∉ m.inFinset hn)
    (heq : (triangulationEnum (m.apply hn T) r).1 = (triangulationEnum T c).1) :
    extendedPachnerMatrix hn m T ζ r c = 1 := by
  rw [extendedPachnerMatrix_apply]; split_ifs <;> tauto

@[simp, grind =] theorem extendedPachnerMatrix_apply_of_notMem_outFinset_of_ne
    {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) (m : PachnerMove n) (T : Finset (Simplex n))
    (ζ : Fin n → F) {r : Fin (m.apply hn T).card} {c : Fin T.card}
    (hout : (triangulationEnum (m.apply hn T) r).1 ∉ m.outFinset hn)
    (hne : (triangulationEnum (m.apply hn T) r).1 ≠ (triangulationEnum T c).1) :
    extendedPachnerMatrix hn m T ζ r c = 0 := by
  rw [extendedPachnerMatrix_apply]; split_ifs <;> tauto

private lemma val_triangulationEnum_eq_of_eq {n : ℕ} {T₁ T₂ : Finset (Simplex n)}
    (h : T₁ = T₂) (k : Fin T₁.card) :
    (triangulationEnum T₁ k).1 =
      (triangulationEnum T₂ (finCongr (congr_arg Finset.card h) k)).1 := by
  subst h; rfl

/-- On `T = m.inFinset hn`, `extendedPachnerMatrix` coincides entrywise with `pachnerMatrix` under
canonical `finCongr` indexings. -/
theorem extendedPachnerMatrix_inFinset_apply {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (m : PachnerMove n) (ζ : Fin n → F) (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    extendedPachnerMatrix hn m (m.inFinset hn) ζ
      (finCongr (by rw [m.apply_inFinset hn, m.card_outFinset hn]) i)
      (finCongr (m.card_inFinset hn).symm j) = pachnerMatrix m ζ i j := by
  have hrow : n / 2 = (m.apply hn (m.inFinset hn)).card := by
    rw [m.apply_inFinset hn, m.card_outFinset hn]
  have hval_out : (triangulationEnum (m.apply hn (m.inFinset hn)) (finCongr hrow i)).1 =
      m.outSimplex hn i := by
    rw [val_triangulationEnum_eq_of_eq (m.apply_inFinset hn)]
    have hidx : finCongr (congr_arg Finset.card (m.apply_inFinset hn)) (finCongr hrow i) =
        finCongr (m.card_outFinset hn).symm i := Fin.ext rfl
    rw [hidx]
    exact (congr_arg Subtype.val (m.outSimplexEquiv_eq_triangulationEnum hn i)).symm
  have hval_in : (triangulationEnum (m.inFinset hn) (finCongr (m.card_inFinset hn).symm j)).1 =
      m.inSimplex hn j :=
    (congr_arg Subtype.val (m.inSimplexEquiv_eq_triangulationEnum hn j)).symm
  have hout : (triangulationEnum (m.apply hn (m.inFinset hn)) (finCongr hrow i)).1 ∈
      m.outFinset hn := hval_out.symm ▸ m.outSimplex_mem_outFinset hn i
  have hin : (triangulationEnum (m.inFinset hn) (finCongr (m.card_inFinset hn).symm j)).1 ∈
      m.inFinset hn := hval_in.symm ▸ m.inSimplex_mem_inFinset hn j
  rw [extendedPachnerMatrix_apply_of_mem_outFinset_of_mem_inFinset hn m _ ζ hout hin]
  have hi_eq : (m.outSimplexEquiv hn).symm ⟨_, hout⟩ = i :=
    (m.outSimplexEquiv hn).injective
      (Subtype.ext ((m.outSimplex_outSimplexEquiv_symm hn ⟨_, hout⟩).trans hval_out))
  have hj_eq : (m.inSimplexEquiv hn).symm ⟨_, hin⟩ = j :=
    (m.inSimplexEquiv hn).injective
      (Subtype.ext ((m.inSimplex_inSimplexEquiv_symm hn ⟨_, hin⟩).trans hval_in))
  rw [hi_eq, hj_eq]

/-- Matrix-level coincidence of `extendedPachnerMatrix hn m (m.inFinset hn) ζ` with
`pachnerMatrix m ζ`. -/
theorem extendedPachnerMatrix_inFinset_submatrix {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (m : PachnerMove n) (ζ : Fin n → F) :
    (extendedPachnerMatrix hn m (m.inFinset hn) ζ).submatrix
      (finCongr (by rw [m.apply_inFinset hn, m.card_outFinset hn]))
      (finCongr (m.card_inFinset hn).symm) = pachnerMatrix m ζ := by
  ext i j
  exact extendedPachnerMatrix_inFinset_apply hn m ζ i j

/-- Master single-step intertwining theorem for `extendedPachnerMatrix`: if `m` is applicable to
`T` and `pachnerMatrix m ζ` maps the local input vectors `φ ∘ m.inSimplex hn` to the local output
vectors `φ ∘ m.outSimplex hn`, then `extendedPachnerMatrix hn m T ζ` maps the enumerated family of
vectors on `T` to the enumerated family of vectors on `m.apply hn T`. -/
theorem sum_extendedPachnerMatrix_smul_eq {n : ℕ} {F V : Type*} [Field F]
    [AddCommMonoid V] [Module F V] (hn : 2 ≤ n) {m : PachnerMove n}
    {T : Finset (Simplex n)} (happ : m.IsApplicable hn T) (ζ : Fin n → F) (φ : Simplex n → V)
    (hφ : ∀ i : Fin (n / 2),
      φ (m.outSimplex hn i) =
        ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j • φ (m.inSimplex hn j))
    (r : Fin (m.apply hn T).card) :
    ∑ c : Fin T.card, extendedPachnerMatrix hn m T ζ r c • φ (triangulationEnum T c).1 =
      φ (triangulationEnum (m.apply hn T) r).1 := by
  obtain ⟨hsub, _⟩ := (m.isApplicable_iff hn).mp happ
  set s_out := (triangulationEnum (m.apply hn T) r).1
  by_cases hout : s_out ∈ m.outFinset hn
  · let i : Fin (n / 2) := (m.outSimplexEquiv hn).symm ⟨s_out, hout⟩
    have hi_out : m.outSimplex hn i = s_out := m.outSimplex_outSimplexEquiv_symm hn ⟨s_out, hout⟩
    rw [← hi_out, hφ i, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : Fin T.card ↦ (triangulationEnum T c).1 ∈ m.inFinset hn)]
    have hzero : ∑ c ∈ Finset.univ.filter
        (fun c : Fin T.card ↦ (triangulationEnum T c).1 ∉ m.inFinset hn),
        extendedPachnerMatrix hn m T ζ r c • φ (triangulationEnum T c).1 = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        rw [extendedPachnerMatrix_apply_of_mem_outFinset_of_notMem_inFinset hn m T ζ hout
          (Finset.mem_filter.mp hc).2, zero_smul]
    rw [hzero, add_zero]
    symm
    let toCol : Fin ((n - 1) / 2) → Fin T.card :=
      fun j ↦ (triangulationEnum T).symm ⟨m.inSimplex hn j, hsub (m.inSimplex_mem_inFinset hn j)⟩
    refine Finset.sum_nbij toCol
      (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun c hc ↦ ?_) (fun j _ ↦ ?_)
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [toCol, m.inSimplex_mem_inFinset hn j]⟩
    · have hv := congr_arg (fun x ↦ (triangulationEnum T x).1) h
      simp only [toCol, Equiv.apply_symm_apply] at hv
      exact (m.strictMono_simplexLexKey_inSimplex hn).injective (congr_arg simplexLexKey hv)
    · have hcin : (triangulationEnum T c).1 ∈ m.inFinset hn := (Finset.mem_filter.mp hc).2
      refine ⟨(m.inSimplexEquiv hn).symm ⟨(triangulationEnum T c).1, hcin⟩, Finset.mem_univ _, ?_⟩
      exact (triangulationEnum T).injective (Subtype.ext (by simp [toCol]))
    · have hc_val : (triangulationEnum T (toCol j)).1 = m.inSimplex hn j := by simp [toCol]
      have hcin : (triangulationEnum T (toCol j)).1 ∈ m.inFinset hn :=
        hc_val.symm ▸ m.inSimplex_mem_inFinset hn j
      rw [extendedPachnerMatrix_apply_of_mem_outFinset_of_mem_inFinset hn m T ζ hout hcin]
      have hj_eq : (m.inSimplexEquiv hn).symm ⟨_, hcin⟩ = j :=
        (m.inSimplexEquiv hn).injective (Subtype.ext (by simp [hc_val]))
      rw [hj_eq, hc_val]
  · have hs_mem : s_out ∈ T ∧ s_out ∉ m.inFinset hn :=
      ((m.mem_apply_iff hn).mp (triangulationEnum (m.apply hn T) r).2).resolve_right hout
    let c₀ : Fin T.card := (triangulationEnum T).symm ⟨s_out, hs_mem.1⟩
    have hc₀ : (triangulationEnum T c₀).1 = s_out := by simp [c₀]
    rw [Finset.sum_eq_single c₀]
    · rw [extendedPachnerMatrix_apply_of_notMem_outFinset_of_notMem_inFinset_of_eq hn m T ζ hout
        (hc₀.symm ▸ hs_mem.2) hc₀.symm, one_smul, hc₀]
    · intro c _ hne
      have hne_val : s_out ≠ (triangulationEnum T c).1 := fun heq ↦
        hne ((triangulationEnum T).injective (Subtype.ext (heq.symm.trans hc₀.symm)))
      rw [extendedPachnerMatrix_apply_of_notMem_outFinset_of_ne hn m T ζ hout hne_val, zero_smul]
    · intro h; exact absurd (Finset.mem_univ c₀) h

/-- Matrix-multiplication form of `sum_extendedPachnerMatrix_smul_eq` for coordinate vectors
`φ : Simplex n → ι → F`. -/
theorem extendedPachnerMatrix_mul_of_eq {n : ℕ} {F ι : Type*} [Field F] (hn : 2 ≤ n)
    {m : PachnerMove n} {T : Finset (Simplex n)} (happ : m.IsApplicable hn T) (ζ : Fin n → F)
    (φ : Simplex n → ι → F)
    (hφ : ∀ i : Fin (n / 2),
      φ (m.outSimplex hn i) =
        ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j • φ (m.inSimplex hn j)) :
    extendedPachnerMatrix hn m T ζ * Matrix.of (fun c x ↦ φ (triangulationEnum T c).1 x) =
      Matrix.of (fun r x ↦ φ (triangulationEnum (m.apply hn T) r).1 x) := by
  ext r x
  have h := congr_fun (sum_extendedPachnerMatrix_smul_eq hn happ ζ φ hφ r) x
  simpa [Matrix.mul_apply, Finset.sum_apply] using h

/-- Every row of `extendedPachnerMatrix` sums to `1` when `3 ≤ n`, `m` is applicable to `T`, and
`ζ` is injective. -/
theorem row_sum_extendedPachnerMatrix {n : ℕ} {F : Type*} [Field F] (hn : 3 ≤ n)
    {m : PachnerMove n} {T : Finset (Simplex n)} (happ : m.IsApplicable (by omega) T)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (r : Fin (m.apply (by omega) T).card) :
    ∑ c : Fin T.card, extendedPachnerMatrix (by omega) m T ζ r c = 1 := by
  have h := sum_extendedPachnerMatrix_smul_eq (by omega) happ ζ (fun _ ↦ (1 : F))
    (fun i ↦ by simpa using (row_sum_pachnerMatrix hn m hζ i).symm) r
  simpa using h

/-- Sequential left-acting product of `extendedPachnerMatrix` along a move sequence
`ms : List (PachnerMove n)` starting from `T`: earlier moves act on the right and later moves act
on the left. -/
noncomputable def extendedMoveSeqMatrix {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n) :
    (ms : List (PachnerMove n)) → (T : Finset (Simplex n)) → (ζ : Fin n → F) →
      Matrix (Fin (applyMoves hn ms T).card) (Fin T.card) F
  | [], T, _ => (1 : Matrix (Fin T.card) (Fin T.card) F)
  | m :: ms, T, ζ =>
      (extendedMoveSeqMatrix hn ms (m.apply hn T) ζ * extendedPachnerMatrix hn m T ζ :
        Matrix (Fin (applyMoves hn ms (m.apply hn T)).card) (Fin T.card) F)

@[simp, grind =] theorem extendedMoveSeqMatrix_nil {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (T : Finset (Simplex n)) (ζ : Fin n → F) :
    extendedMoveSeqMatrix hn [] T ζ = (1 : Matrix (Fin T.card) (Fin T.card) F) := rfl

@[simp, grind =] theorem extendedMoveSeqMatrix_cons {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (m : PachnerMove n) (ms : List (PachnerMove n)) (T : Finset (Simplex n)) (ζ : Fin n → F) :
    extendedMoveSeqMatrix hn (m :: ms) T ζ =
      (extendedMoveSeqMatrix hn ms (m.apply hn T) ζ * extendedPachnerMatrix hn m T ζ :
        Matrix (Fin (applyMoves hn ms (m.apply hn T)).card) (Fin T.card) F) := rfl

/-- On a singleton move sequence `[m]`, `extendedMoveSeqMatrix` equals `extendedPachnerMatrix`. -/
@[grind =] theorem extendedMoveSeqMatrix_singleton {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (m : PachnerMove n) (T : Finset (Simplex n)) (ζ : Fin n → F) :
    extendedMoveSeqMatrix hn [m] T ζ = extendedPachnerMatrix hn m T ζ :=
  Matrix.one_mul (extendedPachnerMatrix hn m T ζ)

private lemma submatrix_id_mul {l m k p R : Type*} [Fintype m] [Semiring R]
    (M : Matrix l m R) (N : Matrix m k R) (f : p → l) :
    M.submatrix f id * N = (M * N).submatrix f id := by
  ext i j; rfl

/-- Concatenation law for `extendedMoveSeqMatrix`: the matrix of `ms₁ ++ ms₂` is the reversed-order
matrix product `M(ms₂) * M(ms₁)` up to `finCongr` along `applyMoves_append`. -/
theorem extendedMoveSeqMatrix_append {n : ℕ} {F : Type*} [Field F] (hn : 2 ≤ n)
    (ms₁ ms₂ : List (PachnerMove n)) (T : Finset (Simplex n)) (ζ : Fin n → F) :
    extendedMoveSeqMatrix hn (ms₁ ++ ms₂) T ζ =
      (extendedMoveSeqMatrix hn ms₂ (applyMoves hn ms₁ T) ζ *
        extendedMoveSeqMatrix hn ms₁ T ζ).submatrix
        (finCongr (congr_arg Finset.card (applyMoves_append hn ms₁ ms₂ T))) id := by
  induction ms₁ generalizing T with
  | nil =>
    change extendedMoveSeqMatrix hn ms₂ T ζ =
      (extendedMoveSeqMatrix hn ms₂ T ζ * (1 : Matrix (Fin T.card) (Fin T.card) F)).submatrix
        (Equiv.refl _) id
    simp
  | cons m ms ih =>
    change extendedMoveSeqMatrix hn (ms ++ ms₂) (m.apply hn T) ζ *
        extendedPachnerMatrix hn m T ζ =
      (extendedMoveSeqMatrix hn ms₂ (applyMoves hn ms (m.apply hn T)) ζ *
        (extendedMoveSeqMatrix hn ms (m.apply hn T) ζ *
          extendedPachnerMatrix hn m T ζ)).submatrix
        (finCongr (congr_arg Finset.card (applyMoves_append hn ms ms₂ (m.apply hn T)))) id
    rw [ih (m.apply hn T), submatrix_id_mul, Matrix.mul_assoc]

/-- Master sequential intertwining theorem for `extendedMoveSeqMatrix`: along any applicable list
`ms` of Pachner moves from `T`, if every move in `ms` satisfies the local Pachner vector relation,
then `extendedMoveSeqMatrix hn ms T ζ` maps the enumerated family of vectors on `T` to the
enumerated family of vectors on `applyMoves hn ms T`. -/
theorem sum_extendedMoveSeqMatrix_smul_eq {n : ℕ} {F V : Type*} [Field F]
    [AddCommMonoid V] [Module F V] (hn : 2 ≤ n) {ms : List (PachnerMove n)}
    {T : Finset (Simplex n)} (happ : AreApplicable hn ms T) (ζ : Fin n → F) (φ : Simplex n → V)
    (hφ : ∀ m ∈ ms, ∀ i : Fin (n / 2),
      φ (m.outSimplex hn i) =
        ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j • φ (m.inSimplex hn j))
    (r : Fin (applyMoves hn ms T).card) :
    ∑ c : Fin T.card, extendedMoveSeqMatrix hn ms T ζ r c • φ (triangulationEnum T c).1 =
      φ (triangulationEnum (applyMoves hn ms T) r).1 := by
  induction ms generalizing T with
  | nil =>
    let r' : Fin T.card := r
    change ∑ c : Fin T.card,
        (1 : Matrix (Fin T.card) (Fin T.card) F) r' c • φ (triangulationEnum T c).1 =
      φ (triangulationEnum T r').1
    simp [Matrix.one_apply]
  | cons m ms ih =>
    obtain ⟨hm, hms⟩ := (areApplicable_cons hn m ms T).mp happ
    let r' : Fin (applyMoves hn ms (m.apply hn T)).card := r
    change ∑ c : Fin T.card,
        (extendedMoveSeqMatrix hn ms (m.apply hn T) ζ * extendedPachnerMatrix hn m T ζ) r' c •
          φ (triangulationEnum T c).1 =
      φ (triangulationEnum (applyMoves hn ms (m.apply hn T)) r').1
    simp_rw [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp_rw [mul_smul, ← Finset.smul_sum,
      sum_extendedPachnerMatrix_smul_eq hn hm ζ φ (hφ m List.mem_cons_self)]
    exact ih hms (fun m' hm' ↦ hφ m' (List.mem_cons_of_mem m hm')) r'

/-- Matrix-multiplication form of `sum_extendedMoveSeqMatrix_smul_eq` for coordinate vectors
`φ : Simplex n → ι → F`. -/
theorem extendedMoveSeqMatrix_mul_of_eq {n : ℕ} {F ι : Type*} [Field F] (hn : 2 ≤ n)
    {ms : List (PachnerMove n)} {T : Finset (Simplex n)} (happ : AreApplicable hn ms T)
    (ζ : Fin n → F) (φ : Simplex n → ι → F)
    (hφ : ∀ m ∈ ms, ∀ i : Fin (n / 2),
      φ (m.outSimplex hn i) =
        ∑ j : Fin ((n - 1) / 2), pachnerMatrix m ζ i j • φ (m.inSimplex hn j)) :
    extendedMoveSeqMatrix hn ms T ζ * Matrix.of (fun c x ↦ φ (triangulationEnum T c).1 x) =
      Matrix.of (fun r x ↦ φ (triangulationEnum (applyMoves hn ms T) r).1 x) := by
  ext r x
  have h := congr_fun (sum_extendedMoveSeqMatrix_smul_eq hn happ ζ φ hφ r) x
  simpa [Matrix.mul_apply, Finset.sum_apply] using h

/-- Every row of `extendedMoveSeqMatrix` sums to `1` when `3 ≤ n`, `ms` is applicable from `T`,
and `ζ` is injective. -/
theorem row_sum_extendedMoveSeqMatrix {n : ℕ} {F : Type*} [Field F] (hn : 3 ≤ n)
    {ms : List (PachnerMove n)} {T : Finset (Simplex n)} (happ : AreApplicable (by omega) ms T)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (r : Fin (applyMoves (by omega) ms T).card) :
    ∑ c : Fin T.card, extendedMoveSeqMatrix (by omega) ms T ζ r c = 1 := by
  have h := sum_extendedMoveSeqMatrix_smul_eq (by omega) happ ζ (fun _ ↦ (1 : F))
    (fun m _ i ↦ by simpa using (row_sum_pachnerMatrix hn m hζ i).symm) r
  simpa using h

end Papers.arxiv_2407_07131
