module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Ismail Ozkaraca, "The Fibonacci
   Space-Filling Curve", arXiv:2406.05583 (v1), https://arxiv.org/abs/2406.05583v1. Original
   paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05583.FibonacciSubstitution
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# The 1D Symbolic Substitution `ν`, Substitution Matrix `M_ω`, and Perron–Frobenius Theory

Formalization of Section 2.2 ("One-dimensional Representation of `ω`", `main.tex:2755-2802`) of
`arXiv:2406.05583v1`, *The Fibonacci Space-Filling Curve*:
1. The 1D symbolic substitution `ν` (`nuWord`, `nuSubst`) induced by reading `omegaChildren` along
   the curve order, with orientation reversal `nuWord_flipSign`.
2. The `24 × 24` matrices `omegaMatrixN` and `omegaMatrix`, `{0, 1}` entry bounds, row-sum
   correspondence with `omegaSub`, and word-count representation `count_iterate_nuSubst`.
3. Kernel-verified primitivity `omegaMatrix.IsPrimitive` via `(omegaMatrix ^ 8) > 0` (using the
   24-bit Boolean reachability mask `Mask24`), yielding `omegaMatrix.IsIrreducible`.
4. The positive tile-area eigenvector `areaVec` (`A ↦ φ²`, `B, C ↦ φ`, `D ↦ 1`) with Perron root
   `φ²`, strict dominance, algebraic simplicity (`rootMultiplicity = 1`), and uniqueness.

## Main declarations

* `Papers.arxiv_2406_05583.nuWord`, `nuWord_eq`, `nuWord_flipSign`, `nuSubst`,
  `nuSubst_reverse_flipSign`.
* `Papers.arxiv_2406_05583.omegaMatrixN`, `omegaMatrix`, `omegaMatrix_nonneg`,
  `omegaMatrixN_le_one`, `sum_omegaMatrixN_eq_tiles_card`, `count_iterate_nuSubst`.
* `Papers.arxiv_2406_05583.omegaMatrixN_pow_pos_eight`,
  `omegaMatrix_isPrimitive`, `omegaMatrix_isIrreducible`, `mem_iterate_nuSubst_eight`.
* `Papers.arxiv_2406_05583.fibArea`, `areaVec`, `areaVec_pos`, `omegaMatrix_mulVec_areaVec`,
  `perronRoot_omegaMatrix`, `spectralBound_omegaMatrix`, `isDominantEigenvalue_omegaMatrix`,
  `isSimpleEigenvalue_omegaMatrix`, `rootMultiplicity_charpoly_omegaMatrix`,
  `exists_pos_eq_smul_areaVec`.

## Source correspondence

* `main.tex` (`arXiv:2406.05583v1`):
  - One-dimensional substitution `ν` (`main.tex:2755-2767`): `nuWord`, `nuSubst`, `nuWord_eq`,
    `nuWord_flipSign`.
  - `24 × 24` substitution matrix (`main.tex:2768-2802`, Figure `\label{figure_matrix_rep}`):
    `omegaMatrixN`, `omegaMatrix`, `count_iterate_nuSubst`, `sum_omegaMatrixN_eq_tiles_card`.
  - Primitivity and Perron–Frobenius eigenvalue `φ²` of multiplicity `1` (`main.tex:2768`):
    `omegaMatrix_isPrimitive`, `omegaMatrix_isIrreducible`, `areaVec`,
    `omegaMatrix_mulVec_areaVec`, `perronRoot_omegaMatrix`, `isDominantEigenvalue_omegaMatrix`,
    `isSimpleEigenvalue_omegaMatrix`, `rootMultiplicity_charpoly_omegaMatrix`,
    `exists_pos_eq_smul_areaVec`.

## Formalization Notes

* `main.tex:2759-2766` and Figure `figure_matrix_rep` (`main.tex:2772-2798`) propagate the
  `D₂⁺`/`D₄⁺` and `D₁⁻`/`D₃⁻` (and sign-reversed `D₂⁻`/`D₄⁻`, `D₁⁺`/`D₃⁺`) swaps from
  `main.tex:2609` in rows `A₁⁺, A₂⁺, A₁⁻, A₂⁻` relative to TikZ `\SFAI`..`\SFDRIV`. Here
  `nuWord` and `omegaMatrixN` follow the true TikZ ordering `omegaChildren` (see
  `Papers/arxiv_2406_05583/README.md`).
-/

public section

namespace Papers.arxiv_2406_05583

open EuclideanGeometry
open scoped Matrix BigOperators

/-! ### 1. The 1D symbolic substitution `ν` -/

/-- The 1-step symbolic substitution word `ν(p)` obtained by reading the child labels of
`omegaChildren p` in decoration curve order. -/
def nuWord (p : Proto24) : List Proto24 := (omegaChildren p).map Prod.fst

/-- Definitional expansion of `nuWord`. -/
theorem nuWord_def (p : Proto24) : nuWord p = (omegaChildren p).map Prod.fst := by rfl

/-- Explicit rule table for `nuWord` matching the TikZ 1-supertiles `\SFAI`..`\SFDRIV`. -/
theorem nuWord_eq (p : Proto24) :
    nuWord p = match p with
      | .A1p => [.A4m, .B1p, .D4p, .C1m] | .A2p => [.C1p, .A3p, .B1p, .D3m]
      | .A3p => [.D2m, .C2m, .A2p, .B2p] | .A4p => [.B2m, .D1p, .C2m, .A1m]
      | .A1m => [.C1p, .D4m, .B1m, .A4p] | .A2m => [.D3p, .B1m, .A3m, .C1m]
      | .A3m => [.B2m, .A2m, .C2p, .D2p] | .A4m => [.A1p, .C2p, .D1m, .B2p]
      | .B1p => [.A1p, .C2p] | .B2p => [.C1p, .A3p]
      | .B1m => [.C2m, .A1m] | .B2m => [.A3m, .C1m]
      | .C1p => [.A2p, .B2p] | .C2p => [.A4m, .B1p]
      | .C1m => [.B2m, .A2m] | .C2m => [.B1m, .A4p]
      | .D1p => [.A1p] | .D2p => [.A2p] | .D3p => [.A3p] | .D4p => [.A4p]
      | .D1m => [.A1m] | .D2m => [.A2m] | .D3m => [.A3m] | .D4m => [.A4m] := by
  cases p <;> rfl

/-- Every prototile expands to a nonempty word under `ν`. -/
theorem nuWord_nonempty (p : Proto24) : nuWord p ≠ [] := by
  cases p <;> simp [nuWord_eq]

/-- The child labels in `nuWord p` are pairwise distinct for every `p : Proto24`. -/
theorem nuWord_nodup (p : Proto24) : (nuWord p).Nodup := by
  cases p <;> decide

/-- The length of `nuWord p` equals `(omegaChildren p).length`. -/
theorem nuWord_length (p : Proto24) : (nuWord p).length = (omegaChildren p).length := by
  rw [nuWord_def, List.length_map]

/-- The word length of `nuWord p` depends only on the color `psiColor p` (`4, 2, 2, 1`). -/
theorem nuWord_length_psiColor (p : Proto24) :
    (nuWord p).length = match psiColor p with
      | .A => 4 | .B => 2 | .C => 2 | .D => 1 := by
  cases p <;> rfl

/-- Orientation reversal reverses `nuWord` and flips every child's sign. -/
theorem nuWord_flipSign (p : Proto24) :
    nuWord p.flipSign = (nuWord p).reverse.map Proto24.flipSign := by
  rw [nuWord_def, omegaChildren_flipSign, List.map_map, nuWord_def, ← List.map_reverse,
    List.map_map]
  rfl

/-- Extension of `ν` to words over `Proto24` by flat-mapping `nuWord`. -/
def nuSubst (w : List Proto24) : List Proto24 := w.flatMap nuWord

/-- Definitional expansion of `nuSubst`. -/
theorem nuSubst_def (w : List Proto24) : nuSubst w = w.flatMap nuWord := by rfl

@[simp] theorem nuSubst_nil : nuSubst [] = [] := by rfl
@[simp] theorem nuSubst_cons (p : Proto24) (w : List Proto24) :
    nuSubst (p :: w) = nuWord p ++ nuSubst w := by rfl
@[simp] theorem nuSubst_append (u v : List Proto24) :
    nuSubst (u ++ v) = nuSubst u ++ nuSubst v := by
  simp [nuSubst_def, List.flatMap_append]
theorem nuSubst_singleton (p : Proto24) : nuSubst [p] = nuWord p := by simp

/-- Applying `ν` to a sign-reversed reversed word reverses and sign-flips `ν(w)`. -/
theorem nuSubst_reverse_flipSign (w : List Proto24) :
    nuSubst (w.reverse.map Proto24.flipSign) = (nuSubst w).reverse.map Proto24.flipSign := by
  induction w with
  | nil => simp
  | cons p ws ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      nuSubst_append, nuSubst_cons, nuSubst_nil, List.append_nil, List.reverse_append,
      ih, nuWord_flipSign]

/-! ### 2. The `24 × 24` substitution matrices `omegaMatrixN` and `omegaMatrix` -/

/-- The `24 × 24` integer substitution matrix of `ν` (and `ω`), where entry `(i, j)` counts how
many times `p_j` occurs in `ν(p_i)`. -/
def omegaMatrixN : Matrix (Fin 24) (Fin 24) ℕ :=
  Matrix.of fun i j ↦ (nuWord (proto24EquivFin.symm i)).count (proto24EquivFin.symm j)

/-- Definitional formula for `omegaMatrixN`. -/
theorem omegaMatrixN_def : omegaMatrixN =
    Matrix.of fun i j ↦ (nuWord (proto24EquivFin.symm i)).count (proto24EquivFin.symm j) := by
  rfl

@[simp] theorem omegaMatrixN_apply (i j : Fin 24) :
    omegaMatrixN i j = (nuWord (proto24EquivFin.symm i)).count (proto24EquivFin.symm j) := by rfl

/-- Prototile-indexed entry formula for `omegaMatrixN`. -/
theorem omegaMatrixN_proto (p q : Proto24) :
    omegaMatrixN (proto24EquivFin p) (proto24EquivFin q) = (nuWord p).count q := by simp

private lemma nodup_count_le_one {α : Type*} [DecidableEq α] {l : List α}
    (h : l.Nodup) (a : α) : l.count a ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h; rw [List.count_cons]
    by_cases hxa : x = a
    · subst hxa; simp [List.count_eq_zero.mpr h.1]
    · simp [beq_iff_eq, hxa, ih h.2]

/-- Every entry of `omegaMatrixN` is at most `1`. -/
theorem omegaMatrixN_le_one (i j : Fin 24) : omegaMatrixN i j ≤ 1 := by
  rw [omegaMatrixN_apply]; exact nodup_count_le_one (nuWord_nodup _) _

/-- Every entry of `omegaMatrixN` lies in `{0, 1}`. -/
theorem omegaMatrixN_eq_zero_or_one (i j : Fin 24) :
    omegaMatrixN i j = 0 ∨ omegaMatrixN i j = 1 := by
  have h := omegaMatrixN_le_one i j; omega

/-- An entry `(i, j)` of `omegaMatrixN` is positive iff `p_j ∈ ν(p_i)`. -/
theorem omegaMatrixN_pos_iff (i j : Fin 24) :
    0 < omegaMatrixN i j ↔ proto24EquivFin.symm j ∈ nuWord (proto24EquivFin.symm i) := by
  rw [omegaMatrixN_apply, List.count_pos_iff]

/-- An entry of `omegaMatrixN` at `(p, q)` is positive iff `ω(p)` contains a tile labeled `q`. -/
theorem omegaMatrixN_pos_iff_mem_omegaSub (p q : Proto24) :
    0 < omegaMatrixN (proto24EquivFin p) (proto24EquivFin q) ↔
      ∃ t ∈ (omegaSub.rule (protoTile p)).tiles, t.label = q := by
  rw [omegaMatrixN_proto, List.count_pos_iff, nuWord_def, List.mem_map]
  simp only [mem_omegaPatch_tiles_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp⟩

private lemma count_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) {f : α → β} (hf : Function.Injective f) (a : α) :
    (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [beq_iff_eq, hxa, hf.ne hxa]

/-- Orientation reversal is a symmetry of `omegaMatrixN`. -/
theorem omegaMatrixN_flipSign (p q : Proto24) :
    omegaMatrixN (proto24EquivFin p.flipSign) (proto24EquivFin q.flipSign) =
      omegaMatrixN (proto24EquivFin p) (proto24EquivFin q) := by
  rw [omegaMatrixN_proto, omegaMatrixN_proto, nuWord_flipSign]
  have hinj : Function.Injective Proto24.flipSign := fun x y h ↦ by
    simpa using congrArg Proto24.flipSign h
  rw [count_map_of_injective _ hinj, List.count_reverse]

private lemma sum_count_eq_length {α : Type*} [Fintype α] [DecidableEq α] (l : List α) :
    ∑ a : α, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons,
      Nat.add_left_cancel_iff]
    have hite : ∀ a : α, (if x == a then 1 else 0) = if a = x then 1 else 0 := fun a ↦ by
      by_cases hax : a = x
      · subst hax; simp
      · simp [beq_iff_eq, Ne.symm hax, hax]
    simp_rw [hite]; simp [Finset.sum_ite_eq']

/-- Each row sum of `omegaMatrixN` equals the number of children in `omegaChildren`. -/
theorem sum_omegaMatrixN_row (i : Fin 24) :
    ∑ j : Fin 24, omegaMatrixN i j = (omegaChildren (proto24EquivFin.symm i)).length := by
  simp only [omegaMatrixN_apply]
  rw [Fintype.sum_equiv proto24EquivFin.symm _ (fun q ↦ (nuWord (proto24EquivFin.symm i)).count q)
    (fun _ ↦ rfl), sum_count_eq_length, nuWord_length]

/-- Prototile-indexed row sum of `omegaMatrixN`. -/
theorem sum_omegaMatrixN_proto (p : Proto24) :
    ∑ j : Fin 24, omegaMatrixN (proto24EquivFin p) j = (omegaChildren p).length := by
  simpa using sum_omegaMatrixN_row (proto24EquivFin p)

/-- The 1-supertile patch `(omegaSub.rule (protoTile p)).tiles` has cardinality
`(omegaChildren p).length`. -/
theorem omegaSub_tiles_card (p : Proto24) :
    (omegaSub.rule (protoTile p)).tiles.card = (omegaChildren p).length := by
  classical
  let f : Proto24 × GoldenCoord × GoldenCoord → EuclideanTile 2 Proto24 :=
    fun x ↦ (protoTile x.1).translate (pt2 x.2.1.toReal x.2.2.toReal)
  have htiles : (omegaSub.rule (protoTile p)).tiles = ((omegaChildren p).map f).toFinset := by
    ext t
    simp only [List.mem_toFinset, List.mem_map, mem_omegaPatch_tiles_iff]
    exact ⟨fun ⟨x, hx, hxt⟩ ↦ ⟨x, hx, hxt.symm⟩, fun ⟨x, hx, hxt⟩ ↦ ⟨x, hx, hxt.symm⟩⟩
  have hmap : ((omegaChildren p).map f).map EuclideanTile.label = nuWord p := by
    rw [List.map_map, nuWord_def]; congr 1; funext x; simp [f]
  have hnodup : ((omegaChildren p).map f).Nodup := by
    refine List.Nodup.of_map EuclideanTile.label ?_
    rw [hmap]; exact nuWord_nodup p
  rw [htiles, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Each row sum of `omegaMatrixN` equals the tile count of the 1-supertile `ω(p)`. -/
theorem sum_omegaMatrixN_eq_tiles_card (p : Proto24) :
    ∑ j : Fin 24, omegaMatrixN (proto24EquivFin p) j =
      (omegaSub.rule (protoTile p)).tiles.card := by
  rw [sum_omegaMatrixN_proto, omegaSub_tiles_card]

private lemma count_nuSubst (w : List Proto24) (q : Proto24) :
    (nuSubst w).count q = ∑ r : Proto24, w.count r * (nuWord r).count q := by
  induction w with
  | nil => simp
  | cons p ws ih =>
    simp only [nuSubst_cons, List.count_append, List.count_cons, add_mul, Finset.sum_add_distrib,
      ih]
    have hite : ∀ r : Proto24,
        (if p == r then 1 else 0) * (nuWord r).count q =
          if r = p then (nuWord p).count q else 0 := fun r ↦ by
      by_cases hrp : r = p
      · subst hrp; simp
      · simp [beq_iff_eq, Ne.symm hrp, hrp]
    simp_rw [hite]; simp [Finset.sum_ite_eq', add_comm]

/-- Matrix powers `(omegaMatrixN ^ k)` count occurrences of `q` in the `k`-fold symbolic
substitution `ν^[k](p)`. -/
theorem count_iterate_nuSubst (k : ℕ) (p q : Proto24) :
    ((nuSubst^[k]) [p]).count q = (omegaMatrixN ^ k) (proto24EquivFin p) (proto24EquivFin q) := by
  induction k generalizing q with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.one_apply, List.count_cons,
      List.count_nil, zero_add, beq_iff_eq, proto24EquivFin.apply_eq_iff_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, Matrix.mul_apply, count_nuSubst]
    rw [← Equiv.sum_comp proto24EquivFin]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih r, omegaMatrixN_proto]

/-- Real-valued `24 × 24` substitution matrix `M_ω` of `ν` and `ω`. -/
noncomputable def omegaMatrix : Matrix (Fin 24) (Fin 24) ℝ := omegaMatrixN.map Nat.cast

/-- Definitional expansion of `omegaMatrix`. -/
theorem omegaMatrix_def : omegaMatrix = omegaMatrixN.map Nat.cast := by rfl

@[simp]
theorem omegaMatrix_apply (i j : Fin 24) : omegaMatrix i j = (omegaMatrixN i j : ℝ) := by rfl

attribute [irreducible] omegaMatrix

/-- Real matrix powers `(omegaMatrix ^ k)` agree entrywise with `(omegaMatrixN ^ k)` cast to `ℝ`. -/
theorem omegaMatrix_pow_apply (k : ℕ) (i j : Fin 24) :
    (omegaMatrix ^ k) i j = ((omegaMatrixN ^ k) i j : ℝ) := by
  have hpow : omegaMatrix ^ k = (omegaMatrixN ^ k).map Nat.cast := by
    induction k with
    | zero => ext a b; by_cases hab : a = b <;> simp [hab]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply, omegaMatrix_apply, Nat.cast_sum, Nat.cast_mul]
  rw [hpow, Matrix.map_apply]

/-- Every entry of `omegaMatrix` is nonnegative. -/
theorem omegaMatrix_nonneg : ∀ i j : Fin 24, 0 ≤ omegaMatrix i j := fun i j ↦ by
  rw [omegaMatrix_apply]; exact Nat.cast_nonneg _

/-! ### 3. Primitivity `omegaMatrix.IsPrimitive` via `(omegaMatrix ^ 8) > 0` -/

private structure Mask24 where
  (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 : Bool)
  deriving DecidableEq

private def Mask24.get (m : Mask24) (i : Fin 24) : Bool :=
  match i.1 with
  | 0 => m.b0   | 1 => m.b1   | 2 => m.b2   | 3 => m.b3   | 4 => m.b4   | 5 => m.b5
  | 6 => m.b6   | 7 => m.b7   | 8 => m.b8   | 9 => m.b9   | 10 => m.b10 | 11 => m.b11
  | 12 => m.b12 | 13 => m.b13 | 14 => m.b14 | 15 => m.b15 | 16 => m.b16 | 17 => m.b17
  | 18 => m.b18 | 19 => m.b19 | 20 => m.b20 | 21 => m.b21 | 22 => m.b22 | _ => m.b23

private def Mask24.unit (j : Fin 24) : Mask24 where
  b0 := decide (j.1 = 0);   b1 := decide (j.1 = 1);   b2 := decide (j.1 = 2)
  b3 := decide (j.1 = 3);   b4 := decide (j.1 = 4);   b5 := decide (j.1 = 5)
  b6 := decide (j.1 = 6);   b7 := decide (j.1 = 7);   b8 := decide (j.1 = 8)
  b9 := decide (j.1 = 9);   b10 := decide (j.1 = 10); b11 := decide (j.1 = 11)
  b12 := decide (j.1 = 12); b13 := decide (j.1 = 13); b14 := decide (j.1 = 14)
  b15 := decide (j.1 = 15); b16 := decide (j.1 = 16); b17 := decide (j.1 = 17)
  b18 := decide (j.1 = 18); b19 := decide (j.1 = 19); b20 := decide (j.1 = 20)
  b21 := decide (j.1 = 21); b22 := decide (j.1 = 22); b23 := decide (j.1 = 23)

private def Mask24.step (m : Mask24) : Mask24 where
  b0 := m.b15 || m.b4 || m.b11 || m.b18; b1 := m.b6 || m.b2 || m.b4 || m.b22
  b2 := m.b21 || m.b19 || m.b1 || m.b5;  b3 := m.b17 || m.b8 || m.b19 || m.b12
  b4 := m.b0 || m.b7;                    b5 := m.b6 || m.b2
  b6 := m.b1 || m.b5;                    b7 := m.b15 || m.b4
  b8 := m.b0;                            b9 := m.b1
  b10 := m.b2;                           b11 := m.b3
  b12 := m.b6 || m.b23 || m.b16 || m.b3; b13 := m.b10 || m.b16 || m.b14 || m.b18
  b14 := m.b17 || m.b13 || m.b7 || m.b9; b15 := m.b0 || m.b7 || m.b20 || m.b5
  b16 := m.b19 || m.b12;                 b17 := m.b14 || m.b18
  b18 := m.b17 || m.b13;                 b19 := m.b16 || m.b3
  b20 := m.b12;                          b21 := m.b13
  b22 := m.b14;                          b23 := m.b15

private def Mask24.allTrue (m : Mask24) : Bool :=
  m.b0 && m.b1 && m.b2 && m.b3 && m.b4 && m.b5 && m.b6 && m.b7 && m.b8 && m.b9 && m.b10 && m.b11 &&
  m.b12 && m.b13 && m.b14 && m.b15 && m.b16 && m.b17 && m.b18 && m.b19 && m.b20 && m.b21 &&
  m.b22 && m.b23

private lemma proto24EquivFin_eq (p : Proto24) :
    proto24EquivFin p = match p with
      | .A1p => 0  | .A2p => 1  | .A3p => 2  | .A4p => 3
      | .B1p => 4  | .B2p => 5  | .C1p => 6  | .C2p => 7
      | .D1p => 8  | .D2p => 9  | .D3p => 10 | .D4p => 11
      | .A1m => 12 | .A2m => 13 | .A3m => 14 | .A4m => 15
      | .B1m => 16 | .B2m => 17 | .C1m => 18 | .C2m => 19
      | .D1m => 20 | .D2m => 21 | .D3m => 22 | .D4m => 23 := by cases p <;> rfl

private lemma proto24EquivFin_symm_eq (i : Fin 24) :
    proto24EquivFin.symm i = match i.1 with
      | 0  => .A1p | 1  => .A2p | 2  => .A3p | 3  => .A4p
      | 4  => .B1p | 5  => .B2p | 6  => .C1p | 7  => .C2p
      | 8  => .D1p | 9  => .D2p | 10 => .D3p | 11 => .D4p
      | 12 => .A1m | 13 => .A2m | 14 => .A3m | 15 => .A4m
      | 16 => .B1m | 17 => .B2m | 18 => .C1m | 19 => .C2m
      | 20 => .D1m | 21 => .D2m | 22 => .D3m | _  => .D4m := by fin_cases i <;> rfl

private lemma mask24_get_of_allTrue {m : Mask24} (hm : m.allTrue = true) (i : Fin 24) :
    m.get i = true := by
  fin_cases i <;> simp_all [Mask24.allTrue, Mask24.get]

private lemma mask24_unit_get_eq {j i : Fin 24} (h : (Mask24.unit j).get i = true) : i = j := by
  fin_cases i <;>
    simp only [Mask24.get, Mask24.unit, decide_eq_true_eq] at h <;>
    exact Fin.ext h.symm

private lemma mask24_step_get_eq (m : Mask24) (i : Fin 24) :
    m.step.get i = (nuWord (proto24EquivFin.symm i)).any (fun p ↦ m.get (proto24EquivFin p)) := by
  fin_cases i <;>
    simp [Mask24.step, Mask24.get, proto24EquivFin_symm_eq, nuWord_eq, proto24EquivFin_eq,
      Bool.or_assoc]

private lemma mask24_step_sound {m : Mask24} {i : Fin 24} (hi : m.step.get i = true) :
    ∃ k : Fin 24, 0 < omegaMatrixN i k ∧ m.get k = true := by
  rw [mask24_step_get_eq, List.any_eq_true] at hi
  obtain ⟨p, hp, hmp⟩ := hi
  refine ⟨proto24EquivFin p, ?_, hmp⟩
  rw [omegaMatrixN_pos_iff, proto24EquivFin.symm_apply_apply]; exact hp

private lemma mask24_step_mulVec_pos {m : Mask24} {v : Fin 24 → ℕ}
    (hv : ∀ k : Fin 24, m.get k = true → 0 < v k) :
    ∀ i : Fin 24, m.step.get i = true → 0 < (omegaMatrixN *ᵥ v) i := by
  intro i hi
  obtain ⟨k, hik, hk⟩ := mask24_step_sound hi
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨k, Finset.mem_univ k, Nat.mul_pos hik (hv k hk)⟩

private lemma mask24_iterate_mulVec_pos (j : Fin 24) (t : ℕ) :
    ∀ i : Fin 24, ((Mask24.step^[t]) (Mask24.unit j)).get i = true →
      0 < ((omegaMatrixN ^ t) *ᵥ fun k ↦ if k = j then 1 else 0) i := by
  induction t with
  | zero => intro i hi; have hij := mask24_unit_get_eq hi; subst hij; simp
  | succ t ih =>
    intro i hi
    rw [Function.iterate_succ_apply'] at hi
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact mask24_step_mulVec_pos ih i hi

private lemma mask24_pow_eight_all :
    ∀ j : Fin 24, ((Mask24.step^[8]) (Mask24.unit j)).allTrue = true := by decide

/-- Every entry of `omegaMatrixN ^ 8` is strictly positive. -/
theorem omegaMatrixN_pow_pos_eight : ∀ i j : Fin 24, 0 < (omegaMatrixN ^ 8) i j := by
  intro i j
  have hget := mask24_get_of_allTrue (mask24_pow_eight_all j) i
  have hvec := mask24_iterate_mulVec_pos j 8 i hget
  have heq : ((omegaMatrixN ^ 8) *ᵥ fun k ↦ if k = j then 1 else 0) i = (omegaMatrixN ^ 8) i j := by
    simp [Matrix.mulVec, dotProduct]
  rwa [heq] at hvec

/-- Every prototile label appears in the `8`-fold symbolic substitution `ν^[8](p)` for every
`p : Proto24`. -/
theorem mem_iterate_nuSubst_eight (p q : Proto24) : q ∈ (nuSubst^[8]) [p] := by
  rw [← List.count_pos_iff, count_iterate_nuSubst]; exact omegaMatrixN_pow_pos_eight _ _

private lemma omegaMatrix_pow_pos_eight : ∀ i j : Fin 24, 0 < (omegaMatrix ^ 8) i j := by
  intro i j; rw [omegaMatrix_pow_apply, Nat.cast_pos]; exact omegaMatrixN_pow_pos_eight i j

/-- The `24 × 24` substitution matrix `omegaMatrix` is primitive (`omegaMatrix ^ 8 > 0`). -/
theorem omegaMatrix_isPrimitive : omegaMatrix.IsPrimitive :=
  ⟨omegaMatrix_nonneg, 8, by positivity, omegaMatrix_pow_pos_eight⟩

/-- The `24 × 24` substitution matrix `omegaMatrix` is irreducible. -/
theorem omegaMatrix_isIrreducible : omegaMatrix.IsIrreducible :=
  omegaMatrix_isPrimitive.isIrreducible

/-! ### 4. Perron–Frobenius eigenvalue `φ ^ 2` and positive tile-area eigenvector -/

/-- Exact tile area `fibWidth2 * fibHeight2` for each 2D color (`A ↦ φ²`, `B, C ↦ φ`, `D ↦ 1`). -/
noncomputable def fibArea : FibLabel2 → ℝ
  | .A => Real.goldenRatio ^ 2
  | .B | .C => Real.goldenRatio
  | .D => 1

@[simp] theorem fibArea_A : fibArea .A = Real.goldenRatio ^ 2 := by rfl
@[simp] theorem fibArea_B : fibArea .B = Real.goldenRatio := by rfl
@[simp] theorem fibArea_C : fibArea .C = Real.goldenRatio := by rfl
@[simp] theorem fibArea_D : fibArea .D = 1 := by rfl

/-- Geometric area formula `fibArea c = width(c) * height(c)`. -/
theorem fibArea_eq_width_mul_height (c : FibLabel2) :
    fibArea c = (fibWidth2G c).toReal * (fibHeight2G c).toReal := by
  cases c <;>
    simp only [fibArea_A, fibArea_B, fibArea_C, fibArea_D, fibWidth2G_A, fibWidth2G_B,
      fibWidth2G_C, fibWidth2G_D, fibHeight2G_A, fibHeight2G_B, fibHeight2G_C, fibHeight2G_D,
      GoldenCoord.toReal_phi, GoldenCoord.toReal_one, mul_one, one_mul, sq]

/-- Every tile color has strictly positive area. -/
theorem fibArea_pos (c : FibLabel2) : 0 < fibArea c := by
  cases c
  · exact pow_pos Real.goldenRatio_pos 2
  · exact Real.goldenRatio_pos
  · exact Real.goldenRatio_pos
  · exact zero_lt_one

/-- Positive right eigenvector `areaVec : Fin 24 → ℝ` giving the area of each decorated prototile
(`A_i^± ↦ φ²`, `B_i^± ↦ φ`, `C_i^± ↦ φ`, `D_i^± ↦ 1`). -/
noncomputable def areaVec : Fin 24 → ℝ := fun i ↦ fibArea (psiColor (proto24EquivFin.symm i))

/-- Definitional formula for `areaVec`. -/
theorem areaVec_def (i : Fin 24) :
    areaVec i = fibArea (psiColor (proto24EquivFin.symm i)) := by rfl

@[simp] theorem areaVec_proto (p : Proto24) :
    areaVec (proto24EquivFin p) = fibArea (psiColor p) := by simp [areaVec_def]

/-- Every component of `areaVec` is strictly positive. -/
theorem areaVec_pos : ∀ i : Fin 24, 0 < areaVec i := fun _ ↦ fibArea_pos _

private lemma psiColor_eq (p : Proto24) :
    psiColor p = match p with
      | .A1p | .A2p | .A3p | .A4p | .A1m | .A2m | .A3m | .A4m => .A
      | .B1p | .B2p | .B1m | .B2m => .B
      | .C1p | .C2p | .C1m | .C2m => .C
      | .D1p | .D2p | .D3p | .D4p | .D1m | .D2m | .D3m | .D4m => .D := by
  cases p <;> rfl

private lemma sum_count_mul_eq_map_sum {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (f : α → ℝ) :
    ∑ a : α, (l.count a : ℝ) * f a = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      List.map_cons, List.sum_cons]
    have hite : ∀ a : α,
        ((if x == a then 1 else 0 : ℕ) : ℝ) * f a = if a = x then f x else 0 := fun a ↦ by
      by_cases hax : a = x
      · subst hax; simp
      · simp [beq_iff_eq, Ne.symm hax, hax]
    simp_rw [hite]; simp [Finset.sum_ite_eq', add_comm]

/-- `areaVec` is a right eigenvector of `omegaMatrix` with eigenvalue `φ ^ 2`. -/
theorem omegaMatrix_mulVec_areaVec :
    omegaMatrix *ᵥ areaVec = (Real.goldenRatio ^ 2) • areaVec := by
  have hsq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
    simpa only [sq] using Real.goldenRatio_sq
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  set p := proto24EquivFin.symm i
  have hsum : (∑ j : Fin 24, omegaMatrix i j * areaVec j) =
      ∑ q : Proto24, ((nuWord p).count q : ℝ) * fibArea (psiColor q) := by
    refine Fintype.sum_equiv proto24EquivFin.symm _ _ fun j ↦ ?_
    simp [omegaMatrix_apply, omegaMatrixN_apply, areaVec_def, p]
  rw [hsum, sum_count_mul_eq_map_sum, areaVec_def]
  change ((nuWord p).map (fun q ↦ fibArea (psiColor q))).sum =
    Real.goldenRatio ^ 2 * fibArea (psiColor p)
  cases p <;>
    simp only [nuWord_eq, psiColor_eq, fibArea_A, fibArea_B, fibArea_C, fibArea_D,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    nlinarith [hsq]

/-- The Perron root of `omegaMatrix` is `φ ^ 2`. -/
theorem perronRoot_omegaMatrix : Matrix.perronRoot omegaMatrix = Real.goldenRatio ^ 2 :=
  Matrix.perronRoot_eq_of_isIrreducible_mulVec omegaMatrix_isIrreducible
    (sq_nonneg _) areaVec_pos omegaMatrix_mulVec_areaVec

/-- The spectral bound (spectral abscissa) of `omegaMatrix` is `φ ^ 2`. -/
theorem spectralBound_omegaMatrix : Matrix.spectralBound omegaMatrix = Real.goldenRatio ^ 2 := by
  rw [(Matrix.spectralBound_eq_perronRoot_of_nonneg omegaMatrix_nonneg).1, perronRoot_omegaMatrix]

/-- `φ ^ 2` is a strictly dominant eigenvalue of `omegaMatrix`. -/
theorem isDominantEigenvalue_omegaMatrix :
    Matrix.IsDominantEigenvalue omegaMatrix (Real.goldenRatio ^ 2) := by
  simpa [perronRoot_omegaMatrix] using
    Matrix.isDominantEigenvalue_perronRoot_of_nonneg omegaMatrix_nonneg

/-- Every complex eigenvalue `μ ≠ φ ^ 2` of `omegaMatrix` has modulus strictly smaller than `φ ^ 2`
(primitive Perron–Frobenius spectral gap). -/
theorem norm_lt_goldenRatio_sq_of_mem_spectrum {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (omegaMatrix.map Complex.ofReal))
    (hne : μ ≠ (Real.goldenRatio ^ 2 : ℂ)) : ‖μ‖ < Real.goldenRatio ^ 2 :=
  omegaMatrix_isPrimitive.norm_lt_of_mem_spectrum areaVec_pos omegaMatrix_mulVec_areaVec hμ
    (by simpa only [Complex.ofReal_pow] using hne)

/-- `φ ^ 2` is a simple root of `omegaMatrix.charpoly` (algebraic multiplicity `1`). -/
theorem rootMultiplicity_charpoly_omegaMatrix :
    omegaMatrix.charpoly.rootMultiplicity (Real.goldenRatio ^ 2) = 1 :=
  omegaMatrix_isIrreducible.rootMultiplicity_charpoly_eq_one areaVec_pos omegaMatrix_mulVec_areaVec

/-- `(φ ^ 2 : ℂ)` is a simple eigenvalue of `omegaMatrix`. -/
theorem isSimpleEigenvalue_omegaMatrix :
    Matrix.IsSimpleEigenvalue omegaMatrix (Real.goldenRatio ^ 2 : ℂ) := by
  rw [Matrix.isSimpleEigenvalue_iff, ← Complex.ofReal_pow, Matrix.rootMultiplicity_charpoly_ofReal]
  exact rootMultiplicity_charpoly_omegaMatrix

/-- Uniqueness of nonnegative eigenvectors of `omegaMatrix`: every nonzero nonnegative right
eigenvector has eigenvalue `φ ^ 2` and is a positive scalar multiple of `areaVec`. -/
theorem exists_pos_eq_smul_areaVec {w : Fin 24 → ℝ} {μ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) (hAw : omegaMatrix *ᵥ w = μ • w) :
    μ = Real.goldenRatio ^ 2 ∧ ∃ c : ℝ, 0 < c ∧ w = c • areaVec :=
  ⟨omegaMatrix_isIrreducible.eq_of_mulVec_eq_smul_of_nonneg areaVec_pos
      omegaMatrix_mulVec_areaVec hw hw0 hAw,
    omegaMatrix_isIrreducible.exists_pos_eq_smul_of_mulVec_eq_smul areaVec_pos
      omegaMatrix_mulVec_areaVec hw hw0 hAw⟩

/-- Every real `φ ^ 2`-eigenvector of `omegaMatrix` is a scalar multiple of `areaVec`. -/
theorem exists_eq_smul_areaVec {w : Fin 24 → ℝ}
    (hw : omegaMatrix *ᵥ w = (Real.goldenRatio ^ 2) • w) :
    ∃ c : ℝ, w = c • areaVec :=
  omegaMatrix_isIrreducible.exists_eq_smul_of_mulVec_eq_smul areaVec_pos
    omegaMatrix_mulVec_areaVec hw

end Papers.arxiv_2406_05583
