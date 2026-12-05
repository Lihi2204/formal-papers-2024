module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "Anarchy in the APSP:
   Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall", arXiv:2404.08173,
   https://arxiv.org/abs/2404.08173, DOI: https://doi.org/10.4230/LIPIcs.FUN.2024.19. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08173.ValleyReduction
import Mathlib.Data.Fintype.BigOperators

/-!
# Repaired Schur-Complement Divide-and-Conquer Theory for Valley Paths

This module provides the repaired exact divide-and-conquer theory replacing Algorithm 4
(`alg:complete`, `main.tex:736-767`) in Section 5.2 of Jaehyun Koo, *Anarchy in the APSP:
Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall* (`arXiv:2404.08173`).

Rather than iterating `APSP(DescendingValley) ⊙ APSP(AscendingValley)` (which is refuted by
`paperAlg4_counterexample` in `ValleyReduction.lean`), we compute `IsLowerPrefixDist H D` on
`H = sqGraph W`: for every `j ≤ i`, `D i j` is the minimum weight of a walk in `H` from `i` to
`j` whose interior vertices are strictly less than `i`. On a `2^(k+1) × 2^(k+1)` matrix `H`,
eliminating the lower half `L = {0, ..., 2^k - 1}` via the tropical Schur complement
`H'_R = blockRR H + (blockRL H * APSP(blockLL H)) * blockLR H` yields an exact block recursion.
Multiplying `D * H` and masking to `i ≤ j` then recovers all minimum valley paths in `G^2`
(= minimum proper paths in `G`), and multiplying by `APSP(upperStrict W)` gives the exact upper
triangle of `ijkMatrix W`.

## Main definitions

* `IsLowerPrefixDist`: specification of lower-prefix shortest-walk distances.
* `inlEmb`, `inrEmb`, `blockLL`, `blockLR`, `blockRL`, `blockRR`, `assembleBlocks`: power-of-two
  block decomposition primitives.
* `padMatrix`, `unpadMatrix`, `maskUpper`, `upperStrict`: padding and triangular masking operators.

## Main results

* `isLowerPrefixDist_one`, `noNegCycle_blockLL`, `noNegCycle_schur`, `isLowerPrefixDist_block`:
  exactness of the Schur-complement block recursion.
* `noNegCycle_padMatrix`, `isLowerPrefixDist_unpad`: padding invariance.
* `isGLB_valley_of_lowerPrefixDist`, `upperAnswer_eq_ijkMatrix`: exactness of the upper-triangle
  output `maskUpper (D * sqGraph W) * APSP(upperStrict W)` against `ijkMatrix W`.
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Papers.arxiv_2404_08173

/-! ### Lower-prefix distances and power-of-two blocks -/

/-- `IsLowerPrefixDist H D` specifies that `D i j = 0` (`∞`) for `i < j`, and for `j ≤ i`,
`D i j` is the greatest lower bound of weights of walks in `H` from `i` to `j` whose interior
vertices are all strictly less than `i`. -/
@[expose] def IsLowerPrefixDist {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (H D : Matrix (Fin n) (Fin n) (MinTropical R)) : Prop :=
  ∀ i j : Fin n,
    (i < j → D i j = 0) ∧
    (j ≤ i → IsGLB {x | ∃ l : List (Fin n), l.getLastD i = j ∧
      (∀ v ∈ l.dropLast, v < i) ∧ walkWeight H i l = x} (D i j))

theorem IsLowerPrefixDist.unique {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {H D₁ D₂ : Matrix (Fin n) (Fin n) (MinTropical R)}
    (h₁ : IsLowerPrefixDist H D₁) (h₂ : IsLowerPrefixDist H D₂) : D₁ = D₂ := by
  ext i j
  rcases lt_or_ge i j with hlt | hle
  · rw [(h₁ i j).1 hlt, (h₂ i j).1 hlt]
  · exact ((h₁ i j).2 hle).unique ((h₂ i j).2 hle)

/-- Under `NoNegCycle H`, `IsLowerPrefixDist H D` has `D i i = 1` on the diagonal. -/
theorem IsLowerPrefixDist.diag_eq_one {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {H D : Matrix (Fin n) (Fin n) (MinTropical R)} (hH : NoNegCycle H)
    (hD : IsLowerPrefixDist H D) (i : Fin n) : D i i = 1 := by
  apply le_antisymm
  · exact ((hD i i).2 le_rfl).1 ⟨[], rfl, by simp, rfl⟩
  · exact ((hD i i).2 le_rfl).2 fun _ ⟨l, hl, _, hw⟩ => hw ▸ hH i l hl

/-- Lower-half embedding `Fin (2^k) ↪ Fin (2^(k+1))`. -/
@[expose] def inlEmb (k : ℕ) (a : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨a.val, by rw [pow_succ]; omega⟩

/-- Upper-half embedding `Fin (2^k) ↪ Fin (2^(k+1))`. -/
@[expose] def inrEmb (k : ℕ) (b : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + b.val, by rw [pow_succ]; omega⟩

/-- Left-left `2^k × 2^k` block of a `2^(k+1) × 2^(k+1)` matrix. -/
@[expose] def blockLL {α : Type*} {k : ℕ}
    (H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) α) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α :=
  Matrix.of fun a b => H (inlEmb k a) (inlEmb k b)

/-- Left-right `2^k × 2^k` block. -/
@[expose] def blockLR {α : Type*} {k : ℕ}
    (H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) α) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α :=
  Matrix.of fun a b => H (inlEmb k a) (inrEmb k b)

/-- Right-left `2^k × 2^k` block. -/
@[expose] def blockRL {α : Type*} {k : ℕ}
    (H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) α) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α :=
  Matrix.of fun a b => H (inrEmb k a) (inlEmb k b)

/-- Right-right `2^k × 2^k` block. -/
@[expose] def blockRR {α : Type*} {k : ℕ}
    (H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) α) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α :=
  Matrix.of fun a b => H (inrEmb k a) (inrEmb k b)

/-- Reassemble a `2^(k+1) × 2^(k+1)` matrix from its four `2^k × 2^k` blocks. -/
@[expose] def assembleBlocks {α : Type*} {k : ℕ}
    (LL LR RL RR : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) α :=
  Matrix.of fun i j =>
    if hi : i.val < 2 ^ k then
      if hj : j.val < 2 ^ k then LL ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else LR ⟨i.val, hi⟩
        ⟨j.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := j.isLt; omega⟩
    else
      if hj : j.val < 2 ^ k then
        RL ⟨i.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := i.isLt; omega⟩ ⟨j.val, hj⟩
      else
        RR ⟨i.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := i.isLt; omega⟩
          ⟨j.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := j.isLt; omega⟩

/-- Base case `k = 0`: on `Fin (2^0) = Fin 1`, the identity matrix satisfies
`IsLowerPrefixDist`. -/
theorem isLowerPrefixDist_one {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {H : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) (MinTropical R)} (hH : NoNegCycle H) :
    IsLowerPrefixDist H 1 := by
  intro i j
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst hi; subst hj
  refine ⟨fun h => absurd h (lt_irrefl _), fun _ => ⟨?_, fun b hb => ?_⟩⟩
  · rintro _ ⟨l, hl, _, rfl⟩
    simpa using hH 0 l hl
  · simpa using hb ⟨[], rfl, by simp, rfl⟩

/-- `blockLL H` inherits `NoNegCycle` from `H`. -/
theorem noNegCycle_blockLL {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {k : ℕ}
    {H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (MinTropical R)} (hH : NoNegCycle H) :
    NoNegCycle (blockLL H) := by
  intro a l hl
  have hw : walkWeight (blockLL H) a l = walkWeight H (inlEmb k a) (l.map (inlEmb k)) :=
    walkWeight_submatrix H (inlEmb k) a l
  rw [hw]
  exact hH (inlEmb k a) (l.map (inlEmb k)) (by rw [List.getLastD_map, hl])

/-! ### Private walk-realization helpers for Schur-complement proofs -/

/-- Every finite entry of a shortest-distance matrix is attained by a walk. -/
private theorem exists_walk_of_isShortestDistances {R : Type*}
    [LinearOrderedAddCommMonoidWithTop R] {m : ℕ}
    {M D : Matrix (Fin m) (Fin m) (MinTropical R)} (hM : NoNegCycle M)
    (hD : IsShortestDistances M D) (i j : Fin m) :
    D i j = 0 ∨ ∃ l : List (Fin m), l.getLastD i = j ∧ walkWeight M i l = D i j := by
  rw [hD.unique (isShortestDistances_kijMatrix hM)]
  rcases exists_realized_walk_of_runSeq M (kijSeq m) i j with h0 | ⟨l, hl, _, hw⟩
  · exact Or.inl h0
  · exact Or.inr ⟨l, hl, hw⟩

/-- Every walk realized by `kijSeqPrefix m i.val` has all interior vertices `< i`. -/
private theorem interior_lt_of_realized_kijSeqPrefix {m : ℕ} {i a : Fin m} {l : List (Fin m)}
    (hr : Realized (kijSeqPrefix m i.val) a l) : ∀ v ∈ l.dropLast, v < i := by
  have hgen : ∀ {T : List (Fin m × Fin m × Fin m)} {x : Fin m} {xs : List (Fin m)},
      Realized T x xs → (∀ t ∈ T, (t.2.2 : ℕ) < i.val) → ∀ v ∈ xs.dropLast, v < i := by
    intro T x xs hreal hT
    induction hreal with
    | short _ _ xs hlen =>
      intro v hv
      cases xs with
      | nil => simp at hv
      | cons _ rest =>
        cases rest with
        | nil => simp at hv
        | cons _ _ => simp at hlen
    | @split T x l₁ l₂ d hd hl₁ hl₂ htd _ _ ih₁ ih₂ =>
      have hT' : ∀ t ∈ T.take d, (t.2.2 : ℕ) < i.val :=
        fun t ht => hT t (List.mem_of_mem_take ht)
      have hkd : l₁.getLastD x < i := by
        have := hT T[d] (List.getElem_mem hd)
        rwa [htd] at this
      intro v hv
      rw [List.dropLast_append_of_ne_nil hl₂] at hv
      rcases List.mem_append.mp hv with hv₁ | hv₂
      · rcases l₁.eq_nil_or_concat with rfl | ⟨pref, b, rfl⟩
        · exact absurd rfl hl₁
        · rw [List.concat_eq_append, List.mem_append] at hv₁
          rcases hv₁ with hvp | hvb
          · exact ih₁ hT' v (by
              rw [List.concat_eq_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_singleton, List.append_nil]
              exact hvp)
          · simp only [List.mem_singleton] at hvb
            simpa [List.concat_eq_append, hvb] using hkd
      · exact ih₂ hT' v hv₂
  apply hgen hr
  exact fun _ hx => mem_kijSeqPrefix_snd_lt hx

/-- Every finite entry of `P = blockRL H * A_LL` is attained by a walk in `H` from `inrEmb k r`
to `inlEmb k a` whose interior vertices all lie in `L` (`< 2^k`). -/
private theorem exists_walk_of_P {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {k : ℕ}
    {H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (MinTropical R)} (hH : NoNegCycle H)
    {A_LL : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)}
    (hA : IsShortestDistances (blockLL H) A_LL) (r a : Fin (2 ^ k)) :
    (blockRL H * A_LL) r a = 0 ∨
      ∃ xs : List (Fin (2 ^ (k + 1))), xs.getLastD (inrEmb k r) = inlEmb k a ∧
        (∀ v ∈ xs.dropLast, v.val < 2 ^ k) ∧
        walkWeight H (inrEmb k r) xs = (blockRL H * A_LL) r a := by
  rw [Matrix.mul_apply]
  obtain ⟨c, _, hc⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨a⟩)
    (fun c => blockRL H r c * A_LL c a)
  rw [hc]
  rcases exists_walk_of_isShortestDistances (noNegCycle_blockLL hH) hA c a with
    h0 | ⟨ls, hls, hws⟩
  · exact Or.inl (by rw [h0, mul_zero])
  · right
    refine ⟨inlEmb k c :: ls.map (inlEmb k), ?_, ?_, ?_⟩
    · rw [List.getLastD_cons, List.getLastD_map, hls]
    · intro v hv
      have hmem := List.dropLast_subset _ hv
      rcases List.mem_cons.mp hmem with rfl | hmap
      · exact c.isLt
      · rcases List.mem_map.mp hmap with ⟨u, _, rfl⟩
        exact u.isLt
    · rw [walkWeight_cons, ← walkWeight_submatrix H (inlEmb k) c ls]
      exact congrArg (blockRL H r c * ·) hws

/-- Every finite entry of the Schur complement `H'_R = blockRR H + (blockRL H * A_LL) * blockLR H`
is attained by a walk in `H` between `inrEmb k r₁` and `inrEmb k r₂` whose interior vertices all
lie in `L` (`< 2^k`). -/
private theorem exists_walk_of_schur {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {k : ℕ}
    {H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (MinTropical R)} (hH : NoNegCycle H)
    {A_LL : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)}
    (hA : IsShortestDistances (blockLL H) A_LL) (r₁ r₂ : Fin (2 ^ k)) :
    (blockRR H + (blockRL H * A_LL) * blockLR H) r₁ r₂ = 0 ∨
      ∃ xs : List (Fin (2 ^ (k + 1))), xs.getLastD (inrEmb k r₁) = inrEmb k r₂ ∧
        (∀ v ∈ xs.dropLast, v.val < 2 ^ k) ∧
        walkWeight H (inrEmb k r₁) xs =
          (blockRR H + (blockRL H * A_LL) * blockLR H) r₁ r₂ := by
  rw [Matrix.add_apply]
  rcases add_eq_or (blockRR H r₁ r₂) (((blockRL H * A_LL) * blockLR H) r₁ r₂) with h1 | h2
  · rw [h1]
    exact Or.inr ⟨[inrEmb k r₂], rfl, by simp, by simp [blockRR]⟩
  · rw [h2, Matrix.mul_apply]
    obtain ⟨c, _, hc⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨r₁⟩)
      (fun c => (blockRL H * A_LL) r₁ c * blockLR H c r₂)
    rw [hc]
    rcases exists_walk_of_P hH hA r₁ c with h0 | ⟨xs, hxs_last, hxs_lt, hxs_wt⟩
    · exact Or.inl (by rw [h0, zero_mul])
    · right
      refine ⟨xs ++ [inrEmb k r₂], by simp, ?_, ?_⟩
      · intro v hv
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.append_nil] at hv
        rcases xs.eq_nil_or_concat with rfl | ⟨m, b, rfl⟩
        · simp at hv
        · rw [List.concat_eq_append] at hv hxs_last hxs_lt
          rcases List.mem_append.mp hv with hvm | hvb
          · exact hxs_lt v (by
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
                List.append_nil]
              exact hvm)
          · simp only [List.mem_singleton] at hvb
            rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hxs_last
            rw [hvb, hxs_last]
            exact c.isLt
      · rw [walkWeight_append, hxs_last, hxs_wt, walkWeight_cons, walkWeight_nil, mul_one]
        rfl

/-- Expand a finite-weight walk in the Schur complement `H'` whose interior vertices are `< bound`
to a walk in `H` of the exact same weight whose interior vertices are `< inrEmb k bound`. -/
private theorem expand_schur_walk {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {k : ℕ}
    {H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (MinTropical R)} (hH : NoNegCycle H)
    {A_LL : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)}
    (hA : IsShortestDistances (blockLL H) A_LL) (bound : Fin (2 ^ k)) :
    ∀ (s : Fin (2 ^ k)) (ys : List (Fin (2 ^ k))),
      (∀ v ∈ ys.dropLast, v < bound) →
      walkWeight (blockRR H + (blockRL H * A_LL) * blockLR H) s ys ≠ 0 →
      ∃ xs : List (Fin (2 ^ (k + 1))), xs.getLastD (inrEmb k s) = inrEmb k (ys.getLastD s) ∧
        (∀ v ∈ xs.dropLast, v < inrEmb k bound) ∧
        walkWeight H (inrEmb k s) xs =
          walkWeight (blockRR H + (blockRL H * A_LL) * blockLR H) s ys := by
  intro s ys
  induction ys generalizing s with
  | nil => intro _ _; exact ⟨[], rfl, by simp, rfl⟩
  | cons y yt ihy =>
    intro hylt hyne
    rw [walkWeight_cons] at hyne
    rcases exists_walk_of_schur hH hA s y with h0 | ⟨e, helast, helt, hewt⟩
    · exact absurd (by rw [h0, zero_mul]) hyne
    cases yt with
    | nil =>
      refine ⟨e, by simpa using helast, ?_, ?_⟩
      · intro v hv
        exact Fin.mk_lt_mk.mpr (by have := helt v hv; omega)
      · rw [walkWeight_cons, walkWeight_nil, mul_one, hewt]
    | cons y2 yt' =>
      have hy_lt : y < bound := hylt y (by simp)
      obtain ⟨xs', hxs'_last, hxs'_lt, hxs'_wt⟩ :=
        ihy y (fun v hv => hylt v (by
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y2 yt')]
          exact List.mem_cons_of_mem _ hv)) (fun h => hyne (by rw [h, mul_zero]))
      refine ⟨e ++ xs', by
          rw [List.getLastD_append, helast, hxs'_last]
          simp only [List.getLastD_cons],
        ?_, ?_⟩
      · intro v hv
        cases xs' with
        | nil =>
          rw [List.append_nil] at hv
          exact Fin.mk_lt_mk.mpr (by have := helt v hv; omega)
        | cons z zs =>
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil z zs)] at hv
          rcases List.mem_append.mp hv with hve | hvx
          · rcases e.eq_nil_or_concat with rfl | ⟨em, eb, rfl⟩
            · simp at hve
            · rw [List.concat_eq_append] at hve helast helt
              rcases List.mem_append.mp hve with hvm | hvb
              · exact Fin.mk_lt_mk.mpr (by
                  have := helt v (by
                    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                      List.dropLast_singleton, List.append_nil]
                    exact hvm)
                  omega)
              · simp only [List.mem_singleton] at hvb
                rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at helast
                rw [hvb, helast]
                exact Fin.mk_lt_mk.mpr (by omega)
          · exact hxs'_lt v hvx
      · rw [walkWeight_append, helast, hewt, hxs'_wt, ← walkWeight_cons]

/-- The Schur complement `H'_R = blockRR H + (blockRL H * A_LL) * blockLR H` has no negative
cycles. -/
theorem noNegCycle_schur {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {k : ℕ}
    {H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (MinTropical R)} (hH : NoNegCycle H)
    {A_LL : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)}
    (hA : IsShortestDistances (blockLL H) A_LL) :
    NoNegCycle (blockRR H + (blockRL H * A_LL) * blockLR H) := by
  set H' := blockRR H + (blockRL H * A_LL) * blockLR H
  have expand : ∀ (r : Fin (2 ^ k)) (ls : List (Fin (2 ^ k))),
      walkWeight H' r ls = 0 ∨
        ∃ xs : List (Fin (2 ^ (k + 1))), xs.getLastD (inrEmb k r) = inrEmb k (ls.getLastD r) ∧
          walkWeight H (inrEmb k r) xs = walkWeight H' r ls := by
    intro r ls
    induction ls generalizing r with
    | nil => exact Or.inr ⟨[], rfl, rfl⟩
    | cons v t ih =>
      rw [walkWeight_cons, List.getLastD_cons]
      rcases exists_walk_of_schur hH hA r v with h0 | ⟨xs₁, hlast₁, _, hw₁⟩
      · exact Or.inl (by dsimp only [H']; rw [h0, zero_mul])
      rcases ih v with h0' | ⟨xs₂, hlast₂, hw₂⟩
      · exact Or.inl (by rw [h0', mul_zero])
      exact Or.inr ⟨xs₁ ++ xs₂, by rw [List.getLastD_append, hlast₁, hlast₂],
        by rw [walkWeight_append, hlast₁, hw₁, hw₂]⟩
  intro r ls hls
  rcases expand r ls with h0 | ⟨xs, hlast, hwt⟩
  · exact h0 ▸ le_zero 1
  · exact hwt ▸ hH (inrEmb k r) xs (hlast.trans (congrArg (inrEmb k) hls))

/-- Every finite entry of `D` satisfying `IsLowerPrefixDist M D` is attained by a valid walk. -/
private theorem exists_walk_of_isLowerPrefixDist {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {m : ℕ} {M D : Matrix (Fin m) (Fin m) (MinTropical R)} (hM : NoNegCycle M)
    (hD : IsLowerPrefixDist M D) {i j : Fin m} (hji : j ≤ i) :
    D i j = 0 ∨ ∃ l : List (Fin m), l.getLastD i = j ∧ (∀ v ∈ l.dropLast, v < i) ∧
      walkWeight M i l = D i j := by
  have hkij : IsGLB {x | ∃ l : List (Fin m), l.getLastD i = j ∧ (∀ v ∈ l.dropLast, v < i) ∧
      walkWeight M i l = x} (runSeq M (kijSeqPrefix m i.val) i j) := by
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨l, hl, hlt, rfl⟩
      have hshort : ∃ l' : List (Fin m), (i :: l').Nodup ∧ l'.getLastD i = j ∧
          (∀ v ∈ l'.dropLast, v < i) ∧ walkWeight M i l' ≤ walkWeight M i l := by
        induction hn : l.length using Nat.strong_induction_on generalizing l with
        | _ s ih =>
          by_cases hnd : (i :: l).Nodup
          · exact ⟨l, hnd, hl, hlt, le_rfl⟩
          · have hcut : ∃ (u : Fin m) (p c s : List (Fin m)),
                l = p ++ c ++ s ∧ p.getLastD i = u ∧ c ≠ [] ∧ c.getLastD u = u := by
              clear ih hlt hl hn hji
              induction l generalizing i with
              | nil => exact absurd (List.nodup_singleton i) hnd
              | cons v t iht =>
                rw [List.nodup_cons] at hnd
                by_cases hi : i ∈ v :: t
                · obtain ⟨a, b, hab⟩ := List.append_of_mem hi
                  exact ⟨i, [], a ++ [i], b, by simp [hab], rfl, by simp, by simp⟩
                · obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ :=
                    iht (i := v) (fun h => hnd ⟨hi, h⟩)
                  exact ⟨u, v :: p, c, s, rfl, by rw [List.getLastD_cons, hp], hc, hcu⟩
            obtain ⟨u, p, c, s, rfl, hp, hc, hcu⟩ := hcut
            have hcpos : 0 < c.length := List.length_pos_iff.mpr hc
            have hlast' : (p ++ s).getLastD i = j := by
              rw [List.getLastD_append, List.getLastD_append, hp, hcu] at hl
              rw [List.getLastD_append, hp, hl]
            have hlt' : ∀ v ∈ (p ++ s).dropLast, v < i := by
              intro v hv
              apply hlt v
              cases s with
              | nil =>
                simp only [List.append_nil] at hv ⊢
                rw [List.dropLast_append_of_ne_nil hc]
                exact List.mem_append_left _ (List.dropLast_subset _ hv)
              | cons a t =>
                rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil a t)] at hv ⊢
                rcases List.mem_append.mp hv with hvp | hvs
                · exact List.mem_append_left _ (List.mem_append_left _ hvp)
                · exact List.mem_append_right _ hvs
            obtain ⟨l', hnd', hl', hlt'', hw'⟩ :=
              ih (p ++ s).length (by simp only [List.length_append] at hn ⊢; omega)
                (p ++ s) hlast' hlt' rfl
            refine ⟨l', hnd', hl', hlt'', hw'.trans ?_⟩
            have hwt_split : walkWeight M i (p ++ c ++ s) =
                walkWeight M i (p ++ s) * walkWeight M u c := by
              rw [walkWeight_append, walkWeight_append, List.getLastD_append, hp, hcu,
                walkWeight_append, hp]
              exact mul_right_comm _ _ _
            rw [hwt_split]
            exact le_mul_of_one_le_right' (hM u c hcu)
      obtain ⟨l', hnd', hl', hlt', hw'⟩ := hshort
      have hr' : Realized (kijSeqPrefix m i.val) i l' :=
        (realized_kijSeqPrefix_iff i.isLt.le hnd').mpr fun v hv => hlt' v hv
      exact (hl' ▸ runSeq_le_walkWeight_of_realized hM hr').trans hw'
    · rcases exists_realized_walk_of_runSeq M (kijSeqPrefix m i.val) i j with
        h0 | ⟨l, hl, hr, hw⟩
      · exact h0 ▸ le_zero b
      · exact hw ▸ hb ⟨l, hl, interior_lt_of_realized_kijSeqPrefix hr, rfl⟩
  have heq : D i j = runSeq M (kijSeqPrefix m i.val) i j := ((hD i j).2 hji).unique hkij
  rw [heq]
  rcases exists_realized_walk_of_runSeq M (kijSeqPrefix m i.val) i j with h0 | ⟨l, hl, hr, hw⟩
  · exact Or.inl h0
  · exact Or.inr ⟨l, hl, interior_lt_of_realized_kijSeqPrefix hr, hw⟩

/-- Compress a walk in `H` between `inrEmb k r₁` and `inrEmb k r₂` with all interior vertices
`< inrEmb k bound` into a walk in the Schur complement `H'` with all interior vertices `< bound`. -/
private theorem compress_RR_walk {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {k : ℕ}
    {H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (MinTropical R)}
    {A_LL : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)}
    (hA : IsShortestDistances (blockLL H) A_LL)
    (bound : Fin (2 ^ k)) (r₁ : Fin (2 ^ k)) (xs : List (Fin (2 ^ (k + 1)))) :
    (∀ v ∈ xs.dropLast, v < inrEmb k bound) →
    ∀ (r₂ : Fin (2 ^ k)), xs.getLastD (inrEmb k r₁) = inrEmb k r₂ →
      ∃ ls : List (Fin (2 ^ k)), ls.getLastD r₁ = r₂ ∧ (∀ u ∈ ls.dropLast, u < bound) ∧
        walkWeight (blockRR H + (blockRL H * A_LL) * blockLR H) r₁ ls ≤
          walkWeight H (inrEmb k r₁) xs := by
  set H' := blockRR H + (blockRL H * A_LL) * blockLR H
  set P := blockRL H * A_LL
  induction hn : xs.length using Nat.strong_induction_on generalizing r₁ xs with
  | _ m ih =>
    intro hlt r₂ hlast
    cases xs with
    | nil =>
      rw [List.getLastD_nil] at hlast
      have hr : r₁ = r₂ := Fin.ext (by
        have := congrArg Fin.val hlast
        simp only [inrEmb] at this
        omega)
      subst hr
      exact ⟨[], rfl, by simp, le_rfl⟩
    | cons v t =>
      by_cases hv : v.val < 2 ^ k
      · have hex_R : ∃ (lpart : List (Fin (2 ^ k))) (u : Fin (2 ^ k))
            (rest : List (Fin (2 ^ (k + 1)))),
            v :: t = lpart.map (inlEmb k) ++ inrEmb k u :: rest ∧ lpart ≠ [] := by
          have hfind : ∀ (ys : List (Fin (2 ^ (k + 1)))),
              ys ≠ [] → 2 ^ k ≤ (ys.getLastD (inrEmb k r₁)).val →
              ∃ (lp : List (Fin (2 ^ k))) (u : Fin (2 ^ k)) (rest : List (Fin (2 ^ (k + 1)))),
                ys = lp.map (inlEmb k) ++ inrEmb k u :: rest := by
            intro ys
            induction ys with
            | nil => intro hne; exact absurd rfl hne
            | cons a as iha =>
              intro _ ha_last
              by_cases ha : a.val < 2 ^ k
              · cases as with
                | nil =>
                  rw [List.getLastD_cons, List.getLastD_nil] at ha_last
                  omega
                | cons b bs =>
                  rw [List.getLastD_cons, List.getLastD_cons] at ha_last
                  have hb_last : 2 ^ k ≤ ((b :: bs).getLastD (inrEmb k r₁)).val := by
                    simpa only [List.getLastD_cons] using ha_last
                  obtain ⟨lp, u, rest, heq⟩ := iha (List.cons_ne_nil b bs) hb_last
                  refine ⟨⟨a.val, ha⟩ :: lp, u, rest, ?_⟩
                  rw [heq]
                  rfl
              · refine ⟨[],
                  ⟨a.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := a.isLt; omega⟩, as, ?_⟩
                simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true]
                ext
                simp only [inrEmb]
                omega
          have hlast_ge : 2 ^ k ≤ ((v :: t).getLastD (inrEmb k r₁)).val := by
            rw [hlast]; simp [inrEmb]
          obtain ⟨lp, u, rest, heq⟩ := hfind (v :: t) (List.cons_ne_nil v t) hlast_ge
          have hlp_ne : lp ≠ [] := by
            rintro rfl
            simp only [List.map_nil, List.nil_append, List.cons.injEq] at heq
            have := congrArg Fin.val heq.1
            simp only [inrEmb] at this
            omega
          exact ⟨lp, u, rest, heq, hlp_ne⟩
        obtain ⟨lp, u, rest, heq, hlp_ne⟩ := hex_R
        cases lp with
        | nil => exact absurd rfl hlp_ne
        | cons a ltail =>
          set last_l := ltail.getLastD a
          have hstep_wt : H' r₁ u ≤
              walkWeight H (inrEmb k r₁) ((a :: ltail).map (inlEmb k) ++ [inrEmb k u]) := by
            rw [walkWeight_append, List.map_cons, walkWeight_cons,
              ← walkWeight_submatrix H (inlEmb k) a ltail, List.getLastD_cons, List.getLastD_map,
              walkWeight_cons, walkWeight_nil, mul_one]
            have hA_le : A_LL a last_l ≤ walkWeight (blockLL H) a ltail :=
              (hA a last_l).1 ⟨ltail, rfl, rfl⟩
            have hP_le : P r₁ last_l ≤ blockRL H r₁ a * A_LL a last_l := by
              dsimp only [P]
              rw [Matrix.mul_apply]
              exact sum_le_of_mem _ (Finset.mem_univ a)
            have hQ_le : (P * blockLR H) r₁ u ≤ P r₁ last_l * blockLR H last_l u := by
              rw [Matrix.mul_apply]
              exact sum_le_of_mem _ (Finset.mem_univ last_l)
            have hH'_le : H' r₁ u ≤ (P * blockLR H) r₁ u := by
              dsimp only [H', P]
              rw [Matrix.add_apply]; exact add_le_right _ _
            calc H' r₁ u ≤ (P * blockLR H) r₁ u := hH'_le
              _ ≤ P r₁ last_l * blockLR H last_l u := hQ_le
              _ ≤ (blockRL H r₁ a * A_LL a last_l) * blockLR H last_l u :=
                  mul_le_mul' hP_le le_rfl
              _ ≤ (blockRL H r₁ a * walkWeight (blockLL H) a ltail) * blockLR H last_l u :=
                  mul_le_mul' (mul_le_mul' le_rfl hA_le) le_rfl
              _ = H (inrEmb k r₁) (inlEmb k a) * walkWeight (blockLL H) a ltail *
                    H (inlEmb k last_l) (inrEmb k u) := rfl
          have hrest_last : rest.getLastD (inrEmb k u) = inrEmb k r₂ := by
            rw [heq, List.getLastD_append, List.getLastD_cons] at hlast
            exact hlast
          cases rest with
          | nil =>
            rw [List.getLastD_nil] at hrest_last
            have hu_eq : u = r₂ := Fin.ext (by
              have := congrArg Fin.val hrest_last; simp only [inrEmb] at this; omega)
            subst hu_eq
            refine ⟨[u], rfl, by simp, ?_⟩
            rw [heq, walkWeight_cons, walkWeight_nil, mul_one]
            exact hstep_wt
          | cons b bs =>
            have hu_mem : inrEmb k u ∈ (v :: t).dropLast := by
              rw [heq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
              exact List.mem_append_right _ List.mem_cons_self
            have hu_lt : u < bound := by
              have := hlt (inrEmb k u) hu_mem
              change (2 ^ k + u.val) < (2 ^ k + bound.val) at this
              exact Fin.mk_lt_mk.mpr (by omega)
            have hrest_len : (b :: bs).length < m := by
              rw [← hn, heq]
              simp only [List.length_append, List.length_map, List.length_cons]
              omega
            have hrest_lt : ∀ w ∈ (b :: bs).dropLast, w < inrEmb k bound := by
              intro w hw
              apply hlt w
              rw [heq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
            obtain ⟨ls', hls'_last, hls'_lt, hls'_wt⟩ :=
              ih (b :: bs).length hrest_len u (b :: bs) rfl hrest_lt r₂ hrest_last
            refine ⟨u :: ls', by rw [List.getLastD_cons, hls'_last], ?_, ?_⟩
            · intro w hw
              cases ls' with
              | nil => simp at hw
              | cons z zs =>
                rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z zs)] at hw
                rcases List.mem_cons.mp hw with rfl | hwz
                · exact hu_lt
                · exact hls'_lt w hwz
            · have hsplit_walk :
                  v :: t = ((a :: ltail).map (inlEmb k) ++ [inrEmb k u]) ++ (b :: bs) := by
                rw [heq]; simp
              rw [hsplit_walk, walkWeight_append, List.getLastD_append, List.getLastD_cons,
                List.getLastD_nil, walkWeight_cons]
              exact mul_le_mul' hstep_wt hls'_wt
      · have hu_ex : ∃ u : Fin (2 ^ k), v = inrEmb k u :=
          ⟨⟨v.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := v.isLt; omega⟩,
            by ext; simp only [inrEmb]; omega⟩
        obtain ⟨u, rfl⟩ := hu_ex
        have hstep_wt : H' r₁ u ≤ H (inrEmb k r₁) (inrEmb k u) := by
          dsimp only [H']
          rw [Matrix.add_apply]; exact add_le_left _ _
        cases t with
        | nil =>
          rw [List.getLastD_cons, List.getLastD_nil] at hlast
          have hu_eq : u = r₂ := Fin.ext (by
            have := congrArg Fin.val hlast; simp only [inrEmb] at this; omega)
          subst hu_eq
          refine ⟨[u], rfl, by simp, ?_⟩
          simpa [walkWeight_cons, walkWeight_nil] using hstep_wt
        | cons b bs =>
          have hu_lt : u < bound := by
            have := hlt (inrEmb k u) (by simp)
            change (2 ^ k + u.val) < (2 ^ k + bound.val) at this
            exact Fin.mk_lt_mk.mpr (by omega)
          have ht_lt : ∀ w ∈ (b :: bs).dropLast, w < inrEmb k bound := fun w hw =>
            hlt w (by
              rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
              exact List.mem_cons_of_mem _ hw)
          have ht_last : (b :: bs).getLastD (inrEmb k u) = inrEmb k r₂ := by
            rw [List.getLastD_cons] at hlast
            exact hlast
          obtain ⟨ls', hls'_last, hls'_lt, hls'_wt⟩ :=
            ih (b :: bs).length (by simp [← hn]) u (b :: bs) rfl ht_lt r₂ ht_last
          refine ⟨u :: ls', by rw [List.getLastD_cons, hls'_last], ?_, ?_⟩
          · intro w hw
            cases ls' with
            | nil => simp at hw
            | cons z zs =>
              rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z zs)] at hw
              rcases List.mem_cons.mp hw with rfl | hwz
              · exact hu_lt
              · exact hls'_lt w hwz
          · rw [walkWeight_cons, walkWeight_cons]
            exact mul_le_mul' hstep_wt hls'_wt

/-! ### Schur-complement block theorem -/

/-- **Schur-complement block theorem**: given `A_LL = APSP(blockLL H)`, `P = blockRL H * A_LL`,
`H'_R = blockRR H + P * blockLR H`, `D_LL = lowerPrefix(blockLL H)`, and
`D_RR = lowerPrefix(H'_R)`, assembling `(D_LL, 0, D_RR * P, D_RR)` satisfies
`IsLowerPrefixDist H`. -/
theorem isLowerPrefixDist_block {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {k : ℕ}
    {H : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) (MinTropical R)} (hH : NoNegCycle H)
    {A_LL D_LL D_RR : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MinTropical R)}
    (hA : IsShortestDistances (blockLL H) A_LL)
    (hDLL : IsLowerPrefixDist (blockLL H) D_LL)
    (hDRR : IsLowerPrefixDist (blockRR H + (blockRL H * A_LL) * blockLR H) D_RR) :
    IsLowerPrefixDist H (assembleBlocks D_LL 0 (D_RR * (blockRL H * A_LL)) D_RR) := by
  set H' := blockRR H + (blockRL H * A_LL) * blockLR H
  set P := blockRL H * A_LL
  have hH'_nc : NoNegCycle H' := noNegCycle_schur hH hA
  intro i j
  by_cases hi : i.val < 2 ^ k
  · let a : Fin (2 ^ k) := ⟨i.val, hi⟩
    have hi_eq : i = inlEmb k a := Fin.ext rfl
    by_cases hj : j.val < 2 ^ k
    · let b : Fin (2 ^ k) := ⟨j.val, hj⟩
      have hj_eq : j = inlEmb k b := Fin.ext rfl
      have hasm : assembleBlocks D_LL 0 (D_RR * P) D_RR i j = D_LL a b := by
        simp [assembleBlocks, hi, hj, a, b]
      rw [hasm]
      refine ⟨fun hlt => (hDLL a b).1 hlt, fun hle => ?_⟩
      have hset :
          {x | ∃ l : List (Fin (2 ^ (k + 1))), l.getLastD i = j ∧ (∀ v ∈ l.dropLast, v < i) ∧
            walkWeight H i l = x} =
          {x | ∃ ls : List (Fin (2 ^ k)), ls.getLastD a = b ∧ (∀ v ∈ ls.dropLast, v < a) ∧
            walkWeight (blockLL H) a ls = x} := by
        ext x
        constructor
        · rintro ⟨l, hl, hlt, rfl⟩
          have hl_lt : ∀ v ∈ l, v.val < 2 ^ k := by
            intro v hv
            rcases l.eq_nil_or_concat with rfl | ⟨pref, lastv, rfl⟩
            · simp at hv
            · rw [List.concat_eq_append] at hv hl hlt
              rcases List.mem_append.mp hv with hvp | hvl
              · exact lt_trans (hlt v (by
                  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                    List.dropLast_singleton, List.append_nil]
                  exact hvp)) hi
              · simp only [List.mem_singleton] at hvl
                rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hl
                rw [hvl, hl]
                exact hj
          have hlift : ∃ ls : List (Fin (2 ^ k)), l = ls.map (inlEmb k) := by
            clear hl hlt
            induction l with
            | nil => exact ⟨[], rfl⟩
            | cons v t iht =>
              obtain ⟨ls', hls'⟩ := iht (fun w hw => hl_lt w (List.mem_cons_of_mem _ hw))
              refine ⟨⟨v.val, hl_lt v List.mem_cons_self⟩ :: ls', ?_⟩
              simp [hls', inlEmb]
          obtain ⟨ls, rfl⟩ := hlift
          refine ⟨ls, ?_, ?_, ?_⟩
          · rw [hi_eq, List.getLastD_map] at hl
            have hv := congrArg Fin.val (hl.trans hj_eq)
            exact Fin.ext hv
          · intro v hv
            have hmem : inlEmb k v ∈ (ls.map (inlEmb k)).dropLast := by
              rw [← List.map_dropLast]
              exact List.mem_map_of_mem hv
            exact hlt (inlEmb k v) hmem
          · rw [hi_eq, ← walkWeight_submatrix H (inlEmb k) a ls]
            rfl
        · rintro ⟨ls, hls, hlt, rfl⟩
          refine ⟨ls.map (inlEmb k), by rw [hi_eq, List.getLastD_map, hls, hj_eq], ?_, ?_⟩
          · intro v hv
            rw [← List.map_dropLast] at hv
            rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
            exact hlt u hu
          · rw [hi_eq, ← walkWeight_submatrix H (inlEmb k) a ls]
            rfl
      rw [hset]
      exact (hDLL a b).2 hle
    · have hlt : i < j := Fin.mk_lt_mk.mpr (by omega)
      refine ⟨fun _ => by simp [assembleBlocks, hi, hj], fun hle => absurd hlt (not_lt.mpr hle)⟩
  · let r₁ : Fin (2 ^ k) :=
      ⟨i.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := i.isLt; omega⟩
    have hi_eq : i = inrEmb k r₁ := by ext; simp only [inrEmb, r₁]; omega
    by_cases hj : j.val < 2 ^ k
    · let a : Fin (2 ^ k) := ⟨j.val, hj⟩
      have hj_eq : j = inlEmb k a := Fin.ext rfl
      have hji : j < i := Fin.mk_lt_mk.mpr (by omega)
      have hasm : assembleBlocks D_LL 0 (D_RR * P) D_RR i j = (D_RR * P) r₁ a := by
        simp [assembleBlocks, hi, hj, r₁, a]
      rw [hasm]
      refine ⟨fun hlt => absurd hji (not_lt.mpr hlt.le), fun _ => ⟨?_, fun b hb => ?_⟩⟩
      · rintro _ ⟨l, hl, hlt, rfl⟩
        have hsplit_lastR : ∀ (a₀ : Fin (2 ^ k)) (xs : List (Fin (2 ^ (k + 1)))),
            xs.getLastD (inrEmb k r₁) = inlEmb k a₀ →
            ∃ (pref : List (Fin (2 ^ (k + 1)))) (u : Fin (2 ^ k)) (lp : List (Fin (2 ^ k))),
              xs = pref ++ lp.map (inlEmb k) ∧ pref.getLastD (inrEmb k r₁) = inrEmb k u ∧
                lp ≠ [] := by
          intro a₀ xs
          induction xs using List.reverseRecOn generalizing a₀ with
          | nil =>
            intro hl'
            rw [List.getLastD_nil] at hl'
            have := congrArg Fin.val hl'
            simp only [inrEmb, inlEmb] at this
            omega
          | append_singleton m x ihm =>
            intro hl'
            have hx : x = inlEmb k a₀ := by
              rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hl'
              exact hl'
            subst hx
            by_cases hm : (m.getLastD (inrEmb k r₁)).val < 2 ^ k
            · let a' : Fin (2 ^ k) := ⟨(m.getLastD (inrEmb k r₁)).val, hm⟩
              obtain ⟨pref, u, lp, hmeq, hpref_last, _⟩ := ihm a' (Fin.ext rfl)
              refine ⟨pref, u, lp ++ [a₀], ?_, hpref_last, by simp⟩
              rw [hmeq, List.map_append, List.map_singleton, List.append_assoc]
            · let u : Fin (2 ^ k) :=
                ⟨(m.getLastD (inrEmb k r₁)).val - 2 ^ k,
                  by have := Nat.pow_succ 2 k; have := (m.getLastD (inrEmb k r₁)).isLt; omega⟩
              refine ⟨m, u, [a₀], by simp, ?_, by simp⟩
              apply Fin.ext
              change (m.getLastD (inrEmb k r₁)).val =
                2 ^ k + ((m.getLastD (inrEmb k r₁)).val - 2 ^ k)
              omega
        obtain ⟨pref, u, lp, rfl, hpref_last, hlp_ne⟩ :=
          hsplit_lastR a l (by rwa [← hi_eq, ← hj_eq])
        cases lp with
        | nil => exact absurd rfl hlp_ne
        | cons c ltail =>
          have hu_le : u ≤ r₁ := by
            cases pref with
            | nil =>
              rw [List.getLastD_nil] at hpref_last
              exact (Fin.ext (by
                have := congrArg Fin.val hpref_last; simp only [inrEmb] at this; omega)).symm.le
            | cons y ys =>
              have hu_mem : inrEmb k u ∈ ((y :: ys) ++ (c :: ltail).map (inlEmb k)).dropLast := by
                rw [List.dropLast_append_of_ne_nil (by simp)]
                apply List.mem_append_left
                rw [← hpref_last, List.getLastD_cons]
                exact List.getLastD_mem_cons (l := ys) (a := y)
              have hu_lt := hlt (inrEmb k u) hu_mem
              rw [hi_eq] at hu_lt
              change (2 ^ k + u.val) < (2 ^ k + r₁.val) at hu_lt
              exact Fin.le_def.mpr (by omega)
          have hpref_lt : ∀ v ∈ pref.dropLast, v < inrEmb k r₁ := by
            intro v hv
            rw [← hi_eq]
            apply hlt v
            rw [List.dropLast_append_of_ne_nil (by simp)]
            exact List.mem_append_left _ (List.dropLast_subset _ hv)
          obtain ⟨ls, hls_last, hls_lt, hls_wt⟩ :=
            compress_RR_walk hA r₁ r₁ pref hpref_lt u hpref_last
          have hD_le : D_RR r₁ u ≤ walkWeight H' r₁ ls :=
            ((hDRR r₁ u).2 hu_le).1 ⟨ls, hls_last, hls_lt, rfl⟩
          have hltail_last : ltail.getLastD c = a := by
            rw [hi_eq, hj_eq, List.getLastD_append, hpref_last, List.map_cons, List.getLastD_cons,
              List.getLastD_map] at hl
            have hv := congrArg Fin.val hl
            exact Fin.ext hv
          have hP_le : P u a ≤ walkWeight H (inrEmb k u) ((c :: ltail).map (inlEmb k)) := by
            rw [List.map_cons, walkWeight_cons, ← walkWeight_submatrix H (inlEmb k) c ltail]
            dsimp only [P]
            rw [Matrix.mul_apply]
            refine (sum_le_of_mem _ (Finset.mem_univ c)).trans ?_
            exact mul_le_mul' le_rfl ((hA c a).1 ⟨ltail, hltail_last, rfl⟩)
          rw [Matrix.mul_apply]
          refine (sum_le_of_mem _ (Finset.mem_univ u)).trans ?_
          rw [hi_eq, walkWeight_append, hpref_last]
          exact mul_le_mul' (hD_le.trans hls_wt) hP_le
      · rw [Matrix.mul_apply]
        obtain ⟨u, _, hu⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨r₁⟩)
          (fun u => D_RR r₁ u * P u a)
        rw [hu]
        rcases lt_or_ge r₁ u with hru | hur
        · rw [(hDRR r₁ u).1 hru, zero_mul]
          exact le_zero b
        · rcases exists_walk_of_P hH hA u a with h0 | ⟨xs₂, hxs₂_last, hxs₂_lt, hxs₂_wt⟩
          · dsimp only [P]; rw [h0, mul_zero]
            exact le_zero b
          rcases eq_or_lt_of_le hur with rfl | hur_lt
          · dsimp only [P]
            rw [hDRR.diag_eq_one hH'_nc r₁, one_mul, ← hxs₂_wt]
            refine hb ⟨xs₂, by rw [hi_eq, hj_eq]; exact hxs₂_last, ?_, by rw [hi_eq]⟩
            intro v hv
            rw [hi_eq]
            exact Fin.mk_lt_mk.mpr (by have := hxs₂_lt v hv; omega)
          · rcases exists_walk_of_isLowerPrefixDist hH'_nc hDRR hur with
              h0 | ⟨ls, hls_last, hls_lt, hls_wt⟩
            · rw [h0, zero_mul]
              exact le_zero b
            by_cases h0 : walkWeight H' r₁ ls = 0
            · rw [← hls_wt, h0, zero_mul]
              exact le_zero b
            obtain ⟨xs₁, hxs₁_last, hxs₁_lt, hxs₁_wt⟩ :=
              expand_schur_walk hH hA r₁ r₁ ls hls_lt h0
            rw [hls_last] at hxs₁_last
            have hxs₂_ne : xs₂ ≠ [] := by
              rintro rfl
              rw [List.getLastD_nil] at hxs₂_last
              have := congrArg Fin.val hxs₂_last
              simp only [inrEmb, inlEmb] at this
              omega
            refine (hb ⟨xs₁ ++ xs₂, ?_, ?_, rfl⟩).trans_eq ?_
            · rw [hi_eq, hj_eq, List.getLastD_append, hxs₁_last, hxs₂_last]
            · intro v hv
              rw [List.dropLast_append_of_ne_nil hxs₂_ne] at hv
              rw [hi_eq]
              rcases List.mem_append.mp hv with hv1 | hv2
              · rcases xs₁.eq_nil_or_concat with rfl | ⟨em, eb, rfl⟩
                · simp at hv1
                · rw [List.concat_eq_append] at hv1 hxs₁_last hxs₁_lt
                  rcases List.mem_append.mp hv1 with hvm | hvb
                  · exact hxs₁_lt v (by
                      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                        List.dropLast_singleton, List.append_nil]
                      exact hvm)
                  · simp only [List.mem_singleton] at hvb
                    rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hxs₁_last
                    rw [hvb, hxs₁_last]
                    exact Fin.mk_lt_mk.mpr (by omega)
              · exact Fin.mk_lt_mk.mpr (by have := hxs₂_lt v hv2; omega)
            · dsimp only [P]
              rw [hi_eq, walkWeight_append, hxs₁_last, hxs₁_wt, hls_wt, hxs₂_wt]
    · let r₂ : Fin (2 ^ k) :=
        ⟨j.val - 2 ^ k, by have := Nat.pow_succ 2 k; have := j.isLt; omega⟩
      have hj_eq : j = inrEmb k r₂ := by ext; simp only [inrEmb, r₂]; omega
      have hasm : assembleBlocks D_LL 0 (D_RR * P) D_RR i j = D_RR r₁ r₂ := by
        simp [assembleBlocks, hi, hj, r₁, r₂]
      rw [hasm]
      refine ⟨fun hlt => (hDRR r₁ r₂).1 (Fin.mk_lt_mk.mpr (by
          have : i.val < j.val := hlt; omega)), fun hle => ?_⟩
      have hr_le : r₂ ≤ r₁ := Fin.mk_le_mk.mpr (by
        have : j.val ≤ i.val := hle; omega)
      refine ⟨?_, fun b hb => ?_⟩
      · rintro _ ⟨l, hl, hlt, rfl⟩
        obtain ⟨ls, hls_last, hls_lt, hls_wt⟩ :=
          compress_RR_walk hA r₁ r₁ l (hi_eq ▸ hlt) r₂ (by rwa [← hi_eq, ← hj_eq])
        exact (((hDRR r₁ r₂).2 hr_le).1 ⟨ls, hls_last, hls_lt, rfl⟩).trans (hi_eq.symm ▸ hls_wt)
      · rcases exists_walk_of_isLowerPrefixDist hH'_nc hDRR hr_le with
          h0 | ⟨ls, hls_last, hls_lt, hls_wt⟩
        · exact h0 ▸ le_zero b
        by_cases h0 : walkWeight H' r₁ ls = 0
        · rw [← hls_wt, h0]
          exact le_zero b
        obtain ⟨xs, hxs_last, hxs_lt, hxs_wt⟩ := expand_schur_walk hH hA r₁ r₁ ls hls_lt h0
        rw [hls_last] at hxs_last
        exact (hxs_wt.trans hls_wt) ▸ hb ⟨xs, by rw [hi_eq, hj_eq]; exact hxs_last,
          by rwa [hi_eq], by rw [hi_eq]⟩

/-! ### Padding, upper-valley product, and upper-triangle IJK theorem -/

/-- Pad an `n × n` matrix to an `N × N` matrix with isolated vertices at indices `≥ n`
(diagonal `1`, all incident off-diagonals `0 = ∞`). -/
@[expose] def padMatrix {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ} (N : ℕ)
    (H : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin N) (Fin N) (MinTropical R) :=
  Matrix.of fun a b =>
    if ha : a.val < n then
      if hb : b.val < n then H ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else if a = b then 1 else 0

/-- Restrict an `N × N` matrix back to its top-left `n × n` block (`n ≤ N`). -/
@[expose] def unpadMatrix {α : Type*} {n N : ℕ} (hn : n ≤ N)
    (M : Matrix (Fin N) (Fin N) α) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => M ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ ⟨j.val, lt_of_lt_of_le j.isLt hn⟩

/-- Every finite-weight walk in `padMatrix N H` starting at `< n` stays inside `< n`. -/
private theorem padMatrix_walk_stay {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n N : ℕ}
    (hn : n ≤ N) (H : Matrix (Fin n) (Fin n) (MinTropical R)) (u : Fin N) (hu : u.val < n)
    (xs : List (Fin N)) (hne : walkWeight (padMatrix N H) u xs ≠ 0) :
    ∃ ys : List (Fin n), xs = ys.map (Fin.castLE hn) ∧
      walkWeight H ⟨u.val, hu⟩ ys = walkWeight (padMatrix N H) u xs := by
  induction xs generalizing u with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v t ih =>
    rw [walkWeight_cons] at hne
    have hv1 : padMatrix N H u v ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hv : v.val < n := by
      by_contra hnv
      apply hv1
      simp [padMatrix, hu, hnv]
    obtain ⟨ys, rfl, hwt⟩ := ih v hv (fun h => hne (by rw [h, mul_zero]))
    refine ⟨⟨v.val, hv⟩ :: ys, rfl, ?_⟩
    rw [walkWeight_cons, walkWeight_cons, hwt]
    simp [padMatrix, hu, hv]

/-- Padding with isolated vertices preserves `NoNegCycle`. -/
theorem noNegCycle_padMatrix {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n N : ℕ}
    (hn : n ≤ N) {H : Matrix (Fin n) (Fin n) (MinTropical R)} (hH : NoNegCycle H) :
    NoNegCycle (padMatrix N H) := by
  intro a l hl
  by_cases ha : a.val < n
  · by_cases h0 : walkWeight (padMatrix N H) a l = 0
    · exact h0 ▸ le_zero 1
    obtain ⟨ys, rfl, hwt⟩ := padMatrix_walk_stay hn H a ha l h0
    rw [← hwt]
    apply hH ⟨a.val, ha⟩ ys
    have ha_cast : a = Fin.castLE hn ⟨a.val, ha⟩ := rfl
    rw [ha_cast, List.getLastD_map] at hl
    have hv := congrArg Fin.val hl
    exact Fin.ext hv
  · have hge : ∀ (u : Fin N) (hu : ¬u.val < n) (xs : List (Fin N)),
        1 ≤ walkWeight (padMatrix N H) u xs := by
      intro u hu xs
      induction xs generalizing u with
      | nil => exact le_rfl
      | cons v t ih =>
        rw [walkWeight_cons]
        by_cases huv : u = v
        · subst huv
          have h1 : padMatrix N H u u = 1 := by simp [padMatrix, hu]
          rw [h1, one_mul]
          exact ih u hu
        · have h0 : padMatrix N H u v = 0 := by simp [padMatrix, hu, huv]
          rw [h0, zero_mul]
          exact le_zero 1
    exact hge a ha l

/-- Restricting `IsLowerPrefixDist (padMatrix N H) D_pad` to `Fin n` satisfies
`IsLowerPrefixDist H (unpadMatrix hn D_pad)`. -/
theorem isLowerPrefixDist_unpad {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n N : ℕ}
    (hn : n ≤ N) {H : Matrix (Fin n) (Fin n) (MinTropical R)}
    {D_pad : Matrix (Fin N) (Fin N) (MinTropical R)}
    (hD : IsLowerPrefixDist (padMatrix N H) D_pad) :
    IsLowerPrefixDist H (unpadMatrix hn D_pad) := by
  intro i j
  let i' : Fin N := Fin.castLE hn i
  let j' : Fin N := Fin.castLE hn j
  have hcast_eq : unpadMatrix hn D_pad i j = D_pad i' j' := rfl
  rw [hcast_eq]
  refine ⟨fun hlt => (hD i' j').1 hlt, fun hle => ?_⟩
  have hglb := (hD i' j').2 hle
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨l, hl, hlt, rfl⟩
    refine hglb.1 ⟨l.map (Fin.castLE hn), ?_, ?_, ?_⟩
    · rw [List.getLastD_map, hl]
    · intro v hv
      rw [← List.map_dropLast] at hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      exact hlt u hu
    · have hsub : walkWeight (padMatrix N H) i' (l.map (Fin.castLE hn)) = walkWeight H i l := by
        rw [← walkWeight_submatrix (padMatrix N H) (Fin.castLE hn) i l]
        congr 1
        ext u v
        simp [padMatrix, u.isLt, v.isLt]
      exact hsub
  · refine hglb.2 ?_
    rintro _ ⟨l, hl, hlt, rfl⟩
    by_cases h0 : walkWeight (padMatrix N H) i' l = 0
    · exact h0 ▸ le_zero b
    obtain ⟨ys, rfl, hwt⟩ := padMatrix_walk_stay hn H i' i.isLt l h0
    have hys_last : ys.getLastD i = j := by
      rw [List.getLastD_map] at hl
      have hv := congrArg Fin.val hl
      exact Fin.ext hv
    have hys_lt : ∀ v ∈ ys.dropLast, v < i := by
      intro v hv
      have hmem : Fin.castLE hn v ∈ (ys.map (Fin.castLE hn)).dropLast := by
        rw [← List.map_dropLast]
        exact List.mem_map_of_mem hv
      exact hlt (Fin.castLE hn v) hmem
    exact hwt ▸ hb ⟨ys, hys_last, hys_lt, rfl⟩

/-- Masking a matrix to its upper triangle (`i ≤ j`). -/
@[expose] def maskUpper {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  Matrix.of fun i j => if i ≤ j then M i j else 0

/-- Strictly upper triangular DAG `G'` keeping only edges `u → v` with `u < v`. -/
@[expose] def upperStrict {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) : Matrix (Fin n) (Fin n) (MinTropical R) :=
  Matrix.of fun u v => if u < v then W u v else 0

/-- Every finite-weight walk in `upperStrict W` is strictly increasing and has the same weight as
in `W`. -/
theorem walkWeight_upperStrict_ne_zero {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) (i : Fin n) (l : List (Fin n))
    (hne : walkWeight (upperStrict W) i l ≠ 0) :
    IsIncreasingPath i l ∧ walkWeight W i l = walkWeight (upperStrict W) i l := by
  induction l generalizing i with
  | nil => exact ⟨isIncreasingPath_nil i, rfl⟩
  | cons v t ih =>
    rw [walkWeight_cons] at hne
    have h1 : upperStrict W i v ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have h2 : walkWeight (upperStrict W) v t ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hiv : i < v := by
      by_contra hni
      apply h1
      simp [upperStrict, hni]
    obtain ⟨hinc, hwt⟩ := ih v h2
    refine ⟨List.isChain_cons_cons.mpr ⟨hiv, hinc⟩, ?_⟩
    rw [walkWeight_cons, walkWeight_cons, hwt]
    simp [upperStrict, hiv]

/-- `upperStrict W` is a DAG, hence unconditionally satisfies `NoNegCycle`. -/
theorem noNegCycle_upperStrict {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    NoNegCycle (upperStrict W) := by
  intro i l hl
  by_cases h0 : walkWeight (upperStrict W) i l = 0
  · exact h0 ▸ le_zero 1
  obtain ⟨hinc, _⟩ := walkWeight_upperStrict_ne_zero W i l h0
  cases l with
  | nil => exact le_rfl
  | cons v t =>
    rw [isIncreasingPath_cons] at hinc
    rw [List.getLastD_cons] at hl
    have hle : v ≤ i := hl ▸ IsIncreasingPath.le_last hinc.2
    exact absurd (lt_of_lt_of_le hinc.1 hle) (lt_irrefl i)

/-- Every finite entry of `(D * H) i j` for `i ≤ j` is attained by a valley walk in `H`. -/
private theorem exists_valley_walk_of_mul {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {H D : Matrix (Fin n) (Fin n) (MinTropical R)} (hH : NoNegCycle H)
    (hD : IsLowerPrefixDist H D) {i j : Fin n} (hij : i ≤ j) :
    (D * H) i j = 0 ∨
      ∃ q : List (Fin n), q.getLastD i = j ∧ IsValleyPath i q ∧
        walkWeight H i q = (D * H) i j := by
  rw [Matrix.mul_apply]
  obtain ⟨u, _, hu⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨i⟩) (fun u => D i u * H u j)
  rw [hu]
  rcases lt_or_ge i u with hiu | hui
  · exact Or.inl (by rw [(hD i u).1 hiu, zero_mul])
  · rcases eq_or_lt_of_le hui with rfl | hui_lt
    · rw [hD.diag_eq_one hH u, one_mul]
      exact Or.inr ⟨[j], rfl, isValleyPath_singleton u j, by simp⟩
    · rcases exists_walk_of_isLowerPrefixDist hH hD hui with
        h0 | ⟨pref, hpref_last, hpref_lt, hpref_wt⟩
      · exact Or.inl (by rw [h0, zero_mul])
      right
      refine ⟨pref ++ [j], by simp, ?_, ?_⟩
      · rw [isValleyPath_iff, List.getLastD_append, List.getLastD_cons, List.getLastD_nil,
          min_eq_left hij, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil]
        intro v hv
        rcases pref.eq_nil_or_concat with rfl | ⟨pm, pb, rfl⟩
        · simp at hv
        · rw [List.concat_eq_append] at hv hpref_last hpref_lt
          rcases List.mem_append.mp hv with hvm | hvb
          · exact (hpref_lt v (by
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                List.dropLast_singleton, List.append_nil]
              exact hvm)).le
          · simp only [List.mem_singleton] at hvb
            rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hpref_last
            rw [hvb, hpref_last]
            exact hui_lt.le
      · rw [walkWeight_append, hpref_last, hpref_wt, walkWeight_cons, walkWeight_nil, mul_one]

/-- **Upper-valley product theorem**: if `NoNegCycle H`, `H i i = 1` for all `i`, and
`IsLowerPrefixDist H D`, then for all `i ≤ j`, `(D * H) i j` is the minimum weight of a valley
walk in `H` from `i` to `j`. -/
theorem isGLB_valley_of_lowerPrefixDist {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {H D : Matrix (Fin n) (Fin n) (MinTropical R)} (hH : NoNegCycle H)
    (hdiag : ∀ i, H i i = 1) (hD : IsLowerPrefixDist H D) {i j : Fin n} (hij : i ≤ j) :
    IsGLB {x | ∃ q : List (Fin n), q.getLastD i = j ∧ IsValleyPath i q ∧
      walkWeight H i q = x} ((D * H) i j) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨q, hq, hval, rfl⟩
    obtain ⟨q', hnd', hlast', hval', hw'⟩ := exists_nodup_valley hH i q hval
    have hq'_last : q'.getLastD i = j := hlast'.trans hq
    refine le_trans ?_ hw'
    rw [Matrix.mul_apply]
    rcases q'.eq_nil_or_concat with rfl | ⟨pref, lastv, rfl⟩
    · rw [List.getLastD_nil] at hq'_last
      subst hq'_last
      refine (sum_le_of_mem _ (Finset.mem_univ i)).trans ?_
      rw [hD.diag_eq_one hH i, hdiag i, mul_one, walkWeight_nil]
    · rw [List.concat_eq_append] at hnd' hq'_last hval' ⊢
      rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hq'_last
      subst hq'_last
      set u := pref.getLastD i
      have hpref_lt : ∀ v ∈ pref, v < i := by
        intro v hv
        have hv_drop : v ∈ (pref ++ [lastv]).dropLast := by
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
            List.append_nil]
          exact hv
        have hv_le : v ≤ i := by
          have := hval' v hv_drop
          rwa [List.getLastD_append, List.getLastD_cons, List.getLastD_nil,
            min_eq_left hij] at this
        have hv_ne : v ≠ i := fun he =>
          (List.nodup_cons.mp hnd').1 (he ▸ List.mem_append_left _ hv)
        exact lt_of_le_of_ne hv_le hv_ne
      have hu_le : u ≤ i := by
        cases pref with
        | nil => exact le_rfl
        | cons a t => exact (hpref_lt u (by
            simp only [u, List.getLastD_cons]
            exact List.getLastD_mem_cons (l := t) (a := a))).le
      have hD_le : D i u ≤ walkWeight H i pref :=
        ((hD i u).2 hu_le).1 ⟨pref, rfl, fun v hv => hpref_lt v (List.dropLast_subset _ hv), rfl⟩
      rw [walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one]
      exact (sum_le_of_mem _ (Finset.mem_univ u)).trans (mul_le_mul' hD_le le_rfl)
  · rcases exists_valley_walk_of_mul hH hD hij with h0 | ⟨q, hq_last, hq_val, hq_wt⟩
    · exact h0 ▸ le_zero b
    · exact hq_wt ▸ hb ⟨q, hq_last, hq_val, rfl⟩

/-- **Upper-triangle correctness of the repaired subcubic algorithm**: given `H = sqGraph W`,
`IsLowerPrefixDist H D`, and `IsShortestDistances (upperStrict W) Inc`, the product
`maskUpper (D * H) * Inc` agrees with `ijkMatrix W` on the entire upper triangle `i ≤ j`. -/
theorem upperAnswer_eq_ijkMatrix {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    {W D Inc : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W)
    (hD : IsLowerPrefixDist (sqGraph W) D)
    (hInc : IsShortestDistances (upperStrict W) Inc) {i j : Fin n} (hij : i ≤ j) :
    (maskUpper (D * sqGraph W) * Inc) i j = ijkMatrix W i j := by
  have hH_nc : NoNegCycle (sqGraph W) := noNegCycle_sqGraph hW
  have hH_diag : ∀ u, sqGraph W u u = 1 := sqGraph_diag_eq_one hW
  have hInc_nc : NoNegCycle (upperStrict W) := noNegCycle_upperStrict W
  have hprop_glb : ∀ x, i ≤ x →
      IsGLB {v | ∃ l : List (Fin n), l.getLastD i = x ∧ IsProperPath i l ∧
        walkWeight W i l = v} ((D * sqGraph W) i x) :=
    fun x hix => (isGLB_properPath_iff_valleyPath_sq hW i x _).mpr
      (isGLB_valley_of_lowerPrefixDist hH_nc hH_diag hD hix)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [ijkMatrix_diag hW i]
    apply le_antisymm
    · rw [Matrix.mul_apply]
      refine (sum_le_of_mem _ (Finset.mem_univ i)).trans ?_
      have h1 : maskUpper (D * sqGraph W) i i ≤ 1 := by
        simp only [maskUpper, Matrix.of_apply, le_rfl, ↓reduceIte]
        exact (hprop_glb i le_rfl).1 ⟨[], rfl, isProperPath_nil i, rfl⟩
      have h2 : Inc i i ≤ 1 := (hInc i i).1 ⟨[], rfl, rfl⟩
      exact (mul_le_mul' h1 h2).trans_eq (one_mul 1)
    · rw [Matrix.mul_apply]
      obtain ⟨x, _, hx⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨i⟩)
        (fun x => maskUpper (D * sqGraph W) i x * Inc x i)
      rw [hx]
      simp only [maskUpper, Matrix.of_apply]
      split_ifs with hix
      · rcases exists_walk_of_isShortestDistances hInc_nc hInc x i with h0 | ⟨l₂, hl₂, hw₂⟩
        · rw [h0, mul_zero]; exact le_zero 1
        by_cases h0₂ : walkWeight (upperStrict W) x l₂ = 0
        · rw [← hw₂, h0₂, mul_zero]; exact le_zero 1
        obtain ⟨hinc₂, hwt₂⟩ := walkWeight_upperStrict_ne_zero W x l₂ h0₂
        have hxi : x ≤ i := hl₂ ▸ hinc₂.le_last
        have hx_eq : x = i := le_antisymm hxi hix
        subst hx_eq
        have h1 : 1 ≤ (D * sqGraph W) x x :=
          (hprop_glb x le_rfl).2 fun _ ⟨l, hl, _, hw⟩ => hw ▸ hW x l hl
        have h2 : 1 ≤ Inc x x := hw₂ ▸ hwt₂ ▸ hW x l₂ hl₂
        exact one_le_mul h1 h2
      · rw [zero_mul]; exact le_zero 1
  · have hglb := ijkMatrix_isGLB_properInc hW hlt
    apply le_antisymm
    · refine hglb.2 ?_
      rintro _ ⟨l, hl, ⟨l₁, l₂, rfl, hpr, hinc, hle₁⟩, rfl⟩
      set x := l₁.getLastD i
      rw [Matrix.mul_apply]
      refine (sum_le_of_mem _ (Finset.mem_univ x)).trans ?_
      have h1 : maskUpper (D * sqGraph W) i x ≤ walkWeight W i l₁ := by
        simp only [maskUpper, Matrix.of_apply, hle₁, ↓reduceIte]
        exact (hprop_glb x hle₁).1 ⟨l₁, rfl, hpr, rfl⟩
      have hinc_wt : ∀ (x₀ : Fin n) (ls : List (Fin n)),
          IsIncreasingPath x₀ ls → walkWeight (upperStrict W) x₀ ls = walkWeight W x₀ ls := by
        intro x₀ ls
        induction ls generalizing x₀ with
        | nil => intro _; rfl
        | cons v t ih =>
          intro hinc'
          rw [isIncreasingPath_cons] at hinc'
          rw [walkWeight_cons, walkWeight_cons, ih v hinc'.2]
          simp [upperStrict, hinc'.1]
      have h2 : Inc x j ≤ walkWeight W x l₂ := by
        rw [← hinc_wt x l₂ hinc]
        exact (hInc x j).1 ⟨l₂, by simpa [x, List.getLastD_append] using hl, rfl⟩
      rw [walkWeight_append]
      exact mul_le_mul' h1 h2
    · rw [Matrix.mul_apply]
      obtain ⟨x, _, hx⟩ := exists_sum_eq (Finset.univ_nonempty_iff.mpr ⟨i⟩)
        (fun x => maskUpper (D * sqGraph W) i x * Inc x j)
      rw [hx]
      simp only [maskUpper, Matrix.of_apply]
      split_ifs with hix
      · rcases exists_walk_of_isShortestDistances hInc_nc hInc x j with h0 | ⟨l₂, hl₂, hw₂⟩
        · rw [h0, mul_zero]; exact le_zero _
        by_cases h0₂ : walkWeight (upperStrict W) x l₂ = 0
        · rw [← hw₂, h0₂, mul_zero]; exact le_zero _
        obtain ⟨hinc₂, hwt₂⟩ := walkWeight_upperStrict_ne_zero W x l₂ h0₂
        rcases exists_valley_walk_of_mul hH_nc hD hix with h0 | ⟨q, hq_last, hq_val, hq_wt⟩
        · rw [h0, zero_mul]; exact le_zero _
        by_cases hq0 : walkWeight (sqGraph W) i q = 0
        · rw [← hq_wt, hq0, zero_mul]; exact le_zero _
        obtain ⟨l₁, hl₁_last, hl₁_prop, hl₁_wt⟩ := exists_proper_of_valley_sq hW hq_val hq0
        rw [hq_last] at hl₁_last
        have hwt_full : walkWeight W i (l₁ ++ l₂) = (D * sqGraph W) i x * Inc x j := by
          rw [walkWeight_append, hl₁_last, hl₁_wt, hq_wt, hwt₂, hw₂]
        rw [← hwt_full]
        exact hglb.1 ⟨l₁ ++ l₂, by rw [List.getLastD_append, hl₁_last, hl₂],
          ⟨l₁, l₂, rfl, hl₁_prop, hl₁_last.symm ▸ hinc₂, hl₁_last.symm ▸ hix⟩, rfl⟩
      · rw [zero_mul]; exact le_zero _

end Papers.arxiv_2404_08173
