module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedPathIso

import PaperLib.Combinatorics.SimpleGraph.Spectrum

/-!
# Unified Spectrum of Unified Paths (Section 7: Theorem 7.2 and Corollary 7.2)

Formalizes the main spectral factorization, eigenvalue multiplicities, `2r`-uniform
specialization, and non-graph witness for unified paths in Section 7 of R. Vishnupriya and
R. Rajkumar, "New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), building
on `UnifiedPathDefs`, `UnifiedPathEmbedding`, and `UnifiedPathIso`:

1. **Theorem 7.2 (`Part1.tex`, lines 688--725)**: unconditional characteristic polynomial
   factorization `unifiedCharpoly_unifiedPath`, multiset spectrum decomposition
   `unifiedSpectrum_unifiedPath`, and exact eigenvalue multiplicity theorems `(i)-(iii)`.
2. **Corollary 7.2 (`Part1.tex`, lines 726--743)**: `2r`-uniform specialization (`r > 1`)
   `unifiedCharpoly_uniform_unifiedPath` and `unifiedSpectrum_uniform_unifiedPath`, plus the
   concrete non-graph `n = 2, r = 2` witness `nonGraphPathWitness` on `Fin 6`.

All results are proved in Lean with standard axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 7 (`\label{sec7}`,
  lines 688--743): Theorem 7.2 and Corollary 7.2.

## Formalization Notes

- **Proof of Theorem 7.2 and Corollary 7.2 (`Part1.tex`, lines 707, 738)**: minor notation typo
  writing `$EC$` (instead of `$EP$`) for the unified path in `"each edge in EC"` / `"the edge in
  EC"`.
- **Theorem 7.2 (`Part1.tex`, lines 689--705)**: the hypotheses `|S_i| > 1` (for some `i`),
  `|S_{i-1}|, |S_i| > 1` for at least one `i` (in (ii)), and `∑ |τ(e)| ≠ n + t` (in (iii)) are
  redundant once multiplicities may vanish (or when `t₁ = 0` yet `|S_0| > 1` or `|S_n| > 1` gives
  `t > 0`); the full characteristic polynomial factorization and multiset spectrum decomposition
  hold unconditionally for every unified path, with total multiplicity of any shared eigenvalue
  equal to the sum of its multiplicities across the path, $K_2$, and $P_3$ blocks (illustrated by
  `0, ±√2` on `nonGraphPathWitness`, where $P_3$ contributes `1` and the $P_3$ blocks contribute
  `2`).
-/

public section

open scoped Finset BigOperators Polynomial Matrix

namespace Papers.arxiv_2411_07214

/-! ### Theorem 7.2, Corollary 7.2, and Non-Graph Witness -/

section Theorem72AndCorollary72

variable {V E : Type*} {H : MultiHypergraph V E}

/-- **Theorem 7.2 (characteristic polynomial, `Part1.tex`, lines 688--725)**: unconditionally for
any unified path `P : UnifiedPath H` over any commutative ring `R`,
`unifiedCharpoly R H =
  ((pathGraph (P.n + 1)).adjMatrix R).charpoly * (X^2 - 1)^t * (X^3 - 2*X)^t'`. -/
theorem unifiedCharpoly_unifiedPath (P : UnifiedPath H) (R : Type*) [CommRing R] :
    unifiedCharpoly R H =
      ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix R).charpoly *
        (Polynomial.X ^ 2 - 1) ^ pathK2Count P *
        (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ pathP3Count P := by
  obtain ⟨e⟩ := assocGraph_unifiedPath_iso P
  exact unifiedCharpoly_of_assocGraph_iso (isSimple_of_unifiedPath P) e R

/-- **Theorem 7.2 (multiset spectrum, `Part1.tex`, lines 688--725)**: unconditionally for any
unified path `P : UnifiedPath H`, `unifiedSpectrum H` decomposes as the multiset sum of the
path eigenvalues `2 cos(π k / (n + 2))` (`k ∈ Icc 1 (n + 1)`), `t` copies of `1` and `-1`, and
`t'` copies of `0`, `√2`, and `-√2`. -/
theorem unifiedSpectrum_unifiedPath (P : UnifiedPath H) :
    unifiedSpectrum H =
      Multiset.map (fun k : ℕ ↦ 2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)))
          (Finset.Icc 1 (P.n + 1)).val +
        Multiset.replicate (pathK2Count P) 1 + Multiset.replicate (pathK2Count P) (-1) +
        Multiset.replicate (pathP3Count P) 0 + Multiset.replicate (pathP3Count P) (Real.sqrt 2) +
        Multiset.replicate (pathP3Count P) (-Real.sqrt 2) := by
  obtain ⟨e⟩ := assocGraph_unifiedPath_iso P
  rw [unifiedSpectrum_of_assocGraph_iso (isSimple_of_unifiedPath P) e,
    roots_charpoly_pathGraph_eq_map_Icc P.n]

/-- Exact multiplicity of any `θ : ℝ` in `unifiedSpectrum H` for `P : UnifiedPath H`. -/
theorem count_unifiedSpectrum_unifiedPath (P : UnifiedPath H) (θ : ℝ) :
    (unifiedSpectrum H).count θ =
      ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix ℝ).charpoly.roots.count θ +
        (if θ = 1 ∨ θ = -1 then pathK2Count P else 0) +
        (if θ = 0 ∨ θ = Real.sqrt 2 ∨ θ = -Real.sqrt 2 then pathP3Count P else 0) := by
  obtain ⟨e⟩ := assocGraph_unifiedPath_iso P
  exact count_unifiedSpectrum_of_assocGraph_iso (isSimple_of_unifiedPath P) e θ

/-- **Theorem 7.2(i)**: every path eigenvalue `2 cos(π k / (n + 2))` (`k ∈ Icc 1 (n + 1)`)
belongs to `unifiedSpectrum H`. -/
theorem mem_unifiedSpectrum_unifiedPath_cos (P : UnifiedPath H) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (P.n + 1)) :
    2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)) ∈ unifiedSpectrum H := by
  rw [unifiedSpectrum_unifiedPath P]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
    (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_map.mpr ⟨k, hk, rfl⟩))))))))))

/-- **Theorem 7.2(i)**: each path eigenvalue `2 cos(π k / (n + 2))` (`k ∈ Icc 1 (n + 1)`) has
multiplicity `1` in `pathGraph (n + 1)`. -/
theorem count_roots_charpoly_pathGraph_cos (n : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1)) :
    ((SimpleGraph.pathGraph (n + 1)).adjMatrix ℝ).charpoly.roots.count
        (2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 2))) = 1 := by
  rw [roots_charpoly_pathGraph_eq_map_Icc n, Multiset.count_map]
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
  have hcos_inj : ∀ a ∈ Finset.Icc 1 (n + 1), ∀ b ∈ Finset.Icc 1 (n + 1),
      2 * Real.cos (Real.pi * (a : ℝ) / ((n : ℝ) + 2)) =
        2 * Real.cos (Real.pi * (b : ℝ) / ((n : ℝ) + 2)) → a = b := by
    intro a ha b hb heq
    rcases Finset.mem_Icc.mp ha with ⟨ha1, han⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbn⟩
    let i : Fin (n + 1) := ⟨a - 1, by omega⟩
    let j : Fin (n + 1) := ⟨b - 1, by omega⟩
    have hi : SimpleGraph.pathAdjEigenvalue (n + 1) i =
        2 * Real.cos (Real.pi * (a : ℝ) / ((n : ℝ) + 2)) := by
      rw [SimpleGraph.pathAdjEigenvalue_apply]; congr 2; simp only [i]
      rw [Nat.cast_sub ha1]; push_cast; ring
    have hj : SimpleGraph.pathAdjEigenvalue (n + 1) j =
        2 * Real.cos (Real.pi * (b : ℝ) / ((n : ℝ) + 2)) := by
      rw [SimpleGraph.pathAdjEigenvalue_apply]; congr 2; simp only [j]
      rw [Nat.cast_sub hb1]; push_cast; ring
    have hij := (SimpleGraph.pathAdjEigenvalue_strictAnti (n + 1)).injective
      (hi.trans (heq.trans hj.symm))
    have hval := congrArg Fin.val hij
    simp only [i, j] at hval
    omega
  have hfilt : (Finset.Icc 1 (n + 1)).val.filter (fun m : ℕ ↦
      2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 2)) =
        2 * Real.cos (Real.pi * (m : ℝ) / ((n : ℝ) + 2))) = ({k} : Finset ℕ).val := by
    change ((Finset.Icc 1 (n + 1)).filter fun m : ℕ ↦
      2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 2)) =
        2 * Real.cos (Real.pi * (m : ℝ) / ((n : ℝ) + 2))).val = ({k} : Finset ℕ).val
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hm, heq⟩ ↦ (hcos_inj k hk m hm heq).symm,
      fun h ↦ by subst h; exact ⟨hk, rfl⟩⟩
  rw [hfilt]; simp

/-- **Theorem 7.2(i)**: total multiplicity of `2 cos(π k / (n + 2))` (`k ∈ Icc 1 (n + 1)`) in
`unifiedSpectrum H` is `1` plus any overlap with the `K_2` or `P_3` blocks. -/
theorem count_unifiedSpectrum_unifiedPath_cos (P : UnifiedPath H) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (P.n + 1)) :
    (unifiedSpectrum H).count (2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2))) =
      1 +
        (if 2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)) = 1 ∨
            2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)) = -1
          then pathK2Count P else 0) +
        (if 2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)) = 0 ∨
            2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)) = Real.sqrt 2 ∨
            2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)) = -Real.sqrt 2
          then pathP3Count P else 0) := by
  rw [count_unifiedSpectrum_unifiedPath P, count_roots_charpoly_pathGraph_cos P.n hk]

/-- **Theorem 7.2(ii)**: total multiplicity of `1` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedPath_one (P : UnifiedPath H) :
    (unifiedSpectrum H).count 1 =
      ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix ℝ).charpoly.roots.count 1 +
        pathK2Count P := by
  rw [count_unifiedSpectrum_unifiedPath P]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1s : (1 : ℝ) ≠ Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have h1ms : (1 : ℝ) ≠ -Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  simp [h1s, h1ms]

/-- **Theorem 7.2(ii)**: total multiplicity of `-1` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedPath_neg_one (P : UnifiedPath H) :
    (unifiedSpectrum H).count (-1) =
      ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix ℝ).charpoly.roots.count (-1) +
        pathK2Count P := by
  rw [count_unifiedSpectrum_unifiedPath P]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm1s : (-1 : ℝ) ≠ Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have hm1ms : (-1 : ℝ) ≠ -Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  simp [hm1s, hm1ms]

/-- **Theorem 7.2(iii)**: total multiplicity of `0` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedPath_zero (P : UnifiedPath H) :
    (unifiedSpectrum H).count 0 =
      ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix ℝ).charpoly.roots.count 0 +
        pathP3Count P := by
  rw [count_unifiedSpectrum_unifiedPath P]
  simp

/-- **Theorem 7.2(iii)**: total multiplicity of `√2` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedPath_sqrt_two (P : UnifiedPath H) :
    (unifiedSpectrum H).count (Real.sqrt 2) =
      ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix ℝ).charpoly.roots.count (Real.sqrt 2) +
        pathP3Count P := by
  rw [count_unifiedSpectrum_unifiedPath P]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1s : (Real.sqrt 2 : ℝ) ≠ 1 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have hm1s : (Real.sqrt 2 : ℝ) ≠ -1 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  simp [h1s, hm1s]

/-- **Theorem 7.2(iii)**: total multiplicity of `-√2` in `unifiedSpectrum H`. -/
theorem count_unifiedSpectrum_unifiedPath_neg_sqrt_two (P : UnifiedPath H) :
    (unifiedSpectrum H).count (-Real.sqrt 2) =
      ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix ℝ).charpoly.roots.count (-Real.sqrt 2) +
        pathP3Count P := by
  rw [count_unifiedSpectrum_unifiedPath P]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1ms : (-Real.sqrt 2 : ℝ) ≠ 1 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have hm1ms : (-Real.sqrt 2 : ℝ) ≠ -1 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  simp [h1ms, hm1ms]

/-- **Corollary 7.2 (parameter identities and characteristic polynomial, `Part1.tex`, lines
726--743)**: for a `2r`-uniform unified path with `∀ i, #(P.parts i) = r` and `1 < r`, `H` is
`(2 * r)`-uniform, `pathK2Count P = δ`, `pathP3Count P = δ*`, and `unifiedCharpoly R H` factors
with multiplicities `δ` and `δ*`. -/
theorem unifiedCharpoly_uniform_unifiedPath (P : UnifiedPath H) {r : ℕ} (hr : 1 < r)
    (hunif : ∀ i : Fin (P.n + 1), #(P.parts i) = r) (R : Type*) [CommRing R] :
    let δ₁ :=
      (∑ l₁ ∈ Finset.Ico 1 r, ∑ l₂ ∈ Finset.Ico 1 r, r.choose l₁ * r.choose l₂) / 2
    let δ := P.n * δ₁ + 2 ^ (r + 1) - 4
    let δ' :=
      (P.n * (∑ j ∈ Finset.Ico 1 r, (2 * r).choose j + (2 * r).choose r / 2) - (δ + P.n)) / 2
    H.IsUniform (2 * r) ∧ pathK2Count P = δ ∧ pathP3Count P = δ' ∧
      unifiedCharpoly R H =
        ((SimpleGraph.pathGraph (P.n + 1)).adjMatrix R).charpoly *
          (Polynomial.X ^ 2 - 1) ^ δ * (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ δ' := by
  classical
  intro δ₁ δ δ'
  have hU : H.IsUniform (2 * r) := by
    intro e he
    obtain ⟨i, rfl⟩ := P.edges_cover e he
    have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
    rw [pathInc P i, Finset.card_union_of_disjoint (P.parts_pairwise_disjoint hne),
      hunif i.castSucc, hunif i.succ]
    omega
  have hk2_int : pathInteriorK2Count P = P.n * δ₁ := by
    rw [pathInteriorK2Count_def]
    have hstep : ∀ i : Fin P.n,
        #(mixedComplPairs (P.parts i.castSucc) (P.parts i.succ)) = δ₁ := fun i ↦ by
      have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [card_mixedComplPairs_eq_sum_choose (P.parts_nonempty i.castSucc)
        (P.parts_nonempty i.succ) (P.parts_pairwise_disjoint hne), hunif _, hunif _]
    simp [hstep]
  have h4_le : 4 ≤ 2 ^ (r + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ r + 1)
  have h2_le : 2 ≤ 2 ^ r := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ r)
  have hpow_r1 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
  have hk2 : pathK2Count P = δ := by
    rw [pathK2Count_def, hk2_int, hunif 0, hunif ⟨P.n, Nat.lt_succ_self P.n⟩]
    dsimp [δ]; omega
  have hp3 : pathP3Count P = δ' := by
    have hsum_e : ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) =
        P.n * (∑ j ∈ Finset.Ico 1 r, (2 * r).choose j + (2 * r).choose r / 2) := by
      have hconst : ∀ e ∈ H.edges,
          #(twoPartitions (H.inc e)) =
            ∑ j ∈ Finset.Ico 1 r, (2 * r).choose j + (2 * r).choose r / 2 := fun e he ↦
        card_twoPartitions_two_mul (by omega : 1 ≤ r) (hU e he)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hedge_card : #H.edges = P.n :=
        (Finset.card_bij (fun i _ ↦ P.edges i) (fun i _ ↦ P.edges_mem i)
          (fun _ _ _ _ h ↦ P.edges_injective h)
          (fun e he ↦ let ⟨i, hi⟩ := P.edges_cover e he; ⟨i, Finset.mem_univ i, hi⟩)).symm.trans
          (by simp)
      rw [hedge_card]
    have hid := add_two_mul_pathP3Count_eq P
    rw [hsum_e, hk2] at hid
    dsimp [δ']; omega
  refine ⟨hU, hk2, hp3, ?_⟩
  rw [unifiedCharpoly_unifiedPath P R, hk2, hp3]

/-- **Corollary 7.2 (multiset spectrum, `Part1.tex`, lines 726--743)**: for a `2r`-uniform
unified path with `∀ i, #(P.parts i) = r` (`1 < r`), `unifiedSpectrum H` decomposes with `K_2`
multiplicity `δ` and `P_3` multiplicity `δ*`. -/
theorem unifiedSpectrum_uniform_unifiedPath (P : UnifiedPath H) {r : ℕ} (hr : 1 < r)
    (hunif : ∀ i : Fin (P.n + 1), #(P.parts i) = r) :
    let δ₁ :=
      (∑ l₁ ∈ Finset.Ico 1 r, ∑ l₂ ∈ Finset.Ico 1 r, r.choose l₁ * r.choose l₂) / 2
    let δ := P.n * δ₁ + 2 ^ (r + 1) - 4
    let δ' :=
      (P.n * (∑ j ∈ Finset.Ico 1 r, (2 * r).choose j + (2 * r).choose r / 2) - (δ + P.n)) / 2
    H.IsUniform (2 * r) ∧ pathK2Count P = δ ∧ pathP3Count P = δ' ∧
      unifiedSpectrum H =
        Multiset.map (fun k : ℕ ↦ 2 * Real.cos (Real.pi * (k : ℝ) / ((P.n : ℝ) + 2)))
            (Finset.Icc 1 (P.n + 1)).val +
          Multiset.replicate δ 1 + Multiset.replicate δ (-1) +
          Multiset.replicate δ' 0 + Multiset.replicate δ' (Real.sqrt 2) +
          Multiset.replicate δ' (-Real.sqrt 2) := by
  intro δ₁ δ δ'
  have h := unifiedCharpoly_uniform_unifiedPath P hr hunif ℝ
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [unifiedSpectrum_unifiedPath P, h.2.1, h.2.2.1]

/-- Concrete non-graph `4`-uniform unified path of length `2` (`n = 2, r = 2`) on `Fin 6` with
parts `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def nonGraphPathWitness : MultiHypergraph (Fin 6) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2, 3}
    | 1 => {2, 3, 4, 5}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := absurd (Finset.mem_univ e) he

lemma nonGraphPathWitness_def :
    nonGraphPathWitness.verts = Finset.univ ∧ nonGraphPathWitness.edges = Finset.univ ∧
      nonGraphPathWitness.inc 0 = {0, 1, 2, 3} ∧
      nonGraphPathWitness.inc 1 = {2, 3, 4, 5} := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit `UnifiedPath` witness structure for `nonGraphPathWitness` (`n = 2, r = 2`). -/
def nonGraphPathWitnessPath : UnifiedPath nonGraphPathWitness where
  n := 2
  two_le_n := le_rfl
  parts := ![{0, 1}, {2, 3}, {4, 5}]
  parts_nonempty := fun i ↦ by fin_cases i <;> decide
  parts_pairwise_disjoint := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  edges := id
  edges_injective := Function.injective_id
  edges_mem := fun _ ↦ Finset.mem_univ _
  edges_cover := fun e _ ↦ ⟨e, rfl⟩
  inc_edges := fun i ↦ by
    rw [Subsingleton.elim (Classical.decEq (Fin 6)) inferInstance]
    fin_cases i <;> decide
  verts_covered := fun v _ ↦ by
    fin_cases v <;>
      first | exact ⟨0, Finset.mem_univ _, by decide⟩ | exact ⟨1, Finset.mem_univ _, by decide⟩

/-- Joint non-vacuity witness on `nonGraphPathWitness` (`n = 2, r = 2`) verifying simplicity,
non-graph `4`-uniformity, Theorem 7.2, Corollary 7.2 (`δ₁ = 2`, `δ = 8`, `δ* = 2`), and exact
eigenvalue multiplicities (including overlap at `0, ±√2` with `P_3` contributing `1` each and
the two `P_3` components contributing `2` each, for total multiplicities `3, 3, 3, 8, 8` summing
to `eIndex = 25`). -/
theorem nonGraphPathWitness_spec :
    nonGraphPathWitness.IsUniform 4 ∧ IsUnifiedPath nonGraphPathWitness ∧
      IsSimple nonGraphPathWitness ∧
      pathK2Count nonGraphPathWitnessPath = 8 ∧
      pathP3Count nonGraphPathWitnessPath = 2 ∧
      eIndex nonGraphPathWitness = 25 ∧
      unifiedCharpoly ℝ nonGraphPathWitness =
        ((SimpleGraph.pathGraph 3).adjMatrix ℝ).charpoly *
          (Polynomial.X ^ 2 - 1) ^ 8 * (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ 2 ∧
      (unifiedSpectrum nonGraphPathWitness).count 1 = 8 ∧
      (unifiedSpectrum nonGraphPathWitness).count (-1) = 8 ∧
      (unifiedSpectrum nonGraphPathWitness).count 0 = 3 ∧
      (unifiedSpectrum nonGraphPathWitness).count (Real.sqrt 2) = 3 ∧
      (unifiedSpectrum nonGraphPathWitness).count (-Real.sqrt 2) = 3 := by
  have hunif : ∀ i : Fin (nonGraphPathWitnessPath.n + 1),
      #(nonGraphPathWitnessPath.parts i) = 2 := fun i ↦ by fin_cases i <;> rfl
  have hn : nonGraphPathWitnessPath.n = 2 := rfl
  have hcor := unifiedSpectrum_uniform_unifiedPath nonGraphPathWitnessPath (r := 2) (by decide)
    hunif
  have hδ₁ :
      (∑ l₁ ∈ Finset.Ico 1 2, ∑ l₂ ∈ Finset.Ico 1 2, (2 : ℕ).choose l₁ * (2 : ℕ).choose l₂) / 2 =
        2 := by decide
  have hδ : 2 * 2 + 2 ^ 3 - 4 = 8 := by decide
  have hδ' :
      (2 * (∑ j ∈ Finset.Ico 1 2, (4 : ℕ).choose j + (4 : ℕ).choose 2 / 2) - (8 + 2)) / 2 = 2 := by
    decide
  have hk2 : pathK2Count nonGraphPathWitnessPath = 8 := by
    have h := hcor.2.1
    rwa [hn, hδ₁, show 2 * 2 + 2 ^ (2 + 1) - 4 = 8 by decide] at h
  have hp3 : pathP3Count nonGraphPathWitnessPath = 2 := by
    have h := hcor.2.2.1
    rwa [hn, hδ₁, hδ, hδ'] at h
  have hchar : unifiedCharpoly ℝ nonGraphPathWitness =
      ((SimpleGraph.pathGraph 3).adjMatrix ℝ).charpoly *
        (Polynomial.X ^ 2 - 1) ^ 8 * (Polynomial.X ^ 3 - 2 * Polynomial.X) ^ 2 := by
    have h := unifiedCharpoly_unifiedPath nonGraphPathWitnessPath ℝ
    rwa [hn, hk2, hp3] at h
  have he : eIndex nonGraphPathWitness = 25 := by
    rw [← card_unifiedSpectrum, hcor.2.2.2, hn, hδ₁,
      show 2 * 2 + 2 ^ (2 + 1) - 4 = 8 by decide, hδ']
    simp [Multiset.card_map]
  have hp3_roots : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate 1 (0 : ℝ) + Multiset.replicate 1 (Real.sqrt 2) +
        Multiset.replicate 1 (-Real.sqrt 2) := by
    rw [charpoly_adjMatrix_pathGraph_three ℝ]
    simpa [pow_one] using roots_charpoly_pathGraph_three_pow 1
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1s : (1 : ℝ) ≠ Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have hm1s : (-1 : ℝ) ≠ Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have h1ms : (1 : ℝ) ≠ -Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have hm1ms : (-1 : ℝ) ≠ -Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h; norm_num [hsq2] at hsq
  have hsms : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
  refine ⟨hcor.1, nonempty_unifiedPath_iff_isUnifiedPath.mp ⟨nonGraphPathWitnessPath⟩,
    isSimple_of_unifiedPath nonGraphPathWitnessPath, hk2, hp3, he, hchar, ?_, ?_, ?_, ?_, ?_⟩
  · rw [count_unifiedSpectrum_unifiedPath_one nonGraphPathWitnessPath, hn, hk2, hp3_roots]
    simp [h1s, h1ms]
  · rw [count_unifiedSpectrum_unifiedPath_neg_one nonGraphPathWitnessPath, hn, hk2, hp3_roots]
    simp [hm1s, hm1ms]
  · rw [count_unifiedSpectrum_unifiedPath_zero nonGraphPathWitnessPath, hn, hp3, hp3_roots]
    simp [hpos.ne]
  · rw [count_unifiedSpectrum_unifiedPath_sqrt_two nonGraphPathWitnessPath, hn, hp3, hp3_roots]
    simp [hpos.ne', hsms]
  · rw [count_unifiedSpectrum_unifiedPath_neg_sqrt_two nonGraphPathWitnessPath, hn, hp3, hp3_roots]
    simp [neg_ne_zero.mpr hpos.ne', hsms.symm]

end Theorem72AndCorollary72

end Papers.arxiv_2411_07214
