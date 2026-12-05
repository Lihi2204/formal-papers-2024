module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2406_10145.PlanEquivalence
public import Papers.arxiv_2406_10145.Rank1Lattices

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Admissibility Equivalences and Measurement Matrices for Isotropic Simplices

Equivalences and reduced characterizations for rank-1 lattice admissibility on isotropic simplices
`\mathcal{S}_{\mathbf{1},k}`, greedy coordinate-shifting infrastructure, and rank-1 cosine and
dual-cosine measurement matrix formulations, formalized under standard Lean axioms.

We develop a weighted disjointification and greedy coordinate-shifting reduction (reused downstream
for anisotropic simplices) and establish the full isotropic simplex plan equivalence between Plan 0
on `\mathcal{S}_{\mathbf{1},2k}`, Plan A on `\mathcal{S}_{\mathbf{1},k}`, Plan B on
`\mathcal{S}_{\mathbf{1},k}`, and Plan C on `\mathcal{S}_{\mathbf{1},k}` augmented by
`2 k z_j \not\equiv 0 \pmod{n}` (automatically redundant for odd `n`), along with the resulting
minimal node-count equalities. We prove maximal-degree and adjacent-degree characterizations of
isotropic Plan A admissibility—including support-overlap cardinalities at most `1`—for all positive
moduli `n > 0` (with `\sigma(h) \neq h'`) and for odd moduli (with `h' \neq h`), accompanied by a
2D even-modulus counterexample separating the two. Finally, we introduce the rank-1 measurement
matrices `\Phi_\alpha` and `\Phi_\beta` and prove the matrix equivalence chain and maximal-column /
adjacent-block Gram sufficiency criteria.

## Main declarations

- `Papers.arxiv_2406_10145.exists_disjoint_reduction_weighted`,
  `Papers.arxiv_2406_10145.prefixNatSum`, `Papers.arxiv_2406_10145.greedyShift`,
  `Papers.arxiv_2406_10145.greedyShift_weighted_step`,
  `Papers.arxiv_2406_10145.greedyShift_props`:
  weighted disjointification and greedy coordinate-shifting reduction.
- `Papers.arxiv_2406_10145.isAdmissible_planB_isoSimplexSet_iff`,
  `Papers.arxiv_2406_10145.isAdmissible_planB_isoSimplexSet_iff_planC_of_odd`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_plan0_two_mul`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_planB`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_planC_and_two_mul`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_planC_of_odd`,
  `Papers.arxiv_2406_10145.nStarZ_planA_isoSimplexSet_eq_planB`,
  `Papers.arxiv_2406_10145.nStar_planA_isoSimplexFinset_eq_planB`,
  `Papers.arxiv_2406_10145.nStar_planA_isoSimplexFinset_eq_planC_of_odd`: isotropic simplex plan
  equivalences and minimal node-count equalities.
- `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_maximal_support_le_one`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_maximal`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd_support_le_one`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_adj_deg_support_le_one`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_adj_deg`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd_support_le_one`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd`,
  `Papers.arxiv_2406_10145.simplex_planA_even_counterexample`: maximal-degree and adjacent-degree
  isotropic Plan A characterizations (general `n > 0` and odd `n`) and 2D even-modulus
  counterexample.
- `Papers.arxiv_2406_10145.rank1PhiAlpha`, `Papers.arxiv_2406_10145.rank1PhiBeta`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_transpose_mulVec_one_apply`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_transpose_mul_self_apply`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_transpose_mul_beta_apply`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_transpose_mulVec_one_eq_iff`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_transpose_mul_self_eq_one_iff`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_transpose_mul_beta_eq_one_iff`,
  `Papers.arxiv_2406_10145.rank1_isoSimplex_matrix_tfae`,
  `Papers.arxiv_2406_10145.rank1_isoSimplex_matrix_tfae_of_odd`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_isoSimplex_gram_eq_one_iff_maximal_cols`,
  `Papers.arxiv_2406_10145.rank1PhiAlpha_isoSimplex_gram_eq_one_iff_adj_deg_blocks`: rank-1
  cosine and dual-cosine measurement matrices, equivalence chain, and block-Gram sufficiency.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`, Section 4.2, footnote 3,
  Eq. `(4.9)`, lines 1104–1224): isotropic simplex Plan A/B/C/0 equivalences, maximal-degree and
  adjacent-degree Plan A characterizations with at-most-one support overlap, measurement matrices
  `\Phi_\alpha` and `\Phi_\beta`, Eq. `(4.9)`, and block-matrix sufficiency.

## Formalization Notes

- In `arXiv:2406.10145v2` (Section 4.2, Eqs. `(4.7)` and `(4.8)`, `\label{simplex_planA_1}` and
  `\label{simplex_planA_2}`, lines 1181–1193), the reduced characterizations of Plan A admissibility
  on `\mathcal{S}_{\mathbf{1},k}` are stated with `h' \neq h \in \mathcal{S}_{\mathbf{1},k}` and
  `\sigma \in \mathcal{S}_h` without restricting `n` to be odd. For even `n`, the condition
  `h' \neq h` excludes self-sign-flip collisions `\sigma(h) \cdot z \equiv_n h \cdot z` with
  `\sigma(h) \neq h`; on `\mathcal{S}_{\mathbf{1},1}` in dimension `2` with `n = 6` and
  `z = (3, 1)` (`simplex_planA_even_counterexample`), `6 > \#\mathcal{M}(\mathcal{S}_{\mathbf{1},1})
  = 5` and both literal `(4.7)` and `(4.8)` hold, yet `(6, (3, 1))` is not Plan A admissible
  because `(1, 0) \cdot z \equiv (-1, 0) \cdot z \pmod{6}`. Both characterizations hold as stated
  when `n` is odd (`isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd`,
  `isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd`), and hold for all `n > 0` when `h' \neq h`
  is replaced by `\sigma(h) \neq h'` (`isAdmissible_planA_isoSimplexSet_iff_maximal`,
  `isAdmissible_planA_isoSimplexSet_iff_adj_deg`).
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2406_10145

/-! ### 1. Disjointification and Greedy Coordinate-Shifting Infrastructure -/

private theorem dotProduct_sub_modEq_zero_iff {d : ℕ} {h h' z : Fin d → ℤ} {m : ℤ} :
    dotProduct (h - h') z ≡ 0 [ZMOD m] ↔ dotProduct h z ≡ dotProduct h' z [ZMOD m] := by
  rw [sub_dotProduct]
  exact ⟨fun hm ↦ by simpa using hm.add_right (dotProduct h' z),
    fun hm ↦ by simpa using hm.sub_right (dotProduct h' z)⟩

private theorem two_mul_modEq_zero_iff_of_odd {n : ℕ} (hn : Odd n) {x : ℤ} :
    2 * x ≡ 0 [ZMOD (n : ℤ)] ↔ x ≡ 0 [ZMOD (n : ℤ)] := by
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ by simpa using hmod.mul_left 2⟩
  rw [Int.modEq_zero_iff_dvd] at hmod ⊢
  rcases hmod with ⟨q, hq⟩; rcases hn with ⟨m, rfl⟩
  have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  rw [hcast] at hq ⊢
  refine ⟨((m : ℤ) + 1) * q - x, ?_⟩
  calc x = ((m : ℤ) + 1) * (2 * x) - x * (2 * (m : ℤ) + 1) := by ring
    _ = (2 * (m : ℤ) + 1) * (((m : ℤ) + 1) * q - x) := by rw [hq]; ring

/-- Dot product of a cast coordinate-multiple `m e_j` with `z` equals `m z_j`. -/
theorem dotProduct_natToIntMulti_single {d : ℕ} (j : Fin d) (m : ℕ) (z : Fin d → ℤ) :
    dotProduct (natToIntMulti (Pi.single j m)) z = (m : ℤ) * z j := by
  simp only [dotProduct, natToIntMulti_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Disjoint-support nonnegative reduction of a modular collision `h' \cdot z \equiv h \cdot z
\pmod{n}` between distinct integer multi-indices `h \neq h'`, controlling weighted `\ell_1` norms
and joint coordinate supports. -/
theorem exists_disjoint_reduction_weighted {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 ≤ w j) {n : ℕ} {z h h' : Fin d → ℤ} (hne : h ≠ h')
    (hmod : dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)]) :
    ∃ x x' : Fin d → ℕ, Disjoint (coordSupport x) (coordSupport x') ∧ x ≠ x' ∧
      weightedL1NormNat w x ≤ weightedL1NormNat w x' ∧
      weightedL1NormNat w x + weightedL1NormNat w x' ≤
        weightedL1NormInt w h + weightedL1NormInt w h' ∧
      coordSupport x ∪ coordSupport x' ⊆ intCoordSupport h ∪ intCoordSupport h' ∧
      dotProduct (natToIntMulti x') z ≡ dotProduct (natToIntMulti x) z [ZMOD (n : ℤ)] := by
  let a : Fin d → ℕ := fun j ↦ (h j - h' j).toNat
  let b : Fin d → ℕ := fun j ↦ (h' j - h j).toNat
  have hdisj : Disjoint (coordSupport a) (coordSupport b) := by
    rw [Finset.disjoint_left]; intro j hja hjb
    simp only [mem_coordSupport, a, b] at hja hjb; omega
  have hdiff : natToIntMulti b - natToIntMulti a = h' - h := funext fun j ↦ by
    simp only [Pi.sub_apply, natToIntMulti_apply, a, b]; omega
  have hab_ne : a ≠ b := fun heq ↦ hne <| by
    have h0 : h' - h = 0 := by rw [← hdiff, heq, sub_self]
    exact (sub_eq_zero.mp h0).symm
  have hab_sum : weightedL1NormNat w a + weightedL1NormNat w b ≤
      weightedL1NormInt w h + weightedL1NormInt w h' := by
    simp only [weightedL1NormNat_def, weightedL1NormInt_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_nat : a j + b j ≤ (h j).natAbs + (h' j).natAbs := by dsimp [a, b]; omega
    have hj_real : (a j : ℝ) + (b j : ℝ) ≤ |(h j : ℝ)| + |(h' j : ℝ)| := by
      have h1 : |(h j : ℝ)| = ((h j).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h2 : |(h' j : ℝ)| = ((h' j).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1, h2]; exact_mod_cast hj_nat
    have hmul := mul_le_mul_of_nonneg_left hj_real (hw j)
    linarith
  have hab_supp : coordSupport a ∪ coordSupport b ⊆ intCoordSupport h ∪ intCoordSupport h' := by
    intro j hj
    simp only [Finset.mem_union, mem_coordSupport, mem_intCoordSupport, a, b] at hj ⊢
    by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
    rcases hj with hj | hj <;> omega
  have hab_mod : dotProduct (natToIntMulti b) z ≡ dotProduct (natToIntMulti a) z [ZMOD (n : ℤ)] :=
    dotProduct_sub_modEq_zero_iff.mp (by rw [hdiff]; exact dotProduct_sub_modEq_zero_iff.mpr hmod)
  rcases le_total (weightedL1NormNat w a) (weightedL1NormNat w b) with hle | hle
  · exact ⟨a, b, hdisj, hab_ne, hle, hab_sum, hab_supp, hab_mod⟩
  · exact ⟨b, a, hdisj.symm, hab_ne.symm, hle, by linarith,
      by simpa [Finset.union_comm] using hab_supp, hab_mod.symm⟩

private theorem exists_disjoint_reduction_nat {d n : ℕ} {z h h' : Fin d → ℤ} (hne : h ≠ h')
    (hmod : dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)]) :
    ∃ x x' : Fin d → ℕ, Disjoint (coordSupport x) (coordSupport x') ∧ x ≠ x' ∧
      ∑ j, x j ≤ ∑ j, x' j ∧
      ∑ j, x j + ∑ j, x' j ≤ ∑ j, intAbsMulti h j + ∑ j, intAbsMulti h' j ∧
      dotProduct (natToIntMulti x') z ≡ dotProduct (natToIntMulti x) z [ZMOD (n : ℤ)] := by
  obtain ⟨x, x', hdisj, hxx', hle, hsum, _, hxm⟩ :=
    exists_disjoint_reduction_weighted (w := fun _ : Fin d ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hne hmod
  have h1 : ∀ u : Fin d → ℕ, weightedL1NormNat (fun _ ↦ (1 : ℝ)) u = ((∑ j, u j : ℕ) : ℝ) :=
    fun u ↦ by simp [weightedL1NormNat_def]
  have h2 : ∀ u : Fin d → ℤ,
      weightedL1NormInt (fun _ ↦ (1 : ℝ)) u = ((∑ j, intAbsMulti u j : ℕ) : ℝ) := fun u ↦ by
    rw [← weightedL1NormNat_intAbsMulti]; exact h1 (intAbsMulti u)
  rw [h1 x, h1 x'] at hle
  rw [h1 x, h1 x', h2 h, h2 h'] at hsum
  exact ⟨x, x', hdisj, hxx', by exact_mod_cast hle, by exact_mod_cast hsum, hxm⟩

/-- Strict prefix coordinate sum `\sum_{i < j} x'_i` of a natural multi-index `x' : Fin d → ℕ`. -/
def prefixNatSum {d : ℕ} (x' : Fin d → ℕ) (j : Fin d) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < j), x' i

theorem prefixNatSum_def {d : ℕ} (x' : Fin d → ℕ) (j : Fin d) :
    prefixNatSum x' j = ∑ i ∈ Finset.univ.filter (· < j), x' i := rfl

private theorem prefixNatSum_add_self {d : ℕ} (x' : Fin d → ℕ) (j : Fin d) :
    prefixNatSum x' j + x' j = ∑ i ∈ Finset.univ.filter (· ≤ j), x' i := by
  have hfilt : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnot : j ∉ Finset.univ.filter (· < j) := by simp
  rw [hfilt, Finset.sum_insert hnot, prefixNatSum, add_comm]

private theorem prefixNatSum_add_le_of_lt {d : ℕ} (x' : Fin d → ℕ) {i j : Fin d} (hij : i < j) :
    prefixNatSum x' i + x' i ≤ prefixNatSum x' j := by
  rw [prefixNatSum_add_self, prefixNatSum]
  refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact lt_of_le_of_lt hr hij

private theorem prefixNatSum_add_le_total {d : ℕ} (x' : Fin d → ℕ) (j : Fin d) :
    prefixNatSum x' j + x' j ≤ ∑ i : Fin d, x' i := by
  rw [prefixNatSum_add_self]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Greedy coordinate-by-coordinate truncation extracting `t` units of `\ell_1` mass from `x'` in
increasing coordinate order. -/
def greedyShift {d : ℕ} (x' : Fin d → ℕ) (t : ℕ) : Fin d → ℕ :=
  fun j ↦ min (x' j) (t - prefixNatSum x' j)

theorem greedyShift_def {d : ℕ} (x' : Fin d → ℕ) (t : ℕ) :
    greedyShift x' t = fun j ↦ min (x' j) (t - prefixNatSum x' j) := rfl

theorem greedyShift_apply {d : ℕ} (x' : Fin d → ℕ) (t : ℕ) (j : Fin d) :
    greedyShift x' t j = min (x' j) (t - prefixNatSum x' j) := rfl

/-- `greedyShift x' t` is pointwise bounded above by `x'`. -/
theorem greedyShift_le {d : ℕ} (x' : Fin d → ℕ) (t : ℕ) : greedyShift x' t ≤ x' :=
  fun _ ↦ min_le_left _ _

@[simp]
theorem greedyShift_zero {d : ℕ} (x' : Fin d → ℕ) : greedyShift x' 0 = 0 :=
  funext fun j ↦ by simp [greedyShift]

/-- At step `t = \sum_i x'_i`, `greedyShift x' t` recovers all of `x'`. -/
theorem greedyShift_total {d : ℕ} (x' : Fin d → ℕ) :
    greedyShift x' (∑ i, x' i) = x' := funext fun j ↦ by
  have h := prefixNatSum_add_le_total x' j
  simp only [greedyShift]; omega

private theorem greedyShift_isGreedy {d : ℕ} (x' : Fin d → ℕ) (t : ℕ) {i j : Fin d}
    (hij : i < j) (hj : greedyShift x' t j ≠ 0) : greedyShift x' t i = x' i := by
  have hle := prefixNatSum_add_le_of_lt x' hij
  simp only [greedyShift] at hj ⊢; omega

private theorem greedyShift_succ {d : ℕ} (x' : Fin d → ℕ) {t : ℕ} (ht : t < ∑ i, x' i) :
    ∃ j₀ ∈ coordSupport x', greedyShift x' (t + 1) = greedyShift x' t + Pi.single j₀ 1 := by
  have hd : 0 < d := by
    by_contra hd0; obtain rfl : d = 0 := by omega
    simp at ht
  let S : Finset (Fin d) := Finset.univ.filter fun j ↦ t < prefixNatSum x' j + x' j
  have hS : S.Nonempty := by
    let jMax : Fin d := ⟨d - 1, by omega⟩
    refine ⟨jMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [prefixNatSum_add_self]
    have huniv : Finset.univ.filter (· ≤ jMax) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, jMax]
      omega
    rwa [huniv]
  let j₀ := S.min' hS
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
  have hj₀_gt : t < prefixNatSum x' j₀ + x' j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hlt_le : ∀ i : Fin d, i < j₀ → prefixNatSum x' i + x' i ≤ t := fun i hi ↦ by
    have hnot : i ∉ S := fun hiS ↦ not_le.mpr hi (Finset.min'_le S i hiS)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  have hj₀_pre : prefixNatSum x' j₀ ≤ t := by
    by_cases h0 : j₀.val = 0
    · have hempty : Finset.univ.filter (· < j₀) = ∅ := by
        ext i; simp [Fin.lt_def, h0]
      simp [prefixNatSum, hempty]
    · let jPrev : Fin d := ⟨j₀.val - 1, by omega⟩
      have hlt_prev : jPrev < j₀ := by simp [Fin.lt_def, jPrev]; omega
      have hfilt_eq : Finset.univ.filter (· < j₀) = Finset.univ.filter (· ≤ jPrev) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
          jPrev]; omega
      rw [prefixNatSum, hfilt_eq, ← prefixNatSum_add_self]
      exact hlt_le jPrev hlt_prev
  refine ⟨j₀, mem_coordSupport.mpr (by omega), funext fun j ↦ ?_⟩
  rcases lt_trichotomy j j₀ with hlt | rfl | hgt
  · have hle := hlt_le j hlt
    simp only [Pi.add_apply, Pi.single_eq_of_ne hlt.ne, add_zero, greedyShift]; omega
  · simp only [Pi.add_apply, Pi.single_eq_same, greedyShift]; omega
  · have hle := prefixNatSum_add_le_of_lt x' hgt
    simp only [Pi.add_apply, Pi.single_eq_of_ne hgt.ne', add_zero, greedyShift]; omega

private theorem sum_greedyShift {d : ℕ} (x' : Fin d → ℕ) {t : ℕ} (ht : t ≤ ∑ i, x' i) :
    ∑ j, greedyShift x' t j = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨j₀, _, hstep⟩ := greedyShift_succ x' (Nat.lt_of_succ_le ht)
    rw [hstep]; simp [Pi.add_apply, Finset.sum_add_distrib, ih (Nat.le_of_succ_le ht)]

/-- Each increment `t \mapsto t + 1` below `\sum_i x'_i` increases the weighted `\ell_1` norm of
`greedyShift x' t` by `w j₀` for some `j₀ \in \mathrm{supp}(x')`. -/
theorem greedyShift_weighted_step {d : ℕ} (w : Fin d → ℝ) (x' : Fin d → ℕ) {t : ℕ}
    (ht : t < ∑ i, x' i) :
    ∃ j₀ ∈ coordSupport x',
      weightedL1NormNat w (greedyShift x' (t + 1)) =
        weightedL1NormNat w (greedyShift x' t) + w j₀ := by
  obtain ⟨j₀, hj₀, hstep⟩ := greedyShift_succ x' ht
  refine ⟨j₀, hj₀, ?_⟩
  rw [hstep, weightedL1NormNat_add, weightedL1NormNat_single, Nat.cast_one, mul_one]

/-- Weighted `\ell_1` norm of a pointwise difference `a - b` when `b \le a`. -/
theorem weightedL1NormNat_sub_of_le {d : ℕ} (w : Fin d → ℝ) {a b : Fin d → ℕ}
    (hle : b ≤ a) :
    weightedL1NormNat w (a - b) = weightedL1NormNat w a - weightedL1NormNat w b := by
  have hadd : (a - b) + b = a := funext fun j ↦ Nat.sub_add_cancel (hle j)
  linarith [weightedL1NormNat_add w (a - b) b, congrArg (weightedL1NormNat w) hadd]

/-- Structural invariants of the greedy-shifted pair `(y, y') = (x - s, x' - s)` for disjoint
distinct natural multi-indices `x \neq x'` and `s = greedyShift x' t`: absolute-value decomposition,
difference preservation, distinctness, union support preservation, support-overlap bound `\le 1`,
and rank-one characterization of `|y| = y'`. -/
theorem greedyShift_props {d : ℕ} {x x' : Fin d → ℕ}
    (hdisj : Disjoint (coordSupport x) (coordSupport x')) (hne : x ≠ x') (t : ℕ) :
    let s := greedyShift x' t
    let y : Fin d → ℤ := natToIntMulti x - natToIntMulti s
    let y' : Fin d → ℕ := x' - s
    intAbsMulti y = x + s ∧
      natToIntMulti y' - y = natToIntMulti x' - natToIntMulti x ∧
      y ≠ natToIntMulti y' ∧
      intCoordSupport y ∪ coordSupport y' = coordSupport x ∪ coordSupport x' ∧
      (coordSupport (intAbsMulti y) ∩ coordSupport y').card ≤ 1 ∧
      (intAbsMulti y = y' →
        x = 0 ∧ ∃ j₀ : Fin d, 1 ≤ s j₀ ∧ s = Pi.single j₀ (s j₀) ∧
          x' = Pi.single j₀ (2 * s j₀)) := by
  dsimp only
  have hs_le : ∀ j, greedyShift x' t j ≤ x' j := greedyShift_le x' t
  have hgreedy : ∀ {i j : Fin d}, i < j → greedyShift x' t j ≠ 0 → greedyShift x' t i = x' i :=
    fun hij hj ↦ greedyShift_isGreedy x' t hij hj
  set s := greedyShift x' t
  set y : Fin d → ℤ := natToIntMulti x - natToIntMulti s
  set y' : Fin d → ℕ := x' - s
  have hdisj_xs : ∀ j, x j = 0 ∨ s j = 0 := fun j ↦ by
    by_cases hx : x j = 0
    · exact Or.inl hx
    · right
      have hx'0 : x' j = 0 := by
        by_contra hx'
        exact Finset.disjoint_left.mp hdisj (mem_coordSupport.mpr hx) (mem_coordSupport.mpr hx')
      have := hs_le j; omega
  have habs : intAbsMulti y = x + s := funext fun j ↦ by
    simp only [intAbsMulti_apply, Pi.add_apply, Pi.sub_apply, natToIntMulti_apply, y]
    rcases hdisj_xs j with hx | hs
    · simp [hx]
    · simp [hs]
  have hdiff : natToIntMulti y' - y = natToIntMulti x' - natToIntMulti x := funext fun j ↦ by
    have hj := hs_le j
    simp only [Pi.sub_apply, natToIntMulti_apply, y, y']; omega
  have hy_ne : y ≠ natToIntMulti y' := fun heq ↦ hne <| by
    have h0 : natToIntMulti x' - natToIntMulti x = 0 := by rw [← hdiff, heq, sub_self]
    exact (injective_natToIntMulti (sub_eq_zero.mp h0)).symm
  have hsupp : intCoordSupport y ∪ coordSupport y' = coordSupport x ∪ coordSupport x' := by
    rw [← intCoordSupport_intAbsMulti, habs]
    ext j; simp only [Finset.mem_union, mem_coordSupport, Pi.add_apply, Pi.sub_apply, y']
    have hj := hs_le j; omega
  have hcard : (coordSupport (intAbsMulti y) ∩ coordSupport y').card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [habs, Finset.mem_inter, mem_coordSupport, Pi.add_apply, Pi.sub_apply, y'] at hi hj
    have his : s i ≠ 0 := by
      rcases hdisj_xs i with hx | hs
      · have := hi.1; omega
      · exfalso
        have hx_ne : x i ≠ 0 := by have := hi.1; omega
        have hx'_ne : x' i ≠ 0 := by have := hi.2; omega
        exact Finset.disjoint_left.mp hdisj
          (mem_coordSupport.mpr hx_ne) (mem_coordSupport.mpr hx'_ne)
    have hjs : s j ≠ 0 := by
      rcases hdisj_xs j with hx | hs
      · have := hj.1; omega
      · exfalso
        have hx_ne : x j ≠ 0 := by have := hj.1; omega
        have hx'_ne : x' j ≠ 0 := by have := hj.2; omega
        exact Finset.disjoint_left.mp hdisj
          (mem_coordSupport.mpr hx_ne) (mem_coordSupport.mpr hx'_ne)
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hgreedy hij hjs; have := hj.2; have := hi.2; omega
    · rfl
    · have := hgreedy hji his; have := hj.2; have := hi.2; omega
  refine ⟨habs, hdiff, hy_ne, hsupp, hcard, fun heq ↦ ?_⟩
  have heq' : x + s = x' - s := habs ▸ heq
  have hx0 : x = 0 := funext fun j ↦ by
    have hj := congr_fun heq' j
    have hle := hs_le j
    simp only [Pi.add_apply, Pi.sub_apply] at hj
    simp only [Pi.zero_apply]
    by_contra hxj
    have hx'0 : x' j = 0 := by
      by_contra hx'
      exact Finset.disjoint_left.mp hdisj (mem_coordSupport.mpr hxj) (mem_coordSupport.mpr hx')
    omega
  have hx'_eq : ∀ j, x' j = 2 * s j := fun j ↦ by
    have hj := congr_fun heq' j; have hle := hs_le j
    simp only [hx0, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, zero_add] at hj; omega
  have hs_card : (coordSupport s).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    simp only [mem_coordSupport] at hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hg := hgreedy hij hj; have h2 := hx'_eq i; omega
    · rfl
    · have hg := hgreedy hji hi; have h2 := hx'_eq j; omega
  have hs_ne : s ≠ 0 := fun hs0 ↦ hne <| by
    rw [hx0]; symm; ext j; rw [hx'_eq j, hs0]; simp
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt coordSupport_eq_empty_iff.mp hs_ne)
  have hs_single : s = Pi.single j₀ (s j₀) := funext fun j ↦ by
    by_cases hjj₀ : j = j₀
    · subst hjj₀; simp
    · simp only [Pi.single_eq_of_ne hjj₀]
      by_contra hsj
      exact hjj₀ (Finset.card_le_one.mp hs_card j (mem_coordSupport.mpr hsj) j₀ hj₀)
  refine ⟨hx0, j₀, Nat.pos_of_ne_zero (mem_coordSupport.mp hj₀), hs_single, funext fun j ↦ ?_⟩
  rw [hx'_eq j, hs_single]
  by_cases hjj₀ : j = j₀
  · subst hjj₀; simp
  · simp [Pi.single_eq_of_ne hjj₀]

private theorem exists_nat_first_step (P : ℕ → Prop) {M : ℕ} (hM : P M) :
    P 0 ∨ ∃ t < M, ¬ P t ∧ P (t + 1) := by
  classical
  induction M with
  | zero => exact Or.inl hM
  | succ m ih =>
    by_cases hm : P m
    · rcases ih hm with h0 | ⟨t, ht, hnt, hpt⟩
      · exact Or.inl h0
      · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hnt, hpt⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, hm, hM⟩

/-! ### 2. Isotropic Simplex Plan Equivalences -/

/-- For `1 ≤ k`, Plan B admissibility on `\mathcal{S}_{\mathbf{1},k}` is equivalent to Plan C
admissibility together with `2 k z_j \not\equiv 0 \pmod{n}` for all `j`. -/
theorem isAdmissible_planB_isoSimplexSet_iff {d k n : ℕ} (hk : 1 ≤ k) {z : Fin d → ℤ} :
    IsAdmissible .planB (isoSimplexSet (d := d) k) n z ↔
      IsAdmissible .planC (isoSimplexSet k) n z ∧
        ∀ j : Fin d, ¬ (2 * (k : ℤ) * z j ≡ 0 [ZMOD (n : ℤ)]) := by
  rw [← coe_isoSimplexFinset,
    isAdmissible_planB_finset_iff_planC_and_extremal (isLowerSet_isoSimplexFinset k),
    coe_isoSimplexFinset, extremalFinset_isoSimplexFinset]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h x hx hx0 ↦ ?_⟩
  · have hmem : Pi.single j k ∈ insert (0 : Fin d → ℕ)
        (Finset.univ.image fun i : Fin d ↦ Pi.single i k) :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hne : (Pi.single j k : Fin d → ℕ) ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 j; simp at this; omega
    simpa [dotProduct_natToIntMulti_single, mul_assoc] using h _ hmem hne
  · rcases Finset.mem_insert.mp hx with rfl | hximg
    · exact absurd rfl hx0
    · rcases Finset.mem_image.mp hximg with ⟨j, _, rfl⟩
      simpa [dotProduct_natToIntMulti_single, mul_assoc] using h j

/-- For odd `n`, Plan B and Plan C admissibility coincide on `\mathcal{S}_{\mathbf{1},k}`. -/
theorem isAdmissible_planB_isoSimplexSet_iff_planC_of_odd {d k n : ℕ} (hn : Odd n)
    {z : Fin d → ℤ} :
    IsAdmissible .planB (isoSimplexSet (d := d) k) n z ↔
      IsAdmissible .planC (isoSimplexSet k) n z :=
  isAdmissible_planB_iff_planC_of_odd (isLowerSet_isoSimplexSet k) hn

/-- Plan A admissibility on `\mathcal{S}_{\mathbf{1},k}` is equivalent to Plan 0 admissibility on
`\mathcal{S}_{\mathbf{1},2k}`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_plan0_two_mul {d k n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      IsAdmissible .plan0 (isoSimplexSet (2 * k)) n z := by
  rw [isAdmissible_planA_iff_plan0_add (isLowerSet_isoSimplexSet k), isoSimplexSet_add, two_mul]

/-- Plan A admissibility and Plan B admissibility are equivalent on every isotropic simplex
`\mathcal{S}_{\mathbf{1},k}`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_planB {d k n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      IsAdmissible .planB (isoSimplexSet k) n z := by
  refine ⟨IsAdmissible.planB_of_planA, fun hB ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨hB.pos, fun h hh h' hh' hne ↦ ?_⟩
    rw [mem_mirroredSet, mem_isoSimplexSet] at hh hh'
    have h0 : intAbsMulti h = 0 := funext fun j ↦ by
      have := Finset.single_le_sum (f := intAbsMulti h) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      simp only [Pi.zero_apply]; omega
    have h0' : intAbsMulti h' = 0 := funext fun j ↦ by
      have := Finset.single_le_sum (f := intAbsMulti h') (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      simp only [Pi.zero_apply]; omega
    exact absurd ((intAbsMulti_eq_zero_iff.mp h0).trans (intAbsMulti_eq_zero_iff.mp h0').symm) hne
  · obtain ⟨hC, h2k⟩ := (isAdmissible_planB_isoSimplexSet_iff hk).mp hB
    refine ⟨hB.pos, fun h hh h' hh' hne hmod ↦ ?_⟩
    rw [mem_mirroredSet, mem_isoSimplexSet] at hh hh'
    obtain ⟨x, x', hdisj, hxx', hx_le, hx_sum, hx_mod⟩ :=
      exists_disjoint_reduction_nat hne hmod.symm
    have hx_mem : x ∈ isoSimplexSet k := by rw [mem_isoSimplexSet]; omega
    by_cases hx'_le : ∑ j, x' j ≤ k
    · exact hC.2 x hx_mem x' (mem_isoSimplexSet.mpr hx'_le) 1 (one_mem_signFlips x) hxx'
        (by simpa [applySign_one] using hx_mod.symm)
    · push Not at hx'_le
      let t := ∑ j, x' j - k
      have ht_le : t ≤ ∑ j, x' j := Nat.sub_le _ _
      have hs_le : ∀ j, greedyShift x' t j ≤ x' j := greedyShift_le x' t
      have hs_sum : ∑ j, greedyShift x' t j = t := sum_greedyShift x' ht_le
      obtain ⟨habs, hdiff, _, _, _, hcol⟩ := greedyShift_props hdisj hxx' t
      set s := greedyShift x' t
      set y : Fin d → ℤ := natToIntMulti x - natToIntMulti s
      set y' : Fin d → ℕ := x' - s
      have hy'_sum : ∑ j, y' j = k := by
        have hadd : ∑ j, y' j + ∑ j, s j = ∑ j, x' j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hs_le j)
        omega
      have hy_sum : ∑ j, intAbsMulti y j ≤ k := by
        rw [habs]; simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
      have hy_mod : dotProduct (applySign (intSign y) (intAbsMulti y)) z ≡
          dotProduct (natToIntMulti y') z [ZMOD (n : ℤ)] := by
        rw [applySign_intSign_intAbsMulti]
        exact (dotProduct_sub_modEq_zero_iff.mp
          (by rw [hdiff]; exact dotProduct_sub_modEq_zero_iff.mpr hx_mod)).symm
      by_cases hy_eq : intAbsMulti y = y'
      · obtain ⟨hx0, j₀, _, hs_sing, hx'_sing⟩ := hcol hy_eq
        have hsk : s j₀ = k := by
          have h1 : ∑ j, s j = s j₀ := by rw [hs_sing]; simp
          have h2 : ∑ j, s j = ∑ j, y' j := by rw [← hy_eq, habs, hx0, zero_add]
          omega
        have h2mod : 2 * (k : ℤ) * z j₀ ≡ 0 [ZMOD (n : ℤ)] := by
          rw [hx0, hx'_sing, hsk, natToIntMulti_zero, zero_dotProduct,
            dotProduct_natToIntMulti_single] at hx_mod
          simpa [Nat.cast_mul, mul_assoc] using hx_mod
        exact h2k j₀ h2mod
      · exact hC.2 (intAbsMulti y) (mem_isoSimplexSet.mpr hy_sum) y'
          (mem_isoSimplexSet.mpr (le_of_eq hy'_sum)) (intSign y) (intSign_mem_signFlips y)
          hy_eq hy_mod

/-- For `1 ≤ k`, Plan A admissibility on `\mathcal{S}_{\mathbf{1},k}` is equivalent to Plan C
admissibility together with `2 k z_j \not\equiv 0 \pmod{n}` for all `j`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_planC_and_two_mul {d k n : ℕ} (hk : 1 ≤ k)
    {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      IsAdmissible .planC (isoSimplexSet k) n z ∧
        ∀ j : Fin d, ¬ (2 * (k : ℤ) * z j ≡ 0 [ZMOD (n : ℤ)]) :=
  isAdmissible_planA_isoSimplexSet_iff_planB.trans (isAdmissible_planB_isoSimplexSet_iff hk)

/-- For odd `n`, Plan A admissibility and Plan C admissibility are equivalent on
`\mathcal{S}_{\mathbf{1},k}`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_planC_of_odd {d k n : ℕ} (hn : Odd n)
    {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      IsAdmissible .planC (isoSimplexSet k) n z :=
  isAdmissible_planA_isoSimplexSet_iff_planB.trans
    (isAdmissible_planB_isoSimplexSet_iff_planC_of_odd hn)

/-- Equality of vector-fixed minimal node counts `n^*_A(\mathcal{S}_{\mathbf{1},k}, z) =
n^*_B(\mathcal{S}_{\mathbf{1},k}, z)`. -/
theorem nStarZ_planA_isoSimplexSet_eq_planB {d k : ℕ} (z : Fin d → ℤ) :
    nStarZ .planA (isoSimplexSet (d := d) k) z = nStarZ .planB (isoSimplexSet k) z := by
  simp_rw [nStarZ_def, isAdmissible_planA_isoSimplexSet_iff_planB]

/-- Equality of minimal node counts `n^*_A(\mathcal{S}_{\mathbf{1},k}) =
n^*_B(\mathcal{S}_{\mathbf{1},k})`. -/
theorem nStar_planA_isoSimplexFinset_eq_planB {d k : ℕ} :
    nStar .planA (isoSimplexFinset (d := d) k) = nStar .planB (isoSimplexFinset (d := d) k) := by
  obtain ⟨z, hz⟩ := exists_isAdmissible_nStar .planB (isoSimplexFinset (d := d) k)
  rw [coe_isoSimplexFinset] at hz
  have hA : IsAdmissible .planA ((isoSimplexFinset (d := d) k : Finset _) : Set _)
      (nStar .planB (isoSimplexFinset (d := d) k)) z := by
    rw [coe_isoSimplexFinset]; exact isAdmissible_planA_isoSimplexSet_iff_planB.mpr hz
  exact le_antisymm (nStar_le_of_isAdmissible hA) (nStar_planB_le_planA _)

/-- When `n^*_C(\mathcal{S}_{\mathbf{1},k})` is odd, `n^*_A(\mathcal{S}_{\mathbf{1},k}) =
n^*_C(\mathcal{S}_{\mathbf{1},k})`. -/
theorem nStar_planA_isoSimplexFinset_eq_planC_of_odd {d k : ℕ}
    (hodd : Odd (nStar .planC (isoSimplexFinset (d := d) k))) :
    nStar .planA (isoSimplexFinset (d := d) k) = nStar .planC (isoSimplexFinset (d := d) k) := by
  rw [nStar_planA_isoSimplexFinset_eq_planB,
    nStar_planB_eq_planC_of_odd (isLowerSet_isoSimplexFinset k) hodd]

/-! ### 3. Reduced Isotropic Plan A Characterizations and Even-Modulus Counterexample -/

private theorem card_inter_add_single_le_one {d : ℕ} {x x' : Fin d → ℕ}
    (hdisj : Disjoint (coordSupport x) (coordSupport x')) (j₀ : Fin d) (δ : ℕ) :
    (coordSupport (x + Pi.single j₀ δ) ∩ coordSupport (x' + Pi.single j₀ δ)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  have hsub : ∀ r ∈ coordSupport (x + Pi.single j₀ δ) ∩ coordSupport (x' + Pi.single j₀ δ),
      r = j₀ := fun r hr ↦ by
    by_contra hrne
    simp only [Finset.mem_inter, mem_coordSupport, Pi.add_apply, Pi.single_eq_of_ne hrne,
      add_zero] at hr
    exact Finset.disjoint_left.mp hdisj (mem_coordSupport.mpr hr.1) (mem_coordSupport.mpr hr.2)
  exact (hsub i hi).trans (hsub j hj).symm

/-- General-modulus maximal-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` with support overlap at most `1`: for `0 < n`, Plan A holds iff
`h' \cdot z \not\equiv \sigma(h) \cdot z \pmod{n}` whenever `\|h'\|_{\ell_1} = k`,
`\#(\mathrm{supp}(h) \cap \mathrm{supp}(h')) \le 1`, and `\sigma(h) \neq h'`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_maximal_support_le_one {d k n : ℕ} (hn : 0 < n)
    {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        ∑ j, h' j = k → (coordSupport h ∩ coordSupport h').card ≤ 1 →
        ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA h hh h' hh' _ _ σ hσ hne ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) hne.symm, fun hcond ↦ ?_⟩
  refine ⟨hn, fun h hh h' hh' hne hmod ↦ ?_⟩
  rw [mem_mirroredSet, mem_isoSimplexSet] at hh hh'
  obtain ⟨x, x', hdisj, hxx', hx_le, hx_sum, hx_mod⟩ :=
    exists_disjoint_reduction_nat hne hmod.symm
  have hd : 0 < d := by
    by_contra hd0; obtain rfl : d = 0 := by omega
    exact hxx' (Subsingleton.elim x x')
  by_cases hx'_le : ∑ j, x' j ≤ k
  · let j₀ : Fin d := ⟨0, hd⟩
    let δ := k - ∑ j, x' j
    let y := x + Pi.single j₀ δ
    let y' := x' + Pi.single j₀ δ
    have hy_sum : ∑ j, y j ≤ k := by simp [y, Pi.add_apply, Finset.sum_add_distrib, δ]; omega
    have hy'_sum : ∑ j, y' j = k := by simp [y', Pi.add_apply, Finset.sum_add_distrib, δ]; omega
    have hy_ne : applySign 1 y ≠ natToIntMulti y' := fun heq ↦ hxx' <| by
      rw [applySign_one, natToIntMulti_inj] at heq
      exact funext fun j ↦ by
        have := congr_fun heq j; simp only [y, y', Pi.add_apply] at this; omega
    have hy_mod :
        dotProduct (natToIntMulti y') z ≡ dotProduct (applySign 1 y) z [ZMOD (n : ℤ)] := by
      rw [applySign_one, ← dotProduct_sub_modEq_zero_iff]
      have hsub : natToIntMulti y' - natToIntMulti y = natToIntMulti x' - natToIntMulti x := by
        ext j
        simp only [y, y', Pi.sub_apply, natToIntMulti_apply, Pi.add_apply, Nat.cast_add]; ring
      rw [hsub]; exact dotProduct_sub_modEq_zero_iff.mpr hx_mod
    exact hcond y (mem_isoSimplexSet.mpr hy_sum) y' (mem_isoSimplexSet.mpr (le_of_eq hy'_sum))
      hy'_sum (card_inter_add_single_le_one hdisj j₀ δ) 1 (one_mem_signFlips y) hy_ne hy_mod
  · push Not at hx'_le
    let t := ∑ j, x' j - k
    have hs_le : ∀ j, greedyShift x' t j ≤ x' j := greedyShift_le x' t
    have hs_sum : ∑ j, greedyShift x' t j = t := sum_greedyShift x' (Nat.sub_le _ _)
    obtain ⟨habs, hdiff, hy_ne, _, hcard, _⟩ := greedyShift_props hdisj hxx' t
    set s := greedyShift x' t
    set y : Fin d → ℤ := natToIntMulti x - natToIntMulti s
    set y' : Fin d → ℕ := x' - s
    have hy'_sum : ∑ j, y' j = k := by
      have hadd : ∑ j, y' j + ∑ j, s j = ∑ j, x' j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hs_le j)
      omega
    have hy_sum : ∑ j, intAbsMulti y j ≤ k := by
      rw [habs]; simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
    have hy_mod : dotProduct (natToIntMulti y') z ≡
        dotProduct (applySign (intSign y) (intAbsMulti y)) z [ZMOD (n : ℤ)] := by
      rw [applySign_intSign_intAbsMulti]
      exact dotProduct_sub_modEq_zero_iff.mp
        (by rw [hdiff]; exact dotProduct_sub_modEq_zero_iff.mpr hx_mod)
    exact hcond (intAbsMulti y) (mem_isoSimplexSet.mpr hy_sum) y'
      (mem_isoSimplexSet.mpr (le_of_eq hy'_sum)) hy'_sum hcard (intSign y)
      (intSign_mem_signFlips y) (by rwa [applySign_intSign_intAbsMulti]) hy_mod

/-- General-modulus maximal-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` (without the support-overlap restriction). -/
theorem isAdmissible_planA_isoSimplexSet_iff_maximal {d k n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        ∑ j, h' j = k → ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA h hh h' hh' _ σ hσ hne ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) hne.symm, fun hcond ↦
    (isAdmissible_planA_isoSimplexSet_iff_maximal_support_le_one hn).mpr
      fun h hh h' hh' hsum _ σ hσ hne ↦ hcond h hh h' hh' hsum σ hσ hne⟩

/-- Odd-modulus maximal-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` with support overlap at most `1`: for odd `n`, it suffices to test
distinct `h' \neq h` with `\|h'\|_{\ell_1} = k` and
`\#(\mathrm{supp}(h) \cap \mathrm{supp}(h')) \le 1`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd_support_le_one {d k n : ℕ}
    (hn : Odd n) {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        h' ≠ h → ∑ j, h' j = k → (coordSupport h ∩ coordSupport h').card ≤ 1 →
        ∀ σ ∈ signFlips h,
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA h hh h' hh' hne _ _ σ hσ ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) fun heq ↦ hne <| by
        simpa [intAbsMulti_applySign hσ] using congr_arg intAbsMulti heq, fun hcond ↦ ?_⟩
  rw [isAdmissible_planA_isoSimplexSet_iff_maximal_support_le_one hn.pos]
  intro h hh h' hh' hsum hcard σ hσ hne hmod
  by_cases hhh' : h' = h
  · subst h'
    have hk_pos : 0 < k := by
      by_contra hk0; obtain rfl : k = 0 := by omega
      have hh0 : h = 0 := funext fun j ↦ by
        have := Finset.single_le_sum (f := h) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        simp only [Pi.zero_apply]; omega
      subst hh0; simp at hne
    have hcard_h : (coordSupport h).card ≤ 1 := by simpa using hcard
    have hh_ne : h ≠ 0 := fun h0 ↦ by simp [h0] at hsum; omega
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt coordSupport_eq_empty_iff.mp hh_ne)
    have hh_sing : h = Pi.single j₀ k := by
      have hsingle : h = Pi.single j₀ (h j₀) := funext fun j ↦ by
        by_cases hjj : j = j₀
        · subst hjj; simp
        · simp only [Pi.single_eq_of_ne hjj]; by_contra hj
          exact hjj (Finset.card_le_one.mp hcard_h j (mem_coordSupport.mpr hj) j₀ hj₀)
      have hkj : h j₀ = k := by rw [← hsum, hsingle]; simp
      rwa [hkj] at hsingle
    have hσj₀ : σ j₀ = -1 := by
      rcases (mem_signFlips.mp hσ).1 j₀ with h1 | hm1
      · exfalso; apply hne; ext j
        by_cases hjj : j = j₀
        · subst hjj; simp [applySign_apply, h1]
        · have hj0 : h j = 0 := by rw [hh_sing, Pi.single_eq_of_ne hjj]
          simp [applySign_apply, hj0]
      · exact hm1
    have h2mod : 2 * ((k : ℤ) * z j₀) ≡ 0 [ZMOD (n : ℤ)] := by
      have hsub := dotProduct_sub_modEq_zero_iff.mpr hmod
      have hvec : natToIntMulti h - applySign σ h = (2 : ℤ) • natToIntMulti (Pi.single j₀ k) := by
        ext j; by_cases hjj : j = j₀
        · subst hjj; rw [hh_sing]; simp [applySign_apply, hσj₀]; ring
        · rw [hh_sing]; simp [applySign_apply, Pi.single_eq_of_ne hjj]
      rw [hvec, smul_dotProduct, smul_eq_mul, dotProduct_natToIntMulti_single] at hsub
      exact hsub
    have h1mod : (k : ℤ) * z j₀ ≡ 0 [ZMOD (n : ℤ)] := (two_mul_modEq_zero_iff_of_odd hn).mp h2mod
    refine hcond 0 (by simp) h hh hh_ne hsum (by simp) 1 (one_mem_signFlips 0) ?_
    rw [applySign_one, natToIntMulti_zero, zero_dotProduct, hh_sing,
      dotProduct_natToIntMulti_single]
    exact h1mod
  · exact hcond h hh h' hh' hhh' hsum hcard σ hσ hmod

/-- Odd-modulus maximal-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` (without the support-overlap restriction). -/
theorem isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd {d k n : ℕ} (hn : Odd n)
    {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        h' ≠ h → ∑ j, h' j = k → ∀ σ ∈ signFlips h,
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) :=
  ⟨fun hA h hh h' hh' hne _ σ hσ ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) fun heq ↦ hne <| by
        simpa [intAbsMulti_applySign hσ] using congr_arg intAbsMulti heq, fun hcond ↦
    (isAdmissible_planA_isoSimplexSet_iff_maximal_of_odd_support_le_one hn).mpr
      fun h hh h' hh' hne hsum _ σ hσ ↦ hcond h hh h' hh' hne hsum σ hσ⟩

/-- General-modulus adjacent-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` with support overlap at most `1`: for `0 < n`, Plan A holds iff
`h' \cdot z \not\equiv \sigma(h) \cdot z \pmod{n}` whenever `\|h'\|_{\ell_1} - \|h\|_{\ell_1} \in
\{0, 1\}`, `\#(\mathrm{supp}(h) \cap \mathrm{supp}(h')) \le 1`, and `\sigma(h) \neq h'`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_adj_deg_support_le_one {d k n : ℕ} (hn : 0 < n)
    {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        (∑ j, h' j = ∑ j, h j ∨ ∑ j, h' j = ∑ j, h j + 1) →
        (coordSupport h ∩ coordSupport h').card ≤ 1 →
        ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA h hh h' hh' _ _ σ hσ hne ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) hne.symm, fun hcond ↦ ?_⟩
  refine ⟨hn, fun h hh h' hh' hne hmod ↦ ?_⟩
  rw [mem_mirroredSet, mem_isoSimplexSet] at hh hh'
  obtain ⟨x, x', hdisj, hxx', hx_le, hx_sum, hx_mod⟩ :=
    exists_disjoint_reduction_nat hne hmod.symm
  let t := (∑ j, x' j - ∑ j, x j) / 2
  have ht_le : t ≤ ∑ j, x' j := by omega
  have hs_le : ∀ j, greedyShift x' t j ≤ x' j := greedyShift_le x' t
  have hs_sum : ∑ j, greedyShift x' t j = t := sum_greedyShift x' ht_le
  obtain ⟨habs, hdiff, hy_ne, _, hcard, _⟩ := greedyShift_props hdisj hxx' t
  set s := greedyShift x' t
  set y : Fin d → ℤ := natToIntMulti x - natToIntMulti s
  set y' : Fin d → ℕ := x' - s
  have hy_sum_eq : ∑ j, intAbsMulti y j = ∑ j, x j + t := by
    rw [habs]; simp only [Pi.add_apply, Finset.sum_add_distrib, hs_sum]
  have hy'_sum_eq : ∑ j, y' j = ∑ j, x' j - t := by
    have hadd : ∑ j, y' j + ∑ j, s j = ∑ j, x' j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hs_le j)
    omega
  have hadj : ∑ j, y' j = ∑ j, intAbsMulti y j ∨ ∑ j, y' j = ∑ j, intAbsMulti y j + 1 := by omega
  have hy_mem : intAbsMulti y ∈ isoSimplexSet k := by rw [mem_isoSimplexSet]; omega
  have hy'_mem : y' ∈ isoSimplexSet k := by rw [mem_isoSimplexSet]; omega
  have hy_mod : dotProduct (natToIntMulti y') z ≡
      dotProduct (applySign (intSign y) (intAbsMulti y)) z [ZMOD (n : ℤ)] := by
    rw [applySign_intSign_intAbsMulti]
    exact dotProduct_sub_modEq_zero_iff.mp
      (by rw [hdiff]; exact dotProduct_sub_modEq_zero_iff.mpr hx_mod)
  exact hcond (intAbsMulti y) hy_mem y' hy'_mem hadj hcard (intSign y) (intSign_mem_signFlips y)
    (by rwa [applySign_intSign_intAbsMulti]) hy_mod

/-- General-modulus adjacent-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` (without the support-overlap restriction). -/
theorem isAdmissible_planA_isoSimplexSet_iff_adj_deg {d k n : ℕ} (hn : 0 < n) {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        (∑ j, h' j = ∑ j, h j ∨ ∑ j, h' j = ∑ j, h j + 1) →
        ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti h' →
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) :=
  ⟨fun hA h hh h' hh' _ σ hσ hne ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) hne.symm, fun hcond ↦
    (isAdmissible_planA_isoSimplexSet_iff_adj_deg_support_le_one hn).mpr
      fun h hh h' hh' hadj _ σ hσ hne ↦ hcond h hh h' hh' hadj σ hσ hne⟩

private theorem not_mul_modEq_zero_of_adj_deg_odd {d k n : ℕ} (hn : Odd n) {z : Fin d → ℤ}
    (hcond : ∀ h ∈ isoSimplexSet (d := d) k, ∀ h' ∈ isoSimplexSet k,
      h' ≠ h → (∑ j, h' j = ∑ j, h j ∨ ∑ j, h' j = ∑ j, h j + 1) →
      (coordSupport h ∩ coordSupport h').card ≤ 1 →
      ∀ σ ∈ signFlips h,
        ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]))
    (j₀ : Fin d) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k → ¬ ((m : ℤ) * z j₀ ≡ 0 [ZMOD (n : ℤ)]) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hmk hmod
    by_cases heven : Even m
    · rcases heven with ⟨r, rfl⟩
      have h2 : 2 * ((r : ℤ) * z j₀) ≡ 0 [ZMOD (n : ℤ)] := by
        simpa [Nat.cast_add, two_mul, add_mul, mul_assoc] using hmod
      exact ih r (by omega) (by omega) (by omega) ((two_mul_modEq_zero_iff_of_odd hn).mp h2)
    · have hodd : Odd m := Nat.not_even_iff_odd.mp heven
      rcases hodd with ⟨b, rfl⟩
      let h : Fin d → ℕ := Pi.single j₀ b
      let h' : Fin d → ℕ := Pi.single j₀ (b + 1)
      have hh : h ∈ isoSimplexSet k := by rw [mem_isoSimplexSet]; simp [h]; omega
      have hh' : h' ∈ isoSimplexSet k := by rw [mem_isoSimplexSet]; simp [h']; omega
      have hne : h' ≠ h := fun heq ↦ by have := congr_fun heq j₀; simp [h, h'] at this
      have hadj : ∑ j, h' j = ∑ j, h j ∨ ∑ j, h' j = ∑ j, h j + 1 := Or.inr (by simp [h, h'])
      have hcard : (coordSupport h ∩ coordSupport h').card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        have hsub : ∀ r ∈ coordSupport h ∩ coordSupport h', r = j₀ := fun r hr ↦ by
          by_contra hrne
          simp [Finset.mem_inter, mem_coordSupport, h, Pi.single_eq_of_ne hrne] at hr
        exact (hsub i hi).trans (hsub j hj).symm
      refine hcond h hh h' hh' hne hadj hcard (negSign h) (negSign_mem_signFlips h) ?_
      rw [applySign_negSign, ← dotProduct_sub_modEq_zero_iff, sub_neg_eq_add,
        ← natToIntMulti_add]
      have hadd : h' + h = Pi.single j₀ (2 * b + 1) := funext fun j ↦ by
        by_cases hjj : j = j₀
        · subst hjj; simp [h, h']; omega
        · simp [h, h', Pi.single_eq_of_ne hjj]
      rw [hadd, dotProduct_natToIntMulti_single]
      exact hmod

/-- Odd-modulus adjacent-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` with support overlap at most `1`: for odd `n`, it suffices to test
distinct `h' \neq h` with `\|h'\|_{\ell_1} - \|h\|_{\ell_1} \in \{0, 1\}` and
`\#(\mathrm{supp}(h) \cap \mathrm{supp}(h')) \le 1`. -/
theorem isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd_support_le_one {d k n : ℕ}
    (hn : Odd n) {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        h' ≠ h → (∑ j, h' j = ∑ j, h j ∨ ∑ j, h' j = ∑ j, h j + 1) →
        (coordSupport h ∩ coordSupport h').card ≤ 1 →
        ∀ σ ∈ signFlips h,
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA h hh h' hh' hne _ _ σ hσ ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) fun heq ↦ hne <| by
        simpa [intAbsMulti_applySign hσ] using congr_arg intAbsMulti heq, fun hcond ↦ ?_⟩
  rw [isAdmissible_planA_isoSimplexSet_iff_adj_deg_support_le_one hn.pos]
  intro h hh h' hh' hadj hcard σ hσ hne hmod
  by_cases hhh' : h' = h
  · subst h'
    have hcard_h : (coordSupport h).card ≤ 1 := by simpa using hcard
    have hh_ne : h ≠ 0 := fun h0 ↦ by subst h0; simp at hne
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt coordSupport_eq_empty_iff.mp hh_ne)
    have hh_sing : h = Pi.single j₀ (h j₀) := funext fun j ↦ by
      by_cases hjj : j = j₀
      · subst hjj; simp
      · simp only [Pi.single_eq_of_ne hjj]; by_contra hj
        exact hjj (Finset.card_le_one.mp hcard_h j (mem_coordSupport.mpr hj) j₀ hj₀)
    have hm1 : 1 ≤ h j₀ := Nat.pos_of_ne_zero (mem_coordSupport.mp hj₀)
    have hmk : h j₀ ≤ k := by
      have hsum := mem_isoSimplexSet.mp hh
      rw [hh_sing] at hsum; simpa using hsum
    have hσj₀ : σ j₀ = -1 := by
      rcases (mem_signFlips.mp hσ).1 j₀ with h1 | hm1'
      · exfalso; apply hne; ext j
        by_cases hjj : j = j₀
        · subst hjj; simp [applySign_apply, h1]
        · have hj0 : h j = 0 := by rw [hh_sing, Pi.single_eq_of_ne hjj]
          simp [applySign_apply, hj0]
      · exact hm1'
    have h2mod : 2 * ((h j₀ : ℤ) * z j₀) ≡ 0 [ZMOD (n : ℤ)] := by
      have hsub := dotProduct_sub_modEq_zero_iff.mpr hmod
      have hvec : natToIntMulti h - applySign σ h =
          (2 : ℤ) • natToIntMulti (Pi.single j₀ (h j₀)) := by
        ext j; by_cases hjj : j = j₀
        · subst hjj; rw [hh_sing]; simp [applySign_apply, hσj₀]; ring
        · rw [hh_sing]; simp [applySign_apply, Pi.single_eq_of_ne hjj]
      rw [hvec, smul_dotProduct, smul_eq_mul, dotProduct_natToIntMulti_single] at hsub
      exact hsub
    exact not_mul_modEq_zero_of_adj_deg_odd hn hcond j₀ (h j₀) hm1 hmk
      ((two_mul_modEq_zero_iff_of_odd hn).mp h2mod)
  · exact hcond h hh h' hh' hhh' hadj hcard σ hσ hmod

/-- Odd-modulus adjacent-degree characterization of Plan A admissibility on
`\mathcal{S}_{\mathbf{1},k}` (without the support-overlap restriction). -/
theorem isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd {d k n : ℕ} (hn : Odd n)
    {z : Fin d → ℤ} :
    IsAdmissible .planA (isoSimplexSet (d := d) k) n z ↔
      ∀ h ∈ isoSimplexSet k, ∀ h' ∈ isoSimplexSet k,
        h' ≠ h → (∑ j, h' j = ∑ j, h j ∨ ∑ j, h' j = ∑ j, h j + 1) →
        ∀ σ ∈ signFlips h,
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (n : ℤ)]) :=
  ⟨fun hA h hh h' hh' hne _ σ hσ ↦
    hA.2 (natToIntMulti h') (natToIntMulti_mem_mirroredSet hh')
      (applySign σ h) (applySign_mem_mirroredSet hh hσ) fun heq ↦ hne <| by
        simpa [intAbsMulti_applySign hσ] using congr_arg intAbsMulti heq, fun hcond ↦
    (isAdmissible_planA_isoSimplexSet_iff_adj_deg_of_odd_support_le_one hn).mpr
      fun h hh h' hh' hne hadj _ σ hσ ↦ hcond h hh h' hh' hne hadj σ hσ⟩

/-- Concrete 2D even-modulus counterexample separating the literal `h' \neq h` maximal-degree and
adjacent-degree conditions from Plan A admissibility: for `\mathcal{S}_{\mathbf{1},1}` in
dimension `2` with `n = 6` and `z = (3, 1)`, `6 > \#\mathcal{M}(\mathcal{S}_{\mathbf{1},1}) = 5`
and both `h' \neq h` conditions hold, yet `(6, (3, 1))` is not Plan A admissible due to the
self-collision `(1, 0) \cdot z \equiv (-1, 0) \cdot z \pmod{6}`. -/
theorem simplex_planA_even_counterexample :
    let Λ : Set (Fin 2 → ℕ) := isoSimplexSet 1
    let z : Fin 2 → ℤ := ![3, 1]
    0 < 6 ∧ (mirroredFinset (isoSimplexFinset (d := 2) 1)).card < 6 ∧
      (∀ h ∈ Λ, ∀ h' ∈ Λ, h' ≠ h → ∑ j, h' j = 1 → ∀ σ ∈ signFlips h,
        ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (6 : ℤ)])) ∧
      (∀ h ∈ Λ, ∀ h' ∈ Λ, h' ≠ h → (∑ j, h' j = ∑ j, h j ∨ ∑ j, h' j = ∑ j, h j + 1) →
        ∀ σ ∈ signFlips h,
          ¬ (dotProduct (natToIntMulti h') z ≡ dotProduct (applySign σ h) z [ZMOD (6 : ℤ)])) ∧
      ¬ IsAdmissible .planA Λ 6 z := by
  dsimp only
  have hplanC : ∀ h ∈ isoSimplexFinset (d := 2) 1, ∀ h' ∈ isoSimplexFinset (d := 2) 1,
      h' ≠ h → ∀ σ ∈ signFlips h,
        ¬ (dotProduct (natToIntMulti h') ![3, 1] ≡
          dotProduct (applySign σ h) ![3, 1] [ZMOD (6 : ℤ)]) := by
    simp only [Int.ModEq]; decide
  have hcard : (mirroredFinset (isoSimplexFinset (d := 2) 1)).card < 6 := by
    rw [card_mirroredFinset_isoSimplexFinset_two]; norm_num
  refine ⟨by norm_num, hcard,
    fun h hh h' hh' hne _ σ hσ ↦
      hplanC h (mem_isoSimplexFinset.mpr hh) h' (mem_isoSimplexFinset.mpr hh') hne σ hσ,
    fun h hh h' hh' hne _ σ hσ ↦
      hplanC h (mem_isoSimplexFinset.mpr hh) h' (mem_isoSimplexFinset.mpr hh') hne σ hσ,
    fun hA ↦ ?_⟩
  have h1 : (![1, 0] : Fin 2 → ℤ) ∈ mirroredSet (isoSimplexSet 1) := by
    rw [mem_mirroredSet, mem_isoSimplexSet, Fin.sum_univ_two]; decide
  have h2 : (![-1, 0] : Fin 2 → ℤ) ∈ mirroredSet (isoSimplexSet 1) := by
    rw [mem_mirroredSet, mem_isoSimplexSet, Fin.sum_univ_two]; decide
  exact hA.2 ![1, 0] h1 ![-1, 0] h2 (by decide) (by decide)

/-! ### 4. Rank-1 Measurement Matrices and Block-Matrix Sufficiency -/

/-- Rank-1 lattice cosine/Chebyshev measurement matrix
`(\Phi_\alpha)_{i, k} = \alpha_k(t_i) = \phi_k(\varphi_{\mathrm{tent}}(t_i))`. -/
noncomputable def rank1PhiAlpha {d : ℕ} (n : ℕ) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) : Matrix (Fin n) Λ ℝ :=
  fun i k ↦ cosineBasis k.1 (tentMap (latticePoint n z i.1))

/-- Rank-1 lattice dual-cosine measurement matrix
`(\Phi_\beta)_{i, k} = \beta_k(t_i) = \sqrt{2}^{|k|_0} \cos(2\pi k \cdot t_i)`. -/
noncomputable def rank1PhiBeta {d : ℕ} (n : ℕ) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) : Matrix (Fin n) Λ ℝ :=
  fun i k ↦ chebyshevDualBasis k.1 (latticePoint n z i.1)

theorem rank1PhiAlpha_def {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (Λ : Finset (Fin d → ℕ)) :
    rank1PhiAlpha n z Λ = fun i k ↦ cosineBasis k.1 (tentMap (latticePoint n z i.1)) := rfl

@[simp, grind =]
theorem rank1PhiAlpha_apply {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (Λ : Finset (Fin d → ℕ))
    (i : Fin n) (k : Λ) :
    rank1PhiAlpha n z Λ i k = cosineBasis k.1 (tentMap (latticePoint n z i.1)) := rfl

theorem rank1PhiBeta_def {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (Λ : Finset (Fin d → ℕ)) :
    rank1PhiBeta n z Λ = fun i k ↦ chebyshevDualBasis k.1 (latticePoint n z i.1) := rfl

@[simp, grind =]
theorem rank1PhiBeta_apply {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (Λ : Finset (Fin d → ℕ))
    (i : Fin n) (k : Λ) :
    rank1PhiBeta n z Λ i k = chebyshevDualBasis k.1 (latticePoint n z i.1) := rfl

/-- Column averages of `\Phi_\alpha` evaluate `rank1ChebyshevCubature` on `\eta_k`. -/
theorem rank1PhiAlpha_transpose_mulVec_one_apply {d : ℕ} (n : ℕ) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) (k : Λ) :
    ((n : ℝ)⁻¹ • ((rank1PhiAlpha n z Λ).transpose *ᵥ fun _ ↦ (1 : ℝ))) k =
      rank1ChebyshevCubature n z (chebyshevBasis k.1) := by
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    rank1PhiAlpha_apply, mul_one, rank1ChebyshevCubature_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ cosineBasis k.1 (tentMap (latticePoint n z i)))]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦
    (chebyshevBasis_cos_two_pi_eq_cosineBasis_tentMap k.1 (latticePoint n z i)).symm

/-- Entries of `n^{-1} \Phi_\alpha^\top \Phi_\alpha` equal Plan A basis estimators
`\widehat{(\eta_h)}_k^a`. -/
theorem rank1PhiAlpha_transpose_mul_self_apply {d : ℕ} (n : ℕ) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) (h k : Λ) :
    ((n : ℝ)⁻¹ • ((rank1PhiAlpha n z Λ).transpose * rank1PhiAlpha n z Λ)) h k =
      chebyshevCoeffPlanA n z (chebyshevBasis h.1) k.1 := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    rank1PhiAlpha_apply, chebyshevCoeffPlanA_def]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    cosineBasis h.1 (tentMap (latticePoint n z i)) *
      cosineBasis k.1 (tentMap (latticePoint n z i)))]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chebyshevBasis_cos_two_pi_eq_cosineBasis_tentMap,
    chebyshevBasis_cos_two_pi_eq_cosineBasis_tentMap]

/-- Entries of `n^{-1} \Phi_\alpha^\top \Phi_\beta` equal Plan B basis estimators
`\widehat{(\eta_h)}_k^b`. -/
theorem rank1PhiAlpha_transpose_mul_beta_apply {d : ℕ} (n : ℕ) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) (h k : Λ) :
    ((n : ℝ)⁻¹ • ((rank1PhiAlpha n z Λ).transpose * rank1PhiBeta n z Λ)) h k =
      chebyshevCoeffPlanB n z (chebyshevBasis h.1) k.1 := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    rank1PhiAlpha_apply, rank1PhiBeta_apply, chebyshevCoeffPlanB_def]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    cosineBasis h.1 (tentMap (latticePoint n z i)) *
      chebyshevDualBasis k.1 (latticePoint n z i))]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chebyshevBasis_cos_two_pi_eq_cosineBasis_tentMap]

private theorem chebyshevCoeffPlanA_chebyshevBasis_eq_ite_iff {d n : ℕ} (hn : 0 < n)
    (z : Fin d → ℤ) (h k : Fin d → ℕ) :
    chebyshevCoeffPlanA n z (chebyshevBasis h) k = (if h = k then 1 else 0) ↔
      ∀ σ ∈ signFlips h, ∀ σ' ∈ signFlips k, applySign σ h ≠ applySign σ' k →
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (applySign σ' k) z [ZMOD (n : ℤ)]) := by
  rw [chebyshevCoeffPlanA_chebyshevBasis hn z h k]
  by_cases hhk : h = k
  · subst hhk
    have hsq : (√2 : ℝ) ^ (supportCard h + supportCard h) = (2 : ℝ) ^ supportCard h := by
      rw [pow_add, ← mul_pow, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow_ne : (2 : ℝ) ^ supportCard h ≠ 0 := by positivity
    have hdiag_sub : ((signFlips h).image fun σ ↦ (σ, σ)) ⊆
        (signFlips h ×ˢ signFlips h).filter fun p ↦
          dotProduct (applySign p.1 h) z ≡ dotProduct (applySign p.2 h) z [ZMOD (n : ℤ)] := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨σ, hσ, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hσ, hσ⟩, Int.ModEq.refl _⟩
    have hdiag_card : ((signFlips h).image fun σ ↦ (σ, σ)).card = 2 ^ supportCard h := by
      rw [Finset.card_image_of_injective _ fun _ _ heq ↦ (Prod.mk.injEq _ _ _ _).mp heq |>.1,
        card_signFlips]
    simp only [↓reduceIte, hsq]
    refine ⟨fun hval σ hσ σ' hσ' hne hmod ↦ ?_, fun hcond ↦ ?_⟩
    · have hcardR : (((signFlips h ×ˢ signFlips h).filter fun p ↦
          dotProduct (applySign p.1 h) z ≡
            dotProduct (applySign p.2 h) z [ZMOD (n : ℤ)]).card : ℝ) =
          (2 : ℝ) ^ supportCard h := by
        rw [← one_mul ((_ : ℕ) : ℝ), ← mul_inv_cancel₀ hpow_ne, mul_assoc, hval, mul_one]
      have hcardN : ((signFlips h ×ˢ signFlips h).filter fun p ↦
          dotProduct (applySign p.1 h) z ≡
            dotProduct (applySign p.2 h) z [ZMOD (n : ℤ)]).card = 2 ^ supportCard h :=
        mod_cast hcardR
      have heq_set := Finset.eq_of_subset_of_card_le hdiag_sub (by rw [hcardN, hdiag_card])
      have hp : (σ, σ') ∈ (signFlips h).image fun τ ↦ (τ, τ) :=
        heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hσ, hσ'⟩, hmod⟩
      rcases Finset.mem_image.mp hp with ⟨τ, _, hpair⟩
      have h12 := (Prod.mk.injEq _ _ _ _).mp hpair
      exact hne ((h12.1.symm.trans h12.2) ▸ rfl)
    · have heq_set : ((signFlips h ×ˢ signFlips h).filter fun p ↦
          dotProduct (applySign p.1 h) z ≡
            dotProduct (applySign p.2 h) z [ZMOD (n : ℤ)]) =
          (signFlips h).image fun σ ↦ (σ, σ) := by
        refine Finset.Subset.antisymm (fun p hp ↦ ?_) hdiag_sub
        rcases Finset.mem_filter.mp hp with ⟨hprod, hmod⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        have h12 : p.1 = p.2 := by
          by_contra hne_σ
          exact hcond p.1 h1 p.2 h2
            (fun heq ↦ hne_σ ((applySign_eq_iff_of_mem_signFlips h1 h2).mp heq)) hmod
        exact Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl h12⟩
      rw [heq_set, hdiag_card]; push_cast; exact inv_mul_cancel₀ hpow_ne
  · have hinv_ne : ((√2 : ℝ) ^ (supportCard h + supportCard k))⁻¹ ≠ 0 := by positivity
    simp only [hhk, ↓reduceIte, mul_eq_zero, hinv_ne, false_or, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine ⟨fun hempty σ hσ σ' hσ' _ ↦ @hempty (σ, σ') (Finset.mem_product.mpr ⟨hσ, hσ'⟩),
      fun hcond p hp ↦ ?_⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact hcond p.1 h1 p.2 h2 fun heq ↦ hhk <| by
      have habs := congr_arg intAbsMulti heq
      rwa [intAbsMulti_applySign h1, intAbsMulti_applySign h2] at habs

private theorem chebyshevCoeffPlanB_chebyshevBasis_eq_ite_iff {d n : ℕ} (hn : 0 < n)
    (z : Fin d → ℤ) (h k : Fin d → ℕ) :
    chebyshevCoeffPlanB n z (chebyshevBasis h) k = (if h = k then 1 else 0) ↔
      ∀ σ ∈ signFlips h, applySign σ h ≠ natToIntMulti k →
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti k) z [ZMOD (n : ℤ)]) := by
  rw [chebyshevCoeffPlanB_chebyshevBasis hn z h k]
  by_cases hhk : h = k
  · subst hhk
    have hcancel : ((√2 : ℝ) ^ supportCard h)⁻¹ * (√2 : ℝ) ^ supportCard h = 1 :=
      inv_mul_cancel₀ (by positivity)
    simp only [↓reduceIte, hcancel, one_mul]
    refine ⟨fun hval σ hσ hne hmod ↦ ?_, fun hcond ↦ ?_⟩
    · have hcard : ((signFlips h).filter fun τ ↦
          dotProduct (applySign τ h) z ≡
            dotProduct (natToIntMulti h) z [ZMOD (n : ℤ)]).card = 1 := mod_cast hval
      rcases Finset.card_eq_one.mp hcard with ⟨τ, hτ⟩
      have h1 : (1 : Fin d → ℤ) ∈ ({τ} : Finset _) :=
        hτ ▸ Finset.mem_filter.mpr ⟨one_mem_signFlips h, by rw [applySign_one]⟩
      have h2 : σ ∈ ({τ} : Finset _) := hτ ▸ Finset.mem_filter.mpr ⟨hσ, hmod⟩
      rw [Finset.mem_singleton] at h1 h2
      exact hne ((h2.trans h1.symm) ▸ applySign_one h)
    · have hsingle : ((signFlips h).filter fun σ ↦
          dotProduct (applySign σ h) z ≡
            dotProduct (natToIntMulti h) z [ZMOD (n : ℤ)]) = {1} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hσ, hmod⟩ ↦ ?_, fun h1 ↦ by subst h1; exact ⟨one_mem_signFlips h, by simp⟩⟩
        by_contra hne1
        exact hcond σ hσ (fun heq ↦ hne1 ((applySign_eq_natToIntMulti_iff hσ).mp heq).2) hmod
      rw [hsingle]; simp
  · have hfac_ne : ((√2 : ℝ) ^ supportCard h)⁻¹ * (√2 : ℝ) ^ supportCard k ≠ 0 := by positivity
    simp only [hhk, ↓reduceIte, mul_eq_zero, hfac_ne, false_or, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine ⟨fun hempty σ hσ _ ↦ hempty hσ, fun hcond σ hσ ↦
      hcond σ hσ fun heq ↦ hhk ((applySign_eq_natToIntMulti_iff hσ).mp heq).1⟩

/-- Matrix characterization of Plan 0 admissibility on any finite index set `\Lambda`:
`n^{-1} \Phi_\alpha^\top \mathbf{1} = e_0` iff `(n, z)` is Plan 0 admissible on `\Lambda`. -/
theorem rank1PhiAlpha_transpose_mulVec_one_eq_iff {d n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) :
    ((n : ℝ)⁻¹ • ((rank1PhiAlpha n z Λ).transpose *ᵥ fun _ ↦ (1 : ℝ)) =
        fun k ↦ if k.1 = 0 then 1 else 0) ↔
      IsAdmissible .plan0 (Λ : Set (Fin d → ℕ)) n z := by
  rw [funext_iff]
  simp_rw [rank1PhiAlpha_transpose_mulVec_one_apply, rank1ChebyshevCubature_chebyshevBasis hn z]
  refine ⟨fun hvec ↦ ⟨hn, fun u hu hne hmod ↦ ?_⟩, fun ⟨_, hadm⟩ k ↦ ?_⟩
  · rcases hu with ⟨k, hk, σ, hσ, rfl⟩
    have hk0 : k ≠ 0 := fun h0 ↦ hne (h0 ▸ applySign_zero σ)
    have hval := hvec ⟨k, hk⟩
    have hinv_ne : ((√2 : ℝ) ^ supportCard k)⁻¹ ≠ 0 := by positivity
    simp only [hk0, ↓reduceIte, mul_eq_zero, hinv_ne, false_or, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hval
    exact hval hσ hmod
  · by_cases hk0 : k.1 = 0
    · simp [hk0, dotProduct]
    · simp only [hk0, ↓reduceIte]
      rw [Finset.filter_eq_empty_iff.mpr fun σ hσ ↦
        hadm (applySign σ k.1) (applySign_mem_mirroredSet k.2 hσ) fun heq ↦ hk0 <| by
          simpa [intAbsMulti_applySign hσ] using congr_arg intAbsMulti heq]
      simp

/-- Matrix characterization of Plan A admissibility on any finite index set `\Lambda`:
`n^{-1} \Phi_\alpha^\top \Phi_\alpha = I` iff `(n, z)` is Plan A admissible on `\Lambda`. -/
theorem rank1PhiAlpha_transpose_mul_self_eq_one_iff {d n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) :
    ((n : ℝ)⁻¹ • ((rank1PhiAlpha n z Λ).transpose * rank1PhiAlpha n z Λ) = 1) ↔
      IsAdmissible .planA (Λ : Set (Fin d → ℕ)) n z := by
  rw [← Matrix.ext_iff]
  have h1 : ∀ h k : Λ, (1 : Matrix Λ Λ ℝ) h k = if h.1 = k.1 then 1 else 0 := fun h k ↦ by
    rw [Matrix.one_apply]; exact if_congr Subtype.ext_iff rfl rfl
  simp_rw [rank1PhiAlpha_transpose_mul_self_apply, h1,
    chebyshevCoeffPlanA_chebyshevBasis_eq_ite_iff hn z]
  refine ⟨fun hmat ↦ ⟨hn, fun u hu u' hu' hne ↦ ?_⟩,
    fun ⟨_, hadm⟩ h k σ hσ σ' hσ' hne ↦
      hadm _ (applySign_mem_mirroredSet h.2 hσ) _ (applySign_mem_mirroredSet k.2 hσ') hne⟩
  rcases hu with ⟨h, hh, σ, hσ, rfl⟩
  rcases hu' with ⟨k, hk, σ', hσ', rfl⟩
  exact hmat ⟨h, hh⟩ ⟨k, hk⟩ σ hσ σ' hσ' hne

/-- Matrix characterization of Plan B admissibility on any finite index set `\Lambda`:
`n^{-1} \Phi_\alpha^\top \Phi_\beta = I` iff `(n, z)` is Plan B admissible on `\Lambda`. -/
theorem rank1PhiAlpha_transpose_mul_beta_eq_one_iff {d n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    (Λ : Finset (Fin d → ℕ)) :
    ((n : ℝ)⁻¹ • ((rank1PhiAlpha n z Λ).transpose * rank1PhiBeta n z Λ) = 1) ↔
      IsAdmissible .planB (Λ : Set (Fin d → ℕ)) n z := by
  rw [← Matrix.ext_iff]
  have h1 : ∀ h k : Λ, (1 : Matrix Λ Λ ℝ) h k = if h.1 = k.1 then 1 else 0 := fun h k ↦ by
    rw [Matrix.one_apply]; exact if_congr Subtype.ext_iff rfl rfl
  simp_rw [rank1PhiAlpha_transpose_mul_beta_apply, h1,
    chebyshevCoeffPlanB_chebyshevBasis_eq_ite_iff hn z]
  refine ⟨fun hmat ↦ ⟨hn, fun h hh k hk σ hσ hne ↦ hmat ⟨h, hh⟩ ⟨k, hk⟩ σ hσ hne⟩,
    fun ⟨_, hadm⟩ h k σ hσ hne ↦ hadm h.1 h.2 k.1 k.2 σ hσ hne⟩

/-- Measurement-matrix equivalence chain on `\mathcal{S}_{\mathbf{1},k}` for any positive `n`:
exactness of `\Phi_{\alpha,2}^\top \mathbf{1}`, orthonormality of `\Phi_\alpha`, bi-orthonormality
of `\Phi_\alpha` and `\Phi_\beta`, and Plan A admissibility on `\mathcal{S}_{\mathbf{1},k}` are
all mutually equivalent. -/
theorem rank1_isoSimplex_matrix_tfae {d k n : ℕ} (hn : 0 < n) (z : Fin d → ℤ) :
    List.TFAE
      [ (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) (2 * k))).transpose *ᵥ
            fun _ ↦ (1 : ℝ)) = fun h ↦ if h.1 = 0 then 1 else 0,
        (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) k)).transpose *
            rank1PhiAlpha n z (isoSimplexFinset k)) = 1,
        (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) k)).transpose *
            rank1PhiBeta n z (isoSimplexFinset k)) = 1,
        IsAdmissible .planA (isoSimplexSet (d := d) k) n z ] := by
  have h0 := (rank1PhiAlpha_transpose_mulVec_one_eq_iff hn z (isoSimplexFinset (d := d) (2 * k)))
  have hA := (rank1PhiAlpha_transpose_mul_self_eq_one_iff hn z (isoSimplexFinset (d := d) k))
  have hB := (rank1PhiAlpha_transpose_mul_beta_eq_one_iff hn z (isoSimplexFinset (d := d) k))
  rw [coe_isoSimplexFinset] at h0 hA hB
  tfae_have 1 ↔ 4 := h0.trans isAdmissible_planA_isoSimplexSet_iff_plan0_two_mul.symm
  tfae_have 2 ↔ 4 := hA
  tfae_have 3 ↔ 4 := hB.trans isAdmissible_planA_isoSimplexSet_iff_planB.symm
  tfae_finish

/-- Odd-modulus measurement-matrix equivalence chain on `\mathcal{S}_{\mathbf{1},k}`, extending
`rank1_isoSimplex_matrix_tfae` with Plan C admissibility. -/
theorem rank1_isoSimplex_matrix_tfae_of_odd {d k n : ℕ} (hn : Odd n) (z : Fin d → ℤ) :
    List.TFAE
      [ (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) (2 * k))).transpose *ᵥ
            fun _ ↦ (1 : ℝ)) = fun h ↦ if h.1 = 0 then 1 else 0,
        (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) k)).transpose *
            rank1PhiAlpha n z (isoSimplexFinset k)) = 1,
        (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) k)).transpose *
            rank1PhiBeta n z (isoSimplexFinset k)) = 1,
        IsAdmissible .planA (isoSimplexSet (d := d) k) n z,
        IsAdmissible .planC (isoSimplexSet (d := d) k) n z ] := by
  have h0 :=
    rank1PhiAlpha_transpose_mulVec_one_eq_iff hn.pos z (isoSimplexFinset (d := d) (2 * k))
  have hA := rank1PhiAlpha_transpose_mul_self_eq_one_iff hn.pos z (isoSimplexFinset (d := d) k)
  have hB := rank1PhiAlpha_transpose_mul_beta_eq_one_iff hn.pos z (isoSimplexFinset (d := d) k)
  rw [coe_isoSimplexFinset] at h0 hA hB
  tfae_have 1 ↔ 4 := h0.trans isAdmissible_planA_isoSimplexSet_iff_plan0_two_mul.symm
  tfae_have 2 ↔ 4 := hA
  tfae_have 3 ↔ 4 := hB.trans isAdmissible_planA_isoSimplexSet_iff_planB.symm
  tfae_have 4 ↔ 5 := isAdmissible_planA_isoSimplexSet_iff_planC_of_odd hn
  tfae_finish

/-- Maximal-column sufficiency for the isotropic Gram matrix: for `0 < n`,
`G = n^{-1} \Phi_\alpha^\top \Phi_\alpha` equals the identity iff its maximal-degree columns
(`\|h'\|_{\ell_1} = k`) match those of the identity. -/
theorem rank1PhiAlpha_isoSimplex_gram_eq_one_iff_maximal_cols {d k n : ℕ} (hn : 0 < n)
    (z : Fin d → ℤ) :
    let G := (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) k)).transpose *
      rank1PhiAlpha n z (isoSimplexFinset k))
    G = 1 ↔ ∀ h h' : isoSimplexFinset (d := d) k, ∑ j, h'.1 j = k →
      G h h' = if h = h' then 1 else 0 := by
  dsimp only
  refine ⟨fun hG h h' _ ↦ by rw [hG, Matrix.one_apply], fun hcols ↦ ?_⟩
  rw [rank1PhiAlpha_transpose_mul_self_eq_one_iff hn z, coe_isoSimplexFinset,
    isAdmissible_planA_isoSimplexSet_iff_maximal hn]
  intro h hh h' hh' hsum σ hσ hne hmod
  have hval := hcols ⟨h, mem_isoSimplexFinset.mpr hh⟩ ⟨h', mem_isoSimplexFinset.mpr hh'⟩ hsum
  rw [rank1PhiAlpha_transpose_mul_self_apply] at hval
  have hite : (if (⟨h, mem_isoSimplexFinset.mpr hh⟩ : isoSimplexFinset k) =
      ⟨h', mem_isoSimplexFinset.mpr hh'⟩ then (1 : ℝ) else 0) = if h = h' then 1 else 0 := by
    simp [Subtype.ext_iff]
  rw [hite, chebyshevCoeffPlanA_chebyshevBasis_eq_ite_iff hn z] at hval
  exact hval σ hσ 1 (one_mem_signFlips h') (by simpa [applySign_one] using hne)
    (by simpa [applySign_one] using hmod.symm)

/-- Adjacent-degree block sufficiency for the isotropic Gram matrix: for `0 < n`,
`G = n^{-1} \Phi_\alpha^\top \Phi_\alpha` equals the identity iff its diagonal `ℓ_1`-degree blocks
equal identity blocks and its immediate super-diagonal blocks (`\|h'\|_{\ell_1} = \|h\|_{\ell_1} +
1`) vanish. -/
theorem rank1PhiAlpha_isoSimplex_gram_eq_one_iff_adj_deg_blocks {d k n : ℕ} (hn : 0 < n)
    (z : Fin d → ℤ) :
    let G := (n : ℝ)⁻¹ • ((rank1PhiAlpha n z (isoSimplexFinset (d := d) k)).transpose *
      rank1PhiAlpha n z (isoSimplexFinset k))
    G = 1 ↔ ∀ h h' : isoSimplexFinset (d := d) k,
      (∑ j, h'.1 j = ∑ j, h.1 j ∨ ∑ j, h'.1 j = ∑ j, h.1 j + 1) →
      G h h' = if h = h' then 1 else 0 := by
  dsimp only
  refine ⟨fun hG h h' _ ↦ by rw [hG, Matrix.one_apply], fun hblks ↦ ?_⟩
  rw [rank1PhiAlpha_transpose_mul_self_eq_one_iff hn z, coe_isoSimplexFinset,
    isAdmissible_planA_isoSimplexSet_iff_adj_deg hn]
  intro h hh h' hh' hadj σ hσ hne hmod
  have hval := hblks ⟨h, mem_isoSimplexFinset.mpr hh⟩ ⟨h', mem_isoSimplexFinset.mpr hh'⟩ hadj
  rw [rank1PhiAlpha_transpose_mul_self_apply] at hval
  have hite : (if (⟨h, mem_isoSimplexFinset.mpr hh⟩ : isoSimplexFinset k) =
      ⟨h', mem_isoSimplexFinset.mpr hh'⟩ then (1 : ℝ) else 0) = if h = h' then 1 else 0 := by
    simp [Subtype.ext_iff]
  rw [hite, chebyshevCoeffPlanA_chebyshevBasis_eq_ite_iff hn z] at hval
  exact hval σ hσ 1 (one_mem_signFlips h') (by simpa [applySign_one] using hne)
    (by simpa [applySign_one] using hmod.symm)

end Papers.arxiv_2406_10145
