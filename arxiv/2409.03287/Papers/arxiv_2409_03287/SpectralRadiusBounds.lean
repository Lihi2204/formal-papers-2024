module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Ratio
public import Papers.arxiv_2409_03287.Defs

import Papers.arxiv_2409_03287.SpectralMatrixTools
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bounds for the $\mathcal{ABS}$ Spectral Radius

Formalization (under standard Lean axioms) of the spectral radius bounds for the atom-bond
sum-connectivity ($\mathcal{ABS}$) matrix $\mathcal{AS}(G)$ from Section 3 (`\label{sec4}`) of
Shetty, Rakshith, and Sayinath Udupa, "On the $\mathcal{ABS}$ spectrum and energy of graphs"
(`arXiv:2409.03287`). Theorem 3.5 and Theorem 3.6 continue in
`Papers.«arxiv-2409.03287».IndexAndUnicyclicBounds`.

## Main declarations and source correspondence

- **Lemma 3.1 (`\label{eeeelemma}`)**:
  `rowSums_absMatrix_const_iff_of_one_le_minDegree`, `rowSums_absMatrix_const_iff`.
- **Theorem 3.1 (`\label{lbe2}`)**:
  `two_mul_absIndex_div_card_le_absSpectralRadius`,
  `two_mul_absIndex_div_card_eq_absSpectralRadius_iff_of_one_le_minDegree`,
  `two_mul_absIndex_div_card_eq_absSpectralRadius_iff`.
- **Theorem 3.3 (`\label{newthm}`)**:
  `sqrt_minDegree_le_absSpectralRadius`, `absSpectralRadius_le_sqrt_maxDegree`,
  `absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff_of_one_le_minDegree`,
  `absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff`.
- **Theorem 3.4 (`\label{sumrand 1}`)**:
  `sumConnectivitySpectralRadius_mul_inf_le_absSpectralRadius`,
  `absSpectralRadius_le_sumConnectivitySpectralRadius_mul_sup`,
  `sumConnectivitySpectralRadius_mul_inf_eq_absSpectralRadius_iff`,
  `absSpectralRadius_eq_sumConnectivitySpectralRadius_mul_sup_iff`.

## Formalization notes

When $\delta(G) = 0$, a graph $p K_2 \cup q K_1$ with $p \ge 1$ and $q \ge 1$ (e.g. $K_2 \cup K_1$)
has $\mathcal{AS}(G) = 0$ and $\eta_1(G) = 0 = 2\mathcal{ABS}(G)/n$, so its row sums are constant
($0$) and equality holds in Theorems 3.1 and 3.3 even though $G$ is non-regular. The
`_of_one_le_minDegree` theorems record the characterization for $\delta(G) \ge 1$, while
`rowSums_absMatrix_const_iff`, `two_mul_absIndex_div_card_eq_absSpectralRadius_iff`, and
`absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff` give the unconditional characterization
including $p K_2 \cup q K_1$.
-/

@[expose] public section

open scoped Matrix Finset

namespace Papers.arxiv_2409_03287

open scoped Papers.arxiv_2409_03287
open SimpleGraph Matrix

/-! ### 0. Shared Graph and Matrix Helpers -/

section Helpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩

private lemma degree_lt_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : G.degree u < Fintype.card V := by
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦
    G.ne_of_adj ((G.mem_neighborFinset u u).mp (hsub (Finset.mem_univ u))) rfl⟩

lemma isRegular_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.IsRegular := by
  refine ⟨0, fun v ↦ ?_⟩
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero]; ext w; simp [Subsingleton.elim w v]

lemma one_le_degree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    1 ≤ G.degree u := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hvu⟩ := exists_ne u; obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl hvu.symm
  | @cons _ z _ hadj _ => exact one_le_degree_of_adj hadj

lemma edgeFinset_nonempty_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    G.edgeFinset.Nonempty := by
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
    rw [G.card_neighborFinset_eq_degree]; exact one_le_degree_of_connected hconn hcard u)
  exact ⟨s(u, v), (G.mem_edgeFinset.trans G.mem_edgeSet).mpr ((G.mem_neighborFinset u v).mp hv)⟩

lemma one_le_minDegree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ G.minDegree := by
  have : Nonempty V := hconn.nonempty
  exact G.le_minDegree_of_forall_le_degree 1 fun u ↦ one_le_degree_of_connected hconn hcard u

lemma exists_vertex_degree_eq_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ u : V, G.degree u = G.minDegree := by
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
  exact ⟨u, le_antisymm (G.le_minDegree_of_forall_le_degree _ fun w ↦ hu w (Finset.mem_univ w))
    (G.minDegree_le_degree u)⟩

private lemma exists_vertex_degree_eq_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ u : V, G.degree u = G.maxDegree := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
  exact ⟨u, le_antisymm (G.degree_le_maxDegree u)
    (G.maxDegree_le_of_forall_degree_le _ fun w ↦ hu w (Finset.mem_univ w))⟩

lemma srb_exists_vertex_degree_eq_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ u : V, G.degree u = G.maxDegree :=
  exists_vertex_degree_eq_maxDegree G

private lemma absMatrix_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : 0 ≤ absMatrix G u v := by
  simp only [absMatrix_apply]; split_ifs <;> [exact absWeight_nonneg _ _; exact le_rfl]

private lemma sumConnectivityMatrix_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : 0 ≤ sumConnectivityMatrix G u v := by
  simp only [sumConnectivityMatrix_apply]
  split_ifs <;> [exact sumConnectivityWeight_nonneg _ _; exact le_rfl]

lemma rowSum_weightedAdjMatrix_eq_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ → ℝ) (u : V) :
    ∑ w : V, G.weightedAdjMatrix φ u w = ∑ w ∈ G.neighborFinset u, φ (G.degree u) (G.degree w) := by
  simp only [weightedAdjMatrix_apply, G.neighborFinset_eq_filter, Finset.sum_filter]

private lemma sum_sum_weightedAdjMatrix_eq_two_mul_index {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : ℝ → ℝ → ℝ) :
    ∑ u : V, ∑ w : V, G.weightedAdjMatrix φ u w = 2 * G.degreeTopologicalIndex φ := by
  rw [degreeTopologicalIndex_def]; simp only [weightedAdjMatrix_apply]; ring

lemma two_mul_index_div_card_le_weightedSpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    2 * G.degreeTopologicalIndex φ / (Fintype.card V : ℝ) ≤ G.weightedSpectralRadius φ hφ := by
  have hMs : (G.weightedAdjMatrix φ).IsSymm := G.isSymm_weightedAdjMatrix φ hφ
  let ones : V → ℝ := Function.const V 1
  have hray := hMs.dotProduct_mulVec_le_maxEigenvalue_mul ones
  rw [hMs.maxEigenvalue_eq_eigenvalues₀_zero] at hray
  have hdot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [ones, dotProduct]
  have hquad : ones ⬝ᵥ (G.weightedAdjMatrix φ *ᵥ ones) = 2 * G.degreeTopologicalIndex φ := by
    simpa [ones, dotProduct, Matrix.mulVec] using sum_sum_weightedAdjMatrix_eq_two_mul_index G φ
  rwa [hdot, hquad, ← div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hray

lemma rowSums_const_of_weightedSpectralRadius_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x)
    (heq : G.weightedSpectralRadius φ hφ =
      2 * G.degreeTopologicalIndex φ / (Fintype.card V : ℝ)) :
    ∀ u v : V, ∑ w : V, G.weightedAdjMatrix φ u w = ∑ w : V, G.weightedAdjMatrix φ v w := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ u : V, ∑ w : V, G.weightedAdjMatrix φ u w =
      (Fintype.card V : ℝ) * (G.isHermitian_weightedAdjMatrix φ hφ).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
    rw [sum_sum_weightedAdjMatrix_eq_two_mul_index]
    change 2 * G.degreeTopologicalIndex φ = (Fintype.card V : ℝ) * G.weightedSpectralRadius φ hφ
    rw [heq, mul_div_cancel₀ _ hn_pos.ne']
  have hrow := rowSums_const_of_sum_eq_card_mul_maxEigenvalue
    (G.isHermitian_weightedAdjMatrix φ hφ) hsum
  exact fun u v ↦ (hrow u).trans (hrow v).symm

private lemma isHermitian_smul_real {n : Type*} {M : Matrix n n ℝ}
    (hM : M.IsHermitian) (c : ℝ) : (c • M).IsHermitian :=
  isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp hM).smul c)

private lemma maxEigenvalue_smul_of_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (isHermitian_smul_real hM c).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      c * hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM
  have hcMs : (c • M).IsSymm := isHermitian_iff_isSymm.mp (isHermitian_smul_real hM c)
  rw [← hcMs.maxEigenvalue_eq_eigenvalues₀_zero, ← hMs.maxEigenvalue_eq_eigenvalues₀_zero]
  apply le_antisymm
  · obtain ⟨v, hv1, heig⟩ := hcMs.exists_unit_eigenvector_maxEigenvalue
    rw [← (by rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] :
      v ⬝ᵥ ((c • M) *ᵥ v) = hcMs.maxEigenvalue), Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hv1] using hMs.dotProduct_mulVec_le_maxEigenvalue_mul v) hc
  · obtain ⟨w, hw1, heig⟩ := hMs.exists_unit_eigenvector_maxEigenvalue
    rw [← (by rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one] :
      w ⬝ᵥ (M *ᵥ w) = hMs.maxEigenvalue), ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec]
    simpa [hw1] using hcMs.dotProduct_mulVec_le_maxEigenvalue_mul w

private lemma smul_sumConnectivityMatrix_entry_le_absMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ}
    (hle : ∀ u v : V, G.Adj u v → c ≤ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2))
    (u v : V) : (c • sumConnectivityMatrix G) u v ≤ absMatrix G u v := by
  simp only [Matrix.smul_apply, smul_eq_mul, sumConnectivityMatrix_apply, absMatrix_apply]
  split_ifs with huv
  · rw [absWeight_eq_sqrt_mul_sumConnectivityWeight (by positivity)]
    exact mul_le_mul_of_nonneg_right (hle u v huv) (sumConnectivityWeight_nonneg _ _)
  · simp

private lemma absMatrix_entry_le_smul_sumConnectivityMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ}
    (hle : ∀ u v : V, G.Adj u v → Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2) ≤ c)
    (u v : V) : absMatrix G u v ≤ (c • sumConnectivityMatrix G) u v := by
  simp only [Matrix.smul_apply, smul_eq_mul, sumConnectivityMatrix_apply, absMatrix_apply]
  split_ifs with huv
  · rw [absWeight_eq_sqrt_mul_sumConnectivityWeight (by positivity)]
    exact mul_le_mul_of_nonneg_right (hle u v huv) (sumConnectivityWeight_nonneg _ _)
  · simp

lemma mul_sumConnectivitySpectralRadius_le_absSpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ u v : V, G.Adj u v → c ≤ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2)) :
    sumConnectivitySpectralRadius G * c ≤ absSpectralRadius G := by
  have hmono := maxEigenvalue_mono_of_nonneg
    (isHermitian_smul_real (isHermitian_sumConnectivityMatrix G) c) (isHermitian_absMatrix G)
    (fun u v ↦ mul_nonneg hc (sumConnectivityMatrix_nonneg G u v))
    (smul_sumConnectivityMatrix_entry_le_absMatrix G hle)
  rw [maxEigenvalue_smul_of_nonneg (isHermitian_sumConnectivityMatrix G) hc] at hmono
  change c * sumConnectivitySpectralRadius G ≤ absSpectralRadius G at hmono; linarith

lemma absSpectralRadius_le_mul_sumConnectivitySpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ u v : V, G.Adj u v → Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2) ≤ c) :
    absSpectralRadius G ≤ sumConnectivitySpectralRadius G * c := by
  have hmono := maxEigenvalue_mono_of_nonneg
    (isHermitian_absMatrix G) (isHermitian_smul_real (isHermitian_sumConnectivityMatrix G) c)
    (fun u v ↦ absMatrix_nonneg G u v) (absMatrix_entry_le_smul_sumConnectivityMatrix G hle)
  rw [maxEigenvalue_smul_of_nonneg (isHermitian_sumConnectivityMatrix G) hc] at hmono
  change absSpectralRadius G ≤ c * sumConnectivitySpectralRadius G at hmono; linarith

private lemma isIrreducible_smul_of_pos {n : Type*} {M : Matrix n n ℝ}
    (hM : M.IsIrreducible) {c : ℝ} (hc : 0 < c) : (c • M).IsIrreducible := by
  refine ⟨fun i j ↦ mul_nonneg hc.le (hM.nonneg i j), fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hM.connected i j
  have hex : ∀ {a b : n} (q : @Quiver.Path n M.toQuiver a b),
      ∃ r : @Quiver.Path n (c • M).toQuiver a b,
        @Quiver.Path.length n (c • M).toQuiver _ _ r = @Quiver.Path.length n M.toQuiver _ _ q := by
    intro a b q; induction q with
    | nil => exact ⟨@Quiver.Path.nil n (c • M).toQuiver a, rfl⟩
    | cons _ e ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨@Quiver.Path.cons n (c • M).toQuiver _ _ _ r
        (PLift.up (mul_pos hc e.down)), congrArg (· + 1) hr⟩
  obtain ⟨r, hr⟩ := hex p; exact ⟨r, hr ▸ hp⟩

private lemma isIrreducible_sumConnectivityMatrix {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (sumConnectivityMatrix G).IsIrreducible := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact isIrreducible_weightedAdjMatrix_of_connected hconn sumConnectivityWeight_nonneg
    fun u v hadj ↦ sumConnectivityWeight_pos (by
      have hu : (1 : ℝ) ≤ G.degree u := by exact_mod_cast one_le_degree_of_adj hadj
      have hv : (1 : ℝ) ≤ G.degree v := by exact_mod_cast one_le_degree_of_adj hadj.symm
      linarith)

lemma card_le_two_of_connected_of_adj_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u v : V}
    (hadj : G.Adj u v) (hdu : G.degree u = 1) (hdv : G.degree v = 1) :
    Fintype.card V ≤ 2 := by
  classical
  have huniq : ∀ {c y w : V}, G.Adj c y → G.degree c = 1 → G.Adj c w → w = y :=
    fun {c y w} hcy hdc hcw ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree c ▸ hdc)
      exact (Finset.mem_singleton.mp (ha ▸ (G.mem_neighborFinset c w).mpr hcw)).trans
        (Finset.mem_singleton.mp (ha ▸ (G.mem_neighborFinset c y).mpr hcy)).symm
  have hwalk : ∀ x y : V, G.Walk x y → (x = u ∨ x = v) → (y = u ∨ y = v) := fun x y q ↦ by
    induction q with
    | nil => exact id
    | @cons a b d hab _ ih =>
      intro ha; apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (huniq hadj hdu hab)
      · exact Or.inl (huniq hadj.symm hdv hab)
  have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun z _ ↦ by
    obtain ⟨w⟩ := hconn u z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hwalk u z w (Or.inl rfl)
  simpa using (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma isIrreducible_absMatrix_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    (absMatrix G).IsIrreducible := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine isIrreducible_weightedAdjMatrix_of_connected hconn absWeight_nonneg
    fun u v hadj ↦ absWeight_pos ?_
  by_contra hle2; push Not at hle2
  have h1 : (1 : ℝ) ≤ G.degree u := by exact_mod_cast one_le_degree_of_adj hadj
  have h2 : (1 : ℝ) ≤ G.degree v := by exact_mod_cast one_le_degree_of_adj hadj.symm
  have := card_le_two_of_connected_of_adj_degree_eq_one hconn hadj
    (by exact_mod_cast (by linarith : (G.degree u : ℝ) = 1))
    (by exact_mod_cast (by linarith : (G.degree v : ℝ) = 1))
  omega

lemma eq_top_of_forall_degree_eq_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = Fintype.card V - 1) :
    G = ⊤ := by
  classical
  ext u v; rw [top_adj]
  refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).ne', Finset.mem_univ w⟩
  have hcard_eq : (G.neighborFinset u).card = (Finset.univ.erase u).card := by
    rw [G.card_neighborFinset_eq_degree, hdeg u,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  exact (G.mem_neighborFinset u v).mp ((Finset.eq_of_subset_of_card_le hsub hcard_eq.ge) ▸
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)

private lemma exists_iso_pK2UnionqK1_of_forall_degree_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ x : V, G.degree x ≤ 1) :
    ∃ p q : ℕ, 2 * p + q = Fintype.card V ∧ Nonempty (G ≃g pK2UnionqK1 p q) := by
  classical
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let partner (x : V) : V :=
    if hx : G.degree x = 1 then
      (Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree x ▸ hx)).choose
    else x
  have hpartner_eq : ∀ {x : V}, G.degree x = 1 → G.neighborFinset x = {partner x} := fun {x} hx ↦ by
    simp only [partner, hx, ↓reduceDIte]
    exact (Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree x ▸ hx)).choose_spec
  have hpartner_adj : ∀ {x : V}, G.degree x = 1 → G.Adj x (partner x) := fun {x} hx ↦ by
    rw [← G.mem_neighborFinset, hpartner_eq hx]; exact Finset.mem_singleton_self _
  have hpartner_deg : ∀ {x : V}, G.degree x = 1 → G.degree (partner x) = 1 := fun {x} hx ↦
    le_antisymm (hdeg _) (one_le_degree_of_adj (hpartner_adj hx).symm)
  have hpartner_invol : ∀ {x : V}, G.degree x = 1 → partner (partner x) = x := fun {x} hx ↦ by
    have hmem : x ∈ G.neighborFinset (partner x) :=
      (G.mem_neighborFinset _ _).mpr (hpartner_adj hx).symm
    rw [hpartner_eq (hpartner_deg hx), Finset.mem_singleton] at hmem; exact hmem.symm
  let L : Finset V := Finset.univ.filter fun x ↦ G.degree x = 1 ∧ ord x < ord (partner x)
  let R : Finset V := Finset.univ.filter fun x ↦ G.degree x = 1 ∧ ord (partner x) < ord x
  let Z : Finset V := Finset.univ.filter fun x ↦ G.degree x = 0
  have hR_mem_L : ∀ {x : V}, x ∈ R → partner x ∈ L := fun hxR ↦ by
    obtain ⟨hx1, hxlt⟩ := (Finset.mem_filter.mp hxR).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpartner_deg hx1, ?_⟩; rwa [hpartner_invol hx1]
  have hL_mem_R : ∀ {x : V}, x ∈ L → partner x ∈ R := fun hxL ↦ by
    obtain ⟨hx1, hxlt⟩ := (Finset.mem_filter.mp hxL).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpartner_deg hx1, ?_⟩; rwa [hpartner_invol hx1]
  have hR_card : R.card = L.card :=
    Finset.card_bij (fun x _ ↦ partner x) (fun _ hx ↦ hR_mem_L hx)
      (fun x hx y hy hxy ↦ by
        rw [← hpartner_invol (Finset.mem_filter.mp hx).2.1, hxy,
          hpartner_invol (Finset.mem_filter.mp hy).2.1])
      (fun y hy ↦ ⟨partner y, hL_mem_R hy, hpartner_invol (Finset.mem_filter.mp hy).2.1⟩)
  have hLR_disj : Disjoint L R := Finset.disjoint_left.mpr fun x hxL hxR ↦ by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR; omega
  have hLRZ_disj : Disjoint (L ∪ R) Z := Finset.disjoint_left.mpr fun x hxLR hxZ ↦ by
    simp only [L, R, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hxLR hxZ
    omega
  have hunion : L ∪ R ∪ Z = Finset.univ := by
    ext x; simp only [L, R, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true,
      true_and]
    have hdx := hdeg x
    rcases Nat.eq_zero_or_pos (G.degree x) with h0 | hpos
    · exact Or.inr h0
    · have h1 : G.degree x = 1 := by omega
      rcases lt_trichotomy (ord x) (ord (partner x)) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · exact absurd (ord.injective heq) (hpartner_adj h1).ne
      · exact Or.inl (Or.inr ⟨h1, hgt⟩)
  have hcard_eq : 2 * L.card + Z.card = Fintype.card V := by
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hLRZ_disj, Finset.card_union_of_disjoint hLR_disj,
      Finset.card_univ, hR_card] at htot; omega
  refine ⟨L.card, Z.card, hcard_eq, ?_⟩
  let eL : L ≃ Fin L.card := Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let eZ : Z ≃ Fin Z.card := Fintype.equivFinOfCardEq (Fintype.card_coe Z)
  have hnotLR_mem_Z : ∀ {x : V}, x ∉ L → x ∉ R → x ∈ Z := fun {x} hnL hnR ↦ by
    have : x ∈ L ∪ R ∪ Z := hunion ▸ Finset.mem_univ x; simp only [Finset.mem_union] at this; tauto
  let f : V → (Σ _ : Fin L.card, Fin 2) ⊕ Fin Z.card := fun x ↦
    if hxL : x ∈ L then .inl ⟨eL ⟨x, hxL⟩, 0⟩
    else if hxR : x ∈ R then .inl ⟨eL ⟨partner x, hR_mem_L hxR⟩, 1⟩
    else .inr (eZ ⟨x, hnotLR_mem_Z hxL hxR⟩)
  let g : (Σ _ : Fin L.card, Fin 2) ⊕ Fin Z.card → V
    | .inl ⟨i, ⟨0, _⟩⟩ => (eL.symm i).1
    | .inl ⟨i, ⟨1, _⟩⟩ => partner (eL.symm i).1
    | .inr j => (eZ.symm j).1
  have hleft : ∀ x : V, g (f x) = x := fun x ↦ by
    dsimp only [f]; split_ifs with hxL hxR
    · simp [g]
    · simp [g, hpartner_invol (Finset.mem_filter.mp hxR).2.1]
    · simp [g]
  refine ⟨⟨⟨f, g, hleft, ?_⟩, ?_⟩⟩
  · rintro (⟨i, b⟩ | j)
    · fin_cases b
      · simp [g, f, (eL.symm i).2]
      · have hp_not_L : partner (eL.symm i).1 ∉ L :=
          Finset.disjoint_right.mp hLR_disj (hL_mem_R (eL.symm i).2)
        simp [g, f, hp_not_L, hL_mem_R (eL.symm i).2,
          hpartner_invol (Finset.mem_filter.mp (eL.symm i).2).2.1]
    · have hjL : (eZ.symm j).1 ∉ L := fun h ↦
        Finset.disjoint_left.mp hLRZ_disj (Finset.mem_union_left _ h) (eZ.symm j).2
      have hjR : (eZ.symm j).1 ∉ R := fun h ↦
        Finset.disjoint_left.mp hLRZ_disj (Finset.mem_union_right _ h) (eZ.symm j).2
      simp [g, f, hjL, hjR]
  · intro u v
    have hpk2 : ∀ a b : (Σ _ : Fin L.card, Fin 2) ⊕ Fin Z.card,
        (pK2UnionqK1 L.card Z.card).Adj a b ↔
          ∃ (i : Fin L.card) (b₁ b₂ : Fin 2), b₁ ≠ b₂ ∧ a = .inl ⟨i, b₁⟩ ∧ b = .inl ⟨i, b₂⟩ := by
      rintro (⟨i₁, b₁⟩ | j₁) (⟨i₂, b₂⟩ | j₂)
      · change (sigmaGraph fun _ : Fin L.card ↦ (⊤ : SimpleGraph (Fin 2))).Adj
          ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ ↔ _
        by_cases hi : i₁ = i₂
        · subst hi
          rw [sigmaGraph_adj_mk_mk, top_adj]
          simp only [ne_eq, Sum.inl.injEq, Sigma.mk.injEq]
          refine ⟨fun hne ↦ ⟨i₁, b₁, b₂, hne, ⟨rfl, HEq.rfl⟩, ⟨rfl, HEq.rfl⟩⟩, ?_⟩
          rintro ⟨i, c₁, c₂, hne, ⟨rfl, hc₁⟩, ⟨_, hc₂⟩⟩
          cases hc₁.eq; cases hc₂.eq; exact hne
        · let x₁ : Σ _ : Fin L.card, Fin 2 := ⟨i₁, b₁⟩
          let x₂ : Σ _ : Fin L.card, Fin 2 := ⟨i₂, b₂⟩
          refine ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne
              (G := fun _ : Fin L.card ↦ (⊤ : SimpleGraph (Fin 2))) (show x₁.1 ≠ x₂.1 from hi)),
            fun h ↦ by
              rcases h with ⟨i, c₁, c₂, _, h1, h2⟩; cases h1; cases h2; exact absurd rfl hi⟩
      all_goals simp
    rw [hpk2]; constructor
    · rintro ⟨i, b₁, b₂, hne, hu, hv⟩
      dsimp only [Equiv.coe_fn_mk] at hu hv
      fin_cases b₁ <;> fin_cases b₂
      · exact absurd rfl hne
      · rw [← hleft u, hu, ← hleft v, hv]
        exact hpartner_adj (Finset.mem_filter.mp (eL.symm i).2).2.1
      · rw [← hleft u, hu, ← hleft v, hv]
        exact (hpartner_adj (Finset.mem_filter.mp (eL.symm i).2).2.1).symm
      · exact absurd rfl hne
    · intro huv
      have hu1 : G.degree u = 1 := le_antisymm (hdeg u) (one_le_degree_of_adj huv)
      have hv_eq : v = partner u := by
        have hmem := (G.mem_neighborFinset u v).mpr huv
        rw [hpartner_eq hu1, Finset.mem_singleton] at hmem; exact hmem
      subst hv_eq; by_cases huL : u ∈ L
      · have hp_not_L : partner u ∉ L := Finset.disjoint_right.mp hLR_disj (hL_mem_R huL)
        exact ⟨eL ⟨u, huL⟩, 0, 1, by decide, by simp [f, huL],
          by simp [f, hp_not_L, hL_mem_R huL, hpartner_invol hu1]⟩
      · have huR : u ∈ R := by
          have : u ∈ L ∪ R ∪ Z := hunion ▸ Finset.mem_univ u
          simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hu1] at this
          tauto
        exact ⟨eL ⟨partner u, hR_mem_L huR⟩, 1, 0, by decide,
          by simp [f, huL, huR], by simp [f, hR_mem_L huR]⟩

end Helpers

/-! ### 1. Row-Sum Constancy of $\mathcal{AS}(G)$ (Lemma 3.1) -/

section RowSumConstancy

private lemma rowSums_absMatrix_const_of_isRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular) (u v : V) :
    ∑ w : V, absMatrix G u w = ∑ w : V, absMatrix G v w := by
  rcases hreg with ⟨d, hd⟩
  have h : ∀ x : V, ∑ w : V, absMatrix G x w = (d : ℝ) * absWeight d d := fun x ↦ by
    rw [absMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
    simp [hd _, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  exact (h u).trans (h v).symm

/-- **Lemma 3.1 (minimum degree at least 1)**: for a finite simple graph `G` with
`1 ≤ G.minDegree`, all row sums of $\mathcal{AS}(G)$ are equal if and only if `G` is regular. -/
theorem rowSums_absMatrix_const_iff_of_one_le_minDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    (∀ u v : V, ∑ w : V, absMatrix G u w = ∑ w : V, absMatrix G v w) ↔ G.IsRegular := by
  refine ⟨fun hconst ↦ ?_, rowSums_absMatrix_const_of_isRegular⟩
  rcases isEmpty_or_nonempty V with _ | _
  · exact isRegular_of_subsingleton G
  · rw [G.isRegular_iff_minDegree_eq_maxDegree]; by_contra hne
    have hlt_nat : G.minDegree < G.maxDegree := lt_of_le_of_ne G.minDegree_le_maxDegree hne
    have h1 : (1 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ
    obtain ⟨u, hu⟩ := exists_vertex_degree_eq_minDegree G
    obtain ⟨v, hv⟩ := exists_vertex_degree_eq_maxDegree G
    have hpos : 0 < absWeight (G.minDegree : ℝ) (G.maxDegree : ℝ) :=
      absWeight_pos (by exact_mod_cast (show 3 ≤ G.minDegree + G.maxDegree by omega))
    have hsum_u : ∑ w : V, absMatrix G u w ≤
        (G.minDegree : ℝ) * absWeight (G.minDegree : ℝ) (G.maxDegree : ℝ) := by
      rw [absMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
      refine (Finset.sum_le_sum fun w _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hu, nsmul_eq_mul])
      rw [hu]; refine absWeight_le_of_le (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree w)]) ?_
      exact_mod_cast Nat.add_le_add_left (G.degree_le_maxDegree w) G.minDegree
    have hsum_v : (G.maxDegree : ℝ) * absWeight (G.minDegree : ℝ) (G.maxDegree : ℝ) ≤
        ∑ w : V, absMatrix G v w := by
      rw [absMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
      have hconst_v : (G.maxDegree : ℝ) * absWeight (G.minDegree : ℝ) (G.maxDegree : ℝ) =
          ∑ _w ∈ G.neighborFinset v, absWeight (G.minDegree : ℝ) (G.maxDegree : ℝ) := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hv, nsmul_eq_mul]
      rw [hconst_v]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [hv, absWeight_comm (G.minDegree : ℝ)]
      refine absWeight_le_of_le (by linarith [Nat.cast_nonneg (α := ℝ) G.maxDegree]) ?_
      exact_mod_cast Nat.add_le_add_left (G.minDegree_le_degree w) G.maxDegree
    have hstrict := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt_nat) hpos
    linarith [hconst u v]

/-- **Lemma 3.1 (unconditional characterization)**: all row sums of $\mathcal{AS}(G)$ are equal if
and only if `G` is regular or isomorphic to $p K_2 \cup q K_1$ with $2p + q = |V|$. -/
theorem rowSums_absMatrix_const_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ u v : V, ∑ w : V, absMatrix G u w = ∑ w : V, absMatrix G v w) ↔
      G.IsRegular ∨
        ∃ p q : ℕ, 2 * p + q = Fintype.card V ∧ Nonempty (G ≃g pK2UnionqK1 p q) := by
  constructor
  · intro hconst
    rcases isEmpty_or_nonempty V with _ | _
    · exact Or.inl (isRegular_of_subsingleton G)
    · rcases Nat.eq_zero_or_pos G.minDegree with hδ0 | hδ1
      · right
        obtain ⟨u₀, hu₀⟩ := exists_vertex_degree_eq_minDegree G
        rw [hδ0] at hu₀
        have hrow0 : ∀ u : V, ∑ w : V, absMatrix G u w = 0 := fun u ↦ by
          rw [hconst u u₀, absMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
          have hempty : G.neighborFinset u₀ = ∅ :=
            Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree u₀).trans hu₀)
          simp [hempty]
        have hent0 : ∀ u w : V, absMatrix G u w = 0 := fun u w ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ absMatrix_nonneg G u x).mp
            (hrow0 u) w (Finset.mem_univ w)
        refine exists_iso_pK2UnionqK1_of_forall_degree_le_one G fun x ↦ ?_
        by_contra hgt; push Not at hgt
        obtain ⟨y, hy⟩ := Finset.card_pos.mp
          (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset x).card)
        have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
        have hdy1 : 1 ≤ G.degree y := one_le_degree_of_adj hadj.symm
        have hw_pos : 0 < absWeight (G.degree x) (G.degree y) :=
          absWeight_pos (by exact_mod_cast (show 3 ≤ G.degree x + G.degree y by omega))
        have hz := hent0 x y
        simp only [absMatrix_apply, hadj, ↓reduceIte] at hz; linarith
      · exact Or.inl ((rowSums_absMatrix_const_iff_of_one_le_minDegree G hδ1).mp hconst)
  · rintro (hreg | ⟨p, q, _, ⟨e⟩⟩)
    · exact rowSums_absMatrix_const_of_isRegular hreg
    · intro u v
      have hmat0 : absMatrix G = 0 := by
        ext a b; simp only [absMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
        intro hab
        have hadj' : (pK2UnionqK1 p q).Adj (e a) (e b) := e.map_rel_iff.mpr hab
        have h0 : absMatrix (pK2UnionqK1 p q) (e a) (e b) = 0 :=
          congrFun (congrFun (absMatrix_pK2UnionqK1 p q) (e a)) (e b)
        simp only [absMatrix_apply, ite_eq_right_iff] at h0
        rw [← e.degree_eq a, ← e.degree_eq b]; convert h0 hadj'
      rw [hmat0]; simp

end RowSumConstancy

/-! ### 2. $\mathcal{ABS}$-Index Lower Bound on $\eta_1(G)$ (Theorem 3.1) -/

section AbsIndexLowerBound

/-- **Theorem 3.1 (inequality)**: for any nonempty finite simple graph `G`,
$2\mathcal{ABS}(G) / |V| \le \eta_1(G)$. -/
theorem two_mul_absIndex_div_card_le_absSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * absIndex G / (Fintype.card V : ℝ) ≤ absSpectralRadius G :=
  two_mul_index_div_card_le_weightedSpectralRadius G absWeight absWeight_comm

/-- **Theorem 3.1 (unconditional equality characterization)**: equality
$\eta_1(G) = 2\mathcal{ABS}(G) / |V|$ holds if and only if `G` is regular or isomorphic to
$p K_2 \cup q K_1$ with $2p + q = |V|$. -/
theorem two_mul_absIndex_div_card_eq_absSpectralRadius_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    absSpectralRadius G = 2 * absIndex G / (Fintype.card V : ℝ) ↔
      G.IsRegular ∨
        ∃ p q : ℕ, 2 * p + q = Fintype.card V ∧ Nonempty (G ≃g pK2UnionqK1 p q) := by
  rw [← rowSums_absMatrix_const_iff G]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨rowSums_const_of_weightedSpectralRadius_eq G absWeight absWeight_comm, fun hconst ↦ ?_⟩
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hrow_eq : ∀ u : V, ∑ w : V, absMatrix G u w = ∑ w : V, absMatrix G u₀ w :=
    fun u ↦ hconst u u₀
  have h2abs : 2 * absIndex G = (Fintype.card V : ℝ) * ∑ w : V, absMatrix G u₀ w := by
    rw [absIndex_def, ← sum_sum_weightedAdjMatrix_eq_two_mul_index]
    change ∑ u : V, ∑ w : V, absMatrix G u w = _; simp_rw [hrow_eq]; simp [nsmul_eq_mul]
  have hle1 : absSpectralRadius G ≤ ∑ w : V, absMatrix G u₀ w := by
    rw [absSpectralRadius_def]
    exact (maxEigenvalue_le_rowSum (isHermitian_absMatrix G) (absMatrix_nonneg G)).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ le_of_eq (hrow_eq u))
  have hle2 : ∑ w : V, absMatrix G u₀ w ≤ absSpectralRadius G := by
    have h := two_mul_absIndex_div_card_le_absSpectralRadius G
    rwa [h2abs, mul_div_cancel_left₀ _ hn_pos.ne'] at h
  rw [h2abs, mul_div_cancel_left₀ _ hn_pos.ne']; exact le_antisymm hle1 hle2

/-- **Theorem 3.1 (equality when minimum degree is at least 1)**: for `1 ≤ G.minDegree`,
$\eta_1(G) = 2\mathcal{ABS}(G) / |V|$ if and only if `G` is regular. -/
theorem two_mul_absIndex_div_card_eq_absSpectralRadius_iff_of_one_le_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    absSpectralRadius G = 2 * absIndex G / (Fintype.card V : ℝ) ↔ G.IsRegular := by
  rw [two_mul_absIndex_div_card_eq_absSpectralRadius_iff G,
    ← rowSums_absMatrix_const_iff G, rowSums_absMatrix_const_iff_of_one_le_minDegree G hδ]

end AbsIndexLowerBound

/-! ### 3. Minimum and Maximum Degree Bounds on $\eta_1(G)$ (Theorem 3.3) -/

section DegreeBounds

private lemma nat_mul_absWeight_self_eq_sqrt {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * absWeight (d : ℝ) (d : ℝ) = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
  rw [absWeight_self]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← Real.sqrt_sq hd_pos.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd_pos.le]
  congr 1; field_simp [hd_pos.ne']

/-- **Theorem 3.3 (lower bound)**: for any nonempty finite simple graph `G`,
$\sqrt{\delta(\delta - 1)} \le \eta_1(G)$. -/
theorem sqrt_minDegree_le_absSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt ((G.minDegree : ℝ) * ((G.minDegree : ℝ) - 1)) ≤ absSpectralRadius G := by
  rcases Nat.eq_zero_or_pos G.minDegree with hδ0 | hδ1
  · rw [hδ0]; simp [absSpectralRadius_nonneg]
  · rw [← nat_mul_absWeight_self_eq_sqrt hδ1, absSpectralRadius_def]
    refine le_trans ?_ (rowSum_le_maxEigenvalue (isHermitian_absMatrix G))
    refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
    rw [absMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
    have hδ_real : (1 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ1
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.minDegree_le_degree u))
      (absWeight_nonneg _ _)).trans ?_
    rw [← nsmul_eq_mul, ← G.card_neighborFinset_eq_degree, ← Finset.sum_const]
    refine Finset.sum_le_sum fun w _ ↦ absWeight_le_of_le (by linarith) ?_
    exact_mod_cast Nat.add_le_add (G.minDegree_le_degree u) (G.minDegree_le_degree w)

/-- **Theorem 3.3 (upper bound)**: for any nonempty finite simple graph `G`,
$\eta_1(G) \le \sqrt{\Delta(\Delta - 1)}$. -/
theorem absSpectralRadius_le_sqrt_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    absSpectralRadius G ≤ Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1)) := by
  rw [absSpectralRadius_def]
  refine (maxEigenvalue_le_rowSum (isHermitian_absMatrix G) (absMatrix_nonneg G)).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
  rw [absMatrix_def, rowSum_weightedAdjMatrix_eq_sum_neighborFinset]
  rcases Nat.eq_zero_or_pos G.maxDegree with hΔ0 | hΔ1
  · have hdu : G.degree u = 0 := Nat.eq_zero_of_le_zero (hΔ0 ▸ G.degree_le_maxDegree u)
    have hempty : G.neighborFinset u = ∅ :=
      Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree u).trans hdu)
    rw [hempty, Finset.sum_empty]; exact Real.sqrt_nonneg _
  · rw [← nat_mul_absWeight_self_eq_sqrt hΔ1]
    refine (Finset.sum_le_sum (g := fun _ ↦ absWeight (G.maxDegree : ℝ) (G.maxDegree : ℝ))
      fun w hw ↦ ?_).trans ?_
    · have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      refine absWeight_le_of_le ?_ ?_
      · have hu1 : (1 : ℝ) ≤ G.degree u := by exact_mod_cast one_le_degree_of_adj hadj
        have hw1 : (1 : ℝ) ≤ G.degree w := by exact_mod_cast one_le_degree_of_adj hadj.symm
        linarith
      · exact_mod_cast Nat.add_le_add (G.degree_le_maxDegree u) (G.degree_le_maxDegree w)
    · rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        (absWeight_nonneg _ _)

/-- **Theorem 3.3 (equality characterization)**: for `1 ≤ G.minDegree`, both degree bounds are
attained if and only if `G` is regular. -/
theorem absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff_of_one_le_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    (Real.sqrt ((G.minDegree : ℝ) * ((G.minDegree : ℝ) - 1)) = absSpectralRadius G ∧
      absSpectralRadius G = Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1))) ↔
      G.IsRegular := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hδ1 : (1 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ
    have hΔ1 : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast (hδ.trans G.minDegree_le_maxDegree)
    have hprod : (G.minDegree : ℝ) * ((G.minDegree : ℝ) - 1) =
        (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) := by
      have h := congrArg (· ^ 2) (hlo.trans hhi)
      rwa [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at h
    have hdiff : ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) *
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 1) = 0 := by linarith
    have hdeg_eq : (G.minDegree : ℝ) = (G.maxDegree : ℝ) := by
      linarith [(mul_eq_zero.mp hdiff).resolve_right (by linarith)]
    exact G.isRegular_iff_minDegree_eq_maxDegree.mpr (Nat.cast_injective hdeg_eq)
  · intro hreg
    have hmm : G.minDegree = G.maxDegree := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
    have hlo := sqrt_minDegree_le_absSpectralRadius G
    have hhi := absSpectralRadius_le_sqrt_maxDegree G
    rw [← hmm] at hhi
    exact ⟨le_antisymm hlo hhi, by rw [← hmm]; exact le_antisymm hhi hlo⟩

/-- **Theorem 3.3 (unconditional equality characterization)**: both degree bounds hold with
equality, $\sqrt{\delta(\delta - 1)} = \eta_1(G) = \sqrt{\Delta(\Delta - 1)}$, if and only if
`G` is regular or isomorphic to $p K_2 \cup q K_1$ with $2p + q = |V|$. -/
theorem absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Real.sqrt ((G.minDegree : ℝ) * ((G.minDegree : ℝ) - 1)) = absSpectralRadius G ∧
      absSpectralRadius G = Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1))) ↔
      G.IsRegular ∨
        ∃ p q : ℕ, 2 * p + q = Fintype.card V ∧ Nonempty (G ≃g pK2UnionqK1 p q) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    rcases Nat.eq_zero_or_pos G.minDegree with hδ0 | hδ1
    · have hρ0 : absSpectralRadius G = 0 := by
        rw [← hlo, hδ0]; simp
      have hle := two_mul_absIndex_div_card_le_absSpectralRadius G
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have habs0 : absIndex G = 0 := le_antisymm
        (by rw [hρ0, div_le_iff₀ hn_pos, zero_mul] at hle; linarith) (absIndex_nonneg G)
      exact (two_mul_absIndex_div_card_eq_absSpectralRadius_iff G).mp
        (by rw [hρ0, habs0]; ring)
    · exact Or.inl
        ((absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff_of_one_le_minDegree G hδ1).mp
          ⟨hlo, hhi⟩)
  · rintro (hreg | ⟨p, q, _, ⟨e⟩⟩)
    · have hmm : G.minDegree = G.maxDegree := G.isRegular_iff_minDegree_eq_maxDegree.mp hreg
      have hlo := sqrt_minDegree_le_absSpectralRadius G
      have hhi := absSpectralRadius_le_sqrt_maxDegree G
      rw [← hmm] at hhi
      exact ⟨le_antisymm hlo hhi, by rw [← hmm]; exact le_antisymm hhi hlo⟩
    · let _ : Nonempty ((Σ _ : Fin p, Fin 2) ⊕ Fin q) := ⟨e ‹Nonempty V›.some⟩
      have hρ0 : absSpectralRadius G = 0 :=
        (Iso.absSpectralRadius_eq e).trans (absSpectralRadius_pK2UnionqK1 p q)
      have hdeg_pk2 : ∀ y : (Σ _ : Fin p, Fin 2) ⊕ Fin q,
          (pK2UnionqK1 p q).degree y ≤ 1 := fun y ↦ by
        rw [← (pK2UnionqK1 p q).card_neighborFinset_eq_degree, Finset.card_le_one]
        intro a ha b hb
        rw [(pK2UnionqK1 p q).mem_neighborFinset] at ha hb
        rcases y with ⟨iy, by_⟩ | jy
        · rcases a with ⟨ia, ba⟩ | ja <;> rcases b with ⟨ib, bb⟩ | jb
          · rw [pK2UnionqK1_adj_inl_inl] at ha hb
            rcases ha with ⟨hia, hba⟩; rcases hb with ⟨hib, hbb⟩
            dsimp only at hia hba hib hbb; subst hia; subst hib
            have hba_eq : ba = bb := by
              fin_cases by_ <;> fin_cases ba <;> fin_cases bb <;> simp_all
            subst hba_eq; rfl
          · exact absurd hb (pK2UnionqK1_adj_inl_inr _ _ _ _)
          · exact absurd ha (pK2UnionqK1_adj_inl_inr _ _ _ _)
          · exact absurd ha (pK2UnionqK1_adj_inl_inr _ _ _ _)
        · rcases a with a | ja
          · exact absurd ha (pK2UnionqK1_adj_inr_inl _ _ _ _)
          · exact absurd ha (pK2UnionqK1_adj_inr_inr _ _ _ _)
      have hΔ1 : G.maxDegree ≤ 1 := G.maxDegree_le_of_forall_degree_le 1 fun x ↦ by
        rw [← e.degree_eq x]; convert hdeg_pk2 (e x)
      have hδ1 : G.minDegree ≤ 1 := G.minDegree_le_maxDegree.trans hΔ1
      have hδ_np : (G.minDegree : ℝ) * ((G.minDegree : ℝ) - 1) ≤ 0 := by
        have : (G.minDegree : ℝ) ≤ 1 := by exact_mod_cast hδ1
        nlinarith [Nat.cast_nonneg (α := ℝ) G.minDegree]
      have hΔ_np : (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) ≤ 0 := by
        have : (G.maxDegree : ℝ) ≤ 1 := by exact_mod_cast hΔ1
        nlinarith [Nat.cast_nonneg (α := ℝ) G.maxDegree]
      rw [hρ0, Real.sqrt_eq_zero_of_nonpos hδ_np, Real.sqrt_eq_zero_of_nonpos hΔ_np]
      exact ⟨rfl, rfl⟩

end DegreeBounds

/-! ### 4. Comparison with the Sum-Connectivity Spectral Radius (Theorem 3.4) -/

section SumConnectivityComparison

/-- The edge weight $\sqrt{d_u + d_v - 2}$ on unordered vertex pairs `s(u, v)`. -/
noncomputable def edgeSubTwoSqrt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2),
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩

lemma edgeSubTwoSqrt_mk {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    edgeSubTwoSqrt G s(u, v) = Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2) := rfl

private lemma edgeSubTwoSqrt_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : 0 ≤ edgeSubTwoSqrt G e := by
  induction e using Sym2.ind with | _ u v => exact Real.sqrt_nonneg _

private lemma isRegular_or_isSemiregularBipartite_of_adj_degree_add_const {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : ∀ u v : V, G.Adj u v →
      Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2) = c) :
    G.IsRegular ∨ G.IsSemiregularBipartite G.minDegree G.maxDegree := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u_max, hu_max⟩ := exists_vertex_degree_eq_maxDegree G
  obtain ⟨u_min, hu_min⟩ := exists_vertex_degree_eq_minDegree G
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by
    rw [G.card_neighborFinset_eq_degree, hu_max]
    exact (one_le_minDegree_of_connected hconn hcard).trans G.minDegree_le_maxDegree)
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by
    rw [G.card_neighborFinset_eq_degree, hu_min]; exact one_le_minDegree_of_connected hconn hcard)
  have hadj_max : G.Adj u_max u₁ := (G.mem_neighborFinset _ _).mp hu₁
  have hadj_min : G.Adj u_min v₁ := (G.mem_neighborFinset _ _).mp hv₁
  have hadd_eq : ∀ u v : V, G.Adj u v →
      (G.degree u : ℝ) + (G.degree v : ℝ) = (G.degree u_max : ℝ) + (G.degree u₁ : ℝ) := by
    intro u v hadj
    have h1 := congrArg (· ^ 2) (hc u v hadj); have h2 := congrArg (· ^ 2) (hc u_max u₁ hadj_max)
    have hdu : (1 : ℝ) ≤ G.degree u := by exact_mod_cast one_le_degree_of_adj hadj
    have hdv : (1 : ℝ) ≤ G.degree v := by exact_mod_cast one_le_degree_of_adj hadj.symm
    have hdm : (1 : ℝ) ≤ G.degree u_max := by exact_mod_cast one_le_degree_of_adj hadj_max
    have hd1 : (1 : ℝ) ≤ G.degree u₁ := by exact_mod_cast one_le_degree_of_adj hadj_max.symm
    rw [Real.sq_sqrt (by linarith)] at h1; rw [Real.sq_sqrt (by linarith)] at h2; linarith
  have hsum_max_min : (G.degree u_max : ℝ) + (G.degree u₁ : ℝ) =
      (G.minDegree : ℝ) + (G.maxDegree : ℝ) := by
    have hge : (G.minDegree : ℝ) + (G.maxDegree : ℝ) ≤
        (G.degree u_max : ℝ) + (G.degree u₁ : ℝ) := by
      rw [hu_max]; linarith [Nat.cast_le (α := ℝ).mpr (G.minDegree_le_degree u₁)]
    have hle : (G.degree u_min : ℝ) + (G.degree v₁ : ℝ) ≤
        (G.minDegree : ℝ) + (G.maxDegree : ℝ) := by
      rw [hu_min]; linarith [Nat.cast_le (α := ℝ).mpr (G.degree_le_maxDegree v₁)]
    have := hadd_eq u_min v₁ hadj_min; linarith
  have hedge_sum : ∀ u v : V, G.Adj u v → G.degree u + G.degree v = G.minDegree + G.maxDegree :=
    fun u v hadj ↦ Nat.cast_injective (by
      push_cast; exact (hadd_eq u v hadj).trans hsum_max_min :
        ((G.degree u + G.degree v : ℕ) : ℝ) = ((G.minDegree + G.maxDegree : ℕ) : ℝ))
  rcases eq_or_lt_of_le G.minDegree_le_maxDegree with hreg | hlt
  · exact Or.inl (G.isRegular_iff_minDegree_eq_maxDegree.mpr hreg)
  · right
    have hwalk : ∀ x y : V, G.Walk x y →
        (G.degree x = G.minDegree ∨ G.degree x = G.maxDegree) →
        (G.degree y = G.minDegree ∨ G.degree y = G.maxDegree) := fun x y w ↦ by
      induction w with
      | nil => exact id
      | @cons a b d hadj _ ih =>
        intro ha; apply ih; have hab := hedge_sum a b hadj
        rcases ha with ha_min | ha_max
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
    have hdeg_mem : ∀ x : V, G.degree x = G.minDegree ∨ G.degree x = G.maxDegree := fun x ↦ by
      obtain ⟨w⟩ := hconn u_max x; exact hwalk u_max x w (Or.inr hu_max)
    refine ⟨{x | G.degree x = G.minDegree}, {x | G.degree x = G.maxDegree},
      Set.ext fun x ↦ by simpa [Set.mem_union] using hdeg_mem x,
      ⟨Set.disjoint_left.mpr fun x hxm hxM ↦ hlt.ne (hxm.symm.trans hxM), fun u v huv ↦ ?_⟩,
      fun _ hx ↦ hx, fun _ hx ↦ hx⟩
    have huv_sum := hedge_sum u v huv
    rcases hdeg_mem u with hu1 | hu2 <;> rcases hdeg_mem v with hv1 | hv2 <;>
      first | omega | exact Or.inl ⟨hu1, hv2⟩ | exact Or.inr ⟨hu2, hv1⟩

/-- **Theorem 3.4 (lower bound)**: for a connected finite simple graph `G` of order at least `2`,
$\rho(\mathcal{S}(G)) \min_{uv \in E(G)} \sqrt{d_u + d_v - 2} \le \eta_1(G)$. -/
theorem sumConnectivitySpectralRadius_mul_inf_le_absSpectralRadius
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    sumConnectivitySpectralRadius G *
      Finset.inf' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard)
        (Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2),
          fun _ _ ↦ by dsimp only; rw [add_comm]⟩) ≤ absSpectralRadius G := by
  change sumConnectivitySpectralRadius G *
    Finset.inf' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard)
      (edgeSubTwoSqrt G) ≤ absSpectralRadius G
  exact mul_sumConnectivitySpectralRadius_le_absSpectralRadius
    (Finset.le_inf' (edgeFinset_nonempty_of_connected hconn hcard) _ fun e _ ↦
      edgeSubTwoSqrt_nonneg G e) fun u v huv ↦
    Finset.inf'_le (edgeSubTwoSqrt G) ((G.mem_edgeFinset.trans G.mem_edgeSet).mpr huv)

/-- **Theorem 3.4 (upper bound)**: for a connected finite simple graph `G` of order at least `2`,
$\eta_1(G) \le \rho(\mathcal{S}(G)) \max_{uv \in E(G)} \sqrt{d_u + d_v - 2}$. -/
theorem absSpectralRadius_le_sumConnectivitySpectralRadius_mul_sup
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    absSpectralRadius G ≤ sumConnectivitySpectralRadius G *
      Finset.sup' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard)
        (Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2),
          fun _ _ ↦ by dsimp only; rw [add_comm]⟩) := by
  change absSpectralRadius G ≤ sumConnectivitySpectralRadius G *
    Finset.sup' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard) (edgeSubTwoSqrt G)
  obtain ⟨e, he⟩ := edgeFinset_nonempty_of_connected hconn hcard
  exact absSpectralRadius_le_mul_sumConnectivitySpectralRadius
    ((edgeSubTwoSqrt_nonneg G e).trans (Finset.le_sup' (edgeSubTwoSqrt G) he)) fun u v huv ↦
    Finset.le_sup' (edgeSubTwoSqrt G) ((G.mem_edgeFinset.trans G.mem_edgeSet).mpr huv)

private lemma absSpectralRadius_eq_mul_const_of_isRegular_or_semiregular
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg_sr : G.IsRegular ∨ G.IsSemiregularBipartite G.minDegree G.maxDegree) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ e ∈ G.edgeFinset, edgeSubTwoSqrt G e = c) ∧
      absSpectralRadius G = sumConnectivitySpectralRadius G * c := by
  have hc_exists : ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : V, G.Adj u v →
      Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2) = c := by
    rcases hreg_sr with ⟨d, hd⟩ | hsr
    · exact ⟨Real.sqrt ((d : ℝ) + (d : ℝ) - 2), Real.sqrt_nonneg _, fun u v _ ↦ by rw [hd u, hd v]⟩
    · refine ⟨Real.sqrt ((G.minDegree : ℝ) + (G.maxDegree : ℝ) - 2), Real.sqrt_nonneg _,
        fun u v huv ↦ ?_⟩
      rcases hsr.edge_degree_pair huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv, add_comm]
  obtain ⟨c, hc_nn, hc⟩ := hc_exists
  refine ⟨c, hc_nn, fun e he ↦ ?_, le_antisymm
    (absSpectralRadius_le_mul_sumConnectivitySpectralRadius hc_nn fun u v h ↦ le_of_eq (hc u v h))
    (mul_sumConnectivitySpectralRadius_le_absSpectralRadius hc_nn fun u v h ↦
      le_of_eq (hc u v h).symm)⟩
  induction e using Sym2.ind with | _ u v =>
    rw [edgeSubTwoSqrt_mk]; exact hc u v ((G.mem_edgeFinset.trans G.mem_edgeSet).mp he)

lemma isRegular_of_absSpectralRadius_eq_zero_of_one_le_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (hρ0 : absSpectralRadius G = 0) : G.IsRegular := by
  refine (two_mul_absIndex_div_card_eq_absSpectralRadius_iff_of_one_le_minDegree G hδ).mp ?_
  have hle := two_mul_absIndex_div_card_le_absSpectralRadius G
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have habs0 : absIndex G = 0 := le_antisymm
    (by rw [hρ0, div_le_iff₀ hn_pos, zero_mul] at hle; linarith) (absIndex_nonneg G)
  rw [hρ0, habs0]; ring

private lemma isRegular_or_isSemiregularBipartite_of_smul_sumConnectivityMatrix_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {c : ℝ}
    (hmat_eq : c • sumConnectivityMatrix G = absMatrix G) :
    G.IsRegular ∨ G.IsSemiregularBipartite G.minDegree G.maxDegree := by
  refine isRegular_or_isSemiregularBipartite_of_adj_degree_add_const (c := c) hconn hcard
    fun u v huv ↦ ?_
  have hent := congrArg (fun M : Matrix V V ℝ ↦ M u v) hmat_eq
  have hdeg_pos : (0 : ℝ) < (G.degree u : ℝ) + (G.degree v : ℝ) := by
    exact_mod_cast (show 1 ≤ G.degree u + G.degree v by have := one_le_degree_of_adj huv; omega)
  simp only [Matrix.smul_apply, smul_eq_mul, sumConnectivityMatrix_apply, absMatrix_apply,
    huv, ↓reduceIte] at hent
  rw [absWeight_eq_sqrt_mul_sumConnectivityWeight hdeg_pos.le] at hent
  exact (mul_right_cancel₀ (sumConnectivityWeight_pos hdeg_pos).ne' hent).symm

/-- **Theorem 3.4 (lower equality characterization)**: equality
$\eta_1(G) = \rho(\mathcal{S}(G)) \min_{uv \in E(G)} \sqrt{d_u + d_v - 2}$ holds if and only if
`G` is regular or $(\delta, \Delta)$-semiregular bipartite. -/
theorem sumConnectivitySpectralRadius_mul_inf_eq_absSpectralRadius_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    sumConnectivitySpectralRadius G *
      Finset.inf' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard)
        (Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2),
          fun _ _ ↦ by dsimp only; rw [add_comm]⟩) = absSpectralRadius G ↔
      G.IsRegular ∨ G.IsSemiregularBipartite G.minDegree G.maxDegree := by
  let hne := edgeFinset_nonempty_of_connected hconn hcard
  let smin : ℝ := Finset.inf' G.edgeFinset hne (edgeSubTwoSqrt G)
  change sumConnectivitySpectralRadius G * smin = absSpectralRadius G ↔ _
  constructor
  · intro heq
    rcases eq_or_lt_of_le
      (Finset.le_inf' hne _ fun e _ ↦ edgeSubTwoSqrt_nonneg G e : 0 ≤ smin) with hs0 | hspos
    · have hρ0 : absSpectralRadius G = 0 := by
        rw [← heq]
        change sumConnectivitySpectralRadius G * Finset.inf' G.edgeFinset hne (edgeSubTwoSqrt G) = 0
        rw [← hs0, mul_zero]
      exact Or.inl (isRegular_of_absSpectralRadius_eq_zero_of_one_le_minDegree G
        (one_le_minDegree_of_connected hconn hcard) hρ0)
    · have hirr := isIrreducible_smul_of_pos (isIrreducible_sumConnectivityMatrix hconn hcard) hspos
      have hle_mat := smul_sumConnectivityMatrix_entry_le_absMatrix G fun u v huv ↦ by
        change smin ≤ edgeSubTwoSqrt G s(u, v)
        exact Finset.inf'_le (edgeSubTwoSqrt G) ((G.mem_edgeFinset.trans G.mem_edgeSet).mpr huv)
      have hmat_eq : smin • sumConnectivityMatrix G = absMatrix G := by
        by_contra hmat_ne
        have hlt := maxEigenvalue_lt_of_isIrreducible
          (isHermitian_smul_real (isHermitian_sumConnectivityMatrix G) smin)
          (isHermitian_absMatrix G) hirr hle_mat hmat_ne
        rw [maxEigenvalue_smul_of_nonneg (isHermitian_sumConnectivityMatrix G) hspos.le] at hlt
        change smin * sumConnectivitySpectralRadius G < absSpectralRadius G at hlt; linarith
      exact isRegular_or_isSemiregularBipartite_of_smul_sumConnectivityMatrix_eq hconn hcard hmat_eq
  · intro hreg_sr
    obtain ⟨c, _, hc_edge, heq⟩ :=
      absSpectralRadius_eq_mul_const_of_isRegular_or_semiregular hreg_sr
    have hsmin_eq : smin = c := le_antisymm
      (by obtain ⟨e, he⟩ := hne
          exact (Finset.inf'_le (edgeSubTwoSqrt G) he).trans_eq (hc_edge e he))
      (Finset.le_inf' hne _ fun e he ↦ le_of_eq (hc_edge e he).symm)
    rw [hsmin_eq, heq]

/-- **Theorem 3.4 (upper equality characterization)**: equality
$\eta_1(G) = \rho(\mathcal{S}(G)) \max_{uv \in E(G)} \sqrt{d_u + d_v - 2}$ holds if and only if
`G` is regular or $(\delta, \Delta)$-semiregular bipartite. -/
theorem absSpectralRadius_eq_sumConnectivitySpectralRadius_mul_sup_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    absSpectralRadius G = sumConnectivitySpectralRadius G *
      Finset.sup' G.edgeFinset (edgeFinset_nonempty_of_connected hconn hcard)
        (Sym2.lift ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) + (G.degree v : ℝ) - 2),
          fun _ _ ↦ by dsimp only; rw [add_comm]⟩) ↔
      G.IsRegular ∨ G.IsSemiregularBipartite G.minDegree G.maxDegree := by
  let hne := edgeFinset_nonempty_of_connected hconn hcard
  let smax : ℝ := Finset.sup' G.edgeFinset hne (edgeSubTwoSqrt G)
  change absSpectralRadius G = sumConnectivitySpectralRadius G * smax ↔ _
  constructor
  · intro heq
    rcases eq_or_lt_of_le (by
      obtain ⟨e, he⟩ := hne
      exact (edgeSubTwoSqrt_nonneg G e).trans (Finset.le_sup' (edgeSubTwoSqrt G) he) :
        0 ≤ smax) with hs0 | hspos
    · refine isRegular_or_isSemiregularBipartite_of_adj_degree_add_const (c := 0) hconn hcard
        fun u v huv ↦ ?_
      have hle : edgeSubTwoSqrt G s(u, v) ≤ smax :=
        Finset.le_sup' (edgeSubTwoSqrt G) ((G.mem_edgeFinset.trans G.mem_edgeSet).mpr huv)
      rw [edgeSubTwoSqrt_mk] at hle; exact le_antisymm (by linarith) (Real.sqrt_nonneg _)
    · have hcard3 : 3 ≤ Fintype.card V := by
        by_contra hlt3
        have hsmax_le0 : smax ≤ 0 := Finset.sup'_le hne _ fun e _ ↦ by
          induction e using Sym2.ind with | _ u v =>
            have := degree_lt_card G u; have := degree_lt_card G v
            rw [edgeSubTwoSqrt_mk]; refine (Real.sqrt_eq_zero_of_nonpos ?_).le
            have : (G.degree u : ℝ) ≤ 1 := by exact_mod_cast (by omega : G.degree u ≤ 1)
            have : (G.degree v : ℝ) ≤ 1 := by exact_mod_cast (by omega : G.degree v ≤ 1)
            linarith
        linarith
      have hirr := isIrreducible_absMatrix_of_connected hconn hcard3
      have hle_mat := absMatrix_entry_le_smul_sumConnectivityMatrix G fun u v huv ↦ by
        change edgeSubTwoSqrt G s(u, v) ≤ smax
        exact Finset.le_sup' (edgeSubTwoSqrt G) ((G.mem_edgeFinset.trans G.mem_edgeSet).mpr huv)
      have hmat_eq : absMatrix G = smax • sumConnectivityMatrix G := by
        by_contra hmat_ne
        have hlt := maxEigenvalue_lt_of_isIrreducible
          (isHermitian_absMatrix G)
          (isHermitian_smul_real (isHermitian_sumConnectivityMatrix G) smax)
          hirr hle_mat hmat_ne
        rw [maxEigenvalue_smul_of_nonneg (isHermitian_sumConnectivityMatrix G) hspos.le] at hlt
        change absSpectralRadius G < smax * sumConnectivitySpectralRadius G at hlt; linarith
      exact isRegular_or_isSemiregularBipartite_of_smul_sumConnectivityMatrix_eq
        hconn hcard hmat_eq.symm
  · intro hreg_sr
    obtain ⟨c, _, hc_edge, heq⟩ :=
      absSpectralRadius_eq_mul_const_of_isRegular_or_semiregular hreg_sr
    have hsmax_eq : smax = c := le_antisymm
      (Finset.sup'_le hne _ fun e he ↦ le_of_eq (hc_edge e he))
      (by obtain ⟨e, he⟩ := hne
          exact (hc_edge e he).symm.trans_le (Finset.le_sup' (edgeSubTwoSqrt G) he))
    rw [hsmax_eq, heq]

end SumConnectivityComparison

end Papers.arxiv_2409_03287
