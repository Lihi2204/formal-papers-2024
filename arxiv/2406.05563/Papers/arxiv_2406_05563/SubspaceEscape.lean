module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Montgomery, "The negative energy N-body problem has finite diameter", arXiv:2406.05563,
https://arxiv.org/abs/2406.05563. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2406_05563.PolyhedralEscape
public import Papers.arxiv_2406_05563.NBodyCollision
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Escape from Hyperplane and Subspace Arrangements and the N-Body Collision Locus

Formalization of Section 3 (`Theorem \ref{thm: subspace arrangements}`) and Sections 5.3–5.4
(`Proposition \ref{thm: hyperplanes}`) of Richard Montgomery, *The negative energy N-body problem
has finite diameter* (`arXiv:2406.05563`), together with specialization to the Newtonian $N$-body
collision locus.

## Main declarations

* Hyperplane arrangements and chamber decomposition (Section 5.4, Proposition 5.1):
  `Papers.arxiv_2406_05563.hyperplaneOfNormal`,
  `Papers.arxiv_2406_05563.hyperplaneArrangement`,
  `Papers.arxiv_2406_05563.infDist_hyperplaneOfNormal_eq`,
  `Papers.arxiv_2406_05563.infDist_hyperplaneArrangement_eq`,
  `Papers.arxiv_2406_05563.chamberNormals`,
  `Papers.arxiv_2406_05563.chamberCone`,
  `Papers.arxiv_2406_05563.exists_notMem_hyperplaneArrangement`,
  `Papers.arxiv_2406_05563.exists_active_chamberCone_mem`,
  `Papers.arxiv_2406_05563.frontier_chamberCone_subset_hyperplaneArrangement`,
  `Papers.arxiv_2406_05563.infDist_hyperplaneArrangement_eq_frontier_chamberCone`,
  `Papers.arxiv_2406_05563.frontier_distNeighborhood_hyperplaneArrangement_eq`,
  `Papers.arxiv_2406_05563.exists_hyperplaneArrangement_escape`.
* Subspace arrangements (Section 5.3 and Theorem 3.1):
  `Papers.arxiv_2406_05563.subspaceArrangement`,
  `Papers.arxiv_2406_05563.exists_notMem_subspaceArrangement`,
  `Papers.arxiv_2406_05563.exists_subspaceArrangement_hyperplane_bound`,
  `Papers.arxiv_2406_05563.exists_subspaceArrangement_escape`.
* Specialization to the $N$-body collision locus:
  `Papers.arxiv_2406_05563.exists_collisionLocus_massEscape`.

## Source correspondence

From `DiameterL.tex`:
* Section 3 (`Theorem \ref{thm: subspace arrangements}`, lines 463–468): existence of a uniform
  positive global unit-ray escape rate from any finite union of proper linear subspaces of a
  finite-dimensional real inner-product space, and upper bound by
  `1 / dist(0, \partial N_1(\Delta))`.
* Section 5.3 (`\subsection{Reduction to Hyperplane arrangements}`, lines 565–589): enclosure of a
  subspace arrangement in a hyperplane arrangement and monotonicity of escape distance.
* Section 5.4 (`Proposition \ref{thm: hyperplanes}` and `\subsection{Reduction to a Convex
  polyhedral cone}`, lines 591–657): distance to a hyperplane arrangement, decomposition of the
  complement into open polyhedral chambers, and global escape from hyperplane arrangements via
  `exists_polyhedralCone_escape`.
-/

public section

namespace Papers.arxiv_2406_05563

open scoped InnerProductSpace

/-! ### Private Auxiliary Lemmas -/

section PrivateHelpers

private lemma abs_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) {B : ℝ} (hB : ∀ i ∈ s, |f i - g i| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hle : s.inf' hs g - B ≤ s.inf' hs f := by
      rw [Finset.le_inf'_iff]
      intro i hi
      calc s.inf' hs g - B ≤ g i - B := sub_le_sub_right (Finset.inf'_le g hi) B
        _ ≤ f i := by linarith [(abs_le.mp (hB i hi)).1]
    linarith
  · have hle : s.inf' hs f - B ≤ s.inf' hs g := by
      rw [Finset.le_inf'_iff]
      intro i hi
      calc s.inf' hs f - B ≤ f i - B := sub_le_sub_right (Finset.inf'_le f hi) B
        _ ≤ g i := by linarith [(abs_le.mp (hB i hi)).2]
    linarith

private lemma infDist_biUnion_finset {α ι : Type*} [PseudoMetricSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → Set α) (hf : ∀ i ∈ s, (f i).Nonempty) (x : α) :
    Metric.infDist x (⋃ i ∈ s, f i) = s.inf' hs (fun i ↦ Metric.infDist x (f i)) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro i hi
    exact Metric.infDist_le_infDist_of_subset (Set.subset_biUnion_of_mem hi) (hf i hi)
  · obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨y₀, hy₀⟩ := hf i₀ hi₀
    refine (Metric.le_infDist ⟨y₀, Set.mem_biUnion hi₀ hy₀⟩).mpr fun y hy ↦ ?_
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
    exact (Finset.inf'_le (fun j ↦ Metric.infDist x (f j)) hi).trans
      (Metric.infDist_le_dist_of_mem hyi)

private lemma exists_forall_notMem_finset_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {L : Fin k → Submodule ℝ E} (hL : ∀ i : Fin k, L i ≠ ⊤) (s : Finset (Fin k)) :
    ∃ w : E, ∀ i ∈ s, w ∉ L i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hqa : q ∉ L a
    · refine ⟨q, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hqa
      · exact hq i his
    · push Not at hqa
      have hw_ex : ∃ u : E, u ∉ L a := by
        by_contra hall
        push Not at hall
        apply hL a
        ext x
        simp [hall x]
      obtain ⟨u, hu⟩ := hw_ex
      let bad : Fin k → ℝ := fun i ↦
        if h : ∃ t : ℝ, q + t • u ∈ L i then Classical.choose h else 0
      let t₀ : ℝ := 1 + ∑ i ∈ s, |bad i|
      have ht₀_pos : 0 < t₀ := by
        have hsum : 0 ≤ ∑ i ∈ s, |bad i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      refine ⟨q + t₀ • u, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have hsmul : t₀ • u ∈ L i := by simpa using (L i).sub_mem hmem hqa
        have hu_mem : u ∈ L i := by
          have := (L i).smul_mem t₀⁻¹ hsmul
          rwa [smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul] at this
        exact hu hu_mem
      · intro hmem
        have hex : ∃ t : ℝ, q + t • u ∈ L i := ⟨t₀, hmem⟩
        have hbad_mem : q + bad i • u ∈ L i := by
          simpa [bad, hex] using Classical.choose_spec hex
        have hdiff : (t₀ - bad i) • u ∈ L i := by
          have := (L i).sub_mem hmem hbad_mem
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hne_sub : t₀ - bad i ≠ 0 := by
          have hle : |bad i| ≤ ∑ j ∈ s, |bad j| :=
            Finset.single_le_sum (f := fun j ↦ |bad j|) (fun _ _ ↦ abs_nonneg _) his
          have hlt : bad i < t₀ := lt_of_le_of_lt (le_abs_self _) (by linarith)
          linarith
        have hu_mem : u ∈ L i := by
          have := (L i).smul_mem (t₀ - bad i)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ hne_sub, one_smul] at this
        have hq_mem : q ∈ L i := by
          have := (L i).sub_mem hmem ((L i).smul_mem t₀ hu_mem)
          simpa using this
        exact hq i his hq_mem

end PrivateHelpers

/-! ### Section 5.4: Hyperplane Arrangements and Chamber Decomposition -/

section HyperplaneArrangements

/-- The linear hyperplane `{q | inner ℝ u q = 0}` orthogonal to a vector `u`. -/
@[expose]
def hyperplaneOfNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : Set E :=
  {q | inner ℝ u q = 0}

/-- Definitional equation for `hyperplaneOfNormal`. -/
theorem hyperplaneOfNormal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) :
    hyperplaneOfNormal u = {q | inner ℝ u q = 0} :=
  rfl

/-- Membership characterization for `hyperplaneOfNormal`. -/
@[simp]
theorem mem_hyperplaneOfNormal_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u q : E} :
    q ∈ hyperplaneOfNormal u ↔ inner ℝ u q = 0 :=
  Iff.rfl

/-- The origin `0` belongs to `hyperplaneOfNormal u`. -/
theorem zero_mem_hyperplaneOfNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) :
    (0 : E) ∈ hyperplaneOfNormal u := by
  simp

/-- Every hyperplane `hyperplaneOfNormal u` is nonempty. -/
theorem hyperplaneOfNormal_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) :
    (hyperplaneOfNormal u).Nonempty :=
  ⟨0, zero_mem_hyperplaneOfNormal u⟩

/-- Every hyperplane `hyperplaneOfNormal u` is closed. -/
theorem isClosed_hyperplaneOfNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) :
    IsClosed (hyperplaneOfNormal u) :=
  isClosed_singleton.preimage (continuous_const.inner continuous_id)

/-- Distance from a point `q` to a hyperplane `hyperplaneOfNormal u` with unit normal `‖u‖ = 1`
equals `|inner ℝ u q|`. -/
theorem infDist_hyperplaneOfNormal_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (q : E) :
    Metric.infDist q (hyperplaneOfNormal u) = |inner ℝ u q| := by
  refine le_antisymm ?_ ?_
  · let y : E := q - (inner ℝ u q) • u
    have hy : y ∈ hyperplaneOfNormal u := by
      simp [y, inner_sub_right, inner_smul_right, hu]
    calc
      Metric.infDist q (hyperplaneOfNormal u) ≤ dist q y := Metric.infDist_le_dist_of_mem hy
      _ = ‖q - (q - (inner ℝ u q) • u)‖ := dist_eq_norm _ _
      _ = ‖(inner ℝ u q) • u‖ := by rw [sub_sub_cancel]
      _ = |inner ℝ u q| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |inner ℝ u q| := by rw [hu, mul_one]
  · refine (Metric.le_infDist (hyperplaneOfNormal_nonempty u)).mpr fun y hy ↦ ?_
    have hy0 : inner ℝ u y = 0 := mem_hyperplaneOfNormal_iff.mp hy
    calc
      |inner ℝ u q| = |inner ℝ u (q - y)| := by rw [inner_sub_right, hy0, sub_zero]
      _ ≤ ‖u‖ * ‖q - y‖ := abs_real_inner_le_norm u (q - y)
      _ = dist q y := by rw [hu, one_mul, dist_eq_norm]

/-- The hyperplane arrangement `⋃ i : Fin k, hyperplaneOfNormal (n i)` determined by a finite
family of normal vectors `n : Fin k → E`. -/
@[expose]
def hyperplaneArrangement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) : Set E :=
  ⋃ i : Fin k, hyperplaneOfNormal (n i)

/-- Definitional equation for `hyperplaneArrangement`. -/
theorem hyperplaneArrangement_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) :
    hyperplaneArrangement n = ⋃ i : Fin k, hyperplaneOfNormal (n i) :=
  rfl

/-- Membership characterization for `hyperplaneArrangement`. -/
@[simp]
theorem mem_hyperplaneArrangement_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {n : Fin k → E} {q : E} :
    q ∈ hyperplaneArrangement n ↔ ∃ i : Fin k, inner ℝ (n i) q = 0 := by
  simp [hyperplaneArrangement]

/-- When `0 < k`, the origin `0` belongs to `hyperplaneArrangement n`. -/
theorem zero_mem_hyperplaneArrangement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 0 < k) (n : Fin k → E) :
    (0 : E) ∈ hyperplaneArrangement n := by
  rw [mem_hyperplaneArrangement_iff]
  exact ⟨⟨0, hk⟩, by simp⟩

/-- When `0 < k`, `hyperplaneArrangement n` is nonempty. -/
theorem hyperplaneArrangement_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 0 < k) (n : Fin k → E) :
    (hyperplaneArrangement n).Nonempty :=
  ⟨0, zero_mem_hyperplaneArrangement hk n⟩

/-- Every finite hyperplane arrangement `hyperplaneArrangement n` is closed. -/
theorem isClosed_hyperplaneArrangement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) :
    IsClosed (hyperplaneArrangement n) :=
  isClosed_iUnion_of_finite fun i ↦ isClosed_hyperplaneOfNormal (n i)

/-- Equation `(5)` (line 612 of `DiameterL.tex`): when `0 < k` and `∀ i, ‖n i‖ = 1`, the distance
from `q` to `hyperplaneArrangement n` equals `min_{i : Fin k} |inner ℝ (n i) q|`. -/
theorem infDist_hyperplaneArrangement_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 0 < k) {n : Fin k → E} (hn : ∀ i : Fin k, ‖n i‖ = 1) (q : E) :
    Metric.infDist q (hyperplaneArrangement n) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun i ↦ |inner ℝ (n i) q|) := by
  have hunion : hyperplaneArrangement n = ⋃ i ∈ Finset.univ, hyperplaneOfNormal (n i) := by
    ext x
    simp [hyperplaneArrangement]
  rw [hunion, infDist_biUnion_finset Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    (fun i ↦ hyperplaneOfNormal (n i)) (fun i _ ↦ hyperplaneOfNormal_nonempty (n i))]
  congr 1
  ext i
  exact infDist_hyperplaneOfNormal_eq (hn i) q

/-- Signed normal vectors `(if σ i then 1 else -1) • n i` associated to a sign pattern
`σ : Fin k → Bool`. -/
@[expose]
def chamberNormals {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) (σ : Fin k → Bool) : Fin k → E :=
  fun i ↦ (if σ i then (1 : ℝ) else -1) • n i

/-- Definitional equation for `chamberNormals`. -/
theorem chamberNormals_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) (σ : Fin k → Bool) :
    chamberNormals n σ = fun i ↦ (if σ i then (1 : ℝ) else -1) • n i :=
  rfl

/-- Application characterization for `chamberNormals`. -/
@[simp]
theorem chamberNormals_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) (σ : Fin k → Bool) (i : Fin k) :
    chamberNormals n σ i = (if σ i then (1 : ℝ) else -1) • n i :=
  rfl

/-- If `n i` has unit norm, then `chamberNormals n σ i` has unit norm. -/
theorem norm_chamberNormals {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {n : Fin k → E} (hn : ∀ i : Fin k, ‖n i‖ = 1) (σ : Fin k → Bool) (i : Fin k) :
    ‖chamberNormals n σ i‖ = 1 := by
  rw [chamberNormals_apply, norm_smul, Real.norm_eq_abs, hn i, mul_one]
  cases σ i <;> norm_num

/-- Inner product with `chamberNormals n σ i`. -/
theorem inner_chamberNormals {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) (σ : Fin k → Bool) (i : Fin k) (q : E) :
    inner ℝ (chamberNormals n σ i) q = (if σ i then (1 : ℝ) else -1) * inner ℝ (n i) q := by
  rw [chamberNormals_apply, inner_smul_left]
  cases σ i <;> simp

/-- Absolute value of inner product with `chamberNormals n σ i` equals `|inner ℝ (n i) q|`. -/
theorem abs_inner_chamberNormals {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) (σ : Fin k → Bool) (i : Fin k) (q : E) :
    |inner ℝ (chamberNormals n σ i) q| = |inner ℝ (n i) q| := by
  rw [inner_chamberNormals, abs_mul]
  cases σ i <;> simp

/-- The closed polyhedral chamber `polyhedralCone (chamberNormals n σ)` associated to a sign
pattern `σ : Fin k → Bool`. -/
@[expose]
def chamberCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) (σ : Fin k → Bool) : Set E :=
  polyhedralCone (chamberNormals n σ)

/-- Definitional equation for `chamberCone`. -/
theorem chamberCone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (n : Fin k → E) (σ : Fin k → Bool) :
    chamberCone n σ = polyhedralCone (chamberNormals n σ) :=
  rfl

/-- Membership characterization for `chamberCone`. -/
@[simp]
theorem mem_chamberCone_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {n : Fin k → E} {σ : Fin k → Bool} {q : E} :
    q ∈ chamberCone n σ ↔ ∀ i : Fin k, 0 ≤ inner ℝ (chamberNormals n σ i) q :=
  Iff.rfl

/-- For any finite family of unit normals `n : Fin k → E`, there exists a point `q₀ : E` outside
`hyperplaneArrangement n`. -/
theorem exists_notMem_hyperplaneArrangement {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {n : Fin k → E} (hn : ∀ i : Fin k, ‖n i‖ = 1) :
    ∃ q₀ : E, q₀ ∉ hyperplaneArrangement n := by
  let L : Fin k → Submodule ℝ E := fun i ↦
    { carrier := {q | inner ℝ (n i) q = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        change inner ℝ (n i) (_ + _) = 0
        rw [inner_add_right, ha, hb, add_zero]
      smul_mem' := fun r {q} ha ↦ by
        change inner ℝ (n i) (r • q) = 0
        rw [inner_smul_right, ha, mul_zero] }
  have hL : ∀ i : Fin k, L i ≠ ⊤ := by
    intro i htop
    have hmem : n i ∈ L i := by
      rw [htop]
      exact Submodule.mem_top
    have h0 : inner ℝ (n i) (n i) = 0 := hmem
    rw [real_inner_self_eq_norm_sq, hn i] at h0
    norm_num at h0
  obtain ⟨q₀, hq₀⟩ := exists_forall_notMem_finset_submodule hL Finset.univ
  refine ⟨q₀, ?_⟩
  rw [mem_hyperplaneArrangement_iff]
  rintro ⟨i, hi⟩
  exact hq₀ i (Finset.mem_univ i) hi

/-- Every point `p : E` lies in at least one closed chamber `chamberCone n σ` whose interior is
nonempty. -/
theorem exists_active_chamberCone_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {n : Fin k → E} (hn : ∀ i : Fin k, ‖n i‖ = 1) (p : E) :
    ∃ σ : Fin k → Bool, (interior (chamberCone n σ)).Nonempty ∧ p ∈ chamberCone n σ := by
  obtain ⟨q₀, hq₀⟩ := exists_notMem_hyperplaneArrangement hn
  rw [mem_hyperplaneArrangement_iff, not_exists] at hq₀
  let B : ℝ := 1 + ∑ i : Fin k, |inner ℝ (n i) q₀| / |inner ℝ (n i) p|
  have hB_pos : 0 < B := by
    have hsum : 0 ≤ ∑ i : Fin k, |inner ℝ (n i) q₀| / |inner ℝ (n i) p| :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  let ε : ℝ := B⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hB_pos
  have hε_bound : ∀ i : Fin k, inner ℝ (n i) p ≠ 0 →
      ε * |inner ℝ (n i) q₀| < |inner ℝ (n i) p| := by
    intro i hpi
    have hpi_pos : 0 < |inner ℝ (n i) p| := abs_pos.mpr hpi
    have hle : |inner ℝ (n i) q₀| / |inner ℝ (n i) p| ≤
        ∑ j : Fin k, |inner ℝ (n j) q₀| / |inner ℝ (n j) p| :=
      Finset.single_le_sum (f := fun j ↦ |inner ℝ (n j) q₀| / |inner ℝ (n j) p|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    have hmul : |inner ℝ (n i) q₀| < B * |inner ℝ (n i) p| :=
      (div_lt_iff₀ hpi_pos).mp (by linarith)
    dsimp [ε]
    rw [inv_mul_eq_div, div_lt_iff₀ hB_pos]
    linarith
  have hpert_ne : ∀ i : Fin k, inner ℝ (n i) (p + ε • q₀) ≠ 0 := by
    intro i h0
    rw [inner_add_right, inner_smul_right] at h0
    by_cases hpi : inner ℝ (n i) p = 0
    · rw [hpi, zero_add, mul_eq_zero] at h0
      rcases h0 with hε0 | hq0
      · exact hε_pos.ne' hε0
      · exact hq₀ i hq0
    · have hb := hε_bound i hpi
      have heq : inner ℝ (n i) p = -(ε * inner ℝ (n i) q₀) := eq_neg_of_add_eq_zero_left h0
      have habs : |inner ℝ (n i) p| = ε * |inner ℝ (n i) q₀| := by
        rw [heq, abs_neg, abs_mul, abs_of_pos hε_pos]
      linarith
  let σ : Fin k → Bool := fun i ↦ decide (0 < inner ℝ (n i) (p + ε • q₀))
  refine ⟨σ, ⟨p + ε • q₀, ?_⟩, ?_⟩
  · rw [chamberCone_def, interior_polyhedralCone_eq (norm_chamberNormals hn σ)]
    intro i
    rw [inner_chamberNormals]
    rcases lt_or_gt_of_ne (hpert_ne i) with hneg | hpos
    · have hσ : σ i = false := by simp [σ, not_lt.mpr hneg.le]
      simp [hσ, hneg]
    · have hσ : σ i = true := by simp [σ, hpos]
      simp [hσ, hpos]
  · intro i
    rw [inner_chamberNormals]
    by_cases hpi : inner ℝ (n i) p = 0
    · simp [hpi]
    · have hb := hε_bound i hpi
      rcases lt_or_gt_of_ne hpi with hp_neg | hp_pos
      · have habs : |inner ℝ (n i) p| = -inner ℝ (n i) p := abs_of_neg hp_neg
        have hpert_neg : inner ℝ (n i) (p + ε • q₀) < 0 := by
          rw [inner_add_right, inner_smul_right]
          have hle : ε * inner ℝ (n i) q₀ ≤ ε * |inner ℝ (n i) q₀| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
          linarith
        have hσ : σ i = false := by simp [σ, not_lt.mpr hpert_neg.le]
        simp [hσ, hp_neg.le]
      · have habs : |inner ℝ (n i) p| = inner ℝ (n i) p := abs_of_pos hp_pos
        have hpert_pos : 0 < inner ℝ (n i) (p + ε • q₀) := by
          rw [inner_add_right, inner_smul_right]
          have hle : -(ε * |inner ℝ (n i) q₀|) ≤ ε * inner ℝ (n i) q₀ := by
            have := neg_abs_le (inner ℝ (n i) q₀)
            nlinarith
          linarith
        have hσ : σ i = true := by simp [σ, hpert_pos]
        simp [hσ, hp_pos.le]

/-- The frontier of every closed chamber `chamberCone n σ` (for unit normals `n`) is contained in
`hyperplaneArrangement n`. -/
theorem frontier_chamberCone_subset_hyperplaneArrangement {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {n : Fin k → E} (hn : ∀ i : Fin k, ‖n i‖ = 1)
    (σ : Fin k → Bool) :
    frontier (chamberCone n σ) ⊆ hyperplaneArrangement n := by
  intro q hq
  rw [chamberCone_def, frontier_polyhedralCone_eq (norm_chamberNormals hn σ)] at hq
  obtain ⟨_, i, hi⟩ := hq
  rw [inner_chamberNormals] at hi
  rw [mem_hyperplaneArrangement_iff]
  refine ⟨i, ?_⟩
  cases hσ : σ i
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_eq_zero] at hi
    exact hi
  · simp only [hσ, ↓reduceIte, one_mul] at hi
    exact hi

/-- For every point `q ∈ chamberCone n σ` (with `0 < k` and unit normals `n`), the distance from
`q` to `hyperplaneArrangement n` equals the distance from `q` to `frontier (chamberCone n σ)`. -/
theorem infDist_hyperplaneArrangement_eq_frontier_chamberCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) {n : Fin k → E} (hn : ∀ i : Fin k, ‖n i‖ = 1)
    {σ : Fin k → Bool} {q : E} (hq : q ∈ chamberCone n σ) :
    Metric.infDist q (hyperplaneArrangement n) = Metric.infDist q (frontier (chamberCone n σ)) := by
  rw [infDist_hyperplaneArrangement_eq hk hn q, chamberCone_def,
    infDist_frontier_polyhedralCone_eq hk (norm_chamberNormals hn σ) hq]
  congr 1
  ext i
  rw [← abs_inner_chamberNormals n σ i q, abs_of_nonneg (hq i)]

/-- For `0 < k` and unit normals `n`, the boundary `frontier (distNeighborhood
(hyperplaneArrangement n) 1)` equals the unit distance level set
`{q | Metric.infDist q (hyperplaneArrangement n) = 1}`. -/
theorem frontier_distNeighborhood_hyperplaneArrangement_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) {n : Fin k → E} (hn : ∀ i : Fin k, ‖n i‖ = 1) :
    frontier (distNeighborhood (hyperplaneArrangement n) 1) =
      {q : E | Metric.infDist q (hyperplaneArrangement n) = 1} := by
  refine le_antisymm (frontier_distNeighborhood_subset _ 1) fun q hq ↦ ?_
  have hq_lvl : Metric.infDist q (hyperplaneArrangement n) = 1 := hq
  refine ⟨?_, fun hint ↦ ?_⟩
  · rw [(isClosed_distNeighborhood _ 1).closure_eq]
    exact mem_distNeighborhood_iff.mpr hq_lvl.le
  · obtain ⟨r, hr_pos, hr_ball⟩ := (Metric.mem_nhds_iff).mp (isOpen_interior.mem_nhds hint)
    have hne_idx : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
    have hinf_eq : Finset.univ.inf' hne_idx (fun i ↦ |inner ℝ (n i) q|) = 1 := by
      rw [← infDist_hyperplaneArrangement_eq hk hn q]
      exact hq_lvl
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne_idx (fun i ↦ |inner ℝ (n i) q|)
    have hi₀_abs : |inner ℝ (n i₀) q| = 1 := hi₀.symm.trans hinf_eq
    have hq_norm_ge : 1 ≤ ‖q‖ := by
      calc
        (1 : ℝ) = |inner ℝ (n i₀) q| := hi₀_abs.symm
        _ ≤ ‖n i₀‖ * ‖q‖ := abs_real_inner_le_norm (n i₀) q
        _ = ‖q‖ := by rw [hn i₀, one_mul]
    have hq_norm_pos : 0 < ‖q‖ := by linarith
    let δ : ℝ := r / (2 * ‖q‖)
    have hδ_pos : 0 < δ := div_pos hr_pos (by linarith)
    let q' : E := (1 + δ) • q
    have hq'_ball : q' ∈ Metric.ball q r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q' - q = δ • q := by
        dsimp [q']
        rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hmul : δ * ‖q‖ = r / 2 := by
        dsimp [δ]
        field_simp [hq_norm_pos.ne']
      linarith
    have hq'_le : Metric.infDist q' (hyperplaneArrangement n) ≤ 1 :=
      mem_distNeighborhood_iff.mp (interior_subset (hr_ball hq'_ball))
    rw [infDist_hyperplaneArrangement_eq hk hn q', Finset.inf'_le_iff] at hq'_le
    obtain ⟨i, _, hi⟩ := hq'_le
    have h1_le : (1 : ℝ) ≤ |inner ℝ (n i) q| := by
      rw [← hinf_eq]
      exact Finset.inf'_le (fun j ↦ |inner ℝ (n j) q|) (Finset.mem_univ i)
    have hscale : |inner ℝ (n i) q'| = (1 + δ) * |inner ℝ (n i) q| := by
      dsimp [q']
      rw [inner_smul_right, abs_mul, abs_of_pos (by linarith)]
    nlinarith

/-- Proposition 5.1 (`\label{thm: hyperplanes}`, lines 591–657 of `DiameterL.tex`): for a finite
hyperplane arrangement `hyperplaneArrangement n` (`0 < k`, `∀ i, ‖n i‖ = 1`) in a finite-dimensional
real inner-product space, the minimum `c_* > 0` of
`(Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))⁻¹` over all active chambers
`σ` is a positive global unit-ray escape rate for `hyperplaneArrangement n`, and
`Metric.infDist 0 (frontier (distNeighborhood (hyperplaneArrangement n) 1))` equals the minimum of
`Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1)` over active chambers `σ`. -/
theorem exists_hyperplaneArrangement_escape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k) {n : Fin k → E}
    (hn : ∀ i : Fin k, ‖n i‖ = 1) :
    let active : Finset (Fin k → Bool) :=
      @Finset.filter _ (fun σ ↦ (interior (chamberCone n σ)).Nonempty)
        (Classical.decPred _) Finset.univ
    ∃ hne : active.Nonempty,
      let c_star : ℝ := active.inf' hne
        (fun σ ↦ (Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))⁻¹)
      0 < c_star ∧
      HasGlobalEscapeRateAtLeast (hyperplaneArrangement n) c_star ∧
      Metric.infDist 0 (frontier (distNeighborhood (hyperplaneArrangement n) 1)) =
        active.inf' hne
          (fun σ ↦ Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1)) ∧
      c_star ≤ (Metric.infDist 0 (frontier (distNeighborhood (hyperplaneArrangement n) 1)))⁻¹ := by
  classical
  let active : Finset (Fin k → Bool) :=
    @Finset.filter _ (fun σ ↦ (interior (chamberCone n σ)).Nonempty)
      (Classical.decPred _) Finset.univ
  have hne : active.Nonempty := by
    obtain ⟨σ₀, hσ₀_int, _⟩ := exists_active_chamberCone_mem hn (0 : E)
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀_int⟩⟩
  refine ⟨hne, ?_⟩
  dsimp only
  set c_star : ℝ := active.inf' hne
    (fun σ ↦ (Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))⁻¹)
  have hchamber_rate : ∀ σ ∈ active,
      0 < (Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))⁻¹ := by
    intro σ hσ
    have hσ_int : (interior (chamberCone n σ)).Nonempty := (Finset.mem_filter.mp hσ).2
    exact (exists_polyhedralCone_escape hk (norm_chamberNormals hn σ) hσ_int).1
  have hc_pos : 0 < c_star := (Finset.lt_inf'_iff hne).mpr hchamber_rate
  have hglob : HasGlobalEscapeRateAtLeast (hyperplaneArrangement n) c_star := by
    refine ⟨hc_pos, fun t _ p _ ↦ ?_⟩
    obtain ⟨σ, hσ_int, hp_cone⟩ := exists_active_chamberCone_mem hn p
    have hσ_act : σ ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ_int⟩
    obtain ⟨_, v_star, hv_norm, _, hv_trans, _⟩ :=
      exists_polyhedralCone_escape hk (norm_chamberNormals hn σ) hσ_int
    refine ⟨v_star, hv_norm, fun s hs ↦ ?_⟩
    obtain ⟨hps_poly, hcone_bound⟩ := hv_trans p hp_cone s hs
    have hps_cone : p + s • v_star ∈ chamberCone n σ := hps_poly
    have hc_le : c_star ≤
        (Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))⁻¹ :=
      Finset.inf'_le _ hσ_act
    have hmul : c_star * s ≤
        (Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))⁻¹ * s :=
      mul_le_mul_of_nonneg_right hc_le hs
    rw [infDist_hyperplaneArrangement_eq_frontier_chamberCone hk hn hp_cone,
      infDist_hyperplaneArrangement_eq_frontier_chamberCone hk hn hps_cone]
    change Metric.infDist p (frontier (polyhedralCone (chamberNormals n σ))) + c_star * s ≤
      Metric.infDist (p + s • v_star) (frontier (polyhedralCone (chamberNormals n σ)))
    linarith
  have hfr_union : frontier (distNeighborhood (hyperplaneArrangement n) 1) =
      ⋃ σ ∈ active, frontier (polyhedralConeEquidistant (chamberNormals n σ) 1) := by
    ext q
    rw [frontier_distNeighborhood_hyperplaneArrangement_eq hk hn, Set.mem_iUnion₂]
    constructor
    · intro hq_lvl
      obtain ⟨σ, hσ_int, hq_cone⟩ := exists_active_chamberCone_mem hn q
      have hσ_act : σ ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ_int⟩
      refine ⟨σ, hσ_act, ?_⟩
      rw [frontier_polyhedralConeEquidistant_eq_level hk (norm_chamberNormals hn σ) zero_le_one]
      refine ⟨hq_cone, ?_⟩
      change Metric.infDist q (frontier (chamberCone n σ)) = 1
      rw [← infDist_hyperplaneArrangement_eq_frontier_chamberCone hk hn hq_cone]
      exact hq_lvl
    · rintro ⟨σ, _, hq_fr⟩
      rw [frontier_polyhedralConeEquidistant_eq_level hk (norm_chamberNormals hn σ) zero_le_one]
        at hq_fr
      change Metric.infDist q (hyperplaneArrangement n) = 1
      have hq_cone : q ∈ chamberCone n σ := hq_fr.1
      rw [infDist_hyperplaneArrangement_eq_frontier_chamberCone hk hn hq_cone]
      exact hq_fr.2
  have hchamber_fr_eq : ∀ σ ∈ active,
      (frontier (polyhedralConeEquidistant (chamberNormals n σ) 1)).Nonempty ∧
      Metric.infDist 0 (frontier (polyhedralConeEquidistant (chamberNormals n σ) 1)) =
        Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1) := by
    intro σ hσ
    have hσ_int : (interior (chamberCone n σ)).Nonempty := (Finset.mem_filter.mp hσ).2
    obtain ⟨q_star, hq_mem, hq_norm, hd_pos⟩ :=
      exists_closest_polyhedralConeEquidistant_one hk (norm_chamberNormals hn σ) hσ_int
    have hq_fr : q_star ∈ frontier (polyhedralConeEquidistant (chamberNormals n σ) 1) := by
      refine ⟨?_, fun hint ↦ ?_⟩
      · rw [(isClosed_polyhedralConeEquidistant _ 1).closure_eq]
        exact hq_mem
      · obtain ⟨r, hr_pos, hr_ball⟩ := (Metric.mem_nhds_iff).mp (isOpen_interior.mem_nhds hint)
        have hq_norm_pos : 0 < ‖q_star‖ := hq_norm.symm ▸ hd_pos
        let δ : ℝ := min (1 / 2) (r / (2 * ‖q_star‖))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by linarith))
        have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let q' : E := (1 - δ) • q_star
        have hq'_ball : q' ∈ Metric.ball q_star r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : q' - q_star = (-δ) • q_star := by
            dsimp [q']
            rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
          have hle : δ ≤ r / (2 * ‖q_star‖) := min_le_right _ _
          have hmul : δ * (2 * ‖q_star‖) ≤ r := (le_div_iff₀ (by linarith)).mp hle
          linarith
        have hq'_mem : q' ∈ polyhedralConeEquidistant (chamberNormals n σ) 1 :=
          interior_subset (hr_ball hq'_ball)
        have hdist_le : Metric.infDist (0 : E) (polyhedralConeEquidistant (chamberNormals n σ) 1) ≤
            ‖q'‖ := by
          simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E)) hq'_mem
        have hq'_norm : ‖q'‖ = (1 - δ) * ‖q_star‖ := by
          dsimp [q']
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith
    refine ⟨⟨q_star, hq_fr⟩, le_antisymm ?_ ?_⟩
    · calc
        Metric.infDist (0 : E) (frontier (polyhedralConeEquidistant (chamberNormals n σ) 1)) ≤
            dist (0 : E) q_star := Metric.infDist_le_dist_of_mem (x := (0 : E)) hq_fr
        _ = ‖q_star‖ := dist_zero_left _
        _ = Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1) := hq_norm
    · have hsub_cl : frontier (polyhedralConeEquidistant (chamberNormals n σ) 1) ⊆
          polyhedralConeEquidistant (chamberNormals n σ) 1 := by
        intro x hx
        rw [← (isClosed_polyhedralConeEquidistant (chamberNormals n σ) 1).closure_eq]
        exact hx.1
      exact Metric.infDist_le_infDist_of_subset hsub_cl ⟨q_star, hq_fr⟩
  have hfr_dist : Metric.infDist 0 (frontier (distNeighborhood (hyperplaneArrangement n) 1)) =
      active.inf' hne
        (fun σ ↦ Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1)) := by
    rw [hfr_union, infDist_biUnion_finset active hne _ (fun σ hσ ↦ (hchamber_fr_eq σ hσ).1)]
    exact Finset.inf'_congr hne rfl fun σ hσ ↦ (hchamber_fr_eq σ hσ).2
  have hc_upper :
      c_star ≤ (Metric.infDist 0 (frontier (distNeighborhood (hyperplaneArrangement n) 1)))⁻¹ := by
    obtain ⟨σ₀, hσ₀_act, _⟩ := Finset.exists_mem_eq_inf' hne
      (fun σ ↦ Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))
    have hinf_pos : 0 < active.inf' hne
        (fun σ ↦ Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1)) :=
      (Finset.lt_inf'_iff hne).mpr fun σ hσ ↦ inv_pos.mp (hchamber_rate σ hσ)
    have hmin_le :
        (active.inf' hne
          (fun σ ↦ Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ) 1))) ≤
        Metric.infDist 0 (polyhedralConeEquidistant (chamberNormals n σ₀) 1) :=
      Finset.inf'_le _ hσ₀_act
    rw [hfr_dist]
    exact (Finset.inf'_le _ hσ₀_act).trans (inv_anti₀ hinf_pos hmin_le)
  exact ⟨hc_pos, hglob, hfr_dist, hc_upper⟩

/-- General upper bound: if `Δ` is a closed set containing `0` with global escape rate at least
`c > 0`, then `c ≤ (Metric.infDist 0 (frontier (distNeighborhood Δ 1)))⁻¹`. -/
theorem HasGlobalEscapeRateAtLeast.le_inv_infDist_frontier_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Δ : Set E} (_hΔ_closed : IsClosed Δ)
    (h0 : (0 : E) ∈ Δ) {c : ℝ} (hglob : HasGlobalEscapeRateAtLeast Δ c) :
    0 < Metric.infDist 0 (frontier (distNeighborhood Δ 1)) ∧
      c ≤ (Metric.infDist 0 (frontier (distNeighborhood Δ 1)))⁻¹ := by
  have h0_nbhd : (0 : E) ∈ distNeighborhood Δ 1 :=
    subset_distNeighborhood_of_nonneg Δ zero_le_one h0
  obtain ⟨v, hv_norm, hv_esc⟩ := hglob.2 1 zero_lt_one 0 h0_nbhd
  let f : ℝ → ℝ := fun s ↦ Metric.infDist (s • v) Δ
  have hf_cont : Continuous f :=
    (Metric.continuous_infDist_pt Δ).comp (continuous_id.smul continuous_const)
  have hf0 : f 0 = 0 := by simp [f, Metric.infDist_zero_of_mem h0]
  have hf_inv : 1 ≤ f c⁻¹ := by
    have h1 := hv_esc c⁻¹ (inv_nonneg.mpr hglob.1.le)
    rw [zero_add, Metric.infDist_zero_of_mem h0, zero_add,
      mul_inv_cancel₀ hglob.1.ne'] at h1
    exact h1
  let L : Set ℝ := {s ∈ Set.Icc (0 : ℝ) c⁻¹ | f s = 1}
  have hL_ne : L.Nonempty := by
    obtain ⟨s, hs_icc, hfs⟩ := intermediate_value_Icc (inv_nonneg.mpr hglob.1.le)
      hf_cont.continuousOn ⟨by linarith, hf_inv⟩
    exact ⟨s, hs_icc, hfs⟩
  have hL_bdd : BddAbove L := ⟨c⁻¹, fun _ hs ↦ hs.1.2⟩
  have hL_closed : IsClosed L := isClosed_Icc.inter (isClosed_singleton.preimage hf_cont)
  set s_star : ℝ := sSup L
  have hs_mem : s_star ∈ L := hL_closed.csSup_mem hL_ne hL_bdd
  have hs_nonneg : 0 ≤ s_star := hs_mem.1.1
  have hs_le_inv : s_star ≤ c⁻¹ := hs_mem.1.2
  have hfs_eq : f s_star = 1 := hs_mem.2
  have hs_fr : s_star • v ∈ frontier (distNeighborhood Δ 1) := by
    refine ⟨?_, fun hint ↦ ?_⟩
    · rw [(isClosed_distNeighborhood Δ 1).closure_eq]
      exact mem_distNeighborhood_iff.mpr hfs_eq.le
    · obtain ⟨r, hr_pos, hr_ball⟩ := (Metric.mem_nhds_iff).mp (isOpen_interior.mem_nhds hint)
      rcases eq_or_lt_of_le hs_le_inv with hs_eq | hs_lt
      · let s' : ℝ := c⁻¹ + r / 2
        have hs'_ball : s' • v ∈ Metric.ball (s_star • v) r := by
          rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv_norm,
            mul_one, hs_eq]
          have hsub : s' - c⁻¹ = r / 2 := by dsimp [s']; ring
          rw [hsub, abs_of_pos (half_pos hr_pos)]
          exact half_lt_self hr_pos
        have hs'_le : f s' ≤ 1 := mem_distNeighborhood_iff.mp (interior_subset (hr_ball hs'_ball))
        have hinv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr hglob.1.le
        have hs'_ge : c * s' ≤ f s' := by
          have h1 := hv_esc s' (by dsimp [s']; linarith [half_pos hr_pos])
          rw [zero_add, Metric.infDist_zero_of_mem h0, zero_add] at h1
          exact h1
        have hgt : 1 < c * s' := by
          dsimp [s']
          rw [mul_add, mul_inv_cancel₀ hglob.1.ne']
          linarith [mul_pos hglob.1 (half_pos hr_pos)]
        linarith
      · let s' : ℝ := min c⁻¹ (s_star + r / 2)
        have hs_lt_s' : s_star < s' := lt_min hs_lt (lt_add_of_pos_right s_star (half_pos hr_pos))
        have hs'_ball : s' • v ∈ Metric.ball (s_star • v) r := by
          rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv_norm,
            mul_one, abs_of_pos (sub_pos.mpr hs_lt_s')]
          have hle : s' - s_star ≤ r / 2 := by
            have : s' ≤ s_star + r / 2 := min_le_right _ _
            linarith
          linarith [half_lt_self hr_pos]
        have hs'_le : f s' ≤ 1 := mem_distNeighborhood_iff.mp (interior_subset (hr_ball hs'_ball))
        have hs'_le_inv : s' ≤ c⁻¹ := min_le_left _ _
        have hmem_icc : (1 : ℝ) ∈ Set.Icc (f s') (f c⁻¹) := ⟨hs'_le, hf_inv⟩
        obtain ⟨s'', hs''_icc, hfs''⟩ :=
          intermediate_value_Icc hs'_le_inv hf_cont.continuousOn hmem_icc
        have hs''_mem : s'' ∈ L := ⟨⟨hs_nonneg.trans (hs_lt_s'.le.trans hs''_icc.1), hs''_icc.2⟩,
          hfs''⟩
        exact not_lt_of_ge (le_csSup hL_bdd hs''_mem) (lt_of_lt_of_le hs_lt_s' hs''_icc.1)
  have hd_le : Metric.infDist 0 (frontier (distNeighborhood Δ 1)) ≤ c⁻¹ := by
    calc
      Metric.infDist 0 (frontier (distNeighborhood Δ 1)) ≤ dist 0 (s_star • v) :=
        Metric.infDist_le_dist_of_mem hs_fr
      _ = ‖s_star • v‖ := dist_zero_left _
      _ = s_star := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nonneg, hv_norm, mul_one]
      _ ≤ c⁻¹ := hs_le_inv
  have hd_pos : 0 < Metric.infDist 0 (frontier (distNeighborhood Δ 1)) := by
    by_contra hnot_pos
    have hd_zero : Metric.infDist 0 (frontier (distNeighborhood Δ 1)) = 0 :=
      le_antisymm (not_lt.mp hnot_pos) Metric.infDist_nonneg
    have hcl : (0 : E) ∈ closure (frontier (distNeighborhood Δ 1)) :=
      (Metric.mem_closure_iff_infDist_zero ⟨s_star • v, hs_fr⟩).mpr hd_zero
    rw [isClosed_frontier.closure_eq] at hcl
    have h0_lvl := frontier_distNeighborhood_subset Δ 1 hcl
    rw [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem h0] at h0_lvl
    norm_num at h0_lvl
  exact ⟨hd_pos, (inv_inv c).symm.trans_le (inv_anti₀ hd_pos hd_le)⟩

end HyperplaneArrangements

/-! ### Section 5.3 & Theorem 3.1: Subspace Arrangements -/

section SubspaceArrangements

/-- The finite union `⋃ i : Fin k, (L i : Set E)` of a family of linear subspaces
`L : Fin k → Submodule ℝ E`. -/
@[expose]
def subspaceArrangement {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (L : Fin k → Submodule ℝ E) : Set E :=
  ⋃ i : Fin k, (L i : Set E)

/-- Definitional equation for `subspaceArrangement`. -/
theorem subspaceArrangement_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (L : Fin k → Submodule ℝ E) :
    subspaceArrangement L = ⋃ i : Fin k, (L i : Set E) :=
  rfl

/-- Membership characterization for `subspaceArrangement`. -/
@[simp]
theorem mem_subspaceArrangement_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {L : Fin k → Submodule ℝ E} {q : E} :
    q ∈ subspaceArrangement L ↔ ∃ i : Fin k, q ∈ L i := by
  simp [subspaceArrangement]

/-- When `0 < k`, the origin `0` belongs to `subspaceArrangement L`. -/
theorem zero_mem_subspaceArrangement {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 0 < k) (L : Fin k → Submodule ℝ E) :
    (0 : E) ∈ subspaceArrangement L := by
  rw [mem_subspaceArrangement_iff]
  exact ⟨⟨0, hk⟩, (L ⟨0, hk⟩).zero_mem⟩

/-- When `0 < k`, `subspaceArrangement L` is nonempty. -/
theorem subspaceArrangement_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (hk : 0 < k) (L : Fin k → Submodule ℝ E) :
    (subspaceArrangement L).Nonempty :=
  ⟨0, zero_mem_subspaceArrangement hk L⟩

/-- A finite union of proper linear subspaces `L i ≠ ⊤` cannot cover a real vector space `E`. -/
theorem exists_notMem_subspaceArrangement {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {L : Fin k → Submodule ℝ E} (hL : ∀ i : Fin k, L i ≠ ⊤) :
    ∃ w₀ : E, w₀ ∉ subspaceArrangement L := by
  obtain ⟨w₀, hw₀⟩ := exists_forall_notMem_finset_submodule hL Finset.univ
  refine ⟨w₀, ?_⟩
  rw [mem_subspaceArrangement_iff, not_exists]
  exact fun i hi ↦ hw₀ i (Finset.mem_univ i) hi

/-- Section 5.3 fixed-hyperplane reduction (lines 565–589 of `DiameterL.tex`): choosing unit
normals `n i ∈ (L i)ᗮ`, we have `subspaceArrangement L ⊆ hyperplaneArrangement n`, and the
global escape rate `c_* > 0` of `hyperplaneArrangement n` bounds `Metric.infDist (p + s • v)
(subspaceArrangement L)` from below by `c_* * s` for every `p ∈ distNeighborhood
(subspaceArrangement L) t`. -/
theorem exists_subspaceArrangement_hyperplane_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    {L : Fin k → Submodule ℝ E} (hL : ∀ i : Fin k, L i ≠ ⊤) :
    ∃ (n : Fin k → E) (c_star : ℝ),
      (∀ i : Fin k, ‖n i‖ = 1) ∧
      (∀ i : Fin k, n i ∈ (L i)ᗮ) ∧
      subspaceArrangement L ⊆ hyperplaneArrangement n ∧
      0 < c_star ∧
      HasGlobalEscapeRateAtLeast (hyperplaneArrangement n) c_star ∧
      ∀ t : ℝ, 0 < t → ∀ p ∈ distNeighborhood (subspaceArrangement L) t,
        ∃ v : E, ‖v‖ = 1 ∧ ∀ s : ℝ, 0 ≤ s →
          c_star * s ≤ Metric.infDist (p + s • v) (subspaceArrangement L) := by
  have hex_unit : ∀ i : Fin k, ∃ u : E, ‖u‖ = 1 ∧ u ∈ (L i)ᗮ := by
    intro i
    have hx_ex : ∃ x : E, x ∉ L i := by
      by_contra hall
      push Not at hall
      apply hL i
      ext x
      simp [hall x]
    obtain ⟨x, hx⟩ := hx_ex
    let r : E := x - (L i).starProjection x
    have hr_orth : r ∈ (L i)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hr_ne : r ≠ 0 := by
      intro hr0
      have heq : x = (L i).starProjection x := sub_eq_zero.mp hr0
      exact hx (heq ▸ (L i).starProjection_apply_mem x)
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
    refine ⟨‖r‖⁻¹ • r, ?_, (L i)ᗮ.smul_mem _ hr_orth⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  choose n hn_norm hn_orth using hex_unit
  have hsub : subspaceArrangement L ⊆ hyperplaneArrangement n := by
    intro q hq
    rw [mem_subspaceArrangement_iff] at hq
    obtain ⟨i, hqi⟩ := hq
    rw [mem_hyperplaneArrangement_iff]
    exact ⟨i, (Submodule.mem_orthogonal' (L i) (n i)).mp (hn_orth i) q hqi⟩
  obtain ⟨_, hc_pos, hglob, _, _⟩ := exists_hyperplaneArrangement_escape hk hn_norm
  refine ⟨n, _, hn_norm, hn_orth, hsub, hc_pos, hglob, fun t ht p hp ↦ ?_⟩
  have hp_hyp : p ∈ distNeighborhood (hyperplaneArrangement n) t :=
    distNeighborhood_mono hsub (subspaceArrangement_nonempty hk L) t hp
  obtain ⟨v, hv_norm, hv_esc⟩ := hglob.2 t ht p hp_hyp
  refine ⟨v, hv_norm, fun s hs ↦ ?_⟩
  have h1 : Metric.infDist p (hyperplaneArrangement n) + _ * s ≤
      Metric.infDist (p + s • v) (hyperplaneArrangement n) := hv_esc s hs
  have h2 : 0 ≤ Metric.infDist p (hyperplaneArrangement n) := Metric.infDist_nonneg
  have h3 : Metric.infDist (p + s • v) (hyperplaneArrangement n) ≤
      Metric.infDist (p + s • v) (subspaceArrangement L) :=
    Metric.infDist_le_infDist_of_subset hsub (subspaceArrangement_nonempty hk L)
  linarith

private lemma exists_subseq_const_mem {E : Type*} {k : ℕ} (L : Fin k → Set E) (p : ℕ → E) :
    ∃ (φ : ℕ → ℕ) (I₀ : Finset (Fin k)),
      StrictMono φ ∧
      (∀ i ∈ I₀, ∀ m : ℕ, p (φ m) ∈ L i) ∧
      (∀ j ∉ I₀, ∀ m : ℕ, p (φ m) ∉ L j) := by
  have haux : ∀ (s : Finset (Fin k)),
      ∃ (φ : ℕ → ℕ) (I : Finset (Fin k)),
        StrictMono φ ∧ I ⊆ s ∧
        (∀ i ∈ I, ∀ m : ℕ, p (φ m) ∈ L i) ∧
        (∀ j ∈ s \ I, ∀ m : ℕ, p (φ m) ∉ L j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, ∅, strictMono_id, Finset.empty_subset _, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨φ, I, hφ_mono, hI_sub, hI_in, hI_out⟩ := ih
      by_cases hfreq : ∃ᶠ m in Filter.atTop, p (φ m) ∈ L a
      · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
        refine ⟨φ ∘ ψ, insert a I, hφ_mono.comp hψ_mono,
          Finset.insert_subset_insert a hI_sub, ?_, ?_⟩
        · intro i hi m
          rcases Finset.mem_insert.mp hi with rfl | hiI
          · exact hψ_mem m
          · exact hI_in i hiI (ψ m)
        · intro j hj m
          have hjs : j ∈ s \ I := by
            rw [Finset.mem_sdiff] at hj ⊢
            rcases Finset.mem_insert.mp hj.1 with rfl | hjs'
            · exact absurd (Finset.mem_insert_self j I) hj.2
            · exact ⟨hjs', fun hjI ↦ hj.2 (Finset.mem_insert_of_mem hjI)⟩
          exact hI_out j hjs (ψ m)
      · rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
        obtain ⟨M, hM⟩ := hfreq
        let ψ : ℕ → ℕ := fun m ↦ m + M
        have hψ_mono : StrictMono ψ := fun x y hxy ↦ Nat.add_lt_add_right hxy M
        refine ⟨φ ∘ ψ, I, hφ_mono.comp hψ_mono,
          hI_sub.trans (Finset.subset_insert a s), ?_, ?_⟩
        · intro i hi m
          exact hI_in i hi (ψ m)
        · intro j hj m
          rw [Finset.mem_sdiff] at hj
          rcases Finset.mem_insert.mp hj.1 with rfl | hjs
          · exact hM (ψ m) (Nat.le_add_left M m)
          · exact hI_out j (Finset.mem_sdiff.mpr ⟨hjs, hj.2⟩) (ψ m)
  obtain ⟨φ, I₀, hφ_mono, _, hI_in, hI_out⟩ := haux Finset.univ
  refine ⟨φ, I₀, hφ_mono, hI_in, fun j hj m ↦ ?_⟩
  exact hI_out j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩) m

private noncomputable def adaptedNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (L : Fin k → Submodule ℝ E) (w₀ p : E) (i : Fin k) : E :=
  @ite _ (p ∈ L i) (Classical.propDecidable _)
    (‖w₀ - (L i).starProjection w₀‖⁻¹ • (w₀ - (L i).starProjection w₀))
    (‖p - (L i).starProjection p‖⁻¹ • (p - (L i).starProjection p))

private lemma adaptedNormal_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (L : Fin k → Submodule ℝ E) (w₀ : E) {p : E} {i : Fin k}
    (hp : p ∈ L i) :
    adaptedNormal L w₀ p i =
      ‖w₀ - (L i).starProjection w₀‖⁻¹ • (w₀ - (L i).starProjection w₀) := by
  dsimp [adaptedNormal]
  split_ifs
  rfl

private lemma adaptedNormal_of_notMem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (L : Fin k → Submodule ℝ E) (w₀ : E) {p : E} {i : Fin k}
    (hp : p ∉ L i) :
    adaptedNormal L w₀ p i =
      ‖p - (L i).starProjection p‖⁻¹ • (p - (L i).starProjection p) := by
  dsimp [adaptedNormal]
  split_ifs
  rfl

private lemma exists_strict_pos_inner_of_tendsto_adapted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    {L : Fin k → Submodule ℝ E} {w₀ : E} (hw₀ : ∀ i : Fin k, w₀ ∉ L i)
    {p_seq : ℕ → E} {n_star : Fin k → E}
    (htend : Filter.Tendsto (fun m ↦ adaptedNormal L w₀ (p_seq m)) Filter.atTop (nhds n_star)) :
    ∃ q : E, ∀ i : Fin k, 0 < inner ℝ (n_star i) q := by
  have hn₀_pos : ∀ i : Fin k, 0 < inner ℝ (adaptedNormal L w₀ w₀ i) w₀ := by
    intro i
    let r₀ : E := w₀ - (L i).starProjection w₀
    have hr₀_ne : r₀ ≠ 0 := fun h0 ↦
      hw₀ i ((sub_eq_zero.mp h0) ▸ (L i).starProjection_apply_mem w₀)
    have hr₀_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀_ne
    have horth : inner ℝ r₀ ((L i).starProjection w₀) = 0 :=
      Submodule.starProjection_inner_eq_zero w₀ _ ((L i).starProjection_apply_mem w₀)
    have hinner : inner ℝ r₀ w₀ = ‖r₀‖ ^ 2 := by
      have hw : w₀ = r₀ + (L i).starProjection w₀ := (sub_add_cancel w₀ _).symm
      rw [hw, inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
    rw [adaptedNormal_of_notMem L w₀ (hw₀ i), inner_smul_left, RCLike.conj_to_real]
    change ‖r₀‖⁻¹ * inner ℝ r₀ w₀ > 0
    rw [hinner]
    positivity
  obtain ⟨ψ, I₀, hψ_mono, hI₀_in, hI₀_out⟩ :=
    exists_subseq_const_mem (fun i ↦ (L i : Set E)) p_seq
  let q_seq : ℕ → E := p_seq ∘ ψ
  have htend_q : Filter.Tendsto (fun m ↦ adaptedNormal L w₀ (q_seq m)) Filter.atTop
      (nhds n_star) :=
    htend.comp hψ_mono.tendsto_atTop
  have hI₀_eq : ∀ i ∈ I₀, n_star i = adaptedNormal L w₀ w₀ i := by
    intro i hi
    have hconst : (fun m ↦ adaptedNormal L w₀ (q_seq m) i) = fun _ ↦ adaptedNormal L w₀ w₀ i := by
      ext m
      dsimp [q_seq]
      rw [adaptedNormal_of_mem L w₀ (hI₀_in i hi m), adaptedNormal_of_notMem L w₀ (hw₀ i)]
    have htend_i : Filter.Tendsto (fun m ↦ adaptedNormal L w₀ (q_seq m) i) Filter.atTop
        (nhds (n_star i)) :=
      (continuous_apply i).continuousAt.tendsto.comp htend_q
    rw [hconst] at htend_i
    exact tendsto_nhds_unique htend_i tendsto_const_nhds
  let M_I₀ : Submodule ℝ E := ⨅ i ∈ I₀, L i
  have hq_mem_MI₀ : ∀ m : ℕ, q_seq m ∈ M_I₀ := by
    intro m
    dsimp [M_I₀]
    rw [Submodule.mem_iInf]
    intro i
    rw [Submodule.mem_iInf]
    exact fun hi ↦ hI₀_in i hi m
  have hstep : ∀ (s : ℕ) (J : Finset (Fin k)), J.card = s →
      ∃ q : E, ∀ i ∈ J, 0 < inner ℝ (n_star i) q := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro J hJcard
      by_cases hJ_sub : J ⊆ I₀
      · exact ⟨w₀, fun i hi ↦ by rw [hI₀_eq i (hJ_sub hi)]; exact hn₀_pos i⟩
      · have hJ_diff : (J \ I₀).Nonempty := Finset.sdiff_nonempty.mpr hJ_sub
        let M_base : Submodule ℝ E := ⨅ j ∈ J \ I₀, L j
        let M : Submodule ℝ E := M_base ⊓ M_I₀
        obtain ⟨j₀, hj₀_diff⟩ := hJ_diff
        have hj₀_notI₀ : j₀ ∉ I₀ := (Finset.mem_sdiff.mp hj₀_diff).2
        let y_seq : ℕ → E := fun m ↦ q_seq m - M.starProjection (q_seq m)
        have hy_orth : ∀ m : ℕ, y_seq m ∈ Mᗮ := fun m ↦
          Submodule.sub_starProjection_mem_orthogonal (q_seq m)
        have hy_mem_MI₀ : ∀ m : ℕ, y_seq m ∈ M_I₀ := fun m ↦
          M_I₀.sub_mem (hq_mem_MI₀ m) (M.starProjection_apply_mem (q_seq m)).2
        have hy_ne : ∀ m : ℕ, y_seq m ≠ 0 := by
          intro m hy0
          have hmemM : q_seq m ∈ M :=
            Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hy0).symm
          have hleM : M_base ≤ L j₀ := biInf_le _ hj₀_diff
          exact hI₀_out j₀ hj₀_notI₀ m (hleM hmemM.1)
        let v_seq : ℕ → E := fun m ↦ ‖y_seq m‖⁻¹ • y_seq m
        have hv_sphere : ∀ m : ℕ, v_seq m ∈ Metric.sphere (0 : E) 1 := by
          intro m
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hy_ne m))),
            inv_mul_cancel₀ (norm_pos_iff.mpr (hy_ne m)).ne']
        obtain ⟨v_star, hv_star_mem, φ, hφ_mono, hφ_tend⟩ :=
          (isCompact_sphere (0 : E) 1).tendsto_subseq hv_sphere
        have hv_star_norm : ‖v_star‖ = 1 := mem_sphere_zero_iff_norm.mp hv_star_mem
        have hv_star_orth : v_star ∈ Mᗮ :=
          M.isClosed_orthogonal.mem_of_tendsto hφ_tend
            (Filter.Eventually.of_forall fun m ↦ Mᗮ.smul_mem _ (hy_orth (φ m)))
        have hv_star_MI₀ : v_star ∈ M_I₀ :=
          M_I₀.isClosed_of_finiteDimensional.mem_of_tendsto hφ_tend
            (Filter.Eventually.of_forall fun m ↦ M_I₀.smul_mem _ (hy_mem_MI₀ (φ m)))
        have hv_star_notMem_M : v_star ∉ M := by
          intro hmemM
          have h0 : inner ℝ v_star v_star = 0 :=
            (Submodule.mem_orthogonal' M v_star).mp hv_star_orth v_star hmemM
          rw [real_inner_self_eq_norm_sq, hv_star_norm] at h0
          norm_num at h0
        have hex_j₁ : ∃ j₁ ∈ J \ I₀, v_star ∉ L j₁ := by
          by_contra hall
          push Not at hall
          apply hv_star_notMem_M
          refine ⟨?_, hv_star_MI₀⟩
          change v_star ∈ M_base
          dsimp [M_base]
          rw [Submodule.mem_iInf]
          intro j
          rw [Submodule.mem_iInf]
          exact fun hj ↦ hall j hj
        obtain ⟨j₁, hj₁_diff, hj₁_notMem⟩ := hex_j₁
        have hv_inner_nonneg : ∀ j ∈ J \ I₀,
            inner ℝ (n_star j) v_star = ‖v_star - (L j).starProjection v_star‖ := by
          intro j hj
          have hj_notI₀ : j ∉ I₀ := (Finset.mem_sdiff.mp hj).2
          have hleM : M ≤ L j := inf_le_left.trans (biInf_le _ hj)
          have heq_proj : ∀ m : ℕ,
              y_seq m - (L j).starProjection (y_seq m) =
                q_seq m - (L j).starProjection (q_seq m) := by
            intro m
            have hprojM : (L j).starProjection (M.starProjection (q_seq m)) =
                M.starProjection (q_seq m) :=
              Submodule.starProjection_eq_self_iff.mpr
                (hleM (M.starProjection_apply_mem (q_seq m)))
            dsimp [y_seq]
            rw [map_sub, hprojM]
            abel
          have hseq_eq : ∀ m : ℕ,
              inner ℝ (adaptedNormal L w₀ (q_seq (φ m)) j) (v_seq (φ m)) =
                ‖v_seq (φ m) - (L j).starProjection (v_seq (φ m))‖ := by
            intro m
            have hp_not : q_seq (φ m) ∉ L j := hI₀_out j hj_notI₀ (φ m)
            let r_m : E := q_seq (φ m) - (L j).starProjection (q_seq (φ m))
            have hr_ne : r_m ≠ 0 := fun h0 ↦
              hp_not ((sub_eq_zero.mp h0) ▸ (L j).starProjection_apply_mem _)
            have hr_pos : 0 < ‖r_m‖ := norm_pos_iff.mpr hr_ne
            have hy_pos : 0 < ‖y_seq (φ m)‖ := norm_pos_iff.mpr (hy_ne (φ m))
            have hv_diff : v_seq (φ m) - (L j).starProjection (v_seq (φ m)) =
                ‖y_seq (φ m)‖⁻¹ • r_m := by
              dsimp [v_seq, r_m]
              rw [map_smul, ← smul_sub, heq_proj (φ m)]
            have horth_m : inner ℝ r_m ((L j).starProjection (y_seq (φ m))) = 0 :=
              Submodule.starProjection_inner_eq_zero _ _ ((L j).starProjection_apply_mem _)
            have hinner_ry : inner ℝ r_m (y_seq (φ m)) = ‖r_m‖ ^ 2 := by
              have hy_split : y_seq (φ m) =
                  (y_seq (φ m) - (L j).starProjection (y_seq (φ m))) +
                    (L j).starProjection (y_seq (φ m)) := (sub_add_cancel _ _).symm
              rw [hy_split, heq_proj (φ m)]
              change inner ℝ r_m (r_m + (L j).starProjection (y_seq (φ m))) = ‖r_m‖ ^ 2
              rw [inner_add_right, horth_m, add_zero, real_inner_self_eq_norm_sq]
            rw [adaptedNormal_of_notMem L w₀ hp_not, hv_diff, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real]
            change ‖r_m‖⁻¹ * (‖y_seq (φ m)‖⁻¹ * inner ℝ r_m (y_seq (φ m))) =
              ‖‖y_seq (φ m)‖⁻¹ • r_m‖
            rw [hinner_ry, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos)]
            field_simp [hr_pos.ne', hy_pos.ne']
          have htend_n : Filter.Tendsto (fun m ↦ adaptedNormal L w₀ (q_seq (φ m)) j) Filter.atTop
              (nhds (n_star j)) :=
            ((continuous_apply j).continuousAt.tendsto.comp htend_q).comp hφ_mono.tendsto_atTop
          have htend_lhs : Filter.Tendsto
              (fun m ↦ inner ℝ (adaptedNormal L w₀ (q_seq (φ m)) j) (v_seq (φ m)))
              Filter.atTop (nhds (inner ℝ (n_star j) v_star)) :=
            htend_n.inner hφ_tend
          have htend_rhs : Filter.Tendsto
              (fun m ↦ ‖v_seq (φ m) - (L j).starProjection (v_seq (φ m))‖)
              Filter.atTop (nhds ‖v_star - (L j).starProjection v_star‖) :=
            (hφ_tend.sub ((L j).starProjection.continuous.tendsto v_star |>.comp hφ_tend)).norm
          have hfun_eq : (fun m ↦ inner ℝ (adaptedNormal L w₀ (q_seq (φ m)) j) (v_seq (φ m))) =
              (fun m ↦ ‖v_seq (φ m) - (L j).starProjection (v_seq (φ m))‖) :=
            funext hseq_eq
          rw [hfun_eq] at htend_lhs
          exact tendsto_nhds_unique htend_lhs htend_rhs
        have hv_inner_I₀ : ∀ i ∈ I₀, inner ℝ (n_star i) v_star = 0 := by
          intro i hi
          have hv_mem_Li : v_star ∈ L i := (biInf_le (fun j : Fin k ↦ L j) hi) hv_star_MI₀
          rw [hI₀_eq i hi, adaptedNormal_of_notMem L w₀ (hw₀ i)]
          have horth : (‖w₀ - (L i).starProjection w₀‖⁻¹ • (w₀ - (L i).starProjection w₀)) ∈
              (L i)ᗮ :=
            (L i)ᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal w₀)
          exact (Submodule.mem_orthogonal' (L i) _).mp horth v_star hv_mem_Li
        let J' : Finset (Fin k) := J.filter (fun i ↦ inner ℝ (n_star i) v_star ≤ 0)
        have hJ'_ssub : J' ⊂ J := by
          refine ⟨Finset.filter_subset _ J, fun hsub' ↦ ?_⟩
          have hj₁_in : j₁ ∈ J' := hsub' (Finset.mem_sdiff.mp hj₁_diff).1
          have hle0 : inner ℝ (n_star j₁) v_star ≤ 0 := (Finset.mem_filter.mp hj₁_in).2
          rw [hv_inner_nonneg j₁ hj₁_diff] at hle0
          have hne0 : v_star - (L j₁).starProjection v_star ≠ 0 := fun h0 ↦
            hj₁_notMem ((sub_eq_zero.mp h0) ▸ (L j₁).starProjection_apply_mem v_star)
          exact not_lt_of_ge hle0 (norm_pos_iff.mpr hne0)
        obtain ⟨q', hq'⟩ := ih J'.card (hJcard ▸ Finset.card_lt_card hJ'_ssub) J' rfl
        let B : ℝ := 1 + ∑ i ∈ J \ J', |inner ℝ (n_star i) q'| / |inner ℝ (n_star i) v_star|
        have hB_pos : 0 < B := by
          have hsum : 0 ≤ ∑ i ∈ J \ J', |inner ℝ (n_star i) q'| / |inner ℝ (n_star i) v_star| :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
        let ε : ℝ := B⁻¹
        have hε_pos : 0 < ε := inv_pos.mpr hB_pos
        refine ⟨v_star + ε • q', fun i hi ↦ ?_⟩
        rw [inner_add_right, inner_smul_right]
        by_cases hiJ' : i ∈ J'
        · have hv_zero : inner ℝ (n_star i) v_star = 0 := by
            have hle0 : inner ℝ (n_star i) v_star ≤ 0 := (Finset.mem_filter.mp hiJ').2
            by_cases hiI₀ : i ∈ I₀
            · exact hv_inner_I₀ i hiI₀
            · have hge0 : 0 ≤ inner ℝ (n_star i) v_star := by
                rw [hv_inner_nonneg i (Finset.mem_sdiff.mpr ⟨hi, hiI₀⟩)]
                exact norm_nonneg _
              linarith
          rw [hv_zero, zero_add]
          exact mul_pos hε_pos (hq' i hiJ')
        · have hv_pos : 0 < inner ℝ (n_star i) v_star := by
            by_contra hle
            exact hiJ' (Finset.mem_filter.mpr ⟨hi, not_lt.mp hle⟩)
          have hi_diff : i ∈ J \ J' := Finset.mem_sdiff.mpr ⟨hi, hiJ'⟩
          have hle : |inner ℝ (n_star i) q'| / |inner ℝ (n_star i) v_star| ≤
              ∑ j ∈ J \ J', |inner ℝ (n_star j) q'| / |inner ℝ (n_star j) v_star| :=
            Finset.single_le_sum
              (f := fun j ↦ |inner ℝ (n_star j) q'| / |inner ℝ (n_star j) v_star|)
              (fun _ _ ↦ by positivity) hi_diff
          have hmul : |inner ℝ (n_star i) q'| < B * |inner ℝ (n_star i) v_star| :=
            (div_lt_iff₀ (abs_pos.mpr hv_pos.ne')).mp (by linarith)
          have habs_v : |inner ℝ (n_star i) v_star| = inner ℝ (n_star i) v_star := abs_of_pos hv_pos
          have hε_mul : ε * |inner ℝ (n_star i) q'| < inner ℝ (n_star i) v_star := by
            dsimp [ε]
            rw [inv_mul_eq_div, div_lt_iff₀ hB_pos, mul_comm, ← habs_v]
            exact hmul
          have hneg_le : -(ε * |inner ℝ (n_star i) q'|) ≤ ε * inner ℝ (n_star i) q' := by
            have := neg_abs_le (inner ℝ (n_star i) q')
            nlinarith
          linarith
  obtain ⟨q_univ, hq_univ⟩ := hstep Finset.univ.card Finset.univ rfl
  exact ⟨q_univ, fun i ↦ hq_univ i (Finset.mem_univ i)⟩

/-- Theorem 3.1 (`\label{thm: subspace arrangements}`, lines 463–468 of `DiameterL.tex`): every
finite union `subspaceArrangement L` (`0 < k`, `∀ i, L i ≠ ⊤`) of proper linear subspaces of a
finite-dimensional real inner-product space admits a uniform positive global unit-ray escape rate
`c > 0`, and `c ≤ (Metric.infDist 0 (frontier (distNeighborhood (subspaceArrangement L) 1)))⁻¹`.
-/
theorem exists_subspaceArrangement_escape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    {L : Fin k → Submodule ℝ E} (hL : ∀ i : Fin k, L i ≠ ⊤) :
    ∃ c : ℝ, HasGlobalEscapeRateAtLeast (subspaceArrangement L) c ∧
      c ≤ (Metric.infDist 0 (frontier (distNeighborhood (subspaceArrangement L) 1)))⁻¹ := by
  have hne_idx : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨w₀, hw₀⟩ := exists_notMem_subspaceArrangement hL
  rw [mem_subspaceArrangement_iff, not_exists] at hw₀
  let n_p : E → Fin k → E := adaptedNormal L w₀
  have hn_p_norm : ∀ (p : E) (i : Fin k), ‖n_p p i‖ = 1 := by
    intro p i
    dsimp [n_p, adaptedNormal]
    split_ifs with hp
    · let r₀ : E := w₀ - (L i).starProjection w₀
      have hr₀_ne : r₀ ≠ 0 := fun h0 ↦
        hw₀ i ((sub_eq_zero.mp h0) ▸ (L i).starProjection_apply_mem w₀)
      have hr₀_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀_ne
      change ‖‖r₀‖⁻¹ • r₀‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀_pos),
        inv_mul_cancel₀ hr₀_pos.ne']
    · let r : E := p - (L i).starProjection p
      have hr_ne : r ≠ 0 := fun h0 ↦
        hp ((sub_eq_zero.mp h0) ▸ (L i).starProjection_apply_mem p)
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
      change ‖‖r‖⁻¹ • r‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hn_p_orth : ∀ (p : E) (i : Fin k), n_p p i ∈ (L i)ᗮ := by
    intro p i
    dsimp [n_p, adaptedNormal]
    split_ifs with hp
    · exact (L i)ᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal w₀)
    · exact (L i)ᗮ.smul_mem _ (Submodule.sub_starProjection_mem_orthogonal p)
  have hn_p_inner :
      ∀ (p : E) (i : Fin k), inner ℝ (n_p p i) p = Metric.infDist p (L i : Set E) := by
    intro p i
    by_cases hp : p ∈ L i
    · rw [Metric.infDist_zero_of_mem hp]
      exact (Submodule.mem_orthogonal' (L i) (n_p p i)).mp (hn_p_orth p i) p hp
    · let r : E := p - (L i).starProjection p
      have hr_ne : r ≠ 0 := fun h0 ↦
        hp ((sub_eq_zero.mp h0) ▸ (L i).starProjection_apply_mem p)
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
      have horth : inner ℝ r ((L i).starProjection p) = 0 :=
        Submodule.starProjection_inner_eq_zero p _ ((L i).starProjection_apply_mem p)
      have hinner : inner ℝ r p = ‖r‖ ^ 2 := by
        have hp_split : p = r + (L i).starProjection p := (sub_add_cancel p _).symm
        rw [hp_split, inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
      have hdist_eq : Metric.infDist p (L i : Set E) = ‖r‖ := by
        refine le_antisymm ?_ ?_
        · calc
            Metric.infDist p (L i : Set E) ≤ dist p ((L i).starProjection p) :=
              Metric.infDist_le_dist_of_mem ((L i).starProjection_apply_mem p)
            _ = ‖r‖ := dist_eq_norm _ _
        · refine (Metric.le_infDist ⟨0, (L i).zero_mem⟩).mpr fun y hy ↦ ?_
          rw [dist_eq_norm]
          have hsub : p - y = r + ((L i).starProjection p - y) := by dsimp [r]; abel
          have horth_y : inner ℝ r ((L i).starProjection p - y) = 0 :=
            Submodule.starProjection_inner_eq_zero p _
              ((L i).sub_mem ((L i).starProjection_apply_mem p) hy)
          have horth_y' : inner ℝ ((L i).starProjection p - y) r = 0 := by
            rw [real_inner_comm]
            exact horth_y
          have hsq : ‖p - y‖ ^ 2 = ‖r‖ ^ 2 + ‖(L i).starProjection p - y‖ ^ 2 := by
            rw [hsub, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
              inner_add_right, horth_y, horth_y', real_inner_self_eq_norm_sq,
              real_inner_self_eq_norm_sq]
            ring
          nlinarith [norm_nonneg (p - y), norm_nonneg r, sq_nonneg ‖(L i).starProjection p - y‖]
      have hdef : n_p p i = ‖r‖⁻¹ • r := adaptedNormal_of_notMem L w₀ hp
      rw [hdist_eq, hdef, inner_smul_left, RCLike.conj_to_real]
      change ‖r‖⁻¹ * inner ℝ r p = ‖r‖
      rw [hinner]
      field_simp [hr_pos.ne']
  let K : Set (Fin k → E) := closure (Set.range n_p)
  have hK_sub : K ⊆ Set.pi Set.univ (fun _ : Fin k ↦ Metric.sphere (0 : E) 1) := by
    have hclosed_pi : IsClosed (Set.pi Set.univ (fun _ : Fin k ↦ Metric.sphere (0 : E) 1)) :=
      isClosed_set_pi fun _ _ ↦ Metric.isClosed_sphere
    refine hclosed_pi.closure_subset_iff.mpr ?_
    rintro _ ⟨p, rfl⟩ i _
    exact mem_sphere_zero_iff_norm.mpr (hn_p_norm p i)
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E) 1).of_isClosed_subset
      isClosed_closure hK_sub
  have hK_ne : K.Nonempty := ⟨n_p 0, subset_closure ⟨0, rfl⟩⟩
  let g : (Fin k → E) → E → ℝ := fun n v ↦ Finset.univ.inf' hne_idx (fun i ↦ inner ℝ (n i) v)
  let rateOf : (Fin k → E) → ℝ := fun n ↦ sSup (g n '' Metric.sphere (0 : E) 1)
  have hg_cont : ∀ n : Fin k → E, Continuous (g n) := by
    intro n
    refine continuous_iff_continuousAt.mpr fun v₀ ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L_lip : ℝ := 1 + ∑ i : Fin k, ‖n i‖
    have hL_pos : 0 < L_lip := by
      have hsum : 0 ≤ ∑ i : Fin k, ‖n i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    refine ⟨ε / L_lip, div_pos hε hL_pos, fun v hv ↦ ?_⟩
    rw [Real.dist_eq]
    have hmul_lt : L_lip * dist v v₀ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL_pos).mp hv
    refine lt_of_le_of_lt (abs_inf'_sub_inf'_le Finset.univ hne_idx _ _ fun i _ ↦ ?_) hmul_lt
    have hle_sum : ‖n i‖ ≤ ∑ j : Fin k, ‖n j‖ :=
      Finset.single_le_sum (f := fun j ↦ ‖n j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    calc
      |inner ℝ (n i) v - inner ℝ (n i) v₀| = |inner ℝ (n i) (v - v₀)| := by
        rw [inner_sub_right]
      _ ≤ ‖n i‖ * ‖v - v₀‖ := abs_real_inner_le_norm _ _
      _ = ‖n i‖ * dist v v₀ := by rw [dist_eq_norm]
      _ ≤ L_lip * dist v v₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have hE_nontriv : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hL ⟨0, hk⟩
    ext x
    simp [Subsingleton.elim x 0]
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨‖x‖⁻¹ • x, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']
  have hrate_lip : LipschitzWith 1 rateOf := by
    refine LipschitzWith.of_dist_le_mul fun n₁ n₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hg_diff : ∀ v ∈ Metric.sphere (0 : E) 1, |g n₁ v - g n₂ v| ≤ dist n₁ n₂ := by
      intro v hv
      have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
      refine abs_inf'_sub_inf'_le Finset.univ hne_idx _ _ fun i _ ↦ ?_
      calc
        |inner ℝ (n₁ i) v - inner ℝ (n₂ i) v| = |inner ℝ (n₁ i - n₂ i) v| := by
          rw [inner_sub_left]
        _ ≤ ‖n₁ i - n₂ i‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = dist (n₁ i) (n₂ i) := by rw [hv_norm, mul_one, dist_eq_norm]
        _ ≤ dist n₁ n₂ := dist_le_pi_dist n₁ n₂ i
    have hbdd : ∀ n : Fin k → E, BddAbove (g n '' Metric.sphere (0 : E) 1) := fun n ↦
      ((isCompact_sphere (0 : E) 1).image (hg_cont n)).bddAbove
    have hle1 : rateOf n₁ ≤ rateOf n₂ + dist n₁ n₂ := by
      refine csSup_le (hsphere_ne.image (g n₁)) ?_
      rintro _ ⟨v, hv, rfl⟩
      have h1 : g n₁ v ≤ g n₂ v + dist n₁ n₂ := by linarith [(abs_le.mp (hg_diff v hv)).2]
      have h2 : g n₂ v ≤ rateOf n₂ := le_csSup (hbdd n₂) ⟨v, hv, rfl⟩
      linarith
    have hle2 : rateOf n₂ ≤ rateOf n₁ + dist n₁ n₂ := by
      refine csSup_le (hsphere_ne.image (g n₂)) ?_
      rintro _ ⟨v, hv, rfl⟩
      have h1 : g n₂ v ≤ g n₁ v + dist n₁ n₂ := by linarith [(abs_le.mp (hg_diff v hv)).1]
      have h2 : g n₁ v ≤ rateOf n₁ := le_csSup (hbdd n₁) ⟨v, hv, rfl⟩
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨n_min, hn_min_K, hn_min_isMin⟩ :=
    hK_comp.exists_isMinOn hK_ne hrate_lip.continuous.continuousOn
  have hn_min_pos : 0 < rateOf n_min := by
    obtain ⟨p_seq, hp_range, htend⟩ := mem_closure_iff_seq_limit.mp hn_min_K
    choose p_elem hp_elem using hp_range
    have htend' : Filter.Tendsto (fun m ↦ adaptedNormal L w₀ (p_elem m)) Filter.atTop
        (nhds n_min) := by
      have : (fun m ↦ adaptedNormal L w₀ (p_elem m)) = p_seq := funext hp_elem
      rwa [this]
    obtain ⟨q_int, hq_int⟩ := exists_strict_pos_inner_of_tendsto_adapted hw₀ htend'
    have hq_ne : q_int ≠ 0 := by
      intro h0
      have hpos := hq_int ⟨0, hk⟩
      rw [h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    let v_int : E := ‖q_int‖⁻¹ • q_int
    have hv_int_mem : v_int ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq_ne)),
        inv_mul_cancel₀ (norm_pos_iff.mpr hq_ne).ne']
    have hg_pos : 0 < g n_min v_int := by
      dsimp [g]
      rw [Finset.lt_inf'_iff]
      intro i _
      dsimp [v_int]
      rw [inner_smul_right]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hq_ne)) (hq_int i)
    have hbdd : BddAbove (g n_min '' Metric.sphere (0 : E) 1) :=
      ((isCompact_sphere (0 : E) 1).image (hg_cont n_min)).bddAbove
    exact lt_of_lt_of_le hg_pos (le_csSup hbdd ⟨v_int, hv_int_mem, rfl⟩)
  set c : ℝ := rateOf n_min
  have hglob : HasGlobalEscapeRateAtLeast (subspaceArrangement L) c := by
    refine ⟨hn_min_pos, fun t _ p _ ↦ ?_⟩
    obtain ⟨v, hv_mem, hv_max⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMaxOn hsphere_ne (hg_cont (n_p p)).continuousOn
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_mem
    have hrate_le : c ≤ g (n_p p) v := by
      have hc_le : c ≤ rateOf (n_p p) := hn_min_isMin (subset_closure ⟨p, rfl⟩)
      have hsup_eq : rateOf (n_p p) = g (n_p p) v :=
        (csSup_le (hsphere_ne.image (g (n_p p)))
          (by rintro _ ⟨u, hu, rfl⟩; exact hv_max hu)).antisymm
          (le_csSup ((isCompact_sphere (0 : E) 1).image (hg_cont (n_p p))).bddAbove
            ⟨v, hv_mem, rfl⟩)
      linarith
    refine ⟨v, hv_norm, fun s hs ↦ ?_⟩
    have hunion : subspaceArrangement L = ⋃ i ∈ Finset.univ, (L i : Set E) := by
      ext x
      simp [subspaceArrangement]
    have hdist_p : Metric.infDist p (subspaceArrangement L) =
        Finset.univ.inf' hne_idx (fun i ↦ inner ℝ (n_p p i) p) := by
      rw [hunion, infDist_biUnion_finset Finset.univ hne_idx (fun i ↦ (L i : Set E))
        (fun i _ ↦ ⟨0, (L i).zero_mem⟩)]
      exact Finset.inf'_congr hne_idx rfl fun i _ ↦ (hn_p_inner p i).symm
    have hdist_ps : Metric.infDist (p + s • v) (subspaceArrangement L) =
        Finset.univ.inf' hne_idx (fun i ↦ Metric.infDist (p + s • v) (L i : Set E)) := by
      rw [hunion, infDist_biUnion_finset Finset.univ hne_idx (fun i ↦ (L i : Set E))
        (fun i _ ↦ ⟨0, (L i).zero_mem⟩)]
    rw [hdist_p, hdist_ps, Finset.le_inf'_iff]
    intro i _
    have hsub_i : (L i : Set E) ⊆ hyperplaneOfNormal (n_p p i) := fun y hy ↦
      (Submodule.mem_orthogonal' (L i) (n_p p i)).mp (hn_p_orth p i) y hy
    have hdist_ge : |inner ℝ (n_p p i) (p + s • v)| ≤ Metric.infDist (p + s • v) (L i : Set E) := by
      rw [← infDist_hyperplaneOfNormal_eq (hn_p_norm p i) (p + s • v)]
      exact Metric.infDist_le_infDist_of_subset hsub_i ⟨0, (L i).zero_mem⟩
    have hpi : Finset.univ.inf' hne_idx (fun j ↦ inner ℝ (n_p p j) p) ≤ inner ℝ (n_p p i) p :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hvi : c ≤ inner ℝ (n_p p i) v := hrate_le.trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hinner_ps : inner ℝ (n_p p i) (p + s • v) =
        inner ℝ (n_p p i) p + s * inner ℝ (n_p p i) v := by
      rw [inner_add_right, inner_smul_right]
    have hle_abs : inner ℝ (n_p p i) (p + s • v) ≤ |inner ℝ (n_p p i) (p + s • v)| :=
      le_abs_self _
    nlinarith
  have hclosed_arr : IsClosed (subspaceArrangement L) :=
    isClosed_iUnion_of_finite fun i ↦ (L i).isClosed_of_finiteDimensional
  exact ⟨c, hglob, (hglob.le_inv_infDist_frontier_one hclosed_arr
    (zero_mem_subspaceArrangement hk L)).2⟩

end SubspaceArrangements

/-! ### Specialization to the N-Body Collision Locus -/

section CollisionLocusEscape

/-- Specialization of Theorem 3.1 to the $N$-body collision locus `collisionLocus N E` (`2 ≤ N`)
equipped with the mass-weighted Euclidean inner product (`Dynamics.massNorm m`): there exists a
uniform escape rate `c > 0` such that from every configuration `q_* : Fin N → E` there is a
mass-unit direction `v` satisfying
`massInfDist m q_* (collisionLocus N E) + c * s ≤ massInfDist m (q_* + s • v) (collisionLocus N E)`
for all `s ≥ 0`. -/
theorem exists_collisionLocus_massEscape {N : ℕ} (hN : 2 ≤ N) {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) :
    ∃ c : ℝ, 0 < c ∧ ∀ q_star : Fin N → E, ∃ v : Fin N → E,
      Dynamics.massNorm m v = 1 ∧
      ∀ s : ℝ, 0 ≤ s →
        massInfDist m q_star (collisionLocus N E) + c * s ≤
          massInfDist m (q_star + s • v) (collisionLocus N E) := by
  let I := {p : Fin N × Fin N // p.1 < p.2}
  have hI_ne : Nonempty I :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.mk_lt_mk]⟩⟩
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hk : 0 < Fintype.card I := Fintype.card_pos
  let L : Fin (Fintype.card I) → Submodule ℝ (MassConfig N E) := fun i ↦
    (collisionSubspace N E (e.symm i).1.1 (e.symm i).1.2).map
      toConfigLinearEquiv.symm.toLinearMap
  have hL : ∀ i : Fin (Fintype.card I), L i ≠ ⊤ := by
    intro i htop
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    let ab := (e.symm i).1
    have hab : ab.1 ≠ ab.2 := ne_of_lt (e.symm i).2
    let q : Fin N → E := fun c ↦ if c = ab.1 then x else 0
    have hmem : ofConfig q ∈ L i := by
      rw [htop]
      exact Submodule.mem_top
    rcases Submodule.mem_map.mp hmem with ⟨q', hq', hqq'⟩
    have hq_eq : q' = q := congrArg toConfigLinearEquiv hqq'
    rw [hq_eq, mem_collisionSubspace_iff] at hq'
    dsimp [q] at hq'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hab.symm] at hq'
    exact hx hq'
  have hunion : subspaceArrangement L = ofConfig '' collisionLocus N E := by
    ext q_mc
    simp only [subspaceArrangement_def, L, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_map,
      mem_collisionSubspace_iff, Set.mem_image, collisionLocus_eq_iUnion, Subtype.exists,
      Prod.exists]
    constructor
    · rintro ⟨i, q', hq', rfl⟩
      exact ⟨q', ⟨(e.symm i).1.1, (e.symm i).1.2, (e.symm i).2, hq'⟩, rfl⟩
    · rintro ⟨q', ⟨a, b, hab, hq'⟩, rfl⟩
      refine ⟨e ⟨(a, b), hab⟩, q', ?_, rfl⟩
      simpa using hq'
  let instNACG : NormedAddCommGroup (MassConfig N E) := massNormedAddCommGroup m hm
  let instIPS : InnerProductSpace ℝ (MassConfig N E) := massInnerProductSpace m hm
  obtain ⟨c, hglob, _⟩ := @exists_subspaceArrangement_escape (MassConfig N E) instNACG instIPS
    inferInstance (Fintype.card I) hk L hL
  refine ⟨c, hglob.1, fun q_star ↦ ?_⟩
  let t : ℝ := massInfDist m q_star (collisionLocus N E) + 1
  have ht : 0 < t := by
    have := massInfDist_nonneg m q_star (collisionLocus N E)
    linarith
  have hp_nbhd : ofConfig q_star ∈
      @distNeighborhood (MassConfig N E) instNACG.toPseudoMetricSpace
        (subspaceArrangement L) t := by
    rw [mem_distNeighborhood_iff, hunion, ← massInfDist_eq_infDist hm]
    dsimp [t]
    linarith
  obtain ⟨v_mc, hv_norm, hv_esc⟩ := hglob.2 t ht (ofConfig q_star) hp_nbhd
  refine ⟨toConfig v_mc, ?_, fun s hs ↦ ?_⟩
  · have hn : @norm (MassConfig N E) instNACG.toNorm v_mc = 1 := hv_norm
    rwa [massConfig_norm_eq] at hn
  · have h1 := hv_esc s hs
    have hadd : ofConfig q_star + s • v_mc = ofConfig (q_star + s • toConfig v_mc) := rfl
    rw [hunion, hadd, ← massInfDist_eq_infDist hm, ← massInfDist_eq_infDist hm] at h1
    exact h1

end CollisionLocusEscape

end Papers.arxiv_2406_05563
