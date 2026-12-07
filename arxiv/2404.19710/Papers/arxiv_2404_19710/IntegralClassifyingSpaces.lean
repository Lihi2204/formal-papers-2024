module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v3), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19710.TorusBouquet
public import Papers.arxiv_2404_19710.TorusFamilies
public import Papers.arxiv_2404_19710.TorusGrid
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Integral and Concrete All-`(n, m)` Classifying-Space Theorems (Appendix Sec. 7.4)

This module proves concrete all-`n` and all-`(n, m)` integral (`ℤ`), PID (`R`), and field (`K`)
relative homology theorems for all classifying-space families in Appendix Section 7.4 (Equations
(14)–(15) and Tables 1–3) of Beshkov and Einevoll (`arXiv:2404.19710v3`):

* **Equation (14)**: `circle_eq14_concrete_pid`, `circle_eq14_concrete_int`,
  `circle_eq14_concrete_rankProfile`, and `circle_eq14_univ_integral`.
* **Equation (15) (Cases 1–3)**: `torus_eq15_case1_concrete_*` (`torus2Points n`),
  `torus_eq15_case2_concrete_*` (`torus2TrivialCircles n`), and
  `torus_eq15_case3_inner_concrete_*` / `torus_eq15_case3_outer_concrete_*`.
* **Table 1**: `torus_table1_concrete_*` on `torus2Table1Witness n m` for all `1 ≤ n + m`, and the
  concrete 9-cell tables `torus_table1_grid_concrete_int` / `torus_table1_grid_concrete`,
  including the `(3, 1)` integral refutation `(5ℤ, 2ℤ) ≠ (5ℤ, ℤ)`.
* **Table 2**: `torus_table2_concrete_*` on `torus2Table2Witness n m` for all `n` and `1 ≤ m`,
  and the concrete 9-cell tables `torus_table2_grid_concrete_int` / `torus_table2_grid_concrete`.
* **Table 3 (disjoint grid and 1-point bouquet)**:
  `torus2Grid_relativeHomology_pid`, `torus2Grid_relativeHomology_int`,
  `torus_table3_grid_concrete_int`, `torus2Grid_2_2_counterexample_int` (`ℤ⁴ ≠ ℤ³`), and
  `torus_table3_bouquet_grid_concrete_int` / `torus_table3_bouquet_grid_concrete` on
  `torus2Bouquet n m` (`H₁ = 0`, `H₂ ≅ ℤ^{n + m - 1}`).
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology Metric NormedSpace
open scoped unitInterval EuclideanSpace

/-! ### 1. Concrete All-`n` Integral & Field Theorems for Equations (14) and (15) -/

section Equations14And15

/-- **Equation (14) concrete PID relative homology** on `(S¹, circlePointsSet n)` for all `n ≥ 1`.
-/
theorem circle_eq14_concrete_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (circlePointsSet n)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ≃ₗ[R] (Fin n → R)) ∧
      (∀ i ≠ 1, IsZero ((TopPair.ofSubset (circlePointsSet n)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  rcases circlePointsSet_homology_pid R n with ⟨_, h0fr, h0f, h0, hZ, _⟩
  rcases circle_relativeHomology_pid_of_homological R (circlePointsSet n)
      (circlePointsSet_nonempty hn) h0fr h0f h0 hZ with
    ⟨_, _, _, h1iso, hother⟩
  exact ⟨h1iso, hother⟩

/-- **Equation (14) concrete integral relative homology**: `H₁(S¹, circlePointsSet n; ℤ) ≅ ℤ^n`
and `H_i = 0` for `i ≠ 1`, for all `n ≥ 1`. -/
theorem circle_eq14_concrete_int {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (circlePointsSet n)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin n → ℤ)) ∧
      (∀ i ≠ 1, IsZero ((TopPair.ofSubset (circlePointsSet n)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  circle_eq14_concrete_pid ℤ hn

/-- **Equation (14) concrete field rank profile** for `circlePointsSet n` (`n ≥ 1`). -/
theorem circle_eq14_concrete_rankProfile (K : Type) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    relativeHomologyRankProfile K (TopCat.sphere.{0} 1) (circlePointsSet n) =
        circleRankProfile n ∧
      relativeHomologyRankProfile K (TopCat.sphere.{0} 1) (circlePointsSet n) ∈
        circleClassifyingSpace := by
  rcases circlePointsSet_homology_pid K n with ⟨_, _, h0f, h0, hZ, _⟩
  exact (circle_relativeHomologyRankProfile_of_homological K (circlePointsSet n)
    (circlePointsSet_nonempty hn) h0f h0 hZ).2

/-- **Equation (14) degenerate `n = 0` integral case**: `H_i(S¹, S¹; ℤ) = 0` for all `i : ℕ`. -/
theorem circle_eq14_univ_integral (i : ℕ) :
    IsZero ((TopPair.ofSubset (Set.univ : Set (TopCat.sphere.{0} 1))).singularHomology
      (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i) :=
  TopPair.isZero_singularHomology_ofSubset_of_homotopy
    (ContinuousMap.Homotopy.refl _) (fun _ _ _ ↦ trivial) (fun _ ↦ trivial) _ i

/-- **Equation (15), Case 1 concrete PID relative homology** on `(T², torus2Points n)` for all
`n ≥ 1`: `H₁ ≅ R^{n+1}`, `H₂ ≅ R¹`, `H_0 = 0`, `H_{≥3} = 0`. -/
theorem torus_eq15_case1_concrete_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2Points n)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ≃ₗ[R] (Fin (n + 1) → R)) ∧
      Nonempty (((TopPair.ofSubset (torus2Points n)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 2) ≃ₗ[R] (Fin 1 → R)) ∧
      IsZero ((TopPair.ofSubset (torus2Points n)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Points n)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  rcases torus2Points_homology_pid R n with ⟨_, h0fr, h0f, h0, hZ, hι⟩
  rcases isTorsionFree_coker_of_inclusion_eq_zero R (torus2Points n) hι with ⟨hr₁, htf⟩
  have : Subsingleton (subspaceHomology R (torus2Points n) 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (hZ 1 le_rfl)
  have h1fr : Module.Free R (subspaceHomology R (torus2Points n) 1) := inferInstance
  have h1f : Module.Finite R (subspaceHomology R (torus2Points n) 1) := inferInstance
  have h1 : Module.finrank R (subspaceHomology R (torus2Points n) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rcases torus_relativeHomology_pid_of_homological R (torus2Points n) (torus2Points_nonempty hn)
      h0fr h0f h0 h1fr h1f h1 (fun k hk ↦ hZ k (by omega)) htf with
    ⟨_, _, _, _, _, h1iso, _, _, h2iso, h0z, h3z⟩
  rw [hr₁] at h1iso h2iso
  exact ⟨h1iso, h2iso, h0z, h3z⟩

/-- **Equation (15), Case 1 concrete integral relative homology** (`R = ℤ`) for all `n ≥ 1`. -/
theorem torus_eq15_case1_concrete_int {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2Points n)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin (n + 1) → ℤ)) ∧
      Nonempty (((TopPair.ofSubset (torus2Points n)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin 1 → ℤ)) ∧
      IsZero ((TopPair.ofSubset (torus2Points n)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Points n)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  torus_eq15_case1_concrete_pid ℤ hn

/-- **Equation (15), Case 1 concrete field rank profile** for `torus2Points n` (`n ≥ 1`). -/
theorem torus_eq15_case1_concrete_rankProfile (K : Type) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    relativeHomologyRankProfile K torus2 (torus2Points n) = torusRankProfile n 0 0 ∧
      (relativeHomologyRankProfile K torus2 (torus2Points n) 1,
        relativeHomologyRankProfile K torus2 (torus2Points n) 2) = (n + 1, 1) := by
  rcases torus2Points_homology_pid K n with ⟨_, _, h0f, h0, hZ, _⟩
  exact (torus_eq15_case1_disks K (torus2Points n) (torus2Points_nonempty hn) h0f h0 hZ).2

/-- **Equation (15), Case 2 concrete PID relative homology** on `(T², torus2TrivialCircles n)` for
all `n ≥ 1`: `H₁ ≅ R^{n+1}`, `H₂ ≅ R^{n+1}`, `H_0 = 0`, `H_{≥3} = 0`. -/
theorem torus_eq15_case2_concrete_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) ≃ₗ[R] (Fin (n + 1) → R)) ∧
      Nonempty (((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 2) ≃ₗ[R] (Fin (n + 1) → R)) ∧
      IsZero ((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  rcases torus2TrivialCircles_homology_pid R n with
    ⟨_, h0fr, h0f, h0, h1fr, h1f, h1, hZ, hι⟩
  rcases isTorsionFree_coker_of_inclusion_eq_zero R (torus2TrivialCircles n) hι with ⟨hr₁, htf⟩
  rcases torus_relativeHomology_pid_of_homological R (torus2TrivialCircles n)
      (torus2TrivialCircles_nonempty hn) h0fr h0f h0 h1fr h1f h1 hZ htf with
    ⟨_, _, _, _, _, h1iso, _, _, h2iso, h0z, h3z⟩
  have h2s : 1 + (n - 0) = n + 1 := by omega
  rw [hr₁] at h1iso h2iso
  rw [h2s] at h2iso
  exact ⟨h1iso, h2iso, h0z, h3z⟩

/-- **Equation (15), Case 2 concrete integral relative homology** (`R = ℤ`) for all `n ≥ 1`. -/
theorem torus_eq15_case2_concrete_int {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin (n + 1) → ℤ)) ∧
      Nonempty (((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin (n + 1) → ℤ)) ∧
      IsZero ((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2TrivialCircles n)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  torus_eq15_case2_concrete_pid ℤ hn

/-- **Equation (15), Case 2 concrete field rank profile** for `torus2TrivialCircles n` (`n ≥ 1`).
-/
theorem torus_eq15_case2_concrete_rankProfile (K : Type) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    relativeHomologyRankProfile K torus2 (torus2TrivialCircles n) = torusRankProfile n n 0 ∧
      (relativeHomologyRankProfile K torus2 (torus2TrivialCircles n) 1,
        relativeHomologyRankProfile K torus2 (torus2TrivialCircles n) 2) = (n + 1, n + 1) := by
  rcases torus2TrivialCircles_homology_pid K n with ⟨_, _, h0f, h0, _, h1f, h1, hZ, hι⟩
  exact (torus_eq15_case2_trivialCircles K (torus2TrivialCircles n)
    (torus2TrivialCircles_nonempty hn) h0f h0 h1f h1 hZ hι).2

/-- **Equation (15), Case 3 (inner loops) concrete PID relative homology** on
`(T², torus2InnerLoops (negCirclePoints n))` for all `n ≥ 1`: `H₁ ≅ R^n`, `H₂ ≅ R^n`,
`H_0 = 0`, `H_{≥3} = 0`. -/
theorem torus_eq15_case3_inner_concrete_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) ≃ₗ[R] (Fin n → R)) ∧
      Nonempty (((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 2) ≃ₗ[R] (Fin n → R)) ∧
      IsZero ((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  let A := torus2InnerLoops (negCirclePoints n)
  rcases torus2InnerLoops_homology_pid R (negCirclePoints n) (negCirclePoints_injective n) with
    ⟨_, h0fr, h0f, h0, h1fr, h1f, h1, hZ⟩
  rcases isTorsionFree_coker_of_range_map_eq_fst R A
      (torus2InnerLoops_range_map_eq_fst R hn (negCirclePoints n)
        (negCirclePoints_injective n)) with ⟨hr₁, htf⟩
  rcases torus_relativeHomology_pid_of_homological R A
      (torus2InnerLoops_nonempty hn (negCirclePoints n))
      h0fr h0f h0 h1fr h1f h1 hZ htf with
    ⟨_, _, _, _, _, h1iso, _, _, h2iso, h0z, h3z⟩
  have h1s : n + 1 - 1 = n := by omega
  have h2s : 1 + (n - 1) = n := by omega
  rw [hr₁, h1s] at h1iso
  rw [hr₁, h2s] at h2iso
  exact ⟨h1iso, h2iso, h0z, h3z⟩

/-- **Equation (15), Case 3 (inner loops) concrete integral relative homology** (`R = ℤ`) for
all `n ≥ 1`. -/
theorem torus_eq15_case3_inner_concrete_int {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin n → ℤ)) ∧
      Nonempty (((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin n → ℤ)) ∧
      IsZero ((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2InnerLoops (negCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  torus_eq15_case3_inner_concrete_pid ℤ hn

/-- **Equation (15), Case 3 (inner loops) concrete field rank profile** for all `n ≥ 1`. -/
theorem torus_eq15_case3_inner_concrete_rankProfile (K : Type) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    relativeHomologyRankProfile K torus2 (torus2InnerLoops (negCirclePoints n)) =
        torusRankProfile n n 1 ∧
      (relativeHomologyRankProfile K torus2 (torus2InnerLoops (negCirclePoints n)) 1,
        relativeHomologyRankProfile K torus2 (torus2InnerLoops (negCirclePoints n)) 2) =
        (n, n) := by
  let A := torus2InnerLoops (negCirclePoints n)
  rcases torus2InnerLoops_homology_pid K (negCirclePoints n) (negCirclePoints_injective n) with
    ⟨_, _, h0f, h0, _, h1f, h1, hZ⟩
  rcases isTorsionFree_coker_of_range_map_eq_fst K A
      (torus2InnerLoops_range_map_eq_fst K hn (negCirclePoints n)
        (negCirclePoints_injective n)) with ⟨hr₁, _⟩
  exact (torus_eq15_case3_parallelLoops K A (torus2InnerLoops_nonempty hn (negCirclePoints n))
    h0f h0 h1f h1 hZ hr₁).2

/-- **Equation (15), Case 3 (outer loops) concrete PID relative homology** on
`(T², torus2OuterLoops (posCirclePoints n))` for all `n ≥ 1`: `H₁ ≅ R^n`, `H₂ ≅ R^n`,
`H_0 = 0`, `H_{≥3} = 0`. -/
theorem torus_eq15_case3_outer_concrete_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) ≃ₗ[R] (Fin n → R)) ∧
      Nonempty (((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 2) ≃ₗ[R] (Fin n → R)) ∧
      IsZero ((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  let A := torus2OuterLoops (posCirclePoints n)
  rcases torus2OuterLoops_homology_pid R (posCirclePoints n) (posCirclePoints_injective n) with
    ⟨_, h0fr, h0f, h0, h1fr, h1f, h1, hZ⟩
  rcases isTorsionFree_coker_of_range_map_eq_snd R A
      (torus2OuterLoops_range_map_eq_snd R hn (posCirclePoints n)
        (posCirclePoints_injective n)) with ⟨hr₁, htf⟩
  rcases torus_relativeHomology_pid_of_homological R A
      (torus2OuterLoops_nonempty hn (posCirclePoints n))
      h0fr h0f h0 h1fr h1f h1 hZ htf with
    ⟨_, _, _, _, _, h1iso, _, _, h2iso, h0z, h3z⟩
  have h1s : n + 1 - 1 = n := by omega
  have h2s : 1 + (n - 1) = n := by omega
  rw [hr₁, h1s] at h1iso
  rw [hr₁, h2s] at h2iso
  exact ⟨h1iso, h2iso, h0z, h3z⟩

/-- **Equation (15), Case 3 (outer loops) concrete integral relative homology** (`R = ℤ`) for
all `n ≥ 1`. -/
theorem torus_eq15_case3_outer_concrete_int {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin n → ℤ)) ∧
      Nonempty (((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin n → ℤ)) ∧
      IsZero ((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2OuterLoops (posCirclePoints n))).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  torus_eq15_case3_outer_concrete_pid ℤ hn

/-- **Equation (15), Case 3 (outer loops) concrete field rank profile** for all `n ≥ 1`. -/
theorem torus_eq15_case3_outer_concrete_rankProfile (K : Type) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    relativeHomologyRankProfile K torus2 (torus2OuterLoops (posCirclePoints n)) =
        torusRankProfile n n 1 ∧
      (relativeHomologyRankProfile K torus2 (torus2OuterLoops (posCirclePoints n)) 1,
        relativeHomologyRankProfile K torus2 (torus2OuterLoops (posCirclePoints n)) 2) =
        (n, n) := by
  let A := torus2OuterLoops (posCirclePoints n)
  rcases torus2OuterLoops_homology_pid K (posCirclePoints n) (posCirclePoints_injective n) with
    ⟨_, _, h0f, h0, _, h1f, h1, hZ⟩
  rcases isTorsionFree_coker_of_range_map_eq_snd K A
      (torus2OuterLoops_range_map_eq_snd K hn (posCirclePoints n)
        (posCirclePoints_injective n)) with ⟨hr₁, _⟩
  exact (torus_eq15_case3_parallelLoops K A (torus2OuterLoops_nonempty hn (posCirclePoints n))
    h0f h0 h1f h1 hZ hr₁).2

end Equations14And15

/-! ### 2. Concrete All-`(n, m)` Integral & Field Theorems for Tables 1, 2, and 3 -/

section TablesConcrete

private theorem not_linearEquiv_fin_fun_of_ne {R : Type*} [CommRing R] [StrongRankCondition R]
    {M : Type*} [AddCommGroup M] [Module R M] {a b : ℕ}
    (ha : Nonempty (M ≃ₗ[R] (Fin a → R))) (hne : a ≠ b) :
    ¬ Nonempty (M ≃ₗ[R] (Fin b → R)) := by
  rintro ⟨eb⟩
  rcases ha with ⟨ea⟩
  have h := (ea.symm.trans eb).finrank_eq
  simp only [Module.finrank_fin_fun] at h
  exact hne h

/-- **Table 1 concrete PID relative homology** on `torus2Table1Witness n m` for all `n, m` with
`1 ≤ n + m`: `H₁ ≅ R^{n + m + 1}`, `H₂ ≅ R^{m + 1}`, `H_0 = 0`, `H_{≥3} = 0`. -/
theorem torus_table1_concrete_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n m : ℕ} (hnm : 1 ≤ n + m) :
    Nonempty (((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) ≃ₗ[R] (Fin (n + m + 1) → R)) ∧
      Nonempty (((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 2) ≃ₗ[R] (Fin (m + 1) → R)) ∧
      IsZero ((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  rcases torus2Table1Witness_homology_pid R n m with ⟨h0fr, h0f, h0, h1fr, h1f, h1, hZ, hι⟩
  rcases isTorsionFree_coker_of_inclusion_eq_zero R (torus2Table1Witness n m) hι with ⟨hr₁, htf⟩
  rcases torus_relativeHomology_pid_of_homological R (torus2Table1Witness n m)
      (torus2Table1Witness_nonempty hnm) h0fr h0f h0 h1fr h1f h1 hZ htf with
    ⟨_, _, _, _, _, h1iso, _, _, h2iso, h0z, h3z⟩
  have h2s : 1 + (m - 0) = m + 1 := by omega
  rw [hr₁] at h1iso h2iso
  rw [h2s] at h2iso
  exact ⟨h1iso, h2iso, h0z, h3z⟩

/-- **Table 1 concrete integral relative homology** (`R = ℤ`) for all `n, m` with `1 ≤ n + m`. -/
theorem torus_table1_concrete_int {n m : ℕ} (hnm : 1 ≤ n + m) :
    Nonempty (((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin (n + m + 1) → ℤ)) ∧
      Nonempty (((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin (m + 1) → ℤ)) ∧
      IsZero ((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  torus_table1_concrete_pid ℤ hnm

/-- **Table 1 concrete field rank profile** for `torus2Table1Witness n m` (`1 ≤ n + m`). -/
theorem torus_table1_concrete_rankProfile (K : Type) [Field K] {n m : ℕ} (hnm : 1 ≤ n + m) :
    relativeHomologyRankProfile K torus2 (torus2Table1Witness n m) =
        torusRankProfile (n + m) m 0 ∧
      (relativeHomologyRankProfile K torus2 (torus2Table1Witness n m) 1,
        relativeHomologyRankProfile K torus2 (torus2Table1Witness n m) 2) =
        (n + m + 1, m + 1) := by
  rcases torus2Table1Witness_homology_pid K n m with ⟨_, h0f, h0, _, h1f, h1, hZ, hι⟩
  exact (torus_table1_disks_and_trivialCircles K (torus2Table1Witness n m)
    (torus2Table1Witness_nonempty hnm) n m h0f h0 h1f h1 hZ hι).2

/-- Concrete integral verification of all 9 cells `(n, m) ∈ {1, 2, 3}²` of Table 1 on
`torus2Table1Witness n m`, including the repaired `(3, 1)` entry `(5ℤ, 2ℤ) ≠ (5ℤ, ℤ)`. -/
theorem torus_table1_grid_concrete_int :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      Nonempty (((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin b₁ → ℤ)) ∧
        Nonempty (((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin b₂ → ℤ)) ∧
        IsZero ((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
        (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Table1Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i))
    Cell 1 1 3 2 ∧ Cell 1 2 4 3 ∧ Cell 1 3 5 4 ∧ Cell 2 1 4 2 ∧ Cell 2 2 5 3 ∧
      Cell 2 3 6 4 ∧ Cell 3 1 5 2 ∧ Cell 3 2 6 3 ∧ Cell 3 3 7 4 ∧
      ¬ Nonempty (((TopPair.ofSubset (torus2Table1Witness 3 1)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin 1 → ℤ)) := by
  refine ⟨torus_table1_concrete_int (by omega), torus_table1_concrete_int (by omega),
    torus_table1_concrete_int (by omega), torus_table1_concrete_int (by omega),
    torus_table1_concrete_int (by omega), torus_table1_concrete_int (by omega),
    torus_table1_concrete_int (by omega), torus_table1_concrete_int (by omega),
    torus_table1_concrete_int (by omega), ?_⟩
  exact not_linearEquiv_fin_fun_of_ne (torus_table1_concrete_int (n := 3) (m := 1) (by omega)).2.1
    (by decide)

/-- Concrete field-coefficient verification of all 9 cells `(n, m) ∈ {1, 2, 3}²` of Table 1 on
`torus2Table1Witness n m`. -/
theorem torus_table1_grid_concrete (K : Type) [Field K] :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      relativeHomologyRankProfile K torus2 (torus2Table1Witness n m) =
          torusRankProfile (n + m) m 0 ∧
        (relativeHomologyRankProfile K torus2 (torus2Table1Witness n m) 1,
          relativeHomologyRankProfile K torus2 (torus2Table1Witness n m) 2) = (b₁, b₂)
    Cell 1 1 3 2 ∧ Cell 1 2 4 3 ∧ Cell 1 3 5 4 ∧ Cell 2 1 4 2 ∧ Cell 2 2 5 3 ∧
      Cell 2 3 6 4 ∧ Cell 3 1 5 2 ∧ Cell 3 2 6 3 ∧ Cell 3 3 7 4 :=
  ⟨torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega),
   torus_table1_concrete_rankProfile K (by omega)⟩

/-- **Table 2 concrete PID relative homology** on `torus2Table2Witness n m` for all `n` and
`m ≥ 1`: `H₁ ≅ R^{n + m}`, `H₂ ≅ R^{n + m}`, `H_0 = 0`, `H_{≥3} = 0`. -/
theorem torus_table2_concrete_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) ≃ₗ[R] (Fin (n + m) → R)) ∧
      Nonempty (((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 2) ≃ₗ[R] (Fin (n + m) → R)) ∧
      IsZero ((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  rcases torus2Table2Witness_homology_pid R n m with ⟨h0fr, h0f, h0, h1fr, h1f, h1, hZ⟩
  rcases isTorsionFree_coker_of_range_map_eq_fst R (torus2Table2Witness n m)
      (torus2Table2Witness_range_map_eq_fst R n hm) with
    ⟨hr₁, htf⟩
  rcases torus_relativeHomology_pid_of_homological R (torus2Table2Witness n m)
      (torus2Table2Witness_nonempty n hm) h0fr h0f h0 h1fr h1f h1 hZ htf with
    ⟨_, _, _, _, _, h1iso, _, _, h2iso, h0z, h3z⟩
  have h1s : n + m + 1 - 1 = n + m := by omega
  have h2s : 1 + (n + m - 1) = n + m := by omega
  rw [hr₁, h1s] at h1iso
  rw [hr₁, h2s] at h2iso
  exact ⟨h1iso, h2iso, h0z, h3z⟩

/-- **Table 2 concrete integral relative homology** (`R = ℤ`) for all `n` and `m ≥ 1`. -/
theorem torus_table2_concrete_int (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin (n + m) → ℤ)) ∧
      Nonempty (((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin (n + m) → ℤ)) ∧
      IsZero ((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  torus_table2_concrete_pid ℤ n hm

/-- **Table 2 concrete field rank profile** for `torus2Table2Witness n m` (`1 ≤ m`). -/
theorem torus_table2_concrete_rankProfile (K : Type) [Field K] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    relativeHomologyRankProfile K torus2 (torus2Table2Witness n m) =
        torusRankProfile (n + m) (n + m) 1 ∧
      (relativeHomologyRankProfile K torus2 (torus2Table2Witness n m) 1,
        relativeHomologyRankProfile K torus2 (torus2Table2Witness n m) 2) = (n + m, n + m) := by
  rcases torus2Table2Witness_homology_pid K n m with ⟨_, h0f, h0, _, h1f, h1, hZ⟩
  rcases isTorsionFree_coker_of_range_map_eq_fst K (torus2Table2Witness n m)
      (torus2Table2Witness_range_map_eq_fst K n hm) with
    ⟨hr₁, _⟩
  exact torus_table2_trivialCircles_and_innerLoops K (torus2Table2Witness n m)
    (torus2Table2Witness_nonempty n hm) n m hm h0f h0 h1f h1 hZ hr₁

/-- Concrete integral verification of all 9 cells `(n, m) ∈ {1, 2, 3}²` of Table 2 on
`torus2Table2Witness n m`. -/
theorem torus_table2_grid_concrete_int :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      Nonempty (((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin b₁ → ℤ)) ∧
        Nonempty (((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin b₂ → ℤ)) ∧
        IsZero ((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
        (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Table2Witness n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i))
    Cell 1 1 2 2 ∧ Cell 1 2 3 3 ∧ Cell 1 3 4 4 ∧ Cell 2 1 3 3 ∧ Cell 2 2 4 4 ∧
      Cell 2 3 5 5 ∧ Cell 3 1 4 4 ∧ Cell 3 2 5 5 ∧ Cell 3 3 6 6 :=
  ⟨torus_table2_concrete_int 1 (by omega), torus_table2_concrete_int 1 (by omega),
   torus_table2_concrete_int 1 (by omega), torus_table2_concrete_int 2 (by omega),
   torus_table2_concrete_int 2 (by omega), torus_table2_concrete_int 2 (by omega),
   torus_table2_concrete_int 3 (by omega), torus_table2_concrete_int 3 (by omega),
   torus_table2_concrete_int 3 (by omega)⟩

/-- Concrete field-coefficient verification of all 9 cells `(n, m) ∈ {1, 2, 3}²` of Table 2 on
`torus2Table2Witness n m`. -/
theorem torus_table2_grid_concrete (K : Type) [Field K] :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      relativeHomologyRankProfile K torus2 (torus2Table2Witness n m) =
          torusRankProfile (n + m) (n + m) 1 ∧
        (relativeHomologyRankProfile K torus2 (torus2Table2Witness n m) 1,
          relativeHomologyRankProfile K torus2 (torus2Table2Witness n m) 2) = (b₁, b₂)
    Cell 1 1 2 2 ∧ Cell 1 2 3 3 ∧ Cell 1 3 4 4 ∧ Cell 2 1 3 3 ∧ Cell 2 2 4 4 ∧
      Cell 2 3 5 5 ∧ Cell 3 1 4 4 ∧ Cell 3 2 5 5 ∧ Cell 3 3 6 6 :=
  ⟨torus_table2_concrete_rankProfile K 1 (by omega),
   torus_table2_concrete_rankProfile K 1 (by omega),
   torus_table2_concrete_rankProfile K 1 (by omega),
   torus_table2_concrete_rankProfile K 2 (by omega),
   torus_table2_concrete_rankProfile K 2 (by omega),
   torus_table2_concrete_rankProfile K 2 (by omega),
   torus_table2_concrete_rankProfile K 3 (by omega),
   torus_table2_concrete_rankProfile K 3 (by omega),
   torus_table2_concrete_rankProfile K 3 (by omega)⟩

/-- Over any PID `R`, for `m, n ≥ 1`, the inclusion `torus2Grid p q ↪ T²` induces a surjection
on `H₁(-; R)`. -/
theorem subspaceInclusionHomologyMap_torus2Grid_surjective
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m → TopCat.sphere.{0} 1) (q : Fin n → TopCat.sphere.{0} 1) :
    Function.Surjective (subspaceInclusionHomologyMap R (torus2Grid p q) 1).hom := by
  let M := ModuleCat.of R R
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj M
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  let A := torus2Grid p q
  let i₁ := subspaceInclusionHomologyMap R A 1
  let pr0 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 0, continuous_apply 0⟩
  let pr1 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 1, continuous_apply 1⟩
  let q₀ := q ⟨0, hn⟩
  let p₀ := p ⟨0, hm⟩
  let ein : TopCat.sphere.{0} 1 ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun x ↦ ⟨![x, q₀],
        torus2InnerLoop_subset_torus2Grid p q ⟨0, hn⟩
          ((mem_torus2InnerLoop_iff q₀ ![x, q₀]).mpr rfl)⟩,
      (continuous_pi fun i ↦
        by fin_cases i <;> [exact continuous_id; exact continuous_const]).subtype_mk _⟩
  let eout : TopCat.sphere.{0} 1 ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun y ↦ ⟨![p₀, y],
        torus2OuterLoop_subset_torus2Grid p q ⟨0, hm⟩
          ((mem_torus2OuterLoop_iff p₀ ![p₀, y]).mpr rfl)⟩,
      (continuous_pi fun i ↦
        by fin_cases i <;> [exact continuous_const; exact continuous_id]).subtype_mk _⟩
  let inclA : TopCat.of A ⟶ torus2 := TopCat.ofHom (ContinuousMap.subtypeVal A)
  have hidIn : ein ≫ inclA ≫ pr0 = 𝟙 (TopCat.sphere.{0} 1) := by ext x; rfl
  have hconstIn : ein ≫ inclA ≫ pr1 =
      TopCat.ofHom ⟨fun _ ↦ q₀, continuous_const⟩ := by ext x; rfl
  have hconstOut : eout ≫ inclA ≫ pr0 =
      TopCat.ofHom ⟨fun _ ↦ p₀, continuous_const⟩ := by ext y; rfl
  have hidOut : eout ≫ inclA ≫ pr1 = 𝟙 (TopCat.sphere.{0} 1) := by ext y; rfl
  have hiA : i₁ = F.map inclA := rfl
  have h0in : F.map ein ≫ i₁ ≫ F.map pr0 = 𝟙 H1S1 := by
    rw [hiA, ← F.map_comp, ← F.map_comp, hidIn, F.map_id]
  have h1in : F.map ein ≫ i₁ ≫ F.map pr1 = 0 := by
    rw [hiA, ← F.map_comp, ← F.map_comp, hconstIn]
    exact singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) R q₀ le_rfl
  have h0out : F.map eout ≫ i₁ ≫ F.map pr0 = 0 := by
    rw [hiA, ← F.map_comp, ← F.map_comp, hconstOut]
    exact singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) R p₀ le_rfl
  have h1out : F.map eout ≫ i₁ ≫ F.map pr1 = 𝟙 H1S1 := by
    rw [hiA, ← F.map_comp, ← F.map_comp, hidOut, F.map_id]
  intro w
  let u := (torus2H1ProjIsoPid R w).1
  let v := (torus2H1ProjIsoPid R w).2
  let α : subspaceHomology R A 1 := (F.map ein).hom u
  let β : subspaceHomology R A 1 := (F.map eout).hom v
  refine ⟨α + β, ?_⟩
  apply (torus2H1ProjIsoPid R).injective
  have hp0a : (F.map pr0).hom (i₁.hom α) = u := by
    simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h0in
  have hp1a : (F.map pr1).hom (i₁.hom α) = 0 := by
    simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h1in
  have hp0b : (F.map pr0).hom (i₁.hom β) = 0 := by
    simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h0out
  have hp1b : (F.map pr1).hom (i₁.hom β) = v := by
    simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h1out
  rw [torus2H1ProjIsoPid_apply]
  change ((F.map pr0).hom (i₁.hom (α + β)), (F.map pr1).hom (i₁.hom (α + β))) =
    torus2H1ProjIsoPid R w
  ext
  · change (F.map pr0).hom (i₁.hom (α + β)) = u
    rw [map_add, map_add, hp0a, hp0b, add_zero]
  · change (F.map pr1).hom (i₁.hom (α + β)) = v
    rw [map_add, map_add, hp1a, hp1b, zero_add]

/-- **Table 3 disjoint-grid PID relative homology**: for all `m, n ≥ 1` and injective `p, q`,
`H₀(T², torus2Grid p q; R) = 0`, `H₁ = 0`, `H₂ ≅ R^{n * m}`, and `H_i = 0` for `i ≥ 3`. -/
theorem torus2Grid_relativeHomology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q) :
    IsZero ((TopPair.ofSubset (torus2Grid p q)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 0) ∧
      IsZero ((TopPair.ofSubset (torus2Grid p q)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ∧
      Nonempty (((TopPair.ofSubset (torus2Grid p q)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 2) ≃ₗ[R] (Fin (n * m) → R)) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Grid p q)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  have hne : (torus2Grid p q).Nonempty :=
    ⟨![p ⟨0, hm⟩, q ⟨0, hn⟩],
      torus2InnerLoop_subset_torus2Grid p q ⟨0, hn⟩ ((mem_torus2InnerLoop_iff _ _).mpr rfl)⟩
  rcases torus2Grid_homology_pid R hm hn p hp q hq with
    ⟨h0fr, h0f, h0, h1fr, h1f, h1, hge2⟩
  rcases isTorsionFree_coker_of_inclusion_surjective R (torus2Grid p q)
      (subspaceInclusionHomologyMap_torus2Grid_surjective R hm hn p q) with ⟨hr₁, htf⟩
  rcases torus_relativeHomology_pid_of_homological R (torus2Grid p q) hne
      h0fr h0f h0 h1fr h1f h1 hge2 htf with
    ⟨_, _, _, h1fr', h1f', h1iso, _, _, h2iso, h0z, h3z⟩
  have h1z : IsZero ((TopPair.ofSubset (torus2Grid p q)).singularHomology
      (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) := by
    have hrk1 : Module.finrank R ((TopPair.ofSubset (torus2Grid p q)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) = 0 := by
      rcases h1iso with ⟨e1⟩
      have h' := e1.finrank_eq
      rw [hr₁] at h'
      simpa using h'
    exact isZero_of_free_finite_finrank_zero _ hrk1
  have h2s : 1 + (n * m + 1 - 2) = n * m := by
    have : 0 < n * m := Nat.mul_pos hn hm
    omega
  rw [hr₁, h2s] at h2iso
  exact ⟨h0z, h1z, h2iso, h3z⟩

/-- **Table 3 disjoint-grid integral relative homology** (`R = ℤ`) for all `m, n ≥ 1`. -/
theorem torus2Grid_relativeHomology_int
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (p : Fin m → TopCat.sphere.{0} 1) (hp : Function.Injective p)
    (q : Fin n → TopCat.sphere.{0} 1) (hq : Function.Injective q) :
    IsZero ((TopPair.ofSubset (torus2Grid p q)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 0) ∧
      IsZero ((TopPair.ofSubset (torus2Grid p q)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 1) ∧
      Nonempty (((TopPair.ofSubset (torus2Grid p q)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin (n * m) → ℤ)) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Grid p q)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) :=
  torus2Grid_relativeHomology_pid ℤ hm hn p hp q hq

/-- Concrete integral verification of the 9-cell Table 3 disjoint-grid entries `(0, ℤ^{n*m})` for
`1 ≤ n, m ≤ 3` on `torus2Grid (posCirclePoints m) (posCirclePoints n)`. -/
theorem torus_table3_grid_concrete_int :
    let Cell (n m b₂ : ℕ) : Prop :=
      IsZero ((TopPair.ofSubset
          (torus2Grid (posCirclePoints m) (posCirclePoints n))).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 0) ∧
        IsZero ((TopPair.ofSubset
            (torus2Grid (posCirclePoints m) (posCirclePoints n))).singularHomology
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ∧
        Nonempty (((TopPair.ofSubset
            (torus2Grid (posCirclePoints m) (posCirclePoints n))).singularHomology
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin b₂ → ℤ)) ∧
        (∀ i ≥ 3, IsZero ((TopPair.ofSubset
            (torus2Grid (posCirclePoints m) (posCirclePoints n))).singularHomology
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i))
    Cell 1 1 1 ∧ Cell 1 2 2 ∧ Cell 1 3 3 ∧ Cell 2 1 2 ∧ Cell 2 2 4 ∧
      Cell 2 3 6 ∧ Cell 3 1 3 ∧ Cell 3 2 6 ∧ Cell 3 3 9 :=
  ⟨torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 1) _ (posCirclePoints_injective 1),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 2) _ (posCirclePoints_injective 1),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 3) _ (posCirclePoints_injective 1),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 1) _ (posCirclePoints_injective 2),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 2) _ (posCirclePoints_injective 2),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 3) _ (posCirclePoints_injective 2),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 1) _ (posCirclePoints_injective 3),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 2) _ (posCirclePoints_injective 3),
   torus2Grid_relativeHomology_int (by omega) (by omega)
      _ (posCirclePoints_injective 3) _ (posCirclePoints_injective 3)⟩

/-- **Integral $(2, 2)$ Table 3 disjoint-grid counterexample**: `H₂(T², torus2Grid grid2Points
grid2Points; ℤ) ≅ ℤ⁴`, refuting an isomorphism with `ℤ^{2 + 2 - 1} = ℤ³`. -/
theorem torus2Grid_2_2_counterexample_int :
    IsZero ((TopPair.ofSubset (torus2Grid grid2Points grid2Points)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 1) ∧
      Nonempty (((TopPair.ofSubset (torus2Grid grid2Points grid2Points)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin 4 → ℤ)) ∧
      ¬ Nonempty (((TopPair.ofSubset (torus2Grid grid2Points grid2Points)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin (2 + 2 - 1) → ℤ)) := by
  rcases torus2Grid_relativeHomology_int (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
      grid2Points grid2Points_injective grid2Points grid2Points_injective with
    ⟨_, h1z, h2iso, _⟩
  exact ⟨h1z, h2iso, not_linearEquiv_fin_fun_of_ne h2iso (by decide)⟩

/-- Concrete integral verification of all 9 cells `(n, m) ∈ {1, 2, 3}²` of Table 3 on the 1-point
bouquet `torus2Bouquet n m` (`H₁ = 0`, `H₂ ≅ ℤ^{n + m - 1}`). -/
theorem torus_table3_bouquet_grid_concrete_int :
    let Cell (n m b₂ : ℕ) : Prop :=
      IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ ℤ) 0) ∧
        IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ ℤ) 1) ∧
        Nonempty (((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin b₂ → ℤ)) ∧
        (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i))
    Cell 1 1 1 ∧ Cell 1 2 2 ∧ Cell 1 3 3 ∧ Cell 2 1 2 ∧ Cell 2 2 3 ∧
      Cell 2 3 4 ∧ Cell 3 1 3 ∧ Cell 3 2 4 ∧ Cell 3 3 5 :=
  ⟨torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega),
   torus2Bouquet_relativeHomology_int (by omega) (by omega)⟩

/-- Concrete field-coefficient verification of all 9 cells `(n, m) ∈ {1, 2, 3}²` of Table 3 on the
1-point bouquet `torus2Bouquet n m`. -/
theorem torus_table3_bouquet_grid_concrete (K : Type) [Field K] :
    let Cell (n m b₂ : ℕ) : Prop :=
      relativeHomologyRankProfile K torus2 (torus2Bouquet n m) = torusRankProfile 1 (n + m) 2 ∧
        (relativeHomologyRankProfile K torus2 (torus2Bouquet n m) 1,
          relativeHomologyRankProfile K torus2 (torus2Bouquet n m) 2) = (0, b₂)
    Cell 1 1 1 ∧ Cell 1 2 2 ∧ Cell 1 3 3 ∧ Cell 2 1 2 ∧ Cell 2 2 3 ∧
      Cell 2 3 4 ∧ Cell 3 1 3 ∧ Cell 3 2 4 ∧ Cell 3 3 5 :=
  ⟨torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega),
   torus2Bouquet_relativeHomologyRankProfile K (by omega) (by omega)⟩

end TablesConcrete

end Papers.arxiv_2404_19710
