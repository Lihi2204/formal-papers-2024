module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.SpectralResolvent

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Strongly Connected Digraphs, Periodic Classes, and Power Digraphs

Establishes Example 3.3 (`exm:1`) for strongly connected weighted digraphs and the cyclic
periodic-class decomposition of basic classes in power digraphs `W^(d)` (Theorem 3.6 item 1,
`thr:3`).

## Main declarations

* Strongly connected digraphs (`exm:1`):
  `WeightedDigraph.adjMatrix_ne_zero_of_pos_spectralRadius`,
  `WeightedDigraph.isIrreducible_of_isStronglyConnected`,
  `WeightedDigraph.spectralRadius_pos_of_isStronglyConnected`,
  `WeightedDigraph.IsStronglyConnected.isUmbrella`,
  `WeightedDigraph.pow_isPrimitive_of_isPrimitive`,
  `WeightedDigraph.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one`,
  `WeightedDigraph.powDigraph_isIrreducible_iff_isPrimitive`.
* Power digraphs & cyclic periodic classes (`exm:1` + `thr:3` item 1):
  `WeightedDigraph.powDigraph_spectralRadius`, `WeightedDigraph.classPeriod`,
  `WeightedDigraph.classPeriod_eq_matrixPeriod`, `WeightedDigraph.periodicClass`,
  `WeightedDigraph.basicClassPeriodicClass`, `WeightedDigraph.powDigraph_isBasicClass_iff`,
  `WeightedDigraph.powDigraph_isAperiodicClass_of_isBasicClass`,
  `WeightedDigraph.powDigraph_isAugmentedUmbrella`, `WeightedDigraph.powDigraph_isUmbrella`,
  `WeightedDigraph.powDigraph_period_isUmbrella_and_basicClasses`.
-/

public section

open Filter Matrix Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### Private matrix and path helpers -/

section PrivateHelpers

variable {V : Type*}

private theorem hasAccess_matrix_iff_of_ne [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {x y : V} (hne : x ≠ y) :
    Matrix.HasAccess W.adjMatrix x y ↔ W.HasAccess x y := by
  constructor
  · rintro ⟨m, -, hm⟩
    induction m generalizing x with
    | zero =>
      exfalso
      have h0 : (W.adjMatrix ^ 0) x y = 0 := by simp [pow_zero, hne]
      linarith
    | succ m ih =>
      rw [pow_succ', Matrix.mul_apply] at hm
      obtain ⟨z, _, hz⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
        mul_nonneg (W.adjMatrix_nonneg x z) (pow_apply_nonneg W.adjMatrix_nonneg m z y)).mp hm
      have hxz : 0 < W.adjMatrix x z := lt_of_le_of_ne (W.adjMatrix_nonneg x z) fun h0 ↦ by
        rw [← h0, zero_mul] at hz; exact lt_irrefl _ hz
      have hzy : 0 < (W.adjMatrix ^ m) z y := lt_of_le_of_ne
        (pow_apply_nonneg W.adjMatrix_nonneg m z y) fun h0 ↦ by
          rw [← h0, mul_zero] at hz; exact lt_irrefl _ hz
      have hstep : W.HasAccess x z :=
        W.hasAccess_of_edge ((W.edge_iff x z).mpr (by simpa [adjMatrix_apply] using hxz))
      by_cases hzy_eq : z = y
      · subst hzy_eq; exact hstep
      · exact hstep.trans (ih hzy_eq hzy)
  · intro hxy
    rw [hasAccess_def] at hxy
    induction hxy with
    | refl => exact absurd rfl hne
    | @tail b c hab hbc ih =>
      have hbc_acc : Matrix.HasAccess W.adjMatrix b c :=
        Matrix.hasAccess_of_pos (by simpa [adjMatrix_apply] using (W.edge_iff b c).mp hbc)
      by_cases hxb : x = b
      · subst hxb; exact hbc_acc
      · exact (ih hxb).trans W.adjMatrix_nonneg hbc_acc

private theorem hasAccess_of_pow_adjMatrix_pos [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {k : ℕ} {x y : V} (hk : 0 < (W.adjMatrix ^ k) x y) : W.HasAccess x y := by
  by_cases hxy : x = y
  · subst hxy; exact W.hasAccess_refl x
  · exact (hasAccess_matrix_iff_of_ne hxy).mp ⟨k, Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, pow_zero, Matrix.one_apply_ne hxy] at hk; exact lt_irrefl _ hk, hk⟩

private theorem pow_adjMatrix_pos_of_hasAccess [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {x y : V} (hxy : W.HasAccess x y) :
    ∃ k : ℕ, 0 < (W.adjMatrix ^ k) x y := by
  by_cases heq : x = y
  · subst heq; exact ⟨0, by simp [pow_zero]⟩
  · obtain ⟨k, _, hk⟩ := (hasAccess_matrix_iff_of_ne heq).mpr hxy
    exact ⟨k, hk⟩

private theorem pow_subdigraph_eq_of_isAccessClass [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {D : Set V} [Fintype D] [DecidableEq D]
    (hD : W.IsAccessClass D) (k : ℕ) (x y : D) :
    ((W.subdigraph D).adjMatrix ^ k) x y = (W.adjMatrix ^ k) x.1 y.1 := by
  classical
  induction k generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; simp [pow_zero]
    · simp [pow_zero, h, Subtype.ext_iff.ne.mp h]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hzero : ∀ z : V, z ∉ D → (W.adjMatrix ^ k) x.1 z * W.adjMatrix z y.1 = 0 := by
      intro z hz
      by_contra hne
      have hnn1 := pow_apply_nonneg W.adjMatrix_nonneg k x.1 z
      have hnn2 := W.adjMatrix_nonneg z y.1
      have h1 : 0 < (W.adjMatrix ^ k) x.1 z := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) hnn1, zero_mul] at hne
        exact hne rfl
      have h2 : 0 < W.adjMatrix z y.1 := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) hnn2, mul_zero] at hne
        exact hne rfl
      have hxz : W.HasAccess x.1 z := hasAccess_of_pow_adjMatrix_pos h1
      have hzy : W.HasAccess z y.1 :=
        W.hasAccess_of_edge ((W.edge_iff z y.1).mpr (by simpa [adjMatrix_apply] using h2))
      have hyx : W.HasAccess y.1 x.1 :=
        ((communicates_def W x.1 y.1).mp ((mem_accessClass_iff W x.1 y.1).mp
          (hD.eq_accessClass x.2 ▸ y.2))).2
      have hmem : z ∈ D := by
        rw [hD.eq_accessClass x.2, mem_accessClass_iff, communicates_def]
        exact ⟨hxz, hzy.trans hyx⟩
      exact hz hmem
    have hsum_sub :
        (∑ z : D, ((W.subdigraph D).adjMatrix ^ k) x z * (W.subdigraph D).adjMatrix z y) =
          ∑ z : D, (W.adjMatrix ^ k) x.1 z.1 * W.adjMatrix z.1 y.1 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ih x z, subdigraph_adjMatrix, Matrix.submatrixClass_apply]
    let emb : D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let f : V → ℝ := fun z ↦ (W.adjMatrix ^ k) x.1 z * W.adjMatrix z y.1
    have hmap : (∑ z : D, f z.1) = ∑ z ∈ Finset.univ.map emb, f z :=
      (Finset.sum_map (Finset.univ : Finset D) emb f).symm
    rw [hsum_sub, hmap]
    refine Finset.sum_subset (s₁ := Finset.univ.map emb) (s₂ := Finset.univ) (f := f)
      (Finset.subset_univ _) fun z _ hz ↦ ?_
    exact hzero z fun hzD ↦ hz (Finset.mem_map.mpr ⟨⟨z, hzD⟩, Finset.mem_univ _, rfl⟩)

private theorem isCommunicatingClass_of_isBasicClass [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D : Set V}
    (hD : W.IsBasicClass D) :
    Matrix.IsCommunicatingClass W.adjMatrix D := by
  classical
  obtain ⟨hDacc, hDρ⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
  have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
  refine (Matrix.isCommunicatingClass_def W.adjMatrix D).mpr ⟨hDacc.nonempty, ?_, ?_⟩
  · intro x hx y hy
    have hcomm := hirr.communicates ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk1, hk⟩ := hcomm.1
      exact ⟨k, hk1, by rw [← pow_subdigraph_eq_of_isAccessClass hDacc k ⟨x, hx⟩ ⟨y, hy⟩]; exact hk⟩
    · obtain ⟨k, hk1, hk⟩ := hcomm.2
      exact ⟨k, hk1, by rw [← pow_subdigraph_eq_of_isAccessClass hDacc k ⟨y, hy⟩ ⟨x, hx⟩]; exact hk⟩
  · intro x hx k hk hcomm
    apply hk
    have hxk : W.HasAccess x k := hasAccess_of_pow_adjMatrix_pos hcomm.1.choose_spec.2
    have hkx : W.HasAccess k x := hasAccess_of_pow_adjMatrix_pos hcomm.2.choose_spec.2
    rw [hDacc.eq_accessClass hx, mem_accessClass_iff, communicates_def]
    exact ⟨hxk, hkx⟩

private theorem pow_pos_of_pos_mul_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j) (i j : ι) :
    0 < (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (hA i k) (hB k j)) Finset.univ_nonempty

private theorem pow_submatrixClass_eq_of_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {C : Set ι} [Fintype C] [DecidableEq C]
    (hclosed : ∀ x ∈ C, ∀ y : ι, 0 < A x y → y ∈ C)
    (hAnn : ∀ x y, 0 ≤ A x y) (k : ℕ) (x y : C) :
    ((Matrix.submatrixClass A C) ^ k) x y = (A ^ k) x.1 y.1 := by
  classical
  induction k generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst h; simp [pow_zero]
    · simp [pow_zero, h, Subtype.ext_iff.ne.mp h]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    have hsum :
        (∑ z : C, Matrix.submatrixClass A C x z * ((Matrix.submatrixClass A C) ^ k) z y) =
          ∑ z : C, A x.1 z.1 * (A ^ k) z.1 y.1 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Matrix.submatrixClass_apply, ih z y]
    let emb : C ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    let f : ι → ℝ := fun z ↦ A x.1 z * (A ^ k) z y.1
    have hmap : (∑ z : C, f z.1) = ∑ z ∈ Finset.univ.map emb, f z :=
      (Finset.sum_map (Finset.univ : Finset C) emb f).symm
    rw [hsum, hmap]
    refine Finset.sum_subset (s₁ := Finset.univ.map emb) (s₂ := Finset.univ) (f := f)
      (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hzC : z ∉ C := fun hzC ↦ hz (Finset.mem_map.mpr ⟨⟨z, hzC⟩, Finset.mem_univ _, rfl⟩)
    have hxz0 : A x.1 z = 0 := le_antisymm (not_lt.mp fun hpos ↦ hzC (hclosed x.1 x.2 z hpos))
      (hAnn x.1 z)
    simp [f, hxz0]

private theorem pow_pos_of_mem_hasAccess [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    {m : ℕ} {x y : V} (h : (W.powDigraph m).HasAccess x y) :
    W.HasAccess x y := by
  rw [hasAccess_def] at h
  induction h with
  | refl => exact W.hasAccess_refl x
  | @tail b c _ hbc ih =>
    have hbc_pos : 0 < (W.adjMatrix ^ m) b c := by
      have h1 : 0 < (W.powDigraph m).weight b c := (edge_iff (W.powDigraph m) b c).mp hbc
      rw [← adjMatrix_apply, powDigraph_adjMatrix] at h1
      exact h1
    exact ih.trans (hasAccess_of_pow_adjMatrix_pos hbc_pos)

private theorem hasAccess_powDigraph_of_exists_mul [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} {d q : ℕ} {x y : V} (h : 0 < (W.adjMatrix ^ (q * d)) x y) :
    (W.powDigraph d).HasAccess x y := by
  have hpow : 0 < ((W.powDigraph d).adjMatrix ^ q) x y := by
    rw [powDigraph_adjMatrix, ← pow_mul, mul_comm d q]
    exact h
  by_cases heq : x = y
  · subst heq; exact (W.powDigraph d).hasAccess_refl x
  · refine (hasAccess_matrix_iff_of_ne heq).mp ⟨q, Nat.pos_of_ne_zero fun h0 ↦ ?_, hpow⟩
    rw [h0, pow_zero, Matrix.one_apply_ne heq] at hpow
    exact lt_irrefl _ hpow

end PrivateHelpers

/-! ### 1. Strongly connected digraphs and primitivity (Example 3.3 `exm:1`) -/

section StronglyConnected

variable {V : Type*}

/-- Any finite digraph with positive spectral radius is nonempty and has nonzero adjacency matrix.
-/
theorem adjMatrix_ne_zero_of_pos_spectralRadius [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) : Nonempty V ∧ W.adjMatrix ≠ 0 := by
  classical
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hspec0 : spectrum ℂ (W.adjMatrix.map Complex.ofReal) = ∅ := by
      ext μ; simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ; exact hμ ⟨⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩, funext fun i ↦ isEmptyElim i⟩
    have h0 : W.spectralRadius = 0 := by
      rw [spectralRadius_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec0]
      simp
    linarith
  refine ⟨hne, fun h0 ↦ ?_⟩
  have hspec0 : spectrum ℂ (W.adjMatrix.map Complex.ofReal) = {0} := by
    have hmap : W.adjMatrix.map Complex.ofReal = 0 := by rw [h0]; ext i j; simp
    rw [hmap, spectrum.zero_eq]
  have hsr0 : W.spectralRadius = 0 := by
    rw [spectralRadius_def, Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec0]
    simp
  linarith

/-- A strongly connected weighted digraph on a finite vertex set with `F ≠ 0` has an
irreducible adjacency matrix. -/
theorem isIrreducible_of_isStronglyConnected [Finite V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hF : W.adjMatrix ≠ 0) :
    W.adjMatrix.IsIrreducible := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hconn' := (W.isStronglyConnected_def).mp hconn
  rw [Matrix.isIrreducible_iff_forall_hasAccess W.adjMatrix_nonneg]
  intro x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hnt : Nontrivial V
    · obtain ⟨z, hzx⟩ := exists_ne x
      exact ((hasAccess_matrix_iff_of_ne hzx.symm).mpr (hconn' x z)).trans W.adjMatrix_nonneg
        ((hasAccess_matrix_iff_of_ne hzx).mpr (hconn' z x))
    · have hxx : 0 < W.adjMatrix x x := by
        rw [not_nontrivial_iff_subsingleton] at hnt
        by_contra hle
        apply hF
        ext a b
        rw [Subsingleton.elim a x, Subsingleton.elim b x]
        exact le_antisymm (not_lt.mp hle) (W.adjMatrix_nonneg x x)
      clear hnt
      refine ⟨1, le_rfl, ?_⟩
      simpa using hxx
  · exact (hasAccess_matrix_iff_of_ne hxy).mpr (hconn' x y)

/-- A strongly connected weighted digraph of positive spectral radius has an irreducible adjacency
matrix. -/
theorem isIrreducible_of_isStronglyConnected_of_pos_spectralRadius [Fintype V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius) :
    W.adjMatrix.IsIrreducible := by
  obtain ⟨_, hF⟩ := adjMatrix_ne_zero_of_pos_spectralRadius hρ
  exact isIrreducible_of_isStronglyConnected hconn hF

/-- A strongly connected weighted digraph on a nonempty finite vertex set with `F ≠ 0` has
strictly positive spectral radius. -/
theorem spectralRadius_pos_of_isStronglyConnected [Fintype V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hF : W.adjMatrix ≠ 0) :
    0 < W.spectralRadius := by
  rw [spectralRadius_def]
  exact Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_of_isStronglyConnected hconn hF)

/-- In a strongly connected digraph, every vertex's access class is `Set.univ`. -/
theorem accessClass_eq_univ_of_isStronglyConnected {W : WeightedDigraph V}
    (hconn : W.IsStronglyConnected) (x : V) : W.accessClass x = Set.univ := by
  have hconn' := (W.isStronglyConnected_def).mp hconn
  ext y
  simp [mem_accessClass_iff, communicates_def, hconn' x y, hconn' y x]

/-- In a strongly connected digraph on a nonempty vertex set, `Set.univ` is the unique basic
access class. -/
theorem isBasicClass_iff_eq_univ_of_isStronglyConnected [Fintype V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (D : Set V) :
    W.IsBasicClass D ↔ D = Set.univ := by
  classical
  constructor
  · intro hD
    obtain ⟨x, rfl⟩ := (W.isAccessClass_def D).mp ((W.isBasicClass_def D).mp hD).1
    exact accessClass_eq_univ_of_isStronglyConnected hconn x
  · rintro rfl
    obtain ⟨x⟩ := ‹Nonempty V›
    have hacc : W.IsAccessClass Set.univ :=
      (W.isAccessClass_def Set.univ).mpr
        ⟨x, (accessClass_eq_univ_of_isStronglyConnected hconn x).symm⟩
    refine (W.isBasicClass_iff_of_fintype Set.univ).mpr ⟨hacc, ?_⟩
    exact le_antisymm (W.spectralRadius_subdigraph_le Set.univ) <| by
      let e : V ≃ (Set.univ : Set V) := (Equiv.Set.univ V).symm
      rw [spectralRadius_def, spectralRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def,
        spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
      have hspec : spectrum ℂ ((W.subdigraph Set.univ).adjMatrix.map Complex.ofReal) =
          spectrum ℂ (W.adjMatrix.map Complex.ofReal) := by
        have hmat : (W.subdigraph Set.univ).adjMatrix.map Complex.ofReal =
            (Matrix.reindexAlgEquiv ℂ ℂ e) (W.adjMatrix.map Complex.ofReal) := by
          ext i j; simp [e, Matrix.submatrix_apply]
        rw [hmat, AlgEquiv.spectrum_eq]
      rw [hspec]

/-- In a strongly connected digraph on a nonempty vertex set, `Set.univ` is the unique final
access class. -/
theorem isFinalClass_iff_eq_univ_of_isStronglyConnected [Nonempty V] {W : WeightedDigraph V}
    (hconn : W.IsStronglyConnected) (D : Set V) : W.IsFinalClass D ↔ D = Set.univ := by
  constructor
  · intro hD
    obtain ⟨x, rfl⟩ := (W.isAccessClass_def D).mp ((W.isFinalClass_def D).mp hD).1
    exact accessClass_eq_univ_of_isStronglyConnected hconn x
  · rintro rfl
    obtain ⟨x⟩ := ‹Nonempty V›
    have hacc : W.IsAccessClass Set.univ :=
      (W.isAccessClass_def Set.univ).mpr
        ⟨x, (accessClass_eq_univ_of_isStronglyConnected hconn x).symm⟩
    exact isFinalClass_iff_isFinalSet.mpr
      ⟨hacc, (W.isFinalSet_def Set.univ).mpr fun _ _ _ _ ↦ trivial⟩

/-- **Example 3.3 (`exm:1`, first part)**: every strongly connected digraph on a nonempty finite
vertex set with `F ≠ 0` is an umbrella digraph. -/
theorem IsStronglyConnected.isUmbrella [Fintype V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hF : W.adjMatrix ≠ 0) :
    W.IsUmbrella := by
  refine (W.isUmbrella_def).mpr
    ⟨spectralRadius_pos_of_isStronglyConnected hconn hF, fun D ↦ ?_⟩
  rw [isBasicClass_iff_eq_univ_of_isStronglyConnected hconn D,
    isFinalClass_iff_eq_univ_of_isStronglyConnected hconn D]

/-- Every positive power of a primitive real matrix is primitive. -/
theorem pow_isPrimitive_of_isPrimitive [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsPrimitive) {p : ℕ} (hp : 1 ≤ p) :
    (A ^ p).IsPrimitive := by
  obtain ⟨hnn, k, hk_pos, hk_all⟩ := hA
  refine ⟨fun i j ↦ pow_apply_nonneg hnn p i j, k, hk_pos, fun i j ↦ ?_⟩
  rw [← pow_mul, mul_comm p k, pow_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  clear hp
  induction m generalizing i j with
  | zero => simpa using hk_all i j
  | succ m ih =>
    rw [pow_succ]
    exact pow_pos_of_pos_mul_pos ih hk_all i j

/-- An irreducible matrix of period `1` on a nonempty finite index set is primitive. -/
theorem isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsIrreducible) (hper : A.matrixPeriod = 1) :
    A.IsPrimitive := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let s : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i₀ i₀}
  have hsub : ∀ k ∈ AddSubmonoid.closure s, k = 0 ∨ k ∈ s := by
    intro k hk
    induction hk using AddSubmonoid.closure_induction with
    | mem x hx => exact Or.inr hx
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy =>
      rcases ihx with rfl | hx
      · simpa using ihy
      · rcases ihy with rfl | hy
        · simpa using Or.inr hx
        · exact Or.inr ⟨Nat.le_add_right_of_le hx.1, pow_apply_add_pos_of_pos hA.nonneg hx.2 hy.2⟩
  obtain ⟨N₀, hN₀⟩ := Nat.exists_mem_closure_of_ge s
  have hgcd1 : Nat.setGcd s = 1 := by
    rw [← Matrix.statePeriod_def, ← Matrix.matrixPeriod_eq_statePeriod hA i₀, hper]
  choose a ha1 ha_pos using fun i : V ↦ hA.hasAccess i i₀
  choose b hb1 hb_pos using fun j : V ↦ hA.hasAccess i₀ j
  let A_max : ℕ := Finset.univ.sup a
  let B_max : ℕ := Finset.univ.sup b
  let K : ℕ := A_max + B_max + N₀ + 1
  refine ⟨hA.nonneg, K, by omega, fun i j ↦ ?_⟩
  have hai : a i ≤ A_max := Finset.le_sup (Finset.mem_univ i)
  have hbj : b j ≤ B_max := Finset.le_sup (Finset.mem_univ j)
  let mid : ℕ := K - a i - b j
  have hmid_ge : N₀ ≤ mid := by omega
  have hmid_pos : 1 ≤ mid := by omega
  have hmid_mem : mid ∈ s :=
    (hsub mid (hN₀ mid hmid_ge (by rw [hgcd1]; exact one_dvd _))).resolve_left (by omega)
  have hK : K = a i + mid + b j := by omega
  rw [hK]
  exact pow_apply_add_pos_of_pos hA.nonneg
    (pow_apply_add_pos_of_pos hA.nonneg (ha_pos i) hmid_mem.2) (hb_pos j)

/-- A real matrix on a nonempty finite index set is primitive if and only if it is irreducible and
has matrix period `1`. -/
theorem isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} :
    A.IsPrimitive ↔ A.IsIrreducible ∧ A.matrixPeriod = 1 := by
  constructor
  · intro hprim
    have hirr : A.IsIrreducible := hprim.isIrreducible
    refine ⟨hirr, ?_⟩
    obtain ⟨_, k, hk_pos, hk_all⟩ := hprim
    obtain ⟨i⟩ := ‹Nonempty V›
    obtain ⟨m, hm1, hm_pos⟩ := hirr.hasAccess i i
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, Matrix.mul_apply] at hm_pos
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
      mul_nonneg (pow_apply_nonneg hirr.nonneg m' i j) (hirr.nonneg j i)).mp hm_pos
    have hji : 0 < A j i := lt_of_le_of_ne (hirr.nonneg j i) fun h0 ↦ by
      rw [← h0, mul_zero] at hj; exact lt_irrefl _ hj
    have hk1_pos : 0 < (A ^ (k + 1)) i i := by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun l _ ↦
        mul_nonneg (pow_apply_nonneg hirr.nonneg k i l) (hirr.nonneg l i))
        ⟨j, Finset.mem_univ j, mul_pos (hk_all i j) hji⟩
    have hd1 := Matrix.statePeriod_dvd_of_pow_pos hk_pos (hk_all i i)
    have hd2 := Matrix.statePeriod_dvd_of_pow_pos (by omega : 1 ≤ k + 1) hk1_pos
    have hdvd1 : Matrix.statePeriod A i ∣ 1 := (Nat.dvd_add_right hd1).mp hd2
    rw [Matrix.matrixPeriod_eq_statePeriod hirr i]
    exact Nat.dvd_one.mp hdvd1
  · rintro ⟨hirr, hper⟩
    exact isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one hirr hper

/-- **Example 3.3 (`exm:1`, second part)**: for a strongly connected digraph `W` on a nonempty
finite vertex set with `F ≠ 0`, every positive power `W^(p)` is irreducible if and only if `F` is
primitive. -/
theorem powDigraph_isIrreducible_iff_isPrimitive [Fintype V] [DecidableEq V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hF : W.adjMatrix ≠ 0) :
    (∀ p ≥ 1, (W.powDigraph p).adjMatrix.IsIrreducible) ↔ W.adjMatrix.IsPrimitive := by
  have hirr : W.adjMatrix.IsIrreducible := isIrreducible_of_isStronglyConnected hconn hF
  constructor
  · intro hall
    rw [isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one]
    refine ⟨hirr, ?_⟩
    set d := W.adjMatrix.matrixPeriod
    have hd1 : 1 ≤ d := Matrix.one_le_matrixPeriod_of_isIrreducible hirr
    have hd_irr : (W.adjMatrix ^ d).IsIrreducible := by
      simpa [powDigraph_adjMatrix] using hall d hd1
    by_contra hne
    have hd_gt : 1 < d := lt_of_le_of_ne hd1 (Ne.symm hne)
    obtain ⟨i⟩ := ‹Nonempty V›
    obtain ⟨m, hm1, hm_pos⟩ := hirr.hasAccess i i
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ', Matrix.mul_apply] at hm_pos
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
      mul_nonneg (hirr.nonneg i j) (pow_apply_nonneg hirr.nonneg m' j i)).mp hm_pos
    have hij : 0 < W.adjMatrix i j := lt_of_le_of_ne (hirr.nonneg i j) fun h0 ↦ by
      rw [← h0, zero_mul] at hj; exact lt_irrefl _ hj
    have hfpt : Matrix.firstPassageTime W.adjMatrix i j = 1 :=
      le_antisymm (Matrix.firstPassageTime_le_of_pow_pos le_rfl (by simpa using hij))
        (Matrix.one_le_firstPassageTime (hirr.hasAccess i j))
    have hnot : ¬ ((0 : ℤ) ≡ (Matrix.firstPassageTime W.adjMatrix i j : ℤ) [ZMOD (d : ℤ)]) := by
      rw [hfpt, Int.modEq_iff_dvd]
      intro hdiv
      have hdvd1 : d ∣ 1 := Int.ofNat_dvd.mp (by simpa using hdiv)
      have := Nat.dvd_one.mp hdvd1
      omega
    obtain ⟨q, hq1, hq_pos⟩ := hd_irr.hasAccess i j
    have h0 := Matrix.pow_cyclic_eq_zero_of_not_modEq hirr i j 0 hnot q
    rw [add_zero] at h0
    rw [← pow_mul, mul_comm d q] at hq_pos
    change (W.adjMatrix ^ (q * d)) i j = 0 at h0
    linarith
  · intro hprim p hp
    rw [powDigraph_adjMatrix]
    exact (pow_isPrimitive_of_isPrimitive hprim hp).isIrreducible

end StronglyConnected

/-! ### 2. Power digraphs, periodic classes, and `W^(d)` (`exm:1` + `thr:3` item 1) -/

section PowerDigraphs

variable {V : Type*}

private theorem map_ofReal_pow_mat [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

/-- Spectral radius of a positive power digraph: `ρ(W^(d)) = ρ(W)^d` for `d > 0`. -/
theorem powDigraph_spectralRadius [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    {d : ℕ} (hd : 0 < d) :
    (W.powDigraph d).spectralRadius = W.spectralRadius ^ d := by
  by_cases hemp : IsEmpty V
  · have h0 : ∀ G : WeightedDigraph V, G.spectralRadius = 0 := fun G ↦ by
      rw [spectralRadius_def, Matrix.perronRoot_def]
      have hspec : spectrum ℂ (G.adjMatrix.map Complex.ofReal) = ∅ := by
        ext μ; simp only [Set.mem_empty_iff_false, iff_false]
        intro hμ
        exact hμ ⟨⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩, funext fun i ↦ isEmptyElim i⟩
      rw [spectralRadius_eq_of_unital, hspec]; simp
    rw [h0 (W.powDigraph d), h0 W, zero_pow hd.ne']
  · rw [not_isEmpty_iff] at hemp
    let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
    let B : Matrix V V ℂ := W.adjMatrix.map Complex.ofReal
    have hpow : (W.powDigraph d).adjMatrix.map Complex.ofReal = B ^ d := by
      rw [powDigraph_adjMatrix, map_ofReal_pow_mat]
    have hsr_eq : _root_.spectralRadius ℂ (B ^ d) = (_root_.spectralRadius ℂ B) ^ d := by
      have hmap : spectrum ℂ (B ^ d) = (· ^ d) '' spectrum ℂ B := spectrum.map_pow B d
      refine le_antisymm ?_ ?_
      · rw [spectralRadius_eq_of_unital]
        refine iSup₂_le fun μ hμ ↦ ?_
        rw [hmap] at hμ
        obtain ⟨z, hz, rfl⟩ := hμ
        have hle : (‖z‖₊ : ENNReal) ≤ _root_.spectralRadius ℂ B := by
          rw [spectralRadius_eq_of_unital]
          exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ B) ↦ (‖w‖₊ : ENNReal)) z hz
        simpa [nnNorm_pow, ENNReal.coe_pow] using pow_le_pow_left' hle d
      · obtain ⟨z, hz, hzn⟩ := spectrum.exists_nnNorm_eq_spectralRadius B
        rw [← hzn, ← ENNReal.coe_pow, ← nnNorm_pow, spectralRadius_eq_of_unital]
        refine le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ (B ^ d)) ↦ (‖w‖₊ : ENNReal)) (z ^ d) ?_
        rw [hmap]
        exact ⟨z, hz, rfl⟩
    have hofReal : ENNReal.ofReal (W.powDigraph d).spectralRadius =
        ENNReal.ofReal (W.spectralRadius ^ d) := by
      rw [ENNReal.ofReal_pow W.spectralRadius_nonneg, spectralRadius_def, spectralRadius_def,
        Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
        Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, hpow, hsr_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (W.powDigraph d).spectralRadius_nonneg
      (pow_nonneg W.spectralRadius_nonneg d)).mp hofReal

/-- Period `d_D` of the induced sub-digraph on a subset `D ⊆ V`. -/
noncomputable def classPeriod [Finite V] (W : WeightedDigraph V) (D : Set V) : ℕ := by
  classical
  have : Fintype D := Fintype.ofFinite D
  exact (W.subdigraph D).adjMatrix.matrixPeriod

theorem classPeriod_def [Finite V] (W : WeightedDigraph V) (D : Set V) :
    W.classPeriod D = by
      classical
      have : Fintype D := Fintype.ofFinite D
      exact (W.subdigraph D).adjMatrix.matrixPeriod := by rfl

theorem classPeriod_eq_matrixPeriod [Finite V] (W : WeightedDigraph V) (D : Set V)
    [Fintype D] [DecidableEq D] :
    W.classPeriod D = (W.subdigraph D).adjMatrix.matrixPeriod := by
  classical
  rw [classPeriod_def]
  convert rfl

/-- Cyclic periodic class `C_j` of an irreducible matrix `A` relative to base state `i₀`,
partitioning the index set by `firstPassageTime A i₀ x % A.matrixPeriod`. -/
def periodicClass [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (i₀ : V) (j : ℕ) : Set V :=
  {x : V | Matrix.firstPassageTime A i₀ x % A.matrixPeriod = j % A.matrixPeriod}

theorem periodicClass_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (i₀ : V) (j : ℕ) :
    periodicClass A i₀ j =
      {x : V | Matrix.firstPassageTime A i₀ x % A.matrixPeriod = j % A.matrixPeriod} := by rfl

@[simp]
theorem mem_periodicClass_iff [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (i₀ x : V)
    (j : ℕ) :
    x ∈ periodicClass A i₀ j ↔
      Matrix.firstPassageTime A i₀ x % A.matrixPeriod = j % A.matrixPeriod := by rfl

private theorem mod_eq_of_pow_pos_irred [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) {i₀ x : V} {m₁ m₂ : ℕ} (h₁ : 0 < (A ^ m₁) i₀ x)
    (h₂ : 0 < (A ^ m₂) i₀ x) : m₁ % A.matrixPeriod = m₂ % A.matrixPeriod := by
  set d := A.matrixPeriod
  have hd_eq : d = Matrix.statePeriod A i₀ := Matrix.matrixPeriod_eq_statePeriod hA i₀
  obtain ⟨b, hb1, hb⟩ := hA.hasAccess x i₀
  have hdvd₁ : d ∣ m₁ + b := hd_eq ▸
    Matrix.statePeriod_dvd_of_pow_pos (by omega) (pow_apply_add_pos_of_pos hA.nonneg h₁ hb)
  have hdvd₂ : d ∣ m₂ + b := hd_eq ▸
    Matrix.statePeriod_dvd_of_pow_pos (by omega) (pow_apply_add_pos_of_pos hA.nonneg h₂ hb)
  have hmod : (m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD (d : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨c₁, hc₁⟩ := hdvd₁
    obtain ⟨c₂, hc₂⟩ := hdvd₂
    refine ⟨(c₂ : ℤ) - (c₁ : ℤ), ?_⟩
    have hc₁' : (m₁ : ℤ) + b = d * c₁ := by exact_mod_cast hc₁
    have hc₂' : (m₂ : ℤ) + b = d * c₂ := by exact_mod_cast hc₂
    linarith
  exact_mod_cast hmod

theorem mem_periodicClass_iff_exists_pow_pos [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i₀ x : V) (j : ℕ) :
    x ∈ periodicClass A i₀ j ↔
      ∃ m : ℕ, 0 < (A ^ m) i₀ x ∧ m % A.matrixPeriod = j % A.matrixPeriod := by
  rw [mem_periodicClass_iff]
  constructor
  · intro hmod
    exact ⟨Matrix.firstPassageTime A i₀ x,
      Matrix.pow_firstPassageTime_pos (hA.hasAccess i₀ x), hmod⟩
  · rintro ⟨m, hm, hmod⟩
    have ht := Matrix.pow_firstPassageTime_pos (hA.hasAccess i₀ x)
    rw [← mod_eq_of_pow_pos_irred hA hm ht, hmod]

private theorem exists_pow_row_pos_of_isIrreducible [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i₀ : V) (j : ℕ) : ∃ x : V, 0 < (A ^ j) i₀ x := by
  induction j with
  | zero => exact ⟨i₀, by simp [pow_zero]⟩
  | succ j ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨m, hm1, hm_pos⟩ := hA.hasAccess y y
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ', Matrix.mul_apply] at hm_pos
    obtain ⟨x, _, hx⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
      mul_nonneg (hA.nonneg y z) (pow_apply_nonneg hA.nonneg m' z y)).mp hm_pos
    have hyx : 0 < A y x := lt_of_le_of_ne (hA.nonneg y x) fun h0 ↦ by
      rw [← h0, zero_mul] at hx; exact lt_irrefl _ hx
    refine ⟨x, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun z _ ↦
      mul_nonneg (pow_apply_nonneg hA.nonneg j i₀ z) (hA.nonneg z x))
      ⟨y, Finset.mem_univ y, mul_pos hy hyx⟩

theorem periodicClass_nonempty [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i₀ : V) (j : ℕ) : (periodicClass A i₀ j).Nonempty := by
  obtain ⟨x, hx⟩ := exists_pow_row_pos_of_isIrreducible hA i₀ j
  exact ⟨x, (mem_periodicClass_iff_exists_pow_pos hA i₀ x j).mpr ⟨j, hx, rfl⟩⟩

private theorem periodicClass_step [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i₀ : V) {t k : ℕ} {x y : V}
    (hx : x ∈ periodicClass A i₀ t) (hxy : 0 < (A ^ k) x y) :
    y ∈ periodicClass A i₀ (t + k) := by
  obtain ⟨m, hm, hmod⟩ := (mem_periodicClass_iff_exists_pow_pos hA i₀ x t).mp hx
  refine (mem_periodicClass_iff_exists_pow_pos hA i₀ y (t + k)).mpr
    ⟨m + k, pow_apply_add_pos_of_pos hA.nonneg hm hxy, ?_⟩
  rw [Nat.add_mod, hmod, ← Nat.add_mod]

private theorem periodicClass_pow_closed [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i₀ : V) {m : ℕ} (hm : A.matrixPeriod ∣ m) (j : ℕ)
    {x y : V} (hx : x ∈ periodicClass A i₀ j) (hxy : 0 < (A ^ m) x y) :
    y ∈ periodicClass A i₀ j := by
  have hy := periodicClass_step hA i₀ hx hxy
  rw [mem_periodicClass_iff] at hy ⊢
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hm, add_zero, Nat.mod_mod] at hy
  exact hy

private theorem submatrixClass_pow_isPrimitive [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i₀ : V) {m : ℕ} (hm0 : 0 < m) (hm : A.matrixPeriod ∣ m) (j : ℕ)
    [Fintype (periodicClass A i₀ j)] :
    (Matrix.submatrixClass (A ^ m) (periodicClass A i₀ j)).IsPrimitive := by
  classical
  let C : Set V := periodicClass A i₀ j
  have hclosed : ∀ x ∈ C, ∀ y : V, 0 < (A ^ m) x y → y ∈ C :=
    fun x hx y hxy ↦ periodicClass_pow_closed hA i₀ hm j hx hxy
  have hAm_nn : ∀ x y : V, 0 ≤ (A ^ m) x y := fun x y ↦ pow_apply_nonneg hA.nonneg m x y
  obtain ⟨z₀, hz₀⟩ := periodicClass_nonempty hA i₀ j
  let s : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) z₀ z₀}
  have hsub : ∀ k ∈ AddSubmonoid.closure s, k = 0 ∨ k ∈ s := by
    intro k hk
    induction hk using AddSubmonoid.closure_induction with
    | mem x hx => exact Or.inr hx
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy =>
      rcases ihx with rfl | hx
      · simpa using ihy
      · rcases ihy with rfl | hy
        · simpa using Or.inr hx
        · exact Or.inr ⟨Nat.le_add_right_of_le hx.1, pow_apply_add_pos_of_pos hA.nonneg hx.2 hy.2⟩
  obtain ⟨N₀, hN₀⟩ := Nat.exists_mem_closure_of_ge s
  have hgcd : Nat.setGcd s = A.matrixPeriod := by
    rw [← Matrix.statePeriod_def, ← Matrix.matrixPeriod_eq_statePeriod hA z₀]
  choose a ha1 ha_pos using fun x : C ↦ hA.hasAccess x.1 z₀
  choose b hb1 hb_pos using fun y : C ↦ hA.hasAccess z₀ y.1
  have ha_dvd : ∀ x : C, A.matrixPeriod ∣ a x := fun x ↦ by
    have hz1 : z₀ ∈ periodicClass A i₀ (j + a x) := periodicClass_step hA i₀ x.2 (ha_pos x)
    rw [mem_periodicClass_iff] at hz₀ hz1
    have hmod : (j + a x) % A.matrixPeriod = j % A.matrixPeriod := hz1.symm.trans hz₀
    have hmod_int : ((j + a x : ℕ) : ℤ) ≡ (j : ℤ) [ZMOD (A.matrixPeriod : ℤ)] := by
      change ((j + a x : ℕ) : ℤ) % (A.matrixPeriod : ℤ) = (j : ℤ) % (A.matrixPeriod : ℤ)
      exact_mod_cast hmod
    rw [Int.modEq_iff_dvd] at hmod_int
    exact Int.ofNat_dvd.mp (by simpa using hmod_int)
  have hb_dvd : ∀ y : C, A.matrixPeriod ∣ b y := fun y ↦ by
    have hy1 : y.1 ∈ periodicClass A i₀ (j + b y) := periodicClass_step hA i₀ hz₀ (hb_pos y)
    have hy2 := y.2
    rw [mem_periodicClass_iff] at hy1 hy2
    have hmod : (j + b y) % A.matrixPeriod = j % A.matrixPeriod := hy1.symm.trans hy2
    have hmod_int : ((j + b y : ℕ) : ℤ) ≡ (j : ℤ) [ZMOD (A.matrixPeriod : ℤ)] := by
      change ((j + b y : ℕ) : ℤ) % (A.matrixPeriod : ℤ) = (j : ℤ) % (A.matrixPeriod : ℤ)
      exact_mod_cast hmod
    rw [Int.modEq_iff_dvd] at hmod_int
    exact Int.ofNat_dvd.mp (by simpa using hmod_int)
  let A_max : ℕ := Finset.univ.sup a
  let B_max : ℕ := Finset.univ.sup b
  let K : ℕ := A_max + B_max + N₀ + 1
  refine ⟨fun x y ↦ hAm_nn x.1 y.1, K, by omega, fun x y ↦ ?_⟩
  rw [pow_submatrixClass_eq_of_closed hclosed hAm_nn K x y, ← pow_mul]
  have hax : a x ≤ A_max := Finset.le_sup (Finset.mem_univ x)
  have hby : b y ≤ B_max := Finset.le_sup (Finset.mem_univ y)
  have hmK_ge : A_max + B_max + N₀ + 1 ≤ m * K := by
    have h1 : K ≤ m * K := Nat.le_mul_of_pos_left K hm0
    omega
  let mid : ℕ := m * K - a x - b y
  have hmid_ge : N₀ ≤ mid := by omega
  have hmid_pos : 1 ≤ mid := by omega
  have hmid_dvd : Nat.setGcd s ∣ mid := by
    rw [hgcd]
    exact Nat.dvd_sub (Nat.dvd_sub (dvd_mul_of_dvd_left hm K) (ha_dvd x)) (hb_dvd y)
  have hmid_mem : mid ∈ s := (hsub mid (hN₀ mid hmid_ge hmid_dvd)).resolve_left (by omega)
  have hmK : m * K = a x + mid + b y := by omega
  rw [hmK]
  exact pow_apply_add_pos_of_pos hA.nonneg
    (pow_apply_add_pos_of_pos hA.nonneg (ha_pos x) hmid_mem.2) (hb_pos y)

private theorem submatrixClass_pow_perronRoot [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) (i₀ : V) {m : ℕ} (hm0 : 0 < m) (hm : A.matrixPeriod ∣ m) (j : ℕ)
    [Fintype (periodicClass A i₀ j)] :
    Matrix.perronRoot (Matrix.submatrixClass (A ^ m) (periodicClass A i₀ j)) =
      A.perronRoot ^ m := by
  classical
  have : Nonempty V := ⟨i₀⟩
  let C : Set V := periodicClass A i₀ j
  have hirr : (Matrix.submatrixClass (A ^ m) C).IsIrreducible :=
    (submatrixClass_pow_isPrimitive hA i₀ hm0 hm j).isIrreducible
  obtain ⟨r, hr, hr_eq, v, _, hv, _, hAv, _, _⟩ := hA.exists_normalized_perron_eigenvectors
  have hpow_v : ∀ k : ℕ, (A ^ k) *ᵥ v = (r ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ',
        mul_comm r]
  have hAm_v : (A ^ m) *ᵥ v = (r ^ m) • v := hpow_v m
  have hsub_v : Matrix.submatrixClass (A ^ m) C *ᵥ (fun x : C ↦ v x.1) =
      (r ^ m) • (fun x : C ↦ v x.1) := by
    ext x
    have hx := congrFun hAm_v x.1
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrixClass_apply, Pi.smul_apply,
      smul_eq_mul] at hx ⊢
    let emb : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let f : V → ℝ := fun y ↦ (A ^ m) x.1 y * v y
    have hmap : (∑ y : C, f y.1) = ∑ y ∈ Finset.univ.map emb, f y :=
      (Finset.sum_map (Finset.univ : Finset C) emb f).symm
    rw [hmap]
    refine (Finset.sum_subset (s₁ := Finset.univ.map emb) (s₂ := Finset.univ) (f := f)
      (Finset.subset_univ _) fun y _ hy ↦ ?_).trans hx
    have hyC : y ∉ C := fun hyC ↦ hy (Finset.mem_map.mpr ⟨⟨y, hyC⟩, Finset.mem_univ _, rfl⟩)
    have hxy0 : (A ^ m) x.1 y = 0 :=
      le_antisymm (not_lt.mp fun hpos ↦ hyC (periodicClass_pow_closed hA i₀ hm j x.2 hpos))
        (pow_apply_nonneg hA.nonneg m x.1 y)
    simp [f, hxy0]
  have : Nonempty C := ⟨⟨(periodicClass_nonempty hA i₀ j).some,
    (periodicClass_nonempty hA i₀ j).some_mem⟩⟩
  rw [← hr_eq]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (pow_nonneg hr.le m)
    (fun x ↦ hv x.1) hsub_v

/-- Periodic cyclic class `C_{D, j}` of a basic access class `D` relative to base vertex `x₀ ∈ D`.
-/
def basicClassPeriodicClass [Fintype V] (W : WeightedDigraph V) (D : Set V)
    (x₀ : D) (j : ℕ) : Set V := by
  classical
  exact {y : V | ∃ hy : y ∈ D, ⟨y, hy⟩ ∈ periodicClass (W.subdigraph D).adjMatrix x₀ j}

theorem basicClassPeriodicClass_def [Fintype V] (W : WeightedDigraph V) (D : Set V)
    (x₀ : D) (j : ℕ) :
    W.basicClassPeriodicClass D x₀ j = by
      classical
      exact {y : V | ∃ hy : y ∈ D, ⟨y, hy⟩ ∈ periodicClass (W.subdigraph D).adjMatrix x₀ j} := by
  rfl

theorem mem_basicClassPeriodicClass_iff [Fintype V] {W : WeightedDigraph V} {D : Set V}
    (x₀ : D) (j : ℕ) (y : V) :
    y ∈ W.basicClassPeriodicClass D x₀ j ↔
      ∃ hy : y ∈ D,
        by classical exact ⟨y, hy⟩ ∈ periodicClass (W.subdigraph D).adjMatrix x₀ j := by
  rfl

private theorem mem_basicClassPeriodicClass_iff_of_decEq [Fintype V] {W : WeightedDigraph V}
    {D : Set V} [Fintype D] [DecidableEq D] (x₀ : D) (j : ℕ) (y : V) :
    y ∈ W.basicClassPeriodicClass D x₀ j ↔
      ∃ hy : y ∈ D, ⟨y, hy⟩ ∈ periodicClass (W.subdigraph D).adjMatrix x₀ j := by
  rw [mem_basicClassPeriodicClass_iff]
  exact exists_congr fun hy ↦ by convert Iff.rfl

private theorem basicClassPeriodicClass_congr [Fintype V] (W : WeightedDigraph V) (D : Set V)
    (x₀ : D) {j₁ j₂ : ℕ} (hj : j₁ % W.classPeriod D = j₂ % W.classPeriod D) :
    W.basicClassPeriodicClass D x₀ j₁ = W.basicClassPeriodicClass D x₀ j₂ := by
  classical
  ext y
  simp only [mem_basicClassPeriodicClass_iff_of_decEq, mem_periodicClass_iff,
    ← W.classPeriod_eq_matrixPeriod D, hj]

private theorem exists_isFinalClass_accessible [Finite V] (W : WeightedDigraph V) (x : V) :
    ∃ D : Set V, W.IsFinalClass D ∧ ∃ b ∈ D, W.HasAccess x b := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset V := (W.accessibleVertices x).toFinset
  have hS : S.Nonempty := ⟨x, Set.mem_toFinset.mpr (W.self_mem_accessibleVertices x)⟩
  obtain ⟨z, hzS, hmin⟩ := Finset.exists_min_image S
    (fun v : V ↦ (W.accessibleVertices v).toFinset.card) hS
  have hxz : W.HasAccess x z := by simpa [S] using hzS
  refine ⟨W.accessClass z, isFinalClass_iff_isFinalSet.mpr ⟨W.isAccessClass_accessClass z,
    (isFinalSet_def _ _).mpr fun a ha y hay ↦ ?_⟩, z, W.mem_accessClass_self z, hxz⟩
  have hza : W.HasAccess z a := ((communicates_def W z a).mp ((mem_accessClass_iff W z a).mp ha)).1
  have hzy : W.HasAccess z y := hza.trans hay
  have hyS : y ∈ S := Set.mem_toFinset.mpr ((W.mem_accessibleVertices_iff x y).mpr (hxz.trans hzy))
  have hsub : (W.accessibleVertices y).toFinset ⊆ (W.accessibleVertices z).toFinset := fun w hw ↦ by
    simp only [Set.mem_toFinset, mem_accessibleVertices_iff] at hw ⊢; exact hzy.trans hw
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin y hyS)
  have hzmem : z ∈ (W.accessibleVertices y).toFinset := by
    rw [heq, Set.mem_toFinset, mem_accessibleVertices_iff]; exact W.hasAccess_refl z
  rw [Set.mem_toFinset, mem_accessibleVertices_iff] at hzmem
  exact (mem_accessClass_iff W z y).mpr ((communicates_def W z y).mpr ⟨hzy, hzmem⟩)

private theorem basicClassPeriodicClass_eq_powDigraph_accessClass [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {D : Set V} [Fintype D] [DecidableEq D]
    (hD : W.IsBasicClass D) {d : ℕ} (hd : 0 < d)
    (hd_dvd : (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) (x₀ : D) {x : V} (hx : x ∈ D) :
    (W.powDigraph d).accessClass x =
      W.basicClassPeriodicClass D x₀
        (Matrix.firstPassageTime (W.subdigraph D).adjMatrix x₀ ⟨x, hx⟩) := by
  classical
  obtain ⟨hDacc, hDρ⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
  have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
  set FD := (W.subdigraph D).adjMatrix
  set j := Matrix.firstPassageTime FD x₀ ⟨x, hx⟩
  have hx_mem : ⟨x, hx⟩ ∈ periodicClass FD x₀ j := by simp [periodicClass, j]
  have hprim : (Matrix.submatrixClass (FD ^ d) (periodicClass FD x₀ j)).IsPrimitive :=
    submatrixClass_pow_isPrimitive hirr x₀ hd hd_dvd j
  ext y
  rw [mem_accessClass_iff, communicates_def, mem_basicClassPeriodicClass_iff]
  constructor
  · rintro ⟨hxy, hyx⟩
    have hy_acc : W.HasAccess x y ∧ W.HasAccess y x :=
      ⟨pow_pos_of_mem_hasAccess hxy, pow_pos_of_mem_hasAccess hyx⟩
    have hyD : y ∈ D := by
      rw [hDacc.eq_accessClass hx, mem_accessClass_iff, communicates_def]; exact hy_acc
    refine ⟨hyD, ?_⟩
    obtain ⟨k, hk⟩ := pow_adjMatrix_pos_of_hasAccess hxy
    have hk' : 0 < ((W.adjMatrix ^ d) ^ k) x y := by
      simpa [powDigraph_adjMatrix] using hk
    rw [← pow_mul, ← pow_subdigraph_eq_of_isAccessClass hDacc (d * k) ⟨x, hx⟩ ⟨y, hyD⟩] at hk'
    have hper := periodicClass_pow_closed hirr x₀ (dvd_mul_of_dvd_left hd_dvd k) j hx_mem hk'
    convert hper
  · rintro ⟨hyD, hy_per⟩
    have hy_per' : ⟨y, hyD⟩ ∈ periodicClass FD x₀ j := by convert hy_per
    have hsub_conn : ∀ a b : periodicClass FD x₀ j,
        (W.powDigraph d).HasAccess a.1 b.1 := fun a b ↦ by
      obtain ⟨k, hk1, hk_pos⟩ := hprim.isIrreducible.hasAccess a b
      rw [pow_submatrixClass_eq_of_closed
        (fun u hu v huv ↦ periodicClass_pow_closed hirr x₀ hd_dvd j hu huv)
        (fun u v ↦ pow_apply_nonneg hirr.nonneg d u v) k a b,
        ← pow_mul, pow_subdigraph_eq_of_isAccessClass hDacc (d * k) a.1 b.1,
        mul_comm d k] at hk_pos
      exact hasAccess_powDigraph_of_exists_mul hk_pos
    exact ⟨hsub_conn ⟨⟨x, hx⟩, hx_mem⟩ ⟨⟨y, hyD⟩, hy_per'⟩,
      hsub_conn ⟨⟨y, hyD⟩, hy_per'⟩ ⟨⟨x, hx⟩, hx_mem⟩⟩

private theorem spectrum_reindex_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix m m ℝ) (e : n ≃ m)
    (he : ∀ i j : n, A i j = B (e i) (e j)) :
    spectrum ℂ (A.map Complex.ofReal) = spectrum ℂ (B.map Complex.ofReal) := by
  have hmat : A.map Complex.ofReal =
      (Matrix.reindexAlgEquiv ℂ ℂ e.symm) (B.map Complex.ofReal) := by
    ext i j; simp [he i j]
  rw [hmat, AlgEquiv.spectrum_eq]

private theorem isPrimitive_reindex {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m m ℝ} (e : n ≃ m)
    (he : ∀ i j : n, A i j = B (e i) (e j)) (hB : B.IsPrimitive) : A.IsPrimitive := by
  obtain ⟨hnn, k, hk_pos, hk_all⟩ := hB
  have hmat : A = B.reindex e.symm e.symm := by
    ext i j; simp [he i j]
  have hpow : A ^ k = (B ^ k).reindex e.symm e.symm := by
    rw [hmat]
    clear hk_all hk_pos
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      exact Fintype.sum_equiv e (fun x ↦ (B ^ k) (e i) (e x) * B (e x) (e j))
        (fun y ↦ (B ^ k) (e i) y * B y (e j)) fun _ ↦ rfl
  refine ⟨fun i j ↦ by rw [he i j]; exact hnn _ _, k, hk_pos, fun i j ↦ ?_⟩
  rw [hpow]
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using hk_all (e i) (e j)

/-- **Theorem 3.6 (`thr:3`, item 1, basic classes)**: for any `W` with `0 < ρ(W)` and any common
positive multiple `d` of the periods of its basic classes, the basic classes of `W^(d)` are
precisely the cyclic periodic classes `C_{D, j}` of the basic classes `D` of `W`. -/
theorem powDigraph_isBasicClass_iff [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    (C : Set V) :
    (W.powDigraph d).IsBasicClass C ↔
      ∃ (D : Set V) (_ : W.IsBasicClass D) (x₀ : D) (j : Fin (W.classPeriod D)),
        C = W.basicClassPeriodicClass D x₀ j.val := by
  classical
  have hW_pow_ρ : (W.powDigraph d).spectralRadius = W.spectralRadius ^ d :=
    powDigraph_spectralRadius W hd
  constructor
  · intro hC
    obtain ⟨hCacc, hCρ⟩ := ((W.powDigraph d).isBasicClass_iff_of_fintype C).mp hC
    obtain ⟨x, hxC⟩ := hCacc.nonempty
    let D : Set V := W.accessClass x
    have hDacc : W.IsAccessClass D := W.isAccessClass_accessClass x
    have hC_sub_D : C ⊆ D := fun y hy ↦ by
      have hy_acc : (W.powDigraph d).Communicates x y :=
        (mem_accessClass_iff (W.powDigraph d) x y).mp (hCacc.eq_accessClass hxC ▸ hy)
      rw [communicates_def] at hy_acc
      rw [mem_accessClass_iff, communicates_def]
      exact ⟨pow_pos_of_mem_hasAccess hy_acc.1, pow_pos_of_mem_hasAccess hy_acc.2⟩
    let S : Set D := {u : D | u.1 ∈ C}
    let e : C ≃ S :=
      ⟨fun u ↦ ⟨⟨u.1, hC_sub_D u.2⟩, u.2⟩, fun u ↦ ⟨u.1.1, u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hspec_C :
        spectrum ℂ (((W.powDigraph d).subdigraph C).adjMatrix.map Complex.ofReal) =
          spectrum ℂ ((Matrix.submatrixClass ((W.subdigraph D).adjMatrix ^ d) S).map
            Complex.ofReal) := by
      refine spectrum_reindex_eq _ _ e fun a b ↦ ?_
      rw [subdigraph_adjMatrix (W.powDigraph d) C, Matrix.submatrixClass_apply,
        powDigraph_adjMatrix, Matrix.submatrixClass_apply]
      exact (pow_subdigraph_eq_of_isAccessClass hDacc d (e a).1 (e b).1).symm
    have hC_le_D : ((W.powDigraph d).subdigraph C).spectralRadius ≤
        (W.subdigraph D).spectralRadius ^ d := by
      have h1 : ((W.powDigraph d).subdigraph C).spectralRadius =
          Matrix.perronRoot (Matrix.submatrixClass ((W.subdigraph D).adjMatrix ^ d) S) := by
        rw [spectralRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def,
          spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec_C]
      have h2 : Matrix.perronRoot (Matrix.submatrixClass ((W.subdigraph D).adjMatrix ^ d) S) ≤
          Matrix.perronRoot ((W.subdigraph D).adjMatrix ^ d) :=
        Matrix.perronRoot_submatrixClass_le
          (fun u v ↦ pow_apply_nonneg (W.subdigraph D).adjMatrix_nonneg d u v) S
      have h3 : Matrix.perronRoot ((W.subdigraph D).adjMatrix ^ d) =
          (W.subdigraph D).spectralRadius ^ d := by
        rw [← powDigraph_adjMatrix (W.subdigraph D) d, ← spectralRadius_def]
        exact powDigraph_spectralRadius (W.subdigraph D) hd
      linarith
    have hDρ : (W.subdigraph D).spectralRadius = W.spectralRadius := by
      refine le_antisymm (W.spectralRadius_subdigraph_le D) ?_
      have hpow_le : W.spectralRadius ^ d ≤ (W.subdigraph D).spectralRadius ^ d := by
        rw [← hW_pow_ρ, ← hCρ]; exact hC_le_D
      by_contra hlt; push Not at hlt
      exact not_lt.mpr hpow_le
        (pow_lt_pow_left₀ hlt (W.subdigraph D).spectralRadius_nonneg hd.ne')
    have hD : W.IsBasicClass D := (W.isBasicClass_iff_of_fintype D).mpr ⟨hDacc, hDρ⟩
    have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
      isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
    let x₀ : D := ⟨x, W.mem_accessClass_self x⟩
    have : Nonempty D := ⟨x₀⟩
    have hdD : (W.subdigraph D).adjMatrix.matrixPeriod ∣ d := hd_dvd D hD
    have hper_pos : 0 < W.classPeriod D := by
      rw [W.classPeriod_eq_matrixPeriod D]
      exact Matrix.one_le_matrixPeriod_of_isIrreducible hirr
    let jNat : ℕ := Matrix.firstPassageTime (W.subdigraph D).adjMatrix x₀ x₀ % W.classPeriod D
    refine ⟨D, hD, x₀, ⟨jNat, Nat.mod_lt _ hper_pos⟩, ?_⟩
    rw [hCacc.eq_accessClass hxC,
      basicClassPeriodicClass_eq_powDigraph_accessClass hρ hD hd hdD x₀ x₀.2]
    refine basicClassPeriodicClass_congr W D x₀ ?_
    simp [jNat]
  · rintro ⟨D, hD, x₀, j, rfl⟩
    have : Nonempty D := ⟨x₀⟩
    obtain ⟨hDacc, hDρ⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
    have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
      isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
    have hdD : (W.subdigraph D).adjMatrix.matrixPeriod ∣ d := hd_dvd D hD
    set FD := (W.subdigraph D).adjMatrix
    set P : Set D := periodicClass FD x₀ j.val
    obtain ⟨y₀, hy₀⟩ := periodicClass_nonempty hirr x₀ j.val
    have hC_eq_acc : W.basicClassPeriodicClass D x₀ j.val = (W.powDigraph d).accessClass y₀.1 := by
      rw [basicClassPeriodicClass_eq_powDigraph_accessClass hρ hD hd hdD x₀ y₀.2]
      refine basicClassPeriodicClass_congr W D x₀ ?_
      have hy_mod : Matrix.firstPassageTime FD x₀ y₀ % FD.matrixPeriod = j.val % FD.matrixPeriod :=
        (mem_periodicClass_iff FD x₀ y₀ j.val).mp hy₀
      rw [← W.classPeriod_eq_matrixPeriod D] at hy_mod
      exact hy_mod.symm
    have hacc_C : (W.powDigraph d).IsAccessClass (W.basicClassPeriodicClass D x₀ j.val) :=
      ((W.powDigraph d).isAccessClass_def _).mpr ⟨y₀.1, hC_eq_acc⟩
    refine ((W.powDigraph d).isBasicClass_iff_of_fintype _).mpr ⟨hacc_C, ?_⟩
    let e : (W.basicClassPeriodicClass D x₀ j.val) ≃ P :=
      ⟨fun u ↦ ⟨⟨u.1, ((mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u.1).mp u.2).choose⟩,
          ((mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u.1).mp u.2).choose_spec⟩,
       fun u ↦ ⟨u.1.1, (mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u.1.1).mpr
          ⟨u.1.2, u.2⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hspec :
        spectrum ℂ (((W.powDigraph d).subdigraph
          (W.basicClassPeriodicClass D x₀ j.val)).adjMatrix.map Complex.ofReal) =
          spectrum ℂ ((Matrix.submatrixClass (FD ^ d) P).map Complex.ofReal) := by
      refine spectrum_reindex_eq _ _ e fun a b ↦ ?_
      rw [subdigraph_adjMatrix (W.powDigraph d) _, Matrix.submatrixClass_apply,
        powDigraph_adjMatrix, Matrix.submatrixClass_apply]
      exact (pow_subdigraph_eq_of_isAccessClass hDacc d (e a).1 (e b).1).symm
    have hsr_eq :
        ((W.powDigraph d).subdigraph (W.basicClassPeriodicClass D x₀ j.val)).spectralRadius =
          Matrix.perronRoot (Matrix.submatrixClass (FD ^ d) P) := by
      rw [spectralRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def,
        spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
    rw [hsr_eq, submatrixClass_pow_perronRoot hirr x₀ hd hdD j.val, hW_pow_ρ,
      ← spectralRadius_def, hDρ]

/-- **Theorem 3.6 (`thr:3`, item 1, aperiodicity)**: every basic class of `W^(d)` is aperiodic when
`d` is a positive common multiple of the basic-class periods of `W`. -/
theorem powDigraph_isAperiodicClass_of_isBasicClass [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d)
    {C : Set V} (hC : (W.powDigraph d).IsBasicClass C) :
    (W.powDigraph d).IsAperiodicClass C := by
  classical
  obtain ⟨D, hD, x₀, j, rfl⟩ := (powDigraph_isBasicClass_iff hρ hd hd_dvd C).mp hC
  obtain ⟨hDacc, hDρ⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
  have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
  have hdD : (W.subdigraph D).adjMatrix.matrixPeriod ∣ d := hd_dvd D hD
  set FD := (W.subdigraph D).adjMatrix
  set P : Set D := periodicClass FD x₀ j.val
  let e : (W.basicClassPeriodicClass D x₀ j.val) ≃ P :=
    ⟨fun u ↦ ⟨⟨u.1, ((mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u.1).mp u.2).choose⟩,
        ((mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u.1).mp u.2).choose_spec⟩,
     fun u ↦ ⟨u.1.1, (mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u.1.1).mpr
        ⟨u.1.2, u.2⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hprimP : (Matrix.submatrixClass (FD ^ d) P).IsPrimitive :=
    submatrixClass_pow_isPrimitive hirr x₀ hd hdD j.val
  have hprimC : ((W.powDigraph d).subdigraph
      (W.basicClassPeriodicClass D x₀ j.val)).adjMatrix.IsPrimitive := by
    refine isPrimitive_reindex e (fun a b ↦ ?_) hprimP
    rw [subdigraph_adjMatrix (W.powDigraph d) _, Matrix.submatrixClass_apply,
      powDigraph_adjMatrix, Matrix.submatrixClass_apply]
    exact (pow_subdigraph_eq_of_isAccessClass hDacc d (e a).1 (e b).1).symm
  have hCacc := ((W.powDigraph d).isBasicClass_def _).mp hC |>.1
  exact ((W.powDigraph d).isAperiodicClass_iff_of_fintype _).mpr ⟨hCacc, hprimC⟩

/-- **Theorem 3.6 (`thr:3`, item 1, augmented umbrella)**: if `W` is an augmented umbrella and `d`
is a positive common multiple of its basic-class periods, then `W^(d)` is an augmented umbrella. -/
theorem powDigraph_isAugmentedUmbrella [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) :
    (W.powDigraph d).IsAugmentedUmbrella := by
  classical
  obtain ⟨hρ, haug_cls⟩ := (W.isAugmentedUmbrella_def).mp haug
  rw [(W.powDigraph d).isAugmentedUmbrella_def]
  refine ⟨by rw [powDigraph_spectralRadius W hd]; exact pow_pos hρ d, fun C₁ C₂ hC₁ hC₂ hacc ↦ ?_⟩
  obtain ⟨D₁, hD₁, x₁, j₁, rfl⟩ := (powDigraph_isBasicClass_iff hρ hd hd_dvd C₁).mp hC₁
  obtain ⟨D₂, hD₂, x₂, j₂, rfl⟩ := (powDigraph_isBasicClass_iff hρ hd hd_dvd C₂).mp hC₂
  rw [classAccess_def] at hacc
  obtain ⟨u, hu, v, hv, huv⟩ := hacc
  have huD₁ : u ∈ D₁ := ((mem_basicClassPeriodicClass_iff_of_decEq x₁ j₁.val u).mp hu).choose
  have hvD₂ : v ∈ D₂ := ((mem_basicClassPeriodicClass_iff_of_decEq x₂ j₂.val v).mp hv).choose
  have hD₁₂ : D₁ = D₂ := haug_cls D₁ D₂ hD₁ hD₂
    ((W.classAccess_def D₁ D₂).mpr ⟨u, huD₁, v, hvD₂, pow_pos_of_mem_hasAccess huv⟩)
  subst hD₁₂
  obtain ⟨hDacc, hDρ⟩ := (W.isBasicClass_iff_of_fintype D₁).mp hD₁
  have hirr : (W.subdigraph D₁).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
  have hdD : (W.subdigraph D₁).adjMatrix.matrixPeriod ∣ d := hd_dvd D₁ hD₁
  obtain ⟨k, hk⟩ := pow_adjMatrix_pos_of_hasAccess huv
  have hk' : 0 < ((W.adjMatrix ^ d) ^ k) u v := by simpa [powDigraph_adjMatrix] using hk
  rw [← pow_mul, ← pow_subdigraph_eq_of_isAccessClass hDacc (d * k) ⟨u, huD₁⟩ ⟨v, hvD₂⟩] at hk'
  have hu_per : ⟨u, huD₁⟩ ∈ periodicClass (W.subdigraph D₁).adjMatrix x₁ j₁.val :=
    ((mem_basicClassPeriodicClass_iff_of_decEq x₁ j₁.val u).mp hu).choose_spec
  have hv_per : ⟨v, hvD₂⟩ ∈ periodicClass (W.subdigraph D₁).adjMatrix x₁ j₁.val :=
    periodicClass_pow_closed hirr x₁ (dvd_mul_of_dvd_left hdD k) j₁.val hu_per hk'
  have hvC₁ : v ∈ W.basicClassPeriodicClass D₁ x₁ j₁.val :=
    (mem_basicClassPeriodicClass_iff_of_decEq x₁ j₁.val v).mpr ⟨hvD₂, hv_per⟩
  have hC₁acc := ((W.powDigraph d).isBasicClass_def _).mp hC₁ |>.1
  have hC₂acc := ((W.powDigraph d).isBasicClass_def _).mp hC₂ |>.1
  exact hC₁acc.eq_of_mem_of_mem hC₂acc hvC₁ hv

/-- **Theorem 3.6 (`thr:3`, item 1, umbrella)**: if `W` is an umbrella digraph and `d` is a
positive common multiple of its basic-class periods, then `W^(d)` is an umbrella digraph. -/
theorem powDigraph_isUmbrella [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) {d : ℕ} (hd : 0 < d)
    (hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣ d) :
    (W.powDigraph d).IsUmbrella := by
  classical
  obtain ⟨hρ, hW_cls⟩ := (W.isUmbrella_def).mp hW
  rw [(W.powDigraph d).isUmbrella_def]
  refine ⟨by rw [powDigraph_spectralRadius W hd]; exact pow_pos hρ d, fun C ↦ ?_⟩
  constructor
  · intro hC
    have hCacc := ((W.powDigraph d).isBasicClass_def C).mp hC |>.1
    obtain ⟨D, hD, x₀, j, rfl⟩ := (powDigraph_isBasicClass_iff hρ hd hd_dvd C).mp hC
    have hDfin : W.IsFinalSet D := (isFinalClass_iff_isFinalSet.mp ((hW_cls D).mp hD)).2
    refine isFinalClass_iff_isFinalSet.mpr
      ⟨hCacc, ((W.powDigraph d).isFinalSet_def _).mpr fun u hu v huv ↦ ?_⟩
    have huD : u ∈ D := ((mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u).mp hu).choose
    have hvD : v ∈ D := (isFinalSet_def W D).mp hDfin u huD v (pow_pos_of_mem_hasAccess huv)
    obtain ⟨hDacc, hDρ⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
    have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
      isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
    have hdD : (W.subdigraph D).adjMatrix.matrixPeriod ∣ d := hd_dvd D hD
    obtain ⟨k, hk⟩ := pow_adjMatrix_pos_of_hasAccess huv
    have hk' : 0 < ((W.adjMatrix ^ d) ^ k) u v := by simpa [powDigraph_adjMatrix] using hk
    rw [← pow_mul, ← pow_subdigraph_eq_of_isAccessClass hDacc (d * k) ⟨u, huD⟩ ⟨v, hvD⟩] at hk'
    have hu_per : ⟨u, huD⟩ ∈ periodicClass (W.subdigraph D).adjMatrix x₀ j.val :=
      ((mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val u).mp hu).choose_spec
    have hv_per : ⟨v, hvD⟩ ∈ periodicClass (W.subdigraph D).adjMatrix x₀ j.val :=
      periodicClass_pow_closed hirr x₀ (dvd_mul_of_dvd_left hdD k) j.val hu_per hk'
    exact (mem_basicClassPeriodicClass_iff_of_decEq x₀ j.val v).mpr ⟨hvD, hv_per⟩
  · intro hCfin
    obtain ⟨hCacc, hCset⟩ := isFinalClass_iff_isFinalSet.mp hCfin
    obtain ⟨x, hxC⟩ := hCacc.nonempty
    obtain ⟨D, hDfin, b, hbD, hxb⟩ := exists_isFinalClass_accessible W x
    have hD : W.IsBasicClass D := (hW_cls D).mpr hDfin
    obtain ⟨hDacc, hDρ⟩ := (W.isBasicClass_iff_of_fintype D).mp hD
    have hirr : (W.subdigraph D).adjMatrix.IsIrreducible :=
      isIrreducible_subdigraph_of_pos_spectralRadius hDacc (by rw [hDρ]; exact hρ)
    obtain ⟨m, hm⟩ := pow_adjMatrix_pos_of_hasAccess hxb
    let r : ℕ := m
    have hmr : m ≤ r * d := Nat.le_mul_of_pos_right m hd
    let t : ℕ := r * d - m
    obtain ⟨v, hv⟩ := exists_pow_row_pos_of_isIrreducible hirr ⟨b, hbD⟩ t
    rw [pow_subdigraph_eq_of_isAccessClass hDacc t ⟨b, hbD⟩ v] at hv
    have hxv : 0 < (W.adjMatrix ^ (r * d)) x v.1 := by
      rw [show r * d = m + t by omega]
      exact pow_apply_add_pos_of_pos W.adjMatrix_nonneg hm hv
    have hvC : v.1 ∈ C := (isFinalSet_def _ _).mp hCset x hxC v.1
      (hasAccess_powDigraph_of_exists_mul hxv)
    have hdD : (W.subdigraph D).adjMatrix.matrixPeriod ∣ d := hd_dvd D hD
    have hC_eq : C = W.basicClassPeriodicClass D ⟨b, hbD⟩
        (Matrix.firstPassageTime (W.subdigraph D).adjMatrix ⟨b, hbD⟩ v) := by
      rw [hCacc.eq_accessClass hvC]
      exact basicClassPeriodicClass_eq_powDigraph_accessClass hρ hD hd hdD ⟨b, hbD⟩ v.2
    have : Nonempty D := ⟨⟨b, hbD⟩⟩
    have hper_pos : 0 < W.classPeriod D := by
      rw [W.classPeriod_eq_matrixPeriod D]
      exact Matrix.one_le_matrixPeriod_of_isIrreducible hirr
    let jNat : ℕ :=
      Matrix.firstPassageTime (W.subdigraph D).adjMatrix ⟨b, hbD⟩ v % W.classPeriod D
    refine (powDigraph_isBasicClass_iff hρ hd hd_dvd C).mpr
      ⟨D, hD, ⟨b, hbD⟩, ⟨jNat, Nat.mod_lt _ hper_pos⟩, ?_⟩
    rw [hC_eq]
    refine basicClassPeriodicClass_congr W D ⟨b, hbD⟩ ?_
    simp [jNat]

/-- **Example 3.3 (`exm:1`, periodic case)**: for a strongly connected digraph `W` of period
`d = W.adjMatrix.matrixPeriod`, `W^(d)` is an umbrella digraph of spectral radius `ρ(W)^d`, its
`d` periodic classes are pairwise disjoint, every periodic class is basic and aperiodic, and every
access class of `W^(d)` is both final and basic. -/
theorem powDigraph_period_isUmbrella_and_basicClasses [Fintype V] [DecidableEq V] [Nonempty V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hF : W.adjMatrix ≠ 0) (x₀ : V) :
    let d := W.adjMatrix.matrixPeriod
    0 < d ∧
      (W.powDigraph d).IsUmbrella ∧
      (W.powDigraph d).spectralRadius = W.spectralRadius ^ d ∧
      Pairwise (fun j₁ j₂ : Fin d ↦
        Disjoint (periodicClass W.adjMatrix x₀ j₁.val) (periodicClass W.adjMatrix x₀ j₂.val)) ∧
      (∀ C : Set V, (W.powDigraph d).IsBasicClass C ↔
        ∃ j : Fin d, C = periodicClass W.adjMatrix x₀ j.val) ∧
      (∀ C : Set V, (W.powDigraph d).IsBasicClass C → (W.powDigraph d).IsAperiodicClass C) ∧
      (∀ C : Set V, (W.powDigraph d).IsAccessClass C →
        (W.powDigraph d).IsFinalClass C ∧ (W.powDigraph d).IsBasicClass C) := by
  classical
  have hirr : W.adjMatrix.IsIrreducible := isIrreducible_of_isStronglyConnected hconn hF
  have hd_pos : 0 < W.adjMatrix.matrixPeriod := Matrix.one_le_matrixPeriod_of_isIrreducible hirr
  have hρ : 0 < W.spectralRadius := spectralRadius_pos_of_isStronglyConnected hconn hF
  have hW_umb : W.IsUmbrella := IsStronglyConnected.isUmbrella hconn hF
  have hD_univ : W.IsBasicClass Set.univ :=
    (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn Set.univ).mpr rfl
  obtain ⟨hUacc, hUρ⟩ := (W.isBasicClass_iff_of_fintype Set.univ).mp hD_univ
  have hirrU : (W.subdigraph Set.univ).adjMatrix.IsIrreducible :=
    isIrreducible_subdigraph_of_pos_spectralRadius hUacc (by rw [hUρ]; exact hρ)
  have he_univ : (W.subdigraph Set.univ).adjMatrix.matrixPeriod = W.adjMatrix.matrixPeriod := by
    have hcomm : Matrix.IsCommunicatingClass W.adjMatrix Set.univ :=
      isCommunicatingClass_of_isBasicClass hρ hD_univ
    rw [subdigraph_adjMatrix,
      Matrix.matrixPeriod_submatrixClass_eq_statePeriod W.adjMatrix_nonneg hcomm (Set.mem_univ x₀),
      Matrix.matrixPeriod_eq_statePeriod hirr x₀]
  have hd_dvd : ∀ D : Set V, W.IsBasicClass D →
      ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.matrixPeriod ∣
        W.adjMatrix.matrixPeriod := by
    intro D hD _ _
    have hDeq : D = Set.univ := (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn D).mp hD
    subst hDeq
    convert dvd_of_eq he_univ
  have hpow_umb : (W.powDigraph W.adjMatrix.matrixPeriod).IsUmbrella :=
    powDigraph_isUmbrella hW_umb hd_pos hd_dvd
  have hpow_sr : (W.powDigraph W.adjMatrix.matrixPeriod).spectralRadius =
      W.spectralRadius ^ W.adjMatrix.matrixPeriod :=
    powDigraph_spectralRadius W hd_pos
  have hdisj : Pairwise (fun j₁ j₂ : Fin W.adjMatrix.matrixPeriod ↦
      Disjoint (periodicClass W.adjMatrix x₀ j₁.val) (periodicClass W.adjMatrix x₀ j₂.val)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [mem_periodicClass_iff] at hy₁ hy₂
    have heq : j₁.val % W.adjMatrix.matrixPeriod = j₂.val % W.adjMatrix.matrixPeriod :=
      hy₁.symm.trans hy₂
    rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at heq
    exact hne (Fin.ext heq)
  have hper_univ : ∀ (z₀ : (Set.univ : Set V)) (k : ℕ),
      W.basicClassPeriodicClass Set.univ z₀ k = periodicClass W.adjMatrix z₀.1 k := by
    intro z₀ k
    ext y
    simp only [mem_basicClassPeriodicClass_iff_of_decEq, Set.mem_univ, exists_true_left,
      mem_periodicClass_iff]
    have hfpt : Matrix.firstPassageTime (W.subdigraph Set.univ).adjMatrix z₀ ⟨y, Set.mem_univ y⟩ =
        Matrix.firstPassageTime W.adjMatrix z₀.1 y := by
      refine le_antisymm ?_ ?_
      · refine Matrix.firstPassageTime_le_of_pow_pos
          (Matrix.one_le_firstPassageTime (hirr.hasAccess z₀.1 y)) ?_
        have hpos := Matrix.pow_firstPassageTime_pos (hirr.hasAccess z₀.1 y)
        rwa [← pow_subdigraph_eq_of_isAccessClass hUacc
          (Matrix.firstPassageTime W.adjMatrix z₀.1 y) z₀ ⟨y, Set.mem_univ y⟩] at hpos
      · refine Matrix.firstPassageTime_le_of_pow_pos
          (Matrix.one_le_firstPassageTime (hirrU.hasAccess z₀ ⟨y, Set.mem_univ y⟩)) ?_
        have hpos := Matrix.pow_firstPassageTime_pos (hirrU.hasAccess z₀ ⟨y, Set.mem_univ y⟩)
        rwa [pow_subdigraph_eq_of_isAccessClass hUacc _ z₀ ⟨y, Set.mem_univ y⟩] at hpos
    rw [hfpt, he_univ]
  have hbasic_iff : ∀ C : Set V,
      (W.powDigraph W.adjMatrix.matrixPeriod).IsBasicClass C ↔
        ∃ j : Fin W.adjMatrix.matrixPeriod, C = periodicClass W.adjMatrix x₀ j.val := by
    intro C
    rw [powDigraph_isBasicClass_iff hρ hd_pos hd_dvd C]
    constructor
    · rintro ⟨D, hD, z₀, j, rfl⟩
      have hDeq : D = Set.univ := (isBasicClass_iff_eq_univ_of_isStronglyConnected hconn D).mp hD
      subst hDeq
      rw [hper_univ z₀ j.val]
      let t := Matrix.firstPassageTime W.adjMatrix x₀ z₀.1
      let k := (t + j.val) % W.adjMatrix.matrixPeriod
      refine ⟨⟨k, Nat.mod_lt _ hd_pos⟩, ?_⟩
      have ht_pos : 0 < (W.adjMatrix ^ t) x₀ z₀.1 :=
        Matrix.pow_firstPassageTime_pos (hirr.hasAccess x₀ z₀.1)
      obtain ⟨b, hb1, hb_pos⟩ := hirr.hasAccess z₀.1 x₀
      have hdvd_tb : W.adjMatrix.matrixPeriod ∣ t + b := by
        rw [Matrix.matrixPeriod_eq_statePeriod hirr x₀]
        exact Matrix.statePeriod_dvd_of_pow_pos (by omega)
          (pow_apply_add_pos_of_pos W.adjMatrix_nonneg ht_pos hb_pos)
      ext y
      constructor
      · intro hy
        obtain ⟨m, hm_pos, hm_mod⟩ :=
          (mem_periodicClass_iff_exists_pow_pos hirr z₀.1 y j.val).mp hy
        refine (mem_periodicClass_iff_exists_pow_pos hirr x₀ y k).mpr
          ⟨t + m, pow_apply_add_pos_of_pos W.adjMatrix_nonneg ht_pos hm_pos, ?_⟩
        rw [Nat.add_mod, hm_mod, ← Nat.add_mod]
        simp [k]
      · intro hy
        obtain ⟨m, hm_pos, hm_mod⟩ :=
          (mem_periodicClass_iff_exists_pow_pos hirr x₀ y k).mp hy
        refine (mem_periodicClass_iff_exists_pow_pos hirr z₀.1 y j.val).mpr
          ⟨b + m, pow_apply_add_pos_of_pos W.adjMatrix_nonneg hb_pos hm_pos, ?_⟩
        have hmod_int : ((b + m : ℕ) : ℤ) ≡ (j.val : ℤ) [ZMOD (W.adjMatrix.matrixPeriod : ℤ)] := by
          have h1 : ((t + b : ℕ) : ℤ) ≡ 0 [ZMOD (W.adjMatrix.matrixPeriod : ℤ)] :=
            Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdvd_tb)
          have h2 : (m : ℤ) ≡ ((t + j.val : ℕ) : ℤ) [ZMOD (W.adjMatrix.matrixPeriod : ℤ)] := by
            change (m : ℤ) % _ = ((t + j.val : ℕ) : ℤ) % _
            have hm' : m % W.adjMatrix.matrixPeriod = (t + j.val) % W.adjMatrix.matrixPeriod := by
              simpa [k] using hm_mod
            exact_mod_cast hm'
          have h3 : (b : ℤ) + (m : ℤ) ≡ (b : ℤ) + ((t + j.val : ℕ) : ℤ)
              [ZMOD (W.adjMatrix.matrixPeriod : ℤ)] := h2.add_left (b : ℤ)
          have h4 : (b : ℤ) + ((t + j.val : ℕ) : ℤ) = ((t + b : ℕ) : ℤ) + (j.val : ℤ) := by
            push_cast; ring
          have h5 : ((t + b : ℕ) : ℤ) + (j.val : ℤ) ≡ 0 + (j.val : ℤ)
              [ZMOD (W.adjMatrix.matrixPeriod : ℤ)] := h1.add_right (j.val : ℤ)
          rw [h4] at h3
          simpa using h3.trans h5
        exact_mod_cast hmod_int
    · rintro ⟨j, rfl⟩
      have hper_eq : W.classPeriod Set.univ = W.adjMatrix.matrixPeriod := by
        rw [W.classPeriod_eq_matrixPeriod Set.univ, he_univ]
      refine ⟨Set.univ, hD_univ, ⟨x₀, Set.mem_univ x₀⟩, ⟨j.val, lt_of_lt_of_eq j.isLt hper_eq.symm⟩,
        ?_⟩
      exact (hper_univ ⟨x₀, Set.mem_univ x₀⟩ j.val).symm
  refine ⟨hd_pos, hpow_umb, hpow_sr, hdisj, hbasic_iff, ?_, ?_⟩
  · intro C hC
    exact powDigraph_isAperiodicClass_of_isBasicClass hρ hd_pos hd_dvd hC
  · intro C hCacc
    obtain ⟨y, hyC⟩ := hCacc.nonempty
    have hC_eq : C = (W.powDigraph W.adjMatrix.matrixPeriod).accessClass y :=
      hCacc.eq_accessClass hyC
    have hbasic_C : (W.powDigraph W.adjMatrix.matrixPeriod).IsBasicClass C := by
      rw [hC_eq, basicClassPeriodicClass_eq_powDigraph_accessClass hρ hD_univ hd_pos
        (hd_dvd Set.univ hD_univ) ⟨x₀, Set.mem_univ x₀⟩ (Set.mem_univ y),
        hper_univ ⟨x₀, Set.mem_univ x₀⟩]
      let k := Matrix.firstPassageTime (W.subdigraph Set.univ).adjMatrix
        ⟨x₀, Set.mem_univ x₀⟩ ⟨y, Set.mem_univ y⟩ % W.adjMatrix.matrixPeriod
      have hk : k < W.adjMatrix.matrixPeriod := Nat.mod_lt _ hd_pos
      refine (hbasic_iff _).mpr ⟨⟨k, hk⟩, ?_⟩
      ext z
      simp [k, mem_periodicClass_iff]
    exact ⟨((isUmbrella_def _).mp hpow_umb).2 C |>.mp hbasic_C, hbasic_C⟩

end PowerDigraphs

end WeightedDigraph

end Papers.arxiv_2410_01863
