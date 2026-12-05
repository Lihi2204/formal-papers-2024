module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Anderson, W. Riley Casper, Sam
   Fleyshman, Matt Rathbun, "Disconnected Cliques in Derangement Graphs", arXiv:2407.14155v1,
   https://arxiv.org/abs/2407.14155v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14155.DerangementGraph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.RepresentationTheory.Symmetric.Standard

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.RepresentationTheory.Irreducible

/-!
# Spectral Data and Modular Obstructions for Derangement Graphs

This module formalizes Sections 2.2 ("Eigendata and Spectral Clustering") and 2.3 ("Modular
Obstructions to Existence") of *Disconnected Cliques in Derangement Graphs* (`arXiv:2407.14155`).

## Main declarations

* `Papers.«arxiv-2407.14155».matrixRepToAlgClosure`,
  `Papers.«arxiv-2407.14155».isEigenvector_lapMatrix_of_isIrreducible_algClosure`,
  `Papers.«arxiv-2407.14155».standardRepresentation_lapMatrix_eigenvalue`: Laplacian eigenvectors
  of `derangementGraph N` from absolutely irreducible representations and the standard rep.
* `Papers.«arxiv-2407.14155».projNat`, `Papers.«arxiv-2407.14155».projNatMap`,
  `Papers.«arxiv-2407.14155».doublyBalancedSubmodule`,
  `Papers.«arxiv-2407.14155».traceTransForm`: natural projection, doubly-balanced matrices,
  and the trace-transpose form.
* `Papers.«arxiv-2407.14155».finrank_range_projNatMap_of_not_dvd`,
  `Papers.«arxiv-2407.14155».finrank_range_projNatMap_of_dvd_of_ne_two`,
  `Papers.«arxiv-2407.14155».finrank_range_projNatMap_of_char_two`,
  `Papers.«arxiv-2407.14155».finrank_range_projNatMap_le_of_dvd`,
  `Papers.«arxiv-2407.14155».not_paper_dim_projNat_formula`: dimension of
  `LinearMap.range (projNatMap F N)` across non-modular, odd-modular, and char-`2` settings,
  with explicit refutation at `ZMod 2`, `N = 4`.
* `Papers.«arxiv-2407.14155».modular_obstruction`,
  `Papers.«arxiv-2407.14155».modular_obstruction_div`,
  `Papers.«arxiv-2407.14155».exists_nonClique_deps_of_areDisconnected`: modular obstruction
  dimension bound and non-clique dependency extractor.

## Source correspondence

Compiled source `s6proof.tex` (`arXiv:2407.14155`):
* `s6proof.tex:371-396` — `matrixRepToAlgClosure`,
  `isEigenvector_lapMatrix_of_isIrreducible_algClosure`,
  `standardRepresentation_lapMatrix_eigenvalue`.
* `s6proof.tex:402-408` — `projNat`, `projNatMap`, `projNat_single`.
* `s6proof.tex:421-422, 478-503` — `doublyBalancedSubmodule`, `span_permMatrix_eq_doublyBalanced`,
  `finrank_doublyBalanced`, `traceTransForm`, `finrank_range_projNatMap_of_not_dvd`,
  `finrank_range_projNatMap_of_dvd_of_ne_two`, `finrank_range_projNatMap_of_char_two`,
  `finrank_range_projNatMap_le_of_dvd`, `not_paper_dim_projNat_formula`.
* `s6proof.tex:426-440, 506-517` — `sum_projNat_single_of_isMaximalClique`,
  `modular_obstruction`, `modular_obstruction_div`,
  `exists_nonClique_deps_of_areDisconnected`.

## Formalization notes

In `s6proof.tex:478-481` (proof at `s6proof.tex:493`), the claim
$\dim P_{\mathrm{nat}}(L^2(S_N)) = (N-1)^2 - 2N + 4$ when $\mathrm{char}(\mathbb{F}) \mid N$
omits the characteristic-$2$ correction: when $\mathrm{char}(\mathbb{F}) = 2$ and $2 \mid N$,
$R_0 - C_0 \in V \cap V^\perp$ and the true dimension is $(N-1)^2 + 3 - 2N$ ($4$ rather than
$5$ at `ZMod 2`, `N = 4`), proved alongside `not_paper_dim_projNat_formula`.
-/

public section

namespace Papers.arxiv_2407_14155

open Equiv SimpleGraph Matrix

/-- Computable decidability of adjacency in `derangementGraph N`. -/
instance instDecidableRelDerangementGraphAdj (N : ℕ) :
    DecidableRel (derangementGraph N).Adj :=
  fun σ τ ↦ decidable_of_iff (σ ≠ τ ∧ σ * τ⁻¹ ∈ derangements (Fin N)) derangementGraph_adj.symm

section LaplacianEigenfunctions

/-- Base change of a matrix representation $\pi : G \to M_r(F)$ to `AlgebraicClosure F`. -/
noncomputable def matrixRepToAlgClosure {F : Type*} [Field F] {G : Type*} [Group G] {r : ℕ}
    (π : G →* Matrix (Fin r) (Fin r) F) :
    Representation (AlgebraicClosure F) G (Fin r → AlgebraicClosure F) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((RingHom.mapMatrix (algebraMap F (AlgebraicClosure F))).toMonoidHom.comp π)

/-- Unfolding lemma for `matrixRepToAlgClosure`. -/
lemma matrixRepToAlgClosure_def {F : Type*} [Field F] {G : Type*} [Group G] {r : ℕ}
    (π : G →* Matrix (Fin r) (Fin r) F) :
    matrixRepToAlgClosure π =
      Matrix.toLinAlgEquiv'.toMonoidHom.comp
        ((RingHom.mapMatrix (algebraMap F (AlgebraicClosure F))).toMonoidHom.comp π) :=
  (rfl)

/-- Evaluation of `matrixRepToAlgClosure` at a group element $g$. -/
@[simp]
lemma matrixRepToAlgClosure_apply {F : Type*} [Field F] {G : Type*} [Group G] {r : ℕ}
    (π : G →* Matrix (Fin r) (Fin r) F) (g : G) :
    matrixRepToAlgClosure π g =
      Matrix.toLin' ((algebraMap F (AlgebraicClosure F)).mapMatrix (π g)) :=
  (rfl)

/-- Action of the Laplacian of `derangementGraph N` ($N \ge 1$) on a function on $S_N$. -/
lemma lapMatrix_derangementGraph_mulVec_apply {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (f : Equiv.Perm (Fin N) → F) (τ : Equiv.Perm (Fin N)) :
    let Δ := (derangements (Fin N)).toFinset
    ((derangementGraph N).lapMatrix F *ᵥ f) τ = (Δ.card : F) * f τ - ∑ σ ∈ Δ, f (σ * τ) := by
  intro Δ
  rw [SimpleGraph.lapMatrix_mulVec_apply, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (derangementGraph N).neighborFinset τ = Δ.image (· * τ) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm,
      derangementGraph_adj_iff_mem_derangements]
    simp only [Finset.mem_image, Set.mem_toFinset, Δ]
    exact ⟨fun h ↦ ⟨u * τ⁻¹, h, inv_mul_cancel_right u τ⟩, fun ⟨σ, hσ, h⟩ ↦ h ▸ by simpa⟩
  rw [hnb, Finset.card_image_of_injective _ (fun _ _ h ↦ mul_right_cancel h),
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_cancel h)]

/-- Matrix entries of an absolutely irreducible matrix representation of $S_N$ ($N \ge 1$) are
eigenvectors of the Laplacian of `derangementGraph N`, with explicit trace eigenvalue whenever
$\mathrm{char}(F) \nmid r$. -/
theorem isEigenvector_lapMatrix_of_isIrreducible_algClosure
    {F : Type*} [Field F] {N r : ℕ} [NeZero N]
    (π : Equiv.Perm (Fin N) →* Matrix (Fin r) (Fin r) F)
    (hirr : (matrixRepToAlgClosure π).IsIrreducible) :
    (∃ μ : F, ∀ j k : Fin r,
      (derangementGraph N).lapMatrix F *ᵥ (fun τ ↦ π τ j k) = μ • (fun τ ↦ π τ j k)) ∧
    (¬ (ringChar F ∣ r) →
      let Δ := (derangements (Fin N)).toFinset
      ∀ j k : Fin r,
        (derangementGraph N).lapMatrix F *ᵥ (fun τ ↦ π τ j k) =
          ((Δ.card : F) - (∑ σ ∈ Δ, (π σ).trace) / (r : F)) • (fun τ ↦ π τ j k)) := by
  classical
  let Δ := (derangements (Fin N)).toFinset
  let Q : Matrix (Fin r) (Fin r) F := ∑ σ ∈ Δ, π σ
  have hcomm : ∀ ω : Equiv.Perm (Fin N), π ω * Q = Q * π ω := fun ω ↦ by
    simp only [Q, Matrix.mul_sum, Matrix.sum_mul, ← map_mul]
    refine Finset.sum_bij (fun σ _ ↦ ω * σ * ω⁻¹) ?_ ?_ ?_ ?_
    · intro σ hσ; rw [Set.mem_toFinset] at hσ ⊢
      exact (Equiv.Perm.IsConj.mem_derangements_iff (isConj_iff.mpr ⟨ω, rfl⟩)).mp hσ
    · intro a₁ _ a₂ _ h
      have h1 : ω * a₁ = ω * a₂ := by simpa [mul_assoc] using congrArg (· * ω) h
      exact mul_left_cancel h1
    · intro σ hσ; refine ⟨ω⁻¹ * σ * ω, ?_, by group⟩; rw [Set.mem_toFinset] at hσ ⊢
      exact (Equiv.Perm.IsConj.mem_derangements_iff (isConj_iff.mpr ⟨ω⁻¹, by group⟩)).mp hσ
    · intro σ _; congr 1; group
  let ι : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  let QK : Matrix (Fin r) (Fin r) (AlgebraicClosure F) := ι.mapMatrix Q
  have hcommK : ∀ ω (v : Fin r → AlgebraicClosure F),
      Matrix.toLin' QK (matrixRepToAlgClosure π ω v) =
        matrixRepToAlgClosure π ω (Matrix.toLin' QK v) := fun ω v ↦ by
    rw [matrixRepToAlgClosure_apply, ← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply,
      show QK * ι.mapMatrix (π ω) = ι.mapMatrix (π ω) * QK by
        simp only [QK, ← map_mul, (hcomm ω).symm]]
  have : (matrixRepToAlgClosure π).IsIrreducible := hirr
  obtain ⟨cK, hcK⟩ :=
    Representation.IsIrreducible.exists_forall_apply_eq_smul (Matrix.toLin' QK) hcommK
  have hnt : Nontrivial (Fin r → AlgebraicClosure F) := hirr.nontrivial
  have hrpos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    subst hr0; exact false_of_nontrivial_of_subsingleton (Fin 0 → AlgebraicClosure F)
  let i₀ : Fin r := ⟨0, hrpos⟩
  have hQK_entry : ∀ j k : Fin r, QK j k = if j = k then cK else 0 := fun j k ↦ by
    simpa [Matrix.toLin'_apply, Matrix.mulVec_single, Pi.single_apply, eq_comm] using
      congrFun (hcK (Pi.single k (1 : AlgebraicClosure F))) j
  let c : F := Q i₀ i₀
  have hcK_eq : ι c = cK := by
    simpa [QK, RingHom.mapMatrix_apply, Matrix.map_apply, c] using hQK_entry i₀ i₀
  have hQ_eq : Q = c • (1 : Matrix (Fin r) (Fin r) F) := by
    ext j k; apply ι.injective; have h := hQK_entry j k; rw [← hcK_eq] at h
    simpa [QK, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, apply_ite] using h
  have hmul : ∀ j k : Fin r,
      (derangementGraph N).lapMatrix F *ᵥ (fun τ ↦ π τ j k) =
        ((Δ.card : F) - c) • (fun τ ↦ π τ j k) := fun j k ↦ by
    ext τ; rw [lapMatrix_derangementGraph_mulVec_apply]
    have hsum : ∑ σ ∈ Δ, π (σ * τ) j k = (Q * π τ) j k := by
      simp only [Q, Matrix.sum_mul, Matrix.sum_apply, map_mul]
    rw [hsum, hQ_eq, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨⟨(Δ.card : F) - c, hmul⟩, fun hnd ↦ ?_⟩
  intro Δ' j k
  have hrF : (r : F) ≠ 0 := by rw [Ne, ringChar.spec F r]; exact hnd
  have htr : ∑ σ ∈ Δ, (π σ).trace = c * (r : F) := by
    rw [← Matrix.trace_sum, ← show Q = ∑ σ ∈ Δ, π σ from rfl, hQ_eq, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hc_eq : c = (∑ σ ∈ Δ, (π σ).trace) / (r : F) := by rw [htr, mul_div_cancel_right₀ _ hrF]
  simpa only [Δ', hc_eq] using hmul j k

private def augShift {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) : Fin N := ⟨i.1 + 1, by omega⟩

private lemma augShift_ne_zero {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) :
    augShift hN i ≠ ⟨0, by omega⟩ := fun h ↦ by
  have := congrArg Fin.val h; simp only [augShift] at this; omega

private lemma augShift_injective {N : ℕ} (hN : 2 ≤ N) : Function.Injective (augShift hN) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp only [augShift] at this; omega)

private noncomputable def augVec (k : Type*) [Field k] {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1)) :
    (TauCeti.augmentationSubrepresentation k (Equiv.Perm (Fin N)) (Fin N)).toSubmodule :=
  ⟨MonoidAlgebra.single (augShift hN i) 1 - MonoidAlgebra.single ⟨0, by omega⟩ 1,
    TauCeti.single_sub_single_mem_augmentationSubrepresentation _ _⟩

private lemma augVec_coeff {k : Type*} [Field k] {N : ℕ} (hN : 2 ≤ N) (i j : Fin (N - 1)) :
    ((augVec k hN i :
        (TauCeti.augmentationSubrepresentation k (Equiv.Perm (Fin N)) (Fin N)).toSubmodule) :
      MonoidAlgebra k (Fin N)).coeff (augShift hN j) = if i = j then 1 else 0 := by
  simp [augVec, Finsupp.single_apply, (augShift_ne_zero hN j).symm, (augShift_injective hN).eq_iff]

private noncomputable def augBasis (k : Type*) [Field k] {N : ℕ} (hN : 2 ≤ N) :
    Module.Basis (Fin (N - 1)) k
      (TauCeti.augmentationSubrepresentation k (Equiv.Perm (Fin N)) (Fin N)).toSubmodule :=
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  have hind : LinearIndependent k (augVec k hN) := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have hj := congrArg (fun v :
        (TauCeti.augmentationSubrepresentation k (Equiv.Perm (Fin N)) (Fin N)).toSubmodule ↦
        (v : MonoidAlgebra k (Fin N)).coeff (augShift hN j)) hc
    simp only [Submodule.coe_sum, SetLike.val_smul, MonoidAlgebra.coeff_sum,
      ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero] at hj
    simpa [augVec_coeff] using hj
  basisOfLinearIndependentOfCardEqFinrank hind
    (by simp [TauCeti.finrank_augmentationSubrepresentation])

private lemma augBasis_apply {k : Type*} [Field k] {N : ℕ} (hN : 2 ≤ N) (j : Fin (N - 1)) :
    augBasis k hN j = augVec k hN j := by
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  rw [augBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma augBasis_repr_apply {k : Type*} [Field k] {N : ℕ} (hN : 2 ≤ N)
    (v : (TauCeti.augmentationSubrepresentation k (Equiv.Perm (Fin N)) (Fin N)).toSubmodule)
    (j : Fin (N - 1)) :
    (augBasis k hN).repr v j = (v : MonoidAlgebra k (Fin N)).coeff (augShift hN j) := by
  have hv := congrArg (fun w :
      (TauCeti.augmentationSubrepresentation k (Equiv.Perm (Fin N)) (Fin N)).toSubmodule ↦
      (w : MonoidAlgebra k (Fin N)).coeff (augShift hN j)) ((augBasis k hN).sum_repr v)
  simp only [Submodule.coe_sum, SetLike.val_smul, augBasis_apply, MonoidAlgebra.coeff_sum] at hv
  simpa [augVec_coeff] using hv

private lemma standardRep_toMatrix_entry (k : Type*) [Field k] {N : ℕ} (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin N)) (i j : Fin (N - 1)) :
    LinearMap.toMatrix (augBasis k hN) (augBasis k hN)
      (TauCeti.standardRepresentation k (Fin N) σ) i j =
      (if σ (augShift hN j) = augShift hN i then (1 : k) else 0) -
        (if σ ⟨0, by omega⟩ = augShift hN i then (1 : k) else 0) := by
  rw [LinearMap.toMatrix_apply, augBasis_repr_apply, TauCeti.coe_standardRepresentation_apply,
    augBasis_apply, augVec, map_sub, Representation.ofMulAction_single,
    Representation.ofMulAction_single, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

/-- Every matrix coefficient $\tau \mapsto \varphi(\rho(\tau) v)$ of the standard representation of
$S_N$ over `F` is a Laplacian eigenvector of `derangementGraph N` with eigenvalue
$|\Delta_N| (1 + (N - 1)^{-1})$, provided $N \ge 2$, $N = 2$ or $(N : F) \ne 0$, and
$(N - 1 : F) \ne 0$. -/
theorem standardRepresentation_lapMatrix_eigenvalue
    {F : Type*} [Field F] {N : ℕ} (hN : 2 ≤ N)
    (hNF : N = 2 ∨ (N : F) ≠ 0) (hNm1 : ((N - 1 : ℕ) : F) ≠ 0)
    (v : (TauCeti.augmentationSubrepresentation F (Equiv.Perm (Fin N)) (Fin N)).toSubmodule)
    (φ : (TauCeti.augmentationSubrepresentation F (Equiv.Perm (Fin N)) (Fin N)).toSubmodule →ₗ[F]
      F) :
    let Δ := (derangements (Fin N)).toFinset
    (derangementGraph N).lapMatrix F *ᵥ
      (fun τ ↦ φ (TauCeti.standardRepresentation F (Fin N) τ v)) =
      ((Δ.card : F) * (1 + ((N - 1 : ℕ) : F)⁻¹)) •
        (fun τ ↦ φ (TauCeti.standardRepresentation F (Fin N) τ v)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let bF := augBasis F hN; let ρF := TauCeti.standardRepresentation F (Fin N)
  let π : Equiv.Perm (Fin N) →* Matrix (Fin (N - 1)) (Fin (N - 1)) F :=
    (LinearMap.toMatrixAlgEquiv bF).toMulEquiv.toMonoidHom.comp ρF
  have hπ_apply : ∀ σ, π σ = LinearMap.toMatrix bF bF (ρF σ) := fun _ ↦ rfl
  let K := AlgebraicClosure F; let ι : F →+* K := algebraMap F K
  let bK := augBasis K hN; let ρK := TauCeti.standardRepresentation K (Fin N)
  have hmap_π : ∀ σ, ι.mapMatrix (π σ) = LinearMap.toMatrix bK bK (ρK σ) := fun σ ↦ by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hπ_apply,
      standardRep_toMatrix_entry F hN σ i j, standardRep_toMatrix_entry K hN σ i j, map_sub]
    split_ifs <;> simp
  have hirrK : (matrixRepToAlgClosure π).IsIrreducible := by
    have hNFK : Fintype.card (Fin N) = 2 ∨ (Fintype.card (Fin N) : K) ≠ 0 := by
      rcases hNF with h2 | hne
      · exact Or.inl (by simpa using h2)
      · right; rw [Fintype.card_fin, ← map_natCast ι N]
        exact fun h ↦ hne (ι.injective (h.trans (map_zero ι).symm))
    refine Representation.isIrreducible_of_linearEquiv bK.equivFun (fun σ x ↦ ?_)
      (TauCeti.isIrreducible_standardRepresentation (by simpa using hN) hNFK)
    rw [matrixRepToAlgClosure_apply, hmap_π σ, Matrix.toLin'_apply]; ext i
    rw [Module.Basis.equivFun_apply, show bK.equivFun x = ⇑(bK.repr x) from rfl,
      LinearMap.toMatrix_mulVec_repr]
  have hnd : ¬ (ringChar F ∣ N - 1) := by rw [← ringChar.spec F (N - 1)]; exact hNm1
  have heig := (isEigenvector_lapMatrix_of_isIrreducible_algClosure π hirrK).2 hnd
  let Δ := (derangements (Fin N)).toFinset
  have htr : ∀ σ ∈ Δ, (π σ).trace = (-1 : F) := fun σ hσ ↦ by
    have hσ_der : σ ∈ derangements (Fin N) := Set.mem_toFinset.mp hσ
    have htr_lin : (π σ).trace = ρF.character σ := by
      rw [hπ_apply, Representation.character, ← LinearMap.trace_eq_matrix_trace F bF (ρF σ)]
    have hchar_mul :
        (Representation.ofMulAction F (Equiv.Perm (Fin N)) (Fin N)).character σ = 0 := by
      rw [Representation.character,
        LinearMap.trace_eq_matrix_trace F (MonoidAlgebra.basis (Fin N) F)]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
        MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
        MonoidAlgebra.basis_repr, MonoidAlgebra.coeff_single]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [(mem_derangements_iff_forall_ne.mp hσ_der x).symm]
    rw [htr_lin, TauCeti.char_standardRepresentation, hchar_mul, zero_sub]
  have heig_val : ∀ j k : Fin (N - 1),
      (derangementGraph N).lapMatrix F *ᵥ (fun τ ↦ π τ j k) =
        ((Δ.card : F) * (1 + ((N - 1 : ℕ) : F)⁻¹)) • (fun τ ↦ π τ j k) := fun j k ↦ by
    have hsum_tr : ∑ σ ∈ Δ, (π σ).trace = - (Δ.card : F) := by
      simpa using Finset.sum_congr rfl htr
    have hμ : (Δ.card : F) - (∑ σ ∈ Δ, (π σ).trace) / ((N - 1 : ℕ) : F) =
        (Δ.card : F) * (1 + ((N - 1 : ℕ) : F)⁻¹) := by rw [hsum_tr, div_eq_mul_inv]; ring
    simpa only [Δ, hμ] using heig j k
  have hfun : (fun τ ↦ φ (ρF τ v)) =
      ∑ j : Fin (N - 1), ∑ k : Fin (N - 1), (φ (bF j) * bF.repr v k) • (fun τ ↦ π τ j k) := by
    ext τ
    have hact : ∀ k, ρF τ (bF k) = ∑ j : Fin (N - 1), π τ j k • bF j := fun k ↦ by
      rw [← bF.sum_repr (ρF τ (bF k))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hπ_apply, LinearMap.toMatrix_apply]
    calc φ (ρF τ v)
        = φ (ρF τ (∑ k, bF.repr v k • bF k)) := congrArg (fun z ↦ φ (ρF τ z)) (bF.sum_repr v).symm
      _ = ∑ k, bF.repr v k * φ (ρF τ (bF k)) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ k, ∑ j, bF.repr v k * (π τ j k * φ (bF j)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hact k, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul, mul_comm]
      _ = ∑ j, ∑ k, (φ (bF j) * bF.repr v k) * π τ j k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ j, ∑ k, (φ (bF j) * bF.repr v k) • (fun τ ↦ π τ j k)) τ := by
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  intro Δ'; rw [hfun]; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  dsimp only [Δ, Δ'] at heig_val ⊢; simp_rw [heig_val, Finset.smul_sum, smul_smul, mul_comm]

end LaplacianEigenfunctions

section ProjNatAndDoublyBalanced

/-- The unnormalized natural projection $P_{\mathrm{nat}}$ on $F^{S_N}$ sending $f$ to
$\tau \mapsto \sum_{\sigma \in S_N} f(\sigma)\,\mathrm{tr}(\pi_{\mathrm{nat}}(\sigma\tau^{-1}))$.
-/
def projNat {N : ℕ} {F : Type*} [Semiring F] (f : Equiv.Perm (Fin N) → F)
    (τ : Equiv.Perm (Fin N)) : F :=
  ∑ σ : Equiv.Perm (Fin N), f σ * Matrix.trace ((σ * τ⁻¹).permMatrix F)

/-- Unfolding lemma for `projNat`. -/
lemma projNat_def {N : ℕ} {F : Type*} [Semiring F] (f : Equiv.Perm (Fin N) → F) :
    projNat f = fun τ ↦
      ∑ σ : Equiv.Perm (Fin N), f σ * Matrix.trace ((σ * τ⁻¹).permMatrix F) :=
  (rfl)

/-- Pointwise evaluation of `projNat`. -/
lemma projNat_apply {N : ℕ} {F : Type*} [Semiring F] (f : Equiv.Perm (Fin N) → F)
    (τ : Equiv.Perm (Fin N)) :
    projNat f τ = ∑ σ : Equiv.Perm (Fin N), f σ * Matrix.trace ((σ * τ⁻¹).permMatrix F) :=
  (rfl)

/-- The natural projection $P_{\mathrm{nat}}$ as an $F$-linear endomorphism of $F^{S_N}$. -/
def projNatMap (F : Type*) [CommRing F] (N : ℕ) :
    (Equiv.Perm (Fin N) → F) →ₗ[F] (Equiv.Perm (Fin N) → F) where
  toFun := projNat
  map_add' f g := by ext τ; simp only [projNat_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext τ; simp only [projNat_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

/-- Evaluation of `projNatMap`. -/
@[simp]
lemma projNatMap_apply {F : Type*} [CommRing F] {N : ℕ} (f : Equiv.Perm (Fin N) → F) :
    projNatMap F N f = projNat f :=
  (rfl)

/-- The image of a point indicator `Pi.single σ (1 : F)` under `projNat` counts fixed points
`fixedPointCount σ τ`. -/
@[simp]
lemma projNat_single {N : ℕ} {F : Type*} [Semiring F] (σ τ : Equiv.Perm (Fin N)) :
    projNat (Pi.single σ (1 : F)) τ = (fixedPointCount σ τ : F) := by
  classical
  simp only [projNat_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, trace_permMatrix_mul_inv]

/-- Sum of `projNat (Pi.single σ 1)` over any maximal clique in `derangementGraph N` ($N \ge 1$)
is the constant function $N$. -/
lemma sum_projNat_single_of_isMaximalClique {F : Type*} [CommRing F] {N : ℕ} [NeZero N]
    {C : Finset (Equiv.Perm (Fin N))} (hC : IsMaximalClique (derangementGraph N) C) :
    (∑ σ ∈ C, projNat (Pi.single σ (1 : F))) = fun _ ↦ (N : F) := by
  ext τ
  rw [Finset.sum_apply]; simp only [projNat_single]
  rw [← Nat.cast_sum, sum_fixedPointCount_eq_of_isMaximalClique hC τ]

/-- The subspace of $N \times N$ matrices over `F` whose row sums and column sums all equal
some common scalar $c \in F$. -/
def doublyBalancedSubmodule (F : Type*) [Field F] (N : ℕ) :
    Submodule F (Matrix (Fin N) (Fin N) F) where
  carrier := { A | ∃ c : F, (∀ i, ∑ j, A i j = c) ∧ (∀ j, ∑ i, A i j = c) }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro A B ⟨cA, hrA, hcA⟩ ⟨cB, hrB, hcB⟩
    exact ⟨cA + cB, fun i ↦ by simp [Finset.sum_add_distrib, hrA, hrB],
      fun j ↦ by simp [Finset.sum_add_distrib, hcA, hcB]⟩
  smul_mem' := by
    rintro a A ⟨c, hr, hc⟩
    exact ⟨a * c, fun i ↦ by simp [← Finset.mul_sum, hr],
      fun j ↦ by simp [← Finset.mul_sum, hc]⟩

/-- Membership characterization for `doublyBalancedSubmodule`. -/
@[simp]
lemma mem_doublyBalancedSubmodule_iff {F : Type*} [Field F] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) F} :
    A ∈ doublyBalancedSubmodule F N ↔
      ∃ c : F, (∀ i, ∑ j, A i j = c) ∧ (∀ j, ∑ i, A i j = c) :=
  Iff.rfl

private lemma permMatrix_entry {F : Type*} [Semiring F] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    σ.permMatrix F i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma sum_row_permMatrix {F : Type*} [CommRing F] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (a : Fin N) : ∑ b : Fin N, σ.permMatrix F a b = 1 := by simp

private lemma sum_col_permMatrix {F : Type*} [CommRing F] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (b : Fin N) : ∑ a : Fin N, σ.permMatrix F a b = 1 := by
  have h : ∀ a, σ.permMatrix F a b = if a = σ⁻¹ b then 1 else 0 := fun a ↦ by
    by_cases hne : σ a = b <;> simp [hne, Equiv.eq_symm_apply, Equiv.Perm.inv_def]
  simp_rw [h]; simp

private lemma permMatrix_mem_doublyBalanced {F : Type*} [Field F] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) : σ.permMatrix F ∈ doublyBalancedSubmodule F N :=
  ⟨1, sum_row_permMatrix σ, sum_col_permMatrix σ⟩

private def swapDiffMat (F : Type*) [Field F] {N : ℕ} [NeZero N] (i j : Fin N) :
    Matrix (Fin N) (Fin N) F :=
  (Equiv.swap i j).permMatrix F - (Equiv.swap i j * Equiv.swap 0 i).permMatrix F

private lemma swapDiffMat_nz {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {i j a b : Fin N} (hi : i ≠ 0) (hj : j ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    swapDiffMat F i j a b = if a = i ∧ b = j then 1 else 0 := by
  simp only [swapDiffMat, Matrix.sub_apply, permMatrix_entry, Equiv.Perm.mul_apply]
  rcases eq_or_ne a i with rfl | hai
  · simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm, hb.symm, eq_comm]
  · simp [hai, Equiv.swap_apply_of_ne_of_ne ha hai]

private lemma sum_row_swapDiffMat {F : Type*} [Field F] {N : ℕ} [NeZero N] (i j a : Fin N) :
    ∑ b : Fin N, swapDiffMat F i j a b = 0 := by
  simp only [swapDiffMat, Matrix.sub_apply, Finset.sum_sub_distrib, sum_row_permMatrix, sub_self]

private lemma sum_col_swapDiffMat {F : Type*} [Field F] {N : ℕ} [NeZero N] (i j b : Fin N) :
    ∑ a : Fin N, swapDiffMat F i j a b = 0 := by
  simp only [swapDiffMat, Matrix.sub_apply, Finset.sum_sub_distrib, sum_col_permMatrix, sub_self]

private lemma swapDiffMat_mem_span {F : Type*} [Field F] {N : ℕ} [NeZero N] (i j : Fin N) :
    swapDiffMat F i j ∈
      Submodule.span F (Set.range (fun σ : Equiv.Perm (Fin N) ↦ σ.permMatrix F)) :=
  Submodule.sub_mem _ (Submodule.subset_span ⟨Equiv.swap i j, rfl⟩)
    (Submodule.subset_span ⟨Equiv.swap i j * Equiv.swap 0 i, rfl⟩)

private lemma sum_swapDiffMat_nz {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (c : {i : Fin N // i ≠ 0} → {j : Fin N // j ≠ 0} → F)
    {a b : Fin N} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ i : {i : Fin N // i ≠ 0}, ∑ j : {j : Fin N // j ≠ 0},
      c i j • swapDiffMat F i.1 j.1) a b = c ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨a, ha⟩, Finset.sum_eq_single ⟨b, hb⟩]
  · rw [swapDiffMat_nz ha hb ha hb]; simp
  · intro j _ hj; have hne : b ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
    rw [swapDiffMat_nz ha j.2 ha hb]; simp [hne]
  · simp
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : a ≠ i.1 := fun h ↦ hi (Subtype.ext h.symm)
    rw [swapDiffMat_nz i.2 j.2 ha hb]; simp [hne]
  · simp

private lemma matrix_eq_zero_of_row_col_sum_eq_zero {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {D : Matrix (Fin N) (Fin N) F} (hrow : ∀ a, ∑ b, D a b = 0) (hcol : ∀ b, ∑ a, D a b = 0)
    (hnz : ∀ a ≠ 0, ∀ b ≠ 0, D a b = 0) : D = 0 := by
  have ha0 : ∀ a ≠ 0, D a 0 = 0 := fun a ha ↦ by
    have h := Finset.add_sum_erase Finset.univ (fun b ↦ D a b) (Finset.mem_univ (0 : Fin N))
    rw [hrow a, Finset.sum_eq_zero fun b hb ↦ hnz a ha b (Finset.mem_erase.mp hb).1] at h
    simpa using h
  have h0b : ∀ b ≠ 0, D 0 b = 0 := fun b hb ↦ by
    have h := Finset.add_sum_erase Finset.univ (fun a ↦ D a b) (Finset.mem_univ (0 : Fin N))
    rw [hcol b, Finset.sum_eq_zero fun a ha ↦ hnz a (Finset.mem_erase.mp ha).1 b hb] at h
    simpa using h
  have h00 : D 0 0 = 0 := by
    have h := Finset.add_sum_erase Finset.univ (fun b ↦ D 0 b) (Finset.mem_univ (0 : Fin N))
    rw [hrow 0, Finset.sum_eq_zero fun b hb ↦ h0b b (Finset.mem_erase.mp hb).1] at h
    simpa using h
  ext a b; rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
  · exact h00
  · exact h0b b hb
  · exact ha0 a ha
  · exact hnz a ha b hb

private lemma doublyBalanced_eq_comb {F : Type*} [Field F] {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) F} {c : F}
    (hrow : ∀ i, ∑ j, A i j = c) (hcol : ∀ j, ∑ i, A i j = c) :
    A = c • (1 : Equiv.Perm (Fin N)).permMatrix F +
      ∑ i : {i : Fin N // i ≠ 0}, ∑ j : {j : Fin N // j ≠ 0},
        (A - c • (1 : Equiv.Perm (Fin N)).permMatrix F) i.1 j.1 • swapDiffMat F i.1 j.1 := by
  let A' := A - c • (1 : Equiv.Perm (Fin N)).permMatrix F
  let S := ∑ i : {i : Fin N // i ≠ 0}, ∑ j : {j : Fin N // j ≠ 0},
    A' i.1 j.1 • swapDiffMat F i.1 j.1
  have hS_row : ∀ a, ∑ b, S a b = 0 := fun a ↦ by
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, sum_row_swapDiffMat, mul_zero]
  have hS_col : ∀ b, ∑ a, S a b = 0 := fun b ↦ by
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, sum_col_swapDiffMat, mul_zero]
  have hD : A' - S = 0 := matrix_eq_zero_of_row_col_sum_eq_zero
    (fun a ↦ by
      simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        hrow a, ← Finset.mul_sum, sum_row_permMatrix, mul_one, sub_self, hS_row a])
    (fun b ↦ by
      simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        hcol b, ← Finset.mul_sum, sum_col_permMatrix, mul_one, sub_self, hS_col b])
    (fun a ha b hb ↦ by
      simp only [Matrix.sub_apply, sub_eq_zero]
      exact (sum_swapDiffMat_nz (fun i j ↦ A' i.1 j.1) ha hb).symm)
  exact eq_add_of_sub_eq' (sub_eq_zero.mp hD)

/-- The permutation matrices span `doublyBalancedSubmodule F N` over every field `F`. -/
theorem span_permMatrix_eq_doublyBalanced (F : Type*) [Field F] (N : ℕ) :
    Submodule.span F (Set.range (fun σ : Equiv.Perm (Fin N) ↦ σ.permMatrix F)) =
      doublyBalancedSubmodule F N := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨σ, rfl⟩; exact permMatrix_mem_doublyBalanced σ
  · intro A hA
    rcases eq_or_ne N 0 with rfl | hN
    · rw [Subsingleton.elim A ((1 : Equiv.Perm (Fin 0)).permMatrix F)]
      exact Submodule.subset_span ⟨1, rfl⟩
    · have : NeZero N := ⟨hN⟩
      obtain ⟨c, hrow, hcol⟩ := mem_doublyBalancedSubmodule_iff.mp hA
      rw [doublyBalanced_eq_comb hrow hcol]
      exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (swapDiffMat_mem_span i.1 j.1))

/-- For $N \ge 1$, `doublyBalancedSubmodule F N` has dimension $(N - 1)^2 + 1$. -/
theorem finrank_doublyBalanced {F : Type*} [Field F] {N : ℕ} [NeZero N] :
    Module.finrank F (doublyBalancedSubmodule F N) = (N - 1) ^ 2 + 1 := by
  let ι := Option ({i : Fin N // i ≠ 0} × {j : Fin N // j ≠ 0})
  let bvec : ι → doublyBalancedSubmodule F N := fun
    | none => ⟨(1 : Equiv.Perm (Fin N)).permMatrix F, permMatrix_mem_doublyBalanced 1⟩
    | some (i, j) => ⟨swapDiffMat F i.1 j.1, by
        rw [← span_permMatrix_eq_doublyBalanced]; exact swapDiffMat_mem_span i.1 j.1⟩
  have hind : LinearIndependent F bvec := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hgmat := congrArg Subtype.val hg; rw [Fintype.sum_option] at hgmat
    simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Fintype.sum_prod_type,
      ZeroMemClass.coe_zero, bvec] at hgmat
    have hc : g none = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) F ↦ ∑ k : Fin N, M 0 k) hgmat
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, sum_row_permMatrix, mul_one,
        Matrix.zero_apply, Finset.sum_const_zero] at h0
      have hswap : ∑ k : Fin N, ∑ i : {i : Fin N // i ≠ 0}, ∑ j : {j : Fin N // j ≠ 0},
          g (some (i, j)) * swapDiffMat F i.1 j.1 0 k = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, sum_row_swapDiffMat, mul_zero]
      rwa [hswap, add_zero] at h0
    rintro (_ | ⟨i₀, j₀⟩)
    · exact hc
    · have hij := congrArg (fun M : Matrix (Fin N) (Fin N) F ↦ M i₀.1 j₀.1) hgmat
      rw [hc, zero_smul, zero_add] at hij
      have hsum : (∑ i : {i : Fin N // i ≠ 0}, ∑ j : {j : Fin N // j ≠ 0},
          g (some (i, j)) • swapDiffMat F i.1 j.1) i₀.1 j₀.1 = g (some (i₀, j₀)) :=
        sum_swapDiffMat_nz (fun i j ↦ g (some (i, j))) i₀.2 j₀.2
      simpa [← hsum] using hij
  have hspan : ⊤ ≤ Submodule.span F (Set.range bvec) := fun A _ ↦ by
    obtain ⟨c, hrow, hcol⟩ := mem_doublyBalancedSubmodule_iff.mp A.2
    have hA : A = c • bvec none + ∑ i : {i : Fin N // i ≠ 0}, ∑ j : {j : Fin N // j ≠ 0},
        (A.1 - c • (1 : Equiv.Perm (Fin N)).permMatrix F) i.1 j.1 • bvec (some (i, j)) := by
      apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, bvec]
      exact doublyBalanced_eq_comb hrow hcol
    rw [hA]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span ⟨none, rfl⟩))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨some (i, j), rfl⟩))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hind hspan)]
  have hcard : Fintype.card {i : Fin N // i ≠ 0} = N - 1 := by simp [Fintype.card_subtype_compl]
  simp only [ι, Fintype.card_option, Fintype.card_prod, hcard, sq]

/-- The trace-transpose symmetric bilinear form $(A, M) \mapsto \mathrm{tr}(A M^T)$ on
$M_N(F)$. -/
def traceTransForm (F : Type*) [CommRing F] (N : ℕ) :
    LinearMap.BilinForm F (Matrix (Fin N) (Fin N) F) :=
  LinearMap.mk₂ F (fun A M ↦ Matrix.trace (A * Mᵀ))
    (fun A₁ A₂ M ↦ by simp [Matrix.add_mul, Matrix.trace_add])
    (fun c A M ↦ by simp [Matrix.trace_smul])
    (fun A M₁ M₂ ↦ by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add])
    (fun c A M ↦ by simp [Matrix.transpose_smul, Matrix.trace_smul])

/-- Evaluation of `traceTransForm`. -/
@[simp]
lemma traceTransForm_apply (F : Type*) [CommRing F] (N : ℕ) (A M : Matrix (Fin N) (Fin N) F) :
    traceTransForm F N A M = Matrix.trace (A * Mᵀ) := (rfl)

/-- Entrywise expansion of `traceTransForm`. -/
lemma traceTransForm_eq_sum {F : Type*} [CommRing F] {N : ℕ} (A M : Matrix (Fin N) (Fin N) F) :
    traceTransForm F N A M = ∑ i : Fin N, ∑ j : Fin N, A i j * M i j := by
  simp [traceTransForm_apply, Matrix.trace, Matrix.mul_apply]

/-- `traceTransForm` is symmetric. -/
theorem isSymm_traceTransForm (F : Type*) [CommRing F] (N : ℕ) :
    (traceTransForm F N).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; intro A M; simp only [traceTransForm_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `traceTransForm` is nondegenerate. -/
theorem nondegenerate_traceTransForm (F : Type*) [CommRing F] (N : ℕ) :
    (traceTransForm F N).Nondegenerate := by
  have hsep : (traceTransForm F N).SeparatingLeft := fun A hA ↦ by
    ext i j; have h := hA (Matrix.single i j (1 : F)); rw [traceTransForm_eq_sum] at h
    simpa [Matrix.single, ite_and] using h
  refine ⟨hsep, fun M hM ↦ hsep M fun A ↦ ?_⟩; rw [(isSymm_traceTransForm F N).eq]; exact hM A

/-- `traceTransForm` evaluated on permutation matrices counts fixed points. -/
lemma traceTransForm_permMatrix {F : Type*} [CommRing F] {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    traceTransForm F N (σ.permMatrix F) (τ.permMatrix F) = (fixedPointCount σ τ : F) := by
  rw [traceTransForm_apply, Matrix.transpose_permMatrix, Matrix.trace_mul_comm,
    ← Matrix.permMatrix_mul, trace_permMatrix_mul_inv]

private def evalPermMatMap (F : Type*) [Field F] (N : ℕ) :
    Matrix (Fin N) (Fin N) F →ₗ[F] (Equiv.Perm (Fin N) → F) where
  toFun A τ := traceTransForm F N A (τ.permMatrix F)
  map_add' A B := by ext τ; simp
  map_smul' c A := by ext τ; simp

private lemma evalPermMatMap_apply {F : Type*} [Field F] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) F) (τ : Equiv.Perm (Fin N)) :
    evalPermMatMap F N A τ = traceTransForm F N A (τ.permMatrix F) := rfl

private lemma range_evalPermMatMap_domRestrict_eq (F : Type*) [Field F] (N : ℕ) :
    LinearMap.range ((evalPermMatMap F N).domRestrict (doublyBalancedSubmodule F N)) =
      LinearMap.range (projNatMap F N) := by
  have hrange : ∀ M ∈ doublyBalancedSubmodule F N,
      evalPermMatMap F N M ∈ LinearMap.range (projNatMap F N) := fun M hM ↦ by
    rw [← span_permMatrix_eq_doublyBalanced] at hM
    induction hM using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨σ, rfl⟩ := hx; refine ⟨Pi.single σ 1, ?_⟩
      ext τ; rw [projNatMap_apply, projNat_single, evalPermMatMap_apply, traceTransForm_permMatrix]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  apply le_antisymm
  · rintro _ ⟨⟨A, hA⟩, rfl⟩; exact hrange A hA
  · rintro _ ⟨f, rfl⟩
    let A : Matrix (Fin N) (Fin N) F := ∑ σ : Equiv.Perm (Fin N), f σ • σ.permMatrix F
    have hA : A ∈ doublyBalancedSubmodule F N :=
      Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (permMatrix_mem_doublyBalanced σ)
    refine ⟨⟨A, hA⟩, ?_⟩; ext τ
    simp only [LinearMap.domRestrict_apply, evalPermMatMap_apply, projNatMap_apply, projNat_apply,
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, A,
      traceTransForm_apply, Matrix.transpose_permMatrix]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.trace_mul_comm _ (τ⁻¹.permMatrix F), ← Matrix.permMatrix_mul]

private lemma ker_evalPermMatMap_domRestrict_map_eq (F : Type*) [Field F] (N : ℕ) :
    (LinearMap.ker ((evalPermMatMap F N).domRestrict (doublyBalancedSubmodule F N))).map
        (doublyBalancedSubmodule F N).subtype =
      doublyBalancedSubmodule F N ⊓
        (traceTransForm F N).orthogonal (doublyBalancedSubmodule F N) := by
  ext A
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
    Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro ⟨B, hB, hker, rfl⟩; refine ⟨hB, fun M hM ↦ ?_⟩
    rw [← span_permMatrix_eq_doublyBalanced] at hM
    induction hM using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨τ, rfl⟩ := hx; rw [(isSymm_traceTransForm F N).eq]; exact congrFun hker τ
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    | smul c _ _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
  · rintro ⟨hA, hperp⟩; refine ⟨A, hA, ?_, rfl⟩; ext τ
    rw [LinearMap.domRestrict_apply, evalPermMatMap_apply, (isSymm_traceTransForm F N).eq]
    exact hperp (τ.permMatrix F) (permMatrix_mem_doublyBalanced τ)

/-- Rank-nullity relation between `LinearMap.range (projNatMap F N)` and the radical
$V \cap V^\perp$ of `traceTransForm F N` restricted to `V = doublyBalancedSubmodule F N`. -/
theorem finrank_range_projNatMap_add_finrank_inf_orthogonal (F : Type*) [Field F] (N : ℕ) :
    Module.finrank F (LinearMap.range (projNatMap F N)) +
      Module.finrank F
        (doublyBalancedSubmodule F N ⊓
          (traceTransForm F N).orthogonal (doublyBalancedSubmodule F N) :
          Submodule F (Matrix (Fin N) (Fin N) F)) =
      Module.finrank F (doublyBalancedSubmodule F N) := by
  let Φ := (evalPermMatMap F N).domRestrict (doublyBalancedSubmodule F N)
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [range_evalPermMatMap_domRestrict_eq,
    ← Submodule.finrank_map_subtype_eq (doublyBalancedSubmodule F N) Φ.ker,
    ker_evalPermMatMap_domRestrict_map_eq] at hrk
  exact hrk

/-- Dimension of `LinearMap.range (projNatMap F N)` as $\dim V - \dim(V \cap V^\perp)$. -/
theorem finrank_range_projNatMap_eq_finrank_doublyBalanced_sub (F : Type*) [Field F] (N : ℕ) :
    Module.finrank F (LinearMap.range (projNatMap F N)) =
      Module.finrank F (doublyBalancedSubmodule F N) -
        Module.finrank F
          (doublyBalancedSubmodule F N ⊓
            (traceTransForm F N).orthogonal (doublyBalancedSubmodule F N) :
            Submodule F (Matrix (Fin N) (Fin N) F)) := by
  have h := finrank_range_projNatMap_add_finrank_inf_orthogonal F N; omega

end ProjNatAndDoublyBalanced

section DimensionFormulaAndErratum

/-- Matrix with $1$'s in row `i` and $0$'s elsewhere. -/
def rowConstMat (F : Type*) [Semiring F] (N : ℕ) (i : Fin N) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun a _ ↦ if a = i then 1 else 0

/-- Matrix with $1$'s in column `j` and $0$'s elsewhere. -/
def colConstMat (F : Type*) [Semiring F] (N : ℕ) (j : Fin N) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun _ b ↦ if b = j then 1 else 0

/-- Evaluation of `rowConstMat`. -/
@[simp]
lemma rowConstMat_apply (F : Type*) [Semiring F] (N : ℕ) (i a b : Fin N) :
    rowConstMat F N i a b = if a = i then 1 else 0 := (rfl)

/-- Evaluation of `colConstMat`. -/
@[simp]
lemma colConstMat_apply (F : Type*) [Semiring F] (N : ℕ) (j a b : Fin N) :
    colConstMat F N j a b = if b = j then 1 else 0 := (rfl)

private lemma colConstMat_eq_transpose {F : Type*} [Semiring F] (N : ℕ) (j : Fin N) :
    colConstMat F N j = (rowConstMat F N j)ᵀ := rfl

private lemma traceTransForm_rowConstMat_left {F : Type*} [CommRing F] {N : ℕ}
    (i : Fin N) (A : Matrix (Fin N) (Fin N) F) :
    traceTransForm F N (rowConstMat F N i) A = ∑ j : Fin N, A i j := by
  rw [traceTransForm_eq_sum]; simp

private lemma traceTransForm_colConstMat_left {F : Type*} [CommRing F] {N : ℕ}
    (j : Fin N) (A : Matrix (Fin N) (Fin N) F) :
    traceTransForm F N (colConstMat F N j) A = ∑ i : Fin N, A i j := by
  rw [traceTransForm_eq_sum, Finset.sum_comm]; simp

private lemma rowConstMat_sub_mem_orthogonal {F : Type*} [Field F] {N : ℕ} (i₀ i : Fin N) :
    rowConstMat F N i - rowConstMat F N i₀ ∈
      (traceTransForm F N).orthogonal (doublyBalancedSubmodule F N) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro A hA
  obtain ⟨_, hrow, _⟩ := mem_doublyBalancedSubmodule_iff.mp hA
  rw [(isSymm_traceTransForm F N).eq, map_sub, LinearMap.sub_apply,
    traceTransForm_rowConstMat_left, traceTransForm_rowConstMat_left, hrow i, hrow i₀, sub_self]

private lemma colConstMat_sub_mem_orthogonal {F : Type*} [Field F] {N : ℕ} (j₀ j : Fin N) :
    colConstMat F N j - colConstMat F N j₀ ∈
      (traceTransForm F N).orthogonal (doublyBalancedSubmodule F N) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro A hA
  obtain ⟨_, _, hcol⟩ := mem_doublyBalancedSubmodule_iff.mp hA
  rw [(isSymm_traceTransForm F N).eq, map_sub, LinearMap.sub_apply,
    traceTransForm_colConstMat_left, traceTransForm_colConstMat_left, hcol j, hcol j₀, sub_self]

private lemma rowConstMat_sub_colConstMat_mem_orthogonal {F : Type*} [Field F] {N : ℕ}
    (i₀ j₀ : Fin N) :
    rowConstMat F N i₀ - colConstMat F N j₀ ∈
      (traceTransForm F N).orthogonal (doublyBalancedSubmodule F N) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro A hA
  obtain ⟨_, hrow, hcol⟩ := mem_doublyBalancedSubmodule_iff.mp hA
  rw [(isSymm_traceTransForm F N).eq, map_sub, LinearMap.sub_apply,
    traceTransForm_rowConstMat_left, traceTransForm_colConstMat_left, hrow i₀, hcol j₀, sub_self]

private def rcVec {F : Type*} [Ring F] {N : ℕ} [NeZero N]
    (a : {i : Fin N // i ≠ 0} → F) (x : Fin N) : F :=
  if hx : x = 0 then - ∑ i : {i : Fin N // i ≠ 0}, a i else a ⟨x, hx⟩

private lemma rcVec_zero {F : Type*} [Ring F] {N : ℕ} [NeZero N] (a : {i : Fin N // i ≠ 0} → F) :
    rcVec a 0 = - ∑ i : {i : Fin N // i ≠ 0}, a i := by simp [rcVec]

private lemma rcVec_ne {F : Type*} [Ring F] {N : ℕ} [NeZero N]
    (a : {i : Fin N // i ≠ 0} → F) {x : Fin N} (hx : x ≠ 0) :
    rcVec a x = a ⟨x, hx⟩ := by simp [rcVec, hx]

private lemma sum_rcVec {F : Type*} [CommRing F] {N : ℕ} [NeZero N]
    (a : {i : Fin N // i ≠ 0} → F) : ∑ x : Fin N, rcVec a x = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N)), rcVec_zero]
  have hsub : ∑ x ∈ Finset.univ.erase (0 : Fin N), rcVec a x =
      ∑ i : {i : Fin N // i ≠ 0}, a i :=
    Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
      (fun x hx ↦ rcVec_ne a (Finset.mem_erase.mp hx).1)
  rw [hsub, neg_add_cancel]

private def rcMat {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (a b : {i : Fin N // i ≠ 0} → F) : Matrix (Fin N) (Fin N) F :=
  (∑ i : {i : Fin N // i ≠ 0}, a i • (rowConstMat F N i.1 - rowConstMat F N 0)) +
    (∑ j : {j : Fin N // j ≠ 0}, b j • (colConstMat F N j.1 - colConstMat F N 0))

private lemma sum_smul_rowConstMat_sub {F : Type*} [CommRing F] {N : ℕ} [NeZero N]
    (a : {i : Fin N // i ≠ 0} → F) (x y : Fin N) :
    (∑ i : {i : Fin N // i ≠ 0}, a i • (rowConstMat F N i.1 - rowConstMat F N 0)) x y =
      rcVec a x := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, rowConstMat_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rcVec_zero, Finset.sum_neg_distrib, fun i : {i : Fin N // i ≠ 0} ↦ i.2.symm]
  · rw [rcVec_ne a hx]
    have hterm : ∀ i : {i : Fin N // i ≠ 0},
        a i * ((if x = i.1 then (1 : F) else 0) - if x = 0 then 1 else 0) =
          if i = ⟨x, hx⟩ then a ⟨x, hx⟩ else 0 := fun i ↦ by
      rcases eq_or_ne i ⟨x, hx⟩ with rfl | hne
      · simp [hx]
      · have hxi : x ≠ i.1 := fun h ↦ hne (Subtype.ext h.symm); simp [hx, hxi, hne]
    simp [hterm]

private lemma rcMat_apply {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (a b : {i : Fin N // i ≠ 0} → F) (x y : Fin N) : rcMat a b x y = rcVec a x + rcVec b y := by
  simp only [rcMat, Matrix.add_apply, colConstMat_eq_transpose, ← Matrix.transpose_sub,
    ← Matrix.transpose_smul, ← Matrix.transpose_sum, Matrix.transpose_apply,
    sum_smul_rowConstMat_sub]

private lemma sum_row_rcMat {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (a b : {i : Fin N // i ≠ 0} → F) (x : Fin N) :
    ∑ y : Fin N, rcMat a b x y = (N : F) * rcVec a x := by
  simp [rcMat_apply, Finset.sum_add_distrib, sum_rcVec]

private lemma sum_col_rcMat {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (a b : {i : Fin N // i ≠ 0} → F) (y : Fin N) :
    ∑ x : Fin N, rcMat a b x y = (N : F) * rcVec b y := by
  simp [rcMat_apply, Finset.sum_add_distrib, sum_rcVec]

private lemma finrank_orthogonal_doublyBalanced {F : Type*} [Field F] {N : ℕ} [NeZero N] :
    Module.finrank F ((traceTransForm F N).orthogonal (doublyBalancedSubmodule F N)) =
      2 * N - 2 := by
  rw [LinearMap.BilinForm.finrank_orthogonal (nondegenerate_traceTransForm F N) _,
    finrank_doublyBalanced]
  have hfin : Module.finrank F (Matrix (Fin N) (Fin N) F) = N ^ 2 := by
    simp [Module.finrank_matrix, sq]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hle : (N - 1) ^ 2 + 1 ≤ N ^ 2 := by zify [hN1]; nlinarith
  have h2N : 2 ≤ 2 * N := by omega
  rw [hfin]; zify [hN1, hle, h2N]; ring

/-- Non-modular dimension of $P_{\mathrm{nat}}(L^2(S_N))$: when $\mathrm{char}(F) \nmid N$
($N \ge 1$), $\dim \mathrm{range}(P_{\mathrm{nat}}) = (N - 1)^2 + 1$. -/
theorem finrank_range_projNatMap_of_not_dvd {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (hnd : ¬ (ringChar F ∣ N)) :
    Module.finrank F (LinearMap.range (projNatMap F N)) = (N - 1) ^ 2 + 1 := by
  have hNF : (N : F) ≠ 0 := by rw [Ne, ringChar.spec F N]; exact hnd
  let V := doublyBalancedSubmodule F N; let B := traceTransForm F N
  let ι := {i : Fin N // i ≠ 0} ⊕ {j : Fin N // j ≠ 0}
  let v : ι → Matrix (Fin N) (Fin N) F := fun
    | .inl i => rowConstMat F N i.1 - rowConstMat F N 0
    | .inr j => colConstMat F N j.1 - colConstMat F N 0
  have hsum_rc : ∀ g : ι → F,
      ∑ x : ι, g x • v x = rcMat (fun i ↦ g (.inl i)) (fun j ↦ g (.inr j)) := fun g ↦ by
    rw [Fintype.sum_sum_type]; rfl
  have hind : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [hsum_rc] at hg
    have ha : ∀ i : {i : Fin N // i ≠ 0}, g (.inl i) = 0 := fun i ↦ by
      have hrow := congrArg (fun M : Matrix (Fin N) (Fin N) F ↦ ∑ y : Fin N, M i.1 y) hg
      simp only [sum_row_rcMat, rcVec_ne _ i.2, Matrix.zero_apply, Finset.sum_const_zero] at hrow
      exact mul_eq_zero.mp hrow |>.resolve_left hNF
    have hb : ∀ j : {j : Fin N // j ≠ 0}, g (.inr j) = 0 := fun j ↦ by
      simpa [rcMat_apply, rcVec_zero, ha, rcVec_ne _ j.2] using
        congrArg (fun M : Matrix (Fin N) (Fin N) F ↦ M 0 j.1) hg
    rintro (i | j) <;> [exact ha i; exact hb j]
  have hcard_ι : Fintype.card ι = 2 * N - 2 := by
    have hsub : Fintype.card {i : Fin N // i ≠ 0} = N - 1 := by simp [Fintype.card_subtype_compl]
    simp only [ι, Fintype.card_sum, hsub]; omega
  have hspan_Vperp : Submodule.span F (Set.range v) = B.orthogonal V := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i | j, rfl⟩ <;>
        [exact rowConstMat_sub_mem_orthogonal 0 i.1; exact colConstMat_sub_mem_orthogonal 0 j.1]
    · rw [finrank_span_eq_card hind, hcard_ι, finrank_orthogonal_doublyBalanced]
  have hdisj : V ⊓ B.orthogonal V = ⊥ := by
    rw [eq_bot_iff]; rintro A hA
    obtain ⟨⟨c, hrow, hcol⟩, hAP⟩ := Submodule.mem_inf.mp hA
    rw [← hspan_Vperp, Submodule.mem_span_range_iff_exists_fun] at hAP
    obtain ⟨g, rfl⟩ := hAP; rw [hsum_rc] at hrow hcol ⊢
    have hrx : ∀ x, (N : F) * rcVec (fun i ↦ g (.inl i)) x = c :=
      fun x ↦ (sum_row_rcMat _ _ x).symm.trans (hrow x)
    have hc0 : c = 0 := by
      have hs : ∑ x : Fin N, (N : F) * rcVec (fun i ↦ g (.inl i)) x = ∑ _ : Fin N, c :=
        Finset.sum_congr rfl fun x _ ↦ hrx x
      rw [← Finset.mul_sum, sum_rcVec, mul_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hs
      exact mul_eq_zero.mp hs.symm |>.resolve_left hNF
    have ha0 : ∀ x, rcVec (fun i ↦ g (.inl i)) x = 0 :=
      fun x ↦ mul_eq_zero.mp ((hrx x).trans hc0) |>.resolve_left hNF
    have hb0 : ∀ y, rcVec (fun j ↦ g (.inr j)) y = 0 := fun y ↦
      mul_eq_zero.mp ((sum_col_rcMat _ _ y).symm.trans ((hcol y).trans hc0)) |>.resolve_left hNF
    ext x y; simp [rcMat_apply, ha0 x, hb0 y]
  rw [finrank_range_projNatMap_eq_finrank_doublyBalanced_sub, hdisj, finrank_bot, tsub_zero,
    finrank_doublyBalanced]

private lemma two_le_of_ringChar_dvd {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (hdvd : ringChar F ∣ N) : 2 ≤ N := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN1 : N ≠ 1 := by rintro rfl; exact CharP.ringChar_ne_one (Nat.dvd_one.mp hdvd)
  omega

private def balancedDiffSpan (F : Type*) [Field F] (N : ℕ) [NeZero N] :
    Submodule F (Matrix (Fin N) (Fin N) F) :=
  Submodule.span F
    (Set.range (fun i : {i : Fin N // i ≠ 0} ↦ rowConstMat F N i.1 - rowConstMat F N 0) ∪
      Set.range (fun j : {j : Fin N // j ≠ 0} ↦ colConstMat F N j.1 - colConstMat F N 0))

private lemma modular_Vperp_decomp {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (hdvd : ringChar F ∣ N) :
    let V := doublyBalancedSubmodule F N; let B := traceTransForm F N
    let W := balancedDiffSpan F N
    W ≤ V ⊓ B.orthogonal V ∧ Module.finrank F W = 2 * N - 3 ∧
    B.orthogonal V = W ⊔ Submodule.span F {rowConstMat F N 0 - colConstMat F N 0} ∧
    rowConstMat F N 0 - colConstMat F N 0 ∉ W ∧
    (rowConstMat F N 0 - colConstMat F N 0 ∈ V ↔ ringChar F = 2) := by
  intro V B W
  have hN2 : 2 ≤ N := two_le_of_ringChar_dvd hdvd
  have hNF0 : (N : F) = 0 := (ringChar.spec F N).mpr hdvd
  have hNm1 : ((N - 1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, hNF0, zero_sub]
  have hW_le_V : W ≤ V := by
    dsimp only [W, balancedDiffSpan]; refine Submodule.span_le.mpr ?_
    rintro M (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> refine ⟨0, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [Finset.sum_sub_distrib, hNF0]
  have hW_le_Vperp : W ≤ B.orthogonal V := by
    dsimp only [W, balancedDiffSpan]; refine Submodule.span_le.mpr ?_
    rintro M (⟨i, rfl⟩ | ⟨j, rfl⟩) <;>
      [exact rowConstMat_sub_mem_orthogonal 0 i.1; exact colConstMat_sub_mem_orthogonal 0 j.1]
  let z₁ : Fin N := ⟨N - 1, by omega⟩
  have hz₁0 : z₁ ≠ 0 := fun h ↦ by
    have hval : z₁.1 = (0 : Fin N).1 := congrArg Fin.val h; change N - 1 = 0 at hval; omega
  let z₁' : {k : Fin N // k ≠ 0} := ⟨z₁, hz₁0⟩
  have hreindex : ∀ (f : {k : Fin N // k ≠ 0} → Matrix (Fin N) (Fin N) F),
      ∑ k : {k : Fin N // k ≠ 0 ∧ k ≠ z₁}, f ⟨k.1, k.2.1⟩ =
        ∑ k ∈ Finset.univ.erase z₁', f k := fun f ↦
    Finset.sum_bij (fun k _ ↦ ⟨k.1, k.2.1⟩)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ k.2.2 (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {k : Fin N // k ≠ 0} → Fin N) h))
      (fun k hk ↦ ⟨⟨k.1, k.2, fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h)⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  let ι := {i : Fin N // i ≠ 0} ⊕ {j : Fin N // j ≠ 0 ∧ j ≠ z₁}
  let basisVec : ι → Matrix (Fin N) (Fin N) F := fun
    | .inl i => rowConstMat F N i.1 - rowConstMat F N 0
    | .inr j => colConstMat F N j.1 - colConstMat F N 0
  have hind : LinearIndependent F basisVec := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let a : {i : Fin N // i ≠ 0} → F := fun i ↦ g (.inl i)
    let b : {j : Fin N // j ≠ 0} → F := fun j ↦
      if hj : j.1 = z₁ then 0 else g (.inr ⟨j.1, j.2, hj⟩)
    have hsum : ∑ x : ι, g x • basisVec x = rcMat a b := by
      rw [Fintype.sum_sum_type, rcMat]; congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₁'),
        show b z₁' • (colConstMat F N z₁'.1 - colConstMat F N 0) = 0 by simp [b, z₁'], zero_add,
        ← hreindex (fun j ↦ b j • (colConstMat F N j.1 - colConstMat F N 0))]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [b, j.2.2, basisVec]
    rw [hsum] at hg
    have hbz : rcVec b z₁ = 0 := by simp [rcVec_ne _ hz₁0, b]
    have ha : ∀ i : {i : Fin N // i ≠ 0}, g (.inl i) = 0 := fun i ↦ by
      simpa [rcMat_apply, hbz, rcVec_ne _ i.2, a] using
        congrArg (fun M : Matrix (Fin N) (Fin N) F ↦ M i.1 z₁) hg
    have hb : ∀ j : {j : Fin N // j ≠ 0 ∧ j ≠ z₁}, g (.inr j) = 0 := fun j ↦ by
      have ha0 : rcVec a 0 = 0 := by simp [rcVec_zero, a, ha]
      simpa [rcMat_apply, ha0, rcVec_ne _ j.2.1, b, j.2.2] using
        congrArg (fun M : Matrix (Fin N) (Fin N) F ↦ M 0 j.1) hg
    rintro (i | j) <;> [exact ha i; exact hb j]
  have hsum_rows : ∑ i : {i : Fin N // i ≠ 0}, (rowConstMat F N i.1 - rowConstMat F N 0) =
      Matrix.of (fun _ _ ↦ (1 : F)) := by
    rw [show ∑ i : {i : Fin N // i ≠ 0}, (rowConstMat F N i.1 - rowConstMat F N 0) =
      rcMat (fun _ ↦ (1 : F)) 0 by simp [rcMat]]
    ext x y
    have h1 : rcVec (fun _ ↦ (1 : F)) x = 1 := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [rcVec_zero, Fintype.card_subtype_compl, hNm1]
      · simp [rcVec_ne _ hx]
    have h2 : rcVec (0 : {j : Fin N // j ≠ 0} → F) y = 0 := by
      rcases eq_or_ne y 0 with rfl | hy <;> simp [rcVec]
    simp [rcMat_apply, h1, h2]
  have hsum_cols : ∑ j : {j : Fin N // j ≠ 0}, (colConstMat F N j.1 - colConstMat F N 0) =
      Matrix.of (fun _ _ ↦ (1 : F)) := by
    ext a b; simpa [Matrix.sum_apply, colConstMat_eq_transpose] using
      congrArg (fun M : Matrix (Fin N) (Fin N) F ↦ M b a) hsum_rows
  have hW_eq_span : W = Submodule.span F (Set.range basisVec) := by
    apply le_antisymm
    · dsimp only [W, balancedDiffSpan]; refine Submodule.span_le.mpr ?_
      rintro M (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span ⟨.inl i, rfl⟩
      · by_cases hjz : j.1 = z₁
        · rw [show j = z₁' from Subtype.ext hjz]
          have hsplit : ∑ k : {k : Fin N // k ≠ 0}, (colConstMat F N k.1 - colConstMat F N 0) =
              (colConstMat F N z₁ - colConstMat F N 0) +
                ∑ k : {k : Fin N // k ≠ 0 ∧ k ≠ z₁}, (colConstMat F N k.1 - colConstMat F N 0) :=
            by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₁'),
              ← hreindex (fun k ↦ colConstMat F N k.1 - colConstMat F N 0)]
          dsimp only
          rw [show colConstMat F N z₁'.1 - colConstMat F N 0 =
              ∑ i : {i : Fin N // i ≠ 0}, (rowConstMat F N i.1 - rowConstMat F N 0) -
                ∑ k : {k : Fin N // k ≠ 0 ∧ k ≠ z₁}, (colConstMat F N k.1 - colConstMat F N 0)
              from by rw [eq_sub_iff_add_eq, ← show z₁'.1 = z₁ from rfl,
                ← hsplit, hsum_cols, hsum_rows]]
          exact Submodule.sub_mem _
            (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨.inl i, rfl⟩)
            (Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨.inr k, rfl⟩)
        · exact Submodule.subset_span ⟨.inr ⟨j.1, j.2, hjz⟩, rfl⟩
    · refine Submodule.span_le.mpr ?_; rintro M ⟨i | j, rfl⟩ <;>
        [exact Submodule.subset_span (Or.inl ⟨i, rfl⟩);
         exact Submodule.subset_span (Or.inr ⟨⟨j.1, j.2.1⟩, rfl⟩)]
  have hcard_ι : Fintype.card ι = 2 * N - 3 := by
    have h1 : Fintype.card {i : Fin N // i ≠ 0} = N - 1 := by simp [Fintype.card_subtype_compl]
    have hcompl : Fintype.card {j : Fin N // ¬ (j ≠ 0 ∧ j ≠ z₁)} = 2 := by
      rw [Fintype.card_of_subtype ({0, z₁} : Finset (Fin N))
        (fun j ↦ by simp [or_iff_not_imp_left])]
      exact Finset.card_pair hz₁0.symm
    have h2 : Fintype.card {j : Fin N // j ≠ 0 ∧ j ≠ z₁} = N - 2 := by
      have hc := Fintype.card_subtype_compl (fun j : Fin N ↦ j ≠ 0 ∧ j ≠ z₁)
      rw [hcompl, Fintype.card_fin] at hc; omega
    simp only [ι, Fintype.card_sum, h1, h2]; omega
  have hdim_W : Module.finrank F W = 2 * N - 3 := by
    rw [hW_eq_span, finrank_span_eq_card hind, hcard_ι]
  have hnot_mem : rowConstMat F N 0 - colConstMat F N 0 ∉ W := fun hmem ↦ by
    have hW_col0 : ∀ M ∈ W, ∑ x : Fin N, M x z₁ = 0 := fun M hM ↦ by
      dsimp only [W, balancedDiffSpan] at hM
      induction hM using Submodule.span_induction with
      | mem _ h => rcases h with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> simp [Finset.sum_sub_distrib, hNF0]
      | zero => simp
      | add _ _ _ _ h1 h2 => simp [Finset.sum_add_distrib, h1, h2]
      | smul _ _ _ h1 => simp [← Finset.mul_sum, h1]
    exact one_ne_zero ((by simp [hz₁0] :
      ∑ x : Fin N, (rowConstMat F N 0 - colConstMat F N 0) x z₁ = 1).symm.trans (hW_col0 _ hmem))
  have hVperp_eq : B.orthogonal V =
      W ⊔ Submodule.span F {rowConstMat F N 0 - colConstMat F N 0} := by
    refine (Submodule.eq_of_le_of_finrank_le (sup_le hW_le_Vperp (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (rowConstMat_sub_colConstMat_mem_orthogonal 0 0)))) ?_).symm
    have hdisj : Disjoint W (Submodule.span F {rowConstMat F N 0 - colConstMat F N 0}) := by
      rw [Submodule.disjoint_span_singleton]; intro hmem; exact absurd hmem hnot_mem
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      W (Submodule.span F {rowConstMat F N 0 - colConstMat F N 0})
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    have hspan1 : Module.finrank F (Submodule.span F {rowConstMat F N 0 - colConstMat F N 0}) = 1 :=
      finrank_span_singleton fun h0 ↦ hnot_mem (h0 ▸ W.zero_mem)
    rw [hadd, hdim_W, hspan1, finrank_orthogonal_doublyBalanced]; omega
  have hmemV_iff : rowConstMat F N 0 - colConstMat F N 0 ∈ V ↔ ringChar F = 2 := by
    rw [mem_doublyBalancedSubmodule_iff]; constructor
    · rintro ⟨c, hrow, hcol⟩
      have h0 : (-1 : F) = c := by simpa [Matrix.sum_apply, hz₁0] using hrow z₁
      have h1 : (1 : F) = c := by simpa [Matrix.sum_apply, hz₁0] using hcol z₁
      have h2 : (2 : F) = 0 := by rw [show (2 : F) = 1 - (-1) by ring, h0, h1, sub_self]
      rcases (Nat.dvd_prime Nat.prime_two).mp ((ringChar.spec F 2).mp h2) with h1' | h2'
      · exact absurd h1' CharP.ringChar_ne_one
      · exact h2'
    · intro h2
      have h2F : (2 : F) = 0 := (ringChar.spec F 2).mpr (by rw [h2])
      have hneg : (-1 : F) = 1 := by rw [show (-1 : F) = 1 - 2 by ring, h2F, sub_zero]
      refine ⟨1, fun a ↦ ?_, fun b ↦ ?_⟩
      · rcases eq_or_ne a 0 with rfl | ha0
        · simp [Finset.sum_sub_distrib, hNF0, hneg]
        · simp [ha0, hneg]
      · rcases eq_or_ne b 0 with rfl | hb0
        · simp [Finset.sum_sub_distrib, hNF0]
        · simp [hb0]
  exact ⟨le_inf hW_le_V hW_le_Vperp, hdim_W, hVperp_eq, hnot_mem, hmemV_iff⟩

/-- Modular dimension of $P_{\mathrm{nat}}(L^2(S_N))$ when $\mathrm{char}(F) \mid N$ and
$\mathrm{char}(F) \ne 2$: $\dim \mathrm{range}(P_{\mathrm{nat}}) = (N - 1)^2 + 4 - 2N$. -/
theorem finrank_range_projNatMap_of_dvd_of_ne_two {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (hdvd : ringChar F ∣ N) (hne : ringChar F ≠ 2) :
    Module.finrank F (LinearMap.range (projNatMap F N)) + 2 * N = (N - 1) ^ 2 + 4 ∧
      Module.finrank F (LinearMap.range (projNatMap F N)) = (N - 1) ^ 2 + 4 - 2 * N := by
  have hN2 : 2 ≤ N := two_le_of_ringChar_dvd hdvd
  obtain ⟨hW_le, hdim_W, hVperp_eq, _, hmemV⟩ := modular_Vperp_decomp (F := F) hdvd
  let V := doublyBalancedSubmodule F N; let B := traceTransForm F N
  let x := rowConstMat F N 0 - colConstMat F N 0
  have hinf_eq : V ⊓ B.orthogonal V = balancedDiffSpan F N := by
    apply le_antisymm _ hW_le; intro A hA
    obtain ⟨hAV, hAP⟩ := Submodule.mem_inf.mp hA
    rw [hVperp_eq, Submodule.mem_sup] at hAP
    obtain ⟨w, hw, y, hy, rfl⟩ := hAP; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    by_cases hc : c = 0
    · simpa [hc] using hw
    · exfalso
      have hcxV : c • x ∈ V := by simpa using V.sub_mem hAV ((le_inf_iff.mp hW_le).1 hw)
      have hxV : x ∈ V := by simpa [hc] using V.smul_mem c⁻¹ hcxV
      exact hne (hmemV.mp hxV)
  have hdim_sub := finrank_range_projNatMap_add_finrank_inf_orthogonal F N
  rw [hinf_eq, hdim_W, finrank_doublyBalanced] at hdim_sub; omega

/-- Modular dimension of $P_{\mathrm{nat}}(L^2(S_N))$ in characteristic $2$ when $2 \mid N$:
$\dim \mathrm{range}(P_{\mathrm{nat}}) = (N - 1)^2 + 3 - 2N$. -/
theorem finrank_range_projNatMap_of_char_two {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (hchar : ringChar F = 2) (hdvd : 2 ∣ N) :
    Module.finrank F (LinearMap.range (projNatMap F N)) + 2 * N = (N - 1) ^ 2 + 3 ∧
      Module.finrank F (LinearMap.range (projNatMap F N)) = (N - 1) ^ 2 + 3 - 2 * N := by
  have hdvd' : ringChar F ∣ N := hchar ▸ hdvd
  have hN2 : 2 ≤ N := two_le_of_ringChar_dvd hdvd'
  obtain ⟨hW_le, _, hVperp_eq, _, hmemV⟩ := modular_Vperp_decomp (F := F) hdvd'
  let V := doublyBalancedSubmodule F N; let B := traceTransForm F N
  have hVperp_le_V : B.orthogonal V ≤ V := by
    rw [hVperp_eq]; exact sup_le (le_inf_iff.mp hW_le).1
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmemV.mpr hchar)))
  have hdim_sub := finrank_range_projNatMap_add_finrank_inf_orthogonal F N
  rw [inf_of_le_right hVperp_le_V, finrank_orthogonal_doublyBalanced, finrank_doublyBalanced]
    at hdim_sub; omega

/-- Unified modular upper bound on $\dim \mathrm{range}(P_{\mathrm{nat}})$ whenever
$\mathrm{char}(F) \mid N$ ($N \ge 1$). -/
theorem finrank_range_projNatMap_le_of_dvd {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (hdvd : ringChar F ∣ N) :
    Module.finrank F (LinearMap.range (projNatMap F N)) + 2 * N ≤ (N - 1) ^ 2 + 4 ∧
      Module.finrank F (LinearMap.range (projNatMap F N)) ≤ (N - 1) ^ 2 + 4 - 2 * N := by
  by_cases h2 : ringChar F = 2
  · have h := finrank_range_projNatMap_of_char_two h2 (h2 ▸ hdvd); omega
  · have h := finrank_range_projNatMap_of_dvd_of_ne_two hdvd h2; omega

/-- At `F = ZMod 2` and `N = 4`, $\dim \mathrm{range}(P_{\mathrm{nat}}) = 4$. -/
theorem finrank_range_projNatMap_zmod2_fin4 :
    Module.finrank (ZMod 2) (LinearMap.range (projNatMap (ZMod 2) 4)) = 4 := by
  simpa using (finrank_range_projNatMap_of_char_two (F := ZMod 2) (N := 4)
    (ZMod.ringChar_zmod_n 2) (by decide)).2

/-- At `F = ZMod 2` and `N = 2`, $\dim \mathrm{range}(P_{\mathrm{nat}}) = 0$. -/
theorem finrank_range_projNatMap_zmod2_fin2 :
    Module.finrank (ZMod 2) (LinearMap.range (projNatMap (ZMod 2) 2)) = 0 := by
  simpa using (finrank_range_projNatMap_of_char_two (F := ZMod 2) (N := 2)
    (ZMod.ringChar_zmod_n 2) (by decide)).2

/-- Refutation of the unguarded modular dimension formula $(N-1)^2 - 2N + 4$ from
`s6proof.tex:478-481`, witnessed at `F = ZMod 2` and `N = 4` ($4 \ne 5$). -/
theorem not_paper_dim_projNat_formula :
    ¬ (∀ (F : Type) [Field F] [Finite F] (N : ℕ) [NeZero N],
      ringChar F ∣ N →
      Module.finrank F (LinearMap.range (projNatMap F N)) = (N - 1) ^ 2 - 2 * N + 4) := by
  intro h
  have h4 := h (ZMod 2) 4 (by rw [ZMod.ringChar_zmod_n]; decide)
  rw [finrank_range_projNatMap_zmod2_fin4] at h4; norm_num at h4

end DimensionFormulaAndErratum

section ModularObstruction

private def dotForm (F : Type*) [CommRing F] (r : ℕ) : LinearMap.BilinForm F (Fin r → F) :=
  LinearMap.mk₂ F dotProduct (fun x y z ↦ add_dotProduct x y z)
    (fun c x y ↦ smul_dotProduct c x y) (fun x y z ↦ dotProduct_add x y z)
    (fun c x y ↦ dotProduct_smul c x y)

private lemma isSymm_dotForm (F : Type*) [CommRing F] (r : ℕ) : (dotForm F r).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; exact dotProduct_comm

private lemma nondegenerate_dotForm (F : Type*) [CommRing F] (r : ℕ) :
    (dotForm F r).Nondegenerate := by
  have hsep : (dotForm F r).SeparatingLeft := fun x hx ↦ by
    ext i; simpa [dotForm] using hx (Pi.single i (1 : F))
  refine ⟨hsep, fun y hy ↦ hsep y fun x ↦ ?_⟩; rw [(isSymm_dotForm F r).eq]; exact hy x

private lemma ker_evalPermMatMap_perp_doublyBalanced {F : Type*} [Field F] {N : ℕ}
    {K : doublyBalancedSubmodule F N}
    (hK : K ∈ LinearMap.ker ((evalPermMatMap F N).domRestrict (doublyBalancedSubmodule F N)))
    (Z : doublyBalancedSubmodule F N) : traceTransForm F N K.1 Z.1 = 0 := by
  have hK_eval : ∀ τ : Equiv.Perm (Fin N), traceTransForm F N K.1 (τ.permMatrix F) = 0 :=
    fun τ ↦ congrFun (LinearMap.mem_ker.mp hK) τ
  have hZ : ∀ M ∈ Submodule.span F (Set.range (fun σ : Equiv.Perm (Fin N) ↦ σ.permMatrix F)),
      traceTransForm F N K.1 M = 0 := fun M hM ↦ by
    induction hM using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact hK_eval τ
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul c _ _ h1 => rw [map_smul, h1, smul_zero]
  exact hZ Z.1 (by rw [span_permMatrix_eq_doublyBalanced]; exact Z.2)

/-- **Modular obstruction theorem**: if $\mathrm{char}(F) \mid N$ ($N \ge 1$) and
$C_0, \dots, C_{r-1}$ are mutually disconnected maximal cliques in `derangementGraph N`, then
$2 \dim \mathrm{span}_F \{P_{\mathrm{nat}}(1_\sigma) : \sigma \in \bigcup_i C_i\} \le
N^2 + r + 5 - 4N$. -/
theorem modular_obstruction {F : Type*} [Field F] {N r : ℕ} [NeZero N]
    (hdvd : ringChar F ∣ N) (C : Fin r → Finset (Equiv.Perm (Fin N)))
    (hmax : ∀ i, IsMaximalClique (derangementGraph N) (C i))
    (hdisc : ∀ i j, i ≠ j → AreDisconnected (derangementGraph N) (C i) (C j)) :
    2 * Module.finrank F
      (Submodule.span F
        ((fun σ ↦ projNat (Pi.single σ (1 : F))) ''
          (⋃ i, (C i : Set (Equiv.Perm (Fin N)))))) ≤
      N ^ 2 + r + 5 - 4 * N := by
  classical
  have hN2 : 2 ≤ N := two_le_of_ringChar_dvd hdvd
  let P := LinearMap.range (projNatMap F N)
  let S : Submodule F (Equiv.Perm (Fin N) → F) := Submodule.span F
    ((fun σ ↦ projNat (Pi.single σ (1 : F))) '' (⋃ i, (C i : Set (Equiv.Perm (Fin N)))))
  rcases eq_or_ne r 0 with rfl | hr0
  · have hS0 : S = ⊥ := by simp [S]
    change 2 * Module.finrank F S ≤ _; rw [hS0, finrank_bot, mul_zero]; exact Nat.zero_le _
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hS_le_P : S ≤ P := Submodule.span_le.mpr fun _ ⟨σ, _, h⟩ ↦ h ▸ ⟨Pi.single σ 1, rfl⟩
  let V := doublyBalancedSubmodule F N
  let Ψ : V →ₗ[F] P :=
    ((evalPermMatMap F N).domRestrict V).codRestrict P fun ⟨A, hA⟩ ↦ by
      change ((evalPermMatMap F N).domRestrict V) ⟨A, hA⟩ ∈ LinearMap.range (projNatMap F N)
      rw [← range_evalPermMatMap_domRestrict_eq]; exact ⟨⟨A, hA⟩, rfl⟩
  have hΨ_surj : Function.Surjective Ψ := fun ⟨f, hf⟩ ↦ by
    have hf' : f ∈ LinearMap.range ((evalPermMatMap F N).domRestrict V) := by
      rwa [range_evalPermMatMap_domRestrict_eq]
    obtain ⟨A, rfl⟩ := hf'; exact ⟨A, Subtype.ext rfl⟩
  obtain ⟨s, hs⟩ := Ψ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hΨ_surj)
  have hs_apply : ∀ p : P, Ψ (s p) = p := LinearMap.congr_fun hs
  let BP : LinearMap.BilinForm F P := ((traceTransForm F N).restrict V).comp s s
  have hBP_symm : BP.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def]; exact fun x y ↦ (isSymm_traceTransForm F N).eq _ _
  have hBP_eq : ∀ (x y : P) (A M : V), Ψ A = x → Ψ M = y →
      BP x y = traceTransForm F N A.1 M.1 := fun x y A M hAx hMy ↦ by
    have hK1 : A - s x ∈ LinearMap.ker ((evalPermMatMap F N).domRestrict V) := by
      rw [LinearMap.mem_ker]
      exact congrArg Subtype.val (by rw [map_sub, hAx, hs_apply, sub_self] : Ψ (A - s x) = 0)
    have hK2 : M - s y ∈ LinearMap.ker ((evalPermMatMap F N).domRestrict V) := by
      rw [LinearMap.mem_ker]
      exact congrArg Subtype.val (by rw [map_sub, hMy, hs_apply, sub_self] : Ψ (M - s y) = 0)
    have h1 := ker_evalPermMatMap_perp_doublyBalanced hK1 M
    have h2 := ker_evalPermMatMap_perp_doublyBalanced hK2 (s x)
    rw [(isSymm_traceTransForm F N).eq] at h2
    simp only [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h1 h2
    exact h2.symm.trans h1.symm
  have hBP_nondeg : BP.Nondegenerate := by
    have hsep : BP.SeparatingLeft := fun x hx ↦ by
      apply (hs_apply x).symm.trans; apply Subtype.ext; ext τ
      have hτ := hx (Ψ ⟨τ.permMatrix F, permMatrix_mem_doublyBalanced τ⟩)
      rwa [hBP_eq x _ (s x) ⟨τ.permMatrix F, permMatrix_mem_doublyBalanced τ⟩
        (hs_apply x) rfl] at hτ
    refine ⟨hsep, fun y hy ↦ hsep y fun x ↦ ?_⟩; rw [hBP_symm.eq]; exact hy x
  let pSingle (σ : Equiv.Perm (Fin N)) : P :=
    ⟨projNat (Pi.single σ (1 : F)), ⟨Pi.single σ 1, rfl⟩⟩
  have hΨ_perm : ∀ σ : Equiv.Perm (Fin N),
      Ψ ⟨σ.permMatrix F, permMatrix_mem_doublyBalanced σ⟩ = pSingle σ := fun σ ↦ by
    apply Subtype.ext; ext τ
    simp only [Ψ, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply, evalPermMatMap_apply,
      pSingle, projNat_single]; exact traceTransForm_permMatrix σ τ
  have hBP_single : ∀ σ τ : Equiv.Perm (Fin N),
      BP (pSingle σ) (pSingle τ) = (fixedPointCount σ τ : F) := fun σ τ ↦ by
    rw [hBP_eq (pSingle σ) (pSingle τ) ⟨σ.permMatrix F, permMatrix_mem_doublyBalanced σ⟩
      ⟨τ.permMatrix F, permMatrix_mem_doublyBalanced τ⟩ (hΨ_perm σ) (hΨ_perm τ)]
    exact traceTransForm_permMatrix σ τ
  let Bprod : LinearMap.BilinForm F (P × (Fin r → F)) := BP.prod (dotForm F r)
  have hBprod_symm : Bprod.IsSymm :=
    LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨hBP_symm, isSymm_dotForm F r⟩
  have hBprod_nondeg : Bprod.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_prod_iff.mpr ⟨hBP_nondeg, nondegenerate_dotForm F r⟩
  let vec (σ : Equiv.Perm (Fin N)) : P × (Fin r → F) :=
    (pSingle σ, fun i ↦ if σ ∈ C i then 1 else 0)
  let U : Set (Equiv.Perm (Fin N)) := ⋃ i, (C i : Set (Equiv.Perm (Fin N)))
  let Vaug : Submodule F (P × (Fin r → F)) := Submodule.span F (vec '' U)
  let ones : P × (Fin r → F) := (0, fun _ ↦ (1 : F))
  let T : Submodule F (P × (Fin r → F)) := Submodule.span F ((fun σ ↦ vec σ - ones) '' U)
  have hdisj_C : ∀ {i j : Fin r}, i ≠ j → Disjoint (C i) (C j) :=
    fun {i j} hij ↦ disjoint_of_areDisconnected_of_isMaximalClique hN2 (hmax i) (hdisc i j hij)
  have hpair : ∀ σ ∈ U, ∀ σ' ∈ U, Bprod (vec σ) (vec σ' - ones) = 0 := by
    intro σ hσ σ' hσ'; simp only [U, Set.mem_iUnion, Finset.mem_coe] at hσ hσ'
    obtain ⟨i, hi⟩ := hσ; obtain ⟨j, hj⟩ := hσ'
    have hind_mem : ∀ (τ : Equiv.Perm (Fin N)) (m : Fin r), τ ∈ C m → ∀ k : Fin r,
        (if τ ∈ C k then (1 : F) else 0) = if k = m then 1 else 0 := fun τ m hτ k ↦ by
      rcases eq_or_ne k m with rfl | hkm
      · simp [hτ]
      · simp [hkm, Finset.disjoint_left.mp (hdisj_C hkm.symm) hτ]
    have hdot : (fun k : Fin r ↦ if σ ∈ C k then (1 : F) else 0) ⬝ᵥ
        ((fun k : Fin r ↦ if σ' ∈ C k then (1 : F) else 0) - fun _ ↦ 1) =
        if i = j then 0 else -1 := by
      simp only [dotProduct, Pi.sub_apply]; simp_rw [hind_mem σ i hi, hind_mem σ' j hj]
      simp; by_cases hij : i = j <;> simp [hij]
    have hfp : BP (pSingle σ) (pSingle σ') = if i = j then 0 else 1 := by
      rw [hBP_single]; rcases eq_or_ne i j with rfl | hij
      · rcases eq_or_ne σ σ' with rfl | heq
        · simp [fixedPointCount_self, (ringChar.spec F N).mpr hdvd]
        · have hadj := (hmax i).isClique hi hj heq
          rw [derangementGraph_adj_iff_mem_derangements, ← fixedPointCount_eq_zero_iff] at hadj
          simp [hadj]
      · have hnd := mul_inv_mem_nearDerangements_of_areDisconnected (hmax j) (hdisc i j hij) hi hj
        rw [← fixedPointCount_eq_one_iff] at hnd; simp [hij, hnd]
    have hdot' : (dotForm F r (vec σ).2) ((vec σ').2 - ones.2) = if i = j then 0 else -1 := hdot
    rw [LinearMap.BilinForm.prod_apply, Prod.fst_sub, Prod.snd_sub]
    dsimp only [vec, ones]; rw [sub_zero, hfp, hdot']; split_ifs <;> ring
  have hT_le_perp : T ≤ Bprod.orthogonal Vaug := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨σ', hσ', rfl⟩
    change vec σ' - ones ∈ Bprod.orthogonal Vaug
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, hσ, rfl⟩ := h; exact hpair σ hσ σ' hσ'
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    | smul c _ _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
  let L : Submodule F (P × (Fin r → F)) := Submodule.span F {ones}
  have hVaug_le_T_sup_L : Vaug ≤ T ⊔ L := Submodule.span_le.mpr fun _ ⟨σ, hσ, h⟩ ↦ h ▸ by
    rw [show vec σ = (vec σ - ones) + ones from (sub_add_cancel _ _).symm]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨σ, hσ, rfl⟩)
      (Submodule.subset_span (Set.mem_singleton ones))
  let π₁ : P × (Fin r → F) →ₗ[F] P := LinearMap.fst F P (Fin r → F)
  let SP : Submodule F P := S.comap P.subtype
  have hSP_eq : Vaug.map π₁ = SP := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact Submodule.span_le.mpr fun _ ⟨σ, hσ, h⟩ ↦ h ▸ Submodule.subset_span ⟨σ, hσ, rfl⟩
    · rintro ⟨p, hp⟩ hpS
      have hS_sub : ∀ q ∈ S, ∀ hq : q ∈ P, (⟨q, hq⟩ : P) ∈ Vaug.map π₁ := fun q hqS ↦ by
        induction hqS using Submodule.span_induction with
        | mem _ h => intro _; obtain ⟨σ, hσ, rfl⟩ := h
                     exact ⟨vec σ, Submodule.subset_span ⟨σ, hσ, rfl⟩, Subtype.ext rfl⟩
        | zero => intro _; exact Submodule.zero_mem _
        | add _ _ hx hy ihx ihy =>
          intro _; simpa using Submodule.add_mem _ (ihx (hS_le_P hx)) (ihy (hS_le_P hy))
        | smul c _ hx ihx =>
          intro _; simpa using Submodule.smul_mem _ c (ihx (hS_le_P hx))
      exact hS_sub p hpS hp
  have hdim_SP : Module.finrank F SP = Module.finrank F S := by
    have hmap : SP.map P.subtype = S :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hS_le_P)
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hdim_Vaug_perp := LinearMap.BilinForm.finrank_add_finrank_orthogonal hBprod_symm.isRefl Vaug
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hBprod_nondeg, inf_bot_eq, finrank_bot, add_zero,
    Module.finrank_prod, Module.finrank_pi_fintype] at hdim_Vaug_perp
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hdim_Vaug_perp
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (congrArg Prod.snd h0) ⟨0, hrpos⟩)
  have hdim_L : Module.finrank F L = 1 := finrank_span_singleton hones_ne
  have hsup_TL : Module.finrank F ↥(T ⊔ L) ≤ Module.finrank F T + Module.finrank F L := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T L; omega
  have hT_le : Module.finrank F T ≤ Module.finrank F (Bprod.orthogonal Vaug) :=
    Submodule.finrank_mono hT_le_perp
  have h2S : 2 * Module.finrank F S ≤ Module.finrank F P + r := by
    by_cases hones : ones ∈ Vaug
    · have hker : 1 ≤ Module.finrank F (LinearMap.ker (π₁.domRestrict Vaug)) := by
        apply Nat.succ_le_of_lt; rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨ones, hones⟩, by rw [LinearMap.mem_ker]; rfl⟩, 0,
          fun h ↦ hones_ne (congrArg (fun z ↦ z.1.1) h)⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker (π₁.domRestrict Vaug)
      have hrange : LinearMap.range (π₁.domRestrict Vaug) = SP := by rw [← hSP_eq]; ext x; simp
      rw [hrange, hdim_SP] at hrk
      have := Submodule.finrank_mono hVaug_le_T_sup_L; omega
    · have hdisj_L : Disjoint Vaug L := by
        rw [Submodule.disjoint_span_singleton]; intro hmem; exact absurd hmem hones
      have hsup_left : Module.finrank F Vaug + 1 = Module.finrank F ↥(Vaug ⊔ L) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Vaug L
        rw [hdisj_L.eq_bot, finrank_bot, add_zero, hdim_L] at h; exact h.symm
      have := Submodule.finrank_mono (sup_le hVaug_le_T_sup_L le_sup_right)
      have hS_le_Vaug : Module.finrank F S ≤ Module.finrank F Vaug := by
        rw [← hdim_SP, ← hSP_eq]; exact Submodule.finrank_map_le π₁ Vaug
      omega
  have hP := (finrank_range_projNatMap_le_of_dvd hdvd).1
  have hsq : (N - 1) ^ 2 + 4 + 2 * N = N ^ 2 + 5 := by zify [show 1 ≤ N by omega]; ring
  change 2 * Module.finrank F S ≤ N ^ 2 + r + 5 - 4 * N; dsimp only [P] at h2S; omega

/-- Division-by-$2$ corollary of `modular_obstruction`. -/
theorem modular_obstruction_div {F : Type*} [Field F] {N r : ℕ} [NeZero N]
    (hdvd : ringChar F ∣ N) (C : Fin r → Finset (Equiv.Perm (Fin N)))
    (hmax : ∀ i, IsMaximalClique (derangementGraph N) (C i))
    (hdisc : ∀ i j, i ≠ j → AreDisconnected (derangementGraph N) (C i) (C j)) :
    Module.finrank F
      (Submodule.span F
        ((fun σ ↦ projNat (Pi.single σ (1 : F))) ''
          (⋃ i, (C i : Set (Equiv.Perm (Fin N)))))) ≤
      (N ^ 2 + r + 5 - 4 * N) / 2 :=
  (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [mul_comm] using modular_obstruction hdvd C hmax hdisc)

/-- Non-clique dependency extractor for a pair of disconnected maximal cliques $C_1, C_2$ in
$X_N$ ($N \ge 2$, $\mathrm{char}(F) \mid N$): extracts $k$ linearly independent functions on
$C_1 \cup C_2$ whose span is disjoint from the clique indicator span and which annihilate all
rows $(n(\sigma; \tau))_{\tau \in S_N}$ modulo $\mathrm{char}(F)$. -/
theorem exists_nonClique_deps_of_areDisconnected {F : Type*} [Field F] {N k : ℕ}
    (hN : 2 ≤ N) (hdvd : ringChar F ∣ N) {C₁ C₂ : Finset (Equiv.Perm (Fin N))}
    (hC₁ : IsMaximalClique (derangementGraph N) C₁) (hC₂ : IsMaximalClique (derangementGraph N) C₂)
    (hdisc : AreDisconnected (derangementGraph N) C₁ C₂)
    (hk : k + (N ^ 2 + 7 - 4 * N) / 2 + 2 ≤ 2 * N) :
    ∃ f : Fin k → (C₁ ∪ C₂ : Finset (Equiv.Perm (Fin N))) → F,
      LinearIndependent F f ∧
      Disjoint (Submodule.span F (Set.range f))
        (Submodule.span F
          {fun σ ↦ if σ.1 ∈ C₁ then 1 else 0, fun σ ↦ if σ.1 ∈ C₂ then 1 else 0}) ∧
      ∀ i τ, ∑ σ : ↥(C₁ ∪ C₂), f i σ * (fixedPointCount σ.1 τ : F) = 0 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hdisj : Disjoint C₁ C₂ := disjoint_of_areDisconnected_of_isMaximalClique hN hC₁ hdisc
  have hcardU : (C₁ ∪ C₂).card = 2 * N := by
    rw [Finset.card_union_of_disjoint hdisj,
      card_eq_of_isMaximalClique hC₁, card_eq_of_isMaximalClique hC₂]; omega
  let L : ((C₁ ∪ C₂ : Finset (Equiv.Perm (Fin N))) → F) →ₗ[F] (Equiv.Perm (Fin N) → F) :=
    { toFun := fun g τ ↦ ∑ σ : ↥(C₁ ∪ C₂), g σ * (fixedPointCount σ.1 τ : F)
      map_add' := fun g₁ g₂ ↦ by ext τ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by ext τ; simp [mul_assoc, Finset.mul_sum] }
  let Cfam : Fin 2 → Finset (Equiv.Perm (Fin N)) := ![C₁, C₂]
  have hmax_fam : ∀ i : Fin 2, IsMaximalClique (derangementGraph N) (Cfam i) :=
    fun i ↦ by fin_cases i <;> assumption
  have hdisc_fam : ∀ i j : Fin 2, i ≠ j →
      AreDisconnected (derangementGraph N) (Cfam i) (Cfam j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hdisc | exact hdisc.symm
  have hUnion : (⋃ i : Fin 2, (Cfam i : Set (Equiv.Perm (Fin N)))) =
      ((C₁ ∪ C₂ : Finset (Equiv.Perm (Fin N))) : Set (Equiv.Perm (Fin N))) := by
    ext σ; simp [Cfam, Fin.exists_fin_two]
  have hrange_eq : LinearMap.range L = Submodule.span F
      ((fun σ ↦ projNat (Pi.single σ (1 : F))) ''
        (⋃ i : Fin 2, (Cfam i : Set (Equiv.Perm (Fin N))))) := by
    rw [hUnion]; apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      have heq : L g = ∑ σ : ↥(C₁ ∪ C₂), g σ • projNat (Pi.single σ.1 (1 : F)) := by
        ext τ; simp [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]; exact Submodule.sum_mem _ fun σ _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.1, σ.2, rfl⟩)
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨σ, hσ, rfl⟩
      refine ⟨fun x ↦ if x.1 = σ then 1 else 0, ?_⟩; ext τ
      have hcongr : ∀ x : ↥(C₁ ∪ C₂),
          (if x.1 = σ then (1 : F) else 0) * (fixedPointCount x.1 τ : F) =
            if x = ⟨σ, hσ⟩ then (fixedPointCount σ τ : F) else 0 := fun x ↦ by
        rcases eq_or_ne x ⟨σ, hσ⟩ with rfl | hx
        · simp
        · have hne : x.1 ≠ σ := fun h ↦ hx (Subtype.ext h); simp [hx, hne]
      simp [L, hcongr]
  have hdim_range : Module.finrank F (LinearMap.range L) ≤ (N ^ 2 + 7 - 4 * N) / 2 := by
    rw [hrange_eq]; simpa using modular_obstruction_div hdvd Cfam hmax_fam hdisc_fam
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hdim_dom : Module.finrank F ((C₁ ∪ C₂ : Finset (Equiv.Perm (Fin N))) → F) = 2 * N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcardU]
  rw [hdim_dom] at hrk
  have hker_ind : ∀ {Csub : Finset (Equiv.Perm (Fin N))}, Csub ⊆ C₁ ∪ C₂ →
      IsMaximalClique (derangementGraph N) Csub →
      (fun σ : ↥(C₁ ∪ C₂) ↦ if σ.1 ∈ Csub then (1 : F) else 0) ∈ LinearMap.ker L :=
    fun {Csub} hsub hCsub ↦ by
      rw [LinearMap.mem_ker]; ext τ
      change ∑ σ : ↥(C₁ ∪ C₂),
        (if σ.1 ∈ Csub then (1 : F) else 0) * (fixedPointCount σ.1 τ : F) = 0
      rw [Finset.sum_coe_sort (C₁ ∪ C₂)
        (fun σ ↦ (if σ ∈ Csub then (1 : F) else 0) * (fixedPointCount σ τ : F))]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      rw [← Nat.cast_sum, sum_fixedPointCount_eq_of_isMaximalClique hCsub τ]
      exact (ringChar.spec F N).mpr hdvd
  let u₁ : ↥(C₁ ∪ C₂) → F := fun σ ↦ if σ.1 ∈ C₁ then 1 else 0
  let u₂ : ↥(C₁ ∪ C₂) → F := fun σ ↦ if σ.1 ∈ C₂ then 1 else 0
  have hu₁_ker : u₁ ∈ LinearMap.ker L := hker_ind Finset.subset_union_left hC₁
  have hu₂_ker : u₂ ∈ LinearMap.ker L := hker_ind Finset.subset_union_right hC₂
  let Ucl : Submodule F (LinearMap.ker L) :=
    Submodule.span F ({⟨u₁, hu₁_ker⟩, ⟨u₂, hu₂_ker⟩} : Set (LinearMap.ker L))
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl Ucl
  have hUcl_dim : Module.finrank F Ucl ≤ 2 := by
    let S₁ : Submodule F (LinearMap.ker L) := Submodule.span F {⟨u₁, hu₁_ker⟩}
    let S₂ : Submodule F (LinearMap.ker L) := Submodule.span F {⟨u₂, hu₂_ker⟩}
    have hspan : Ucl = S₁ ⊔ S₂ := by rw [← Submodule.span_union]; congr 1
    have hle1 : ∀ z : LinearMap.ker L, Module.finrank F (Submodule.span F {z}) ≤ 1 := fun z ↦ by
      rcases eq_or_ne z 0 with rfl | hz
      · rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hz]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    have hS1 : Module.finrank F S₁ ≤ 1 := hle1 ⟨u₁, hu₁_ker⟩
    have hS2 : Module.finrank F S₂ ≤ 1 := hle1 ⟨u₂, hu₂_ker⟩
    rw [hspan]; omega
  have hK_dim : k ≤ Module.finrank F K := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Ucl K
    rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hadd; omega
  let K' : Submodule F (↥(C₁ ∪ C₂) → F) := K.map (LinearMap.ker L).subtype
  have hK'_dim : k ≤ Module.finrank F K' := by rwa [Submodule.finrank_map_subtype_eq]
  let b := Module.finBasis F K'; let emb := Fin.castLEEmb hK'_dim
  let f : Fin k → (C₁ ∪ C₂ : Finset (Equiv.Perm (Fin N))) → F := fun i ↦ (b (emb i) : _)
  have hlin : LinearIndependent F f :=
    (b.linearIndependent.comp emb emb.injective).map' K'.subtype K'.ker_subtype
  have hdisj_f : Disjoint (Submodule.span F (Set.range f)) (Submodule.span F {u₁, u₂}) := by
    have hf_le : Submodule.span F (Set.range f) ≤ K' :=
      Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ (b (emb i)).2
    have hUcl_map : Ucl.map (LinearMap.ker L).subtype = Submodule.span F {u₁, u₂} := by
      rw [Submodule.map_span]; congr 1; ext x; simp
    have hdisj_K' : Disjoint K' (Ucl.map (LinearMap.ker L).subtype) := by
      rw [Submodule.disjoint_def]; rintro x ⟨y1, hy1, rfl⟩ ⟨y2, hy2, hy⟩
      have heq : y2 = y1 := Subtype.ext hy; subst heq
      have hbot : y2 ∈ Ucl ⊓ K := Submodule.mem_inf.mpr ⟨hy2, hy1⟩
      rw [hK.inf_eq_bot, Submodule.mem_bot] at hbot; simp [hbot]
    rw [← hUcl_map]; exact hdisj_K'.mono_left hf_le
  have hker_f : ∀ i τ, ∑ σ : ↥(C₁ ∪ C₂), f i σ * (fixedPointCount σ.1 τ : F) = 0 := by
    intro i τ; obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp (b (emb i)).2
    have hyker : (y : ↥(C₁ ∪ C₂) → F) ∈ LinearMap.ker L := y.2
    rw [LinearMap.mem_ker] at hyker; have hτ := congrFun hyker τ
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hτ
    dsimp only [f]; rw [← hy]; exact hτ
  exact ⟨f, hlin, hdisj_f, hker_f⟩

end ModularObstruction

end Papers.arxiv_2407_14155
