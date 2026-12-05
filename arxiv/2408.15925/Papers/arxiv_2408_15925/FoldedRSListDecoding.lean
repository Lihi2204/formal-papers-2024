module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v1), https://arxiv.org/abs/2408.15925v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.FoldedWronskian
public import PaperLib.InformationTheory.Coding.AverageRadius
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_15925.AffineHypergraph

import Papers.arxiv_2408_15925.LossBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# List-Decoding of Folded Reed-Solomon Codes up to Capacity

This module formalizes Section 2 of Chen and Zhang (`arXiv:2408.15925v1`), establishing that
explicit folded Reed-Solomon codes with appropriate evaluation points achieve the relaxed
generalized Singleton bound for average-radius list-decodability and hence list-decoding capacity
with optimal list size `O(1 / ε)`.

## Main definitions and results

* `foldedGeometricPolyOfSubspace`, `foldedGeometricPoly`, `lem_geometric_poly`: monic
  normalization of the folded Wronskian of any basis of a subspace of `Polynomial.degreeLT F k`,
  shown independent of basis choice.
* `thm_lower_bound_root_dvd`, `thm_lower_bound_root`: root-multiplicity lower bound via geometric
  agreement hypergraphs (`thm:lower_bound_root`).
* `false_of_hypergraphWeight_ge_frs`, `lem_non_distinct`: heavy geometric agreement hypergraphs
  prevent distinctness (`lem:non_distinct`).
* `thm_main_of_injective_pow`, `thm_main`, `thm_main_restate`: relaxed generalized Singleton bound
  for average-radius list-decodability and list-decodability (`thm:main`, `thm:main_restate`).
* `cor_exact_fold`, `cor_main`, `guruswami_rudra_open_resolved`: capacity-achieving parameters
  including `(1 - R - ε, ⌈1 / ε⌉)` list-decodability at `s > ⌈3 / ε ^ 2⌉` (`cor:exact_fold`,
  `cor:main`, `open`).
-/

namespace Papers.arxiv_2408_15925

public section

open InformationTheory Polynomial

/-! ### Geometric polynomials based on folded Wronskians -/

section GeometricPolynomial

private lemma finite_degreeLT {F : Type*} [Field F] (k : ℕ) :
    Module.Finite F (Polynomial.degreeLT F k) :=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv F k).toLinearMap
    (Polynomial.degreeLTEquiv F k).injective

/-- The geometric polynomial of a subspace `V ≤ Polynomial.degreeLT F k` with respect to `γ : F`,
defined as the monic normalization of the folded Wronskian of a basis of `V` (and `1` when
`V = ⊥`). -/
noncomputable def foldedGeometricPolyOfSubspace {F : Type*} [Field F] {k : ℕ}
    (γ : F) (V : Submodule F (Polynomial.degreeLT F k)) : F[X] :=
  let _ : Module.Finite F (Polynomial.degreeLT F k) :=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv F k).toLinearMap
      (Polynomial.degreeLTEquiv F k).injective
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let P : F[X] := foldedWronskian γ fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X])
  C P.leadingCoeff⁻¹ * P

/-- Definitional expansion of `foldedGeometricPolyOfSubspace`. -/
theorem foldedGeometricPolyOfSubspace_def {F : Type*} [Field F] {k : ℕ}
    (γ : F) (V : Submodule F (Polynomial.degreeLT F k)) :
    foldedGeometricPolyOfSubspace γ V =
      let _ : Module.Finite F (Polynomial.degreeLT F k) :=
        Module.Finite.of_injective (Polynomial.degreeLTEquiv F k).toLinearMap
          (Polynomial.degreeLTEquiv F k).injective
      let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
      let P : F[X] := foldedWronskian γ fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X])
      C P.leadingCoeff⁻¹ * P := (rfl)

/-- The geometric polynomial of a finite subset `S ⊆ Polynomial.degreeLT F k`, defined as the
geometric polynomial of its linear span `Submodule.span F (S : Set _)`. -/
noncomputable def foldedGeometricPoly {F : Type*} [Field F] {k : ℕ}
    (γ : F) (S : Finset (Polynomial.degreeLT F k)) : F[X] :=
  foldedGeometricPolyOfSubspace γ (Submodule.span F (S : Set (Polynomial.degreeLT F k)))

/-- Definitional expansion of `foldedGeometricPoly`. -/
theorem foldedGeometricPoly_def {F : Type*} [Field F] {k : ℕ}
    (γ : F) (S : Finset (Polynomial.degreeLT F k)) :
    foldedGeometricPoly γ S =
      foldedGeometricPolyOfSubspace γ (Submodule.span F (S : Set (Polynomial.degreeLT F k))) :=
  (rfl)

private lemma foldedWronskian_finCongr {R : Type*} [CommRing R] {m n : ℕ} (h : m = n)
    (γ : R) (f : Fin m → R[X]) :
    foldedWronskian γ (fun r : Fin n ↦ f ((finCongr h).symm r)) = foldedWronskian γ f := by
  subst h
  rfl

private lemma basis_transition_det_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m : ℕ} (b₁ b₂ : Module.Basis (Fin m) F V) :
    ∃ A : Matrix (Fin m) (Fin m) F,
      (∀ r, b₂ r = ∑ q, A q r • b₁ q) ∧ A.det ≠ 0 := by
  let A : Matrix (Fin m) (Fin m) F := Matrix.of fun q r ↦ b₁.repr (b₂ r) q
  let B : Matrix (Fin m) (Fin m) F := Matrix.of fun p q ↦ b₂.repr (b₁ q) p
  have hlin : ∀ r, b₂ r = ∑ q, A q r • b₁ q := fun r ↦ by
    simp [A]
  have hBA : B * A = 1 := by
    ext p r
    rw [Matrix.mul_apply, Matrix.one_apply]
    let φ : V →ₗ[F] F := (Finsupp.lapply p).comp b₂.repr.toLinearMap
    have hcongr : ∑ q : Fin m, B p q * A q r = φ (∑ q : Fin m, A q r • b₁ q) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [φ, B, mul_comm]
    rw [hcongr, ← hlin r]
    simp [φ, Finsupp.single_apply, eq_comm]
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hdet : (B * A).det = (1 : Matrix (Fin m) (Fin m) F).det := congrArg Matrix.det hBA
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at hdet
    exact zero_ne_one hdet
  exact ⟨A, hlin, hAdet⟩

private lemma monic_norm_C_mul {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (P : F[X]) :
    C (C c * P).leadingCoeff⁻¹ * (C c * P) = C P.leadingCoeff⁻¹ * P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hlead : (C c * P).leadingCoeff = c * P.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]
    have hPlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hcoeff : (c * P.leadingCoeff)⁻¹ * c = P.leadingCoeff⁻¹ := by
      field_simp
    rw [hlead, ← mul_assoc, ← C_mul, hcoeff]

/-- Well-definedness of geometric polynomials (`lem:geometric_poly`): the monic normalization of
the folded Wronskian of any `Fin m`-basis `b` of `V` equals `foldedGeometricPolyOfSubspace γ V`. -/
theorem foldedGeometricPolyOfSubspace_eq_of_basis {F : Type*} [Field F] {k m : ℕ}
    (γ : F) (V : Submodule F (Polynomial.degreeLT F k)) (b : Module.Basis (Fin m) F V) :
    C (foldedWronskian γ fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X])).leadingCoeff⁻¹ *
        foldedWronskian γ (fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X])) =
      foldedGeometricPolyOfSubspace γ V := by
  let _ : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT k
  have hm : Module.finrank F V = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let b₀ : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let b' : Module.Basis (Fin m) F V := b₀.reindex (finCongr hm)
  obtain ⟨A, hlin, hAdet⟩ := basis_transition_det_ne_zero b' b
  let uPoly : Fin m → F[X] := fun r ↦ ((b' r : Polynomial.degreeLT F k) : F[X])
  let vPoly : Fin m → F[X] := fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X])
  have hv_eq : vPoly = fun r ↦ ∑ q, A q r • uPoly q := by
    ext1 r
    have h' := congrArg (fun x : V ↦ ((x : Polynomial.degreeLT F k) : F[X])) (hlin r)
    simpa [vPoly, uPoly, map_sum, map_smul] using h'
  have hW : foldedWronskian γ vPoly = C A.det * foldedWronskian γ uPoly := by
    rw [hv_eq, foldedWronskian_mul_matrix]
  have hnorm : C (foldedWronskian γ vPoly).leadingCoeff⁻¹ * foldedWronskian γ vPoly =
      C (foldedWronskian γ uPoly).leadingCoeff⁻¹ * foldedWronskian γ uPoly := by
    rw [hW]
    exact monic_norm_C_mul hAdet (foldedWronskian γ uPoly)
  have hu_eq :
      foldedWronskian γ uPoly =
        foldedWronskian γ fun r ↦ ((b₀ r : Polynomial.degreeLT F k) : F[X]) := by
    have hfun : uPoly = fun r : Fin m ↦
        ((b₀ ((finCongr hm).symm r) : Polynomial.degreeLT F k) : F[X]) := by
      ext1 r
      simp [uPoly, b']
    rw [hfun]
    exact foldedWronskian_finCongr hm γ fun r ↦ ((b₀ r : Polynomial.degreeLT F k) : F[X])
  rw [foldedGeometricPolyOfSubspace_def]
  change C (foldedWronskian γ vPoly).leadingCoeff⁻¹ * foldedWronskian γ vPoly = _
  rw [hnorm, hu_eq]

/-- Under `Function.Injective (fun d : Fin k ↦ γ ^ (d : ℕ))`, the geometric polynomial of any
subspace `V ≤ Polynomial.degreeLT F k` is monic. -/
theorem foldedGeometricPolyOfSubspace_monic {F : Type*} [Field F] {k : ℕ}
    {γ : F} (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (V : Submodule F (Polynomial.degreeLT F k)) :
    (foldedGeometricPolyOfSubspace γ V).Monic := by
  let _ : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT k
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let bPoly : Fin (Module.finrank F V) → Polynomial.degreeLT F k := fun r ↦ (b r : _)
  have hbLI : LinearIndependent F fun r ↦ (bPoly r : F[X]) := by
    have h1 : LinearIndependent F bPoly :=
      b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    exact h1.map' (Polynomial.degreeLT F k).subtype (Submodule.ker_subtype _)
  have hP0 : foldedWronskian γ (fun r ↦ (bPoly r : F[X])) ≠ 0 :=
    (linearIndependent_iff_foldedWronskian_ne_zero γ (fun r ↦ (bPoly r).2) hγ).mp hbLI
  have hlead0 : (foldedWronskian γ fun r ↦ (bPoly r : F[X])).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr hP0
  rw [foldedGeometricPolyOfSubspace_def, Monic, leadingCoeff_mul, leadingCoeff_C,
    inv_mul_cancel₀ hlead0]

/-- Well-definedness and monicity of geometric polynomials (`lem:geometric_poly`): under `hγ`,
`foldedGeometricPolyOfSubspace γ V` is monic and equals the monic normalization of the folded
Wronskian of any `Fin m`-basis `b` of `V`. -/
theorem lem_geometric_poly {F : Type*} [Field F] {k m : ℕ}
    {γ : F} (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (V : Submodule F (Polynomial.degreeLT F k)) (b : Module.Basis (Fin m) F V) :
    (foldedGeometricPolyOfSubspace γ V).Monic ∧
      C (foldedWronskian γ fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X])).leadingCoeff⁻¹ *
          foldedWronskian γ (fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X])) =
        foldedGeometricPolyOfSubspace γ V :=
  ⟨foldedGeometricPolyOfSubspace_monic hγ V, foldedGeometricPolyOfSubspace_eq_of_basis γ V b⟩

/-- Under `Function.Injective (fun d : Fin k ↦ γ ^ (d : ℕ))`, the geometric polynomial of any
subspace `V` is nonzero. -/
theorem foldedGeometricPolyOfSubspace_ne_zero {F : Type*} [Field F] {k : ℕ}
    {γ : F} (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (V : Submodule F (Polynomial.degreeLT F k)) :
    foldedGeometricPolyOfSubspace γ V ≠ 0 :=
  (foldedGeometricPolyOfSubspace_monic hγ V).ne_zero

/-- The degree of `foldedGeometricPolyOfSubspace γ V` is at most `(Module.finrank F V) * (k - 1)`.
-/
theorem foldedGeometricPolyOfSubspace_natDegree_le {F : Type*} [Field F] {k : ℕ}
    (γ : F) (V : Submodule F (Polynomial.degreeLT F k)) :
    (foldedGeometricPolyOfSubspace γ V).natDegree ≤ Module.finrank F V * (k - 1) := by
  let _ : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT k
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let bPoly : Fin (Module.finrank F V) → Polynomial.degreeLT F k := fun r ↦ (b r : _)
  rw [foldedGeometricPolyOfSubspace_def]
  exact (natDegree_C_mul_le _ _).trans (natDegree_foldedWronskian_le_of_degreeLT γ bPoly)

/-- Under `hγ`, `foldedGeometricPoly γ S` is monic. -/
theorem foldedGeometricPoly_monic {F : Type*} [Field F] {k : ℕ}
    {γ : F} (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (S : Finset (Polynomial.degreeLT F k)) :
    (foldedGeometricPoly γ S).Monic :=
  foldedGeometricPolyOfSubspace_monic hγ _

/-- Under `hγ`, `foldedGeometricPoly γ S` is nonzero. -/
theorem foldedGeometricPoly_ne_zero {F : Type*} [Field F] {k : ℕ}
    {γ : F} (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (S : Finset (Polynomial.degreeLT F k)) :
    foldedGeometricPoly γ S ≠ 0 :=
  foldedGeometricPolyOfSubspace_ne_zero hγ _

/-- The degree of `foldedGeometricPoly γ S` is at most `finrank (span S) * (k - 1)`. -/
theorem foldedGeometricPoly_natDegree_le {F : Type*} [Field F] {k : ℕ}
    (γ : F) (S : Finset (Polynomial.degreeLT F k)) :
    (foldedGeometricPoly γ S).natDegree ≤
      Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) * (k - 1) :=
  foldedGeometricPolyOfSubspace_natDegree_le γ _

end GeometricPolynomial

/-! ### Root multiplicity lower bound from geometric agreement hypergraphs (`thm:lower_bound_root`)
-/

section LowerBoundRoot

private lemma exists_basis_extending_linearIndependent {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    {t : ℕ} {h : Fin t → V} (hli : LinearIndependent F h) :
    ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V)
      (s₀ : Finset (Fin (Module.finrank F V))),
      s₀.card = t ∧ ∀ r ∈ s₀, ∃ u : Fin t, b r = h u := by
  let U : Submodule F V := Submodule.span F (Set.range h)
  have hdimU : Module.finrank F U = t := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have htℓ : t ≤ Module.finrank F V := by
    rw [← hdimU]
    exact Submodule.finrank_le U
  obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
  let eProd : (U × U') ≃ₗ[F] V := Submodule.prodEquivOfIsCompl U U' hUU'
  have hdimU' : Module.finrank F U' = Module.finrank F V - t := by
    have hsum : Module.finrank F U + Module.finrank F U' = Module.finrank F V := by
      rw [← eProd.finrank_eq, Module.finrank_prod]
    omega
  let bU : Module.Basis (Fin t) F U := Module.Basis.span hli
  let bU' : Module.Basis (Fin (Module.finrank F V - t)) F U' :=
    Module.finBasisOfFinrankEq F U' hdimU'
  let bSum : Module.Basis (Fin t ⊕ Fin (Module.finrank F V - t)) F V := (bU.prod bU').map eProd
  let eFin : Fin t ⊕ Fin (Module.finrank F V - t) ≃ Fin (Module.finrank F V) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let b : Module.Basis (Fin (Module.finrank F V)) F V := bSum.reindex eFin
  let s₀ : Finset (Fin (Module.finrank F V)) := Finset.univ.image (eFin ∘ Sum.inl)
  refine ⟨b, s₀, ?_, ?_⟩
  · dsimp only [s₀]
    rw [Finset.card_image_of_injective _ (eFin.injective.comp Sum.inl_injective),
      Finset.card_univ, Fintype.card_fin]
  · intro r hr
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨u, ?_⟩
    have h1 : b (eFin (Sum.inl u)) = eProd (bU u, 0) := by
      simp [b, bSum]
    have h2 : eProd (bU u, 0) = (bU u : V) := by
      simp [eProd]
    have h3 : (bU u : V) = h u :=
      congrArg Subtype.val (Module.Basis.span_apply hli u)
    exact h1.trans (h2.trans h3)

/-- Pointwise divisibility for `thm:lower_bound_root`: for each coordinate `i : ι` and shift
`j : Fin (s + 1 - ℓ)`, `(X - C (γ ^ (j : ℕ) * α i)) ^ affineDim F (E i)` divides
`foldedGeometricPoly γ S`. -/
theorem thm_lower_bound_root_dvd {ι F : Type*} [Field F] [DecidableEq F]
    {s k : ℕ} {γ : F} {α : ι → F}
    (S : Finset (Polynomial.degreeLT F k))
    (y : ι → Fin s → F)
    (hℓ : Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) ≤ s)
    (i : ι)
    (j : Fin (s + 1 - Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))))) :
    (X - C (γ ^ (j : ℕ) * α i)) ^
        affineDim F (agreementEdge (frsEvalLinearMap s γ α k) y (insert 0 S) i) ∣
      foldedGeometricPoly γ S := by
  classical
  let V : Submodule F (Polynomial.degreeLT F k) := Submodule.span F (S : Set _)
  let ℓ : ℕ := Module.finrank F V
  let E := agreementEdge (frsEvalLinearMap s γ α k) y (insert 0 S)
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓpos
  · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hℓ0
    have hEsub : E i ⊆ {(0 : Polynomial.degreeLT F k)} := by
      intro v hv
      have hv_ins := agreementEdge_subset _ _ _ _ hv
      rcases Finset.mem_insert.mp hv_ins with rfl | hvS
      · exact Finset.mem_singleton_self (0 : Polynomial.degreeLT F k)
      · have hvV : v ∈ V := Submodule.subset_span hvS
        rw [hVbot, Submodule.mem_bot] at hvV
        exact hvV ▸ Finset.mem_singleton_self (0 : Polynomial.degreeLT F k)
    have hdim0 : affineDim F (E i) = 0 := by
      have hle := affineDim_le_card_sub_one F (E i)
      have hc : (E i).card ≤ 1 := (Finset.card_le_card hEsub).trans (by simp)
      omega
    change (X - C (γ ^ (j : ℕ) * α i)) ^ affineDim F (E i) ∣ foldedGeometricPoly γ S
    rw [hdim0, pow_zero]
    exact one_dvd _
  rcases (E i).eq_empty_or_nonempty with hEe | hEne
  · simp [E, hEe]
  let t : ℕ := affineDim F (E i)
  obtain ⟨g₀, hg₀, g, hg, hli⟩ := exists_linearIndependent_sub_of_affineDim F hEne (rfl : _ = t)
  have hmemV : ∀ v ∈ insert (0 : Polynomial.degreeLT F k) S, v ∈ V := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact V.zero_mem
    · exact Submodule.subset_span hvS
  let hV : Fin t → V := fun u ↦
    ⟨g u - g₀, V.sub_mem (hmemV _ (agreementEdge_subset _ _ _ _ (hg u)))
      (hmemV _ (agreementEdge_subset _ _ _ _ hg₀))⟩
  have hliV : LinearIndependent F hV := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert hli using 1
    funext u
    rfl
  let _ : Module.Finite F (Polynomial.degreeLT F k) := finite_degreeLT k
  obtain ⟨b, s₀, hs₀card, hbs₀⟩ := exists_basis_extending_linearIndependent hliV
  have hgeom := foldedGeometricPolyOfSubspace_eq_of_basis γ V b
  have hdvd_b : (X - C (γ ^ (j : ℕ) * α i)) ^ s₀.card ∣
      foldedWronskian γ fun r ↦ ((b r : Polynomial.degreeLT F k) : F[X]) := by
    refine pow_X_sub_C_dvd_foldedWronskian γ _ s₀ (γ ^ (j : ℕ) * α i) ?_
    intro r hr row
    obtain ⟨u, hbu⟩ := hbs₀ r hr
    have hgu : frsEvalLinearMap s γ α k (g u) i = y i := (mem_agreementEdge.mp (hg u)).2
    have hg0 : frsEvalLinearMap s γ α k g₀ i = y i := (mem_agreementEdge.mp hg₀).2
    have hidx : (row : ℕ) + (j : ℕ) < s := by
      have h1 : (row : ℕ) ≤ ℓ - 1 := Nat.le_pred_of_lt row.isLt
      have h2 : (j : ℕ) < s + 1 - ℓ := j.isLt
      have hℓ' : ℓ ≤ s := hℓ
      omega
    let m : Fin s := ⟨(row : ℕ) + (j : ℕ), hidx⟩
    have hval : ((g u - g₀ : Polynomial.degreeLT F k) : F[X]).eval
        (γ ^ (row : ℕ) * (γ ^ (j : ℕ) * α i)) = 0 := by
      have hm1 : (g u).1.eval (γ ^ (m : ℕ) * α i) = y i m := by
        simpa [frsEvalLinearMap_apply] using congrFun hgu m
      have hm0 : g₀.1.eval (γ ^ (m : ℕ) * α i) = y i m := by
        simpa [frsEvalLinearMap_apply] using congrFun hg0 m
      rw [← mul_assoc, ← pow_add]
      change (g u - g₀).1.eval (γ ^ (m : ℕ) * α i) = 0
      rw [Submodule.coe_sub, eval_sub, hm1, hm0, sub_self]
    have hcoe : ((b r : Polynomial.degreeLT F k) : F[X]) =
        ((g u - g₀ : Polynomial.degreeLT F k) : F[X]) := by
      have := congrArg (fun x : V ↦ ((x : Polynomial.degreeLT F k) : F[X])) hbu
      simpa [hV] using this
    rw [hcoe]
    exact hval
  change (X - C (γ ^ (j : ℕ) * α i)) ^ t ∣ foldedGeometricPoly γ S
  rw [foldedGeometricPoly_def, ← hgeom]
  rw [hs₀card] at hdvd_b
  exact dvd_mul_of_dvd_right hdvd_b _

private lemma sum_multiset_count_image_le {α β : Type*} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : Finset α) (m : Multiset β) :
    ∑ x ∈ s, Multiset.count (f x) m ≤ Multiset.card m := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons b m ih =>
    by_cases hmem : ∃ x ∈ s, f x = b
    · obtain ⟨x₀, hx₀, rfl⟩ := hmem
      have hsplit :
          ∑ x ∈ s, Multiset.count (f x) (f x₀ ::ₘ m) =
            (∑ x ∈ s, Multiset.count (f x) m) + 1 := by
        have hpt : ∀ x ∈ s,
            Multiset.count (f x) (f x₀ ::ₘ m) =
              Multiset.count (f x) m + if x = x₀ then 1 else 0 := by
          intro x _
          rw [Multiset.count_cons]
          by_cases hxx₀ : x = x₀
          · subst hxx₀; simp
          · have hfne : f x ≠ f x₀ := fun h ↦ hxx₀ (hf h)
            simp [hfne, hxx₀]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr (fun h ↦ (h hx₀).elim)]
      rw [hsplit, Multiset.card_cons]
      omega
    · have hpt : ∀ x ∈ s, Multiset.count (f x) (b ::ₘ m) = Multiset.count (f x) m := by
        intro x hx
        have hne : b ≠ f x := fun h ↦ hmem ⟨x, hx, h.symm⟩
        rw [Multiset.count_cons_of_ne (Ne.symm hne)]
      rw [Finset.sum_congr rfl hpt, Multiset.card_cons]
      omega

/-- Root-multiplicity lower bound (`thm:lower_bound_root`): `(s + 1 - ℓ) * ∑ i, affineDim F (E i)`
is bounded above by the root multiplicity sum, by `Multiset.card (foldedGeometricPoly γ S).roots`,
and by `(foldedGeometricPoly γ S).natDegree`. -/
theorem thm_lower_bound_root {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {s k : ℕ} {γ : F} {α : ι → F}
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α)
    (S : Finset (Polynomial.degreeLT F k))
    (y : ι → Fin s → F)
    (hℓ : Module.finrank F (Submodule.span F (S : Set (Polynomial.degreeLT F k))) ≤ s) :
    let V := Submodule.span F (S : Set (Polynomial.degreeLT F k))
    let ℓ := Module.finrank F V
    let E := agreementEdge (frsEvalLinearMap s γ α k) y (insert 0 S)
    let P := foldedGeometricPoly γ S
    (s + 1 - ℓ) * ∑ i : ι, affineDim F (E i) ≤
        ∑ p : ι × Fin (s + 1 - ℓ), P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) ∧
      ∑ p : ι × Fin (s + 1 - ℓ), P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) ≤
        Multiset.card P.roots ∧
      Multiset.card P.roots ≤ P.natDegree := by
  dsimp only
  let V : Submodule F (Polynomial.degreeLT F k) := Submodule.span F (S : Set _)
  set ℓ : ℕ := Module.finrank F V
  let E := agreementEdge (frsEvalLinearMap s γ α k) y (insert 0 S)
  let P := foldedGeometricPoly γ S
  have hP0 : P ≠ 0 := foldedGeometricPoly_ne_zero hγ S
  have hcard : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓpos
  · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hℓ0
    have hdim0 : ∀ i : ι, affineDim F (E i) = 0 := by
      intro i
      have hEsub : E i ⊆ {(0 : Polynomial.degreeLT F k)} := by
        intro v hv
        rcases Finset.mem_insert.mp (agreementEdge_subset _ _ _ _ hv) with rfl | hvS
        · exact Finset.mem_singleton_self (0 : Polynomial.degreeLT F k)
        · have hvV : v ∈ V := Submodule.subset_span hvS
          rw [hVbot, Submodule.mem_bot] at hvV
          exact hvV ▸ Finset.mem_singleton_self (0 : Polynomial.degreeLT F k)
      have hc : (E i).card ≤ 1 := (Finset.card_le_card hEsub).trans (by simp)
      have hle := affineDim_le_card_sub_one F (E i)
      omega
    have hP1 : P = 1 := by
      have hdeg0 : P.natDegree = 0 := by
        have hle := foldedGeometricPoly_natDegree_le γ S
        change P.natDegree ≤ ℓ * (k - 1) at hle
        rw [hℓ0, zero_mul] at hle
        omega
      have hmon : P.Monic := foldedGeometricPoly_monic hγ S
      have hlc : P.coeff 0 = 1 := by
        rw [← hdeg0, Polynomial.coeff_natDegree]
        exact hmon.leadingCoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hlc, C_1]
    have hsum0 : (s + 1 - ℓ) * ∑ i : ι, affineDim F (E i) = 0 := by
      simp [hdim0]
    have hmult0 :
        ∑ p : ι × Fin (s + 1 - ℓ), P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) = 0 := by
      simp [P, hP1]
    have hroots0 : Multiset.card P.roots = 0 := by
      simp [P, hP1]
    change (s + 1 - ℓ) * ∑ i : ι, affineDim F (E i) ≤
        ∑ p : ι × Fin (s + 1 - ℓ), P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) ∧
      ∑ p : ι × Fin (s + 1 - ℓ), P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) ≤
        Multiset.card P.roots ∧
      Multiset.card P.roots ≤ P.natDegree
    rw [hsum0, hmult0]
    exact ⟨le_rfl, by rw [hroots0], hcard⟩
  have hmul_sum : (s + 1 - ℓ) * ∑ i : ι, affineDim F (E i) =
      ∑ p : ι × Fin (s + 1 - ℓ), affineDim F (E p.1) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  have hpt : ∀ p : ι × Fin (s + 1 - ℓ),
      affineDim F (E p.1) ≤ P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) := by
    intro p
    exact (Polynomial.le_rootMultiplicity_iff hP0).mpr (thm_lower_bound_root_dvd S y hℓ p.1 p.2)
  have h1 : (s + 1 - ℓ) * ∑ i : ι, affineDim F (E i) ≤
      ∑ p : ι × Fin (s + 1 - ℓ), P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) := by
    rw [hmul_sum]
    exact Finset.sum_le_sum fun p _ ↦ hpt p
  let pts : ι × Fin (s + 1 - ℓ) → F := fun p ↦ γ ^ (p.2 : ℕ) * α p.1
  have hpts_inj : Function.Injective pts := by
    intro p₁ p₂ heq
    have hj1 : (p₁.2 : ℕ) < s := by have := p₁.2.isLt; omega
    have hj2 : (p₂.2 : ℕ) < s := by have := p₂.2.isLt; omega
    have hin := (isAppropriateEvalPoints_iff.mp hα) p₁.1 p₂.1
      ⟨(p₁.2 : ℕ), hj1⟩ ⟨(p₂.2 : ℕ), hj2⟩ heq
    exact Prod.ext hin.1 (Fin.ext (by simpa using congrArg Fin.val hin.2))
  have h2 : ∑ p : ι × Fin (s + 1 - ℓ), P.rootMultiplicity (γ ^ (p.2 : ℕ) * α p.1) ≤
      Multiset.card P.roots := by
    simp_rw [← Polynomial.count_roots]
    exact sum_multiset_count_image_le pts hpts_inj Finset.univ P.roots
  exact ⟨h1, h2, hcard⟩

end LowerBoundRoot

/-! ### Non-distinctness criterion for heavy hypergraphs (`lem:non_distinct`) -/

section NonDistinct

/-- A finite set `S ⊆ Polynomial.degreeLT F k` with `2 ≤ S.card ≤ s + 1` cannot have geometric
agreement hypergraph weight at least `(S.card - 1) * k / (s + 2 - S.card)` (`lem:non_distinct`).
-/
theorem false_of_hypergraphWeight_ge_frs {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {s k : ℕ} {γ : F} {α : ι → F}
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α)
    (y : ι → Fin s → F)
    {S : Finset (Polynomial.degreeLT F k)} (hS2 : 2 ≤ S.card) (hSs : S.card ≤ s + 1)
    (hwt : ((S.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - S.card : ℕ) : ℝ) ≤
      (hypergraphWeight (agreementEdge (frsEvalLinearMap s γ α k) y S) : ℝ)) :
    False := by
  classical
  let E := agreementEdge (frsEvalLinearMap s γ α k) y S
  have hES : ∀ i, E i ⊆ S := fun i ↦ agreementEdge_subset _ _ _ i
  obtain ⟨S₀, _, hS₀2, hS₀heavy, hS₀proper⟩ :=
    exists_minimal_heavy_subset S hS2 s (k : ℝ) E hES hwt
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  have hERes_sub : ∀ i, restrictEdges E S₀ i ⊆ S₀ := fun i ↦ restrictEdges_subset_right E S₀ i
  have hshift := minimal_heavy_shift_sub hv₀ s (k : ℝ) hERes_sub hS₀heavy (fun H hHS₀ hH2 ↦ by
    have heq : restrictEdges (restrictEdges E S₀) H = restrictEdges E H :=
      restrictEdges_restrictEdges_of_subset E hHS₀.subset
    rw [heq]
    exact hS₀proper H hHS₀ hH2)
  dsimp only at hshift
  obtain ⟨h0F, hFcard, hins, _, hFheavy, hFproper⟩ := hshift
  set F_set : Finset (Polynomial.degreeLT F k) := (S₀.erase v₀).image (· - v₀)
  let E' : ι → Finset (Polynomial.degreeLT F k) := fun i ↦ (restrictEdges E S₀ i).image (· - v₀)
  have hS₀leS : S₀.card ≤ s + 1 := (Finset.card_le_card ‹S₀ ⊆ S›).trans hSs
  have hL1 : 1 ≤ F_set.card := by omega
  have hLs : F_set.card ≤ s := by omega
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hE'eq : E' = agreementEdge (frsEvalLinearMap s γ α k)
      (y - frsEvalLinearMap s γ α k v₀) (insert 0 F_set) := by
    funext i
    dsimp only [E']
    rw [hins, restrictEdges_agreementEdge (frsEvalLinearMap s γ α k) y ‹S₀ ⊆ S› i,
      ← agreementEdge_image_sub (frsEvalLinearMap s γ α k) y S₀ v₀ i]
  have hE'sub : ∀ i, E' i ⊆ insert 0 F_set := fun i ↦ by
    rw [hE'eq]
    exact agreementEdge_subset _ _ _ i
  set ℓ : ℕ := Module.finrank F (Submodule.span F (F_set : Set (Polynomial.degreeLT F k)))
  have hℓpos : 1 ≤ ℓ := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hL1
    have hle : (F ∙ v) ≤ Submodule.span F (F_set : Set (Polynomial.degreeLT F k)) :=
      (Submodule.span_singleton_le_iff_mem v _).mpr (Submodule.subset_span hv)
    have : Module.Finite F (Submodule.span F (F_set : Set (Polynomial.degreeLT F k))) :=
      Module.Finite.span_of_finite F F_set.finite_toSet
    have h1 := finrank_le_of_le_of_finite hle
    rw [finrank_span_singleton (h0F v hv)] at h1
    exact h1
  have hkpos : 1 ≤ k := by
    by_contra hk0'
    have hkeq : k = 0 := by omega
    subst hkeq
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hL1
    have hv0 : v = 0 := by
      ext1
      have hdeg := Polynomial.mem_degreeLT.mp v.2
      exact Polynomial.degree_eq_bot.mp (by
        cases hd : v.1.degree with
        | bot => rfl
        | coe d =>
          rw [hd] at hdeg
          exact absurd hdeg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
    exact h0F v hv hv0
  have hℓleL : ℓ ≤ F_set.card := finrank_span_finset_le_card F_set
  have hℓles : ℓ ≤ s := hℓleL.trans hLs
  have hFheavy' : ((F_set.card : ℕ) : ℝ) * (k : ℝ) / ((s - F_set.card + 1 : ℕ) : ℝ) ≤
      (hypergraphWeight E' : ℝ) := by
    rwa [show s - F_set.card + 1 = s + 1 - F_set.card by omega]
  have hmul_lb : (ℓ : ℝ) * (k : ℝ) ≤
      ((s - ℓ + 1 : ℕ) : ℝ) * ∑ i : ι, (affineDim F (E' i) : ℝ) :=
    mul_sum_affineDim_ge_of_minimal_heavy F F_set h0F hL1 hLs hk0 E' hE'sub hFheavy' hFproper
  have hroot := thm_lower_bound_root hγ hα F_set (y - frsEvalLinearMap s γ α k v₀) hℓles
  dsimp only at hroot
  rw [← hE'eq] at hroot
  have hdeg_ub := foldedGeometricPoly_natDegree_le γ F_set
  have hnat_ub : (s - ℓ + 1) * ∑ i : ι, affineDim F (E' i) ≤ ℓ * (k - 1) := by
    have hsub : s + 1 - ℓ = s - ℓ + 1 := by omega
    rw [← hsub]
    exact hroot.1.trans (hroot.2.1.trans (hroot.2.2.trans hdeg_ub))
  have hreal_ub : ((s - ℓ + 1 : ℕ) : ℝ) * ∑ i : ι, (affineDim F (E' i) : ℝ) ≤
      ((ℓ * (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat_ub
  have hlt_real : ((ℓ * (k - 1) : ℕ) : ℝ) < (ℓ : ℝ) * (k : ℝ) := by
    have hnat_lt : ℓ * (k - 1) < ℓ * k := Nat.mul_lt_mul_of_pos_left (by omega) hℓpos
    exact_mod_cast hnat_lt
  linarith

/-- Tuple formulation of `lem:non_distinct`: if `m` polynomials in `Polynomial.degreeLT F k`
(`2 ≤ m ≤ s + 1`) form an agreement hypergraph of weight at least `(m - 1) * k / (s - m + 2)`,
they cannot be pairwise distinct. -/
theorem lem_non_distinct {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {s k m : ℕ} {γ : F} {α : ι → F}
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α)
    (y : ι → Fin s → F) (f : Fin m → Polynomial.degreeLT F k)
    (hm2 : 2 ≤ m) (hms : m ≤ s + 1)
    (hwt : ((m - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - m : ℕ) : ℝ) ≤
      (hypergraphWeight (agreementEdge (frsEvalLinearMap s γ α k) y (Finset.univ.image f)) : ℝ)) :
    ¬ Function.Injective f := by
  classical
  intro hinj
  have hcard : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hS2 : 2 ≤ (Finset.univ.image f).card := hcard.symm ▸ hm2
  have hSs : (Finset.univ.image f).card ≤ s + 1 := hcard.symm ▸ hms
  have hwt' :
      (((Finset.univ.image f).card - 1 : ℕ) : ℝ) * (k : ℝ) /
          ((s + 2 - (Finset.univ.image f).card : ℕ) : ℝ) ≤
        (hypergraphWeight (agreementEdge (frsEvalLinearMap s γ α k) y (Finset.univ.image f)) :
          ℝ) := by
    simpa [hcard] using hwt
  exact false_of_hypergraphWeight_ge_frs hγ hα y hS2 hSs hwt'

end NonDistinct

/-! ### Relaxed generalized Singleton bound for folded RS codes (`thm:main`, `thm:main_restate`) -/

section MainTheorem

/-- General form of `thm:main` assuming only `Function.Injective (fun d : Fin k ↦ γ ^ (d : ℕ))`
and `1 ≤ k ≤ s * Fintype.card ι`: `foldedReedSolomonCode s γ α k` is average-radius
list-decodable at radius `(L / (L + 1)) * (1 - s * R / (s - L + 1))` with list size `L`. -/
theorem isAverageRadiusListDecodable_frs_of_injective_pow {ι F : Type*}
    [Field F] [Fintype ι] [DecidableEq F]
    {s L k : ℕ} {γ : F} {α : ι → F}
    (hs : 1 ≤ s) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι)
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F))
      ((L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L := by
  classical
  dsimp only
  set n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, mul_zero] at hk
    omega
  rw [isAverageRadiusListDecodable_iff_sum_agreement_lt]
  intro y T hTC hTcard
  by_contra hnotlt
  push Not at hnotlt
  set R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
  set ρ : ℝ := (L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
  let enc := foldedReedSolomonEncodingEquiv hα hk
  let S : Finset (Polynomial.degreeLT F k) :=
    T.attach.image fun x ↦ enc.symm ⟨x.1, hTC x.2⟩
  have hS_inj : Function.Injective fun x : T ↦ enc.symm ⟨x.1, hTC x.2⟩ := by
    intro x₁ x₂ h
    have heq : (⟨x₁.1, hTC x₁.2⟩ : foldedReedSolomonCode s γ α k) = ⟨x₂.1, hTC x₂.2⟩ :=
      enc.symm.injective h
    exact Subtype.ext (congrArg (fun z : foldedReedSolomonCode s γ α k ↦ (z : ι → Fin s → F)) heq)
  have hScard : S.card = L + 1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_attach, hTcard]
  have hsum_agr :
      ∑ x ∈ T, (agreementFinset x (fun i ↦ {y i})).card =
        ∑ v ∈ S, (Finset.univ.filter fun i ↦ frsEvalLinearMap s γ α k v i = y i).card := by
    dsimp only [S]
    rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ hS_inj h)]
    have hattach := Finset.sum_attach T fun x ↦ (agreementFinset x (fun i ↦ {y i})).card
    rw [← hattach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hval : frsEvalLinearMap s γ α k (enc.symm ⟨x.1, hTC x.2⟩) = x.1 :=
      frsEvalLinearMap_foldedReedSolomonEncodingEquiv_symm hα hk ⟨x.1, hTC x.2⟩
    simp only [agreementFinset_def, Finset.mem_singleton, hval]
  have hdouble :
      ∑ x ∈ T, (agreementFinset x (fun i ↦ {y i})).card ≤
        hypergraphWeight (agreementEdge (frsEvalLinearMap s γ α k) y S) + n := by
    rw [hsum_agr]
    exact sum_card_agreement_le_hypergraphWeight_add (frsEvalLinearMap s γ α k) y S
  have hdoubleR :
      ∑ x ∈ T, ((agreementFinset x (fun i ↦ {y i})).card : ℝ) ≤
        (hypergraphWeight (agreementEdge (frsEvalLinearMap s γ α k) y S) : ℝ) + (n : ℝ) := by
    exact_mod_cast hdouble
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hL1R : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hdenR : (0 : ℝ) < ((s - L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_id : (s : ℝ) * R * (n : ℝ) = (k : ℝ) := by
    dsimp only [R]
    rw [Nat.cast_mul]
    field_simp
  have hlhs_eq : (L + 1 : ℝ) * (1 - ρ) * (n : ℝ) =
      (n : ℝ) + (L : ℝ) * (k : ℝ) / ((s - L + 1 : ℕ) : ℝ) := by
    dsimp only [ρ]
    calc
      (L + 1 : ℝ) * (1 - (L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) *
          (n : ℝ)
          = ((L + 1 : ℝ) - (L : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) * (n : ℝ) := by
            field_simp
      _ = (n : ℝ) + (L : ℝ) * ((s : ℝ) * R * (n : ℝ)) / ((s - L + 1 : ℕ) : ℝ) := by ring
      _ = (n : ℝ) + (L : ℝ) * (k : ℝ) / ((s - L + 1 : ℕ) : ℝ) := by rw [hmul_id]
  have hwt :
      ((S.card - 1 : ℕ) : ℝ) * (k : ℝ) / ((s + 2 - S.card : ℕ) : ℝ) ≤
        (hypergraphWeight (agreementEdge (frsEvalLinearMap s γ α k) y S) : ℝ) := by
    have hsub1 : S.card - 1 = L := by omega
    have hsub2 : s + 2 - S.card = s - L + 1 := by omega
    rw [hsub1, hsub2]
    linarith
  exact false_of_hypergraphWeight_ge_frs hγ hα y (by omega) (by omega) hwt

/-- Alias for `isAverageRadiusListDecodable_frs_of_injective_pow`. -/
theorem thm_main_of_injective_pow {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {s L k : ℕ} {γ : F} {α : ι → F}
    (hs : 1 ≤ s) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι)
    (hγ : Function.Injective fun d : Fin k ↦ γ ^ (d : ℕ))
    (hα : IsAppropriateEvalPoints s γ α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F))
      ((L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L :=
  isAverageRadiusListDecodable_frs_of_injective_pow hs hL1 hLs hk1 hk hγ hα

/-- **Theorem 1.2 (`thm:main`)**: For any integers `s, L ≥ 1` with `L ≤ s`,
`1 ≤ k ≤ Fintype.card ι`, multiplicative generator `γ` of `Fˣ`, and appropriate evaluation points
`α : ι → F`, the folded Reed-Solomon code is
`((L / (L + 1)) * (1 - s * R / (s - L + 1)), L)`-average-radius list-decodable. -/
theorem thm_main {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {s L k : ℕ} {γ : Fˣ} {α : ι → F}
    (hs : 1 ≤ s) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      ((L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L := by
  let _ := Fintype.ofFinite F
  dsimp only
  have hksn : k ≤ s * Fintype.card ι := hk.trans (Nat.le_mul_of_pos_left _ hs)
  rcases Nat.lt_or_ge k (Fintype.card F) with hkF | hkF
  · exact isAverageRadiusListDecodable_frs_of_injective_pow hs hL1 hLs hk1 hksn
      (injective_pow_of_zpowers_eq_top hγ hkF) hα
  · have hsnF : s * Fintype.card ι ≤ Fintype.card F := hα.card_le_card
    by_cases hs2 : 2 ≤ s
    · have hlt := hα.mul_card_lt_card hs2 (Units.ne_zero γ)
      omega
    · have hs1 : s = 1 := by omega
      have hL_eq : L = 1 := by omega
      have hcard_eq : Fintype.card ι = Fintype.card F := by
        rw [hs1, one_mul] at hsnF
        omega
      have hk_eq : k = Fintype.card ι := by omega
      have hn_pos : 0 < Fintype.card ι := by omega
      have hR1 : (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ) = 1 := by
        rw [hs1, one_mul, hk_eq]
        have hnR : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hnR]
      subst hL_eq
      have hrad0 :
          ((1 : ℕ) : ℝ) / ((1 : ℕ) + 1 : ℝ) *
              (1 - (s : ℝ) * ((k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)) /
                ((s - 1 + 1 : ℕ) : ℝ)) = 0 := by
        rw [hR1, hs1]
        norm_num
      rw [hrad0]
      exact isAverageRadiusListDecodable_zero_one _

/-- List-decodability conclusion of `thm:main`. -/
theorem thm_main_listDecodable {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {s L k : ℕ} {γ : Fˣ} {α : ι → F}
    (hs : 1 ≤ s) (hL1 : 1 ≤ L) (hLs : L ≤ s)
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      ((L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L :=
  (thm_main hs hL1 hLs hk1 hk hγ hα).isListDecodable

/-- **Theorem 2.13 (`thm:main_restate`)**: When `Fintype.card ι < Fintype.card F` (`q > n`) and
`1 ≤ L ≤ s`, `1 ≤ k`, `foldedReedSolomonCode s (γ : F) α k` is
`((L / (L + 1)) * (1 - s * R / (s - L + 1)), L)`-average-radius list-decodable. -/
theorem thm_main_restate {ι F : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    [Nonempty ι] {s L k : ℕ} {γ : Fˣ} {α : ι → F}
    (hs : 1 ≤ s) (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk1 : 1 ≤ k)
    (hqn : Fintype.card ι < Fintype.card F)
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      ((L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L := by
  dsimp only
  rcases le_or_gt k (s * Fintype.card ι) with hksn | hksn
  · have hkF : k < Fintype.card F := by
      by_cases hs2 : 2 ≤ s
      · exact hksn.trans_lt (hα.mul_card_lt_card hs2 (Units.ne_zero γ))
      · have hs1 : s = 1 := by omega
        rw [hs1, one_mul] at hksn
        exact hksn.trans_lt hqn
    exact isAverageRadiusListDecodable_frs_of_injective_pow hs hL1 hLs hk1 hksn
      (injective_pow_of_zpowers_eq_top hγ hkF) hα
  · set R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    have hsn_pos : (0 : ℝ) < ((s * Fintype.card ι : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hs Fintype.card_pos)
    have hR_gt : (1 : ℝ) < R := by
      dsimp only [R]
      rw [one_lt_div hsn_pos]
      exact_mod_cast hksn
    have hden_pos : (0 : ℝ) < ((s - L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_le : ((s - L + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (by omega : s - L + 1 ≤ s)
    have hquot_ge : (1 : ℝ) ≤ (s : ℝ) / ((s - L + 1 : ℕ) : ℝ) :=
      (one_le_div hden_pos).mpr hden_le
    have hprod_gt : (1 : ℝ) < (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ) := by
      have hmul :
          (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ) = R * ((s : ℝ) / ((s - L + 1 : ℕ) : ℝ)) := by
        ring
      rw [hmul]
      calc
        (1 : ℝ) < R := hR_gt
        _ = R * 1 := (mul_one R).symm
        _ ≤ R * ((s : ℝ) / ((s - L + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hquot_ge (by positivity)
    have hrad_neg :
        (L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ)) < 0 := by
      apply mul_neg_of_pos_of_neg
      · positivity
      · linarith
    exact isAverageRadiusListDecodable_of_neg hrad_neg L

/-- List-decodability conclusion of `thm:main_restate`. -/
theorem thm_main_restate_listDecodable {ι F : Type*}
    [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    [Nonempty ι] {s L k : ℕ} {γ : Fˣ} {α : ι → F}
    (hs : 1 ≤ s) (hL1 : 1 ≤ L) (hLs : L ≤ s) (hk1 : 1 ≤ k)
    (hqn : Fintype.card ι < Fintype.card F)
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      ((L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))) L :=
  (thm_main_restate hs hL1 hLs hk1 hqn hγ hα).isListDecodable

end MainTheorem

/-! ### Capacity-achieving parameter regimes (`cor:exact_fold`, `cor:main`, `open`) -/

section CapacityCorollaries

/-- **Corollary 2.14 (`cor:exact_fold`)**: When `1 ≤ k < s * Fintype.card ι`, `1 ≤ L`,
`(1 - R - ε) / ε < L`, and `L * (L - 1) * R / (ε * L - (1 - R - ε)) + L - 1 < s`, the folded
Reed-Solomon code is `(1 - R - ε, L)`-average-radius list-decodable (and hence list-decodable). -/
theorem cor_exact_fold {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {ε : ℝ} {s L k : ℕ} {γ : Fˣ} {α : ι → F}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hksn : k < s * Fintype.card ι) (hL1 : 1 ≤ L)
    (hL_gt : (1 - ((k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)) - ε) / ε < (L : ℝ))
    (hs_gt :
      let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
      ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) + (L : ℝ) - 1 < (s : ℝ))
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      (1 - R - ε) L := by
  let _ := Fintype.ofFinite F
  dsimp only
  dsimp only at hs_gt
  set R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, zero_mul] at hksn
    omega
  have hn_pos : 0 < Fintype.card ι := by
    by_contra hn0
    have hn_eq : Fintype.card ι = 0 := by omega
    rw [hn_eq, mul_zero] at hksn
    omega
  have hR_pos : 0 < R := by
    dsimp only [R]
    positivity
  have hD_pos : 0 < ε * (L : ℝ) - (1 - R - ε) := by
    have hmul := (div_lt_iff₀ hε).mp hL_gt
    linarith
  have hLsub1_nonneg : (0 : ℝ) ≤ (L : ℝ) - 1 := by
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  have hterm_nonneg :
      0 ≤ ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) := by
    positivity
  have hLsR : (L : ℝ) - 1 < (s : ℝ) := by linarith
  have hLs : L ≤ s := by
    by_contra hnot
    have hlt : s + 1 ≤ L := by omega
    have hltR : (s : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hlt
    linarith
  have hkF : k < Fintype.card F := by
    by_cases hs2 : 2 ≤ s
    · exact hksn.trans (hα.mul_card_lt_card hs2 (Units.ne_zero γ))
    · have hs1 : s = 1 := by omega
      rw [hs1, one_mul] at hksn
      exact hksn.trans_le (by simpa [hs1] using hα.card_le_card)
  have hmain := isAverageRadiusListDecodable_frs_of_injective_pow hs_pos hL1 hLs hk1 hksn.le
    (injective_pow_of_zpowers_eq_top hγ hkF) hα
  dsimp only at hmain
  refine hmain.mono_radius ?_
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hsL_pos : (0 : ℝ) < ((s - L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsL_eq : ((s - L + 1 : ℕ) : ℝ) = (s : ℝ) - (L : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hLs, Nat.cast_one]
  have hcross : (L : ℝ) * ((L : ℝ) - 1) * R <
      (ε * (L : ℝ) - (1 - R - ε)) * ((s - L + 1 : ℕ) : ℝ) := by
    have h1 : ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) <
        ((s - L + 1 : ℕ) : ℝ) := by
      rw [hsL_eq]
      linarith
    have h2 := (div_lt_iff₀ hD_pos).mp h1
    linarith
  have hdiff :
      (L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ)) - (1 - R - ε) =
        ((ε * (L : ℝ) - (1 - R - ε)) * ((s - L + 1 : ℕ) : ℝ) - (L : ℝ) * ((L : ℝ) - 1) * R) /
          ((L + 1 : ℝ) * ((s - L + 1 : ℕ) : ℝ)) := by
    field_simp
    rw [hsL_eq]
    ring
  have hpos_diff : 0 ≤
      (L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ)) - (1 - R - ε) := by
    rw [hdiff]
    apply div_nonneg (by linarith) (by positivity)
  linarith

/-- List-decodability conclusion of `cor:exact_fold`. -/
theorem cor_exact_fold_listDecodable {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {ε : ℝ} {s L k : ℕ} {γ : Fˣ} {α : ι → F}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hksn : k < s * Fintype.card ι) (hL1 : 1 ≤ L)
    (hL_gt : (1 - ((k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)) - ε) / ε < (L : ℝ))
    (hs_gt :
      let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
      ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) + (L : ℝ) - 1 < (s : ℝ))
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    IsListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F)) (1 - R - ε) L :=
  (cor_exact_fold hε hk1 hksn hL1 hL_gt hs_gt hγ hα).isListDecodable

/-- Part `(a)` of `cor:exact_fold`: for `0 < ε ≤ 1 - R`, choosing `L = ⌊(1 - R) / ε⌋` and
`s > L * (L - 1) * R / (ε * L - (1 - R - ε)) + L - 1` yields `(1 - R - ε, L)`-average-radius
list-decodability. -/
theorem cor_exact_fold_a {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {ε : ℝ} {s k : ℕ} {γ : Fˣ} {α : ι → F}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hksn : k < s * Fintype.card ι)
    (hεR : ε ≤ 1 - (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ))
    (hs_gt :
      let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
      let L : ℕ := Nat.floor ((1 - R) / ε)
      ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) + (L : ℝ) - 1 < (s : ℝ))
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let L : ℕ := Nat.floor ((1 - R) / ε)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      (1 - R - ε) L := by
  dsimp only
  dsimp only at hs_gt
  set R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
  set L : ℕ := Nat.floor ((1 - R) / ε)
  have hge1 : 1 ≤ (1 - R) / ε := (one_le_div hε).mpr (by linarith)
  have hL1 : 1 ≤ L := Nat.le_floor (by simpa using hge1)
  have hlt : (1 - R) / ε < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL_gt : (1 - R - ε) / ε < (L : ℝ) := by
    have heq : (1 - R - ε) / ε = (1 - R) / ε - 1 := by
      field_simp
    linarith
  exact cor_exact_fold hε hk1 hksn hL1 hL_gt hs_gt hγ hα

/-- Part `(b)` of `cor:exact_fold`: choosing `L = ⌈(1 - R) / ε⌉` and `s > ⌈3 / ε ^ 3⌉` yields
`(1 - R - ε, L)`-average-radius list-decodability. -/
theorem cor_exact_fold_b {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {ε : ℝ} {s k : ℕ} {γ : Fˣ} {α : ι → F}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hksn : k < s * Fintype.card ι)
    (hs_gt : Nat.ceil (3 / ε ^ 3) < s)
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let L : ℕ := Nat.ceil ((1 - R) / ε)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      (1 - R - ε) L := by
  dsimp only
  set R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
  set L : ℕ := Nat.ceil ((1 - R) / ε)
  have hn_pos : 0 < Fintype.card ι := by
    by_contra hn0
    have hn_eq : Fintype.card ι = 0 := by omega
    rw [hn_eq, mul_zero] at hksn
    omega
  have _ : Nonempty ι := Fintype.card_pos_iff.mp hn_pos
  by_cases hneg : 1 - R - ε < 0
  · exact isAverageRadiusListDecodable_of_neg hneg L
  · push Not at hneg
    have hs_pos : 0 < s := by omega
    have hsn_pos : (0 : ℝ) < ((s * Fintype.card ι : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hs_pos hn_pos)
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hR_lt1 : R < 1 := by
      dsimp only [R]
      rw [div_lt_one hsn_pos]
      exact_mod_cast hksn
    have hε_lt1 : ε < 1 := by linarith
    have hle_ceil : (1 - R) / ε ≤ (L : ℝ) := Nat.le_ceil _
    have hceil_lt : (L : ℝ) < (1 - R) / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hL1 : 1 ≤ L := by
      have h1 : (1 : ℝ) ≤ (1 - R) / ε := (one_le_div hε).mpr (by linarith)
      exact_mod_cast (h1.trans hle_ceil)
    have hL_gt : (1 - R - ε) / ε < (L : ℝ) := by
      have h1 : (1 - R - ε) / ε = (1 - R) / ε - 1 := by field_simp
      linarith
    have hD_ge : ε ≤ ε * (L : ℝ) - (1 - R - ε) := by
      have h1 : 1 - R ≤ ε * (L : ℝ) := (div_le_iff₀' hε).mp hle_ceil
      linarith
    have hLsub1_lt : (L : ℝ) - 1 < 1 / ε := by
      have h1 : (1 - R) / ε < 1 / ε := div_lt_div_of_pos_right (by linarith) hε
      linarith
    have hL_lt : (L : ℝ) < 2 / ε := by
      have h1 : (1 : ℝ) < 1 / ε := (one_lt_div hε).mpr hε_lt1
      have h2 : 1 / ε + 1 < 2 / ε := by
        calc
          1 / ε + 1 < 1 / ε + 1 / ε := by linarith
          _ = 2 / ε := by ring
      linarith
    have hnum_nonneg : 0 ≤ (L : ℝ) * ((L : ℝ) - 1) * R := by
      have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      positivity
    have hfrac1 :
        ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) ≤
          ((L : ℝ) * ((L : ℝ) - 1) * R) / ε :=
      div_le_div_of_nonneg_left hnum_nonneg hε hD_ge
    have hfrac2 : ((L : ℝ) * ((L : ℝ) - 1) * R) / ε < 2 / ε ^ 3 := by
      have hLsub1_nonneg : 0 ≤ (L : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ L by exact_mod_cast hL1]
      have hmul : (L : ℝ) * ((L : ℝ) - 1) * R < (2 / ε) * (1 / ε) * 1 := by
        have h1 : (L : ℝ) * ((L : ℝ) - 1) < (2 / ε) * (1 / ε) :=
          mul_lt_mul' hL_lt.le hLsub1_lt hLsub1_nonneg (by positivity)
        nlinarith
      calc
        ((L : ℝ) * ((L : ℝ) - 1) * R) / ε < ((2 / ε) * (1 / ε) * 1) / ε :=
          div_lt_div_of_pos_right hmul hε
        _ = 2 / ε ^ 3 := by field_simp
    have hinv_le : 1 / ε ≤ 1 / ε ^ 3 := by
      have hε3 : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hε3
    have hs_lt_R :
        ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) + (L : ℝ) - 1 < (s : ℝ) := by
      have h3 : 3 / ε ^ 3 ≤ (Nat.ceil (3 / ε ^ 3) : ℝ) := Nat.le_ceil _
      have hs_R : (Nat.ceil (3 / ε ^ 3) : ℝ) < (s : ℝ) := by exact_mod_cast hs_gt
      have hsum3 : 2 / ε ^ 3 + 1 / ε ≤ 3 / ε ^ 3 := by
        calc
          2 / ε ^ 3 + 1 / ε ≤ 2 / ε ^ 3 + 1 / ε ^ 3 := by linarith
          _ = 3 / ε ^ 3 := by ring
      linarith
    exact cor_exact_fold hε hk1 hksn hL1 hL_gt hs_lt_R hγ hα

/-- Part `(c)` of `cor:exact_fold`: choosing `L = ⌈1 / ε⌉` and `s > ⌈3 / ε ^ 2⌉` yields
`(1 - R - ε, L)`-average-radius list-decodability. -/
theorem cor_exact_fold_c {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {ε : ℝ} {s k : ℕ} {γ : Fˣ} {α : ι → F}
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hksn : k < s * Fintype.card ι)
    (hs_gt : Nat.ceil (3 / ε ^ 2) < s)
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints s (γ : F) α) :
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    let L : ℕ := Nat.ceil (1 / ε)
    IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
      (1 - R - ε) L := by
  dsimp only
  set R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
  set L : ℕ := Nat.ceil (1 / ε)
  have hn_pos : 0 < Fintype.card ι := by
    by_contra hn0
    have hn_eq : Fintype.card ι = 0 := by omega
    rw [hn_eq, mul_zero] at hksn
    omega
  have _ : Nonempty ι := Fintype.card_pos_iff.mp hn_pos
  by_cases hneg : 1 - R - ε < 0
  · exact isAverageRadiusListDecodable_of_neg hneg L
  · push Not at hneg
    have hs_pos : 0 < s := by omega
    have hsn_pos : (0 : ℝ) < ((s * Fintype.card ι : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hs_pos hn_pos)
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hR_lt1 : R < 1 := by
      dsimp only [R]
      rw [div_lt_one hsn_pos]
      exact_mod_cast hksn
    have hε_lt1 : ε < 1 := by linarith
    have hle_ceil : 1 / ε ≤ (L : ℝ) := Nat.le_ceil _
    have hceil_lt : (L : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hL_gt1 : (1 : ℝ) < (L : ℝ) := by
      have h1 : (1 : ℝ) < 1 / ε := (one_lt_div hε).mpr hε_lt1
      linarith
    have hL1 : 1 ≤ L := by exact_mod_cast hL_gt1.le
    have hL_gt : (1 - R - ε) / ε < (L : ℝ) := by
      have h1 : (1 - R - ε) / ε < 1 / ε := div_lt_div_of_pos_right (by linarith) hε
      linarith
    have hD_lt : R < ε * (L : ℝ) - (1 - R - ε) := by
      have h1 : 1 ≤ ε * (L : ℝ) := (div_le_iff₀' hε).mp hle_ceil
      linarith
    have hnum_pos : 0 < (L : ℝ) * ((L : ℝ) - 1) * R := by
      have hsub_pos : 0 < (L : ℝ) - 1 := by linarith
      positivity
    have hfrac :
        ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) <
          ((L : ℝ) * ((L : ℝ) - 1) * R) / R :=
      div_lt_div_of_pos_left hnum_pos hR_pos hD_lt
    have hsimp : ((L : ℝ) * ((L : ℝ) - 1) * R) / R + (L : ℝ) - 1 = (L : ℝ) ^ 2 - 1 := by
      field_simp
      ring
    have hsq_lt : (L : ℝ) ^ 2 - 1 < 3 / ε ^ 2 := by
      have h1 : (L : ℝ) ^ 2 < (1 / ε + 1) ^ 2 :=
        sq_lt_sq' (by linarith) hceil_lt
      have h2 : (1 / ε + 1) ^ 2 - 1 = 1 / ε ^ 2 + 2 / ε := by ring
      have h3 : 1 / ε < 1 / ε ^ 2 := by
        have hε2 : ε ^ 2 < ε := by nlinarith
        exact div_lt_div_of_pos_left one_pos (by positivity) hε2
      have h4 : 1 / ε ^ 2 + 2 / ε < 3 / ε ^ 2 := by
        have h2' : 2 / ε = 2 * (1 / ε) := by ring
        have h3' : 3 / ε ^ 2 = 1 / ε ^ 2 + 2 * (1 / ε ^ 2) := by ring
        linarith
      linarith
    have hs_lt_R :
        ((L : ℝ) * ((L : ℝ) - 1) * R) / (ε * (L : ℝ) - (1 - R - ε)) + (L : ℝ) - 1 < (s : ℝ) := by
      have h3 : 3 / ε ^ 2 ≤ (Nat.ceil (3 / ε ^ 2) : ℝ) := Nat.le_ceil _
      have hs_R : (Nat.ceil (3 / ε ^ 2) : ℝ) < (s : ℝ) := by exact_mod_cast hs_gt
      linarith
    exact cor_exact_fold hε hk1 hksn hL1 hL_gt hs_lt_R hγ hα

/-- **Corollary 1.3 (`cor:main`)**: Capacity-achieving explicit folded Reed-Solomon codes with
`L = ⌈1 / ε⌉` (`L ≤ 1 / ε + 1`) and `s = ⌈3 / ε ^ 2⌉ + 1` (`s ≤ 3 / ε ^ 2 + 2`). -/
theorem cor_main {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
    {ε : ℝ} {k : ℕ} {γ : Fˣ} {α : ι → F}
    (hε : 0 < ε) (hk1 : 1 ≤ k)
    (hksn : k < (Nat.ceil (3 / ε ^ 2) + 1) * Fintype.card ι)
    (hγ : Subgroup.zpowers γ = ⊤)
    (hα : IsAppropriateEvalPoints (Nat.ceil (3 / ε ^ 2) + 1) (γ : F) α) :
    let s : ℕ := Nat.ceil (3 / ε ^ 2) + 1
    let L : ℕ := Nat.ceil (1 / ε)
    let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
    (L : ℝ) < 1 / ε + 1 ∧ (s : ℝ) < 3 / ε ^ 2 + 2 ∧
      IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
        (1 - R - ε) L ∧
      IsListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
        (1 - R - ε) L := by
  dsimp only
  refine ⟨Nat.ceil_lt_add_one (by positivity), ?_, ?_, ?_⟩
  · have hlt : (Nat.ceil (3 / ε ^ 2) : ℝ) < 3 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  · exact cor_exact_fold_c hε hk1 hksn (Nat.lt_succ_self _) hγ hα
  · exact (cor_exact_fold_c hε hk1 hksn (Nat.lt_succ_self _) hγ hα).isListDecodable

/-- Resolution of the Guruswami-Rudra open question (`open`): for every `ε > 0`, there exist
explicit constants `L = ⌈1 / ε⌉ = O(1 / ε)` and `s₀ = ⌈3 / ε ^ 2⌉ + 1 = Θ(1 / ε ^ 2)` such that
every `s ≥ s₀`-folded Reed-Solomon code with appropriate evaluation points and `1 ≤ k < s * n`
is `(1 - R - ε, L)`-average-radius list-decodable (and hence list-decodable). -/
theorem guruswami_rudra_open_resolved {ε : ℝ} (hε : 0 < ε) :
    ∃ L s₀ : ℕ, (L : ℝ) < 1 / ε + 1 ∧ (s₀ : ℝ) < 3 / ε ^ 2 + 2 ∧
      ∀ {ι F : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]
        {s k : ℕ} {γ : Fˣ} {α : ι → F},
        s₀ ≤ s → 1 ≤ k → k < s * Fintype.card ι →
        Subgroup.zpowers γ = ⊤ → IsAppropriateEvalPoints s (γ : F) α →
        let R : ℝ := (k : ℝ) / ((s * Fintype.card ι : ℕ) : ℝ)
        IsAverageRadiusListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
          (1 - R - ε) L ∧
        IsListDecodable (foldedReedSolomonCode s (γ : F) α k : Set (ι → Fin s → F))
          (1 - R - ε) L := by
  refine ⟨Nat.ceil (1 / ε), Nat.ceil (3 / ε ^ 2) + 1,
    Nat.ceil_lt_add_one (by positivity), ?_, ?_⟩
  · have hlt : (Nat.ceil (3 / ε ^ 2) : ℝ) < 3 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  · intro ι F _ _ _ _ s k γ α hs₀ hk1 hksn hγ hα
    have hres := cor_exact_fold_c hε hk1 hksn (by omega) hγ hα
    exact ⟨hres, hres.isListDecodable⟩

end CapacityCorollaries

/-! ### Concrete non-vacuity witness over `ZMod 7` -/

section ConcreteWitness

local instance instFactPrimeSevenFRS : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity witness: over `ZMod 7` with `s = 2`, generator `γ = 3`, evaluation points
`![1, 2, 4]`, dimension `k = 2` (rate `R = 1 / 3`), and list size `L = 2`, the folded
Reed-Solomon code is `(2 / 9, 2)`-average-radius list-decodable and `(2 / 9, 2)`-list-decodable.
-/
theorem zmod_seven_frs_listDecodable_witness :
    let γ : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 rfl
    IsAverageRadiusListDecodable
      (foldedReedSolomonCode 2 (γ : ZMod 7) (![1, 2, 4] : Fin 3 → ZMod 7) 2 :
        Set (Fin 3 → Fin 2 → ZMod 7)) (2 / 9) 2 ∧
    IsListDecodable
      (foldedReedSolomonCode 2 (γ : ZMod 7) (![1, 2, 4] : Fin 3 → ZMod 7) 2 :
        Set (Fin 3 → Fin 2 → ZMod 7)) (2 / 9) 2 := by
  dsimp only
  let γ : (ZMod 7)ˣ := Units.mkOfMulEqOne 3 5 rfl
  have hγ : Subgroup.zpowers γ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    have hpow : u ∈ ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ) := by
      have h6 : (Finset.univ : Finset (ZMod 7)ˣ).card = 6 := by decide
      have hc : ({1, γ, γ ^ 2, γ ^ 3, γ ^ 4, γ ^ 5} : Finset (ZMod 7)ˣ).card = 6 := by decide
      exact Finset.eq_univ_of_card _ (hc.trans h6.symm) ▸ Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
    rcases hpow with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers γ
    · exact pow_mem (Subgroup.mem_zpowers γ) 2
    · exact pow_mem (Subgroup.mem_zpowers γ) 3
    · exact pow_mem (Subgroup.mem_zpowers γ) 4
    · exact pow_mem (Subgroup.mem_zpowers γ) 5
  have hα : IsAppropriateEvalPoints 2 (γ : ZMod 7) (![1, 2, 4] : Fin 3 → ZMod 7) :=
    isAppropriateEvalPoints_zmod_seven
  have hmain := thm_main (s := 2) (L := 2) (k := 2) (γ := γ) (α := ![1, 2, 4])
    (by omega) (by omega) (by omega) (by omega) (by decide) hγ hα
  have hγ3 : (γ : ZMod 7) = 3 := rfl
  have hrad :
      ((2 : ℕ) : ℝ) / ((2 : ℕ) + 1 : ℝ) *
          (1 - ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) / ((2 * Fintype.card (Fin 3) : ℕ) : ℝ)) /
            ((2 - 2 + 1 : ℕ) : ℝ)) = 2 / 9 := by
    norm_num
  have hmain' :
      IsAverageRadiusListDecodable
        (foldedReedSolomonCode 2 (3 : ZMod 7) (![1, 2, 4] : Fin 3 → ZMod 7) 2 :
          Set (Fin 3 → Fin 2 → ZMod 7)) (2 / 9) 2 := by
    rw [← hγ3, ← hrad]
    exact hmain
  exact ⟨hmain', hmain'.isListDecodable⟩

end ConcreteWitness

end

end Papers.arxiv_2408_15925

