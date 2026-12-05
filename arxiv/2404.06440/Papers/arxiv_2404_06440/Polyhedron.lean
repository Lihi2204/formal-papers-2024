module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2404_06440.Basic
public import Papers.arxiv_2404_06440.MonomialCounting
public import Papers.arxiv_2404_06440.TropRank

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.LinearAlgebra.Span.CommonKernel

/-!
# Tropical Hilbert Functions of Polyhedra and Finite Prevarieties

This module formalizes Section 2 of Grigoriev (arXiv:2404.06440), relating the tropical Hilbert
function `tropHilbert V k` of a polyhedron `V ⊆ ℝ^n` to the number of monomial equivalence classes
`equivClassCount (vectorSpan ℝ V) k`, proving eventual polynomiality of degree `dim V`, computing
rational and irrational planar lines explicitly, bounding finite unions of polyhedra, and settling
the zero-dimensional (finite point set) case.

## Main declarations

* `monomialEquivOn`, `monomialEquivOn_iff`, `monomialEquivSetoid`,
  `monomialEquivOn_iff_eq_const_on`, `equivClassCount`, `equivClassCount_def`,
  `exists_finset_rep_equivClassCount`: monomial equivalence modulo `vectorSpan ℝ V`.
* `isTropNonsingular_coOrdered_gram`: tropical nonsingularity of co-ordered Gram matrices.
* `tropHilbert_le_equivClassCount`, `tropHilbert_eq_equivClassCount_of_convex`,
  `tropHilbert_eq_equivClassCount`: `tropHilbert V k = equivClassCount (vectorSpan ℝ V) k` for
  nonempty convex sets and rational-normal polyhedra.
* `exists_integral_basis_vectorSpan`, `equivClassCount_eventually_polynomial`,
  `tropHilbert_eventually_polynomial_of_rationalPolyhedron`: integral basis of `vectorSpan ℝ V`
  and eventual polynomiality of degree `Module.finrank ℝ (vectorSpan ℝ V)`.
* `vectorSpan_line_subset_eq`, `equivClassCount_line_eq`, `tropHilbert_line_interval_eq`,
  `isRationalNormalPolyhedron_segment_on_line`: sharp count and polyhedrality on rational lines.
* `line_eq_translate_minPlusPrevariety`, `equivClassCount_irrational_line_eq`,
  `tropHilbert_irrational_line_eq`: translate form of rational lines and count on irrational lines.
* `tropHilbert_le_of_mem_iUnion`, `tropHilbert_iUnion_le_sum`,
  `tropHilbert_union_between_polynomials`: union inequalities and two-sided degree-`dim V` bounds.
* `tropHilbert_finite_le_card`, `tropHilbert_finite_eq_card_of_sub_one_le`,
  `tropHilbert_finite_eq_card`: `tropHilbert S k = S.card` for finite `S` and `k ≥ n * (s - 1)`.

## Source correspondence

References to `min-plus_Hilbert-2.tex` (compiled text only):
* Section 2 opening (line 265): `monomialEquivOn`, `monomialEquivOn_iff_eq_const_on`,
  `equivClassCount`.
* Remark 2.2 (`\label{Gram}`, lines 285–287): `isTropNonsingular_coOrdered_gram`.
* Proposition 2.3 (`\label{dimension}`, lines 296–313): `tropHilbert_le_equivClassCount`,
  `tropHilbert_eq_equivClassCount_of_convex`, `tropHilbert_eq_equivClassCount`.
* Remark 2.4 (`\label{semigroup}`, lines 315–317): `exists_integral_basis_vectorSpan`,
  `equivClassCount_eventually_polynomial`,
  `tropHilbert_eventually_polynomial_of_rationalPolyhedron`.
* Proposition 2.5 (`\label{line}`, lines 321–329, repaired): `tropHilbert_line_interval_eq`.
* Remark 2.6 (1) and (2) (lines 340–346, (2) repaired): `line_eq_translate_minPlusPrevariety`,
  `tropHilbert_irrational_line_eq`.
* Remark 2.7 (`\label{Hilbert}`, lines 367–371): `tropHilbert_le_of_mem_iUnion`,
  `tropHilbert_iUnion_le_sum`, `tropHilbert_union_between_polynomials`.
* Proposition 2.8 (`\label{zero}`, lines 379–390): `tropHilbert_finite_eq_card`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped BigOperators Pointwise

/-! ### Monomial equivalence classes on a linear subspace -/

/-- Two exponent tuples `α, β : Fin n → ℕ` are equivalent with respect to a linear subspace
`L ⊆ ℝ^n` when `α - β` is orthogonal to every vector in `L`. -/
def monomialEquivOn {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (α β : Fin n → ℕ) : Prop :=
  ∀ v ∈ L, ∑ j, ((α j : ℝ) - β j) * v j = 0

/-- Unfolding equivalence for `monomialEquivOn`. -/
theorem monomialEquivOn_iff {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (α β : Fin n → ℕ) :
    monomialEquivOn L α β ↔ ∀ v ∈ L, ∑ j, ((α j : ℝ) - β j) * v j = 0 := Iff.rfl

/-- Setoid on exponent tuples `Fin n → ℕ` induced by `monomialEquivOn L`. -/
def monomialEquivSetoid {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) : Setoid (Fin n → ℕ) where
  r := monomialEquivOn L
  iseqv :=
    { refl := fun α v _ ↦ by simp
      symm := fun {α β} h v hv ↦ by
        have hv0 := h v hv
        have hsum : ∑ j, ((β j : ℝ) - α j) * v j = -(∑ j, ((α j : ℝ) - β j) * v j) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, hv0, neg_zero]
      trans := fun {α β γ} h1 h2 v hv ↦ by
        have h1v := h1 v hv; have h2v := h2 v hv
        have hsplit : ∀ j, ((α j : ℝ) - γ j) * v j =
            ((α j : ℝ) - β j) * v j + ((β j : ℝ) - γ j) * v j := fun j ↦ by ring
        simp_rw [hsplit, Finset.sum_add_distrib, h1v, h2v, add_zero] }

/-- Two exponent tuples `α, β` are equivalent modulo `vectorSpan ℝ V` iff the corresponding linear
monomials differ by a constant on `V`. -/
theorem monomialEquivOn_iff_eq_const_on {n : ℕ} (V : Set (Fin n → ℝ)) (α β : Fin n → ℕ) :
    monomialEquivOn (vectorSpan ℝ V) α β ↔
      ∃ c : ℝ, ∀ x ∈ V, ∑ j, (α j : ℝ) * x j = ∑ j, (β j : ℝ) * x j + c := by
  constructor
  · intro h
    rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, fun _ hmem ↦ False.elim hmem⟩
    · refine ⟨∑ j, ((α j : ℝ) - β j) * x₀ j, fun x hx ↦ ?_⟩
      have hsub := h (x -ᵥ x₀) (vsub_mem_vectorSpan ℝ hx hx₀)
      have hexp : ∑ j, ((α j : ℝ) - β j) * (x -ᵥ x₀) j =
          (∑ j, (α j : ℝ) * x j - ∑ j, (β j : ℝ) * x j) -
            ∑ j, ((α j : ℝ) - β j) * x₀ j := by
        simp only [vsub_eq_sub, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hexp] at hsub; linarith
  · rintro ⟨c, hc⟩ v hv
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ j, ((α j : ℝ) - β j) * w j
        map_add' := fun u w ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r w ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    have hker : vectorSpan ℝ V ≤ LinearMap.ker φ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro w hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_vsub.mp hw
      change ∑ j, ((α j : ℝ) - β j) * (x -ᵥ y) j = 0
      have hx' := hc x hx; have hy' := hc y hy
      simp only [vsub_eq_sub, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]; linarith
    exact hker hv

/-- Equivalence modulo `vectorSpan ℝ V` in terms of `tropEval` on `tropMonomial`. -/
theorem monomialEquivOn_iff_tropEval_eq_const_on {n : ℕ} (V : Set (Fin n → ℝ)) (α β : Fin n → ℕ) :
    monomialEquivOn (vectorSpan ℝ V) α β ↔
      ∃ c : ℝ, ∀ x ∈ V,
        tropEval x (tropMonomial α) = tropEval x (tropMonomial β) + (c : WithTop ℝ) := by
  rw [monomialEquivOn_iff_eq_const_on]
  refine exists_congr fun c ↦ forall₂_congr fun x _ ↦ ?_
  simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_inj]

/-- Number of equivalence classes of exponent tuples in `monomialDeclsLe n k` modulo `L`. -/
noncomputable def equivClassCount {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (k : ℕ) : ℕ :=
  Nat.card (Set.range fun α : monomialDeclsLe n k ↦
    (⟦α.1⟧ : Quotient (monomialEquivSetoid L)))

/-- Definitional unfolding of `equivClassCount`. -/
theorem equivClassCount_def {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (k : ℕ) :
    equivClassCount L k = Nat.card (Set.range fun α : monomialDeclsLe n k ↦
      (⟦α.1⟧ : Quotient (monomialEquivSetoid L))) := rfl

/-- Extraction of a representative `Finset` `S ⊆ monomialDeclsLe n k` of cardinality
`equivClassCount L k` with pairwise non-equivalent elements modulo `L`. -/
theorem exists_finset_rep_equivClassCount {n : ℕ} (L : Submodule ℝ (Fin n → ℝ)) (k : ℕ) :
    ∃ S ⊆ monomialDeclsLe n k, S.card = equivClassCount L k ∧
      ∀ α ∈ S, ∀ β ∈ S, α ≠ β → ¬ monomialEquivOn L α β := by
  classical
  let f : monomialDeclsLe n k → Quotient (monomialEquivSetoid L) := fun α ↦ ⟦α.1⟧
  let Q := Set.range f
  let : Fintype Q := Fintype.ofFinite Q
  let rep : Q → monomialDeclsLe n k := fun q ↦ Classical.choose q.2
  have hrep_eq : ∀ q : Q, f (rep q) = q.1 := fun q ↦ Classical.choose_spec q.2
  have hrep_inj : Function.Injective (fun q : Q ↦ (rep q).1) := fun q₁ q₂ heq ↦ by
    have hq := congrArg (fun α : Fin n → ℕ ↦ (⟦α⟧ : Quotient (monomialEquivSetoid L))) heq
    change f (rep q₁) = f (rep q₂) at hq
    rw [hrep_eq q₁, hrep_eq q₂] at hq
    exact Subtype.ext hq
  let S : Finset (Fin n → ℕ) := Finset.univ.image (fun q : Q ↦ (rep q).1)
  refine ⟨S, fun α hα ↦ ?_, ?_, fun α hα β hβ hne hequiv ↦ ?_⟩
  · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hα; exact (rep q).2
  · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, equivClassCount_def,
      Nat.card_eq_fintype_card]
  · obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hβ
    have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (congrArg (fun q : Q ↦ (rep q).1) h)
    have hquot : f (rep q₁) = f (rep q₂) := Quotient.sound hequiv
    rw [hrep_eq q₁, hrep_eq q₂] at hquot; exact hq_ne (Subtype.ext hquot)

/-! ### Tropical nonsingularity of co-ordered Gram matrices (Remark 2.2) -/

/-- If `u, v : Fin s → Fin m → ℝ` are co-ordered and `u` is injective, then the `s × s` Gram matrix
`((∑ k, u i k * v j k : ℝ) : WithTop ℝ)` is tropically nonsingular. -/
theorem isTropNonsingular_coOrdered_gram {s m : ℕ} {u v : Fin s → Fin m → ℝ}
    (hu : Function.Injective u) (huv : IsCoOrdered u v) :
    IsTropNonsingular (fun i j ↦ ((∑ k, u i k * v j k : ℝ) : WithTop ℝ)) := by
  refine ⟨1, fun _ ↦ WithTop.coe_ne_top, fun τ hτ ↦ ?_⟩
  simp only [Equiv.Perm.one_apply, ← WithTop.coe_sum, WithTop.coe_lt_coe]
  exact coOrdered_sum_dot_lt hu huv τ hτ

/-! ### Tropical Hilbert function of a convex set / polyhedron (Proposition 2.3) -/

/-- Upper bound `tropHilbert V k ≤ equivClassCount (vectorSpan ℝ V) k` for any subset
`V ⊆ ℝ^n`. -/
theorem tropHilbert_le_equivClassCount {n : ℕ} (V : Set (Fin n → ℝ)) (k : ℕ) :
    tropHilbert V k ≤ equivClassCount (vectorSpan ℝ V) k := by
  classical
  obtain ⟨S, hS_sub, hind, hcard⟩ := exists_finset_indep_card_eq_tropHilbert V k
  change TropIndependentOn V (fun s : S ↦ tropMonomial s.1) at hind
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  let f : S → Set.range (fun α : monomialDeclsLe n k ↦
      (⟦α.1⟧ : Quotient (monomialEquivSetoid (vectorSpan ℝ V)))) :=
    fun s ↦ ⟨⟦s.1⟧, ⟨⟨s.1, hS_sub s.2⟩, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq; by_contra hne
    have hequiv : monomialEquivOn (vectorSpan ℝ V) s₁.1 s₂.1 :=
      Quotient.exact (congrArg Subtype.val heq)
    obtain ⟨c, hc⟩ := (monomialEquivOn_iff_eq_const_on V s₁.1 s₂.1).mp hequiv
    have h12 := hcert s₁ s₂ (Ne.symm hne); have h21 := hcert s₂ s₁ hne
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at h12 h21
    linarith [hc (v s₁) (hv s₁), hc (v s₂) (hv s₂)]
  have : Finite (Set.range fun α : monomialDeclsLe n k ↦
      (⟦α.1⟧ : Quotient (monomialEquivSetoid (vectorSpan ℝ V)))) := Set.finite_range _
  have hle := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard] at hle
  exact hle.trans_eq (equivClassCount_def (vectorSpan ℝ V) k).symm

/-- For any nonempty convex set `V ⊆ ℝ^n` and degree bound `k`,
`tropHilbert V k = equivClassCount (vectorSpan ℝ V) k`. -/
theorem tropHilbert_eq_equivClassCount_of_convex {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) (hVconv : Convex ℝ V) (k : ℕ) :
    tropHilbert V k = equivClassCount (vectorSpan ℝ V) k := by
  classical
  refine le_antisymm (tropHilbert_le_equivClassCount V k) ?_
  obtain ⟨S, hS_sub, hS_card, hS_pw⟩ := exists_finset_rep_equivClassCount (vectorSpan ℝ V) k
  rw [← hS_card]; refine card_le_tropHilbert hS_sub ?_
  change TropIndependentOn V (fun s : S ↦ tropMonomial s.1)
  let s := S.card
  let idx : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let α : Fin s → Fin n → ℕ := fun i ↦ (idx i).1
  obtain ⟨v₀, hv₀⟩ := hV.intrinsicInterior hVconv
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hv₀
  obtain ⟨hv₀_span, hv₀_ev⟩ := hv₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hv₀_ev
  let m := Module.finrank ℝ (vectorSpan ℝ V)
  let e : (Fin m → ℝ) ≃ₗ[ℝ] vectorSpan ℝ V := (Module.finBasis ℝ (vectorSpan ℝ V)).equivFun.symm
  let e_amb : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (vectorSpan ℝ V).subtype.comp e.toLinearMap
  let bi : Fin s → Fin m → ℝ := fun i a ↦ ∑ j : Fin n, (α i j : ℝ) * e_amb (Pi.single a 1) j
  have hbi_inj : Function.Injective bi := fun i₁ i₂ heq ↦ idx.injective <| Subtype.ext <| by
    by_contra hne
    apply hS_pw (α i₁) (idx i₁).2 (α i₂) (idx i₂).2 hne
    intro v hv
    let c : Fin m → ℝ := e.symm ⟨v, hv⟩
    have hc_eq : c = ∑ a : Fin m, c a • Pi.single a (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have hv_eq : v = ∑ a : Fin m, c a • e_amb (Pi.single a 1) := by
      have h1 : e_amb c = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
      rw [← h1]; conv_lhs => rw [hc_eq]
      simp only [map_sum, map_smul]
    rw [hv_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha_eq := congrFun heq a; dsimp only [bi] at ha_eq
    have hfac : ∑ j : Fin n, ((α i₁ j : ℝ) - α i₂ j) * (c a * e_amb (Pi.single a 1) j) =
        c a * (∑ j : Fin n, (α i₁ j : ℝ) * e_amb (Pi.single a 1) j -
          ∑ j : Fin n, (α i₂ j : ℝ) * e_amb (Pi.single a 1) j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac, ha_eq, sub_self, mul_zero]
  let D : ℝ := 1 + ∑ i : Fin s, ‖e_amb (bi i)‖
  have hD_pos : 0 < D := by
    have hnn : 0 ≤ ∑ i : Fin s, ‖e_amb (bi i)‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    dsimp only [D]; linarith
  let δ' : ℝ := r / D
  have hδ'_pos : 0 < δ' := div_pos hr_pos hD_pos
  let y : Fin s → Fin m → ℝ := fun i a ↦ -δ' * bi i a
  have hy_co : IsCoOrdered bi y := fun i₁ i₂ a ↦ by
    dsimp only [y]; constructor <;> intro h <;> nlinarith
  have hy_norm : ∀ i : Fin s, ‖e_amb (y i)‖ < r := fun i ↦ by
    have hy_smul : y i = (-δ') • bi i := by ext a; simp [y]
    rw [hy_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ'_pos]
    have hle := Finset.single_le_sum (f := fun i' : Fin s ↦ ‖e_amb (bi i')‖)
      (fun i' _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hlt1 : ‖e_amb (bi i)‖ / D < 1 := (div_lt_one hD_pos).mpr (by dsimp only [D]; linarith)
    calc δ' * ‖e_amb (bi i)‖ = r * (‖e_amb (bi i)‖ / D) := by dsimp only [δ']; ring
      _ < r * 1 := mul_lt_mul_of_pos_left hlt1 hr_pos
      _ = r := mul_one r
  let v : Fin s → Fin n → ℝ := fun i ↦ v₀ + e_amb (y i)
  have hv_mem : ∀ i : Fin s, v i ∈ V := fun i ↦ by
    have hdir : e_amb (y i) ∈ (affineSpan ℝ V).direction := by
      rw [direction_affineSpan]; exact (e (y i)).2
    have hv_span : v i ∈ affineSpan ℝ V := by
      simpa [v, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir hv₀_span
    exact hr_sub (by simpa [v, dist_eq_norm, add_sub_cancel_left] using hy_norm i) hv_span
  let W : Fin s → Fin s → ℝ := fun l i ↦ ∑ a : Fin m, bi l a * y i a
  obtain ⟨w, hw⟩ := exists_potentials_of_strict_min_diag W fun σ hσ ↦
    coOrdered_sum_dot_lt hbi_inj hy_co σ hσ
  have hdot : ∀ l i : Fin s, ∑ j : Fin n, (α l j : ℝ) * e_amb (y i) j = W l i := fun l i ↦ by
    have hyi_eq : y i = ∑ a : Fin m, y i a • Pi.single a (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have he_eq : e_amb (y i) = ∑ a : Fin m, y i a • e_amb (Pi.single a 1) := by
      conv_lhs => rw [hyi_eq]; simp only [map_sum, map_smul]
    rw [he_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      dsimp only [W, bi]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  let c_cert : Fin s → ℝ := fun l ↦ w l - ∑ j : Fin n, (α l j : ℝ) * v₀ j
  refine ⟨fun u ↦ c_cert (idx.symm u), fun u ↦ v (idx.symm u), fun u ↦ hv_mem _,
    fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun u₀ u hne ↦ ?_⟩
  have hlt := hw (idx.symm u₀) (idx.symm u) fun h ↦ hne (idx.symm.injective h).symm
  simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe]
  have hval : ∀ l i : Fin s, c_cert l + ∑ j : Fin n, (α l j : ℝ) * v i j = W l i + w l :=
    fun l i ↦ by
      dsimp only [c_cert, v]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hdot l i]
      ring
  have h_eq₀ : (u₀ : Fin n → ℕ) = α (idx.symm u₀) := by simp [α]
  have h_eq₁ : (u : Fin n → ℕ) = α (idx.symm u) := by simp [α]
  rw [h_eq₀, h_eq₁, hval, hval]
  exact hlt

/-- For any nonempty rational-normal polyhedron `V ⊆ ℝ^n` and degree bound `k`,
`tropHilbert V k = equivClassCount (vectorSpan ℝ V) k`. -/
theorem tropHilbert_eq_equivClassCount {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty)
    (hP : TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) V)
    (k : ℕ) : tropHilbert V k = equivClassCount (vectorSpan ℝ V) k :=
  tropHilbert_eq_equivClassCount_of_convex hV hP.convex k

/-! ### Integral basis and eventual polynomiality (Remark 2.4 `\label{semigroup}`) -/

private lemma vectorSpan_polyhedron_eq_iInf_ker {n : ℕ}
    (Q : TauCeti.RationalAffinePolyhedron (TauCeti.Toric.isIntegralLattice_intCast n))
    (hQne : Q.carrier.Nonempty) :
    vectorSpan ℝ Q.carrier =
      ⨅ j : {j : Fin Q.numConstraints // ∀ p ∈ Q.carrier, Q.inequality j p = 0},
        LinearMap.ker (Q.inequality j.1).toAffineMap.linear := by
  apply le_antisymm
  · refine le_iInf fun j ↦ ?_
    rw [vectorSpan_def, Submodule.span_le]
    rintro w hw; obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_vsub.mp hw
    change (Q.inequality j.1).toAffineMap.linear (p -ᵥ q) = 0
    rw [AffineMap.linear_apply_vsub, ContinuousAffineMap.coe_toAffineMap, j.2 p hp, j.2 q hq,
      vsub_self]
  · intro v hv
    obtain ⟨x₀, hx₀⟩ := hQne.intrinsicInterior Q.convex
    have hx₀_mem : x₀ ∈ Q.carrier := intrinsicInterior_subset hx₀
    have hQc : Q.carrier = {x | ∀ j, Q.inequality j x ≤ 0} := by
      ext x; simp [TauCeti.RationalAffinePolyhedron.mem_carrier]
    have hx₀_lt := (TauCeti.mem_intrinsicInterior_iff_forall_lt Q.inequality hQc).mp hx₀
    have hlt_all : ∀ j : Fin Q.numConstraints,
        (¬ ∀ p ∈ Q.carrier, Q.inequality j p = 0) → Q.inequality j x₀ < 0 := fun j hnot ↦ by
      push Not at hnot; obtain ⟨p, hp, hne⟩ := hnot
      exact hx₀_lt.2 j
        ⟨p, hp, lt_of_le_of_ne (TauCeti.RationalAffinePolyhedron.mem_carrier.mp hp j) hne⟩
    have hev : ∀ j : Fin Q.numConstraints,
        ∀ᶠ ε : ℝ in nhds 0, Q.inequality j (x₀ + ε • v) ≤ 0 := fun j ↦ by
      by_cases hj : ∀ p ∈ Q.carrier, Q.inequality j p = 0
      · have hker := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv ⟨j, hj⟩)
        refine Filter.Eventually.of_forall fun ε ↦ ?_
        have hlin : Q.inequality j (x₀ + ε • v) - Q.inequality j x₀ =
            ε * (Q.inequality j).toAffineMap.linear v := by
          simpa using ((Q.inequality j).contLinear_apply_vsub (x₀ + ε • v) x₀).symm
        rw [hker, mul_zero, sub_eq_zero] at hlin
        rw [hlin, hj x₀ hx₀_mem]
      · have hcont : Continuous (fun ε : ℝ ↦ Q.inequality j (x₀ + ε • v)) :=
          (Q.inequality j).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))
        have h0 : Q.inequality j (x₀ + (0 : ℝ) • v) < 0 := by simpa using hlt_all j hj
        exact (hcont.continuousAt.eventually_lt continuousAt_const h0).mono fun _ h ↦ h.le
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((Filter.eventually_all.mpr hev).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
    have hxε : x₀ + ε • v ∈ Q.carrier := TauCeti.RationalAffinePolyhedron.mem_carrier.mpr hε_mem
    have hv_span : ε • v ∈ vectorSpan ℝ Q.carrier := by
      simpa using vsub_mem_vectorSpan ℝ hxε hx₀_mem
    have hε_ne : ε ≠ 0 := (Set.mem_Ioi.mp hε_pos).ne'
    simpa [hε_ne] using (vectorSpan ℝ Q.carrier).smul_mem ε⁻¹ hv_span

/-- **Integral basis of `vectorSpan`.** For any nonempty rational-normal polyhedron `V ⊆ ℝ^n` of
dimension `m := Module.finrank ℝ (vectorSpan ℝ V)`, there exist `m` integral vectors
`w : Fin m → Fin n → ℤ` whose real casts form a basis of `vectorSpan ℝ V`. -/
theorem exists_integral_basis_vectorSpan {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty)
    (hP : TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) V) :
    ∃ w : Fin (Module.finrank ℝ (vectorSpan ℝ V)) → Fin n → ℤ,
      LinearIndependent ℝ (fun a j ↦ (w a j : ℝ)) ∧
      Submodule.span ℝ (Set.range fun a j ↦ (w a j : ℝ)) = vectorSpan ℝ V := by
  classical
  obtain ⟨Q, rfl⟩ := TauCeti.isRationalNormalPolyhedron_iff.mp hP
  let R : Subring ℝ := (Rat.castHom ℝ).range
  let L : Submodule ℤ (Fin n → ℝ) :=
    { carrier := {v | ∀ i, v i ∈ R}
      zero_mem' := fun _ ↦ R.zero_mem
      add_mem' := fun ha hb i ↦ R.add_mem (ha i) (hb i)
      smul_mem' := fun z {x} hx i ↦ by
        simp only [Pi.smul_apply, zsmul_eq_mul]
        exact R.mul_mem ⟨(z : ℚ), by simp⟩ (hx i) }
  have hL : ∀ r ∈ R, ∀ v ∈ L, r • v ∈ L := fun r hr v hv i ↦ R.mul_mem hr (hv i)
  have hspan : Submodule.span ℝ (L : Set (Fin n → ℝ)) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (Submodule.subset_span ?_)
    intro j; by_cases hj : j = i <;> simp [hj, R.one_mem, R.zero_mem]
  let J := {j : Fin Q.numConstraints // ∀ p ∈ Q.carrier, Q.inequality j p = 0}
  let φ : J → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun j ↦ (Q.inequality j.1).toAffineMap.linear
  have hφ : ∀ j : J, ∀ v ∈ L, φ j v ∈ R := fun j v hv ↦ by
    obtain ⟨q, m_char, hm⟩ :=
      TauCeti.Toric.IsRationalFunctional.iff_exists_character.mp (Q.rational_linear j.1)
    have hv_eq : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq, map_sum]
    refine R.sum_mem fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]; refine R.mul_mem (hv i) ?_
    have hs : Pi.single i (1 : ℝ) = ((Int.castAddHom ℝ).compLeft (Fin n)) (Pi.single i 1) := by
      ext k; simp [Pi.single_apply, apply_ite]
    dsimp only [φ]
    rw [hm, LinearMap.smul_apply, smul_eq_mul, hs,
      (TauCeti.Toric.isIntegralLattice_intCast n).realCharacter_apply]
    exact R.mul_mem ⟨q, rfl⟩ ⟨(m_char (Pi.single i 1) : ℚ), by simp⟩
  have hker_eq : vectorSpan ℝ Q.carrier =
      Submodule.span ℝ ((L : Set (Fin n → ℝ)) ∩ ↑(vectorSpan ℝ Q.carrier)) := by
    rw [vectorSpan_polyhedron_eq_iInf_ker Q hV]; exact TauCeti.iInf_ker_eq_span_inter hL hspan φ hφ
  let S_L : Set (Fin n → ℝ) := (L : Set (Fin n → ℝ)) ∩ ↑(vectorSpan ℝ Q.carrier)
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent ℝ S_L
  have hB_span_eq : Submodule.span ℝ B = vectorSpan ℝ Q.carrier := hB_span.trans hker_eq.symm
  let b' : B → vectorSpan ℝ Q.carrier := fun b ↦ ⟨b.1, (hB_sub b.2).2⟩
  have hb'_ind : LinearIndependent ℝ b' :=
    LinearIndependent.of_comp (vectorSpan ℝ Q.carrier).subtype hB_ind
  have hb'_span : Submodule.span ℝ (Set.range b') = ⊤ := by
    apply Submodule.map_injective_of_injective (vectorSpan ℝ Q.carrier).injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype,
      show ⇑(vectorSpan ℝ Q.carrier).subtype ∘ b' = Subtype.val from rfl, Subtype.range_coe,
      hB_span_eq]
  let basB := Module.Basis.mk hb'_ind (le_of_eq hb'_span.symm)
  have : Finite B := Module.Finite.finite_basis basB
  let : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = Module.finrank ℝ (vectorSpan ℝ Q.carrier) :=
    (Module.finrank_eq_card_basis basB).symm
  let eB : Fin (Module.finrank ℝ (vectorSpan ℝ Q.carrier)) ≃ B :=
    (Fintype.equivFinOfCardEq hcard).symm
  let u : Fin (Module.finrank ℝ (vectorSpan ℝ Q.carrier)) → Fin n → ℝ := fun a ↦ (eB a).1
  choose q hq using fun a j ↦ (hB_sub (eB a).2).1 j
  let D : Fin (Module.finrank ℝ (vectorSpan ℝ Q.carrier)) → ℕ :=
    fun a ↦ ∏ j : Fin n, (q a j).den
  have hD_pos : ∀ a, 0 < D a := fun a ↦ Finset.prod_pos fun j _ ↦ (q a j).den_pos
  let w : Fin (Module.finrank ℝ (vectorSpan ℝ Q.carrier)) → Fin n → ℤ :=
    fun a j ↦ (q a j).num * ((D a / (q a j).den : ℕ) : ℤ)
  have hw_eq : ∀ a, (fun j ↦ (w a j : ℝ)) = (D a : ℝ) • u a := fun a ↦ by
    ext j
    have hdvd : (q a j).den ∣ D a := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hden_ne : ((q a j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q a j).den_ne_zero
    have hq_r : u a j = (q a j : ℝ) := by simpa [u] using (hq a j).symm
    simp only [w, Pi.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne, hq_r, Rat.cast_def (q a j)]
    field_simp
  refine ⟨w, ?_, ?_⟩
  · have hu_ind : LinearIndependent ℝ u := hB_ind.comp eB eB.injective
    have hw_fun : (fun a j ↦ (w a j : ℝ)) =
        fun a ↦ (Units.mk0 (D a : ℝ) (Nat.cast_ne_zero.mpr (hD_pos a).ne') : ℝˣ) • u a := by
      ext a j; simp only [Units.smul_def, Units.val_mk0]
      exact congrFun (hw_eq a) j
    rw [hw_fun]; exact hu_ind.units_smul _
  · have hu_span : Submodule.span ℝ (Set.range u) = vectorSpan ℝ Q.carrier := by
      have hru : Set.range u = B := by
        ext x; exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (eB a).2, fun hx ↦ ⟨eB.symm ⟨x, hx⟩, by simp [u]⟩⟩
      rw [hru, hB_span_eq]
    refine (le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)).trans hu_span
    · rintro _ ⟨a, rfl⟩; dsimp only; rw [hw_eq a]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rintro _ ⟨a, rfl⟩
      have hD_ne : (D a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos a).ne'
      have hmem : (D a : ℝ) • u a ∈ Submodule.span ℝ (Set.range fun a j ↦ (w a j : ℝ)) := by
        rw [← hw_eq a]; exact Submodule.subset_span ⟨a, rfl⟩
      simpa [hD_ne] using Submodule.smul_mem _ (D a : ℝ)⁻¹ hmem

private lemma polynomial_eval_asymptotic_bounds (P : Polynomial ℚ) (hP : P ≠ 0) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k ≥ K₀,
      |P.eval (k : ℚ) - P.leadingCoeff * (k : ℚ) ^ P.natDegree| ≤
        (|P.leadingCoeff| / 2) * (k : ℚ) ^ P.natDegree := by
  let d := P.natDegree; let A := ∑ i ∈ Finset.range d, |P.coeff i|
  have hlc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * A / |P.leadingCoeff|)
  refine ⟨max 1 N, le_max_left 1 N, fun k hk ↦ ?_⟩
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr ((le_max_left 1 N).trans hk)
  have hkN : (N : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr ((le_max_right 1 N).trans hk)
  have hdecomp : P.eval (k : ℚ) =
      P.leadingCoeff * (k : ℚ) ^ d + ∑ i ∈ Finset.range d, P.coeff i * (k : ℚ) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ,
      Polynomial.coeff_natDegree, add_comm]
  rw [show P.eval (k : ℚ) - P.leadingCoeff * (k : ℚ) ^ d =
      ∑ i ∈ Finset.range d, P.coeff i * (k : ℚ) ^ i by linarith]
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · simp only [hd0, Finset.range_zero, Finset.sum_empty, abs_zero]; positivity
  · have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hbound : |∑ i ∈ Finset.range d, P.coeff i * (k : ℚ) ^ i| ≤ A * (k : ℚ) ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, P.coeff i * (k : ℚ) ^ i|
          ≤ ∑ i ∈ Finset.range d, |P.coeff i * (k : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |P.coeff i| * (k : ℚ) ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_pow, abs_of_nonneg hk_nn]
        _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * (k : ℚ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hk1 (by rw [Finset.mem_range] at hi; omega)) (abs_nonneg _)
        _ = A * (k : ℚ) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hA_le : A ≤ (|P.leadingCoeff| / 2) * (k : ℚ) := by
      have := (div_le_iff₀ hlc_pos).mp (hN.trans hkN); linarith
    calc |∑ i ∈ Finset.range d, P.coeff i * (k : ℚ) ^ i| ≤ A * (k : ℚ) ^ (d - 1) := hbound
      _ ≤ ((|P.leadingCoeff| / 2) * (k : ℚ)) * (k : ℚ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hA_le (pow_nonneg hk_nn _)
      _ = (|P.leadingCoeff| / 2) * (k : ℚ) ^ d := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd_pos]

private lemma leadingCoeff_pos_of_eventually_ge_one (P : Polynomial ℚ) (K : ℕ)
    (hge : ∀ k ≥ K, (1 : ℚ) ≤ P.eval (k : ℚ)) : 0 < P.leadingCoeff := by
  have hP : P ≠ 0 := fun h0 ↦ by
    have h1 := hge K le_rfl; rw [h0, Polynomial.eval_zero] at h1; linarith
  obtain ⟨K₀, _, hK₀⟩ := polynomial_eval_asymptotic_bounds P hP
  let k := max K K₀
  have h1 := hge k (le_max_left K K₀); have h2 := hK₀ k (le_max_right K K₀)
  by_contra hle; push Not at hle
  have hlt : P.leadingCoeff < 0 := lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hP)
  rw [abs_of_neg hlt] at h2
  have hupper := (abs_le.mp h2).2
  have hpow_pos : (0 : ℚ) < (k : ℚ) ^ P.natDegree := by
    have hk1 : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr (by omega); positivity
  have hlt0 : (P.leadingCoeff / 2) * (k : ℚ) ^ P.natDegree < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hpow_pos
  linarith

private lemma natDegree_le_of_eventually_le (K K₀ a b : ℕ) {c C : ℚ} (hc : 0 < c)
    (hle : ∀ k ≥ max K K₀, c * (k : ℚ) ^ a ≤ C * (k : ℚ) ^ b) : a ≤ b := by
  by_contra hlt; push Not at hlt
  obtain ⟨N, hN⟩ := exists_nat_ge (C / c + 1)
  let k := max 1 (max (max K K₀) N)
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr (le_max_left 1 _)
  have hpow_ge : (k : ℚ) ≤ (k : ℚ) ^ (a - b) := by
    conv_lhs => rw [← pow_one (k : ℚ)]
    exact pow_le_pow_right₀ hk1 (by omega)
  have hlo := hle k ((le_max_left _ N).trans (le_max_right 1 _))
  have hpow_eq : (k : ℚ) ^ a = (k : ℚ) ^ b * (k : ℚ) ^ (a - b) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]
  have hb_pos : (0 : ℚ) < (k : ℚ) ^ b := by positivity
  rw [hpow_eq] at hlo
  have hdiv : c * (k : ℚ) ^ (a - b) ≤ C := by nlinarith
  have hkN : C / c + 1 ≤ (k : ℚ) :=
    hN.trans (Nat.cast_le.mpr ((le_max_right _ N).trans (le_max_right 1 _)))
  have hmul : C + c ≤ c * (k : ℚ) := by
    have := (div_le_iff₀ hc).mp (by linarith : C / c ≤ k - 1); linarith
  have hck : c * (k : ℚ) ≤ c * (k : ℚ) ^ (a - b) := mul_le_mul_of_nonneg_left hpow_ge hc.le
  linarith

private lemma natDegree_eq_of_eventually_between (P : Polynomial ℚ) (K m : ℕ) (C₂ : ℚ)
    (hge1 : ∀ k ≥ K, (1 : ℚ) ≤ P.eval (k : ℚ))
    (hub : ∀ k ≥ K, P.eval (k : ℚ) ≤ C₂ * (k : ℚ) ^ m)
    (hlb : m = 0 ∨ ∃ c₁ : ℚ, 0 < c₁ ∧ ∀ k ≥ K, c₁ * (k : ℚ) ^ m ≤ P.eval (k : ℚ)) :
    P.natDegree = m := by
  have hlc : 0 < P.leadingCoeff := leadingCoeff_pos_of_eventually_ge_one P K hge1
  obtain ⟨K₀, _, hK₀⟩ :=
    polynomial_eval_asymptotic_bounds P (Polynomial.leadingCoeff_ne_zero.mp hlc.ne')
  let d := P.natDegree
  have htwo_sided : ∀ k ≥ max K K₀,
      (P.leadingCoeff / 2) * (k : ℚ) ^ d ≤ P.eval (k : ℚ) ∧
        P.eval (k : ℚ) ≤ (3 * P.leadingCoeff / 2) * (k : ℚ) ^ d := fun k hk ↦ by
    have hb := abs_le.mp (hK₀ k ((le_max_right K K₀).trans hk)); rw [abs_of_pos hlc] at hb
    exact ⟨by linarith, by linarith⟩
  have hdm : d ≤ m := natDegree_le_of_eventually_le K K₀ d m (by linarith) fun k hk ↦
    (htwo_sided k hk).1.trans (hub k ((le_max_left K K₀).trans hk))
  rcases hlb with rfl | ⟨c₁, hc₁_pos, hlb_fn⟩
  · omega
  · have hmd : m ≤ d := natDegree_le_of_eventually_le K K₀ m d hc₁_pos fun k hk ↦
      (hlb_fn k ((le_max_left K K₀).trans hk)).trans (htwo_sided k hk).2
    exact le_antisymm hdm hmd

private lemma exists_col_linearIndependent {m n : ℕ} (w : Fin m → Fin n → ℝ)
    (hw : LinearIndependent ℝ w) :
    ∃ col : Fin m ↪ Fin n, LinearIndependent ℝ (fun b a ↦ w a (col b)) := by
  classical
  let C : Fin n → Fin m → ℝ := fun j a ↦ w a j
  let S : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c j ↦ ∑ a : Fin m, c a * w a j
      map_add' := fun c₁ c₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring }
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x a ↦ ∑ j : Fin n, w a j * x j
      map_add' := fun x₁ x₂ ↦ by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hS_inj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hsum : ∑ a : Fin m, c a • w a = 0 := by ext j; simpa [S] using congrFun hc j
    exact funext ((linearIndependent_iff'.mp hw) Finset.univ c hsum · (Finset.mem_univ _))
  have hTS_inj : Function.Injective (T.comp S) := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hsq : ∑ j : Fin n, (S c j) * (S c j) = 0 := by
      calc ∑ j : Fin n, (S c j) * (S c j)
          = ∑ a : Fin m, c a * (T (S c)) a := by
            simp_rw [S, T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun a _ ↦ by
            have ha := congrFun hc a; simp only [LinearMap.comp_apply, Pi.zero_apply] at ha
            rw [ha, mul_zero]
    have hS0 : S c = 0 := by
      ext j
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ mul_self_nonneg (S c j))).mp hsq j (Finset.mem_univ j))
    exact hS_inj (hS0.trans (map_zero S).symm)
  have hT_surj : Function.Surjective T := fun y ↦
    let ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hTS_inj y; ⟨S c, hc⟩
  have hC_span : Submodule.span ℝ (Set.range C) = ⊤ := by
    refine top_unique fun y _ ↦ ?_; obtain ⟨x, rfl⟩ := hT_surj y
    have hx : T x = ∑ j : Fin n, x j • C j := by ext a; simp [T, C, Finset.sum_apply, mul_comm]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent ℝ (Set.range C)
  let basB := Module.Basis.mk hB_ind (by simpa using le_of_eq (hB_span.trans hC_span).symm)
  have : Finite B := Module.Finite.finite_basis basB
  let : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = m := by
    simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis basB).symm
  let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  choose col₀ hcol₀ using fun b : Fin m ↦ hB_sub (eB b).2
  have hcol_inj : Function.Injective col₀ := fun b₁ b₂ heq ↦
    eB.injective (Subtype.ext (by rw [← hcol₀ b₁, ← hcol₀ b₂, heq]))
  let col : Fin m ↪ Fin n := ⟨col₀, hcol_inj⟩
  refine ⟨col, ?_⟩
  have hfun : (fun b a ↦ w a (col b)) = fun b ↦ (eB b).1 := funext fun b ↦ hcol₀ b
  rw [hfun]; exact hB_ind.comp eB eB.injective

/-- For any nonempty rational-normal polyhedron `V ⊆ ℝ^n`, `equivClassCount (vectorSpan ℝ V) k`
eventually coincides with a rational polynomial of degree `Module.finrank ℝ (vectorSpan ℝ V)`. -/
theorem equivClassCount_eventually_polynomial {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Nonempty)
    (hP : TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) V) :
    ∃ (K : ℕ) (P : Polynomial ℚ), P.natDegree = Module.finrank ℝ (vectorSpan ℝ V) ∧
      ∀ k ≥ K, (equivClassCount (vectorSpan ℝ V) k : ℚ) = P.eval (k : ℚ) := by
  classical
  let m := Module.finrank ℝ (vectorSpan ℝ V)
  obtain ⟨w, hw_ind, hw_span⟩ := exists_integral_basis_vectorSpan hV hP
  let ψ : Fin n → Fin m → ℤ := fun j a ↦ w a j
  have hequiv_iff : ∀ α β : Fin n → ℕ, monomialEquivOn (vectorSpan ℝ V) α β ↔
      (∑ j : Fin n, (α j : ℤ) • ψ j) = ∑ j : Fin n, (β j : ℤ) • ψ j := fun α β ↦ by
    constructor
    · intro h; ext a
      have ha : (fun j ↦ (w a j : ℝ)) ∈ vectorSpan ℝ V :=
        hw_span ▸ Submodule.subset_span ⟨a, rfl⟩
      have h0 := h _ ha
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ψ]
      apply Int.cast_injective (α := ℝ); push_cast
      have hsub : ∑ j : Fin n, (α j : ℝ) * (w a j : ℝ) -
          ∑ j : Fin n, (β j : ℝ) * (w a j : ℝ) = 0 := by
        rw [← Finset.sum_sub_distrib]; simpa [sub_mul] using h0
      linarith
    · intro h v hv; rw [← hw_span] at hv
      let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦ ∑ j, ((α j : ℝ) - β j) * u j
          map_add' := fun u₁ u₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring }
      change φ v = 0
      refine LinearMap.mem_ker.mp ((Submodule.span_le.mpr ?_) hv)
      rintro _ ⟨a, rfl⟩
      change ∑ j, ((α j : ℝ) - β j) * (w a j : ℝ) = 0
      have ha := congrArg (Int.cast (R := ℝ)) (congrFun h a)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ψ] at ha
      push_cast at ha; simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
  have hcount_eq : ∀ k : ℕ, equivClassCount (vectorSpan ℝ V) k =
      Nat.card {y : Fin m → ℤ // ∃ α : Fin n → ℕ,
        (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y} := fun k ↦ by
    rw [equivClassCount_def]
    let eQ : Set.range (fun α : monomialDeclsLe n k ↦
        (⟦α.1⟧ : Quotient (monomialEquivSetoid (vectorSpan ℝ V)))) ≃
        {y : Fin m → ℤ // ∃ α : Fin n → ℕ, (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y} :=
      { toFun := fun ⟨q, hq⟩ ↦
          let φ := Quotient.lift (fun α : Fin n → ℕ ↦ ∑ j : Fin n, (α j : ℤ) • ψ j)
            fun α β hab ↦ (hequiv_iff α β).mp hab
          ⟨φ q, by obtain ⟨⟨α, hα⟩, rfl⟩ := hq; exact ⟨α, mem_monomialDeclsLe.mp hα, rfl⟩⟩
        invFun := fun ⟨_, hy⟩ ↦
          ⟨⟦Classical.choose hy⟧, ⟨⟨Classical.choose hy,
            mem_monomialDeclsLe.mpr (Classical.choose_spec hy).1⟩, rfl⟩⟩
        left_inv := fun ⟨q, hq⟩ ↦ by
          obtain ⟨⟨α, hα⟩, rfl⟩ := hq; apply Subtype.ext
          exact Quotient.sound ((hequiv_iff _ _).mpr
            (Classical.choose_spec (⟨α, mem_monomialDeclsLe.mp hα, rfl⟩ :
              ∃ α' : Fin n → ℕ, (∑ j, α' j ≤ k) ∧ (∑ j, (α' j : ℤ) • ψ j) =
                ∑ j, (α j : ℤ) • ψ j)).2)
        right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Classical.choose_spec hy).2 }
    exact Nat.card_congr eQ
  have hfin_y : ∀ k : ℕ, Finite {y : Fin m → ℤ // ∃ α : Fin n → ℕ,
      (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y} := fun k ↦
    Finite.of_surjective
      (fun α : monomialDeclsLe n k ↦
        ⟨∑ j, (α.1 j : ℤ) • ψ j, ⟨α.1, mem_monomialDeclsLe.mp α.2, rfl⟩⟩)
      (by rintro ⟨y, α, hα, rfl⟩; exact ⟨⟨α, mem_monomialDeclsLe.mpr hα⟩, rfl⟩)
  obtain ⟨K, P, hP_eval⟩ := exists_polynomial_card_linear_image_le ψ
  have hP_eq : ∀ k ≥ K, (equivClassCount (vectorSpan ℝ V) k : ℚ) = P.eval (k : ℚ) := fun k hk ↦ by
    rw [hcount_eq k]; exact hP_eval k hk
  refine ⟨max 1 K, P, ?_, fun k hk ↦ hP_eq k ((le_max_right 1 K).trans hk)⟩
  have hge1 : ∀ k ≥ max 1 K, (1 : ℚ) ≤ P.eval (k : ℚ) := fun k hk ↦ by
    rw [← hP_eq k ((le_max_right 1 K).trans hk)]; norm_cast; rw [hcount_eq k]
    have := hfin_y k
    exact Nat.card_pos_iff.mpr ⟨⟨⟨0, ⟨0, by simp, by simp⟩⟩⟩, inferInstance⟩
  let B : ℕ := Finset.univ.sup fun a : Fin m ↦ ∑ j : Fin n, (w a j).natAbs
  have hub : ∀ k ≥ max 1 K, P.eval (k : ℚ) ≤ (2 * (B : ℚ) + 1) ^ m * (k : ℚ) ^ m := fun k hk ↦ by
    rw [← hP_eq k ((le_max_right 1 K).trans hk), hcount_eq k]
    let box : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦
      Finset.Icc (-((B * k : ℕ) : ℤ)) ((B * k : ℕ) : ℤ)
    have hsub : ∀ u : {y : Fin m → ℤ // ∃ α : Fin n → ℕ,
        (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y}, u.1 ∈ box := by
      rintro ⟨y, α, hα_sum, rfl⟩; rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Icc]
      refine abs_le.mp ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ψ]
      calc |∑ j : Fin n, (α j : ℤ) * w a j|
          ≤ ∑ j : Fin n, |(α j : ℤ) * w a j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, (α j : ℤ) * ((w a j).natAbs : ℤ) := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Int.abs_eq_natAbs]
        _ ≤ ∑ j : Fin n, (k : ℤ) * ((w a j).natAbs : ℤ) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le_trans (Finset.single_le_sum
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hα_sum)) (Int.natCast_nonneg _)
        _ ≤ ((B * k : ℕ) : ℤ) := by
            rw [← Finset.mul_sum]
            have hBa : ∑ j : Fin n, ((w a j).natAbs : ℤ) ≤ (B : ℤ) := by
              simpa using Int.ofNat_le.mpr (Finset.le_sup
                (f := fun a' : Fin m ↦ ∑ j : Fin n, (w a' j).natAbs) (Finset.mem_univ a))
            calc (k : ℤ) * ∑ j : Fin n, ((w a j).natAbs : ℤ) ≤ (k : ℤ) * (B : ℤ) :=
                  mul_le_mul_of_nonneg_left hBa (Int.natCast_nonneg _)
              _ = ((B * k : ℕ) : ℤ) := by push_cast; ring
    have hcard_le : Nat.card {y : Fin m → ℤ // ∃ α : Fin n → ℕ,
        (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y} ≤ box.card := by
      let g : {y : Fin m → ℤ // ∃ α : Fin n → ℕ,
          (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y} → box := fun u ↦ ⟨u.1, hsub u⟩
      have hg_inj : Function.Injective g := fun u₁ u₂ h ↦
        Subtype.ext (congrArg (Subtype.val : box → Fin m → ℤ) h)
      exact (Nat.card_le_card_of_injective g hg_inj).trans_eq
        (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])
    have hIcc : (Finset.Icc (-((B * k : ℕ) : ℤ)) ((B * k : ℕ) : ℤ)).card = 2 * (B * k) + 1 := by
      rw [Int.card_Icc, show ((B * k : ℕ) : ℤ) + 1 - -((B * k : ℕ) : ℤ) =
        ((2 * (B * k) + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    have hbox_card : (box.card : ℚ) ≤ (2 * (B : ℚ) + 1) ^ m * (k : ℚ) ^ m := by
      rw [show box.card = (2 * (B * k) + 1) ^ m by
        simpa [box, Fintype.card_piFinset_const] using congrArg (· ^ m) hIcc]
      push_cast
      have hk_q : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr ((le_max_left 1 K).trans hk)
      have hbase : 2 * ((B : ℚ) * (k : ℚ)) + 1 ≤ (2 * (B : ℚ) + 1) * (k : ℚ) := by nlinarith
      calc (2 * ((B : ℚ) * (k : ℚ)) + 1) ^ m
          ≤ ((2 * (B : ℚ) + 1) * (k : ℚ)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        _ = (2 * (B : ℚ) + 1) ^ m * (k : ℚ) ^ m := mul_pow _ _ m
    exact (Nat.cast_le.mpr hcard_le).trans hbox_card
  have hlb : m = 0 ∨ ∃ c₁ : ℚ, 0 < c₁ ∧ ∀ k ≥ max 1 K, c₁ * (k : ℚ) ^ m ≤ P.eval (k : ℚ) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · exact Or.inl hm0
    · right
      obtain ⟨col, hcol_ind⟩ := exists_col_linearIndependent (fun a j ↦ (w a j : ℝ)) hw_ind
      refine ⟨(1 / (m : ℚ)) ^ m, pow_pos (div_pos one_pos (Nat.cast_pos.mpr hm_pos)) m, ?_⟩
      intro k hk
      rw [← hP_eq k ((le_max_right 1 K).trans hk), hcount_eq k]
      let box_t := Fintype.piFinset fun _ : Fin m ↦ Finset.range (k / m + 1)
      let α_of : (Fin m → ℕ) → Fin n → ℕ := fun t j ↦ ∑ b : Fin m, if col b = j then t b else 0
      have hsum_le (t : box_t) : ∑ j : Fin n, α_of t.1 j ≤ k := by
        have hsum_eq : ∑ j : Fin n, α_of t.1 j = ∑ b : Fin m, t.1 b := by
          simp only [α_of]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by simp
        rw [hsum_eq]
        have hle_b : ∀ b : Fin m, t.1 b ≤ k / m := fun b ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp t.2 b))
        calc ∑ b : Fin m, t.1 b ≤ ∑ _b : Fin m, (k / m) := Finset.sum_le_sum fun b _ ↦ hle_b b
          _ = m * (k / m) := by simp
          _ ≤ k := Nat.mul_div_le k m
      let f_t : box_t → {y : Fin m → ℤ // ∃ α : Fin n → ℕ,
          (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y} := fun t ↦
        ⟨∑ j : Fin n, (α_of t.1 j : ℤ) • ψ j, α_of t.1, hsum_le t, rfl⟩
      have hf_inj : Function.Injective f_t := fun t₁ t₂ heq ↦ by
        have heq_y : (f_t t₁).1 = (f_t t₂).1 := congrArg Subtype.val heq
        have hsum_eq : ∑ b : Fin m, (t₁.1 b : ℝ) • (fun a ↦ (w a (col b) : ℝ)) =
            ∑ b : Fin m, (t₂.1 b : ℝ) • (fun a ↦ (w a (col b) : ℝ)) := by
          ext a
          have ha := congrArg (Int.cast (R := ℝ)) (congrFun heq_y a)
          change ((∑ j : Fin n, (α_of t₁.1 j : ℤ) • ψ j) a : ℝ) =
            ((∑ j : Fin n, (α_of t₂.1 j : ℤ) • ψ j) a : ℝ) at ha
          have hcol_sum (t : Fin m → ℕ) :
              ∑ j : Fin n, (α_of t j : ℝ) * (w a j : ℝ) =
                ∑ b : Fin m, (t b : ℝ) * (w a (col b) : ℝ) := by
            simp only [α_of, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.sum_mul, ite_mul,
              zero_mul]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by simp
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ψ] at ha ⊢
          push_cast at ha; rw [← hcol_sum t₁.1, ← hcol_sum t₂.1]; exact ha
        have hdiff : ∑ b : Fin m, ((t₁.1 b : ℝ) - (t₂.1 b : ℝ)) •
            (fun a ↦ (w a (col b) : ℝ)) = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, hsum_eq, sub_self]
        have hc0 := (linearIndependent_iff'.mp hcol_ind) Finset.univ
          (fun b ↦ (t₁.1 b : ℝ) - (t₂.1 b : ℝ)) hdiff
        apply Subtype.ext; ext b
        exact @Nat.cast_injective ℝ _ _ _ _ (sub_eq_zero.mp (hc0 b (Finset.mem_univ b)))
      have := hfin_y k
      have hcard_le := Nat.card_le_card_of_injective f_t hf_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard_le
      have hbox_card : box_t.card = (k / m + 1) ^ m := by simp [box_t]
      rw [hbox_card] at hcard_le
      have hdiv_ge : (k : ℚ) / (m : ℚ) ≤ ((k / m + 1 : ℕ) : ℚ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
        have hnat : k ≤ (k / m + 1) * m := by
          rw [Nat.add_mul, one_mul]; exact (Nat.lt_div_mul_add (a := k) hm_pos).le
        exact_mod_cast hnat
      calc (1 / (m : ℚ)) ^ m * (k : ℚ) ^ m = ((k : ℚ) / (m : ℚ)) ^ m := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ (((k / m + 1 : ℕ) : ℚ)) ^ m := pow_le_pow_left₀ (by positivity) hdiv_ge m
        _ = (((k / m + 1) ^ m : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ (Nat.card {y : Fin m → ℤ // ∃ α : Fin n → ℕ,
              (∑ j, α j ≤ k) ∧ (∑ j, (α j : ℤ) • ψ j) = y} : ℚ) := by exact_mod_cast hcard_le
  exact natDegree_eq_of_eventually_between P (max 1 K) m ((2 * (B : ℚ) + 1) ^ m) hge1 hub hlb

/-- For any nonempty rational-normal polyhedron `V ⊆ ℝ^n`, `tropHilbert V k` eventually coincides
with a rational polynomial of degree `Module.finrank ℝ (vectorSpan ℝ V)`. -/
theorem tropHilbert_eventually_polynomial_of_rationalPolyhedron {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty)
    (hP : TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n) V) :
    ∃ (K : ℕ) (P : Polynomial ℚ), P.natDegree = Module.finrank ℝ (vectorSpan ℝ V) ∧
      ∀ k ≥ K, (tropHilbert V k : ℚ) = P.eval (k : ℚ) := by
  obtain ⟨K, P, hdeg, heval⟩ := equivClassCount_eventually_polynomial hV hP
  refine ⟨K, P, hdeg, fun k hk ↦ ?_⟩
  rw [tropHilbert_eq_equivClassCount hV hP k]; exact heval k hk

/-! ### Planar lines and line segments (Proposition 2.5 & Remark 2.6) -/

private lemma vectorSpan_line_eq {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) {r : ℝ} {V : Set (Fin 2 → ℝ)}
    (hV_sub : V ⊆ {x : Fin 2 → ℝ | p * x 0 + q * x 1 = r})
    (hV_two : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) :
    vectorSpan ℝ V = Submodule.span ℝ {![-q, p]} := by
  let v₀ : Fin 2 → ℝ := ![-q, p]
  let ℓ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ p * z 0 + q * z 1
      map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker_eq : LinearMap.ker ℓ = Submodule.span ℝ {v₀} := by
    apply le_antisymm
    · intro z hz
      have hz0 : p * z 0 + q * z 1 = 0 := LinearMap.mem_ker.mp hz
      rw [Submodule.mem_span_singleton]
      rcases hpq with hp | hq
      · refine ⟨z 1 / p, ?_⟩
        have hv0 : z 0 = (z 1 / p) * -q := mul_left_cancel₀ hp (by
          calc p * z 0 = -(q * z 1) := by linarith
            _ = p * ((z 1 / p) * -q) := by field_simp)
        ext i; fin_cases i
        · simpa [v₀] using hv0.symm
        · simp [v₀]; field_simp
      · refine ⟨-(z 0) / q, ?_⟩
        have hv1 : z 1 = (-(z 0) / q) * p := mul_left_cancel₀ hq (by
          calc q * z 1 = -(p * z 0) := by linarith
            _ = q * ((-(z 0) / q) * p) := by field_simp)
        ext i; fin_cases i
        · simp [v₀]; field_simp
        · simpa [v₀] using hv1.symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      dsimp only [ℓ, v₀]; simp; ring
  have hle_ker : vectorSpan ℝ V ≤ LinearMap.ker ℓ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro w hw; obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_vsub.mp hw
    change p * (x -ᵥ y) 0 + q * (x -ᵥ y) 1 = 0
    have hx' : p * x 0 + q * x 1 = r := hV_sub hx
    have hy' : p * y 0 + q * y 1 = r := hV_sub hy
    simp only [vsub_eq_sub, Pi.sub_apply]; linarith
  refine le_antisymm (hle_ker.trans_eq hker_eq) ?_
  obtain ⟨x, hx, y, hy, hne⟩ := hV_two
  have hxy_mem : x -ᵥ y ∈ vectorSpan ℝ V := vsub_mem_vectorSpan ℝ hx hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker_eq ▸ hle_ker hxy_mem)
  have hc_ne : c ≠ 0 := by
    rintro rfl; rw [zero_smul, eq_comm, vsub_eq_zero_iff_eq] at hc; exact hne hc
  rw [Submodule.span_singleton_le_iff_mem]
  have hsmul : c⁻¹ • (x -ᵥ y) = v₀ := by rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  change v₀ ∈ vectorSpan ℝ V; rw [← hsmul]
  exact (vectorSpan ℝ V).smul_mem c⁻¹ hxy_mem

/-- Characterization of `vectorSpan ℝ V` for any convex/non-degenerate subset `V` of a coprime
rational line `{p X₁ + q X₂ = r}` containing at least two points. -/
theorem vectorSpan_line_subset_eq {p q : ℤ} (hpq : Int.gcd p q = 1) {r : ℝ} {V : Set (Fin 2 → ℝ)}
    (hV_sub : V ⊆ {x : Fin 2 → ℝ | (p : ℝ) * x 0 + (q : ℝ) * x 1 = r})
    (hV_two : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) :
    vectorSpan ℝ V = Submodule.span ℝ {![-(q : ℝ), (p : ℝ)]} := by
  have hpq_ne : (p : ℝ) ≠ 0 ∨ (q : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    simp [Int.cast_eq_zero.mp h.1, Int.cast_eq_zero.mp h.2] at hpq
  exact vectorSpan_line_eq hpq_ne hV_sub hV_two

private lemma monomialEquivOn_span_singleton_iff {n : ℕ} (v : Fin n → ℝ) (α β : Fin n → ℕ) :
    monomialEquivOn (Submodule.span ℝ {v}) α β ↔ ∑ j, ((α j : ℝ) - β j) * v j = 0 := by
  constructor
  · intro h; exact h v (Submodule.subset_span (Set.mem_singleton v))
  · intro h w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    calc ∑ j, ((α j : ℝ) - β j) * (c • v) j = c * ∑ j, ((α j : ℝ) - β j) * v j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
      _ = 0 := by rw [h, mul_zero]

/-- Exact equivalence-class count along the direction `Submodule.span ℝ {![-q, p]}` equals
`lineOrbitCount p q k`. -/
theorem equivClassCount_line_eq (p q : ℤ) (k : ℕ) :
    equivClassCount (Submodule.span ℝ {![-(q : ℝ), (p : ℝ)]}) k = lineOrbitCount p q k := by
  classical
  let L := Submodule.span ℝ ({![-(q : ℝ), (p : ℝ)]} : Set (Fin 2 → ℝ))
  have hequiv : ∀ α β : Fin 2 → ℕ,
      monomialEquivOn L α β ↔ q * (α 0 : ℤ) - p * (α 1 : ℤ) = q * (β 0 : ℤ) - p * (β 1 : ℤ) := by
    intro α β
    rw [monomialEquivOn_span_singleton_iff, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h; apply Int.cast_injective (α := ℝ); push_cast; linarith
    · intro h; have hr := congrArg (Int.cast (R := ℝ)) h; push_cast at hr; linarith
  rw [equivClassCount_def, lineOrbitCount_eq_natCard_range]
  let φ : Quotient (monomialEquivSetoid L) → ℤ :=
    Quotient.lift (fun α : Fin 2 → ℕ ↦ q * (α 0 : ℤ) - p * (α 1 : ℤ))
      fun α β hab ↦ (hequiv α β).mp hab
  let eQ : Set.range (fun α : monomialDeclsLe 2 k ↦ (⟦α.1⟧ : Quotient (monomialEquivSetoid L))) ≃
      Set.range (fun α : {α : Fin 2 → ℕ // α 0 + α 1 ≤ k} ↦
        q * (α.1 0 : ℤ) - p * (α.1 1 : ℤ)) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨φ u, by
        obtain ⟨⟨α, hα⟩, rfl⟩ := hu
        exact ⟨⟨α, by simpa [Fin.sum_univ_two] using mem_monomialDeclsLe.mp hα⟩, rfl⟩⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨⟦(Classical.choose hz).1⟧,
        ⟨⟨(Classical.choose hz).1, mem_monomialDeclsLe.mpr
          (by simpa [Fin.sum_univ_two] using (Classical.choose hz).2)⟩, rfl⟩⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        obtain ⟨⟨α, hα⟩, rfl⟩ := hu; apply Subtype.ext
        exact Quotient.sound ((hequiv _ _).mpr (Classical.choose_spec
          (⟨⟨α, by simpa [Fin.sum_univ_two] using mem_monomialDeclsLe.mp hα⟩, rfl⟩ :
            ∃ α' : {α : Fin 2 → ℕ // α 0 + α 1 ≤ k},
              q * (α'.1 0 : ℤ) - p * (α'.1 1 : ℤ) = q * (α 0 : ℤ) - p * (α 1 : ℤ))))
      right_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (Classical.choose_spec hz) }
  exact Nat.card_congr eQ

/-- For coprime integers `p, q : ℤ` (`Int.gcd p q = 1`), `r : ℝ`, and any convex subset `V` of
`{x : Fin 2 → ℝ | p * x 0 + q * x 1 = r}` containing at least two distinct points, `tropHilbert V k`
equals `(k + 1) * (k + 2) / 2` for `k ≤ m - 1` and `m * k + 1 - (m - 1) * (m - 2) / 2` for `k ≥ m`,
where `m = max p.natAbs (max q.natAbs (p + q).natAbs)`. -/
theorem tropHilbert_line_interval_eq {p q : ℤ} (hpq : Int.gcd p q = 1) {r : ℝ}
    {V : Set (Fin 2 → ℝ)} (hVconv : Convex ℝ V)
    (hV_sub : V ⊆ {x : Fin 2 → ℝ | (p : ℝ) * x 0 + (q : ℝ) * x 1 = r})
    (hV_two : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) (k : ℕ) :
    tropHilbert V k =
      let m := max p.natAbs (max q.natAbs (p + q).natAbs)
      if k ≤ m - 1 then (k + 1) * (k + 2) / 2 else m * k + 1 - (m - 1) * (m - 2) / 2 := by
  have hVne : V.Nonempty := let ⟨x, hx, _⟩ := hV_two; ⟨x, hx⟩
  rw [tropHilbert_eq_equivClassCount_of_convex hVne hVconv k,
    vectorSpan_line_subset_eq hpq hV_sub hV_two, equivClassCount_line_eq p q k,
    lineOrbitCount_eq hpq k]

private noncomputable def coordLinear (c₀ c₁ : ℤ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (c₀ : ℝ) * x 0 + (c₁ : ℝ) * x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma isRationalFunctional_coordLinear (c₀ c₁ : ℤ) :
    TauCeti.Toric.IsRationalFunctional (TauCeti.Toric.isIntegralLattice_intCast 2)
      (coordLinear c₀ c₁) := by
  let m : (Fin 2 → ℤ) →+ ℤ :=
    { toFun := fun z ↦ c₀ * z 0 + c₁ * z 1
      map_zero' := by simp
      map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring }
  rw [show coordLinear c₀ c₁ = (TauCeti.Toric.isIntegralLattice_intCast 2).realCharacter m by
    apply (TauCeti.Toric.isIntegralLattice_intCast 2).eq_realCharacter
    intro z; simp [coordLinear, m]]
  exact TauCeti.Toric.IsRationalFunctional.realCharacter _ m.toIntLinearMap

private lemma isRationalNormalPolyhedron_coord_le (c₀ c₁ : ℤ) (b : ℝ) :
    TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast 2)
      {x : Fin 2 → ℝ | (c₀ : ℝ) * x 0 + (c₁ : ℝ) * x 1 ≤ b} := by
  have heq : {x : Fin 2 → ℝ | (c₀ : ℝ) * x 0 + (c₁ : ℝ) * x 1 ≤ b} =
      {x : Fin 2 → ℝ | (coordLinear c₀ c₁).toContinuousLinearMap x ≤ b} := by
    ext x; simp [coordLinear]
  rw [heq]
  exact TauCeti.isRationalNormalPolyhedron_setOf_le _ (isRationalFunctional_coordLinear c₀ c₁) b

private lemma isRationalNormalPolyhedron_segment_aux {p q : ℤ} {r : ℝ} {a b : Fin 2 → ℝ}
    (ha : (p : ℝ) * a 0 + (q : ℝ) * a 1 = r) (hb : (p : ℝ) * b 0 + (q : ℝ) * b 1 = r)
    (i₀ : Fin 2) (c₀ c₁ : ℤ)
    (hc : ∀ x : Fin 2 → ℝ, (c₀ : ℝ) * x 0 + (c₁ : ℝ) * x 1 = x i₀)
    (huniq : ∀ x : Fin 2 → ℝ, (p : ℝ) * x 0 + (q : ℝ) * x 1 = 0 → x i₀ = 0 → x = 0) :
    TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast 2)
      (segment ℝ a b) := by
  have hseg : segment ℝ a b =
      ({x : Fin 2 → ℝ | (p : ℝ) * x 0 + (q : ℝ) * x 1 ≤ r} ∩
        {x : Fin 2 → ℝ | ((-p : ℤ) : ℝ) * x 0 + ((-q : ℤ) : ℝ) * x 1 ≤ -r}) ∩
      ({x : Fin 2 → ℝ | (c₀ : ℝ) * x 0 + (c₁ : ℝ) * x 1 ≤ max (a i₀) (b i₀)} ∩
        {x : Fin 2 → ℝ | ((-c₀ : ℤ) : ℝ) * x 0 + ((-c₁ : ℤ) : ℝ) * x 1 ≤ -min (a i₀) (b i₀)}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_neg, neg_mul, ← neg_add,
      neg_le_neg_iff, hc x]
    constructor
    · intro hx
      obtain ⟨u₀, v₀, hu₀, hv₀, huv₀, rfl⟩ := mem_segment_iff_div.mp hx
      let u := u₀ / (u₀ + v₀); let v := v₀ / (u₀ + v₀)
      have hu : 0 ≤ u := div_nonneg hu₀ huv₀.le
      have hv : 0 ≤ v := div_nonneg hv₀ huv₀.le
      have huv : u + v = 1 := by simp only [u, v]; field_simp [huv₀.ne']
      change _ ∧ (_ ≤ max (a i₀) (b i₀) ∧ min (a i₀) (b i₀) ≤ _)
      have hlin : (p : ℝ) * (u • a + v • b) 0 + (q : ℝ) * (u • a + v • b) 1 = r := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc (p : ℝ) * (u * a 0 + v * b 0) + (q : ℝ) * (u * a 1 + v * b 1)
            = u * ((p : ℝ) * a 0 + (q : ℝ) * a 1) + v * ((p : ℝ) * b 0 + (q : ℝ) * b 1) := by ring
          _ = (u + v) * r := by rw [ha, hb]; ring
          _ = r := by rw [huv, one_mul]
      have hcoord : (u • a + v • b) i₀ = u * a i₀ + v * b i₀ := by simp
      refine ⟨⟨hlin.le, hlin.ge⟩, ?_, ?_⟩
      · rw [hcoord]
        calc u * a i₀ + v * b i₀ ≤ u * max (a i₀) (b i₀) + v * max (a i₀) (b i₀) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
          _ = max (a i₀) (b i₀) := by rw [← add_mul, huv, one_mul]
      · rw [hcoord]
        calc min (a i₀) (b i₀) = (u + v) * min (a i₀) (b i₀) := by rw [huv, one_mul]
          _ = u * min (a i₀) (b i₀) + v * min (a i₀) (b i₀) := by ring
          _ ≤ u * a i₀ + v * b i₀ :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
    · rintro ⟨⟨hle, hge⟩, hmax, hmin⟩
      have hx_line : (p : ℝ) * x 0 + (q : ℝ) * x 1 = r := le_antisymm hle hge
      by_cases hab : a i₀ = b i₀
      · have hxa_i : (x - a) i₀ = 0 := by
          have : x i₀ = a i₀ := le_antisymm (by simpa [hab] using hmax) (by simpa [hab] using hmin)
          simp [this]
        have hxa_l : (p : ℝ) * (x - a) 0 + (q : ℝ) * (x - a) 1 = 0 := by
          simp only [Pi.sub_apply]; linarith [ha, hx_line]
        rw [sub_eq_zero.mp (huniq (x - a) hxa_l hxa_i)]; exact left_mem_segment ℝ a b
      · let t : ℝ := (x i₀ - a i₀) / (b i₀ - a i₀); let u : ℝ := 1 - t
        have hden_ne : b i₀ - a i₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
        have ht_nonneg : 0 ≤ t := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact div_nonneg (sub_nonneg.mpr (by simpa [min_eq_left hlt.le] using hmin))
              (sub_pos.mpr hlt).le
          · exact div_nonneg_of_nonpos (sub_nonpos.mpr (by simpa [max_eq_left hgt.le] using hmax))
              (sub_neg.mpr hgt).le
        have ht_le_one : t ≤ 1 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · rw [div_le_one (sub_pos.mpr hlt)]; linarith [show x i₀ ≤ b i₀ by
              simpa [max_eq_right hlt.le] using hmax]
          · rw [div_le_iff_of_neg (sub_neg.mpr hgt)]; linarith [show b i₀ ≤ x i₀ by
              simpa [min_eq_right hgt.le] using hmin]
        have hu_nonneg : 0 ≤ u := sub_nonneg.mpr ht_le_one
        have huv : u + t = 1 := by ring
        let y : Fin 2 → ℝ := u • a + t • b
        have hy_seg : y ∈ segment ℝ a b := ⟨u, t, hu_nonneg, ht_nonneg, huv, rfl⟩
        have hy_i : y i₀ = x i₀ := by
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, t]; field_simp [hden_ne]; ring
        have hy_l : (p : ℝ) * y 0 + (q : ℝ) * y 1 = r := by
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc (p : ℝ) * (u * a 0 + t * b 0) + (q : ℝ) * (u * a 1 + t * b 1)
              = u * ((p : ℝ) * a 0 + (q : ℝ) * a 1) + t * ((p : ℝ) * b 0 + (q : ℝ) * b 1) := by
                  ring
            _ = (u + t) * r := by rw [ha, hb]; ring
            _ = r := by rw [huv, one_mul]
        have hyx0 : y - x = 0 := huniq (y - x)
          (by simp only [Pi.sub_apply]; linarith [hy_l, hx_line]) (by simp [hy_i])
        rw [← sub_eq_zero.mp hyx0]; exact hy_seg
  rw [hseg]
  exact ((isRationalNormalPolyhedron_coord_le p q r).inter
      (isRationalNormalPolyhedron_coord_le (-p) (-q) (-r))).inter
    ((isRationalNormalPolyhedron_coord_le c₀ c₁ (max (a i₀) (b i₀))).inter
      (isRationalNormalPolyhedron_coord_le (-c₀) (-c₁) (-min (a i₀) (b i₀))))

/-- Every closed line segment `segment ℝ a b` contained in a rational line
`{x : Fin 2 → ℝ | (p : ℝ) * x 0 + (q : ℝ) * x 1 = r}` with `Int.gcd p q = 1` is a
rational-normal polyhedron. -/
theorem isRationalNormalPolyhedron_segment_on_line {p q : ℤ} (hpq : Int.gcd p q = 1) {r : ℝ}
    {a b : Fin 2 → ℝ} (ha : (p : ℝ) * a 0 + (q : ℝ) * a 1 = r)
    (hb : (p : ℝ) * b 0 + (q : ℝ) * b 1 = r) :
    TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast 2)
      (segment ℝ a b) := by
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h; push Not at h; simp [h.1, h.2] at hpq
  rcases hpq_ne with hp | hq
  · refine isRationalNormalPolyhedron_segment_aux ha hb 1 0 1 (fun x ↦ by simp) ?_
    intro x hx0 hx1; ext i; fin_cases i
    · exact (mul_eq_zero.mp (by simpa [hx1] using hx0 : (p : ℝ) * x 0 = 0)).resolve_left
        (Int.cast_ne_zero.mpr hp)
    · exact hx1
  · refine isRationalNormalPolyhedron_segment_aux ha hb 0 1 0 (fun x ↦ by simp) ?_
    intro x hx0 hx1; ext i; fin_cases i
    · exact hx1
    · exact (mul_eq_zero.mp (by simpa [hx1] using hx0 : (q : ℝ) * x 1 = 0)).resolve_left
        (Int.cast_ne_zero.mpr hq)

/-! ### Parallel translates and irrational lines (Remark 2.6) -/

/-- For coprime `p, q : ℤ` and `r : ℝ`, `{x : Fin 2 → ℝ | (p : ℝ) * x 0 + (q : ℝ) * x 1 = r}` is a
parallel translate of the min-plus prevariety cut out by a single tropical monomial equation. -/
theorem line_eq_translate_minPlusPrevariety {p q : ℤ} (hpq : Int.gcd p q = 1) (r : ℝ) :
    ∃ a : Fin 2 → ℝ,
      {x : Fin 2 → ℝ | (p : ℝ) * x 0 + (q : ℝ) * x 1 = r} =
        (fun x ↦ x + a) ''
          minPlusPrevariety
            {(tropMonomial ![p.toNat, q.toNat], tropMonomial ![(-p).toNat, (-q).toNat])} := by
  let u : ℤ := Int.gcdA p q; let v : ℤ := Int.gcdB p q
  have hbez : (p : ℝ) * (u : ℝ) + (q : ℝ) * (v : ℝ) = 1 := by
    have h := Int.gcd_eq_gcd_ab p q; rw [hpq] at h
    have hr := congrArg (Int.cast (R := ℝ)) h; push_cast at hr; exact hr.symm
  let a : Fin 2 → ℝ := ![r * (u : ℝ), r * (v : ℝ)]
  have ha_eq : (p : ℝ) * a 0 + (q : ℝ) * a 1 = r := by
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (p : ℝ) * (r * u) + (q : ℝ) * (r * v) = r * ((p : ℝ) * u + (q : ℝ) * v) := by ring
      _ = r := by rw [hbez, mul_one]
  have hp_sub : (p.toNat : ℝ) - ((-p).toNat : ℝ) = (p : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg p
  have hq_sub : (q.toNat : ℝ) - ((-q).toNat : ℝ) = (q : ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg q
  have hmem_iff : ∀ y : Fin 2 → ℝ,
      y ∈ minPlusPrevariety
        {(tropMonomial ![p.toNat, q.toNat], tropMonomial ![(-p).toNat, (-q).toNat])} ↔
        (p : ℝ) * y 0 + (q : ℝ) * y 1 = 0 := fun y ↦ by
    change (∀ pair ∈ ({(tropMonomial ![p.toNat, q.toNat],
        tropMonomial ![(-p).toNat, (-q).toNat])} : Finset (TropPoly 2 × TropPoly 2)),
        tropEval y pair.1 = tropEval y pair.2) ↔ (p : ℝ) * y 0 + (q : ℝ) * y 1 = 0
    simp only [Finset.mem_singleton, forall_eq, tropEval_tropMonomial, WithTop.coe_inj,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlin : (p : ℝ) * y 0 + (q : ℝ) * y 1 =
        ((p.toNat : ℝ) * y 0 + (q.toNat : ℝ) * y 1) -
          (((-p).toNat : ℝ) * y 0 + ((-q).toNat : ℝ) * y 1) := by rw [← hp_sub, ← hq_sub]; ring
    rw [hlin, sub_eq_zero, eq_comm]
  refine ⟨a, ?_⟩; ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, hmem_iff]
  constructor
  · intro hx; refine ⟨x - a, ?_, sub_add_cancel x a⟩; simp only [Pi.sub_apply]; linarith
  · rintro ⟨y, hy, rfl⟩; simp only [Pi.add_apply]; linarith

private lemma card_monomialDeclsLe_two (k : ℕ) :
    (monomialDeclsLe 2 k).card = (k + 1) * (k + 2) / 2 := by
  induction k with
  | zero =>
    have h0 : monomialDeclsLe 2 0 = {![0, 0]} := by
      ext α; simp only [mem_monomialDeclsLe, Fin.sum_univ_two, Finset.mem_singleton]
      constructor
      · intro h; ext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp
    rw [h0, Finset.card_singleton]
  | succ k ih =>
    let diag : Finset (Fin 2 → ℕ) := (Finset.range (k + 2)).image fun i ↦ ![i, k + 1 - i]
    have hsplit : monomialDeclsLe 2 (k + 1) = monomialDeclsLe 2 k ∪ diag := by
      ext α; simp only [Finset.mem_union, mem_monomialDeclsLe, Fin.sum_univ_two, diag,
        Finset.mem_image, Finset.mem_range]
      constructor
      · intro hsum; rcases Nat.le_or_eq_of_le_succ hsum with hle | heq
        · exact Or.inl hle
        · refine Or.inr ⟨α 0, by omega, ?_⟩
          ext i; fin_cases i
          · simp
          · simp; omega
      · rintro (hle | ⟨i, hi, rfl⟩)
        · omega
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    have hdisj : Disjoint (monomialDeclsLe 2 k) diag := Finset.disjoint_left.mpr fun α hα1 hα2 ↦ by
      rw [mem_monomialDeclsLe, Fin.sum_univ_two] at hα1
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hα2
      rw [Finset.mem_range] at hi; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hα1
      omega
    have hdiag_inj : Set.InjOn (fun i : ℕ ↦ ![i, k + 1 - i]) (Finset.range (k + 2)) :=
      fun i₁ _ i₂ _ heq ↦ by simpa using congrFun heq 0
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injOn hdiag_inj, Finset.card_range]
    have h2a := (Nat.even_mul_succ_self (k + 1)).two_dvd
    have h2b := (Nat.even_mul_succ_self (k + 2)).two_dvd
    refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
    rw [mul_add, Nat.mul_div_cancel' h2a, Nat.mul_div_cancel' h2b]; ring

/-- For `ℚ`-linearly independent `p, q : ℝ` and any subset
`V ⊆ {x : Fin 2 → ℝ | p * x 0 + q * x 1 = r}` with at least two distinct points, every monomial
equivalence class in `monomialDeclsLe 2 k` is a singleton, so
`equivClassCount (vectorSpan ℝ V) k = (k + 1) * (k + 2) / 2`. -/
theorem equivClassCount_irrational_line_eq {p q : ℝ}
    (hpq : ∀ a b : ℚ, (a : ℝ) * p + (b : ℝ) * q = 0 → a = 0 ∧ b = 0) {r : ℝ}
    {V : Set (Fin 2 → ℝ)} (hV_sub : V ⊆ {x : Fin 2 → ℝ | p * x 0 + q * x 1 = r})
    (hV_two : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) (k : ℕ) :
    equivClassCount (vectorSpan ℝ V) k = (k + 1) * (k + 2) / 2 := by
  have hp_ne : p ≠ 0 := fun hp0 ↦ one_ne_zero (hpq 1 0 (by simp [hp0])).1
  rw [vectorSpan_line_eq (Or.inl hp_ne) hV_sub hV_two, equivClassCount_def]
  let f : monomialDeclsLe 2 k →
      Quotient (monomialEquivSetoid (Submodule.span ℝ {![-q, p]})) := fun α ↦ ⟦α.1⟧
  have hf_inj : Function.Injective f := fun α₁ α₂ heq ↦ by
    have hequiv := (monomialEquivOn_span_singleton_iff ![-q, p] α₁.1 α₂.1).mp (Quotient.exact heq)
    rw [Fin.sum_univ_two] at hequiv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hequiv
    let a : ℚ := (α₁.1 1 : ℚ) - (α₂.1 1 : ℚ)
    let b : ℚ := -((α₁.1 0 : ℚ) - (α₂.1 0 : ℚ))
    have hab : (a : ℝ) * p + (b : ℝ) * q = 0 := by dsimp only [a, b]; push_cast; linarith
    obtain ⟨ha0, hb0⟩ := hpq a b hab
    have h0 : α₁.1 0 = α₂.1 0 := Nat.cast_injective (sub_eq_zero.mp (neg_eq_zero.mp hb0))
    have h1 : α₁.1 1 = α₂.1 1 := Nat.cast_injective (sub_eq_zero.mp ha0)
    apply Subtype.ext; ext i; fin_cases i <;> assumption
  have heqv : Set.range f ≃ monomialDeclsLe 2 k := (Equiv.ofInjective f hf_inj).symm
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe, card_monomialDeclsLe_two]

/-- For `ℚ`-linearly independent `p, q : ℝ` and any convex subset
`V ⊆ {x : Fin 2 → ℝ | p * x 0 + q * x 1 = r}` with two distinct points,
`tropHilbert V k = (k + 1) * (k + 2) / 2`. -/
theorem tropHilbert_irrational_line_eq {p q : ℝ}
    (hpq : ∀ a b : ℚ, (a : ℝ) * p + (b : ℝ) * q = 0 → a = 0 ∧ b = 0) {r : ℝ}
    {V : Set (Fin 2 → ℝ)} (hVconv : Convex ℝ V)
    (hV_sub : V ⊆ {x : Fin 2 → ℝ | p * x 0 + q * x 1 = r})
    (hV_two : ∃ x ∈ V, ∃ y ∈ V, x ≠ y) (k : ℕ) :
    tropHilbert V k = (k + 1) * (k + 2) / 2 := by
  have hVne : V.Nonempty := let ⟨x, hx, _⟩ := hV_two; ⟨x, hx⟩
  rw [tropHilbert_eq_equivClassCount_of_convex hVne hVconv k]
  exact equivClassCount_irrational_line_eq hpq hV_sub hV_two k

/-! ### Finite unions of polyhedra (Remark 2.7) -/

/-- The tropical Hilbert function of a union dominates that of each component. -/
theorem tropHilbert_le_of_mem_iUnion {n : ℕ} {ι : Type*} (V : ι → Set (Fin n → ℝ)) (l₀ : ι)
    (k : ℕ) : tropHilbert (V l₀) k ≤ tropHilbert (⋃ l, V l) k :=
  tropHilbert_mono_left (Set.subset_iUnion V l₀) k

/-- The tropical Hilbert function of a finite union is at most the sum of the tropical Hilbert
functions of its components. -/
theorem tropHilbert_iUnion_le_sum {n : ℕ} {ι : Type*} [Fintype ι] (V : ι → Set (Fin n → ℝ))
    (k : ℕ) : tropHilbert (⋃ l, V l) k ≤ ∑ l : ι, tropHilbert (V l) k := by
  classical
  obtain ⟨S, hS_sub, hind, hcard⟩ := exists_finset_indep_card_eq_tropHilbert (⋃ l, V l) k
  change TropIndependentOn (⋃ l, V l) (fun s : S ↦ tropMonomial s.1) at hind
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  choose idx hidx using fun s : S ↦ Set.mem_iUnion.mp (hv s)
  let piece : ι → Finset (Fin n → ℕ) :=
    fun l ↦ (Finset.univ.filter fun s : S ↦ idx s = l).image Subtype.val
  have hpiece_le : ∀ l : ι, (piece l).card ≤ tropHilbert (V l) k := fun l ↦ by
    refine card_le_tropHilbert (fun α hα ↦ ?_) ?_
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hα; exact hS_sub s.2
    · change TropIndependentOn (V l) (fun t : piece l ↦ tropMonomial t.1)
      have hmem : ∀ t : piece l, ∃ s : S, s.1 = t.1 ∧ idx s = l := fun t ↦ by
        obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp t.2
        exact ⟨s, hst, (Finset.mem_filter.mp hs).2⟩
      choose s_of hs_eq hidx_eq using hmem
      refine ⟨fun t ↦ b (s_of t), fun t ↦ v (s_of t), fun t ↦ ?_,
        fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun t₀ t hne ↦ ?_⟩
      · have hi := hidx (s_of t); rwa [hidx_eq t] at hi
      · have hlt := hcert (s_of t₀) (s_of t) fun heq ↦
          hne (Subtype.ext ((hs_eq t).symm.trans ((congrArg Subtype.val heq).trans (hs_eq t₀))))
        simpa only [hs_eq] using hlt
  have hS_eq : S = Finset.univ.biUnion piece := by
    ext α; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_image,
      Finset.mem_filter]
    exact ⟨fun hα ↦ ⟨idx ⟨α, hα⟩, ⟨α, hα⟩, rfl, rfl⟩, fun ⟨_, s, _, hs⟩ ↦ hs ▸ s.2⟩
  rw [← hcard, hS_eq]
  exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun l _ ↦ hpiece_le l)

/-- For a nonempty finite union `⋃ l : Fin c, P l` of nonempty rational-normal polyhedra,
`tropHilbert (⋃ l, P l) k` eventually lies between two rational polynomials of degree
`sSup {Module.finrank ℝ (vectorSpan ℝ (P l)) | l : Fin c}`. -/
theorem tropHilbert_union_between_polynomials {n c : ℕ} (P : Fin c → Set (Fin n → ℝ))
    (hne : (⋃ l, P l).Nonempty) (hP_ne : ∀ l, (P l).Nonempty)
    (hP : ∀ l, TauCeti.IsRationalNormalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast n)
      (P l)) :
    ∃ (K : ℕ) (P₁ P₂ : Polynomial ℚ),
      P₁.natDegree = sSup {Module.finrank ℝ (vectorSpan ℝ (P l)) | l : Fin c} ∧
      P₂.natDegree = sSup {Module.finrank ℝ (vectorSpan ℝ (P l)) | l : Fin c} ∧
      ∀ k ≥ K, P₁.eval (k : ℚ) ≤ (tropHilbert (⋃ l, P l) k : ℚ) ∧
        (tropHilbert (⋃ l, P l) k : ℚ) ≤ P₂.eval (k : ℚ) := by
  classical
  obtain ⟨_, hx_mem⟩ := hne; obtain ⟨l_any, _⟩ := Set.mem_iUnion.mp hx_mem
  let : Nonempty (Fin c) := ⟨l_any⟩
  let d := sSup {Module.finrank ℝ (vectorSpan ℝ (P l)) | l : Fin c}
  have hd_mem : d ∈ {Module.finrank ℝ (vectorSpan ℝ (P l)) | l : Fin c} := by
    let D_set : Finset ℕ := Finset.univ.image fun l ↦ Module.finrank ℝ (vectorSpan ℝ (P l))
    have hD_eq : {Module.finrank ℝ (vectorSpan ℝ (P l)) | l : Fin c} = (D_set : Set ℕ) := by
      ext m; simp [D_set]
    have hd_in : sSup (D_set : Set ℕ) ∈ (D_set : Set ℕ) :=
      Nat.sSup_mem ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l_any)⟩ D_set.bddAbove
    simpa [d, hD_eq] using hd_in
  obtain ⟨l_max, hl_max⟩ := hd_mem
  have hdim_le : ∀ l : Fin c, Module.finrank ℝ (vectorSpan ℝ (P l)) ≤ d := fun l ↦
    le_csSup (Set.finite_range (fun l' ↦ Module.finrank ℝ (vectorSpan ℝ (P l'))) |>.bddAbove)
      ⟨l, rfl⟩
  choose K_fn Q_fn hQ_deg hQ_eval using fun l : Fin c ↦
    tropHilbert_eventually_polynomial_of_rationalPolyhedron (hP_ne l) (hP l)
  have hQ_lc : ∀ l : Fin c, 0 < (Q_fn l).leadingCoeff := fun l ↦ by
    refine leadingCoeff_pos_of_eventually_ge_one (Q_fn l) (K_fn l) fun k hk ↦ ?_
    rw [← hQ_eval l k hk]; norm_cast; obtain ⟨x₀, hx₀⟩ := hP_ne l
    have hind₀ : TropMonomialsIndepOn (P l) ({0} : Finset (Fin n → ℕ)) := by
      change TropIndependentOn (P l) (fun s : ({0} : Finset (Fin n → ℕ)) ↦ tropMonomial s.1)
      exact ⟨fun _ ↦ 0, fun _ ↦ x₀, fun _ ↦ hx₀, fun _ ↦ tropEval_tropMonomial_ne_top _ _,
        fun s₀ s hne ↦ False.elim (hne (Subsingleton.elim s s₀))⟩
    exact (card_le_tropHilbert (Finset.singleton_subset_iff.mpr (mem_monomialDeclsLe.mpr (by simp)))
      hind₀).trans_eq' (by simp)
  let P₁ : Polynomial ℚ := Q_fn l_max
  let P₂ : Polynomial ℚ := ∑ l : Fin c, Q_fn l
  have hP₁_deg : P₁.natDegree = d := (hQ_deg l_max).trans hl_max
  have hP₂_deg : P₂.natDegree = d := by
    have hcoeff_pos : 0 < P₂.coeff d := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_pos' (fun l _ ↦ ?_) ⟨l_max, Finset.mem_univ _, ?_⟩
      · rcases eq_or_lt_of_le (hdim_le l) with heq | hlt
        · rw [← heq, ← hQ_deg l]; exact (hQ_lc l).le
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hQ_deg l).symm ▸ hlt)]
      · rw [← hl_max, ← hQ_deg l_max]; exact hQ_lc l_max
    exact le_antisymm (Polynomial.natDegree_sum_le_of_forall_le Finset.univ Q_fn fun l _ ↦
      (hQ_deg l).symm ▸ hdim_le l) (Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne')
  refine ⟨Finset.univ.sup K_fn, P₁, P₂, hP₁_deg, hP₂_deg, fun k hk ↦ ?_⟩
  have hk_all : ∀ l : Fin c, K_fn l ≤ k := fun l ↦
    (Finset.le_sup (f := K_fn) (Finset.mem_univ l)).trans hk
  refine ⟨?_, ?_⟩
  · rw [← hQ_eval l_max k (hk_all l_max)]
    exact_mod_cast tropHilbert_le_of_mem_iUnion P l_max k
  · have hsum : (tropHilbert (⋃ l, P l) k : ℚ) ≤ ∑ l : Fin c, (tropHilbert (P l) k : ℚ) := by
      exact_mod_cast tropHilbert_iUnion_le_sum P k
    refine hsum.trans_eq ?_
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ hQ_eval l k (hk_all l)

/-! ### Finite point sets (Proposition 2.8) -/

/-- For any finite set `S : Finset (Fin n → ℝ)` and any degree bound `k`,
`tropHilbert (S : Set (Fin n → ℝ)) k ≤ S.card`. -/
theorem tropHilbert_finite_le_card {n : ℕ} (S : Finset (Fin n → ℝ)) (k : ℕ) :
    tropHilbert (S : Set (Fin n → ℝ)) k ≤ S.card := by
  classical
  obtain ⟨T, _, hind, hcard⟩ := exists_finset_indep_card_eq_tropHilbert (S : Set (Fin n → ℝ)) k
  change TropIndependentOn (S : Set (Fin n → ℝ)) (fun t : T ↦ tropMonomial t.1) at hind
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  have hv_inj : Function.Injective v := fun t₁ t₂ heq ↦ by
    by_contra hne
    have h12 := hcert t₁ t₂ (Ne.symm hne); have h21 := hcert t₂ t₁ hne
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at h12 h21
    rw [heq] at h12; linarith
  let f : T → S := fun t ↦ ⟨v t, hv t⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ hv_inj (congrArg Subtype.val h)
  simpa [hcard] using Fintype.card_le_of_injective f hf_inj

/-- For any finite set `S : Finset (Fin n → ℝ)` and any `k ≥ n * (S.card - 1)`,
`tropHilbert (S : Set (Fin n → ℝ)) k = S.card`. -/
theorem tropHilbert_finite_eq_card_of_sub_one_le {n : ℕ} (S : Finset (Fin n → ℝ)) {k : ℕ}
    (hk : n * (S.card - 1) ≤ k) : tropHilbert (S : Set (Fin n → ℝ)) k = S.card := by
  classical
  refine le_antisymm (tropHilbert_finite_le_card S k) ?_
  rcases S.eq_empty_or_nonempty with rfl | _
  · simp
  · let s := S.card
    let e : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let v : Fin s → Fin n → ℝ := fun i ↦ (e i).1
    have hv_inj : Function.Injective v := fun i₁ i₂ h ↦ e.injective (Subtype.ext h)
    let vals : Fin n → Finset ℝ := fun j ↦ Finset.univ.image fun i' : Fin s ↦ v i' j
    let b_nat : Fin s → Fin n → ℕ := fun i j ↦ ((vals j).filter fun y ↦ v i j < y).card
    let b_real : Fin s → Fin n → ℝ := fun i j ↦ (b_nat i j : ℝ)
    have hb_coord_le : ∀ i j, b_nat i j ≤ s - 1 := fun i j ↦ by
      have hsub : (vals j).filter (fun y ↦ v i j < y) ⊆
          (Finset.univ.erase i).image fun i' : Fin s ↦ v i' j := fun y hy ↦ by
        obtain ⟨hy_vals, hy_lt⟩ := Finset.mem_filter.mp hy
        obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hy_vals
        have hne : i' ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hy_lt
        exact Finset.mem_image.mpr ⟨i', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i'⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
        simp [Finset.card_erase_of_mem]))
    have hb_mem : ∀ i : Fin s, b_nat i ∈ monomialDeclsLe n k := fun i ↦
      mem_monomialDeclsLe.mpr <| by
        calc ∑ j : Fin n, b_nat i j
            ≤ ∑ _j : Fin n, (s - 1) := Finset.sum_le_sum fun j _ ↦ hb_coord_le i j
          _ = n * (s - 1) := by simp
          _ ≤ k := hk
    have hlt_imp : ∀ i₁ i₂ j, v i₁ j < v i₂ j → b_nat i₂ j < b_nat i₁ j := fun i₁ i₂ j hlt ↦ by
      refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨hy_vals, hy_lt⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy_vals, hlt.trans hy_lt⟩
      · have hmem : v i₂ j ∈ (vals j).filter (fun y ↦ v i₁ j < y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i₂), hlt⟩
        exact lt_irrefl _ (Finset.mem_filter.mp (hsub hmem)).2
    have hco : IsCoOrdered b_real v := fun i₁ i₂ j ↦ by
      dsimp only [b_real]; rw [Nat.cast_le]; constructor
      · intro hle; by_contra hgt; push Not at hgt; exact (hlt_imp i₁ i₂ j hgt).not_ge hle
      · intro hle; refine Finset.card_le_card fun y hy ↦ ?_
        obtain ⟨hy_vals, hy_lt⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy_vals, lt_of_le_of_lt hle hy_lt⟩
    have hb_inj_real : Function.Injective b_real := fun i₁ i₂ heq ↦ by
      by_contra hne
      obtain ⟨j, hj⟩ : ∃ j : Fin n, v i₁ j ≠ v i₂ j := by
        by_contra hall; push Not at hall; exact hne (hv_inj (funext hall))
      have hnat : b_nat i₁ j = b_nat i₂ j := Nat.cast_injective (congrFun heq j)
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact (hlt_imp i₁ i₂ j hlt).ne' hnat
      · exact (hlt_imp i₂ i₁ j hgt).ne hnat
    have hb_inj : Function.Injective b_nat := fun i₁ i₂ heq ↦
      hb_inj_real (funext fun j ↦ by simp [b_real, heq])
    let W : Fin s → Fin s → ℝ := fun l i ↦ ∑ j : Fin n, b_real l j * v i j
    obtain ⟨w, hw⟩ := exists_potentials_of_strict_min_diag W fun σ hσ ↦
      coOrdered_sum_dot_lt hb_inj_real hco σ hσ
    let T : Finset (Fin n → ℕ) := Finset.univ.image b_nat
    have hT_sub : T ⊆ monomialDeclsLe n k := fun α hα ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα; exact hb_mem i
    have hT_card : T.card = s := by
      rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
    have hT_ind : TropMonomialsIndepOn (S : Set (Fin n → ℝ)) T := by
      change TropIndependentOn (S : Set (Fin n → ℝ)) (fun t : T ↦ tropMonomial t.1)
      choose idx hidx using fun t : T ↦ Finset.mem_image.mp t.2
      have hidx_inj : Function.Injective idx := fun t₁ t₂ h ↦ Subtype.ext <| by
        rw [← (hidx t₁).2, ← (hidx t₂).2, h]
      refine ⟨fun t ↦ w (idx t), fun t ↦ v (idx t), fun t ↦ (e (idx t)).2,
        fun _ ↦ tropEval_tropMonomial_ne_top _ _, fun t₀ t hne ↦ ?_⟩
      have hlt := hw (idx t₀) (idx t) fun h ↦ hne (hidx_inj h).symm
      simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe]
      change w (idx t₀) + ∑ j : Fin n, (t₀.1 j : ℝ) * v (idx t₀) j <
        w (idx t) + ∑ j : Fin n, (t.1 j : ℝ) * v (idx t₀) j
      rw [← (hidx t₀).2, ← (hidx t).2]; simpa [W, b_real, add_comm] using hlt
    change s ≤ tropHilbert (S : Set (Fin n → ℝ)) k
    rw [← hT_card]; exact card_le_tropHilbert hT_sub hT_ind

/-- For any finite set `S : Finset (Fin n → ℝ)` and any `k ≥ n * S.card`,
`tropHilbert (S : Set (Fin n → ℝ)) k = S.card`. -/
theorem tropHilbert_finite_eq_card {n : ℕ} (S : Finset (Fin n → ℝ)) {k : ℕ}
    (hk : n * S.card ≤ k) : tropHilbert (S : Set (Fin n → ℝ)) k = S.card :=
  tropHilbert_finite_eq_card_of_sub_one_le S
    ((Nat.mul_le_mul_left n (Nat.sub_le S.card 1)).trans hk)

end Papers.arxiv_2404_06440
