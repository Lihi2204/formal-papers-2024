module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gukyeong Bang, "The submodularity of the
   covolume function in global function fields", arXiv:2403.19453,
   https://arxiv.org/abs/2403.19453. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2403_19453.Basic

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Primitive Sublattices, PID Basis Extension, and Rational Subspace Operations

Primitive submodules and families inside `R_ν`-lattices in `K_ν^n`, equivalence of `R_ν`-linear
independence and `K_ν`-linear independence inside a lattice, structure and primitive basis
extension for submodules of a lattice when `R_ν` is a principal ideal domain, and closure of
`Δ`-rational subspaces under sum and intersection, proved under standard Lean axioms.

## Main declarations

- `IsPrimitiveSubmodule`, `IsPrimitiveFamily`, `IsPrimitiveSet`,
  `isPrimitiveSubmodule_inter_subspace`: primitive submodules and finite primitive subsets.
- `linearIndependent_completion_of_affineRing`, `linearIndependent_completion_of_affineRing_set`:
  `K_ν`-linear independence of `R_ν`-linearly independent subsets of a lattice.
- `isLatticeIn_of_le_lattice`, `exists_isRBasis_extend_primitive`,
  `exists_isRBasisSet_extend_primitive`: submodules of lattices are lattices and primitive sets
  extend to `R_ν`-bases when `R_ν` is a principal ideal domain.
- `isRationalSubspace_of_exists_span_subset`, `isRationalSubspace_sup`, `isRationalSubspace_inf`,
  `isRationalSubspace_sup_and_inf`: closure of `Δ`-rational subspaces under sum and intersection.

## Source correspondence

Formalizes Section 3 (primitivity and PID structure) of Gukyeong Bang, *The submodularity of the
covolume function in global function fields* (`arXiv:2403.19453`):
- Definition 3.1 & intersection primitivity remark: `IsPrimitiveSubmodule`, `IsPrimitiveSet`,
  `isPrimitiveSubmodule_inter_subspace`
- Lemma 3.5: `linearIndependent_completion_of_affineRing`,
  `linearIndependent_completion_of_affineRing_set`
- Proposition 3.6: `isLatticeIn_of_le_lattice`,
  `exists_isRBasis_extend_primitive`, `exists_isRBasisSet_extend_primitive`
- Lemma 3.7 & Claim 1: `isRationalSubspace_of_exists_span_subset`,
  `isRationalSubspace_sup`, `isRationalSubspace_inf`, `isRationalSubspace_sup_and_inf`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Set TauCeti

namespace Papers.arxiv_2403_19453

/-! ### 1. Primitivity in lattices -/

section Primitivity

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An `R_ν`-submodule `Λ` of `Δ` is primitive in `Δ` if `Δ ∩ span_{K_ν}(Λ) = Λ`. -/
def IsPrimitiveSubmodule (ν : Place k K) {n : ℕ}
    (Δ Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) : Prop :=
  Λ ≤ Δ ∧
    Δ ⊓ (Submodule.span ν.Completion (Λ : Set (Fin n → ν.Completion))).restrictScalars
      ↥(affineRing ν) = Λ

theorem isPrimitiveSubmodule_iff (ν : Place k K) {n : ℕ}
    (Δ Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    IsPrimitiveSubmodule ν Δ Λ ↔
      Λ ≤ Δ ∧
        Δ ⊓ (Submodule.span ν.Completion (Λ : Set (Fin n → ν.Completion))).restrictScalars
          ↥(affineRing ν) = Λ :=
  Iff.rfl

/-- A finite family `v : Fin m → Fin n → K_ν` is primitive in `Δ` if every vector lies in `Δ`,
`v` is `K_ν`-linearly independent, and `span_{R_ν}(range v)` is primitive in `Δ`. -/
def IsPrimitiveFamily (ν : Place k K) {n m : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (v : Fin m → Fin n → ν.Completion) : Prop :=
  (∀ j, v j ∈ Δ) ∧ LinearIndependent ν.Completion v ∧
    IsPrimitiveSubmodule ν Δ (Submodule.span ↥(affineRing ν) (Set.range v))

theorem isPrimitiveFamily_iff (ν : Place k K) {n m : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (v : Fin m → Fin n → ν.Completion) :
    IsPrimitiveFamily ν Δ v ↔
      (∀ j, v j ∈ Δ) ∧ LinearIndependent ν.Completion v ∧
        IsPrimitiveSubmodule ν Δ (Submodule.span ↥(affineRing ν) (Set.range v)) :=
  Iff.rfl

/-- A subset `S ⊆ Δ` is primitive in `Δ` if `S` is finite, `K_ν`-linearly independent, and
`span_{R_ν}(S)` is primitive in `Δ`. -/
def IsPrimitiveSet (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (S : Set (Fin n → ν.Completion)) : Prop :=
  S.Finite ∧ S ⊆ (Δ : Set (Fin n → ν.Completion)) ∧
    LinearIndependent ν.Completion ((↑) : S → Fin n → ν.Completion) ∧
    IsPrimitiveSubmodule ν Δ (Submodule.span ↥(affineRing ν) S)

theorem isPrimitiveSet_iff (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (S : Set (Fin n → ν.Completion)) :
    IsPrimitiveSet ν Δ S ↔
      S.Finite ∧ S ⊆ (Δ : Set (Fin n → ν.Completion)) ∧
        LinearIndependent ν.Completion ((↑) : S → Fin n → ν.Completion) ∧
        IsPrimitiveSubmodule ν Δ (Submodule.span ↥(affineRing ν) S) :=
  Iff.rfl

/-- A subset `S` is primitive in `Δ` if and only if it is the range of a primitive family in
`Δ`. -/
theorem isPrimitiveSet_iff_exists_isPrimitiveFamily (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (S : Set (Fin n → ν.Completion)) :
    IsPrimitiveSet ν Δ S ↔
      ∃ (m : ℕ) (v : Fin m → Fin n → ν.Completion),
        IsPrimitiveFamily ν Δ v ∧ Set.range v = S := by
  constructor
  · rintro ⟨hfin, hsub, hli, hprim⟩
    let _ : Fintype S := hfin.fintype
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let v : Fin (Fintype.card S) → Fin n → ν.Completion :=
      fun i ↦ (e.symm i : Fin n → ν.Completion)
    have hrg : Set.range v = S := by
      ext x
      exact ⟨by rintro ⟨i, rfl⟩; exact (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp [v]⟩⟩
    refine ⟨Fintype.card S, v, ?_, hrg⟩
    exact (isPrimitiveFamily_iff ν Δ v).mpr
      ⟨fun j ↦ hsub (e.symm j).2, hli.comp e.symm e.symm.injective, hrg.symm ▸ hprim⟩
  · rintro ⟨m, v, hv, rfl⟩
    obtain ⟨hmem, hli, hprim⟩ := (isPrimitiveFamily_iff ν Δ v).mp hv
    refine (isPrimitiveSet_iff ν Δ (Set.range v)).mpr
      ⟨Set.finite_range v, Set.range_subset_iff.mpr hmem, ?_, hprim⟩
    let e : Set.range v ≃ Fin m := (Equiv.ofInjective v hli.injective).symm
    have hfun : ((↑) : Set.range v → Fin n → ν.Completion) = v ∘ e := by
      ext ⟨x, hx⟩ j
      exact (congrFun (congrArg Subtype.val
        ((Equiv.ofInjective v hli.injective).apply_symm_apply ⟨x, hx⟩)) j).symm
    rw [hfun]
    exact hli.comp e e.injective

/-- For any `R_ν`-submodule `Δ` and `K_ν`-subspace `L`, `Δ ∩ L` is primitive in `Δ`. -/
theorem isPrimitiveSubmodule_inter_subspace (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (L : Submodule ν.Completion (Fin n → ν.Completion)) :
    IsPrimitiveSubmodule ν Δ (Δ ⊓ L.restrictScalars ↥(affineRing ν)) := by
  refine (isPrimitiveSubmodule_iff ν Δ _).mpr ⟨inf_le_left, le_antisymm ?_ ?_⟩
  · refine inf_le_inf_left Δ ?_
    intro x hx
    have hsub : Submodule.span ν.Completion
        ((Δ ⊓ L.restrictScalars ↥(affineRing ν) : Submodule _ _) : Set _) ≤ L :=
      Submodule.span_le.mpr fun _ hy ↦ hy.2
    exact hsub hx
  · exact le_inf inf_le_left (fun x hx ↦ Submodule.subset_span hx)

/-- Primitivity is preserved when shrinking the ambient `R_ν`-submodule from `Δ` to `Δ'`
containing `Λ`. -/
theorem isPrimitiveSubmodule_of_le (ν : Place k K) {n : ℕ}
    {Δ Δ' Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    (hprim : IsPrimitiveSubmodule ν Δ Λ) (hΛ : Λ ≤ Δ') (hΔ' : Δ' ≤ Δ) :
    IsPrimitiveSubmodule ν Δ' Λ := by
  obtain ⟨_, hcap⟩ := (isPrimitiveSubmodule_iff ν Δ Λ).mp hprim
  refine (isPrimitiveSubmodule_iff ν Δ' Λ).mpr ⟨hΛ, le_antisymm ?_ ?_⟩
  · exact (inf_le_inf_right _ hΔ').trans hcap.le
  · exact le_inf hΛ (fun x hx ↦ Submodule.subset_span hx)

/-- An `R_ν`-basis of `Δ ∩ L` is a primitive family in `Δ ∩ H` whenever `L ≤ H`. -/
theorem isPrimitiveFamily_of_isRBasis_inter_subspace (ν : Place k K) {n m : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {L H : Submodule ν.Completion (Fin n → ν.Completion)}
    {v : Fin m → Fin n → ν.Completion}
    (hv : IsRBasis ν (Δ ⊓ L.restrictScalars ↥(affineRing ν)) v) (hLH : L ≤ H) :
    IsPrimitiveFamily ν (Δ ⊓ H.restrictScalars ↥(affineRing ν)) v := by
  obtain ⟨hli, hspan⟩ := (isRBasis_iff ν _ v).mp hv
  have hle : Δ ⊓ L.restrictScalars ↥(affineRing ν) ≤ Δ ⊓ H.restrictScalars ↥(affineRing ν) :=
    inf_le_inf_left Δ (fun _ hx ↦ hLH hx)
  refine (isPrimitiveFamily_iff ν _ v).mpr ⟨fun j ↦ hle (hv.mem_sublattice j), hli, ?_⟩
  rw [hspan]
  exact isPrimitiveSubmodule_of_le ν (isPrimitiveSubmodule_inter_subspace ν Δ L) hle inf_le_left

end Primitivity

/-! ### 2. `R_ν`-linear independence implies `K_ν`-linear independence inside a lattice -/

section LinearIndependence

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Any finite `R_ν`-linearly independent family in the standard lattice `R_ν^m` is `K_ν`-linearly
independent. -/
theorem linearIndependent_completion_of_affineRing_stdLattice (hK : IsFunctionField k K)
    (ν : Place k K) {m i : ℕ} {u : Fin i → Fin m → ν.Completion}
    (hu_mem : ∀ p q, u p q ∈ affineRing ν)
    (hu_li : LinearIndependent ↥(affineRing ν) u) :
    LinearIndependent ν.Completion u := by
  let u_K : Fin i → Fin m → K := fun p q ↦
    (affineRingEquivHolomorphyRing ν ⟨u p q, hu_mem p q⟩ : K)
  have hu_emb : ∀ p q, ν.completionEmbedding (u_K p q) = u p q := fun p q ↦
    completionEmbedding_affineRingEquivHolomorphyRing ν ⟨u p q, hu_mem p q⟩
  have hu_K_li : LinearIndependent K u_K := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have _ : IsFractionRing ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) K :=
      TauCeti.isFractionRing_holomorphyRing hK ⟨ν, not_not.mpr rfl⟩
    have hdiv_ex : ∀ p : Fin i,
        ∃ a b : ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))),
          b ∈ nonZeroDivisors ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) ∧
            (a : K) / (b : K) = c p := fun p ↦ by
      obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective
        ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) (c p)
      exact ⟨a, b, hb, hdiv⟩
    choose a b hb hdiv using hdiv_ex
    let D : ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) := ∏ q : Fin i, b q
    let d : Fin i → ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))) := fun p ↦
      a p * ∏ q ∈ Finset.univ.erase p, b q
    have hb_ne : ∀ p : Fin i, (b p : K) ≠ 0 := fun p h0 ↦
      nonZeroDivisors.ne_zero (hb p) (Subtype.ext h0)
    have hD_coe : (D : K) = ∏ q : Fin i, (b q : K) :=
      map_prod (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))).val _ _
    have hD_ne : (D : K) ≠ 0 := by
      rw [hD_coe]
      exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ hb_ne q
    have hd_eq : ∀ p : Fin i, (d p : K) = (D : K) * c p := fun p ↦ by
      have hD_split : (D : K) = (b p : K) * ∏ q ∈ Finset.univ.erase p, (b q : K) := by
        rw [hD_coe]
        exact (Finset.mul_prod_erase Finset.univ (fun q ↦ (b q : K)) (Finset.mem_univ p)).symm
      have hd_coe : (d p : K) = (a p : K) * ∏ q ∈ Finset.univ.erase p, (b q : K) := by
        change ((a p * ∏ q ∈ Finset.univ.erase p, b q :
            ↥(TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K)))) : K) = _
        rw [Subalgebra.coe_mul]
        congr 1
        exact map_prod (TauCeti.holomorphyRing ({ν}ᶜ : Set (Place k K))).val _ _
      rw [hd_coe, hD_split, ← hdiv p]
      have hbp := hb_ne p
      field_simp [hbp]
    have hsum_K : ∑ p : Fin i, (d p : K) • u_K p = 0 := by
      calc ∑ p : Fin i, (d p : K) • u_K p
          = ∑ p : Fin i, ((D : K) * c p) • u_K p := by simp_rw [hd_eq]
        _ = (D : K) • ∑ p : Fin i, c p • u_K p := by
            rw [Finset.smul_sum]; simp_rw [smul_smul]
        _ = 0 := by rw [hc, smul_zero]
    let r : Fin i → ↥(affineRing ν) := fun p ↦ (affineRingEquivHolomorphyRing ν).symm (d p)
    have hr_emb : ∀ p : Fin i, (r p : ν.Completion) = ν.completionEmbedding (d p : K) :=
      fun p ↦ by
        have h := completionEmbedding_affineRingEquivHolomorphyRing ν (r p)
        simpa [r] using h.symm
    have hsum_R : ∑ p : Fin i, r p • u p = 0 := by
      ext q
      have hq_K : ∑ p : Fin i, (d p : K) * u_K p q = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum_K q
      calc (∑ p : Fin i, r p • u p) q
          = ∑ p : Fin i, (r p : ν.Completion) * u p q := by
            simp [Finset.sum_apply, Subalgebra.smul_def]
        _ = ∑ p : Fin i, ν.completionEmbedding (d p : K) * ν.completionEmbedding (u_K p q) := by
            simp_rw [hr_emb, hu_emb]
        _ = ν.completionEmbedding (∑ p : Fin i, (d p : K) * u_K p q) := by
            rw [map_sum]; simp_rw [map_mul]
        _ = 0 := by rw [hq_K, map_zero]
    intro p
    have hr0 : r p = 0 := Fintype.linearIndependent_iff.mp hu_li r hsum_R p
    have hd0 : d p = 0 :=
      (affineRingEquivHolomorphyRing ν).symm.injective (by simpa [r] using hr0)
    have hmul0 : (D : K) * c p = 0 := by rw [← hd_eq p, hd0]; rfl
    exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ((TauCeti.plucker_ne_zero_iff u_K).mpr hu_K_li)
  have hpl : TauCeti.plucker u s = ν.completionEmbedding (TauCeti.plucker u_K s) := by
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply, ← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext p q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom,
      hu_emb]
  have hu_pl_ne : TauCeti.plucker u ≠ 0 := by
    intro h0
    have hs0 : ν.completionEmbedding (TauCeti.plucker u_K s) = 0 := by
      rw [← hpl, h0]; rfl
    exact hs (ν.completionEmbedding.injective (by simpa using hs0))
  exact (TauCeti.plucker_ne_zero_iff u).mp hu_pl_ne

/-- Any finite `R_ν`-linearly independent family in an `R_ν`-module admitting an `R_ν`-basis is
`K_ν`-linearly independent. -/
theorem linearIndependent_completion_of_affineRing_of_isRBasis (hK : IsFunctionField k K)
    (ν : Place k K) {n m i : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {w : Fin m → Fin n → ν.Completion} (hw : IsRBasis ν Δ w)
    {v : Fin i → Fin n → ν.Completion} (hv_mem : ∀ p, v p ∈ Δ)
    (hv_li : LinearIndependent ↥(affineRing ν) v) :
    LinearIndependent ν.Completion v := by
  obtain ⟨hw_li, hw_span⟩ := (isRBasis_iff ν Δ w).mp hw
  have hcoeff : ∀ p : Fin i, ∃ c : Fin m → ↥(affineRing ν), ∑ q : Fin m, c q • w q = v p :=
    fun p ↦ (Submodule.mem_span_range_iff_exists_fun _).mp (hw_span.symm ▸ hv_mem p)
  choose c hc using hcoeff
  let u : Fin i → Fin m → ν.Completion := fun p q ↦ (c p q : ν.Completion)
  have hu_mem : ∀ p q, u p q ∈ affineRing ν := fun p q ↦ (c p q).2
  have hu_li_R : LinearIndependent ↥(affineRing ν) u := by
    refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    have hsum : ∑ p : Fin i, a p • v p = 0 := by
      calc ∑ p : Fin i, a p • v p
          = ∑ p : Fin i, a p • ∑ q : Fin m, c p q • w q := by simp_rw [← hc]
        _ = ∑ q : Fin m, (∑ p : Fin i, a p * c p q) • w q := by
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; simp_rw [Finset.sum_smul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun q _ ↦ ?_
            have hq : (∑ p : Fin i, a p * c p q : ↥(affineRing ν)) = 0 := by
              apply Subtype.ext
              simpa [u, Finset.sum_apply, Subalgebra.smul_def] using congrFun ha q
            simp [hq]
    exact Fintype.linearIndependent_iff.mp hv_li a hsum
  have hu_li_K : LinearIndependent ν.Completion u :=
    linearIndependent_completion_of_affineRing_stdLattice hK ν hu_mem hu_li_R
  refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
  have hcomb : ∑ q : Fin m, (∑ p : Fin i, a p * u p q) • w q = 0 := by
    calc ∑ q : Fin m, (∑ p : Fin i, a p * u p q) • w q
        = ∑ p : Fin i, a p • ∑ q : Fin m, u p q • w q := by
          simp_rw [Finset.sum_smul, ← smul_smul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.smul_sum]
      _ = ∑ p : Fin i, a p • v p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 1
          exact hc p
      _ = 0 := ha
  have hu0 : ∑ p : Fin i, a p • u p = 0 := by
    ext q
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      Fintype.linearIndependent_iff.mp hw_li (fun q ↦ ∑ p : Fin i, a p * u p q) hcomb q
  exact Fintype.linearIndependent_iff.mp hu_li_K a hu0

/-- Any finite `R_ν`-linearly independent family contained in a lattice `Δ` is `K_ν`-linearly
independent. -/
theorem linearIndependent_completion_of_affineRing (hK : IsFunctionField k K) (ν : Place k K)
    {n i : ℕ} {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsLatticeIn ν V Δ)
    {v : Fin i → Fin n → ν.Completion} (hv_mem : ∀ p, v p ∈ Δ)
    (hv_li : LinearIndependent ↥(affineRing ν) v) :
    LinearIndependent ν.Completion v := by
  obtain ⟨m, w, hw⟩ := ((isLatticeIn_iff ν V Δ).mp hΔ).2.2.1
  exact linearIndependent_completion_of_affineRing_of_isRBasis hK ν hw hv_mem hv_li

/-- Any finite `R_ν`-linearly independent subset of a lattice `Δ` is `K_ν`-linearly
independent. -/
theorem linearIndependent_completion_of_affineRing_set (hK : IsFunctionField k K) (ν : Place k K)
    {n : ℕ} {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsLatticeIn ν V Δ)
    {A : Set (Fin n → ν.Completion)} (hA_fin : A.Finite)
    (hA_sub : A ⊆ (Δ : Set (Fin n → ν.Completion)))
    (hA_li : LinearIndependent ↥(affineRing ν) ((↑) : A → Fin n → ν.Completion)) :
    LinearIndependent ν.Completion ((↑) : A → Fin n → ν.Completion) := by
  let _ : Fintype A := hA_fin.fintype
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let v : Fin (Fintype.card A) → Fin n → ν.Completion := fun p ↦ (e.symm p : Fin n → ν.Completion)
  have hv_K : LinearIndependent ν.Completion v :=
    linearIndependent_completion_of_affineRing hK ν hΔ (fun p ↦ hA_sub (e.symm p).2)
      (hA_li.comp e.symm e.symm.injective)
  have hfun : ((↑) : A → Fin n → ν.Completion) = v ∘ e := funext fun x ↦ by simp [v]
  rw [hfun]
  exact hv_K.comp e e.injective

end LinearIndependence

/-! ### 3. Submodules of lattices and primitive basis extension over a PID -/

section PIDExtension

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private lemma isTorsionFree_submodule (ν : Place k K) {n : ℕ}
    (Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)) :
    Module.IsTorsionFree ↥(affineRing ν) Λ :=
  ⟨fun r hr x₁ x₂ hx ↦ by
    have hr0 : (r : ν.Completion) ≠ 0 := fun h0 ↦ by
      have hr' : r = 0 := Subtype.ext h0
      exact one_ne_zero (hr.1 (by simp [hr'] : r * 1 = r * 0))
    have hx' : (r : ν.Completion) • (x₁ : Fin n → ν.Completion) =
        (r : ν.Completion) • (x₂ : Fin n → ν.Completion) := congrArg Subtype.val hx
    exact Subtype.ext (smul_right_injective (Fin n → ν.Completion) hr0 hx')⟩

/-- Every `R_ν`-submodule of a lattice `Δ` is finitely generated over `R_ν`. -/
theorem moduleFinite_of_le_lattice (hK : IsFunctionField k K) (ν : Place k K) {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    (hΔ : IsLatticeIn ν V Δ) (hΛ : Λ ≤ Δ) :
    Module.Finite ↥(affineRing ν) Λ := by
  have _ : IsDedekindDomain ↥(affineRing ν) := isDedekindDomain_affineRing hK ν
  obtain ⟨m, w, hw⟩ := ((isLatticeIn_iff ν V Δ).mp hΔ).2.2.1
  have _ : Module.Finite ↥(affineRing ν) Δ := Module.Finite.of_basis hw.basis
  have _ : IsNoetherian ↥(affineRing ν) Δ := isNoetherian_of_isNoetherianRing_of_finite _ _
  have _ : Module.Finite ↥(affineRing ν) (Λ.submoduleOf Δ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (Λ.submoduleOf Δ))
  let e : Λ.submoduleOf Δ ≃ₗ[↥(affineRing ν)] Λ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hΛ y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.equiv e

/-- The `R_ν`-rank of an `R_ν`-module admitting an `R_ν`-basis of size `m` is `m`. -/
theorem finrank_affineRing_of_isRBasis {ν : Place k K} {n m : ℕ}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {w : Fin m → Fin n → ν.Completion} (hw : IsRBasis ν Λ w) :
    Module.finrank ↥(affineRing ν) Λ = m := by
  rw [Module.finrank_eq_card_basis hw.basis, Fintype.card_fin]

/-- For an `R_ν`-module admitting an `R_ν`-basis, its `R_ν`-finrank equals `latticeRank`. -/
theorem finrank_affineRing_eq_latticeRank {ν : Place k K} {n m : ℕ}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {w : Fin m → Fin n → ν.Completion} (hw : IsRBasis ν Λ w) :
    Module.finrank ↥(affineRing ν) Λ = latticeRank ν Λ := by
  rw [finrank_affineRing_of_isRBasis hw, hw.card_eq_latticeRank]

/-- For a lattice `Λ` in a subspace `V`, its `R_ν`-finrank equals `latticeRank`. -/
theorem finrank_affineRing_eq_latticeRank_of_isLatticeIn {ν : Place k K} {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΛ : IsLatticeIn ν V Λ) :
    Module.finrank ↥(affineRing ν) Λ = latticeRank ν Λ := by
  obtain ⟨_, _, hw⟩ := ((isLatticeIn_iff ν V Λ).mp hΛ).2.2.1
  exact finrank_affineRing_eq_latticeRank hw

private def pidBasis {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Σ r : ℕ, Module.Basis (Fin r) R M :=
  Module.basisOfFiniteTypeTorsionFree'

/-- When `R_ν` is a PID, every `R_ν`-submodule `Λ` of a lattice `Δ` is a lattice in
`span_{K_ν}(Λ)`. -/
theorem isLatticeIn_of_le_lattice (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    (hΔ : IsLatticeIn ν V Δ) (hΛ : Λ ≤ Δ) :
    IsLatticeIn ν (Submodule.span ν.Completion (Λ : Set (Fin n → ν.Completion))) Λ := by
  have _ : Module.Finite ↥(affineRing ν) Λ := moduleFinite_of_le_lattice hK ν hΔ hΛ
  have _ : Module.IsTorsionFree ↥(affineRing ν) Λ := isTorsionFree_submodule ν Λ
  obtain ⟨r, b⟩ := pidBasis (R := ↥(affineRing ν)) (M := Λ)
  let u : Fin r → Fin n → ν.Completion := fun j ↦ (b j : Fin n → ν.Completion)
  have hu_li_R : LinearIndependent ↥(affineRing ν) u :=
    b.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  have hu_li_K : LinearIndependent ν.Completion u :=
    linearIndependent_completion_of_affineRing hK ν hΔ (fun j ↦ hΛ (b j).2) hu_li_R
  have hu_span : Submodule.span ↥(affineRing ν) (Set.range u) = Λ := by
    have hmap := congrArg (Submodule.map Λ.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hmap
    exact hmap
  have hu : IsRBasis ν Λ u := (isRBasis_iff ν Λ u).mpr ⟨hu_li_K, hu_span⟩
  exact isLatticeIn_of_isRBasis hK hu Submodule.subset_span
    (hu.card_eq_latticeRank.trans (latticeRank_eq ν Λ))

private lemma exists_append_span_li_of_torsionFree_quotient {R E : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup E] [Module R E] {p : ℕ}
    {Λ : Submodule R E} [Module.Finite R Λ]
    {v : Fin p → E} (hv_mem : ∀ j, v j ∈ Λ) (hv_li : LinearIndependent R v)
    (htf : Module.IsTorsionFree R (Λ ⧸ (Submodule.span R (Set.range v)).submoduleOf Λ)) :
    ∃ (s : ℕ) (u : Fin s → E),
      (∀ t, Fin.append v u t ∈ Λ) ∧
      LinearIndependent R (Fin.append v u) ∧
      Submodule.span R (Set.range (Fin.append v u)) = Λ := by
  let P : Submodule R E := Submodule.span R (Set.range v)
  let Psub : Submodule R Λ := P.submoduleOf Λ
  have _ : Module.Finite R (Λ ⧸ Psub) :=
    Module.Finite.of_surjective Psub.mkQ (Submodule.mkQ_surjective Psub)
  have _ : Module.IsTorsionFree R (Λ ⧸ Psub) := htf
  obtain ⟨s, q⟩ := pidBasis (R := R) (M := Λ ⧸ Psub)
  choose u_sub hu_sub using fun j : Fin s ↦ Submodule.Quotient.mk_surjective Psub (q j)
  let u : Fin s → E := fun j ↦ (u_sub j : E)
  have hmem_Λ : ∀ t : Fin (p + s), Fin.append v u t ∈ Λ := fun t ↦
    Fin.addCases (fun j ↦ by rw [Fin.append_left]; exact hv_mem j)
      (fun j ↦ by rw [Fin.append_right]; exact (u_sub j).2) t
  have hspan : Submodule.span R (Set.range (Fin.append v u)) = Λ := by
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem_Λ)) fun x hx ↦ ?_
    let c : Fin s → R := fun j ↦ q.repr (Psub.mkQ ⟨x, hx⟩) j
    have hq_eq : Psub.mkQ ⟨x, hx⟩ = Psub.mkQ (∑ j : Fin s, c j • u_sub j) := by
      calc Psub.mkQ ⟨x, hx⟩
          = ∑ j : Fin s, c j • q j := (q.sum_repr (Psub.mkQ ⟨x, hx⟩)).symm
        _ = ∑ j : Fin s, c j • Psub.mkQ (u_sub j) := by simp_rw [← hu_sub]; rfl
        _ = Psub.mkQ (∑ j : Fin s, c j • u_sub j) := by rw [map_sum]; simp_rw [map_smul]
    have hdiff_P : x - ∑ j : Fin s, c j • u j ∈ P := by
      have hsub : (⟨x, hx⟩ : Λ) - ∑ j : Fin s, c j • u_sub j ∈ Psub := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hq_eq
      simpa [u, Psub, Submodule.submoduleOf] using hsub
    have hP_le_span : P ≤ Submodule.span R (Set.range (Fin.append v u)) :=
      Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ⟨Fin.castAdd s j, by rw [Fin.append_left, hj]⟩
    have hu_mem_span : ∑ j : Fin s, c j • u j ∈ Submodule.span R (Set.range (Fin.append v u)) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j)
        (Submodule.subset_span ⟨Fin.natAdd p j, Fin.append_right v u j⟩)
    have hadd := (Submodule.span R (Set.range (Fin.append v u))).add_mem
      (hP_le_span hdiff_P) hu_mem_span
    simpa [sub_add_cancel] using hadd
  have hli_R : LinearIndependent R (Fin.append v u) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    rw [Fin.sum_univ_add] at ha
    simp_rw [Fin.append_left, Fin.append_right] at ha
    have hsum_Λ : (∑ j : Fin p, a (Fin.castAdd s j) • (⟨v j, hv_mem j⟩ : Λ)) +
        (∑ j : Fin s, a (Fin.natAdd p j) • u_sub j) = 0 := by
      apply Subtype.ext
      simpa [u] using ha
    have hq0 : ∑ j : Fin s, a (Fin.natAdd p j) • q j = 0 := by
      have hmk := congrArg Psub.mkQ hsum_Λ
      rw [map_add, map_zero, map_sum, map_sum] at hmk
      have hv0 : ∑ j : Fin p, Psub.mkQ (a (Fin.castAdd s j) • (⟨v j, hv_mem j⟩ : Λ)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Psub.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
      rw [hv0, zero_add] at hmk
      simpa only [map_smul, Submodule.mkQ_apply, hu_sub] using hmk
    have ha_right : ∀ j : Fin s, a (Fin.natAdd p j) = 0 :=
      Fintype.linearIndependent_iff.mp q.linearIndependent _ hq0
    have ha_left_sum : ∑ j : Fin p, a (Fin.castAdd s j) • v j = 0 := by
      simpa [ha_right] using ha
    have ha_left : ∀ j : Fin p, a (Fin.castAdd s j) = 0 :=
      Fintype.linearIndependent_iff.mp hv_li _ ha_left_sum
    intro t
    exact Fin.addCases ha_left ha_right t
  exact ⟨s, u, hmem_Λ, hli_R, hspan⟩

/-- When `R_ν` is a PID, any primitive family in a submodule `Λ` of a lattice `Δ` extends to an
`R_ν`-basis of `Λ`. -/
theorem exists_isRBasis_extend_primitive (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n p : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    (hΔ : IsLatticeIn ν V Δ) (hΛ : Λ ≤ Δ)
    {v : Fin p → Fin n → ν.Completion} (hv : IsPrimitiveFamily ν Λ v) :
    ∃ (s : ℕ) (u : Fin s → Fin n → ν.Completion), IsRBasis ν Λ (Fin.append v u) := by
  obtain ⟨hv_mem, hv_li_K, hv_prim⟩ := (isPrimitiveFamily_iff ν Λ v).mp hv
  let P : Submodule ↥(affineRing ν) (Fin n → ν.Completion) :=
    Submodule.span ↥(affineRing ν) (Set.range v)
  obtain ⟨_, hP_prim⟩ := (isPrimitiveSubmodule_iff ν Λ P).mp hv_prim
  let Psub : Submodule ↥(affineRing ν) Λ := P.submoduleOf Λ
  have _ : Module.Finite ↥(affineRing ν) Λ := moduleFinite_of_le_lattice hK ν hΔ hΛ
  have htf : Module.IsTorsionFree ↥(affineRing ν) (Λ ⧸ Psub) :=
    ⟨fun r hr q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective Psub q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective Psub q₂
      rw [Submodule.Quotient.eq]
      have hr0 : (r : ν.Completion) ≠ 0 := fun h0 ↦ by
        have hr' : r = 0 := Subtype.ext h0
        exact one_ne_zero (hr.1 (by simp [hr'] : r * 1 = r * 0))
      have hrmem : r • (x₁ - x₂) ∈ Psub := by
        rw [← Submodule.Quotient.mk_eq_zero, smul_sub, Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_eq_zero]
        exact hq
      have hrP : (r : ν.Completion) • ((x₁ - x₂ : Λ) : Fin n → ν.Completion) ∈
          Submodule.span ν.Completion (P : Set (Fin n → ν.Completion)) :=
        Submodule.subset_span hrmem
      have hx_span : ((x₁ - x₂ : Λ) : Fin n → ν.Completion) ∈
          Submodule.span ν.Completion (P : Set (Fin n → ν.Completion)) := by
        have hsm := (Submodule.span ν.Completion (P : Set (Fin n → ν.Completion))).smul_mem
          (r : ν.Completion)⁻¹ hrP
        simpa [inv_smul_smul₀ hr0] using hsm
      have hx_in : ((x₁ - x₂ : Λ) : Fin n → ν.Completion) ∈
          Λ ⊓ (Submodule.span ν.Completion (P : Set (Fin n → ν.Completion))).restrictScalars
            ↥(affineRing ν) := ⟨(x₁ - x₂).2, hx_span⟩
      change ((x₁ - x₂ : Λ) : Fin n → ν.Completion) ∈ P
      exact hP_prim ▸ hx_in⟩
  obtain ⟨s, u, hmem_Λ, hli_R, hspan⟩ :=
    exists_append_span_li_of_torsionFree_quotient hv_mem
      (hv_li_K.restrict_scalars' ↥(affineRing ν)) htf
  have hli_K : LinearIndependent ν.Completion (Fin.append v u) :=
    linearIndependent_completion_of_affineRing hK ν hΔ (fun t ↦ hΛ (hmem_Λ t)) hli_R
  exact ⟨s, u, (isRBasis_iff ν Λ (Fin.append v u)).mpr ⟨hli_K, hspan⟩⟩

/-- Set-indexed primitive basis extension: when `R_ν` is a PID, any primitive subset `P` of a
submodule `Λ` of a lattice `Δ` extends to an `R_ν`-basis of `Λ`. -/
theorem exists_isRBasisSet_extend_primitive (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ Λ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    (hΔ : IsLatticeIn ν V Δ) (hΛ : Λ ≤ Δ)
    {P : Set (Fin n → ν.Completion)} (hP : IsPrimitiveSet ν Λ P) :
    ∃ β : Set (Fin n → ν.Completion), P ⊆ β ∧ IsRBasisSet ν Λ β := by
  obtain ⟨p, v, hv, rfl⟩ := (isPrimitiveSet_iff_exists_isPrimitiveFamily ν Λ P).mp hP
  obtain ⟨s, u, hvu⟩ := exists_isRBasis_extend_primitive hK ν hΔ hΛ hv
  refine ⟨Set.range (Fin.append v u), ?_,
    (isRBasisSet_iff_exists_isRBasis ν Λ _).mpr ⟨p + s, Fin.append v u, hvu, rfl⟩⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castAdd s j, Fin.append_left v u j⟩

end PIDExtension

/-! ### 4. Closure of `Δ`-rational subspaces under sum and intersection -/

section RationalOperations

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private def quotientBasisOfAppend {ν : Place k K} {n m s : ℕ}
    {Δ₁ Δ₂ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {v : Fin m → Fin n → ν.Completion} {u : Fin s → Fin n → ν.Completion}
    (hv : IsRBasis ν Δ₁ v) (hvu : IsRBasis ν Δ₂ (Fin.append v u)) :
    Module.Basis (Fin s) ↥(affineRing ν) (Δ₂ ⧸ Δ₁.submoduleOf Δ₂) := by
  let q : Fin s → Δ₂ ⧸ Δ₁.submoduleOf Δ₂ := fun j ↦
    (Δ₁.submoduleOf Δ₂).mkQ ⟨u j, by
      simpa [Fin.append_right] using hvu.mem_sublattice (Fin.natAdd m j)⟩
  refine Module.Basis.mk (v := q) ?_ ?_
  · refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hsum_in : ∑ j : Fin s, c j • u j ∈ Δ₁ := by
      have hmk : (Δ₁.submoduleOf Δ₂).mkQ (∑ j : Fin s, c j • (⟨u j, by
          simpa [Fin.append_right] using hvu.mem_sublattice (Fin.natAdd m j)⟩ : Δ₂)) = 0 := by
        rw [map_sum]
        simp_rw [map_smul]
        exact hc
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
      change ((∑ j : Fin s, c j • (⟨u j, by
        simpa [Fin.append_right] using hvu.mem_sublattice (Fin.natAdd m j)⟩ : Δ₂) : Δ₂) :
        Fin n → ν.Completion) ∈ Δ₁ at hmk
      simpa using hmk
    have hspan1 : Submodule.span ↥(affineRing ν) (Set.range v) = Δ₁ :=
      ((isRBasis_iff ν Δ₁ v).mp hv).2
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hspan1.symm ▸ hsum_in)
    have hcomb : ∑ t : Fin (m + s), Fin.append a (-c) t • Fin.append v u t = 0 := by
      rw [Fin.sum_univ_add]
      simp_rw [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg]
      exact sub_eq_zero.mpr ha
    intro j
    have hneg : -c j = 0 := by
      simpa [Fin.append_right] using
        Fintype.linearIndependent_iff.mp hvu.linearIndependent_affineRing _ hcomb (Fin.natAdd m j)
    exact neg_eq_zero.mp hneg
  · intro x _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (Δ₁.submoduleOf Δ₂) x
    have hspan2 : Submodule.span ↥(affineRing ν) (Set.range (Fin.append v u)) = Δ₂ :=
      ((isRBasis_iff ν Δ₂ (Fin.append v u)).mp hvu).2
    have hy_mem : (y : Fin n → ν.Completion) ∈
        Submodule.span ↥(affineRing ν) (Set.range (Fin.append v u)) := by
      rw [hspan2]
      exact y.2
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy_mem
    rw [Fin.sum_univ_add] at ha
    simp_rw [Fin.append_left, Fin.append_right] at ha
    have hy_eq : Submodule.Quotient.mk y =
        ∑ j : Fin s, a (Fin.natAdd m j) • q j := by
      have hdiff : y - ∑ j : Fin s, a (Fin.natAdd m j) • (⟨u j, by
          simpa [Fin.append_right] using hvu.mem_sublattice (Fin.natAdd m j)⟩ : Δ₂) ∈
          Δ₁.submoduleOf Δ₂ := by
        rw [Submodule.submoduleOf, Submodule.mem_comap, map_sub, map_sum]
        simp_rw [map_smul, Submodule.coe_subtype]
        rw [← ha, add_sub_cancel_right]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hv.mem_sublattice i)
      have hmk : (Δ₁.submoduleOf Δ₂).mkQ y = (Δ₁.submoduleOf Δ₂).mkQ
          (∑ j : Fin s, a (Fin.natAdd m j) • (⟨u j, by
            simpa [Fin.append_right] using hvu.mem_sublattice (Fin.natAdd m j)⟩ : Δ₂)) := by
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact hdiff
      rw [map_sum] at hmk
      simp_rw [map_smul] at hmk
      exact hmk
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

private lemma finrank_eq_of_free_ker_range {R M N : Type*}
    [CommRing R] [StrongRankCondition R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    {k r : ℕ} (bK : Module.Basis (Fin k) R (LinearMap.ker φ))
    (bR : Module.Basis (Fin r) R (LinearMap.range φ)) :
    Module.finrank R M = k + r := by
  choose lift hlift using fun j : Fin r ↦ LinearMap.mem_range.mp (bR j).2
  let sec : LinearMap.range φ →ₗ[R] M := bR.constr R lift
  have hsec : ∀ y : LinearMap.range φ, φ.rangeRestrict (sec y) = y := by
    have hcomp : φ.rangeRestrict.comp sec = LinearMap.id :=
      bR.ext fun j ↦ by
        apply Subtype.ext
        simpa [sec] using hlift j
    exact fun y ↦ DFunLike.congr_fun hcomp y
  let eSplit : M ≃ₗ[R] LinearMap.ker φ × LinearMap.range φ :=
    { toFun := fun x ↦
        (⟨x - sec (φ.rangeRestrict x), by
            rw [LinearMap.mem_ker, map_sub]
            exact sub_eq_zero.mpr (congrArg Subtype.val (hsec (φ.rangeRestrict x))).symm⟩,
          φ.rangeRestrict x)
      invFun := fun p ↦ (p.1 : M) + sec p.2
      left_inv := fun x ↦ sub_add_cancel x (sec (φ.rangeRestrict x))
      right_inv := fun ⟨⟨x, hx⟩, y⟩ ↦ by
        have hrr : φ.rangeRestrict (x + sec y) = y := by
          rw [map_add, hsec y]
          apply Subtype.ext
          simpa using LinearMap.mem_ker.mp hx
        ext
        · change (x + sec y) - sec (φ.rangeRestrict (x + sec y)) = x
          rw [hrr, add_sub_cancel_right]
        · exact congrArg Subtype.val hrr
      map_add' := fun x₁ x₂ ↦ by
        ext
        · simp [map_add, sub_add_sub_comm]
        · simp [map_add]
      map_smul' := fun c x ↦ by
        ext
        · simp [map_smul, smul_sub]
        · simp [map_smul] }
  have hbM : Module.Basis (Fin k ⊕ Fin r) R M := (bK.prod bR).map eSplit.symm
  rw [Module.finrank_eq_card_basis hbM, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private lemma finrank_le_card_ker_add_card_codomain {R M Q : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup Q] [Module R Q]
    (φ : M →ₗ[R] Q) {k s : ℕ}
    (bK : Module.Basis (Fin k) R (LinearMap.ker φ))
    (bQ : Module.Basis (Fin s) R Q) :
    Module.finrank R M ≤ k + s := by
  have _ : Module.Finite R Q := Module.Finite.of_basis bQ
  have _ : Module.IsTorsionFree R Q := bQ.isTorsionFree
  have _ : Module.Finite R (LinearMap.range φ) :=
    Module.Finite.of_surjective φ.rangeRestrict fun y ↦
      let ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
      ⟨x, Subtype.ext hx⟩
  have _ : Module.IsTorsionFree R (LinearMap.range φ) :=
    (LinearMap.range φ).subtype_injective.moduleIsTorsionFree _ fun _ _ ↦ rfl
  obtain ⟨r, bR⟩ : Σ r : ℕ, Module.Basis (Fin r) R (LinearMap.range φ) :=
    Module.basisOfFiniteTypeTorsionFree'
  have hQ_finrank : Module.finrank R Q = s := by
    rw [Module.finrank_eq_card_basis bQ, Fintype.card_fin]
  have hr_le_s : r ≤ s := by
    have hli : LinearIndependent R (fun j : Fin r ↦ (bR j : Q)) :=
      bR.linearIndependent.map' (LinearMap.range φ).subtype (Submodule.ker_subtype _)
    simpa [hQ_finrank] using hli.fintype_card_le_finrank
  have hfin_M : Module.finrank R M = k + r := finrank_eq_of_free_ker_range φ bK bR
  omega

/-- If a subspace `N` is spanned over `K_ν` by a subset of `Δ ∩ N`, then `N` is `Δ`-rational
whenever `R_ν` is a PID. -/
theorem isRationalSubspace_of_exists_span_subset (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsLatticeIn ν V Δ)
    {N : Submodule ν.Completion (Fin n → ν.Completion)} {S : Set (Fin n → ν.Completion)}
    (hS_sub : S ⊆ (Δ : Set (Fin n → ν.Completion)) ∩ (N : Set (Fin n → ν.Completion)))
    (hS_span : Submodule.span ν.Completion S = N) :
    IsRationalSubspace ν Δ N := by
  let Δ_N := Δ ⊓ N.restrictScalars ↥(affineRing ν)
  have hlat := isLatticeIn_of_le_lattice hK ν hΔ (inf_le_left : Δ_N ≤ Δ)
  have hspan_eq : Submodule.span ν.Completion (Δ_N : Set (Fin n → ν.Completion)) = N := by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.2) ?_
    rw [← hS_span]
    exact Submodule.span_mono fun _ hx ↦ hS_sub hx
  rw [hspan_eq] at hlat
  exact (isRationalSubspace_iff ν Δ N).mpr hlat

/-- When `R_ν` is a PID, the sum of two `Δ`-rational subspaces is `Δ`-rational. -/
theorem isRationalSubspace_sup (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsLatticeIn ν V Δ)
    {L M : Submodule ν.Completion (Fin n → ν.Completion)}
    (hL : IsRationalSubspace ν Δ L) (hM : IsRationalSubspace ν Δ M) :
    IsRationalSubspace ν Δ (L ⊔ M) := by
  let Δ_L := Δ ⊓ L.restrictScalars ↥(affineRing ν)
  let Δ_M := Δ ⊓ M.restrictScalars ↥(affineRing ν)
  have hS_sub : ((Δ_L : Set (Fin n → ν.Completion)) ∪ (Δ_M : Set (Fin n → ν.Completion))) ⊆
      (Δ : Set (Fin n → ν.Completion)) ∩ ((L ⊔ M : Submodule ν.Completion _) : Set _) := by
    rintro x (⟨hxΔ, hxL⟩ | ⟨hxΔ, hxM⟩)
    · exact ⟨hxΔ, Submodule.mem_sup_left hxL⟩
    · exact ⟨hxΔ, Submodule.mem_sup_right hxM⟩
  have hS_span : Submodule.span ν.Completion
      ((Δ_L : Set (Fin n → ν.Completion)) ∪ (Δ_M : Set (Fin n → ν.Completion))) = L ⊔ M := by
    rw [Submodule.span_union, ((isRationalSubspace_iff ν Δ L).mp hL).span_eq,
      ((isRationalSubspace_iff ν Δ M).mp hM).span_eq]
  exact isRationalSubspace_of_exists_span_subset hK ν hΔ hS_sub hS_span

/-- When `R_ν` is a PID, the intersection of two `Δ`-rational subspaces is `Δ`-rational. -/
theorem isRationalSubspace_inf (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsLatticeIn ν V Δ)
    {L M : Submodule ν.Completion (Fin n → ν.Completion)}
    (hL : IsRationalSubspace ν Δ L) (hM : IsRationalSubspace ν Δ M) :
    IsRationalSubspace ν Δ (L ⊓ M) := by
  let Δ_L := Δ ⊓ L.restrictScalars ↥(affineRing ν)
  let Δ_M := Δ ⊓ M.restrictScalars ↥(affineRing ν)
  let Δ_LM := Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)
  let Δ_cap := Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)
  have hLM : IsRationalSubspace ν Δ (L ⊔ M) := isRationalSubspace_sup hK ν hΔ hL hM
  have hL_lat : IsLatticeIn ν L Δ_L := (isRationalSubspace_iff ν Δ L).mp hL
  have hM_lat : IsLatticeIn ν M Δ_M := (isRationalSubspace_iff ν Δ M).mp hM
  have hLM_lat : IsLatticeIn ν (L ⊔ M) Δ_LM := (isRationalSubspace_iff ν Δ (L ⊔ M)).mp hLM
  have hrk_L : latticeRank ν Δ_L = Module.finrank ν.Completion L :=
    ((isLatticeIn_iff ν L Δ_L).mp hL_lat).2.2.2
  have hrk_M : latticeRank ν Δ_M = Module.finrank ν.Completion M :=
    ((isLatticeIn_iff ν M Δ_M).mp hM_lat).2.2.2
  have hrk_LM : latticeRank ν Δ_LM = Module.finrank ν.Completion ↥(L ⊔ M) :=
    ((isLatticeIn_iff ν (L ⊔ M) Δ_LM).mp hLM_lat).2.2.2
  have hcap_lat :
      IsLatticeIn ν (Submodule.span ν.Completion (Δ_cap : Set (Fin n → ν.Completion))) Δ_cap :=
    isLatticeIn_of_le_lattice hK ν hΔ (inf_le_left : Δ_cap ≤ Δ)
  have hcap_span_le : Submodule.span ν.Completion (Δ_cap : Set (Fin n → ν.Completion)) ≤ L ⊓ M :=
    Submodule.span_le.mpr fun _ hx ↦ hx.2
  have hle_cap : latticeRank ν Δ_cap ≤ Module.finrank ν.Completion ↥(L ⊓ M) := by
    rw [latticeRank_eq]
    exact Submodule.finrank_mono hcap_span_le
  have hdim_mod := Submodule.finrank_sup_add_finrank_inf_eq L M
  obtain ⟨m, v, hv⟩ := ((isLatticeIn_iff ν M Δ_M).mp hM_lat).2.2.1
  have hv_prim : IsPrimitiveFamily ν Δ_LM v :=
    isPrimitiveFamily_of_isRBasis_inter_subspace ν hv le_sup_right
  obtain ⟨s, u, hvu⟩ := exists_isRBasis_extend_primitive hK ν hΔ (inf_le_left : Δ_LM ≤ Δ) hv_prim
  have hm_rk : m = latticeRank ν Δ_M := hv.card_eq_latticeRank
  have hms_rk : m + s = latticeRank ν Δ_LM := hvu.card_eq_latticeRank
  let Q := Δ_LM ⧸ Δ_M.submoduleOf Δ_LM
  let bQ : Module.Basis (Fin s) ↥(affineRing ν) Q := quotientBasisOfAppend hv hvu
  let inclL : Δ_L →ₗ[↥(affineRing ν)] Δ_LM :=
    Submodule.inclusion (inf_le_inf_left Δ (fun _ hx ↦ Submodule.mem_sup_left hx))
  let φ : Δ_L →ₗ[↥(affineRing ν)] Q := (Δ_M.submoduleOf Δ_LM).mkQ.comp inclL
  have _ : Module.Finite ↥(affineRing ν) Δ_L :=
    moduleFinite_of_le_lattice hK ν hΔ (inf_le_left : Δ_L ≤ Δ)
  let eKer : LinearMap.ker φ ≃ₗ[↥(affineRing ν)] Δ_cap :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2.1, ⟨x.1.2.2, by
        have hmem : inclL x.1 ∈ Δ_M.submoduleOf Δ_LM := by
          have hx := LinearMap.mem_ker.mp x.2
          rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
          exact hx
        exact hmem.2⟩⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, ⟨y.2.1, y.2.2.1⟩⟩, by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨y.2.1, y.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨k_r, w_cap, hw_cap⟩ := ((isLatticeIn_iff ν _ Δ_cap).mp hcap_lat).2.2.1
  let bK : Module.Basis (Fin k_r) ↥(affineRing ν) (LinearMap.ker φ) := hw_cap.basis.map eKer.symm
  have hfin_L_le : Module.finrank ↥(affineRing ν) Δ_L ≤ k_r + s :=
    finrank_le_card_ker_add_card_codomain φ bK bQ
  have hk_rk : k_r = latticeRank ν Δ_cap := hw_cap.card_eq_latticeRank
  have hfin_L_rk : Module.finrank ↥(affineRing ν) Δ_L = latticeRank ν Δ_L :=
    finrank_affineRing_eq_latticeRank_of_isLatticeIn hL_lat
  have hcap_rk_eq : latticeRank ν Δ_cap = Module.finrank ν.Completion ↥(L ⊓ M) := by omega
  have hcap_span_eq :
      Submodule.span ν.Completion (Δ_cap : Set (Fin n → ν.Completion)) = L ⊓ M :=
    Submodule.eq_of_le_of_finrank_eq hcap_span_le (by rw [← latticeRank_eq]; exact hcap_rk_eq)
  rw [hcap_span_eq] at hcap_lat
  exact (isRationalSubspace_iff ν Δ (L ⊓ M)).mpr hcap_lat

/-- When `R_ν` is a PID, both the sum and intersection of two `Δ`-rational subspaces are
`Δ`-rational. -/
theorem isRationalSubspace_sup_and_inf (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {V : Submodule ν.Completion (Fin n → ν.Completion)}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsLatticeIn ν V Δ)
    {L M : Submodule ν.Completion (Fin n → ν.Completion)}
    (hL : IsRationalSubspace ν Δ L) (hM : IsRationalSubspace ν Δ M) :
    IsRationalSubspace ν Δ (L ⊔ M) ∧ IsRationalSubspace ν Δ (L ⊓ M) :=
  ⟨isRationalSubspace_sup hK ν hΔ hL hM, isRationalSubspace_inf hK ν hΔ hL hM⟩

end RationalOperations

end Papers.arxiv_2403_19453
