/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10335.Defs
public import Papers.arxiv_2412_10335.WellCovered
public import Papers.arxiv_2412_10335.AssociatedPrimes
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.CoordinateSubspace
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
import PaperLib.RingTheory.GradedAlgebra.Noetherian
import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Graded Cohen–Macaulay Criterion and the Herzog–Hibi Theorem

This module formalizes the graded Cohen–Macaulay criterion via homogeneous linear regular
sequences, its specialization to perfect matchings of separable regular edges, and the
Herzog–Hibi classification of Cohen–Macaulay bipartite graphs (Theorem `\label{bipartite}`)
from Brennan and Morey, *Regular Edges, Matchings and Hilbert Series* (`arXiv:2412.10335`,
DOI `10.1007/s10801-025-01495-3`), working strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `isCohenMacaulay_of_linear_regular_artinian`: if a Noetherian standard `ℕ`-graded `k`-algebra
  `A` admits a weakly regular sequence `f : Fin d → A` of degree-1 elements whose quotient
  `A ⧸ Ideal.ofList (List.ofFn f)` is finite-dimensional over `k`, then `A` is finitely generated
  and free over `MvPolynomial (Fin d) k` and hence `TauCeti.Ring.IsCohenMacaulay A`.
- `LoopGraph.isCohenMacaulay_of_covering_isWeaklyRegular` and
  `isCohenMacaulay_of_perfectMatching_separable`: Cohen–Macaulayness of edge rings when a disjoint
  covering list of edges yields a weakly regular sequence of edge sums.
- `IsHerzogHibiTransitive`, `isHerzogHibiTransitive_iff_forall_hasPropertyP`,
  `herzog_hibi_isWeaklyRegular_of_transitive`, `isWellCovered_of_isCohenMacaulay_edgeRing`,
  `isHerzogHibiTransitive_of_isWellCovered`, and `herzog_hibi_theorem`: Theorem `\label{bipartite}`
  and the accompanying Property `P` remark in Section 2.
-/

public section

universe u v

namespace Papers.arxiv_2412_10335

open _root_.SimpleGraph MvPolynomial
open scoped Pointwise

/-! ### 1. Graded Cohen–Macaulay Criterion via Linear Regular Sequences -/

section GradedCohenMacaulayCriterion

private lemma graded_nakayama_surjective {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {d : ℕ} {f : Fin d → A} (hf : ∀ i, f i ∈ 𝒜 1)
    {ι : Type*} (deg : ι → ℕ) (e : ι → A) (he : ∀ i, e i ∈ 𝒜 (deg i))
    (hspan : ∀ n, ∀ a ∈ 𝒜 n,
      Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a ∈
        Submodule.span k (Set.range fun i : {i : ι // deg i = n} ↦
          Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) (e i.1))) :
    let _ : Algebra (MvPolynomial (Fin d) k) A := (MvPolynomial.aeval f).toRingHom.toAlgebra
    Function.Surjective
      (Finsupp.linearCombination (MvPolynomial (Fin d) k) e :
        (ι →₀ MvPolynomial (Fin d) k) →ₗ[MvPolynomial (Fin d) k] A) := by
  classical
  intro _
  let Ψ : (ι →₀ MvPolynomial (Fin d) k) →ₗ[MvPolynomial (Fin d) k] A :=
    Finsupp.linearCombination (MvPolynomial (Fin d) k) e
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  have hrange_smul : ∀ (j : Fin d) (y : A),
      y ∈ LinearMap.range Ψ → f j * y ∈ LinearMap.range Ψ := by
    rintro j y ⟨g, rfl⟩
    refine ⟨(MvPolynomial.X (R := k) j) • g, ?_⟩
    rw [map_smul, Algebra.smul_def]
    change MvPolynomial.aeval f (MvPolynomial.X j) * Ψ g = f j * Ψ g
    rw [MvPolynomial.aeval_X]
  have hpiece : ∀ n : ℕ, ∀ a ∈ 𝒜 n, a ∈ LinearMap.range Ψ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan n a ha)
      let z : A := ∑ i ∈ c.support, c i • e i.1
      have hz_range : z ∈ LinearMap.range Ψ := by
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        refine ⟨Finsupp.single i.1 (MvPolynomial.C (c i)), ?_⟩
        rw [Finsupp.linearCombination_single]
        change (MvPolynomial.aeval f (MvPolynomial.C (c i))) * e i.1 = c i • e i.1
        rw [MvPolynomial.aeval_C, Algebra.smul_def]
      have hz_deg : z ∈ 𝒜 n := Submodule.sum_mem (𝒜 n) fun ⟨i₀, hi₀⟩ _ ↦
        (𝒜 n).smul_mem _ (by simpa [hi₀] using he i₀)
      have hsub_mem : a - z ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hc, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Ideal.Quotient.mkₐ_eq_mk k I, map_smul, Ideal.Quotient.mkₐ_eq_mk]
      have hsub_deg : a - z ∈ 𝒜 n := sub_mem ha hz_deg
      have hsub_range : a - z ∈ LinearMap.range Ψ := by
        have hI_eq : I = Ideal.span (Set.range f) := by
          change Ideal.span {r : A | r ∈ List.ofFn f} = Ideal.span (Set.range f)
          congr 1
          ext y
          simp [List.mem_ofFn]
        rw [hI_eq, Ideal.mem_span_range_iff_exists_fun] at hsub_mem
        obtain ⟨r, hr⟩ := hsub_mem
        cases n with
        | zero =>
          have h0 : a - z = 0 := by
            rw [← DirectSum.decompose_of_mem_same 𝒜 hsub_deg, ← hr,
              DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 (hf j) (by omega)]
          rw [h0]
          exact Submodule.zero_mem _
        | succ m =>
          have hdec : a - z = ∑ j : Fin d,
              f j * (DirectSum.decompose 𝒜 (r j) m : A) := by
            rw [← DirectSum.decompose_of_mem_same 𝒜 hsub_deg, ← hr,
              DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_comm (r j) (f j), show m + 1 = 1 + m by omega,
              DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (hf j)]
          rw [hdec]
          refine Submodule.sum_mem _ fun j _ ↦ hrange_smul j _ ?_
          exact ih m (Nat.lt_succ_self m) _ (DirectSum.decompose 𝒜 (r j) m).2
      simpa [sub_add_cancel] using Submodule.add_mem _ hsub_range hz_range
  intro a
  rw [← LinearMap.mem_range, ← DirectSum.sum_support_decompose 𝒜 a]
  exact Submodule.sum_mem _ fun n _ ↦ hpiece n _ (DirectSum.decompose 𝒜 a n).2

private lemma graded_regular_psi_injective :
    ∀ (d : ℕ) {k A : Type*} [Field k] [CommRing A] [Algebra k A]
      {f : Fin d → A}, RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f) →
      ∀ {ι : Type*} (e : ι → A),
      (LinearIndependent k fun i : ι ↦
        Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) (e i)) →
      let _ : Algebra (MvPolynomial (Fin d) k) A := (MvPolynomial.aeval f).toRingHom.toAlgebra
      Function.Injective
        (Finsupp.linearCombination (MvPolynomial (Fin d) k) e :
          (ι →₀ MvPolynomial (Fin d) k) →ₗ[MvPolynomial (Fin d) k] A) := by
  intro d
  induction d with
  | zero =>
    intro k A _ _ _ f _ ι e hlind _ g₁ g₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set g : ι →₀ MvPolynomial (Fin 0) k := g₁ - g₂
    let eq0 := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
    have hcoeff : ∀ i : ι, eq0 (g i) = 0 := by
      have hc : ∑ i ∈ g.support, eq0 (g i) • e i = 0 := by
        have hg_sum : Finsupp.linearCombination (MvPolynomial (Fin 0) k) e g =
            ∑ i ∈ g.support, (eq0 (g i)) • e i := by
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change MvPolynomial.aeval f (g i) * e i = eq0 (g i) • e i
          have hgi : g i = MvPolynomial.C (eq0 (g i)) := by
            simpa [eq0] using (eq0.symm_apply_apply (g i)).symm
          conv_lhs => rw [hgi, MvPolynomial.aeval_C, ← Algebra.smul_def]
        exact hg_sum ▸ hEq
      have hcq : ∑ i ∈ g.support, eq0 (g i) •
          Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) (e i) = 0 := by
        have := congrArg (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f))) hc
        rw [map_zero, map_sum] at this
        simpa only [← Ideal.Quotient.mkₐ_eq_mk k _, map_smul] using this
      exact linearIndependent_iff''.mp hlind g.support (fun j ↦ eq0 (g j))
        (fun j hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, map_zero]) hcq
    exact Finsupp.ext fun i ↦ eq0.injective ((hcoeff i).trans (map_zero eq0).symm)
  | succ d ih =>
    intro k A _ _ _ f hreg ι e hlind _
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    rw [LinearMap.mem_ker] at hg
    let mdeg (h : ι →₀ MvPolynomial (Fin (d + 1)) k) : ℕ :=
      h.support.sup fun i ↦ (MvPolynomial.finSuccEquiv k d (h i)).natDegree + 1
    suffices hmain : ∀ N : ℕ, ∀ g : ι →₀ MvPolynomial (Fin (d + 1)) k,
        mdeg g ≤ N →
        Finsupp.linearCombination (MvPolynomial (Fin (d + 1)) k) e g = 0 → g = 0 from
      hmain (mdeg g) g le_rfl hg
    intro N
    induction N with
    | zero =>
      intro g hm _
      refine Finsupp.ext fun i ↦ ?_
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hi
      dsimp only [mdeg] at hm
      have hle := Finset.le_sup (f := fun i ↦ (MvPolynomial.finSuccEquiv k d (g i)).natDegree + 1)
        (Finsupp.mem_support_iff.mpr hi)
      omega
    | succ N ihN =>
      intro g hm hg
      let f₀ : A := f 0
      let f' : Fin d → A := fun j ↦ f j.succ
      have hcons : List.ofFn f = f₀ :: List.ofFn f' := List.ofFn_succ
      rw [hcons, RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
      obtain ⟨hf₀_reg, hreg'⟩ := hreg
      let A' := A ⧸ Ideal.span {f₀}
      let qmk : A →ₐ[k] A' := Ideal.Quotient.mkₐ k (Ideal.span {f₀})
      let f'' : Fin d → A' := fun j ↦ qmk (f' j)
      have hf₀_eq : (f₀ • (⊤ : Submodule A A)) = Ideal.span {f₀} := by
        ext x
        simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
          Ideal.mem_span_singleton, smul_eq_mul, dvd_iff_exists_eq_mul_right, eq_comm]
      have hreg_q : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn f') :=
        ((Submodule.quotEquivOfEq _ _ hf₀_eq).isWeaklyRegular_congr (List.ofFn f')).mp hreg'
      have hreg'' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn f'') := by
        have hmap_eq : (List.ofFn f').map (algebraMap A A') = List.ofFn f'' := by
          rw [Ideal.Quotient.algebraMap_eq, List.map_ofFn]
          rfl
        rw [← hmap_eq]
        exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := A) (S := A')
          (M := A') (List.ofFn f')).mpr hreg_q
      have hmap : Ideal.ofList (List.ofFn f'') =
          (Ideal.ofList (List.ofFn f)).map (Ideal.Quotient.mk (Ideal.span {f₀})) := by
        rw [hcons, Ideal.ofList_cons, Ideal.map_sup]
        have hspan0 : (Ideal.span {f₀}).map (Ideal.Quotient.mk (Ideal.span {f₀})) = ⊥ := by
          rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_singleton f₀)), Ideal.span_singleton_eq_bot]
        rw [hspan0, bot_sup_eq, Ideal.map_ofList, List.map_ofFn]
        rfl
      have hle_f₀ : Ideal.span {f₀} ≤ Ideal.ofList (List.ofFn f) := by
        rw [hcons, Ideal.ofList_cons]; exact le_sup_left
      let hquot_equiv : (A' ⧸ Ideal.ofList (List.ofFn f'')) ≃ₐ[k]
          (A ⧸ Ideal.ofList (List.ofFn f)) :=
        (Ideal.quotientEquivAlgOfEq k hmap).trans
          (DoubleQuot.quotQuotEquivQuotOfLEₐ k hle_f₀)
      have hlind'' : LinearIndependent k fun i : ι ↦
          Ideal.Quotient.mk (Ideal.ofList (List.ofFn f'')) (qmk (e i)) := by
        have hcomp : (fun i : ι ↦ Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) (e i)) =
            hquot_equiv.toLinearMap ∘
              (fun i ↦ Ideal.Quotient.mk (Ideal.ofList (List.ofFn f'')) (qmk (e i))) := rfl
        rw [hcomp] at hlind
        exact hlind.of_comp hquot_equiv.toLinearMap
      let π₀ : MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin d) k :=
        ((Polynomial.aeval (0 : MvPolynomial (Fin d) k)).restrictScalars k).comp
          (MvPolynomial.finSuccEquiv k d).toAlgHom
      let _ : Algebra (MvPolynomial (Fin d) k) A' := (MvPolynomial.aeval f'').toRingHom.toAlgebra
      let g₀ : ι →₀ MvPolynomial (Fin d) k := g.mapRange π₀ (map_zero π₀)
      have hπ₀_comm : ∀ p : MvPolynomial (Fin (d + 1)) k,
          MvPolynomial.aeval f'' (π₀ p) = qmk (MvPolynomial.aeval f p) := by
        intro p
        have hcomp : (MvPolynomial.aeval f'').comp π₀ = qmk.comp (MvPolynomial.aeval f) := by
          apply MvPolynomial.algHom_ext
          intro i
          cases i using Fin.cases with
          | zero =>
            rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
            change MvPolynomial.aeval f'' (Polynomial.aeval (0 : MvPolynomial (Fin d) k)
              (MvPolynomial.finSuccEquiv k d (MvPolynomial.X 0))) = qmk (f 0)
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.aeval_X, map_zero]
            exact (Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.subset_span (Set.mem_singleton f₀))).symm
          | succ j =>
            rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
            change MvPolynomial.aeval f'' (Polynomial.aeval (0 : MvPolynomial (Fin d) k)
              (MvPolynomial.finSuccEquiv k d (MvPolynomial.X j.succ))) = qmk (f j.succ)
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.aeval_C, Algebra.algebraMap_self,
              RingHom.id_apply, MvPolynomial.aeval_X]
        exact AlgHom.congr_fun hcomp p
      have hg₀_sum : Finsupp.linearCombination (MvPolynomial (Fin d) k) (fun i ↦ qmk (e i)) g₀ =
          0 := by
        have hq : qmk (Finsupp.linearCombination (MvPolynomial (Fin (d + 1)) k) e g) = 0 := by
          rw [hg, map_zero]
        rw [← hq]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        rw [Finset.sum_subset Finsupp.support_mapRange (fun i _ hi ↦ by
          change g₀ i • qmk (e i) = 0
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change MvPolynomial.aeval f'' (π₀ (g i)) * qmk (e i) =
          qmk (MvPolynomial.aeval f (g i) * e i)
        rw [map_mul, hπ₀_comm]
      have hg₀_zero : g₀ = 0 := ih hreg'' (fun i ↦ qmk (e i)) hlind'' hg₀_sum
      have hcoeff0 : ∀ i : ι, (MvPolynomial.finSuccEquiv k d (g i)).coeff 0 = 0 := by
        intro i
        have hi0 : Polynomial.aeval (0 : MvPolynomial (Fin d) k)
            (MvPolynomial.finSuccEquiv k d (g i)) = 0 := by
          simpa [g₀, π₀] using congr_arg (fun t : ι →₀ MvPolynomial (Fin d) k ↦ t i) hg₀_zero
        rwa [Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero] at hi0
      let hdiv (i : ι) : MvPolynomial (Fin (d + 1)) k :=
        (MvPolynomial.finSuccEquiv k d).symm (Polynomial.divX (MvPolynomial.finSuccEquiv k d (g i)))
      have hg_factor : ∀ i : ι, g i = MvPolynomial.X 0 * hdiv i := by
        intro i
        apply (MvPolynomial.finSuccEquiv k d).injective
        rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
        have hx := Polynomial.X_mul_divX_add (MvPolynomial.finSuccEquiv k d (g i))
        rw [hcoeff0 i, map_zero, add_zero] at hx
        exact hx.symm
      let h : ι →₀ MvPolynomial (Fin (d + 1)) k :=
        Finsupp.onFinset g.support hdiv fun i hi ↦ by
          by_contra hi'
          exact hi (by simp [hdiv, Finsupp.notMem_support_iff.mp hi'])
      have hmul : f₀ * Finsupp.linearCombination (MvPolynomial (Fin (d + 1)) k) e h = 0 := by
        have hsum_eq : Finsupp.linearCombination (MvPolynomial (Fin (d + 1)) k) e h =
            ∑ i ∈ g.support, MvPolynomial.aeval f (hdiv i) * e i := by
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          exact Finset.sum_subset Finsupp.support_onFinset_subset fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        rw [hsum_eq, Finset.mul_sum, ← hg]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change f₀ * (MvPolynomial.aeval f (hdiv i) * e i) = MvPolynomial.aeval f (g i) * e i
        rw [← mul_assoc, hg_factor i, map_mul, MvPolynomial.aeval_X]
      have hh_comb : Finsupp.linearCombination (MvPolynomial (Fin (d + 1)) k) e h = 0 :=
        hf₀_reg (by simpa [smul_eq_mul] using hmul)
      have hm_lt : mdeg h ≤ N := by
        dsimp only [mdeg] at hm ⊢
        refine Finset.sup_le fun i hi ↦ ?_
        have hle_g := Finset.le_sup
          (f := fun i ↦ (MvPolynomial.finSuccEquiv k d (g i)).natDegree + 1)
          (Finsupp.support_onFinset_subset hi)
        by_cases hdeg0 : (MvPolynomial.finSuccEquiv k d (g i)).natDegree = 0
        · exfalso
          have hdiv0 : Polynomial.divX (MvPolynomial.finSuccEquiv k d (g i)) = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.divX_C]
          exact Finsupp.mem_support_iff.mp hi (by change hdiv i = 0; simp [hdiv, hdiv0])
        · have hlt : (Polynomial.divX (MvPolynomial.finSuccEquiv k d (g i))).natDegree + 1 ≤
              (MvPolynomial.finSuccEquiv k d (g i)).natDegree := by
            rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
          change (MvPolynomial.finSuccEquiv k d (hdiv i)).natDegree + 1 ≤ N
          dsimp only [hdiv]
          rw [AlgEquiv.apply_symm_apply]
          omega
      have hh0 : h = 0 := ihN h hm_lt hh_comb
      refine Finsupp.ext fun i ↦ ?_
      have hhi0 : hdiv i = 0 := congr_arg (fun t : ι →₀ MvPolynomial (Fin (d + 1)) k ↦ t i) hh0
      rw [Finsupp.coe_zero, Pi.zero_apply, hg_factor i, hhi0, mul_zero]

private lemma isHomogeneous_ideal_ofList {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] :
    ∀ {d : ℕ} {f : Fin d → A}, (∀ i, f i ∈ 𝒜 1) →
      (Ideal.ofList (List.ofFn f)).IsHomogeneous 𝒜
  | 0, f, _ => by
    rw [List.ofFn_zero, Ideal.ofList_nil]
    exact Ideal.IsHomogeneous.bot (𝒜 := 𝒜)
  | d + 1, f, hf => by
    rw [List.ofFn_succ, Ideal.ofList_cons]
    refine (Ideal.isHomogeneous_span_singleton 𝒜 ⟨1, hf 0⟩).sup ?_
    exact isHomogeneous_ideal_ofList 𝒜 (fun j ↦ hf j.succ)

private lemma mvPolynomial_isCohenMacaulay {k : Type*} [Field k] (d : ℕ) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin d) k) := by
  have hkCM : TauCeti.Ring.IsCohenMacaulay k := TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  rw [TauCeti.Ring.isCohenMacaulay_iff]
  refine ⟨MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩, fun q hq ↦ ?_⟩
  exact MvPolynomial.isCohenMacaulay_localization_atPrime (fun p _ ↦
    hkCM.isCohenMacaulay_localization p) q

/-- If a Noetherian `ℕ`-graded `k`-algebra `A` admits a weakly regular sequence `f : Fin d → A` of
degree-`1` elements whose quotient graded pieces `𝒬 n` are finite-dimensional over `k` and vanish
above degree `N`, then `A` is Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay A`). -/
theorem isCohenMacaulay_of_linear_regular_of_eventually_bot
    {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] [IsNoetherianRing A]
    {d : ℕ} {f : Fin d → A} (hf : ∀ i, f i ∈ 𝒜 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hfin : ∀ n, Module.Finite k (TauCeti.GradedAlgebra.quotientPiece 𝒜
      (Ideal.ofList (List.ofFn f)) n))
    {N : ℕ} (hvan : ∀ n > N, TauCeti.GradedAlgebra.quotientPiece 𝒜
      (Ideal.ofList (List.ofFn f)) n = ⊥) :
    TauCeti.Ring.IsCohenMacaulay A := by
  classical
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let 𝒬 := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  have hI_hom : I.IsHomogeneous 𝒜 := isHomogeneous_ideal_ofList 𝒜 hf
  have hQ_indep : iSupIndep 𝒬 := TauCeti.GradedAlgebra.iSupIndep_quotientPiece 𝒜 I hI_hom
  let b : ∀ n : ℕ, Module.Basis (Fin (Module.finrank k (𝒬 n))) k (𝒬 n) := fun n ↦
    let _ := hfin n; Module.finBasis k (𝒬 n)
  let ι : Type := Σ n : Fin (N + 1), Fin (Module.finrank k (𝒬 n.1))
  have hlifts : ∀ i : ι, ∃ a ∈ 𝒜 i.1.1, Ideal.Quotient.mk I a = (b i.1.1 i.2 : A ⧸ I) := fun i ↦
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp (b i.1.1 i.2).2
  let e : ι → A := fun i ↦ (hlifts i).choose
  have he_mem : ∀ i : ι, e i ∈ 𝒜 i.1.1 := fun i ↦ (hlifts i).choose_spec.1
  have he_mk : ∀ i : ι, Ideal.Quotient.mk I (e i) = (b i.1.1 i.2 : A ⧸ I) := fun i ↦
    (hlifts i).choose_spec.2
  have hspan : ∀ n, ∀ a ∈ 𝒜 n,
      Ideal.Quotient.mk I a ∈ Submodule.span k (Set.range fun i : {i : ι // i.1.1 = n} ↦
        Ideal.Quotient.mk I (e i.1)) := by
    intro n a ha
    by_cases hn : n ≤ N
    · let nF : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
      let x : 𝒬 n :=
        ⟨Ideal.Quotient.mk I a, TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I ha⟩
      have hx_eq : Ideal.Quotient.mk I a =
          ∑ j : Fin (Module.finrank k (𝒬 n)), (b n).repr x j • (b n j : A ⧸ I) := by
        have hsum := congrArg (Subtype.val : 𝒬 n → A ⧸ I) ((b n).sum_repr x).symm
        change Ideal.Quotient.mk I a = ((∑ j, (b n).repr x j • b n j : 𝒬 n) : A ⧸ I) at hsum
        rwa [Submodule.coe_sum] at hsum
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨⟨nF, j⟩, rfl⟩, he_mk ⟨nF, j⟩⟩)
    · have hmem : Ideal.Quotient.mk I a ∈ 𝒬 n :=
        TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I ha
      dsimp only [𝒬] at hmem
      rw [hvan n (Nat.lt_of_not_le hn), Submodule.mem_bot] at hmem
      rw [hmem]; exact Submodule.zero_mem _
  have hlind : LinearIndependent k fun i : ι ↦ Ideal.Quotient.mk I (e i) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    let s_n (n : Fin (N + 1)) : A ⧸ I :=
      ∑ j ∈ s.filter (fun p : ι ↦ p.1 = n), g j • Ideal.Quotient.mk I (e j)
    have hsn_mem (n : Fin (N + 1)) : s_n n ∈ 𝒬 n.1 := Submodule.sum_mem _ fun p hp ↦ by
      have hp_eq : p.1 = n := (Finset.mem_filter.mp hp).2
      rw [he_mk]; exact (𝒬 n.1).smul_mem _ (hp_eq ▸ (b p.1.1 p.2).2)
    let df : Π₀ n : Fin (N + 1), 𝒬 n.1 :=
      ∑ n ∈ (Finset.univ : Finset (Fin (N + 1))),
        DFinsupp.single (β := fun m : Fin (N + 1) ↦ 𝒬 m.1) n ⟨s_n n, hsn_mem n⟩
    have hdf0 : df = 0 := (hQ_indep.comp Fin.val_injective).dfinsupp_lsum_injective <| by
      simp only [df, map_sum, DFinsupp.lsum_single, Submodule.coe_subtype, map_zero]
      rw [← hg]
      exact Finset.sum_fiberwise s (fun p : ι ↦ p.1) (fun p ↦ g p • Ideal.Quotient.mk I (e p))
    have hsn0 : s_n i.1 = 0 := by
      have h1 := congr_arg (fun d : Π₀ m : Fin (N + 1), 𝒬 m.1 ↦ (d i.1 : A ⧸ I)) hdf0
      simpa [df, DFinsupp.sum_apply, Finset.sum_apply] using h1
    let c : Fin (Module.finrank k (𝒬 i.1.1)) → k := fun j ↦
      if (⟨i.1, j⟩ : ι) ∈ s then g ⟨i.1, j⟩ else 0
    have hsum_c : ∑ j : Fin (Module.finrank k (𝒬 i.1.1)), c j • (b i.1.1 j : 𝒬 i.1.1) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hsn0]
      simp only [c, s_n, Submodule.coe_smul]
      have hite : ∀ j : Fin (Module.finrank k (𝒬 i.1.1)),
          (if (⟨i.1, j⟩ : ι) ∈ s then g ⟨i.1, j⟩ else 0) • (b i.1.1 j : A ⧸ I) =
            if (⟨i.1, j⟩ : ι) ∈ s then g ⟨i.1, j⟩ • Ideal.Quotient.mk I (e ⟨i.1, j⟩) else 0 :=
        fun j ↦ by split_ifs <;> [rw [he_mk]; simp]
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ (⟨i.1, j⟩ : ι))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
        (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
        (fun p hp ↦ by
          obtain ⟨hps, hpe⟩ := Finset.mem_filter.mp hp
          rcases p with ⟨m, j⟩; dsimp only at hpe; subst hpe
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hps⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    simpa [c, hi] using (Fintype.linearIndependent_iff.mp (b i.1.1).linearIndependent c hsum_c) i.2
  let _ : Algebra (MvPolynomial (Fin d) k) A := (MvPolynomial.aeval f).toRingHom.toAlgebra
  let Ψ : (ι →₀ MvPolynomial (Fin d) k) →ₗ[MvPolynomial (Fin d) k] A :=
    Finsupp.linearCombination (MvPolynomial (Fin d) k) e
  have hΨ_surj : Function.Surjective Ψ :=
    graded_nakayama_surjective 𝒜 hf (fun i ↦ i.1.1) e he_mem hspan
  let eΨ : (ι →₀ MvPolynomial (Fin d) k) ≃ₗ[MvPolynomial (Fin d) k] A :=
    LinearEquiv.ofBijective Ψ ⟨graded_regular_psi_injective d hreg e hlind, hΨ_surj⟩
  let ek : ULift.{v} k ≃+* k := ULift.ringEquiv
  let eA : ULift.{u} A ≃+* A := ULift.ringEquiv
  let eP : MvPolynomial (Fin d) (ULift.{v} k) ≃+* MvPolynomial (Fin d) k :=
    MvPolynomial.mapEquiv (Fin d) ek
  let _ : Algebra (MvPolynomial (Fin d) (ULift.{v} k)) (ULift.{u} A) :=
    (eA.symm.toRingHom.comp ((algebraMap (MvPolynomial (Fin d) k) A).comp eP.toRingHom)).toAlgebra
  have heP_def : algebraMap (MvPolynomial (Fin d) (ULift.{v} k)) (ULift.{u} A) =
      eA.symm.toRingHom.comp ((algebraMap (MvPolynomial (Fin d) k) A).comp eP.toRingHom) := rfl
  have _ : RingHomInvPair (eP.symm : MvPolynomial (Fin d) k →+* MvPolynomial (Fin d) (ULift.{v} k))
      (eP : MvPolynomial (Fin d) (ULift.{v} k) →+* MvPolynomial (Fin d) k) :=
    RingHomInvPair.of_ringEquiv_symm eP
  have _ : RingHomInvPair (eP : MvPolynomial (Fin d) (ULift.{v} k) →+* MvPolynomial (Fin d) k)
      (eP.symm : MvPolynomial (Fin d) k →+* MvPolynomial (Fin d) (ULift.{v} k)) :=
    RingHomInvPair.of_ringEquiv eP
  let eA_lin : A ≃ₛₗ[(eP.symm : MvPolynomial (Fin d) k →+* MvPolynomial (Fin d) (ULift.{v} k))]
      ULift.{u} A :=
    { toFun := eA.symm, invFun := eA, left_inv := eA.apply_symm_apply,
      right_inv := eA.symm_apply_apply, map_add' := map_add eA.symm,
      map_smul' := fun p a ↦ by
        simp only [Algebra.smul_def, heP_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.apply_symm_apply, map_mul, RingEquiv.coe_toRingHom] }
  have : Module.Free (MvPolynomial (Fin d) k) A :=
    Module.Free.of_equiv' (Module.Free.of_basis Finsupp.basisSingleOne) eΨ
  have : Module.Finite (MvPolynomial (Fin d) k) A :=
    have : Module.Finite (MvPolynomial (Fin d) k) (ι →₀ MvPolynomial (Fin d) k) :=
      Module.Finite.of_basis Finsupp.basisSingleOne
    Module.Finite.of_surjective Ψ hΨ_surj
  have : Module.Free (MvPolynomial (Fin d) (ULift.{v} k)) (ULift.{u} A) :=
    Module.Free.of_equiv eA_lin
  have : Module.Finite (MvPolynomial (Fin d) (ULift.{v} k)) (ULift.{u} A) :=
    Module.Finite.of_surjective eA_lin.toLinearMap eA_lin.surjective
  have : IsNoetherianRing (ULift.{u} A) := isNoetherianRing_of_ringEquiv A eA.symm
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin d) (ULift.{v} k)) :=
    mvPolynomial_isCohenMacaulay d
  have : Module.Flat (MvPolynomial (Fin d) (ULift.{v} k)) (ULift.{u} A) := Module.Flat.of_free
  have : TauCeti.Ring.IsCohenMacaulay (ULift.{u} A) := by
    refine TauCeti.Ring.IsCohenMacaulay.of_flat (R := MvPolynomial (Fin d) (ULift.{v} k))
      (S := ULift.{u} A) fun p hp ↦ ?_
    have hfin_fib : Module.Finite p.ResidueField (p.Fiber (ULift.{u} A)) := inferInstance
    have : Ring.KrullDimLE 0 (p.Fiber (ULift.{u} A)) :=
      (Module.finite_iff_krullDimLE_zero (R := p.ResidueField) (A := p.Fiber (ULift.{u} A))).mp
        hfin_fib
    have : IsNoetherianRing (p.Fiber (ULift.{u} A)) :=
      IsNoetherianRing.of_finite p.ResidueField (p.Fiber (ULift.{u} A))
    exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  exact eA.isCohenMacaulay

/-- **Graded Cohen–Macaulay criterion via Artinian linear regular quotients**: if a Noetherian
`ℕ`-graded `k`-algebra `A` admits a weakly regular sequence `f : Fin d → A` of degree-`1` elements
whose quotient `A ⧸ Ideal.ofList (List.ofFn f)` is finite-dimensional over `k`, then `A` is
Cohen–Macaulay (`TauCeti.Ring.IsCohenMacaulay A`). -/
theorem isCohenMacaulay_of_linear_regular_artinian
    {k : Type*} {A : Type*} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] [IsNoetherianRing A]
    {d : ℕ} {f : Fin d → A} (hf : ∀ i, f i ∈ 𝒜 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hfinQ : Module.Finite k (A ⧸ Ideal.ofList (List.ofFn f))) :
    TauCeti.Ring.IsCohenMacaulay A := by
  classical
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let 𝒬 := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  have hI_hom : I.IsHomogeneous 𝒜 := isHomogeneous_ideal_ofList 𝒜 hf
  have hQ_indep : iSupIndep 𝒬 := TauCeti.GradedAlgebra.iSupIndep_quotientPiece 𝒜 I hI_hom
  have hfin_piece : ∀ n, Module.Finite k (𝒬 n) := fun n ↦ inferInstance
  let D : ℕ := Module.finrank k (A ⧸ I)
  have hvan : ∃ N : ℕ, ∀ n > N, 𝒬 n = ⊥ := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ m : ℕ, ∃ f : Fin m → ℕ, StrictMono f ∧ ∀ i, 𝒬 (f i) ≠ ⊥ := by
      intro m
      induction m with
      | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      | succ m ih =>
        obtain ⟨g, hg_mono, hg_ne⟩ := ih
        obtain ⟨n, hn_gt, hn_ne⟩ := hnot (Finset.univ.sup g)
        have hlt : ∀ i : Fin m, g i < n := fun i ↦
          lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hn_gt
        refine ⟨Fin.snoc g n, fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · cases i using Fin.lastCases with
          | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
          | cast i' => cases j using Fin.lastCases with
            | last => simpa [Fin.snoc_castSucc, Fin.snoc_last] using hlt i'
            | cast j' =>
              simpa [Fin.snoc_castSucc] using hg_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
        · cases i using Fin.lastCases with
          | last => simpa [Fin.snoc_last] using hn_ne
          | cast i' => simpa [Fin.snoc_castSucc] using hg_ne i'
    obtain ⟨g, hg_mono, hg_ne⟩ := hex (D + 1)
    let φ : (Π i : Fin (D + 1), 𝒬 (g i)) →ₗ[k] (A ⧸ I) :=
      { toFun := fun v ↦ ∑ i : Fin (D + 1), (v i : A ⧸ I),
        map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib],
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      change ∑ i : Fin (D + 1), (v i : A ⧸ I) = 0 at hv
      let df : Π₀ i : Fin (D + 1), 𝒬 (g i) :=
        ∑ i : Fin (D + 1), DFinsupp.single (β := fun j : Fin (D + 1) ↦ 𝒬 (g j)) i (v i)
      have hdf0 : df = 0 := (hQ_indep.comp hg_mono.injective).dfinsupp_lsum_injective <| by
        simpa [df, map_sum, DFinsupp.lsum_single, Submodule.coe_subtype, map_zero] using hv
      ext i
      simpa [df, DFinsupp.sum_apply, Finset.sum_apply] using
        congr_arg (fun t : Π₀ j : Fin (D + 1), 𝒬 (g j) ↦ t i) hdf0
    have hrank_le : Module.finrank k (Π i : Fin (D + 1), 𝒬 (g i)) ≤ D :=
      LinearMap.finrank_le_finrank_of_injective hφ_inj
    have hpos : ∀ i : Fin (D + 1), 1 ≤ Module.finrank k (𝒬 (g i)) := fun i ↦
      have : Nontrivial (𝒬 (g i)) := Submodule.nontrivial_iff_ne_bot.mpr (hg_ne i)
      Module.finrank_pos
    have hsum_ge : D + 1 ≤ Module.finrank k (Π i : Fin (D + 1), 𝒬 (g i)) := by
      rw [Module.finrank_pi_fintype]
      calc D + 1 = ∑ _i : Fin (D + 1), 1 := by simp
        _ ≤ ∑ i : Fin (D + 1), Module.finrank k (𝒬 (g i)) := Finset.sum_le_sum fun i _ ↦ hpos i
    omega
  obtain ⟨N, hN⟩ := hvan
  exact isCohenMacaulay_of_linear_regular_of_eventually_bot 𝒜 hf hreg hfin_piece hN

end GradedCohenMacaulayCriterion

/-! ### 2. Covering Regular Sequences of Edges and Cohen–Macaulay Edge Rings -/

section CoveringRegularEdges

private lemma edgeRingVar_mem_grading_one {V R : Type*} [CommRing R] (G : LoopGraph V) (v : V) :
    G.edgeRingVar R v ∈ G.edgeRingGrading R 1 := by
  rw [LoopGraph.edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
  refine ⟨X v, ?_, ?_⟩
  · rw [MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_X R v
  · rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]

private lemma contractEdges_loops_eq_univ_of_covering {V : Type*} [DecidableEq V]
    {G : LoopGraph V} {es : List (V × V)} (hes : G.IsDisjointEdgeList es)
    (hcov : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (a : {v : V // v ∉ LoopGraph.removedVerts es}) :
    a ∈ (G.contractEdges es).loops := by
  obtain ⟨e, he, hve | hve⟩ := hcov a.1
  · rw [LoopGraph.mem_contractEdges_loops_iff]
    refine ⟨e.1, e.2, (G.isDisjointEdgeList_iff es).mp hes |>.1 e he, ?_, ?_⟩
    · rw [← hve, LoopGraph.collapseMap_eq_self_of_notMem_removedVerts a.2]
    · rw [hes.collapseMap_snd he, ← hve]
  · exfalso
    exact a.2 ((LoopGraph.mem_removedVerts_iff es a.1).mpr ⟨e, he, hve⟩)

private lemma contractEdges_edgeRing_finite_of_covering {V : Type*} (k : Type*) [Finite V]
    [DecidableEq V] [Field k] {G : LoopGraph V} {es : List (V × V)}
    (hes : G.IsDisjointEdgeList es) (hcov : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2) :
    Module.Finite k ((G.contractEdges es).EdgeRing k) := by
  classical
  let W := {v : V // v ∉ LoopGraph.removedVerts es}
  let G' := G.contractEdges es
  let _ : Fintype W := Fintype.ofFinite W
  have hloops : ∀ a : W, a ∈ G'.loops := contractEdges_loops_eq_univ_of_covering hes hcov
  let s : Finset (W →₀ ℕ) := (Finset.univ : Finset (W → Fin 2)).image
    fun f : W → Fin 2 ↦ Finsupp.equivFunOnFinite.symm (fun a ↦ (f a : ℕ))
  let spanSet : Finset (G'.EdgeRing k) := s.image fun α ↦ G'.edgeRingMk k (monomial α 1)
  refine Module.Finite.of_fg_top ⟨spanSet, le_antisymm le_top fun x _ ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← LoopGraph.edgeRingMk_def, p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  have hmon : monomial α (p.coeff α) = p.coeff α • monomial α (1 : k) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hle : ∀ a : W, α a ≤ 1
  · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ?_))
    exact ⟨α, Finset.mem_image.mpr ⟨fun a ↦ ⟨α a, by have := hle a; omega⟩,
      Finset.mem_univ _, Finsupp.ext fun _ ↦ rfl⟩, rfl⟩
  · push Not at hle
    obtain ⟨a, ha⟩ := hle
    have h0 : G'.edgeRingMk k (monomial α (1 : k)) = 0 := by
      rw [LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        G'.monomial_one_mem_edgeIdeal_iff k]
      exact Or.inr ⟨a, hloops a, ha⟩
    rw [h0]
    exact Submodule.zero_mem _

/-- If `es` is a disjoint list of edges covering every vertex of `G : LoopGraph V` whose edge sums
form a weakly regular sequence on `G.EdgeRing k`, then `G.EdgeRing k` is Cohen–Macaulay. -/
theorem LoopGraph.isCohenMacaulay_of_covering_isWeaklyRegular {V : Type*} (k : Type*)
    [Finite V] [Field k] (G : LoopGraph V) (es : List (V × V))
    (hes : G.IsDisjointEdgeList es)
    (hcov : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k)
      (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2)) :
    TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ : GradedAlgebra (G.edgeRingGrading k) := G.instGradedAlgebraEdgeRing k
  have : IsNoetherianRing (MvPolynomial V k) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  let f : Fin es.length → G.EdgeRing k := fun i ↦ G.edgeRingVar k es[i].1 + G.edgeRingVar k es[i].2
  have hf_deg : ∀ i : Fin es.length, f i ∈ G.edgeRingGrading k 1 := fun i ↦
    Submodule.add_mem _ (edgeRingVar_mem_grading_one G _) (edgeRingVar_mem_grading_one G _)
  have hofFn : List.ofFn f = es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2 := by
    apply List.ext_getElem <;> simp [f]
  have hreg_f : RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k) (List.ofFn f) := hofFn ▸ hreg
  have : Module.Finite k ((G.contractEdges es).EdgeRing k) :=
    contractEdges_edgeRing_finite_of_covering k hes hcov
  let eQuot : (G.EdgeRing k ⧸ Ideal.ofList (List.ofFn f)) ≃ₐ[k] (G.contractEdges es).EdgeRing k :=
    (Ideal.quotientEquivAlgOfEq k (congrArg Ideal.ofList hofFn)).trans
      (G.quotientContractEdgesEquiv k hes)
  have hfinQ : Module.Finite k (G.EdgeRing k ⧸ Ideal.ofList (List.ofFn f)) :=
    Module.Finite.equiv eQuot.symm.toLinearEquiv
  exact isCohenMacaulay_of_linear_regular_artinian (G.edgeRingGrading k) hf_deg hreg_f hfinQ

private lemma quotientEquivAlgOfEq_ofSimpleGraph_var {V R : Type*} [CommRing R]
    (G : _root_.SimpleGraph V) (v : V) :
    Ideal.quotientEquivAlgOfEq R (LoopGraph.edgeIdeal_ofSimpleGraph R G)
        ((LoopGraph.ofSimpleGraph G).edgeRingVar R v) =
      G.edgeRingVar R v := by
  rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def, _root_.SimpleGraph.edgeRingVar_def,
    _root_.SimpleGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.quotientEquivAlgOfEq_mk R (LoopGraph.edgeIdeal_ofSimpleGraph R G) (X v)

/-- If `es` is a disjoint list of edges covering every vertex of a finite simple graph `G` whose
edge sums form a weakly regular sequence on `G.EdgeRing k`, then `G.EdgeRing k` is Cohen–Macaulay.
-/
theorem isCohenMacaulay_of_perfectMatching_separable {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : _root_.SimpleGraph V) (es : List (V × V))
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hcov : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k)
      (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2)) :
    TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) := by
  let e : (LoopGraph.ofSimpleGraph G).EdgeRing k ≃ₐ[k] G.EdgeRing k :=
    Ideal.quotientEquivAlgOfEq k (LoopGraph.edgeIdeal_ofSimpleGraph k G)
  have hreg' : RingTheory.Sequence.IsWeaklyRegular ((LoopGraph.ofSimpleGraph G).EdgeRing k)
      (es.map fun p ↦
        (LoopGraph.ofSimpleGraph G).edgeRingVar k p.1 +
          (LoopGraph.ofSimpleGraph G).edgeRingVar k p.2) := by
    refine (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv) ?_).mpr hreg
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p _ x
    change e (((LoopGraph.ofSimpleGraph G).edgeRingVar k p.1 +
        (LoopGraph.ofSimpleGraph G).edgeRingVar k p.2) * x) =
      (G.edgeRingVar k p.1 + G.edgeRingVar k p.2) * e x
    rw [map_mul, map_add, quotientEquivAlgOfEq_ofSimpleGraph_var,
      quotientEquivAlgOfEq_ofSimpleGraph_var]
  have : TauCeti.Ring.IsCohenMacaulay ((LoopGraph.ofSimpleGraph G).EdgeRing k) :=
    (LoopGraph.ofSimpleGraph G).isCohenMacaulay_of_covering_isWeaklyRegular k es hes hcov hreg'
  exact e.toRingEquiv.isCohenMacaulay

end CoveringRegularEdges

/-! ### 3. The Herzog–Hibi Theorem (Theorem `\label{bipartite}`) -/

section HerzogHibiTheorem

/-- The Herzog–Hibi transitivity condition on a bipartite graph on `Fin n ⊕ Fin n`: whenever
`i < j < k` with `{x_i, y_j}` and `{x_j, y_k}` in `E(G)`, `{x_i, y_k}` is also in `E(G)`. -/
def IsHerzogHibiTransitive {n : ℕ} (G : _root_.SimpleGraph (Fin n ⊕ Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k →
    G.Adj (Sum.inl i) (Sum.inr j) → G.Adj (Sum.inl j) (Sum.inr k) →
      G.Adj (Sum.inl i) (Sum.inr k)

/-- Definitional unfolding of `IsHerzogHibiTransitive`. -/
theorem isHerzogHibiTransitive_def {n : ℕ} (G : _root_.SimpleGraph (Fin n ⊕ Fin n)) :
    IsHerzogHibiTransitive G =
      (∀ i j k : Fin n, i < j → j < k →
        G.Adj (Sum.inl i) (Sum.inr j) → G.Adj (Sum.inl j) (Sum.inr k) →
          G.Adj (Sum.inl i) (Sum.inr k)) := by
  rfl

/-- Characterization of `IsHerzogHibiTransitive`. -/
theorem isHerzogHibiTransitive_iff {n : ℕ} (G : _root_.SimpleGraph (Fin n ⊕ Fin n)) :
    IsHerzogHibiTransitive G ↔
      ∀ i j k : Fin n, i < j → j < k →
        G.Adj (Sum.inl i) (Sum.inr j) → G.Adj (Sum.inl j) (Sum.inr k) →
          G.Adj (Sum.inl i) (Sum.inr k) := by
  rfl

/-- Remark following Theorem `\label{bipartite}` (Section 2): for a Herzog–Hibi ordered bipartite
graph `G`, the transitivity condition is equivalent to every diagonal matching edge `{x_i, y_i}`
having Property `P`. -/
theorem isHerzogHibiTransitive_iff_forall_hasPropertyP {n : ℕ}
    (G : _root_.SimpleGraph (Fin n ⊕ Fin n))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hmatch : ∀ i : Fin n, G.Adj (Sum.inl i) (Sum.inr i))
    (horder : ∀ i j : Fin n, G.Adj (Sum.inl i) (Sum.inr j) → i ≤ j) :
    IsHerzogHibiTransitive G ↔ ∀ j : Fin n, HasPropertyP G (Sum.inl j) (Sum.inr j) := by
  constructor
  · intro htrans j
    rw [hasPropertyP_iff]
    refine ⟨hmatch j, fun a b haj hjb ↦ ?_⟩
    rcases a with i | k
    · exfalso
      rcases hbip (Sum.inl i) (Sum.inl j) haj with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
    · rcases b with i | k'
      · have hij : i ≤ j := horder i j hjb.symm
        have hjk : j ≤ k := horder j k haj.symm
        rcases eq_or_lt_of_le hij with rfl | hij_lt
        · exact ⟨Sum.inr_ne_inl, haj⟩
        · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
          · exact ⟨Sum.inr_ne_inl, hjb⟩
          · exact ⟨Sum.inr_ne_inl, (htrans i j k hij_lt hjk_lt hjb.symm haj.symm).symm⟩
      · exfalso
        rcases hbip (Sum.inr j) (Sum.inr k') hjb with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
  · intro hP i j k _ _ hij_adj hjk_adj
    have hPj := (hasPropertyP_iff G (Sum.inl j) (Sum.inr j)).mp (hP j)
    exact (hPj.2 hjk_adj.symm hij_adj.symm).2.symm

private lemma loopGraph_isRegularEdge_of_hasPropertyP {V : Type*} (k : Type*) [Finite V] [Field k]
    {G : LoopGraph V} {x y : V} (hP : G.HasPropertyP x y) :
    G.IsRegularEdge k x y := by
  rw [G.isRegularEdge_iff_forall_coordVarIdeal k]
  obtain ⟨hxy, hx_nl, hy_nl, hP'⟩ := (G.hasPropertyP_iff x y).mp hP
  refine ⟨hxy, fun Q hQ ⟨hxQ, hyQ⟩ ↦ ?_⟩
  obtain ⟨Q', hQeq, S, hSind, hQ', _⟩ := (G.mem_associatedPrimes_edgeRing_iff _).mp hQ
  have hQQ' : Q = Q' := by
    ext v
    rw [← X_mem_coordVarIdeal_iff (R := k), hQeq, X_mem_coordVarIdeal_iff (R := k)]
  subst hQQ'
  rw [hQ'] at hxQ hyQ
  obtain ⟨a, haS, hxa⟩ : ∃ a ∈ S, G.base.Adj x a := hxQ.resolve_left (fun h ↦ hx_nl h.2)
  obtain ⟨b, hbS, hyb⟩ : ∃ b ∈ S, G.base.Adj y b := hyQ.resolve_left (fun h ↦ hy_nl h.2)
  obtain ⟨hne, hab⟩ := hP' ((G.adj_iff a x).mpr (Or.inl hxa.symm))
    ((G.adj_iff y b).mpr (Or.inl hyb))
  exact hSind haS hbS hne ((G.adj_iff_base_adj_of_ne hne).mp hab)

private lemma isWeaklyRegular_cons_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    {a : A} (e : (A ⧸ Ideal.span {a}) ≃+* B) (rs : List A) :
    RingTheory.Sequence.IsWeaklyRegular A (a :: rs) ↔
      IsSMulRegular A a ∧
        RingTheory.Sequence.IsWeaklyRegular B
          (rs.map fun r ↦ e (Ideal.Quotient.mk (Ideal.span {a}) r)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine and_congr_right fun _ ↦ ?_
  have ha_eq : (a • (⊤ : Submodule A A)) = Ideal.span {a} := by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton, smul_eq_mul, dvd_iff_exists_eq_mul_right, eq_comm]
  let φ : QuotSMulTop a A ≃+ B :=
    (Submodule.quotEquivOfEq _ _ ha_eq).toAddEquiv.trans e.toAddEquiv
  refine AddEquiv.isWeaklyRegular_congr (e := φ) ?_
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro r _ x
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    change e (Ideal.Quotient.mk (Ideal.span {a}) (r * y)) =
      e (Ideal.Quotient.mk (Ideal.span {a}) r) * e (Ideal.Quotient.mk (Ideal.span {a}) y)
    rw [map_mul, map_mul]

private lemma isWeaklyRegular_edgeSums_of_leftDisjoint_hasPropertyP :
    ∀ (m : ℕ) {k V : Type*} [Finite V] [Field k] (G : LoopGraph V) (es : List (V × V)),
      es.length = m → G.IsDisjointEdgeList es →
      (∀ e ∈ es, G.HasPropertyP e.1 e.2) →
      (∀ (i j : Fin es.length), i.1 < j.1 →
        ¬ G.Adj es[j].1 es[i].1 ∧ ¬ G.Adj es[j].1 es[i].2) →
      RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k)
        (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2) := by
  intro m
  induction m with
  | zero =>
    intro k V _ _ G es hlen _ _ _
    cases es with
    | nil => exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro k V _ _ G es hlen hes hP hdisj_adj
    cases es with
    | nil => simp at hlen
    | cons p rest =>
      rcases p with ⟨x, y⟩
      obtain ⟨hadj, hxy, hx_rest, hy_rest, hrest_disj⟩ :=
        (G.isDisjointEdgeList_cons_iff x y rest).mp hes
      let G' := G.contractEdge x y
      let e := (G.quotientContractEdgeEquiv k hxy hadj).toRingEquiv
      rw [List.map_cons, isWeaklyRegular_cons_iff_of_ringEquiv e]
      have hxP : G.HasPropertyP x y := hP (x, y) List.mem_cons_self
      have hxReg : IsSMulRegular (G.EdgeRing k) (G.edgeRingVar k x + G.edgeRingVar k y) :=
        (G.isRegularEdge_iff_isSMulRegular_add k hadj).mp
          (loopGraph_isRegularEdge_of_hasPropertyP k hxP)
      refine ⟨hxReg, ?_⟩
      let liftTail : {e' : V × V // e' ∈ rest} →
          ({v : V // v ≠ y} × {v : V // v ≠ y}) := fun q ↦
        (⟨q.1.1, (hy_rest q.1 q.2).1.symm⟩, ⟨q.1.2, (hy_rest q.1 q.2).2.symm⟩)
      let rest' : List ({v : V // v ≠ y} × {v : V // v ≠ y}) := rest.attach.map liftTail
      have hmap_eq :
          (rest.map fun q ↦ G.edgeRingVar k q.1 + G.edgeRingVar k q.2).map
              (fun r ↦ e (Ideal.Quotient.mk
                (Ideal.span {G.edgeRingVar k x + G.edgeRingVar k y}) r)) =
            rest'.map fun q ↦ G'.edgeRingVar k q.1 + G'.edgeRingVar k q.2 := by
        apply List.ext_getElem
        · simp [rest']
        · intro i h1 _
          have hi : i < rest.length := by simpa using h1
          simp only [List.getElem_map, map_add, e, AlgEquiv.coe_toRingEquiv]
          rw [G.quotientContractEdgeEquiv_mk_var_of_ne k hxy hadj
              (hy_rest _ (List.getElem_mem hi)).1.symm,
            G.quotientContractEdgeEquiv_mk_var_of_ne k hxy hadj
              (hy_rest _ (List.getElem_mem hi)).2.symm]
          simp [G', rest', liftTail]
      rw [hmap_eq]
      have hno_cross : ∀ (j : Fin rest.length),
          ¬ G.Adj rest[j].1 x ∧ ¬ G.Adj rest[j].1 y := fun j ↦
        hdisj_adj ⟨0, by simp⟩ ⟨j.1 + 1, by simp⟩ (Nat.zero_lt_succ j.1)
      have hno4 : ∀ (q : V × V) (hq : q ∈ rest),
          ¬ IsInducedFourCycleSet G.base ({q.1, q.2, x, y} : Set V) := by
        intro q hq hcyc
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        have hPq := hP _ (List.mem_cons_of_mem _ (List.getElem_mem hj))
        have hPq_base := ((G.hasPropertyP_iff_base rest[j].1 rest[j].2).mp hPq).2.2
        have hcross := (isInducedFourCycleSet_iff_cross_adj_of_hasPropertyP hPq_base hxP.base_adj
          (hx_rest _ (List.getElem_mem hj)).1.symm (hy_rest _ (List.getElem_mem hj)).1.symm
          (hx_rest _ (List.getElem_mem hj)).2.symm (hy_rest _ (List.getElem_mem hj)).2.symm).mp
          hcyc
        rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hno_cross ⟨j, hj⟩).1 ((G.adj_iff _ _).mpr (Or.inl h1))
        · exact (hno_cross ⟨j, hj⟩).2 ((G.adj_iff _ _).mpr (Or.inl h1))
      have hrest'_disj : G'.IsDisjointEdgeList rest' := by
        rw [LoopGraph.isDisjointEdgeList_iff]
        refine ⟨?_, ?_⟩
        · intro e' he'
          obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp he'
          exact (G.contractEdge_adj_iff x y _ _).mpr
            (Or.inl (((G.isDisjointEdgeList_iff _).mp hrest_disj).1 q hq))
        · have hflat : (rest'.flatMap fun q ↦ [q.1, q.2]).map Subtype.val =
              rest.flatMap fun q ↦ [q.1, q.2] := by
            rw [List.map_flatMap, List.flatMap_map]
            change (rest.attach.map (fun q ↦ [q.1.1, q.1.2])).flatten =
              (rest.map fun q ↦ [q.1, q.2]).flatten
            congr 1
            apply List.ext_getElem
            · simp
            · intro i _ _
              simp
          exact List.Nodup.of_map Subtype.val
            (hflat ▸ ((G.isDisjointEdgeList_iff _).mp hrest_disj).2)
      refine ih G' rest' (by simp [rest', Nat.succ.inj hlen]) hrest'_disj ?_ ?_
      · intro e' he'
        obtain ⟨⟨q, hq⟩, _, rfl⟩ := List.mem_map.mp he'
        exact (hP q (List.mem_cons_of_mem _ hq)).contractEdge
          (hx_rest q hq).1.symm (hy_rest q hq).1.symm
          (hx_rest q hq).2.symm (hy_rest q hq).2.symm (hno4 q hq)
      · intro i j hij
        have hi' : i.1 < rest.length := by simpa [rest'] using i.2
        have hj' : j.1 < rest.length := by simpa [rest'] using j.2
        have hget : ∀ (a : ℕ) (ha : a < rest'.length) (ha' : a < rest.length),
            rest'[a] = liftTail ⟨rest[a], List.getElem_mem ha'⟩ := fun a _ _ ↦ by simp [rest']
        change ¬ G'.Adj rest'[j.1].1 rest'[i.1].1 ∧ ¬ G'.Adj rest'[j.1].1 rest'[i.1].2
        rw [hget i.1 i.2 hi', hget j.1 j.2 hj']
        dsimp only [liftTail]
        have hno_ij := hdisj_adj ⟨i.1 + 1, by rw [List.length_cons]; exact Nat.succ_lt_succ hi'⟩
          ⟨j.1 + 1, by rw [List.length_cons]; exact Nat.succ_lt_succ hj'⟩
          (Nat.succ_lt_succ hij)
        have hno_j0 := hno_cross ⟨j.1, hj'⟩
        have hnot_adj_c : ∀ {u v : {w : V // w ≠ y}},
            u.1 ≠ x → ¬ G.Adj u.1 v.1 → ¬ G.Adj u.1 x → ¬ G.Adj u.1 y → ¬ G'.Adj u v :=
          fun {u v} hux huv hux_a huy_a hc ↦ by
            rcases (G.contractEdge_adj_iff x y u v).mp hc with
              h1 | ⟨_, h2⟩ | ⟨hux', _⟩ | ⟨hux', _, _⟩
            · exact huv h1
            · exact huy_a h2
            · exact hux hux'
            · exact hux hux'
        exact ⟨hnot_adj_c (hx_rest _ (List.getElem_mem hj')).1.symm hno_ij.1 hno_j0.1 hno_j0.2,
          hnot_adj_c (hx_rest _ (List.getElem_mem hj')).1.symm hno_ij.2 hno_j0.1 hno_j0.2⟩

private lemma isDisjointEdgeList_diagonal {n : ℕ} (G : _root_.SimpleGraph (Fin n ⊕ Fin n))
    (hmatch : ∀ i : Fin n, G.Adj (Sum.inl i) (Sum.inr i)) :
    (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList
      ((List.finRange n).map fun i ↦ (Sum.inl i, Sum.inr i)) := by
  rw [LoopGraph.isDisjointEdgeList_iff]
  refine ⟨fun e he ↦ ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact (LoopGraph.adj_ofSimpleGraph_iff G _ _).mpr (hmatch i)
  · rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun i _ ↦ by simp, (List.nodup_finRange n).imp fun {a b} hab ↦ ?_⟩
    simp [Function.onFun, hab.symm]

/-- In a Herzog–Hibi transitive ordered bipartite graph `G`, the edge sums
`X (inl i) + X (inr i)` in order `i = 0, ..., n - 1` form a weakly regular sequence on
`G.EdgeRing k`. -/
theorem herzog_hibi_isWeaklyRegular_of_transitive {n : ℕ} (k : Type*) [Field k]
    (G : _root_.SimpleGraph (Fin n ⊕ Fin n))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hmatch : ∀ i : Fin n, G.Adj (Sum.inl i) (Sum.inr i))
    (horder : ∀ i j : Fin n, G.Adj (Sum.inl i) (Sum.inr j) → i ≤ j)
    (htrans : IsHerzogHibiTransitive G) :
    RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k)
      ((List.finRange n).map fun i ↦
        G.edgeRingVar k (Sum.inl i) + G.edgeRingVar k (Sum.inr i)) := by
  let es : List ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
    (List.finRange n).map fun i ↦ (Sum.inl i, Sum.inr i)
  have hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es :=
    isDisjointEdgeList_diagonal G hmatch
  have hP_all : ∀ e ∈ es, (LoopGraph.ofSimpleGraph G).HasPropertyP e.1 e.2 := by
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    rw [loopGraph_hasPropertyP_ofSimpleGraph_iff]
    exact (isHerzogHibiTransitive_iff_forall_hasPropertyP G hbip hmatch horder).mp htrans i
  have hdisj : ∀ (i j : Fin es.length), i.1 < j.1 →
      ¬ (LoopGraph.ofSimpleGraph G).Adj es[j].1 es[i].1 ∧
        ¬ (LoopGraph.ofSimpleGraph G).Adj es[j].1 es[i].2 := by
    intro i j hij
    have hi_n : i.1 < n := by simpa [es] using i.2
    have hj_n : j.1 < n := by simpa [es] using j.2
    have hi_eq : es[i.1] = (Sum.inl ⟨i.1, hi_n⟩, Sum.inr ⟨i.1, hi_n⟩) := by simp [es]
    have hj_eq : es[j.1] = (Sum.inl ⟨j.1, hj_n⟩, Sum.inr ⟨j.1, hj_n⟩) := by simp [es]
    change ¬ (LoopGraph.ofSimpleGraph G).Adj es[j.1].1 es[i.1].1 ∧
      ¬ (LoopGraph.ofSimpleGraph G).Adj es[j.1].1 es[i.1].2
    rw [hi_eq, hj_eq]
    simp only [LoopGraph.adj_ofSimpleGraph_iff]
    refine ⟨?_, ?_⟩
    · intro h1
      rcases hbip _ _ h1 with ⟨_, hR⟩ | ⟨hR, _⟩ <;> simp at hR
    · intro h2
      have hle := horder ⟨j.1, hj_n⟩ ⟨i.1, hi_n⟩ h2
      change j.1 ≤ i.1 at hle
      omega
  have hseq := isWeaklyRegular_edgeSums_of_leftDisjoint_hasPropertyP (k := k) es.length
    (LoopGraph.ofSimpleGraph G) es rfl hes hP_all hdisj
  let eq : (LoopGraph.ofSimpleGraph G).EdgeRing k ≃ₐ[k] G.EdgeRing k :=
    Ideal.quotientEquivAlgOfEq k (LoopGraph.edgeIdeal_ofSimpleGraph k G)
  have hseq' : RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k)
      (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2) := by
    refine (AddEquiv.isWeaklyRegular_congr (e := eq.toAddEquiv) ?_).mp hseq
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p _ x
    change eq (((LoopGraph.ofSimpleGraph G).edgeRingVar k p.1 +
        (LoopGraph.ofSimpleGraph G).edgeRingVar k p.2) * x) =
      (G.edgeRingVar k p.1 + G.edgeRingVar k p.2) * eq x
    rw [map_mul, map_add, quotientEquivAlgOfEq_ofSimpleGraph_var,
      quotientEquivAlgOfEq_ofSimpleGraph_var]
  simpa [es, List.map_map, Function.comp_def] using hseq'

private lemma isLocalization_quotient_localization_atPrime {R : Type*} [CommRing R]
    (p m : Ideal R) [m.IsPrime] (hpm : p ≤ m) :
    let Rₘ := Localization.AtPrime m
    let Q := p.map (algebraMap R Rₘ)
    let M := m.map (Ideal.Quotient.mk p)
    have : M.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpm
    let f : R ⧸ p →+* Rₘ ⧸ Q :=
      Ideal.quotientMap Q (algebraMap R Rₘ) Ideal.le_comap_map
    let _ : Algebra (R ⧸ p) (Rₘ ⧸ Q) := f.toAlgebra
    IsLocalization.AtPrime (Rₘ ⧸ Q) M := by
  intro Rₘ Q M hM f _
  have hcomapM : M.comap (Ideal.Quotient.mk p) = m := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hpm]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have ha : a ∈ m.primeCompl := fun ham ↦ hu (Ideal.mem_map_of_mem _ ham)
    have hunit : IsUnit (algebraMap R Rₘ a) := IsLocalization.map_units Rₘ ⟨a, ha⟩
    change IsUnit (Ideal.Quotient.mk Q (algebraMap R Rₘ a))
    exact hunit.map (Ideal.Quotient.mk Q)
  · intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hy⟩ := IsLocalization.surj m.primeCompl y
    have hsM : Ideal.Quotient.mk p s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
    refine ⟨⟨Ideal.Quotient.mk p a, ⟨Ideal.Quotient.mk p s, hsM⟩⟩, ?_⟩
    change Ideal.Quotient.mk Q y * Ideal.Quotient.mk Q (algebraMap R Rₘ s) =
      Ideal.Quotient.mk Q (algebraMap R Rₘ a)
    rw [← map_mul, hy]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk Q (algebraMap R Rₘ a) = Ideal.Quotient.mk Q (algebraMap R Rₘ b) at hxy
    rw [Ideal.Quotient.eq, ← map_sub,
      IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl Rₘ] at hxy
    obtain ⟨s, hs, hsa⟩ := hxy
    have hsM : Ideal.Quotient.mk p s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
    refine ⟨⟨Ideal.Quotient.mk p s, hsM⟩, ?_⟩
    change Ideal.Quotient.mk p s * Ideal.Quotient.mk p a =
      Ideal.Quotient.mk p s * Ideal.Quotient.mk p b
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
    exact hsa

private lemma ringKrullDim_quotient_eq_height_of_le_maximal (k R : Type*) [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (m : Ideal R) [m.IsMaximal] (hpm : p ≤ m) :
    ringKrullDim (R ⧸ p) = (m.height : WithBot ℕ∞) := by
  have : p.IsPrime := hp.1.1
  let Rₘ := Localization.AtPrime m
  let Q : Ideal Rₘ := p.map (algebraMap R Rₘ)
  have hdisj : Disjoint (m.primeCompl : Set R) p :=
    Set.disjoint_left.mpr fun _ hx hxp ↦ hx (hpm hxp)
  have hQprime : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Rₘ p inferInstance hdisj
  have hQmin : Q ∈ minimalPrimes Rₘ := by
    refine ⟨⟨hQprime, bot_le⟩, fun P ⟨hP, _⟩ hPQ ↦ ?_⟩
    let P₀ : Ideal R := P.comap (algebraMap R Rₘ)
    have hP₀ : P₀.IsPrime := hP.comap (algebraMap R Rₘ)
    have hP₀p : P₀ ≤ p := by
      calc P₀ ≤ Q.comap (algebraMap R Rₘ) := Ideal.comap_mono hPQ
        _ = p := by
          rw [← Ideal.under_def]
          exact IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Rₘ inferInstance hdisj
    have hpP₀ : p ≤ P₀ := hp.2 ⟨hP₀, bot_le⟩ hP₀p
    calc Q = p.map (algebraMap R Rₘ) := rfl
      _ ≤ P₀.map (algebraMap R Rₘ) := Ideal.map_mono hpP₀
      _ = P := IsLocalization.map_under m.primeCompl Rₘ P
  have hcmₘ : Module.IsCohenMacaulay Rₘ Rₘ :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization m
  have hdim_cm : ringKrullDim (Rₘ ⧸ Q) = (m.height : WithBot ℕ∞) := by
    have h := hcmₘ.height_add_ringKrullDim_quotient Q
    rw [Ideal.height_eq_zero_iff.2 hQmin, WithBot.coe_zero, zero_add,
      IsLocalization.AtPrime.ringKrullDim_eq_height m Rₘ] at h
    exact h
  let M : Ideal (R ⧸ p) := m.map (Ideal.Quotient.mk p)
  have hMmax : M.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have e := DoubleQuot.quotQuotEquivQuotOfLE hpm
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    exact e.toMulEquiv.isField (Field.toIsField (R ⧸ m))
  have hloc := isLocalization_quotient_localization_atPrime p m hpm
  let f : R ⧸ p →+* Rₘ ⧸ Q := Ideal.quotientMap Q (algebraMap R Rₘ) Ideal.le_comap_map
  let _ : Algebra (R ⧸ p) (Rₘ ⧸ Q) := f.toAlgebra
  have hdim_loc : ringKrullDim (Rₘ ⧸ Q) = (M.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height M (Rₘ ⧸ Q)
  have : IsDomain (R ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr inferInstance
  have : IrreducibleSpace (PrimeSpectrum (R ⧸ p)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
      (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot)
  have hdim_ft : (M.height : WithBot ℕ∞) = ringKrullDim (R ⧸ p) :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal k M
  rw [← hdim_ft, ← hdim_loc, hdim_cm]

private lemma equidimensional_of_isCohenMacaulay_of_connectedSpace (k R : Type*) [Field k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [TauCeti.Ring.IsCohenMacaulay R]
    [ConnectedSpace (PrimeSpectrum R)] :
    ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = ringKrullDim R := by
  have hnt : Nontrivial R := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exfalso
      exact P.isPrime.ne_top (Subsingleton.elim _ _)
    · exact hnt
  have hidemp : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 :=
    TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp inferInstance
  obtain ⟨m₀, _⟩ := Ideal.exists_maximal R
  obtain ⟨p₀, hp₀, _⟩ := Ideal.exists_minimalPrimes_le (J := m₀) bot_le
  have h_all_eq : ∀ q ∈ minimalPrimes R, ringKrullDim (R ⧸ q) = ringKrullDim (R ⧸ p₀) := by
    let A : Set (Ideal R) := { p ∈ minimalPrimes R | ringKrullDim (R ⧸ p) = ringKrullDim (R ⧸ p₀) }
    let B : Set (Ideal R) := { p ∈ minimalPrimes R | ringKrullDim (R ⧸ p) ≠ ringKrullDim (R ⧸ p₀) }
    let U : Set (PrimeSpectrum R) := ⋃ p ∈ A, PrimeSpectrum.zeroLocus (p : Set R)
    let V : Set (PrimeSpectrum R) := ⋃ p ∈ B, PrimeSpectrum.zeroLocus (p : Set R)
    have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hU_closed : IsClosed U :=
      (hfin.subset fun _ (h : _ ∈ A) ↦ h.1).isClosed_biUnion fun _ _ ↦
        PrimeSpectrum.isClosed_zeroLocus _
    have hV_closed : IsClosed V :=
      (hfin.subset fun _ (h : _ ∈ B) ↦ h.1).isClosed_biUnion fun _ _ ↦
        PrimeSpectrum.isClosed_zeroLocus _
    have hcov : U ∪ V = Set.univ := by
      ext P
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨p, hp_min, hpP⟩ := Ideal.exists_minimalPrimes_le (J := P.asIdeal) bot_le
      by_cases hdim : ringKrullDim (R ⧸ p) = ringKrullDim (R ⧸ p₀)
      · exact Or.inl (Set.mem_biUnion ⟨hp_min, hdim⟩ hpP)
      · exact Or.inr (Set.mem_biUnion ⟨hp_min, hdim⟩ hpP)
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro P hPU hPV
      obtain ⟨p, ⟨hp_min, hp_eq⟩, hpP⟩ := Set.mem_iUnion₂.mp hPU
      obtain ⟨q, ⟨hq_min, hq_ne⟩, hqP⟩ := Set.mem_iUnion₂.mp hPV
      obtain ⟨m, hm_max, hPm⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
      have hp_dim := ringKrullDim_quotient_eq_height_of_le_maximal k R p hp_min m (hpP.trans hPm)
      have hq_dim := ringKrullDim_quotient_eq_height_of_le_maximal k R q hq_min m (hqP.trans hPm)
      exact hq_ne (hq_dim.trans (hp_dim.symm.trans hp_eq))
    have hU_open : IsOpen U := by
      have hcompl : Uᶜ = V := by
        ext P
        constructor
        · intro hnotU
          exact (show P ∈ U ∪ V by rw [hcov]; trivial).resolve_left hnotU
        · intro hPV hPU
          exact Set.disjoint_left.mp hdisj hPU hPV
      rw [← isClosed_compl_iff, hcompl]
      exact hV_closed
    obtain ⟨e, he_idemp, he_eq⟩ := PrimeSpectrum.isClopen_iff.mp ⟨hU_closed, hU_open⟩
    have hp₀_mem : (⟨p₀, hp₀.1.1⟩ : PrimeSpectrum R) ∈ U :=
      Set.mem_biUnion ⟨hp₀, rfl⟩ (show (p₀ : Set R) ⊆ p₀ from subset_rfl)
    have he1 : e = 1 := by
      rcases hidemp e he_idemp with rfl | rfl
      · rw [he_eq, PrimeSpectrum.basicOpen_zero] at hp₀_mem
        exact (Set.notMem_empty _ hp₀_mem).elim
      · rfl
    rw [he1, PrimeSpectrum.basicOpen_one] at he_eq
    intro q hq
    by_contra hne
    have hqV : (⟨q, hq.1.1⟩ : PrimeSpectrum R) ∈ V :=
      Set.mem_biUnion ⟨hq, hne⟩ (show (q : Set R) ⊆ q from subset_rfl)
    have hqU : (⟨q, hq.1.1⟩ : PrimeSpectrum R) ∈ U := by rw [he_eq]; trivial
    exact Set.disjoint_left.mp hdisj hqU hqV
  have : p₀.IsPrime := hp₀.1.1
  have : IsDomain (R ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr inferInstance
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ p₀) = d :=
    ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg k (R ⧸ p₀)⟩
  have hmin : ∀ p ∈ minimalPrimes R, ringKrullDim (R ⧸ p) = d :=
    fun p hp ↦ (h_all_eq p hp).trans hd
  have hmax : ∀ (m : Ideal R) [m.IsMaximal], (m.height : WithBot ℕ∞) = d := by
    intro m _
    obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le (J := m) bot_le
    rw [← ringKrullDim_quotient_eq_height_of_le_maximal k R q hq m hqm, hmin q hq]
  have hdimR : ringKrullDim R = d := by
    refine le_antisymm ?_ ?_
    · rw [ringKrullDim_le_iff_isMaximal_height_le]
      intro m _
      exact (hmax m).le
    · rw [← hd]
      exact ringKrullDim_quotient_le p₀
  intro p hp
  rw [hmin p hp, hdimR]

private lemma connectedSpace_primeSpectrum_of_natGraded {k A : Type*} [Field k] [CommRing A]
    [Nontrivial A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (h0 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A)) :
    ConnectedSpace (PrimeSpectrum A) := by
  classical
  rw [TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one]
  intro e he
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (h0 _ (DirectSum.decompose 𝒜 e 0).2)
  have hmul : ∀ (f : A) (n : ℕ), (DirectSum.decompose 𝒜 (f * f) n : A) =
      ∑ ij ∈ Finset.antidiagonal n,
        (DirectSum.decompose 𝒜 f ij.1 : A) * (DirectSum.decompose 𝒜 f ij.2 : A) := fun f n ↦ by
    have h1 : DirectSum.decompose 𝒜 (f * f) n = DirectSum.decomposeRingEquiv 𝒜 (f * f) n := rfl
    rw [h1, map_mul]
    exact DirectSum.coe_mul_apply_eq_sum_antidiagonal 𝒜 (DirectSum.decompose 𝒜 f)
      (DirectSum.decompose 𝒜 f) n
  have hc_idem : c * c = c := by
    have hmul0 := hmul e 0
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, he.eq, ← hc, ← map_mul] at hmul0
    exact (algebraMap k A).injective hmul0.symm
  have hvan_pos : ∀ {f : A}, IsIdempotentElem f → (DirectSum.decompose 𝒜 f 0 : A) = 0 →
      ∀ n : ℕ, (DirectSum.decompose 𝒜 f n : A) = 0 := by
    intro f hf hf0 n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hf0
      · have hm := hmul f n
        rw [hf.eq] at hm
        rw [hm]
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        rcases eq_or_ne ij.1 0 with h1 | h1
        · rw [h1, hf0, zero_mul]
        · rw [ih ij.2 (by omega), mul_zero]
  have hzero_of_c0 : ∀ {f : A}, IsIdempotentElem f → (DirectSum.decompose 𝒜 f 0 : A) = 0 →
      f = 0 := fun {f} hf hf0 ↦ by
    rw [← DirectSum.sum_support_decompose 𝒜 f]
    exact Finset.sum_eq_zero fun n _ ↦ hvan_pos hf hf0 n
  have hc_cases : c = 0 ∨ c = 1 := by
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · exact Or.inr (mul_left_cancel₀ hc0 (hc_idem.trans (mul_one c).symm))
  rcases hc_cases with rfl | rfl
  · exact Or.inl (hzero_of_c0 he (hc.symm.trans (map_zero _)))
  · refine Or.inr (sub_eq_zero.mp (hzero_of_c0 he.one_sub ?_)).symm
    have hdec1 : (DirectSum.decompose 𝒜 (1 : A) 0 : A) = 1 := by
      rw [DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem]
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, hdec1, ← hc,
      map_one, sub_self]

/-- If the edge ring `G.EdgeRing k` of a finite simple graph `G` over a field `k` is
Cohen–Macaulay, then `G` is well-covered. -/
theorem isWellCovered_of_isCohenMacaulay_edgeRing {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : _root_.SimpleGraph V) [hCM : TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k)] :
    IsWellCovered G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G' := LoopGraph.ofSimpleGraph G
  let eqS := LoopGraph.edgeRingEquivSimple k G
  have : TauCeti.Ring.IsCohenMacaulay (G'.EdgeRing k) := eqS.symm.toRingEquiv.isCohenMacaulay
  let _ : GradedAlgebra (G'.edgeRingGrading k) := G'.instGradedAlgebraEdgeRing k
  have h0 : ∀ x ∈ G'.edgeRingGrading k 0, x ∈ (⊥ : Subalgebra k (G'.EdgeRing k)) := by
    intro x hx
    rw [LoopGraph.edgeRingGrading_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp]
    refine Algebra.mem_bot.mpr ⟨p.coeff 0, ?_⟩
    rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk k, AlgHom.commutes]
  have hconn : ConnectedSpace (PrimeSpectrum (G'.EdgeRing k)) :=
    connectedSpace_primeSpectrum_of_natGraded (G'.edgeRingGrading k) h0
  have : ConnectedSpace (PrimeSpectrum (G.EdgeRing k)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv eqS.toRingEquiv).connectedSpace_iff.mp hconn
  have : IsNoetherianRing (MvPolynomial V k) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  have : Algebra.FiniteType k (MvPolynomial V k) := inferInstance
  have : Algebra.FiniteType k (G.EdgeRing k) :=
    Algebra.FiniteType.of_surjective (G.edgeRingMk k) (by
      rw [_root_.SimpleGraph.edgeRingMk_def]
      exact Ideal.Quotient.mkₐ_surjective k (G.edgeIdeal k))
  have hequi := equidimensional_of_isCohenMacaulay_of_connectedSpace k (G.EdgeRing k)
  let eqSR := G.edgeRingAlgEquivStanleyReisnerRing k
  have hequi_SR : ∀ p ∈ minimalPrimes (G.indepComplex.StanleyReisnerRing k),
      ringKrullDim (G.indepComplex.StanleyReisnerRing k ⧸ p) =
        ringKrullDim (G.indepComplex.StanleyReisnerRing k) := by
    intro p hp
    let q : Ideal (G.EdgeRing k) := p.comap eqSR.toRingHom
    have hqp : q.map eqSR.toRingHom = p := by
      ext x
      rw [Ideal.mem_map_iff_of_surjective eqSR.toRingHom eqSR.surjective]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨eqSR.symm x, by simpa [q] using hx, eqSR.apply_symm_apply x⟩⟩
    have hqmin : q ∈ minimalPrimes (G.EdgeRing k) := by
      refine ⟨⟨hp.1.1.comap eqSR.toRingHom, bot_le⟩, fun r ⟨hr, _⟩ hrq ↦ ?_⟩
      have hr_map : (r.map eqSR.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eqSR.toRingEquiv
      have hple : p ≤ r.map eqSR.toRingHom := hp.2 ⟨hr_map, bot_le⟩ (hqp ▸ Ideal.map_mono hrq)
      intro x hx
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eqSR.toRingHom eqSR.surjective).mp
        (hple (by simpa [q] using hx))
      exact eqSR.injective hyx ▸ hy
    have eQuot := Ideal.quotientEquiv q p eqSR.toRingEquiv hqp.symm
    rw [← ringKrullDim_eq_of_ringEquiv eQuot, hequi q hqmin,
      ringKrullDim_eq_of_ringEquiv eqSR.toRingEquiv]
  have hface_dim : ∀ (S : Set V), S ∈ G.indepComplex.faceIdeal →
      ringKrullDim (G.indepComplex.StanleyReisnerRing k ⧸
        Ideal.map (MvPolynomial.stanleyReisnerMk k G.indepComplex.faceIdeal)
          (MvPolynomial.coordVarIdeal k Sᶜ)) = (Nat.card ↥S : WithBot ℕ∞) := by
    intro S hS
    let φ : G.indepComplex.StanleyReisnerRing k →+* MvPolynomial ↥S k :=
      (PaperLib.MvPolynomial.stanleyReisnerToFace k hS).toRingHom
    have hker : Ideal.map (MvPolynomial.stanleyReisnerMk k G.indepComplex.faceIdeal)
        (MvPolynomial.coordVarIdeal k Sᶜ) = RingHom.ker φ :=
      (PaperLib.MvPolynomial.ker_stanleyReisnerToFace k hS).symm
    rw [hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
        (f := φ) (PaperLib.MvPolynomial.stanleyReisnerToFace_surjective k hS)),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add]
  have hfacet_dim : ∀ {S : Set V}, G.indepComplex.faceIdeal.IsFacet S →
      (Nat.card ↥S : WithBot ℕ∞) = ringKrullDim (G.indepComplex.StanleyReisnerRing k) := by
    intro S hS
    have hp : Ideal.map (MvPolynomial.stanleyReisnerMk k G.indepComplex.faceIdeal)
        (MvPolynomial.coordVarIdeal k Sᶜ) ∈
        minimalPrimes (G.indepComplex.StanleyReisnerRing k) := by
      rw [PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerRing]
      exact ⟨S, LowerSet.mem_facets_iff.mpr hS, rfl⟩
    rw [← hface_dim S (LowerSet.isFacet_iff.mp hS).1, hequi_SR _ hp]
  rw [isWellCovered_def]
  intro C₁ C₂ hC₁ hC₂
  have hI₁ : G.indepComplex.faceIdeal.IsFacet C₁ᶜ := by
    rw [G.faceIdeal_indepComplex, LowerSet.isFacet_def]
    simpa only [_root_.SimpleGraph.mem_indepLowerSet_iff] using
      (isMinimalVertexCover_iff_maximal_isIndepSet_compl G C₁).mp hC₁
  have hI₂ : G.indepComplex.faceIdeal.IsFacet C₂ᶜ := by
    rw [G.faceIdeal_indepComplex, LowerSet.isFacet_def]
    simpa only [_root_.SimpleGraph.mem_indepLowerSet_iff] using
      (isMinimalVertexCover_iff_maximal_isIndepSet_compl G C₂).mp hC₂
  have hnat_eq : Nat.card ↥C₁ᶜ = Nat.card ↥C₂ᶜ := by
    exact_mod_cast (hfacet_dim hI₁).trans (hfacet_dim hI₂).symm
  have hc1 : C₁ᶜ.encard = (Nat.card ↥C₁ᶜ : ℕ∞) :=
    (ENat.card_coe_set_eq C₁ᶜ).symm.trans (ENat.card_eq_coe_natCard _)
  have hc2 : C₂ᶜ.encard = (Nat.card ↥C₂ᶜ : ℕ∞) :=
    (ENat.card_coe_set_eq C₂ᶜ).symm.trans (ENat.card_eq_coe_natCard _)
  have hsum1 : C₁.encard + C₁ᶜ.encard = (Set.univ : Set V).encard := by
    rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self]
  have hsum2 : C₂.encard + C₂ᶜ.encard = (Set.univ : Set V).encard := by
    rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self]
  lift C₁.encard to ℕ using (Set.toFinite C₁).encard_lt_top.ne with a
  lift C₂.encard to ℕ using (Set.toFinite C₂).encard_lt_top.ne with b
  lift (Set.univ : Set V).encard to ℕ using (Set.toFinite (Set.univ : Set V)).encard_lt_top.ne
    with N
  rw [hc1] at hsum1
  rw [hc2] at hsum2
  have haN : a + Nat.card ↥C₁ᶜ = N := by exact_mod_cast hsum1
  have hbN : b + Nat.card ↥C₂ᶜ = N := by exact_mod_cast hsum2
  exact_mod_cast (by omega : a = b)

/-- Every well-covered Herzog–Hibi ordered bipartite graph satisfies the Herzog–Hibi
transitivity condition. -/
theorem isHerzogHibiTransitive_of_isWellCovered {n : ℕ}
    (G : _root_.SimpleGraph (Fin n ⊕ Fin n))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hmatch : ∀ i : Fin n, G.Adj (Sum.inl i) (Sum.inr i))
    (hwc : IsWellCovered G) :
    IsHerzogHibiTransitive G := by
  classical
  let C_right : Set (Fin n ⊕ Fin n) := Set.range Sum.inr
  have hC_cov : G.IsVertexCover C_right := by
    intro u v huv
    rcases hbip u v huv with ⟨_, hv⟩ | ⟨hu, _⟩
    · rcases v with _ | j <;> [simp at hv; exact Or.inr ⟨j, rfl⟩]
    · rcases u with _ | i <;> [simp at hu; exact Or.inl ⟨i, rfl⟩]
  have hC_min : G.IsMinimalVertexCover C_right :=
    (isMinimalVertexCover_iff_forall_exists_adj_notMem hC_cov).mpr fun v hv ↦ by
      obtain ⟨j, rfl⟩ := hv
      exact ⟨Sum.inl j, fun ⟨i, h⟩ ↦ Sum.inl_ne_inr h.symm, (hmatch j).symm⟩
  have hC_card : C_right.encard = n := by
    change (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n)).encard = n
    rw [← Set.image_univ, Sum.inr_injective.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  intro i j k hij hjk hij_adj hjk_adj
  by_contra hnot
  let I : Set (Fin n ⊕ Fin n) := {Sum.inl i, Sum.inr k}
  have hI_ind : G.IsIndepSet I := by
    intro u hu v hv huv hadj
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hnot hadj
    · exact hnot hadj.symm
    · exact huv rfl
  obtain ⟨S, hIS, hSmax⟩ := exists_subset_maximal_isIndepSet hI_ind
  have hSc_min : G.IsMinimalVertexCover Sᶜ :=
    (maximal_isIndepSet_iff_isMinimalVertexCover_compl G S).mp hSmax
  have hcard_compl : Sᶜ.encard = n :=
    ((isWellCovered_def G).mp hwc hSc_min hC_min).trans hC_card
  have hsum : S.encard + Sᶜ.encard = 2 * n := by
    rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin]
    exact_mod_cast (by omega : n + n = 2 * n)
  rw [hcard_compl] at hsum
  have hSfin : S.encard ≠ ⊤ := (Set.toFinite S).encard_lt_top.ne
  have hs_enc : S.encard = (S.toFinset.card : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
  rw [hs_enc] at hsum
  have hSf_card : S.toFinset.card = n := by
    have : S.toFinset.card + n = 2 * n := by exact_mod_cast hsum
    omega
  -- Project `S.toFinset` to `Fin n`; `j` is missed, contradicting injectivity and card `n`.
  let proj : (Fin n ⊕ Fin n) → Fin n := Sum.elim id id
  have hinj : Set.InjOn proj (S.toFinset : Set (Fin n ⊕ Fin n)) := by
    intro a ha b hb hab
    rcases a with a | a <;> rcases b with b | b <;> dsimp only [proj] at hab <;> subst hab
    · rfl
    · exact False.elim (hSmax.1 (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
        Sum.inl_ne_inr (hmatch a))
    · exact False.elim (hSmax.1 (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
        Sum.inr_ne_inl (hmatch a).symm)
    · rfl
  have hj_not : j ∉ S.toFinset.image proj := by
    rw [Finset.mem_image]
    rintro ⟨v, hv, hvj⟩
    have hvS : v ∈ S := Set.mem_toFinset.mp hv
    rcases v with m | m <;> dsimp only [proj] at hvj <;> subst hvj
    · exact hSmax.1 hvS (hIS (Or.inr rfl)) Sum.inl_ne_inr hjk_adj
    · exact hSmax.1 (hIS (Or.inl rfl)) hvS Sum.inl_ne_inr hij_adj
  have hsub_ssub : S.toFinset.image proj ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦
      hj_not (heq ▸ Finset.mem_univ j)⟩
  have hlt := Finset.card_lt_card hsub_ssub
  rw [Finset.card_image_of_injOn hinj, hSf_card, Finset.card_fin] at hlt
  omega

/-- **Theorem `\label{bipartite}` (Herzog–Hibi Theorem 3.4)**: let `G` be a finite bipartite graph
on `{x_0, ..., x_{n-1}} ⊔ {y_0, ..., y_{n-1}}` such that `{x_i, y_i} ∈ E(G)` for all `i` and
`{x_i, y_j} ∈ E(G) → i ≤ j`. Then `G.EdgeRing k` is Cohen–Macaulay over a field `k` if and only
if `G` satisfies the Herzog–Hibi transitivity condition: whenever `i < j < k` with
`{x_i, y_j}, {x_j, y_k} ∈ E(G)`, one has `{x_i, y_k} ∈ E(G)`. -/
theorem herzog_hibi_theorem {n : ℕ} (k : Type*) [Field k]
    (G : _root_.SimpleGraph (Fin n ⊕ Fin n))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hmatch : ∀ i : Fin n, G.Adj (Sum.inl i) (Sum.inr i))
    (horder : ∀ i j : Fin n, G.Adj (Sum.inl i) (Sum.inr j) → i ≤ j) :
    TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) ↔ IsHerzogHibiTransitive G := by
  constructor
  · intro _
    exact isHerzogHibiTransitive_of_isWellCovered G hbip hmatch
      (isWellCovered_of_isCohenMacaulay_edgeRing k G)
  · intro htrans
    let es : List ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (List.finRange n).map fun i ↦ (Sum.inl i, Sum.inr i)
    have hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es :=
      isDisjointEdgeList_diagonal G hmatch
    have hcov : ∀ v : Fin n ⊕ Fin n, ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
      intro v
      rcases v with i | i
      · exact ⟨(Sum.inl i, Sum.inr i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, Or.inl rfl⟩
      · exact ⟨(Sum.inl i, Sum.inr i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, Or.inr rfl⟩
    have hreg : RingTheory.Sequence.IsWeaklyRegular (G.EdgeRing k)
        (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2) := by
      simpa [es, List.map_map, Function.comp_def] using
        herzog_hibi_isWeaklyRegular_of_transitive k G hbip hmatch horder htrans
    exact isCohenMacaulay_of_perfectMatching_separable k G es hes hcov hreg

end HerzogHibiTheorem

end Papers.arxiv_2412_10335
