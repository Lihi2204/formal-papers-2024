module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ChessboardHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import PaperLib.RepresentationTheory.RepresentationStability.FIOrderedPresentation
public import Papers.arxiv_2401_13821.StarGraphHomotopy

import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# $\mathrm{FI}_{k,o}$-Structure and Good Open Cover of $F_{n+1}(\Gamma_k)$

This module equips the ordered configuration spaces $F_\bullet(\Gamma_k)$ with their canonical
$\mathrm{FI}_{k,o}$-space structure `starConfigFIOrderedSpace` and homology
$\mathrm{FI}_{k,o}$-modules `starConfigHomologyModule`, establishes degreewise finite generation
over Noetherian rings, and constructs the good open cover $\mathcal{U}_{n+1, k} = \{U'_{i, j}\}$
of $F_{n+1}(\Gamma_k)$ together with its chessboard nerve identification and intersection homotopy
equivalences $\bigcap_{p \in s} U'_p \simeq_h F_{n + 1 - |s|}(\Gamma_k)$.

## Main declarations

- `StarGraphConfig.starConfigFIOrderedSpace`: topological $\mathrm{FI}_{k,o}$-space structure on
  $F_\bullet(\Gamma_k)$ via `starConfigInsert`.
- `StarGraphConfig.starConfigHomologyModule`, `StarGraphConfig.starConfigHomologyModule_one_finite`:
  singular homology $\mathrm{FI}_{k,o}$-module $H_i(F_\bullet(\Gamma_k); R)$ and degreewise
  finiteness over Noetherian rings.
- `StarGraphConfig.starScaleOnRays`, `StarGraphConfig.starCoverSet`,
  `StarGraphConfig.starConfigOpenCover`, `StarGraphConfig.iUnion_starConfigOpenCover_eq_univ`,
  `StarGraphConfig.openCoverNerve_starConfigOpenCover_eq`: open cover $U'_{i, j}$ of
  $F_{n+1}(\Gamma_k)$ whose nerve equals `chessboardComplexLex (n + 1) k`.
- `StarGraphConfig.starCoverInterHomotopyEquiv`,
  `StarGraphConfig.pathConnectedSpace_finset_inf_starConfigOpenCover`,
  `StarGraphConfig.starCoverMemberHomotopyEquiv`,
  `StarGraphConfig.starCoverPairHomotopyEquiv`,
  `StarGraphConfig.starCoverMemberHomotopyEquiv_inv_comp_incl`,
  `StarGraphConfig.starCoverPair_left_homotopic`,
  `StarGraphConfig.starCoverPair_right_homotopic`: explicit homotopy equivalences
  $\bigcap_{p \in s} U'_p \simeq_h F_{n + 1 - |s|}(\Gamma_k)$ and inclusion compatibility with
  `FIOrderedHom.insertAt`.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex`:

- `\label{Fstar is an FIOk space}`: `StarGraphConfig.starConfigFIOrderedSpace`
- `\label{homology is an FIOk mod}`: `StarGraphConfig.starConfigHomologyModule`
- `\label{retract to get good cover}`: `StarGraphConfig.starCoverMemberHomotopyEquiv`,
  `StarGraphConfig.starCoverMemberHomotopyEquiv_inv_comp_incl`
- `\label{good cover}`: `StarGraphConfig.starConfigOpenCover`,
  `StarGraphConfig.iUnion_starConfigOpenCover_eq_univ`,
  `StarGraphConfig.openCoverNerve_starConfigOpenCover_eq`,
  `StarGraphConfig.starCoverInterHomotopyEquiv`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex CategoryTheory Set Topology TopologicalSpace AlgebraicTopology
open RepresentationStability
open PaperLib.Topology
open scoped ContinuousMap

namespace StarGraphConfig

/-! ### 1. `FI_{k,o}`-space and homology `FI_{k,o}`-module of `F_•(Γ_k)` -/

section FIOrderedStar

/-- Canonical `TopCat` wrapper for `OrderedConfigurationSpace (StarGraphSpace k) (Fin n)`. -/
abbrev starConfigTop (k n : ℕ) : TopCat.{0} :=
  TopCat.of (OrderedConfigurationSpace (StarGraphSpace k) (Fin n))

/-- `extendPermLast` in `StarGraphConfig` agrees with `FIOrdered.extendPerm`. -/
lemma extendPermLast_eq_extendPerm {n : ℕ} (g : Equiv.Perm (Fin n)) :
    extendPermLast g = extendPerm g := by
  ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> simp

/-- The sequence of ordered configuration spaces `F_•(Γ_k)` equipped with the ray-scaling
leaf-insertion maps `starConfigInsert k n j` is a topological `FI_{k,o}`-space for every `k`. -/
def starConfigFIOrderedSpace (k : ℕ) : FIOrderedSpace.{0} k :=
  FIOrderedSpace.ofInsertionMaps
    (fun n ↦ OrderedConfigurationSpace (StarGraphSpace k) (Fin n))
    (fun n j ↦ starConfigInsert k n j)
    (fun n g j x ↦ by rw [starConfigInsert_smul, extendPermLast_eq_extendPerm])
    (fun n {j l} hjl x ↦ starConfigInsert_swap_comm hjl x)

/-- Evaluates the `n`-th configuration space of `starConfigFIOrderedSpace k`. -/
lemma starConfigFIOrderedSpace_obj (k n : ℕ) :
    (starConfigFIOrderedSpace k).obj n =
      OrderedConfigurationSpace (StarGraphSpace k) (Fin n) := rfl

@[simp] lemma starConfigFIOrderedSpace_map_ofPerm (k : ℕ) {n : ℕ} (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    (starConfigFIOrderedSpace k).map (FIOrderedHom.ofPerm k g) x = g • x := by
  unfold starConfigFIOrderedSpace
  exact FIOrderedSpace.ofInsertionMaps_map_ofPerm
    (fun n ↦ OrderedConfigurationSpace (StarGraphSpace k) (Fin n))
    (fun n j ↦ starConfigInsert k n j) _ _ g x

@[simp] lemma starConfigFIOrderedSpace_map_insertStep (k n : ℕ) (j : Fin k)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    (starConfigFIOrderedSpace k).map (FIOrderedHom.insertStep n j) x =
      starConfigInsert k n j x := by
  unfold starConfigFIOrderedSpace
  exact FIOrderedSpace.ofInsertionMaps_map_insertStep
    (fun n ↦ OrderedConfigurationSpace (StarGraphSpace k) (Fin n))
    (fun n j ↦ starConfigInsert k n j) _ _ n j x

@[simp] lemma starConfigFIOrderedSpace_map_insertAt (k n : ℕ) (i : Fin (n + 1)) (j : Fin k)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    (starConfigFIOrderedSpace k).map (FIOrderedHom.insertAt n i j) x =
      insertAtPerm i • starConfigInsert k n j x := by
  unfold starConfigFIOrderedSpace
  exact FIOrderedSpace.ofInsertionMaps_map_insertAt
    (fun n ↦ OrderedConfigurationSpace (StarGraphSpace k) (Fin n))
    (fun n j ↦ starConfigInsert k n j) _ _ n i j x

/-- The `i`-th singular homology `H_i(F_•(Γ_k); R)` as an `FI_{k,o}`-module over any commutative
ring `R : Type`. -/
def starConfigHomologyModule (k : ℕ) (R : Type) [CommRing R] (i : ℕ) :
    FIOrderedModule.{0, 0} R k :=
  (starConfigFIOrderedSpace k).singularHomologyModule R i

@[simp] lemma starConfigHomologyModule_obj (k : ℕ) (R : Type) [CommRing R] (i n : ℕ) :
    (starConfigHomologyModule k R i).obj n =
      ((singularHomologyFunctor.{0} (ModuleCat.{0} R) i).obj (ModuleCat.of R R)).obj
        (starConfigTop k n) := rfl

@[simp] lemma starConfigHomologyModule_map (k : ℕ) (R : Type) [CommRing R] (i : ℕ) {m n : ℕ}
    (f : FIOrderedHom k m n) :
    (starConfigHomologyModule k R i).map f =
      (((singularHomologyFunctor.{0} (ModuleCat.{0} R) i).obj (ModuleCat.of R R)).map
        (TopCat.ofHom ((starConfigFIOrderedSpace k).map f))).hom := rfl

/-- Over any Noetherian commutative ring `R : Type`, `H₁(F_n(Γ_k); R)` is a finitely generated
`R`-module for every `k, n : ℕ`. -/
theorem starConfigHomologyModule_one_finite (k : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) : Module.Finite R ((starConfigHomologyModule k R 1).obj n) := by
  classical
  let K := (starConfigGraph k n).toSimplicialComplex
  let : LinearOrder (StarConfigVertex k n) := linearOrderOfSTO WellOrderingRel
  have : IsEmpty (RealizationCell K 2) := ⟨fun c ↦ by
    have := SimpleGraph.card_le_two_of_mem_toSimplicialComplex c.1.2; have := c.2; omega⟩
  have hbdry1 : TauCeti.OrderedSimplicialChain.boundary (K := K) R 1 = 0 := by
    ext c; exact isEmptyElim c
  have : Finite (RealizationCell K 1) :=
    Finite.of_injective (fun c : RealizationCell K 1 ↦ c.1.1) fun _ _ h ↦ RealizationCell.ext h
  let e1 := ((starConfigHomotopyEquiv k n).singularHomologyIso (ModuleCat.of R R) 1).toLinearEquiv
  let e2 := (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R 1).symm.toLinearEquiv
  let e3 := K.orderedSimplicialChainComplexHomologyEquiv R 1
  let e4 : K.SimplicialHomology R 1 ≃ₗ[R] LinearMap.ker (K.orderedOutBoundary R 1) :=
    (Submodule.quotEquivOfEqBot _ (by
      rw [hbdry1, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype])).trans
      (LinearEquiv.refl R _)
  exact Module.Finite.equiv ((e1.trans e2).trans (e3.trans e4)).symm

end FIOrderedStar

/-! ### 2. Multi-ray scaling and the good open cover `U'_{i, j}` of `F_{n+1}(Γ_k)` -/

section OpenCoverDef

/-- Continuous map `StarGraphSpace k → StarGraphSpace k` scaling every ray `j ∈ C` by `α ∈ (0, 1]`
and fixing all rays outside `C`. -/
def starScaleOnRays (k : ℕ) (C : Finset (Fin k)) (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    C(StarGraphSpace k, StarGraphSpace k) where
  toFun x := mkStarGraphPoint
    (fun u ↦ match u with
      | none => x.1 none + (1 - α) * ∑ j ∈ C, x.1 (some j)
      | some l => if l ∈ C then α * x.1 (some l) else x.1 (some l))
    (fun u ↦ by
      cases u with
      | none =>
        exact add_nonneg (starGraph_coord_nonneg x none)
          (mul_nonneg (sub_nonneg.mpr hα1) (Finset.sum_nonneg fun j _ ↦ starGraph_coord_nonneg x _))
      | some l =>
        dsimp only; split_ifs
        · exact mul_nonneg hα0.le (starGraph_coord_nonneg x _)
        · exact starGraph_coord_nonneg x _)
    (by
      have hsum := starGraph_sum_coords x
      have hsplit : (∑ l : Fin k, if l ∈ C then α * x.1 (some l) else x.1 (some l)) =
          (∑ l : Fin k, x.1 (some l)) - (1 - α) * ∑ j ∈ C, x.1 (some j) := by
        have h1 : ∀ l : Fin k, (if l ∈ C then α * x.1 (some l) else x.1 (some l)) =
            x.1 (some l) - (if l ∈ C then (1 - α) * x.1 (some l) else 0) := fun l ↦ by
          split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib]; congr 1
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      linarith)
    (by
      let z : Option (Fin k) → ℝ := fun u ↦ match u with
        | none => x.1 none + (1 - α) * ∑ j ∈ C, x.1 (some j)
        | some l => if l ∈ C then α * x.1 (some l) else x.1 (some l)
      change (Finsupp.equivFunOnFinite.symm z).support ∈ (starSimpleGraph k).toSimplicialComplex
      by_cases hxc : x = starCenter k
      · have hzeq : Finsupp.equivFunOnFinite.symm z = x.1 := by ext u; cases u <;> simp [z, hxc]
        rw [hzeq]; exact (TauCeti.mem_standardGeometricComplex_space_iff.mp x.2).2.2
      · obtain ⟨j, hj, _⟩ := existsUnique_ray_of_ne_center hxc
        have hne : (Finsupp.equivFunOnFinite.symm z).support.Nonempty := ⟨some j, by
          simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply, z]
          split_ifs
          · exact (mul_pos hα0 hj).ne'
          · exact hj.ne'⟩
        refine subset_pair_mem_starComplex j hne fun u hu ↦ ?_
        simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at hu
        cases u with
        | none => simp
        | some l =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
            reduceCtorEq, false_or]
          by_contra hlj; have hl0 := starGraph_coord_eq_zero_of_ne hlj hj
          dsimp only [z] at hu; split_ifs at hu <;> simp [hl0] at hu)
  continuous_toFun := by
    rw [continuous_realization_iff]; intro u
    have hcoord : ∀ w : Option (Fin k), Continuous (fun x : StarGraphSpace k ↦ x.1 w) :=
      fun w ↦ (continuous_apply w).comp
        (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)
    cases u with
    | none =>
      simp only [mkStarGraphPoint_val]; refine (hcoord none).add (continuous_const.mul ?_)
      refine Finset.induction_on C (by simpa using continuous_const) fun j S hj ih ↦ ?_
      simp_rw [Finset.sum_insert hj]; exact (hcoord (some j)).add ih
    | some l =>
      simp only [mkStarGraphPoint_val]; split_ifs
      · exact continuous_const.mul (hcoord (some l))
      · exact hcoord (some l)

@[simp] lemma starScaleOnRays_val_none {k : ℕ} (C : Finset (Fin k)) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (x : StarGraphSpace k) :
    (starScaleOnRays k C α hα0 hα1 x).1 none =
      x.1 none + (1 - α) * ∑ j ∈ C, x.1 (some j) := by simp [starScaleOnRays]

@[simp] lemma starScaleOnRays_val_some {k : ℕ} (C : Finset (Fin k)) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (x : StarGraphSpace k) (l : Fin k) :
    (starScaleOnRays k C α hα0 hα1 x).1 (some l) =
      if l ∈ C then α * x.1 (some l) else x.1 (some l) := by simp [starScaleOnRays]

@[simp] lemma starScaleOnRays_one {k : ℕ} (C : Finset (Fin k)) (x : StarGraphSpace k) :
    starScaleOnRays k C 1 zero_lt_one le_rfl x = x := by
  apply Subtype.ext; ext u; cases u <;> simp

@[simp] lemma starScaleOnRays_singleton {k : ℕ} (j : Fin k) (x : StarGraphSpace k) :
    starScaleOnRays k {j} (4 / 5 : ℝ) (by norm_num) (by norm_num) x = starScaleRay k j x := by
  apply Subtype.ext; ext u; cases u with
  | none => simp only [starScaleOnRays_val_none, Finset.sum_singleton, starScaleRay_val_none]; ring
  | some l => by_cases hlj : l = j <;> simp [hlj]

@[simp] lemma starScaleOnRays_starLeaf_of_notMem {k : ℕ} {C : Finset (Fin k)} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) {j : Fin k} (hj : j ∉ C) :
    starScaleOnRays k C α hα0 hα1 (starLeaf k j) = starLeaf k j := by
  apply Subtype.ext; ext u; cases u with
  | none =>
    simp only [starScaleOnRays_val_none, starLeaf_val_none, starLeaf_val_some, zero_add]
    rw [Finset.sum_eq_zero fun l hl ↦ by
      rw [ite_eq_right_iff]; exact fun h ↦ (hj (h ▸ hl)).elim, mul_zero]
  | some l => by_cases hlj : l = j <;> simp [hj, hlj]

lemma starScaleOnRays_comp_starScaleRay {k : ℕ} {C : Finset (Fin k)} {j : Fin k} (hj : j ∉ C)
    (x : StarGraphSpace k) :
    starScaleRay k j (starScaleOnRays k C (4 / 5 : ℝ) (by norm_num) (by norm_num) x) =
      starScaleOnRays k (insert j C) (4 / 5 : ℝ) (by norm_num) (by norm_num) x := by
  apply Subtype.ext; ext u; cases u with
  | none =>
    simp only [starScaleRay_val_none, starScaleOnRays_val_none, starScaleOnRays_val_some,
      ite_eq_right_iff.mpr fun h ↦ (hj h).elim, Finset.sum_insert hj]; ring
  | some l => by_cases hlj : l = j <;> simp [hj, hlj]

lemma starScaleOnRays_injective {k : ℕ} (C : Finset (Fin k)) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) : Function.Injective (starScaleOnRays k C α hα0 hα1) := by
  intro x y hxy
  have hsome : ∀ l : Fin k, x.1 (some l) = y.1 (some l) := fun l ↦ by
    have h := congrArg (fun z : StarGraphSpace k ↦ z.1 (some l)) hxy
    simp only [starScaleOnRays_val_some] at h
    split_ifs at h
    · exact mul_left_cancel₀ hα0.ne' h
    · exact h
  have hnone : x.1 none = y.1 none := by
    have hx := starGraph_sum_coords x; have hy := starGraph_sum_coords y
    have hsum : ∑ l : Fin k, x.1 (some l) = ∑ l : Fin k, y.1 (some l) :=
      Finset.sum_congr rfl fun l _ ↦ hsome l
    linarith
  apply Subtype.ext; ext u; cases u with | none => exact hnone | some l => exact hsome l

private lemma continuous_starScaleOnRays_param {k : ℕ} {Z : Type*} [TopologicalSpace Z]
    (C : Finset (Fin k)) (f : Z → StarGraphSpace k) (hf : Continuous f) :
    Continuous (fun tz : unitInterval × Z ↦ starScaleOnRays k C (1 - (tz.1 : ℝ) / 5)
      (by linarith [tz.1.2.2]) (by linarith [tz.1.2.1]) (f tz.2)) := by
  rw [continuous_realization_iff]; intro u
  have hc_t : Continuous (fun tz : unitInterval × Z ↦ (tz.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc_f : ∀ w, Continuous (fun tz : unitInterval × Z ↦ (f tz.2).1 w) := fun w ↦
    ((continuous_apply w).comp
      (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
      (hf.comp continuous_snd)
  cases u with
  | none =>
    have hfn : (fun tz : unitInterval × Z ↦ (starScaleOnRays k C (1 - (tz.1 : ℝ) / 5)
        (by linarith [tz.1.2.2]) (by linarith [tz.1.2.1]) (f tz.2)).1 none) =
        fun tz ↦ (f tz.2).1 none + ((tz.1 : ℝ) / 5) * ∑ j ∈ C, (f tz.2).1 (some j) := by
      funext tz; simp only [starScaleOnRays_val_none]; ring
    rw [hfn]; refine (hc_f none).add ((hc_t.div_const 5).mul ?_)
    refine Finset.induction_on C (by simpa using continuous_const) fun j S hj ih ↦ ?_
    simp_rw [Finset.sum_insert hj]; exact (hc_f (some j)).add ih
  | some l =>
    have hfn : (fun tz : unitInterval × Z ↦ (starScaleOnRays k C (1 - (tz.1 : ℝ) / 5)
        (by linarith [tz.1.2.2]) (by linarith [tz.1.2.1]) (f tz.2)).1 (some l)) =
        fun tz ↦ if l ∈ C then (1 - (tz.1 : ℝ) / 5) * (f tz.2).1 (some l)
          else (f tz.2).1 (some l) := by funext tz; simp
    rw [hfn]; split_ifs
    · exact (continuous_const.sub (hc_t.div_const 5)).mul (hc_f (some l))
    · exact hc_f (some l)

/-- The open cover subset `U'_{i, j} ⊆ F_{n+1}(Γ_k)`: configurations where particle `i` lies on
ray `j` and has strictly larger `j`-ray coordinate than every other particle `i' ≠ i`. -/
def starCoverSet (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))) :=
  { x | 0 < (x (ofLex p).1).1 (some (ofLex p).2) ∧
    ∀ i' ≠ (ofLex p).1, (x i').1 (some (ofLex p).2) < (x (ofLex p).1).1 (some (ofLex p).2) }

@[simp] lemma mem_starCoverSet_iff {k n : ℕ} {p : Lex (Fin (n + 1) × Fin k)}
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))} :
    x ∈ starCoverSet k n p ↔
      0 < (x (ofLex p).1).1 (some (ofLex p).2) ∧
        ∀ i' ≠ (ofLex p).1, (x i').1 (some (ofLex p).2) < (x (ofLex p).1).1 (some (ofLex p).2) :=
  Iff.rfl

/-- Every `starCoverSet k n p` is open in `F_{n+1}(Γ_k)`. -/
theorem isOpen_starCoverSet (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    IsOpen (starCoverSet k n p) := by
  let i := (ofLex p).1; let j := (ofLex p).2
  have hcoord : ∀ a : Fin (n + 1),
      Continuous (fun x : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)) ↦
        (x a).1 (some j)) := fun a ↦
    ((continuous_apply (some j)).comp
      (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
      (OrderedConfigurationSpace.continuous_eval a)
  have heq : starCoverSet k n p =
      {x | 0 < (x i).1 (some j)} ∩
        ⋂ i' ∈ Finset.univ.erase i, {x | (x i').1 (some j) < (x i).1 (some j)} := by
    ext x; simp only [mem_starCoverSet_iff, mem_inter_iff, mem_iInter, Finset.mem_erase,
      Finset.mem_univ, and_true, mem_ofPred_eq]; rfl
  rw [heq]; exact (isOpen_lt continuous_const (hcoord i)).inter
    (isOpen_biInter_finset fun i' _ ↦ isOpen_lt (hcoord i') (hcoord i))

/-- The good open cover `U'_{i, j}` of `F_{n+1}(Γ_k)`, indexed by `Lex (Fin (n + 1) × Fin k)`. -/
def starConfigOpenCover (k n : ℕ) :
    Lex (Fin (n + 1) × Fin k) → Opens (starConfigTop k (n + 1)) :=
  fun p ↦ ⟨starCoverSet k n p, isOpen_starCoverSet k n p⟩

@[simp] lemma coe_starConfigOpenCover (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    ((starConfigOpenCover k n p : Opens (starConfigTop k (n + 1))) :
      Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))) =
      starCoverSet k n p := rfl

/-- For `1 ≤ n` (`n + 1 ≥ 2`), the sets `starConfigOpenCover k n` form an open cover of
`F_{n+1}(Γ_k)`. -/
theorem iUnion_starConfigOpenCover_eq_univ (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ⋃ p : Lex (Fin (n + 1) × Fin k),
      ((starConfigOpenCover k n p : Opens (starConfigTop k (n + 1))) :
        Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  let a0 : Fin (n + 1) := ⟨0, by omega⟩; let a1 : Fin (n + 1) := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := mt (congrArg Fin.val) (by simp [a0, a1])
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1), x a ≠ starCenter k := by
    by_cases h0 : x a0 = starCenter k
    · exact ⟨a1, fun h1 ↦ ha01 (x.injective (h0.trans h1.symm))⟩
    · exact ⟨a0, h0⟩
  obtain ⟨j, hj, _⟩ := existsUnique_ray_of_ne_center ha
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun r ↦ 0 < (x r).1 (some j)
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun r ↦ (x r).1 (some j))
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hj⟩⟩
  have hi_pos : 0 < (x i).1 (some j) := (Finset.mem_filter.mp hiS).2
  refine ⟨toLex (i, j), ?_⟩
  rw [coe_starConfigOpenCover, mem_starCoverSet_iff]; dsimp only [ofLex_toLex]
  refine ⟨hi_pos, fun i' hi' ↦ ?_⟩
  by_cases hi'_pos : 0 < (x i').1 (some j)
  · refine lt_of_le_of_ne (himax i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi'_pos⟩))
      fun heq ↦ hi' (x.injective ?_)
    rw [eq_starPoint_of_coord_pos hi'_pos, eq_starPoint_of_coord_pos hi_pos]
    congr 1; apply Subtype.ext
    exact (starRadius_eq_coord hi'_pos).trans (heq.trans (starRadius_eq_coord hi_pos).symm)
  · push Not at hi'_pos; linarith [starGraph_coord_nonneg (x i') (some j)]

/-- Nonempty intersection criterion: a nonempty intersection `s.inf (starConfigOpenCover k n)` is
nonempty iff `s ∈ chessboardComplexLex (n + 1) k`. -/
theorem mem_finset_inf_starConfigOpenCover_nonempty_iff (k n : ℕ)
    {s : Finset (Lex (Fin (n + 1) × Fin k))} (hs : s.Nonempty) :
    ((s.inf (starConfigOpenCover k n) : Opens (starConfigTop k (n + 1))) :
      Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))).Nonempty ↔
      s ∈ chessboardComplexLex (n + 1) k := by
  classical
  rw [Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, iInf_eq_iInter, Function.comp_apply]
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff]
  constructor
  · rintro ⟨x, hx⟩; simp only [mem_iInter] at hx; obtain ⟨p₀, hp₀⟩ := hs
    refine ⟨⟨ofLex p₀, Finset.mem_map.mpr ⟨p₀, hp₀, rfl⟩⟩, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    have hxa : x ∈ starCoverSet k n a' := hx a' ha'
    have hxb : x ∈ starCoverSet k n b' := hx b' hb'
    rw [mem_starCoverSet_iff] at hxa hxb
    have hi_ne : (ofLex a').1 ≠ (ofLex b').1 := fun heq ↦ by
      by_cases hj_eq : (ofLex a').2 = (ofLex b').2
      · exact hab (congrArg toLex.symm.toEmbedding (ofLex.injective (Prod.ext heq hj_eq)))
      · rw [← heq] at hxb
        have := starGraph_coord_eq_zero_of_ne (Ne.symm hj_eq) hxa.1; linarith [hxb.1]
    exact ⟨hi_ne, fun heq ↦ by
      have h1 := hxa.2 (ofLex b').1 hi_ne.symm; have h2 := hxb.2 (ofLex a').1 hi_ne
      have heq' : (ofLex a').2 = (ofLex b').2 := heq; rw [← heq'] at h2; linarith⟩
  · rintro ⟨_, hpair⟩
    have hp_inj : ∀ p q : Lex (Fin (n + 1) × Fin k), p ∈ s → q ∈ s → p ≠ q →
        (ofLex p).1 ≠ (ofLex q).1 ∧ (ofLex p).2 ≠ (ofLex q).2 := fun p q hp hq hpq ↦
      hpair (ofLex p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
        (ofLex q) (Finset.mem_map.mpr ⟨q, hq, rfl⟩) (fun h ↦ hpq (ofLex.injective h))
    obtain ⟨p₀, _⟩ := hs; let j₀ : Fin k := (ofLex p₀).2
    let R : Finset (Fin (n + 1)) := s.image (fun p ↦ (ofLex p).1)
    have hmem_unique : ∀ i : Fin (n + 1), i ∈ R → ∃! j : Fin k, toLex (i, j) ∈ s := fun i hi ↦ by
      obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp hi
      refine ⟨(ofLex p).2, by simpa [← hpi] using hp, fun l hl ↦ ?_⟩
      by_contra hne
      exact (hp_inj _ _ hl hp (fun h ↦ hne (by simpa using congrArg (fun z ↦ (ofLex z).2) h))).1
        hpi.symm
    let pt : Fin (n + 1) → StarGraphSpace k := fun i ↦
      if hi : i ∈ R then starLeaf k (hmem_unique i hi).choose
      else starPoint k j₀ ⟨((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 3), by positivity, by
        have hi_lt : (i : ℝ) < (n : ℝ) + 1 := by exact_mod_cast i.isLt
        rw [div_le_one (by positivity)]; linarith⟩
    have hpt_inj : Function.Injective pt := fun a b hab ↦ by
      by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
      · simp only [pt, ha, hb, ↓reduceDIte] at hab
        have hj_eq : (hmem_unique a ha).choose = (hmem_unique b hb).choose := by
          by_contra hne
          have h := congrArg (fun z : StarGraphSpace k ↦ z.1 (some (hmem_unique a ha).choose)) hab
          simp [hne] at h
        by_contra hne
        exact (hp_inj _ _ (hmem_unique a ha).choose_spec.1 (hmem_unique b hb).choose_spec.1
          (fun h ↦ hne (congrArg (fun z ↦ (ofLex z).1) h))).2 hj_eq
      · exfalso; simp only [pt, ha, hb, ↓reduceDIte] at hab
        have hr := congrArg starRadius hab
        simp only [starRadius_starLeaf, starRadius_starPoint] at hr
        have hb_lt : (b : ℝ) < (n : ℝ) + 1 := by exact_mod_cast b.isLt
        rw [eq_comm, div_eq_one_iff_eq (by positivity)] at hr; linarith
      · exfalso; simp only [pt, ha, hb, ↓reduceDIte] at hab
        have hr := congrArg starRadius hab
        simp only [starRadius_starLeaf, starRadius_starPoint] at hr
        have ha_lt : (a : ℝ) < (n : ℝ) + 1 := by exact_mod_cast a.isLt
        rw [div_eq_one_iff_eq (by positivity)] at hr; linarith
      · simp only [pt, ha, hb, ↓reduceDIte] at hab
        have hr := congrArg starRadius hab; simp only [starRadius_starPoint] at hr
        have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        exact Fin.ext (by exact_mod_cast (by
          have := mul_right_cancel₀ (inv_ne_zero hpos.ne') hr; linarith : (a : ℝ) = b))
    refine ⟨⟨pt, hpt_inj⟩, ?_⟩
    simp only [mem_iInter]; intro p hp; rw [coe_starConfigOpenCover, mem_starCoverSet_iff]
    have hiR : (ofLex p).1 ∈ R := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hj_eq : (hmem_unique (ofLex p).1 hiR).choose = (ofLex p).2 :=
      (hmem_unique (ofLex p).1 hiR).unique (hmem_unique (ofLex p).1 hiR).choose_spec.1
        (by simpa using hp)
    have hpt_self : pt (ofLex p).1 = starLeaf k (ofLex p).2 := by simp [pt, hiR, hj_eq]
    refine ⟨by change 0 < (pt (ofLex p).1).1 (some (ofLex p).2); simp [hpt_self], fun i' hi' ↦ ?_⟩
    change (pt i').1 (some (ofLex p).2) < (pt (ofLex p).1).1 (some (ofLex p).2)
    rw [hpt_self, starLeaf_val_some, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    by_cases hi'R : i' ∈ R
    · have hpne : toLex (i', (hmem_unique i' hi'R).choose) ≠ p := fun h ↦
        hi' (by simpa using congrArg (fun z ↦ (ofLex z).1) h)
      have hj_ne := (hp_inj _ _ (hmem_unique i' hi'R).choose_spec.1 hp hpne).2
      dsimp only [ofLex_toLex] at hj_ne
      simp only [pt, hi'R, ↓reduceDIte, starLeaf_val_some]
      rw [ite_eq_right_iff.mpr fun h ↦ (hj_ne h.symm).elim]; exact zero_lt_one
    · simp only [pt, hi'R, ↓reduceDIte, starPoint_val_some]; split_ifs
      · have hi'_lt : (i' : ℝ) < (n : ℝ) + 1 := by exact_mod_cast i'.isLt
        rw [div_lt_one (by positivity)]; linarith
      · exact zero_lt_one

/-- Every member of `starConfigOpenCover k n` is nonempty. -/
theorem nonempty_starConfigOpenCover (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    ((starConfigOpenCover k n p : Opens (starConfigTop k (n + 1))) :
      Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))).Nonempty := by
  have h := (mem_finset_inf_starConfigOpenCover_nonempty_iff k n (Finset.singleton_nonempty p)).mpr
    ((chessboardComplexLex (n + 1) k).singleton_mem p)
  simpa only [Finset.inf_singleton] using h

/-- **Exact nerve identification**: the open-cover nerve of `starConfigOpenCover k n` equals
`chessboardComplexLex (n + 1) k`. -/
theorem openCoverNerve_starConfigOpenCover_eq (k n : ℕ) :
    openCoverNerve (starConfigOpenCover k n) (nonempty_starConfigOpenCover k n) =
      chessboardComplexLex (n + 1) k := by
  apply SetLike.ext; intro s; rw [mem_openCoverNerve]
  exact ⟨fun ⟨hs, hne⟩ ↦ (mem_finset_inf_starConfigOpenCover_nonempty_iff k n hs).mp hne,
    fun hs ↦ let hne := (chessboardComplexLex (n + 1) k).isRelLowerSet_faces.prop_of_mem hs
      ⟨hne, (mem_finset_inf_starConfigOpenCover_nonempty_iff k n hne).mpr hs⟩⟩

end OpenCoverDef

/-! ### 3. Homotopy equivalences on cover intersections and insertion compatibility -/

section CoverHomotopy

lemma finset_inf_starConfigOpenCover_mem_iff (k n : ℕ)
    (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))) :
    x ∈ s.inf (starConfigOpenCover k n) ↔ ∀ p ∈ s, x ∈ starCoverSet k n p := by
  change x ∈ ((s.inf (starConfigOpenCover k n) : Opens (starConfigTop k (n + 1))) : Set _) ↔ _
  rw [Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, iInf_eq_iInter, mem_iInter, Function.comp_apply]
  exact forall₂_congr fun _ _ ↦ Iff.rfl

/-- Set of ray colors `j : Fin k` appearing in a chessboard face `s`. -/
def faceCols {k n : ℕ} (s : Finset (Lex (Fin (n + 1) × Fin k))) : Finset (Fin k) :=
  s.image (fun p ↦ (ofLex p).2)

/-- Set of particle indices `i : Fin (n + 1)` appearing in a chessboard face `s`. -/
def faceRows {k n : ℕ} (s : Finset (Lex (Fin (n + 1) × Fin k))) : Finset (Fin (n + 1)) :=
  s.image (fun p ↦ (ofLex p).1)

lemma card_compl_faceRows {k n : ℕ} {s : Finset (Lex (Fin (n + 1) × Fin k))}
    (hs : s ∈ chessboardComplexLex (n + 1) k) :
    (Finset.univ \ faceRows s).card = n + 1 - s.card := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff] at hs
  have hcard : (faceRows s).card = s.card :=
    Finset.card_image_of_injOn fun a ha b hb heq ↦ by
      by_contra hne
      exact (hs.2 (ofLex a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        (ofLex b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩) (fun h ↦ hne (ofLex.injective h))).1 heq
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]

lemma face_unique_col {k n : ℕ} {s : Finset (Lex (Fin (n + 1) × Fin k))}
    (hs : s ∈ chessboardComplexLex (n + 1) k) {i : Fin (n + 1)} (hi : i ∈ faceRows s) :
    ∃! j : Fin k, toLex (i, j) ∈ s := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff] at hs
  obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp hi
  refine ⟨(ofLex p).2, by simpa [← hpi] using hp, fun l hl ↦ ?_⟩
  by_contra hne
  exact (hs.2 (ofLex (toLex (i, l))) (Finset.mem_map.mpr ⟨_, hl, rfl⟩)
    (ofLex p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    (fun h ↦ hne (by simpa using congrArg (fun z ↦ (ofLex z).2) (ofLex.injective h)))).1 hpi.symm

lemma face_col_inj {k n : ℕ} {s : Finset (Lex (Fin (n + 1) × Fin k))}
    (hs : s ∈ chessboardComplexLex (n + 1) k) {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin k}
    (h1 : toLex (i₁, j₁) ∈ s) (h2 : toLex (i₂, j₂) ∈ s) (hne : i₁ ≠ i₂) : j₁ ≠ j₂ := by
  rw [chessboardComplexLex_def, mem_relabelEquiv_iff, mem_chessboardComplex_iff] at hs
  exact (hs.2 (i₁, j₁) (Finset.mem_map.mpr ⟨_, h1, rfl⟩)
    (i₂, j₂) (Finset.mem_map.mpr ⟨_, h2, rfl⟩) (fun h ↦ hne (congrArg Prod.fst h))).2

lemma convex_starLeaf_coord_mem {k : ℕ} {x : StarGraphSpace k} {j : Fin k}
    (hj : 0 < x.1 (some j)) (t : unitInterval) :
    let z : Option (Fin k) → ℝ := fun u ↦ (1 - (t : ℝ)) * x.1 u + (t : ℝ) * (starLeaf k j).1 u
    (∀ u, 0 ≤ z u) ∧ (z none + ∑ l : Fin k, z (some l) = 1) ∧
      ((Finsupp.equivFunOnFinite.symm z).support ∈ (starSimpleGraph k).toSimplicialComplex) := by
  intro z
  refine ⟨fun u ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (starGraph_coord_nonneg x u))
      (mul_nonneg t.2.1 (starGraph_coord_nonneg (starLeaf k j) u)), ?_, ?_⟩
  · have h1 := starGraph_sum_coords x; have h2 := starGraph_sum_coords (starLeaf k j)
    have hsplit : ∑ l : Fin k, z (some l) =
        (1 - (t : ℝ)) * ∑ l : Fin k, x.1 (some l) +
          (t : ℝ) * ∑ l : Fin k, (starLeaf k j).1 (some l) := by
      simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]; dsimp only [z]; linear_combination (1 - (t : ℝ)) * h1 + (t : ℝ) * h2
  · have hpos_j : 0 < z (some j) := by
      dsimp only [z]; simp only [starLeaf_val_some, ↓reduceIte]
      by_cases ht : (t : ℝ) = 0
      · simpa [ht] using hj
      · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) hj.le, lt_of_le_of_ne t.2.1 (Ne.symm ht)]
    refine subset_pair_mem_starComplex j ⟨some j, by simpa using hpos_j.ne'⟩ fun u hu ↦ ?_
    simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at hu
    cases u with
    | none => simp
    | some l =>
      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, reduceCtorEq, false_or]
      by_contra hlj; exact hu (by simp [z, starGraph_coord_eq_zero_of_ne hlj hj, hlj])

/-- Order isomorphism identifying `Fin (n + 1 - s.card)` with the non-pinned particle indices
`Finset.univ \ faceRows s`. -/
def starCoverInterIso {k n : ℕ} (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k) :
    Fin (n + 1 - s.card) ≃o ↥(Finset.univ \ faceRows s : Finset (Fin (n + 1))) :=
  (Finset.univ \ faceRows s).orderIsoOfFin (card_compl_faceRows hs)

/-- Projection forgetting the pinned outermost particles in `faceRows s` from an intersection
`⋂ p ∈ s, U'_p` to `F_{n + 1 - s.card}(Γ_k)`. -/
def starCoverInterPi (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k) :
    C(↥(s.inf (starConfigOpenCover k n)),
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card))) where
  toFun x := ⟨fun r ↦ x.1 (starCoverInterIso s hs r).1, fun _ _ h ↦
    (starCoverInterIso s hs).injective (Subtype.ext (x.1.injective h))⟩
  continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun r ↦
    (OrderedConfigurationSpace.continuous_eval (starCoverInterIso s hs r).1).comp
      continuous_subtype_val

/-- Underlying configuration map placing pinned particles at leaves and scaling the remaining rays
by `4 / 5` on `F_{n + 1 - s.card}(Γ_k)`. -/
def starCoverInterIotaPt (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k)
    (y : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card)))
    (a : Fin (n + 1)) : StarGraphSpace k :=
  if ha : a ∈ faceRows s then starLeaf k (face_unique_col hs ha).choose
  else starScaleOnRays k (faceCols s) (4 / 5 : ℝ) (by norm_num) (by norm_num)
    (y ((starCoverInterIso s hs).symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩))

lemma starCoverInterIotaPt_inj (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k)
    (y : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card))) :
    Function.Injective (starCoverInterIotaPt k n s hs y) := by
  have hcross : ∀ (r q : Fin (n + 1)), r ∈ faceRows s → q ∉ faceRows s →
      starCoverInterIotaPt k n s hs y r ≠ starCoverInterIotaPt k n s hs y q :=
    fun r q hr hq hab ↦ by
      let j := (face_unique_col hs hr).choose
      have hjC : j ∈ faceCols s := Finset.mem_image.mpr
        ⟨toLex (r, j), (face_unique_col hs hr).choose_spec.1, rfl⟩
      have h := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) hab
      simp only [starCoverInterIotaPt, hr, hq, ↓reduceDIte] at h
      have h1 : (starLeaf k j).1 (some j) = 1 := by simp
      change (starLeaf k j).1 (some j) = _ at h
      rw [h1, starScaleOnRays_val_some, ite_eq_left_iff.mpr fun hm ↦ (hm hjC).elim] at h
      linarith [starGraph_coord_le_one (y ((starCoverInterIso s hs).symm
        ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩⟩)) (some j)]
  intro a b hab
  by_cases ha : a ∈ faceRows s <;> by_cases hb : b ∈ faceRows s
  · simp only [starCoverInterIotaPt, ha, hb, ↓reduceDIte] at hab
    have hj_eq : (face_unique_col hs ha).choose = (face_unique_col hs hb).choose := by
      by_contra hne
      have h := congrArg (fun z : StarGraphSpace k ↦
        z.1 (some (face_unique_col hs ha).choose)) hab
      simp [hne] at h
    by_contra hne
    exact face_col_inj hs (face_unique_col hs ha).choose_spec.1
      (face_unique_col hs hb).choose_spec.1 hne hj_eq
  · exact (hcross a b ha hb hab).elim
  · exact (hcross b a hb ha hab.symm).elim
  · simp only [starCoverInterIotaPt, ha, hb, ↓reduceDIte] at hab
    exact congrArg (fun z : ↥(Finset.univ \ faceRows s) ↦ z.1)
      ((starCoverInterIso s hs).symm.injective (y.injective
        (starScaleOnRays_injective (faceCols s) (by norm_num) (by norm_num) hab)))

lemma starCoverInterIotaPt_mem (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k)
    (y : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card))) :
    (⟨starCoverInterIotaPt k n s hs y, starCoverInterIotaPt_inj k n s hs y⟩ :
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))) ∈
      s.inf (starConfigOpenCover k n) := by
  rw [finset_inf_starConfigOpenCover_mem_iff]; intro p hp; rw [mem_starCoverSet_iff]
  have haR : (ofLex p).1 ∈ faceRows s := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hj_eq : (face_unique_col hs haR).choose = (ofLex p).2 :=
    (face_unique_col hs haR).unique (face_unique_col hs haR).choose_spec.1 (by simpa using hp)
  have hself : starCoverInterIotaPt k n s hs y (ofLex p).1 = starLeaf k (ofLex p).2 := by
    simp [starCoverInterIotaPt, haR, hj_eq]
  change 0 < (starCoverInterIotaPt k n s hs y (ofLex p).1).1 (some (ofLex p).2) ∧
    ∀ i' ≠ (ofLex p).1, (starCoverInterIotaPt k n s hs y i').1 (some (ofLex p).2) <
      (starCoverInterIotaPt k n s hs y (ofLex p).1).1 (some (ofLex p).2)
  refine ⟨by simp [hself], fun i' hi' ↦ ?_⟩
  rw [hself, starLeaf_val_some, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  by_cases hi'R : i' ∈ faceRows s
  · have hj_ne : (face_unique_col hs hi'R).choose ≠ (ofLex p).2 :=
      face_col_inj hs (face_unique_col hs hi'R).choose_spec.1 (by simpa using hp) hi'
    simp only [starCoverInterIotaPt, hi'R, ↓reduceDIte, starLeaf_val_some]
    rw [ite_eq_right_iff.mpr fun h ↦ (hj_ne h.symm).elim]; exact zero_lt_one
  · have hjC : (ofLex p).2 ∈ faceCols s := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    simp only [starCoverInterIotaPt, hi'R, ↓reduceDIte, starScaleOnRays_val_some,
      ite_eq_left_iff.mpr fun h ↦ (h hjC).elim]
    linarith [starGraph_coord_le_one (y ((starCoverInterIso s hs).symm
      ⟨i', Finset.mem_sdiff.mpr ⟨Finset.mem_univ i', hi'R⟩⟩)) (some (ofLex p).2)]

/-- Continuous embedding `F_{n + 1 - s.card}(Γ_k) → ⋂ p ∈ s, U'_p` pinning the particles in
`faceRows s` at their respective leaves. -/
def starCoverInterIota (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k) :
    C(OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card)),
      ↥(s.inf (starConfigOpenCover k n))) where
  toFun y := ⟨⟨starCoverInterIotaPt k n s hs y, starCoverInterIotaPt_inj k n s hs y⟩,
    starCoverInterIotaPt_mem k n s hs y⟩
  continuous_toFun := Continuous.subtype_mk (OrderedConfigurationSpace.continuous_iff.mpr fun a ↦ by
    change Continuous fun y ↦ starCoverInterIotaPt k n s hs y a
    dsimp only [starCoverInterIotaPt]; split_ifs
    · exact continuous_const
    · exact (starScaleOnRays k (faceCols s) (4 / 5 : ℝ) (by norm_num) (by norm_num)).continuous.comp
        (OrderedConfigurationSpace.continuous_eval _)) _

private def starCoverInterLeftPt (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k) (t : unitInterval)
    (x : ↥(s.inf (starConfigOpenCover k n))) (a : Fin (n + 1)) : StarGraphSpace k :=
  if ha : a ∈ faceRows s then
    let hpos : 0 < (x.1 a).1 (some (face_unique_col hs ha).choose) :=
      ((mem_starCoverSet_iff).mp ((finset_inf_starConfigOpenCover_mem_iff k n s x.1).mp x.2 _
        (face_unique_col hs ha).choose_spec.1)).1
    let spec := convex_starLeaf_coord_mem hpos t
    mkStarGraphPoint _ spec.1 spec.2.1 spec.2.2
  else starScaleOnRays k (faceCols s) (1 - (t : ℝ) / 5)
    (by linarith [t.2.2]) (by linarith [t.2.1]) (x.1 a)

private lemma starCoverInterLeftPt_val_of_mem {k n : ℕ} {s : Finset (Lex (Fin (n + 1) × Fin k))}
    (hs : s ∈ chessboardComplexLex (n + 1) k) (t : unitInterval)
    (x : ↥(s.inf (starConfigOpenCover k n))) {a : Fin (n + 1)} (ha : a ∈ faceRows s)
    (u : Option (Fin k)) :
    (starCoverInterLeftPt k n s hs t x a).1 u =
      (1 - (t : ℝ)) * (x.1 a).1 u +
        (t : ℝ) * (starLeaf k (face_unique_col hs ha).choose).1 u := by
  simp only [starCoverInterLeftPt, ha, ↓reduceDIte, mkStarGraphPoint_val]

private lemma starCoverInterLeftPt_of_notMem {k n : ℕ} {s : Finset (Lex (Fin (n + 1) × Fin k))}
    (hs : s ∈ chessboardComplexLex (n + 1) k) (t : unitInterval)
    (x : ↥(s.inf (starConfigOpenCover k n))) {a : Fin (n + 1)} (ha : a ∉ faceRows s) :
    starCoverInterLeftPt k n s hs t x a =
      starScaleOnRays k (faceCols s) (1 - (t : ℝ) / 5)
        (by linarith [t.2.2]) (by linarith [t.2.1]) (x.1 a) := by
  simp only [starCoverInterLeftPt, ha, ↓reduceDIte]

lemma starCoverInter_left_homotopic (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k) :
    ContinuousMap.Homotopic ((starCoverInterIota k n s hs).comp (starCoverInterPi k n s hs))
      (ContinuousMap.id _) := by
  let R := faceRows s; let C := faceCols s
  have hleft_pt : ∀ (x : ↥(s.inf (starConfigOpenCover k n))) (a : Fin (n + 1)) (ha : a ∈ R),
      0 < (x.1 a).1 (some (face_unique_col hs ha).choose) := fun x a ha ↦
    ((mem_starCoverSet_iff).mp ((finset_inf_starConfigOpenCover_mem_iff k n s x.1).mp x.2 _
      (face_unique_col hs ha).choose_spec.1)).1
  have hlt_cross : ∀ t x {r q : Fin (n + 1)} (hr : r ∈ R) (hq : q ∉ R),
      (starCoverInterLeftPt k n s hs t x q).1 (some (face_unique_col hs hr).choose) <
        (starCoverInterLeftPt k n s hs t x r).1 (some (face_unique_col hs hr).choose) := by
    intro t x r q hr hq; let j := (face_unique_col hs hr).choose
    have hjC : j ∈ C := Finset.mem_image.mpr
      ⟨toLex (r, j), (face_unique_col hs hr).choose_spec.1, rfl⟩
    have hlt_base : (x.1 q).1 (some j) < (x.1 r).1 (some j) :=
      ((mem_starCoverSet_iff).mp ((finset_inf_starConfigOpenCover_mem_iff k n s x.1).mp x.2 _
        (face_unique_col hs hr).choose_spec.1)).2 q (fun h ↦ hq (h ▸ hr))
    have hle_q : (4 / 5 : ℝ) * (x.1 q).1 (some j) < 1 := by
      linarith [starGraph_coord_le_one (x.1 q) (some j)]
    have hL : (starCoverInterLeftPt k n s hs t x q).1 (some j) =
        (1 - (t : ℝ)) * (x.1 q).1 (some j) + (t : ℝ) * ((4 / 5 : ℝ) * (x.1 q).1 (some j)) := by
      rw [starCoverInterLeftPt_of_notMem hs t x hq, starScaleOnRays_val_some,
        ite_eq_left_iff.mpr fun h ↦ (h hjC).elim]; ring
    have hR : (starCoverInterLeftPt k n s hs t x r).1 (some j) =
        (1 - (t : ℝ)) * (x.1 r).1 (some j) + (t : ℝ) * 1 := by
      rw [starCoverInterLeftPt_val_of_mem hs t x hr, starLeaf_val_some]
      dsimp only [j]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [hL, hR]
    by_cases ht : (t : ℝ) = 0
    · simpa [ht] using hlt_base
    · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hlt_base.le),
        mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht)) (sub_pos.mpr hle_q)]
  have hH_inj : ∀ t x, Function.Injective (starCoverInterLeftPt k n s hs t x) :=
      fun t x a b hab ↦ by
    by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
    · let ja := (face_unique_col hs ha).choose
      have hpos : 0 < (starCoverInterLeftPt k n s hs t x a).1 (some ja) := by
        rw [starCoverInterLeftPt_val_of_mem hs t x ha, starLeaf_val_some]
        dsimp only [ja]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        by_cases ht : (t : ℝ) = 0
        · simpa [ht] using hleft_pt x a ha
        · linarith [mul_nonneg (sub_nonneg.mpr t.2.2) (hleft_pt x a ha).le,
            lt_of_le_of_ne t.2.1 (Ne.symm ht)]
      by_contra hne
      have hjb_ne : ja ≠ (face_unique_col hs hb).choose :=
        face_col_inj hs (face_unique_col hs ha).choose_spec.1
          (face_unique_col hs hb).choose_spec.1 hne
      have hb0 : (starCoverInterLeftPt k n s hs t x b).1 (some ja) = 0 := by
        rw [starCoverInterLeftPt_val_of_mem hs t x hb, starLeaf_val_some,
          ite_eq_right_iff.mpr fun h ↦ (hjb_ne h).elim,
          starGraph_coord_eq_zero_of_ne hjb_ne (hleft_pt x b hb)]; ring
      linarith [congrArg (fun z : StarGraphSpace k ↦ z.1 (some ja)) hab]
    · exact absurd (congrArg (fun z : StarGraphSpace k ↦
        z.1 (some (face_unique_col hs ha).choose)) hab) (hlt_cross t x ha hb).ne'
    · exact absurd (congrArg (fun z : StarGraphSpace k ↦
        z.1 (some (face_unique_col hs hb).choose)) hab) (hlt_cross t x hb ha).ne
    · rw [starCoverInterLeftPt_of_notMem hs t x ha, starCoverInterLeftPt_of_notMem hs t x hb] at hab
      exact x.1.injective (starScaleOnRays_injective C (by linarith [t.2.2])
        (by linarith [t.2.1]) hab)
  have hH_mem : ∀ t x, (⟨starCoverInterLeftPt k n s hs t x, hH_inj t x⟩ :
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))) ∈
      s.inf (starConfigOpenCover k n) := fun t x ↦ by
    rw [finset_inf_starConfigOpenCover_mem_iff]; intro p hp; rw [mem_starCoverSet_iff]
    have haR : (ofLex p).1 ∈ R := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hj_eq : (face_unique_col hs haR).choose = (ofLex p).2 :=
      (face_unique_col hs haR).unique (face_unique_col hs haR).choose_spec.1 (by simpa using hp)
    have hpos_self : 0 < (starCoverInterLeftPt k n s hs t x (ofLex p).1).1 (some (ofLex p).2) := by
      rw [starCoverInterLeftPt_val_of_mem hs t x haR, hj_eq, starLeaf_val_some,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      by_cases ht : (t : ℝ) = 0
      · simpa [ht, ← hj_eq] using hleft_pt x (ofLex p).1 haR
      · linarith [mul_nonneg (sub_nonneg.mpr t.2.2)
          (starGraph_coord_nonneg (x.1 (ofLex p).1) (some (ofLex p).2)),
          lt_of_le_of_ne t.2.1 (Ne.symm ht)]
    change 0 < (starCoverInterLeftPt k n s hs t x (ofLex p).1).1 (some (ofLex p).2) ∧
      ∀ i' ≠ (ofLex p).1, (starCoverInterLeftPt k n s hs t x i').1 (some (ofLex p).2) <
        (starCoverInterLeftPt k n s hs t x (ofLex p).1).1 (some (ofLex p).2)
    refine ⟨hpos_self, fun i' hi' ↦ ?_⟩
    by_cases hi'R : i' ∈ R
    · have hj_ne : (face_unique_col hs hi'R).choose ≠ (ofLex p).2 :=
        face_col_inj hs (face_unique_col hs hi'R).choose_spec.1 (by simpa using hp) hi'
      have h0 : (starCoverInterLeftPt k n s hs t x i').1 (some (ofLex p).2) = 0 := by
        rw [starCoverInterLeftPt_val_of_mem hs t x hi'R, starLeaf_val_some,
          ite_eq_right_iff.mpr fun h ↦ (hj_ne h.symm).elim,
          starGraph_coord_eq_zero_of_ne hj_ne.symm (hleft_pt x i' hi'R)]; ring
      linarith
    · simpa only [hj_eq] using hlt_cross t x haR hi'R
  have hcont : Continuous (fun tx : unitInterval × ↥(s.inf (starConfigOpenCover k n)) ↦
      (⟨starCoverInterLeftPt k n s hs tx.1 tx.2, hH_inj tx.1 tx.2⟩ :
        OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))) := by
    refine OrderedConfigurationSpace.continuous_iff.mpr fun a ↦ ?_
    change Continuous (fun tx : unitInterval × ↥(s.inf (starConfigOpenCover k n)) ↦
      starCoverInterLeftPt k n s hs tx.1 tx.2 a)
    by_cases ha : a ∈ R
    · rw [continuous_realization_iff]; intro u
      have hc_t : Continuous (fun tx : unitInterval × ↥(s.inf (starConfigOpenCover k n)) ↦
          (tx.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
      have hc_x : Continuous (fun tx : unitInterval × ↥(s.inf (starConfigOpenCover k n)) ↦
          (tx.2.1 a).1 u) :=
        ((continuous_apply u).comp
          (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
          ((OrderedConfigurationSpace.continuous_eval a).comp
            (continuous_subtype_val.comp continuous_snd))
      have hfn : (fun tx : unitInterval × ↥(s.inf (starConfigOpenCover k n)) ↦
          (starCoverInterLeftPt k n s hs tx.1 tx.2 a).1 u) =
          fun tx ↦ (1 - (tx.1 : ℝ)) * (tx.2.1 a).1 u +
            (tx.1 : ℝ) * (starLeaf k (face_unique_col hs ha).choose).1 u := by
        funext tx; exact starCoverInterLeftPt_val_of_mem hs tx.1 tx.2 ha u
      rw [hfn]; exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul continuous_const)
    · have hfn : (fun tx : unitInterval × ↥(s.inf (starConfigOpenCover k n)) ↦
          starCoverInterLeftPt k n s hs tx.1 tx.2 a) =
          fun tx ↦ starScaleOnRays k C (1 - (tx.1 : ℝ) / 5)
            (by linarith [tx.1.2.2]) (by linarith [tx.1.2.1]) (tx.2.1 a) := by
        funext tx; exact starCoverInterLeftPt_of_notMem hs tx.1 tx.2 ha
      rw [hfn]; exact continuous_starScaleOnRays_param C
        (fun x : ↥(s.inf (starConfigOpenCover k n)) ↦ x.1 a)
        ((OrderedConfigurationSpace.continuous_eval a).comp continuous_subtype_val)
  refine ⟨ContinuousMap.Homotopy.symm
    { toFun := fun tx ↦ ⟨⟨starCoverInterLeftPt k n s hs tx.1 tx.2, hH_inj tx.1 tx.2⟩,
        hH_mem tx.1 tx.2⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext <| OrderedConfigurationSpace.ext fun a ↦ by
        change starCoverInterLeftPt k n s hs 0 x a = x.1 a
        by_cases ha : a ∈ R
        · apply Subtype.ext; ext u; simp [starCoverInterLeftPt_val_of_mem hs 0 x ha u]
        · rw [starCoverInterLeftPt_of_notMem hs 0 x ha]
          apply Subtype.ext; ext u; cases u <;> simp
      map_one_left := fun x ↦ Subtype.ext <| OrderedConfigurationSpace.ext fun a ↦ by
        change starCoverInterLeftPt k n s hs 1 x a =
          starCoverInterIotaPt k n s hs (starCoverInterPi k n s hs x) a
        by_cases ha : a ∈ faceRows s
        · apply Subtype.ext; ext u
          rw [starCoverInterLeftPt_val_of_mem hs 1 x ha u]
          simp only [starCoverInterIotaPt, ha, ↓reduceDIte, Set.Icc.coe_one]; ring
        · have ha_sd : a ∈ Finset.univ \ faceRows s :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
          have he_eq : (starCoverInterIso s hs ((starCoverInterIso s hs).symm ⟨a, ha_sd⟩)).1 = a :=
            congrArg Subtype.val ((starCoverInterIso s hs).apply_symm_apply ⟨a, ha_sd⟩)
          rw [starCoverInterLeftPt_of_notMem hs 1 x ha]
          simp only [starCoverInterIotaPt, ha, ↓reduceDIte]
          have hx_eq : ((starCoverInterPi k n s hs x)
              ((starCoverInterIso s hs).symm ⟨a, ha_sd⟩)) = x.1 a := by
            change x.1 (starCoverInterIso s hs ((starCoverInterIso s hs).symm ⟨a, ha_sd⟩)).1 = x.1 a
            rw [he_eq]
          rw [hx_eq]
          apply Subtype.ext; ext u; cases u with
          | none => simp only [starScaleOnRays_val_none, Set.Icc.coe_one]; ring
          | some l =>
            simp only [starScaleOnRays_val_some, Set.Icc.coe_one]
            split_ifs
            · ring
            · rfl }⟩

private def starCoverInterRightPt (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (t : unitInterval)
    (y : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card)))
    (r : Fin (n + 1 - s.card)) : StarGraphSpace k :=
  starScaleOnRays k (faceCols s) (1 - (t : ℝ) / 5) (by linarith [t.2.2]) (by linarith [t.2.1]) (y r)

lemma starCoverInter_right_homotopic (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k) :
    ContinuousMap.Homotopic ((starCoverInterPi k n s hs).comp (starCoverInterIota k n s hs))
      (ContinuousMap.id _) :=
  ⟨ContinuousMap.Homotopy.symm
    { toFun := fun ty ↦
        ⟨starCoverInterRightPt k n s ty.1 ty.2, fun _ _ h ↦
          ty.2.injective (starScaleOnRays_injective (faceCols s)
            (by linarith [ty.1.2.2]) (by linarith [ty.1.2.1]) h)⟩
      continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun r ↦
        continuous_starScaleOnRays_param (faceCols s)
          (fun y : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card)) ↦ y r)
          (OrderedConfigurationSpace.continuous_eval r)
      map_zero_left := fun y ↦ OrderedConfigurationSpace.ext fun r ↦ by
        change starCoverInterRightPt k n s 0 y r = y r
        dsimp only [starCoverInterRightPt]; apply Subtype.ext; ext u; cases u <;> simp
      map_one_left := fun y ↦ OrderedConfigurationSpace.ext fun r ↦ by
        have hnot : (starCoverInterIso s hs r).1 ∉ faceRows s :=
          (Finset.mem_sdiff.mp (starCoverInterIso s hs r).2).2
        have he_symm : (starCoverInterIso s hs).symm
            ⟨(starCoverInterIso s hs r).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩ = r :=
          (starCoverInterIso s hs).symm_apply_apply r
        change starCoverInterRightPt k n s 1 y r =
          starCoverInterIotaPt k n s hs y (starCoverInterIso s hs r).1
        simp only [starCoverInterRightPt, starCoverInterIotaPt, hnot, ↓reduceDIte, he_symm]
        apply Subtype.ext; ext u; cases u with
        | none => simp only [starScaleOnRays_val_none, Set.Icc.coe_one]; ring
        | some l =>
          simp only [starScaleOnRays_val_some, Set.Icc.coe_one]
          split_ifs
          · ring
          · rfl }⟩

/-- Explicit homotopy equivalence between any nonempty finite intersection
`⋂ p ∈ s, U'_p` (`s ∈ chessboardComplexLex (n + 1) k`) and `F_{(n + 1) - s.card}(Γ_k)`. -/
def starCoverInterHomotopyEquiv (k n : ℕ) (s : Finset (Lex (Fin (n + 1) × Fin k)))
    (hs : s ∈ chessboardComplexLex (n + 1) k) :
    ↥(s.inf (starConfigOpenCover k n)) ≃ₕ
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card)) where
  toFun := starCoverInterPi k n s hs
  invFun := starCoverInterIota k n s hs
  left_inv := starCoverInter_left_homotopic k n s hs
  right_inv := starCoverInter_right_homotopic k n s hs

/-- For `3 ≤ k`, every nonempty finite intersection `s.inf (starConfigOpenCover k n)` is
path-connected. -/
theorem pathConnectedSpace_finset_inf_starConfigOpenCover {k : ℕ} (hk : 3 ≤ k) (n : ℕ)
    (s : Finset (Lex (Fin (n + 1) × Fin k))) (hs : s.Nonempty)
    (hne : ((s.inf (starConfigOpenCover k n) : Opens (starConfigTop k (n + 1))) :
      Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))).Nonempty) :
    PathConnectedSpace ↥(s.inf (starConfigOpenCover k n)) := by
  have hmem := (mem_finset_inf_starConfigOpenCover_nonempty_iff k n hs).mp hne
  have : PathConnectedSpace (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1 - s.card))) :=
    starConfig_pathConnectedSpace hk _
  exact (starCoverInterHomotopyEquiv k n s hmem).symm.pathConnectedSpace

/-- Homotopy equivalence `U'_{i, j} ≃ₕ F_n(Γ_k)` for a single cover member
`starConfigOpenCover k n p`. -/
def starCoverMemberHomotopyEquiv (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    ↥(starConfigOpenCover k n p) ≃ₕ OrderedConfigurationSpace (StarGraphSpace k) (Fin n) :=
  let hinf : ((({p} : Finset (Lex (Fin (n + 1) × Fin k))).inf
      (starConfigOpenCover k n) : Opens (starConfigTop k (n + 1))) :
        Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))) =
      (starConfigOpenCover k n p :
        Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))) := by
    rw [Finset.inf_singleton]
  (Homeomorph.setCongr hinf.symm : ↥(starConfigOpenCover k n p) ≃ₜ
      ↥(({p} : Finset (Lex (Fin (n + 1) × Fin k))).inf
        (starConfigOpenCover k n))).toHomotopyEquiv.trans
    ((starCoverInterHomotopyEquiv k n {p}
      ((chessboardComplexLex (n + 1) k).singleton_mem p)).trans
      (OrderedConfigurationSpace.reindexHomeomorph
        (finCongr (by simp : n + 1 - ({p} : Finset (Lex (Fin (n + 1) × Fin k))).card =
          n)).symm).toHomotopyEquiv)

lemma orderIso_compl_singleton_apply {n : ℕ} (i : Fin (n + 1))
    (hcard : (Finset.univ \ ({i} : Finset (Fin (n + 1)))).card = n) (r : Fin n) :
    (((Finset.univ \ ({i} : Finset (Fin (n + 1)))).orderIsoOfFin hcard) r).1 =
      i.succAbove r := by
  let e₀ := (Finset.univ \ ({i} : Finset (Fin (n + 1)))).orderIsoOfFin hcard
  have h1 : StrictMono (fun t : Fin n ↦ (e₀ t).1) := fun _ _ h ↦ e₀.strictMono h
  have h2 : StrictMono (i.succAbove : Fin n → Fin (n + 1)) := Fin.strictMono_succAbove i
  have hr : Set.range (fun t : Fin n ↦ (e₀ t).1) =
      Set.range (i.succAbove : Fin n → Fin (n + 1)) := by
    ext a; simp only [Set.mem_range]
    refine ⟨fun ⟨t, ht⟩ ↦ Fin.exists_succAbove_eq (by
      have hm := Finset.mem_sdiff.mp (e₀ t).2
      rw [← ht]; exact Finset.notMem_singleton.mp hm.2), fun ⟨r', hr'⟩ ↦ ?_⟩
    have ha : a ∈ Finset.univ \ ({i} : Finset (Fin (n + 1))) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
        Finset.notMem_singleton.mpr (hr' ▸ i.succAbove_ne r')⟩
    exact ⟨e₀.symm ⟨a, ha⟩, congrArg Subtype.val (e₀.apply_symm_apply ⟨a, ha⟩)⟩
  exact congrArg (· r) ((h1.range_inj_of_wellFoundedLT h2).mp hr)

private lemma starCoverMemberHomotopyEquiv_toFun_apply (k n : ℕ)
    (p : Lex (Fin (n + 1) × Fin k)) (x : ↥(starConfigOpenCover k n p)) (a : Fin n) :
    (starCoverMemberHomotopyEquiv k n p).toFun x a = x.1 ((ofLex p).1.succAbove a) := by
  have h1 : (starCoverMemberHomotopyEquiv k n p).toFun x a =
      (OrderedConfigurationSpace.reindexHomeomorph
        (finCongr (by simp : n + 1 - ({p} : Finset (Lex (Fin (n + 1) × Fin k))).card =
          n)).symm
        (starCoverInterPi k n {p} ((chessboardComplexLex (n + 1) k).singleton_mem p)
          ⟨x.1, by simp [Finset.inf_singleton]⟩)) a := rfl
  rw [h1, OrderedConfigurationSpace.reindexHomeomorph_apply,
    OrderedConfigurationSpace.reindex_apply, finCongr_symm_apply]
  change x.1 (starCoverInterIso ({p} : Finset (Lex (Fin (n + 1) × Fin k)))
    ((chessboardComplexLex (n + 1) k).singleton_mem p) ⟨a.1, by simp⟩).1 = _
  congr 1
  dsimp only [starCoverInterIso]
  have hface : faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k))) = {(ofLex p).1} := by
    ext y; simp [faceRows]
  have hgen : ∀ (S : Finset (Fin (n + 1))) (hS : S = Finset.univ \ {(ofLex p).1})
      (m' : ℕ) (hm' : m' = n) (hc' : S.card = m') (a' : Fin m') (ha' : a'.1 = a.1),
      ((S.orderIsoOfFin hc') a').1 = (ofLex p).1.succAbove a := by
    rintro S rfl m' rfl hc' a' ha'
    have : a' = a := Fin.ext ha'; subst this
    exact orderIso_compl_singleton_apply (ofLex p).1 hc' a'
  exact hgen (Finset.univ \ faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k))))
    (by rw [hface]) _ (by simp) _ ⟨a.1, by simp⟩ rfl

/-- Composing the inverse of `starCoverMemberHomotopyEquiv k n p` with the open inclusion
`U'_p ↪ F_{n+1}(Γ_k)` is literally `(starConfigFIOrderedSpace k).map (insertAt n p.1 p.2)`. -/
theorem starCoverMemberHomotopyEquiv_inv_comp_incl (k n : ℕ) (p : Lex (Fin (n + 1) × Fin k)) :
    (ContinuousMap.subtypeVal ((starConfigOpenCover k n p : Opens (starConfigTop k (n + 1))) :
        Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))))).comp
      (starCoverMemberHomotopyEquiv k n p).invFun =
      (starConfigFIOrderedSpace k).map (FIOrderedHom.insertAt n (ofLex p).1 (ofLex p).2) := by
  refine ContinuousMap.ext fun y ↦ ?_
  let i := (ofLex p).1; let j := (ofLex p).2
  change ((ContinuousMap.subtypeVal ((starConfigOpenCover k n p : Opens (starConfigTop k (n + 1))) :
      Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))))).comp
    (starCoverMemberHomotopyEquiv k n p).invFun) y =
    ((starConfigFIOrderedSpace k).map (FIOrderedHom.insertAt n i j) y :
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1)))
  rw [starConfigFIOrderedSpace_map_insertAt]
  apply OrderedConfigurationSpace.ext; intro a
  have hlhs : (((ContinuousMap.subtypeVal
        ((starConfigOpenCover k n p : Opens (starConfigTop k (n + 1))) :
          Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))))).comp
        (starCoverMemberHomotopyEquiv k n p).invFun) y) a =
      starCoverInterIotaPt k n {p} ((chessboardComplexLex (n + 1) k).singleton_mem p)
        ((OrderedConfigurationSpace.reindexHomeomorph
          (finCongr (by simp : n + 1 - ({p} : Finset (Lex (Fin (n + 1) × Fin k))).card =
            n)).symm).symm y) a := rfl
  rw [hlhs, OrderedConfigurationSpace.reindexHomeomorph_symm, Equiv.symm_symm]
  have hfaceR : faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k))) = {i} := by
    ext x; simp [faceRows, i]
  have hfaceC : faceCols ({p} : Finset (Lex (Fin (n + 1) × Fin k))) = {j} := by
    ext x; simp [faceCols, j]
  have hcard1 : n + 1 - ({p} : Finset (Lex (Fin (n + 1) × Fin k))).card = n := by simp
  have hR_a : a ∈ faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k))) ↔ a = i := by
    rw [hfaceR, Finset.mem_singleton]
  rw [OrderedConfigurationSpace.perm_smul_apply]
  by_cases hai : a = i
  · have haR : a ∈ faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k))) := hR_a.mpr hai
    have hinv_a : (insertAtPerm i)⁻¹ a = Fin.last n := by
      rw [hai]; exact (insertAtPerm i).symm_apply_eq.mpr (insertAtPerm_last i).symm
    rw [hinv_a, starConfigInsert_last]
    have hp_eq : toLex (i, j) = p := ofLex.injective (Prod.ext rfl rfl)
    have hcol : (face_unique_col ((chessboardComplexLex (n + 1) k).singleton_mem p) haR).choose =
        j :=
      (face_unique_col ((chessboardComplexLex (n + 1) k).singleton_mem p) haR).unique
        (face_unique_col ((chessboardComplexLex (n + 1) k).singleton_mem p) haR).choose_spec.1
        (by rw [hai, hp_eq]; simp)
    simp only [starCoverInterIotaPt, haR, ↓reduceDIte, hcol]
  · have haR : a ∉ faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k))) := fun h ↦ hai (hR_a.mp h)
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hai
    have hinv_r : (insertAtPerm i)⁻¹ (i.succAbove r) = r.castSucc :=
      (insertAtPerm i).symm_apply_eq.mpr (insertAtPerm_castSucc i r).symm
    rw [hinv_r, starConfigInsert_castSucc]
    simp only [starCoverInterIotaPt, haR, ↓reduceDIte, hfaceC, starScaleOnRays_singleton]; congr 1
    have h_e : ∀ (hcard : (Finset.univ \ faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k)))).card =
          n + 1 - ({p} : Finset (Lex (Fin (n + 1) × Fin k))).card),
        (((Finset.univ \ faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k)))).orderIsoOfFin
          hcard).symm ⟨i.succAbove r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haR⟩⟩).1 = r.1 := by
      intro hcard
      let e₀ := (Finset.univ \ faceRows ({p} : Finset (Lex (Fin (n + 1) × Fin k)))).orderIsoOfFin
        hcard
      have hsuff : (e₀ ⟨r.1, by rw [hcard1]; exact r.2⟩).1 = i.succAbove r := by
        have hgen : ∀ (S : Finset (Fin (n + 1))) (hS : S = Finset.univ \ {i})
            (m' : ℕ) (hm' : m' = n) (hc' : S.card = m') (r' : Fin m') (hr' : r'.1 = r.1),
            ((S.orderIsoOfFin hc') r').1 = i.succAbove r := by
          rintro S rfl m' rfl hc' r' hr'
          have : r' = r := Fin.ext hr'; subst this; exact orderIso_compl_singleton_apply i hc' r'
        exact hgen _ (by rw [hfaceR]) _ hcard1 hcard ⟨r.1, by rw [hcard1]; exact r.2⟩ rfl
      have he_eq : e₀.symm ⟨i.succAbove r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haR⟩⟩ =
          ⟨r.1, by rw [hcard1]; exact r.2⟩ := e₀.symm_apply_eq.mpr (Subtype.ext hsuff.symm)
      rw [he_eq]
    simp only [OrderedConfigurationSpace.reindexHomeomorph_apply,
      OrderedConfigurationSpace.reindex_apply, finCongr_apply]
    congr 1; apply Fin.ext
    simpa [starCoverInterIso] using
      h_e (card_compl_faceRows ((chessboardComplexLex (n + 1) k).singleton_mem p))

/-- Homotopy equivalence between `U'_{p₁} ⊓ U'_{p₂}` (`p₁ < p₂`, `i₁ ≠ i₂`, `j₁ ≠ j₂`) and
`F_n(Γ_k)` when covering `F_{n+2}(Γ_k)`. -/
def starCoverPairHomotopyEquiv (k n : ℕ) {p₁ p₂ : Lex (Fin (n + 2) × Fin k)}
    (hp : p₁ < p₂) (hi : (ofLex p₁).1 ≠ (ofLex p₂).1) (hj : (ofLex p₁).2 ≠ (ofLex p₂).2) :
    ↥(starConfigOpenCover k (n + 1) p₁ ⊓ starConfigOpenCover k (n + 1) p₂) ≃ₕ
      OrderedConfigurationSpace (StarGraphSpace k) (Fin n) :=
  have hmem : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))) ∈ chessboardComplexLex (n + 2) k := by
    rw [chessboardComplexLex_def, mem_relabelEquiv_iff]
    have himg : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))).map toLex.symm.toEmbedding =
        {ofLex p₁, ofLex p₂} := by ext x; simp
    rw [himg, pair_mem_chessboardComplex_iff]; exact Or.inr ⟨hi, hj⟩
  have hinf : ((({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))).inf
      (starConfigOpenCover k (n + 1)) : Opens (starConfigTop k (n + 2))) :
        Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 2)))) =
      ((starConfigOpenCover k (n + 1) p₁ ⊓ starConfigOpenCover k (n + 1) p₂ :
        Opens (starConfigTop k (n + 2))) :
        Set (OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 2)))) := by
    rw [Finset.inf_insert, Finset.inf_singleton]
  (Homeomorph.setCongr hinf.symm :
      ↥(starConfigOpenCover k (n + 1) p₁ ⊓ starConfigOpenCover k (n + 1) p₂) ≃ₜ
      ↥(({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))).inf
        (starConfigOpenCover k (n + 1)))).toHomotopyEquiv.trans
    ((starCoverInterHomotopyEquiv k (n + 1) {p₁, p₂} hmem).trans
      (OrderedConfigurationSpace.reindexHomeomorph
        (finCongr (by rw [Finset.card_pair hp.ne]; omega)).symm).toHomotopyEquiv)

private lemma starCoverPairHomotopyEquiv_inv_val (k n : ℕ) {p₁ p₂ : Lex (Fin (n + 2) × Fin k)}
    (hp : p₁ < p₂) (hi : (ofLex p₁).1 ≠ (ofLex p₂).1) (hj : (ofLex p₁).2 ≠ (ofLex p₂).2)
    (hmem : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))) ∈ chessboardComplexLex (n + 2) k)
    (z : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    ((starCoverPairHomotopyEquiv k n hp hi hj).invFun z).1 =
      ((starCoverInterHomotopyEquiv k (n + 1) {p₁, p₂} hmem).invFun
        (OrderedConfigurationSpace.reindexHomeomorph
          (finCongr (by rw [Finset.card_pair hp.ne]; omega)) z)).1 := by
  have h1 : ((starCoverPairHomotopyEquiv k n hp hi hj).invFun z).1 =
      ((starCoverInterHomotopyEquiv k (n + 1) {p₁, p₂} hmem).invFun
        ((OrderedConfigurationSpace.reindexHomeomorph
          (finCongr (by rw [Finset.card_pair hp.ne]; omega)).symm).symm z)).1 := rfl
  rw [h1, OrderedConfigurationSpace.reindexHomeomorph_symm, Equiv.symm_symm]

private def starCoverPairSidePt (k n : ℕ) (jₐ : Fin k)
    (F_rhs : C(OrderedConfigurationSpace (StarGraphSpace k) (Fin n),
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))))
    (t : unitInterval) (z : OrderedConfigurationSpace (StarGraphSpace k) (Fin n))
    (a : Fin (n + 1)) : StarGraphSpace k :=
  starScaleOnRays k {jₐ} (1 - (t : ℝ) / 5) (by linarith [t.2.2]) (by linarith [t.2.1]) (F_rhs z a)

private lemma starCoverPair_side_homotopic (k n : ℕ) {pₐ p_b : Lex (Fin (n + 2) × Fin k)}
    (hne : pₐ ≠ p_b) (hi : (ofLex pₐ).1 ≠ (ofLex p_b).1) (hj : (ofLex pₐ).2 ≠ (ofLex p_b).2)
    (hmem : ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k))) ∈ chessboardComplexLex (n + 2) k)
    (f : C(OrderedConfigurationSpace (StarGraphSpace k) (Fin n),
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))))
    (hf : ∀ z (a : Fin (n + 1)), f z a =
      ((starCoverInterHomotopyEquiv k (n + 1) {pₐ, p_b} hmem).invFun
        (OrderedConfigurationSpace.reindexHomeomorph
          (finCongr (by rw [Finset.card_pair hne]; omega)) z)).1
          ((ofLex pₐ).1.succAbove a)) :
    ContinuousMap.Homotopic f ((starConfigFIOrderedSpace k).map
      (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre hi.symm) (ofLex p_b).2)) := by
  let iₐ := (ofLex pₐ).1; let jₐ := (ofLex pₐ).2
  let i_b := (ofLex p_b).1; let j_b := (ofLex p_b).2
  let q := FIOrderedHom.succAbovePre hi.symm
  have hq : iₐ.succAbove q = i_b := FIOrderedHom.succAbove_succAbovePre hi.symm
  have hfaceR : faceRows ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k))) = {iₐ, i_b} := by
    ext x; simp [faceRows, iₐ, i_b]
  have hfaceC : faceCols ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k))) = {jₐ, j_b} := by
    ext x; simp [faceCols, jₐ, j_b]
  have hcard2 : n + 1 + 1 - ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k))).card = n := by
    rw [Finset.card_pair hne]; omega
  let ePair := starCoverInterIso {pₐ, p_b} hmem
  have hePair_eq : ∀ (r : Fin n) (hqr : iₐ.succAbove (q.succAbove r) ∉
      faceRows ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k)))),
      (ePair.symm ⟨iₐ.succAbove (q.succAbove r),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqr⟩⟩).1 = r.1 := fun r hqr ↦ by
    let f₁ : Fin n → Fin (n + 2) := fun t ↦ iₐ.succAbove (q.succAbove t)
    have hf₁ : StrictMono f₁ := (Fin.strictMono_succAbove iₐ).comp (Fin.strictMono_succAbove q)
    let f₂ : Fin n → Fin (n + 2) := fun t ↦ (ePair ⟨t.1, by rw [hcard2]; exact t.2⟩).1
    have hf₂ : StrictMono f₂ := fun _ _ hab ↦ ePair.strictMono hab
    have hr : Set.range f₁ = Set.range f₂ := by
      ext x; simp only [Set.mem_range]
      constructor
      · rintro ⟨t, rfl⟩
        have hne1 : iₐ.succAbove (q.succAbove t) ≠ iₐ := Fin.succAbove_ne iₐ _
        have hne2 : iₐ.succAbove (q.succAbove t) ≠ i_b := by
          rw [← hq]; exact fun h ↦ Fin.succAbove_ne q t (Fin.succAbove_right_injective h)
        have hmem_sd : iₐ.succAbove (q.succAbove t) ∈
            Finset.univ \ faceRows ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k))) := by
          rw [hfaceR, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Finset.mem_univ _, hne1, hne2⟩
        let t' := ePair.symm ⟨iₐ.succAbove (q.succAbove t), hmem_sd⟩
        exact ⟨⟨t'.1, Nat.lt_of_lt_of_eq t'.2 hcard2⟩,
          congrArg Subtype.val (ePair.apply_symm_apply _)⟩
      · rintro ⟨t, rfl⟩
        have hm2 : (ePair ⟨t.1, by rw [hcard2]; exact t.2⟩).1 ∉
            ({iₐ, i_b} : Finset (Fin (n + 2))) := by
          rw [← hfaceR]; exact (Finset.mem_sdiff.mp (ePair ⟨t.1, by rw [hcard2]; exact t.2⟩).2).2
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hm2
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hm2.1
        have haq : a ≠ q := fun heq ↦ hm2.2 (by rw [← ha, heq, hq])
        obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq haq
        exact ⟨s, show iₐ.succAbove (q.succAbove s) =
          (ePair ⟨t.1, by rw [hcard2]; exact t.2⟩).1 by rw [hs, ha]⟩
    have hval : (ePair ⟨r.1, by rw [hcard2]; exact r.2⟩).1 = iₐ.succAbove (q.succAbove r) :=
      (congrArg (· r) ((hf₁.range_inj_of_wellFoundedLT hf₂).mp hr)).symm
    have heq : ePair.symm ⟨iₐ.succAbove (q.succAbove r),
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqr⟩⟩ = ⟨r.1, by rw [hcard2]; exact r.2⟩ :=
      ePair.symm_apply_eq.mpr (Subtype.ext hval.symm)
    rw [heq]
  let F_rhs : C(OrderedConfigurationSpace (StarGraphSpace k) (Fin n),
      OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 1))) :=
    (starConfigFIOrderedSpace k).map (FIOrderedHom.insertAt n q j_b)
  have hF_rhs_eq : ∀ z, F_rhs z = insertAtPerm q • starConfigInsert k n j_b z := fun z ↦
    starConfigFIOrderedSpace_map_insertAt k n q j_b z
  refine ⟨ContinuousMap.Homotopy.symm
    { toFun := fun tz ↦
        ⟨starCoverPairSidePt k n jₐ F_rhs tz.1 tz.2,
          fun _ _ h ↦ (F_rhs tz.2).injective (starScaleOnRays_injective {jₐ}
            (by linarith [tz.1.2.2]) (by linarith [tz.1.2.1]) h)⟩
      continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun a ↦
        continuous_starScaleOnRays_param {jₐ} (fun z ↦ F_rhs z a)
          ((OrderedConfigurationSpace.continuous_eval a).comp F_rhs.continuous)
      map_zero_left := fun z ↦ OrderedConfigurationSpace.ext fun a ↦ by
        change starCoverPairSidePt k n jₐ F_rhs 0 z a = F_rhs z a
        dsimp only [starCoverPairSidePt]; apply Subtype.ext; ext u; cases u <;> simp
      map_one_left := fun z ↦ OrderedConfigurationSpace.ext fun a ↦ by
        change starCoverPairSidePt k n jₐ F_rhs 1 z a = f z a
        have hsc : starCoverPairSidePt k n jₐ F_rhs 1 z a = starScaleRay k jₐ (F_rhs z a) := by
          dsimp only [starCoverPairSidePt]; apply Subtype.ext; ext u; cases u with
          | none => simp only [starScaleOnRays_val_none, starScaleRay_val_none,
              Finset.sum_singleton, Set.Icc.coe_one]; ring
          | some l =>
            simp only [starScaleOnRays_val_some, Set.Icc.coe_one, Finset.mem_singleton]
            by_cases hlj : l = jₐ
            · subst hlj; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, starScaleRay_val_some_self]
              ring
            · rw [ite_eq_right_iff.mpr fun h ↦ (hlj h).elim, starScaleRay_val_some_of_ne hlj]
        rw [hsc, hf z a]
        by_cases haq : a = q
        · have hinv_q : (insertAtPerm q)⁻¹ q = Fin.last n :=
            (insertAtPerm q).symm_apply_eq.mpr (insertAtPerm_last q).symm
          have hrhs : F_rhs z a = starLeaf k j_b := by
            rw [hF_rhs_eq z, haq, OrderedConfigurationSpace.perm_smul_apply, hinv_q,
              starConfigInsert_last]
          rw [hrhs, starScaleRay_starLeaf_of_ne hj.symm]
          have ha2 : iₐ.succAbove a ∈
              faceRows ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k))) := by
            rw [haq, hq, hfaceR]; simp
          have hpb_eq : toLex (i_b, j_b) = p_b := ofLex.injective (Prod.ext rfl rfl)
          have hcol2 : (face_unique_col hmem ha2).choose = j_b :=
            (face_unique_col hmem ha2).unique (face_unique_col hmem ha2).choose_spec.1
              (by rw [haq, hq, hpb_eq]; simp)
          change starLeaf k j_b = starCoverInterIotaPt k (n + 1) {pₐ, p_b} hmem _ (iₐ.succAbove a)
          simp only [starCoverInterIotaPt, ha2, ↓reduceDIte, hcol2]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq haq
          have hinv_qr : (insertAtPerm q)⁻¹ (q.succAbove r) = r.castSucc :=
            (insertAtPerm q).symm_apply_eq.mpr (insertAtPerm_castSucc q r).symm
          have hrhs : F_rhs z (q.succAbove r) = starScaleRay k j_b (z r) := by
            rw [hF_rhs_eq z, OrderedConfigurationSpace.perm_smul_apply, hinv_qr,
              starConfigInsert_castSucc]
          rw [hrhs]
          have ha_not : iₐ.succAbove (q.succAbove r) ∉
              faceRows ({pₐ, p_b} : Finset (Lex (Fin (n + 2) × Fin k))) := by
            rw [hfaceR, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨Fin.succAbove_ne iₐ _, ?_⟩
            rw [← hq]; exact fun h ↦ Fin.succAbove_ne q r (Fin.succAbove_right_injective h)
          change starScaleRay k jₐ (starScaleRay k j_b (z r)) =
            starCoverInterIotaPt k (n + 1) {pₐ, p_b} hmem
              (OrderedConfigurationSpace.reindexHomeomorph (finCongr hcard2) z)
              (iₐ.succAbove (q.succAbove r))
          simp only [starCoverInterIotaPt, ha_not, ↓reduceDIte,
            OrderedConfigurationSpace.reindexHomeomorph_apply,
            OrderedConfigurationSpace.reindex_apply, finCongr_apply]
          have hzr : z (Fin.cast hcard2
              ((starCoverInterIso {pₐ, p_b} hmem).symm ⟨iₐ.succAbove (q.succAbove r),
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_not⟩⟩)) = z r := by
            congr 1; apply Fin.ext; simpa [ePair] using hePair_eq r ha_not
          rw [hzr, hfaceC]
          have hcomm := starScaleOnRays_comp_starScaleRay (C := {j_b})
            (by simpa using hj : jₐ ∉ ({j_b} : Finset (Fin k))) (z r)
          rw [← starScaleOnRays_singleton j_b (z r), hcomm] }⟩

/-- Homotopy compatibility of the left pairwise inclusion `U'_{p₁} ⊓ U'_{p₂} ↪ U'_{p₁}` with
`insertAt n (succAbovePre hi.symm) j₂` on `F_n(Γ_k) → F_{n+1}(Γ_k)`. -/
theorem starCoverPair_left_homotopic (k n : ℕ) {p₁ p₂ : Lex (Fin (n + 2) × Fin k)}
    (hp : p₁ < p₂) (hi : (ofLex p₁).1 ≠ (ofLex p₂).1) (hj : (ofLex p₁).2 ≠ (ofLex p₂).2) :
    ContinuousMap.Homotopic
      ((starCoverMemberHomotopyEquiv k (n + 1) p₁).toFun.comp
        ((ContinuousMap.mk (fun x ↦ ⟨x.1, x.2.1⟩)
          (Continuous.subtype_mk continuous_subtype_val _)).comp
          (starCoverPairHomotopyEquiv k n hp hi hj).invFun))
      ((starConfigFIOrderedSpace k).map
        (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre hi.symm) (ofLex p₂).2)) := by
  have hmem : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))) ∈ chessboardComplexLex (n + 2) k := by
    rw [chessboardComplexLex_def, mem_relabelEquiv_iff]
    have himg : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))).map toLex.symm.toEmbedding =
        {ofLex p₁, ofLex p₂} := by ext x; simp
    rw [himg, pair_mem_chessboardComplex_iff]; exact Or.inr ⟨hi, hj⟩
  refine starCoverPair_side_homotopic k n hp.ne hi hj hmem _ fun z a ↦ ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    starCoverMemberHomotopyEquiv_toFun_apply]
  exact congrArg (fun c : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 2)) ↦
    c ((ofLex p₁).1.succAbove a)) (starCoverPairHomotopyEquiv_inv_val k n hp hi hj hmem z)

/-- Homotopy compatibility of the right pairwise inclusion `U'_{p₁} ⊓ U'_{p₂} ↪ U'_{p₂}` with
`insertAt n (succAbovePre hi) j₁` on `F_n(Γ_k) → F_{n+1}(Γ_k)`. -/
theorem starCoverPair_right_homotopic (k n : ℕ) {p₁ p₂ : Lex (Fin (n + 2) × Fin k)}
    (hp : p₁ < p₂) (hi : (ofLex p₁).1 ≠ (ofLex p₂).1) (hj : (ofLex p₁).2 ≠ (ofLex p₂).2) :
    ContinuousMap.Homotopic
      ((starCoverMemberHomotopyEquiv k (n + 1) p₂).toFun.comp
        ((ContinuousMap.mk (fun x ↦ ⟨x.1, x.2.2⟩)
          (Continuous.subtype_mk continuous_subtype_val _)).comp
          (starCoverPairHomotopyEquiv k n hp hi hj).invFun))
      ((starConfigFIOrderedSpace k).map
        (FIOrderedHom.insertAt n (FIOrderedHom.succAbovePre hi) (ofLex p₁).2)) := by
  have hmem : ({p₂, p₁} : Finset (Lex (Fin (n + 2) × Fin k))) ∈ chessboardComplexLex (n + 2) k := by
    rw [chessboardComplexLex_def, mem_relabelEquiv_iff]
    have himg : ({p₂, p₁} : Finset (Lex (Fin (n + 2) × Fin k))).map toLex.symm.toEmbedding =
        {ofLex p₂, ofLex p₁} := by ext x; simp
    rw [himg, pair_mem_chessboardComplex_iff]; exact Or.inr ⟨hi.symm, hj.symm⟩
  have hmem' : ({p₁, p₂} : Finset (Lex (Fin (n + 2) × Fin k))) ∈ chessboardComplexLex (n + 2) k :=
    (Finset.pair_comm p₂ p₁) ▸ hmem
  refine starCoverPair_side_homotopic k n hp.ne.symm hi.symm hj.symm hmem _ fun z a ↦ ?_
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    starCoverMemberHomotopyEquiv_toFun_apply]
  have hval := congrArg (fun c : OrderedConfigurationSpace (StarGraphSpace k) (Fin (n + 2)) ↦
    c ((ofLex p₂).1.succAbove a)) (starCoverPairHomotopyEquiv_inv_val k n hp hi hj hmem' z)
  refine hval.trans ?_
  have hgen : ∀ (s₁ s₂ : Finset (Lex (Fin (n + 2) × Fin k))) (hs : s₁ = s₂)
      (hm1 : s₁ ∈ chessboardComplexLex (n + 2) k) (hm2 : s₂ ∈ chessboardComplexLex (n + 2) k)
      (hc1 : n + 1 + 1 - s₁.card = n) (hc2 : n + 1 + 1 - s₂.card = n)
      (w : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)),
      ((starCoverInterHomotopyEquiv k (n + 1) s₁ hm1).invFun
        (OrderedConfigurationSpace.reindexHomeomorph (finCongr hc1) w)).1
          ((ofLex p₂).1.succAbove a) =
      ((starCoverInterHomotopyEquiv k (n + 1) s₂ hm2).invFun
        (OrderedConfigurationSpace.reindexHomeomorph (finCongr hc2) w)).1
          ((ofLex p₂).1.succAbove a) := by rintro s₁ _ rfl _ _ _ _ _; rfl
  exact hgen {p₁, p₂} {p₂, p₁} (Finset.pair_comm p₁ p₂) hmem' hmem
    (by rw [Finset.card_pair hp.ne]; omega) (by rw [Finset.card_pair hp.ne.symm]; omega) z

end CoverHomotopy

end StarGraphConfig

end Papers.arxiv_2401_13821
