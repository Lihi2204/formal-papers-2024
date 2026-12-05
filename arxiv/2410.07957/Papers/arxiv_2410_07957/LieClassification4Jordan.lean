module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v1,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.LieClassification4Pairwise

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Jordan Basis Helpers and Non-Existence of Four-Dimensional Perfect Complex Lie Algebras

Shared four-dimensional basis, subspace, and three-dimensional Jordan normal form helpers for the
classification of four-dimensional complex Lie algebras, together with the proof that no
four-dimensional complex Lie algebra is perfect ($\dim_{\mathbb{C}} [L, L] \neq 4$), formalized
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».basisOfLinearIndependentFour`: constructs a `Fin 4` basis of a
  four-dimensional complex vector space from four linearly independent vectors.
* `Papers.«arxiv-2410.07957».exists_jordan_basis_three`: constructs a Jordan basis of a
  three-dimensional complex vector space for any linear endomorphism.
* `Papers.«arxiv-2410.07957».finrank_derivedOne_ne_four`: no four-dimensional complex Lie algebra
  satisfies $\dim_{\mathbb{C}} [L, L] = 4$.

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the $\mathcal{A}_{01}$ case via Burde and Steinhoff 1999,
  Lemma 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_07957

/-! ### Part A: Shared Subspace, Basis, and Jordan Helpers -/

section LinearHelpers

/-- Every subspace `S` of a complex vector space `V` with `Module.finrank ℂ S < Module.finrank ℂ V`
misses at least one vector. -/
theorem exists_vector_not_mem_of_finrank_lt {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (hlt : Module.finrank ℂ S < Module.finrank ℂ V) : ∃ x : V, x ∉ S := by
  by_contra hall
  push Not at hall
  have htop : S = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
  rw [htop, finrank_top] at hlt
  exact lt_irrefl _ hlt

private lemma linearIndependent_append_of_not_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {v : Fin n → V} (hli : LinearIndependent ℂ v) {x : V}
    (hx : x ∉ Submodule.span ℂ (Set.range v)) :
    LinearIndependent ℂ (Fin.cons x v) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hxmem : x ∈ Submodule.span ℂ (Set.range v) := by
      have h1 : x = ∑ i : Fin n, (-(c 0)⁻¹ * c i.succ) • v i := by
        have hsum : c 0 • x + ∑ i : Fin n, c i.succ • v i = 0 := by
          simpa [Fin.sum_univ_succ] using hc
        have h2 : c 0 • x = -(∑ i : Fin n, c i.succ • v i) := eq_neg_of_add_eq_zero_left hsum
        calc x = (c 0)⁻¹ • (c 0 • x) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (c 0)⁻¹ • (-(∑ i : Fin n, c i.succ • v i)) := by rw [h2]
          _ = ∑ i : Fin n, (-(c 0)⁻¹ * c i.succ) • v i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, neg_mul, neg_smul]
      rw [h1]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hx hxmem
  have htail : ∑ i : Fin n, c i.succ • v i = 0 := by
    simpa [Fin.sum_univ_succ, hc0] using hc
  have hctail := Fintype.linearIndependent_iff.mp hli (fun i ↦ c i.succ) htail
  intro i; refine Fin.cases hc0 hctail i

/-- Prepending a vector outside the span of three linearly independent vectors yields four
linearly independent vectors. -/
theorem linearIndependent_four_of_three_and_not_mem {V : Type*} [AddCommGroup V]
    [Module ℂ V] {x v₁ v₂ v₃ : V} (hli : LinearIndependent ℂ ![v₁, v₂, v₃])
    (hx : x ∉ Submodule.span ℂ ({v₁, v₂, v₃} : Set V)) :
    LinearIndependent ℂ ![x, v₁, v₂, v₃] := by
  have hr : Set.range ![v₁, v₂, v₃] = ({v₁, v₂, v₃} : Set V) := by
    ext y; simp; tauto
  have hcons := linearIndependent_append_of_not_mem hli (hr ▸ hx)
  convert hcons using 1
  ext i; fin_cases i <;> rfl

/-- Appending a vector outside the span of three linearly independent vectors yields four
linearly independent vectors. -/
theorem linearIndependent_four_snoc_of_three_and_not_mem {V : Type*} [AddCommGroup V]
    [Module ℂ V] {v₁ v₂ v₃ x : V} (hli : LinearIndependent ℂ ![v₁, v₂, v₃])
    (hx : x ∉ Submodule.span ℂ ({v₁, v₂, v₃} : Set V)) :
    LinearIndependent ℂ ![v₁, v₂, v₃, x] := by
  have h4 := linearIndependent_four_of_three_and_not_mem hli hx
  rw [Fintype.linearIndependent_iff] at h4 ⊢
  intro c hc
  rw [Fin.sum_univ_four] at hc
  change c 0 • v₁ + c 1 • v₂ + c 2 • v₃ + c 3 • x = 0 at hc
  have h0 := h4 ![c 3, c 0, c 1, c 2] (by
    rw [Fin.sum_univ_four]
    change c 3 • x + c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0
    rw [← hc]; abel)
  intro i; fin_cases i
  · exact h0 1
  · exact h0 2
  · exact h0 3
  · exact h0 0

/-- Construct a `Fin 4` basis of a four-dimensional complex vector space from four linearly
independent vectors. -/
noncomputable def basisOfLinearIndependentFour {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hdim : Module.finrank ℂ V = 4) {v₁ v₂ v₃ v₄ : V}
    (hli : LinearIndependent ℂ ![v₁, v₂, v₃, v₄]) :
    Module.Basis (Fin 4) ℂ V :=
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])).ge

/-- Unapplied definitional equation for `basisOfLinearIndependentFour`. -/
theorem basisOfLinearIndependentFour_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hdim : Module.finrank ℂ V = 4) {v₁ v₂ v₃ v₄ : V}
    (hli : LinearIndependent ℂ ![v₁, v₂, v₃, v₄]) :
    basisOfLinearIndependentFour hdim hli =
      Module.Basis.mk hli (by
        have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
        exact (Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])).ge) := by
  rfl

/-- Evaluating `basisOfLinearIndependentFour` at `i : Fin 4` returns `![v₁, v₂, v₃, v₄] i`. -/
@[simp]
theorem basisOfLinearIndependentFour_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hdim : Module.finrank ℂ V = 4) {v₁ v₂ v₃ v₄ : V}
    (hli : LinearIndependent ℂ ![v₁, v₂, v₃, v₄]) (i : Fin 4) :
    basisOfLinearIndependentFour hdim hli i = ![v₁, v₂, v₃, v₄] i := by
  simp [basisOfLinearIndependentFour]

/-- Three linearly independent vectors inside a three-dimensional subspace span that subspace. -/
theorem span_three_eq_of_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {S : Submodule ℂ V} (hS : Module.finrank ℂ S = 3)
    {v₁ v₂ v₃ : V} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hv₃ : v₃ ∈ S)
    (hli : LinearIndependent ℂ ![v₁, v₂, v₃]) :
    Submodule.span ℂ ({v₁, v₂, v₃} : Set V) = S := by
  have hle : Submodule.span ℂ ({v₁, v₂, v₃} : Set V) ≤ S := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hv₁, hv₂, hv₃]
  have hfin : Module.finrank ℂ (Submodule.span ℂ ({v₁, v₂, v₃} : Set V)) = 3 := by
    rw [show ({v₁, v₂, v₃} : Set V) = Set.range ![v₁, v₂, v₃] by ext x; simp; tauto,
      finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- Scaling a vector outside a subspace `S` by a nonzero scalar and translating by an element of
`S` stays outside `S`. -/
theorem not_mem_smul_add_of_not_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} {x d : V} (hx : x ∉ S) {c : ℂ} (hc : c ≠ 0) (hd : d ∈ S) :
    c • x + d ∉ S := fun hmem ↦ by
  have hcx : c • x ∈ S := by
    have hsub := S.sub_mem hmem hd
    rwa [add_sub_cancel_right] at hsub
  have hx' : x ∈ S := by
    have hsm := S.smul_mem c⁻¹ hcx
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsm
  exact hx hx'

/-- Mapping the standard basis `(e₁, e₂, e₃)` of `CoordLie3` along a linear equivalence into the
derived ideal `[L, L]` produces three linearly independent vectors in `L`. -/
theorem coordLie3_mapped_linearIndependent {c₁₂ c₁₃ c₂₃ : ℂ × ℂ × ℂ}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (eD : CoordLie3 c₁₂ c₁₃ c₂₃ ≃ₗ[ℂ] LieAlgebra.derivedSeries ℂ L 1) :
    LinearIndependent ℂ
      ![(eD CoordLie3.e₁ : L), (eD CoordLie3.e₂ : L), (eD CoordLie3.e₃ : L)] := by
  have hcomp : ![(eD CoordLie3.e₁ : L), (eD CoordLie3.e₂ : L), (eD CoordLie3.e₃ : L)] =
      (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L).subtype ∘
        eD ∘ ![CoordLie3.e₁, CoordLie3.e₂, CoordLie3.e₃] := by
    ext i; fin_cases i <;> rfl
  rw [hcomp]
  have hli0 : LinearIndependent ℂ
      ![(CoordLie3.e₁ : CoordLie3 c₁₂ c₁₃ c₂₃), CoordLie3.e₂, CoordLie3.e₃] := by
    convert (CoordLie3.basis (c₁₂ := c₁₂) (c₁₃ := c₁₃) (c₂₃ := c₂₃)).linearIndependent
    funext i; fin_cases i <;> simp
  exact (hli0.map' eD.toLinearMap eD.ker).map'
    (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L).subtype (Submodule.ker_subtype _)

/-- Every endomorphism of a three-dimensional complex vector space admits a Jordan basis in one of
three forms: diagonal, one $2 \times 2$ Jordan block plus a $1 \times 1$ block, or a single
$3 \times 3$ Jordan block. -/
theorem exists_jordan_basis_three {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 3) (T : Module.End ℂ V) :
    (∃ (lam₁ lam₂ lam₃ : ℂ) (u₁ u₂ u₃ : V), LinearIndependent ℂ ![u₁, u₂, u₃] ∧
      T u₁ = lam₁ • u₁ ∧ T u₂ = lam₂ • u₂ ∧ T u₃ = lam₃ • u₃) ∨
    (∃ (lam₁ lam₂ : ℂ) (u₁ u₂ u₃ : V), LinearIndependent ℂ ![u₁, u₂, u₃] ∧
      T u₁ = lam₁ • u₁ ∧ T u₂ = u₁ + lam₁ • u₂ ∧ T u₃ = lam₂ • u₃) ∨
    (∃ (μ : ℂ) (u₁ u₂ u₃ : V), LinearIndependent ℂ ![u₁, u₂, u₃] ∧
      T u₁ = μ • u₁ ∧ T u₂ = u₁ + μ • u₂ ∧ T u₃ = u₂ + μ • u₃) := by
  classical
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hsup : ⨆ μ : ℂ, T.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top T
  have hind : iSupIndep T.maxGenEigenspace := Module.End.independent_maxGenEigenspace T
  have hfin_set : (Set.Finite {μ : ℂ | T.HasEigenvalue μ}) := Module.End.finite_hasEigenvalue T
  let S : Finset ℂ := hfin_set.toFinset
  have hsupS : (⨆ μ ∈ S, T.maxGenEigenspace μ) = ⊤ := by
    rw [eq_top_iff, ← hsup]; refine iSup_le fun μ ↦ ?_
    by_cases hμ : T.HasEigenvalue μ
    · exact le_iSup₂_of_le μ (hfin_set.mem_toFinset.mpr hμ) le_rfl
    · have hbot : T.maxGenEigenspace μ = ⊥ := by
        rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, hV]
        by_contra hne
        exact hμ ((Module.End.hasGenEigenvalue_iff_hasEigenvalue (by omega)).mp hne)
      rw [hbot]; exact bot_le
  have hindS : iSupIndep (fun μ : S ↦ T.maxGenEigenspace μ.1) :=
    hind.comp Subtype.val_injective
  have hsum_fin : ∑ μ ∈ S, Module.finrank ℂ (T.maxGenEigenspace μ) = 3 := by
    have h1 := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindS
    have htopS : (⨆ μ : S, T.maxGenEigenspace μ.1) = ⊤ := by
      simpa [iSup_subtype] using hsupS
    rw [htopS, finrank_top, hV] at h1
    rw [← Finset.sum_coe_sort S (fun μ ↦ Module.finrank ℂ (T.maxGenEigenspace μ))]
    exact h1.symm
  have hpos : ∀ μ ∈ S, 0 < Module.finrank ℂ (T.maxGenEigenspace μ) := fun μ hμ ↦ by
    have heig : T.HasEigenvalue μ := hfin_set.mem_toFinset.mp hμ
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, hV]
    exact Module.End.pos_finrank_genEigenspace_of_hasEigenvalue heig (by omega)
  have hcard_le : S.card ≤ 3 := by
    have hle : ∑ _μ ∈ S, 1 ≤ ∑ μ ∈ S, Module.finrank ℂ (T.maxGenEigenspace μ) :=
      Finset.sum_le_sum fun μ hμ ↦ hpos μ hμ
    simpa [hsum_fin] using hle
  have hcard_pos : 0 < S.card := by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    exact Finset.card_pos.mpr ⟨μ, hfin_set.mem_toFinset.mpr hμ⟩
  have h2_block : ∀ (μ : ℂ) (W : Submodule ℂ V),
      W = T.maxGenEigenspace μ → Module.finrank ℂ W = 2 →
      (∃ u₁ u₂ : V, u₁ ∈ W ∧ u₂ ∈ W ∧ LinearIndependent ℂ ![u₁, u₂] ∧
        T u₁ = μ • u₁ ∧ T u₂ = μ • u₂) ∨
      (∃ u₁ u₂ : V, u₁ ∈ W ∧ u₂ ∈ W ∧ LinearIndependent ℂ ![u₁, u₂] ∧
        T u₁ = μ • u₁ ∧ T u₂ = u₁ + μ • u₂) := fun μ W hW hW2 ↦ by
    let N : Module.End ℂ V := T - μ • (1 : Module.End ℂ V)
    have hNW : ∀ x ∈ W, N x ∈ W := fun x hx ↦ by
      rw [hW, Module.End.mem_maxGenEigenspace] at hx ⊢
      obtain ⟨k, hk⟩ := hx; refine ⟨k, ?_⟩
      change (N ^ k) (N x) = 0
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hk, map_zero]
    have hN2 : ∀ x ∈ W, N (N x) = 0 := fun x hx ↦ by
      let Nres : Module.End ℂ W := N.restrict hNW
      have hnil : Nres ^ 2 = 0 := by
        have hsub : W ≤ LinearMap.ker (N ^ 2) := by
          have hnil_all : ∀ v : W, ∃ k : ℕ, (Nres ^ k) v = 0 := fun ⟨v, hv⟩ ↦ by
            rw [hW, Module.End.mem_maxGenEigenspace] at hv
            obtain ⟨k, hk⟩ := hv; refine ⟨k, Subtype.ext ?_⟩
            have hpow : ∀ n : ℕ, ((Nres ^ n) ⟨v, hv⟩ : V) = (N ^ n) v := fun n ↦ by
              induction n with
              | zero => rfl
              | succ n ih =>
                rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
                exact congr_arg N ih
            rw [hpow k]; exact hk
          by_cases hN0 : Nres = 0
          · intro y hy; rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
            have h1 : (Nres ⟨y, hy⟩ : V) = 0 := by rw [hN0]; rfl
            change N (N y) = 0; rw [show N y = 0 from h1, map_zero]
          · have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Nres) := by
              obtain ⟨v, hv⟩ : ∃ v : W, v ≠ 0 := by
                have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
                exact exists_ne 0
              have hex := hnil_all v
              let m := Nat.find hex
              have hm_spec : (Nres ^ m) v = 0 := Nat.find_spec hex
              have hm0 : m ≠ 0 := by
                intro hm; rw [hm, pow_zero, one_apply_eq_self] at hm_spec; exact hv hm_spec
              have hprev : (Nres ^ (m - 1)) v ≠ 0 := Nat.find_min hex (by omega)
              have hmem : (Nres ^ (m - 1)) v ∈ LinearMap.ker Nres := by
                rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ',
                  Nat.sub_add_cancel (by omega)]
                exact hm_spec
              have : Nontrivial (LinearMap.ker Nres) :=
                ⟨⟨⟨_, hmem⟩, 0, fun h0 ↦ hprev (congr_arg Subtype.val h0)⟩⟩
              exact Module.finrank_pos
            have hker_lt : Module.finrank ℂ (LinearMap.ker Nres) < 2 := by
              by_contra hge
              have hle_ker := Submodule.finrank_le (LinearMap.ker Nres)
              have htop : LinearMap.ker Nres = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by omega)
              apply hN0; ext w
              have hw : w ∈ LinearMap.ker Nres := htop.symm ▸ trivial
              exact congr_arg Subtype.val (LinearMap.mem_ker.mp hw)
            have hrng1 : Module.finrank ℂ (LinearMap.range Nres) = 1 := by
              have h := LinearMap.finrank_range_add_finrank_ker Nres; omega
            have hle_rk : LinearMap.range Nres ≤ LinearMap.ker Nres := by
              by_contra hnot
              obtain ⟨w, hw_rng, hw_nker⟩ :
                  ∃ w ∈ LinearMap.range Nres, w ∉ LinearMap.ker Nres :=
                IsConcreteLE.not_le_iff_exists.mp hnot
              obtain ⟨u, rfl⟩ := hw_rng
              have hdisj : Disjoint (LinearMap.range Nres) (LinearMap.ker Nres) := by
                rw [Submodule.disjoint_def]; intro z hzr hzk
                by_contra hz0
                have hsp : LinearMap.range Nres = ℂ ∙ z :=
                  (Submodule.eq_of_le_of_finrank_eq
                    ((Submodule.span_singleton_le_iff_mem z (LinearMap.range Nres)).mpr hzr)
                    (by rw [finrank_span_singleton hz0, hrng1])).symm
                have hmem' : Nres u ∈ ℂ ∙ z := hsp ▸ ⟨u, rfl⟩
                obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem'
                exact hw_nker (hc ▸ Submodule.smul_mem _ c hzk)
              have hinj : ∀ z ∈ LinearMap.range Nres, Nres z = 0 → z = 0 := fun z hzr hzk ↦
                Submodule.disjoint_def.mp hdisj z hzr hzk
              have hpow_ne : ∀ n : ℕ, (Nres ^ n) (Nres u) ≠ 0 := fun n ↦ by
                induction n with
                | zero =>
                  rw [pow_zero, one_apply_eq_self]
                  intro h0; apply hw_nker; rw [LinearMap.mem_ker, h0, map_zero]
                | succ n ih =>
                  intro h0; rw [pow_succ', mul_apply_eq_comp] at h0
                  have hmem : (Nres ^ n) (Nres u) ∈ LinearMap.range Nres := by
                    cases n with
                    | zero => exact ⟨u, rfl⟩
                    | succ m =>
                      rw [pow_succ', mul_apply_eq_comp]; exact ⟨_, rfl⟩
                  exact ih (hinj _ hmem h0)
              obtain ⟨k, hk⟩ := hnil_all (Nres u); exact hpow_ne k hk
            intro y hy; rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
            have hmem : Nres ⟨y, hy⟩ ∈ LinearMap.ker Nres := hle_rk ⟨⟨y, hy⟩, rfl⟩
            exact congr_arg Subtype.val (LinearMap.mem_ker.mp hmem)
        exact LinearMap.ext fun w ↦ by
          have : (w : V) ∈ LinearMap.ker (N ^ 2) := hsub w.2
          rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp] at this
          exact Subtype.ext this
      have h0 := congr_arg (fun f : Module.End ℂ W ↦ (f ⟨x, hx⟩ : V)) hnil
      exact h0
    by_cases hzero : ∀ x ∈ W, N x = 0
    · left
      let eW : Module.Basis (Fin 2) ℂ W := Module.finBasisOfFinrankEq ℂ W hW2
      refine ⟨(eW 0 : V), (eW 1 : V), (eW 0).2, (eW 1).2, ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]; intro c hc
        have hc' : ∑ i : Fin 2, c i • eW i = 0 := Subtype.ext (by
          simpa [Fin.sum_univ_two] using hc)
        exact Fintype.linearIndependent_iff.mp eW.linearIndependent c hc'
      · have h0 := hzero _ (eW 0).2
        simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at h0
        exact sub_eq_zero.mp h0
      · have h0 := hzero _ (eW 1).2
        simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at h0
        exact sub_eq_zero.mp h0
    · push Not at hzero; obtain ⟨u₂, hu₂W, hNu₂⟩ := hzero
      right; let u₁ := N u₂
      have hu₁W : u₁ ∈ W := hNW u₂ hu₂W
      have hTu₁ : T u₁ = μ • u₁ := by
        have h0 := hN2 u₂ hu₂W
        simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at h0
        exact sub_eq_zero.mp h0
      have hTu₂ : T u₂ = u₁ + μ • u₂ := eq_add_of_sub_eq rfl
      have hli2 : LinearIndependent ℂ ![u₁, u₂] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hNapp := congr_arg N hc
        have hNu₁ : N u₁ = 0 := hN2 u₂ hu₂W
        simp only [Fin.sum_univ_two, map_add, map_smul, map_zero, Matrix.cons_val_zero,
          Matrix.cons_val_one, hNu₁, smul_zero, zero_add] at hNapp
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hNapp).resolve_right hNu₂
        have hc0 : c 0 = 0 := by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc1,
            zero_smul, add_zero] at hc
          exact (smul_eq_zero.mp hc).resolve_right hNu₂
        intro i; fin_cases i; exacts [hc0, hc1]
      exact ⟨u₁, u₂, hu₁W, hu₂W, hli2, hTu₁, hTu₂⟩
  have hcard_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcard_cases with hcard1 | hcard2 | hcard3
  · obtain ⟨μ, hS_eq⟩ := Finset.card_eq_one.mp hcard1
    have hWtop : T.maxGenEigenspace μ = ⊤ := by simpa [hS_eq] using hsupS
    let N : Module.End ℂ V := T - μ • (1 : Module.End ℂ V)
    have hN3 : N ^ 3 = 0 := by
      ext v
      have hv : v ∈ T.maxGenEigenspace μ := hWtop.symm ▸ trivial
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, hV,
        Module.End.mem_genEigenspace] at hv
      obtain ⟨l, hl, hker⟩ := hv
      have hl3 : l ≤ 3 := by exact_mod_cast hl
      change (N ^ 3) v = 0
      rw [show (3 : ℕ) = (3 - l) + l by omega, pow_add, mul_apply_eq_comp,
        LinearMap.mem_ker.mp hker, map_zero]
    by_cases hN2_zero : N ^ 2 = 0
    · by_cases hN1_zero : N = 0
      · left
        let bV := Module.finBasisOfFinrankEq ℂ V hV
        have hTv : ∀ v : V, T v = μ • v := fun v ↦ by
          have h0 : N v = 0 := by rw [hN1_zero]; rfl
          simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at h0
          exact sub_eq_zero.mp h0
        refine ⟨μ, μ, μ, bV 0, bV 1, bV 2, ?_, hTv (bV 0), hTv (bV 1), hTv (bV 2)⟩
        convert bV.linearIndependent; ext i; fin_cases i <;> rfl
      · right; left
        obtain ⟨u₂, hu₂⟩ : ∃ v : V, N v ≠ 0 := by
          by_contra hall; push Not at hall; exact hN1_zero (LinearMap.ext hall)
        let u₁ := N u₂
        have hNu₁ : N u₁ = 0 := by
          have := congr_arg (fun f : Module.End ℂ V ↦ f u₂) hN2_zero
          simpa [pow_two, mul_apply_eq_comp, u₁] using this
        have hker_dim : Module.finrank ℂ (LinearMap.ker N) = 2 := by
          have hrng_le : LinearMap.range N ≤ LinearMap.ker N := by
            rintro _ ⟨v, rfl⟩
            have := congr_arg (fun f : Module.End ℂ V ↦ f v) hN2_zero
            simpa [pow_two, mul_apply_eq_comp, LinearMap.mem_ker] using this
          have h1 := LinearMap.finrank_range_add_finrank_ker N
          have h2 := Submodule.finrank_mono hrng_le
          have : Nontrivial (LinearMap.range N) :=
            ⟨⟨⟨u₁, ⟨u₂, rfl⟩⟩, 0, fun h0 ↦ hu₂ (congr_arg Subtype.val h0)⟩⟩
          have hrng_pos : 0 < Module.finrank ℂ (LinearMap.range N) := Module.finrank_pos
          omega
        have hlt_ker : Module.finrank ℂ (Submodule.comap (LinearMap.ker N).subtype (ℂ ∙ u₁)) <
            Module.finrank ℂ (LinearMap.ker N) := by
          have hle1 :
              Module.finrank ℂ (Submodule.comap (LinearMap.ker N).subtype (ℂ ∙ u₁)) ≤ 1 := by
            have hle := Submodule.finrank_mono
              (Submodule.map_comap_le (LinearMap.ker N).subtype (ℂ ∙ u₁))
            have hmap := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
              (LinearMap.ker N).subtype Subtype.val_injective
              (Submodule.comap (LinearMap.ker N).subtype (ℂ ∙ u₁)))
            rw [← hmap] at hle
            exact hle.trans (finrank_span_singleton hu₂).le
          omega
        obtain ⟨⟨u₃, hu₃ker⟩, hu₃nmem⟩ := exists_vector_not_mem_of_finrank_lt hlt_ker
        have hu₃_nspan : u₃ ∉ ℂ ∙ u₁ := fun h ↦ hu₃nmem h
        have hli3 : LinearIndependent ℂ ![u₁, u₂, u₃] := by
          rw [Fintype.linearIndependent_iff]; intro c hc
          have hNapp := congr_arg N hc
          have hNu₃ : N u₃ = 0 := hu₃ker
          rw [Fin.sum_univ_three] at hNapp hc
          change N (c 0 • u₁ + c 1 • u₂ + c 2 • u₃) = N 0 at hNapp
          change c 0 • u₁ + c 1 • u₂ + c 2 • u₃ = 0 at hc
          simp only [map_add, map_smul, map_zero, hNu₁, hNu₃, smul_zero, zero_add, add_zero]
            at hNapp
          have hc1 : c 1 = 0 := (smul_eq_zero.mp hNapp).resolve_right hu₂
          have hc' : c 0 • u₁ + c 2 • u₃ = 0 := by simpa [hc1] using hc
          have hc2 : c 2 = 0 := by
            by_contra hc2
            have hu₃_eq : u₃ = (-(c 2)⁻¹ * c 0) • u₁ := by
              have h1 : c 2 • u₃ = -(c 0 • u₁) := eq_neg_of_add_eq_zero_right hc'
              calc u₃ = (c 2)⁻¹ • (c 2 • u₃) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
                _ = (c 2)⁻¹ • (-(c 0 • u₁)) := by rw [h1]
                _ = (-(c 2)⁻¹ * c 0) • u₁ := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
            exact hu₃_nspan (Submodule.mem_span_singleton.mpr ⟨_, hu₃_eq.symm⟩)
          have hc0 : c 0 = 0 := by
            simp only [hc2, zero_smul, add_zero] at hc'
            exact (smul_eq_zero.mp hc').resolve_right hu₂
          intro i; fin_cases i; exacts [hc0, hc1, hc2]
        refine ⟨μ, μ, u₁, u₂, u₃, hli3, ?_, eq_add_of_sub_eq rfl, ?_⟩
        · simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hNu₁
          exact sub_eq_zero.mp hNu₁
        · have hNu₃ : N u₃ = 0 := hu₃ker
          simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hNu₃
          exact sub_eq_zero.mp hNu₃
    · right; right
      obtain ⟨u₃, hu₃⟩ : ∃ v : V, (N ^ 2) v ≠ 0 := by
        by_contra hall; push Not at hall; exact hN2_zero (LinearMap.ext hall)
      let u₂ := N u₃
      let u₁ := N u₂
      have hu₁_ne : u₁ ≠ 0 := by simpa [pow_two, mul_apply_eq_comp, u₁, u₂] using hu₃
      have hNu₁ : N u₁ = 0 := by
        have := congr_arg (fun f : Module.End ℂ V ↦ f u₃) hN3
        simpa [pow_succ', pow_two, mul_apply_eq_comp, u₁, u₂] using this
      have hli3 : LinearIndependent ℂ ![u₁, u₂, u₃] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        rw [Fin.sum_univ_three] at hc
        change c 0 • u₁ + c 1 • u₂ + c 2 • u₃ = 0 at hc
        have hN2app := congr_arg (fun x ↦ (N ^ 2) x) hc
        have hN2u₁ : (N ^ 2) u₁ = 0 := by rw [pow_two, mul_apply_eq_comp, hNu₁, map_zero]
        have hN2u₂ : (N ^ 2) u₂ = 0 := by rw [pow_two, mul_apply_eq_comp]; exact hNu₁
        have hN2u₃ : (N ^ 2) u₃ = u₁ := by simp [pow_two, mul_apply_eq_comp, u₁, u₂]
        simp only [map_add, map_smul, map_zero, hN2u₁, hN2u₂, hN2u₃, smul_zero, zero_add] at hN2app
        have hc2 : c 2 = 0 := (smul_eq_zero.mp hN2app).resolve_right hu₁_ne
        have hNapp := congr_arg N hc
        simp only [map_add, map_smul, map_zero, hNu₁, hc2, zero_smul, add_zero, smul_zero,
          zero_add] at hNapp
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hNapp).resolve_right hu₁_ne
        have hc0 : c 0 = 0 := by
          simp only [hc1, hc2, zero_smul, add_zero] at hc
          exact (smul_eq_zero.mp hc).resolve_right hu₁_ne
        intro i; fin_cases i; exacts [hc0, hc1, hc2]
      refine ⟨μ, u₁, u₂, u₃, hli3, ?_, eq_add_of_sub_eq rfl, eq_add_of_sub_eq rfl⟩
      simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hNu₁
      exact sub_eq_zero.mp hNu₁
  · obtain ⟨a, b, hab, hS_eq⟩ := Finset.card_eq_two.mp hcard2
    have ha_pos := hpos a (by simp [hS_eq])
    have hb_pos := hpos b (by simp [hS_eq])
    have hsum2 : Module.finrank ℂ (T.maxGenEigenspace a) +
        Module.finrank ℂ (T.maxGenEigenspace b) = 3 := by
      simpa [hS_eq, Finset.sum_pair hab] using hsum_fin
    have hsplit : (Module.finrank ℂ (T.maxGenEigenspace a) = 2 ∧
        Module.finrank ℂ (T.maxGenEigenspace b) = 1) ∨
        (Module.finrank ℂ (T.maxGenEigenspace b) = 2 ∧
        Module.finrank ℂ (T.maxGenEigenspace a) = 1) := by omega
    have hcase2 : ∀ (μ₁ μ₂ : ℂ), μ₁ ≠ μ₂ →
        Module.finrank ℂ (T.maxGenEigenspace μ₁) = 2 →
        Module.finrank ℂ (T.maxGenEigenspace μ₂) = 1 →
        (∃ (lam₁ lam₂ lam₃ : ℂ) (u₁ u₂ u₃ : V), LinearIndependent ℂ ![u₁, u₂, u₃] ∧
          T u₁ = lam₁ • u₁ ∧ T u₂ = lam₂ • u₂ ∧ T u₃ = lam₃ • u₃) ∨
        (∃ (lam₁ lam₂ : ℂ) (u₁ u₂ u₃ : V), LinearIndependent ℂ ![u₁, u₂, u₃] ∧
          T u₁ = lam₁ • u₁ ∧ T u₂ = u₁ + lam₁ • u₂ ∧ T u₃ = lam₂ • u₃) :=
      fun μ₁ μ₂ hne hd1 hd2 ↦ by
        have hμ₂ : T.HasEigenvalue μ₂ := by
          rw [← Module.End.hasGenEigenvalue_iff_hasEigenvalue (k := 3) (by omega)]
          intro hbot
          rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, hV, hbot, finrank_bot] at hd2
          omega
        obtain ⟨u₃, hu₃eig⟩ := hμ₂.exists_hasEigenvector
        have hu₃W : u₃ ∈ T.maxGenEigenspace μ₂ := by
          rw [Module.End.mem_maxGenEigenspace]
          exact ⟨1, by simp [LinearMap.sub_apply, one_apply_eq_self, hu₃eig.apply_eq_smul]⟩
        have hdisj : Disjoint (T.maxGenEigenspace μ₁) (T.maxGenEigenspace μ₂) :=
          hind.pairwiseDisjoint hne
        have hli_join : ∀ u₁ u₂ : V, u₁ ∈ T.maxGenEigenspace μ₁ → u₂ ∈ T.maxGenEigenspace μ₁ →
            LinearIndependent ℂ ![u₁, u₂] → LinearIndependent ℂ ![u₁, u₂, u₃] :=
          fun u₁ u₂ hu₁ hu₂ hli2 ↦ by
            rw [Fintype.linearIndependent_iff]; intro c hc
            have hsum : c 0 • u₁ + c 1 • u₂ = -(c 2 • u₃) := by
              have h' : c 0 • u₁ + c 1 • u₂ + c 2 • u₃ = 0 := by
                simpa [Fin.sum_univ_three] using hc
              exact eq_neg_of_add_eq_zero_left h'
            have hmem1 : c 0 • u₁ + c 1 • u₂ ∈ T.maxGenEigenspace μ₁ :=
              Submodule.add_mem _ (Submodule.smul_mem _ _ hu₁) (Submodule.smul_mem _ _ hu₂)
            have hmem2 : c 0 • u₁ + c 1 • u₂ ∈ T.maxGenEigenspace μ₂ :=
              hsum ▸ Submodule.neg_mem _ (Submodule.smul_mem _ _ hu₃W)
            have h0 : c 0 • u₁ + c 1 • u₂ = 0 := Submodule.disjoint_def.mp hdisj _ hmem1 hmem2
            have hc01 := Fintype.linearIndependent_iff.mp hli2 ![c 0, c 1] (by
              simpa [Fin.sum_univ_two] using h0)
            have hc2 : c 2 = 0 := by
              have : c 2 • u₃ = 0 := by rw [h0] at hsum; exact neg_eq_zero.mp hsum.symm
              exact (smul_eq_zero.mp this).resolve_right hu₃eig.2
            intro i; fin_cases i
            · exact hc01 0
            · exact hc01 1
            · exact hc2
        rcases h2_block μ₁ (T.maxGenEigenspace μ₁) rfl hd1 with
          ⟨u₁, u₂, hu₁, hu₂, hli2, hT1, hT2⟩ | ⟨u₁, u₂, hu₁, hu₂, hli2, hT1, hT2⟩
        · left; exact ⟨μ₁, μ₁, μ₂, u₁, u₂, u₃, hli_join u₁ u₂ hu₁ hu₂ hli2,
            hT1, hT2, hu₃eig.apply_eq_smul⟩
        · right; exact ⟨μ₁, μ₂, u₁, u₂, u₃, hli_join u₁ u₂ hu₁ hu₂ hli2,
            hT1, hT2, hu₃eig.apply_eq_smul⟩
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hcase2 a b hab h1 h2 with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]
    · rcases hcase2 b a hab.symm h1 h2 with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]
  · left
    obtain ⟨μ₁, μ₂, μ₃, h12, h13, h23, hS_eq⟩ := Finset.card_eq_three.mp hcard3
    have heig1 : T.HasEigenvalue μ₁ := hfin_set.mem_toFinset.mp (by change μ₁ ∈ S; rw [hS_eq]; simp)
    have heig2 : T.HasEigenvalue μ₂ := hfin_set.mem_toFinset.mp (by change μ₂ ∈ S; rw [hS_eq]; simp)
    have heig3 : T.HasEigenvalue μ₃ := hfin_set.mem_toFinset.mp (by change μ₃ ∈ S; rw [hS_eq]; simp)
    obtain ⟨u₁, hu₁⟩ := heig1.exists_hasEigenvector
    obtain ⟨u₂, hu₂⟩ := heig2.exists_hasEigenvector
    obtain ⟨u₃, hu₃⟩ := heig3.exists_hasEigenvector
    have hT1 : T u₁ = μ₁ • u₁ := hu₁.apply_eq_smul
    have hT2 : T u₂ = μ₂ • u₂ := hu₂.apply_eq_smul
    have hT3 : T u₃ = μ₃ • u₃ := hu₃.apply_eq_smul
    have hli3 : LinearIndependent ℂ ![u₁, u₂, u₃] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_three] at hc
      change c 0 • u₁ + c 1 • u₂ + c 2 • u₃ = 0 at hc
      have hT_hc : T (c 0 • u₁ + c 1 • u₂ + c 2 • u₃) = 0 := by rw [hc, map_zero]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hT1, hT2, hT3] at hT_hc
      have h12_eq : (c 0 * (μ₁ - μ₃)) • u₁ + (c 1 * (μ₂ - μ₃)) • u₂ = 0 := by
        calc (c 0 * (μ₁ - μ₃)) • u₁ + (c 1 * (μ₂ - μ₃)) • u₂
            = (c 0 • (μ₁ • u₁) + c 1 • (μ₂ • u₂) + c 2 • (μ₃ • u₃)) -
                μ₃ • (c 0 • u₁ + c 1 • u₂ + c 2 • u₃) := by module
          _ = 0 := by rw [hT_hc, hc, smul_zero, sub_self]
      have hT_12 : T ((c 0 * (μ₁ - μ₃)) • u₁ + (c 1 * (μ₂ - μ₃)) • u₂) = 0 := by
        rw [h12_eq, map_zero]
      rw [map_add, map_smul, map_smul, hT1, hT2] at hT_12
      have h0_eq : (c 0 * (μ₁ - μ₃) * (μ₁ - μ₂)) • u₁ = 0 := by
        calc (c 0 * (μ₁ - μ₃) * (μ₁ - μ₂)) • u₁
            = ((c 0 * (μ₁ - μ₃)) • (μ₁ • u₁) + (c 1 * (μ₂ - μ₃)) • (μ₂ • u₂)) -
                μ₂ • ((c 0 * (μ₁ - μ₃)) • u₁ + (c 1 * (μ₂ - μ₃)) • u₂) := by module
          _ = 0 := by rw [hT_12, h12_eq, smul_zero, sub_self]
      have hc0 : c 0 = 0 := by
        have hmul := (smul_eq_zero.mp h0_eq).resolve_right hu₁.2
        have hmul' := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h12)
        exact (mul_eq_zero.mp hmul').resolve_right (sub_ne_zero.mpr h13)
      rw [hc0, zero_mul, zero_smul, zero_add] at h12_eq
      have hc1 : c 1 = 0 := by
        have hmul := (smul_eq_zero.mp h12_eq).resolve_right hu₂.2
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h23)
      rw [hc0, hc1, zero_smul, zero_add, zero_smul, zero_add] at hc
      have hc2 : c 2 = 0 := (smul_eq_zero.mp hc).resolve_right hu₃.2
      intro i; fin_cases i; exacts [hc0, hc1, hc2]
    exact ⟨μ₁, μ₂, μ₃, u₁, u₂, u₃, hli3, hT1, hT2, hT3⟩

end LinearHelpers

/-! ### Part B: Non-Existence of Four-Dimensional Perfect Complex Lie Algebras -/

section PerfectNonexistence

private lemma finrank_eq_zero_or_three_or_five_le_of_hasTrivialRadical
    {M : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
    [LieAlgebra.HasTrivialRadical ℂ M] :
    Module.finrank ℂ M = 0 ∨ Module.finrank ℂ M = 3 ∨ 5 ≤ Module.finrank ℂ M := by
  classical
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℂ) (L := M)
  let H := LieSubalgebra.engel ℂ x₀
  have : H.IsCartanSubalgebra := hx₀
  let b := (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some
  let posFin : Finset H.root := Finset.univ.filter fun i : H.root ↦ b.IsPos i
  have hdim_eq : Module.finrank ℂ M = Module.finrank ℂ H + 2 * posFin.card :=
    TauCeti.finrank_eq_finrank_cartan_add_two_mul_card_isPos H b
  have hH_eq : Module.finrank ℂ H = b.support.card := by
    rw [Module.finrank_eq_card_basis b.toCoweightBasis, Fintype.card_coe]
  have hr_le_p : Module.finrank ℂ H ≤ posFin.card := by
    rw [hH_eq]
    exact Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, b.isPos_of_mem_support hi⟩
  have hp_pos : 0 < posFin.card → 1 ≤ Module.finrank ℂ H := fun hpos ↦ by
    obtain ⟨i, _⟩ := Finset.card_pos.mp hpos
    have hcor_ne : LieAlgebra.IsKilling.coroot i.1 ≠ 0 := by
      rw [ne_eq, LieAlgebra.IsKilling.coroot_eq_zero_iff]
      exact H.isNonZero_coe_root i
    have : Nontrivial H := ⟨⟨LieAlgebra.IsKilling.coroot i.1, 0, hcor_ne⟩⟩
    exact Module.finrank_pos
  omega

private lemma lie3Model_eq_sl2_of_equiv_perfect {Q : Type*} [LieRing Q] [LieAlgebra ℂ Q]
    (hQ_perf : LieAlgebra.derivedSeries ℂ Q 1 = ⊤) {m : Lie3Model}
    (eQ : m.toLie ≃ₗ⁅ℂ⁆ Q) : m = .sl2 := by
  have hmemQ : ∀ q : Q, q ∈ (LieAlgebra.derivedSeries ℂ Q 1 : Submodule ℂ Q) := fun q ↦ by
    rw [hQ_perf]; trivial
  cases m with
  | sl2 => rfl
  | abelian =>
    exfalso
    have hq := (LieAlgebra.coe_derivedSeries_one_eq ℂ Q) ▸ hmemQ (eQ Lie3Abelian.e₃)
    have h0 : (eQ.symm (eQ Lie3Abelian.e₃)).x₃ = 0 := Submodule.span_induction
      (fun _ ⟨a, b, hab⟩ ↦ by subst hab; rw [eQ.symm.map_lie]; simp)
      (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hq
    simp at h0
  | heisenberg =>
    exfalso
    have hq := (LieAlgebra.coe_derivedSeries_one_eq ℂ Q) ▸ hmemQ (eQ Lie3Heisenberg.e₃)
    have h0 : (eQ.symm (eQ Lie3Heisenberg.e₃)).x₃ = 0 := Submodule.span_induction
      (fun _ ⟨a, b, hab⟩ ↦ by subst hab; rw [eQ.symm.map_lie]; simp)
      (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hq
    simp at h0
  | solvableJordan =>
    exfalso
    have hq := (LieAlgebra.coe_derivedSeries_one_eq ℂ Q) ▸ hmemQ (eQ Lie3SolvableJordan.e₃)
    have h0 : (eQ.symm (eQ Lie3SolvableJordan.e₃)).x₃ = 0 := Submodule.span_induction
      (fun _ ⟨a, b, hab⟩ ↦ by subst hab; rw [eQ.symm.map_lie]; simp)
      (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hq
    simp at h0
  | solvableDiag α =>
    exfalso
    have hq := (LieAlgebra.coe_derivedSeries_one_eq ℂ Q) ▸ hmemQ (eQ (Lie3SolvableDiag.e₃ α))
    have h0 : (eQ.symm (eQ (Lie3SolvableDiag.e₃ α))).x₃ = 0 := Submodule.span_induction
      (fun _ ⟨a, b, hab⟩ ↦ by subst hab; rw [eQ.symm.map_lie]; simp)
      (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hq
    simp at h0

/-- No four-dimensional complex Lie algebra is perfect ($\dim_{\mathbb{C}} [L, L] \neq 4$). -/
theorem finrank_derivedOne_ne_four {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) ≠ 4 := by
  intro hD
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  have hD_sub : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      change Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = Module.finrank ℂ L
      omega)
  have hD_top : LieAlgebra.derivedSeries ℂ L 1 = ⊤ :=
    LieSubmodule.toSubmodule_injective (by simpa using hD_sub)
  have hnot_solv : ¬ LieAlgebra.IsSolvable L := fun hsolv ↦ by
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    exact (LieAlgebra.derivedSeries_lt_top_of_solvable ℂ L).ne hD_top
  let R : LieIdeal ℂ L := LieAlgebra.radical ℂ L
  have hadd_dim : Module.finrank ℂ (L ⧸ R) + Module.finrank ℂ R = 4 := by
    have hq := Submodule.finrank_quotient_add_finrank (R : Submodule ℂ L)
    rw [hdim] at hq
    exact hq
  have hQ_cases := finrank_eq_zero_or_three_or_five_le_of_hasTrivialRadical (M := L ⧸ R)
  have hQ3 : Module.finrank ℂ (L ⧸ R) = 3 := by
    rcases hQ_cases with hQ0 | hQ3 | hQ5
    · exfalso
      have hR_sub : (R : Submodule ℂ L) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by change Module.finrank ℂ R = Module.finrank ℂ L; omega)
      have hR_top : (R : LieSubalgebra ℂ L) = ⊤ :=
        LieSubalgebra.toSubmodule_injective (by simpa using hR_sub)
      have htop_solv : LieAlgebra.IsSolvable (⊤ : LieSubalgebra ℂ L) := by
        rw [← hR_top]; exact LieAlgebra.radicalIsSolvable ℂ L
      exact hnot_solv ((LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv).mp htop_solv)
    · exact hQ3
    · omega
  have hR1 : Module.finrank ℂ R = 1 := by omega
  -- Identify `L ⧸ R ≃ₗ⁅ℂ⁆ Lie3Sl2` via the 3D Lie classification and perfection of `L ⧸ R`.
  obtain ⟨m, ⟨eQ₀⟩⟩ := exists_lieEquiv_of_finrank_eq_three hQ3
  have hQ_perf : LieAlgebra.derivedSeries ℂ (L ⧸ R) 1 = ⊤ :=
    @TauCeti.derivedSeries_one_eq_top_of_isKilling ℂ (L ⧸ R) _ _ _ _
  have hm_eq : m = .sl2 := lie3Model_eq_sl2_of_equiv_perfect hQ_perf eQ₀
  subst hm_eq
  let eQ : Lie3Sl2 ≃ₗ⁅ℂ⁆ (L ⧸ R) := eQ₀
  -- Show the 1-dimensional radical `R = ℂ ∙ z` is central in the perfect Lie algebra `L`.
  obtain ⟨z, hzR, hmemR⟩ : ∃ z ∈ R, ∀ u ∈ R, ∃ c : ℂ, u = c • z := by
    let bR := Module.finBasisOfFinrankEq ℂ R hR1
    refine ⟨(bR 0 : L), (bR 0).2, fun u hu ↦ ⟨bR.repr ⟨u, hu⟩ 0, ?_⟩⟩
    simpa using congr_arg Subtype.val (bR.sum_repr ⟨u, hu⟩).symm
  have hxz : ∀ x : L, ∃ c : ℂ, ⁅x, z⁆ = c • z := fun x ↦
    hmemR ⁅x, z⁆ (R.lie_mem hzR)
  have hz_right : ∀ w : L, ⁅w, z⁆ = 0 := fun w ↦ by
    have hw : w ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := by rw [hD_sub]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hw
    refine Submodule.span_induction ?_ (zero_lie z)
      (fun u v _ _ hu hv ↦ by rw [add_lie, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [smul_lie, hu, smul_zero]) hw
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨cx, hcx⟩ := hxz x
    obtain ⟨cy, hcy⟩ := hxz y
    have hJ := leibniz_lie x y z
    rw [hcy, lie_smul, hcx, lie_smul, hcy, smul_smul, smul_smul, mul_comm cy cx] at hJ
    exact add_eq_right.mp hJ.symm
  have hz_left : ∀ w : L, ⁅z, w⁆ = 0 := fun w ↦ by
    rw [← lie_skew z w, hz_right w, neg_zero]
  -- Lift the standard `sl₂` basis `(e₁, e₂, e₃)` along `mkQ : L →ₗ⁅ℂ⁆ L ⧸ R` and split.
  let mk : L →ₗ⁅ℂ⁆ (L ⧸ R) := LieIdeal.mkQ R
  have hmk_surj : Function.Surjective mk := LieSubmodule.Quotient.surjective_mk' R
  have hmk_ker : ∀ u : L, mk u = 0 ↔ u ∈ R := fun _ ↦ LieSubmodule.Quotient.mk_eq_zero R
  obtain ⟨h₀, hh₀⟩ := hmk_surj (eQ Lie3Sl2.e₁)
  obtain ⟨e₀, he₀⟩ := hmk_surj (eQ Lie3Sl2.e₂)
  obtain ⟨f₀, hf₀⟩ := hmk_surj (eQ Lie3Sl2.e₃)
  obtain ⟨α, hα⟩ : ∃ α : ℂ, ⁅h₀, e₀⁆ - e₀ = α • z := hmemR _ ((hmk_ker _).mp (by
    rw [map_sub, mk.map_lie, hh₀, he₀, ← eQ.map_lie, Lie3Sl2.lie_e₁_e₂, sub_self]))
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ⁅h₀, f₀⁆ + f₀ = β • z := hmemR _ ((hmk_ker _).mp (by
    rw [map_add, mk.map_lie, hh₀, hf₀, ← eQ.map_lie, Lie3Sl2.lie_e₁_e₃, map_neg, neg_add_cancel]))
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, ⁅e₀, f₀⁆ - h₀ = γ • z := hmemR _ ((hmk_ker _).mp (by
    rw [map_sub, mk.map_lie, he₀, hf₀, hh₀, ← eQ.map_lie, Lie3Sl2.lie_e₂_e₃, sub_self]))
  obtain ⟨h', e', f', hbr_he, hbr_hf, hbr_ef, hdecomp⟩ :
      ∃ h' e' f' : L, ⁅h', e'⁆ = e' ∧ ⁅h', f'⁆ = -f' ∧ ⁅e', f'⁆ = h' ∧
        ∀ w : L, ∃ c : Fin 4 → ℂ, w = ∑ i : Fin 4, c i • ![z, h', e', f'] i := by
    let e' : L := e₀ + α • z
    let f' : L := f₀ - β • z
    let h' : L := h₀ + γ • z
    have hmk_z : mk z = 0 := (hmk_ker z).mpr hzR
    refine ⟨h', e', f', ?_, ?_, ?_, ?_⟩
    · simp only [h', e', add_lie, lie_add, smul_lie, lie_smul, hz_left, hz_right, smul_zero,
        add_zero]
      rw [eq_add_of_sub_eq hα, add_comm (α • z) e₀]
    · simp only [h', f', add_lie, lie_sub, smul_lie, lie_smul, hz_left, hz_right, smul_zero,
        sub_zero, add_zero]
      have h1 : ⁅h₀, f₀⁆ = β • z - f₀ := eq_sub_of_add_eq hβ
      rw [h1]; abel
    · simp only [e', f', add_lie, lie_sub, smul_lie, lie_smul, hz_left, hz_right, smul_zero,
        sub_zero, add_zero]
      rw [eq_add_of_sub_eq hγ, add_comm (γ • z) h₀]
    · intro w
      let q : Lie3Sl2 := eQ.symm (mk w)
      have hmk_eq : mk (w - (q.x₁ • h' + q.x₂ • e' + q.x₃ • f')) = 0 := by
        have hq : eQ q = mk w := eQ.apply_symm_apply (mk w)
        have hq_exp : mk w = q.x₁ • eQ Lie3Sl2.e₁ + q.x₂ • eQ Lie3Sl2.e₂ +
            q.x₃ • eQ Lie3Sl2.e₃ := by
          conv_lhs => rw [← hq, CoordLie3.eq_sum_basis q]
          simp only [map_add, map_smul]
        simp only [map_sub, map_add, map_smul, h', e', f', hh₀, he₀, hf₀, hmk_z,
          smul_zero, add_zero, sub_zero, hq_exp, sub_self]
      obtain ⟨c₀, hc₀⟩ := hmemR _ ((hmk_ker _).mp hmk_eq)
      refine ⟨![c₀, q.x₁, q.x₂, q.x₃], ?_⟩
      rw [Fin.sum_univ_four]
      change w = c₀ • z + q.x₁ • h' + q.x₂ • e' + q.x₃ • f'
      rw [eq_add_of_sub_eq hc₀]; abel
  let S : Submodule ℂ L := Submodule.span ℂ (Set.range ![h', e', f'])
  have hh'S : h' ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have he'S : e' ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hf'S : f' ∈ S := Submodule.subset_span ⟨2, rfl⟩
  let g : Fin 4 → L := ![z, h', e', f']
  have hg0 : g 0 = z := rfl
  have hg1 : g 1 = h' := rfl
  have hg2 : g 2 = e' := rfl
  have hg3 : g 3 = f' := rfl
  have hbr_gen : ∀ i j : Fin 4, ⁅g i, g j⁆ ∈ S := fun i j ↦ by
    have hbr_eh : ⁅e', h'⁆ = -e' := by rw [← lie_skew e' h', hbr_he]
    have hbr_fh : ⁅f', h'⁆ = f' := by rw [← lie_skew f' h', hbr_hf, neg_neg]
    have hbr_fe : ⁅f', e'⁆ = -h' := by rw [← lie_skew f' e', hbr_ef]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hg0, hg1, hg2, hg3]
    · rw [lie_self]; exact S.zero_mem
    · rw [hz_left]; exact S.zero_mem
    · rw [hz_left]; exact S.zero_mem
    · rw [hz_left]; exact S.zero_mem
    · rw [hz_right]; exact S.zero_mem
    · rw [lie_self]; exact S.zero_mem
    · rw [hbr_he]; exact he'S
    · rw [hbr_hf]; exact S.neg_mem hf'S
    · rw [hz_right]; exact S.zero_mem
    · rw [hbr_eh]; exact S.neg_mem he'S
    · rw [lie_self]; exact S.zero_mem
    · rw [hbr_ef]; exact hh'S
    · rw [hz_right]; exact S.zero_mem
    · rw [hbr_fh]; exact hf'S
    · rw [hbr_fe]; exact S.neg_mem hh'S
    · rw [lie_self]; exact S.zero_mem
  have htop_le_S : (⊤ : Submodule ℂ L) ≤ S := by
    rw [← hD_sub, LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    obtain ⟨cu, rfl⟩ := hdecomp u
    obtain ⟨cv, rfl⟩ := hdecomp v
    rw [sum_lie]
    refine S.sum_mem fun i _ ↦ ?_
    rw [smul_lie, lie_sum]
    exact S.smul_mem _ (S.sum_mem fun j _ ↦ by rw [lie_smul]; exact S.smul_mem _ (hbr_gen i j))
  have hS_le3 : Module.finrank ℂ S ≤ 3 :=
    (finrank_range_le_card ![h', e', f']).trans (by simp)
  have h4_le3 : 4 ≤ Module.finrank ℂ S := by
    have hmono := Submodule.finrank_mono htop_le_S
    rwa [finrank_top, hdim] at hmono
  omega

end PerfectNonexistence

end Papers.arxiv_2410_07957
