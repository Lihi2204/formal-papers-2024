module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender K. Jain, André Leroy, Ajit Iqbal
   Singh, "Products of Idempotents in Banach Algebras of Operators", arXiv:2411.10118
   (arXiv:2411.10118v1), https://arxiv.org/abs/2411.10118v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2411_10118.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.TFAE

/-!
# Complemented Subspace Sandwiches, Infinite Towers, and Operator Annihilators

This module formalizes Section 2.1(ii)(c),(e), Proposition 2.1, Corollary 2.2, and Lemma
2.3(i)–(iv) of Surender K. Jain, André Leroy, and Ajit Iqbal Singh,
*Products of Idempotents in Banach Algebras of Operators* (`arXiv:2411.10118v1`), under standard
Lean axioms.

## Main declarations

* Complemented subspaces and topological dimension: `isTopCompl_orthogonal_of_isClosed`,
  `closedComplemented_of_isClosed_hilbert`, `isProperTopCompl_orthogonal`,
  `mem_properComplementedSubspaces_of_isClosed_hilbert`,
  `mem_properComplementedSubspaces_of_finiteDimensional`,
  `closedComplemented_of_finiteDimensional_quotient`,
  `mem_properComplementedSubspaces_of_finiteDimensional_quotient`,
  `two_le_topDim_iff_exists_linearIndependent`, and `two_le_topDim_of_ne_bot_of_ne_top`.
* Complemented inner/outer approximations and infinite towers:
  `exists_properComplemented_sandwich`, `exists_properComplemented_towers`,
  `exists_nonzero_idempotent_vanishing_on`, and `exists_idempotent_range_sandwich`.
* Basic properties of $\mathcal{E}$, $\mathcal{F}$, and annihilators:
  `isProperTopCompl_range_ker_of_mem_idempotents`, `properIdempotentProducts_factor_properties`,
  `ker_range_closure_of_mem_properIdempotentProducts`, `hasNonzeroRightAnnihilator_iff_ker_ne_bot`,
  `leftAnnihilator_tfae`, `rightAnnihilator_tfae`,
  `hasNonzeroIdempotentAnnihilators_of_mem_properIdempotentProducts`,
  `euclideanSpace_singular_tfae`, and `euclideanSpace_hasNonzeroLeftAnnihilator_iff_right`.

## Source correspondence

* `\ref{subsec:1}` (Section 2.1(ii)(c),(e)), `\label{tm:2.2}` (Proposition 2.1), and
  `\label{cor:2.3}` (Corollary 2.2): complemented subspaces, `topDim`, sandwiches, and towers.
* Section 2.2, Lemma 2.3(i)–(iv): range/kernel topological decompositions, left and right
  (idempotent) annihilators, and finite-dimensional singularity equivalences on $\mathbb{C}^n$.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2411_10118

open Set Submodule ContinuousLinearMap
open scoped InnerProductSpace

/-! ### 1. Complemented Subspaces and Topological Dimension -/

section HilbertOrthogonal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any closed subspace `K` of a complete complex Hilbert space forms a topological direct sum with
`Kᗮ`. -/
theorem isTopCompl_orthogonal_of_isClosed {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) :
    K.IsTopCompl Kᗮ := by
  have : CompleteSpace K := hK.completeSpace_coe
  exact K.isCompl_orthogonal.isTopCompl_of_isClosed hK (Submodule.isClosed_orthogonal K)

/-- Every closed subspace of a complete complex Hilbert space is topologically complemented. -/
theorem closedComplemented_of_isClosed_hilbert {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) :
    K.ClosedComplemented := (isTopCompl_orthogonal_of_isClosed hK).closedComplemented

/-- A closed proper nonzero subspace `K` of a complete complex Hilbert space and `Kᗮ` form a
proper topological direct sum `H = K ⊕ Kᗮ`. -/
theorem isProperTopCompl_orthogonal {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) (hK_bot : K ≠ ⊥) (hK_top : K ≠ ⊤) : IsProperTopCompl K Kᗮ :=
  IsTopCompl.isProperTopCompl_of_ne_bot_of_ne_top
    (isTopCompl_orthogonal_of_isClosed hK) hK_bot hK_top

/-- Every closed proper nonzero subspace of a complete complex Hilbert space belongs to
$\widehat{\mathcal{K}}$. -/
theorem mem_properComplementedSubspaces_of_isClosed_hilbert {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) (hK_bot : K ≠ ⊥) (hK_top : K ≠ ⊤) :
    K ∈ properComplementedSubspaces ℂ H :=
  mem_properComplementedSubspaces_iff.mpr
    ⟨hK_bot, hK_top, closedComplemented_of_isClosed_hilbert hK⟩

end HilbertOrthogonal

section FiniteDimAndTopDim

/-- Every finite-dimensional proper nonzero subspace of a complex normed space belongs to
$\widehat{\mathcal{K}}$. -/
theorem mem_properComplementedSubspaces_of_finiteDimensional {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Y : Submodule ℂ X}
    (hY_bot : Y ≠ ⊥) (hY_top : Y ≠ ⊤) [FiniteDimensional ℂ Y] :
    Y ∈ properComplementedSubspaces ℂ X :=
  mem_properComplementedSubspaces_iff.mpr ⟨hY_bot, hY_top, .of_finiteDimensional Y⟩

/-- Every closed subspace of finite codimension in a complex Banach space is complemented. -/
theorem closedComplemented_of_finiteDimensional_quotient {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {Y : Submodule ℂ X}
    (hY_closed : IsClosed (Y : Set X)) [FiniteDimensional ℂ (X ⧸ Y)] : Y.ClosedComplemented := by
  let b := Module.finBasis ℂ (X ⧸ Y)
  choose v hv using fun i => Submodule.Quotient.mk_surjective Y (b i)
  let g : (X ⧸ Y) →ₗ[ℂ] X := b.constr ℂ v
  have hqg : Y.mkQ.comp g = LinearMap.id := b.ext fun i => by simp [g, hv i]
  let P : X →ₗ[ℂ] X := g.comp Y.mkQ
  have hP_idem : IsIdempotentElem P := LinearMap.ext fun x => by
    change g (Y.mkQ (g (Y.mkQ x))) = g (Y.mkQ x)
    simpa [P] using congrArg g (LinearMap.congr_fun hqg (Y.mkQ x))
  have hP_ker : LinearMap.ker P = Y := by
    ext x; simp only [LinearMap.mem_ker, P, LinearMap.comp_apply]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h0 : Y.mkQ (g (Y.mkQ x)) = 0 := by rw [hx, map_zero]
      have h1 : Y.mkQ x = 0 := by simpa using (LinearMap.congr_fun hqg (Y.mkQ x)).symm.trans h0
      exact (Submodule.Quotient.mk_eq_zero Y).mp h1
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).mpr hx, map_zero]
  have hCompl : IsCompl Y (LinearMap.range P) :=
    hP_ker ▸ (LinearMap.IsIdempotentElem.isCompl hP_idem).symm
  have hRange : LinearMap.range P = LinearMap.range g :=
    LinearMap.range_comp_of_range_eq_top g Y.range_mkQ
  have : FiniteDimensional ℂ (LinearMap.range g) := g.finiteDimensional_range
  exact Submodule.ClosedComplemented.of_isCompl_isClosed hCompl hY_closed
    (hRange ▸ (LinearMap.range g).isClosed_of_finiteDimensional)

/-- Every closed proper nonzero subspace of finite codimension in a complex Banach space belongs to
$\widehat{\mathcal{K}}$. -/
theorem mem_properComplementedSubspaces_of_finiteDimensional_quotient {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {Y : Submodule ℂ X}
    (hY_closed : IsClosed (Y : Set X)) (hY_bot : Y ≠ ⊥) (hY_top : Y ≠ ⊤)
    [FiniteDimensional ℂ (X ⧸ Y)] : Y ∈ properComplementedSubspaces ℂ X :=
  mem_properComplementedSubspaces_iff.mpr
    ⟨hY_bot, hY_top, closedComplemented_of_finiteDimensional_quotient hY_closed⟩

private lemma finiteDimensional_of_topDim_lt_aleph0 {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (h : topDim ℂ W < Cardinal.aleph0) :
    FiniteDimensional ℂ W := by
  obtain ⟨S, hS_dense, hS_card⟩ := exists_dense_span_card_eq_topDim ℂ W
  rw [← hS_card, Cardinal.lt_aleph0_iff_set_finite] at h
  have : FiniteDimensional ℂ (Submodule.span ℂ S) := FiniteDimensional.span_of_finite ℂ h
  have hClosed := (Submodule.span ℂ S).isClosed_of_finiteDimensional
  have hTop : Submodule.span ℂ S = ⊤ := by
    rw [← SetLike.coe_set_eq, Submodule.top_coe, ← hClosed.closure_eq, hS_dense.closure_eq]
  exact Module.Finite.equiv (LinearEquiv.ofTop (Submodule.span ℂ S) hTop)

/-- A complex normed space has topological dimension at least `2` if and only if it contains two
`ℂ`-linearly independent vectors. -/
theorem two_le_topDim_iff_exists_linearIndependent {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] :
    2 ≤ topDim ℂ X ↔ ∃ x y : X, LinearIndependent ℂ ![x, y] := by
  refine ⟨fun hdim => ?_, fun ⟨x, y, hli⟩ => ?_⟩
  · by_contra hno; push Not at hno
    by_cases hall : ∀ x : X, x = 0
    · have : Subsingleton X := ⟨fun x y => (hall x).trans (hall y).symm⟩
      rw [topDim_subsingleton] at hdim; exact absurd hdim (by simp)
    · push Not at hall; rcases hall with ⟨x, hx⟩
      have hspan : Submodule.span ℂ ({x} : Set X) = ⊤ := eq_top_iff.mpr fun y _ => by
        have hnot := hno y x; rw [LinearIndependent.pair_iff] at hnot; push Not at hnot
        by_contra hy
        have hmem : ∃ c : ℂ, c • x = y := by
          by_contra hnc; push Not at hnc; rcases hnot with ⟨a, b, hab, hne⟩
          by_cases ha : a = 0
          · subst ha; simp only [zero_smul, zero_add, smul_eq_zero] at hab
            exact hne rfl (hab.resolve_right hx)
          · apply hnc (-a⁻¹ * b)
            have h1 : a • y = -(b • x) := eq_neg_of_add_eq_zero_left hab
            calc (-a⁻¹ * b) • x = -(a⁻¹ • (b • x)) := by rw [mul_smul, neg_smul]
              _ = a⁻¹ • (a • y) := by rw [← smul_neg, ← h1]
              _ = y := inv_smul_smul₀ ha y
        rcases hmem with ⟨c, rfl⟩; exact hy (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
      have hd : Dense ((Submodule.span ℂ ({x} : Set X) : Submodule ℂ X) : Set X) :=
        hspan ▸ dense_univ
      have hle : topDim ℂ X ≤ 1 := by simpa using topDim_le_of_dense_span hd
      exact not_le_of_gt (lt_of_le_of_lt hle (by norm_num : (1 : Cardinal.{u}) < 2)) hdim
  · by_contra hlt; rw [not_le] at hlt
    have : FiniteDimensional ℂ X :=
      finiteDimensional_of_topDim_lt_aleph0 (lt_trans hlt (by simp [Cardinal.ofNat_lt_aleph0]))
    obtain ⟨S, hS_dense, hS_card⟩ := exists_dense_span_card_eq_topDim ℂ X
    have hClosed := (Submodule.span ℂ S).isClosed_of_finiteDimensional
    have hTop : Submodule.span ℂ S = ⊤ := by
      rw [← SetLike.coe_set_eq, Submodule.top_coe, ← hClosed.closure_eq, hS_dense.closure_eq]
    have hrank_le : Module.rank ℂ X ≤ Cardinal.mk S := by
      calc Module.rank ℂ X = Module.rank ℂ (⊤ : Submodule ℂ X) := (rank_top ℂ X).symm
        _ = Module.rank ℂ (Submodule.span ℂ S) := by rw [hTop]
        _ ≤ Cardinal.mk S := rank_span_le S
    have h2 : (2 : Cardinal.{u}) ≤ Module.rank ℂ X := by simpa using hli.cardinal_lift_le_rank
    exact not_le_of_gt hlt (h2.trans (hrank_le.trans_eq hS_card))

/-- Any complex normed space possessing a proper nonzero submodule `Y` (`Y ≠ ⊥` and `Y ≠ ⊤`)
automatically satisfies `2 ≤ topDim ℂ X`. -/
theorem two_le_topDim_of_ne_bot_of_ne_top {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Y : Submodule ℂ X}
    (hY_bot : Y ≠ ⊥) (hY_top : Y ≠ ⊤) : 2 ≤ topDim ℂ X := by
  obtain ⟨x, hxY, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY_bot
  have hnot_top : ¬ ∀ y : X, y ∈ Y := fun hall => hY_top (eq_top_iff.mpr fun y _ => hall y)
  push Not at hnot_top; rcases hnot_top with ⟨y, hyY⟩
  rw [two_le_topDim_iff_exists_linearIndependent]
  refine ⟨x, y, LinearIndependent.pair_iff.mpr fun a b hab => ?_⟩
  have hb : b = 0 := by
    by_contra hb0
    have hby : b • y = -(a • x) := eq_neg_of_add_eq_zero_right hab
    have hy_eq : y = (-b⁻¹ * a) • x := by
      calc y = b⁻¹ • (b • y) := (inv_smul_smul₀ hb0 y).symm
        _ = b⁻¹ • -(a • x) := by rw [hby]
        _ = (-b⁻¹ * a) • x := by rw [smul_neg, mul_smul, neg_smul]
    exact hyY (hy_eq ▸ Y.smul_mem _ hxY)
  subst hb; simp only [zero_smul, add_zero, smul_eq_zero] at hab
  exact ⟨hab.resolve_right hx0, rfl⟩

end FiniteDimAndTopDim

/-! ### 2. Complemented Sandwiches and Infinite Towers -/

section SandwichesAndTowers

private lemma exists_closed_hyperplane_superset {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {K : Submodule ℂ W}
    (hK_closed : IsClosed (K : Set W)) (hK_top : K ≠ ⊤) :
    ∃ H : Submodule ℂ W, K ≤ H ∧ H ≠ ⊤ ∧ IsClosed (H : Set W) ∧
      H.ClosedComplemented ∧ FiniteDimensional ℂ (W ⧸ H) := by
  have hnot_top : ¬ ∀ w : W, w ∈ K := fun hall => hK_top (eq_top_iff.mpr fun w _ => hall w)
  push Not at hnot_top; rcases hnot_top with ⟨w₀, hw₀⟩
  have : IsClosed (K.toAddSubgroup : Set W) := hK_closed
  have hnorm_ne : ‖(Submodule.Quotient.mk w₀ : W ⧸ K)‖ ≠ 0 :=
    fun h0 => hw₀ (QuotientAddGroup.norm_mk_eq_zero.mp h0)
  obtain ⟨g, -, hgw₀⟩ := exists_dual_vector ℂ (Submodule.Quotient.mk w₀ : W ⧸ K) hnorm_ne
  let f : StrongDual ℂ W := g.comp ⟨K.mkQ, continuous_quot_mk⟩
  have hfw₀ : f w₀ ≠ 0 := by
    change g (Submodule.Quotient.mk w₀) ≠ 0; rw [hgw₀]; exact Complex.ofReal_ne_zero.mpr hnorm_ne
  let H : Submodule ℂ W := LinearMap.ker (f : W →ₗ[ℂ] ℂ)
  have hKH : K ≤ H := fun k hk => by
    change g (K.mkQ k) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hk, map_zero]
  have hH_top : H ≠ ⊤ := fun htop =>
    hfw₀ (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : w₀ ∈ H))
  let sCLM : ℂ →L[ℂ] W := (ContinuousLinearMap.id ℂ ℂ).smulRight ((f w₀)⁻¹ • w₀)
  have hRight : Function.RightInverse sCLM f := fun c => by
    change f (c • ((f w₀)⁻¹ • w₀)) = c
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hfw₀, mul_one]
  exact ⟨H, hKH, hH_top, f.isClosed_ker, f.closedComplemented_ker_of_rightInverse sCLM hRight,
    Module.Finite.equiv (LinearMap.quotKerEquivRange (f : W →ₗ[ℂ] ℂ)).symm⟩

private lemma finiteDimensional_quotient_of_step {X : Type u}
    [AddCommGroup X] [Module ℂ X] {S S' : Submodule ℂ X} (hS'S : S' ≤ S)
    [FiniteDimensional ℂ (X ⧸ S)] [FiniteDimensional ℂ (S ⧸ S'.comap S.subtype)] :
    FiniteDimensional ℂ (X ⧸ S') := by
  let q : (X ⧸ S') →ₗ[ℂ] (X ⧸ S) := Submodule.factor hS'S
  let j : (S ⧸ S'.comap S.subtype) →ₗ[ℂ] (X ⧸ S') :=
    Submodule.liftQ (S'.comap S.subtype) (S'.mkQ.comp S.subtype) fun s hs => by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hs
      simp [(Submodule.Quotient.mk_eq_zero S').mpr hs]
  have hrange_eq : LinearMap.range j = LinearMap.ker q := by
    ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S' z
    simp only [LinearMap.mem_range, LinearMap.mem_ker, q]
    refine ⟨fun ⟨u, hu⟩ => ?_, fun hxS =>
      ⟨Submodule.Quotient.mk ⟨x, (Submodule.Quotient.mk_eq_zero S).mp hxS⟩, rfl⟩⟩
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have hxs : x - s.1 ∈ S' := (Submodule.Quotient.eq S').mp hu.symm
    exact (Submodule.Quotient.mk_eq_zero S).mpr ((sub_add_cancel x s.1) ▸ S.add_mem (hS'S hxs) s.2)
  have : FiniteDimensional ℂ (LinearMap.range j) := j.finiteDimensional_range
  have : FiniteDimensional ℂ (LinearMap.ker q) := hrange_eq ▸ inferInstance
  let bQ := Module.finBasis ℂ (X ⧸ S); let bK := Module.finBasis ℂ (LinearMap.ker q)
  choose u hu using fun i => Submodule.factor_surjective hS'S (bQ i)
  have hu' : ∀ i, q (u i) = bQ i := hu
  let A : Set (X ⧸ S') := Set.range u ∪ Set.range (fun k => (bK k : X ⧸ S'))
  have hA_fin : A.Finite := (Set.finite_range u).union (Set.finite_range _)
  have hA_top : Submodule.span ℂ A = ⊤ := eq_top_iff.mpr fun z _ => by
    let w : X ⧸ S' := ∑ i, bQ.repr (q z) i • u i
    have hwA : w ∈ Submodule.span ℂ A := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩))
    have hzw_ker : z - w ∈ LinearMap.ker q := by
      simp only [LinearMap.mem_ker, map_sub, w, map_sum, map_smul, hu', bQ.sum_repr, sub_self]
    have hzw_eq : z - w = ∑ k, bK.repr ⟨z - w, hzw_ker⟩ k • (bK k : X ⧸ S') := by
      have h1 := congrArg (LinearMap.ker q).subtype (bK.sum_repr ⟨z - w, hzw_ker⟩)
      rw [map_sum] at h1; simp only [map_smul, Submodule.coe_subtype] at h1; exact h1.symm
    have hzwA : z - w ∈ Submodule.span ℂ A := hzw_eq ▸ Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_right _ ⟨k, rfl⟩))
    exact (sub_add_cancel z w) ▸ Submodule.add_mem _ hzwA hwA
  have : FiniteDimensional ℂ (Submodule.span ℂ A) := FiniteDimensional.span_of_finite ℂ hA_fin
  exact Module.Finite.equiv (LinearEquiv.ofTop (Submodule.span ℂ A) hA_top)

private lemma exists_outer_hyperplane_step {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Y S : Submodule ℂ X}
    (hY_closed : IsClosed (Y : Set X)) (hY_not_codim : ¬ FiniteDimensional ℂ (X ⧸ Y))
    (hYS : Y ≤ S) (hSt : S ≠ ⊤) (hSc : IsClosed (S : Set X)) (hSfd : FiniteDimensional ℂ (X ⧸ S)) :
    ∃ S' : Submodule ℂ X, S' < S ∧ (S'.comap S.subtype).ClosedComplemented ∧
      Y ≤ S' ∧ S' ≠ ⊤ ∧ IsClosed (S' : Set X) ∧ FiniteDimensional ℂ (X ⧸ S') := by
  let YS : Submodule ℂ S := Y.comap S.subtype
  have hYS_closed : IsClosed (YS : Set S) := hY_closed.preimage continuous_subtype_val
  have hYS_top : YS ≠ ⊤ := fun htop => by
    have hSY : S ≤ Y := fun x hx => (htop ▸ Submodule.mem_top : (⟨x, hx⟩ : S) ∈ YS)
    exact hY_not_codim (le_antisymm hYS hSY ▸ hSfd)
  obtain ⟨HS, hYSHS, hHSt, hHSc, hHScompl, hHSfd⟩ :=
    exists_closed_hyperplane_superset hYS_closed hYS_top
  let S' : Submodule ℂ X := HS.map S.subtype
  have hS'S : S' ≤ S := Submodule.map_subtype_le S HS
  have hcomap_eq : S'.comap S.subtype = HS := by
    ext s; simp only [Submodule.mem_comap, Submodule.coe_subtype, S', Submodule.mem_map]
    exact ⟨fun ⟨t, ht, hts⟩ => Subtype.ext hts ▸ ht, fun hs => ⟨s, hs, rfl⟩⟩
  have hlt : S' < S := lt_of_le_of_ne hS'S fun heq => hHSt <| eq_top_iff.mpr fun s _ => by
    have hs_mem : s ∈ S'.comap S.subtype := heq.symm ▸ s.2; rwa [hcomap_eq] at hs_mem
  have hS'_closed : IsClosed (S' : Set X) := by
    obtain ⟨T, hTc, hpre⟩ := isClosed_induced_iff.mp hHSc
    have hset : (S' : Set X) = (S : Set X) ∩ T := by
      ext x; refine ⟨fun ⟨s, hs, hsx⟩ => ?_, fun ⟨hxS, hxT⟩ => ?_⟩
      · have hsT : s ∈ Subtype.val ⁻¹' T := by rw [hpre]; exact hs
        exact hsx ▸ ⟨s.2, hsT⟩
      · have hs : (⟨x, hxS⟩ : S) ∈ HS := by
          change (⟨x, hxS⟩ : S) ∈ (HS : Set S); rw [← hpre]; exact hxT
        exact ⟨⟨x, hxS⟩, hs, rfl⟩
    exact hset ▸ hSc.inter hTc
  have : FiniteDimensional ℂ (X ⧸ S) := hSfd
  have : FiniteDimensional ℂ (S ⧸ S'.comap S.subtype) := hcomap_eq.symm ▸ hHSfd
  exact ⟨S', hlt, hcomap_eq.symm ▸ hHScompl, fun y hy => ⟨⟨y, hYS hy⟩, hYSHS hy, rfl⟩,
    fun htop => hSt (top_unique (htop ▸ hS'S)), hS'_closed,
    finiteDimensional_quotient_of_step hS'S⟩

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- For an uncomplemented proper nonzero closed subspace `Y` of a complex Banach space `X`
(where `Y ≠ ⊥` and `Y ≠ ⊤` automatically imply `2 ≤ topDim ℂ X`), there exist a strictly
increasing sequence `Yseq` and a strictly decreasing sequence `YhatSeq` in $\widehat{\mathcal{K}}$
sandwiching `Y` such that each `Yseq n` is topologically complemented in `Yseq (n + 1)` and each
`YhatSeq (n + 1)` is topologically complemented in `YhatSeq n`. -/
theorem exists_properComplemented_towers {Y : Submodule ℂ X}
    (hY_closed : IsClosed (Y : Set X)) (hY_bot : Y ≠ ⊥) (hY_top : Y ≠ ⊤)
    (hY_uncompl : Y ∉ properComplementedSubspaces ℂ X) :
    ∃ Yseq YhatSeq : ℕ → Submodule ℂ X,
      StrictMono Yseq ∧ StrictAnti YhatSeq ∧
        (∀ n, Yseq n ∈ properComplementedSubspaces ℂ X ∧
          YhatSeq n ∈ properComplementedSubspaces ℂ X) ∧
        (∀ n, Yseq n ≤ Y ∧ Y ≤ YhatSeq n) ∧
        (∀ n, ((Yseq n).comap (Yseq (n + 1)).subtype).ClosedComplemented) ∧
        (∀ n, ((YhatSeq (n + 1)).comap (YhatSeq n).subtype).ClosedComplemented) := by
  classical
  have hY_not_fd : ¬ FiniteDimensional ℂ Y := fun hfd =>
    hY_uncompl (mem_properComplementedSubspaces_of_finiteDimensional hY_bot hY_top)
  have hY_not_codim : ¬ FiniteDimensional ℂ (X ⧸ Y) := fun hfd =>
    hY_uncompl (mem_properComplementedSubspaces_of_finiteDimensional_quotient
      hY_closed hY_bot hY_top)
  have hex_inner : ∀ S : Submodule ℂ X, S ≤ Y → S ≠ ⊥ → FiniteDimensional ℂ S →
      ∃ S' : Submodule ℂ X, S < S' ∧ S' ≤ Y ∧ S' ≠ ⊥ ∧ FiniteDimensional ℂ S' :=
    fun S hSY hSb hSf => by
      have hex_next : ∃ v : X, v ∈ Y ∧ v ∉ S := by
        by_contra hall; push Not at hall; exact hY_not_fd (le_antisymm hall hSY ▸ hSf)
      rcases hex_next with ⟨v, hvY, hvS⟩
      have : FiniteDimensional ℂ S := hSf
      have : FiniteDimensional ℂ (Submodule.span ℂ ({v} : Set X)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
      refine ⟨S ⊔ Submodule.span ℂ ({v} : Set X), lt_of_le_of_ne le_sup_left fun heq => hvS ?_,
        sup_le hSY (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvY)),
        fun hbot => hSb (le_bot_iff.mp (le_sup_left.trans hbot.le)), inferInstance⟩
      have hmem : v ∈ S ⊔ Submodule.span ℂ ({v} : Set X) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
      rwa [← heq] at hmem
  obtain ⟨v0, hv0Y, hv00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY_bot
  let towerInner : ℕ → {S : Submodule ℂ X // S ≤ Y ∧ S ≠ ⊥ ∧ FiniteDimensional ℂ S} :=
    Nat.rec ⟨Submodule.span ℂ ({v0} : Set X),
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0Y),
      fun hbot => hv00 ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self v0)),
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v0)⟩ fun _ ih =>
      let hex := hex_inner ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  obtain ⟨S0, hS0Y, hS0t, hS0c, -, hS0fd⟩ := exists_closed_hyperplane_superset hY_closed hY_top
  let towerOuter : ℕ →
      {S : Submodule ℂ X // Y ≤ S ∧ S ≠ ⊤ ∧ IsClosed (S : Set X) ∧ FiniteDimensional ℂ (X ⧸ S)} :=
    Nat.rec ⟨S0, hS0Y, hS0t, hS0c, hS0fd⟩ fun _ ih =>
      let hex := exists_outer_hyperplane_step hY_closed hY_not_codim
        ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).2.2⟩
  let Yseq : ℕ → Submodule ℂ X := fun n => (towerInner n).1
  let YhatSeq : ℕ → Submodule ℂ X := fun n => (towerOuter n).1
  refine ⟨Yseq, YhatSeq,
    strictMono_nat_of_lt_succ fun n => (Classical.choose_spec (hex_inner _ (towerInner n).2.1
      (towerInner n).2.2.1 (towerInner n).2.2.2)).1,
    strictAnti_nat_of_succ_lt fun n => (Classical.choose_spec (exists_outer_hyperplane_step
      hY_closed hY_not_codim (towerOuter n).2.1 (towerOuter n).2.2.1
      (towerOuter n).2.2.2.1 (towerOuter n).2.2.2.2)).1,
    fun n => ⟨?_, ?_⟩, fun n => ⟨(towerInner n).2.1, (towerOuter n).2.1⟩, fun n => ?_,
    fun n => (Classical.choose_spec (exists_outer_hyperplane_step hY_closed hY_not_codim
      (towerOuter n).2.1 (towerOuter n).2.2.1 (towerOuter n).2.2.2.1 (towerOuter n).2.2.2.2)).2.1⟩
  · have : FiniteDimensional ℂ (Yseq n) := (towerInner n).2.2.2
    exact mem_properComplementedSubspaces_of_finiteDimensional (towerInner n).2.2.1
      fun ht => hY_top (top_unique (ht ▸ (towerInner n).2.1))
  · have : FiniteDimensional ℂ (X ⧸ YhatSeq n) := (towerOuter n).2.2.2.2
    exact mem_properComplementedSubspaces_of_finiteDimensional_quotient (towerOuter n).2.2.2.1
      (fun hb => hY_bot (le_bot_iff.mp ((towerOuter n).2.1.trans hb.le))) (towerOuter n).2.2.1
  · have : FiniteDimensional ℂ (Yseq (n + 1)) := (towerInner (n + 1)).2.2.2
    exact .of_finiteDimensional _

/-- For any closed proper nonzero subspace `Y` of a complex Banach space `X` (where `Y ≠ ⊥` and
`Y ≠ ⊤` entail `2 ≤ topDim ℂ X`), there exist $Y_0, \widehat{Y} \in \widehat{\mathcal{K}}$
satisfying $Y_0 \subseteq Y \subseteq \widehat{Y}$. -/
theorem exists_properComplemented_sandwich {Y : Submodule ℂ X}
    (hY_closed : IsClosed (Y : Set X)) (hY_bot : Y ≠ ⊥) (hY_top : Y ≠ ⊤) :
    ∃ Y₀ Yhat : Submodule ℂ X, Y₀ ∈ properComplementedSubspaces ℂ X ∧
      Yhat ∈ properComplementedSubspaces ℂ X ∧ Y₀ ≤ Y ∧ Y ≤ Yhat := by
  by_cases hY : Y ∈ properComplementedSubspaces ℂ X
  · exact ⟨Y, Y, hY, hY, le_rfl, le_rfl⟩
  · obtain ⟨Yseq, YhatSeq, -, -, hmem, hle, -, -⟩ :=
      exists_properComplemented_towers hY_closed hY_bot hY_top hY
    exact ⟨Yseq 0, YhatSeq 0, (hmem 0).1, (hmem 0).2, (hle 0).1, (hle 0).2⟩

/-- For any closed proper nonzero subspace `Y` of a complex Banach space `X`, there exists a
nonzero continuous idempotent operator vanishing on `Y`. -/
theorem exists_nonzero_idempotent_vanishing_on {Y : Submodule ℂ X}
    (hY_closed : IsClosed (Y : Set X)) (hY_bot : Y ≠ ⊥) (hY_top : Y ≠ ⊤) :
    ∃ A ∈ idempotents (X →L[ℂ] X), A ≠ 0 ∧ ∀ y ∈ Y, A y = 0 := by
  obtain ⟨_, Yhat, -, hYhat, -, hYYhat⟩ :=
    exists_properComplemented_sandwich hY_closed hY_bot hY_top
  obtain ⟨Z, hYZ⟩ := mem_properComplementedSubspaces_iff_exists_isProperTopCompl.mp hYhat
  let A : X →L[ℂ] X := Z.projectionL Yhat hYZ.isTopCompl.symm
  refine ⟨A, mem_idempotents_iff.mpr (Submodule.isIdempotentElem_projectionL _), ?_,
    fun y hy => Submodule.projectionL_apply_eq_zero_of_mem_right hYZ.isTopCompl.symm (hYYhat hy)⟩
  obtain ⟨z, hzZ, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hYZ.ne_bot_right
  intro hA0; have hAz : A z = z := Submodule.projectionL_apply_left hYZ.isTopCompl.symm ⟨z, hzZ⟩
  rw [hA0, zero_apply] at hAz; exact hz0 hAz.symm

/-- For any closed proper nonzero subspace `Y` of a complex Banach space `X`, there exist
continuous idempotents `T₀ ≠ 0` and `T₁ ≠ .id ℂ X` with
$\mathcal{R}(T_0) \subseteq Y \subseteq \mathcal{R}(T_1)$. -/
theorem exists_idempotent_range_sandwich {Y : Submodule ℂ X}
    (hY_closed : IsClosed (Y : Set X)) (hY_bot : Y ≠ ⊥) (hY_top : Y ≠ ⊤) :
    ∃ T₀ ∈ idempotents (X →L[ℂ] X), ∃ T₁ ∈ idempotents (X →L[ℂ] X), T₀ ≠ 0 ∧ T₁ ≠ .id ℂ X ∧
      LinearMap.range (T₀ : X →ₗ[ℂ] X) ≤ Y ∧ Y ≤ LinearMap.range (T₁ : X →ₗ[ℂ] X) := by
  obtain ⟨Y₀, Yhat, hY₀, hYhat, hY₀Y, hYYhat⟩ :=
    exists_properComplemented_sandwich hY_closed hY_bot hY_top
  obtain ⟨Z₀, hZ₀⟩ := mem_properComplementedSubspaces_iff_exists_isProperTopCompl.mp hY₀
  obtain ⟨Z₁, hZ₁⟩ := mem_properComplementedSubspaces_iff_exists_isProperTopCompl.mp hYhat
  let T₀ : X →L[ℂ] X := Y₀.projectionL Z₀ hZ₀.isTopCompl
  let T₁ : X →L[ℂ] X := Yhat.projectionL Z₁ hZ₁.isTopCompl
  refine ⟨T₀, mem_idempotents_iff.mpr (Submodule.isIdempotentElem_projectionL _),
    T₁, mem_idempotents_iff.mpr (Submodule.isIdempotentElem_projectionL _), ?_, ?_,
    by simpa [T₀, Submodule.range_projectionL] using hY₀Y,
    by simpa [T₁, Submodule.range_projectionL] using hYYhat⟩
  · intro h0; apply hZ₀.ne_bot_left; rw [← Submodule.range_projectionL hZ₀.isTopCompl]
    change LinearMap.range (T₀ : X →ₗ[ℂ] X) = ⊥; rw [h0]; exact LinearMap.range_zero
  · intro h1; apply hZ₁.ne_top_left; rw [← Submodule.range_projectionL hZ₁.isTopCompl]
    change LinearMap.range (T₁ : X →ₗ[ℂ] X) = ⊤; rw [h1]; exact LinearMap.range_id

end SandwichesAndTowers

/-! ### 3. Basic Properties of Idempotents, Products, and Annihilators -/

section IdempotentProductsAndAnnihilators

/-- Every nontrivial continuous idempotent operator `Q` (`Q ≠ 0` and `Q ≠ .id ℂ X`) on a complex
normed space decomposes `X` as the proper topological direct sum `range Q ⊕ ker Q`. -/
theorem isProperTopCompl_range_ker_of_mem_idempotents {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {Q : X →L[ℂ] X}
    (hQ : Q ∈ idempotents (X →L[ℂ] X)) (hQ0 : Q ≠ 0) (hQ1 : Q ≠ .id ℂ X) :
    IsProperTopCompl (LinearMap.range (Q : X →ₗ[ℂ] X)) (LinearMap.ker (Q : X →ₗ[ℂ] X)) := by
  have hidem : IsIdempotentElem Q := mem_idempotents_iff.mp hQ
  refine IsTopCompl.isProperTopCompl_of_ne_bot_of_ne_top hidem.isTopCompl ?_ ?_
  · intro hbot; apply hQ0; ext x
    have hx : Q x ∈ (⊥ : Submodule ℂ X) := hbot ▸ ⟨x, rfl⟩; simpa using hx
  · intro htop; apply hQ1; ext x
    rcases (htop ▸ Submodule.mem_top : x ∈ LinearMap.range (Q : X →ₗ[ℂ] X)) with ⟨y, rfl⟩
    exact DFunLike.congr_fun hidem y

private lemma list_ofFn_prod_eq_first_mul {R : Type*} [Semiring R] :
    ∀ {p : ℕ} (hp : 1 ≤ p) (Q : Fin p → R), ∃ C : R, (List.ofFn Q).prod = Q ⟨0, by omega⟩ * C
  | 0, hp, _ => absurd hp (by omega)
  | m + 1, _, Q =>
    ⟨(List.ofFn (fun i : Fin m => Q i.succ)).prod, by rw [List.ofFn_succ, List.prod_cons]; rfl⟩

private lemma list_ofFn_prod_eq_mul_last {R : Type*} [Semiring R] :
    ∀ {p : ℕ} (hp : 1 ≤ p) (Q : Fin p → R), ∃ B : R, (List.ofFn Q).prod = B * Q ⟨p - 1, by omega⟩
  | 0, hp, _ => absurd hp (by omega)
  | 1, _, Q => ⟨1, by simp [List.ofFn_succ]⟩
  | m + 2, _, Q => by
    obtain ⟨B', hB'⟩ := list_ofFn_prod_eq_mul_last (p := m + 1) (by omega) (fun i => Q i.succ)
    exact ⟨Q 0 * B', by rw [List.ofFn_succ, List.prod_cons, hB', mul_assoc]; rfl⟩

/-- Kernel and range bounds for an element `F` of $\mathcal{F}$ factored into `p ≥ 1` nontrivial
continuous idempotents `Q₀, ..., Q_{p-1}`. -/
theorem properIdempotentProducts_factor_properties {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {F : X →L[ℂ] X}
    (hF : F ∈ properIdempotentProducts (X →L[ℂ] X)) {p : ℕ} (hp : 1 ≤ p) {Q : Fin p → X →L[ℂ] X}
    (hQ : ∀ j : Fin p, Q j ∈ idempotents (X →L[ℂ] X) ∧ Q j ≠ 0 ∧ Q j ≠ .id ℂ X)
    (hprod : (List.ofFn Q).prod = F) :
    LinearMap.ker (Q ⟨p - 1, by omega⟩ : X →ₗ[ℂ] X) ≤ LinearMap.ker (F : X →ₗ[ℂ] X) ∧
      LinearMap.range (F : X →ₗ[ℂ] X) ≠ ⊥ ∧
      LinearMap.range (F : X →ₗ[ℂ] X) ≤ LinearMap.range (Q ⟨0, by omega⟩ : X →ₗ[ℂ] X) ∧
      LinearMap.ker (F : X →ₗ[ℂ] X) ≠ ⊥ ∧
      (LinearMap.range (F : X →ₗ[ℂ] X)).topologicalClosure ≠ ⊤ := by
  have hF0 : F ≠ 0 := (mem_properIdempotentProducts_iff.mp hF).2.1
  obtain ⟨B, hB⟩ := list_ofFn_prod_eq_mul_last hp Q
  obtain ⟨C, hC⟩ := list_ofFn_prod_eq_first_mul hp Q
  have hker_le :
      LinearMap.ker (Q ⟨p - 1, by omega⟩ : X →ₗ[ℂ] X) ≤ LinearMap.ker (F : X →ₗ[ℂ] X) := by
    intro x hx; have hx0 : Q ⟨p - 1, by omega⟩ x = 0 := hx
    change F x = 0; rw [← hprod, hB]; change B (Q ⟨p - 1, by omega⟩ x) = 0; rw [hx0, map_zero]
  have hrange_ne_bot : LinearMap.range (F : X →ₗ[ℂ] X) ≠ ⊥ := by
    intro hbot; apply hF0; ext x
    have hx : F x ∈ (⊥ : Submodule ℂ X) := hbot ▸ ⟨x, rfl⟩; simpa using hx
  have hrange_le :
      LinearMap.range (F : X →ₗ[ℂ] X) ≤ LinearMap.range (Q ⟨0, by omega⟩ : X →ₗ[ℂ] X) := by
    rintro _ ⟨x, rfl⟩; change F x ∈ _; rw [← hprod, hC]; exact ⟨C x, rfl⟩
  let iLast : Fin p := ⟨p - 1, by omega⟩; let iFirst : Fin p := ⟨0, by omega⟩
  have hLast := isProperTopCompl_range_ker_of_mem_idempotents
    (hQ iLast).1 (hQ iLast).2.1 (hQ iLast).2.2
  have hFirst := isProperTopCompl_range_ker_of_mem_idempotents
    (hQ iFirst).1 (hQ iFirst).2.1 (hQ iFirst).2.2
  have hcl_le := Submodule.topologicalClosure_minimal _ hrange_le hFirst.isClosed_left
  exact ⟨hker_le, hrange_ne_bot, hrange_le,
    fun hbot => hLast.ne_bot_right (le_bot_iff.mp (hker_le.trans hbot.le)),
    fun htop => hFirst.ne_top_left (top_unique (htop ▸ hcl_le))⟩

/-- Every element `F` of $\mathcal{F}$ has nontrivial kernel, nonzero range, and non-dense range. -/
theorem ker_range_closure_of_mem_properIdempotentProducts {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {F : X →L[ℂ] X}
    (hF : F ∈ properIdempotentProducts (X →L[ℂ] X)) :
    LinearMap.ker (F : X →ₗ[ℂ] X) ≠ ⊥ ∧ LinearMap.range (F : X →ₗ[ℂ] X) ≠ ⊥ ∧
      (LinearMap.range (F : X →ₗ[ℂ] X)).topologicalClosure ≠ ⊤ := by
  obtain ⟨p, hp, Q, hQ, hprod⟩ := exists_nontrivial_factors_of_mem_properIdempotentProducts hF
  have hQ' : ∀ j : Fin p, Q j ∈ idempotents (X →L[ℂ] X) ∧ Q j ≠ 0 ∧ Q j ≠ .id ℂ X :=
    fun j => ⟨mem_idempotents_iff.mpr (hQ j).1, (hQ j).2.1, (hQ j).2.2⟩
  obtain ⟨-, hr_bot, -, hk_bot, hcl_top⟩ :=
    properIdempotentProducts_factor_properties hF hp hQ' hprod
  exact ⟨hk_bot, hr_bot, hcl_top⟩

/-- On any complex normed space, `T` has a nonzero right annihilator if and only if `ker T ≠ ⊥`. -/
theorem hasNonzeroRightAnnihilator_iff_ker_ne_bot {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (T : X →L[ℂ] X) :
    HasNonzeroRightAnnihilator T ↔ LinearMap.ker (T : X →ₗ[ℂ] X) ≠ ⊥ := by
  rw [hasNonzeroRightAnnihilator_iff]
  constructor
  · rintro ⟨B, hB0, hTB⟩
    have hex : ∃ x : X, B x ≠ 0 := by
      by_contra hall; push Not at hall; exact hB0 (ContinuousLinearMap.ext hall)
    obtain ⟨x, hx⟩ := hex
    intro hbot
    exact hx ((Submodule.mem_bot ℂ).mp (hbot ▸ (DFunLike.congr_fun hTB x : B x ∈ LinearMap.ker _)))
  · intro hker
    obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨f, -, hfv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv0)
    let B : X →L[ℂ] X := f.smulRight v
    refine ⟨B, fun hB0 => ?_, ?_⟩
    · have hBv : B v = 0 := by simp [hB0]
      change f v • v = 0 at hBv; rw [hfv, smul_eq_zero] at hBv
      exact hBv.elim (fun hn => (norm_ne_zero_iff.mpr hv0) (Complex.ofReal_eq_zero.mp hn)) hv0
    · ext x; change T (f x • v) = 0; have hTv : T v = 0 := hv_ker; rw [map_smul, hTv, smul_zero]

section BanachAnnihilators

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- On a complex Banach space, for any nonzero operator `T`, having a nonzero left annihilator,
having a nonzero idempotent left annihilator, and having non-dense range are equivalent. -/
theorem leftAnnihilator_tfae {T : X →L[ℂ] X} (hT : T ≠ 0) :
    [HasNonzeroLeftAnnihilator T, HasNonzeroIdempotentLeftAnnihilator T,
      (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≠ ⊤].TFAE := by
  tfae_have 2 → 1 := fun h => h.hasNonzeroLeftAnnihilator
  tfae_have 1 → 3 := by
    intro h htop; rcases hasNonzeroLeftAnnihilator_iff.mp h with ⟨A, hA0, hAT⟩
    have hr_le : LinearMap.range (T : X →ₗ[ℂ] X) ≤ LinearMap.ker (A : X →ₗ[ℂ] X) := by
      rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hAT x
    have hker_top : LinearMap.ker (A : X →ₗ[ℂ] X) = ⊤ :=
      top_unique (htop ▸ Submodule.topologicalClosure_minimal _ hr_le A.isClosed_ker)
    exact hA0 (ContinuousLinearMap.ext fun x => LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top))
  tfae_have 3 → 2 := by
    intro hcl_top
    let K₁ := (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure
    have hK₁_bot : K₁ ≠ ⊥ := fun hbot => hT <| ContinuousLinearMap.ext fun x =>
      (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
    obtain ⟨B, hB_idem, hB0, hB_vanish⟩ := exists_nonzero_idempotent_vanishing_on
      (Submodule.isClosed_topologicalClosure _) hK₁_bot hcl_top
    exact hasNonzeroIdempotentLeftAnnihilator_iff.mpr ⟨B, hB0, mem_idempotents_iff.mp hB_idem,
      ContinuousLinearMap.ext fun x => hB_vanish (T x) (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)⟩
  tfae_finish

theorem hasNonzeroLeftAnnihilator_iff_idempotent {T : X →L[ℂ] X} (hT : T ≠ 0) :
    HasNonzeroLeftAnnihilator T ↔ HasNonzeroIdempotentLeftAnnihilator T :=
  (leftAnnihilator_tfae hT).out 1 2

theorem hasNonzeroLeftAnnihilator_iff_topologicalClosure_range_ne_top {T : X →L[ℂ] X}
    (hT : T ≠ 0) :
    HasNonzeroLeftAnnihilator T ↔ (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≠ ⊤ :=
  (leftAnnihilator_tfae hT).out 1 3

theorem hasNonzeroIdempotentLeftAnnihilator_iff_topologicalClosure_range_ne_top {T : X →L[ℂ] X}
    (hT : T ≠ 0) :
    HasNonzeroIdempotentLeftAnnihilator T ↔
      (LinearMap.range (T : X →ₗ[ℂ] X)).topologicalClosure ≠ ⊤ :=
  (leftAnnihilator_tfae hT).out 2 3

/-- On a complex Banach space, for any operator `T`, having a nonzero right annihilator, having a
nonzero idempotent right annihilator, and having a nontrivial kernel are equivalent. -/
theorem rightAnnihilator_tfae (T : X →L[ℂ] X) :
    [HasNonzeroRightAnnihilator T, HasNonzeroIdempotentRightAnnihilator T,
      LinearMap.ker (T : X →ₗ[ℂ] X) ≠ ⊥].TFAE := by
  tfae_have 2 → 1 := fun h => h.hasNonzeroRightAnnihilator
  tfae_have 1 → 3 := (hasNonzeroRightAnnihilator_iff_ker_ne_bot T).mp
  tfae_have 3 → 2 := by
    intro hker_bot; by_cases hT0 : T = 0
    · subst hT0; obtain ⟨x₀, -, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_bot
      exact hasNonzeroIdempotentRightAnnihilator_iff.mpr
        ⟨1, fun h10 => hx₀ (DFunLike.congr_fun h10 x₀), IsIdempotentElem.one, zero_mul 1⟩
    · have hker_top : LinearMap.ker (T : X →ₗ[ℂ] X) ≠ ⊤ := fun htop =>
        hT0 (ContinuousLinearMap.ext fun x => LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
      obtain ⟨T₀, hT₀_idem, -, -, hT₀_ne0, -, hT₀_range, -⟩ :=
        exists_idempotent_range_sandwich T.isClosed_ker hker_bot hker_top
      exact hasNonzeroIdempotentRightAnnihilator_iff.mpr
        ⟨T₀, hT₀_ne0, mem_idempotents_iff.mp hT₀_idem,
          ContinuousLinearMap.ext fun x => LinearMap.mem_ker.mp (hT₀_range ⟨x, rfl⟩)⟩
  tfae_finish

theorem hasNonzeroRightAnnihilator_iff_idempotent (T : X →L[ℂ] X) :
    HasNonzeroRightAnnihilator T ↔ HasNonzeroIdempotentRightAnnihilator T :=
  (rightAnnihilator_tfae T).out 1 2

theorem hasNonzeroIdempotentRightAnnihilator_iff_ker_ne_bot (T : X →L[ℂ] X) :
    HasNonzeroIdempotentRightAnnihilator T ↔ LinearMap.ker (T : X →ₗ[ℂ] X) ≠ ⊥ :=
  (rightAnnihilator_tfae T).out 2 3

/-- Every operator in $\mathcal{F}$ on a complex Banach space admits both a nonzero idempotent
left annihilator and a nonzero idempotent right annihilator. -/
theorem hasNonzeroIdempotentAnnihilators_of_mem_properIdempotentProducts {F : X →L[ℂ] X}
    (hF : F ∈ properIdempotentProducts (X →L[ℂ] X)) :
    HasNonzeroIdempotentLeftAnnihilator F ∧ HasNonzeroIdempotentRightAnnihilator F := by
  have hF0 : F ≠ 0 := (mem_properIdempotentProducts_iff.mp hF).2.1
  obtain ⟨hker, -, hcl⟩ := ker_range_closure_of_mem_properIdempotentProducts hF
  exact ⟨(hasNonzeroIdempotentLeftAnnihilator_iff_topologicalClosure_range_ne_top hF0).mpr hcl,
    (hasNonzeroIdempotentRightAnnihilator_iff_ker_ne_bot F).mpr hker⟩

end BanachAnnihilators

/-- On $\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`), nontriviality of the kernel, non-invertibility
in $\mathcal{B}(\mathbb{C}^n)$, and properness of the range are equivalent (holding for every
`n : ℕ`, in particular `2 ≤ n`). -/
theorem euclideanSpace_singular_tfae {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    [LinearMap.ker (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ≠ ⊥, ¬ IsUnit T,
      LinearMap.range (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ≠ ⊤].TFAE := by
  let E := EuclideanSpace ℂ (Fin n)
  have hinj_surj : LinearMap.ker (T : E →ₗ[ℂ] E) = ⊥ ↔ LinearMap.range (T : E →ₗ[ℂ] E) = ⊤ := by
    rw [LinearMap.ker_eq_bot, LinearMap.range_eq_top]; exact LinearMap.injective_iff_surjective
  have hinj_unit : LinearMap.ker (T : E →ₗ[ℂ] E) = ⊥ ↔ IsUnit T := by
    refine ⟨fun hker => ?_, fun ⟨u, hTu⟩ => ?_⟩
    · have hinj : Function.Injective (T : E →ₗ[ℂ] E) := LinearMap.ker_eq_bot.mp hker
      let e : E ≃L[ℂ] E := (LinearEquiv.ofBijective (T : E →ₗ[ℂ] E)
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
      exact ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext e.apply_symm_apply,
        ContinuousLinearMap.ext e.symm_apply_apply⟩, rfl⟩
    · subst hTu; rw [LinearMap.ker_eq_bot']; intro x hx
      have hx' : (u : E →L[ℂ] E) x = 0 := hx
      have h1 : (↑(u⁻¹) * ↑u : E →L[ℂ] E) x = 0 := by
        change (↑(u⁻¹) : E →L[ℂ] E) ((u : E →L[ℂ] E) x) = 0; rw [hx', map_zero]
      simpa [Units.inv_mul] using h1
  tfae_have 1 ↔ 2 := hinj_unit.not
  tfae_have 1 ↔ 3 := hinj_surj.not
  tfae_finish

/-- Every operator on `EuclideanSpace ℂ (Fin n)` has closed range. -/
theorem isClosed_range_euclideanSpace {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    IsClosed ((LinearMap.range (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) :
      Set (EuclideanSpace ℂ (Fin n))) :=
  (LinearMap.range
    (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))).isClosed_of_finiteDimensional

/-- On `EuclideanSpace ℂ (Fin n)` with `2 ≤ n`, an operator has a nonzero left annihilator if and
only if it has a nonzero right annihilator. -/
theorem euclideanSpace_hasNonzeroLeftAnnihilator_iff_right {n : ℕ} (hn : 2 ≤ n)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    HasNonzeroLeftAnnihilator T ↔ HasNonzeroRightAnnihilator T := by
  by_cases hT : T = 0
  · subst hT
    have h1_ne : (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≠ 0 := fun h0 => by
      let i0 : Fin n := ⟨0, by omega⟩
      have hi := congr_arg (fun v : EuclideanSpace ℂ (Fin n) => v i0)
        (DFunLike.congr_fun h0 (EuclideanSpace.single i0 (1 : ℂ)))
      simp at hi
    exact ⟨fun _ => hasNonzeroRightAnnihilator_iff.mpr ⟨1, h1_ne, zero_mul 1⟩,
      fun _ => hasNonzeroLeftAnnihilator_iff.mpr ⟨1, h1_ne, mul_zero 1⟩⟩
  · rw [hasNonzeroLeftAnnihilator_iff_topologicalClosure_range_ne_top hT,
      (isClosed_range_euclideanSpace T).submodule_topologicalClosure_eq,
      hasNonzeroRightAnnihilator_iff_ker_ne_bot]
    exact (euclideanSpace_singular_tfae T).out 3 1

end IdempotentProductsAndAnnihilators

end Papers.arxiv_2411_10118
