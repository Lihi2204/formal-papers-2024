module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import PaperLib.Analysis.OperatorTheory.ElementaryOperator.LocalAlgebraic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Local Linear Dependence and Semilinear Duality on Banach Spaces

This module formalizes, under standard Lean axioms, the two linear-algebraic and
functional-analytic engines invoked in the classification of maps preserving the ascent or descent
of triple Jordan products (`arXiv:2402.19130`):

1. **Local linear dependence** (Brešar–Šemrl / Li–Šemrl–Sze): on a vector space `V` of dimension at
   least `3` over a characteristic-zero field `K`, any pair of linear endomorphisms `A, B` with
   `B x ∈ span {x, A x}` for every `x : V` satisfies `B = u • 1 + v • A` for some `u, v : K`.
2. **Semilinear automatic continuity, duality, and reflexivity** (Du–Hou–Bai): using infinite
   normalized biorthogonal sequences in an infinite-dimensional Banach space `X` over `ℝ` or `ℂ`,
   any bijective semilinear map `A : X ≃ₛₗ[τ] X` or `B : X ≃ₛₗ[τ₁] X*` that matches kernels of
   continuous functionals forces `τ` to be the identity or conjugation and upgrades via the closed
   graph theorem to a bounded linear or conjugate-linear isomorphism. In the dual case, this also
   forces `X` to be reflexive and produces a pre-adjoint isomorphism `E : X* ≃L[𝕜] X` (or
   `X* ≃L⋆[𝕜] X`) conjugating the adjoint of every rank-one operator `smulRight f x` to
   `smulRight (B x) (E f)`. Finite-dimensional and purely algebraic counterparts for arbitrary
   field automorphisms are also provided.

## Main declarations

- `Papers.arxiv_2402_19130.exists_eq_smul_one_of_forall_mem_span_singleton`,
  `Papers.arxiv_2402_19130.exists_eq_smul_one_add_smul_of_forall_mem_span`,
  `Papers.arxiv_2402_19130.exists_eq_smul_id_clm_of_forall_mem_span_singleton`,
  `Papers.arxiv_2402_19130.exists_eq_smul_id_add_smul_clm_of_forall_mem_span`
- `Papers.arxiv_2402_19130.exists_biorthogonal_seq`
- `Papers.arxiv_2402_19130.exists_ne_zero_mul_map_of_ker_iff`,
  `Papers.arxiv_2402_19130.exists_norm_map_le_of_forall_dual_bound`,
  `Papers.arxiv_2402_19130.ringHom_eq_id_or_conj_of_bddOn_closedBall`
- `Papers.arxiv_2402_19130.upgrade_direct_semilinear_banach`,
  `Papers.arxiv_2402_19130.direct_linear_rankOne_conj`,
  `Papers.arxiv_2402_19130.direct_antilinear_rankOne_conj`,
  `Papers.arxiv_2402_19130.upgrade_dual_semilinear_banach`
- `Papers.arxiv_2402_19130.direct_semilinear_rankOne_conj_alg`,
  `Papers.arxiv_2402_19130.dual_semilinear_preAdjoint_alg`,
  `Papers.arxiv_2402_19130.direct_semilinear_rankOne_conj_finDim`,
  `Papers.arxiv_2402_19130.dual_semilinear_preAdjoint_finDim`

## Source correspondence

- `main.tex`:
  - Section 2, proof of `lem:N1` (citing Lemma 2.4 of Li–Šemrl–Sze [9]):
    `exists_eq_smul_one_add_smul_of_forall_mem_span`,
    `exists_eq_smul_id_add_smul_clm_of_forall_mem_span`.
  - Section 2, Step 5 in the proof of `prop:DHB` (citing Claim 4 of Lemma 2.2 of Du–Hou–Bai [6]):
    `exists_biorthogonal_seq`, `ringHom_eq_id_or_conj_of_bddOn_closedBall`,
    `upgrade_direct_semilinear_banach`, `upgrade_dual_semilinear_banach`,
    `direct_semilinear_rankOne_conj_finDim`, `dual_semilinear_preAdjoint_finDim`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Projectivization

namespace Papers.arxiv_2402_19130

/-! ### Part 1: Local Linear Dependence of Operators -/

section LocalLinearDependence

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma mem_span_pair_iff {x y z : V} :
    z ∈ Submodule.span K ({x, y} : Set V) ↔ ∃ a b : K, z = a • x + b • y := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

private lemma mem_span_triple_iff {x y z w : V} :
    w ∈ Submodule.span K ({x, y, z} : Set V) ↔ ∃ a b c : K, w = a • x + b • y + c • z := by
  rw [show ({x, y, z} : Set V) = insert x {y, z} from rfl, Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, u, hu, rfl⟩
    obtain ⟨b, c, rfl⟩ := mem_span_pair_iff.mp hu
    exact ⟨a, b, c, by abel⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨a, b • y + c • z, mem_span_pair_iff.mpr ⟨b, c, rfl⟩, by abel⟩

private lemma eq_zero_of_smul_add_smul_eq_zero {x y : V} (hx : x ≠ 0)
    (hy : y ∉ K ∙ x) {a b : K} (h : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    apply hy
    rw [Submodule.mem_span_singleton]
    have h1 : b • y = -(a • x) := eq_neg_of_add_eq_zero_right h
    have h2 : y = b⁻¹ • (-(a • x)) := by rw [← h1, inv_smul_smul₀ hb0]
    exact ⟨-(b⁻¹ * a), by rw [h2, smul_neg, smul_smul, neg_smul]⟩
  subst hb
  simp only [zero_smul, add_zero, smul_eq_zero] at h
  exact ⟨h.resolve_right hx, rfl⟩

private lemma eq_zero_of_triple_comb_eq_zero {x y z : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x)
    (hz : z ∉ Submodule.span K ({x, y} : Set V)) {a b c : K}
    (h : a • x + b • y + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    by_contra hc0
    apply hz
    rw [mem_span_pair_iff]
    have h1 : c • z = -(a • x + b • y) := eq_neg_of_add_eq_zero_right h
    have h2 : z = c⁻¹ • (-(a • x + b • y)) := by rw [← h1, inv_smul_smul₀ hc0]
    exact ⟨-(c⁻¹ * a), -(c⁻¹ * b), by
      rw [h2, smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_smul, neg_smul]⟩
  subst hc
  simp only [zero_smul, add_zero] at h
  obtain ⟨ha, hb⟩ := eq_zero_of_smul_add_smul_eq_zero hx hy h
  exact ⟨ha, hb, rfl⟩

private lemma eq_zero_of_quad_comb_eq_zero {x y z w : V} (hx : x ≠ 0) (hy : y ∉ K ∙ x)
    (hz : z ∉ Submodule.span K ({x, y} : Set V))
    (hw : w ∉ Submodule.span K ({x, y, z} : Set V)) {a b c d : K}
    (h : a • x + b • y + c • z + d • w = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hd : d = 0 := by
    by_contra hd0
    apply hw
    rw [mem_span_triple_iff]
    have h1 : d • w = -(a • x + b • y + c • z) := eq_neg_of_add_eq_zero_right h
    have h2 : w = d⁻¹ • (-(a • x + b • y + c • z)) := by rw [← h1, inv_smul_smul₀ hd0]
    exact ⟨-(d⁻¹ * a), -(d⁻¹ * b), -(d⁻¹ * c), by
      rw [h2, smul_neg, smul_add, smul_add, neg_add, neg_add, smul_smul, smul_smul, smul_smul,
        neg_smul, neg_smul, neg_smul]⟩
  subst hd
  simp only [zero_smul, add_zero] at h
  obtain ⟨ha, hb, hc⟩ := eq_zero_of_triple_comb_eq_zero hx hy hz h
  exact ⟨ha, hb, hc, rfl⟩

/-- If every vector `x` in a `K`-vector space `V` satisfies `B x ∈ K ∙ x`, then `B` is a scalar
multiple of the identity endomorphism `1`. -/
theorem exists_eq_smul_one_of_forall_mem_span_singleton {B : Module.End K V}
    (h : ∀ x : V, B x ∈ K ∙ x) : ∃ u : K, B = u • (1 : Module.End K V) := by
  by_cases htriv : ∀ x : V, x = 0
  · exact ⟨0, by ext x; simp [htriv x]⟩
  · push Not at htriv
    obtain ⟨x₀, hx₀⟩ := htriv
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (h x₀)
    refine ⟨u, ?_⟩
    ext y
    change B y = u • y
    by_cases hy : y ∈ K ∙ x₀
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, ← hu, smul_comm]
    · obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp (h y)
      obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp (h (x₀ + y))
      have hcomb : (u - w) • x₀ + (v - w) • y = 0 := by
        have hsum : u • x₀ + v • y = w • x₀ + w • y := by
          rw [hu, hv, ← map_add, ← hw, smul_add]
        calc (u - w) • x₀ + (v - w) • y
          _ = (u • x₀ + v • y) - (w • x₀ + w • y) := by simp only [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr hsum
      obtain ⟨huw, hvw⟩ := eq_zero_of_smul_add_smul_eq_zero hx₀ hy hcomb
      rw [← hv, (sub_eq_zero.mp hvw).trans (sub_eq_zero.mp huw).symm]

private lemma exists_notMem_span_pair_of_three_le_rank (hV : 3 ≤ Module.rank K V) (x y : V) :
    ∃ z : V, z ∉ Submodule.span K ({x, y} : Set V) := by
  by_contra hall
  push Not at hall
  have htop : Submodule.span K ({x, y} : Set V) = ⊤ := eq_top_iff.mpr fun z _ ↦ hall z
  let f : ULift (Fin 2) → ({x, y} : Set V) := fun i ↦
    if i.down = 0 then ⟨x, Set.mem_insert x {y}⟩
    else ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨z, hz | hz⟩
    · exact ⟨⟨0⟩, Subtype.ext hz.symm⟩
    · exact ⟨⟨1⟩, Subtype.ext hz.symm⟩
  have hmk : Cardinal.mk ({x, y} : Set V) ≤ 2 := by
    simpa [Cardinal.mk_uLift] using Cardinal.mk_le_of_surjective hf_surj
  have hrank_le : Module.rank K V ≤ 2 := by
    calc Module.rank K V = Module.rank K (⊤ : Submodule K V) := (rank_top K V).symm
      _ = Module.rank K (Submodule.span K ({x, y} : Set V)) := by rw [htop]
      _ ≤ Cardinal.mk ({x, y} : Set V) := rank_span_le _
      _ ≤ 2 := hmk
  have h32 : (3 : Cardinal) ≤ 2 := hV.trans hrank_le
  norm_num at h32

/-- **Local linear dependence theorem** (Brešar–Šemrl / Li–Šemrl–Sze): on a vector space `V` of
dimension at least `3` over a characteristic-zero field `K`, if `A, B : Module.End K V` satisfy
`B x ∈ span {x, A x}` for every `x : V`, then `B = u • 1 + v • A` for some scalars `u, v : K`. -/
theorem exists_eq_smul_one_add_smul_of_forall_mem_span [CharZero K]
    (hV : 3 ≤ Module.rank K V) {A B : Module.End K V}
    (h : ∀ x : V, B x ∈ Submodule.span K ({x, A x} : Set V)) :
    ∃ u v : K, B = u • (1 : Module.End K V) + v • A := by
  by_cases hA : ∀ x : V, A x ∈ K ∙ x
  · obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_forall_mem_span_singleton hA
    have hB : ∀ x : V, B x ∈ K ∙ x := fun x ↦ by
      have hsub : Submodule.span K ({x, (c • (1 : Module.End K V)) x} : Set V) ≤ K ∙ x := by
        refine Submodule.span_le.mpr ?_
        rintro z (hz | hz)
        · rw [hz]; exact Submodule.mem_span_singleton_self x
        · rw [hz]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
      exact hsub (h x)
    obtain ⟨u, rfl⟩ := exists_eq_smul_one_of_forall_mem_span_singleton hB
    exact ⟨u, 0, by simp⟩
  · push Not at hA
    obtain ⟨x₀, hx₀A⟩ := hA
    have hx₀ : x₀ ≠ 0 := by rintro rfl; exact hx₀A (by simp)
    obtain ⟨u, v, huv⟩ := mem_span_pair_iff.mp (h x₀)
    refine ⟨u, v, ?_⟩
    let C : Module.End K V := B - (u • (1 : Module.End K V) + v • A)
    suffices hC0 : C = 0 from sub_eq_zero.mp hC0
    have hCx₀ : C x₀ = 0 := by change B x₀ - (u • x₀ + v • A x₀) = 0; rw [huv, sub_self]
    have hCmem : ∀ x : V, C x ∈ Submodule.span K ({x, A x} : Set V) := fun x ↦
      Submodule.sub_mem _ (h x) (Submodule.add_mem _
        (Submodule.smul_mem _ u (Submodule.subset_span (Set.mem_insert x {A x})))
        (Submodule.smul_mem _ v (Submodule.subset_span
          (Set.mem_insert_of_mem x (Set.mem_singleton (A x))))))
    have hC_outside : ∀ y : V, y ∉ Submodule.span K ({x₀, A x₀} : Set V) → C y = 0 := by
      intro y hy
      obtain ⟨α₀, β₀, hCy0⟩ := mem_span_pair_iff.mp (hCmem y)
      by_cases hAy : A y ∈ Submodule.span K ({x₀, A x₀, y} : Set V)
      · obtain ⟨p, q, r, hAy_eq⟩ := mem_span_triple_iff.mp hAy
        have hCy_exp : C y = (β₀ * p) • x₀ + (β₀ * q) • A x₀ + (α₀ + β₀ * r) • y := by
          rw [hCy0, hAy_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, add_smul]; abel
        have hrel : ∀ t : K, ∃ a b : K,
            β₀ * p = a * t + b * p ∧ β₀ * q = b * (t + q) ∧ α₀ + β₀ * r = a + b * r := by
          intro t
          have hCt : C y ∈ Submodule.span K ({t • x₀ + y, A (t • x₀ + y)} : Set V) := by
            have h1 : C (t • x₀ + y) = C y := by rw [map_add, map_smul, hCx₀, smul_zero, zero_add]
            rw [← h1]; exact hCmem (t • x₀ + y)
          obtain ⟨a, b, hab⟩ := mem_span_pair_iff.mp hCt
          have hAt : A (t • x₀ + y) = p • x₀ + (t + q) • A x₀ + r • y := by
            rw [map_add, map_smul, hAy_eq, add_smul]; abel
          have hcomb : (β₀ * p - (a * t + b * p)) • x₀ + (β₀ * q - b * (t + q)) • A x₀ +
              (α₀ + β₀ * r - (a + b * r)) • y = 0 := by
            have hdiff : C y - (a • (t • x₀ + y) + b • A (t • x₀ + y)) = 0 := sub_eq_zero.mpr hab
            rw [hCy_exp, hAt] at hdiff
            calc (β₀ * p - (a * t + b * p)) • x₀ + (β₀ * q - b * (t + q)) • A x₀ +
                  (α₀ + β₀ * r - (a + b * r)) • y
              _ = ((β₀ * p) • x₀ + (β₀ * q) • A x₀ + (α₀ + β₀ * r) • y) -
                    (a • (t • x₀ + y) + b • (p • x₀ + (t + q) • A x₀ + r • y)) := by
                  simp only [sub_smul, add_smul, smul_add, smul_smul, mul_add]; abel
              _ = 0 := hdiff
          obtain ⟨h1, h2, h3⟩ := eq_zero_of_triple_comb_eq_zero hx₀ hx₀A hy hcomb
          exact ⟨a, b, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
        have hquad : ∀ t : K, (α₀ + β₀ * r) * t ^ 2 + (α₀ * q - β₀ * p) * t = 0 := fun t ↦ by
          obtain ⟨a, b, h1, h2, h3⟩ := hrel t
          linear_combination t * (t + q) * h3 - (t + q) * h1 - (r * t - p) * h2
        have hq1 : (α₀ + β₀ * r) + (α₀ * q - β₀ * p) = 0 := by simpa using hquad 1
        have hqm1 : (α₀ + β₀ * r) - (α₀ * q - β₀ * p) = 0 := by
          have := hquad (-1); linear_combination this
        have hcoef3 : α₀ + β₀ * r = 0 := by
          have h2 : (2 : K) * (α₀ + β₀ * r) = 0 := by linear_combination hq1 + hqm1
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        have hcoef12 : α₀ * q - β₀ * p = 0 := by linear_combination hq1 - hcoef3
        obtain ⟨_, _, _, hq_zero, _⟩ := hrel (-q)
        have hcoef2 : β₀ * q = 0 := by simpa [neg_add_cancel] using hq_zero
        have hcoef1 : β₀ * p = 0 := by linear_combination -hcoef12 + q * hcoef3 - r * hcoef2
        rw [hCy_exp, hcoef1, hcoef2, hcoef3, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
      · have hC1 : C y ∈ Submodule.span K ({x₀ + y, A x₀ + A y} : Set V) := by
          have h1 : C (x₀ + y) = C y := by rw [map_add, hCx₀, zero_add]
          rw [← h1, ← map_add]; exact hCmem (x₀ + y)
        obtain ⟨a, b, hab⟩ := mem_span_pair_iff.mp hC1
        have hcomb : a • x₀ + b • A x₀ + (a - α₀) • y + (b - β₀) • A y = 0 := by
          have hdiff : (a • (x₀ + y) + b • (A x₀ + A y)) - (α₀ • y + β₀ • A y) = 0 := by
            rw [← hab, ← hCy0, sub_self]
          calc a • x₀ + b • A x₀ + (a - α₀) • y + (b - β₀) • A y
            _ = (a • (x₀ + y) + b • (A x₀ + A y)) - (α₀ • y + β₀ • A y) := by
                simp only [sub_smul, smul_add]; abel
            _ = 0 := hdiff
        obtain ⟨ha, hb, _, _⟩ := eq_zero_of_quad_comb_eq_zero hx₀ hx₀A hy hAy hcomb
        rw [hab, ha, hb, zero_smul, zero_smul, add_zero]
    ext y
    change C y = 0
    by_cases hy : y ∈ Submodule.span K ({x₀, A x₀} : Set V)
    · obtain ⟨z, hz⟩ := exists_notMem_span_pair_of_three_le_rank hV x₀ (A x₀)
      have hyz : y + z ∉ Submodule.span K ({x₀, A x₀} : Set V) := fun hmem ↦
        hz (by simpa using Submodule.sub_mem _ hmem hy)
      rw [show C y = C (y + z) - C z by rw [map_add, add_sub_cancel_right],
        hC_outside (y + z) hyz, hC_outside z hz, sub_self]
    · exact hC_outside y hy

end LocalLinearDependence

section LocalLinearDependenceCLM

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Continuous-operator form of `exists_eq_smul_one_of_forall_mem_span_singleton`. -/
theorem exists_eq_smul_id_clm_of_forall_mem_span_singleton {B : X →L[𝕜] X}
    (h : ∀ x : X, B x ∈ 𝕜 ∙ x) : ∃ u : 𝕜, B = u • ContinuousLinearMap.id 𝕜 X := by
  obtain ⟨u, hu⟩ := exists_eq_smul_one_of_forall_mem_span_singleton (B := B.toLinearMap) h
  exact ⟨u, ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun hu x⟩

/-- Continuous-operator form of the Brešar–Šemrl / Li–Šemrl–Sze local linear dependence theorem
on a normed space of dimension at least `3` over `ℝ` or `ℂ`. -/
theorem exists_eq_smul_id_add_smul_clm_of_forall_mem_span (hX : 3 ≤ Module.rank 𝕜 X)
    {A B : X →L[𝕜] X} (h : ∀ x : X, B x ∈ Submodule.span 𝕜 ({x, A x} : Set X)) :
    ∃ u v : 𝕜, B = u • ContinuousLinearMap.id 𝕜 X + v • A := by
  obtain ⟨u, v, huv⟩ := exists_eq_smul_one_add_smul_of_forall_mem_span hX
    (A := A.toLinearMap) (B := B.toLinearMap) h
  exact ⟨u, v, ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun huv x⟩

end LocalLinearDependenceCLM

/-! ### Part 2: Infinite Biorthogonal Sequences and Semilinear Automatic Continuity -/

section BiorthogonalSequence

private structure PartialBiorth (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (n : ℕ) where
  e : Fin n → X
  f : Fin n → StrongDual 𝕜 X
  norm_e : ∀ i, ‖e i‖ = 1
  biorth : ∀ i j, f i (e j) = if i = j then 1 else 0

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_unit_mem_iInter_ker (hinf : ¬ FiniteDimensional 𝕜 X) {n : ℕ}
    (f : Fin n → StrongDual 𝕜 X) :
    ∃ u : X, ‖u‖ = 1 ∧ ∀ i : Fin n, f i u = 0 := by
  let Φ : X →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun x i ↦ f i x
      map_add' := fun x y ↦ by ext i; exact map_add (f i) x y
      map_smul' := fun c x ↦ by ext i; exact map_smul (f i) c x }
  have hex : ∃ v : X, v ≠ 0 ∧ ∀ i : Fin n, f i v = 0 := by
    by_contra hall
    push Not at hall
    refine hinf (FiniteDimensional.of_injective Φ fun x y hxy ↦ ?_)
    by_contra hne
    obtain ⟨i, hi⟩ := hall (x - y) (sub_ne_zero.mpr hne)
    exact hi (by rw [map_sub, sub_eq_zero]; exact congrFun hxy i)
  obtain ⟨v, hv0, hfv⟩ := hex
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨((‖v‖ : 𝕜)⁻¹) • v, ?_, fun i ↦ by rw [map_smul, hfv i, smul_zero]⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private noncomputable def extendPartialBiorth (hinf : ¬ FiniteDimensional 𝕜 X) {n : ℕ}
    (p : PartialBiorth 𝕜 X n) : PartialBiorth 𝕜 X (n + 1) := by
  classical
  let hu := exists_unit_mem_iInter_ker hinf p.f
  let u : X := Classical.choose hu
  have hu_spec : ‖u‖ = 1 ∧ ∀ i : Fin n, p.f i u = 0 := Classical.choose_spec hu
  let v : Fin (n + 1) → X := Fin.snoc p.e u
  have hv_li : LinearIndependent 𝕜 v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hc_cast : ∀ i : Fin n, c i.castSucc = 0 := fun i ↦ by
      have h0 : p.f i (∑ k : Fin (n + 1), c k • v k) = 0 := by rw [hc, map_zero]
      rw [map_sum, Fin.sum_univ_castSucc] at h0
      simpa [v, Fin.snoc_castSucc, Fin.snoc_last, p.biorth, hu_spec.2 i] using h0
    have hc_last : c (Fin.last n) = 0 := by
      rw [Fin.sum_univ_castSucc] at hc
      have hsum0 : ∑ i : Fin n, c i.castSucc • v i.castSucc = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hc_cast i, zero_smul]
      rw [hsum0, zero_add] at hc
      have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_spec; exact zero_ne_one hu_spec.1
      simpa [v, Fin.snoc_last, hu_ne] using smul_eq_zero.mp hc
    exact Fin.lastCases hc_last hc_cast
  let hg := PaperLib.ContinuousLinearMap.exists_dual_apply_last_one_and_castSucc_zero hv_li
  let g : StrongDual 𝕜 X := Classical.choose hg
  have hg_spec : g (v (Fin.last n)) = 1 ∧ ∀ j : Fin n, g (v j.castSucc) = 0 :=
    Classical.choose_spec hg
  refine
    { e := v
      f := Fin.snoc p.f g
      norm_e := Fin.lastCases (by simpa [v] using hu_spec.1)
        (fun i ↦ by simpa [v] using p.norm_e i)
      biorth := fun i j ↦ ?_ }
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases (by simpa [Fin.snoc_last] using hg_spec.1) (fun j' ↦ ?_) j
    have hne : Fin.last n ≠ j'.castSucc := (Fin.castSucc_ne_last j').symm
    simpa [Fin.snoc_last, hne] using hg_spec.2 j'
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hne : i'.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i'
      simpa [v, Fin.snoc_castSucc, Fin.snoc_last, hne] using hu_spec.2 i'
    · simp only [v, Fin.snoc_castSucc, Fin.castSucc_inj]
      exact p.biorth i' j'

private lemma extendPartialBiorth_e_castSucc (hinf : ¬ FiniteDimensional 𝕜 X) {n : ℕ}
    (p : PartialBiorth 𝕜 X n) (i : Fin n) :
    (extendPartialBiorth hinf p).e i.castSucc = p.e i := by
  simp [extendPartialBiorth, Fin.snoc_castSucc]

private lemma extendPartialBiorth_f_castSucc (hinf : ¬ FiniteDimensional 𝕜 X) {n : ℕ}
    (p : PartialBiorth 𝕜 X n) (i : Fin n) :
    (extendPartialBiorth hinf p).f i.castSucc = p.f i := by
  simp [extendPartialBiorth, Fin.snoc_castSucc]

private noncomputable def biorthTower (hinf : ¬ FiniteDimensional 𝕜 X) :
    (n : ℕ) → PartialBiorth 𝕜 X n
  | 0 =>
    { e := Fin.elim0
      f := Fin.elim0
      norm_e := fun i ↦ Fin.elim0 i
      biorth := fun i ↦ Fin.elim0 i }
  | n + 1 => extendPartialBiorth hinf (biorthTower hinf n)

private lemma biorthTower_e_eq (hinf : ¬ FiniteDimensional 𝕜 X) {k n : ℕ} (h : k < n) :
    (biorthTower hinf n).e ⟨k, h⟩ = (biorthTower hinf (k + 1)).e (Fin.last k) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ m ih =>
    by_cases hkm : k < m
    · rw [show (⟨k, h⟩ : Fin (m + 1)) = (⟨k, hkm⟩ : Fin m).castSucc from rfl]
      exact (extendPartialBiorth_e_castSucc hinf (biorthTower hinf m) ⟨k, hkm⟩).trans (ih hkm)
    · have hkeq : k = m := by omega
      subst hkeq; rfl

private lemma biorthTower_f_eq (hinf : ¬ FiniteDimensional 𝕜 X) {k n : ℕ} (h : k < n) :
    (biorthTower hinf n).f ⟨k, h⟩ = (biorthTower hinf (k + 1)).f (Fin.last k) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ m ih =>
    by_cases hkm : k < m
    · rw [show (⟨k, h⟩ : Fin (m + 1)) = (⟨k, hkm⟩ : Fin m).castSucc from rfl]
      exact (extendPartialBiorth_f_castSucc hinf (biorthTower hinf m) ⟨k, hkm⟩).trans (ih hkm)
    · have hkeq : k = m := by omega
      subst hkeq; rfl

/-- Every infinite-dimensional normed space over `ℝ` or `ℂ` admits an infinite normalized
biorthogonal sequence `(e n, f n)` in `X × StrongDual 𝕜 X`. -/
theorem exists_biorthogonal_seq (hinf : ¬ FiniteDimensional 𝕜 X) :
    ∃ (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X),
      (∀ n, ‖e n‖ = 1) ∧ ∀ i j, f i (e j) = if i = j then 1 else 0 := by
  let e : ℕ → X := fun k ↦ (biorthTower hinf (k + 1)).e (Fin.last k)
  let f : ℕ → StrongDual 𝕜 X := fun k ↦ (biorthTower hinf (k + 1)).f (Fin.last k)
  refine ⟨e, f, fun n ↦ (biorthTower hinf (n + 1)).norm_e (Fin.last n), fun i j ↦ ?_⟩
  let N := max i j + 1
  have hi : i < N := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < N := Nat.lt_succ_of_le (le_max_right i j)
  rw [show f i = (biorthTower hinf N).f ⟨i, hi⟩ from (biorthTower_f_eq hinf hi).symm,
    show e j = (biorthTower hinf N).e ⟨j, hj⟩ from (biorthTower_e_eq hinf hj).symm,
    (biorthTower hinf N).biorth]
  simp [Fin.ext_iff]

end BiorthogonalSequence

section AutomaticContinuity

/-- **Semilinear kernel-comparison lemma**: if `A : V →ₛₗ[σ] W` is a `σ`-semilinear map and
`f : V →ₗ[K] K` (`f ≠ 0`) and `φ : W →ₗ[K] K` have matching zero sets `f x = 0 ↔ φ (A x) = 0`,
then there is a nonzero scalar `c : K` such that `φ (A x) = c * σ (f x)` for all `x : V`. -/
theorem exists_ne_zero_mul_map_of_ker_iff {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {σ : K →+* K} (A : V →ₛₗ[σ] W) {f : V →ₗ[K] K} (hf : f ≠ 0) (φ : W →ₗ[K] K)
    (hker : ∀ x : V, f x = 0 ↔ φ (A x) = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ x : V, φ (A x) = c * σ (f x) := by
  have hex : ∃ x₁ : V, f x₁ ≠ 0 := by
    by_contra h0; push Not at h0; exact hf (LinearMap.ext h0)
  obtain ⟨x₁, hx₁⟩ := hex
  let x₀ : V := (f x₁)⁻¹ • x₁
  have hfx₀ : f x₀ = 1 := by simp [x₀, map_smul, inv_mul_cancel₀ hx₁]
  have hφ₀ : φ (A x₀) ≠ 0 := fun h0 ↦ one_ne_zero (hfx₀ ▸ (hker x₀).mpr h0)
  refine ⟨φ (A x₀), hφ₀, fun x ↦ ?_⟩
  have hφy : φ (A (x - f x • x₀)) = 0 := (hker _).mp (by simp [map_sub, map_smul, hfx₀])
  rw [map_sub, map_smulₛₗ, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hφy
  rw [hφy, mul_comm]

/-- On an infinite-dimensional Banach space `X` over `ℝ` or `ℂ`, if a ring endomorphism
`σ : 𝕜 →+* 𝕜` admits for every nonzero `f : StrongDual 𝕜 X` a constant `M > 0` with
`‖σ (f x)‖ ≤ M * N x` (for a fixed function `N : X → ℝ`), then `σ` is bounded on the closed unit
ball `{z : 𝕜 | ‖z‖ ≤ 1}`. -/
theorem exists_norm_map_le_of_forall_dual_bound {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (σ : 𝕜 →+* 𝕜) (N : X → ℝ)
    (hN : ∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ M : ℝ, 0 < M ∧ ∀ x : X, ‖σ (f x)‖ ≤ M * N x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : 𝕜, ‖z‖ ≤ 1 → ‖σ z‖ ≤ C := by
  by_contra hnot
  have hunb : ∀ C : ℝ, 0 ≤ C → ∃ z : 𝕜, ‖z‖ ≤ 1 ∧ C < ‖σ z‖ := fun C hC ↦ by
    by_contra hall; push Not at hall; exact hnot ⟨C, hC, hall⟩
  obtain ⟨e, f, he, hbio⟩ := exists_biorthogonal_seq (𝕜 := 𝕜) (X := X) hinf
  have hf_ne : ∀ k : ℕ, f k ≠ 0 := fun k h0 ↦ by
    have h1 : f k (e k) = 1 := by simp [hbio]
    rw [h0] at h1; exact zero_ne_one h1
  choose M hMpos hMbound using fun k ↦ hN (f k) (hf_ne k)
  choose z hz_le hz_gt using fun k : ℕ ↦
    hunb ((2 : ℝ) ^ k * (k : ℝ) * M k) (by positivity [hMpos k])
  let α : ℕ → 𝕜 := fun k ↦ ((2 : 𝕜)⁻¹) ^ k * z k
  let u : ℕ → X := fun k ↦ α k • e k
  have hnorm_two : ‖(2 : 𝕜)‖ = (2 : ℝ) := by
    rw [← RCLike.ofReal_ofNat (K := 𝕜) 2, RCLike.norm_ofReal]; norm_num
  have hu_norm : ∀ k : ℕ, ‖u k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    change ‖(((2 : 𝕜)⁻¹) ^ k * z k) • e k‖ ≤ (1 / 2 : ℝ) ^ k
    rw [norm_smul, he k, mul_one, norm_mul, norm_pow, norm_inv, hnorm_two, ← one_div]
    calc (1 / 2 : ℝ) ^ k * ‖z k‖ ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr; exact hz_le k
      _ = (1 / 2 : ℝ) ^ k := mul_one _
  have hu_sum : Summable u :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm summable_geometric_two).of_norm
  let x : X := ∑' n, u n
  have hfx : ∀ k : ℕ, f k x = α k := fun k ↦ by
    have hhas : HasSum (fun n ↦ f k (u n)) (f k x) := (f k).hasSum hu_sum.hasSum
    rw [← hhas.tsum_eq]
    have hterm : (fun n ↦ f k (u n)) = fun n ↦ if n = k then α k else 0 := by
      funext n
      change f k (α n • e n) = if n = k then α k else 0
      rw [map_smul, smul_eq_mul, hbio k n]
      by_cases hnk : n = k
      · subst hnk; simp
      · have hkn : k ≠ n := fun h ↦ hnk h.symm
        simp [hnk, hkn]
    rw [hterm, tsum_ite_eq]
  have hlt : ∀ k : ℕ, (k : ℝ) < N x := fun k ↦ by
    have hσ : σ (f k x) = ((2 : 𝕜)⁻¹) ^ k * σ (z k) := by
      rw [hfx k]; simp only [α, map_mul, map_pow, map_inv₀, map_ofNat]
    have h1 : (k : ℝ) * M k < ‖σ (f k x)‖ := by
      rw [hσ, norm_mul, norm_pow, norm_inv, hnorm_two]
      calc (k : ℝ) * M k = ((2 : ℝ)⁻¹) ^ k * ((2 : ℝ) ^ k * (k : ℝ) * M k) := by
            rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        _ < ((2 : ℝ)⁻¹) ^ k * ‖σ (z k)‖ := mul_lt_mul_of_pos_left (hz_gt k) (by positivity)
    have h2 : (k : ℝ) * M k < M k * N x := h1.trans_le (hMbound k x)
    rw [mul_comm (M k) (N x)] at h2
    exact lt_of_mul_lt_mul_right h2 (hMpos k).le
  obtain ⟨k, hk⟩ := exists_nat_gt (N x)
  exact not_lt_of_ge hk.le (hlt k)

/-- Every ring endomorphism `σ : 𝕜 →+* 𝕜` of `ℝ` or `ℂ` that is bounded on the closed unit ball
is either the identity or complex conjugation (`starRingEnd 𝕜`). -/
theorem ringHom_eq_id_or_conj_of_bddOn_closedBall {𝕜 : Type*} [RCLike 𝕜] (σ : 𝕜 →+* 𝕜)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : 𝕜, ‖z‖ ≤ 1 → ‖σ z‖ ≤ C) :
    σ = RingHom.id 𝕜 ∨ σ = starRingEnd 𝕜 := by
  obtain ⟨C, hC0, hC⟩ := hbdd
  have hbound : ∀ z : 𝕜, ‖σ z‖ ≤ (2 * C) * ‖z‖ := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ‖z‖ < 2 * ‖z‖ by linarith)
      have hqpos : (0 : ℝ) < (q : ℝ) := hzpos.trans hq1
      have hnorm_q : ‖(q : 𝕜)‖ = (q : ℝ) := by
        rw [show (q : 𝕜) = ((q : ℝ) : 𝕜) by simp, RCLike.norm_ofReal, abs_of_pos hqpos]
      have hqne : (q : 𝕜) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_q; exact hqpos.ne hnorm_q
      let w : 𝕜 := (q : 𝕜)⁻¹ * z
      have hw : ‖w‖ ≤ 1 := by
        rw [norm_mul, norm_inv, hnorm_q]
        exact (inv_mul_le_iff₀ hqpos).mpr (by simpa using hq1.le)
      have hσz : σ z = (q : 𝕜) * σ w := by
        conv_lhs => rw [show z = (q : 𝕜) * w by simp [w, ← mul_assoc, mul_inv_cancel₀ hqne]]
        rw [map_mul, map_ratCast]
      rw [hσz, norm_mul, hnorm_q]
      calc (q : ℝ) * ‖σ w‖ ≤ (2 * ‖z‖) * C :=
            mul_le_mul hq2.le (hC w hw) (norm_nonneg _) (by positivity)
        _ = (2 * C) * ‖z‖ := by ring
  have hcont : Continuous σ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨2 * C, by positivity⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact hbound (x - y)).continuous
  have hreal : ∀ r : ℝ, σ (r : 𝕜) = (r : 𝕜) := congrFun <|
    Rat.denseRange_cast.equalizer (hcont.comp RCLike.continuous_ofReal) RCLike.continuous_ofReal
      (funext fun q ↦ by simp)
  rcases RCLike.I_mul_I_ax (K := 𝕜) with hI0 | hI2
  · left
    ext z
    have hz : z = (RCLike.re z : 𝕜) := by simpa [hI0] using (RCLike.re_add_im z).symm
    conv_lhs => rw [hz]
    rw [hreal, ← hz, RingHom.id_apply]
  · have hsq : (σ RCLike.I - RCLike.I) * (σ RCLike.I + RCLike.I) = 0 := by
      have h1 : σ RCLike.I * σ RCLike.I = -1 := by rw [← map_mul, hI2, map_neg, map_one]
      calc (σ RCLike.I - RCLike.I) * (σ RCLike.I + RCLike.I)
        _ = σ RCLike.I * σ RCLike.I - RCLike.I * RCLike.I := by ring
        _ = 0 := by rw [h1, hI2, sub_self]
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · left
      have hI : σ RCLike.I = RCLike.I := sub_eq_zero.mp hpos
      ext z
      conv_lhs => rw [← RCLike.re_add_im z]
      rw [map_add, map_mul, hreal, hreal, hI, RCLike.re_add_im, RingHom.id_apply]
    · right
      have hI : σ RCLike.I = -RCLike.I := eq_neg_of_add_eq_zero_left hneg
      ext z
      conv_lhs => rw [← RCLike.re_add_im z]
      conv_rhs => rw [← RCLike.re_add_im z]
      rw [map_add, map_mul, hreal, hreal, hI, map_add, map_mul, RCLike.conj_ofReal,
        RCLike.conj_ofReal, RCLike.conj_I]

end AutomaticContinuity

/-! ### Part 3: Banach-Space Semilinear Upgrades and Reflexivity -/

section BanachSemilinearUpgrade

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma direct_semilinear_rankOne_conj_of_cle {σ : 𝕜 →+* 𝕜} [RingHomInvPair σ σ]
    (E : X ≃SL[σ] X) {f g : StrongDual 𝕜 X} (hf : f ≠ 0)
    (hker : ∀ z : X, f z = 0 ↔ g (E z) = 0) :
    ∃ c : 𝕜, c ≠ 0 ∧ ∀ x : X,
      E.toContinuousLinearMap.comp
        ((ContinuousLinearMap.smulRight f x).comp E.symm.toContinuousLinearMap) =
        c • ContinuousLinearMap.smulRight g (E x) := by
  have hf' : f.toLinearMap ≠ 0 := fun h0 ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
  obtain ⟨c, hc, hcg⟩ := exists_ne_zero_mul_map_of_ker_iff E.toLinearMap hf' g.toLinearMap hker
  refine ⟨c⁻¹, inv_ne_zero hc, fun x ↦ ?_⟩
  ext w
  have hgw : g w = c * σ (f (E.symm w)) := by
    have h1 : g (E (E.symm w)) = c * σ (f (E.symm w)) := hcg (E.symm w)
    rwa [E.apply_symm_apply] at h1
  have hfw : σ (f (E.symm w)) = c⁻¹ * g w := by
    rw [hgw, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  change E (f (E.symm w) • x) = c⁻¹ • (g w • E x)
  rw [map_smulₛₗ, hfw, smul_smul]

/-- Rank-one conjugation identity for a continuous linear equivalence `E : X ≃L[𝕜] X` matching
kernels of two continuous functionals `f, g : StrongDual 𝕜 X`. -/
theorem direct_linear_rankOne_conj (E : X ≃L[𝕜] X) {f g : StrongDual 𝕜 X} (hf : f ≠ 0)
    (hker : ∀ z : X, f z = 0 ↔ g (E z) = 0) :
    ∃ c : 𝕜, c ≠ 0 ∧ ∀ x : X,
      E.toContinuousLinearMap.comp
        ((ContinuousLinearMap.smulRight f x).comp E.symm.toContinuousLinearMap) =
        c • ContinuousLinearMap.smulRight g (E x) :=
  direct_semilinear_rankOne_conj_of_cle E hf hker

/-- Rank-one conjugation identity for a continuous conjugate-linear equivalence `E : X ≃L⋆[𝕜] X`
matching kernels of two continuous functionals `f, g : StrongDual 𝕜 X`. -/
theorem direct_antilinear_rankOne_conj (E : X ≃L⋆[𝕜] X) {f g : StrongDual 𝕜 X} (hf : f ≠ 0)
    (hker : ∀ z : X, f z = 0 ↔ g (E z) = 0) :
    ∃ c : 𝕜, c ≠ 0 ∧ ∀ x : X,
      E.toContinuousLinearMap.comp
        ((ContinuousLinearMap.smulRight f x).comp E.symm.toContinuousLinearMap) =
        c • ContinuousLinearMap.smulRight g (E x) :=
  direct_semilinear_rankOne_conj_of_cle E hf hker

private lemma continuous_of_semilinear_real_closed_graph {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y]
    {τ : 𝕜 ≃+* 𝕜} (hτ : τ.toRingHom = RingHom.id 𝕜 ∨ τ.toRingHom = starRingEnd 𝕜)
    (L : X →ₛₗ[τ.toRingHom] Y)
    (hseq : ∀ (u : ℕ → X) (x : X) (y : Y),
      Tendsto u atTop (𝓝 x) → Tendsto (L ∘ u) atTop (𝓝 y) → y = L x) :
    Continuous L := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  have hτ_real : ∀ r : ℝ, τ (r : 𝕜) = (r : 𝕜) := fun r ↦ by
    rcases hτ with hid | hconj
    · exact RingHom.congr_fun hid (r : 𝕜)
    · exact (RingHom.congr_fun hconj (r : 𝕜)).trans (RCLike.conj_ofReal r)
  let L_real : X →ₗ[ℝ] Y :=
    { toFun := L
      map_add' := L.map_add'
      map_smul' := fun r x ↦ by
        change L ((r : 𝕜) • x) = (r : 𝕜) • L x
        rw [L.map_smulₛₗ, show τ.toRingHom (r : 𝕜) = (r : 𝕜) from hτ_real r] }
  exact LinearMap.continuous_of_seq_closed_graph L_real hseq

/-- **Direct-case semilinear upgrade on Banach spaces**: on an infinite-dimensional Banach space
`X` over `ℝ` or `ℂ`, a bijective semilinear map `A : X ≃ₛₗ[τ] X` that induces a bijection on
kernels of nonzero continuous linear functionals is automatically either a bounded linear
equivalence `X ≃L[𝕜] X` or a bounded conjugate-linear equivalence `X ≃L⋆[𝕜] X`. -/
theorem upgrade_direct_semilinear_banach [CompleteSpace X] {τ : 𝕜 ≃+* 𝕜}
    (hinf : ¬ FiniteDimensional 𝕜 X) (A : X ≃ₛₗ[τ.toRingHom] X)
    (hfg : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ g : StrongDual 𝕜 X, g ≠ 0 ∧ ∀ x : X, f x = 0 ↔ g (A x) = 0)
    (hgf : ∀ g : StrongDual 𝕜 X, g ≠ 0 →
      ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ∀ x : X, f x = 0 ↔ g (A x) = 0) :
    (∃ E : X ≃L[𝕜] X, ∀ x : X, E x = A x) ∨ (∃ E : X ≃L⋆[𝕜] X, ∀ x : X, E x = A x) := by
  have hN : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ M : ℝ, 0 < M ∧ ∀ x : X, ‖τ.toRingHom (f x)‖ ≤ M * ‖A x‖ := fun f hf ↦ by
    obtain ⟨g, hg, hker⟩ := hfg f hf
    have hf' : f.toLinearMap ≠ 0 := fun h0 ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
    obtain ⟨c, hc, hcg⟩ := exists_ne_zero_mul_map_of_ker_iff A.toLinearMap hf' g.toLinearMap hker
    refine ⟨‖c‖⁻¹ * ‖g‖, by positivity [norm_pos_iff.mpr hc, norm_pos_iff.mpr hg], fun x ↦ ?_⟩
    have hx : g (A x) = c * τ.toRingHom (f x) := hcg x
    have h1 : τ.toRingHom (f x) = c⁻¹ * g (A x) := by
      rw [hx, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [h1, norm_mul, norm_inv]
    calc ‖c‖⁻¹ * ‖g (A x)‖ ≤ ‖c‖⁻¹ * (‖g‖ * ‖A x‖) := by gcongr; exact g.le_opNorm (A x)
      _ = ‖c‖⁻¹ * ‖g‖ * ‖A x‖ := by ring
  have hτ : τ.toRingHom = RingHom.id 𝕜 ∨ τ.toRingHom = starRingEnd 𝕜 :=
    ringHom_eq_id_or_conj_of_bddOn_closedBall τ.toRingHom
      (exists_norm_map_le_of_forall_dual_bound hinf τ.toRingHom (fun x ↦ ‖A x‖) hN)
  have hτ_cont : Continuous τ.toRingHom := by
    rcases hτ with hid | hconj
    · rw [hid]; exact continuous_id
    · rw [hconj]; exact RCLike.continuous_conj
  have hA_cont : Continuous A := by
    refine continuous_of_semilinear_real_closed_graph hτ A.toLinearMap fun u x y hu hAu ↦ ?_
    refine sub_eq_zero.mp ((SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := 𝕜) (y - A x)).mpr
      fun g ↦ ?_)
    rw [map_sub, sub_eq_zero]
    by_cases hg : g = 0
    · simp [hg]
    · obtain ⟨f, hf, hker⟩ := hgf g hg
      have hf' : f.toLinearMap ≠ 0 :=
        fun h0 ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
      obtain ⟨c, _, hcg⟩ := exists_ne_zero_mul_map_of_ker_iff A.toLinearMap hf' g.toLinearMap hker
      have hL1 : Tendsto (fun n ↦ g (A (u n))) atTop (𝓝 (g y)) :=
        (g.continuous.tendsto y).comp hAu
      have hL2 : Tendsto (fun n ↦ c * τ.toRingHom (f (u n))) atTop (𝓝 (c * τ.toRingHom (f x))) :=
        ((continuous_const.mul (hτ_cont.comp f.continuous)).tendsto x).comp hu
      rw [show (fun n ↦ g (A (u n))) = (fun n ↦ c * τ.toRingHom (f (u n))) from
        funext fun n ↦ hcg (u n)] at hL1
      exact (tendsto_nhds_unique hL1 hL2).trans (hcg x).symm
  rcases hτ with hid | hconj
  · left
    let A_lin : X ≃ₗ[𝕜] X :=
      { toFun := A, invFun := A.symm, left_inv := A.left_inv, right_inv := A.right_inv,
        map_add' := A.map_add',
        map_smul' := fun c x ↦ by rw [A.map_smulₛₗ, RingHom.congr_fun hid c] }
    exact ⟨A_lin.toContinuousLinearEquivOfContinuous hA_cont, fun _ ↦ rfl⟩
  · right
    let A_anti : X ≃ₗ⋆[𝕜] X :=
      { toFun := A, invFun := A.symm, left_inv := A.left_inv, right_inv := A.right_inv,
        map_add' := A.map_add',
        map_smul' := fun c x ↦ by rw [A.map_smulₛₗ, RingHom.congr_fun hconj c] }
    exact ⟨A_anti.toContinuousLinearEquivOfContinuous hA_cont, fun _ ↦ rfl⟩

private lemma build_dual_preAdjoint_cle {σ : 𝕜 →+* 𝕜}
    [RingHomInvPair σ σ] [RingHomIsometric σ] (hσ_cont : Continuous σ)
    (B : X ≃SL[σ] StrongDual 𝕜 X)
    (hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    ∃ E : StrongDual 𝕜 X ≃SL[σ] X,
      (∀ (x : X) (f : StrongDual 𝕜 X), (B x) (E f) = σ (f x)) ∧
      (∀ (f : StrongDual 𝕜 X), f ≠ 0 → ∀ y : X,
        (∀ x : X, f x = 0 ↔ (B x) y = 0) → ∃ c : 𝕜, c ≠ 0 ∧ y = c • E f) ∧
      (∀ (x : X) (f : StrongDual 𝕜 X),
        E.toContinuousLinearMap.comp
          ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x)).comp
            E.symm.toContinuousLinearMap) =
          ContinuousLinearMap.smulRight (B x) (E f)) := by
  let J : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)) hsurj
  have hJ_symm : ∀ (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) (g : StrongDual 𝕜 X),
      g (J.symm Φ) = Φ g := fun Φ g ↦ by
    change J (J.symm Φ) g = Φ g; rw [J.apply_symm_apply]
  let Ψ : StrongDual 𝕜 X ≃ₛₗ[σ] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    { toFun := fun f ↦
        { toFun := fun g ↦ σ (f (B.symm g))
          map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c g ↦ by
            rw [B.symm.map_smulₛₗ, map_smul, smul_eq_mul, map_mul, RingHomInvPair.comp_apply_eq]
            rfl
          cont := hσ_cont.comp (f.continuous.comp B.symm.continuous) }
      invFun := fun Φ ↦
        { toFun := fun x ↦ σ (Φ (B x))
          map_add' := fun x₁ x₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c x ↦ by
            rw [B.map_smulₛₗ, map_smul, smul_eq_mul, map_mul, RingHomInvPair.comp_apply_eq]
            rfl
          cont := hσ_cont.comp (Φ.continuous.comp B.continuous) }
      left_inv := fun f ↦ by
        ext x; change σ (σ (f (B.symm (B x)))) = f x
        rw [B.symm_apply_apply, RingHomInvPair.comp_apply_eq]
      right_inv := fun Φ ↦ by
        ext g; change σ (σ (Φ (B (B.symm g)))) = Φ g
        rw [B.apply_symm_apply, RingHomInvPair.comp_apply_eq]
      map_add' := fun f₁ f₂ ↦ by ext g; exact map_add σ (f₁ (B.symm g)) (f₂ (B.symm g))
      map_smul' := fun c f ↦ by
        ext g; change σ (c * f (B.symm g)) = σ c * σ (f (B.symm g)); exact map_mul σ _ _ }
  have hΨ_cont : Continuous Ψ := by
    let K : NNReal := ‖(B.symm : StrongDual 𝕜 X →SL[σ] X)‖₊
    refine (LipschitzWith.of_dist_le_mul (K := K) fun f₁ f₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    change ‖σ ((f₁ - f₂) (B.symm g))‖ ≤ ‖(B.symm : StrongDual 𝕜 X →SL[σ] X)‖ * ‖f₁ - f₂‖ * ‖g‖
    rw [RingHomIsometric.norm_map]
    calc ‖(f₁ - f₂) (B.symm g)‖ ≤ ‖f₁ - f₂‖ * ‖B.symm g‖ := (f₁ - f₂).le_opNorm _
      _ ≤ ‖f₁ - f₂‖ * (‖(B.symm : StrongDual 𝕜 X →SL[σ] X)‖ * ‖g‖) := by
          gcongr; exact (B.symm : StrongDual 𝕜 X →SL[σ] X).le_opNorm g
      _ = ‖(B.symm : StrongDual 𝕜 X →SL[σ] X)‖ * ‖f₁ - f₂‖ * ‖g‖ := by ring
  let E : StrongDual 𝕜 X ≃SL[σ] X :=
    (Ψ.toContinuousLinearEquivOfContinuous hΨ_cont).trans J.symm.toContinuousLinearEquiv
  have hBE : ∀ (x : X) (f : StrongDual 𝕜 X), (B x) (E f) = σ (f x) := fun x f ↦ by
    change (B x) (J.symm (Ψ f)) = σ (f x)
    rw [hJ_symm]
    change σ (f (B.symm (B x))) = σ (f x)
    rw [B.symm_apply_apply]
  refine ⟨E, hBE, fun f hf y hker ↦ ?_, fun x f ↦ ?_⟩
  · have hf' : f.toLinearMap ≠ 0 :=
      fun h0 ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
    let ev_y : StrongDual 𝕜 X →ₗ[𝕜] 𝕜 := (NormedSpace.inclusionInDoubleDual 𝕜 X y).toLinearMap
    obtain ⟨c, hc, hcy⟩ := exists_ne_zero_mul_map_of_ker_iff B.toLinearMap hf' ev_y hker
    refine ⟨c, hc, sub_eq_zero.mp ((SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := 𝕜)
      (y - c • E f)).mpr fun g ↦ ?_)⟩
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    have h1 : (B (B.symm g)) y = c * σ (f (B.symm g)) := hcy (B.symm g)
    rw [B.apply_symm_apply] at h1
    have h2 : (B (B.symm g)) (E f) = σ (f (B.symm g)) := hBE (B.symm g) f
    rw [B.apply_symm_apply] at h2
    rw [h1, h2]
  · ext w
    have hEw : (E.symm w) x = σ ((B x) w) := by
      have h1 : (B x) (E (E.symm w)) = σ ((E.symm w) x) := hBE x (E.symm w)
      rw [E.apply_symm_apply] at h1
      rw [h1, RingHomInvPair.comp_apply_eq]
    have hpre : (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x) :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) (E.symm w) = (σ ((B x) w)) • f := by
      ext z
      change (E.symm w) (f z • x) = σ ((B x) w) * f z
      rw [map_smul, smul_eq_mul, hEw, mul_comm]
    change E ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x) :
      StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) (E.symm w)) = ((B x) w) • E f
    rw [hpre, map_smulₛₗ, RingHomInvPair.comp_apply_eq]

/-- **Dual-case semilinear upgrade and reflexivity on Banach spaces**: on an infinite-dimensional
Banach space `X` over `ℝ` or `ℂ`, a bijective semilinear map `B : X ≃ₛₗ[τ₁] StrongDual 𝕜 X` whose
evaluation kernels match kernels of continuous functionals forces:
1. `X` is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)`), and
2. there exists a bounded linear or conjugate-linear equivalence `E : StrongDual 𝕜 X ≃L[𝕜] X`
   (or `E : StrongDual 𝕜 X ≃L⋆[𝕜] X`) such that `(B x) (E f) = f x` (respectively
   `starRingEnd 𝕜 (f x)`), every `y : X` matching `ker f` is a nonzero scalar multiple of `E f`,
   and `E ∘ (smulRight f x)' ∘ E⁻¹ = smulRight (B x) (E f)`. -/
theorem upgrade_dual_semilinear_banach [CompleteSpace X] {τ₁ : 𝕜 ≃+* 𝕜}
    (hinf : ¬ FiniteDimensional 𝕜 X) (B : X ≃ₛₗ[τ₁.toRingHom] StrongDual 𝕜 X)
    (hfy : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ y : X, y ≠ 0 ∧ ∀ x : X, f x = 0 ↔ (B x) y = 0)
    (hyf : ∀ y : X, y ≠ 0 →
      ∃ f : StrongDual 𝕜 X, f ≠ 0 ∧ ∀ x : X, f x = 0 ↔ (B x) y = 0) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
      ((∃ E : StrongDual 𝕜 X ≃L[𝕜] X,
          (∀ x : X, ∀ f : StrongDual 𝕜 X, (B x) (E f) = f x) ∧
          (∀ f : StrongDual 𝕜 X, f ≠ 0 → ∀ y : X,
            (∀ x : X, f x = 0 ↔ (B x) y = 0) → ∃ c : 𝕜, c ≠ 0 ∧ y = c • E f) ∧
          (∀ x : X, ∀ f : StrongDual 𝕜 X,
            E.toContinuousLinearMap.comp
              ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x)).comp
                E.symm.toContinuousLinearMap) =
              ContinuousLinearMap.smulRight (B x) (E f))) ∨
       (∃ E : StrongDual 𝕜 X ≃L⋆[𝕜] X,
          (∀ x : X, ∀ f : StrongDual 𝕜 X, (B x) (E f) = starRingEnd 𝕜 (f x)) ∧
          (∀ f : StrongDual 𝕜 X, f ≠ 0 → ∀ y : X,
            (∀ x : X, f x = 0 ↔ (B x) y = 0) → ∃ c : 𝕜, c ≠ 0 ∧ y = c • E f) ∧
          (∀ x : X, ∀ f : StrongDual 𝕜 X,
            E.toContinuousLinearMap.comp
              ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x)).comp
                E.symm.toContinuousLinearMap) =
              ContinuousLinearMap.smulRight (B x) (E f)))) := by
  have hN : ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∃ M : ℝ, 0 < M ∧ ∀ x : X, ‖τ₁.toRingHom (f x)‖ ≤ M * ‖B x‖ := fun f hf ↦ by
    obtain ⟨y, hy, hker⟩ := hfy f hf
    have hf' : f.toLinearMap ≠ 0 := fun h0 ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
    let ev_y : StrongDual 𝕜 X →ₗ[𝕜] 𝕜 := (NormedSpace.inclusionInDoubleDual 𝕜 X y).toLinearMap
    obtain ⟨c, hc, hcy⟩ := exists_ne_zero_mul_map_of_ker_iff B.toLinearMap hf' ev_y hker
    refine ⟨‖c‖⁻¹ * ‖y‖, by positivity [norm_pos_iff.mpr hc, norm_pos_iff.mpr hy], fun x ↦ ?_⟩
    have hx : (B x) y = c * τ₁.toRingHom (f x) := hcy x
    have h1 : τ₁.toRingHom (f x) = c⁻¹ * (B x) y := by
      rw [hx, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [h1, norm_mul, norm_inv]
    calc ‖c‖⁻¹ * ‖(B x) y‖ ≤ ‖c‖⁻¹ * (‖B x‖ * ‖y‖) := by gcongr; exact (B x).le_opNorm y
      _ = ‖c‖⁻¹ * ‖y‖ * ‖B x‖ := by ring
  have hτ₁ : τ₁.toRingHom = RingHom.id 𝕜 ∨ τ₁.toRingHom = starRingEnd 𝕜 :=
    ringHom_eq_id_or_conj_of_bddOn_closedBall τ₁.toRingHom
      (exists_norm_map_le_of_forall_dual_bound hinf τ₁.toRingHom (fun x ↦ ‖B x‖) hN)
  have hτ₁_cont : Continuous τ₁.toRingHom := by
    rcases hτ₁ with hid | hconj
    · rw [hid]; exact continuous_id
    · rw [hconj]; exact RCLike.continuous_conj
  have hτ₁_symm_eq : ∀ z : 𝕜, τ₁.symm z = τ₁ z := fun z ↦ by
    rcases hτ₁ with hid | hconj
    · have hid' : ∀ w : 𝕜, τ₁ w = w := RingHom.congr_fun hid
      exact τ₁.injective (by rw [τ₁.apply_symm_apply, hid' (τ₁ z), hid' z])
    · have hconj' : ∀ w : 𝕜, τ₁ w = starRingEnd 𝕜 w := RingHom.congr_fun hconj
      exact τ₁.injective (by
        rw [τ₁.apply_symm_apply, hconj', hconj', RingHomCompTriple.comp_apply, RingHom.id_apply])
  have hB_cont : Continuous B := by
    refine continuous_of_semilinear_real_closed_graph hτ₁ B.toLinearMap fun u x g hu hBu ↦ ?_
    ext y
    by_cases hy : y = 0
    · simp [hy]
    · obtain ⟨f, hf, hker⟩ := hyf y hy
      have hf' : f.toLinearMap ≠ 0 :=
        fun h0 ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
      let ev_y : StrongDual 𝕜 X →ₗ[𝕜] 𝕜 := (NormedSpace.inclusionInDoubleDual 𝕜 X y).toLinearMap
      obtain ⟨c, _, hcy⟩ := exists_ne_zero_mul_map_of_ker_iff B.toLinearMap hf' ev_y hker
      have hL1 : Tendsto (fun n ↦ (B (u n)) y) atTop (𝓝 (g y)) :=
        ((ContinuousLinearMap.apply 𝕜 𝕜 y).continuous.tendsto g).comp hBu
      have hL2 : Tendsto (fun n ↦ c * τ₁.toRingHom (f (u n))) atTop (𝓝 (c * τ₁.toRingHom (f x))) :=
        ((continuous_const.mul (hτ₁_cont.comp f.continuous)).tendsto x).comp hu
      rw [show (fun n ↦ (B (u n)) y) = (fun n ↦ c * τ₁.toRingHom (f (u n))) from
        funext fun n ↦ hcy (u n)] at hL1
      exact (tendsto_nhds_unique hL1 hL2).trans (hcy x).symm
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
    intro Φ
    by_cases hΦ : Φ = 0
    · exact ⟨0, by simp [hΦ]⟩
    · let f_fun : StrongDual 𝕜 X :=
        { toFun := fun x ↦ τ₁.symm (Φ (B x))
          map_add' := fun x₁ x₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c x ↦ by
            rw [B.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
            exact congrArg (· * _) (τ₁.symm_apply_apply c)
          cont := (by simpa [funext hτ₁_symm_eq] using hτ₁_cont :
            Continuous fun z : 𝕜 ↦ τ₁.symm z).comp (Φ.continuous.comp hB_cont) }
      have hf_ne : f_fun ≠ 0 := fun h0 ↦ hΦ <| by
        ext g
        have hx : f_fun (B.symm g) = 0 := by rw [h0]; rfl
        change τ₁.symm (Φ (B (B.symm g))) = 0 at hx
        rwa [B.apply_symm_apply, map_eq_zero_iff _ τ₁.symm.injective] at hx
      obtain ⟨y₀, _, hker⟩ := hfy f_fun hf_ne
      have hkerΦ : ∀ g : StrongDual 𝕜 X, Φ g = 0 ↔ g y₀ = 0 := fun g ↦ by
        have h1 : f_fun (B.symm g) = 0 ↔ (B (B.symm g)) y₀ = 0 := hker (B.symm g)
        rw [B.apply_symm_apply] at h1
        change τ₁.symm (Φ (B (B.symm g))) = 0 ↔ g y₀ = 0 at h1
        rwa [B.apply_symm_apply, map_eq_zero_iff _ τ₁.symm.injective] at h1
      have hΦ' : Φ.toLinearMap ≠ 0 :=
        fun h0 ↦ hΦ (ContinuousLinearMap.ext (LinearMap.congr_fun h0))
      let ev_y₀ : StrongDual 𝕜 X →ₗ[𝕜] 𝕜 := (NormedSpace.inclusionInDoubleDual 𝕜 X y₀).toLinearMap
      obtain ⟨c, hc, hcy₀⟩ := exists_ne_zero_mul_map_of_ker_iff
        (LinearMap.id (R := 𝕜) (M := StrongDual 𝕜 X)) hΦ' ev_y₀ hkerΦ
      refine ⟨c⁻¹ • y₀, ?_⟩
      ext g
      change g (c⁻¹ • y₀) = Φ g
      have hgy₀ : g y₀ = c * Φ g := hcy₀ g
      rw [map_smul, smul_eq_mul, hgy₀, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨hsurj, ?_⟩
  rcases hτ₁ with hid | hconj
  · left
    let B_lin : X ≃ₗ[𝕜] StrongDual 𝕜 X :=
      { toFun := B, invFun := B.symm, left_inv := B.left_inv, right_inv := B.right_inv,
        map_add' := B.map_add',
        map_smul' := fun c x ↦ by rw [B.map_smulₛₗ, RingHom.congr_fun hid c] }
    exact build_dual_preAdjoint_cle (σ := RingHom.id 𝕜) continuous_id
      (B_lin.toContinuousLinearEquivOfContinuous hB_cont) hsurj
  · right
    let B_anti : X ≃ₗ⋆[𝕜] StrongDual 𝕜 X :=
      { toFun := B, invFun := B.symm, left_inv := B.left_inv, right_inv := B.right_inv,
        map_add' := B.map_add',
        map_smul' := fun c x ↦ by rw [B.map_smulₛₗ, RingHom.congr_fun hconj c] }
    exact build_dual_preAdjoint_cle (σ := starRingEnd 𝕜) RCLike.continuous_conj
      (B_anti.toContinuousLinearEquivOfContinuous hB_cont) hsurj

end BanachSemilinearUpgrade

/-! ### Part 4: Purely Algebraic and Finite-Dimensional Counterparts -/

section AlgebraicAndFinDim

/-- Purely algebraic direct-case rank-one conjugation for a semilinear equivalence
`A : V ≃ₛₗ[τ] V` over an arbitrary field `K` and arbitrary field automorphism `τ : K ≃+* K`. -/
theorem direct_semilinear_rankOne_conj_alg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {τ : K ≃+* K} (A : V ≃ₛₗ[τ.toRingHom] V) {f g : Module.Dual K V} (hf : f ≠ 0)
    (hker : ∀ z : V, f z = 0 ↔ g (A z) = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ x w : V,
      A ((LinearMap.smulRight f x) (A.symm w)) = c • (LinearMap.smulRight g (A x)) w := by
  obtain ⟨c, hc, hcg⟩ := exists_ne_zero_mul_map_of_ker_iff A.toLinearMap hf g hker
  refine ⟨c⁻¹, inv_ne_zero hc, fun x w ↦ ?_⟩
  have hgw : g w = c * τ (f (A.symm w)) := by
    have h1 : g (A (A.symm w)) = c * τ (f (A.symm w)) := hcg (A.symm w)
    rwa [A.apply_symm_apply] at h1
  have hfw : τ (f (A.symm w)) = c⁻¹ * g w := by
    rw [hgw, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  change A (f (A.symm w) • x) = c⁻¹ • (g w • A x)
  rw [A.map_smulₛₗ, show τ.toRingHom (f (A.symm w)) = c⁻¹ * g w from hfw, smul_smul]

/-- Purely algebraic dual-case pre-adjoint equivalence on a finite-dimensional vector space `V`
over an arbitrary field `K`, for an arbitrary field automorphism `τ₁ : K ≃+* K` and semilinear
isomorphism `B : V ≃ₛₗ[τ₁] Module.Dual K V`. -/
theorem dual_semilinear_preAdjoint_alg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {τ₁ : K ≃+* K} (B : V ≃ₛₗ[τ₁.toRingHom] Module.Dual K V) :
    ∃ E : Module.Dual K V ≃ₛₗ[τ₁.toRingHom] V,
      (∀ (x : V) (f : Module.Dual K V), (B x) (E f) = τ₁ (f x)) ∧
      (∀ (f : Module.Dual K V), f ≠ 0 → ∀ y : V,
        (∀ x : V, f x = 0 ↔ (B x) y = 0) → ∃ c : K, c ≠ 0 ∧ y = c • E f) ∧
      (∀ (x : V) (f : Module.Dual K V) (w : V),
        E (Module.Dual.transpose (R := K) (LinearMap.smulRight f x) (E.symm w)) =
          (LinearMap.smulRight (B x) (E f)) w) := by
  let J : V ≃ₗ[K] Module.Dual K (Module.Dual K V) :=
    LinearEquiv.ofBijective (Module.Dual.eval K V) (Module.bijective_dual_eval K V)
  have hJ_symm : ∀ (Φ : Module.Dual K (Module.Dual K V)) (g : Module.Dual K V),
      g (J.symm Φ) = Φ g := fun Φ g ↦ by
    change J (J.symm Φ) g = Φ g; rw [J.apply_symm_apply]
  let Ψ : Module.Dual K V ≃ₛₗ[τ₁.toRingHom] Module.Dual K (Module.Dual K V) :=
    { toFun := fun f ↦
        { toFun := fun g ↦ τ₁ (f (B.symm g))
          map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c g ↦ by
            rw [B.symm.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
            exact congrArg (· * _) (τ₁.apply_symm_apply c) }
      invFun := fun Φ ↦
        { toFun := fun x ↦ τ₁.symm (Φ (B x))
          map_add' := fun x₁ x₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c x ↦ by
            rw [B.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
            exact congrArg (· * _) (τ₁.symm_apply_apply c) }
      left_inv := fun f ↦ by
        ext x; change τ₁.symm (τ₁ (f (B.symm (B x)))) = f x
        rw [B.symm_apply_apply, τ₁.symm_apply_apply]
      right_inv := fun Φ ↦ by
        ext g; change τ₁ (τ₁.symm (Φ (B (B.symm g)))) = Φ g
        rw [B.apply_symm_apply, τ₁.apply_symm_apply]
      map_add' := fun f₁ f₂ ↦ by ext g; exact map_add τ₁ (f₁ (B.symm g)) (f₂ (B.symm g))
      map_smul' := fun c f ↦ by
        ext g; change τ₁ (c * f (B.symm g)) = τ₁ c * τ₁ (f (B.symm g)); exact map_mul τ₁ _ _ }
  let E : Module.Dual K V ≃ₛₗ[τ₁.toRingHom] V := Ψ.trans J.symm
  have hBE : ∀ (x : V) (f : Module.Dual K V), (B x) (E f) = τ₁ (f x) := fun x f ↦ by
    change (B x) (J.symm (Ψ f)) = τ₁ (f x)
    rw [hJ_symm]; change τ₁ (f (B.symm (B x))) = τ₁ (f x); rw [B.symm_apply_apply]
  refine ⟨E, hBE, fun f hf y hker ↦ ?_, fun x f w ↦ ?_⟩
  · obtain ⟨c, hc, hcy⟩ := exists_ne_zero_mul_map_of_ker_iff B.toLinearMap hf
      (Module.Dual.eval K V y) hker
    refine ⟨c, hc, J.injective ?_⟩
    ext g
    change g y = g (c • E f)
    rw [map_smul, smul_eq_mul]
    have h1 : (B (B.symm g)) y = c * τ₁ (f (B.symm g)) := hcy (B.symm g)
    rw [B.apply_symm_apply] at h1
    have h2 : (B (B.symm g)) (E f) = τ₁ (f (B.symm g)) := hBE (B.symm g) f
    rw [B.apply_symm_apply] at h2
    rw [h1, h2]
  · have hEw : (E.symm w) x = τ₁.symm ((B x) w) := by
      have h1 : (B x) (E (E.symm w)) = τ₁ ((E.symm w) x) := hBE x (E.symm w)
      rw [E.apply_symm_apply] at h1
      rw [h1, τ₁.symm_apply_apply]
    have htr : Module.Dual.transpose (R := K) (LinearMap.smulRight f x) (E.symm w) =
        (τ₁.symm ((B x) w)) • f := by
      ext z; change (E.symm w) (f z • x) = τ₁.symm ((B x) w) * f z
      rw [map_smul, smul_eq_mul, hEw, mul_comm]
    rw [htr, E.map_smulₛₗ]
    change τ₁ (τ₁.symm ((B x) w)) • E f = ((B x) w) • E f
    rw [τ₁.apply_symm_apply]

/-- Normed-space direct-case rank-one conjugation for an arbitrary (possibly discontinuous)
field automorphism `τ : 𝕜 ≃+* 𝕜` and semilinear equivalence `A : X ≃ₛₗ[τ] X`. -/
theorem direct_semilinear_rankOne_conj_finDim {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : 𝕜 ≃+* 𝕜} (A : X ≃ₛₗ[τ.toRingHom] X)
    {f g : StrongDual 𝕜 X} (hf : f ≠ 0) (hker : ∀ z : X, f z = 0 ↔ g (A z) = 0) :
    ∃ c : 𝕜, c ≠ 0 ∧ ∀ x w : X,
      A ((ContinuousLinearMap.smulRight f x) (A.symm w)) =
        c • (ContinuousLinearMap.smulRight g (A x)) w :=
  direct_semilinear_rankOne_conj_alg A
    (fun h0 ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h0))) hker

/-- Finite-dimensional normed-space dual-case pre-adjoint equivalence for an arbitrary (possibly
discontinuous) field automorphism `τ₁ : 𝕜 ≃+* 𝕜` and semilinear equivalence
`B : X ≃ₛₗ[τ₁] StrongDual 𝕜 X`. -/
theorem dual_semilinear_preAdjoint_finDim {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    {τ₁ : 𝕜 ≃+* 𝕜} (B : X ≃ₛₗ[τ₁.toRingHom] StrongDual 𝕜 X) :
    ∃ E : StrongDual 𝕜 X ≃ₛₗ[τ₁.toRingHom] X,
      (∀ (x : X) (f : StrongDual 𝕜 X), (B x) (E f) = τ₁ (f x)) ∧
      (∀ (f : StrongDual 𝕜 X), f ≠ 0 → ∀ y : X,
        (∀ x : X, f x = 0 ↔ (B x) y = 0) → ∃ c : 𝕜, c ≠ 0 ∧ y = c • E f) ∧
      (∀ (x : X) (f : StrongDual 𝕜 X) (w : X),
        E ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x) :
            StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) (E.symm w)) =
          (ContinuousLinearMap.smulRight (B x) (E f)) w) := by
  let eDual : Module.Dual 𝕜 X ≃ₗ[𝕜] StrongDual 𝕜 X := LinearMap.toContinuousLinearMap
  obtain ⟨E_alg, hBE, hscale, htr⟩ := dual_semilinear_preAdjoint_alg (B.trans eDual.symm)
  let E : StrongDual 𝕜 X ≃ₛₗ[τ₁.toRingHom] X := eDual.symm.trans E_alg
  refine ⟨E, fun x f ↦ hBE x (eDual.symm f), fun f hf y hker ↦ ?_, fun x f w ↦ ?_⟩
  · exact hscale (eDual.symm f) (fun h0 ↦ hf (eDual.symm.injective (by simpa using h0))) y hker
  · have harg : eDual.symm ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x) :
        StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) (E.symm w)) =
        Module.Dual.transpose (R := 𝕜) (LinearMap.smulRight (eDual.symm f) x) (E_alg.symm w) := by
      ext z
      change (E.symm w) (f z • x) = (E_alg.symm w) ((eDual.symm f) z • x)
      rfl
    change E_alg (eDual.symm ((ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.smulRight f x) :
      StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) (E.symm w))) = _
    rw [harg]
    exact htr x (eDual.symm f) w

end AlgebraicAndFinDim

end Papers.arxiv_2402_19130
