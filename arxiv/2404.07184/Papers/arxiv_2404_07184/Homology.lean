/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoe Cooperband, Allan McRobie, Cameron Millar, and Bernd Schulze, "Homology of Moment Frames",
arXiv:2404.07184 (v1), https://arxiv.org/abs/2404.07184v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2404_07184.Cosheaves

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Homology of Moment and Anchored Cosheaves, Mechanism Recovery, and Stress Counts

This module formalizes the main homological theorems in Sections 2, 3, and 5 of Cooperband,
McRobie, Millar, and Schulze, *Homology of Moment Frames* (`arXiv:2404.07184v1`):

1. **Maxwell--Calladine counting rule (`maxwell_calladine_count`, `maxwell_calladine_count_two`)**:
   proves `dim H_0(F) - dim H_1(F) = n|V| - |E|` (`2|V| - |E|` in `ℝ^2`).
2. **Moment cosheaf homology (`momentH0Equiv`, `momentH1Equiv`, `finrank_momentH0_eq`,
   `finrank_momentH1_eq_mul_cyclomaticNumber`)**: over a connected finite framework `(G, p)` in
   `ℝ^n`, `H_0(M)` has dimension `binom(n+1, 2)` (`3` in `ℝ^2`, `6` in `ℝ^3`) and `H_1(M)` has
   dimension `binom(n+1, 2) * (|E| - |V| + 1)`.
3. **Vanishing of `H_0(N)` under moment spanning (`IsMomentSpanningAt`,
   `subsingleton_anchoredH0_of_forall_isMomentSpanningAt`,
   `subsingleton_anchoredH0_two_of_connected`,
   `isMomentSpanningAt_three_of_not_collinear`)**: whenever incident edge moment ranges span
   `⋀^2 ℝ^n` at every vertex (automatically true in `ℝ^2` for every connected graph on `≥ 2`
   vertices, and in `ℝ^3` whenever every vertex has two non-collinear incident bars),
   `H_0(N) = 0`.
4. **Long exact sequence, reduced sequence, mechanism recovery, and orthogonal splitting
   (`forceMomentAnchored_sixTerm_exact`, `surjective_forceToMoment_h0Map_of_subsingleton`,
   `mechanismLoadSubmodule`, `mem_mechanismLoadSubmodule_iff`, `connectingToMechanism`,
   `mechanisms_from_anchored_frame`, `orthogonal_range_h1Map_eq_range_adjoint`,
   `anchoredH1OrthogonalSplittingAdjoint`)**: establishes the full six-term homology sequence
   `0 → H_1(F) → H_1(M) → H_1(N) → H_0(F) → H_0(M) → H_0(N) → 0`, surjectivity of
   `φ_* : H_0(F) → H_0(M)` under `H_0(N) = 0`, the reduced exact sequence
   `0 → H_1(F) → H_1(M) → H_1(N) → M(F) → 0`, recovery of every pin-jointed mechanism as the
   nodal shear resultant of an anchored-frame self-stress, and the orthogonal decomposition
   `H_1(N) ≃ im(π_*) ⊕ im(ϑᵀ)`.
5. **Alternating sum and anchored stress counting rule
   (`alternating_finrank_reduced_exact_sequence`,
   `finrank_forceH1_sub_finrank_mechanismLoad`, `anchor_frame_stress_count`,
   `anchor_frame_stress_count_connected`, `anchor_frame_stress_count_two`,
   `anchor_frame_stress_count_three`)**: proves `(|H_1(F)| - |M(F)|) + |H_1(N)| - |H_1(M)| = 0`,
   `dim H_1(N) = 2|E| - |V|` in `ℝ^2`, `dim H_1(N) = 5|E| - 3|V|` in `ℝ^3`, and the
   general-dimension identity uniting the circuit-rank count with the reduced Maxwell--Calladine
   count.

## Main declarations

* `Papers.arxiv_2404_07184.maxwell_calladine_count`,
  `Papers.arxiv_2404_07184.maxwell_calladine_count_two`: Maxwell--Calladine Euler count for `F`.
* `Papers.arxiv_2404_07184.finrank_forceCouple`, `Papers.arxiv_2404_07184.momentH0Equiv`,
  `Papers.arxiv_2404_07184.momentH1Equiv`, `Papers.arxiv_2404_07184.finrank_momentH0_eq`,
  `Papers.arxiv_2404_07184.finrank_momentH1_eq_mul_cyclomaticNumber`,
  `Papers.arxiv_2404_07184.finrank_momentH1_two_eq`,
  `Papers.arxiv_2404_07184.finrank_momentH1_three_eq`: homology and dimension formulas for `M`.
* `Papers.arxiv_2404_07184.IsMomentSpanningAt`,
  `Papers.arxiv_2404_07184.subsingleton_anchoredH0_of_forall_isMomentSpanningAt`,
  `Papers.arxiv_2404_07184.finrank_anchoredH0_eq_zero_of_forall_isMomentSpanningAt`,
  `Papers.arxiv_2404_07184.isMomentSpanningAt_two_of_adj`,
  `Papers.arxiv_2404_07184.subsingleton_anchoredH0_two_of_connected`,
  `Papers.arxiv_2404_07184.isMomentSpanningAt_three_of_not_collinear`: vanishing of `H_0(N)`.
* `Papers.arxiv_2404_07184.forceMomentAnchored_sixTerm_exact`,
  `Papers.arxiv_2404_07184.surjective_forceToMoment_h0Map_of_subsingleton`,
  `Papers.arxiv_2404_07184.surjective_forceToMoment_h0Map`,
  `Papers.arxiv_2404_07184.surjective_forceToMoment_h0Map_two_of_connected`,
  `Papers.arxiv_2404_07184.forceH0QuotMechanismEquivMomentH0`,
  `Papers.arxiv_2404_07184.mechanismLoadSubmodule`,
  `Papers.arxiv_2404_07184.mem_mechanismLoadSubmodule_iff`,
  `Papers.arxiv_2404_07184.connectingToMechanism`,
  `Papers.arxiv_2404_07184.surjective_connectingToMechanism`,
  `Papers.arxiv_2404_07184.mechanisms_from_anchored_frame`,
  `Papers.arxiv_2404_07184.anchoredH1OrthogonalSplitting`,
  `Papers.arxiv_2404_07184.orthogonal_range_h1Map_eq_range_adjoint`,
  `Papers.arxiv_2404_07184.anchoredH1OrthogonalSplittingAdjoint`,
  `Papers.arxiv_2404_07184.exists_anchoredH1OrthogonalSplittingAdjoint`:
  six-term and reduced exact sequences, mechanism recovery, and orthogonal splitting.
* `Papers.arxiv_2404_07184.alternating_finrank_reduced_exact_sequence`,
  `Papers.arxiv_2404_07184.finrank_forceH1_sub_finrank_mechanismLoad`,
  `Papers.arxiv_2404_07184.anchor_frame_stress_count`,
  `Papers.arxiv_2404_07184.anchor_frame_stress_count_connected`,
  `Papers.arxiv_2404_07184.anchor_frame_stress_count_two`,
  `Papers.arxiv_2404_07184.anchor_frame_stress_count_three`: alternating Euler sum and
  anchored-frame stress counting rule.

## Source correspondence

* `main2.tex` (`arXiv:2404.07184v1`):
  - Section 2, Equation (5): `maxwell_calladine_count`,
    `maxwell_calladine_count_two`.
  - Section 3, Equation (8): `momentH0Equiv`, `momentH1Equiv`,
    `finrank_momentH0_eq`, `finrank_momentH1_eq_mul_cyclomaticNumber`, `finrank_momentH1_two_eq`,
    `finrank_momentH1_three_eq`.
  - Section 5, Equations (10)–(12),
    Theorem 9 (`Mechanisms from the anchor-frame`): `IsMomentSpanningAt`,
    `subsingleton_anchoredH0_of_forall_isMomentSpanningAt`, `forceMomentAnchored_sixTerm_exact`,
    `surjective_forceToMoment_h0Map_of_subsingleton`, `mechanismLoadSubmodule`,
    `mem_mechanismLoadSubmodule_iff`, `connectingToMechanism`,
    `surjective_connectingToMechanism`, `mechanisms_from_anchored_frame`,
    `orthogonal_range_h1Map_eq_range_adjoint`, `anchoredH1OrthogonalSplittingAdjoint`.
  - Section 5.1, Equations (13)–(15), Theorem 11:
    `alternating_finrank_reduced_exact_sequence`, `finrank_forceH1_sub_finrank_mechanismLoad`,
    `anchor_frame_stress_count`, `anchor_frame_stress_count_connected`,
    `anchor_frame_stress_count_two`, `anchor_frame_stress_count_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07184

open SimpleGraph PaperLib.SimpleGraph

/-! ### Maxwell--Calladine Counting Rule for the Force Cosheaf -/

section MaxwellCalladine

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [Fintype V] [Fintype G.edgeSet]

/-- **Maxwell--Calladine counting rule (`eq:maxwell_rule`, general dimension `n`)**:
`dim H_0(F) - dim H_1(F) = n * |V| - |E|`. -/
theorem maxwell_calladine_count (F : BarJointFramework V G n) (orient : G.EdgeOrientation) :
    (Module.finrank ℝ ((forceCosheaf F orient).H0 orient) : ℤ) -
        (Module.finrank ℝ ((forceCosheaf F orient).H1 orient) : ℤ) =
      (n : ℤ) * (Fintype.card V : ℤ) - (Fintype.card G.edgeSet : ℤ) := by
  have heuler := (forceCosheaf F orient).eulerChar_chain_eq_homology orient
  rw [CellularCosheaf.finrank_chain0, CellularCosheaf.finrank_chain1] at heuler
  have hc0 : ∑ v : V, Module.finrank ℝ ((forceCosheaf F orient).vertexStalk v) =
      n * Fintype.card V := by
    simp [finrank_euclideanSpace, mul_comm]
  have hc1 : ∑ e : G.edgeSet, Module.finrank ℝ ((forceCosheaf F orient).edgeStalk e) =
      Fintype.card G.edgeSet := by
    simp [Module.finrank_self]
  rw [hc0, hc1] at heuler
  push_cast at heuler
  exact heuler.symm

/-- **Maxwell--Calladine counting rule in `ℝ^2` (`eq:maxwell_rule`)**:
`dim H_0(F) - dim H_1(F) = 2 * |V| - |E|`. -/
theorem maxwell_calladine_count_two (F : BarJointFramework V G 2) (orient : G.EdgeOrientation) :
    (Module.finrank ℝ ((forceCosheaf F orient).H0 orient) : ℤ) -
        (Module.finrank ℝ ((forceCosheaf F orient).H1 orient) : ℤ) =
      2 * (Fintype.card V : ℤ) - (Fintype.card G.edgeSet : ℤ) := by
  simpa using maxwell_calladine_count F orient

end MaxwellCalladine

/-! ### Moment Cosheaf Homology and Circuit Rank Count -/

section MomentHomology

/-- The dimension of the force-couple stalk `⋀^2 ℝ^n × ℝ^n` is `(n + 1).choose 2`
(`3` in `ℝ^2` and `6` in `ℝ^3`). -/
theorem finrank_forceCouple (n : ℕ) :
    Module.finrank ℝ (ForceCouple n) = (n + 1).choose 2 := by
  rw [Module.finrank_prod, finrank_bivector, finrank_euclideanSpace, Fintype.card_fin,
    Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [Fintype G.edgeSet]

/-- Linear equivalence `H_0(M) ≃ₗ[ℝ] H_0(constantCosheaf G ℝ (ForceCouple n))`. -/
noncomputable def momentH0Equiv (F : BarJointFramework V G n) (orient : G.EdgeOrientation) :
    (momentCosheaf F).H0 orient ≃ₗ[ℝ]
      (constantCosheaf G ℝ (ForceCouple n)).H0 orient :=
  (momentCosheafIsoConstant F).h0Equiv orient

/-- Linear equivalence `H_1(M) ≃ₗ[ℝ] H_1(constantCosheaf G ℝ (ForceCouple n))`. -/
noncomputable def momentH1Equiv (F : BarJointFramework V G n) (orient : G.EdgeOrientation) :
    (momentCosheaf F).H1 orient ≃ₗ[ℝ]
      (constantCosheaf G ℝ (ForceCouple n)).H1 orient :=
  (momentCosheafIsoConstant F).h1Equiv orient

/-- Over a connected finite graph `G`, `dim H_0(M) = (n + 1).choose 2`. -/
theorem finrank_momentH0_eq [Finite V] (F : BarJointFramework V G n) (hconn : G.Connected)
    (orient : G.EdgeOrientation) :
    Module.finrank ℝ ((momentCosheaf F).H0 orient) = (n + 1).choose 2 := by
  cases nonempty_fintype V
  rw [(momentH0Equiv F orient).finrank_eq, finrank_constantCosheafH0 hconn orient,
    finrank_forceCouple]

variable [Fintype V]

/-- Over a connected finite graph `G`, `dim H_1(M) = (n + 1).choose 2 * cyclomaticNumber(G)`. -/
theorem finrank_momentH1_eq_mul_cyclomaticNumber (F : BarJointFramework V G n)
    (hconn : G.Connected) (orient : G.EdgeOrientation) :
    Module.finrank ℝ ((momentCosheaf F).H1 orient) =
      (n + 1).choose 2 * G.cyclomaticNumber := by
  rw [(momentH1Equiv F orient).finrank_eq,
    finrank_constantCosheafH1_eq_mul_cyclomaticNumber hconn orient, finrank_forceCouple]

/-- In `ℝ^2`, `dim H_1(M) + 3 * |V| = 3 * (|E| + 1)` over any connected finite graph `G`. -/
theorem finrank_momentH1_two_eq (F : BarJointFramework V G 2) (hconn : G.Connected)
    (orient : G.EdgeOrientation) :
    Module.finrank ℝ ((momentCosheaf F).H1 orient) + 3 * Fintype.card V =
      3 * (Fintype.card G.edgeSet + 1) := by
  rw [(momentH1Equiv F orient).finrank_eq]
  have h : Module.finrank ℝ ((constantCosheaf G ℝ (ForceCouple 2)).H1 orient) +
      Module.finrank ℝ (ForceCouple 2) * Fintype.card V =
      Module.finrank ℝ (ForceCouple 2) * (Fintype.card G.edgeSet + 1) :=
    finrank_constantCosheafH1_add hconn orient
  have hfc : Module.finrank ℝ (ForceCouple 2) = 3 := by
    rw [finrank_forceCouple]
    decide
  rw [hfc] at h
  exact h

/-- In `ℝ^3`, `dim H_1(M) + 6 * |V| = 6 * (|E| + 1)` over any connected finite graph `G`. -/
theorem finrank_momentH1_three_eq (F : BarJointFramework V G 3) (hconn : G.Connected)
    (orient : G.EdgeOrientation) :
    Module.finrank ℝ ((momentCosheaf F).H1 orient) + 6 * Fintype.card V =
      6 * (Fintype.card G.edgeSet + 1) := by
  rw [(momentH1Equiv F orient).finrank_eq]
  have h : Module.finrank ℝ ((constantCosheaf G ℝ (ForceCouple 3)).H1 orient) +
      Module.finrank ℝ (ForceCouple 3) * Fintype.card V =
      Module.finrank ℝ (ForceCouple 3) * (Fintype.card G.edgeSet + 1) :=
    finrank_constantCosheafH1_add hconn orient
  have hfc : Module.finrank ℝ (ForceCouple 3) = 6 := by
    rw [finrank_forceCouple]
    decide
  rw [hfc] at h
  exact h

end MomentHomology

/-! ### Vanishing of `H_0(N)` under Moment Spanning -/

section AnchoredH0Vanishing

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- A framework `(G, p)` in `ℝ^n` is *moment-spanning* at vertex `v` if the bivectors
`f ∧ (p_v - p_u)` generated by incident bars `{u, v}` span `⋀^2 ℝ^n`. -/
def IsMomentSpanningAt (F : BarJointFramework V G n) (v : V) : Prop :=
  Submodule.span ℝ {μ : Bivector n |
    ∃ (u : V) (_ : G.Adj u v) (f : EuclideanSpace ℝ (Fin n)),
      wedge2 f (F.pos v - F.pos u) = μ} = ⊤

private lemma single_wedge_mem_range_anchored [DecidableEq V] [Fintype G.edgeSet]
    (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    {u v : V} (hadj : G.Adj u v) (f : EuclideanSpace ℝ (Fin n)) :
    Pi.single (M := fun _ : V ↦ Bivector n) v (wedge2 f (F.pos v - F.pos u)) ∈
      LinearMap.range ((anchoredCosheaf F).boundary orient) := by
  classical
  let e : G.edgeSet := ⟨s(u, v), hadj⟩
  have hother_v : ∀ (hw : v ∈ e.1), Sym2.Mem.other hw = u := by
    intro hw
    have hmk : s(v, Sym2.Mem.other hw) = s(v, u) := by
      rw [Sym2.other_spec hw, Sym2.eq_swap]
    exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 hadj.ne'
  have hother_u : ∀ (hw : u ∈ e.1), Sym2.Mem.other hw = v := by
    intro hw
    have hmk : s(u, Sym2.Mem.other hw) = s(u, v) := Sym2.other_spec hw
    exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 hadj.ne
  let μ : Bivector n := wedge2 f ((1 / 2 : ℝ) • (F.pos v - F.pos u))
  have hμ_two : (2 : ℝ) • μ = wedge2 f (F.pos v - F.pos u) := by
    dsimp [μ]
    rw [wedge2_smul_right, smul_smul]
    norm_num
  have hcases : (orient.src e = u ∧ orient.dst e = v) ∨
      (orient.src e = v ∧ orient.dst e = u) := by
    have hmk := orient.mk_eq e
    change s(orient.src e, orient.dst e) = s(u, v) at hmk
    exact Sym2.eq_iff.mp hmk
  rcases hcases with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
  · let w₁ : (anchoredCosheaf F).Chain1 := Pi.single e (μ, 0)
    let w₂ : (anchoredCosheaf F).Chain1 := Pi.single e (0, Submodule.Quotient.mk f)
    refine ⟨w₁ + w₂, ?_⟩
    rw [map_add]
    ext z
    rw [Pi.add_apply, CellularCosheaf.boundary_single, CellularCosheaf.boundary_single]
    by_cases hzv : z = v
    · subst hzv
      rw [Pi.single_eq_same, ← hdst, CellularCosheaf.edgeContribution_dst,
        CellularCosheaf.edgeContribution_dst]
      congr 1
      rw [anchoredCosheaf_extendMap_apply, ← Submodule.Quotient.mk_zero,
        anchoredCosheaf_extendMap_apply]
      simp only [hdst, hother_v, wedge2_zero_left, add_zero, zero_add]
      change μ + μ = wedge2 f (F.pos z - F.pos u)
      rw [← two_smul ℝ μ, hμ_two]
    · by_cases hzu : z = u
      · subst hzu
        rw [Pi.single_eq_of_ne hzv, ← hsrc, CellularCosheaf.edgeContribution_src,
          CellularCosheaf.edgeContribution_src]
        congr 1
        rw [anchoredCosheaf_extendMap_apply, ← Submodule.Quotient.mk_zero,
          anchoredCosheaf_extendMap_apply]
        simp only [hsrc, hother_u, wedge2_zero_left, add_zero, zero_add]
        have hneg : wedge2 f ((1 / 2 : ℝ) • (F.pos z - F.pos v)) = - μ := by
          dsimp [μ]
          rw [← neg_sub (F.pos v) (F.pos z), smul_neg, wedge2_neg_right]
        rw [hneg]
        abel
      · have hz : z ∉ e.1 := by
          rw [orient.mem_iff, hsrc, hdst]
          tauto
        simp [Pi.single_eq_of_ne hzv, CellularCosheaf.edgeContribution_of_notMem _ _ hz]
  · let w₁ : (anchoredCosheaf F).Chain1 := Pi.single e (-μ, 0)
    let w₂ : (anchoredCosheaf F).Chain1 := Pi.single e (0, Submodule.Quotient.mk (-f))
    refine ⟨w₁ + w₂, ?_⟩
    rw [map_add]
    ext z
    rw [Pi.add_apply, CellularCosheaf.boundary_single, CellularCosheaf.boundary_single]
    by_cases hzv : z = v
    · subst hzv
      rw [Pi.single_eq_same, ← hsrc, CellularCosheaf.edgeContribution_src,
        CellularCosheaf.edgeContribution_src]
      congr 1
      rw [anchoredCosheaf_extendMap_apply, ← Submodule.Quotient.mk_zero,
        anchoredCosheaf_extendMap_apply]
      simp only [hsrc, hother_v, wedge2_zero_left, wedge2_neg_left, add_zero, zero_add, neg_neg]
      change μ + μ = wedge2 f (F.pos z - F.pos u)
      rw [← two_smul ℝ μ, hμ_two]
    · by_cases hzu : z = u
      · subst hzu
        rw [Pi.single_eq_of_ne hzv, ← hdst, CellularCosheaf.edgeContribution_dst,
          CellularCosheaf.edgeContribution_dst]
        congr 1
        rw [anchoredCosheaf_extendMap_apply, ← Submodule.Quotient.mk_zero,
          anchoredCosheaf_extendMap_apply]
        simp only [hdst, hother_u, wedge2_zero_left, wedge2_neg_left, add_zero, zero_add]
        have hneg : wedge2 f ((1 / 2 : ℝ) • (F.pos z - F.pos v)) = - μ := by
          dsimp [μ]
          rw [← neg_sub (F.pos v) (F.pos z), smul_neg, wedge2_neg_right]
        rw [hneg]
        abel
      · have hz : z ∉ e.1 := by
          rw [orient.mem_iff, hsrc, hdst]
          tauto
        simp [Pi.single_eq_of_ne hzv, CellularCosheaf.edgeContribution_of_notMem _ _ hz]

/-- If `(G, p)` is moment-spanning at every vertex, then `H_0(N) = 0` (`Subsingleton`). -/
theorem subsingleton_anchoredH0_of_forall_isMomentSpanningAt [Finite V] [Fintype G.edgeSet]
    (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (hspan : ∀ v : V, IsMomentSpanningAt F v) :
    Subsingleton ((anchoredCosheaf F).H0 orient) := by
  classical
  cases nonempty_fintype V
  have htop : LinearMap.range ((anchoredCosheaf F).boundary orient) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hdecomp : g = ∑ v : V, Pi.single (M := fun _ : V ↦ Bivector n) v (g v) := by
      ext z
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    have hmem : g v ∈ Submodule.span ℝ {μ : Bivector n |
        ∃ (u : V) (_ : G.Adj u v) (f : EuclideanSpace ℝ (Fin n)),
          wedge2 f (F.pos v - F.pos u) = μ} := by
      rw [hspan v]
      exact Submodule.mem_top
    refine Submodule.span_induction (fun μ hμ ↦ ?_) (by simp)
      (fun μ₁ μ₂ _ _ ih₁ ih₂ ↦ by rw [Pi.single_add]; exact Submodule.add_mem _ ih₁ ih₂)
      (fun r μ _ ih ↦ by rw [Pi.single_smul]; exact Submodule.smul_mem _ r ih) hmem
    rcases hμ with ⟨u, hadj, f, rfl⟩
    exact single_wedge_mem_range_anchored F orient hadj f
  rw [Submodule.Quotient.subsingleton_iff]
  exact htop

/-- Corollary: `dim H_0(N) = 0` whenever `(G, p)` is moment-spanning at every vertex. -/
theorem finrank_anchoredH0_eq_zero_of_forall_isMomentSpanningAt [Finite V] [Fintype G.edgeSet]
    (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (hspan : ∀ v : V, IsMomentSpanningAt F v) :
    Module.finrank ℝ ((anchoredCosheaf F).H0 orient) = 0 := by
  have _ := subsingleton_anchoredH0_of_forall_isMomentSpanningAt F orient hspan
  exact Module.finrank_zero_of_subsingleton

/-- In `ℝ^2`, any single incident non-degenerate edge `{u, v}` makes `(G, p)` moment-spanning
at `v`. -/
theorem isMomentSpanningAt_two_of_adj (F : BarJointFramework V G 2) {u v : V} (hadj : G.Adj u v) :
    IsMomentSpanningAt F v := by
  rw [IsMomentSpanningAt, eq_top_iff]
  intro μ _
  let d := F.pos v - F.pos u
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (F.nondegenerate hadj).symm
  let f : EuclideanSpace ℝ (Fin 2) :=
    (- d 1) • EuclideanSpace.single 0 1 + d 0 • EuclideanSpace.single 1 1
  have hfw : wedge2 f d = (-(d 0 ^ 2 + d 1 ^ 2)) •
      wedge2 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    rw [wedge2_fin_two_eq]
    have hf0 : f 0 = - d 1 := by simp [f]
    have hf1 : f 1 = d 0 := by simp [f]
    rw [hf0, hf1]
    congr 1
    ring
  have hsq_ne : -(d 0 ^ 2 + d 1 ^ 2) ≠ 0 := by
    intro h0
    have hsum0 : d 0 ^ 2 + d 1 ^ 2 = 0 := by linarith
    have hd0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have hd1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    apply hd_ne
    ext i
    fin_cases i <;> simp [hd0, hd1]
  have hbasis_mem : wedge2 (EuclideanSpace.single (0 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1) ∈
      Submodule.span ℝ {ω : Bivector 2 |
        ∃ (u' : V) (_ : G.Adj u' v) (f' : EuclideanSpace ℝ (Fin 2)),
          wedge2 f' (F.pos v - F.pos u') = ω} := by
    have hgen : wedge2 f d ∈ Submodule.span ℝ {ω : Bivector 2 |
        ∃ (u' : V) (_ : G.Adj u' v) (f' : EuclideanSpace ℝ (Fin 2)),
          wedge2 f' (F.pos v - F.pos u') = ω} :=
      Submodule.subset_span ⟨u, hadj, f, rfl⟩
    have hsmul := Submodule.smul_mem _ (-(d 0 ^ 2 + d 1 ^ 2))⁻¹ hgen
    rwa [hfw, smul_smul, inv_mul_cancel₀ hsq_ne, one_smul] at hsmul
  have hμ_gen : μ ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ 2)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  refine Submodule.span_induction (fun ω hω ↦ ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ ih₁ ih₂ ↦ Submodule.add_mem _ ih₁ ih₂)
    (fun r _ _ ih ↦ Submodule.smul_mem _ r ih) hμ_gen
  rcases hω with ⟨vec, rfl⟩
  have hvec : vec = ![vec 0, vec 1] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, ← wedge2_eq_ιMulti, wedge2_fin_two_eq]
  exact Submodule.smul_mem _ _ hbasis_mem

/-- In `ℝ^2`, `H_0(N) = 0` for every connected finite framework on at least `2` vertices. -/
theorem subsingleton_anchoredH0_two_of_connected [Fintype V] [Fintype G.edgeSet]
    (F : BarJointFramework V G 2) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (orient : G.EdgeOrientation) :
    Subsingleton ((anchoredCosheaf F).H0 orient) := by
  apply subsingleton_anchoredH0_of_forall_isMomentSpanningAt
  intro v
  have hex : ∃ u : V, u ≠ v := by
    by_contra! hall
    have hle : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  rcases hex with ⟨u, huv⟩
  rcases (hconn.preconnected v u).some with _ | @⟨_, w, _, hadj, _⟩
  · exact (huv rfl).elim
  · exact isMomentSpanningAt_two_of_adj F hadj.symm

/-- In `ℝ^3`, any two non-collinear incident bars `{u₁, v}` and `{u₂, v}` make `(G, p)`
moment-spanning at `v`. -/
theorem isMomentSpanningAt_three_of_not_collinear (F : BarJointFramework V G 3)
    {v u₁ u₂ : V} (hadj₁ : G.Adj u₁ v) (hadj₂ : G.Adj u₂ v)
    (hli : LinearIndependent ℝ ![F.pos v - F.pos u₁, F.pos v - F.pos u₂]) :
    IsMomentSpanningAt F v := by
  let S := Submodule.span ℝ {μ : Bivector 3 |
    ∃ (u : V) (_ : G.Adj u v) (f : EuclideanSpace ℝ (Fin 3)),
      wedge2 f (F.pos v - F.pos u) = μ}
  let d₁ := F.pos v - F.pos u₁
  let d₂ := F.pos v - F.pos u₂
  have hd₁_mem : ∀ f : EuclideanSpace ℝ (Fin 3), wedge2 f d₁ ∈ S := fun f ↦
    Submodule.subset_span ⟨u₁, hadj₁, f, rfl⟩
  have hd₂_mem : ∀ f : EuclideanSpace ℝ (Fin 3), wedge2 f d₂ ∈ S := fun f ↦
    Submodule.subset_span ⟨u₂, hadj₂, f, rfl⟩
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range ![d₁, d₂])
  have hP_ne_top : P ≠ ⊤ := by
    intro htop
    have hrank : Module.finrank ℝ P = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hrank
    omega
  obtain ⟨d₃, hd₃_notMem⟩ : ∃ d₃ : EuclideanSpace ℝ (Fin 3), d₃ ∉ P := by
    by_contra! hall
    apply hP_ne_top
    rw [eq_top_iff]
    exact fun x _ ↦ hall x
  let B : Set (EuclideanSpace ℝ (Fin 3)) := {d₁, d₂, d₃}
  have hspan_top : Submodule.span ℝ B = ⊤ := by
    have hP_eq : P = Submodule.span ℝ {d₁, d₂} := by
      dsimp [P]
      congr 1
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hlt : P < Submodule.span ℝ B := by
      rw [lt_iff_le_and_ne]
      refine ⟨?_, ?_⟩
      · rw [hP_eq]
        exact Submodule.span_mono (by intro x hx; simp [B] at hx ⊢; tauto)
      · intro heq
        apply hd₃_notMem
        rw [heq]
        exact Submodule.subset_span (by simp [B])
    have hrank_gt : Module.finrank ℝ P < Module.finrank ℝ (Submodule.span ℝ B) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hrank_P : Module.finrank ℝ P = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hrank_le : Module.finrank ℝ (Submodule.span ℝ B) ≤ 3 := by
      calc Module.finrank ℝ (Submodule.span ℝ B)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.finrank_le _
        _ = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hwedge_all : ∀ x y : EuclideanSpace ℝ (Fin 3), wedge2 x y ∈ S := by
    have hright : ∀ x y : EuclideanSpace ℝ (Fin 3), y ∈ Submodule.span ℝ B →
        wedge2 x y ∈ S := by
      intro x y hy
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
        (fun z₁ z₂ _ _ ih₁ ih₂ ↦ by rw [wedge2_add_right]; exact Submodule.add_mem _ ih₁ ih₂)
        (fun r z _ ih ↦ by rw [wedge2_smul_right]; exact Submodule.smul_mem _ r ih) hy
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz1 | hz2 | hz3
      · rw [hz1]
        exact hd₁_mem x
      · rw [hz2]
        exact hd₂_mem x
      · rw [hz3]
        have hx : x ∈ Submodule.span ℝ B := by
          rw [hspan_top]
          exact Submodule.mem_top
        refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
          (fun w₁ w₂ _ _ ih₁ ih₂ ↦ by rw [wedge2_add_left]; exact Submodule.add_mem _ ih₁ ih₂)
          (fun r w _ ih ↦ by rw [wedge2_smul_left]; exact Submodule.smul_mem _ r ih) hx
        simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw1 | hw2 | hw3
        · rw [hw1, wedge2_swap]
          exact Submodule.neg_mem _ (hd₁_mem d₃)
        · rw [hw2, wedge2_swap]
          exact Submodule.neg_mem _ (hd₂_mem d₃)
        · rw [hw3, wedge2_self]
          exact Submodule.zero_mem _
    intro x y
    exact hright x y (by rw [hspan_top]; exact Submodule.mem_top)
  rw [IsMomentSpanningAt, eq_top_iff]
  intro μ _
  have hμ_gen : μ ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ 2)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  refine Submodule.span_induction (fun ω hω ↦ ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ ih₁ ih₂ ↦ Submodule.add_mem _ ih₁ ih₂)
    (fun r _ _ ih ↦ Submodule.smul_mem _ r ih) hμ_gen
  rcases hω with ⟨vec, rfl⟩
  have hvec : vec = ![vec 0, vec 1] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, ← wedge2_eq_ιMulti]
  exact hwedge_all (vec 0) (vec 1)

end AnchoredH0Vanishing

/-! ### Reduced Exact Sequence, Mechanism Recovery, and Anchored Stress Count -/

section ReducedExactSequence

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [Fintype G.edgeSet]

/-- The subspace `M(F) = ker(φ_* : H_0(F) → H_0(M))` of self-equilibrated external nodal loads
(orthogonal to infinitesimal rigid-body motions, isomorphic to pin-jointed mechanisms). -/
noncomputable def mechanismLoadSubmodule (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) :
    Submodule ℝ ((forceCosheaf F orient).H0 orient) :=
  LinearMap.ker ((forceToMomentCosheafMap F orient).h0Map orient)

/-- Over a connected finite graph `G`, a nodal load class `[f] ∈ H_0(F)` lies in `M(F)` if and
only if it has zero net force `∑ v, f v = 0` and zero net moment `∑ v, f v ∧ p_v = 0`. -/
theorem mem_mechanismLoadSubmodule_iff [Fintype V] (F : BarJointFramework V G n)
    (hconn : G.Connected) (orient : G.EdgeOrientation)
    (f : (forceCosheaf F orient).Chain0) :
    Submodule.Quotient.mk f ∈ mechanismLoadSubmodule F orient ↔
      (∑ v : V, f v = 0) ∧ (∑ v : V, wedge2 (f v) (F.pos v) = 0) := by
  rw [mechanismLoadSubmodule, LinearMap.mem_ker, CellularCosheaf.Hom.h0Map_mk,
    Submodule.Quotient.mk_eq_zero]
  let ψ := momentCosheafIsoConstant F
  let toHom : CellularCosheaf.Hom (momentCosheaf F) (constantCosheaf G ℝ (ForceCouple n)) :=
    { onEdge := fun e ↦ (ψ.edgeEquiv e).toLinearMap
      onVertex := fun v ↦ (ψ.vertexEquiv v).toLinearMap
      comm_extend := ψ.comm_extend }
  let invHom : CellularCosheaf.Hom (constantCosheaf G ℝ (ForceCouple n)) (momentCosheaf F) :=
    { onEdge := fun e ↦ (ψ.edgeEquiv e).symm.toLinearMap
      onVertex := fun v ↦ (ψ.vertexEquiv v).symm.toLinearMap
      comm_extend := fun e v hv y ↦ by
        apply (ψ.vertexEquiv v).injective
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        rw [← ψ.comm_extend e v hv ((ψ.edgeEquiv e).symm y), LinearEquiv.apply_symm_apply] }
  have hiff : (forceToMomentCosheafMap F orient).chain0Map f ∈
      LinearMap.range ((momentCosheaf F).boundary orient) ↔
      toHom.chain0Map ((forceToMomentCosheafMap F orient).chain0Map f) ∈
        LinearMap.range ((constantCosheaf G ℝ (ForceCouple n)).boundary orient) := by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨toHom.chain1Map w, ?_⟩
      have hcomm := LinearMap.congr_fun (toHom.boundary_comp_chain1Map orient) w
      simp only [LinearMap.comp_apply, hw] at hcomm
      exact hcomm
    · rintro ⟨w', hw'⟩
      refine ⟨invHom.chain1Map w', ?_⟩
      have hcomm := LinearMap.congr_fun (invHom.boundary_comp_chain1Map orient) w'
      simp only [LinearMap.comp_apply, hw'] at hcomm
      rw [hcomm]
      funext v
      simp only [CellularCosheaf.Hom.chain0Map_apply]
      exact (ψ.vertexEquiv v).symm_apply_apply _
  rw [hiff, mem_range_boundary_constantCosheaf_iff hconn orient]
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero,
    toHom, CellularCosheaf.Hom.chain0Map_apply, LinearEquiv.coe_coe]
  have h1 : ∀ c : V,
      ((ψ.vertexEquiv c)
        (((forceToMomentCosheafMap F orient).onVertex c) (f c))).1 =
        - wedge2 (f c) (F.pos c) := by
    intro c
    rw [forceToMomentCosheafMap_onVertex_apply, momentCosheafIsoConstant_vertexEquiv_apply,
      zero_sub]
  have h2 : ∀ c : V,
      ((ψ.vertexEquiv c)
        (((forceToMomentCosheafMap F orient).onVertex c) (f c))).2 = f c := by
    intro c
    rw [forceToMomentCosheafMap_onVertex_apply, momentCosheafIsoConstant_vertexEquiv_apply]
  simp only [h1, h2, Finset.sum_neg_distrib, neg_eq_zero]
  tauto

/-- The connecting homomorphism `ϑ : H_1(N) →ₗ[ℝ] M(F)` mapping anchored-frame self-stresses to
self-equilibrated mechanism loads. -/
noncomputable def connectingToMechanism (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) :
    (anchoredCosheaf F).H1 orient →ₗ[ℝ] mechanismLoadSubmodule F orient :=
  ((forceMomentAnchoredShortExact F orient).connectingHom orient).codRestrict
    (mechanismLoadSubmodule F orient) fun z ↦ by
      rw [mechanismLoadSubmodule,
        ← (forceMomentAnchoredShortExact F orient).range_connectingHom_eq_ker_h0Map orient]
      exact LinearMap.mem_range_self _ z

@[simp]
theorem coe_connectingToMechanism_apply (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (z : (anchoredCosheaf F).H1 orient) :
    (connectingToMechanism F orient z : (forceCosheaf F orient).H0 orient) =
      (forceMomentAnchoredShortExact F orient).connectingHom orient z := by rfl

/-- **Theorem 9 (`Mechanisms from the anchor-frame`)**: every pin-jointed truss mechanism in
`M(F)` is the nodal shear resultant `ϑ(z)` of an anchored-frame self-stress `z ∈ H_1(N)`. -/
theorem surjective_connectingToMechanism (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) :
    Function.Surjective (connectingToMechanism F orient) := by
  rintro ⟨u, hu⟩
  rw [mechanismLoadSubmodule,
    ← (forceMomentAnchoredShortExact F orient).range_connectingHom_eq_ker_h0Map orient,
    LinearMap.mem_range] at hu
  rcases hu with ⟨z, rfl⟩
  exact ⟨z, rfl⟩

/-- **Six-term homology long exact sequence (`eq:les`, `eq:moment_les`)**: exactness of
`0 → H_1(F) --φ_*--> H_1(M) --π_*--> H_1(N) --ϑ--> H_0(F) --φ_*--> H_0(M) --π_*--> H_0(N) → 0`. -/
theorem forceMomentAnchored_sixTerm_exact (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) :
    Function.Injective ((forceToMomentCosheafMap F orient).h1Map orient) ∧
      LinearMap.range ((forceToMomentCosheafMap F orient).h1Map orient) =
        LinearMap.ker ((momentToAnchoredCosheafMap F).h1Map orient) ∧
      LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient) =
        LinearMap.ker ((forceMomentAnchoredShortExact F orient).connectingHom orient) ∧
      LinearMap.range ((forceMomentAnchoredShortExact F orient).connectingHom orient) =
        LinearMap.ker ((forceToMomentCosheafMap F orient).h0Map orient) ∧
      LinearMap.range ((forceToMomentCosheafMap F orient).h0Map orient) =
        LinearMap.ker ((momentToAnchoredCosheafMap F).h0Map orient) ∧
      Function.Surjective ((momentToAnchoredCosheafMap F).h0Map orient) := by
  have hse := forceMomentAnchoredShortExact F orient
  exact ⟨hse.h1Map_injective orient, hse.range_h1Map_eq_ker orient,
    hse.range_h1Map_pi_eq_ker_connectingHom orient,
    hse.range_connectingHom_eq_ker_h0Map orient,
    hse.range_h0Map_eq_ker orient, hse.h0Map_surjective orient⟩

/-- **Equation (11)**: whenever `H_0(N) = 0` (`Subsingleton`), exactness at `H_0(M)` implies that
`φ_* : H_0(F) → H_0(M)` is surjective. -/
theorem surjective_forceToMoment_h0Map_of_subsingleton (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (hsub : Subsingleton ((anchoredCosheaf F).H0 orient)) :
    Function.Surjective ((forceToMomentCosheafMap F orient).h0Map orient) := by
  rw [← LinearMap.range_eq_top,
    (forceMomentAnchoredShortExact F orient).range_h0Map_eq_ker orient,
    LinearMap.ker_eq_top]
  ext x
  exact Subsingleton.elim _ _

/-- Over a finite moment-spanning framework `(G, p)` in `ℝ^n`, `φ_* : H_0(F) → H_0(M)` is
surjective. -/
theorem surjective_forceToMoment_h0Map [Finite V] (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (hspan : ∀ v : V, IsMomentSpanningAt F v) :
    Function.Surjective ((forceToMomentCosheafMap F orient).h0Map orient) :=
  surjective_forceToMoment_h0Map_of_subsingleton F orient
    (subsingleton_anchoredH0_of_forall_isMomentSpanningAt F orient hspan)

/-- In `ℝ^2`, `φ_* : H_0(F) → H_0(M)` is surjective for every connected finite framework on at
least `2` vertices. -/
theorem surjective_forceToMoment_h0Map_two_of_connected [Fintype V]
    (F : BarJointFramework V G 2) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (orient : G.EdgeOrientation) :
    Function.Surjective ((forceToMomentCosheafMap F orient).h0Map orient) :=
  surjective_forceToMoment_h0Map_of_subsingleton F orient
    (subsingleton_anchoredH0_two_of_connected F hconn hcard orient)

/-- When `H_0(N) = 0`, quotienting `H_0(F)` by the mechanism subspace `M(F) = ker φ_*` yields
the rigid-body DOF space isomorphic to `H_0(M)` (`eq:moment_les`). -/
noncomputable def forceH0QuotMechanismEquivMomentH0 (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (hsub : Subsingleton ((anchoredCosheaf F).H0 orient)) :
    ((forceCosheaf F orient).H0 orient ⧸ mechanismLoadSubmodule F orient) ≃ₗ[ℝ]
      (momentCosheaf F).H0 orient :=
  LinearMap.quotKerEquivOfSurjective ((forceToMomentCosheafMap F orient).h0Map orient)
    (surjective_forceToMoment_h0Map_of_subsingleton F orient hsub)

/-- **Reduced exact sequence (`eq:moment_les_reduced`)**: exactness of
`0 → H_1(F) --φ_*--> H_1(M) --π_*--> H_1(N) --ϑ--> M(F) → 0`. -/
theorem mechanisms_from_anchored_frame (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) :
    Function.Injective ((forceToMomentCosheafMap F orient).h1Map orient) ∧
      LinearMap.range ((forceToMomentCosheafMap F orient).h1Map orient) =
        LinearMap.ker ((momentToAnchoredCosheafMap F).h1Map orient) ∧
      LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient) =
        LinearMap.ker (connectingToMechanism F orient) ∧
      Function.Surjective (connectingToMechanism F orient) := by
  have hse := forceMomentAnchoredShortExact F orient
  refine ⟨hse.h1Map_injective orient, hse.range_h1Map_eq_ker orient, ?_,
    surjective_connectingToMechanism F orient⟩
  apply Submodule.ext
  intro z
  rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
  change z ∈ LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient) ↔
    ((forceMomentAnchoredShortExact F orient).connectingHom orient) z = 0
  rw [← LinearMap.mem_ker, ← hse.range_h1Map_pi_eq_ker_connectingHom orient]

/-- Orthogonal direct-sum decomposition `H ≃ₗ[ℝ] W × Wᗮ` of a finite-dimensional real inner
product space along a subspace `W`. -/
noncomputable def submoduleOrthogonalSplitting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (W : Submodule ℝ H) :
    H ≃ₗ[ℝ] W × Wᗮ where
  toFun z := ⟨W.orthogonalProjectionOnto z, Wᗮ.orthogonalProjectionOnto z⟩
  invFun p := p.1.1 + p.2.1
  left_inv z := by
    simp only [Submodule.orthogonalProjectionOnto_orthogonal, Submodule.starProjection_apply,
      Submodule.coe_mk, add_sub_cancel]
  right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
    apply Prod.ext <;> apply Subtype.ext
    · change (W.orthogonalProjectionOnto (x + y) : H) = x
      rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hy,
        Submodule.coe_add, Submodule.coe_zero, add_zero]
    · change (Wᗮ.orthogonalProjectionOnto (x + y) : H) = y
      rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hx,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩,
        Submodule.coe_add, Submodule.coe_zero, zero_add]
  map_add' z₁ z₂ := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [map_add]
  map_smul' r z := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [map_smul]

/-- Orthogonal splitting `H_1(N) ≃ₗ[ℝ] im(π_*) × (im(π_*))⊥` (Section 5, bullet 2) transferred
along any linear isomorphism `e : H_1(N) ≃ₗ[ℝ] H` into a finite-dimensional real inner product
space `H`. -/
noncomputable def anchoredH1OrthogonalSplitting (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (e : (anchoredCosheaf F).H1 orient ≃ₗ[ℝ] H) :
    (anchoredCosheaf F).H1 orient ≃ₗ[ℝ]
      (LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient)).map e.toLinearMap ×
        ((LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient)).map e.toLinearMap)ᗮ :=
  e.trans (submoduleOrthogonalSplitting _)

/-- **Section 5, bullet 2**: under any inner product structures `e₁ : H_1(N) ≃ₗ[ℝ] H₁` and
`e₂ : M(F) ≃ₗ[ℝ] H₂`, the orthogonal complement `(im π_*)⊥` in `H_1(N)` equals `im(ϑᵀ)` where
`ϑᵀ` is the adjoint of the transferred connecting homomorphism `ϑ : H_1(N) → M(F)`. -/
theorem orthogonal_range_h1Map_eq_range_adjoint (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation)
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (e₁ : (anchoredCosheaf F).H1 orient ≃ₗ[ℝ] H₁)
    (e₂ : mechanismLoadSubmodule F orient ≃ₗ[ℝ] H₂) :
    ((LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient)).map e₁.toLinearMap)ᗮ =
      LinearMap.range (LinearMap.adjoint
        (e₂.toLinearMap.comp ((connectingToMechanism F orient).comp e₁.symm.toLinearMap))) := by
  let θ : H₁ →ₗ[ℝ] H₂ :=
    e₂.toLinearMap.comp ((connectingToMechanism F orient).comp e₁.symm.toLinearMap)
  have hker : LinearMap.ker θ =
      (LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient)).map e₁.toLinearMap := by
    ext y
    simp only [θ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_map,
      LinearEquiv.coe_coe, e₂.map_eq_zero_iff]
    constructor
    · intro hy
      refine ⟨e₁.symm y, ?_, e₁.apply_symm_apply y⟩
      rw [(mechanisms_from_anchored_frame F orient).2.2.1, LinearMap.mem_ker]
      exact hy
    · rintro ⟨z, hz, rfl⟩
      rw [e₁.symm_apply_apply]
      rw [(mechanisms_from_anchored_frame F orient).2.2.1, LinearMap.mem_ker] at hz
      exact hz
  rw [← hker]
  exact θ.orthogonal_ker

/-- **Section 5, bullet 2**: explicit orthogonal direct-sum decomposition
`H_1(N) ≃ₗ[ℝ] im(π_*) × im(ϑᵀ)` identifying `(im π_*)⊥` with the range of `ϑᵀ`. -/
noncomputable def anchoredH1OrthogonalSplittingAdjoint (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation)
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (e₁ : (anchoredCosheaf F).H1 orient ≃ₗ[ℝ] H₁)
    (e₂ : mechanismLoadSubmodule F orient ≃ₗ[ℝ] H₂) :
    (anchoredCosheaf F).H1 orient ≃ₗ[ℝ]
      (LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient)).map e₁.toLinearMap ×
        LinearMap.range (LinearMap.adjoint (e₂.toLinearMap.comp
          ((connectingToMechanism F orient).comp e₁.symm.toLinearMap))) :=
  (anchoredH1OrthogonalSplitting F orient e₁).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _)
      (LinearEquiv.ofEq _ _ (orthogonal_range_h1Map_eq_range_adjoint F orient e₁ e₂)))

/-- Concrete inner-product witness for `H_1(N) ≃ₗ[ℝ] im(π_*) × im(ϑᵀ)` over any finite
framework. -/
theorem exists_anchoredH1OrthogonalSplittingAdjoint [Finite V]
    (F : BarJointFramework V G n) (orient : G.EdgeOrientation) :
    ∃ (d₁ d₂ : ℕ)
      (e₁ : (anchoredCosheaf F).H1 orient ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d₁))
      (e₂ : mechanismLoadSubmodule F orient ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d₂)),
      ((LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient)).map e₁.toLinearMap)ᗮ =
        LinearMap.range (LinearMap.adjoint
          (e₂.toLinearMap.comp ((connectingToMechanism F orient).comp e₁.symm.toLinearMap))) ∧
      Nonempty ((anchoredCosheaf F).H1 orient ≃ₗ[ℝ]
        (LinearMap.range ((momentToAnchoredCosheafMap F).h1Map orient)).map e₁.toLinearMap ×
          LinearMap.range (LinearMap.adjoint (e₂.toLinearMap.comp
            ((connectingToMechanism F orient).comp e₁.symm.toLinearMap)))) := by
  let b₁ := Module.finBasis ℝ ((anchoredCosheaf F).H1 orient)
  let b₂ := Module.finBasis ℝ (mechanismLoadSubmodule F orient)
  let e₁ : (anchoredCosheaf F).H1 orient ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ ((anchoredCosheaf F).H1 orient))) :=
    b₁.equivFun.trans (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv
  let e₂ : mechanismLoadSubmodule F orient ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (mechanismLoadSubmodule F orient))) :=
    b₂.equivFun.trans (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv
  exact ⟨_, _, e₁, e₂, orthogonal_range_h1Map_eq_range_adjoint F orient e₁ e₂,
    ⟨anchoredH1OrthogonalSplittingAdjoint F orient e₁ e₂⟩⟩

end ReducedExactSequence

/-! ### Theorem 11: Anchored-Frame Self-Stress Counting Rule -/

section AnchoredStressCount

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

private lemma finrank_anchoredEdgeStalk (F : BarJointFramework V G n) (e : G.edgeSet) :
    Module.finrank ℝ ((anchoredCosheaf F).edgeStalk e) = (n + 1).choose 2 - 1 := by
  rw [Module.finrank_prod, finrank_bivector]
  have hq := Submodule.finrank_quotient_add_finrank (edgeLineSubmodule F e)
  rw [finrank_euclideanSpace, Fintype.card_fin, finrank_edgeLineSubmodule] at hq
  have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

/-- **Equation (13) (`eq:euler_moment_les`)**: alternating sum of homology dimensions along the
reduced exact sequence `0 → H_1(F) → H_1(M) → H_1(N) → M(F) → 0`:
`(|H_1(F)| - |M(F)|) + |H_1(N)| - |H_1(M)| = 0`. -/
theorem alternating_finrank_reduced_exact_sequence [Fintype G.edgeSet]
    (F : BarJointFramework V G n) (orient : G.EdgeOrientation) :
    ((Module.finrank ℝ ((forceCosheaf F orient).H1 orient) : ℤ) -
        (Module.finrank ℝ (mechanismLoadSubmodule F orient) : ℤ)) +
      (Module.finrank ℝ ((anchoredCosheaf F).H1 orient) : ℤ) -
      (Module.finrank ℝ ((momentCosheaf F).H1 orient) : ℤ) = 0 := by
  have hex := mechanisms_from_anchored_frame F orient
  have hφ_inj : LinearMap.ker ((forceToMomentCosheafMap F orient).h1Map orient) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hex.1
  have hφ := LinearMap.finrank_range_add_finrank_ker
    ((forceToMomentCosheafMap F orient).h1Map orient)
  rw [hφ_inj, finrank_bot, add_zero, hex.2.1] at hφ
  have hπ := LinearMap.finrank_range_add_finrank_ker
    ((momentToAnchoredCosheafMap F).h1Map orient)
  rw [hex.2.2.1] at hπ
  have hϑ := LinearMap.finrank_range_add_finrank_ker (connectingToMechanism F orient)
  have hϑ_top : LinearMap.range (connectingToMechanism F orient) = ⊤ :=
    LinearMap.range_eq_top.mpr hex.2.2.2
  rw [hϑ_top, finrank_top] at hϑ
  omega

variable [Fintype V] [Fintype G.edgeSet]

/-- **Reduced Maxwell--Calladine count (`main2.tex:363`)**: over a connected finite framework
`(G, p)` in `ℝ^n` with `H_0(N) = 0`,
`|H_1(F)| - |M(F)| = |E| - n|V| + binom(n + 1, 2)`. -/
theorem finrank_forceH1_sub_finrank_mechanismLoad (F : BarJointFramework V G n)
    (hconn : G.Connected) (orient : G.EdgeOrientation)
    (hsub : Subsingleton ((anchoredCosheaf F).H0 orient)) :
    (Module.finrank ℝ ((forceCosheaf F orient).H1 orient) : ℤ) -
        (Module.finrank ℝ (mechanismLoadSubmodule F orient) : ℤ) =
      (Fintype.card G.edgeSet : ℤ) - (n : ℤ) * (Fintype.card V : ℤ) +
        ((n + 1).choose 2 : ℤ) := by
  have hmax := maxwell_calladine_count F orient
  have hquot := (forceH0QuotMechanismEquivMomentH0 F orient hsub).finrank_eq
  have hadd := Submodule.finrank_quotient_add_finrank (mechanismLoadSubmodule F orient)
  have hm0 := finrank_momentH0_eq F hconn orient
  omega

/-- **Theorem 11 (`Anchor-frame stress count`, general dimension `n`)**: when `(G, p)` is
moment-spanning at every vertex (`H_0(N) = 0`),
`dim H_1(N) + binom(n, 2) * |V| = (binom(n + 1, 2) - 1) * |E|`. -/
theorem anchor_frame_stress_count (F : BarJointFramework V G n) (orient : G.EdgeOrientation)
    (hspan : ∀ v : V, IsMomentSpanningAt F v) :
    Module.finrank ℝ ((anchoredCosheaf F).H1 orient) + n.choose 2 * Fintype.card V =
      ((n + 1).choose 2 - 1) * Fintype.card G.edgeSet := by
  have heuler := (anchoredCosheaf F).finrank_chain0_add_finrank_h1 orient
  rw [CellularCosheaf.finrank_chain0, CellularCosheaf.finrank_chain1,
    finrank_anchoredH0_eq_zero_of_forall_isMomentSpanningAt F orient hspan, add_zero] at heuler
  have h1 : ∀ e : G.edgeSet,
      Module.finrank ℝ ((anchoredCosheaf F).edgeStalk e) = (n + 1).choose 2 - 1 :=
    finrank_anchoredEdgeStalk F
  simp only [finrank_bivector, h1, Finset.sum_const, Finset.card_univ, smul_eq_mul] at heuler
  rw [mul_comm (Fintype.card V), mul_comm (Fintype.card G.edgeSet)] at heuler
  omega

/-- **Theorem 11 (difference of circuit-rank count and reduced Maxwell count in dimension `n`)**:
for a moment-spanning framework `(G, p)` in `ℝ^n`,
`dim H_1(N) = binom(n + 1, 2) * (|E| - |V| + 1) - (|E| - n * |V| + binom(n + 1, 2))`. -/
theorem anchor_frame_stress_count_connected (F : BarJointFramework V G n)
    (orient : G.EdgeOrientation) (hspan : ∀ v : V, IsMomentSpanningAt F v) :
    (Module.finrank ℝ ((anchoredCosheaf F).H1 orient) : ℤ) =
      ((n + 1).choose 2 : ℤ) * ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ) + 1) -
        ((Fintype.card G.edgeSet : ℤ) - (n : ℤ) * (Fintype.card V : ℤ) +
          ((n + 1).choose 2 : ℤ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : IsEmpty G.edgeSet := by
      refine ⟨fun e ↦ ?_⟩
      exact F.nondegenerate (orient.adj_src_dst e) (Subsingleton.elim _ _)
    have hcard : Fintype.card G.edgeSet = 0 := Fintype.card_eq_zero
    have h0 : Module.finrank ℝ ((anchoredCosheaf F).H1 orient) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hcard, h0]
    norm_num
  · have h := anchor_frame_stress_count F orient hspan
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hpos : 1 ≤ (n + 1).choose 2 := Nat.choose_pos (by omega)
    zify [hpos] at h hchoose
    have hdim : (Module.finrank ℝ ((anchoredCosheaf F).H1 orient) : ℤ) =
        (((n + 1).choose 2 : ℤ) - 1) * (Fintype.card G.edgeSet : ℤ) -
          (n.choose 2 : ℤ) * (Fintype.card V : ℤ) := by
      linarith
    have hnc : (n.choose 2 : ℤ) = ((n + 1).choose 2 : ℤ) - (n : ℤ) := by
      linarith
    rw [hdim, hnc]
    ring

/-- **Theorem 11 in `ℝ^2` (`thm:anchor_euler`)**: for a connected finite framework `(G, p)` in
`ℝ^2` on `≥ 2` vertices, `dim H_1(N) = 3(|E| - |V| + 1) - (|E| - 2|V| + 3) = 2|E| - |V|`. -/
theorem anchor_frame_stress_count_two (F : BarJointFramework V G 2) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (orient : G.EdgeOrientation) :
    (Module.finrank ℝ ((anchoredCosheaf F).H1 orient) : ℤ) =
      3 * ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ) + 1) -
        ((Fintype.card G.edgeSet : ℤ) - 2 * (Fintype.card V : ℤ) + 3) ∧
      (Module.finrank ℝ ((anchoredCosheaf F).H1 orient) : ℤ) =
        2 * (Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ) := by
  have _ := subsingleton_anchoredH0_two_of_connected F hconn hcard orient
  have h0 : Module.finrank ℝ ((anchoredCosheaf F).H0 orient) = 0 :=
    Module.finrank_zero_of_subsingleton
  have heuler := (anchoredCosheaf F).finrank_chain0_add_finrank_h1 orient
  rw [CellularCosheaf.finrank_chain0, CellularCosheaf.finrank_chain1, h0, add_zero] at heuler
  have hc0 : ∑ v : V, Module.finrank ℝ ((anchoredCosheaf F).vertexStalk v) =
      Fintype.card V := by
    have hb2 : Module.finrank ℝ (Bivector 2) = 1 := by rw [finrank_bivector]; decide
    simp [hb2]
  have hc1 : ∑ e : G.edgeSet, Module.finrank ℝ ((anchoredCosheaf F).edgeStalk e) =
      2 * Fintype.card G.edgeSet := by
    have hs2 : ∀ e : G.edgeSet, Module.finrank ℝ ((anchoredCosheaf F).edgeStalk e) = 2 := by
      intro e
      rw [finrank_anchoredEdgeStalk]
      decide
    simp [hs2, mul_comm]
  rw [hc0, hc1] at heuler
  constructor <;> omega

/-- **Theorem 11 in `ℝ^3` (`thm:anchor_euler`)**: for a moment-spanning finite framework `(G, p)`
in `ℝ^3`, `dim H_1(N) = 6(|E| - |V| + 1) - (|E| - 3|V| + 6) = 5|E| - 3|V|`. -/
theorem anchor_frame_stress_count_three (F : BarJointFramework V G 3) (orient : G.EdgeOrientation)
    (hspan : ∀ v : V, IsMomentSpanningAt F v) :
    (Module.finrank ℝ ((anchoredCosheaf F).H1 orient) : ℤ) =
      6 * ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ) + 1) -
        ((Fintype.card G.edgeSet : ℤ) - 3 * (Fintype.card V : ℤ) + 6) ∧
      (Module.finrank ℝ ((anchoredCosheaf F).H1 orient) : ℤ) =
        5 * (Fintype.card G.edgeSet : ℤ) - 3 * (Fintype.card V : ℤ) := by
  have h := anchor_frame_stress_count F orient hspan
  have h3 : (3 : ℕ).choose 2 = 3 := by decide
  have h4 : (3 + 1 : ℕ).choose 2 - 1 = 5 := by decide
  rw [h3, h4] at h
  constructor <;> omega

end AnchoredStressCount

end Papers.arxiv_2404_07184
