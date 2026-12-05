module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn, "Projections in an order
   unit space and orthogonality", arXiv:2410.07623, https://arxiv.org/abs/2410.07623. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2410_07623.NormedOrthogonality

import Mathlib.Tactic.TFAE

/-!
# Projections in an Order Unit Space and Orthogonality

Formalization of Sections 1 and 4 of Anil Kumar Karn, *"Projections in an order unit space and
orthogonality"* (`arXiv:2410.07623`).

Given an order unit space $(V, e)$, a nonnegative element $u \in V^+$ has the *order unit
property* (OUP) if whenever $-(r u) \le v \le r u$ for some $r \in \mathbb{R}$, we have
$-(\|v\| u) \le v \le \|v\| u$. An *order projection* (`IsOrderProjection V e u`) is an element
$u \in V^+$ such that both $u$ and $e - u$ have the OUP.

## Main declarations

- `Papers.arxiv_2410_07623.IsOrderProjection`,
  `Papers.arxiv_2410_07623.isOrderProjection_def`,
  `Papers.arxiv_2410_07623.IsOrderProjection.hasOrderUnitProperty`,
  `Papers.arxiv_2410_07623.IsOrderProjection.hasOrderUnitProperty_sub`,
  `Papers.arxiv_2410_07623.IsOrderProjection.nonneg`,
  `Papers.arxiv_2410_07623.IsOrderProjection.le_unit`,
  `Papers.arxiv_2410_07623.IsOrderProjection.symm`,
  `Papers.arxiv_2410_07623.isOrderProjection_symm_iff`: order projections $u$ (where both $u$ and
  $e - u$ satisfy the OUP) and their basic order and symmetry API.
- `Papers.arxiv_2410_07623.lemma_oupl`: characterization of the OUP on $[0, e]$ via
  $\|\|v\|(e - u) \pm v\| = \|v\|$ for all $v \in [-u, u]$.
- `Papers.arxiv_2410_07623.thm_oup`: characterization of the OUP on $[0, e] \setminus \{0, e\}$
  via $u \in S_V$ and $(e - u) \perp_\infty v$ for all $v \in [-u, u]$.
- `Papers.arxiv_2410_07623.mem_unitOrderSphere_of_hasOUP` and
  `Papers.arxiv_2410_07623.mem_extremePoints_unitPos_of_hasOUP`: elements of $V_1^+$ with the OUP
  lie in $S_V$ (outside $\{0, e\}$) and are extreme points of $V_1^+$.
- `Papers.arxiv_2410_07623.cor_poud`: three-way equivalence on $S_V$ between being an order
  projection, extensive $\infty$-orthogonality $u \perp_\infty^e (e - u)$, and intervalwise
  $\infty$-orthogonality.
- `Papers.arxiv_2410_07623.orderIdealSum`,
  `Papers.arxiv_2410_07623.mem_orderIdealSum_iff`,
  `Papers.arxiv_2410_07623.unit_mem_orderIdealSum`,
  `Papers.arxiv_2410_07623.IsOrderProjection.isInftyOrthogonal_of_mem_orderIdeal`,
  `Papers.arxiv_2410_07623.IsOrderProjection.norm_add_eq_max`,
  `Papers.arxiv_2410_07623.IsOrderProjection.disjoint_orderIdeal`,
  `Papers.arxiv_2410_07623.IsOrderProjection.orderIdealSumEquiv`,
  `Papers.arxiv_2410_07623.IsOrderProjection.isClosed_orderIdealSum`,
  `Papers.arxiv_2410_07623.remark_orderIdeal_isOrderUnitSpace`,
  `Papers.arxiv_2410_07623.remark_orderIdeal_isClosed`,
  `Papers.arxiv_2410_07623.remark_orderIdeal_orderConvex`,
  `Papers.arxiv_2410_07623.remark_orderIdealSum_isOrderUnitSpace`,
  `Papers.arxiv_2410_07623.remark_orderIdealSum_orth`,
  `Papers.arxiv_2410_07623.remark_orderIdealSum_equiv`, and
  `Papers.arxiv_2410_07623.remark_orderIdealSum_isClosed`: order-unit structures, norm-closedness,
  and $\ell^\infty$-sum isometric decomposition $[u] \cong V_u \oplus_\infty V_{e - u}$ for an
  order projection $u$.
- `Papers.arxiv_2410_07623.prop_sum` and `Papers.arxiv_2410_07623.remark_sum_projections_mp`:
  additivity of the OUP on $S_V$ under $u = v + w$ via $v \perp_\infty^e w$.

## Source correspondence

- `OUP-ortho.tex`:
  - Section 1 (*Introduction*):
    - Theorem `\ref{oup}`: `thm_oup`
    - Remark 1 (lines 99–100): `mem_unitOrderSphere_of_hasOUP`
    - Remark 2 (lines 101–102): `mem_extremePoints_unitPos_of_hasOUP`
    - Definition of order projection (line 103): `IsOrderProjection`
    - Corollary `\ref{poud}`: `cor_poud`
  - Section 4 (*Order unit property*):
    - Lemma `\ref{oupl}`: `lemma_oupl`
    - Theorem `\ref{oup}` (proof): `thm_oup`
    - Corollary `\ref{poud}` (proof): `cor_poud`
    - Remark 1 (lines 258–266): `orderIdealSum`, `remark_orderIdeal_isOrderUnitSpace`,
      `remark_orderIdeal_isClosed`, `remark_orderIdeal_orderConvex`,
      `remark_orderIdealSum_isOrderUnitSpace`, `remark_orderIdealSum_orth`,
      `remark_orderIdealSum_equiv`, `remark_orderIdealSum_isClosed`
    - Proposition `\ref{sum}`: `prop_sum`
    - Remark 2 (lines 294–296, forward implication): `remark_sum_projections_mp`

## Formalization Notes

1. **Section 1, Theorem `\ref{oup}` & Section 4, Lemma `\ref{oupl}`**: The source assumes only
   $u \in V^+$ ($0 \le u$) rather than $u \in V_1^+$ ($0 \le u \le e$). In
   $(V, e) = (\mathbb{R}, 1)$, $u = 2$ has the OUP in $\mathbb{R}$, yet $\|u\| = 2 \ne 1$ and for
   $v = 1 \in [-2, 2]$ we have $\|\|v\|(e - u) + v\| = \|-1 + 1\| = 0 \ne 1 = \|v\|$. Adding
   $u \le e$ repairs both statements.
2. **Section 1, Remark 2**: The source asserts that elements having the OUP in $V$ are extreme
   points of $V_1^+ := \{u \in V^+ : \|u\| \le 1\}$, omitting the hypothesis $u \in V_1^+$
   ($u \le e$). Adding $u \in V_1^+$ (`u ∈ unitPos V`) repairs the statement.
3. **Section 4, Remark 1**: The source states that $[u] := V_u + V_{e - u}$ is norm-closed in $V$
   without assuming completeness of $V$. When $V$ is incomplete, $V_u + V_{e - u}$ need not be
   closed; adding `[CompleteSpace V]` yields norm-closedness of $[u]$.
4. **Section 4, Remark 2**: The source states that for $u, v, w \in S_V$ with $u = v + w$ and $u$
   an order projection, $v$ and $w$ are order projections if and only if $v \perp_\infty^e w$. The
   forward implication holds (`remark_sum_projections_mp`), but the converse fails in general
   order unit spaces: while $v$ and $w$ have the OUP by Proposition `\ref{sum}`,
   $e - v = (e - u) + w$ need not have the OUP. In `Papers.arxiv_2410_07623.Counterexamples`, a
   $4$-dimensional order-unit subspace `erratum3Subspace ⊆ WithLp ∞ (Fin 6 → ℝ)` with unit
   $e = (1, 1, 1, 1, 1, 1)$ exhibits $u = v + w \in S_V$ an order projection with
   $v, w \in S_V$ and $v \perp_\infty^e w$ where both $e - v$ and $e - w$ fail the OUP.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open PaperLib.OrderUnitSpace
open scoped ENNReal PaperLib.OrderUnitSpace

namespace Papers.arxiv_2410_07623

private lemma inv_smul_mem_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [PosSMulMono ℝ V] {r : ℝ} (hr : 0 < r) {u v : V}
    (hlo : -(r • u) ≤ v) (hhi : v ≤ r • u) : r⁻¹ • v ∈ Set.Icc (-u) u :=
  ⟨(by rw [smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] :
        -u = r⁻¹ • (-(r • u))).trans_le (smul_le_smul_of_nonneg_left hlo (inv_pos.mpr hr).le),
    (smul_le_smul_of_nonneg_left hhi (inv_pos.mpr hr).le).trans_eq
      (by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul])⟩

private lemma norm_smul_add_sub_eq_of_isInftyOrthogonal {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x y : X} (hx : ‖x‖ = 1) (hy : y ≠ 0) (horth : x ⊥∞ y) :
    ‖‖y‖ • x + y‖ = ‖y‖ ∧ ‖‖y‖ • x - y‖ = ‖y‖ := by
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  obtain ⟨hadd, hsub⟩ := (prop_oinfty hx0 hy).mp horth
  rw [hx, inv_one, one_smul] at hadd hsub
  have h1 : ‖‖y‖ • x + y‖ = ‖y‖ := by
    calc ‖‖y‖ • x + y‖ = ‖‖y‖ • (x + ‖y‖⁻¹ • y)‖ := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
      _ = ‖y‖ * ‖x + ‖y‖⁻¹ • y‖ := by rw [norm_smul, Real.norm_of_nonneg hny.le]
      _ = ‖y‖ := by rw [hadd, mul_one]
  have h2 : ‖‖y‖ • x - y‖ = ‖y‖ := by
    calc ‖‖y‖ • x - y‖ = ‖‖y‖ • (x - ‖y‖⁻¹ • y)‖ := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
      _ = ‖y‖ * ‖x - ‖y‖⁻¹ • y‖ := by rw [norm_smul, Real.norm_of_nonneg hny.le]
      _ = ‖y‖ := by rw [hsub, mul_one]
  exact ⟨h1, h2⟩

/-! ### Section 1 & Section 4: Order Unit Property, Extreme Points, and Order Projections -/

/-- Characterization of the order unit property on `[0, e]` via norm equalities
`‖‖v‖ • (e - u) ± v‖ = ‖v‖` for all `v ∈ [-u, u]`. -/
theorem lemma_oupl {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V} [IsOrderUnitSpace V e]
    (hu0 : 0 ≤ u) (hue : u ≤ e) :
    HasOrderUnitProperty V u ↔
      ∀ v ∈ Set.Icc (-u) u, ‖‖v‖ • (e - u) + v‖ = ‖v‖ ∧ ‖‖v‖ • (e - u) - v‖ = ‖v‖ := by
  refine ⟨fun hu v hv ↦ ?_, fun h ↦ (hasOrderUnitProperty_iff_mem_Icc V u).mpr ⟨hu0, fun v hv ↦ ?_⟩⟩
  · obtain ⟨hlo, hhi⟩ := ((hasOrderUnitProperty_iff_mem_Icc V u).mp hu).2 v hv
    have heu_nonneg : 0 ≤ ‖v‖ • (e - u) := smul_nonneg (norm_nonneg v) (sub_nonneg.mpr hue)
    have hadd_le : ‖‖v‖ • (e - u) + v‖ ≤ ‖v‖ := by
      refine (IsOrderUnitSpace.norm_le_iff (e := e) _ (norm_nonneg v)).mpr ⟨?_, ?_⟩
      · exact (zero_add (-(‖v‖ • e))).symm.trans_le
          (add_le_add heu_nonneg (neg_norm_smul_unit_le (e := e) v))
      · exact (add_le_add_right hhi (‖v‖ • (e - u))).trans_eq
          (by rw [← smul_add, sub_add_cancel])
    have hsub_le : ‖‖v‖ • (e - u) - v‖ ≤ ‖v‖ := by
      refine (IsOrderUnitSpace.norm_le_iff (e := e) _ (norm_nonneg v)).mpr ⟨?_, ?_⟩
      · rw [sub_eq_add_neg]
        exact (zero_add (-(‖v‖ • e))).symm.trans_le
          (add_le_add heu_nonneg (neg_le_neg (le_norm_smul_unit (e := e) v)))
      · rw [sub_eq_add_neg]
        exact (add_le_add_right (neg_le.mp hlo) (‖v‖ • (e - u))).trans_eq
          (by rw [← smul_add, sub_add_cancel])
    have h2 : 2 * ‖v‖ ≤ ‖‖v‖ • (e - u) + v‖ + ‖‖v‖ • (e - u) - v‖ := by
      calc 2 * ‖v‖ = ‖(2 : ℝ) • v‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        _ = ‖(‖v‖ • (e - u) + v) - (‖v‖ • (e - u) - v)‖ := by congr 1; module
        _ ≤ ‖‖v‖ • (e - u) + v‖ + ‖‖v‖ • (e - u) - v‖ := norm_sub_le _ _
    exact ⟨le_antisymm hadd_le (by linarith), le_antisymm hsub_le (by linarith)⟩
  · obtain ⟨hadd, hsub⟩ := h v hv
    have hadd_le : ‖v‖ • (e - u) + v ≤ ‖v‖ • e := by
      simpa only [hadd] using le_norm_smul_unit (e := e) (‖v‖ • (e - u) + v)
    have hsub_le : ‖v‖ • (e - u) - v ≤ ‖v‖ • e := by
      simpa only [hsub] using le_norm_smul_unit (e := e) (‖v‖ • (e - u) - v)
    have hv_hi : v ≤ ‖v‖ • u := by
      calc v = (‖v‖ • (e - u) + v) + (‖v‖ • u - ‖v‖ • e) := by rw [smul_sub]; abel
        _ ≤ ‖v‖ • e + (‖v‖ • u - ‖v‖ • e) := add_le_add_left hadd_le _
        _ = ‖v‖ • u := by abel
    have hv_lo : -(‖v‖ • u) ≤ v := by
      calc -(‖v‖ • u) = (‖v‖ • (e - u) - v) + (v - ‖v‖ • e) := by rw [smul_sub]; abel
        _ ≤ ‖v‖ • e + (v - ‖v‖ • e) := add_le_add_left hsub_le _
        _ = v := by abel
    exact ⟨hv_lo, hv_hi⟩

/-- Every element of `unitPos V \ {0, e}` with the order unit property lies in
`unitOrderSphere V e`. -/
theorem mem_unitOrderSphere_of_hasOUP {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (hu_pos : u ∈ unitPos V) (hu0 : u ≠ 0) (hue : u ≠ e)
    (hu : HasOrderUnitProperty V u) : u ∈ unitOrderSphere V e := by
  obtain ⟨h0u, hue_le⟩ := (mem_unitPos_iff_le (e := e)).mp hu_pos
  have hu_norm : ‖u‖ = 1 := le_antisymm ((mem_unitPos_iff).mp hu_pos).2 (hu.one_le_norm hu0)
  have heu_le1 : ‖e - u‖ ≤ 1 := by
    refine (IsOrderUnitSpace.norm_le_iff (e := e) (e - u) zero_le_one).mpr ⟨?_, ?_⟩
    · rw [one_smul]
      exact (neg_nonpos.mpr (IsOrderUnitSpace.unit_nonneg (e := e))).trans (sub_nonneg.mpr hue_le)
    · rw [one_smul, sub_le_self_iff]
      exact h0u
  have heu_ge1 : 1 ≤ ‖e - u‖ := by
    by_contra! hlt
    set δ : ℝ := 1 - ‖e - u‖
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hδe_le_u : δ • e ≤ u := (by dsimp only [δ]; rw [sub_smul, one_smul] :
        δ • e = e - ‖e - u‖ • e).trans_le
      ((sub_le_sub_left (le_norm_smul_unit (e := e) (e - u)) e).trans_eq (sub_sub_cancel e u))
    have houp := ((hasOrderUnitProperty_iff_mem_Icc V u).mp hu).2 (δ • e)
      ⟨(neg_nonpos.mpr h0u).trans (smul_nonneg hδ.le (IsOrderUnitSpace.unit_nonneg (e := e))),
        hδe_le_u⟩
    have hnt : Nontrivial V := ⟨⟨u, 0, hu0⟩⟩
    rw [show ‖δ • e‖ = δ from by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, norm_unit (e := e), mul_one]] at houp
    exact hue (le_antisymm hue_le (by
      calc e = δ⁻¹ • (δ • e) := by rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
        _ ≤ δ⁻¹ • (δ • u) := smul_le_smul_of_nonneg_left houp.2 (inv_nonneg.mpr hδ.le)
        _ = u := by rw [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]))
  exact ⟨h0u, hu_norm, le_antisymm heu_le1 heu_ge1⟩

/-- Characterization of the order unit property on `[0, e] \ {0, e}` via membership in the order
unit sphere `unitOrderSphere V e` and `(e - u) ⊥∞ v` for all `v ∈ [-u, u]`. -/
theorem thm_oup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V} [IsOrderUnitSpace V e]
    (hu0_le : 0 ≤ u) (hue_le : u ≤ e) (hu0 : u ≠ 0) (hue : u ≠ e) :
    HasOrderUnitProperty V u ↔
      u ∈ unitOrderSphere V e ∧ ∀ v ∈ Set.Icc (-u) u, (e - u) ⊥∞ v := by
  have hu_pos : u ∈ unitPos V := (mem_unitPos_iff_le (e := e)).mpr ⟨hu0_le, hue_le⟩
  refine ⟨fun hu ↦ ?_, fun ⟨hu_sphere, horth⟩ ↦ ?_⟩
  · have hu_sphere := mem_unitOrderSphere_of_hasOUP hu_pos hu0 hue hu
    have heu_norm : ‖e - u‖ = 1 := ((mem_unitOrderSphere_iff).mp hu_sphere).2.2
    refine ⟨hu_sphere, fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · rw [hv0]; exact isInftyOrthogonal_zero_right (e - u)
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      obtain ⟨hadd, hsub⟩ := (lemma_oupl hu0_le hue_le).mp hu v hv
      have hadd1 : ‖(e - u) + ‖v‖⁻¹ • v‖ = 1 := by
        calc ‖(e - u) + ‖v‖⁻¹ • v‖
            = ‖‖v‖⁻¹ • (‖v‖ • (e - u) + v)‖ := by
                rw [smul_add, smul_smul, inv_mul_cancel₀ hnv.ne', one_smul]
          _ = ‖v‖⁻¹ * ‖‖v‖ • (e - u) + v‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le)]
          _ = 1 := by rw [hadd, inv_mul_cancel₀ hnv.ne']
      have hsub1 : ‖(e - u) - ‖v‖⁻¹ • v‖ = 1 := by
        calc ‖(e - u) - ‖v‖⁻¹ • v‖
            = ‖‖v‖⁻¹ • (‖v‖ • (e - u) - v)‖ := by
                rw [smul_sub, smul_smul, inv_mul_cancel₀ hnv.ne', one_smul]
          _ = ‖v‖⁻¹ * ‖‖v‖ • (e - u) - v‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le)]
          _ = 1 := by rw [hsub, inv_mul_cancel₀ hnv.ne']
      exact (isInftyOrthogonal_smul_right_iff (inv_ne_zero hnv.ne') (e - u) v).mp
        (isInftyOrthogonal_of_unit_ball_bounds heu_norm (norm_smul_inv_norm hv0)
          hadd1.le hsub1.le)
  · have heu_norm : ‖e - u‖ = 1 := ((mem_unitOrderSphere_iff).mp hu_sphere).2.2
    refine (lemma_oupl hu0_le hue_le).mpr fun v hv ↦ ?_
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero, zero_smul, add_zero, sub_zero, norm_zero, and_self]
    · exact norm_smul_add_sub_eq_of_isInftyOrthogonal heu_norm hv0 (horth v hv)

/-- Every element of `unitPos V` with the order unit property is an extreme point of `unitPos V`.
-/
theorem mem_extremePoints_unitPos_of_hasOUP {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {u : V}
    (hu_pos : u ∈ unitPos V) (hu : HasOrderUnitProperty V u) :
    u ∈ (unitPos V).extremePoints ℝ := by
  refine ⟨hu_pos, fun y hy z hz huv ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, heq⟩ := huv
  obtain ⟨hy0, hy1⟩ := (mem_unitPos_iff).mp hy
  obtain ⟨hz0, hz1⟩ := (mem_unitPos_iff).mp hz
  have hay_le : a • y ≤ u := (le_add_of_nonneg_right (smul_nonneg hb.le hz0)).trans_eq heq
  have hbz_le : b • z ≤ u := (le_add_of_nonneg_left (smul_nonneg ha.le hy0)).trans_eq heq
  have hy_le_u : y ≤ u := by
    have hlo : -(a⁻¹ • u) ≤ y := (neg_nonpos.mpr (smul_nonneg (inv_pos.mpr ha).le hu.1)).trans hy0
    have hhi : y ≤ a⁻¹ • u := (by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] :
      y = a⁻¹ • (a • y)).trans_le (smul_le_smul_of_nonneg_left hay_le (inv_pos.mpr ha).le)
    exact (hu.2 y a⁻¹ hlo hhi).2.trans
      ((smul_le_smul_of_nonneg_right hy1 hu.1).trans_eq (one_smul ℝ u))
  have hz_le_u : z ≤ u := by
    have hlo : -(b⁻¹ • u) ≤ z := (neg_nonpos.mpr (smul_nonneg (inv_pos.mpr hb).le hu.1)).trans hz0
    have hhi : z ≤ b⁻¹ • u := (by rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] :
      z = b⁻¹ • (b • z)).trans_le (smul_le_smul_of_nonneg_left hbz_le (inv_pos.mpr hb).le)
    exact (hu.2 z b⁻¹ hlo hhi).2.trans
      ((smul_le_smul_of_nonneg_right hz1 hu.1).trans_eq (one_smul ℝ u))
  have hauy : 0 ≤ a • (u - y) := smul_nonneg ha.le (sub_nonneg.mpr hy_le_u)
  have hbuz : 0 ≤ b • (u - z) := smul_nonneg hb.le (sub_nonneg.mpr hz_le_u)
  have hsum0 : a • (u - y) + b • (u - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, heq, sub_self]
  have hauy0 : a • (u - y) = 0 :=
    le_antisymm ((le_add_of_nonneg_right hbuz).trans_eq hsum0) hauy
  exact (sub_eq_zero.mp (by
    have h := congrArg (fun v : V ↦ a⁻¹ • v) hauy0
    simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_zero] at h
    exact h)).symm

/-- An *order projection* relative to `e : V` has `HasOrderUnitProperty` for `u` and `e - u`. -/
def IsOrderProjection (V : Type*) [NormedAddCommGroup V] [SMul ℝ V] [LE V] (e u : V) : Prop :=
  HasOrderUnitProperty V u ∧ HasOrderUnitProperty V (e - u)

/-- Equational unfolding of `IsOrderProjection`. -/
@[simp, grind =]
theorem isOrderProjection_def (V : Type*) [NormedAddCommGroup V] [SMul ℝ V] [LE V] (e u : V) :
    IsOrderProjection V e u ↔ HasOrderUnitProperty V u ∧ HasOrderUnitProperty V (e - u) := Iff.rfl

/-- First projection of `IsOrderProjection`. -/
theorem IsOrderProjection.hasOrderUnitProperty {V : Type*} [NormedAddCommGroup V] [SMul ℝ V]
    [LE V] {e u : V} (h : IsOrderProjection V e u) : HasOrderUnitProperty V u := h.1

/-- Second projection of `IsOrderProjection`. -/
theorem IsOrderProjection.hasOrderUnitProperty_sub {V : Type*} [NormedAddCommGroup V] [SMul ℝ V]
    [LE V] {e u : V} (h : IsOrderProjection V e u) : HasOrderUnitProperty V (e - u) := h.2

/-- Nonnegativity `0 ≤ u` of an order projection. -/
theorem IsOrderProjection.nonneg {V : Type*} [NormedAddCommGroup V] [SMul ℝ V] [LE V] {e u : V}
    (h : IsOrderProjection V e u) : 0 ≤ u := h.1.1

/-- Unit upper bound `u ≤ e` of an order projection. -/
theorem IsOrderProjection.le_unit {V : Type*} [NormedAddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] [SMul ℝ V] {e u : V} (h : IsOrderProjection V e u) : u ≤ e :=
  sub_nonneg.mp h.2.1

/-- Complement symmetry `u ↦ e - u` of `IsOrderProjection`. -/
theorem IsOrderProjection.symm {V : Type*} [NormedAddCommGroup V] [SMul ℝ V] [LE V] {e u : V}
    (h : IsOrderProjection V e u) : IsOrderProjection V e (e - u) :=
  ⟨h.2, by simpa [sub_sub_cancel] using h.1⟩

/-- Equivalence form of complement symmetry for `IsOrderProjection`. -/
theorem isOrderProjection_symm_iff {V : Type*} [NormedAddCommGroup V] [SMul ℝ V] [LE V]
    (e u : V) : IsOrderProjection V e (e - u) ↔ IsOrderProjection V e u :=
  ⟨fun h ↦ by simpa [sub_sub_cancel] using h.symm, IsOrderProjection.symm⟩

private lemma isOrderProjection_iff_extInftyOrthogonal {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (hu : u ∈ unitOrderSphere V e) :
    IsOrderProjection V e u ↔ u ⊥∞ᵉ (e - u) := by
  have hu_pos : u ∈ unitPos V := unitOrderSphere_subset_unitPos hu
  have hu0_le : 0 ≤ u := hu_pos.1
  have hue_le : u ≤ e := ((mem_unitPos_iff_le (e := e)).mp hu_pos).2
  have heu_sphere : e - u ∈ unitOrderSphere V e := sub_mem_unitOrderSphere hu
  have hu0 : u ≠ 0 :=
    fun h0 ↦ zero_ne_one (α := ℝ) (by simpa [h0] using ((mem_unitOrderSphere_iff).mp hu).2.1)
  have hue : u ≠ e :=
    fun h0 ↦ zero_ne_one (α := ℝ) (by simpa [h0] using ((mem_unitOrderSphere_iff).mp hu).2.2)
  refine ⟨fun h x hx y hy ↦ ?_, fun horth ↦ ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0]; exact isInftyOrthogonal_zero_left y
    · by_cases hy0 : y = 0
      · rw [hy0]; exact isInftyOrthogonal_zero_right x
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        obtain ⟨hxlo, hxhi⟩ := ((hasOrderUnitProperty_iff_mem_Icc V u).mp h.1).2 x hx
        obtain ⟨hylo, hyhi⟩ := ((hasOrderUnitProperty_iff_mem_Icc V (e - u)).mp h.2).2 y hy
        have hx₀ := inv_smul_mem_Icc hnx hxlo hxhi
        have hy₀ := inv_smul_mem_Icc hny hylo hyhi
        have hadd_le : ‖‖x‖⁻¹ • x + ‖y‖⁻¹ • y‖ ≤ 1 :=
          (IsOrderUnitSpace.norm_le_iff (e := e) _ zero_le_one).mpr
            ⟨by rw [one_smul]
                exact (by abel : -e = -u + -(e - u)).trans_le (add_le_add hx₀.1 hy₀.1),
             by rw [one_smul]
                exact (add_le_add hx₀.2 hy₀.2).trans_eq (by abel)⟩
        have hsub_le : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 1 :=
          (IsOrderUnitSpace.norm_le_iff (e := e) _ zero_le_one).mpr
            ⟨by rw [one_smul, sub_eq_add_neg]
                exact (by abel : -e = -u + -(e - u)).trans_le
                  (add_le_add hx₀.1 (neg_le_neg hy₀.2)),
             by rw [one_smul, sub_eq_add_neg]
                exact (add_le_add hx₀.2 (neg_le.mp hy₀.1)).trans_eq (by abel)⟩
        exact (isInftyOrthogonal_inv_norm_smul_iff x y).mp
          (isInftyOrthogonal_of_unit_ball_bounds (norm_smul_inv_norm hx0)
            (norm_smul_inv_norm hy0) hadd_le hsub_le)
  · refine ⟨(thm_oup hu0_le hue_le hu0 hue).mpr ⟨hu, fun v hv ↦ horth.symm (e - u)
        ⟨(neg_nonpos.mpr (sub_nonneg.mpr hue_le)).trans (sub_nonneg.mpr hue_le), le_rfl⟩ v hv⟩,
      (thm_oup (sub_nonneg.mpr hue_le) (sub_le_self e hu0_le)
        (sub_ne_zero.mpr hue.symm) (by simpa [sub_eq_self] using hu0)).mpr
          ⟨heu_sphere, fun v hv ↦ by
            rw [sub_sub_cancel]
            exact horth u ⟨(neg_nonpos.mpr hu0_le).trans hu0_le, le_rfl⟩ v hv⟩⟩

/-- Three-way characterization of order projections on `unitOrderSphere V e` via extensive
$\infty$-orthogonality `u ⊥∞ᵉ (e - u)` and intervalwise $\infty$-orthogonality. -/
theorem cor_poud {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V} [IsOrderUnitSpace V e]
    (hu : u ∈ unitOrderSphere V e) :
    List.TFAE [IsOrderProjection V e u, u ⊥∞ᵉ (e - u),
      (∀ w ∈ Set.Icc (-(e - u)) (e - u), u ⊥∞ w) ∧
        (∀ v ∈ Set.Icc (-u) u, (e - u) ⊥∞ v)] := by
  have hu_pos : u ∈ unitPos V := unitOrderSphere_subset_unitPos hu
  have hu0_le : 0 ≤ u := hu_pos.1
  have hue_le : u ≤ e := ((mem_unitPos_iff_le (e := e)).mp hu_pos).2
  have heu_sphere : e - u ∈ unitOrderSphere V e := sub_mem_unitOrderSphere hu
  have heu_pos : e - u ∈ unitPos V := unitOrderSphere_subset_unitPos heu_sphere
  tfae_have 1 ↔ 2 := isOrderProjection_iff_extInftyOrthogonal hu
  tfae_have 2 → 3 := fun h ↦
    ⟨fun w hw ↦ h u ⟨(neg_nonpos.mpr hu_pos.1).trans hu_pos.1, le_rfl⟩ w hw,
     fun v hv ↦ (h v hv (e - u) ⟨(neg_nonpos.mpr heu_pos.1).trans heu_pos.1, le_rfl⟩).symm⟩
  tfae_have 3 → 1 := by
    rintro ⟨h1, h2⟩
    have hu0 : u ≠ 0 :=
      fun h0 ↦ zero_ne_one (α := ℝ) (by simpa [h0] using ((mem_unitOrderSphere_iff).mp hu).2.1)
    have hue : u ≠ e :=
      fun h0 ↦ zero_ne_one (α := ℝ) (by simpa [h0] using ((mem_unitOrderSphere_iff).mp hu).2.2)
    refine ⟨(thm_oup hu0_le hue_le hu0 hue).mpr ⟨hu, h2⟩,
      (thm_oup (sub_nonneg.mpr hue_le) (sub_le_self e hu0_le)
        (sub_ne_zero.mpr hue.symm) (by simpa [sub_eq_self] using hu0)).mpr ⟨heu_sphere, ?_⟩⟩
    simpa only [sub_sub_cancel] using h1
  tfae_finish

/-- The order-ideal sum `[u] = V_u + V_{e - u}` associated with `0 ≤ u ≤ e`. -/
def orderIdealSum (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) {u : V} (hu : 0 ≤ u) (hue : u ≤ e) :
    Submodule ℝ V := orderIdeal V hu ⊔ orderIdeal V (sub_nonneg.mpr hue)

/-- Membership characterization for `orderIdealSum`. -/
@[simp, grind =]
theorem mem_orderIdealSum_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V)
    {u : V} (hu : 0 ≤ u) (hue : u ≤ e) {x : V} : x ∈ orderIdealSum V e hu hue ↔
      ∃ y ∈ orderIdeal V hu, ∃ z ∈ orderIdeal V (sub_nonneg.mpr hue), y + z = x :=
  Submodule.mem_sup

/-- The order unit `e` belongs to `orderIdealSum V e hu hue`. -/
theorem unit_mem_orderIdealSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) {u : V}
    (hu : 0 ≤ u) (hue : u ≤ e) : e ∈ orderIdealSum V e hu hue :=
  Submodule.mem_sup.mpr
    ⟨u, self_mem_orderIdeal hu, e - u, self_mem_orderIdeal (sub_nonneg.mpr hue), by abel⟩

/-- Positive scalar monotonicity on `orderIdealSum V e hu hue`. -/
instance instPosSMulMonoOrderIdealSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) {u : V}
    (hu : 0 ≤ u) (hue : u ≤ e) : PosSMulMono ℝ (orderIdealSum V e hu hue) where
  smul_le_smul_of_nonneg_left _ hr x _ hxy := smul_le_smul_of_nonneg_left (b₁ := (x : V)) hxy hr

/-- Right scalar monotonicity on `orderIdealSum V e hu hue`. -/
instance instSMulPosMonoOrderIdealSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) {u : V}
    (hu : 0 ≤ u) (hue : u ≤ e) : SMulPosMono ℝ (orderIdealSum V e hu hue) where
  smul_le_smul_of_nonneg_right x hx _ _ hab :=
    smul_le_smul_of_nonneg_right hab (show (0 : V) ≤ x from hx)

/-- Ordered real module structure on `orderIdealSum V e hu hue`. -/
instance instIsOrderedModuleOrderIdealSum {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V)
    {u : V} (hu : 0 ≤ u) (hue : u ≤ e) : IsOrderedModule ℝ (orderIdealSum V e hu hue) where
  toPosSMulMono := instPosSMulMonoOrderIdealSum e hu hue
  toSMulPosMono := instSMulPosMonoOrderIdealSum e hu hue

/-- The order-ideal sum `(orderIdealSum V e hu hue, e)` is an order-unit subspace of `(V, e)`. -/
instance instIsOrderUnitSpaceOrderIdealSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (hu : 0 ≤ u) (hue : u ≤ e) :
    IsOrderUnitSpace (orderIdealSum V e hu hue) ⟨e, unit_mem_orderIdealSum e hu hue⟩ where
  unit_nonneg := IsOrderUnitSpace.unit_nonneg (e := e)
  norm_le_iff w {r} hr := IsOrderUnitSpace.norm_le_iff (e := e) (w : V) (r := r) hr

/-- For an order projection `u`, any `v ∈ V_u` and `w ∈ V_{e - u}` are $\infty$-orthogonal. -/
theorem IsOrderProjection.isInftyOrthogonal_of_mem_orderIdeal {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) {v w : V}
    (hv : v ∈ orderIdeal V h.nonneg) (hw : w ∈ orderIdeal V (sub_nonneg.mpr h.le_unit)) :
    v ⊥∞ w := by
  by_cases hu0 : u = 0
  · obtain ⟨r, _, hlo, hhi⟩ := (mem_orderIdeal_iff h.nonneg).mp hv
    rw [hu0, smul_zero, neg_zero] at hlo
    rw [hu0, smul_zero] at hhi
    rw [le_antisymm hhi hlo]
    exact isInftyOrthogonal_zero_left w
  · by_cases hue : u = e
    · obtain ⟨r, _, hlo, hhi⟩ := (mem_orderIdeal_iff (sub_nonneg.mpr h.le_unit)).mp hw
      rw [hue, sub_self, smul_zero, neg_zero] at hlo
      rw [hue, sub_self, smul_zero] at hhi
      rw [le_antisymm hhi hlo]
      exact isInftyOrthogonal_zero_right v
    · have hu_sphere : u ∈ unitOrderSphere V e :=
        mem_unitOrderSphere_of_hasOUP ((mem_unitPos_iff_le (e := e)).mpr
          ⟨h.nonneg, h.le_unit⟩) hu0 hue h.hasOrderUnitProperty
      obtain ⟨r₁, hr₁, hlo₁, hhi₁⟩ := (mem_orderIdeal_iff h.nonneg).mp hv
      obtain ⟨r₂, hr₂, hlo₂, hhi₂⟩ := (mem_orderIdeal_iff (sub_nonneg.mpr h.le_unit)).mp hw
      have horth : u ⊥∞ᵉ (e - u) := (isOrderProjection_iff_extInftyOrthogonal hu_sphere).mp h
      simpa only [smul_smul, mul_inv_cancel₀ hr₁.ne', mul_inv_cancel₀ hr₂.ne', one_smul] using
        ((horth _ (inv_smul_mem_Icc hr₁ hlo₁ hhi₁) _
          (inv_smul_mem_Icc hr₂ hlo₂ hhi₂)).smul_left r₁).smul_right r₂

/-- For an order projection `u`, `‖v + w‖ = max ‖v‖ ‖w‖` for all `v ∈ V_u, w ∈ V_{e - u}`. -/
theorem IsOrderProjection.norm_add_eq_max {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) {v w : V}
    (hv : v ∈ orderIdeal V h.nonneg) (hw : w ∈ orderIdeal V (sub_nonneg.mpr h.le_unit)) :
    ‖v + w‖ = max ‖v‖ ‖w‖ :=
  (h.isInftyOrthogonal_of_mem_orderIdeal hv hw).norm_add_eq_max

/-- Disjointness of `orderIdeal V h.nonneg` and `orderIdeal V (sub_nonneg.mpr h.le_unit)`. -/
theorem IsOrderProjection.disjoint_orderIdeal {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    Disjoint (orderIdeal V h.nonneg) (orderIdeal V (sub_nonneg.mpr h.le_unit)) :=
  Submodule.disjoint_def.mpr fun _ hx₁ hx₂ ↦
    isInftyOrthogonal_self_iff.mp (h.isInftyOrthogonal_of_mem_orderIdeal hx₁ hx₂)

/-- Linear isometric equivalence `V_u ⊕∞ V_{e - u} ≃ₗᵢ[ℝ] orderIdealSum V e hu hue`. -/
def IsOrderProjection.orderIdealSumEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    WithLp ∞ (orderIdeal V h.nonneg × orderIdeal V (sub_nonneg.mpr h.le_unit)) ≃ₗᵢ[ℝ]
      orderIdealSum V e h.nonneg h.le_unit := by
  let toLin : WithLp ∞ (orderIdeal V h.nonneg × orderIdeal V (sub_nonneg.mpr h.le_unit)) →ₗ[ℝ]
      orderIdealSum V e h.nonneg h.le_unit :=
    { toFun := fun p ↦ ⟨(p.fst : V) + (p.snd : V),
        (mem_orderIdealSum_iff e h.nonneg h.le_unit).mpr ⟨p.fst, p.fst.2, p.snd, p.snd.2, rfl⟩⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun c p ↦ Subtype.ext (by simp [smul_add]) }
  refine {
    toLinearEquiv := LinearEquiv.ofBijective toLin
      ⟨(LinearMap.ker_eq_bot (f := toLin)).mp (Submodule.eq_bot_iff _ |>.mpr fun p hp ↦ by
          have heq : (p.fst : V) = -(p.snd : V) :=
            eq_neg_of_add_eq_zero_left (Subtype.ext_iff.mp hp)
          have hfst0 : (p.fst : V) = 0 := Submodule.disjoint_def.mp h.disjoint_orderIdeal
            p.fst p.fst.2 (heq ▸ (orderIdeal V (sub_nonneg.mpr h.le_unit)).neg_mem p.snd.2)
          exact WithLp.ofLp_injective ∞ (Prod.ext (Subtype.ext hfst0)
            (Subtype.ext (by
              change (p.snd : V) = 0; rw [← neg_neg (p.snd : V), ← heq, hfst0, neg_zero])))),
       fun ⟨_, hx⟩ ↦ by
         obtain ⟨y, hy, z, hz, rfl⟩ := (mem_orderIdealSum_iff e h.nonneg h.le_unit).mp hx
         exact ⟨WithLp.toLp ∞ (⟨y, hy⟩, ⟨z, hz⟩), rfl⟩⟩
    norm_map' := fun p ↦ by rw [WithLp.prod_norm_eq_sup]; exact h.norm_add_eq_max p.fst.2 p.snd.2 }

/-- Norm-closedness of `orderIdealSum V e hu hue` when `V` is complete and `u` is a projection. -/
theorem IsOrderProjection.isClosed_orderIdealSum {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]
    [CompleteSpace V] {e u : V} [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    IsClosed (orderIdealSum V e h.nonneg h.le_unit : Set V) :=
  let _ := (isClosed_orderIdeal (e := e) h.hasOrderUnitProperty).completeSpace_coe
  let _ := (isClosed_orderIdeal (e := e) h.hasOrderUnitProperty_sub).completeSpace_coe
  (@completeSpace_coe_iff_isComplete V _ (orderIdealSum V e h.nonneg h.le_unit : Set V)).mp
    (h.orderIdealSumEquiv.toIsometryEquiv.completeSpace_iff.mp inferInstance) |>.isClosed

/-- For an order projection `u`, the principal order ideal `(orderIdeal V h.nonneg, u)` is an
order unit space whose order unit norm coincides with that of `V`. -/
theorem remark_orderIdeal_isOrderUnitSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]
    {e u : V} [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    IsOrderUnitSpace (orderIdeal V h.nonneg) ⟨u, self_mem_orderIdeal h.nonneg⟩ :=
  instIsOrderUnitSpaceOrderIdeal h.hasOrderUnitProperty h.le_unit

/-- For an order projection `u`, the principal order ideal `orderIdeal V h.nonneg` is norm-closed
in `V`. -/
theorem remark_orderIdeal_isClosed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    IsClosed (orderIdeal V h.nonneg : Set V) :=
  isClosed_orderIdeal (e := e) h.hasOrderUnitProperty

/-- For an order projection `u`, the principal order ideal `orderIdeal V h.nonneg` is order-convex
in `V`. -/
theorem remark_orderIdeal_orderConvex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    (h : IsOrderProjection V e u) {a w b : V} (ha : a ∈ orderIdeal V h.nonneg)
    (hb : b ∈ orderIdeal V h.nonneg) (haw : a ≤ w) (hwb : w ≤ b) :
    w ∈ orderIdeal V h.nonneg :=
  mem_orderIdeal_of_le_of_le h.nonneg ha hb haw hwb

/-- For an order projection `u`, the order-ideal sum `(orderIdealSum V e h.nonneg h.le_unit, e)`
is an order unit subspace of `(V, e)`. -/
theorem remark_orderIdealSum_isOrderUnitSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]
    {e u : V} [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    IsOrderUnitSpace (orderIdealSum V e h.nonneg h.le_unit)
      ⟨e, unit_mem_orderIdealSum e h.nonneg h.le_unit⟩ :=
  instIsOrderUnitSpaceOrderIdealSum h.nonneg h.le_unit

/-- For an order projection `u`, elements `v ∈ orderIdeal V h.nonneg` and
`w ∈ orderIdeal V (sub_nonneg.mpr h.le_unit)` satisfy `v ⊥∞ w` and `‖v + w‖ = max ‖v‖ ‖w‖`. -/
theorem remark_orderIdealSum_orth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) {v w : V}
    (hv : v ∈ orderIdeal V h.nonneg) (hw : w ∈ orderIdeal V (sub_nonneg.mpr h.le_unit)) :
    v ⊥∞ w ∧ ‖v + w‖ = max ‖v‖ ‖w‖ :=
  ⟨h.isInftyOrthogonal_of_mem_orderIdeal hv hw, h.norm_add_eq_max hv hw⟩

/-- For an order projection `u`, `orderIdealSum V e h.nonneg h.le_unit` is linearly isometrically
equivalent to `orderIdeal V h.nonneg ⊕∞ orderIdeal V (sub_nonneg.mpr h.le_unit)`. -/
def remark_orderIdealSum_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u : V}
    [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    WithLp ∞ (orderIdeal V h.nonneg × orderIdeal V (sub_nonneg.mpr h.le_unit)) ≃ₗᵢ[ℝ]
      orderIdealSum V e h.nonneg h.le_unit :=
  h.orderIdealSumEquiv

/-- In a complete order unit space `V`, `orderIdealSum V e h.nonneg h.le_unit` is norm-closed for
every order projection `u`. -/
theorem remark_orderIdealSum_isClosed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] [CompleteSpace V]
    {e u : V} [IsOrderUnitSpace V e] (h : IsOrderProjection V e u) :
    IsClosed (orderIdealSum V e h.nonneg h.le_unit : Set V) :=
  h.isClosed_orderIdealSum

private lemma hasOrderUnitProperty_left_of_add {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]
    {e u v w : V} (hv : v ∈ unitOrderSphere V e)
    (hw : w ∈ unitOrderSphere V e) (hsum : u = v + w) (hu_oup : HasOrderUnitProperty V u)
    (horth : v ⊥∞ᵉ w) : HasOrderUnitProperty V v := by
  refine (hasOrderUnitProperty_iff_mem_Icc V v).mpr ⟨hv.1, fun v₁ hv₁ ↦ ?_⟩
  by_cases hv₁0 : v₁ = 0
  · rw [hv₁0, norm_zero, zero_smul, neg_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hnv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁0
    set v₀ : V := ‖v₁‖⁻¹ • v₁
    have hv₀_norm : ‖v₀‖ = 1 := norm_smul_inv_norm hv₁0
    have hw_norm : ‖w‖ = 1 := ((mem_unitOrderSphere_iff).mp hw).2.1
    have hw_orth_v₀ : w ⊥∞ v₀ :=
      (horth v₁ hv₁ w ⟨(neg_nonpos.mpr hw.1).trans hw.1, le_rfl⟩).symm.smul_right ‖v₁‖⁻¹
    have hnorm_add : ‖w + v₀‖ = 1 := by
      rw [hw_orth_v₀.norm_add_eq_max, hw_norm, hv₀_norm, max_self]
    have hnorm_sub : ‖w - v₀‖ = 1 := by
      rw [hw_orth_v₀.norm_sub_eq_max, hw_norm, hv₀_norm, max_self]
    set k : ℝ := max ‖v₁‖⁻¹ 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hkinv : ‖v₁‖⁻¹ ≤ k := le_max_left _ _
    have hv₀_lo : -(‖v₁‖⁻¹ • v) ≤ v₀ :=
      (smul_neg ‖v₁‖⁻¹ v).symm.trans_le (smul_le_smul_of_nonneg_left hv₁.1 (inv_pos.mpr hnv₁).le)
    have hv₀_hi : v₀ ≤ ‖v₁‖⁻¹ • v := smul_le_smul_of_nonneg_left hv₁.2 (inv_pos.mpr hnv₁).le
    have hkv_hi : v₀ ≤ k • v := hv₀_hi.trans (smul_le_smul_of_nonneg_right hkinv hv.1)
    have hkv_lo : -(k • v) ≤ v₀ :=
      (neg_le_neg (smul_le_smul_of_nonneg_right hkinv hv.1)).trans hv₀_lo
    have hbound : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → -(k • u) ≤ w + ε • v₀ ∧ w + ε • v₀ ≤ k • u := by
      intro ε hε
      have hε_hi : ε • v₀ ≤ k • v := by
        rcases hε with rfl | rfl
        · simpa only [one_smul] using hkv_hi
        · simpa only [neg_one_smul] using neg_le.mp hkv_lo
      have hε_lo : -(k • v) ≤ ε • v₀ := by
        rcases hε with rfl | rfl
        · simpa only [one_smul] using hkv_lo
        · simpa only [neg_one_smul] using neg_le_neg hkv_hi
      refine ⟨?_, ?_⟩
      · have h1 : (0 : V) ≤ (k + 1) • w + (k • v + ε • v₀) :=
          add_nonneg (smul_nonneg (by linarith) hw.1) (neg_le_iff_add_nonneg'.mp hε_lo)
        have h2 : (k + 1) • w + (k • v + ε • v₀) = k • u + (w + ε • v₀) := by
          rw [hsum, smul_add, add_smul, one_smul]
          module
        exact neg_le_iff_add_nonneg'.mpr (h2 ▸ h1)
      · have h1 : (0 : V) ≤ (k - 1) • w + (k • v - ε • v₀) :=
          add_nonneg (smul_nonneg (sub_nonneg.mpr hk1) hw.1) (sub_nonneg.mpr hε_hi)
        have h2 : (k - 1) • w + (k • v - ε • v₀) = k • u - (w + ε • v₀) := by
          rw [hsum, smul_add, sub_smul, one_smul]
          module
        exact sub_nonneg.mp (h2 ▸ h1)
    obtain ⟨hadd_lo, hadd_hi⟩ := hbound 1 (Or.inl rfl)
    obtain ⟨hsub_lo, hsub_hi⟩ := hbound (-1) (Or.inr rfl)
    rw [one_smul] at hadd_lo hadd_hi
    rw [neg_one_smul, ← sub_eq_add_neg] at hsub_lo hsub_hi
    have hu_add : w + v₀ ≤ w + v := by
      rw [add_comm w v, ← hsum]
      simpa only [hnorm_add, one_smul] using (hu_oup.2 (w + v₀) k hadd_lo hadd_hi).2
    have hu_sub : w - v₀ ≤ w + v := by
      rw [add_comm w v, ← hsum]
      simpa only [hnorm_sub, one_smul] using (hu_oup.2 (w - v₀) k hsub_lo hsub_hi).2
    have hv₀_le_v : v₀ ≤ v := le_of_add_le_add_left hu_add
    have hneg_v₀_le_v : -v₀ ≤ v :=
      le_of_add_le_add_left (a := w) (by simpa [sub_eq_add_neg] using hu_sub)
    exact ⟨(smul_neg ‖v₁‖ v).symm.trans_le
        ((smul_le_smul_of_nonneg_left (neg_le.mp hneg_v₀_le_v) hnv₁.le).trans_eq
          (by rw [smul_smul, mul_inv_cancel₀ hnv₁.ne', one_smul])),
      (by rw [smul_smul, mul_inv_cancel₀ hnv₁.ne', one_smul] : v₁ = ‖v₁‖ • v₀).trans_le
        (smul_le_smul_of_nonneg_left hv₀_le_v hnv₁.le)⟩

/-- For `u, v, w ∈ unitOrderSphere V e` with `u = v + w` and `HasOrderUnitProperty V u`, both `v`
and `w` have the order unit property if and only if `v ⊥∞ᵉ w`. -/
theorem prop_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u v w : V} [IsOrderUnitSpace V e]
    (hu : u ∈ unitOrderSphere V e) (hv : v ∈ unitOrderSphere V e)
    (hw : w ∈ unitOrderSphere V e) (hsum : u = v + w) (hu_oup : HasOrderUnitProperty V u) :
    (HasOrderUnitProperty V v ∧ HasOrderUnitProperty V w) ↔ (v ⊥∞ᵉ w) := by
  refine ⟨fun ⟨hv_oup, hw_oup⟩ v₁ hv₁ w₁ hw₁ ↦ ?_, fun horth ↦
    ⟨hasOrderUnitProperty_left_of_add hv hw hsum hu_oup horth,
     hasOrderUnitProperty_left_of_add hw hv (hsum.trans (add_comm v w)) hu_oup horth.symm⟩⟩
  by_cases hv₁0 : v₁ = 0
  · rw [hv₁0]
    exact isInftyOrthogonal_zero_left w₁
  · by_cases hw₁0 : w₁ = 0
    · rw [hw₁0]
      exact isInftyOrthogonal_zero_right v₁
    · have hnv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁0
      have hnw₁ : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁0
      set v₀ : V := ‖v₁‖⁻¹ • v₁
      set w₀ : V := ‖w₁‖⁻¹ • w₁
      obtain ⟨hv₀_lo, hv₀_hi⟩ := ((hasOrderUnitProperty_iff_mem_Icc V v).mp hv_oup).2 v₁ hv₁
      obtain ⟨hw₀_lo, hw₀_hi⟩ := ((hasOrderUnitProperty_iff_mem_Icc V w).mp hw_oup).2 w₁ hw₁
      have hv₀_mem : v₀ ∈ Set.Icc (-v) v := inv_smul_mem_Icc hnv₁ hv₀_lo hv₀_hi
      have hw₀_mem : w₀ ∈ Set.Icc (-w) w := inv_smul_mem_Icc hnw₁ hw₀_lo hw₀_hi
      have hue : u ≤ e :=
        ((mem_unitPos_iff_le (e := e)).mp (unitOrderSphere_subset_unitPos hu)).2
      have hadd_le : ‖v₀ + w₀‖ ≤ 1 := by
        refine (IsOrderUnitSpace.norm_le_iff (e := e) (v₀ + w₀) zero_le_one).mpr ⟨?_, ?_⟩
        · rw [one_smul]
          exact (neg_le_neg hue).trans
            ((by rw [hsum, neg_add] : -u = -v + -w).trans_le (add_le_add hv₀_mem.1 hw₀_mem.1))
        · rw [one_smul]
          exact (add_le_add hv₀_mem.2 hw₀_mem.2).trans (hsum ▸ hue)
      have hsub_le : ‖v₀ - w₀‖ ≤ 1 := by
        refine (IsOrderUnitSpace.norm_le_iff (e := e) (v₀ - w₀) zero_le_one).mpr ⟨?_, ?_⟩
        · rw [one_smul, sub_eq_add_neg]
          exact (neg_le_neg hue).trans
            ((by rw [hsum, neg_add] : -u = -v + -w).trans_le
              (add_le_add hv₀_mem.1 (neg_le_neg hw₀_mem.2)))
        · rw [one_smul, sub_eq_add_neg]
          exact (add_le_add hv₀_mem.2 (neg_le.mp hw₀_mem.1)).trans (hsum ▸ hue)
      have hv₀_norm : ‖v₀‖ = 1 := norm_smul_inv_norm hv₁0
      have h2 : (2 : ℝ) ≤ ‖v₀ + w₀‖ + ‖v₀ - w₀‖ := by
        calc (2 : ℝ) = ‖(2 : ℝ) • v₀‖ := by
              rw [norm_smul, Real.norm_of_nonneg zero_le_two, hv₀_norm, mul_one]
          _ = ‖(v₀ + w₀) + (v₀ - w₀)‖ := by congr 1; module
          _ ≤ ‖v₀ + w₀‖ + ‖v₀ - w₀‖ := norm_add_le _ _
      exact (prop_oinfty hv₁0 hw₁0).mpr
        ⟨le_antisymm hadd_le (by linarith), le_antisymm hsub_le (by linarith)⟩

/-- Forward implication for summands of an order projection on `unitOrderSphere V e`: if
`u = v + w` is an order projection and `v, w` are order projections, then `v ⊥∞ᵉ w`. -/
theorem remark_sum_projections_mp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e u v w : V}
    [IsOrderUnitSpace V e] (hu : u ∈ unitOrderSphere V e) (hv : v ∈ unitOrderSphere V e)
    (hw : w ∈ unitOrderSphere V e) (hsum : u = v + w) (hu_proj : IsOrderProjection V e u) :
    (IsOrderProjection V e v ∧ IsOrderProjection V e w) → (v ⊥∞ᵉ w) :=
  fun ⟨hv_proj, hw_proj⟩ ↦
    (prop_sum hu hv hw hsum hu_proj.hasOrderUnitProperty).mp
      ⟨hv_proj.hasOrderUnitProperty, hw_proj.hasOrderUnitProperty⟩

end Papers.arxiv_2410_07623
