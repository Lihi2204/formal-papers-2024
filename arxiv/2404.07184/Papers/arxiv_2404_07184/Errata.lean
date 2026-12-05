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

public import Papers.arxiv_2404_07184.Examples

/-!
# Source Discrepancy Witnesses and Repairs for `arXiv:2404.07184v1`

This module provides a compiling counterexample and sharp repair for the coordinate-order typo in
Section 2, Example 2 of Cooperband, McRobie, Millar, and Schulze, *Homology of Moment Frames*
(`main2.tex`, line 119, `arXiv:2404.07184v1`):

* In Example 2, the 2D axial bar direction vector for an edge `u, v ◁ e` is written with swapped
  coordinates `ℓ_e = (p_{uy} - p_{vy}, p_{ux} - p_{vx})ᵀ`.
* In Section 4 (`main2.tex`, line 244), the cosheaf embedding `φ : F → M` requires
  `(p_u - p_v) ∈ range(ℓ_e)` so that `F_e ∧ (p_u - p_v)/2 = 0` and
  `M_{e ▷ v} ∘ φ_e = φ_v ∘ F_{e ▷ v}`.
* On a horizontal bar in `ℝ^2` (`p_0 = (1, 0)`, `p_1 = (-1, 0)`), the swapped vector `(0, 2)ᵀ`
  is orthogonal to `p_0 - p_1 = (2, 0)ᵀ` rather than parallel, violating the cosheaf morphism
  commutativity condition, whereas the unswapped edge direction `p_0 - p_1 = (2, 0)ᵀ` satisfies
  it unconditionally.

## Main declarations

* `Papers.arxiv_2404_07184.swappedAxialVector2`: the coordinate-swapped vector
  `(p_{uy} - p_{vy}, p_{ux} - p_{vx})ᵀ` printed in Example 2 (`main2.tex`, line 119).
* `Papers.arxiv_2404_07184.swappedAxialVector2_not_cosheaf_comm`: counterexample showing that on
  a horizontal bar in `ℝ^2`, the swapped vector fails `M_{e ▷ v}(0, ℓ_e) = (0, ℓ_e)`.
* `Papers.arxiv_2404_07184.unswappedAxialVector2_cosheaf_comm`: sharp repair showing that the
  unswapped edge direction `p_u - p_v = (p_{ux} - p_{vx}, p_{uy} - p_{vy})ᵀ` satisfies
  `M_{e ▷ v} ∘ φ_e = φ_v ∘ F_{e ▷ v}` for every 2D bar-joint framework.

## Source correspondence

* `main2.tex` (`arXiv:2404.07184v1`, Section 2, Example 2,
  line 119 vs. Section 4, line 244).

## Formalization Notes

* See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07184

open SimpleGraph

/-- The coordinate-swapped 2D vector `(p_{uy} - p_{vy}, p_{ux} - p_{vx})ᵀ` printed in Section 2,
Example 2 (`main2.tex`, line 119) of `arXiv:2404.07184v1`. -/
noncomputable def swappedAxialVector2 {V : Type*} {G : SimpleGraph V}
    (F : BarJointFramework V G 2) (u v : V) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (F.pos u 1 - F.pos v 1) (F.pos u 0 - F.pos v 0)

/-- Counterexample: on a horizontal bar `p_0 = (1, 0), p_1 = (-1, 0)` in `ℝ^2`, the swapped vector
`ℓ_e = (p_{0y} - p_{1y}, p_{0x} - p_{1x})ᵀ = (0, 2)ᵀ` generates a nonzero moment under the
moment cosheaf extension map `M_{e ▷ 0}`, violating `M_{e ▷ 0} ∘ φ_e = φ_0 ∘ F_{e ▷ 0}`. -/
theorem swappedAxialVector2_not_cosheaf_comm :
    let F := horizontalEdgeFramework 1 zero_lt_one
    let e : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(1, 0), by decide⟩
    let hv : (0 : Fin 2) ∈ e.1 := Sym2.mem_mk_right 1 0
    (momentCosheaf F).extendMap e 0 hv (0, swappedAxialVector2 F 0 1) ≠
      (0, swappedAxialVector2 F 0 1) := by
  intro F e hv hcomm
  have hother : Sym2.Mem.other hv = 1 := by
    have hmk : s((0 : Fin 2), Sym2.Mem.other hv) = s(0, 1) :=
      (Sym2.other_spec hv).trans Sym2.eq_swap
    exact (Sym2.eq_iff.mp hmk).elim And.right fun ⟨h1, _⟩ ↦ absurd h1 (by decide)
  have hfst := congr_arg Prod.fst hcomm
  rw [momentCosheaf_extendMap_apply, hother, zero_add] at hfst
  have hswap_val : swappedAxialVector2 F 0 1 = vec2 0 2 := by
    ext i; fin_cases i <;> simp [swappedAxialVector2, F]; norm_num
  have hdiff_val : (1 / 2 : ℝ) • (F.pos 0 - F.pos 1) = vec2 1 0 := by
    ext i; fin_cases i <;> simp [F]; norm_num
  rw [hswap_val, hdiff_val, wedge2_vec2_eq_clock] at hfst
  simp only [mul_one, mul_zero, sub_zero, two_smul] at hfst
  apply clockBivector2_ne_zero
  have h2 : (2 : ℝ) • clockBivector2 = 0 := by
    rw [two_smul]
    exact hfst
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Sharp repair: using the unswapped edge direction `p_u - p_v = (p_{ux} - p_{vx},
p_{uy} - p_{vy})ᵀ`, the axial force embedding `φ : F → M` commutes with the moment cosheaf
extension map `M_{e ▷ v} ∘ φ_e = φ_v ∘ F_{e ▷ v}` for every 2D bar-joint framework. -/
theorem unswappedAxialVector2_cosheaf_comm {V : Type*} {G : SimpleGraph V}
    (F : BarJointFramework V G 2) (orient : G.EdgeOrientation)
    (e : G.edgeSet) (v : V) (hv : v ∈ e.1) (t : ℝ) :
    (momentCosheaf F).extendMap e v hv ((forceToMomentCosheafMap F orient).onEdge e t) =
      (forceToMomentCosheafMap F orient).onVertex v
        ((forceCosheaf F orient).extendMap e v hv t) :=
  (forceToMomentCosheafMap F orient).comm_extend e v hv t

end Papers.arxiv_2404_07184
