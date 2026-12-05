module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Abreu, Javier Bracho, "Harmonic
   curves and the beauty of Projective Geometry", arXiv:2410.16667 (v1),
   https://arxiv.org/abs/2410.16667. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16667.Reflection
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Klein's Triangle Lemma

Formalizes Klein's Triangle Lemma (`Lemma_KT`) from Section 2 of Abreu and Bracho
(`arXiv:2410.16667v1`, `HarmonicCurves.tex`, lines 151–167):

- `kleinsTriangle_orbit_quadrangle`: for a triangle `ABC` in a plane `π` and any point `X ∈ π`
  outside the three sides, the orbit `{X, X · ρ_{B,b}, X · ρ_{A,a}, X · ρ_{C,c}}` forms a
  quadrangle with diagonal triangle `BCA` and satisfies `X · ρ_{B,b} · ρ_{A,a} = X · ρ_{C,c}`.
- `kleinsTriangle_comp`, `kleinsTriangle_comp_ab`, `kleinsTriangle_comp_ba`,
  `kleinsTriangle_comp_bc`, `kleinsTriangle_comp_cb`, `kleinsTriangle_comp_ca`,
  `kleinsTriangle_comp_ac`: full composition law $\rho_{A,a} \circ \rho_{B,b} = \rho_{C,c}$ and
  all six permutations on `P`.
- `kleinsTriangleSubgroup`, `kleinsTriangleLemma`, `kleinsTriangleMulEquiv`,
  `kleinsTriangleSubgroup_card`: the four-element subgroup `{1, ρ_{A,a}, ρ_{B,b}, ρ_{C,c}}` of
  `Equiv.Perm {X : P // X ∈ π}` is isomorphic to the Klein four-group `ZMod 2 × ZMod 2`.

## Main declarations

- `Papers.«arxiv-2410.16667».kleinsTriangle_orbit_quadrangle`, `kleinsTriangle_comp`,
  `kleinsTriangleSubgroup`, `kleinsTriangleMulEquiv`, `kleinsTriangleLemma`

## Source correspondence

- Section 2, Lemma `Lemma_KT`, lines 151–167 (`HarmonicCurves.tex`):
  `kleinsTriangle_orbit_quadrangle`, `kleinsTriangle_comp`, `kleinsTriangleSubgroup`,
  `kleinsTriangleMulEquiv`, `kleinsTriangleLemma`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_16667

section KleinsTriangleLemma

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma planeAxis_ne_mirror {C X : P} {m : L} (hCm : C ∉ m) (hXC : X ≠ C) :
    join (L := L) hXC ≠ m := fun h ↦ hCm (h ▸ mem_join_right hXC)

private lemma kleinsTriangle_collinear_vertex [NonFano P L] {π : Plane P L} {A B C X : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (hXπ : X ∈ π)
    (hXa : X ∉ join (L := L) (ne_of_not_collinear hnc).2.2)
    (hXb : X ∉ join (L := L) (ne_of_not_collinear hnc).2.1)
    (hXc : X ∉ join (L := L) (ne_of_not_collinear hnc).1) :
    let hAB := (ne_of_not_collinear hnc).1
    let hAC := (ne_of_not_collinear hnc).2.1
    let Xb := planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ hAC)
      (not_mem_join_AC_of_not_collinear hnc) X
    let Xc := planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ hAB)
      (not_mem_join_AB_of_not_collinear hnc) X
    ∃ (hXbXc : Xb ≠ Xc), A ∈ join (L := L) hXbXc := by
  intro hAB hAC Xb Xc
  let hBC := (ne_of_not_collinear hnc).2.2
  let b := join (L := L) hAC; let c := join (L := L) hAB
  have hbπ : LineInPlane b π := Plane.join_mem hAπ hCπ hAC
  have hcπ : LineInPlane c π := Plane.join_mem hAπ hBπ hAB
  have hBb : B ∉ b := not_mem_join_AC_of_not_collinear hnc
  have hCc : C ∉ c := not_mem_join_AB_of_not_collinear hnc
  have hXB : X ≠ B := fun h ↦ hXa (by rw [h]; exact mem_join_left hBC)
  have hXC : X ≠ C := fun h ↦ hXa (by rw [h]; exact mem_join_right hBC)
  let lBX := join (L := L) hXB; let lCX := join (L := L) hXC
  have hlBX_π : LineInPlane lBX π := Plane.join_mem hXπ hBπ hXB
  have hlCX_π : LineInPlane lCX π := Plane.join_mem hXπ hCπ hXC
  let hneB := planeAxis_ne_mirror hBb hXB; let hmB := Plane.lines_meet hlBX_π hbπ
  let hneC := planeAxis_ne_mirror hCc hXC; let hmC := Plane.lines_meet hlCX_π hcπ
  let Mb := meetPoint hneB hmB; let Mc := meetPoint hneC hmC
  have hXMb : X ≠ Mb := fun h ↦ hXb (h ▸ meetPoint_mem_right hneB hmB)
  have hXMc : X ≠ Mc := fun h ↦ hXc (h ▸ meetPoint_mem_right hneC hmC)
  have hBMb : B ≠ Mb := fun h ↦ hBb (h ▸ meetPoint_mem_right hneB hmB)
  have hharm_b : IsHarmonicSet (L := L) B X Mb Xb :=
    planeHarmonicReflection_isHarmonicSet hBπ hbπ hBb hXπ hXB
      (meetPoint_mem_left hneB hmB) (meetPoint_mem_right hneB hmB)
  have hharm_c : IsHarmonicSet (L := L) C X Mc Xc :=
    planeHarmonicReflection_isHarmonicSet hCπ hcπ hCc hXπ hXC
      (meetPoint_mem_left hneC hmC) (meetPoint_mem_right hneC hmC)
  have hXb_ne_X : Xb ≠ X := hharm_b.ne_of_ne_endpoints hXB hXMb
  have hXb_lBX : Xb ∈ lBX := planeHarmonicReflection_mem_join hBπ hbπ hBb hXπ hXB
  have hXc_lCX : Xc ∈ lCX := planeHarmonicReflection_mem_join hCπ hcπ hCc hXπ hXC
  have hlBX_ne_lCX : lBX ≠ lCX := fun h ↦ hXa (mem_join_of_mem hBC (mem_join_right hXB)
    (by have h' : join (L := L) hXB = join (L := L) hXC := h; rw [h']; exact mem_join_right hXC)
    (mem_join_left hXB))
  have hXbXc : Xb ≠ Xc := fun h ↦ hXb_ne_X
    (Configuration.PartialLinear.eq_of_ne_line hlBX_ne_lCX
      hXb_lBX (mem_join_left hXB) (h ▸ hXc_lCX) (mem_join_left hXC))
  refine ⟨hXbXc, ?_⟩
  have hXb_not_b : Xb ∉ b := fun hXbb ↦ by
    have hXb_eq : Xb = Mb := (eq_meetPoint_iff hneB hmB).mpr ⟨hXb_lBX, hXbb⟩
    have hharm_b' : IsHarmonicSet (L := L) B Mb Mb X :=
      isHarmonicSet_swap_second_pair.mp (hXb_eq ▸ hharm_b)
    exact hXMb (harmonicSet_unique hharm_b' (isHarmonicSet_right hBMb))
  have hAXb : A ≠ Xb := fun h ↦ hXb_not_b (h ▸ mem_join_left hAC)
  have hAlBX : A ∉ lBX := fun hAl ↦ hXc
    ((join_eq_of_mem hAB hAl (mem_join_right hXB)).symm ▸ mem_join_left hXB)
  have hAlCX : A ∉ lCX := fun hAl ↦ hXb
    ((join_eq_of_mem hAC hAl (mem_join_right hXC)).symm ▸ mem_join_left hXC)
  have hlAXb_ne_lCX : join (L := L) hAXb ≠ lCX :=
    fun h ↦ hAlCX (by rw [← h]; exact mem_join_left hAXb)
  have hXbπ : Xb ∈ π := planeHarmonicReflection_mem_plane hBπ hbπ hBb hXπ
  let hmY := Plane.lines_meet (Plane.join_mem hAπ hXbπ hAXb) hlCX_π
  let Y := meetPoint hlAXb_ne_lCX hmY
  have hAMb : A ≠ Mb := fun h ↦ hAlBX (h ▸ meetPoint_mem_left hneB hmB)
  have hharm_Y : IsHarmonicSet (L := L) Mc X C Y :=
    centralProj_preserves_harmonicSet hlBX_π hlCX_π hAπ hAlBX hAlCX
      (mem_join_right hXB) (mem_join_left hXB) (meetPoint_mem_left hneB hmB) hXb_lBX
      (meetPoint_mem_left hneC hmC) (mem_join_left hXC) (mem_join_right hXC)
      (meetPoint_mem_right hlAXb_ne_lCX hmY) (meetPoint_mem_right hneC hmC) (mem_join_right _)
      ((join_eq_of_mem hAMb (mem_join_left hAC) (meetPoint_mem_right hneB hmB)).symm ▸
        mem_join_right hAC) (meetPoint_mem_left hlAXb_ne_lCX hmY) hharm_b
  have hY_eq : Y = Xc := harmonicSet_unique (isHarmonicSet_swap_first_pair.mp hharm_Y) hharm_c
  have hXc_AXb : Xc ∈ join (L := L) hAXb := hY_eq ▸ meetPoint_mem_left hlAXb_ne_lCX hmY
  exact mem_join_of_mem hXbXc (mem_join_right hAXb) hXc_AXb (mem_join_left hAXb)

/-- **Generic orbit quadrangle of Klein's Triangle Lemma** (`HarmonicCurves.tex`, Section 2,
lines 155–167, Figure `Triangulo_de_Klein`): for any point `X ∈ π` outside the three sides
`a, b, c` of triangle `ABC`, the four points `X, X · ρ_{B,b}, X · ρ_{A,a}, X · ρ_{C,c}` form a
quadrangle in `π` whose diagonal triangle has vertices `B, C, A`, and
`X · ρ_{B,b} · ρ_{A,a} = X · ρ_{C,c}`. -/
theorem kleinsTriangle_orbit_quadrangle [NonFano P L] {π : Plane P L} {A B C X : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (hXπ : X ∈ π)
    (hXa : X ∉ join (L := L) (ne_of_not_collinear hnc).2.2)
    (hXb : X ∉ join (L := L) (ne_of_not_collinear hnc).2.1)
    (hXc : X ∉ join (L := L) (ne_of_not_collinear hnc).1) :
    let hAB := (ne_of_not_collinear hnc).1
    let hAC := (ne_of_not_collinear hnc).2.1
    let hBC := (ne_of_not_collinear hnc).2.2
    let Xa := planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ hBC)
      (not_mem_join_BC_of_not_collinear hnc) X
    let Xb := planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ hAC)
      (not_mem_join_AC_of_not_collinear hnc) X
    let Xc := planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ hAB)
      (not_mem_join_AB_of_not_collinear hnc) X
    ∃ Q : Quadrangle π,
      Q.vA = X ∧ Q.vC = Xb ∧ Q.vB = Xa ∧ Q.vD = Xc ∧
      Q.diagPoint₁ = B ∧ Q.diagPoint₂ = C ∧ Q.center = A ∧
      planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ hBC)
        (not_mem_join_BC_of_not_collinear hnc) Xb = Xc := by
  intro hAB hAC hBC Xa Xb Xc
  let a := join (L := L) hBC; let b := join (L := L) hAC; let c := join (L := L) hAB
  have haπ : LineInPlane a π := Plane.join_mem hBπ hCπ hBC
  have hbπ : LineInPlane b π := Plane.join_mem hAπ hCπ hAC
  have hcπ : LineInPlane c π := Plane.join_mem hAπ hBπ hAB
  have hAa : A ∉ a := not_mem_join_BC_of_not_collinear hnc
  have hBb : B ∉ b := not_mem_join_AC_of_not_collinear hnc
  have hCc : C ∉ c := not_mem_join_AB_of_not_collinear hnc
  have hXA : X ≠ A := fun h ↦ hXb (by rw [h]; exact mem_join_left hAC)
  have hXB : X ≠ B := fun h ↦ hXa (by rw [h]; exact mem_join_left hBC)
  have hXC : X ≠ C := fun h ↦ hXa (by rw [h]; exact mem_join_right hBC)
  let lAX := join (L := L) hXA; let lBX := join (L := L) hXB; let lCX := join (L := L) hXC
  have hlAX_π : LineInPlane lAX π := Plane.join_mem hXπ hAπ hXA
  have hlBX_π : LineInPlane lBX π := Plane.join_mem hXπ hBπ hXB
  let hneA := planeAxis_ne_mirror hAa hXA; let hmA := Plane.lines_meet hlAX_π haπ
  let hneB := planeAxis_ne_mirror hBb hXB; let hmB := Plane.lines_meet hlBX_π hbπ
  let Ma := meetPoint hneA hmA; let Mb := meetPoint hneB hmB
  have hXMa : X ≠ Ma := fun h ↦ hXa (h ▸ meetPoint_mem_right hneA hmA)
  have hXMb : X ≠ Mb := fun h ↦ hXb (h ▸ meetPoint_mem_right hneB hmB)
  have hBMb : B ≠ Mb := fun h ↦ hBb (h ▸ meetPoint_mem_right hneB hmB)
  have hharm_a : IsHarmonicSet (L := L) A X Ma Xa :=
    planeHarmonicReflection_isHarmonicSet hAπ haπ hAa hXπ hXA
      (meetPoint_mem_left hneA hmA) (meetPoint_mem_right hneA hmA)
  have hharm_b : IsHarmonicSet (L := L) B X Mb Xb :=
    planeHarmonicReflection_isHarmonicSet hBπ hbπ hBb hXπ hXB
      (meetPoint_mem_left hneB hmB) (meetPoint_mem_right hneB hmB)
  have hXa_ne_X : Xa ≠ X := hharm_a.ne_of_ne_endpoints hXA hXMa
  have hXa_lAX : Xa ∈ lAX := planeHarmonicReflection_mem_join hAπ haπ hAa hXπ hXA
  have hXb_lBX : Xb ∈ lBX := planeHarmonicReflection_mem_join hBπ hbπ hBb hXπ hXB
  have hXc_lCX : Xc ∈ lCX := planeHarmonicReflection_mem_join hCπ hcπ hCc hXπ hXC
  have hlAX_ne_lBX : lAX ≠ lBX := fun h ↦ hXc (mem_join_of_mem hAB (mem_join_right hXA)
    (by have h' : join (L := L) hXA = join (L := L) hXB := h; rw [h']; exact mem_join_right hXB)
    (mem_join_left hXA))
  have hlAX_ne_lCX : lAX ≠ lCX := fun h ↦ hXb (mem_join_of_mem hAC (mem_join_right hXA)
    (by have h' : join (L := L) hXA = join (L := L) hXC := h; rw [h']; exact mem_join_right hXC)
    (mem_join_left hXA))
  have hlBX_ne_lCX : lBX ≠ lCX := fun h ↦ hXa (mem_join_of_mem hBC (mem_join_right hXB)
    (by have h' : join (L := L) hXB = join (L := L) hXC := h; rw [h']; exact mem_join_right hXC)
    (mem_join_left hXB))
  have hnc_BCA : ¬ Collinear (L := L) B C A := fun h ↦ hnc (collinear_perm213 (collinear_perm132 h))
  have hnc_CAB : ¬ Collinear (L := L) C A B := fun h ↦ hnc (collinear_perm132 (collinear_perm213 h))
  obtain ⟨hXbXc, hA_XbXc⟩ := kleinsTriangle_collinear_vertex hAπ hBπ hCπ hnc hXπ hXa hXb hXc
  obtain ⟨hXcXa', hB_XcXa'⟩ := kleinsTriangle_collinear_vertex hBπ hCπ hAπ hnc_BCA hXπ
    (by rw [join_comm]; exact hXb) (by rw [join_comm]; exact hXc) hXa
  have hXc_eq : planeHarmonicReflection hCπ
      (Plane.join_mem hBπ hAπ (ne_of_not_collinear hnc_BCA).2.1)
      (not_mem_join_AC_of_not_collinear hnc_BCA) X = Xc :=
    planeHarmonicReflection_mirror_congr hCπ _ _ _ _ (join_comm (L := L) _) X
  have hXcXa : Xc ≠ Xa := hXc_eq ▸ hXcXa'
  have hB_XcXa : B ∈ join (L := L) hXcXa := mem_join_of_mem hXcXa
    (hXc_eq ▸ mem_join_left hXcXa') (mem_join_right hXcXa') hB_XcXa'
  obtain ⟨hXaXb', hC_XaXb'⟩ := kleinsTriangle_collinear_vertex hCπ hAπ hBπ hnc_CAB hXπ
    hXc (by rw [join_comm]; exact hXa) (by rw [join_comm]; exact hXb)
  have hXa_eq : planeHarmonicReflection hAπ
      (Plane.join_mem hCπ hBπ (ne_of_not_collinear hnc_CAB).2.1)
      (not_mem_join_AC_of_not_collinear hnc_CAB) X = Xa :=
    planeHarmonicReflection_mirror_congr hAπ _ _ _ _ (join_comm (L := L) _) X
  have hXb_eq : planeHarmonicReflection hBπ
      (Plane.join_mem hCπ hAπ (ne_of_not_collinear hnc_CAB).1)
      (not_mem_join_AB_of_not_collinear hnc_CAB) X = Xb :=
    planeHarmonicReflection_mirror_congr hBπ _ _ _ _ (join_comm (L := L) _) X
  have hXaXb : Xa ≠ Xb := hXa_eq ▸ hXb_eq ▸ hXaXb'
  have hC_XaXb : C ∈ join (L := L) hXaXb := mem_join_of_mem hXaXb
    (hXa_eq ▸ mem_join_left hXaXb') (hXb_eq ▸ mem_join_right hXaXb') hC_XaXb'
  have hXb_ne_X : Xb ≠ X := hharm_b.ne_of_ne_endpoints hXB hXMb
  have hXc_ne_X : Xc ≠ X := by
    have hlCX_π : LineInPlane lCX π := Plane.join_mem hXπ hCπ hXC
    let hneC := planeAxis_ne_mirror hCc hXC; let hmC := Plane.lines_meet hlCX_π hcπ
    let Mc := meetPoint hneC hmC
    have hXMc : X ≠ Mc := fun h ↦ hXc (h ▸ meetPoint_mem_right hneC hmC)
    exact (planeHarmonicReflection_isHarmonicSet hCπ hcπ hCc hXπ hXC
      (meetPoint_mem_left hneC hmC) (meetPoint_mem_right hneC hmC)).ne_of_ne_endpoints hXC hXMc
  have hgp : GeneralPosition (L := L) X Xb Xa Xc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨m, hX_m, hXb_m, hXa_m⟩
      have hm_eq : m = lBX := (join_eq_of_mem hXb_ne_X.symm hX_m hXb_m).symm.trans
        (join_eq_of_mem hXb_ne_X.symm (mem_join_left hXB) hXb_lBX)
      exact hXa_ne_X (Configuration.PartialLinear.eq_of_ne_line hlAX_ne_lBX
        hXa_lAX (mem_join_left hXA) (hm_eq ▸ hXa_m) (mem_join_left hXB))
    · rintro ⟨m, hX_m, hXb_m, hXc_m⟩
      have hm_eq : m = lBX := (join_eq_of_mem hXb_ne_X.symm hX_m hXb_m).symm.trans
        (join_eq_of_mem hXb_ne_X.symm (mem_join_left hXB) hXb_lBX)
      exact hXc_ne_X (Configuration.PartialLinear.eq_of_ne_line hlBX_ne_lCX
        (hm_eq ▸ hXc_m) (mem_join_left hXB) hXc_lCX (mem_join_left hXC))
    · rintro ⟨m, hX_m, hXa_m, hXc_m⟩
      have hm_eq : m = lAX := (join_eq_of_mem hXa_ne_X.symm hX_m hXa_m).symm.trans
        (join_eq_of_mem hXa_ne_X.symm (mem_join_left hXA) hXa_lAX)
      exact hXc_ne_X (Configuration.PartialLinear.eq_of_ne_line hlAX_ne_lCX
        (hm_eq ▸ hXc_m) (mem_join_left hXA) hXc_lCX (mem_join_left hXC))
    · rintro ⟨m, hXb_m, hXa_m, hXc_m⟩
      exact hnc ⟨m, (join_eq_of_mem hXbXc hXb_m hXc_m) ▸ hA_XbXc,
        (join_eq_of_mem hXcXa hXc_m hXa_m) ▸ hB_XcXa,
        (join_eq_of_mem hXaXb hXa_m hXb_m) ▸ hC_XaXb⟩
  let Q : Quadrangle π := ⟨X, Xb, Xa, Xc, hXπ,
    planeHarmonicReflection_mem_plane hBπ hbπ hBb hXπ,
    planeHarmonicReflection_mem_plane hAπ haπ hAa hXπ,
    planeHarmonicReflection_mem_plane hCπ hcπ hCc hXπ, hgp⟩
  have hB_sideAC : B ∈ Q.sideAC :=
    mem_join_of_mem Q.vA_ne_vC (mem_join_left hXB) hXb_lBX (mem_join_right hXB)
  have hB_sideBD : B ∈ Q.sideBD :=
    mem_join_of_mem Q.vB_ne_vD (mem_join_right hXcXa) (mem_join_left hXcXa) hB_XcXa
  have hdp1 : Q.diagPoint₁ = B := meetPoint_eq_of_mem _ _ hB_sideAC hB_sideBD
  have hC_sideCB : C ∈ Q.sideCB :=
    mem_join_of_mem Q.vC_ne_vB (mem_join_right hXaXb) (mem_join_left hXaXb) hC_XaXb
  have hC_sideDA : C ∈ Q.sideDA :=
    mem_join_of_mem Q.vD_ne_vA hXc_lCX (mem_join_left hXC) (mem_join_right hXC)
  have hdp2 : Q.diagPoint₂ = C := meetPoint_eq_of_mem _ _ hC_sideCB hC_sideDA
  have hA_diagAB : A ∈ Q.diagAB :=
    mem_join_of_mem Q.vA_ne_vB (mem_join_left hXA) hXa_lAX (mem_join_right hXA)
  have hcen : Q.center = A := meetPoint_eq_of_mem _ _ hA_diagAB hA_XbXc
  refine ⟨Q, rfl, rfl, rfl, rfl, hdp1, hdp2, hcen, ?_⟩
  have hhor_eq : Q.horizon = a := join_eq_of_mem Q.diagPoint₁_ne_diagPoint₂
    (hdp1.symm ▸ mem_join_left hBC) (hdp2.symm ▸ mem_join_right hBC)
  have hMa_eq : Q.diagMeetAB = Ma := meetPoint_eq_of_mem _ _
    (mem_join_of_mem Q.vA_ne_vB (mem_join_left hXA) hXa_lAX (meetPoint_mem_left hneA hmA))
    (hhor_eq.symm ▸ meetPoint_mem_right hneA hmA)
  let Na := Q.diagMeetCD
  have hNa_diagCD : Na ∈ Q.diagCD := Q.diagMeetCD_mem_diagCD
  have hNa_a : Na ∈ a := hhor_eq ▸ Q.diagMeetCD_mem_horizon
  have hharm_hor : IsHarmonicSet (L := L) B Ma C Na := by
    have hh := Q.isHarmonicSet_diagHorizon; rwa [hdp1, hdp2, hMa_eq] at hh
  have hX_not_hor : X ∉ Q.horizon := hhor_eq.symm ▸ hXa
  have hX_not_diagCD : X ∉ Q.diagCD := fun hXcd ↦
    Q.generalPosition.2.1 ⟨Q.diagCD, hXcd, mem_join_left _, mem_join_right _⟩
  have hproj : IsHarmonicSet (L := L) Xb A Xc Na := by
    refine centralProj_preserves_harmonicSet Q.horizon_in_plane Q.diagCD_in_plane
      Q.vA_mem hX_not_hor hX_not_diagCD
      Q.diagPoint₁_mem_horizon Q.diagMeetAB_mem_horizon Q.diagPoint₂_mem_horizon
      Q.diagMeetCD_mem_horizon Q.vC_mem_diagCD ?_ Q.vD_mem_diagCD hNa_diagCD
      ?_ ?_ ?_ (mem_join_right _) (hdp1 ▸ hdp2 ▸ hMa_eq ▸ hharm_hor)
    · have h1 : join hXbXc = Q.diagCD :=
        join_eq_of_mem hXbXc (mem_join_left Q.vC_ne_vD) (mem_join_right Q.vC_ne_vD)
      exact h1 ▸ hA_XbXc
    · exact mem_join_of_mem _ (mem_join_left hXB)
        (by rw [hdp1]; exact mem_join_right hXB) hXb_lBX
    · exact mem_join_of_mem _ (mem_join_left hXA)
        (by rw [hMa_eq]; exact meetPoint_mem_left hneA hmA) (mem_join_right hXA)
    · exact mem_join_of_mem _ (mem_join_left hXC)
        (by rw [hdp2]; exact mem_join_right hXC) hXc_lCX
  have hA_Xb : A ≠ Xb := fun h ↦ hXc (mem_join_of_mem hAB
    (by rw [h]; exact hXb_lBX) (mem_join_right hXB) (mem_join_left hXB))
  have hA_Na : A ≠ Na := fun h ↦ hAa (h ▸ hNa_a)
  have hharm_AXb : IsHarmonicSet (L := L) A Xb Na Xc := hproj.swap_pairs hA_Na
  have hA_diagCD : A ∈ Q.diagCD := by
    have h1 : join hXbXc = Q.diagCD :=
      join_eq_of_mem hXbXc (mem_join_left Q.vC_ne_vD) (mem_join_right Q.vC_ne_vD)
    exact h1 ▸ hA_XbXc
  have hNa_join : Na ∈ join (L := L) (Ne.symm hA_Xb) := by
    rw [join_eq_of_mem (Ne.symm hA_Xb) (mem_join_left Q.vC_ne_vD) hA_diagCD]
    exact hNa_diagCD
  exact ((planeHarmonicReflection_eq_iff hAπ haπ hAa
    (planeHarmonicReflection_mem_plane hBπ hbπ hBb hXπ) (Ne.symm hA_Xb) hNa_join hNa_a).mpr
    hharm_AXb).symm

/-- Master composition law for Klein's Triangle Lemma (`HarmonicCurves.tex`, Section 2,
lines 151–167): for any three non-collinear points `A, B, C ∈ π` with opposite sides `a, b, c`,
$\rho_{A,a}(\rho_{B,b}(X)) = \rho_{C,c}(X)$ for all `X`. -/
theorem kleinsTriangle_comp [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (X : P) :
    planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc)
      (planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
        (not_mem_join_AC_of_not_collinear hnc) X) =
    planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc) X := by
  have hAB := (ne_of_not_collinear hnc).1
  have hAC := (ne_of_not_collinear hnc).2.1
  have hBC := (ne_of_not_collinear hnc).2.2
  let a := join (L := L) hBC; let b := join (L := L) hAC; let c := join (L := L) hAB
  have haπ : LineInPlane a π := Plane.join_mem hBπ hCπ hBC
  have hbπ : LineInPlane b π := Plane.join_mem hAπ hCπ hAC
  have hcπ : LineInPlane c π := Plane.join_mem hAπ hBπ hAB
  have hAa : A ∉ a := not_mem_join_BC_of_not_collinear hnc
  have hBb : B ∉ b := not_mem_join_AC_of_not_collinear hnc
  have hCc : C ∉ c := not_mem_join_AB_of_not_collinear hnc
  by_cases hXπ : X ∈ π
  · by_cases hXa : X ∈ a
    · by_cases hXB : X = B
      · subst hXB
        rw [planeHarmonicReflection_self,
          planeHarmonicReflection_of_mem_mirror hAπ haπ hAa (mem_join_left hBC),
          planeHarmonicReflection_of_mem_mirror hCπ hcπ hCc (mem_join_right hAB)]
      · by_cases hXC : X = C
        · subst hXC
          rw [planeHarmonicReflection_of_mem_mirror hBπ hbπ hBb (mem_join_right hAC),
            planeHarmonicReflection_of_mem_mirror hAπ haπ hAa (mem_join_right hBC),
            planeHarmonicReflection_self]
        · have hj_BX : join (L := L) hXB = a := join_eq_of_mem hXB hXa (mem_join_left hBC)
          have hj_CX : join (L := L) hXC = a := join_eq_of_mem hXC hXa (mem_join_right hBC)
          have hρB_eq : planeHarmonicReflection hBπ hbπ hBb X =
              lineHarmonicReflection (L := L) hBC X :=
            (eq_lineHarmonicReflection_iff hBC hXa).mpr (planeHarmonicReflection_isHarmonicSet
              hBπ hbπ hBb hXπ hXB (hj_BX.symm ▸ mem_join_right hBC) (mem_join_right hAC))
          have hρC_eq : planeHarmonicReflection hCπ hcπ hCc X =
              lineHarmonicReflection (L := L) (Ne.symm hBC) X :=
            (eq_lineHarmonicReflection_iff (Ne.symm hBC) (join_comm (L := L) hBC ▸ hXa)).mpr
              (planeHarmonicReflection_isHarmonicSet hCπ hcπ hCc hXπ hXC
                (hj_CX.symm ▸ mem_join_left hBC) (mem_join_right hAB))
          have hρB_mem_a : planeHarmonicReflection hBπ hbπ hBb X ∈ a :=
            hρB_eq ▸ lineHarmonicReflection_mem hBC hXa
          rw [planeHarmonicReflection_of_mem_mirror hAπ haπ hAa hρB_mem_a, hρB_eq, hρC_eq,
            lineHarmonicReflection_symm hBC]
    · by_cases hXb : X ∈ b
      · by_cases hXA : X = A
        · subst hXA
          rw [planeHarmonicReflection_of_mem_mirror hBπ hbπ hBb (mem_join_left hAC),
            planeHarmonicReflection_self,
            planeHarmonicReflection_of_mem_mirror hCπ hcπ hCc (mem_join_left hAB)]
        · have hXC : X ≠ C := fun h ↦ hXa (by rw [h]; exact mem_join_right hBC)
          have hj_AX : join (L := L) hXA = b := join_eq_of_mem hXA hXb (mem_join_left hAC)
          have hj_CX : join (L := L) hXC = b := join_eq_of_mem hXC hXb (mem_join_right hAC)
          rw [planeHarmonicReflection_of_mem_mirror hBπ hbπ hBb hXb]
          have hρA_eq : planeHarmonicReflection hAπ haπ hAa X =
              lineHarmonicReflection (L := L) hAC X :=
            (eq_lineHarmonicReflection_iff hAC hXb).mpr (planeHarmonicReflection_isHarmonicSet
              hAπ haπ hAa hXπ hXA (hj_AX.symm ▸ mem_join_right hAC) (mem_join_right hBC))
          have hρC_eq : planeHarmonicReflection hCπ hcπ hCc X =
              lineHarmonicReflection (L := L) (Ne.symm hAC) X :=
            (eq_lineHarmonicReflection_iff (Ne.symm hAC) (join_comm (L := L) hAC ▸ hXb)).mpr
              (planeHarmonicReflection_isHarmonicSet hCπ hcπ hCc hXπ hXC
                (hj_CX.symm ▸ mem_join_left hAC) (mem_join_left hAB))
          rw [hρA_eq, hρC_eq, lineHarmonicReflection_symm hAC]
      · by_cases hXc : X ∈ c
        · have hXA : X ≠ A := fun h ↦ hXb (by rw [h]; exact mem_join_left hAC)
          have hXB : X ≠ B := fun h ↦ hXa (by rw [h]; exact mem_join_left hBC)
          have hj_BX : join (L := L) hXB = c := join_eq_of_mem hXB hXc (mem_join_right hAB)
          have hρB_eq : planeHarmonicReflection hBπ hbπ hBb X =
              lineHarmonicReflection (L := L) (Ne.symm hAB) X :=
            (eq_lineHarmonicReflection_iff (Ne.symm hAB) (join_comm (L := L) hAB ▸ hXc)).mpr
              (planeHarmonicReflection_isHarmonicSet hBπ hbπ hBb hXπ hXB
                (hj_BX.symm ▸ mem_join_left hAB) (mem_join_left hAC))
          rw [lineHarmonicReflection_symm hAB] at hρB_eq
          have hY_c : planeHarmonicReflection hBπ hbπ hBb X ∈ c :=
            hρB_eq ▸ lineHarmonicReflection_mem hAB hXc
          have hYA : planeHarmonicReflection hBπ hbπ hBb X ≠ A := fun h ↦ hXA (by
            have h1 := planeHarmonicReflection_involutive hBπ hbπ hBb X
            rw [h, planeHarmonicReflection_of_mem_mirror hBπ hbπ hBb (mem_join_left hAC)] at h1
            exact h1.symm)
          have hj_AY : join (L := L) hYA = c := join_eq_of_mem hYA hY_c (mem_join_left hAB)
          have hρA_Y : planeHarmonicReflection hAπ haπ hAa
              (planeHarmonicReflection hBπ hbπ hBb X) =
              lineHarmonicReflection (L := L) hAB (planeHarmonicReflection hBπ hbπ hBb X) :=
            (eq_lineHarmonicReflection_iff hAB hY_c).mpr (planeHarmonicReflection_isHarmonicSet
              hAπ haπ hAa (planeHarmonicReflection_mem_plane hBπ hbπ hBb hXπ) hYA
              (hj_AY.symm ▸ mem_join_right hAB) (mem_join_left hBC))
          rw [hρA_Y, hρB_eq, lineHarmonicReflection_involutive hAB X,
            planeHarmonicReflection_of_mem_mirror hCπ hcπ hCc hXc]
        · obtain ⟨_, _, _, _, _, _, _, _, hcomp⟩ :=
            kleinsTriangle_orbit_quadrangle hAπ hBπ hCπ hnc hXπ hXa hXb hXc
          exact hcomp
  · rw [planeHarmonicReflection_apply_of_not_mem hBπ hbπ hBb hXπ,
      planeHarmonicReflection_apply_of_not_mem hAπ haπ hAa hXπ,
      planeHarmonicReflection_apply_of_not_mem hCπ hcπ hCc hXπ]

theorem kleinsTriangle_comp_ab [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (X : P) :
    planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc)
      (planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
        (not_mem_join_AC_of_not_collinear hnc) X) =
    planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc) X :=
  kleinsTriangle_comp hAπ hBπ hCπ hnc X

theorem kleinsTriangle_comp_ba [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (X : P) :
    planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc)
      (planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
        (not_mem_join_BC_of_not_collinear hnc) X) =
    planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc) X := by
  have hnc' : ¬ Collinear (L := L) B A C := fun h ↦ hnc (collinear_perm213 h)
  exact (kleinsTriangle_comp hBπ hAπ hCπ hnc' X).trans
    (planeHarmonicReflection_mirror_congr hCπ _ _ _ _ (join_comm (L := L) _) X)

theorem kleinsTriangle_comp_bc [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (X : P) :
    planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc)
      (planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
        (not_mem_join_AB_of_not_collinear hnc) X) =
    planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc) X := by
  have hnc' : ¬ Collinear (L := L) B C A := fun h ↦ hnc (collinear_perm213 (collinear_perm132 h))
  have h := kleinsTriangle_comp hBπ hCπ hAπ hnc' X
  rwa [planeHarmonicReflection_mirror_congr hCπ _ _ _ _ (join_comm (L := L) _),
    planeHarmonicReflection_mirror_congr hBπ _ _ _ _ (join_comm (L := L) _)] at h

theorem kleinsTriangle_comp_cb [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (X : P) :
    planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc)
      (planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
        (not_mem_join_AC_of_not_collinear hnc) X) =
    planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc) X := by
  have hnc' : ¬ Collinear (L := L) B C A := fun h ↦ hnc (collinear_perm213 (collinear_perm132 h))
  have h := kleinsTriangle_comp_ba hBπ hCπ hAπ hnc' X
  rwa [planeHarmonicReflection_mirror_congr hBπ _ _ _ _ (join_comm (L := L) _),
    planeHarmonicReflection_mirror_congr hCπ _ _ _ _ (join_comm (L := L) _)] at h

theorem kleinsTriangle_comp_ca [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (X : P) :
    planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc)
      (planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
        (not_mem_join_BC_of_not_collinear hnc) X) =
    planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc) X := by
  have hnc' : ¬ Collinear (L := L) C A B := fun h ↦ hnc (collinear_perm132 (collinear_perm213 h))
  have hinner := planeHarmonicReflection_mirror_congr hAπ
    (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
    (not_mem_join_BC_of_not_collinear hnc)
    (Plane.join_mem hCπ hBπ (ne_of_not_collinear hnc').2.1)
    (not_mem_join_AC_of_not_collinear hnc') (join_comm (L := L) _) X
  have hcomp := kleinsTriangle_comp hCπ hAπ hBπ hnc' X
  have houter := planeHarmonicReflection_mirror_congr hBπ
    (Plane.join_mem hCπ hAπ (ne_of_not_collinear hnc').1)
    (not_mem_join_AB_of_not_collinear hnc')
    (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
    (not_mem_join_AC_of_not_collinear hnc) (join_comm (L := L) _) X
  rw [hinner]
  exact hcomp.trans houter

theorem kleinsTriangle_comp_ac [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) (X : P) :
    planeHarmonicReflection hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc)
      (planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
        (not_mem_join_AB_of_not_collinear hnc) X) =
    planeHarmonicReflection hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc) X := by
  have hnc' : ¬ Collinear (L := L) C A B := fun h ↦ hnc (collinear_perm132 (collinear_perm213 h))
  let Y := planeHarmonicReflection hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
    (not_mem_join_AB_of_not_collinear hnc) X
  have houterL := planeHarmonicReflection_mirror_congr hAπ
    (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
    (not_mem_join_BC_of_not_collinear hnc)
    (Plane.join_mem hCπ hBπ (ne_of_not_collinear hnc').2.1)
    (not_mem_join_AC_of_not_collinear hnc') (join_comm (L := L) _) Y
  have hcomp := kleinsTriangle_comp_ba hCπ hAπ hBπ hnc' X
  have houterR := planeHarmonicReflection_mirror_congr hBπ
    (Plane.join_mem hCπ hAπ (ne_of_not_collinear hnc').1)
    (not_mem_join_AB_of_not_collinear hnc')
    (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
    (not_mem_join_AC_of_not_collinear hnc) (join_comm (L := L) _) X
  exact houterL.trans (hcomp.trans houterR)

private lemma planeHarmonicReflectionPerm_ne_one [NonFano P L]
    {π : Plane P L} {C : P} {m : L} (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) :
    planeHarmonicReflectionPerm hCπ hmπ hCm ≠ 1 := by
  obtain ⟨M, hMm⟩ := exists_point_on_line (P := P) m
  have hCM : C ≠ M := fun h ↦ hCm (h ▸ hMm)
  obtain ⟨X, hX_join, hXC, hXM⟩ := exists_third_point_on_line (P := P) (join (L := L) hCM) C M
  have hXπ : X ∈ π := Plane.join_mem hCπ (hmπ M hMm) hCM X hX_join
  have hj_eq : join (L := L) hXC = join (L := L) hCM :=
    join_eq_of_mem hXC hX_join (mem_join_left hCM)
  have hharm := planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm hXπ hXC
    (hj_eq ▸ mem_join_right hCM) hMm
  intro h1
  exact hharm.ne_of_ne_endpoints hXC hXM (by
    rw [← planeHarmonicReflectionPerm_apply hCπ hmπ hCm ⟨X, hXπ⟩, h1]; rfl)

/-- **Klein's four-group subgroup** (`HarmonicCurves.tex`, Lemma `Lemma_KT`, lines 151–167):
the four-element subgroup `{1, ρ_{A,a}, ρ_{B,b}, ρ_{C,c}}` of `Equiv.Perm {X : P // X ∈ π}`
generated by the three vertex-side harmonic reflections of triangle `ABC`. -/
noncomputable def kleinsTriangleSubgroup [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) :
    Subgroup (Equiv.Perm {X : P // X ∈ π}) where
  carrier := {1,
    planeHarmonicReflectionPerm hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc),
    planeHarmonicReflectionPerm hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc),
    planeHarmonicReflectionPerm hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc)}
  one_mem' := Or.inl rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    let ρA := planeHarmonicReflectionPerm hAπ
      (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc)
    let ρB := planeHarmonicReflectionPerm hBπ
      (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc)
    let ρC := planeHarmonicReflectionPerm hCπ
      (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc)
    have hAA : ρA * ρA = 1 := planeHarmonicReflectionPerm_mul_self _ _ _
    have hBB : ρB * ρB = 1 := planeHarmonicReflectionPerm_mul_self _ _ _
    have hCC : ρC * ρC = 1 := planeHarmonicReflectionPerm_mul_self _ _ _
    have hAB : ρA * ρB = ρC := by
      ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
      exact kleinsTriangle_comp_ab hAπ hBπ hCπ hnc X.1
    have hBA : ρB * ρA = ρC := by
      ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
      exact kleinsTriangle_comp_ba hAπ hBπ hCπ hnc X.1
    have hBC : ρB * ρC = ρA := by
      ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
      exact kleinsTriangle_comp_bc hAπ hBπ hCπ hnc X.1
    have hCB : ρC * ρB = ρA := by
      ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
      exact kleinsTriangle_comp_cb hAπ hBπ hCπ hnc X.1
    have hCA : ρC * ρA = ρB := by
      ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
      exact kleinsTriangle_comp_ca hAπ hBπ hCπ hnc X.1
    have hAC : ρA * ρC = ρB := by
      ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
      exact kleinsTriangle_comp_ac hAπ hBπ hCπ hnc X.1
    dsimp only [ρA, ρB, ρC] at hAA hBB hCC hAB hBA hBC hCB hCA hAC
    rcases hg₁ with rfl | rfl | rfl | rfl <;> rcases hg₂ with rfl | rfl | rfl | rfl <;>
      simp [hAA, hBB, hCC, hAB, hBA, hBC, hCB, hCA, hAC]
  inv_mem' {g} hg := by
    have hsq : g * g = 1 := by
      rcases hg with rfl | rfl | rfl | rfl
      · simp
      all_goals exact planeHarmonicReflectionPerm_mul_self _ _ _
    rwa [inv_eq_of_mul_eq_one_right hsq]

lemma mem_kleinsTriangleSubgroup_iff [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C)
    (g : Equiv.Perm {X : P // X ∈ π}) :
    g ∈ kleinsTriangleSubgroup hAπ hBπ hCπ hnc ↔
      g = 1 ∨
      g = planeHarmonicReflectionPerm hAπ (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
        (not_mem_join_BC_of_not_collinear hnc) ∨
      g = planeHarmonicReflectionPerm hBπ (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
        (not_mem_join_AC_of_not_collinear hnc) ∨
      g = planeHarmonicReflectionPerm hCπ (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
        (not_mem_join_AB_of_not_collinear hnc) := by
  unfold kleinsTriangleSubgroup; rfl

/-- **Klein's Triangle Lemma** (`HarmonicCurves.tex`, Lemma `Lemma_KT`, lines 151–167):
for any triangle `ABC` in `π` with opposite sides `a, b, c`, the subgroup
`{1, ρ_{A,a}, ρ_{B,b}, ρ_{C,c}}` has cardinality `4`, every non-identity element has order `2`,
and the product of any two distinct non-identity elements equals the third. -/
theorem kleinsTriangleLemma [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) :
    let ρA := planeHarmonicReflectionPerm hAπ
      (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc)
    let ρB := planeHarmonicReflectionPerm hBπ
      (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc)
    let ρC := planeHarmonicReflectionPerm hCπ
      (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc)
    (1 ≠ ρA ∧ 1 ≠ ρB ∧ 1 ≠ ρC ∧ ρA ≠ ρB ∧ ρA ≠ ρC ∧ ρB ≠ ρC) ∧
    (∀ g ∈ kleinsTriangleSubgroup hAπ hBπ hCπ hnc, g ≠ 1 → orderOf g = 2) ∧
    (ρA * ρB = ρC ∧ ρB * ρA = ρC ∧ ρB * ρC = ρA ∧ ρC * ρB = ρA ∧ ρC * ρA = ρB ∧ ρA * ρC = ρB) := by
  intro ρA ρB ρC
  have h1A : (1 : Equiv.Perm {X : P // X ∈ π}) ≠ ρA :=
    (planeHarmonicReflectionPerm_ne_one _ _ _).symm
  have h1B : (1 : Equiv.Perm {X : P // X ∈ π}) ≠ ρB :=
    (planeHarmonicReflectionPerm_ne_one _ _ _).symm
  have h1C : (1 : Equiv.Perm {X : P // X ∈ π}) ≠ ρC :=
    (planeHarmonicReflectionPerm_ne_one _ _ _).symm
  have hAB : ρA * ρB = ρC := by
    ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
    exact kleinsTriangle_comp_ab hAπ hBπ hCπ hnc X.1
  have hBA : ρB * ρA = ρC := by
    ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
    exact kleinsTriangle_comp_ba hAπ hBπ hCπ hnc X.1
  have hBC : ρB * ρC = ρA := by
    ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
    exact kleinsTriangle_comp_bc hAπ hBπ hCπ hnc X.1
  have hCB : ρC * ρB = ρA := by
    ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
    exact kleinsTriangle_comp_cb hAπ hBπ hCπ hnc X.1
  have hCA : ρC * ρA = ρB := by
    ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
    exact kleinsTriangle_comp_ca hAπ hBπ hCπ hnc X.1
  have hAC : ρA * ρC = ρB := by
    ext X; simp only [Equiv.Perm.mul_apply, ρA, ρB, ρC, planeHarmonicReflectionPerm_apply]
    exact kleinsTriangle_comp_ac hAπ hBπ hCπ hnc X.1
  have hAB_ne : ρA ≠ ρB := fun h ↦ h1C (by rw [← hAB, h, planeHarmonicReflectionPerm_mul_self])
  have hAC_ne : ρA ≠ ρC := fun h ↦ h1B (by rw [← hAC, h, planeHarmonicReflectionPerm_mul_self])
  have hBC_ne : ρB ≠ ρC := fun h ↦ h1A (by rw [← hBC, h, planeHarmonicReflectionPerm_mul_self])
  refine ⟨⟨h1A, h1B, h1C, hAB_ne, hAC_ne, hBC_ne⟩, ?_, ⟨hAB, hBA, hBC, hCB, hCA, hAC⟩⟩
  intro g hg hg1
  rw [mem_kleinsTriangleSubgroup_iff] at hg
  have hsq : g ^ 2 = 1 := by
    rw [sq]; rcases hg with rfl | rfl | rfl | rfl
    · exact absurd rfl hg1
    all_goals exact planeHarmonicReflectionPerm_mul_self _ _ _
  exact orderOf_eq_prime hsq hg1

/-- Explicit group isomorphism `kleinsTriangleSubgroup ≃* Multiplicative (ZMod 2 × ZMod 2)`. -/
noncomputable def kleinsTriangleMulEquiv [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) :
    kleinsTriangleSubgroup hAπ hBπ hCπ hnc ≃* Multiplicative (ZMod 2 × ZMod 2) := by
  classical
  let ρA := planeHarmonicReflectionPerm hAπ
    (Plane.join_mem hBπ hCπ (ne_of_not_collinear hnc).2.2)
    (not_mem_join_BC_of_not_collinear hnc)
  let ρB := planeHarmonicReflectionPerm hBπ
    (Plane.join_mem hAπ hCπ (ne_of_not_collinear hnc).2.1)
    (not_mem_join_AC_of_not_collinear hnc)
  let ρC := planeHarmonicReflectionPerm hCπ
    (Plane.join_mem hAπ hBπ (ne_of_not_collinear hnc).1)
    (not_mem_join_AB_of_not_collinear hnc)
  obtain ⟨⟨h1A, h1B, h1C, hAB_ne, hAC_ne, hBC_ne⟩, _, ⟨hAB, hBA, hBC, hCB, hCA, hAC⟩⟩ :=
    kleinsTriangleLemma hAπ hBπ hCπ hnc
  have hmemA : ρA ∈ kleinsTriangleSubgroup hAπ hBπ hCπ hnc :=
    (mem_kleinsTriangleSubgroup_iff hAπ hBπ hCπ hnc ρA).mpr (Or.inr (Or.inl rfl))
  have hmemB : ρB ∈ kleinsTriangleSubgroup hAπ hBπ hCπ hnc :=
    (mem_kleinsTriangleSubgroup_iff hAπ hBπ hCπ hnc ρB).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hmemC : ρC ∈ kleinsTriangleSubgroup hAπ hBπ hCπ hnc :=
    (mem_kleinsTriangleSubgroup_iff hAπ hBπ hCπ hnc ρC).mpr (Or.inr (Or.inr (Or.inr rfl)))
  let f : Equiv.Perm {X : P // X ∈ π} → ZMod 2 × ZMod 2 := fun g ↦
    if g = 1 then (0, 0) else if g = ρA then (1, 0) else if g = ρB then (0, 1) else (1, 1)
  have h1A' : ρA ≠ 1 := h1A.symm
  have h1B' : ρB ≠ 1 := h1B.symm
  have h1C' : ρC ≠ 1 := h1C.symm
  have hAB_ne' : ρB ≠ ρA := hAB_ne.symm
  have hAC_ne' : ρC ≠ ρA := hAC_ne.symm
  have hBC_ne' : ρC ≠ ρB := hBC_ne.symm
  have hf1 : f 1 = (0, 0) := by simp [f]
  have hfA : f ρA = (1, 0) := by dsimp only [f]; split_ifs <;> simp_all
  have hfB : f ρB = (0, 1) := by dsimp only [f]; split_ifs <;> simp_all
  have hfC : f ρC = (1, 1) := by dsimp only [f]; split_ifs <;> simp_all
  let inv : ZMod 2 × ZMod 2 → kleinsTriangleSubgroup hAπ hBπ hCπ hnc := fun p ↦
    match p.1.val, p.2.val with
    | 0, 0 => ⟨1, one_mem _⟩
    | 0, _ => ⟨ρB, hmemB⟩
    | _, 0 => ⟨ρA, hmemA⟩
    | _, _ => ⟨ρC, hmemC⟩
  refine
    { toFun := fun g ↦ Multiplicative.ofAdd (f g.1)
      invFun := fun x ↦ inv (Multiplicative.toAdd x)
      left_inv := fun g ↦ by
        have hg : g.1 = 1 ∨ g.1 = ρA ∨ g.1 = ρB ∨ g.1 = ρC :=
          (mem_kleinsTriangleSubgroup_iff hAπ hBπ hCπ hnc g.1).mp g.2
        apply Subtype.ext
        rcases hg with h | h | h | h
        · change (inv (f g.1)).1 = g.1; rw [h, hf1]; rfl
        · change (inv (f g.1)).1 = g.1; rw [h, hfA]; rfl
        · change (inv (f g.1)).1 = g.1; rw [h, hfB]; rfl
        · change (inv (f g.1)).1 = g.1; rw [h, hfC]; rfl
      right_inv := fun x ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
        fin_cases a
        · fin_cases b
          · change Multiplicative.ofAdd (f 1) = Multiplicative.ofAdd (0, 0); rw [hf1]
          · change Multiplicative.ofAdd (f ρB) = Multiplicative.ofAdd (0, 1); rw [hfB]
        · fin_cases b
          · change Multiplicative.ofAdd (f ρA) = Multiplicative.ofAdd (1, 0); rw [hfA]
          · change Multiplicative.ofAdd (f ρC) = Multiplicative.ofAdd (1, 1); rw [hfC]
      map_mul' := fun g₁ g₂ ↦ by
        have hg₁ := (mem_kleinsTriangleSubgroup_iff hAπ hBπ hCπ hnc g₁.1).mp g₁.2
        have hg₂ := (mem_kleinsTriangleSubgroup_iff hAπ hBπ hCπ hnc g₂.1).mp g₂.2
        rw [Subgroup.coe_mul, ← ofAdd_add]; congr 1
        have hAA : ρA * ρA = 1 := planeHarmonicReflectionPerm_mul_self _ _ _
        have hBB : ρB * ρB = 1 := planeHarmonicReflectionPerm_mul_self _ _ _
        have hCC : ρC * ρC = 1 := planeHarmonicReflectionPerm_mul_self _ _ _
        have hAB' : ρA * ρB = ρC := hAB; have hBA' : ρB * ρA = ρC := hBA
        have hBC' : ρB * ρC = ρA := hBC; have hCB' : ρC * ρB = ρA := hCB
        have hCA' : ρC * ρA = ρB := hCA; have hAC' : ρA * ρC = ρB := hAC
        have h1' : g₁.1 = 1 ∨ g₁.1 = ρA ∨ g₁.1 = ρB ∨ g₁.1 = ρC := hg₁
        have h2' : g₂.1 = 1 ∨ g₂.1 = ρA ∨ g₂.1 = ρB ∨ g₂.1 = ρC := hg₂
        rcases h1' with h1 | h1 | h1 | h1 <;> rcases h2' with h2 | h2 | h2 | h2 <;>
          simp only [h1, h2, mul_one, one_mul, hAA, hBB, hCC, hAB', hBA', hBC', hCB', hCA', hAC',
            hf1, hfA, hfB, hfC, Prod.mk_add_mk] <;> rfl }

theorem kleinsTriangleSubgroup_card [NonFano P L] {π : Plane P L} {A B C : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hCπ : C ∈ π) (hnc : ¬ Collinear (L := L) A B C) :
    Nat.card (kleinsTriangleSubgroup hAπ hBπ hCπ hnc) = 4 := by
  rw [Nat.card_congr (kleinsTriangleMulEquiv hAπ hBπ hCπ hnc).toEquiv]
  change Nat.card (ZMod 2 × ZMod 2) = 4
  rw [Nat.card_prod, Nat.card_zmod 2]

end KleinsTriangleLemma

end Papers.arxiv_2410_16667
