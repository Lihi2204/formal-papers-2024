module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs
public import Papers.arxiv_2408_02517.PolygonScheme
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Smooth $\mathrm{SO}(3)$-Invariant Chart and Polynomial Invariants on Unit Rhombi

This module constructs the smooth two-parameter chart $(\theta, \varphi) \mapsto p(\theta, \varphi)$
into the unit rhombus scheme $\mathbb{E}^{P_4}/\mathcal{E}$ and moduli space
$\mathbb{E}^{P_4}/\mathrm{Isom}^+ \mathbb{E}$, defines the $\mathrm{SO}(3)$-invariant polynomial
coordinates $p \mapsto (\langle p_0, p_1 \rangle, \det(p_0, p_1, p_2))$ together with the
adjacent-edge inner product $\langle p_1, p_2 \rangle$, proves bijectivity on the full smooth-chart
domain $(0, \pi) \times (-\pi, \pi]$ (and on its product $((0, \pi) \times (-\pi, \pi])^2$),
establishes the two-chart smooth atlas covering via cyclic edge shift, computes the Jacobian
determinant on the open regular locus where $\theta_1, \theta_2 \in (0, \pi)$ and
$\cos \varphi_1, \cos \varphi_2 \ne 0$, and establishes Lebesgue null-set pullback on all of
$((0, \pi) \times (-\pi, \pi])^2 \subset \mathbb{R}^4$.

## Main declarations

* `rhombusAxisU`, `rhombusAxisV`, `rhombusAxisW`, `rhombusEdgeVec`, `rhombusChart`,
  `rhombusChartCurve`, `rhombusModuliChart`: smooth chart into unit rhombi and their moduli.
* `rhombusInv4`, `rhombusInv4_smul`, `rhombusModuliInv4`, `rhombusInv4_rhombusChart`,
  `rhombusInv4_reverse`, `rhombusAdjInner`, `rhombusAdjInner_smul`, `rhombusModuliAdjInner`,
  `rhombusAdjInner_rhombusChart`: $\mathrm{SO}(3)$-invariant polynomial coordinates and adjacent
  inner-product invariant separating $\varphi$ from $\pi - \varphi$.
* `rhombusModuliChartDomain`, `rhombusModuliChart_injOn`, `rhombusModuliChart_bijOn`,
  `rhombusPairChartDomain`, `rhombusPairOpenChartDomain`, `isOpen_rhombusPairOpenChartDomain`,
  `rhombusPairOpenChartDomain_subset`, `rhombusPairInvRegularDomain`,
  `isOpen_rhombusPairInvRegularDomain`, `rhombusPairModuliChart`, `rhombusPairModuliChart_injOn`,
  `rhombusPairModuliChart_bijOn`: full bijective parameter domains and chart bijectivity.
* `rhombusShift`, `rhombusShift_smul`, `rhombusModuliShift`, `rhombusModuliShift_mk`,
  `smooth_rhombus_mem_two_chart_atlas`: cyclic edge shift and two-chart covering of all smooth unit
  rhombus moduli.
* `rhombusPairInvMap`, `contDiff_rhombusPairInvMap`, `det_fderiv_rhombusPairInvMap_ne_zero`,
  `measure_preimage_rhombusPairInvMap_eq_zero`: local diffeomorphism property on the open regular
  locus and Lebesgue null-set pullback on the full `rhombusPairChartDomain`.

## Source correspondence

Corresponds to `dome-cobordism.tex`, Section 4 (`lines 315–338`): smooth parametrization of unit
rhombus moduli and nonvanishing Jacobian of
the invariant coordinates.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace ContDiff Topology

/-! ### 1. Smooth $\mathrm{SO}(3)$-Invariant Chart and Polynomial Invariants on Unit Rhombi -/

section RhombusChart

/-- First orthonormal diagonal-frame basis vector
$(\cos(\theta/2), \sin(\theta/2), 0) \in \mathbb{E}$ bisecting the first two rhombus edges. -/
noncomputable def rhombusAxisU (θ : ℝ) : E3 :=
  WithLp.toLp 2 ![Real.cos (θ / 2), Real.sin (θ / 2), 0]

/-- Second orthonormal diagonal-frame basis vector
$(-\sin(\theta/2), \cos(\theta/2), 0) \in \mathbb{E}$ in the plane of the first two edges. -/
noncomputable def rhombusAxisV (θ : ℝ) : E3 :=
  WithLp.toLp 2 ![-Real.sin (θ / 2), Real.cos (θ / 2), 0]

/-- Third orthonormal basis vector $(0, 0, 1) \in \mathbb{E}$ completing the diagonal frame. -/
def rhombusAxisW : E3 :=
  WithLp.toLp 2 ![0, 0, 1]

/-- The $j$-th unit edge vector of the chart rhombus parametrized by $(\theta, \varphi)$. -/
noncomputable def rhombusEdgeVec (θ φ : ℝ) (j : Fin 4) : E3 :=
  match j with
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]
  | ⟨2, _⟩ =>
      -Real.cos (θ / 2) • rhombusAxisU θ +
        (Real.sin (θ / 2) * Real.cos φ) • rhombusAxisV θ +
        (Real.sin (θ / 2) * Real.sin φ) • rhombusAxisW
  | ⟨3, _⟩ =>
      -Real.cos (θ / 2) • rhombusAxisU θ -
        (Real.sin (θ / 2) * Real.cos φ) • rhombusAxisV θ -
        (Real.sin (θ / 2) * Real.sin φ) • rhombusAxisW

private theorem inner_rhombusAxisU_self (θ : ℝ) :
    ⟪rhombusAxisU θ, rhombusAxisU θ⟫_ℝ = 1 := by
  rw [inner_eq_dotProduct]
  simp [rhombusAxisU, dotProduct, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

private theorem inner_rhombusAxisV_self (θ : ℝ) :
    ⟪rhombusAxisV θ, rhombusAxisV θ⟫_ℝ = 1 := by
  rw [inner_eq_dotProduct]
  simp [rhombusAxisV, dotProduct, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

private theorem inner_rhombusAxisW_self :
    ⟪rhombusAxisW, rhombusAxisW⟫_ℝ = 1 := by
  rw [inner_eq_dotProduct]
  simp [rhombusAxisW, dotProduct, Fin.sum_univ_three]

private theorem inner_rhombusAxisUV (θ : ℝ) :
    ⟪rhombusAxisU θ, rhombusAxisV θ⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct]
  simp [rhombusAxisU, rhombusAxisV, dotProduct, Fin.sum_univ_three]
  ring

private theorem inner_rhombusAxisUW (θ : ℝ) :
    ⟪rhombusAxisU θ, rhombusAxisW⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct]
  simp [rhombusAxisU, rhombusAxisW, dotProduct, Fin.sum_univ_three]

private theorem inner_rhombusAxisVW (θ : ℝ) :
    ⟪rhombusAxisV θ, rhombusAxisW⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct]
  simp [rhombusAxisV, rhombusAxisW, dotProduct, Fin.sum_univ_three]

/-- Smooth two-parameter chart $(\theta, \varphi) \mapsto p(\theta, \varphi)$ into the unit
rhombus scheme $\mathbb{E}^{P_4}/\mathcal{E}$, with first edge $(1, 0, 0)$, second edge
$(\cos \theta, \sin \theta, 0)$, and third/fourth edges folded by angle $\varphi$ around the
diagonal bisector. -/
noncomputable def rhombusChart (θ φ : ℝ) : PolygonScheme rhombusSamplePolygon :=
  ⟨fun j ↦ rhombusEdgeVec θ φ ⟨j.1, j.2⟩,
    ⟨fun j ↦ by
      have hn : rhombusSamplePolygon.numEdges = 4 := rfl
      rcases j with ⟨_ | _ | _ | _ | k, hk⟩
      · rw [inner_eq_dotProduct]
        simp [rhombusEdgeVec, dotProduct, Fin.sum_univ_three]
      · rw [inner_eq_dotProduct]
        simp [rhombusEdgeVec, dotProduct, Fin.sum_univ_three]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      · dsimp only [rhombusEdgeVec]
        have huu := inner_rhombusAxisU_self θ
        have hvv := inner_rhombusAxisV_self θ
        have hww := inner_rhombusAxisW_self
        have huv := inner_rhombusAxisUV θ
        have huw := inner_rhombusAxisUW θ
        have hvw := inner_rhombusAxisVW θ
        have hvu : ⟪rhombusAxisV θ, rhombusAxisU θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
        have hwu : ⟪rhombusAxisW, rhombusAxisU θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact huw
        have hwv : ⟪rhombusAxisW, rhombusAxisV θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvw
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, huu, hvv, hww, huv, huw, hvw, hvu, hwu, hwv]
        have hs1 := Real.sin_sq_add_cos_sq φ
        have hs2 := Real.sin_sq_add_cos_sq (θ / 2)
        calc _ = Real.cos (θ / 2) ^ 2 +
              Real.sin (θ / 2) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = 1 ^ 2 := by rw [hs1, mul_one]; linarith
      · dsimp only [rhombusEdgeVec]
        have huu := inner_rhombusAxisU_self θ
        have hvv := inner_rhombusAxisV_self θ
        have hww := inner_rhombusAxisW_self
        have huv := inner_rhombusAxisUV θ
        have huw := inner_rhombusAxisUW θ
        have hvw := inner_rhombusAxisVW θ
        have hvu : ⟪rhombusAxisV θ, rhombusAxisU θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
        have hwu : ⟪rhombusAxisW, rhombusAxisU θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact huw
        have hwv : ⟪rhombusAxisW, rhombusAxisV θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvw
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, huu, hvv, hww, huv, huw, hvw, hvu, hwu, hwv]
        have hs1 := Real.sin_sq_add_cos_sq φ
        have hs2 := Real.sin_sq_add_cos_sq (θ / 2)
        calc _ = Real.cos (θ / 2) ^ 2 +
              Real.sin (θ / 2) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = 1 ^ 2 := by rw [hs1, mul_one]; linarith
      · omega,
    by
      change ∑ j : Fin 4, rhombusEdgeVec θ φ j = 0
      rw [Fin.sum_univ_four]
      ext c
      have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        simpa [two_mul] using Real.cos_two_mul (θ / 2)
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [two_mul] using Real.sin_two_mul (θ / 2)
      fin_cases c <;>
        simp [rhombusEdgeVec, rhombusAxisU, rhombusAxisV, rhombusAxisW] <;>
        linarith⟩⟩

/-- Unit rhombus integral curve starting at the origin corresponding to `rhombusChart θ φ`. -/
noncomputable def rhombusChartCurve (θ φ : ℝ) : UnitRhombus :=
  (rhombusChart θ φ).toIntegralCurve 0

@[simp, grind =]
theorem rhombusChartCurve_toPolygonScheme (θ φ : ℝ) :
    (rhombusChartCurve θ φ).toPolygonScheme (by omega) = rhombusChart θ φ :=
  (rhombusChart θ φ).toIntegralCurve_toPolygonScheme 0

/-- Smooth chart into the unit rhombus moduli space
$\mathbb{E}^{P_4}/\mathrm{Isom}^+ \mathbb{E}$. -/
noncomputable def rhombusModuliChart (θ φ : ℝ) : PolygonModuli rhombusSamplePolygon :=
  polygonModuliMk (rhombusChart θ φ)

/-- The $\mathrm{SO}(3)$-invariant polynomial map $p \mapsto (\langle p_0, p_1 \rangle,
\det(p_0, p_1, p_2))$ on the unit rhombus scheme. -/
noncomputable def rhombusInv4 (p : PolygonScheme rhombusSamplePolygon) : Fin 2 → ℝ :=
  ![⟪p.1 ⟨0, by decide⟩, p.1 ⟨1, by decide⟩⟫_ℝ,
    det3 (p.1 ⟨0, by decide⟩) (p.1 ⟨1, by decide⟩) (p.1 ⟨2, by decide⟩)]

/-- `rhombusInv4` is invariant under the diagonal action of $\mathrm{SO}(3)$. -/
@[simp, grind =]
theorem rhombusInv4_smul (g : SO3) (p : PolygonScheme rhombusSamplePolygon) :
    rhombusInv4 (g • p) = rhombusInv4 p := by
  ext i
  dsimp only [rhombusInv4]
  fin_cases i
  · exact inner_so3Act g (p.1 ⟨0, by decide⟩) (p.1 ⟨1, by decide⟩)
  · exact det3_so3Act g (p.1 ⟨0, by decide⟩) (p.1 ⟨1, by decide⟩) (p.1 ⟨2, by decide⟩)

/-- Induced invariant map on the unit rhombus moduli space `PolygonModuli rhombusSamplePolygon`. -/
noncomputable def rhombusModuliInv4 : PolygonModuli rhombusSamplePolygon → Fin 2 → ℝ :=
  Quotient.lift rhombusInv4 fun _ _ ⟨g, hg⟩ ↦ hg ▸ rhombusInv4_smul g _

@[simp, grind =]
theorem rhombusModuliInv4_mk (p : PolygonScheme rhombusSamplePolygon) :
    rhombusModuliInv4 (polygonModuliMk p) = rhombusInv4 p := rfl

/-- Explicit trigonometric evaluation of `rhombusInv4` on `rhombusChart θ φ`. -/
theorem rhombusInv4_rhombusChart (θ φ : ℝ) :
    rhombusInv4 (rhombusChart θ φ) =
      ![Real.cos θ, Real.sin θ * Real.sin (θ / 2) * Real.sin φ] := by
  have h0 : rhombusInv4 (rhombusChart θ φ) 0 = Real.cos θ := by
    change ⟪rhombusEdgeVec θ φ 0, rhombusEdgeVec θ φ 1⟫_ℝ = Real.cos θ
    rw [inner_eq_dotProduct]
    simp [rhombusEdgeVec, dotProduct, Fin.sum_univ_three]
  have h1 : rhombusInv4 (rhombusChart θ φ) 1 =
      Real.sin θ * Real.sin (θ / 2) * Real.sin φ := by
    change det3 (rhombusEdgeVec θ φ 0) (rhombusEdgeVec θ φ 1) (rhombusEdgeVec θ φ 2) =
      Real.sin θ * Real.sin (θ / 2) * Real.sin φ
    rw [det3_eq_inner_cross3, inner_eq_dotProduct, cross3_ofLp]
    simp [rhombusEdgeVec, rhombusAxisU, rhombusAxisV, rhombusAxisW, crossProduct,
      dotProduct, Fin.sum_univ_three]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Orientation reversal of a unit rhombus preserves the first invariant $\langle p_0, p_1 \rangle$
and negates the scalar triple product $\det(p_0, p_1, p_2)$. -/
theorem rhombusInv4_reverse (γ : UnitRhombus) :
    rhombusInv4 ((γ.reverse).toPolygonScheme (by omega)) =
      ![rhombusInv4 (γ.toPolygonScheme (by omega)) 0,
        -(rhombusInv4 (γ.toPolygonScheme (by omega)) 1)] := by
  let p := γ.toPolygonScheme (by omega)
  let q := (γ.reverse).toPolygonScheme (by omega)
  let i0 : Fin rhombusSamplePolygon.numEdges := ⟨0, by decide⟩
  let i1 : Fin rhombusSamplePolygon.numEdges := ⟨1, by decide⟩
  let i2 : Fin rhombusSamplePolygon.numEdges := ⟨2, by decide⟩
  let i3 : Fin rhombusSamplePolygon.numEdges := ⟨3, by decide⟩
  have hlen : ∀ j : Fin rhombusSamplePolygon.numEdges,
      (unitSamplePolygon 4 (by omega)).len j = 1 := fun _ ↦ rfl
  have hq0 : q.1 i0 = -p.1 i3 := by
    change γ.reverse.edgeVec 0 = -γ.edgeVec 3
    simp only [IntegralCurve.edgeVec_def, IntegralCurve.reverse_vertex]
    change γ.vertex 3 - γ.vertex 0 = -(γ.vertex 0 - γ.vertex 3)
    abel
  have hq1 : q.1 i1 = -p.1 i2 := by
    change γ.reverse.edgeVec 1 = -γ.edgeVec 2
    simp only [IntegralCurve.edgeVec_def, IntegralCurve.reverse_vertex]
    change γ.vertex 2 - γ.vertex 3 = -(γ.vertex 3 - γ.vertex 2)
    abel
  have hq2 : q.1 i2 = -p.1 i1 := by
    change γ.reverse.edgeVec 2 = -γ.edgeVec 1
    simp only [IntegralCurve.edgeVec_def, IntegralCurve.reverse_vertex]
    change γ.vertex 1 - γ.vertex 2 = -(γ.vertex 2 - γ.vertex 1)
    abel
  have hsum : p.1 i0 + p.1 i1 + p.1 i2 + p.1 i3 = 0 := by
    have hs : ∑ j : Fin 4, p.1 ⟨j.1, j.2⟩ = 0 := p.2.2
    rw [Fin.sum_univ_four] at hs
    simpa [i0, i1, i2, i3, add_assoc] using hs
  ext i
  fin_cases i
  · dsimp only [rhombusInv4, Matrix.cons_val_zero]
    change ⟪q.1 i0, q.1 i1⟫_ℝ = ⟪p.1 i0, p.1 i1⟫_ℝ
    rw [hq0, hq1, inner_neg_left, inner_neg_right, neg_neg]
    have h01_eq : p.1 i2 + p.1 i3 = -(p.1 i0 + p.1 i1) := by
      rw [eq_neg_iff_add_eq_zero]
      calc (p.1 i2 + p.1 i3) + (p.1 i0 + p.1 i1) =
            p.1 i0 + p.1 i1 + p.1 i2 + p.1 i3 := by abel
        _ = 0 := hsum
    have hnorm := congrArg (fun x : E3 ↦ ⟪x, x⟫_ℝ) h01_eq
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      p.2.1 i0, p.2.1 i1, p.2.1 i2, p.2.1 i3, hlen] at hnorm
    have hc1 : ⟪p.1 i3, p.1 i2⟫_ℝ = ⟪p.1 i2, p.1 i3⟫_ℝ := real_inner_comm _ _
    have hc2 : ⟪p.1 i1, p.1 i0⟫_ℝ = ⟪p.1 i0, p.1 i1⟫_ℝ := real_inner_comm _ _
    linarith
  · dsimp only [rhombusInv4, Matrix.cons_val_one, Matrix.cons_val_zero]
    change det3 (q.1 i0) (q.1 i1) (q.1 i2) = -det3 (p.1 i0) (p.1 i1) (p.1 i2)
    have hp3 : p.1 i3 = -(p.1 i0 + p.1 i1 + p.1 i2) := eq_neg_of_add_eq_zero_right hsum
    rw [hq0, hq1, hq2, hp3, neg_neg]
    have hneg : ∀ u v w : E3, det3 u (-v) (-w) = det3 u v w := fun u v w ↦ by
      rw [← neg_one_smul ℝ v, ← neg_one_smul ℝ w, det3_smul_mid, det3_smul_right]
      ring
    rw [hneg, det3_add_left, det3_add_left]
    have hz1 : det3 (p.1 i1) (p.1 i2) (p.1 i1) = 0 := by
      rw [det3_cycle, det3_eq_inner_cross3, cross3_self, inner_zero_left]
    have hz2 : det3 (p.1 i2) (p.1 i2) (p.1 i1) = 0 := by
      rw [det3_eq_inner_cross3, cross3_self, inner_zero_left]
    rw [hz1, hz2, add_zero, add_zero, det3_swap₂₃]

/-- The $\mathrm{SO}(3)$-invariant inner product $\langle p_1, p_2 \rangle$ between the second and
third edges of a unit rhombus, separating $\varphi$ from $\pi - \varphi$ on $(-\pi, \pi]$. -/
noncomputable def rhombusAdjInner (p : PolygonScheme rhombusSamplePolygon) : ℝ :=
  ⟪p.1 ⟨1, by decide⟩, p.1 ⟨2, by decide⟩⟫_ℝ

/-- `rhombusAdjInner` is invariant under the diagonal action of $\mathrm{SO}(3)$. -/
@[simp, grind =]
theorem rhombusAdjInner_smul (g : SO3) (p : PolygonScheme rhombusSamplePolygon) :
    rhombusAdjInner (g • p) = rhombusAdjInner p :=
  inner_so3Act g (p.1 ⟨1, by decide⟩) (p.1 ⟨2, by decide⟩)

/-- Induced adjacent-edge inner-product invariant on `PolygonModuli rhombusSamplePolygon`. -/
noncomputable def rhombusModuliAdjInner : PolygonModuli rhombusSamplePolygon → ℝ :=
  Quotient.lift rhombusAdjInner fun _ _ ⟨g, hg⟩ ↦ hg ▸ rhombusAdjInner_smul g _

@[simp, grind =]
theorem rhombusModuliAdjInner_mk (p : PolygonScheme rhombusSamplePolygon) :
    rhombusModuliAdjInner (polygonModuliMk p) = rhombusAdjInner p := rfl

/-- Explicit trigonometric evaluation of `rhombusAdjInner` on `rhombusChart θ φ`. -/
theorem rhombusAdjInner_rhombusChart (θ φ : ℝ) :
    rhombusAdjInner (rhombusChart θ φ) =
      -(Real.cos (θ / 2)) ^ 2 + (Real.sin (θ / 2)) ^ 2 * Real.cos φ := by
  change ⟪rhombusEdgeVec θ φ 1, rhombusEdgeVec θ φ 2⟫_ℝ = _
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (θ / 2)
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hs : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ / 2)
  have h1u : ⟪rhombusEdgeVec θ φ 1, rhombusAxisU θ⟫_ℝ = Real.cos (θ / 2) := by
    rw [inner_eq_dotProduct]
    simp only [rhombusEdgeVec, rhombusAxisU, dotProduct, Fin.sum_univ_three,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero]
    rw [hcos, hsin]
    linear_combination 2 * Real.cos (θ / 2) * hs
  have h1v : ⟪rhombusEdgeVec θ φ 1, rhombusAxisV θ⟫_ℝ = Real.sin (θ / 2) := by
    rw [inner_eq_dotProduct]
    simp only [rhombusEdgeVec, rhombusAxisV, dotProduct, Fin.sum_univ_three,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero]
    rw [hcos, hsin]
    ring
  have h1w : ⟪rhombusEdgeVec θ φ 1, rhombusAxisW⟫_ℝ = 0 := by
    rw [inner_eq_dotProduct]
    simp [rhombusEdgeVec, rhombusAxisW, dotProduct, Fin.sum_univ_three]
  have h2 : rhombusEdgeVec θ φ 2 =
      -Real.cos (θ / 2) • rhombusAxisU θ +
        (Real.sin (θ / 2) * Real.cos φ) • rhombusAxisV θ +
        (Real.sin (θ / 2) * Real.sin φ) • rhombusAxisW := rfl
  rw [h2]
  simp only [inner_add_right, inner_smul_right, h1u, h1v, h1w]
  ring

/-- Full smooth-chart parameter rectangle $(0, \pi) \times (-\pi, \pi]$ on which
`rhombusModuliChart` is a bijection onto the locus $|\langle p_0, p_1 \rangle| < 1$. -/
noncomputable def rhombusModuliChartDomain : Set (ℝ × ℝ) :=
  Set.Ioo 0 Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi

/-- `rhombusModuliChart` is injective on `rhombusModuliChartDomain`. -/
theorem rhombusModuliChart_injOn :
    Set.InjOn (fun x : ℝ × ℝ ↦ rhombusModuliChart x.1 x.2) rhombusModuliChartDomain := by
  rintro ⟨θ₁, φ₁⟩ h₁ ⟨θ₂, φ₂⟩ h₂ heq
  have hinv := congrArg rhombusModuliInv4 heq
  simp only [rhombusModuliChart, rhombusModuliInv4_mk, rhombusInv4_rhombusChart] at hinv
  have hcos : Real.cos θ₁ = Real.cos θ₂ := congrFun hinv 0
  have hθ : θ₁ = θ₂ :=
    Real.injOn_cos (Set.Ioo_subset_Icc_self h₁.1) (Set.Ioo_subset_Icc_self h₂.1) hcos
  subst hθ
  have hsin_prod : Real.sin θ₁ * Real.sin (θ₁ / 2) * Real.sin φ₁ =
      Real.sin θ₁ * Real.sin (θ₁ / 2) * Real.sin φ₂ := congrFun hinv 1
  have hs1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h₁.1.1 h₁.1.2
  have hs2 : 0 < Real.sin (θ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [h₁.1.1]) (by linarith [h₁.1.2, Real.pi_pos])
  have hsin_φ : Real.sin φ₁ = Real.sin φ₂ :=
    mul_left_cancel₀ (mul_ne_zero hs1.ne' hs2.ne') hsin_prod
  have hadj := congrArg rhombusModuliAdjInner heq
  simp only [rhombusModuliChart, rhombusModuliAdjInner_mk, rhombusAdjInner_rhombusChart] at hadj
  have hcos_φ : Real.cos φ₁ = Real.cos φ₂ := by
    have hsq : Real.sin (θ₁ / 2) ^ 2 * Real.cos φ₁ = Real.sin (θ₁ / 2) ^ 2 * Real.cos φ₂ := by
      linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hs2.ne') hsq
  have hφ : φ₁ = φ₂ := by
    rcases le_or_gt 0 φ₁ with hφ₁ | hφ₁ <;> rcases le_or_gt 0 φ₂ with hφ₂ | hφ₂
    · exact Real.injOn_cos ⟨hφ₁, h₁.2.2⟩ ⟨hφ₂, h₂.2.2⟩ hcos_φ
    · exfalso
      have hs_nonneg : 0 ≤ Real.sin φ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hφ₁ h₁.2.2
      have hs_neg : Real.sin φ₂ < 0 := by
        have hp : 0 < Real.sin (-φ₂) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h₂.2.1])
        rw [Real.sin_neg] at hp
        linarith
      linarith
    · exfalso
      have hs_nonneg : 0 ≤ Real.sin φ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hφ₂ h₂.2.2
      have hs_neg : Real.sin φ₁ < 0 := by
        have hp : 0 < Real.sin (-φ₁) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h₁.2.1])
        rw [Real.sin_neg] at hp
        linarith
      linarith
    · have hneg : -φ₁ = -φ₂ := Real.injOn_cos ⟨by linarith, by linarith [h₁.2.1]⟩
        ⟨by linarith, by linarith [h₂.2.1]⟩ (by rw [Real.cos_neg, Real.cos_neg, hcos_φ])
      linarith
  exact Prod.ext rfl hφ

private theorem eq_sum_rhombusAxis (θ : ℝ) (x : E3) :
    x = ⟪x, rhombusAxisU θ⟫_ℝ • rhombusAxisU θ +
      ⟪x, rhombusAxisV θ⟫_ℝ • rhombusAxisV θ +
      ⟪x, rhombusAxisW⟫_ℝ • rhombusAxisW := by
  ext i
  have hs := Real.sin_sq_add_cos_sq (θ / 2)
  fin_cases i
  · simp [inner_eq_dotProduct, rhombusAxisU, rhombusAxisV, rhombusAxisW,
      dotProduct, Fin.sum_univ_three]
    linear_combination -x.ofLp 0 * hs
  · simp [inner_eq_dotProduct, rhombusAxisU, rhombusAxisV, rhombusAxisW,
      dotProduct, Fin.sum_univ_three]
    linear_combination -x.ofLp 1 * hs
  · simp [inner_eq_dotProduct, rhombusAxisU, rhombusAxisV, rhombusAxisW,
      dotProduct, Fin.sum_univ_three]

private theorem inner_self_eq_rhombusAxis_sq (θ : ℝ) (x : E3) :
    ⟪x, x⟫_ℝ = ⟪x, rhombusAxisU θ⟫_ℝ ^ 2 +
      ⟪x, rhombusAxisV θ⟫_ℝ ^ 2 + ⟪x, rhombusAxisW⟫_ℝ ^ 2 := by
  conv_lhs => rw [eq_sum_rhombusAxis θ x]
  have huu := inner_rhombusAxisU_self θ
  have hvv := inner_rhombusAxisV_self θ
  have hww := inner_rhombusAxisW_self
  have huv := inner_rhombusAxisUV θ
  have huw := inner_rhombusAxisUW θ
  have hvw := inner_rhombusAxisVW θ
  have hvu : ⟪rhombusAxisV θ, rhombusAxisU θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
  have hwu : ⟪rhombusAxisW, rhombusAxisU θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact huw
  have hwv : ⟪rhombusAxisW, rhombusAxisV θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvw
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, huu, hvv, hww, huv, huw, hvw, hvu, hwu, hwv]
  ring

private theorem exists_so3_align_first_two (p : PolygonScheme rhombusSamplePolygon)
    (hp : |rhombusInv4 p 0| < 1) :
    ∃ g : SO3,
      (g • p).1 ⟨0, by decide⟩ = WithLp.toLp 2 ![1, 0, 0] ∧
      (g • p).1 ⟨1, by decide⟩ =
        WithLp.toLp 2 ![Real.cos (Real.arccos (rhombusInv4 p 0)),
          Real.sin (Real.arccos (rhombusInv4 p 0)), 0] := by
  let p0 : E3 := p.1 ⟨0, by decide⟩
  let p1 : E3 := p.1 ⟨1, by decide⟩
  let θ : ℝ := Real.arccos (rhombusInv4 p 0)
  have hp0 : ⟪p0, p0⟫_ℝ = 1 :=
    (p.2.1 ⟨0, by decide⟩).trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have hp1 : ⟪p1, p1⟫_ℝ = 1 :=
    (p.2.1 ⟨1, by decide⟩).trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have hcos_θ : Real.cos θ = ⟪p0, p1⟫_ℝ :=
    Real.cos_arccos (by linarith [(abs_lt.mp hp).1]) (by linarith [(abs_lt.mp hp).2])
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hp).2
  have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp hp).1
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  let b0 : E3 := p0
  let b1 : E3 := (Real.sin θ)⁻¹ • (p1 - Real.cos θ • p0)
  let b2 : E3 := cross3 b0 b1
  have hb0 : ⟪b0, b0⟫_ℝ = 1 := hp0
  have hb01 : ⟪b0, b1⟫_ℝ = 0 := by
    simp only [b0, b1, inner_smul_right, inner_sub_right, hp0, ← hcos_θ]
    ring
  have h01 : ⟪p0, p1⟫_ℝ = Real.cos θ := hcos_θ.symm
  have h10 : ⟪p1, p0⟫_ℝ = Real.cos θ := by rw [real_inner_comm, h01]
  have hb1 : ⟪b1, b1⟫_ℝ = 1 := by
    simp only [b1, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_sub_left, inner_sub_right, hp0, hp1, h01, h10]
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hsin_ne]
    nlinarith [hsc]
  have hb02 : ⟪b0, b2⟫_ℝ = 0 := inner_cross3_left b0 b1
  have hb12 : ⟪b1, b2⟫_ℝ = 0 := inner_cross3_right b0 b1
  have hb2 : ⟪b2, b2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_cross3_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hb0, hb1, hb01]
    ring
  let frame : Fin 3 → E3 := fun c ↦ match c with
    | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun r c ↦ (frame c).ofLp r
  have horth : M.transpose * M = 1 := by
    ext i j
    have hij : (M.transpose * M) i j = ⟪frame i, frame j⟫_ℝ := by
      rw [Matrix.mul_apply, inner_eq_dotProduct, dotProduct]
      rfl
    rw [hij, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> dsimp only [frame]
    · rw [hb0]; simp
    · rw [hb01]; simp
    · rw [hb02]; simp
    · rw [real_inner_comm, hb01]; simp
    · rw [hb1]; simp
    · rw [hb12]; simp
    · rw [real_inner_comm, hb02]; simp
    · rw [real_inner_comm, hb12]; simp
    · rw [hb2]; simp
  have hdet : M.det = 1 := by
    have hM_tr : M = (Matrix.of ![b0.ofLp, b1.ofLp, b2.ofLp]).transpose := by
      ext r c; fin_cases c <;> rfl
    rw [hM_tr, Matrix.det_transpose, ← det3_def, det3_eq_inner_cross3]
    exact hb2
  let h : SO3 := ⟨M, Matrix.mem_unitaryGroup_iff'.mpr horth, hdet⟩
  have hact : ∀ x : E3,
      so3Act h x = x.ofLp 0 • b0 + x.ofLp 1 • b1 + x.ofLp 2 • b2 := fun x ↦ by
    ext r
    simp [so3Act_ofLp, h, M, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have h0 : so3Act h (WithLp.toLp 2 ![1, 0, 0]) = p0 := by
    rw [hact]
    simp [b0]
  have h1 : so3Act h (WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]) = p1 := by
    rw [hact]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, add_zero, b0, b1, smul_smul, mul_inv_cancel₀ hsin_ne, one_smul]
    abel
  refine ⟨h⁻¹, ?_, ?_⟩
  · change so3Act h⁻¹ p0 = WithLp.toLp 2 ![1, 0, 0]
    rw [← h0, ← so3Act_mul, inv_mul_cancel, so3Act_one]
  · change so3Act h⁻¹ p1 = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]
    rw [← h1, ← so3Act_mul, inv_mul_cancel, so3Act_one]

/-- `rhombusModuliChart` restricts to a bijection from `rhombusModuliChartDomain` onto the smooth
chart locus $\{m \mid |\langle p_0, p_1 \rangle| < 1\}$ in `PolygonModuli rhombusSamplePolygon`. -/
theorem rhombusModuliChart_bijOn :
    Set.BijOn (fun x : ℝ × ℝ ↦ rhombusModuliChart x.1 x.2) rhombusModuliChartDomain
      {m : PolygonModuli rhombusSamplePolygon | |rhombusModuliInv4 m 0| < 1} := by
  refine ⟨?_, rhombusModuliChart_injOn, ?_⟩
  · rintro ⟨θ, φ⟩ ⟨hθ, _⟩
    change |rhombusModuliInv4 (rhombusModuliChart θ φ) 0| < 1
    rw [rhombusModuliChart, rhombusModuliInv4_mk, rhombusInv4_rhombusChart]
    change |Real.cos θ| < 1
    rw [abs_lt]
    exact ⟨by simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2,
      by simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1⟩
  · intro m hm
    induction m using Quotient.inductionOn with | _ p =>
    have hp : |rhombusInv4 p 0| < 1 := hm
    let θ : ℝ := Real.arccos (rhombusInv4 p 0)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hp).2
    have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp hp).1
    obtain ⟨g, hg0, hg1⟩ := exists_so3_align_first_two p hp
    change (g • p).1 ⟨1, by decide⟩ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] at hg1
    let q : PolygonScheme rhombusSamplePolygon := g • p
    have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (θ / 2)
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (θ / 2)
    have hq01 : q.1 ⟨0, by decide⟩ + q.1 ⟨1, by decide⟩ =
        (2 * Real.cos (θ / 2)) • rhombusAxisU θ := by
      change (g • p).1 ⟨0, by decide⟩ + (g • p).1 ⟨1, by decide⟩ = _
      rw [hg0, hg1]
      ext k
      fin_cases k
      · simp [rhombusAxisU, hcos2]; ring
      · simp [rhombusAxisU, hsin2]; ring
      · simp [rhombusAxisU]
    have hsum : q.1 ⟨0, by decide⟩ + q.1 ⟨1, by decide⟩ +
        q.1 ⟨2, by decide⟩ + q.1 ⟨3, by decide⟩ = 0 := by
      have hs : ∑ j : Fin 4, q.1 ⟨j.1, j.2⟩ = 0 := q.2.2
      rw [Fin.sum_univ_four] at hs
      simpa [add_assoc] using hs
    have hq23 : q.1 ⟨2, by decide⟩ + q.1 ⟨3, by decide⟩ =
        -(2 * Real.cos (θ / 2)) • rhombusAxisU θ := by
      have hneg : q.1 ⟨2, by decide⟩ + q.1 ⟨3, by decide⟩ =
          -(q.1 ⟨0, by decide⟩ + q.1 ⟨1, by decide⟩) := by
        apply eq_neg_of_add_eq_zero_left
        calc (q.1 ⟨2, by decide⟩ + q.1 ⟨3, by decide⟩) +
              (q.1 ⟨0, by decide⟩ + q.1 ⟨1, by decide⟩) =
              q.1 ⟨0, by decide⟩ + q.1 ⟨1, by decide⟩ +
              q.1 ⟨2, by decide⟩ + q.1 ⟨3, by decide⟩ := by abel
          _ = 0 := hsum
      rw [hneg, hq01, ← neg_smul]
    let a : ℝ := ⟪q.1 ⟨2, by decide⟩, rhombusAxisU θ⟫_ℝ
    let b : ℝ := ⟪q.1 ⟨2, by decide⟩, rhombusAxisV θ⟫_ℝ
    let c : ℝ := ⟪q.1 ⟨2, by decide⟩, rhombusAxisW⟫_ℝ
    let a' : ℝ := ⟪q.1 ⟨3, by decide⟩, rhombusAxisU θ⟫_ℝ
    let b' : ℝ := ⟪q.1 ⟨3, by decide⟩, rhombusAxisV θ⟫_ℝ
    let c' : ℝ := ⟪q.1 ⟨3, by decide⟩, rhombusAxisW⟫_ℝ
    have ha_sum : a + a' = -(2 * Real.cos (θ / 2)) := by
      have h := congrArg (fun x : E3 ↦ ⟪x, rhombusAxisU θ⟫_ℝ) hq23
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        inner_rhombusAxisU_self, mul_one] at h
      exact h
    have hb_sum : b + b' = 0 := by
      have h := congrArg (fun x : E3 ↦ ⟪x, rhombusAxisV θ⟫_ℝ) hq23
      simpa [b, b', inner_add_left, inner_smul_left, inner_rhombusAxisUV] using h
    have hc_sum : c + c' = 0 := by
      have h := congrArg (fun x : E3 ↦ ⟪x, rhombusAxisW⟫_ℝ) hq23
      simpa [c, c', inner_add_left, inner_smul_left, inner_rhombusAxisUW] using h
    have hnorm2 : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
      rw [← inner_self_eq_rhombusAxis_sq θ (q.1 ⟨2, by decide⟩)]
      exact (q.2.1 ⟨2, by decide⟩).trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
    have hnorm3 : a' ^ 2 + b' ^ 2 + c' ^ 2 = 1 := by
      rw [← inner_self_eq_rhombusAxis_sq θ (q.1 ⟨3, by decide⟩)]
      exact (q.2.1 ⟨3, by decide⟩).trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
    have hcos_half : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_pos, Real.pi_pos], by linarith [hθ_lt]⟩
    have hb'_eq : b' = -b := by linarith
    have hc'_eq : c' = -c := by linarith
    have ha_sq : (a - a') * (a + a') = 0 := by
      rw [hb'_eq, hc'_eq] at hnorm3
      nlinarith
    have ha_eq_a' : a = a' := by
      rcases mul_eq_zero.mp ha_sq with h | h
      · linarith
      · linarith [hcos_half, ha_sum]
    have ha_eq : a = -Real.cos (θ / 2) := by linarith
    have ha'_eq : a' = -Real.cos (θ / 2) := by linarith
    have hbc_sq : b ^ 2 + c ^ 2 = Real.sin (θ / 2) ^ 2 := by
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [ha_eq] at hnorm2
      nlinarith
    let s : ℝ := Real.sin (θ / 2)
    have hs_pos : 0 < s :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_pos]) (by linarith [hθ_lt, Real.pi_pos])
    have hs_ne : s ≠ 0 := hs_pos.ne'
    let z : ℂ := ⟨b / s, c / s⟩
    have hznorm_sq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (b / s) * (b / s) + (c / s) * (c / s) = 1
      field_simp [hs_ne]
      nlinarith [hbc_sq]
    have hznorm : ‖z‖ = 1 :=
      (sq_eq_one_iff.mp hznorm_sq).resolve_right (by linarith [norm_nonneg z])
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hznorm]; exact one_ne_zero)
    let φ : ℝ := Complex.arg z
    have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
    have hcos_φ : Real.cos φ = b / s := by
      have h := Complex.cos_arg hz_ne
      rw [hznorm, div_one] at h
      exact h
    have hsin_φ : Real.sin φ = c / s := by
      have h := Complex.sin_arg z
      rw [hznorm, div_one] at h
      exact h
    have hb_eq : b = s * Real.cos φ := by
      rw [hcos_φ]
      field_simp [hs_ne]
    have hc_eq : c = s * Real.sin φ := by
      rw [hsin_φ]
      field_simp [hs_ne]
    have hq_eq : rhombusChart θ φ = q := by
      refine PolygonScheme.ext fun j ↦ ?_
      rcases j with ⟨_ | _ | _ | _ | k, hk⟩
      · exact hg0.symm
      · exact hg1.symm
      · rw [eq_sum_rhombusAxis θ (q.1 ⟨2, by decide⟩)]
        change -Real.cos (θ / 2) • rhombusAxisU θ +
            (s * Real.cos φ) • rhombusAxisV θ + (s * Real.sin φ) • rhombusAxisW =
          a • rhombusAxisU θ + b • rhombusAxisV θ + c • rhombusAxisW
        rw [ha_eq, hb_eq, hc_eq]
      · rw [eq_sum_rhombusAxis θ (q.1 ⟨3, by decide⟩)]
        change -Real.cos (θ / 2) • rhombusAxisU θ -
            (s * Real.cos φ) • rhombusAxisV θ - (s * Real.sin φ) • rhombusAxisW =
          a' • rhombusAxisU θ + b' • rhombusAxisV θ + c' • rhombusAxisW
        rw [ha'_eq, hb'_eq, hc'_eq, hb_eq, hc_eq]
        simp only [neg_smul, sub_eq_add_neg]
      · change k + 4 < 4 at hk
        omega
    refine ⟨(θ, φ), ⟨⟨hθ_pos, hθ_lt⟩, hφ_mem⟩, ?_⟩
    change rhombusModuliChart θ φ = polygonModuliMk p
    rw [rhombusModuliChart, hq_eq, polygonModuliMk_smul]

/-- Full bijective product parameter domain $((0, \pi) \times (-\pi, \pi])^2 \subset \mathbb{R}^4$.
-/
noncomputable def rhombusPairChartDomain : Set (Fin 4 → ℝ) :=
  {x | x 0 ∈ Set.Ioo 0 Real.pi ∧ x 1 ∈ Set.Ioc (-Real.pi) Real.pi ∧
    x 2 ∈ Set.Ioo 0 Real.pi ∧ x 3 ∈ Set.Ioc (-Real.pi) Real.pi}

/-- Open dense full-measure subset $((0, \pi) \times (-\pi, \pi))^2 \subset \mathbb{R}^4$ of
`rhombusPairChartDomain`. -/
noncomputable def rhombusPairOpenChartDomain : Set (Fin 4 → ℝ) :=
  {x | x 0 ∈ Set.Ioo 0 Real.pi ∧ x 1 ∈ Set.Ioo (-Real.pi) Real.pi ∧
    x 2 ∈ Set.Ioo 0 Real.pi ∧ x 3 ∈ Set.Ioo (-Real.pi) Real.pi}

/-- `rhombusPairOpenChartDomain` is an open subset of $\mathbb{R}^4$. -/
theorem isOpen_rhombusPairOpenChartDomain : IsOpen rhombusPairOpenChartDomain := by
  have hp0 : Continuous (fun x : Fin 4 → ℝ ↦ x 0) := continuous_apply 0
  have hp1 : Continuous (fun x : Fin 4 → ℝ ↦ x 1) := continuous_apply 1
  have hp2 : Continuous (fun x : Fin 4 → ℝ ↦ x 2) := continuous_apply 2
  have hp3 : Continuous (fun x : Fin 4 → ℝ ↦ x 3) := continuous_apply 3
  have h0 : IsOpen {x : Fin 4 → ℝ | x 0 ∈ Set.Ioo (0 : ℝ) Real.pi} :=
    isOpen_Ioo.preimage hp0
  have h1 : IsOpen {x : Fin 4 → ℝ | x 1 ∈ Set.Ioo (-Real.pi) Real.pi} :=
    isOpen_Ioo.preimage hp1
  have h2 : IsOpen {x : Fin 4 → ℝ | x 2 ∈ Set.Ioo (0 : ℝ) Real.pi} :=
    isOpen_Ioo.preimage hp2
  have h3 : IsOpen {x : Fin 4 → ℝ | x 3 ∈ Set.Ioo (-Real.pi) Real.pi} :=
    isOpen_Ioo.preimage hp3
  exact h0.inter (h1.inter (h2.inter h3))

/-- `rhombusPairOpenChartDomain` is contained in `rhombusPairChartDomain`. -/
theorem rhombusPairOpenChartDomain_subset :
    rhombusPairOpenChartDomain ⊆ rhombusPairChartDomain := fun _ hx ↦
  ⟨hx.1, Set.Ioo_subset_Ioc_self hx.2.1, hx.2.2.1, Set.Ioo_subset_Ioc_self hx.2.2.2⟩

/-- Open Jacobian-regular domain where $\theta_1, \theta_2 \in (0, \pi)$ and
$\cos \varphi_1 \ne 0$, $\cos \varphi_2 \ne 0$. -/
noncomputable def rhombusPairInvRegularDomain : Set (Fin 4 → ℝ) :=
  {x | x 0 ∈ Set.Ioo 0 Real.pi ∧ Real.cos (x 1) ≠ 0 ∧
    x 2 ∈ Set.Ioo 0 Real.pi ∧ Real.cos (x 3) ≠ 0}

/-- `rhombusPairInvRegularDomain` is an open subset of $\mathbb{R}^4$. -/
theorem isOpen_rhombusPairInvRegularDomain : IsOpen rhombusPairInvRegularDomain := by
  have hp0 : Continuous (fun x : Fin 4 → ℝ ↦ x 0) := continuous_apply 0
  have hp1 : Continuous (fun x : Fin 4 → ℝ ↦ Real.cos (x 1)) :=
    Real.continuous_cos.comp (continuous_apply 1)
  have hp2 : Continuous (fun x : Fin 4 → ℝ ↦ x 2) := continuous_apply 2
  have hp3 : Continuous (fun x : Fin 4 → ℝ ↦ Real.cos (x 3)) :=
    Real.continuous_cos.comp (continuous_apply 3)
  have h0 : IsOpen {x : Fin 4 → ℝ | x 0 ∈ Set.Ioo (0 : ℝ) Real.pi} :=
    isOpen_Ioo.preimage hp0
  have h1 : IsOpen {x : Fin 4 → ℝ | Real.cos (x 1) ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage hp1
  have h2 : IsOpen {x : Fin 4 → ℝ | x 2 ∈ Set.Ioo (0 : ℝ) Real.pi} :=
    isOpen_Ioo.preimage hp2
  have h3 : IsOpen {x : Fin 4 → ℝ | Real.cos (x 3) ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage hp3
  exact h0.inter (h1.inter (h2.inter h3))

/-- Smooth chart from $\mathbb{R}^4$ into pairs of unit rhombus moduli. -/
noncomputable def rhombusPairModuliChart (x : Fin 4 → ℝ) :
    PolygonModuli rhombusSamplePolygon × PolygonModuli rhombusSamplePolygon :=
  (rhombusModuliChart (x 0) (x 1), rhombusModuliChart (x 2) (x 3))

/-- `rhombusPairModuliChart` is injective on `rhombusPairChartDomain`. -/
theorem rhombusPairModuliChart_injOn :
    Set.InjOn rhombusPairModuliChart rhombusPairChartDomain := by
  intro x hx y hy hxy
  have h1 := rhombusModuliChart_injOn (x₁ := (x 0, x 1)) ⟨hx.1, hx.2.1⟩
    (x₂ := (y 0, y 1)) ⟨hy.1, hy.2.1⟩ (Prod.mk.inj hxy).1
  have h2 := rhombusModuliChart_injOn (x₁ := (x 2, x 3)) ⟨hx.2.2.1, hx.2.2.2⟩
    (x₂ := (y 2, y 3)) ⟨hy.2.2.1, hy.2.2.2⟩ (Prod.mk.inj hxy).2
  ext i
  fin_cases i
  · exact (Prod.mk.inj h1).1
  · exact (Prod.mk.inj h1).2
  · exact (Prod.mk.inj h2).1
  · exact (Prod.mk.inj h2).2

/-- `rhombusPairModuliChart` restricts to a bijection from `rhombusPairChartDomain` onto pairs of
unit rhombus moduli with $|\langle p_0, p_1 \rangle| < 1$ on both factors. -/
theorem rhombusPairModuliChart_bijOn :
    Set.BijOn rhombusPairModuliChart rhombusPairChartDomain
      {m | |rhombusModuliInv4 m.1 0| < 1 ∧ |rhombusModuliInv4 m.2 0| < 1} := by
  refine ⟨?_, rhombusPairModuliChart_injOn, ?_⟩
  · intro x hx
    have h1 : |rhombusModuliInv4 (rhombusModuliChart (x 0) (x 1)) 0| < 1 :=
      rhombusModuliChart_bijOn.mapsTo (x := (x 0, x 1)) ⟨hx.1, hx.2.1⟩
    have h2 : |rhombusModuliInv4 (rhombusModuliChart (x 2) (x 3)) 0| < 1 :=
      rhombusModuliChart_bijOn.mapsTo (x := (x 2, x 3)) ⟨hx.2.2.1, hx.2.2.2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨m₁, m₂⟩ ⟨hm₁, hm₂⟩
    obtain ⟨⟨θ₁, φ₁⟩, h₁, hm₁_eq⟩ := rhombusModuliChart_bijOn.surjOn hm₁
    obtain ⟨⟨θ₂, φ₂⟩, h₂, hm₂_eq⟩ := rhombusModuliChart_bijOn.surjOn hm₂
    refine ⟨![θ₁, φ₁, θ₂, φ₂], ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩, ?_⟩
    exact Prod.ext hm₁_eq hm₂_eq

/-- Cyclic edge-index shift of a unit rhombus, sending edge $j$ to edge $j - 1 \pmod 4$. -/
def rhombusShift (p : PolygonScheme rhombusSamplePolygon) :
    PolygonScheme rhombusSamplePolygon :=
  ⟨fun j ↦ p.1 (prevIdx j),
    ⟨fun j ↦ p.2.1 (prevIdx j), by
      rw [sum_prevIdx]
      exact p.2.2⟩⟩

/-- `rhombusShift` commutes with the diagonal $\mathrm{SO}(3)$ action. -/
@[simp, grind =]
theorem rhombusShift_smul (g : SO3) (p : PolygonScheme rhombusSamplePolygon) :
    rhombusShift (g • p) = g • rhombusShift p :=
  PolygonScheme.ext fun _ ↦ rfl

/-- Induced cyclic edge-shift automorphism on `PolygonModuli rhombusSamplePolygon`. -/
def rhombusModuliShift :
    PolygonModuli rhombusSamplePolygon → PolygonModuli rhombusSamplePolygon :=
  Quotient.lift (fun p ↦ polygonModuliMk (rhombusShift p)) fun _ _ ⟨g, hg⟩ ↦ by
    subst hg
    rw [rhombusShift_smul, polygonModuliMk_smul]

@[simp, grind =]
theorem rhombusModuliShift_mk (p : PolygonScheme rhombusSamplePolygon) :
    rhombusModuliShift (polygonModuliMk p) = polygonModuliMk (rhombusShift p) := rfl

/-- Every smooth (non-singular) unit rhombus modulus lies in the union of two bijective charts:
the primary chart `rhombusModuliChart` and its cyclically shifted copy
`rhombusModuliShift ∘ rhombusModuliChart`. -/
theorem smooth_rhombus_mem_two_chart_atlas (p : PolygonScheme rhombusSamplePolygon)
    (hsmooth : ¬ IsSingularPolygonPoint rhombusSamplePolygon p) :
    polygonModuliMk p ∈
        (fun x : ℝ × ℝ ↦ rhombusModuliChart x.1 x.2) '' rhombusModuliChartDomain ∨
      polygonModuliMk p ∈
        (fun x : ℝ × ℝ ↦ rhombusModuliShift (rhombusModuliChart x.1 x.2)) ''
          rhombusModuliChartDomain := by
  by_cases h01 : |rhombusInv4 p 0| < 1
  · exact Or.inl (rhombusModuliChart_bijOn.surjOn (a := polygonModuliMk p) h01)
  · let q : PolygonScheme rhombusSamplePolygon :=
      ⟨fun j ↦ p.1 (nextIdx j),
        ⟨fun j ↦ p.2.1 (nextIdx j), by
          rw [sum_nextIdx]
          exact p.2.2⟩⟩
    by_cases h12 : |rhombusInv4 q 0| < 1
    · obtain ⟨x, hx, hxq⟩ := rhombusModuliChart_bijOn.surjOn (a := polygonModuliMk q) h12
      refine Or.inr ⟨x, hx, ?_⟩
      dsimp only at hxq ⊢
      rw [hxq, rhombusModuliShift_mk]
      congr 1
      exact PolygonScheme.ext fun j ↦ by
        change p.1 (nextIdx (prevIdx j)) = p.1 j
        rw [nextIdx_prevIdx]
    · exfalso
      apply hsmooth
      rw [isSingularPolygonPoint_iff_exists_smul]
      let i0 : Fin rhombusSamplePolygon.numEdges := ⟨0, by decide⟩
      let i1 : Fin rhombusSamplePolygon.numEdges := ⟨1, by decide⟩
      let i2 : Fin rhombusSamplePolygon.numEdges := ⟨2, by decide⟩
      let i3 : Fin rhombusSamplePolygon.numEdges := ⟨3, by decide⟩
      have hnorm : ∀ j : Fin rhombusSamplePolygon.numEdges, ‖p.1 j‖ = 1 :=
        fun j ↦ p.norm_apply j
      have hcross01 : cross3 (p.1 i0) (p.1 i1) = 0 := by
        have hle : |⟪p.1 i0, p.1 i1⟫_ℝ| ≤ 1 := by
          simpa [hnorm i0, hnorm i1] using abs_real_inner_le_norm (p.1 i0) (p.1 i1)
        have heq : |⟪p.1 i0, p.1 i1⟫_ℝ| = 1 := le_antisymm hle (not_lt.mp h01)
        have hsq : ⟪p.1 i0, p.1 i1⟫_ℝ ^ 2 = 1 := by
          rw [← sq_abs, heq, one_pow]
        have hnc : ‖cross3 (p.1 i0) (p.1 i1)‖ ^ 2 = 0 := by
          rw [norm_cross3_sq, hnorm i0, hnorm i1, hsq]
          norm_num
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnc)
      have hcross12 : cross3 (p.1 i1) (p.1 i2) = 0 := by
        have hq0 : rhombusInv4 q 0 = ⟪p.1 i1, p.1 i2⟫_ℝ := rfl
        have hle : |⟪p.1 i1, p.1 i2⟫_ℝ| ≤ 1 := by
          simpa [hnorm i1, hnorm i2] using abs_real_inner_le_norm (p.1 i1) (p.1 i2)
        have heq : |⟪p.1 i1, p.1 i2⟫_ℝ| = 1 := le_antisymm hle (not_lt.mp (hq0 ▸ h12))
        have hsq : ⟪p.1 i1, p.1 i2⟫_ℝ ^ 2 = 1 := by
          rw [← sq_abs, heq, one_pow]
        have hnc : ‖cross3 (p.1 i1) (p.1 i2)‖ ^ 2 = 0 := by
          rw [norm_cross3_sq, hnorm i1, hnorm i2, hsq]
          norm_num
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnc)
      obtain ⟨c₁, hc₁⟩ := exists_smul_eq_of_cross3_eq_zero (p.apply_ne_zero i0) hcross01
      obtain ⟨c₂, hc₂⟩ := exists_smul_eq_of_cross3_eq_zero (p.apply_ne_zero i1) hcross12
      have hsum : p.1 i0 + p.1 i1 + p.1 i2 + p.1 i3 = 0 := by
        have hs : ∑ j : Fin 4, p.1 ⟨j.1, j.2⟩ = 0 := p.2.2
        rw [Fin.sum_univ_four] at hs
        simpa [i0, i1, i2, i3, add_assoc] using hs
      have hp3 : p.1 i3 = -(p.1 i0 + p.1 i1 + p.1 i2) := eq_neg_of_add_eq_zero_right hsum
      intro j
      rcases j with ⟨_ | _ | _ | _ | k, hk⟩
      · exact ⟨1, (one_smul ℝ _).symm⟩
      · exact ⟨c₁, hc₁⟩
      · exact ⟨c₂ * c₁, by rw [hc₂, hc₁, mul_smul]⟩
      · refine ⟨-(1 + c₁ + c₂ * c₁), ?_⟩
        change p.1 i3 = -(1 + c₁ + c₂ * c₁) • p.1 i0
        rw [hp3, hc₂, hc₁]
        module
      · change k + 4 < 4 at hk
        omega

/-- Trigonometric coordinate expression $\Psi : \mathbb{R}^4 \to \mathbb{R}^4$ of the
$\mathrm{SO}(3) \times \mathrm{SO}(3)$-invariant polynomial map on `rhombusPairModuliChart`. -/
noncomputable def rhombusPairInvMap (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.cos (x 0), Real.sin (x 0) * Real.sin (x 0 / 2) * Real.sin (x 1),
    Real.cos (x 2), Real.sin (x 2) * Real.sin (x 2 / 2) * Real.sin (x 3)]

/-- `rhombusPairInvMap` agrees with `rhombusInv4 × rhombusInv4` composed with `rhombusChart`. -/
theorem rhombusPairInvMap_eq (x : Fin 4 → ℝ) :
    rhombusPairInvMap x =
      ![rhombusInv4 (rhombusChart (x 0) (x 1)) 0,
        rhombusInv4 (rhombusChart (x 0) (x 1)) 1,
        rhombusInv4 (rhombusChart (x 2) (x 3)) 0,
        rhombusInv4 (rhombusChart (x 2) (x 3)) 1] := by
  ext i
  fin_cases i <;> simp [rhombusPairInvMap, rhombusInv4_rhombusChart]

/-- `rhombusPairInvMap` is $C^\infty$ smooth on $\mathbb{R}^4$. -/
theorem contDiff_rhombusPairInvMap : ContDiff ℝ ⊤ rhombusPairInvMap := by
  rw [contDiff_pi]
  intro i
  have hp0 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 0) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (0 : Fin 4)
  have hp1 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 1) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)
  have hp2 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 2) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)
  have hp3 : ContDiff ℝ ⊤ (fun x : Fin 4 → ℝ ↦ x 3) :=
    contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)
  fin_cases i
  · exact Real.contDiff_cos.comp hp0
  · exact ((Real.contDiff_sin.comp hp0).mul
      (Real.contDiff_sin.comp (hp0.div_const 2))).mul (Real.contDiff_sin.comp hp1)
  · exact Real.contDiff_cos.comp hp2
  · exact ((Real.contDiff_sin.comp hp2).mul
      (Real.contDiff_sin.comp (hp2.div_const 2))).mul (Real.contDiff_sin.comp hp3)

private theorem hasFDerivAt_proj_fin4 (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
  hasFDerivAt_apply i x

private theorem fderiv_rhombusPairInvMap_eq (x : Fin 4 → ℝ) :
    let d10 := Real.cos (x 0) * Real.sin (x 0 / 2) * Real.sin (x 1) +
      Real.sin (x 0) * (Real.cos (x 0 / 2) * (1 / 2)) * Real.sin (x 1)
    let d11 := Real.sin (x 0) * Real.sin (x 0 / 2) * Real.cos (x 1)
    let d32 := Real.cos (x 2) * Real.sin (x 2 / 2) * Real.sin (x 3) +
      Real.sin (x 2) * (Real.cos (x 2 / 2) * (1 / 2)) * Real.sin (x 3)
    let d33 := Real.sin (x 2) * Real.sin (x 2 / 2) * Real.cos (x 3)
    fderiv ℝ rhombusPairInvMap x =
      (Matrix.toLin' (Matrix.of ![![-Real.sin (x 0), 0, 0, 0],
        ![d10, d11, 0, 0],
        ![0, 0, -Real.sin (x 2), 0],
        ![0, 0, d32, d33]])).toContinuousLinearMap := by
  intro d10 d11 d32 d33
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ rhombusPairInvMap y 0)
      ((-Real.sin (x 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) x := by
    simpa [rhombusPairInvMap, Function.comp_def] using
      (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hasFDerivAt_proj_fin4 0 x)
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ rhombusPairInvMap y 2)
      ((-Real.sin (x 2)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x := by
    simpa [rhombusPairInvMap, Function.comp_def] using
      (Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x (hasFDerivAt_proj_fin4 2 x)
  have h0half : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0 / 2)
      (((1 / 2 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) x := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((hasFDerivAt_proj_fin4 0 x).mul_const (1 / 2 : ℝ))
  have h2half : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 2 / 2)
      (((1 / 2 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x := by
    simpa [div_eq_mul_inv, mul_comm] using
      ((hasFDerivAt_proj_fin4 2 x).mul_const (1 / 2 : ℝ))
  have h1a : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.sin (y 0) * Real.sin (y 0 / 2))
      ((Real.cos (x 0) * Real.sin (x 0 / 2) +
        Real.sin (x 0) * (Real.cos (x 0 / 2) * (1 / 2))) •
        ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) x := by
    have ha := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x (hasFDerivAt_proj_fin4 0 x)
    have hb := (Real.hasDerivAt_sin (x 0 / 2)).comp_hasFDerivAt x h0half
    refine (ha.mul hb).congr_fderiv ?_
    ext v
    simp
    ring
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ rhombusPairInvMap y 1)
      (d10 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
        d11 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) x := by
    have hc := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (hasFDerivAt_proj_fin4 1 x)
    refine (h1a.mul hc).congr_fderiv ?_
    ext v
    simp [d10, d11]
    ring
  have h3a : HasFDerivAt (fun y : Fin 4 → ℝ ↦ Real.sin (y 2) * Real.sin (y 2 / 2))
      ((Real.cos (x 2) * Real.sin (x 2 / 2) +
        Real.sin (x 2) * (Real.cos (x 2 / 2) * (1 / 2))) •
        ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x := by
    have ha := (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x (hasFDerivAt_proj_fin4 2 x)
    have hb := (Real.hasDerivAt_sin (x 2 / 2)).comp_hasFDerivAt x h2half
    refine (ha.mul hb).congr_fderiv ?_
    ext v
    simp
    ring
  have h3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ rhombusPairInvMap y 3)
      (d32 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) +
        d33 • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)) x := by
    have hc := (Real.hasDerivAt_sin (x 3)).comp_hasFDerivAt x (hasFDerivAt_proj_fin4 3 x)
    refine (h3a.mul hc).congr_fderiv ?_
    ext v
    simp [d32, d33]
    ring
  have hall : HasFDerivAt rhombusPairInvMap
      (ContinuousLinearMap.pi ![(-Real.sin (x 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4),
        d10 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
          d11 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4),
        (-Real.sin (x 2)) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4),
        d32 • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) +
          d33 • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)]) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  rw [hall.fderiv]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![-Real.sin (x 0), 0, 0, 0],
      ![d10, d11, 0, 0],
      ![0, 0, -Real.sin (x 2), 0],
      ![0, 0, d32, d33]]
  change ContinuousLinearMap.pi _ = (Matrix.toLin' M).toContinuousLinearMap
  ext v i
  fin_cases i
  · change (-Real.sin (x 0)) * v 0 = ∑ j : Fin 4, M 0 j * v j
    simp [M, Fin.sum_univ_four]
  · change d10 * v 0 + d11 * v 1 = ∑ j : Fin 4, M 1 j * v j
    simp [M, Fin.sum_univ_four]
  · change (-Real.sin (x 2)) * v 2 = ∑ j : Fin 4, M 2 j * v j
    simp [M, Fin.sum_univ_four]
  · change d32 * v 2 + d33 * v 3 = ∑ j : Fin 4, M 3 j * v j
    simp [M, Fin.sum_univ_four]

/-- The Jacobian determinant of `rhombusPairInvMap` is nonzero at every point of
`rhombusPairInvRegularDomain`. -/
theorem det_fderiv_rhombusPairInvMap_ne_zero {x : Fin 4 → ℝ}
    (hx : x ∈ rhombusPairInvRegularDomain) :
    (fderiv ℝ rhombusPairInvMap x).det ≠ 0 := by
  rw [fderiv_rhombusPairInvMap_eq x]
  rw [ContinuousLinearMap.det]
  set M : Matrix (Fin 4) (Fin 4) ℝ := _
  change (Matrix.toLin' M).det ≠ 0
  rw [LinearMap.det_toLin']
  have hdet : M.det =
      (-Real.sin (x 0)) * (Real.sin (x 0) * Real.sin (x 0 / 2) * Real.cos (x 1)) *
      ((-Real.sin (x 2)) * (Real.sin (x 2) * Real.sin (x 2 / 2) * Real.cos (x 3))) := by
    rw [Matrix.det_succ_row_zero]
    simp [M, Fin.sum_univ_four, Matrix.submatrix, Matrix.det_succ_row_zero, Fin.sum_univ_three]
    ring
  rw [hdet]
  have hs0 : 0 < Real.sin (x 0) := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hs0h : 0 < Real.sin (x 0 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1.1]) (by linarith [hx.1.2, Real.pi_pos])
  have hc1 : Real.cos (x 1) ≠ 0 := hx.2.1
  have hs2 : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1.1 hx.2.2.1.2
  have hs2h : 0 < Real.sin (x 2 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2.2.1.1]) (by linarith [hx.2.2.1.2, Real.pi_pos])
  have hc3 : Real.cos (x 3) ≠ 0 := hx.2.2.2
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr hs0.ne') (mul_ne_zero (mul_ne_zero hs0.ne' hs0h.ne') hc1))
    (mul_ne_zero (neg_ne_zero.mpr hs2.ne') (mul_ne_zero (mul_ne_zero hs2.ne' hs2h.ne') hc3))

private theorem volume_coord_eq_zero (i : Fin 4) (c : ℝ) :
    MeasureTheory.volume {x : Fin 4 → ℝ | x i = c} = 0 := by
  let s : Fin 4 → Set ℝ := Function.update (fun _ : Fin 4 ↦ (Set.univ : Set ℝ)) i {c}
  have heq : {x : Fin 4 → ℝ | x i = c} = Set.univ.pi s := by
    ext x
    change x i = c ↔ x ∈ Set.univ.pi s
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, s]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst hji; simp [hx]
      · simp [hji]
    · intro hx
      simpa using hx i
  rw [heq, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [s]

private theorem volume_cos_coord_eq_zero (i : Fin 4) :
    MeasureTheory.volume {x : Fin 4 → ℝ | Real.cos (x i) = 0} = 0 := by
  have heq : {x : Fin 4 → ℝ | Real.cos (x i) = 0} =
      ⋃ k : ℤ, {x : Fin 4 → ℝ | x i = (2 * (k : ℝ) + 1) * Real.pi / 2} := by
    ext x
    simp [Real.cos_eq_zero_iff]
  rw [heq]
  exact MeasureTheory.measure_iUnion_null fun k ↦
    volume_coord_eq_zero i ((2 * (k : ℝ) + 1) * Real.pi / 2)

private noncomputable def continuousLinearEquivOfDetNeZero
    (f : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (hf : f.det ≠ 0) :
    (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  let M : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix' f.toLinearMap
  have hM : IsUnit M.det := by
    rw [LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr hf
  let u := Matrix.nonsingInvUnit M hM
  ({ toLinearMap := f.toLinearMap
     invFun := Matrix.toLin' (↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℝ)
     left_inv := fun v ↦ by
       have h1 : Matrix.toLin' M v = f v := by rw [Matrix.toLin'_toMatrix']; rfl
       have hu : (u : Matrix (Fin 4) (Fin 4) ℝ) = M := rfl
       change Matrix.toLin' (↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) (f v) = v
       rw [← h1, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hu, u.inv_mul,
         Matrix.toLin'_one, LinearMap.id_apply]
     right_inv := fun v ↦ by
       have h1 : Matrix.toLin' M (Matrix.toLin' (↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) v) =
           f (Matrix.toLin' (↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) v) := by
         rw [Matrix.toLin'_toMatrix']; rfl
       have hu : (u : Matrix (Fin 4) (Fin 4) ℝ) = M := rfl
       change f (Matrix.toLin' (↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) v) = v
       rw [← h1, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← hu, u.mul_inv,
         Matrix.toLin'_one, LinearMap.id_apply] } :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)).toContinuousLinearEquiv

private theorem coe_continuousLinearEquivOfDetNeZero
    (f : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (hf : f.det ≠ 0) :
    (continuousLinearEquivOfDetNeZero f hf : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) = f := by
  ext v j
  change f v j = f v j
  rfl

private theorem measure_preimage_rhombusPairInvMap_eq_zero_of_subset_regular {B : Set (Fin 4 → ℝ)}
    (hB : B ⊆ rhombusPairInvRegularDomain)
    (hNull : MeasureTheory.volume (rhombusPairInvMap '' B) = 0) :
    MeasureTheory.volume B = 0 := by
  have hlocal : ∀ x ∈ rhombusPairInvRegularDomain, ∃ U : Set (Fin 4 → ℝ),
      IsOpen U ∧ x ∈ U ∧ MeasureTheory.volume (B ∩ U) = 0 := by
    intro x hx
    let f' := continuousLinearEquivOfDetNeZero (fderiv ℝ rhombusPairInvMap x)
      (det_fderiv_rhombusPairInvMap_ne_zero hx)
    have hf' : HasFDerivAt rhombusPairInvMap (f' : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) x := by
      rw [coe_continuousLinearEquivOfDetNeZero]
      exact (contDiff_rhombusPairInvMap.differentiable (by simp) x).hasFDerivAt
    let e₀ := (contDiff_rhombusPairInvMap.contDiffAt (x := x)).toOpenPartialHomeomorph
      rhombusPairInvMap hf' (by simp)
    let e := e₀.restrOpen rhombusPairInvRegularDomain isOpen_rhombusPairInvRegularDomain
    have he_src : x ∈ e.source :=
      ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hf' (by simp), hx⟩
    have he_symm : DifferentiableOn ℝ e.symm e.target := by
      intro y hy
      have hsrc' : e.symm y ∈ e.source := e.map_target hy
      let z := e.symm y
      let g' := continuousLinearEquivOfDetNeZero (fderiv ℝ rhombusPairInvMap z)
        (det_fderiv_rhombusPairInvMap_ne_zero hsrc'.2)
      have hg' : HasFDerivAt rhombusPairInvMap (g' : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) z := by
        rw [coe_continuousLinearEquivOfDetNeZero]
        exact (contDiff_rhombusPairInvMap.differentiable (by simp) z).hasFDerivAt
      have hg_strict : HasStrictFDerivAt rhombusPairInvMap
          (g' : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) z :=
        (contDiff_rhombusPairInvMap.contDiffAt (x := z)).hasStrictFDerivAt hg' (by simp)
      have hinv := hg_strict.to_localInverse
      have hleft : ∀ᶠ u in 𝓝 z, e.symm (rhombusPairInvMap u) = u := by
        filter_upwards [e.open_source.mem_nhds hsrc'] with u hu
        exact e.left_inv hu
      have hcongr := hg_strict.localInverse_unique hleft
      have hyz : rhombusPairInvMap z = y := e.right_inv hy
      rw [hyz] at hinv hcongr
      exact (hinv.differentiableAt.congr_of_eventuallyEq hcongr).differentiableWithinAt
    refine ⟨e.source, e.open_source, he_src, ?_⟩
    have himg_eq : e.symm '' (rhombusPairInvMap '' (B ∩ e.source) ∩ e.target) = B ∩ e.source := by
      ext y
      constructor
      · rintro ⟨w, ⟨⟨u, ⟨huB, huSrc⟩, rfl⟩, _⟩, rfl⟩
        have heu : e.symm (e u) = u := e.left_inv huSrc
        change e.symm (e u) ∈ B ∩ e.source
        rw [heu]
        exact ⟨huB, huSrc⟩
      · rintro ⟨hyB, hySrc⟩
        refine ⟨rhombusPairInvMap y, ⟨⟨y, ⟨hyB, hySrc⟩, rfl⟩, e.map_source hySrc⟩, ?_⟩
        exact e.left_inv hySrc
    rw [← himg_eq]
    refine MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      MeasureTheory.volume (he_symm.mono Set.inter_subset_right) ?_
    exact MeasureTheory.measure_mono_null
      (Set.inter_subset_left.trans (Set.image_mono Set.inter_subset_left)) hNull
  let D := rhombusPairInvRegularDomain
  have hD_nhds : ∀ x : D, Subtype.val ⁻¹' (hlocal x.1 x.2).choose ∈ 𝓝 x := fun x ↦
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hlocal x.1 x.2).choose_spec.1.mem_nhds (hlocal x.1 x.2).choose_spec.2.1)
  obtain ⟨S, hSc, hScover⟩ := TopologicalSpace.countable_cover_nhds hD_nhds
  have hB_sub : B ⊆ ⋃ x : S, B ∩ (hlocal x.1.1 x.1.2).choose := by
    intro y hyB
    have hyD : (⟨y, hB hyB⟩ : D) ∈ (Set.univ : Set D) := Set.mem_univ _
    rw [← hScover] at hyD
    rcases Set.mem_iUnion₂.mp hyD with ⟨x, hxS, hyUx⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, hyB, hyUx⟩
  have : Countable S := hSc.to_subtype
  refine MeasureTheory.measure_mono_null hB_sub (MeasureTheory.measure_iUnion_null fun x : S ↦ ?_)
  exact (hlocal x.1.1 x.1.2).choose_spec.2.2

/-- Because `rhombusPairInvMap` is a local diffeomorphism on `rhombusPairInvRegularDomain` and the
complement of `rhombusPairInvRegularDomain` inside `rhombusPairChartDomain` lies in the null union
$\{\cos \varphi_1 = 0\} \cup \{\cos \varphi_2 = 0\}$, any subset of `rhombusPairChartDomain` whose
image has Lebesgue measure zero itself has Lebesgue measure zero. -/
theorem measure_preimage_rhombusPairInvMap_eq_zero {A : Set (Fin 4 → ℝ)}
    (hA : A ⊆ rhombusPairChartDomain)
    (hNull : MeasureTheory.volume (rhombusPairInvMap '' A) = 0) :
    MeasureTheory.volume A = 0 := by
  have hreg : MeasureTheory.volume (A ∩ rhombusPairInvRegularDomain) = 0 :=
    measure_preimage_rhombusPairInvMap_eq_zero_of_subset_regular Set.inter_subset_right
      (MeasureTheory.measure_mono_null (Set.image_mono Set.inter_subset_left) hNull)
  have hsub : A ⊆ (A ∩ rhombusPairInvRegularDomain) ∪
      {x : Fin 4 → ℝ | Real.cos (x 1) = 0} ∪ {x : Fin 4 → ℝ | Real.cos (x 3) = 0} := by
    intro x hx
    by_cases h1 : Real.cos (x 1) = 0
    · exact Or.inl (Or.inr h1)
    · by_cases h3 : Real.cos (x 3) = 0
      · exact Or.inr h3
      · have hxD := hA hx
        exact Or.inl (Or.inl ⟨hx, hxD.1, h1, hxD.2.2.1, h3⟩)
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null hreg (volume_cos_coord_eq_zero 1))
      (volume_cos_coord_eq_zero 3))

end RhombusChart

end Papers.arxiv_2408_02517
