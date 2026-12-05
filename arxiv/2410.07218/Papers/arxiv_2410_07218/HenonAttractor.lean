module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Ponte Bejarano, Juan Carlos Ponte
   Bejarano, Alexis Rodriguez Carranza, Eddy Cristiam Mirando Ramos, "Estimaci\'on de la
   dimensi\'on de Hausdorff por dimensi\'on de conteo por cajas y dimensi\'on de informaci\'on",
   arXiv:2410.07218 (v1), https://arxiv.org/abs/2410.07218. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2410_07218.BoxDim

import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Hénon Discrete Dynamical System, Trapping Region, and Box-Counting Estimate

Formalization of Section 4 of Ponte Bejarano et al. (`arXiv:2410.07218v1`) on
`EuclideanSpace ℝ (Fin 2)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_07218.henonMap`, `Papers.arxiv_2410_07218.henonA`,
  `Papers.arxiv_2410_07218.henonB`, `Papers.arxiv_2410_07218.henonClassical`:
  the Hénon discrete dynamical system $T_{a,b}(x, y) = (1 - a x^2 + y, b x)$ on
  $\mathbb{R}^2$, its continuity and iterate recurrence, and the classical parameter values
  $a = 1.4 = 7/5$ and $b = 0.3 = 3/10$.
* `Papers.arxiv_2410_07218.henonTrappingQuad`, `Papers.arxiv_2410_07218.henonPosFixedPt`,
  `Papers.arxiv_2410_07218.henonAttractor`:
  Hénon's 1976 convex trapping quadrilateral $Q$, verified compact and forward-invariant under
  `henonClassical` (`mapsTo_henonClassical_henonTrappingQuad`), its positive fixed point, the
  canonical global attractor $\Lambda = \bigcap_{n \in \mathbb{N}} T^n(Q)$ with invariance
  $T(\Lambda) = \Lambda$, and dimension bounds $\overline{\dim}_{\mathrm{B}}(\Lambda) \le 2$ and
  $\dim_{\mathrm{H}}(\Lambda) \le 2$.
* `Papers.arxiv_2410_07218.henonBoxCountData`, `Papers.arxiv_2410_07218.henonScaledCount`,
  `Papers.arxiv_2410_07218.tendsto_henon_boxDim_estimate`,
  `Papers.arxiv_2410_07218.hasBoxDim_of_coveringNumber_eq_henonScaledCount`:
  the Table 1 box-counting measurements, the Section 4 scaling model reproducing the endpoints
  $b = 3, 7$, its asymptotic limit $\frac{1}{4}\log_2(5763 / 177) \in (1.25, 1.26)$ (strictly
  below the paper's printed approximation $1.27$), and the bridge to `HasBoxDim` and `dimH`.
-/

@[expose] public section

namespace Papers.arxiv_2410_07218

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### The Hénon Map and Classical Parameters -/

section HenonMap

/-- The two-dimensional Hénon map $(x, y) \mapsto (1 - a x^2 + y, b x)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def henonMap (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - a * z 0 ^ 2 + z 1, b * z 0]

/-- Definitional unfolding of `henonMap`. -/
theorem henonMap_def (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    henonMap a b z = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - a * z 0 ^ 2 + z 1, b * z 0] :=
  rfl

/-- First coordinate of `henonMap a b z`: $x' = 1 - a x^2 + y$. -/
@[simp, grind =]
theorem henonMap_apply_zero (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    henonMap a b z 0 = 1 - a * z 0 ^ 2 + z 1 :=
  rfl

/-- Second coordinate of `henonMap a b z`: $y' = b x$. -/
@[simp, grind =]
theorem henonMap_apply_one (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    henonMap a b z 1 = b * z 0 :=
  rfl

/-- Continuity of the Hénon map on `EuclideanSpace ℝ (Fin 2)` for all parameters
$a, b \in \mathbb{R}$. -/
theorem henonMap_continuous (a b : ℝ) : Continuous (henonMap a b) := by
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hcoord : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
      ![1 - a * z 0 ^ 2 + z 1, b * z 0] := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Continuous.add
        (Continuous.sub continuous_const
          (Continuous.mul continuous_const (Continuous.pow h0 2))) h1
    · exact Continuous.mul continuous_const h0
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hcoord

/-- Discrete-time recurrence for iterates of `henonMap a b`:
$x(k + 1) = 1 - a x(k)^2 + y(k)$ and $y(k + 1) = b x(k)$. -/
theorem henonMap_iterate_succ (a b : ℝ) (k : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    ((henonMap a b)^[k + 1] z) 0 =
        1 - a * (((henonMap a b)^[k] z) 0) ^ 2 + ((henonMap a b)^[k] z) 1 ∧
      ((henonMap a b)^[k + 1] z) 1 = b * ((henonMap a b)^[k] z) 0 := by
  rw [Function.iterate_succ_apply']
  exact ⟨henonMap_apply_zero a b _, henonMap_apply_one a b _⟩

/-- Classical Hénon parameter $a = 1.4 = 7 / 5$. -/
def henonA : ℝ := 7 / 5

/-- Classical Hénon parameter $b = 0.3 = 3 / 10$. -/
def henonB : ℝ := 3 / 10

/-- The classical Hénon map $T = \mathrm{henonMap}\; (7/5)\; (3/10)$. -/
def henonClassical (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  henonMap henonA henonB z

/-- Definitional unfolding of `henonClassical`. -/
theorem henonClassical_def : henonClassical = henonMap henonA henonB :=
  rfl

/-- First coordinate of `henonClassical z`. -/
@[simp, grind =]
theorem henonClassical_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    henonClassical z 0 = 1 - (7 / 5) * z 0 ^ 2 + z 1 :=
  rfl

/-- Second coordinate of `henonClassical z`. -/
@[simp, grind =]
theorem henonClassical_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    henonClassical z 1 = (3 / 10) * z 0 :=
  rfl

/-- Continuity of `henonClassical`. -/
theorem henonClassical_continuous : Continuous henonClassical :=
  henonMap_continuous henonA henonB

end HenonMap

/-! ### Hénon 1976 Trapping Quadrilateral and Canonical Attractor -/

section TrappingRegionAndAttractor

/-- Vertex $A = (-1.33, 0.42)$ of Hénon's 1976 trapping quadrilateral. -/
def henonVertexA : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-133 / 100, 42 / 100]

/-- Vertex $B = (1.32, 0.133)$ of Hénon's 1976 trapping quadrilateral. -/
def henonVertexB : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![132 / 100, 133 / 1000]

/-- Vertex $C = (1.245, -0.14)$ of Hénon's 1976 trapping quadrilateral. -/
def henonVertexC : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1245 / 1000, -14 / 100]

/-- Vertex $D = (-1.06, -0.5)$ of Hénon's 1976 trapping quadrilateral. -/
def henonVertexD : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-106 / 100, -5 / 10]

/-- Signed edge functional $(q_0 - p_0)(z_1 - p_1) - (q_1 - p_1)(z_0 - p_0)$ defining the closed
half-plane to the right of the directed segment $p \to q$. -/
def henonEdgeFn (p q z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0)

/-- Definitional unfolding of `henonEdgeFn`. -/
theorem henonEdgeFn_def (p q z : EuclideanSpace ℝ (Fin 2)) :
    henonEdgeFn p q z = (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) :=
  rfl

/-- Evaluation formula for `henonEdgeFn`. -/
@[simp, grind =]
theorem henonEdgeFn_apply (p q z : EuclideanSpace ℝ (Fin 2)) :
    henonEdgeFn p q z = (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) :=
  rfl

private lemma henonEdgeFn_continuous (p q : EuclideanSpace ℝ (Fin 2)) :
    Continuous (henonEdgeFn p q) := by
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (continuous_const.mul (h1.sub continuous_const)).sub
    (continuous_const.mul (h0.sub continuous_const))

/-- Hénon's 1976 convex trapping quadrilateral $Q \subseteq \mathbb{R}^2$, defined by the four
linear half-planes spanned by the vertices $A, B, C, D$. -/
def henonTrappingQuad : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | henonEdgeFn henonVertexA henonVertexB z ≤ 0 ∧
       henonEdgeFn henonVertexB henonVertexC z ≤ 0 ∧
       henonEdgeFn henonVertexC henonVertexD z ≤ 0 ∧
       henonEdgeFn henonVertexD henonVertexA z ≤ 0}

/-- Definitional unfolding of `henonTrappingQuad`. -/
theorem henonTrappingQuad_def :
    henonTrappingQuad =
      {z | henonEdgeFn henonVertexA henonVertexB z ≤ 0 ∧
           henonEdgeFn henonVertexB henonVertexC z ≤ 0 ∧
           henonEdgeFn henonVertexC henonVertexD z ≤ 0 ∧
           henonEdgeFn henonVertexD henonVertexA z ≤ 0} :=
  rfl

/-- Membership characterization for `henonTrappingQuad`. -/
@[simp, grind =]
theorem mem_henonTrappingQuad_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ henonTrappingQuad ↔
      henonEdgeFn henonVertexA henonVertexB z ≤ 0 ∧
      henonEdgeFn henonVertexB henonVertexC z ≤ 0 ∧
      henonEdgeFn henonVertexC henonVertexD z ≤ 0 ∧
      henonEdgeFn henonVertexD henonVertexA z ≤ 0 :=
  Iff.rfl

/-- Coordinate bounds on Hénon's trapping quadrilateral:
$-1.33 \le x \le 1.32$ and $-0.5 \le y \le 0.42$. -/
theorem henonTrappingQuad_coord_bounds {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ henonTrappingQuad) :
    -(133 / 100 : ℝ) ≤ z 0 ∧ z 0 ≤ 132 / 100 ∧ -(5 / 10 : ℝ) ≤ z 1 ∧ z 1 ≤ 42 / 100 := by
  rcases mem_henonTrappingQuad_iff.mp hz with ⟨hAB, hBC, hCD, hDA⟩
  simp only [henonEdgeFn_apply, henonVertexA, henonVertexB, henonVertexC, henonVertexD,
    EuclideanSpace.equiv] at hAB hBC hCD hDA
  change (132 / 100 - (-133 / 100)) * (z 1 - 42 / 100) -
      (133 / 1000 - 42 / 100) * (z 0 - (-133 / 100)) ≤ 0 at hAB
  change (1245 / 1000 - 132 / 100) * (z 1 - 133 / 1000) -
      (-14 / 100 - 133 / 1000) * (z 0 - 132 / 100) ≤ 0 at hBC
  change (-106 / 100 - 1245 / 1000) * (z 1 - (-14 / 100)) -
      (-5 / 10 - (-14 / 100)) * (z 0 - 1245 / 1000) ≤ 0 at hCD
  change (-133 / 100 - (-106 / 100)) * (z 1 - (-5 / 10)) -
      (42 / 100 - (-5 / 10)) * (z 0 - (-106 / 100)) ≤ 0 at hDA
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Hénon's trapping quadrilateral is contained in the closed Euclidean ball of radius $2$ centered
at the origin. -/
theorem henonTrappingQuad_subset_closedBall :
    henonTrappingQuad ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  intro z hz
  rw [EuclideanSpace.closedBall_zero_eq 2 (by norm_num), mem_ofPred_eq, Fin.sum_univ_two]
  obtain ⟨hx0, hx1, hy0, hy1⟩ := henonTrappingQuad_coord_bounds hz
  nlinarith

/-- Hénon's trapping quadrilateral is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_henonTrappingQuad : IsClosed henonTrappingQuad := by
  refine ((isClosed_Iic.preimage (henonEdgeFn_continuous henonVertexA henonVertexB)).inter
    ((isClosed_Iic.preimage (henonEdgeFn_continuous henonVertexB henonVertexC)).inter
      ((isClosed_Iic.preimage (henonEdgeFn_continuous henonVertexC henonVertexD)).inter
        (isClosed_Iic.preimage (henonEdgeFn_continuous henonVertexD henonVertexA)))))

/-- Hénon's trapping quadrilateral is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_henonTrappingQuad : Bornology.IsBounded henonTrappingQuad :=
  Metric.isBounded_closedBall.subset henonTrappingQuad_subset_closedBall

/-- Hénon's trapping quadrilateral is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_henonTrappingQuad : IsCompact henonTrappingQuad :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    isClosed_henonTrappingQuad henonTrappingQuad_subset_closedBall

private lemma concave_quad_nonpos (a b c : ℝ) (ha : a < 0)
    (hdisc : b ^ 2 - 4 * a * c ≤ 0) (x : ℝ) : a * x ^ 2 + b * x + c ≤ 0 := by
  have hid : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
    ring
  have hnonneg : 0 ≤ 4 * a * (a * x ^ 2 + b * x + c) := by
    rw [hid]
    nlinarith [sq_nonneg (2 * a * x + b)]
  nlinarith

private lemma convex_quad_nonpos_on_Icc (a b c : ℝ) {u v x : ℝ} (ha : 0 ≤ a)
    (hu : a * u ^ 2 + b * u + c ≤ 0) (hv : a * v ^ 2 + b * v + c ≤ 0)
    (hux : u ≤ x) (hxv : x ≤ v) : a * x ^ 2 + b * x + c ≤ 0 := by
  rcases eq_or_lt_of_le (hux.trans hxv) with rfl | huv
  · have hxu : x = u := le_antisymm hxv hux
    simpa [hxu] using hu
  · have hvux : 0 < v - u := sub_pos.mpr huv
    have hid : (v - u) * (a * x ^ 2 + b * x + c) =
        (v - u) * a * ((x - u) * (x - v)) + (v - x) * (a * u ^ 2 + b * u + c) +
          (x - u) * (a * v ^ 2 + b * v + c) := by
      ring
    have h1 : (v - u) * a * ((x - u) * (x - v)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hvux.le ha)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hux) (sub_nonpos.mpr hxv))
    have h2 : (v - x) * (a * u ^ 2 + b * u + c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxv) hu
    have h3 : (x - u) * (a * v ^ 2 + b * v + c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hux) hv
    have hprod : (v - u) * (a * x ^ 2 + b * x + c) ≤ 0 := by
      rw [hid]
      linarith
    exact nonpos_of_mul_nonpos_right hprod hvux

/-- Forward invariance of Hénon's 1976 trapping quadrilateral under `henonClassical`. -/
theorem mapsTo_henonClassical_henonTrappingQuad :
    Set.MapsTo henonClassical henonTrappingQuad henonTrappingQuad := by
  intro z hz
  have hbounds := henonTrappingQuad_coord_bounds hz
  rcases mem_henonTrappingQuad_iff.mp hz with ⟨hAB, hBC, hCD, hDA⟩
  simp only [henonEdgeFn_apply, henonVertexA, henonVertexB, henonVertexC, henonVertexD,
    EuclideanSpace.equiv] at hAB hBC hCD hDA
  change (132 / 100 - (-133 / 100)) * (z 1 - 42 / 100) -
      (133 / 1000 - 42 / 100) * (z 0 - (-133 / 100)) ≤ 0 at hAB
  change (1245 / 1000 - 132 / 100) * (z 1 - 133 / 1000) -
      (-14 / 100 - 133 / 1000) * (z 0 - 132 / 100) ≤ 0 at hBC
  change (-106 / 100 - 1245 / 1000) * (z 1 - (-14 / 100)) -
      (-5 / 10 - (-14 / 100)) * (z 0 - 1245 / 1000) ≤ 0 at hCD
  change (-133 / 100 - (-106 / 100)) * (z 1 - (-5 / 10)) -
      (42 / 100 - (-5 / 10)) * (z 0 - (-106 / 100)) ≤ 0 at hDA
  rw [mem_henonTrappingQuad_iff]
  simp only [henonEdgeFn_apply, henonClassical_apply_zero, henonClassical_apply_one,
    henonVertexA, henonVertexB, henonVertexC, henonVertexD, EuclideanSpace.equiv]
  set x : ℝ := z 0
  set y : ℝ := z 1
  have hAB_val : (53 / 20 : ℝ) * y + (287 / 1000) * x - 73129 / 100000 ≤ 0 := by linarith
  have hBC_val : -(3 / 40 : ℝ) * y + (273 / 1000) * x - 70077 / 200000 ≤ 0 := by linarith
  have hCD_val : -(461 / 200 : ℝ) * y + (9 / 25) * x - 7709 / 10000 ≤ 0 := by linarith
  have hDA_val : -(27 / 100 : ℝ) * y - (23 / 25) * x - 5551 / 5000 ≤ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (132 / 100 - (-133 / 100)) * ((3 / 10) * x - 42 / 100) -
        (133 / 1000 - 42 / 100) * (1 - (7 / 5) * x ^ 2 + y - (-133 / 100)) ≤ 0
    have hq := concave_quad_nonpos (-2009 / 5000) (2024381 / 2650000)
      (-96748827 / 265000000) (by norm_num) (by norm_num) x
    linarith [hAB_val, hq]
  · change (1245 / 1000 - 132 / 100) * ((3 / 10) * x - 133 / 1000) -
        (-14 / 100 - 133 / 1000) * (1 - (7 / 5) * x ^ 2 + y - 132 / 100) ≤ 0
    have hq := concave_quad_nonpos (-1911 / 5000) (-17247 / 331250)
      (-67851 / 33125000) (by norm_num) (by norm_num) x
    linarith [hAB_val, hq]
  · change (-106 / 100 - 1245 / 1000) * ((3 / 10) * x - (-14 / 100)) -
        (-5 / 10 - (-14 / 100)) * (1 - (7 / 5) * x ^ 2 + y - 1245 / 1000) ≤ 0
    have hq := concave_quad_nonpos (-63 / 125) (-387159 / 530000)
      (-4128103 / 13250000) (by norm_num) (by norm_num) x
    linarith [hAB_val, hq]
  · change (-133 / 100 - (-106 / 100)) * ((3 / 10) * x - (-5 / 10)) -
        (42 / 100 - (-5 / 10)) * (1 - (7 / 5) * x ^ 2 + y - (-106 / 100)) ≤ 0
    rcases le_total x (-106 / 100) with hx1 | hx1
    · have hq := convex_quad_nonpos_on_Icc (161 / 125) (82453 / 27000) (47323 / 27000)
        (by norm_num) (by norm_num) (by norm_num) hbounds.1 hx1
      linarith [hDA_val, hq]
    · rcases le_total x (1245 / 1000) with hx2 | hx2
      · have hq := convex_quad_nonpos_on_Icc (161 / 125) (-103581 / 461000) (-3970383 / 2305000)
          (by norm_num) (by norm_num) (by norm_num) hx1 hx2
        linarith [hCD_val, hq]
      · have hq := convex_quad_nonpos_on_Icc (161 / 125) (-17149 / 5000) (141741 / 62500)
          (by norm_num) (by norm_num) (by norm_num) hx2 hbounds.2.1
        linarith [hBC_val, hq]

/-- The classical positive fixed point $(x_+, 0.3 x_+)$ of `henonClassical`, where
$x_+ = (\sqrt{609} - 7) / 28$ solves $1.4 x_+^2 + 0.7 x_+ - 1 = 0$. -/
def henonPosFixedPt : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(Real.sqrt 609 - 7) / 28, (3 / 10) * ((Real.sqrt 609 - 7) / 28)]

/-- The positive fixed point coordinates satisfy $1.4 x_+^2 + 0.7 x_+ - 1 = 0$, $y_+ = 0.3 x_+$,
and $x_+ > 0$. -/
theorem henonPosFixedPt_eq :
    henonA * henonPosFixedPt 0 ^ 2 + (1 - henonB) * henonPosFixedPt 0 - 1 = 0 ∧
      henonPosFixedPt 1 = henonB * henonPosFixedPt 0 ∧ 0 < henonPosFixedPt 0 := by
  have hsq : Real.sqrt 609 ^ 2 = 609 := Real.sq_sqrt (by norm_num)
  have hgt : (7 : ℝ) < Real.sqrt 609 := by
    nlinarith [Real.sqrt_nonneg 609, hsq]
  change (7 / 5 : ℝ) * ((Real.sqrt 609 - 7) / 28) ^ 2 +
      (1 - 3 / 10) * ((Real.sqrt 609 - 7) / 28) - 1 = 0 ∧
      (3 / 10 : ℝ) * ((Real.sqrt 609 - 7) / 28) = (3 / 10) * ((Real.sqrt 609 - 7) / 28) ∧
      0 < (Real.sqrt 609 - 7) / 28
  refine ⟨?_, rfl, by linarith⟩
  calc
    (7 / 5 : ℝ) * ((Real.sqrt 609 - 7) / 28) ^ 2 +
        (1 - 3 / 10) * ((Real.sqrt 609 - 7) / 28) - 1
      = (Real.sqrt 609 ^ 2 - 609) / 560 := by ring
    _ = 0 := by rw [hsq]; norm_num

/-- `henonPosFixedPt` is a fixed point of `henonClassical`. -/
theorem isFixedPt_henonClassical_henonPosFixedPt :
    Function.IsFixedPt henonClassical henonPosFixedPt := by
  ext i
  obtain ⟨heq, hy, _⟩ := henonPosFixedPt_eq
  change (7 / 5 : ℝ) * henonPosFixedPt 0 ^ 2 + (1 - 3 / 10) * henonPosFixedPt 0 - 1 = 0 at heq
  change henonPosFixedPt 1 = (3 / 10 : ℝ) * henonPosFixedPt 0 at hy
  fin_cases i
  · change henonClassical henonPosFixedPt 0 = henonPosFixedPt 0
    rw [henonClassical_apply_zero]
    linarith
  · change henonClassical henonPosFixedPt 1 = henonPosFixedPt 1
    rw [henonClassical_apply_one, hy]

/-- `henonPosFixedPt` is periodic of every period for `henonClassical`. -/
theorem isPeriodicPt_henonClassical_henonPosFixedPt (n : ℕ) :
    Function.IsPeriodicPt henonClassical n henonPosFixedPt :=
  isFixedPt_henonClassical_henonPosFixedPt.isPeriodicPt n

/-- The positive fixed point `henonPosFixedPt` lies inside Hénon's 1976 trapping
quadrilateral. -/
theorem henonPosFixedPt_mem_henonTrappingQuad : henonPosFixedPt ∈ henonTrappingQuad := by
  have hsq : Real.sqrt 609 ^ 2 = 609 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 609 := Real.sqrt_nonneg 609
  have hlo : (24 : ℝ) < Real.sqrt 609 := by nlinarith
  have hhi : Real.sqrt 609 < 25 := by nlinarith
  rw [mem_henonTrappingQuad_iff]
  simp only [henonEdgeFn_apply, henonVertexA, henonVertexB, henonVertexC, henonVertexD,
    henonPosFixedPt, EuclideanSpace.equiv]
  change (132 / 100 - (-133 / 100)) * ((3 / 10) * ((Real.sqrt 609 - 7) / 28) - 42 / 100) -
        (133 / 1000 - 42 / 100) * ((Real.sqrt 609 - 7) / 28 - (-133 / 100)) ≤ 0 ∧
      (1245 / 1000 - 132 / 100) * ((3 / 10) * ((Real.sqrt 609 - 7) / 28) - 133 / 1000) -
        (-14 / 100 - 133 / 1000) * ((Real.sqrt 609 - 7) / 28 - 132 / 100) ≤ 0 ∧
      (-106 / 100 - 1245 / 1000) * ((3 / 10) * ((Real.sqrt 609 - 7) / 28) - (-14 / 100)) -
        (-5 / 10 - (-14 / 100)) * ((Real.sqrt 609 - 7) / 28 - 1245 / 1000) ≤ 0 ∧
      (-133 / 100 - (-106 / 100)) * ((3 / 10) * ((Real.sqrt 609 - 7) / 28) - (-5 / 10)) -
        (42 / 100 - (-5 / 10)) * ((Real.sqrt 609 - 7) / 28 - (-106 / 100)) ≤ 0
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The canonical Hénon global attractor inside `henonTrappingQuad`:
$\Lambda = \bigcap_{n \in \mathbb{N}} T^n(Q)$. -/
def henonAttractor : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ n : ℕ, (henonClassical^[n]) '' henonTrappingQuad

/-- Definitional unfolding of `henonAttractor`. -/
theorem henonAttractor_def :
    henonAttractor = ⋂ n : ℕ, (henonClassical^[n]) '' henonTrappingQuad :=
  rfl

/-- `henonAttractor` is contained in `henonTrappingQuad`. -/
theorem henonAttractor_subset_henonTrappingQuad : henonAttractor ⊆ henonTrappingQuad := by
  simpa [henonAttractor_def] using
    iInter_subset (fun n : ℕ ↦ (henonClassical^[n]) '' henonTrappingQuad) 0

/-- The classical positive fixed point belongs to `henonAttractor`. -/
theorem henonPosFixedPt_mem_henonAttractor : henonPosFixedPt ∈ henonAttractor := by
  rw [henonAttractor_def, mem_iInter]
  intro n
  exact ⟨henonPosFixedPt, henonPosFixedPt_mem_henonTrappingQuad,
    (isFixedPt_henonClassical_henonPosFixedPt.iterate n).eq⟩

/-- `henonAttractor` is nonempty. -/
theorem henonAttractor_nonempty : henonAttractor.Nonempty :=
  ⟨henonPosFixedPt, henonPosFixedPt_mem_henonAttractor⟩

/-- `henonAttractor` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_henonAttractor : Bornology.IsBounded henonAttractor :=
  isBounded_henonTrappingQuad.subset henonAttractor_subset_henonTrappingQuad

/-- `henonAttractor` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_henonAttractor : IsCompact henonAttractor := by
  have hcl : IsClosed henonAttractor := by
    refine isClosed_iInter fun n ↦ ?_
    exact (isCompact_henonTrappingQuad.image (henonClassical_continuous.iterate n)).isClosed
  exact isCompact_henonTrappingQuad.of_isClosed_subset hcl henonAttractor_subset_henonTrappingQuad

/-- Strict forward invariance of `henonAttractor`: $T(\Lambda) = \Lambda$. -/
theorem henonAttractor_invariant : henonClassical '' henonAttractor = henonAttractor := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ (henonClassical^[n]) '' henonTrappingQuad
  have hS_succ_eq : ∀ n, S (n + 1) = henonClassical '' S n := fun n ↦ by
    ext z
    simp [S, Function.iterate_succ_apply']
  have hS_step : ∀ n, S (n + 1) ⊆ S n := fun n ↦ by
    dsimp [S]
    rw [Set.image_comp]
    exact Set.image_mono mapsTo_henonClassical_henonTrappingQuad.image_subset
  have hS_anti : Antitone S := antitone_nat_of_succ_le hS_step
  have hS_compact : ∀ n, IsCompact (S n) := fun n ↦
    isCompact_henonTrappingQuad.image (henonClassical_continuous.iterate n)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [henonAttractor_def, mem_iInter] at hx ⊢
    intro n
    exact hS_step n (hS_succ_eq n ▸ mem_image_of_mem henonClassical (hx n))
  · intro hy
    let F : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦ S n ∩ henonClassical ⁻¹' {y}
    have hF_step : ∀ n, F (n + 1) ⊆ F n := fun n ↦
      Set.inter_subset_inter_left _ (hS_anti (Nat.le_succ n))
    have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
      have hy_succ : y ∈ S (n + 1) := by
        rw [henonAttractor_def, mem_iInter] at hy
        exact hy (n + 1)
      rw [hS_succ_eq n] at hy_succ
      rcases hy_succ with ⟨x, hxS, hxy⟩
      exact ⟨x, hxS, hxy⟩
    have hF_compact0 : IsCompact (F 0) :=
      (hS_compact 0).inter_right (isClosed_singleton.preimage henonClassical_continuous)
    have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
      (hS_compact n).isClosed.inter (isClosed_singleton.preimage henonClassical_continuous)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F hF_step hF_ne hF_compact0 hF_closed
    rw [mem_iInter] at hx
    refine ⟨x, ?_, ?_⟩
    · rw [henonAttractor_def, mem_iInter]
      exact fun n ↦ (hx n).1
    · exact (hx 0).2

/-- The upper box-counting dimension of `henonAttractor` in $\mathbb{R}^2$ is at most $2$. -/
theorem henonAttractor_upperBoxDim_le_two : Metric.upperBoxDim henonAttractor ≤ 2 := by
  have hsub : henonAttractor ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((2 : ℝ≥0) : ℝ) :=
    henonAttractor_subset_henonTrappingQuad.trans henonTrappingQuad_subset_closedBall
  have hscale : Metric.HasBoxScaling 25 2 henonAttractor := by
    refine Metric.hasBoxScaling_iff.mpr ⟨isBounded_henonAttractor, fun ε hε0 hε1 ↦ ?_⟩
    have hcov := TauCeti.coveringNumber_le_of_subset_closedBall hε0.ne' hsub
    rw [finrank_euclideanSpace_fin] at hcov
    have h1 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
    have hle : (1 + 2 * ((2 : ℝ≥0) : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ 2 ≤
        ↑((25 : ℝ≥0) * ε⁻¹ ^ ((2 : ℝ≥0) : ℝ)) := by
      have hreal : (1 : ℝ≥0) + 2 * 2 / ε ≤ 5 * ε⁻¹ := by
        rw [div_eq_mul_inv]
        calc
          (1 : ℝ≥0) + 2 * 2 * ε⁻¹ ≤ ε⁻¹ + 4 * ε⁻¹ :=
            add_le_add h1 (by rw [show (2 : ℝ≥0) * 2 = 4 by norm_num])
          _ = 5 * ε⁻¹ := by ring
      have hpow : ((1 + 2 * 2 / ε : ℝ≥0) ^ 2 : ℝ≥0) ≤ 25 * ε⁻¹ ^ ((2 : ℝ≥0) : ℝ) := by
        calc
          (1 + 2 * 2 / ε : ℝ≥0) ^ 2 ≤ (5 * ε⁻¹) ^ 2 := pow_le_pow_left' hreal 2
          _ = 25 * ε⁻¹ ^ (2 : ℕ) := by ring
          _ = 25 * ε⁻¹ ^ ((2 : ℝ≥0) : ℝ) := by simp
      have hcoe : (1 + 2 * ((2 : ℝ≥0) : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ 2 =
          (((1 + 2 * 2 / ε : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        simp [ENNReal.coe_div hε0.ne']
      rw [hcoe]
      exact ENNReal.coe_le_coe.mpr hpow
    exact hcov.trans hle
  simpa using Metric.upperBoxDim_le_of_hasBoxScaling hscale

/-- The Hausdorff dimension of `henonAttractor` in $\mathbb{R}^2$ is at most $2$. -/
theorem henonAttractor_dimH_le_two : dimH henonAttractor ≤ 2 :=
  (dimH_le_upperBoxDim_euclidean henonAttractor).trans henonAttractor_upperBoxDim_le_two

end TrappingRegionAndAttractor

/-! ### Table 1 and Section 4 Asymptotic Box-Counting Estimate -/

section TableAndScalingEstimate

/-- The five empirical grid-count pairs $(b, n(2^{-b}))$ from Table 1:
$b \in \{3, 4, 5, 6, 7\}$ and $n(2^{-b}) \in \{177, 433, 1037, 2467, 5763\}$. -/
def henonBoxCountData : Fin 5 → ℕ × ℕ :=
  ![(3, 177), (4, 433), (5, 1037), (6, 2467), (7, 5763)]

/-- Definitional unfolding of `henonBoxCountData`. -/
theorem henonBoxCountData_def :
    henonBoxCountData = ![(3, 177), (4, 433), (5, 1037), (6, 2467), (7, 5763)] :=
  rfl

/-- The Section 4 log-linear scaling count model
$n_{\mathrm{model}}(2^{-b}) = 177 \cdot (5763 / 177)^{(b - 3) / 4}$. -/
def henonScaledCount (b : ℝ) : ℝ :=
  177 * (5763 / 177 : ℝ) ^ ((b - 3) / 4)

/-- Definitional unfolding of `henonScaledCount`. -/
theorem henonScaledCount_def (b : ℝ) :
    henonScaledCount b = 177 * (5763 / 177 : ℝ) ^ ((b - 3) / 4) :=
  rfl

/-- `henonScaledCount b` is strictly positive for every $b \in \mathbb{R}$. -/
theorem henonScaledCount_pos (b : ℝ) : 0 < henonScaledCount b := by
  rw [henonScaledCount_def]; positivity

/-- Exact reproduction of the first Table 1 endpoint ($b = 3$, $n = 177$). -/
@[simp]
theorem henonScaledCount_three : henonScaledCount 3 = 177 := by
  rw [henonScaledCount_def]; norm_num

/-- Exact reproduction of the final Table 1 endpoint ($b = 7$, $n = 5763$). -/
@[simp]
theorem henonScaledCount_seven : henonScaledCount 7 = 5763 := by
  rw [henonScaledCount_def]; norm_num

/-- Agreement of `henonScaledCount` with the Table 1 endpoint entries at indices $0$ and $4$. -/
theorem henonBoxCountData_endpoints :
    henonScaledCount (henonBoxCountData 0).1 = (henonBoxCountData 0).2 ∧
      henonScaledCount (henonBoxCountData 4).1 = (henonBoxCountData 4).2 := by
  simp [henonBoxCountData_def]

/-- Exact algebraic decomposition of the Section 4 box-counting scaling quotient for $b \neq 0$:
$\frac{\log_2(177 (5763/177)^{(b - 3)/4})}{\log_2(2^b)} =
\frac{\log_2(5763/177)}{4} + \frac{\log_2(177) - \frac{3}{4}\log_2(5763/177)}{b}$. -/
theorem henon_boxDim_ratio_eq {b : ℝ} (hb : b ≠ 0) :
    Real.logb 2 (henonScaledCount b) / Real.logb 2 (2 ^ b) =
      Real.logb 2 (5763 / 177) / 4 +
        (Real.logb 2 177 - 3 / 4 * Real.logb 2 (5763 / 177)) / b := by
  rw [henonScaledCount_def,
    Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 5763 / 177),
    Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)]
  field_simp [hb]; ring

/-- Asymptotic limit of the Section 4 box-counting dimension scaling model:
$\lim_{b \to \infty} \frac{\log_2(177 (5763/177)^{(b - 3)/4})}{\log_2(2^b)} =
\frac{1}{4}\log_2(5763/177)$. -/
theorem tendsto_henon_boxDim_estimate :
    Filter.Tendsto (fun b : ℝ ↦ Real.logb 2 (henonScaledCount b) / Real.logb 2 (2 ^ b))
      Filter.atTop (𝓝 (Real.logb 2 (5763 / 177) / 4)) := by
  have hcongr :
      (fun b : ℝ ↦ Real.logb 2 (henonScaledCount b) / Real.logb 2 (2 ^ b)) =ᶠ[Filter.atTop]
        fun b : ℝ ↦ Real.logb 2 (5763 / 177) / 4 +
          (Real.logb 2 177 - 3 / 4 * Real.logb 2 (5763 / 177)) / b := by
    filter_upwards [Filter.eventually_ne_atTop 0] with b hb
    exact henon_boxDim_ratio_eq hb
  refine Filter.Tendsto.congr' hcongr.symm ?_
  simpa only [add_zero, id_eq] using
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))

/-- Equivalence between `HasBoxDim A d` (defined via natural logarithms) and the base-2
logarithmic box-counting limit used in Section 4. -/
theorem hasBoxDim_iff_tendsto_logb {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ) :
    HasBoxDim A d ↔
      Filter.Tendsto
        (fun ε : ℝ ↦
          Real.logb 2 ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) / (-Real.logb 2 ε))
        (𝓝[>] 0) (𝓝 d) := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one two_pos (by norm_num)
  have hfun :
      (fun ε : ℝ ↦
          Real.logb 2 ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) / (-Real.logb 2 ε)) =
        fun ε : ℝ ↦
          Real.log ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) / (-Real.log ε) := by
    ext ε; rw [Real.logb, Real.logb, ← neg_div, div_div_div_cancel_right₀ hlog2]
  rw [hasBoxDim_iff, hfun]

private lemma tendsto_neg_logb_two_atTop :
    Filter.Tendsto (fun ε : ℝ ↦ -Real.logb 2 ε) (𝓝[>] 0) Filter.atTop := by
  have h2 := (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_mul_const
    (inv_pos.mpr (Real.log_pos one_lt_two))
  simpa [Function.comp_def, Real.logb, div_eq_mul_inv, neg_mul] using h2

private lemma henonScaledCount_ge_of_three_le {b : ℝ} (hb : 3 ≤ b) :
    (177 : ℝ) ≤ henonScaledCount b := by
  rw [henonScaledCount_def]
  have hpow : (1 : ℝ) ≤ (5763 / 177 : ℝ) ^ ((b - 3) / 4) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  linarith

private lemma logb_henonScaledCount_pos_of_three_le {b : ℝ} (hb : 3 ≤ b) :
    0 < Real.logb 2 (henonScaledCount b) :=
  Real.logb_pos one_lt_two (by linarith [henonScaledCount_ge_of_three_le hb])

/-- If the covering number of $A \subseteq \mathbb{R}^2$ at dyadic radius $2^{-b}$ agrees
asymptotically in $\log_2$ with `henonScaledCount b`, then $A$ has box-counting dimension
$\frac{1}{4}\log_2(5763 / 177)$. -/
theorem hasBoxDim_of_henonScaledCount_asymp {A : Set (EuclideanSpace ℝ (Fin 2))}
    (h_asymp : Filter.Tendsto
      (fun b : ℝ ↦
        Real.logb 2 ((Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A).toNat : ℝ) /
          Real.logb 2 (henonScaledCount b))
      Filter.atTop (𝓝 1)) :
    HasBoxDim A (Real.logb 2 (5763 / 177) / 4) := by
  have hprod :
      (fun b : ℝ ↦
          Real.logb 2 ((Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A).toNat : ℝ) /
            Real.logb 2 ((2 : ℝ) ^ b)) =ᶠ[Filter.atTop]
        fun b : ℝ ↦
          (Real.logb 2 ((Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A).toNat : ℝ) /
            Real.logb 2 (henonScaledCount b)) *
            (Real.logb 2 (henonScaledCount b) / Real.logb 2 ((2 : ℝ) ^ b)) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with b hb
    rw [div_mul_div_cancel₀ (logb_henonScaledCount_pos_of_three_le hb).ne']
  have htend_b :
      Filter.Tendsto
        (fun b : ℝ ↦
          Real.logb 2 ((Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A).toNat : ℝ) /
            Real.logb 2 ((2 : ℝ) ^ b))
        Filter.atTop (𝓝 (Real.logb 2 (5763 / 177) / 4)) := by
    refine Filter.Tendsto.congr' hprod.symm ?_
    simpa only [one_mul] using h_asymp.mul tendsto_henon_boxDim_estimate
  have hcomp := htend_b.comp tendsto_neg_logb_two_atTop
  have hcongr_eps :
      (fun ε : ℝ ↦
          Real.logb 2
              ((Metric.coveringNumber ((2 : ℝ) ^ (-(-Real.logb 2 ε))).toNNReal A).toNat : ℝ) /
            Real.logb 2 ((2 : ℝ) ^ (-Real.logb 2 ε))) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦
          Real.logb 2 ((Metric.coveringNumber ε.toNNReal A).toNat : ℝ) / (-Real.logb 2 ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hε,
      Real.logb_rpow two_pos (by norm_num)]
  exact (hasBoxDim_iff_tendsto_logb A _).mpr (hcomp.congr' hcongr_eps)

/-- If a bounded subset $A \subseteq \mathbb{R}^2$ has covering number matching the ceiling of the
Section 4 scaling count `henonScaledCount b` at dyadic radii $2^{-b}$ for large $b$, then $A$
has box-counting dimension $\frac{1}{4}\log_2(5763 / 177)$. -/
theorem hasBoxDim_of_coveringNumber_eq_henonScaledCount {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : ∀ᶠ b : ℝ in Filter.atTop,
      Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A = (⌈henonScaledCount b⌉₊ : ℕ∞)) :
    HasBoxDim A (Real.logb 2 (5763 / 177) / 4) := by
  refine hasBoxDim_of_henonScaledCount_asymp ?_
  have hden_tend :
      Filter.Tendsto (fun b : ℝ ↦ Real.logb 2 (henonScaledCount b)) Filter.atTop Filter.atTop := by
    have h_eq :
        (fun b : ℝ ↦ Real.logb 2 (henonScaledCount b)) = fun b : ℝ ↦
          Real.logb 2 177 + ((b - 3) / 4) * Real.logb 2 (5763 / 177) := by
      ext b
      rw [henonScaledCount_def,
        Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 5763 / 177)]
    rw [h_eq]
    have hc : 0 < Real.logb 2 (5763 / 177) := Real.logb_pos one_lt_two (by norm_num)
    have hb_raw :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (-3 : ℝ)))).atTop_mul_const
        (by norm_num : (0 : ℝ) < 1 / 4)
    have hb : Filter.Tendsto (fun b : ℝ ↦ (b - 3) / 4) Filter.atTop Filter.atTop :=
      hb_raw.congr fun b ↦ by
        simp only [id_eq]
        ring
    exact Filter.tendsto_atTop_add_const_left Filter.atTop (Real.logb 2 177) (hb.atTop_mul_const hc)
  have hlo : ∀ᶠ b : ℝ in Filter.atTop,
      (1 : ℝ) ≤ Real.logb 2 ((Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A).toNat : ℝ) /
        Real.logb 2 (henonScaledCount b) := by
    filter_upwards [hcov, Filter.eventually_ge_atTop (3 : ℝ)] with b hcb hb
    rw [hcb, ENat.toNat_natCast]
    exact (one_le_div (logb_henonScaledCount_pos_of_three_le hb)).mpr
      (Real.logb_le_logb_of_le one_lt_two (henonScaledCount_pos b) (Nat.le_ceil _))
  have hhi : ∀ᶠ b : ℝ in Filter.atTop,
      Real.logb 2 ((Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A).toNat : ℝ) /
          Real.logb 2 (henonScaledCount b) ≤
        1 + 1 / Real.logb 2 (henonScaledCount b) := by
    filter_upwards [hcov, Filter.eventually_ge_atTop (3 : ℝ)] with b hcb hb
    rw [hcb, ENat.toNat_natCast]
    have hlog_pos : 0 < Real.logb 2 (henonScaledCount b) :=
      logb_henonScaledCount_pos_of_three_le hb
    have hceil_pos : (0 : ℝ) < (⌈henonScaledCount b⌉₊ : ℝ) :=
      lt_of_lt_of_le (henonScaledCount_pos b) (Nat.le_ceil _)
    have hceil_le : (⌈henonScaledCount b⌉₊ : ℝ) ≤ 2 * henonScaledCount b := by
      have hlt := Nat.ceil_lt_add_one (henonScaledCount_pos b).le
      linarith [henonScaledCount_ge_of_three_le hb]
    have hlog_le : Real.logb 2 (⌈henonScaledCount b⌉₊ : ℝ) ≤
        1 + Real.logb 2 (henonScaledCount b) := by
      calc
        Real.logb 2 (⌈henonScaledCount b⌉₊ : ℝ)
          ≤ Real.logb 2 (2 * henonScaledCount b) :=
            Real.logb_le_logb_of_le one_lt_two hceil_pos hceil_le
        _ = Real.logb 2 2 + Real.logb 2 (henonScaledCount b) :=
            Real.logb_mul two_ne_zero (henonScaledCount_pos b).ne'
        _ = 1 + Real.logb 2 (henonScaledCount b) := by rw [Real.logb_self_eq_one one_lt_two]
    calc
      Real.logb 2 (⌈henonScaledCount b⌉₊ : ℝ) / Real.logb 2 (henonScaledCount b)
        ≤ (1 + Real.logb 2 (henonScaledCount b)) / Real.logb 2 (henonScaledCount b) :=
          div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = 1 + 1 / Real.logb 2 (henonScaledCount b) := by
          rw [add_div, div_self hlog_pos.ne', add_comm]
  have hupper_tend :
      Filter.Tendsto (fun b : ℝ ↦ 1 + 1 / Real.logb 2 (henonScaledCount b)) Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun b : ℝ ↦ 1 / Real.logb 2 (henonScaledCount b))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_tend
    simpa only [add_zero] using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend hlo hhi

/-- Hausdorff dimension upper bound for a bounded subset $A \subseteq \mathbb{R}^2$ satisfying the
Section 4 scaling count model:
$\dim_{\mathrm{H}}(A) \le \frac{1}{4}\log_2(5763 / 177)$. -/
theorem dimH_le_of_coveringNumber_eq_henonScaledCount {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Bornology.IsBounded A)
    (hcov : ∀ᶠ b : ℝ in Filter.atTop,
      Metric.coveringNumber ((2 : ℝ) ^ (-b)).toNNReal A = (⌈henonScaledCount b⌉₊ : ℕ∞)) :
    dimH A ≤ ENNReal.ofReal (Real.logb 2 (5763 / 177) / 4) :=
  dimH_le_of_hasBoxDim hA (hasBoxDim_of_coveringNumber_eq_henonScaledCount hcov)

/-- Strict lower bound on the Section 4 asymptotic limit:
$1.25 < \frac{1}{4}\log_2(5763 / 177)$. -/
theorem henon_asymptotic_limit_gt :
    (125 / 100 : ℝ) < Real.logb 2 (5763 / 177) / 4 := by
  have h5 : (5 : ℝ) < Real.logb 2 (5763 / 177) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]; norm_num
  linarith

/-- Strict upper bound on the Section 4 asymptotic limit:
$\frac{1}{4}\log_2(5763 / 177) < 1.26$. -/
theorem henon_asymptotic_limit_lt :
    Real.logb 2 (5763 / 177) / 4 < 126 / 100 := by
  have hpow : (5763 / 177 : ℝ) ^ (25 : ℕ) < (2 : ℝ) ^ (126 : ℕ) := by norm_num
  have hpow_r : (5763 / 177 : ℝ) ^ (25 : ℕ) < ((2 : ℝ) ^ (126 / 25 : ℝ)) ^ (25 : ℕ) := by
    calc
      (5763 / 177 : ℝ) ^ (25 : ℕ) < (2 : ℝ) ^ (126 : ℕ) := hpow
      _ = (2 : ℝ) ^ (((126 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((126 / 25 : ℝ) * (25 : ℝ)) := by
          rw [show ((126 : ℕ) : ℝ) = (126 / 25 : ℝ) * (25 : ℝ) by norm_num]
      _ = ((2 : ℝ) ^ (126 / 25 : ℝ)) ^ (25 : ℕ) := by
          rw [Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (126 / 25 : ℝ)) 25]
          norm_num
  have hlt : (5763 / 177 : ℝ) < (2 : ℝ) ^ (126 / 25 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg two_pos.le _)
      (by norm_num : (25 : ℕ) ≠ 0)).mp hpow_r
  have hlog : Real.logb 2 (5763 / 177) < 126 / 25 :=
    (Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)).mpr hlt
  linarith

/-- Two-sided enclosure of the Section 4 asymptotic limit:
$1.25 < \frac{1}{4}\log_2(5763 / 177) < 1.26$. -/
theorem henon_asymptotic_limit_bounds :
    (125 / 100 : ℝ) < Real.logb 2 (5763 / 177) / 4 ∧
      Real.logb 2 (5763 / 177) / 4 < 126 / 100 :=
  ⟨henon_asymptotic_limit_gt, henon_asymptotic_limit_lt⟩

/-- The exact asymptotic limit $\frac{1}{4}\log_2(5763 / 177)$ of the Section 4 scaling expression
is strictly less than, hence unequal to, the printed value $1.27$. -/
theorem henon_asymptotic_limit_ne_paper : Real.logb 2 (5763 / 177) / 4 ≠ 127 / 100 :=
  (henon_asymptotic_limit_lt.trans (by norm_num)).ne

end TableAndScalingEstimate

end

end Papers.arxiv_2410_07218
