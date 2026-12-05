module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, José M. Ramón, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Weighted Essentially Non-Oscillatory Shepard method",
   arXiv:2412.02286, https://arxiv.org/abs/2412.02286v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Smoothness Indicators for the WENO-Shepard Method

Formalization under standard Lean axioms of the local stencil construction, discrete linear
polynomial least-squares approximation, smoothness indicators $I_i$, and asymptotic order and jump
properties for the WENO-Shepard method:

1. **Local stencils (`stencil`)**: open-ball node neighborhoods $\mathcal{S}_i$ around each node
   $\mathbf{x}_i$, nonemptiness for positive radii, and Euclidean ball-packing cardinality bounds.
2. **Discrete polynomial least squares and smoothness indicators (`IsDiscretePolyLeastSquares`,
   `leastSquaresFitOn`, `smoothnessIndicatorOn`, `smoothnessIndicator`)**: existence and nodal
   uniqueness of discrete $\Pi_d(\mathbb{R}^n)$ least-squares fits via orthogonal projection in
   $\ell^2(\mathcal{S}_i)$, nonnegativity, exact vanishing on $\Pi_1(\mathbb{R}^n)$, and
   root-mean-square residual upper bounds.
3. **Smoothness and jump properties**: $O(h^2)$ decay of $I_i$ on smooth regions (for Lipschitz
   gradients and $C^2$ functions via first-order Taylor expansion) and $O(1)$ lower bounds across
   jump discontinuities on unisolvent sub-stencils.

## Main declarations

* **Stencils**: `Papers.arxiv_2412_02286.stencil`, `Papers.arxiv_2412_02286.stencil_def`,
  `Papers.arxiv_2412_02286.mem_stencil_iff`, `Papers.arxiv_2412_02286.self_mem_stencil`,
  `Papers.arxiv_2412_02286.card_stencil_pos`,
  `Papers.arxiv_2412_02286.stencil_subset_range`,
  `Papers.arxiv_2412_02286.card_stencil_le`.
* **Discrete least squares & smoothness indicators**:
  `Papers.arxiv_2412_02286.IsDiscretePolyLeastSquares`,
  `Papers.arxiv_2412_02286.evalSubspace`,
  `Papers.arxiv_2412_02286.leastSquaresFitOn`,
  `Papers.arxiv_2412_02286.smoothnessIndicatorOn`,
  `Papers.arxiv_2412_02286.smoothnessIndicator`,
  `Papers.arxiv_2412_02286.exists_isDiscretePolyLeastSquares`,
  `Papers.arxiv_2412_02286.eqOn_of_isDiscretePolyLeastSquares`,
  `Papers.arxiv_2412_02286.smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares`,
  `Papers.arxiv_2412_02286.smoothnessIndicatorOn_nonneg`,
  `Papers.arxiv_2412_02286.smoothnessIndicator_nonneg`,
  `Papers.arxiv_2412_02286.smoothnessIndicatorOn_eq_zero_of_mem_poly`,
  `Papers.arxiv_2412_02286.smoothnessIndicatorOn_le_rms_sub`.
* **Asymptotic smoothness and jump bounds**:
  `Papers.arxiv_2412_02286.affine_add_clm_mem_euclideanPolySubspace`,
  `Papers.arxiv_2412_02286.smoothnessIndicator_le_of_fderiv_lipschitz`,
  `Papers.arxiv_2412_02286.smoothnessIndicator_le_of_contDiffOn`,
  `Papers.arxiv_2412_02286.smoothnessIndicatorOn_ge_of_unisolvent_jump`,
  `Papers.arxiv_2412_02286.smoothnessIndicator_ge_of_unisolvent_jump`.

## Source correspondence

`nonlinearshepard_v3.tex` (`arXiv:2412.02286v3`):
* Stencils $\mathcal{S}_i$: `stencil`, `self_mem_stencil`, `card_stencil_pos`,
  `card_stencil_le`.
* Linear least squares over $\Pi_1(\mathbb{R}^n)$ and smoothness indicators $I_i$:
  `IsDiscretePolyLeastSquares`, `evalSubspace`, `leastSquaresFitOn`,
  `smoothnessIndicatorOn`, `smoothnessIndicator`, `exists_isDiscretePolyLeastSquares`,
  `eqOn_of_isDiscretePolyLeastSquares`, `smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares`.
* Property `\label{P1sm1d}` ($O(h^2)$ bound in smooth regions):
  `smoothnessIndicator_le_of_fderiv_lipschitz`, `smoothnessIndicator_le_of_contDiffOn`.
* Property `\label{P2sm1d}` ($O(1)$ lower bound across jump discontinuities):
  `smoothnessIndicatorOn_ge_of_unisolvent_jump`, `smoothnessIndicator_ge_of_unisolvent_jump`.

## Formalization Notes

Statement discrepancies in `arXiv:2412.02286v3` are documented with standing-assumption
counterexamples and sharp repairs in `README.md#formalization-notes`. In particular, Property
P2 (`\label{P2sm1d}`, asserting $I_i \nrightarrow 0$ as $h \to 0$ when a discontinuity crosses
$\mathcal{S}_i$) requires $\mathcal{S}_i$ to contain a $\Pi_1(\mathbb{R}^n)$-unisolvent sub-stencil
on one side of the discontinuity together with a node on the opposite side, since $(n + 1)$-node
jump-crossing stencils in $\mathbb{R}^n$ have $I_i = 0$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2412_02286

/-! ### 1. Local Stencils -/

section Stencils

/-- Local stencil $\mathcal{S}_i = \chi_N \cap B(\mathbf{x}_i, \delta)$ consisting of all
scattered nodes within open Euclidean distance $\delta$ of `nodes i`. -/
noncomputable def stencil {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (i : Fin N) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (Finset.univ.filter fun j ↦ ‖nodes j - nodes i‖ < δ).image nodes

/-- Definitional unfolding of `Papers.arxiv_2412_02286.stencil`. -/
theorem stencil_def {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (i : Fin N) :
    stencil nodes δ i = (Finset.univ.filter fun j ↦ ‖nodes j - nodes i‖ < δ).image nodes := rfl

/-- Membership characterization for `Papers.arxiv_2412_02286.stencil`. -/
@[simp, grind =]
theorem mem_stencil_iff {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ stencil nodes δ i ↔ ∃ j : Fin N, ‖nodes j - nodes i‖ < δ ∧ nodes j = y := by
  simp [stencil_def]

/-- For positive radius `0 < δ`, the center node `nodes i` belongs to `stencil nodes δ i`. -/
theorem self_mem_stencil {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin N) : nodes i ∈ stencil nodes δ i :=
  (mem_stencil_iff nodes δ i (nodes i)).mpr ⟨i, by simpa using hδ, rfl⟩

/-- For positive radius `0 < δ`, the stencil `stencil nodes δ i` has positive cardinality. -/
theorem card_stencil_pos {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hδ : 0 < δ) (i : Fin N) : 0 < (stencil nodes δ i).card :=
  Finset.Nonempty.card_pos ⟨nodes i, self_mem_stencil nodes hδ i⟩

/-- Every stencil is contained in `Set.range nodes`. -/
theorem stencil_subset_range {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (i : Fin N) : (stencil nodes δ i : Set (EuclideanSpace ℝ (Fin n))) ⊆ Set.range nodes := by
  rintro y hy
  obtain ⟨j, -, rfl⟩ := (mem_stencil_iff nodes δ i y).mp hy
  exact Set.mem_range_self j

/-- Euclidean ball-packing cardinality bound for local stencils: if `nodes` is injective with
separation radius at least `q > 0` and `0 ≤ δ`, then
`((stencil nodes δ i).card : ℝ) ≤ (1 + δ / q) ^ n`. -/
theorem card_stencil_le {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (hinj : Function.Injective nodes) {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 < q)
    (hq_sep : q ≤ Metric.separationRadius (Set.range nodes)) (i : Fin N) :
    ((stencil nodes δ i).card : ℝ) ≤ (1 + δ / q) ^ n := by
  classical
  let X : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image nodes
  have hX_coe : (X : Set (EuclideanSpace ℝ (Fin n))) = Set.range nodes := by
    simp [X]
  have hq_pos : 0 < Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin n))) :=
    hX_coe ▸ hq.trans_le hq_sep
  have hcard_eq : (stencil nodes δ i).card =
      (Finset.univ.filter fun j ↦ ‖nodes j - nodes i‖ < δ).card :=
    Finset.card_image_of_injective _ hinj
  have hle_filter : (Finset.univ.filter fun j ↦ ‖nodes j - nodes i‖ < δ).card ≤
      (X.filter fun y ↦ y ∈ Metric.ball (nodes i) δ).card := by
    refine Finset.card_le_card_of_injOn nodes (fun j hj ↦ ?_) hinj.injOn
    obtain ⟨-, hj_lt⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hj_lt)⟩
  have hcard_le : ((stencil nodes δ i).card : ℝ) ≤
      (1 + δ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin n)))) ^ n :=
    (Nat.cast_le.mpr (hcard_eq ▸ hle_filter)).trans
      (Metric.finset_card_filter_ball_le X hq_pos (nodes i) hδ)
  have hdiv : δ / Metric.separationRadius (X : Set (EuclideanSpace ℝ (Fin n))) ≤ δ / q :=
    div_le_div_of_nonneg_left hδ hq (hX_coe ▸ hq_sep)
  exact hcard_le.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)

end Stencils

/-! ### 2. Discrete Polynomial Least Squares and Smoothness Indicators -/

section SmoothnessIndicators

/-- Predicate asserting that `p` is a discrete $\ell^2$ least-squares approximation to `f` on `S`
among polynomials in `RadialBasis.euclideanPolySubspace n d`. -/
def IsDiscretePolyLeastSquares (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f p : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  p ∈ RadialBasis.euclideanPolySubspace n d ∧
    ∀ q ∈ RadialBasis.euclideanPolySubspace n d,
      ∑ y ∈ S, (f y - p y) ^ 2 ≤ ∑ y ∈ S, (f y - q y) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2412_02286.IsDiscretePolyLeastSquares`. -/
theorem isDiscretePolyLeastSquares_def (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f p : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDiscretePolyLeastSquares n d S f p =
      (p ∈ RadialBasis.euclideanPolySubspace n d ∧
        ∀ q ∈ RadialBasis.euclideanPolySubspace n d,
          ∑ y ∈ S, (f y - p y) ^ 2 ≤ ∑ y ∈ S, (f y - q y) ^ 2) := rfl

/-- Equivalence characterization of `Papers.arxiv_2412_02286.IsDiscretePolyLeastSquares`. -/
@[simp, grind =]
theorem isDiscretePolyLeastSquares_iff {n d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {f p : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDiscretePolyLeastSquares n d S f p ↔
      p ∈ RadialBasis.euclideanPolySubspace n d ∧
        ∀ q ∈ RadialBasis.euclideanPolySubspace n d,
          ∑ y ∈ S, (f y - p y) ^ 2 ≤ ∑ y ∈ S, (f y - q y) ^ 2 := Iff.rfl

/-- Subspace of `EuclideanSpace ℝ S` obtained by restricting multivariate polynomials in
`RadialBasis.euclideanPolySubspace n d` to the finite node set `S`. -/
def evalSubspace (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ S) :=
  LinearMap.range
    ({ toFun := fun p : RadialBasis.euclideanPolySubspace n d ↦
         WithLp.toLp 2 fun y : S ↦ (p : EuclideanSpace ℝ (Fin n) → ℝ) y.1
       map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
       map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl } :
      RadialBasis.euclideanPolySubspace n d →ₗ[ℝ] EuclideanSpace ℝ S)

/-- Definitional unfolding of `Papers.arxiv_2412_02286.evalSubspace`. -/
theorem evalSubspace_def (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))) :
    evalSubspace n d S =
      LinearMap.range
        ({ toFun := fun p : RadialBasis.euclideanPolySubspace n d ↦
             WithLp.toLp 2 fun y : S ↦ (p : EuclideanSpace ℝ (Fin n) → ℝ) y.1
           map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
           map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl } :
          RadialBasis.euclideanPolySubspace n d →ₗ[ℝ] EuclideanSpace ℝ S) := rfl

/-- Membership characterization for `Papers.arxiv_2412_02286.evalSubspace`. -/
@[simp, grind =]
theorem mem_evalSubspace_iff {n d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ S} :
    v ∈ evalSubspace n d S ↔
      ∃ p ∈ RadialBasis.euclideanPolySubspace n d, ∀ y : S, v y = p y.1 := by
  rw [evalSubspace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, hp, fun _ ↦ rfl⟩
  · rintro ⟨p, hp, hvp⟩
    exact ⟨⟨p, hp⟩, PiLp.ext fun y ↦ (hvp y).symm⟩

/-- Canonical nodal least-squares fit of `f` on `S` over `RadialBasis.euclideanPolySubspace n d`,
defined as the orthogonal projection of `(f y)_{y ∈ S}` onto `evalSubspace n d S`. -/
noncomputable def leastSquaresFitOn (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ S :=
  (evalSubspace n d S).starProjection (WithLp.toLp 2 fun y : S ↦ f y.1)

/-- Definitional unfolding of `Papers.arxiv_2412_02286.leastSquaresFitOn`. -/
theorem leastSquaresFitOn_def (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    leastSquaresFitOn n d S f =
      (evalSubspace n d S).starProjection (WithLp.toLp 2 fun y : S ↦ f y.1) := rfl

/-- The nodal least-squares fit belongs to `evalSubspace n d S`. -/
theorem leastSquaresFitOn_mem (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    leastSquaresFitOn n d S f ∈ evalSubspace n d S :=
  Submodule.starProjection_apply_mem (evalSubspace n d S) _

/-- Smoothness indicator $I_S(f) = |S|^{-1} \sum_{y \in S} |f(y) - p_S(y)|$ on a finite stencil
`S`, where $p_S$ is the discrete linear polynomial least-squares fit to `f` on `S`. -/
noncomputable def smoothnessIndicatorOn (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ y : S, |f y.1 - leastSquaresFitOn n 1 S f y|

/-- Definitional unfolding of `Papers.arxiv_2412_02286.smoothnessIndicatorOn`. -/
theorem smoothnessIndicatorOn_def (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    smoothnessIndicatorOn n S f =
      (S.card : ℝ)⁻¹ * ∑ y : S, |f y.1 - leastSquaresFitOn n 1 S f y| := rfl

/-- Node-centered WENO-Shepard smoothness indicator $I_i = I_{\mathcal{S}_i}(f)$ on the stencil
`stencil nodes δ i`. -/
noncomputable def smoothnessIndicator {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin N) : ℝ :=
  smoothnessIndicatorOn n (stencil nodes δ i) f

/-- Definitional unfolding of `Papers.arxiv_2412_02286.smoothnessIndicator`. -/
theorem smoothnessIndicator_def {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin N) :
    smoothnessIndicator nodes δ f i = smoothnessIndicatorOn n (stencil nodes δ i) f := rfl

private lemma sum_sq_eq_norm_sq_sub {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∑ y ∈ S, (f y - g y) ^ 2 =
      ‖(WithLp.toLp 2 fun y : S ↦ f y.1) - (WithLp.toLp 2 fun y : S ↦ g y.1)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Finset.sum_coe_sort S (fun y ↦ (f y - g y) ^ 2)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_sub_eq_norm_sq_leastSquaresFitOn_add {n d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {v : EuclideanSpace ℝ S} (hv : v ∈ evalSubspace n d S) :
    ‖(WithLp.toLp 2 fun y : S ↦ f y.1) - v‖ ^ 2 =
      ‖(WithLp.toLp 2 fun y : S ↦ f y.1) - leastSquaresFitOn n d S f‖ ^ 2 +
        ‖leastSquaresFitOn n d S f - v‖ ^ 2 := by
  have hinner :
      ⟪(WithLp.toLp 2 fun y : S ↦ f y.1) - leastSquaresFitOn n d S f,
        leastSquaresFitOn n d S f - v⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 fun y : S ↦ f y.1)
      (leastSquaresFitOn n d S f - v)
      ((evalSubspace n d S).sub_mem (leastSquaresFitOn_mem n d S f) hv)
  have hsplit : (WithLp.toLp 2 fun y : S ↦ f y.1) - v =
      ((WithLp.toLp 2 fun y : S ↦ f y.1) - leastSquaresFitOn n d S f) +
        (leastSquaresFitOn n d S f - v) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hsplit, norm_add_sq_real, hinner]
  ring

private lemma leastSquaresFitOn_eq_of_isDiscretePolyLeastSquares {n d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin n))} {f p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsDiscretePolyLeastSquares n d S f p) :
    ∀ y : S, leastSquaresFitOn n d S f y = p y.1 := by
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := mem_evalSubspace_iff.mp (leastSquaresFitOn_mem n d S f)
  let u : EuclideanSpace ℝ S := WithLp.toLp 2 fun y : S ↦ f y.1
  let vp : EuclideanSpace ℝ S := WithLp.toLp 2 fun y : S ↦ p y.1
  have hfit_eq : leastSquaresFitOn n d S f = WithLp.toLp 2 fun y : S ↦ p₀ y.1 :=
    PiLp.ext hp₀_eq
  have hvp_mem : vp ∈ evalSubspace n d S := mem_evalSubspace_iff.mpr ⟨p, hp.1, fun _ ↦ rfl⟩
  have hpyth := norm_sq_sub_eq_norm_sq_leastSquaresFitOn_add S f hvp_mem
  have hle : ‖u - vp‖ ^ 2 ≤ ‖u - leastSquaresFitOn n d S f‖ ^ 2 := by
    rw [← sum_sq_eq_norm_sq_sub S f p, hfit_eq, ← sum_sq_eq_norm_sq_sub S f p₀]
    exact hp.2 p₀ hp₀_mem
  have hdiff_eq : leastSquaresFitOn n d S f = vp := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hsq0 : ‖leastSquaresFitOn n d S f - vp‖ ^ 2 = 0 := by
      have : ‖u - vp‖ ^ 2 = ‖u - leastSquaresFitOn n d S f‖ ^ 2 +
          ‖leastSquaresFitOn n d S f - vp‖ ^ 2 := hpyth
      nlinarith [sq_nonneg ‖leastSquaresFitOn n d S f - vp‖]
    exact sq_eq_zero_iff.mp hsq0
  intro y
  rw [hdiff_eq]

/-- Existence of a discrete polynomial least-squares minimizer in
`RadialBasis.euclideanPolySubspace n d` on any finite node set `S`. -/
theorem exists_isDiscretePolyLeastSquares (n d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ p, IsDiscretePolyLeastSquares n d S f p := by
  obtain ⟨p, hp_mem, hp_eq⟩ := mem_evalSubspace_iff.mp (leastSquaresFitOn_mem n d S f)
  refine ⟨p, hp_mem, fun q hq_mem ↦ ?_⟩
  let vq : EuclideanSpace ℝ S := WithLp.toLp 2 fun y : S ↦ q y.1
  have hvq_mem : vq ∈ evalSubspace n d S := mem_evalSubspace_iff.mpr ⟨q, hq_mem, fun _ ↦ rfl⟩
  have hpyth := norm_sq_sub_eq_norm_sq_leastSquaresFitOn_add S f hvq_mem
  have hfit_eq : leastSquaresFitOn n d S f = WithLp.toLp 2 fun y : S ↦ p y.1 :=
    PiLp.ext hp_eq
  rw [sum_sq_eq_norm_sq_sub S f p, ← hfit_eq, sum_sq_eq_norm_sq_sub S f q, hpyth]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Any two discrete polynomial least-squares minimizers of `f` on `S` agree pointwise on `S`. -/
theorem eqOn_of_isDiscretePolyLeastSquares {n d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    {f p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₁ : IsDiscretePolyLeastSquares n d S f p₁)
    (hp₂ : IsDiscretePolyLeastSquares n d S f p₂) :
    Set.EqOn p₁ p₂ S := by
  intro y hy
  have h₁ := leastSquaresFitOn_eq_of_isDiscretePolyLeastSquares hp₁ ⟨y, hy⟩
  have h₂ := leastSquaresFitOn_eq_of_isDiscretePolyLeastSquares hp₂ ⟨y, hy⟩
  exact h₁.symm.trans h₂

/-- Representation of `smoothnessIndicatorOn n S f` via any discrete degree-`1` polynomial
least-squares minimizer `p`. -/
theorem smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares {n : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin n))} {f p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsDiscretePolyLeastSquares n 1 S f p) :
    smoothnessIndicatorOn n S f = (S.card : ℝ)⁻¹ * ∑ y ∈ S, |f y - p y| := by
  rw [smoothnessIndicatorOn_def, ← Finset.sum_coe_sort S (fun y ↦ |f y - p y|)]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [leastSquaresFitOn_eq_of_isDiscretePolyLeastSquares hp y]

/-- `smoothnessIndicatorOn` is nonnegative. -/
theorem smoothnessIndicatorOn_nonneg (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ smoothnessIndicatorOn n S f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `smoothnessIndicator` is nonnegative. -/
theorem smoothnessIndicator_nonneg {N n : ℕ} (nodes : Fin N → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin N) :
    0 ≤ smoothnessIndicator nodes δ f i :=
  smoothnessIndicatorOn_nonneg n (stencil nodes δ i) f

/-- Exact polynomial reproduction: if `f ∈ RadialBasis.euclideanPolySubspace n 1`, then
`smoothnessIndicatorOn n S f = 0`. -/
theorem smoothnessIndicatorOn_eq_zero_of_mem_poly {n : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin n))) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ RadialBasis.euclideanPolySubspace n 1) :
    smoothnessIndicatorOn n S f = 0 := by
  have hls : IsDiscretePolyLeastSquares n 1 S f f :=
    ⟨hf, fun _ _ ↦ by simp [Finset.sum_nonneg, sq_nonneg]⟩
  rw [smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hls]
  simp

/-- Root-mean-square residual bound: on any nonempty stencil `S`, for every
`q ∈ RadialBasis.euclideanPolySubspace n 1`,
`smoothnessIndicatorOn n S f ≤ Real.sqrt ((S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - q y) ^ 2)`. -/
theorem smoothnessIndicatorOn_le_rms_sub {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hS : S.Nonempty) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q ∈ RadialBasis.euclideanPolySubspace n 1) :
    smoothnessIndicatorOn n S f ≤ Real.sqrt ((S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - q y) ^ 2) := by
  obtain ⟨p, hp⟩ := exists_isDiscretePolyLeastSquares n 1 S f
  rw [smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hp]
  refine Real.le_sqrt_of_sq_le ?_
  have hm : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hw : ∑ _y ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm.ne']
  have hmean := Real.pow_arith_mean_le_arith_mean_pow S (fun _ ↦ (S.card : ℝ)⁻¹)
    (fun y ↦ |f y - p y|) (fun _ _ ↦ inv_nonneg.mpr hm.le) hw (fun _ _ ↦ abs_nonneg _) 2
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hmean
  have hsq_eq : ∑ y ∈ S, |f y - p y| ^ 2 = ∑ y ∈ S, (f y - p y) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ sq_abs _
  rw [hsq_eq] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_left (hp.2 q hq) (inv_nonneg.mpr hm.le))

end SmoothnessIndicators

/-! ### 3. Smoothness and Jump Properties (Properties P1 and P2) -/

section PropertiesP1P2

/-- Every affine function `y ↦ c₀ + L (y - x₀)` induced by a continuous linear functional
`L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ` belongs to `RadialBasis.euclideanPolySubspace n 1`. -/
theorem affine_add_clm_mem_euclideanPolySubspace {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    (fun y ↦ c₀ + L (y - x₀)) ∈ RadialBasis.euclideanPolySubspace n 1 := by
  have hL : (L : EuclideanSpace ℝ (Fin n) → ℝ) ∈ RadialBasis.euclideanPolySubspace n 1 := by
    have hexp : (L : EuclideanSpace ℝ (Fin n) → ℝ) =
        ∑ j : Fin n, L (EuclideanSpace.single j 1) •
          RadialBasis.euclideanMonomial n (Pi.single j 1) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        RadialBasis.euclideanMonomial_single_one]
      rw [L.apply_eq_sum_single y]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [hexp]
    refine (RadialBasis.euclideanPolySubspace n 1).sum_mem fun j _ ↦
      (RadialBasis.euclideanPolySubspace n 1).smul_mem _ ?_
    exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace
      (by classical simp [Pi.single_apply])
  have hsplit : (fun y ↦ c₀ + L (y - x₀)) =
      (fun _ ↦ c₀ - L x₀) + (L : EuclideanSpace ℝ (Fin n) → ℝ) := by
    ext y
    simp only [Pi.add_apply, map_sub]
    ring
  rw [hsplit]
  exact (RadialBasis.euclideanPolySubspace n 1).add_mem
    (RadialBasis.const_mem_euclideanPolySubspace n 1 (c₀ - L x₀)) hL

private lemma abs_sub_linear_taylor_le {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)} {r L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : DifferentiableOn ℝ f (Metric.ball x₀ r))
    (hlip : ∀ z ∈ Metric.ball x₀ r, ‖fderiv ℝ f z - fderiv ℝ f x₀‖ ≤ L * ‖z - x₀‖)
    (hy : y ∈ Metric.ball x₀ r) :
    |f y - (f x₀ + fderiv ℝ f x₀ (y - x₀))| ≤ (1 / 2 : ℝ) * L * ‖y - x₀‖ ^ 2 := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ f (x₀ + t • (y - x₀)) - f x₀ - t * fderiv ℝ f x₀ (y - x₀)
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ f (x₀ + t • (y - x₀)) - fderiv ℝ f x₀) (y - x₀)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hmem : x₀ + t • (y - x₀) ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
    have hf_at : DifferentiableAt ℝ f (x₀ + t • (y - x₀)) :=
      hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • (y - x₀)) (y - x₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x₀)).const_add x₀
    have h1 : HasDerivAt (fun s : ℝ ↦ f (x₀ + s • (y - x₀)) - f x₀)
        (fderiv ℝ f (x₀ + t • (y - x₀)) (y - x₀)) t :=
      (hf_at.hasFDerivAt.comp_hasDerivAt t hline).sub_const (f x₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ f x₀ (y - x₀))
        (fderiv ℝ f x₀ (y - x₀)) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ f x₀ (y - x₀))
    exact h1.sub h2
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t| ≤ (L * ‖y - x₀‖ ^ 2) * t := by
    intro t ht
    have hmem : x₀ + t • (y - x₀) ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
    calc |φ' t|
        = ‖(fderiv ℝ f (x₀ + t • (y - x₀)) - fderiv ℝ f x₀) (y - x₀)‖ := rfl
      _ ≤ ‖fderiv ℝ f (x₀ + t • (y - x₀)) - fderiv ℝ f x₀‖ * ‖y - x₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖(x₀ + t • (y - x₀)) - x₀‖) * ‖y - x₀‖ :=
          mul_le_mul_of_nonneg_right (hlip _ hmem) (norm_nonneg _)
      _ = (L * ‖y - x₀‖ ^ 2) * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          ring
  let M : ℝ := L * ‖y - x₀‖ ^ 2
  let B : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * M * t ^ 2
  have hB_cont : ContinuousOn B (Set.Icc 0 1) := by fun_prop
  have hB_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt B (M * t) (Set.Ici t) t := by
    intro t _
    have hsq : HasDerivAt B (M * t) t := by
      have hmul := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul ((1 / 2 : ℝ) * M)
      convert hmul using 1
      · ext s; dsimp [B]; ring
      · simp; ring
    exact hsq.hasDerivWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hupper : φ 1 ≤ (1 / 2 : ℝ) * M := by
    have h0 : φ 0 ≤ B 0 := by simp [φ, B]
    have hle := image_le_of_deriv_right_le_deriv_boundary hφ_cont
      (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) h0 hB_cont hB_deriv
      (fun t ht ↦ (le_abs_self (φ' t)).trans (hbound t ⟨ht.1, ht.2.le⟩))
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    simpa [B] using hle
  have hlower : -(1 / 2 : ℝ) * M ≤ φ 1 := by
    have h0 : (-φ) 0 ≤ B 0 := by simp [φ, B]
    have hle := image_le_of_deriv_right_le_deriv_boundary hφ_cont.neg
      (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).neg.hasDerivWithinAt) h0 hB_cont hB_deriv
      (fun t ht ↦ (neg_le_abs (φ' t)).trans (hbound t ⟨ht.1, ht.2.le⟩))
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
    simp only [Pi.neg_apply, B, one_pow, mul_one] at hle
    linarith
  have habs : |φ 1| ≤ (1 / 2 : ℝ) * M := abs_le.mpr ⟨by linarith, hupper⟩
  have hφ_eq : φ 1 = f y - (f x₀ + fderiv ℝ f x₀ (y - x₀)) := by
    simp only [φ, one_smul, add_sub_cancel, one_mul]
    ring
  simpa [hφ_eq, M, mul_assoc] using habs

/-- **Quadratic smoothness-indicator bound under Lipschitz gradient**: if `f` is differentiable on
`Metric.ball (nodes i) (c * h)` with `‖fderiv ℝ f y - fderiv ℝ f (nodes i)‖ ≤ L * ‖y - nodes i‖`
(`0 ≤ L`), then `smoothnessIndicator nodes (c * h) f i ≤ (1 / 2 : ℝ) * L * c ^ 2 * h ^ 2`. -/
theorem smoothnessIndicator_le_of_fderiv_lipschitz {N n : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) {c h L : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : DifferentiableOn ℝ f (Metric.ball (nodes i) (c * h)))
    (hlip : ∀ y ∈ Metric.ball (nodes i) (c * h),
      ‖fderiv ℝ f y - fderiv ℝ f (nodes i)‖ ≤ L * ‖y - nodes i‖) :
    smoothnessIndicator nodes (c * h) f i ≤ (1 / 2 : ℝ) * L * c ^ 2 * h ^ 2 := by
  let S := stencil nodes (c * h) i
  have hS : S.Nonempty := Finset.card_pos.mp (card_stencil_pos nodes (mul_pos hc hh) i)
  let p : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ f (nodes i) + fderiv ℝ f (nodes i) (y - nodes i)
  have hp : p ∈ RadialBasis.euclideanPolySubspace n 1 :=
    affine_add_clm_mem_euclideanPolySubspace (nodes i) (f (nodes i)) (fderiv ℝ f (nodes i))
  rw [smoothnessIndicator_def]
  refine (smoothnessIndicatorOn_le_rms_sub hS f hp).trans ?_
  let B : ℝ := (1 / 2 : ℝ) * L * c ^ 2 * h ^ 2
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ y ∈ S, (f y - p y) ^ 2 ≤ B ^ 2 := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := (mem_stencil_iff nodes (c * h) i y).mp hy
    have hmem : nodes j ∈ Metric.ball (nodes i) (c * h) :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hj)
    have habs : |f (nodes j) - p (nodes j)| ≤ B := by
      refine (abs_sub_linear_taylor_le hf hlip hmem).trans ?_
      have hsq : ‖nodes j - nodes i‖ ^ 2 ≤ (c * h) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hj.le 2
      calc (1 / 2 : ℝ) * L * ‖nodes j - nodes i‖ ^ 2
          ≤ (1 / 2 : ℝ) * L * (c * h) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = B := by simp only [B]; ring
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum : (S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - p y) ^ 2 ≤ B ^ 2 := by
    have hm : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    calc (S.card : ℝ)⁻¹ * ∑ y ∈ S, (f y - p y) ^ 2
        ≤ (S.card : ℝ)⁻¹ * ∑ _y ∈ S, B ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hm.le)
      _ = B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hB)

/-- **Quadratic smoothness-indicator bound for $C^2$ functions**: if `f` is $C^2$ on
`Metric.ball (nodes i) (c * h)` with `‖iteratedFDeriv ℝ 2 f y‖ ≤ M₂` for all
`y ∈ Metric.ball (nodes i) (c * h)`, then
`smoothnessIndicator nodes (c * h) f i ≤ (1 / 2 : ℝ) * M₂ * c ^ 2 * h ^ 2`. -/
theorem smoothnessIndicator_le_of_contDiffOn {N n : ℕ}
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) {c h M₂ : ℝ}
    (hc : 0 < c) (hh : 0 < h) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball (nodes i) (c * h)))
    (hM₂ : ∀ y ∈ Metric.ball (nodes i) (c * h), ‖iteratedFDeriv ℝ 2 f y‖ ≤ M₂) :
    smoothnessIndicator nodes (c * h) f i ≤ (1 / 2 : ℝ) * M₂ * c ^ 2 * h ^ 2 := by
  have hr : 0 < c * h := mul_pos hc hh
  have hM₂_nonneg : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hM₂ (nodes i) (Metric.mem_ball_self hr))
  have hf_diff : DifferentiableOn ℝ f (Metric.ball (nodes i) (c * h)) :=
    hf.differentiableOn (by norm_num)
  have hfd_cd : ContDiffOn ℝ 1 (fderivWithin ℝ f (Metric.ball (nodes i) (c * h)))
      (Metric.ball (nodes i) (c * h)) :=
    hf.fderivWithin Metric.isOpen_ball.uniqueDiffOn le_rfl
  have hfd_diff : DifferentiableOn ℝ (fderivWithin ℝ f (Metric.ball (nodes i) (c * h)))
      (Metric.ball (nodes i) (c * h)) :=
    hfd_cd.differentiableOn one_ne_zero
  have hlip : ∀ y ∈ Metric.ball (nodes i) (c * h),
      ‖fderiv ℝ f y - fderiv ℝ f (nodes i)‖ ≤ M₂ * ‖y - nodes i‖ := by
    intro y hy
    have hbound : ∀ z ∈ Metric.ball (nodes i) (c * h),
        ‖fderivWithin ℝ (fderivWithin ℝ f (Metric.ball (nodes i) (c * h)))
          (Metric.ball (nodes i) (c * h)) z‖ ≤ M₂ := by
      intro z hz
      rw [← norm_iteratedFDerivWithin_one _ (Metric.isOpen_ball.uniqueDiffOn z hz),
        norm_iteratedFDerivWithin_fderivWithin Metric.isOpen_ball.uniqueDiffOn hz,
        iteratedFDerivWithin_of_isOpen 2 Metric.isOpen_ball hz]
      exact hM₂ z hz
    have hmv := (convex_ball (nodes i) (c * h)).norm_image_sub_le_of_norm_fderivWithin_le
      hfd_diff hbound (Metric.mem_ball_self hr) hy
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy,
      fderivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr)] at hmv
    exact hmv
  exact smoothnessIndicator_le_of_fderiv_lipschitz nodes i hc hh hM₂_nonneg hf_diff hlip

/-- **Jump-crossing smoothness-indicator lower bound on a general stencil**: if `S` contains a
$\Pi_1(\mathbb{R}^n)$-unisolvent sub-stencil `τ` where `f` agrees with `f₁` (with oscillation at
most `M₁ * (c * h)` relative to `y₀ ∈ S`), while `f y₀ = f₂ y₀` has jump `Δ ≤ |f₁ y₀ - f₂ y₀|`,
and `(1 + Λ) * M₁ * c * h ≤ Δ / 2`, then
`Δ / (2 * (1 + Λ) * M_card) ≤ smoothnessIndicatorOn n S f`. -/
theorem smoothnessIndicatorOn_ge_of_unisolvent_jump {n : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    (a : EuclideanSpace ℝ (Fin n)) {c h σ₀ M₁ Δ M_card : ℝ}
    (hh : 0 < h) (hσ : 0 < σ₀)
    {τ S : Finset (EuclideanSpace ℝ (Fin n))} (hτS : τ ⊆ S)
    (hcard : τ.card = (n + 1).choose 1)
    (hmin : σ₀ ≤
      (Shepard.scaledVandermonde B a h τ).toEuclideanLin.singularValues ((n + 1).choose 1 - 1))
    (hτ_ball : ∀ z ∈ τ, z ∈ Metric.closedBall a (c * h))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀S : y₀ ∈ S)
    (hy₀_ball : y₀ ∈ Metric.closedBall a (c * h))
    {f f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_τ : ∀ z ∈ τ, f z = f₁ z)
    (hf₁_lip : ∀ z ∈ τ, |f₁ z - f₁ y₀| ≤ M₁ * (c * h))
    (hf_y₀ : f y₀ = f₂ y₀)
    (hΔ : Δ ≤ |f₁ y₀ - f₂ y₀|)
    (hcard_S : (S.card : ℝ) ≤ M_card)
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2) :
    Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * M_card) ≤ smoothnessIndicatorOn n S f := by
  have huni := Shepard.isStencilUnisolvent_of_minSingularValue_pos B a hh hσ hcard hmin
  let Λ : ℝ := Shepard.lebesgueBound B c σ₀
  have hτ_ne : τ.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.choose_pos (Nat.le_add_left 1 n)
  obtain ⟨z₀, hz₀⟩ := hτ_ne
  have hch_nonneg : 0 ≤ c * h :=
    dist_nonneg.trans (Metric.mem_closedBall.mp (hτ_ball z₀ hz₀))
  have hc_nonneg : 0 ≤ c := nonneg_of_mul_nonneg_left hch_nonneg hh
  have h1Λ : 1 ≤ Λ := Shepard.one_le_lebesgueBound B a hc_nonneg hh hσ hcard hmin
  have h1Λ_pos : 0 < 1 + Λ := by linarith
  have hM₁_nonneg : 0 ≤ M₁ * (c * h) := (abs_nonneg _).trans (hf₁_lip z₀ hz₀)
  have hΔ_nonneg : 0 ≤ Δ := by
    have hmul : 0 ≤ (1 + Λ) * M₁ * c * h := by
      have : (1 + Λ) * M₁ * c * h = (1 + Λ) * (M₁ * (c * h)) := by ring
      rw [this]
      exact mul_nonneg h1Λ_pos.le hM₁_nonneg
    linarith
  obtain ⟨p, hp⟩ := exists_isDiscretePolyLeastSquares n 1 S f
  rw [smoothnessIndicatorOn_eq_of_isDiscretePolyLeastSquares hp]
  let E : ℝ := ∑ y ∈ S, |f y - p y|
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ f₁ y₀
  have hg₀_mem : g₀ ∈ RadialBasis.euclideanPolySubspace n 1 :=
    RadialBasis.const_mem_euclideanPolySubspace n 1 (f₁ y₀)
  have hdiff_eq : p y₀ - f₁ y₀ = Shepard.polyInterp n 1 τ (p - g₀) y₀ := by
    rw [Shepard.polyInterp_sub, Shepard.polyInterp_eq_self_of_mem huni hp.1,
      Shepard.polyInterp_eq_self_of_mem huni hg₀_mem]
    rfl
  have hτ_bound : ∀ z ∈ τ, |(p - g₀) z| ≤ E + M₁ * (c * h) := by
    intro z hz
    have hfz_le : |f z - p z| ≤ E :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y - p y)) (hτS hz)
    have htri1 : |(p z - f z) + (f z - f₁ z) + (f₁ z - f₁ y₀)| ≤
        |(p z - f z) + (f z - f₁ z)| + |f₁ z - f₁ y₀| := abs_add_le _ _
    have htri2 : |(p z - f z) + (f z - f₁ z)| ≤ |p z - f z| + |f z - f₁ z| := abs_add_le _ _
    have hsplit : (p - g₀) z = (p z - f z) + (f z - f₁ z) + (f₁ z - f₁ y₀) := by
      change p z - f₁ y₀ = _
      ring
    rw [hsplit]
    have h0 : |f z - f₁ z| = 0 := by rw [hf_τ z hz, sub_self, abs_zero]
    rw [abs_sub_comm (p z) (f z), h0] at htri2
    linarith [hf₁_lip z hz]
  have hp_y₀ : |p y₀ - f₁ y₀| ≤ Λ * (E + M₁ * (c * h)) := by
    rw [hdiff_eq]
    exact Shepard.abs_polyInterp_le_lebesgueBound B a hh hσ (add_nonneg hE_nonneg hM₁_nonneg)
      hcard hmin hτ_bound hy₀_ball
  have hy₀_le : |f y₀ - p y₀| ≤ E :=
    Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y - p y)) hy₀S
  have hΔ_le : Δ ≤ (1 + Λ) * E + Δ / 2 := by
    have htri : |f₁ y₀ - f₂ y₀| ≤ |p y₀ - f₁ y₀| + |f y₀ - p y₀| := by
      rw [← hf_y₀]
      calc |f₁ y₀ - f y₀|
          = |(f₁ y₀ - p y₀) + (p y₀ - f y₀)| := by ring_nf
        _ ≤ |f₁ y₀ - p y₀| + |p y₀ - f y₀| := abs_add_le _ _
        _ = |p y₀ - f₁ y₀| + |f y₀ - p y₀| := by
            rw [abs_sub_comm (f₁ y₀) (p y₀), abs_sub_comm (p y₀) (f y₀)]
    have hΛ_mul : Λ * (M₁ * (c * h)) ≤ (1 + Λ) * (M₁ * (c * h)) :=
      mul_le_mul_of_nonneg_right (by linarith) hM₁_nonneg
    have hsmall' : (1 + Λ) * (M₁ * (c * h)) ≤ Δ / 2 := by
      simpa [Λ, mul_assoc] using hsmall
    linarith
  have hE_ge : Δ / (2 * (1 + Λ)) ≤ E := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨y₀, hy₀S⟩)
  have hinv_le : M_card⁻¹ ≤ (S.card : ℝ)⁻¹ := inv_anti₀ hS_pos hcard_S
  have hdiv_eq : Δ / (2 * (1 + Λ) * M_card) = M_card⁻¹ * (Δ / (2 * (1 + Λ))) := by field_simp
  rw [hdiv_eq]
  exact mul_le_mul hinv_le hE_ge (div_nonneg hΔ_nonneg (by positivity)) (inv_nonneg.mpr hS_pos.le)

/-- **Jump-crossing smoothness-indicator lower bound on a node-centered stencil**: on a
quasi-uniform point set with separation radius at least `q₀ * h` (`0 < q₀`), if
`stencil nodes (c * h) i` contains a $\Pi_1(\mathbb{R}^n)$-unisolvent sub-stencil `τ` on one side
of a jump discontinuity and a node `y₀` on the other side, then
`smoothnessIndicator nodes (c * h) f i` admits the $h$-independent lower bound
`Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n)`. -/
theorem smoothnessIndicator_ge_of_unisolvent_jump {N n : ℕ} {ιB : Type*}
    [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace n 1))
    (nodes : Fin N → EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective nodes) (i : Fin N)
    {c h σ₀ q₀ M₁ Δ : ℝ} (hh : 0 < h) (hσ : 0 < σ₀) (hq₀ : 0 < q₀)
    (hq₀_sep : q₀ * h ≤ Metric.separationRadius (Set.range nodes))
    {τ : Finset (EuclideanSpace ℝ (Fin n))} (hτS : τ ⊆ stencil nodes (c * h) i)
    (hcard : τ.card = (n + 1).choose 1)
    (hmin : σ₀ ≤
      (Shepard.scaledVandermonde B (nodes i) h τ).toEuclideanLin.singularValues
        ((n + 1).choose 1 - 1))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀S : y₀ ∈ stencil nodes (c * h) i)
    {f f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_τ : ∀ z ∈ τ, f z = f₁ z)
    (hf₁_lip : ∀ z ∈ τ, |f₁ z - f₁ y₀| ≤ M₁ * (c * h))
    (hf_y₀ : f y₀ = f₂ y₀)
    (hΔ : Δ ≤ |f₁ y₀ - f₂ y₀|)
    (hsmall : (1 + Shepard.lebesgueBound B c σ₀) * M₁ * c * h ≤ Δ / 2) :
    Δ / (2 * (1 + Shepard.lebesgueBound B c σ₀) * (1 + c / q₀) ^ n) ≤
      smoothnessIndicator nodes (c * h) f i := by
  have hmem_ball : ∀ z ∈ stencil nodes (c * h) i, z ∈ Metric.closedBall (nodes i) (c * h) := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := (mem_stencil_iff nodes (c * h) i z).mp hz
    exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hj.le)
  have hch_nonneg : 0 ≤ c * h :=
    dist_nonneg.trans (Metric.mem_closedBall.mp (hmem_ball y₀ hy₀S))
  have hcard_S : ((stencil nodes (c * h) i).card : ℝ) ≤ (1 + c / q₀) ^ n := by
    have hle := card_stencil_le nodes hinj hch_nonneg (mul_pos hq₀ hh) hq₀_sep i
    rwa [mul_div_mul_right c q₀ hh.ne'] at hle
  rw [smoothnessIndicator_def]
  exact smoothnessIndicatorOn_ge_of_unisolvent_jump B (nodes i) hh hσ hτS hcard hmin
    (fun z hz ↦ hmem_ball z (hτS hz)) hy₀S (hmem_ball y₀ hy₀S)
    hf_τ hf₁_lip hf_y₀ hΔ hcard_S hsmall

end PropertiesP1P2

end Papers.arxiv_2412_02286
