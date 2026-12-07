module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v2), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Lie.BiInvariant
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Geometry.MetricLieGroup.QuadraticCurvature

/-!
# Quasi-Einstein and Near-Horizon Equations on Unimodular Lie Groups

This module formalizes the near-horizon geometry / $m$-quasi-Einstein equation (with transverse
tensor $B$) on Riemannian manifolds and unimodular Lie groups, establishing the adjoint-trace
divergence identity, the Killing property of the horizon vector field, Codazzi/umbilic
specializations, and the bridge between smooth left-invariant fields on Lie groups and metric
Lie algebras.

## Main declarations

* `Papers.arxiv_2409_00910.IsNearHorizonGeometry`: the near-horizon geometry equation
  $\mathrm{Ric} + \frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m}X^\flat\otimes X^\flat =
  \Lambda\gamma + \kappa B$ on a smooth Riemannian manifold.
* `Papers.arxiv_2409_00910.IsAlgebraicNearHorizon`: the left-invariant specialization of the
  near-horizon geometry equation on a finite-dimensional real metric Lie algebra.
* `Papers.arxiv_2409_00910.lemma2_4`: for a left-invariant symmetric $(0,2)$-tensor $T$ and a
  left-invariant vector field $X$ on a unimodular metric Lie algebra,
  $\mathrm{tr}_\gamma(T \circ \mathrm{ad}_X) = \langle X, \mathrm{div}_\gamma T \rangle$.
* `Papers.arxiv_2409_00910.corollary2_5`: $\mathrm{tr}_\gamma(\mathrm{Ric} \circ \mathrm{ad}_X)
  = 0$ on a unimodular metric Lie algebra.
* `Papers.arxiv_2409_00910.corollary2_6`: trace identity
  $\mathrm{tr}_\gamma((\frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m}X^\flat\otimes X^\flat)
  \circ \mathrm{ad}_X) = \kappa \langle X, \mathrm{div}_\gamma B \rangle$.
* `Papers.arxiv_2409_00910.proposition2_7`: if $\kappa \langle X, \mathrm{div}_\gamma B \rangle
  = 0$ on a unimodular Lie group with left-invariant $(\gamma, X, B)$ and $m \ne 0$, then $X$ is a
  Killing vector field.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v2`):
* `\label{eq1.1}`: `IsNearHorizonGeometry`, `IsAlgebraicNearHorizon`,
  `isNearHorizonGeometry_mulInvariant_iff`.
* `\label{lemma2.4}` (`\label{eq2.7}`–`\label{eq2.11}`):
  `sum_metricLeviCivita_basis_self_eq_zero`, `lemma2_4`.
* `\label{corollary2.5}`: `innerAlgDivergence_metricRicci_eq_zero`,
  `corollary2_5`.
* `\label{corollary2.6}` (`\label{eq2.13}`–`\label{eq2.14}`): `corollary2_6`.
* `\label{proposition2.7}` (`\label{eq2.15}`–`\label{eq2.19}`):
  `algTraceCompAd_nearHorizonQuad_eq`, `proposition2_7`, `proposition2_7_manifold`,
  `innerAlgDivergence_eq_zero_of_isCodazzi`, `innerAlgDivergence_innerSL_eq_zero`,
  `innerAlgDivergence_eq_neg_half_inner_lieDeriv`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section ManifoldEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **Near-horizon geometry / $m$-quasi-Einstein equation**: $m \ne 0$, and a
smooth vector field $X$ and symmetric $(0,2)$-tensor field $B$ on a smooth Riemannian manifold
$(M, \gamma)$ satisfy
$\mathrm{Ric} + \frac{1}{2}\mathcal{L}_X\gamma - \frac{1}{m}X^\flat \otimes X^\flat =
\Lambda\gamma + \kappa B$. -/
structure IsNearHorizonGeometry (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Π x : M, TangentSpace I x) (m Λ κ : ℝ)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : Prop where
  /-- The quasi-Einstein parameter $m$ is nonzero (matching $\frac{1}{m}$ in `\label{eq1.1}`). -/
  m_ne_zero : m ≠ 0
  /-- The vector field $X$ is smooth. -/
  contMDiff_field : CMDiff ∞ (T% X)
  /-- The transverse $(0,2)$-tensor $B$ is pointwise symmetric. -/
  symm_transverse : ∀ (x : M) (u v : TangentSpace I x), B x u v = B x v u
  /-- Pointwise near-horizon equation at every $x \in M$ and $u, v \in T_x M$. -/
  equation : ∀ (x : M) (u v : TangentSpace I x),
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
      (1 / 2 : ℝ) * TauCeti.Manifold.lieDerivMetric I X x u v -
      (1 / m : ℝ) * (inner ℝ (X x) u * inner ℝ (X x) v) =
    Λ * inner ℝ u v + κ * B x u v

end ManifoldEquation

section LieAlgebraOperations

variable {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Algebraic near-horizon equation** on a finite-dimensional real metric Lie algebra $L$,
corresponding to left-invariant $(\gamma, X, B)$ and $m \ne 0$ in `\label{eq1.1}`. -/
@[expose]
def IsAlgebraicNearHorizon (ξ : L) (m Λ κ : ℝ) (B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) : Prop :=
  m ≠ 0 ∧ (∀ u v : L, B₀ u v = B₀ v u) ∧
    ∀ u v : L,
      LieAlgebra.metricRicci u v +
        (1 / 2 : ℝ) * (⟪LieAlgebra.metricLeviCivita u ξ, v⟫ +
          ⟪u, LieAlgebra.metricLeviCivita v ξ⟫) -
        (1 / m : ℝ) * (⟪ξ, u⟫ * ⟪ξ, v⟫) =
      Λ * ⟪u, v⟫ + κ * B₀ u v

/-- Algebraic Lie derivative of the metric along $\xi \in L$:
$(\mathcal{L}_\xi \gamma)(u, v) = \langle \nabla_u \xi, v \rangle + \langle u, \nabla_v \xi \rangle
= -(\langle [\xi, u], v \rangle + \langle u, [\xi, v] \rangle)$. -/
def algLieDerivMetric (ξ u v : L) : ℝ :=
  ⟪LieAlgebra.metricLeviCivita u ξ, v⟫ + ⟪u, LieAlgebra.metricLeviCivita v ξ⟫

theorem algLieDerivMetric_def (ξ u v : L) :
    algLieDerivMetric ξ u v =
      ⟪LieAlgebra.metricLeviCivita u ξ, v⟫ + ⟪u, LieAlgebra.metricLeviCivita v ξ⟫ := by
  rfl

theorem algLieDerivMetric_eq_neg_inner_lie (ξ u v : L) :
    algLieDerivMetric ξ u v = -(⟪⁅ξ, u⁆, v⟫ + ⟪u, ⁅ξ, v⁆⟫) := by
  rw [algLieDerivMetric_def, real_inner_comm (y := u),
    LieAlgebra.inner_metricLeviCivita, LieAlgebra.inner_metricLeviCivita,
    ← _root_.lie_skew u ξ, ← _root_.lie_skew v ξ,
    ← _root_.lie_skew ξ v, ← _root_.lie_skew u v, inner_neg_left, inner_neg_left,
    inner_neg_left, inner_neg_left, inner_neg_left, inner_neg_right,
    real_inner_comm (x := u)]
  ring

theorem algLieDerivMetric_comm (ξ u v : L) :
    algLieDerivMetric ξ u v = algLieDerivMetric ξ v u := by
  rw [algLieDerivMetric_def, algLieDerivMetric_def,
    real_inner_comm (LieAlgebra.metricLeviCivita u ξ), real_inner_comm u]
  ring

/-- Bundled symmetric bilinear form for `algLieDerivMetric ξ`. -/
def algLieDerivMetricBilin (ξ : L) : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (algLieDerivMetric ξ)
    (fun u₁ u₂ v ↦ by
      simp only [algLieDerivMetric_def, LieAlgebra.metricLeviCivita_add_left, inner_add_left];
      ring)
    (fun c u v ↦ by
      simp only [algLieDerivMetric_def, LieAlgebra.metricLeviCivita_smul_left,
        real_inner_smul_left]; ring)
    (fun u v₁ v₂ ↦ by
      simp only [algLieDerivMetric_def, LieAlgebra.metricLeviCivita_add_left, inner_add_right];
      ring)
    (fun c u v ↦ by
      simp only [algLieDerivMetric_def, LieAlgebra.metricLeviCivita_smul_left,
        real_inner_smul_right]; ring)

@[simp]
theorem algLieDerivMetricBilin_apply (ξ u v : L) :
    algLieDerivMetricBilin ξ u v = algLieDerivMetric ξ u v := by rfl

/-- Trace contraction $\mathrm{tr}_\gamma(T \circ \mathrm{ad}_x) = \sum_i T([x, e_i], e_i)$
for a bilinear form $T$ on $L$. -/
def algTraceCompAd (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (x : L) : ℝ :=
  let b := stdOrthonormalBasis ℝ L
  ∑ i, T ⁅x, b i⁆ (b i)

theorem algTraceCompAd_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L)
    (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (x : L) :
    algTraceCompAd T x = ∑ i, T ⁅x, b i⁆ (b i) := by
  classical
  let b₀ := stdOrthonormalBasis ℝ L
  change ∑ k, T ⁅x, b₀ k⁆ (b₀ k) = ∑ i, T ⁅x, b i⁆ (b i)
  have hb₀ (k : Fin (Module.finrank ℝ L)) : b₀ k = ∑ i, ⟪b i, b₀ k⟫ • b i :=
    (b.sum_repr' (b₀ k)).symm
  have horth (i j : ι) : ∑ k, ⟪b i, b₀ k⟫ * ⟪b j, b₀ k⟫ = ⟪b i, b j⟫ := by
    simpa only [real_inner_comm (b₀ _)] using b₀.sum_inner_mul_inner (b i) (b j)
  have hexp (k : Fin (Module.finrank ℝ L)) :
      T ⁅x, b₀ k⁆ (b₀ k) = ∑ i, ∑ j, ⟪b i, b₀ k⟫ * (⟪b j, b₀ k⟫ * T ⁅x, b i⁆ (b j)) := by
    have h1 : T ⁅x, b₀ k⁆ (b₀ k) = ∑ i, ⟪b i, b₀ k⟫ * T ⁅x, b i⁆ (b₀ k) := by
      calc
        T ⁅x, b₀ k⁆ (b₀ k) = T ⁅x, ∑ i, ⟪b i, b₀ k⟫ • b i⁆ (b₀ k) :=
          congrArg (fun z ↦ T ⁅x, z⁆ (b₀ k)) (hb₀ k)
        _ = ∑ i, ⟪b i, b₀ k⟫ * T ⁅x, b i⁆ (b₀ k) := by
              simp only [lie_sum, lie_smul, map_sum, map_smul, LinearMap.sum_apply,
                LinearMap.smul_apply, smul_eq_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ⟪b i, b₀ k⟫ * T ⁅x, b i⁆ (b₀ k)
          = ⟪b i, b₀ k⟫ * T ⁅x, b i⁆ (∑ j, ⟪b j, b₀ k⟫ • b j) :=
            congrArg (fun z ↦ ⟪b i, b₀ k⟫ * T ⁅x, b i⁆ z) (hb₀ k)
      _ = ∑ j, ⟪b i, b₀ k⟫ * (⟪b j, b₀ k⟫ * T ⁅x, b i⁆ (b j)) := by
            simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    ∑ k, T ⁅x, b₀ k⁆ (b₀ k)
        = ∑ k, ∑ i, ∑ j, ⟪b i, b₀ k⟫ * (⟪b j, b₀ k⟫ * T ⁅x, b i⁆ (b j)) :=
          Finset.sum_congr rfl fun k _ ↦ hexp k
    _ = ∑ i, ∑ j, T ⁅x, b i⁆ (b j) * ∑ k, ⟪b i, b₀ k⟫ * ⟪b j, b₀ k⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i, T ⁅x, b i⁆ (b i) := by
          simp only [horth, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Covariant derivative $(\nabla_w T)(u, v) = -T(\nabla_w u, v) - T(u, \nabla_w v)$ of a
left-invariant $(0,2)$-tensor $T$ on $L$. -/
def algCovDerivBilin (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (w u v : L) : ℝ :=
  -T (LieAlgebra.metricLeviCivita w u) v - T u (LieAlgebra.metricLeviCivita w v)

theorem algCovDerivBilin_def (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (w u v : L) :
    algCovDerivBilin T w u v =
      -T (LieAlgebra.metricLeviCivita w u) v - T u (LieAlgebra.metricLeviCivita w v) := by
  rfl

/-- Metric divergence pairing $\langle x, \mathrm{div}_\gamma T \rangle =
\sum_i (\nabla_{e_i} T)(x, e_i)$. -/
def innerAlgDivergence (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (x : L) : ℝ :=
  let b := stdOrthonormalBasis ℝ L
  ∑ i, algCovDerivBilin T (b i) x (b i)

theorem innerAlgDivergence_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L)
    (T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (x : L) :
    innerAlgDivergence T x = ∑ i, algCovDerivBilin T (b i) x (b i) := by
  classical
  let b₀ := stdOrthonormalBasis ℝ L
  change ∑ k, algCovDerivBilin T (b₀ k) x (b₀ k) = ∑ i, algCovDerivBilin T (b i) x (b i)
  have hb₀ (k : Fin (Module.finrank ℝ L)) : b₀ k = ∑ i, ⟪b i, b₀ k⟫ • b i :=
    (b.sum_repr' (b₀ k)).symm
  have horth (i j : ι) : ∑ k, ⟪b i, b₀ k⟫ * ⟪b j, b₀ k⟫ = ⟪b i, b j⟫ := by
    simpa only [real_inner_comm (b₀ _)] using b₀.sum_inner_mul_inner (b i) (b j)
  let D : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun w z ↦ algCovDerivBilin T w x z)
      (fun w₁ w₂ z ↦ by
        simp only [algCovDerivBilin, LieAlgebra.metricLeviCivita_add_left, map_add,
          LinearMap.add_apply]; ring)
      (fun c w z ↦ by
        simp only [algCovDerivBilin, LieAlgebra.metricLeviCivita_smul_left, map_smul,
          LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun w z₁ z₂ ↦ by
        simp only [algCovDerivBilin, LieAlgebra.metricLeviCivita_add_right, map_add]; ring)
      (fun c w z ↦ by
        simp only [algCovDerivBilin, LieAlgebra.metricLeviCivita_smul_right, map_smul,
          smul_eq_mul]; ring)
  change ∑ k, D (b₀ k) (b₀ k) = ∑ i, D (b i) (b i)
  have hexp (k : Fin (Module.finrank ℝ L)) :
      D (b₀ k) (b₀ k) = ∑ i, ∑ j, ⟪b i, b₀ k⟫ * (⟪b j, b₀ k⟫ * D (b i) (b j)) := by
    have h1 : D (b₀ k) (b₀ k) = ∑ i, ⟪b i, b₀ k⟫ * D (b i) (b₀ k) := by
      calc
        D (b₀ k) (b₀ k) = D (∑ i, ⟪b i, b₀ k⟫ • b i) (b₀ k) :=
          congrArg (fun z ↦ D z (b₀ k)) (hb₀ k)
        _ = ∑ i, ⟪b i, b₀ k⟫ * D (b i) (b₀ k) := by
              simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
                smul_eq_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ⟪b i, b₀ k⟫ * D (b i) (b₀ k)
          = ⟪b i, b₀ k⟫ * D (b i) (∑ j, ⟪b j, b₀ k⟫ • b j) :=
            congrArg (fun z ↦ ⟪b i, b₀ k⟫ * D (b i) z) (hb₀ k)
      _ = ∑ j, ⟪b i, b₀ k⟫ * (⟪b j, b₀ k⟫ * D (b i) (b j)) := by
            simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    ∑ k, D (b₀ k) (b₀ k)
        = ∑ k, ∑ i, ∑ j, ⟪b i, b₀ k⟫ * (⟪b j, b₀ k⟫ * D (b i) (b j)) :=
          Finset.sum_congr rfl fun k _ ↦ hexp k
    _ = ∑ i, ∑ j, D (b i) (b j) * ∑ k, ⟪b i, b₀ k⟫ * ⟪b j, b₀ k⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i, D (b i) (b i) := by
          simp only [horth, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Equation `\label{eq2.9}`: for any symmetric bilinear form $T$ and $x \in L$,
$\sum_i (\nabla_x T)(e_i, e_i) = 0$ because $\nabla_x$ is skew-adjoint. -/
theorem sum_algCovDerivBilin_diag_eq_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L)
    {T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hT : ∀ u v : L, T u v = T v u) (x : L) :
    ∑ i, algCovDerivBilin T x (b i) (b i) = 0 := by
  classical
  have h1 : ∀ i, algCovDerivBilin T x (b i) (b i) =
      -2 * ∑ j, ⟪LieAlgebra.metricLeviCivita x (b i), b j⟫ * T (b j) (b i) := by
    intro i
    have hexp : LieAlgebra.metricLeviCivita x (b i) =
        ∑ j, ⟪b j, LieAlgebra.metricLeviCivita x (b i)⟫ • b j :=
      (b.sum_repr' (LieAlgebra.metricLeviCivita x (b i))).symm
    have hTexp : T (LieAlgebra.metricLeviCivita x (b i)) (b i) =
        ∑ j, ⟪LieAlgebra.metricLeviCivita x (b i), b j⟫ * T (b j) (b i) := by
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        real_inner_comm (b _)]
    simp only [algCovDerivBilin, hT (b i), hTexp]; ring
  simp_rw [h1, ← Finset.mul_sum]
  suffices hzero : ∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita x (b i), b j⟫ * T (b j) (b i) = 0 by
    rw [hzero, mul_zero]
  have hswap :
      ∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita x (b i), b j⟫ * T (b j) (b i) =
        ∑ i, ∑ j, -(⟪LieAlgebra.metricLeviCivita x (b i), b j⟫ * T (b j) (b i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hskew := LieAlgebra.inner_metricLeviCivita_add x (b j) (b i)
    rw [real_inner_comm (y := b j)] at hskew
    have hTeq : T (b i) (b j) = T (b j) (b i) := hT (b i) (b j)
    rw [hTeq]
    linear_combination T (b j) (b i) * hskew
  simp only [Finset.sum_neg_distrib] at hswap
  linarith

/-- Equation `\label{eq2.10}`: before invoking unimodularity,
$\mathrm{tr}_\gamma(T \circ \mathrm{ad}_x) = \langle x, \mathrm{div}_\gamma T \rangle +
\sum_i T(x, \nabla_{e_i} e_i)$. -/
theorem algTraceCompAd_eq_innerAlgDivergence_add {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ L) {T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hT : ∀ u v : L, T u v = T v u)
    (x : L) :
    algTraceCompAd T x =
      innerAlgDivergence T x + ∑ i, T x (LieAlgebra.metricLeviCivita (b i) (b i)) := by
  rw [algTraceCompAd_eq_sum b, innerAlgDivergence_eq_sum b]
  have hterm (i : ι) :
      T ⁅x, b i⁆ (b i) =
        -(1 / 2 : ℝ) * algCovDerivBilin T x (b i) (b i) +
          algCovDerivBilin T (b i) x (b i) +
          T x (LieAlgebra.metricLeviCivita (b i) (b i)) := by
    have htor : ⁅x, b i⁆ =
        LieAlgebra.metricLeviCivita x (b i) - LieAlgebra.metricLeviCivita (b i) x :=
      (LieAlgebra.metricLeviCivita_sub_swap x (b i)).symm
    have h1 : T (LieAlgebra.metricLeviCivita x (b i)) (b i) =
        T (b i) (LieAlgebra.metricLeviCivita x (b i)) := hT _ _
    have h2 : T (LieAlgebra.metricLeviCivita (b i) x) (b i) =
        T (b i) (LieAlgebra.metricLeviCivita (b i) x) := hT _ _
    rw [htor, map_sub, LinearMap.sub_apply]
    simp only [algCovDerivBilin, h1, h2]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_algCovDerivBilin_diag_eq_zero b hT x]
  ring

/-- Equation `\label{eq2.11}`: on a unimodular finite-dimensional metric Lie algebra,
$\sum_i \nabla_{e_i} e_i = 0$ in every orthonormal basis $\{e_i\}$. -/
theorem sum_metricLeviCivita_basis_self_eq_zero [LieAlgebra.IsUnimodular ℝ L]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) :
    ∑ i, LieAlgebra.metricLeviCivita (b i) (b i) = 0 := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_zero_right]
  have hinner := algTraceCompAd_eq_innerAlgDivergence_add b (T := innerₗ L)
    (fun u v ↦ by simp only [innerₗ_apply_apply]; exact real_inner_comm v u) x
  have htr : algTraceCompAd (innerₗ L) x = 0 := by
    rw [algTraceCompAd_eq_sum b]
    have ht := LieAlgebra.trace_ad_eq_zero (R := ℝ) (L := L) x
    rw [LinearMap.trace_eq_sum_inner _ b] at ht
    simpa only [innerₗ_apply_apply, real_inner_comm (b _), LieAlgebra.ad_apply] using ht
  have hdiv : innerAlgDivergence (innerₗ L) x = 0 := by
    rw [innerAlgDivergence_eq_sum b]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [algCovDerivBilin, innerₗ_apply_apply]
    have hmc := LieAlgebra.inner_metricLeviCivita_add (b i) x (b i)
    linear_combination -hmc
  have hsum : (∑ i, (innerₗ L) x (LieAlgebra.metricLeviCivita (b i) (b i))) =
      ⟪x, ∑ i, LieAlgebra.metricLeviCivita (b i) (b i)⟫ := by
    simp only [innerₗ_apply_apply, inner_sum]
  linarith

/-- **Lemma 2.4**: on a unimodular finite-dimensional metric
Lie algebra, $\mathrm{tr}_\gamma(T \circ \mathrm{ad}_x) = \langle x, \mathrm{div}_\gamma T \rangle$
for every symmetric bilinear form $T$. -/
theorem lemma2_4 [LieAlgebra.IsUnimodular ℝ L] {T : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hT : ∀ u v : L, T u v = T v u) (x : L) :
    algTraceCompAd T x = innerAlgDivergence T x := by
  let b := stdOrthonormalBasis ℝ L
  rw [algTraceCompAd_eq_innerAlgDivergence_add b hT x]
  have hsum : ∑ i, T x (LieAlgebra.metricLeviCivita (b i) (b i)) =
      T x (∑ i, LieAlgebra.metricLeviCivita (b i) (b i)) :=
    (map_sum (T x) _ _).symm
  rw [hsum, sum_metricLeviCivita_basis_self_eq_zero b, map_zero, add_zero]

/-- Algebraic covariant derivative of the Riemann curvature tensor on a metric Lie algebra:
$(\nabla_w R)(u, v) z = \nabla_w(R(u, v) z) - R(\nabla_w u, v) z - R(u, \nabla_w v) z -
R(u, v)(\nabla_w z)$. -/
private def algCovDerivCurv (w u v z : L) : L :=
  LieAlgebra.metricLeviCivita w (LieAlgebra.metricCurvature u v z) -
    LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita w u) v z -
    LieAlgebra.metricCurvature u (LieAlgebra.metricLeviCivita w v) z -
    LieAlgebra.metricCurvature u v (LieAlgebra.metricLeviCivita w z)

/-- Algebraic second Bianchi identity:
$(\nabla_w R)(u, v) z + (\nabla_u R)(v, w) z + (\nabla_v R)(w, u) z = 0$. -/
private theorem algCovDerivCurv_cyclic_eq_zero (w u v z : L) :
    algCovDerivCurv w u v z + algCovDerivCurv u v w z + algCovDerivCurv v w u z = 0 := by
  have hbr (a b c : L) :
      LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita a b) c z +
        LieAlgebra.metricCurvature b (LieAlgebra.metricLeviCivita a c) z +
        LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita b c) a z +
        LieAlgebra.metricCurvature c (LieAlgebra.metricLeviCivita b a) z +
        LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita c a) b z +
        LieAlgebra.metricCurvature a (LieAlgebra.metricLeviCivita c b) z =
      LieAlgebra.metricCurvature ⁅a, b⁆ c z +
        LieAlgebra.metricCurvature ⁅b, c⁆ a z +
        LieAlgebra.metricCurvature ⁅c, a⁆ b z := by
    have hsub (x y q : L) :
        LieAlgebra.metricCurvature (x - y) q z =
          LieAlgebra.metricCurvature x q z - LieAlgebra.metricCurvature y q z := by
      rw [LieAlgebra.metricCurvature_swap (x - y) q, LieAlgebra.metricCurvature_swap x q,
        LieAlgebra.metricCurvature_swap y q, LieAlgebra.metricCurvature_def,
        LieAlgebra.metricCurvature_def, LieAlgebra.metricCurvature_def]
      simp only [LieAlgebra.metricLeviCivita_sub_left, LieAlgebra.metricLeviCivita_sub_right,
        lie_sub]
      abel
    rw [LieAlgebra.metricCurvature_swap b (LieAlgebra.metricLeviCivita a c),
      LieAlgebra.metricCurvature_swap c (LieAlgebra.metricLeviCivita b a),
      LieAlgebra.metricCurvature_swap a (LieAlgebra.metricLeviCivita c b)]
    have e1 : LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita a b) c z -
        LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita b a) c z =
        LieAlgebra.metricCurvature ⁅a, b⁆ c z := by
      rw [← hsub, LieAlgebra.metricLeviCivita_sub_swap]
    have e2 : LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita b c) a z -
        LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita c b) a z =
        LieAlgebra.metricCurvature ⁅b, c⁆ a z := by
      rw [← hsub, LieAlgebra.metricLeviCivita_sub_swap]
    have e3 : LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita c a) b z -
        LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita a c) b z =
        LieAlgebra.metricCurvature ⁅c, a⁆ b z := by
      rw [← hsub, LieAlgebra.metricLeviCivita_sub_swap]
    rw [← e1, ← e2, ← e3]
    abel
  have hjac :
      LieAlgebra.metricLeviCivita ⁅w, ⁅u, v⁆⁆ z +
        LieAlgebra.metricLeviCivita ⁅u, ⁅v, w⁆⁆ z +
        LieAlgebra.metricLeviCivita ⁅v, ⁅w, u⁆⁆ z = 0 := by
    have hsum :
        LieAlgebra.metricLeviCivita ⁅w, ⁅u, v⁆⁆ z +
          LieAlgebra.metricLeviCivita ⁅u, ⁅v, w⁆⁆ z +
          LieAlgebra.metricLeviCivita ⁅v, ⁅w, u⁆⁆ z =
        LieAlgebra.metricLeviCivita (⁅w, ⁅u, v⁆⁆ + ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅w, u⁆⁆) z := by
      simp only [LieAlgebra.metricLeviCivita_add_left]
    rw [hsum, lie_jacobi, LieAlgebra.metricLeviCivita_zero_left]
  simp only [algCovDerivCurv]
  have hrearr :
      (LieAlgebra.metricLeviCivita w (LieAlgebra.metricCurvature u v z) -
          LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita w u) v z -
          LieAlgebra.metricCurvature u (LieAlgebra.metricLeviCivita w v) z -
          LieAlgebra.metricCurvature u v (LieAlgebra.metricLeviCivita w z)) +
        (LieAlgebra.metricLeviCivita u (LieAlgebra.metricCurvature v w z) -
          LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita u v) w z -
          LieAlgebra.metricCurvature v (LieAlgebra.metricLeviCivita u w) z -
          LieAlgebra.metricCurvature v w (LieAlgebra.metricLeviCivita u z)) +
        (LieAlgebra.metricLeviCivita v (LieAlgebra.metricCurvature w u z) -
          LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita v w) u z -
          LieAlgebra.metricCurvature w (LieAlgebra.metricLeviCivita v u) z -
          LieAlgebra.metricCurvature w u (LieAlgebra.metricLeviCivita v z)) =
      (LieAlgebra.metricLeviCivita w (LieAlgebra.metricCurvature u v z) +
          LieAlgebra.metricLeviCivita u (LieAlgebra.metricCurvature v w z) +
          LieAlgebra.metricLeviCivita v (LieAlgebra.metricCurvature w u z)) -
        (LieAlgebra.metricCurvature u v (LieAlgebra.metricLeviCivita w z) +
          LieAlgebra.metricCurvature v w (LieAlgebra.metricLeviCivita u z) +
          LieAlgebra.metricCurvature w u (LieAlgebra.metricLeviCivita v z)) -
        (LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita w u) v z +
          LieAlgebra.metricCurvature u (LieAlgebra.metricLeviCivita w v) z +
          LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita u v) w z +
          LieAlgebra.metricCurvature v (LieAlgebra.metricLeviCivita u w) z +
          LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita v w) u z +
          LieAlgebra.metricCurvature w (LieAlgebra.metricLeviCivita v u) z) := by
    abel
  rw [hrearr, hbr w u v, LieAlgebra.metricCurvature_swap ⁅w, u⁆ v,
    LieAlgebra.metricCurvature_swap ⁅u, v⁆ w, LieAlgebra.metricCurvature_swap ⁅v, w⁆ u]
  simp only [LieAlgebra.metricCurvature_def, LieAlgebra.metricLeviCivita_sub_right]
  calc
    _ = -(LieAlgebra.metricLeviCivita ⁅w, ⁅u, v⁆⁆ z +
          LieAlgebra.metricLeviCivita ⁅u, ⁅v, w⁆⁆ z +
          LieAlgebra.metricLeviCivita ⁅v, ⁅w, u⁆⁆ z) := by abel
    _ = 0 := by rw [hjac, neg_zero]

private theorem inner_algCovDerivCurv_swap_first_and_last (w a c d e : L) :
    ⟪algCovDerivCurv w a c d, e⟫ = ⟪algCovDerivCurv w c a e, d⟫ := by
  have hsym (u₁ u₂ u₃ u₄ : L) :
      ⟪LieAlgebra.metricCurvature u₁ u₂ u₃, u₄⟫ = ⟪LieAlgebra.metricCurvature u₂ u₁ u₄, u₃⟫ := by
    change LieAlgebra.metricRiemann4 u₁ u₂ u₃ u₄ = LieAlgebra.metricRiemann4 u₂ u₁ u₄ u₃
    rw [LieAlgebra.metricRiemann4_swap_left u₁ u₂, LieAlgebra.metricRiemann4_swap_right u₂ u₁,
      neg_neg]
  have hmc1 := LieAlgebra.inner_metricLeviCivita_add w (LieAlgebra.metricCurvature a c d) e
  have hmc2 := LieAlgebra.inner_metricLeviCivita_add w (LieAlgebra.metricCurvature c a e) d
  simp only [algCovDerivCurv, inner_sub_left]
  linarith [hsym a c d e, hsym (LieAlgebra.metricLeviCivita w a) c d e,
    hsym a (LieAlgebra.metricLeviCivita w c) d e,
    hsym a c (LieAlgebra.metricLeviCivita w d) e,
    hsym a c d (LieAlgebra.metricLeviCivita w e)]

private theorem algCovDerivBilin_metricRicciBilin (w u v : L) :
    let b := stdOrthonormalBasis ℝ L
    algCovDerivBilin LieAlgebra.metricRicciBilin w u v =
      ∑ i, ⟪algCovDerivCurv w (b i) u v, b i⟫ := by
  let b := stdOrthonormalBasis ℝ L
  simp only [algCovDerivBilin, LieAlgebra.metricRicciBilin_apply,
    LieAlgebra.metricRicci_eq_sum_inner b, algCovDerivCurv, inner_sub_left,
    Finset.sum_sub_distrib]
  have hskew :
      ∑ i, ⟪LieAlgebra.metricLeviCivita w (LieAlgebra.metricCurvature (b i) u v), b i⟫ -
        ∑ i, ⟪LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita w (b i)) u v, b i⟫ = 0 := by
    have h1 : ∀ i,
        ⟪LieAlgebra.metricLeviCivita w (LieAlgebra.metricCurvature (b i) u v), b i⟫ =
          ∑ j, ⟪LieAlgebra.metricLeviCivita w (b j), b i⟫ *
            ⟪b j, LieAlgebra.metricCurvature (b i) u v⟫ := by
      intro i
      have hexp : LieAlgebra.metricCurvature (b i) u v =
          ∑ j, ⟪b j, LieAlgebra.metricCurvature (b i) u v⟫ • b j :=
        (b.sum_repr' (LieAlgebra.metricCurvature (b i) u v)).symm
      have hlin : ∀ s : Finset (Fin (Module.finrank ℝ L)),
          ⟪LieAlgebra.metricLeviCivita w
            (∑ j ∈ s, ⟪b j, LieAlgebra.metricCurvature (b i) u v⟫ • b j), b i⟫ =
          ∑ j ∈ s, ⟪b j, LieAlgebra.metricCurvature (b i) u v⟫ *
            ⟪LieAlgebra.metricLeviCivita w (b j), b i⟫ := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, LieAlgebra.metricLeviCivita_add_right,
              LieAlgebra.metricLeviCivita_smul_right, inner_add_left, real_inner_smul_left,
              ih, Finset.sum_insert ha]
      conv_lhs => rw [hexp, hlin]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∀ i,
        ⟪LieAlgebra.metricCurvature (LieAlgebra.metricLeviCivita w (b i)) u v, b i⟫ =
          ∑ j, ⟪LieAlgebra.metricLeviCivita w (b i), b j⟫ *
            ⟪b i, LieAlgebra.metricCurvature (b j) u v⟫ := by
      intro i
      have hexp : LieAlgebra.metricLeviCivita w (b i) =
          ∑ j, ⟪b j, LieAlgebra.metricLeviCivita w (b i)⟫ • b j :=
        (b.sum_repr' (LieAlgebra.metricLeviCivita w (b i))).symm
      have hlin : ∀ s : Finset (Fin (Module.finrank ℝ L)),
          ⟪LieAlgebra.metricCurvature
            (∑ j ∈ s, ⟪b j, LieAlgebra.metricLeviCivita w (b i)⟫ • b j) u v, b i⟫ =
          ∑ j ∈ s, ⟪b j, LieAlgebra.metricLeviCivita w (b i)⟫ *
            ⟪LieAlgebra.metricCurvature (b j) u v, b i⟫ := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [LieAlgebra.metricCurvature_def]
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, LieAlgebra.metricCurvature_add_first,
              LieAlgebra.metricCurvature_smul_first, inner_add_left, real_inner_smul_left,
              ih, Finset.sum_insert ha]
      conv_lhs => rw [hexp, hlin]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm (b j), real_inner_comm (b i)]
    simp_rw [h1, h2]
    have hswap :
        ∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita w (b i), b j⟫ *
          ⟪b i, LieAlgebra.metricCurvature (b j) u v⟫ =
        ∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita w (b j), b i⟫ *
          ⟪b j, LieAlgebra.metricCurvature (b i) u v⟫ := by
      rw [Finset.sum_comm]
    rw [hswap, sub_self]
  have hswap3 :
      ∑ i, ⟪LieAlgebra.metricCurvature (b i) u (LieAlgebra.metricLeviCivita w v), b i⟫ =
        ∑ i, ⟪b i, LieAlgebra.metricCurvature (b i) u (LieAlgebra.metricLeviCivita w v)⟫ :=
    Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  have hswap4 :
      ∑ i, ⟪LieAlgebra.metricCurvature (b i) (LieAlgebra.metricLeviCivita w u) v, b i⟫ =
        ∑ i, ⟪b i, LieAlgebra.metricCurvature (b i) (LieAlgebra.metricLeviCivita w u) v⟫ :=
    Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  linarith

/-- Twice-contracted second Bianchi identity on a metric Lie algebra:
$\mathrm{div}\,\mathrm{Ric} = 0$ since scalar curvature is constant. -/
theorem innerAlgDivergence_metricRicci_eq_zero (x : L) :
    innerAlgDivergence LieAlgebra.metricRicciBilin x = 0 := by
  let b := stdOrthonormalBasis ℝ L
  rw [innerAlgDivergence_eq_sum b]
  simp_rw [algCovDerivBilin_metricRicciBilin]
  have hbi :
      ∑ j, ∑ i, (⟪algCovDerivCurv (b j) (b i) x (b j), b i⟫ +
        ⟪algCovDerivCurv (b i) x (b j) (b j), b i⟫ +
        ⟪algCovDerivCurv x (b j) (b i) (b j), b i⟫) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hc := congrArg (fun q ↦ ⟪q, b i⟫) (algCovDerivCurv_cyclic_eq_zero (b j) (b i) x (b j))
    simpa only [inner_add_left, inner_zero_left] using hc
  have hterm1 :
      ∑ j, ∑ i, ⟪algCovDerivCurv (b j) (b i) x (b j), b i⟫ =
        ∑ j, ∑ i, ⟪algCovDerivCurv (b i) x (b j) (b j), b i⟫ := by
    have hs : ∀ j i,
        ⟪algCovDerivCurv (b j) (b i) x (b j), b i⟫ =
          ⟪algCovDerivCurv (b j) x (b i) (b i), b j⟫ := fun j i ↦
      inner_algCovDerivCurv_swap_first_and_last (b j) (b i) x (b j) (b i)
    simp_rw [hs]
    rw [Finset.sum_comm]
  have hterm3 :
      ∑ j, ∑ i, ⟪algCovDerivCurv x (b j) (b i) (b j), b i⟫ = 0 := by
    have hneg : ∀ j i,
        ⟪algCovDerivCurv x (b j) (b i) (b j), b i⟫ =
          -⟪algCovDerivCurv x (b i) (b j) (b j), b i⟫ := by
      intro j i
      simp only [algCovDerivCurv, LieAlgebra.metricCurvature_swap (b j) (b i),
        LieAlgebra.metricCurvature_swap (LieAlgebra.metricLeviCivita x (b j)) (b i),
        LieAlgebra.metricCurvature_swap (b j) (LieAlgebra.metricLeviCivita x (b i)),
        LieAlgebra.metricLeviCivita_neg_right, inner_sub_left, inner_neg_left]
      ring
    simp_rw [hneg, Finset.sum_neg_distrib]
    have hdiag :
        ∑ j, ∑ i, ⟪algCovDerivCurv x (b i) (b j) (b j), b i⟫ =
          ∑ j, algCovDerivBilin LieAlgebra.metricRicciBilin x (b j) (b j) :=
      Finset.sum_congr rfl fun j _ ↦ (algCovDerivBilin_metricRicciBilin x (b j) (b j)).symm
    rw [hdiag, sum_algCovDerivBilin_diag_eq_zero b LieAlgebra.metricRicci_symm x, neg_zero]
  simp only [Finset.sum_add_distrib] at hbi
  linarith

/-- **Corollary 2.5**: on a unimodular metric Lie
algebra, $\mathrm{tr}_\gamma(\mathrm{Ric} \circ \mathrm{ad}_x) = 0$. -/
theorem corollary2_5 [LieAlgebra.IsUnimodular ℝ L] (x : L) :
    algTraceCompAd LieAlgebra.metricRicciBilin x = 0 := by
  rw [lemma2_4 LieAlgebra.metricRicci_symm x, innerAlgDivergence_metricRicci_eq_zero x]

/-- The quadratic soliton tensor $q = \frac{1}{2}\mathcal{L}_\xi\gamma - \frac{1}{m}\xi^\flat
\otimes \xi^\flat$ on a metric Lie algebra. -/
def nearHorizonQuadBilin (ξ : L) (m : ℝ) : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (1 / 2 : ℝ) * algLieDerivMetric ξ u v - (1 / m : ℝ) * (⟪ξ, u⟫ * ⟪ξ, v⟫))
    (fun u₁ u₂ v ↦ by
      simp only [← algLieDerivMetricBilin_apply, map_add, LinearMap.add_apply, inner_add_right];
      ring)
    (fun c u v ↦ by
      simp only [← algLieDerivMetricBilin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        real_inner_smul_right]; ring)
    (fun u v₁ v₂ ↦ by
      simp only [← algLieDerivMetricBilin_apply, map_add, inner_add_right]; ring)
    (fun c u v ↦ by
      simp only [← algLieDerivMetricBilin_apply, map_smul, smul_eq_mul, real_inner_smul_right];
      ring)

@[simp]
theorem nearHorizonQuadBilin_apply (ξ : L) (m : ℝ) (u v : L) :
    nearHorizonQuadBilin ξ m u v =
      (1 / 2 : ℝ) * algLieDerivMetric ξ u v - (1 / m : ℝ) * (⟪ξ, u⟫ * ⟪ξ, v⟫) := by
  rfl

theorem nearHorizonQuadBilin_symm (ξ : L) (m : ℝ) (u v : L) :
    nearHorizonQuadBilin ξ m u v = nearHorizonQuadBilin ξ m v u := by
  simp only [nearHorizonQuadBilin_apply, algLieDerivMetric_comm]; ring

/-- **Corollary 2.6** (`\label{corollary2.6}`, `\label{eq2.13}`–`\label{eq2.14}`): on a unimodular
metric Lie algebra solving the algebraic near-horizon equation,
$\mathrm{tr}_\gamma((\frac{1}{2}\mathcal{L}_\xi\gamma - \frac{1}{m}\xi^\flat \otimes \xi^\flat)
\circ \mathrm{ad}_\xi) = \kappa \langle \xi, \mathrm{div}_\gamma B \rangle$. -/
theorem corollary2_6 [LieAlgebra.IsUnimodular ℝ L] {ξ : L} {m Λ κ : ℝ}
    {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hnh : IsAlgebraicNearHorizon ξ m Λ κ B₀) :
    algTraceCompAd (nearHorizonQuadBilin ξ m) ξ = κ * innerAlgDivergence B₀ ξ := by
  let b := stdOrthonormalBasis ℝ L
  have htr_ric : ∑ i, LieAlgebra.metricRicciBilin ⁅ξ, b i⁆ (b i) = 0 := by
    simpa only [algTraceCompAd_eq_sum b] using corollary2_5 ξ
  have htr_g : ∑ i, (innerₗ L) ⁅ξ, b i⁆ (b i) = 0 := by
    have hg0 : algTraceCompAd (innerₗ L) ξ = 0 := by
      rw [lemma2_4 (fun u v ↦ real_inner_comm v u) ξ, innerAlgDivergence_eq_sum b]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [algCovDerivBilin, innerₗ_apply_apply]
      have hmc := LieAlgebra.inner_metricLeviCivita_add (b i) ξ (b i)
      linarith
    simpa only [algTraceCompAd_eq_sum b] using hg0
  have htr_B : ∑ i, B₀ ⁅ξ, b i⁆ (b i) = innerAlgDivergence B₀ ξ := by
    simpa only [algTraceCompAd_eq_sum b] using lemma2_4 hnh.2.1 ξ
  rw [algTraceCompAd_eq_sum b]
  have hterm : ∀ i,
      nearHorizonQuadBilin ξ m ⁅ξ, b i⁆ (b i) =
        -LieAlgebra.metricRicciBilin ⁅ξ, b i⁆ (b i) +
          Λ * (innerₗ L) ⁅ξ, b i⁆ (b i) +
          κ * B₀ ⁅ξ, b i⁆ (b i) := by
    intro i
    have heq := hnh.2.2 ⁅ξ, b i⁆ (b i)
    simp only [nearHorizonQuadBilin_apply, algLieDerivMetric_def, LieAlgebra.metricRicciBilin_apply,
      innerₗ_apply_apply]
    linarith
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib]
  rw [htr_ric, htr_g, htr_B]
  ring

/-- Lim's trace identity: on any finite-dimensional real metric Lie algebra,
$\mathrm{tr}_\gamma(q \circ \mathrm{ad}_\xi) = -\frac{1}{4}\sum_{i,j}
(\mathcal{L}_\xi\gamma)(e_i, e_j)^2 \le 0$. -/
theorem algTraceCompAd_nearHorizonQuad_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ L) (ξ : L) (m : ℝ) :
    algTraceCompAd (nearHorizonQuadBilin ξ m) ξ =
      -(1 / 4 : ℝ) * ∑ i, ∑ j, algLieDerivMetric ξ (b i) (b j) ^ 2 := by
  classical
  rw [algTraceCompAd_eq_sum b]
  simp only [nearHorizonQuadBilin_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hquad : ∑ i, ⟪ξ, ⁅ξ, b i⁆⟫ * ⟪ξ, b i⟫ = 0 := by
    have hexp : ∑ i, ⟪ξ, b i⟫ • b i = ξ := by
      simpa only [real_inner_comm (b _) ξ] using b.sum_repr' ξ
    have hlin : ∀ s : Finset ι,
        ∑ i ∈ s, ⟪ξ, ⁅ξ, b i⁆⟫ * ⟪ξ, b i⟫ = ⟪ξ, ⁅ξ, ∑ i ∈ s, ⟪ξ, b i⟫ • b i⁆⟫ := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, lie_add, lie_smul, inner_add_right,
            real_inner_smul_right, ih]; ring
    rw [hlin, hexp, lie_self, inner_zero_right]
  have hlie :
      ∑ i, algLieDerivMetric ξ ⁅ξ, b i⁆ (b i) =
        -(1 / 2 : ℝ) * ∑ i, ∑ j, algLieDerivMetric ξ (b i) (b j) ^ 2 := by
    have h1 : ∀ i, algLieDerivMetric ξ ⁅ξ, b i⁆ (b i) =
        ∑ j, ⟪⁅ξ, b i⁆, b j⟫ * algLieDerivMetric ξ (b j) (b i) := by
      intro i
      have hexp : ⁅ξ, b i⁆ = ∑ j, ⟪b j, ⁅ξ, b i⁆⟫ • b j := (b.sum_repr' ⁅ξ, b i⁆).symm
      change algLieDerivMetricBilin ξ ⁅ξ, b i⁆ (b i) = _
      conv_lhs => rw [hexp]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        algLieDerivMetricBilin_apply, real_inner_comm (b _)]
    simp_rw [h1]
    have hsym : ∀ i j, algLieDerivMetric ξ (b j) (b i) = algLieDerivMetric ξ (b i) (b j) :=
      fun i j ↦ algLieDerivMetric_comm ξ (b j) (b i)
    simp_rw [hsym]
    have hswap :
        ∑ i, ∑ j, ⟪⁅ξ, b i⁆, b j⟫ * algLieDerivMetric ξ (b i) (b j) =
          ∑ i, ∑ j, ⟪b i, ⁅ξ, b j⁆⟫ * algLieDerivMetric ξ (b i) (b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [algLieDerivMetric_comm ξ (b j) (b i), real_inner_comm (b j)]
    have hsum2 :
        (∑ i, ∑ j, ⟪⁅ξ, b i⁆, b j⟫ * algLieDerivMetric ξ (b i) (b j)) +
          (∑ i, ∑ j, ⟪b i, ⁅ξ, b j⁆⟫ * algLieDerivMetric ξ (b i) (b j)) =
        -(∑ i, ∑ j, algLieDerivMetric ξ (b i) (b j) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd := algLieDerivMetric_eq_neg_inner_lie ξ (b i) (b j)
      linear_combination algLieDerivMetric ξ (b i) (b j) * hd
    linarith
  rw [hquad, hlie]; ring

/-- **Proposition 2.7 (algebraic)**: if $\kappa \langle \xi,
\mathrm{div}_\gamma B \rangle = 0$ on a unimodular finite-dimensional metric Lie algebra solving
`\label{eq1.1}`, then $\mathcal{L}_\xi \gamma = 0$. -/
theorem proposition2_7 [LieAlgebra.IsUnimodular ℝ L] {ξ : L} {m Λ κ : ℝ}
    {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ} (hnh : IsAlgebraicNearHorizon ξ m Λ κ B₀)
    (hdiv : κ * innerAlgDivergence B₀ ξ = 0) :
    ∀ u v : L, algLieDerivMetric ξ u v = 0 := by
  let b := stdOrthonormalBasis ℝ L
  have htr : algTraceCompAd (nearHorizonQuadBilin ξ m) ξ = 0 :=
    (corollary2_6 hnh).trans hdiv
  rw [algTraceCompAd_nearHorizonQuad_eq b ξ m] at htr
  have hsum_zero : ∑ i, ∑ j, algLieDerivMetric ξ (b i) (b j) ^ 2 = 0 := by linarith
  have hbasis : ∀ i j, algLieDerivMetric ξ (b i) (b j) = 0 := by
    have hi : ∀ i ∈ Finset.univ, ∑ j, algLieDerivMetric ξ (b i) (b j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hsum_zero
    intro i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
      (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  intro u v
  have hu : u = ∑ i, ⟪b i, u⟫ • b i := (b.sum_repr' u).symm
  have hv : v = ∑ j, ⟪b j, v⟫ • b j := (b.sum_repr' v).symm
  change algLieDerivMetricBilin ξ u v = 0
  rw [hu, hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    algLieDerivMetricBilin_apply, hbasis, mul_zero, Finset.sum_const_zero]

/-- Codazzi specialization (line 321): if $B_0$ is symmetric and Codazzi
($(\nabla_u B_0)(v, w) = (\nabla_v B_0)(u, w)$), then $\langle x, \mathrm{div}_\gamma B_0 \rangle
= 0$ because $\mathrm{tr}_\gamma B_0$ is constant. -/
theorem innerAlgDivergence_eq_zero_of_isCodazzi {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hB : ∀ u v : L, B₀ u v = B₀ v u)
    (hcod : ∀ u v w : L, algCovDerivBilin B₀ u v w = algCovDerivBilin B₀ v u w) (x : L) :
    innerAlgDivergence B₀ x = 0 := by
  let b := stdOrthonormalBasis ℝ L
  rw [innerAlgDivergence_eq_sum b]
  simp_rw [fun i ↦ hcod (b i) x (b i)]
  exact sum_algCovDerivBilin_diag_eq_zero b hB x

/-- Umbilic specialization (line 321): for $B_0 = \mu \gamma$, $\langle x, \mathrm{div}_\gamma B_0
\rangle = 0$. -/
theorem innerAlgDivergence_innerSL_eq_zero (μ : ℝ) (x : L) :
    innerAlgDivergence (μ • innerₗ L) x = 0 := by
  let b := stdOrthonormalBasis ℝ L
  rw [innerAlgDivergence_eq_sum b]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [algCovDerivBilin, LinearMap.smul_apply, innerₗ_apply_apply]
  have hmc := LieAlgebra.inner_metricLeviCivita_add (b i) x (b i)
  linear_combination -μ * hmc

/-- Compact/unimodular pairing identity (`\label{eq2.18}`–`\label{eq2.19}`): on a unimodular
metric Lie algebra with symmetric $B_0$,
$\langle x, \mathrm{div}_\gamma B_0 \rangle = -\frac{1}{2}\sum_{i,j} B_0(e_i, e_j)
(\mathcal{L}_x\gamma)(e_i, e_j)$. -/
theorem innerAlgDivergence_eq_neg_half_inner_lieDeriv [LieAlgebra.IsUnimodular ℝ L]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) {B₀ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ}
    (hB : ∀ u v : L, B₀ u v = B₀ v u) (x : L) :
    innerAlgDivergence B₀ x =
      -(1 / 2 : ℝ) * ∑ i, ∑ j, B₀ (b i) (b j) * algLieDerivMetric x (b i) (b j) := by
  classical
  rw [innerAlgDivergence_eq_sum b]
  have hunim : ∑ i, B₀ x (LieAlgebra.metricLeviCivita (b i) (b i)) = 0 := by
    have hsum : ∑ i, B₀ x (LieAlgebra.metricLeviCivita (b i) (b i)) =
        B₀ x (∑ i, LieAlgebra.metricLeviCivita (b i) (b i)) :=
      (map_sum (B₀ x) _ _).symm
    rw [hsum, sum_metricLeviCivita_basis_self_eq_zero b, map_zero]
  have hmain :
      ∑ i, algCovDerivBilin B₀ (b i) x (b i) =
        -∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita (b i) x, b j⟫ * B₀ (b i) (b j) := by
    have hterm :
        ∑ i, -B₀ (LieAlgebra.metricLeviCivita (b i) x) (b i) =
          -∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita (b i) x, b j⟫ * B₀ (b i) (b j) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : LieAlgebra.metricLeviCivita (b i) x =
          ∑ j, ⟪b j, LieAlgebra.metricLeviCivita (b i) x⟫ • b j :=
        (b.sum_repr' (LieAlgebra.metricLeviCivita (b i) x)).symm
      conv_lhs => rw [hexp]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        real_inner_comm (b _), hB _ (b i)]
    have hsplit :
        ∑ i, algCovDerivBilin B₀ (b i) x (b i) =
          -(∑ i, B₀ x (LieAlgebra.metricLeviCivita (b i) (b i))) +
            ∑ i, -B₀ (LieAlgebra.metricLeviCivita (b i) x) (b i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [algCovDerivBilin]; ring
    linarith
  rw [hmain]
  have hswap :
      ∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita (b i) x, b j⟫ * B₀ (b i) (b j) =
        ∑ i, ∑ j, ⟪b i, LieAlgebra.metricLeviCivita (b j) x⟫ * B₀ (b i) (b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (b j), hB (b j) (b i)]
  have hsum2 :
      (∑ i, ∑ j, ⟪LieAlgebra.metricLeviCivita (b i) x, b j⟫ * B₀ (b i) (b j)) +
        (∑ i, ∑ j, ⟪b i, LieAlgebra.metricLeviCivita (b j) x⟫ * B₀ (b i) (b j)) =
      ∑ i, ∑ j, B₀ (b i) (b j) * algLieDerivMetric x (b i) (b j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [algLieDerivMetric_def]; ring
  linarith

end LieAlgebraOperations

section LieGroupBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]

/-- On a Lie group with left-invariant Riemannian metric, the Riemannian metric Lie derivative
along a left-invariant vector field `mulInvariantVectorField ξ` agrees at every point with
`algLieDerivMetric ξ`. -/
theorem lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (ξ a b : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    TauCeti.Manifold.lieDerivMetric I (mulInvariantVectorField ξ) g
        (mulInvariantVectorField a g) (mulInvariantVectorField b g) =
      algLieDerivMetric ξ a b := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I
  dsimp only
  rw [TauCeti.Manifold.lieDerivMetric_apply,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL,
    hL, hL, algLieDerivMetric_def]

/-- Equivalence between the manifold near-horizon geometry equation `\label{eq1.1}` for
left-invariant $(\gamma, X, B)$ on a smooth Lie group $G$ and `IsAlgebraicNearHorizon` on
$T_1 G$. -/
theorem isNearHorizonGeometry_mulInvariant_iff [T2Space G]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (ξ : TangentSpace I (1 : G)) (m Λ κ : ℝ)
    (B : ∀ g : G, TangentSpace I g →ₗ[ℝ] TangentSpace I g →ₗ[ℝ] ℝ)
    (hB : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      B g (mulInvariantVectorField a g) (mulInvariantVectorField b g) = B 1 a b) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    IsNearHorizonGeometry I (mulInvariantVectorField ξ) m Λ κ B ↔
      IsAlgebraicNearHorizon ξ m Λ κ (B 1) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (M := G) I
  dsimp only
  refine ⟨fun h ↦ ⟨h.m_ne_zero, fun u v ↦ h.symm_transverse 1 u v, fun u v ↦ ?_⟩, fun h ↦ ?_⟩
  · have heq := h.equation 1 u v
    have h1 : mulInvariantVectorField ξ (1 : G) = ξ :=
      mulInvariantVectorField_one (I := I) (G := G) ξ
    have h2 : mulInvariantVectorField u (1 : G) = u :=
      mulInvariantVectorField_one (I := I) (G := G) u
    have h3 : mulInvariantVectorField v (1 : G) = v :=
      mulInvariantVectorField_one (I := I) (G := G) v
    have hric := hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL u v 1
    have hlie := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL ξ u v 1
    dsimp only at hric hlie
    rw [h2, h3] at hric hlie
    rw [hric, hlie, h1] at heq
    exact heq
  · refine ⟨h.1, contMDiff_mulInvariantVectorField_infty ξ, fun x u v ↦ ?_, fun x u v ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
      obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
      rw [hB x a b, hB x b a, h.2.1 a b]
    · obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
      obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
      have hric := hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL a b x
      have hlie := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL ξ a b x
      dsimp only at hric hlie
      rw [hric, hlie, hL x ξ a, hL x ξ b, hL x a b, hB x a b]
      exact h.2.2 a b

/-- **Proposition 2.7 (unimodular Lie group)**: if $G$ is a smooth
unimodular Lie group with left-invariant metric $\gamma$, left-invariant vector field $X$, and
left-invariant transverse tensor $B$ solving `\label{eq1.1}` with
$\kappa \langle X, \mathrm{div}_\gamma B \rangle = 0$, then $X$ is a Killing vector field. -/
theorem proposition2_7_manifold [T2Space G]
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (hunim : let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
      let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
      LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G)))
    (ξ : TangentSpace I (1 : G)) (m Λ κ : ℝ)
    (B : ∀ g : G, TangentSpace I g →ₗ[ℝ] TangentSpace I g →ₗ[ℝ] ℝ)
    (hB : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      B g (mulInvariantVectorField a g) (mulInvariantVectorField b g) = B 1 a b)
    (hnh : IsNearHorizonGeometry I (mulInvariantVectorField ξ) m Λ κ B)
    (hdiv : let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
      let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
      have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
      κ * innerAlgDivergence (B 1) ξ = 0) :
    TauCeti.Manifold.IsKillingField I (mulInvariantVectorField ξ) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  have _ : LieAlgebra.IsUnimodular ℝ (TangentSpace I (1 : G)) := hunim
  have halg := (isNearHorizonGeometry_mulInvariant_iff hL ξ m Λ κ B hB).mp hnh
  have hlie0 := proposition2_7 halg hdiv
  rw [TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero]
  refine ⟨contMDiff_mulInvariantVectorField_infty ξ, fun x ↦ ?_⟩
  ext u v
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  have hlie := lieDerivMetric_mulInvariantVectorField_eq_algLieDerivMetric hL ξ a b x
  dsimp only at hlie
  rw [hlie, hlie0 a b]
  rfl

end LieGroupBridge

end Papers.arxiv_2409_00910
