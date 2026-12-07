module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import PaperLib.Geometry.Riemannian.StiefelGeodesic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07072.MatrixExpIdentities
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Definitions and Notation for `arXiv:2408.07072v1`

Defines the paper-specific objects, distance functionals, ambient geometric sets, vectorization
isometry, and analytic lower/upper bound functions from `Bounds on the geodesic distances on the
Stiefel manifold for a family of Riemannian metrics` (`arXiv:2408.07072v1`), on top of the
canonical `TauCeti.stiefel` and `Stiefel.betaDist` carriers.

## Main declarations

* `Papers.«arxiv-2408.07072».canonicalEDist`, `Papers.«arxiv-2408.07072».canonicalDist`,
  `Papers.«arxiv-2408.07072».euclideanEDist`, `Papers.«arxiv-2408.07072».euclideanDist`.
* `Papers.«arxiv-2408.07072».IsRiemannianLog` (Problem 2.2).
* `Papers.«arxiv-2408.07072».mBeta`, `Papers.«arxiv-2408.07072».MBeta`,
  `Papers.«arxiv-2408.07072».mHatBeta`, `Papers.«arxiv-2408.07072».wUpperLowerBound`,
  `Papers.«arxiv-2408.07072».MHatE`, `Papers.«arxiv-2408.07072».MHatBeta`,
  `Papers.«arxiv-2408.07072».MHatBetaSharp`.
* `Papers.«arxiv-2408.07072».vecMat`, `Papers.«arxiv-2408.07072».bigSphere`,
  `Papers.«arxiv-2408.07072».littleSphere`, `Papers.«arxiv-2408.07072».capHyperplane`,
  `Papers.«arxiv-2408.07072».openSphericalCap`,
  `Papers.«arxiv-2408.07072».flipColsStiefel`, `Papers.«arxiv-2408.07072».flipFirstColsStiefel`.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v1`):
  Sections 2, 4, 5 (`\label{eq:m_hat_beta}`, `\label{thm:upperboundonthelowerbound}`),
  Section 6 (`\label{eq:bigsphere}`, `\label{eq:littlesphere}`, `\label{eq:planeofcap}`,
  `\label{eq:M_hat_E}`, `\label{eq:hole}`), and Section 7 (`\label{eq:M_hat_beta}`).
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Manifold
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

/-! ### 1. Canonical ($\beta = 1/2$) and Euclidean ($\beta = 1$) Stiefel distances -/

/-- Positive parameter $\beta = 1/2$ selecting the canonical homogeneous Stiefel metric. -/
theorem one_half_pos : (0 : ℝ) < 1 / 2 := by norm_num

/-- Extended canonical ($\beta = 1/2$) geodesic distance on $\mathrm{St}(n, p)$. -/
def canonicalEDist (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) : ℝ≥0∞ :=
  Stiefel.betaEDist (Fin n) p (1 / 2) one_half_pos U Ũ

theorem canonicalEDist_def (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    canonicalEDist n p U Ũ = Stiefel.betaEDist (Fin n) p (1 / 2) one_half_pos U Ũ := by
  rfl

/-- Real-valued canonical ($\beta = 1/2$) geodesic distance $d_{\mathrm{c}}(U, \tilde{U})$ on
$\mathrm{St}(n, p)$. -/
def canonicalDist (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) : ℝ :=
  Stiefel.betaDist (Fin n) p (1 / 2) one_half_pos U Ũ

theorem canonicalDist_def (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    canonicalDist n p U Ũ = Stiefel.betaDist (Fin n) p (1 / 2) one_half_pos U Ũ := by
  rfl

/-- Extended Euclidean ($\beta = 1$) geodesic distance on $\mathrm{St}(n, p)$. -/
def euclideanEDist (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) : ℝ≥0∞ :=
  Stiefel.betaEDist (Fin n) p 1 zero_lt_one U Ũ

theorem euclideanEDist_def (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanEDist n p U Ũ = Stiefel.betaEDist (Fin n) p 1 zero_lt_one U Ũ := by
  rfl

/-- Real-valued Euclidean ($\beta = 1$) geodesic distance $d_{\mathrm{E}}(U, \tilde{U})$ on
$\mathrm{St}(n, p)$. -/
def euclideanDist (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) : ℝ :=
  Stiefel.betaDist (Fin n) p 1 zero_lt_one U Ũ

theorem euclideanDist_def (n p : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanDist n p U Ũ = Stiefel.betaDist (Fin n) p 1 zero_lt_one U Ũ := by
  rfl

/-! ### 2. The Riemannian logarithm relation (Problem 2.2) -/

/-- A tangent vector $\Delta \in T_U \mathrm{St}(n, p)$ belongs to
$\mathrm{Log}_{\beta, U}(\tilde{U})$ (Problem 2.2) if $\mathrm{Exp}_{\beta, U}(\Delta) = \tilde{U}$
and $\|\Delta\|_\beta = d_\beta(U, \tilde{U})$. -/
def IsRiemannianLog {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U)) : Prop :=
  TauCeti.Manifold.riemannianExp (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) Δ =
    Stiefel.toWithBeta hβ Ũ ∧
  ‖Δ‖ = Stiefel.betaDist (Fin n) p β hβ U Ũ

theorem isRiemannianLog_def {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)
    (Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U)) :
    IsRiemannianLog hβ U Ũ Δ =
      (TauCeti.Manifold.riemannianExp (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) Δ =
        Stiefel.toWithBeta hβ Ũ ∧
      ‖Δ‖ = Stiefel.betaDist (Fin n) p β hβ U Ũ) := by
  rfl

@[simp]
theorem isRiemannianLog_iff {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    {Δ : TangentSpace (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U)} :
    IsRiemannianLog hβ U Ũ Δ ↔
      TauCeti.Manifold.riemannianExp (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
          (Stiefel.WithBetaMetric (Fin n) p β hβ) (Stiefel.toWithBeta hβ U) Δ =
        Stiefel.toWithBeta hβ Ũ ∧
      ‖Δ‖ = Stiefel.betaDist (Fin n) p β hβ U Ũ := by
  rfl

/-! ### 3. Extremal geodesic-distance functions and analytic bounds (Sections 4–7) -/

/-- Exact minimum $\beta$-geodesic distance $m_\beta(\delta)$ over pairs $U, \tilde{U} \in
\mathrm{St}(n, p)$ with $\|\tilde{U} - U\|_{\mathrm{F}} = \delta$. -/
def mBeta (n p : ℕ) (β : ℝ) (hβ : 0 < β) (δ : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
    ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ ∧ d = Stiefel.betaDist (Fin n) p β hβ U Ũ}

theorem mBeta_def (n p : ℕ) (β : ℝ) (hβ : 0 < β) (δ : ℝ) :
    mBeta n p β hβ δ =
      sInf {d : ℝ | ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
        ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ ∧
          d = Stiefel.betaDist (Fin n) p β hβ U Ũ} := by
  rfl

/-- Exact maximum $\beta$-geodesic distance $M_\beta(\delta)$ over pairs $U, \tilde{U} \in
\mathrm{St}(n, p)$ with $\|\tilde{U} - U\|_{\mathrm{F}} = \delta$. -/
def MBeta (n p : ℕ) (β : ℝ) (hβ : 0 < β) (δ : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
    ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ ∧ d = Stiefel.betaDist (Fin n) p β hβ U Ũ}

theorem MBeta_def (n p : ℕ) (β : ℝ) (hβ : 0 < β) (δ : ℝ) :
    MBeta n p β hβ δ =
      sSup {d : ℝ | ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
        ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ ∧
          d = Stiefel.betaDist (Fin n) p β hβ U Ũ} := by
  rfl

/-- Analytic lower bound $\widehat{m}_\beta(\delta) =
\min\{1, \sqrt{\beta}\}\, 2 \sqrt{p} \arcsin(\delta / (2\sqrt{p}))$ (Eq. 5.5). -/
def mHatBeta (p : ℕ) (β δ : ℝ) : ℝ :=
  min 1 (Real.sqrt β) *
    (2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))))

theorem mHatBeta_def (p : ℕ) (β δ : ℝ) :
    mHatBeta p β δ = min 1 (Real.sqrt β) *
      (2 * Real.sqrt (p : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))) := by
  rfl

/-- Analytic upper bound $w_\beta(\delta)$ on $m_\beta(\delta)$ for odd $p$ and
$\beta \in [1/2, 1]$ (Theorem 5.8). -/
def wUpperLowerBound (p : ℕ) (β δ : ℝ) : ℝ :=
  if 3 ≤ p ∧ δ ≤ 2 * Real.sqrt ((p - 1 : ℕ) : ℝ) then
    2 * Real.sqrt β * min
      (Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt ((p - 1 : ℕ) : ℝ))))
      (Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))))
  else
    2 * Real.sqrt β *
      (Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))))

theorem wUpperLowerBound_def (p : ℕ) (β δ : ℝ) :
    wUpperLowerBound p β δ =
      if 3 ≤ p ∧ δ ≤ 2 * Real.sqrt ((p - 1 : ℕ) : ℝ) then
        2 * Real.sqrt β * min
          (Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt ((p - 1 : ℕ) : ℝ))))
          (Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ))))
      else
        2 * Real.sqrt β *
          (Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.arcsin (δ / (2 * Real.sqrt (p : ℝ)))) := by
  rfl

/-- Analytic Euclidean upper bound $\widehat{M}_{\mathrm{E}}(\delta)$ (Eq. 6.7):
$2 \arcsin(\delta / 2)$ for $\delta \le 2$, and $\frac{\pi}{2} \delta$ otherwise. -/
def MHatE (δ : ℝ) : ℝ :=
  if δ ≤ 2 then 2 * Real.arcsin (δ / 2) else Real.pi / 2 * δ

theorem MHatE_def (δ : ℝ) :
    MHatE δ = if δ ≤ 2 then 2 * Real.arcsin (δ / 2) else Real.pi / 2 * δ := by
  rfl

/-- Printed paper upper bound $\widehat{M}_\beta(\delta) = \max\{1, \beta\}
\widehat{M}_{\mathrm{E}}(\delta)$ (Eq. 7.1). -/
def MHatBeta (β δ : ℝ) : ℝ :=
  max 1 β * MHatE δ

theorem MHatBeta_def (β δ : ℝ) : MHatBeta β δ = max 1 β * MHatE δ := by rfl

/-- Sharp $\beta$-upper bound $\max\{1, \sqrt{\beta}\} \widehat{M}_{\mathrm{E}}(\delta)$
from combining bilipschitz equivalence with $\widehat{M}_{\mathrm{E}}$. -/
def MHatBetaSharp (β δ : ℝ) : ℝ :=
  max 1 (Real.sqrt β) * MHatE δ

theorem MHatBetaSharp_def (β δ : ℝ) :
    MHatBetaSharp β δ = max 1 (Real.sqrt β) * MHatE δ := by
  rfl

/-! ### 4. Column-major vectorization $\mathrm{vec} : \mathbb{R}^{n \times p} \to \mathbb{R}^{np}$
-/

/-- Column-major index equivalence $\mathrm{Fin}\, n \times \mathrm{Fin}\, p \simeq
\mathrm{Fin}(n \cdot p)$ sending $(i, j)$ to $j n + i$. -/
def colMajorEquiv (n p : ℕ) : Fin n × Fin p ≃ Fin (n * p) :=
  ((Equiv.prodComm (Fin n) (Fin p)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm p n))

/-- Vectorization $\mathrm{vec} : \mathbb{R}^{n \times p} \to_{\mathrm{li}} \mathbb{R}^{n p}$
as a linear isometry into `EuclideanSpace ℝ (Fin (n * p))`. -/
def vecMatLI (n p : ℕ) : Matrix (Fin n) (Fin p) ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n * p)) where
  toFun M := WithLp.toLp 2 fun k ↦ M ((colMajorEquiv n p).symm k).1 ((colMajorEquiv n p).symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' M := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Real.norm_eq_abs, sq_abs, ← sq]
    rw [← Fintype.sum_prod_type']
    exact (colMajorEquiv n p).symm.sum_comp fun q ↦ (M q.1 q.2) ^ 2

private lemma vecMatLI_apply {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (k : Fin (n * p)) :
    (vecMatLI n p M).ofLp k = M ((colMajorEquiv n p).symm k).1 ((colMajorEquiv n p).symm k).2 :=
  rfl

/-- Column-major vectorization $\mathrm{vec}(M) \in \mathbb{R}^{np}$. -/
def vecMat {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) : EuclideanSpace ℝ (Fin (n * p)) :=
  vecMatLI n p M

theorem vecMat_def {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    vecMat M = vecMatLI n p M := by
  rfl

@[simp]
theorem vecMat_apply {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    (vecMat M).ofLp (colMajorEquiv n p (i, j)) = M i j := by
  rw [vecMat_def, vecMatLI_apply, Equiv.symm_apply_apply]

@[simp]
theorem norm_vecMat {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) : ‖vecMat M‖ = ‖M‖ :=
  (vecMatLI n p).norm_map M

@[simp]
theorem inner_vecMat {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    ⟪vecMat A, vecMat B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [RCLike.inner_apply, conj_trivial, vecMat_def, vecMatLI_apply]
  rw [← Fintype.sum_prod_type']
  simpa [mul_comm] using (colMajorEquiv n p).symm.sum_comp fun q ↦ A q.1 q.2 * B q.1 q.2

theorem vecMat_sub {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    vecMat (A - B) = vecMat A - vecMat B :=
  (vecMatLI n p).map_sub A B

theorem vecMat_add {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    vecMat (A + B) = vecMat A + vecMat B :=
  (vecMatLI n p).map_add A B

theorem vecMat_smul {n p : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin p) ℝ) :
    vecMat (c • A) = c • vecMat A :=
  (vecMatLI n p).map_smul c A

/-! ### 5. Ambient hyperspheres and spherical-cap hyperplane (Section 6.1) -/

/-- Ambient Frobenius hypersphere $\mathbb{S}_{\sqrt{p}}^{n \times p}$ of radius $\sqrt{p}$
(Eq. 6.1). -/
def bigSphere (n p : ℕ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | ⟪X, X⟫_ℝ = (p : ℝ)}

theorem bigSphere_def (n p : ℕ) : bigSphere n p = {X | ⟪X, X⟫_ℝ = (p : ℝ)} := by rfl

@[simp]
theorem mem_bigSphere_iff {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ bigSphere n p ↔ ⟪X, X⟫_ℝ = (p : ℝ) := by
  rfl

/-- Diametral hypersphere $\Sigma_{U, \tilde{U}}$ with antipodal points $U, \tilde{U}$ (Eq. 6.2). -/
def littleSphere {n p : ℕ} (U Ũ : Matrix (Fin n) (Fin p) ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | ⟪X - (1 / 2 : ℝ) • (U + Ũ), X - (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ = (‖Ũ - U‖ / 2) ^ 2}

theorem littleSphere_def {n p : ℕ} (U Ũ : Matrix (Fin n) (Fin p) ℝ) :
    littleSphere U Ũ =
      {X | ⟪X - (1 / 2 : ℝ) • (U + Ũ), X - (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ = (‖Ũ - U‖ / 2) ^ 2} := by
  rfl

@[simp]
theorem mem_littleSphere_iff {n p : ℕ} {U Ũ X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ littleSphere U Ũ ↔
      ⟪X - (1 / 2 : ℝ) • (U + Ũ), X - (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ = (‖Ũ - U‖ / 2) ^ 2 := by
  rfl

/-- Hyperplane $\Pi_{U, \tilde{U}}$ containing $\mathbb{S}_{\sqrt{p}}^{n \times p} \cap
\Sigma_{U, \tilde{U}}$ (Eq. 6.3). -/
def capHyperplane {n p : ℕ} (U Ũ : Matrix (Fin n) (Fin p) ℝ) : Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X | ⟪X, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ = ⟪U, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ}

theorem capHyperplane_def {n p : ℕ} (U Ũ : Matrix (Fin n) (Fin p) ℝ) :
    capHyperplane U Ũ = {X | ⟪X, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ = ⟪U, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ} := by
  rfl

@[simp]
theorem mem_capHyperplane_iff {n p : ℕ} {U Ũ X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ capHyperplane U Ũ ↔ ⟪X, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ = ⟪U, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ := by
  rfl

/-- Open spherical cap $\{ X \in \mathbb{S}_{\sqrt{p}}^{n \times p} \mid
\langle X, C \rangle_{\mathrm{F}} > \langle U, C \rangle_{\mathrm{F}} \}$
(Section 6.5, Eq. 6.8). -/
def openSphericalCap {n p : ℕ} (U Ũ : Matrix (Fin n) (Fin p) ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  {X ∈ bigSphere n p | ⟪U, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ < ⟪X, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ}

theorem openSphericalCap_def {n p : ℕ} (U Ũ : Matrix (Fin n) (Fin p) ℝ) :
    openSphericalCap U Ũ =
      {X ∈ bigSphere n p | ⟪U, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ < ⟪X, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ} := by
  rfl

@[simp]
theorem mem_openSphericalCap_iff {n p : ℕ} {U Ũ X : Matrix (Fin n) (Fin p) ℝ} :
    X ∈ openSphericalCap U Ũ ↔
      X ∈ bigSphere n p ∧ ⟪U, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ < ⟪X, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ := by
  rfl

/-! ### 6. Basic Stiefel norm, antipode, and column-flip lifts -/

/-- Squared Frobenius norm of any $U \in \mathrm{St}(n, p)$ equals $p$. -/
theorem norm_sq_toMatrix {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ‖Stiefel.toMatrix U‖ ^ 2 = (p : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Stiefel.transpose_toMatrix_mul_self]
  simp

/-- Frobenius norm of any $U \in \mathrm{St}(n, p)$ equals $\sqrt{p}$. -/
theorem norm_toMatrix_eq_sqrt {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ‖Stiefel.toMatrix U‖ = Real.sqrt (p : ℝ) := by
  rw [← norm_sq_toMatrix U, Real.sqrt_sq (norm_nonneg _)]

/-- Every $U \in \mathrm{St}(n, p)$ lies on `bigSphere n p`. -/
theorem toMatrix_mem_bigSphere {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.toMatrix U ∈ bigSphere n p := by
  rw [mem_bigSphere_iff, real_inner_self_eq_norm_sq, norm_sq_toMatrix]

/-- Frobenius distance between any two Stiefel frames is at most $2\sqrt{p}$. -/
theorem norm_sub_toMatrix_le {n p : ℕ}
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  calc ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖
      ≤ ‖Stiefel.toMatrix Ũ‖ + ‖Stiefel.toMatrix U‖ := norm_sub_le _ _
    _ = 2 * Real.sqrt (p : ℝ) := by rw [norm_toMatrix_eq_sqrt, norm_toMatrix_eq_sqrt]; ring

/-- Negated Stiefel frame $-U \in \mathrm{St}(n, p)$. -/
def negStiefel {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
  Stiefel.ofMatrix (-Stiefel.toMatrix U) <| by
    simp [Stiefel.transpose_toMatrix_mul_self]

@[simp]
theorem toMatrix_negStiefel {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.toMatrix (negStiefel U) = -Stiefel.toMatrix U :=
  Stiefel.toMatrix_ofMatrix _ _

/-- Subset column-flip map $h_S(U) \in \mathrm{St}(n, p)$. -/
def flipColsStiefel {n p : ℕ} (S : Finset (Fin p))
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
  Stiefel.ofMatrix (flipColsSet n p S (Stiefel.toMatrix U))
    (transpose_flipColsSet_mul_self S (Stiefel.transpose_toMatrix_mul_self U))

@[simp]
theorem toMatrix_flipColsStiefel {n p : ℕ} (S : Finset (Fin p))
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.toMatrix (flipColsStiefel S U) = flipColsSet n p S (Stiefel.toMatrix U) :=
  Stiefel.toMatrix_ofMatrix _ _

/-- Prefix column-flip map $h_k(U) \in \mathrm{St}(n, p)$ flipping the first $k$ columns. -/
def flipFirstColsStiefel {n p : ℕ} (k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
  Stiefel.ofMatrix (flipFirstCols n p k (Stiefel.toMatrix U))
    (transpose_flipFirstCols_mul_self (Stiefel.transpose_toMatrix_mul_self U))

@[simp]
theorem toMatrix_flipFirstColsStiefel {n p : ℕ} (k : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.toMatrix (flipFirstColsStiefel k U) = flipFirstCols n p k (Stiefel.toMatrix U) :=
  Stiefel.toMatrix_ofMatrix _ _

/-- When $p \le n$, `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p` is nonempty via
$I_{n \times p}$. -/
def rectIdStiefel {n p : ℕ} (hpn : p ≤ n) : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
  Stiefel.ofMatrix (rectId n p) (transpose_rectId_mul_self hpn)

@[simp]
theorem toMatrix_rectIdStiefel {n p : ℕ} (hpn : p ≤ n) :
    Stiefel.toMatrix (rectIdStiefel hpn) = rectId n p :=
  Stiefel.toMatrix_ofMatrix _ _

/-- Continuity of `Stiefel.betaDist` on $\mathrm{St}(n, p) \times \mathrm{St}(n, p)$ when
$p < n$. -/
theorem continuous_betaDist {n p : ℕ} (hpn : p < n) {β : ℝ} (hβ : 0 < β) :
    Continuous fun q :
        TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p ×
        TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p ↦
      Stiefel.betaDist (Fin n) p β hβ q.1 q.2 := by
  have hlt : p < Fintype.card (Fin n) := by simpa using hpn
  have hlt_top : ∀ U Ũ, Stiefel.betaEDist (Fin n) p β hβ U Ũ ≠ ⊤ := fun U Ũ ↦
    (Stiefel.betaEDist_lt_top_of_card_gt hlt hβ U Ũ).ne
  have htri : ∀ U₁ U₂ V₁ V₂,
      |Stiefel.betaDist (Fin n) p β hβ U₁ V₁ - Stiefel.betaDist (Fin n) p β hβ U₂ V₂| ≤
        Stiefel.betaDist (Fin n) p β hβ U₁ U₂ + Stiefel.betaDist (Fin n) p β hβ V₁ V₂ := by
    intro U₁ U₂ V₁ V₂
    have h1 : Stiefel.betaDist (Fin n) p β hβ U₁ V₁ ≤
        Stiefel.betaDist (Fin n) p β hβ U₁ U₂ + Stiefel.betaDist (Fin n) p β hβ U₂ V₂ +
          Stiefel.betaDist (Fin n) p β hβ V₁ V₂ := by
      have hed : Stiefel.betaEDist (Fin n) p β hβ U₁ V₁ ≤
          Stiefel.betaEDist (Fin n) p β hβ U₁ U₂ + Stiefel.betaEDist (Fin n) p β hβ U₂ V₂ +
            Stiefel.betaEDist (Fin n) p β hβ V₂ V₁ := by
        calc Stiefel.betaEDist (Fin n) p β hβ U₁ V₁
            ≤ Stiefel.betaEDist (Fin n) p β hβ U₁ U₂ +
                Stiefel.betaEDist (Fin n) p β hβ U₂ V₁ := Stiefel.betaEDist_triangle hβ U₁ U₂ V₁
          _ ≤ Stiefel.betaEDist (Fin n) p β hβ U₁ U₂ +
                (Stiefel.betaEDist (Fin n) p β hβ U₂ V₂ +
                  Stiefel.betaEDist (Fin n) p β hβ V₂ V₁) :=
              add_le_add_right (Stiefel.betaEDist_triangle hβ U₂ V₂ V₁) _
          _ = _ := by ring
      have hreal := ENNReal.toReal_mono (by simp [hlt_top]) hed
      rw [ENNReal.toReal_add (by simp [hlt_top]) (hlt_top V₂ V₁),
        ENNReal.toReal_add (hlt_top U₁ U₂) (hlt_top U₂ V₂),
        Stiefel.betaEDist_comm hβ V₂ V₁] at hreal
      simpa only [← Stiefel.betaDist_def] using hreal
    have h2 : Stiefel.betaDist (Fin n) p β hβ U₂ V₂ ≤
        Stiefel.betaDist (Fin n) p β hβ U₁ U₂ + Stiefel.betaDist (Fin n) p β hβ U₁ V₁ +
          Stiefel.betaDist (Fin n) p β hβ V₁ V₂ := by
      have hed : Stiefel.betaEDist (Fin n) p β hβ U₂ V₂ ≤
          Stiefel.betaEDist (Fin n) p β hβ U₂ U₁ + Stiefel.betaEDist (Fin n) p β hβ U₁ V₁ +
            Stiefel.betaEDist (Fin n) p β hβ V₁ V₂ := by
        calc Stiefel.betaEDist (Fin n) p β hβ U₂ V₂
            ≤ Stiefel.betaEDist (Fin n) p β hβ U₂ U₁ +
                Stiefel.betaEDist (Fin n) p β hβ U₁ V₂ := Stiefel.betaEDist_triangle hβ U₂ U₁ V₂
          _ ≤ Stiefel.betaEDist (Fin n) p β hβ U₂ U₁ +
                (Stiefel.betaEDist (Fin n) p β hβ U₁ V₁ +
                  Stiefel.betaEDist (Fin n) p β hβ V₁ V₂) :=
              add_le_add_right (Stiefel.betaEDist_triangle hβ U₁ V₁ V₂) _
          _ = _ := by ring
      have hreal := ENNReal.toReal_mono (by simp [hlt_top]) hed
      rw [ENNReal.toReal_add (by simp [hlt_top]) (hlt_top V₁ V₂),
        ENNReal.toReal_add (hlt_top U₂ U₁) (hlt_top U₁ V₁),
        Stiefel.betaEDist_comm hβ U₂ U₁] at hreal
      simpa only [← Stiefel.betaDist_def] using hreal
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnhds : ∀ (U₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) {r : ℝ} (hr : 0 < r),
      ∀ᶠ U in nhds U₀, Stiefel.betaDist (Fin n) p β hβ U U₀ < r := fun U₀ r hr ↦ by
    have hev0 := eventually_riemannianEDist_lt
      (I := Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (Stiefel.toWithBeta hβ U₀) (ENNReal.ofReal_pos.mpr hr)
    rw [Stiefel.toWithBeta_def] at hev0
    have hev := ((TauCeti.WithMetric.continuous_toWithMetric
      (g := Stiefel.betaMetric (Fin n) p β hβ)).continuousAt (x := U₀)).eventually hev0
    filter_upwards [hev] with U hU
    rw [Stiefel.betaDist_def, Stiefel.betaEDist_comm hβ U U₀, Stiefel.betaEDist_def,
      Stiefel.toWithBeta_def, Stiefel.toWithBeta_def]
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hU).trans_eq
      (ENNReal.toReal_ofReal hr.le)
  rw [continuous_iff_continuousAt]
  rintro ⟨U₀, V₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(hnhds U₀ (half_pos hε)).prod_nhds (hnhds V₀ (half_pos hε))] with ⟨U, V⟩ ⟨hU, hV⟩
  rw [Real.dist_eq]
  linarith [htri U U₀ V V₀]

/-- Any pair $(U, \tilde{U})$ with $\|\tilde{U} - U\|_{\mathrm{F}} = \delta$ bounds `mBeta`
above. -/
theorem mBeta_le_of_dist_eq {n p : ℕ} {β : ℝ} (hβ : 0 < β) {δ : ℝ}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hδ : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ) :
    mBeta n p β hβ δ ≤ Stiefel.betaDist (Fin n) p β hβ U Ũ := by
  rw [mBeta_def]
  exact csInf_le ⟨0, fun d ⟨U', Ũ', _, hd⟩ ↦ hd ▸ Stiefel.betaDist_nonneg hβ U' Ũ'⟩
    ⟨U, Ũ, hδ, rfl⟩

/-- Any pair $(U, \tilde{U})$ with $\|\tilde{U} - U\|_{\mathrm{F}} = \delta$ bounds `MBeta` below
when $p < n$. -/
theorem le_MBeta_of_dist_eq {n p : ℕ} (hpn : p < n) {β : ℝ} (hβ : 0 < β) {δ : ℝ}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hδ : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ = δ) :
    Stiefel.betaDist (Fin n) p β hβ U Ũ ≤ MBeta n p β hβ δ := by
  rw [MBeta_def]
  have hpi : ∃ M : ℝ, ∀ d ∈ {d : ℝ | ∃ U' Ũ' : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p,
      ‖Stiefel.toMatrix Ũ' - Stiefel.toMatrix U'‖ = δ ∧
        d = Stiefel.betaDist (Fin n) p β hβ U' Ũ'}, d ≤ M := by
    have hne : (Set.univ : Set (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p)).Nonempty :=
      ⟨rectIdStiefel hpn.le, Set.mem_univ _⟩
    obtain ⟨q₀, _, hq₀⟩ := (isCompact_univ.prod isCompact_univ).exists_isMaxOn
      (hne.prod hne) (continuous_betaDist hpn hβ).continuousOn
    refine ⟨Stiefel.betaDist (Fin n) p β hβ q₀.1 q₀.2, fun d ⟨U', Ũ', _, hd⟩ ↦ ?_⟩
    have hle : Stiefel.betaDist (Fin n) p β hβ U' Ũ' ≤
        Stiefel.betaDist (Fin n) p β hβ q₀.1 q₀.2 :=
      isMaxOn_iff.mp hq₀ (U', Ũ') ⟨Set.mem_univ _, Set.mem_univ _⟩
    exact hd ▸ hle
  exact le_csSup hpi ⟨U, Ũ, hδ, rfl⟩

end

end Papers.arxiv_2408_07072
