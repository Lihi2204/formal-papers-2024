module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.WaveAndMapDefs
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Parameter Selection Predicates, Adaptive Algorithm State, 3D Patches, and Metrics

Core definitions and API lemmas for parameter selection, adaptive closed-interval regularization,
incremental gradient descent, 3D sub-patch regularization, and reconstruction quality metrics from
Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic tomography*
(`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`, Sections `sec:3.3`, `sec:4`, `sec:5`).

## Main declarations

* `Papers.arxiv_2409_16564.orthProjKerOrth`,
  `Papers.arxiv_2409_16564.IsAdmissibleStrategy`,
  `Papers.arxiv_2409_16564.NoiseAssumptions`.
* `Papers.arxiv_2409_16564.priorRef`,
  `Papers.arxiv_2409_16564.ClosedIntervalState`,
  `Papers.arxiv_2409_16564.closedIntervalStep`,
  `Papers.arxiv_2409_16564.closedIntervalRun`,
  `Papers.arxiv_2409_16564.igDescentStep`.
* `Papers.arxiv_2409_16564.extractPatch3D`,
  `Papers.arxiv_2409_16564.patchRegObj`.
* `Papers.arxiv_2409_16564.rra`,
  `Papers.arxiv_2409_16564.IsAffineScaledRecon`,
  `Papers.arxiv_2409_16564.psnr`,
  `Papers.arxiv_2409_16564.ssim`.

## Source correspondence

* `sec:3.3`, `def:admissible`, `eq:admissible`, `as:noise-assumption`: admissibility and noise
  assumptions for regularizer-consistent parameter selection.
* `sec:4.1`, `eq:prior-ref`, `alg:1`: empirical prior reference, closed-interval update, and
  incremental gradient step.
* `sec:4.2`, `eq:3.9`, `eq:3.10`: 3D patch extraction and patch-based regularization objective.
* `sec:5`, `eq:4.2`: affine-scaled unbiased reconstruction, RRA, PSNR, and SSIM.

## Formalization notes

None in these definitions; see `Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`) for
parameter-selection and Algorithm 1 step-0 notes.
-/

public section

namespace Papers.arxiv_2409_16564

open InnerProductSpace

section SelectionAlgorithmAndMetricsDefs

/-- Orthogonal projection onto `(ker F)ᗮ`, the orthogonal complement of the nullspace of `F`. -/
noncomputable def orthProjKerOrth {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E →L[ℝ] G) : E →L[ℝ] E :=
  (LinearMap.ker (F : E →ₗ[ℝ] G))ᗮ.starProjection

theorem orthProjKerOrth_def {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E →L[ℝ] G) :
    orthProjKerOrth F = (LinearMap.ker (F : E →ₗ[ℝ] G))ᗮ.starProjection := by rfl

/-- Admissibility of a parameter selection rule `λ = λ(η)` at target `xStar`: as `‖η‖ → 0`,
every minimizer `x_λ^η` of `ℒ(·; λ(η), F xStar + η)` satisfies
`‖P_{null(F)⊥}(x_λ^η - xStar)‖ → 0`. -/
def IsAdmissibleStrategy {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E →L[ℝ] G) (R : E → ℝ) (xStar : E) (lamChoice : G → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ η : G, ‖η‖ < δ →
    ∀ xLam : E, IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam →
      ‖orthProjKerOrth F (xLam - xStar)‖ < ε

theorem isAdmissibleStrategy_def {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E →L[ℝ] G) (R : E → ℝ) (xStar : E) (lamChoice : G → ℝ) :
    IsAdmissibleStrategy F R xStar lamChoice =
      (∀ ε > 0, ∃ δ > 0, ∀ η : G, ‖η‖ < δ →
        ∀ xLam : E, IsMinOn (tikhonovMapObj F R (lamChoice η) (F xStar + η)) Set.univ xLam →
          ‖orthProjKerOrth F (xLam - xStar)‖ < ε) := by rfl

/-- Noise and regularizer assumptions:
(1) nonzero noise `η` is not orthogonal to `Ran(F)`,
(2) `R` has a strictly positive global lower bound `m > 0`, and
(3) every unregularized least-squares minimizer `x_η` satisfies `R x_η ≥ R xStar`. -/
def NoiseAssumptions {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : E →L[ℝ] G) (R : E → ℝ) (xStar : E) (η : G) : Prop :=
  (η ≠ 0 → η ∉ (LinearMap.range (F : E →ₗ[ℝ] G))ᗮ) ∧
  (∃ m > 0, ∀ x : E, m ≤ R x) ∧
  (∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta → R xStar ≤ R xEta)

theorem noiseAssumptions_def {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : E →L[ℝ] G) (R : E → ℝ) (xStar : E) (η : G) :
    NoiseAssumptions F R xStar η =
      ((η ≠ 0 → η ∉ (LinearMap.range (F : E →ₗ[ℝ] G))ᗮ) ∧
       (∃ m > 0, ∀ x : E, m ≤ R x) ∧
       (∀ xEta : E, IsMinOn (fun x ↦ ‖F x - (F xStar + η)‖ ^ 2) Set.univ xEta →
         R xStar ≤ R xEta)) := by rfl

/-- Empirical reference value `C_{𝒟, θ⋆} = (1 / |𝒟|) * ∑_{x ∈ 𝒟} (-log π_{θ⋆}(x))`. On an
empty dataset, totalized division yields `0`; downstream theorems assume `dataset.Nonempty`. -/
noncomputable def priorRef {Dx : ℕ} (piTheta : EuclideanSpace ℝ (Fin Dx) → ℝ)
    (dataset : Finset (EuclideanSpace ℝ (Fin Dx))) : ℝ :=
  (dataset.card : ℝ)⁻¹ * ∑ x ∈ dataset, (-Real.log (piTheta x))

theorem priorRef_def {Dx : ℕ} (piTheta : EuclideanSpace ℝ (Fin Dx) → ℝ)
    (dataset : Finset (EuclideanSpace ℝ (Fin Dx))) :
    priorRef piTheta dataset =
      (dataset.card : ℝ)⁻¹ * ∑ x ∈ dataset, (-Real.log (piTheta x)) := by rfl

/-- State `(lower, upper, lam)` of the adaptive closed-interval regularization update. -/
@[ext]
structure ClosedIntervalState where
  /-- Current lower bracket `l_i`. -/
  lower : ℝ
  /-- Current upper bracket `u_i`. -/
  upper : ℝ
  /-- Current regularization parameter `λ_i`. -/
  lam : ℝ

/-- Single closed-interval update step given current state `(l, u, λ)`, evaluated regularization
value `rVal = R(x^{i+1})`, reference `C`, and unconstrained step rate `beta` (contraction and
stopping theorems assume `0 < beta < 1`). -/
noncomputable def closedIntervalStep (st : ClosedIntervalState) (rVal C beta : ℝ) :
    ClosedIntervalState :=
  if rVal < C then
    let u' := st.lam
    ⟨st.lower, u', st.lam - beta * |u' - st.lower|⟩
  else if C < rVal then
    let l' := st.lam
    ⟨l', st.upper, st.lam + beta * |st.upper - l'|⟩
  else
    st

theorem closedIntervalStep_def (st : ClosedIntervalState) (rVal C beta : ℝ) :
    closedIntervalStep st rVal C beta =
      if rVal < C then
        let u' := st.lam
        ⟨st.lower, u', st.lam - beta * |u' - st.lower|⟩
      else if C < rVal then
        let l' := st.lam
        ⟨l', st.upper, st.lam + beta * |st.upper - l'|⟩
      else
        st := by rfl

/-- Iterated execution of `closedIntervalStep` along a sequence of regularization evaluations
`rSeq : ℕ → ℝ`. -/
noncomputable def closedIntervalRun (st₀ : ClosedIntervalState) (rSeq : ℕ → ℝ) (C beta : ℝ) :
    ℕ → ClosedIntervalState
  | 0 => st₀
  | n + 1 => closedIntervalStep (closedIntervalRun st₀ rSeq C beta n) (rSeq n) C beta

@[simp, grind =]
theorem closedIntervalRun_zero (st₀ : ClosedIntervalState) (rSeq : ℕ → ℝ) (C beta : ℝ) :
    closedIntervalRun st₀ rSeq C beta 0 = st₀ := by rfl

@[simp, grind =]
theorem closedIntervalRun_succ (st₀ : ClosedIntervalState) (rSeq : ℕ → ℝ) (C beta : ℝ) (n : ℕ) :
    closedIntervalRun st₀ rSeq C beta (n + 1) =
      closedIntervalStep (closedIntervalRun st₀ rSeq C beta n) (rSeq n) C beta := by rfl

/-- Single incremental gradient descent step: data-misfit step `z̃ = z - s • F*(F z - y)` followed
by regularization step `z' = z̃ - (t * λ) • gradR(z̃)`. -/
noncomputable def igDescentStep {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s t lam : ℝ) (z : E) : E :=
  let zTilde := z - s • F.adjoint (F z - y)
  zTilde - (t * lam) • gradR zTilde

theorem igDescentStep_def {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (F : E →L[ℝ] G) (gradR : E → E) (y : G) (s t lam : ℝ) (z : E) :
    igDescentStep F gradR y s t lam z =
      let zTilde := z - s • F.adjoint (F z - y)
      zTilde - (t * lam) • gradR zTilde := by rfl

/-- Extract a 3D sub-patch of size `Nx × Ny × Nz` starting at offset `(i₀, j₀, k₀)` from a volume
of size `Mx × My × Mz`. -/
def extractPatch3D {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) :=
  WithLp.toLp 2 fun p ↦
    x (⟨i₀ + p.1.val, by omega⟩, ⟨j₀ + p.2.1.val, by omega⟩, ⟨k₀ + p.2.2.val, by omega⟩)

@[simp, grind =]
theorem extractPatch3D_apply {Mx My Mz Nx Ny Nz i₀ j₀ k₀ : ℕ}
    (hi : i₀ + Nx ≤ Mx) (hj : j₀ + Ny ≤ My) (hk : k₀ + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) (p : Fin Nx × Fin Ny × Fin Nz) :
    extractPatch3D hi hj hk x p =
      x (⟨i₀ + p.1.val, by omega⟩, ⟨j₀ + p.2.1.val, by omega⟩, ⟨k₀ + p.2.2.val, by omega⟩) := by
  rfl

/-- Patch-based regularization objective averaging negative log-prior densities over `M` selected 3D
sub-patches of size `Nx × Ny × Nz` extracted from a volume `x` of size `Mx × My × Mz`. -/
noncomputable def patchRegObj {Mx My Mz Nx Ny Nz M Dy : ℕ}
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (lam : ℝ)
    (piTheta : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) → ℝ)
    (offsets : Fin M → ℕ × ℕ × ℕ)
    (hi : ∀ m, (offsets m).1 + Nx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + Ny ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) : ℝ :=
  (1 / 2 : ℝ) * ‖F x - y‖ ^ 2 -
    (lam / (M : ℝ)) * ∑ m : Fin M,
      Real.log (piTheta (extractPatch3D (hi m) (hj m) (hk m) x))

theorem patchRegObj_def {Mx My Mz Nx Ny Nz M Dy : ℕ}
    (F : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (lam : ℝ)
    (piTheta : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) → ℝ)
    (offsets : Fin M → ℕ × ℕ × ℕ)
    (hi : ∀ m, (offsets m).1 + Nx ≤ Mx)
    (hj : ∀ m, (offsets m).2.1 + Ny ≤ My)
    (hk : ∀ m, (offsets m).2.2 + Nz ≤ Mz)
    (x : EuclideanSpace ℝ (Fin Mx × Fin My × Fin Mz)) :
    patchRegObj F y lam piTheta offsets hi hj hk x =
      (1 / 2 : ℝ) * ‖F x - y‖ ^ 2 -
        (lam / (M : ℝ)) * ∑ m : Fin M,
          Real.log (piTheta (extractPatch3D (hi m) (hj m) (hk m) x)) := by rfl

/-- Relative Reconstruction Accuracy (`RRA`): `‖xRecon - xTrue‖₂ / ‖xTrue‖₂` (totalized at `0`;
zero characterization assumes `xTrue ≠ 0`). -/
noncomputable def rra {E : Type*} [NormedAddCommGroup E] (xRecon xTrue : E) : ℝ :=
  ‖xRecon - xTrue‖ / ‖xTrue‖

theorem rra_def {E : Type*} [NormedAddCommGroup E] (xRecon xTrue : E) :
    rra xRecon xTrue = ‖xRecon - xTrue‖ / ‖xTrue‖ := by rfl

/-- Affine-scaled unbiased reconstruction predicate: `x_r = a • xBar + b • 1` where `(a, b)`
minimizes `‖xTrue - (a' • xBar + b' • 1)‖₂` over `a', b' ∈ ℝ`. -/
def IsAffineScaledRecon {d : ℕ} (xTrue xBar xRecon : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ a b : ℝ, xRecon = a • xBar + b • (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) ∧
    ∀ a' b' : ℝ,
      ‖xTrue - xRecon‖ ≤
        ‖xTrue - (a' • xBar + b' • (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)))‖

theorem isAffineScaledRecon_def {d : ℕ} (xTrue xBar xRecon : EuclideanSpace ℝ (Fin d)) :
    IsAffineScaledRecon xTrue xBar xRecon =
      (∃ a b : ℝ, xRecon = a • xBar + b • (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)) ∧
        ∀ a' b' : ℝ,
          ‖xTrue - xRecon‖ ≤
            ‖xTrue - (a' • xBar + b' • (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)))‖) := by rfl

/-- Peak Signal-to-Noise Ratio `10 * log₁₀(maxVal^2 / MSE)` on `ℝ^d` (totalized real formula;
monotonicity theorems assume `0 < d`, `0 < maxVal`, and `xRecon ≠ xTrue`). -/
noncomputable def psnr {d : ℕ} (maxVal : ℝ) (xRecon xTrue : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let mse := ‖xRecon - xTrue‖ ^ 2 / (d : ℝ)
  10 * (Real.log (maxVal ^ 2 / mse) / Real.log 10)

theorem psnr_def {d : ℕ} (maxVal : ℝ) (xRecon xTrue : EuclideanSpace ℝ (Fin d)) :
    psnr maxVal xRecon xTrue =
      10 * (Real.log (maxVal ^ 2 / (‖xRecon - xTrue‖ ^ 2 / (d : ℝ))) / Real.log 10) := by rfl

/-- Structural Similarity Index (`SSIM`) between two signals `x, y` with arbitrary constants
`c₁, c₂ : ℝ`, means `μ_x, μ_y`, variances `σ_x^2, σ_y^2`, and covariance `σ_{xy}` (the intended
regime `0 < d`, `0 < c₁`, `0 < c₂` is assumed in self-similarity and bound theorems). -/
noncomputable def ssim (d : ℕ) (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let n : ℝ := (d : ℝ)
  let μx := (∑ i : Fin d, x i) / n
  let μy := (∑ i : Fin d, y i) / n
  let vx := (∑ i : Fin d, (x i - μx) ^ 2) / n
  let vy := (∑ i : Fin d, (y i - μy) ^ 2) / n
  let cxy := (∑ i : Fin d, (x i - μx) * (y i - μy)) / n
  ((2 * μx * μy + c₁) * (2 * cxy + c₂)) /
    ((μx ^ 2 + μy ^ 2 + c₁) * (vx + vy + c₂))

theorem ssim_def (d : ℕ) (c₁ c₂ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ssim d c₁ c₂ x y =
      let n : ℝ := (d : ℝ)
      let μx := (∑ i : Fin d, x i) / n
      let μy := (∑ i : Fin d, y i) / n
      let vx := (∑ i : Fin d, (x i - μx) ^ 2) / n
      let vy := (∑ i : Fin d, (y i - μy) ^ 2) / n
      let cxy := (∑ i : Fin d, (x i - μx) * (y i - μy)) / n
      ((2 * μx * μy + c₁) * (2 * cxy + c₂)) /
        ((μx ^ 2 + μy ^ 2 + c₁) * (vx + vy + c₂)) := by rfl

end SelectionAlgorithmAndMetricsDefs

end Papers.arxiv_2409_16564
