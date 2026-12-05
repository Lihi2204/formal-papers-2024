module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2412_09894.OptimalRecoveryCore
public import Papers.arxiv_2412_09894.OptimalRecoveryCounterexamples
public import Papers.arxiv_2412_09894.OptimalRecoveryNearOptimal

import Mathlib.Data.Matrix.Basis

/-!
# Multiobject Optimal Recovery, Dependent Existence, $\ell_p$ Bounds, and Noisy Observations

This module re-exports the core, near-optimality, and counterexample modules and formalizes the
multiobject optimal recovery framework, independent and linearly dependent existence results,
$\ell_p$ near-optimality bounds, and deterministic noisy-observation reductions from Simon Foucart,
*Optimal Prediction of Multivalued Functions from Point Samples* (`arXiv:2412.09894`, v1), under
standard Lean axioms.

## Main declarations

- `indepModelSet`, `depModelSet`, `singleObsMap`, `multiObsMap`, `multiQoI`, `compQoI`,
  `compAffineRecoveryMap`, `affineRecoveryMap`, `indepComponentAffineMap`,
  `indepComponentLinearMap`: multiobject model sets, observation maps, and recovery maps.
- `propIndep`, `exists_affine_optimal_indep`, `exists_linear_optimal_indep`,
  `gwce_infty_eq_iSup_comp`, `exists_affine_optimal_linfty_of_convex`, `propDep`:
  componentwise $\ell_p$-optimal affine and linear recovery for independent components and
  $\ell_\infty$-optimal affine recovery for linearly dependent components.
- `isNearOptimalRecovery_l1_of_isOptimalRecovery_linfty`, `exists_affine_nearOptimal_dep_lp`,
  `noisyGwce`, `compoundNoisyModelSet`, `noisyGwce_eq_gwce`, `exists_affine_optimal_noisy_linfty`:
  $\ell_1$ near-optimality of $\ell_\infty$-optimal maps, $O(\sqrt{N})$ near-optimal affine
  recovery in $\ell_p^N$, and deterministic noisy-observation reduction.

## Source correspondence

Corresponds to `main.tex`:
- Proposition `PropIndep` (Subsection 2.2): `indepModelSet`, `singleObsMap`, `multiObsMap`,
  `multiQoI`, `propIndep`, `exists_affine_optimal_indep`, `exists_linear_optimal_indep`.
- Proposition `PropDep` (Subsection 2.3): `depModelSet`, `compQoI`, `compAffineRecoveryMap`,
  `affineRecoveryMap`, `gwce_infty_eq_iSup_comp`, `propDep`.
- Section `SecConc` (Section 5): `isNearOptimalRecovery_l1_of_isOptimalRecovery_linfty`,
  `exists_affine_nearOptimal_dep_lp`, `noisyGwce`, `compoundNoisyModelSet`, `noisyGwce_eq_gwce`,
  `exists_affine_optimal_noisy_linfty`.
-/

@[expose] public section

open Module Set Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_09894

/-! ### 4. Multiobject Recovery: Independent and Dependent Components -/

/-- Independent multiobject model set
$\boldsymbol{\mathcal{K}}^{\mathrm{ind}} = \{ \mathbf{f} \in F^N : f_n \in \mathcal{K}_n
\text{ for all } n \}$. -/
def indepModelSet {F : Type*} {N : ℕ} (K : Fin N → Set F) : Set (Fin N → F) :=
  {f | ∀ n, f n ∈ K n}

/-- Defining formula for `indepModelSet`. -/
theorem indepModelSet_def {F : Type*} {N : ℕ} (K : Fin N → Set F) :
    indepModelSet K = {f | ∀ n, f n ∈ K n} :=
  rfl

/-- Membership characterization for `indepModelSet`. -/
@[simp, grind =]
theorem mem_indepModelSet_iff {F : Type*} {N : ℕ} {K : Fin N → Set F} {f : Fin N → F} :
    f ∈ indepModelSet K ↔ ∀ n, f n ∈ K n :=
  Iff.rfl

/-- `indepModelSet K` is convex whenever every component set `K n` is convex. -/
theorem convex_indepModelSet {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    {K : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n)) :
    Convex ℝ (indepModelSet K) :=
  fun _ hf₁ _ hf₂ _ _ ha hb hab n ↦ hK n (hf₁ n) (hf₂ n) ha hb hab

/-- Linearly dependent multiobject model set
$\boldsymbol{\mathcal{K}}^{\mathrm{dep}} = \{ \mathbf{f} \in F^N : f_n \in \mathcal{K}_n
\text{ for all } n \text{ and } A \mathbf{f} = \mathbf{b} \}$. -/
def depModelSet {F : Type*} [AddCommGroup F] [Module ℝ F] {N L : ℕ}
    (K : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) : Set (Fin N → F) :=
  {f | (∀ n, f n ∈ K n) ∧ ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ}

/-- Defining formula for `depModelSet`. -/
theorem depModelSet_def {F : Type*} [AddCommGroup F] [Module ℝ F] {N L : ℕ}
    (K : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) :
    depModelSet K A b = {f | (∀ n, f n ∈ K n) ∧ ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ} :=
  rfl

/-- Membership characterization for `depModelSet`. -/
@[simp, grind =]
theorem mem_depModelSet_iff {F : Type*} [AddCommGroup F] [Module ℝ F] {N L : ℕ}
    {K : Fin N → Set F} {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → F} {f : Fin N → F} :
    f ∈ depModelSet K A b ↔ (∀ n, f n ∈ K n) ∧ ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ :=
  Iff.rfl

/-- Decomposition $\boldsymbol{\mathcal{K}}^{\mathrm{dep}} =
\boldsymbol{\mathcal{K}}^{\mathrm{ind}} \cap \{ \mathbf{f} : A \mathbf{f} = \mathbf{b} \}$. -/
theorem depModelSet_eq_inter {F : Type*} [AddCommGroup F] [Module ℝ F] {N L : ℕ}
    (K : Fin N → Set F) (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) :
    depModelSet K A b = indepModelSet K ∩ {f | ∀ ℓ, ∑ n, A ℓ n • f n = b ℓ} :=
  rfl

/-- `depModelSet K A b` is convex whenever every component set `K n` is convex. -/
theorem convex_depModelSet {F : Type*} [AddCommGroup F] [Module ℝ F] {N L : ℕ}
    {K : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) :
    Convex ℝ (depModelSet K A b) := by
  intro f₁ hf₁ f₂ hf₂ u v hu hv huv
  refine ⟨convex_indepModelSet hK hf₁.1 hf₂.1 hu hv huv, fun ℓ ↦ ?_⟩
  calc ∑ n, A ℓ n • (u • f₁ + v • f₂) n
      = u • (∑ n, A ℓ n • f₁ n) + v • (∑ n, A ℓ n • f₂ n) := by
        simp_rw [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
          smul_comm (A ℓ _)]
    _ = u • b ℓ + v • b ℓ := by rw [hf₁.2 ℓ, hf₂.2 ℓ]
    _ = b ℓ := by rw [← add_smul, huv, one_smul]

/-- Single-object observation map $\lambda : F \to \mathbb{R}^M$,
$f \mapsto (\lambda_1(f), \ldots, \lambda_M(f))$. -/
def singleObsMap {F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) : F →ₗ[ℝ] (Fin M → ℝ) where
  toFun f m := lam m f
  map_add' f₁ f₂ := by ext m; exact (lam m).map_add f₁ f₂
  map_smul' r f := by ext m; exact (lam m).map_smul r f

/-- Defining formula for `singleObsMap`. -/
theorem singleObsMap_def {F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) :
    (singleObsMap lam : F → Fin M → ℝ) = fun f m ↦ lam m f :=
  rfl

/-- Coordinate evaluation of `singleObsMap`. -/
@[simp, grind =]
theorem singleObsMap_apply {F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (f : F) (m : Fin M) :
    singleObsMap lam f m = lam m f :=
  rfl

/-- Multiobject matrix observation map $\Lambda : F^N \to \mathbb{R}^{M \times N}$ given by
$(\Lambda \mathbf{f})_{m, n} = \lambda_m(f_n)$. -/
def multiObsMap {F : Type*} [AddCommGroup F] [Module ℝ F] {M N : ℕ}
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) : (Fin N → F) →ₗ[ℝ] Matrix (Fin M) (Fin N) ℝ where
  toFun f m n := lam m (f n)
  map_add' f₁ f₂ := by ext m n; exact (lam m).map_add (f₁ n) (f₂ n)
  map_smul' r f := by ext m n; exact (lam m).map_smul r (f n)

/-- Defining formula for `multiObsMap`. -/
theorem multiObsMap_def {F : Type*} [AddCommGroup F] [Module ℝ F] {M N : ℕ}
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) :
    (multiObsMap lam : (Fin N → F) → Matrix (Fin M) (Fin N) ℝ) = fun f m n ↦ lam m (f n) :=
  rfl

/-- Entry evaluation of `multiObsMap`. -/
@[simp, grind =]
theorem multiObsMap_apply {F : Type*} [AddCommGroup F] [Module ℝ F] {M N : ℕ}
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (f : Fin N → F) (m : Fin M) (n : Fin N) :
    multiObsMap lam f m n = lam m (f n) :=
  rfl

/-- Multiobject quantity of interest $\Gamma : F^N \to \ell_p^N(\mathbb{R})$ given by
$\Gamma(\mathbf{f}) = (\gamma_1(f_1), \ldots, \gamma_N(f_N))$. -/
def multiQoI (p : ℝ≥0∞) {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) : (Fin N → F) →ₗ[ℝ] PiLp p (fun _ : Fin N ↦ ℝ) where
  toFun f := WithLp.toLp p (fun n ↦ γ n (f n))
  map_add' f₁ f₂ := by ext n; exact (γ n).map_add (f₁ n) (f₂ n)
  map_smul' r f := by ext n; exact (γ n).map_smul r (f n)

/-- Defining formula for `multiQoI`. -/
theorem multiQoI_def (p : ℝ≥0∞) {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) (f : Fin N → F) :
    multiQoI p γ f = WithLp.toLp p (fun n ↦ γ n (f n)) :=
  rfl

/-- Coordinate evaluation of `multiQoI`. -/
@[simp, grind =]
theorem multiQoI_apply (p : ℝ≥0∞) {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) (f : Fin N → F) (n : Fin N) :
    multiQoI p γ f n = γ n (f n) :=
  rfl

/-- Scalar $j$-th component quantity of interest $\mathbf{f} \in F^N \mapsto \gamma_j(f_j) \in
\mathbb{R}$. -/
def compQoI {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N) : (Fin N → F) →ₗ[ℝ] ℝ where
  toFun f := γ j (f j)
  map_add' f₁ f₂ := (γ j).map_add (f₁ j) (f₂ j)
  map_smul' r f := (γ j).map_smul r (f j)

/-- Defining formula for `compQoI`. -/
theorem compQoI_def {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N) :
    (compQoI γ j : (Fin N → F) → ℝ) = fun f ↦ γ j (f j) :=
  rfl

/-- Evaluation of `compQoI`. -/
@[simp, grind =]
theorem compQoI_apply {F : Type*} [AddCommGroup F] [Module ℝ F] {N : ℕ}
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) (j : Fin N) (f : Fin N → F) :
    compQoI γ j f = γ j (f j) :=
  rfl

/-- Scalar affine recovery map on matrix observations $y \in \mathbb{R}^{M \times N}$ given by
$y \mapsto \sum_{m=1}^M \sum_{n=1}^N y_{m, n} c_{m, n} + d$. -/
def compAffineRecoveryMap {M N : ℕ} (c : Matrix (Fin M) (Fin N) ℝ) (d : ℝ) :
    Matrix (Fin M) (Fin N) ℝ →ᵃ[ℝ] ℝ where
  toFun y := (∑ m : Fin M, ∑ n : Fin N, y m n * c m n) + d
  linear :=
    { toFun := fun y ↦ ∑ m : Fin M, ∑ n : Fin N, y m n * c m n
      map_add' := fun y₁ y₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by simp [Finset.mul_sum, mul_assoc] }
  map_vadd' p v := by
    change (∑ m, ∑ n, (v m n + p m n) * c m n) + d =
      (∑ m, ∑ n, v m n * c m n) + ((∑ m, ∑ n, p m n * c m n) + d)
    simp only [add_mul, Finset.sum_add_distrib, add_assoc]

/-- Defining formula for `compAffineRecoveryMap`. -/
theorem compAffineRecoveryMap_def {M N : ℕ} (c : Matrix (Fin M) (Fin N) ℝ) (d : ℝ) :
    (compAffineRecoveryMap c d : Matrix (Fin M) (Fin N) ℝ → ℝ) =
      fun y ↦ (∑ m : Fin M, ∑ n : Fin N, y m n * c m n) + d :=
  rfl

/-- Evaluation of `compAffineRecoveryMap`. -/
@[simp, grind =]
theorem compAffineRecoveryMap_apply {M N : ℕ} (c : Matrix (Fin M) (Fin N) ℝ) (d : ℝ)
    (y : Matrix (Fin M) (Fin N) ℝ) :
    compAffineRecoveryMap c d y = (∑ m : Fin M, ∑ n : Fin N, y m n * c m n) + d :=
  rfl

/-- Every scalar affine map $\Delta : \mathbb{R}^{M \times N} \to^{\mathrm{a}} \mathbb{R}$ admits
the explicit representation `compAffineRecoveryMap c d`. -/
theorem exists_eq_compAffineRecoveryMap {M N : ℕ} (Δ : Matrix (Fin M) (Fin N) ℝ →ᵃ[ℝ] ℝ) :
    ∃ (c : Matrix (Fin M) (Fin N) ℝ) (d : ℝ), Δ = compAffineRecoveryMap c d := by
  let c : Matrix (Fin M) (Fin N) ℝ := fun m n ↦ Δ.linear (Matrix.single m n 1)
  let d : ℝ := Δ 0
  refine ⟨c, d, ?_⟩
  ext y
  have hy_decomp : y = ∑ m : Fin M, ∑ n : Fin N, y m n • Matrix.single m n (1 : ℝ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro n _ hnj
        rw [Matrix.single_apply, ite_eq_right (fun h ↦ hnj h.2), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    · intro m _ hmi
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [Matrix.single_apply, ite_eq_right (fun h ↦ hmi h.1), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have hΔ : Δ y = Δ.linear y + Δ 0 := by
    simpa using Δ.map_vadd 0 y
  rw [hΔ, compAffineRecoveryMap_apply]
  congr 1
  conv_lhs => rw [hy_decomp]
  simp only [map_sum, LinearMap.map_smul, smul_eq_mul, c]

/-- Vector-valued affine recovery map
$\Delta^{\mathrm{aff}} : \mathbb{R}^{M \times N} \to^{\mathrm{a}} \ell_p^N(\mathbb{R})$ assembled
from scalar affine coordinate maps `compAffineRecoveryMap (c j) (d j)`. -/
def affineRecoveryMap (p : ℝ≥0∞) {M N : ℕ}
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d : Fin N → ℝ) :
    Matrix (Fin M) (Fin N) ℝ →ᵃ[ℝ] PiLp p (fun _ : Fin N ↦ ℝ) where
  toFun y := WithLp.toLp p (fun j ↦ compAffineRecoveryMap (c j) (d j) y)
  linear :=
    { toFun := fun y ↦ WithLp.toLp p (fun j ↦ (compAffineRecoveryMap (c j) (d j)).linear y)
      map_add' := fun y₁ y₂ ↦ by ext j; exact (compAffineRecoveryMap (c j) (d j)).linear.map_add _ _
      map_smul' := fun r y ↦ by
        ext j; exact (compAffineRecoveryMap (c j) (d j)).linear.map_smul _ _ }
  map_vadd' y₀ v := by
    ext j
    exact (compAffineRecoveryMap (c j) (d j)).map_vadd y₀ v

/-- Defining formula for `affineRecoveryMap`. -/
theorem affineRecoveryMap_def (p : ℝ≥0∞) {M N : ℕ}
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d : Fin N → ℝ)
    (y : Matrix (Fin M) (Fin N) ℝ) :
    affineRecoveryMap p c d y = WithLp.toLp p (fun j ↦ compAffineRecoveryMap (c j) (d j) y) :=
  rfl

/-- Coordinate evaluation of `affineRecoveryMap`. -/
@[simp, grind =]
theorem affineRecoveryMap_apply (p : ℝ≥0∞) {M N : ℕ}
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d : Fin N → ℝ)
    (y : Matrix (Fin M) (Fin N) ℝ) (j : Fin N) :
    affineRecoveryMap p c d y j = compAffineRecoveryMap (c j) (d j) y :=
  rfl

/-- Componentwise affine recovery map $\Delta^{\mathrm{aff}}(y)_n = \Delta_n(y_{\cdot, n})$ for
independent multiobject recovery. -/
def indepComponentAffineMap (p : ℝ≥0∞) {M N : ℕ}
    (Δ : Fin N → ((Fin M → ℝ) →ᵃ[ℝ] ℝ)) :
    Matrix (Fin M) (Fin N) ℝ →ᵃ[ℝ] PiLp p (fun _ : Fin N ↦ ℝ) where
  toFun y := WithLp.toLp p (fun n ↦ Δ n (fun m ↦ y m n))
  linear :=
    { toFun := fun y ↦ WithLp.toLp p (fun n ↦ (Δ n).linear (fun m ↦ y m n))
      map_add' := fun y₁ y₂ ↦ by
        ext n
        exact (Δ n).linear.map_add (fun m ↦ y₁ m n) (fun m ↦ y₂ m n)
      map_smul' := fun r y ↦ by
        ext n
        exact (Δ n).linear.map_smul r (fun m ↦ y m n) }
  map_vadd' y₀ v := by
    ext n
    exact (Δ n).map_vadd (fun m ↦ y₀ m n) (fun m ↦ v m n)

/-- Coordinate evaluation of `indepComponentAffineMap`. -/
@[simp, grind =]
theorem indepComponentAffineMap_apply (p : ℝ≥0∞) {M N : ℕ}
    (Δ : Fin N → ((Fin M → ℝ) →ᵃ[ℝ] ℝ)) (y : Matrix (Fin M) (Fin N) ℝ) (n : Fin N) :
    indepComponentAffineMap p Δ y n = Δ n (fun m ↦ y m n) :=
  rfl

/-- Componentwise linear recovery map $\Delta^{\mathrm{lin}}(y)_n = \Delta_n(y_{\cdot, n})$ for
origin-symmetric independent multiobject recovery. -/
def indepComponentLinearMap (p : ℝ≥0∞) {M N : ℕ}
    (Δ : Fin N → ((Fin M → ℝ) →ₗ[ℝ] ℝ)) :
    Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] PiLp p (fun _ : Fin N ↦ ℝ) where
  toFun y := WithLp.toLp p (fun n ↦ Δ n (fun m ↦ y m n))
  map_add' y₁ y₂ := by
    ext n
    exact (Δ n).map_add (fun m ↦ y₁ m n) (fun m ↦ y₂ m n)
  map_smul' r y := by
    ext n
    exact (Δ n).map_smul r (fun m ↦ y m n)

/-- Coordinate evaluation of `indepComponentLinearMap`. -/
@[simp, grind =]
theorem indepComponentLinearMap_apply (p : ℝ≥0∞) {M N : ℕ}
    (Δ : Fin N → ((Fin M → ℝ) →ₗ[ℝ] ℝ)) (y : Matrix (Fin M) (Fin N) ℝ) (n : Fin N) :
    indepComponentLinearMap p Δ y n = Δ n (fun m ↦ y m n) :=
  rfl

/-- Coordinatewise monotonicity of the `PiLp p` norm on `Fin N → ℝ`. -/
private theorem piLp_norm_mono (p : ℝ≥0∞) [Fact (1 ≤ p)] {N : ℕ} {u v : Fin N → ℝ}
    (huv : ∀ n : Fin N, |u n| ≤ |v n|) :
    ‖WithLp.toLp p u‖ ≤ ‖WithLp.toLp p v‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [PiLp.norm_toLp, PiLp.norm_toLp, Pi.norm_def, Pi.norm_def]
    exact_mod_cast Finset.sup_mono_fun fun n _ ↦ by
      change ‖u n‖₊ ≤ ‖v n‖₊
      simpa [← NNReal.coe_le_coe, Real.norm_eq_abs] using huv n
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    exact Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using huv n) hp_pos.le

/-- Supremum interchange for `PiLp p` norms over product index sets. -/
private theorem iSup_piLp_enorm_le_of_coord_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {N : ℕ}
    {α β : Fin N → Type*} [∀ n, Nonempty (β n)]
    (g₁ : (n : Fin N) → α n → ℝ) (g₂ : (n : Fin N) → β n → ℝ)
    (hle : ∀ n : Fin N, (⨆ a : α n, ‖g₁ n a‖ₑ) ≤ ⨆ b : β n, ‖g₂ n b‖ₑ) :
    (⨆ a : (n : Fin N) → α n, ‖WithLp.toLp p (fun n ↦ g₁ n (a n))‖ₑ) ≤
      ⨆ b : (n : Fin N) → β n, ‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ₑ := by
  refine iSup_le fun a ↦ ?_
  by_cases htop : (⨆ b : (n : Fin N) → β n, ‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ₑ) = ⊤
  · rw [htop]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε_nn hε_pos _ ↦ ?_
  set δ : ℝ := (ε_nn : ℝ) / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos (NNReal.coe_pos.2 hε_pos) (by positivity)
  have hex_b : ∀ n : Fin N, ∃ b : β n, |g₁ n (a n)| ≤ |g₂ n b| + δ := fun n ↦ by
    set Sn : ℝ≥0∞ := ⨆ b : β n, ‖g₂ n b‖ₑ
    have hSn_ne_top : Sn ≠ ⊤ := fun hSn_top ↦ by
      apply htop
      rw [eq_top_iff, ← hSn_top]
      refine iSup_le fun b₀ ↦ ?_
      let b_vec : (k : Fin N) → β k := fun k ↦
        if hk : k = n then hk ▸ b₀ else Classical.arbitrary (β k)
      have hcoord : ‖g₂ n b₀‖ₑ ≤ ‖WithLp.toLp p (fun k ↦ g₂ k (b_vec k))‖ₑ := by
        have hb_eq : g₂ n (b_vec n) = g₂ n b₀ := by simp [b_vec]
        rw [← hb_eq]
        exact PiLp.eNorm_apply_le (WithLp.toLp p (fun k ↦ g₂ k (b_vec k))) n
      exact hcoord.trans (le_iSup (fun b : (k : Fin N) → β k ↦
        ‖WithLp.toLp p (fun k ↦ g₂ k (b k))‖ₑ) b_vec)
    have ha_le_Sn : |g₁ n (a n)| ≤ Sn.toReal := by
      have h1 : ‖g₁ n (a n)‖ₑ ≤ ENNReal.ofReal Sn.toReal := by
        rw [ENNReal.ofReal_toReal hSn_ne_top]
        exact (le_iSup (fun x ↦ ‖g₁ n x‖ₑ) (a n)).trans (hle n)
      rw [← ofReal_norm, Real.norm_eq_abs] at h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1
    rcases le_or_gt Sn.toReal δ with hSn_le | hSn_gt
    · exact ⟨Classical.arbitrary (β n), by linarith [abs_nonneg (g₂ n (Classical.arbitrary (β n)))]⟩
    · have hlt : ENNReal.ofReal (Sn.toReal - δ) < Sn := by
        have hlt_real : ENNReal.ofReal (Sn.toReal - δ) < ENNReal.ofReal Sn.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (hδ_pos.trans hSn_gt)).2 (by linarith)
        rwa [ENNReal.ofReal_toReal hSn_ne_top] at hlt_real
      obtain ⟨b, hb⟩ := lt_iSup_iff.1 hlt
      have hb_real : Sn.toReal - δ < |g₂ n b| := by
        have hlt_real : ENNReal.ofReal (Sn.toReal - δ) < ENNReal.ofReal |g₂ n b| := by
          simpa only [← ofReal_norm, Real.norm_eq_abs] using hb
        have hpos_g : 0 < |g₂ n b| := by
          by_contra! hle0
          have h0 : |g₂ n b| = 0 := le_antisymm hle0 (abs_nonneg _)
          rw [h0, ENNReal.ofReal_zero] at hlt_real
          exact not_lt_zero (ENNReal.ofReal_pos.2 (sub_pos.2 hSn_gt) |>.trans hlt_real)
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_g).1 hlt_real
      exact ⟨b, by linarith⟩
  choose b hb using hex_b
  have hsingle_le :
      ∀ j : Fin N, ‖WithLp.toLp p (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ))‖ ≤ 1 :=
    fun j ↦ by
      change ‖PiLp.single (β := fun _ : Fin N ↦ ℝ) p j (1 : ℝ)‖ ≤ 1
      rw [PiLp.norm_single]
      norm_num
  have hconst_le : ‖WithLp.toLp p (fun _ : Fin N ↦ δ)‖ ≤ (ε_nn : ℝ) := by
    have hsum_eq : WithLp.toLp p (fun _ : Fin N ↦ δ) =
        ∑ j : Fin N, δ • WithLp.toLp p (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ)) := by
      ext k
      simp [Pi.single_apply]
    rw [hsum_eq]
    calc ‖∑ j : Fin N, δ • WithLp.toLp p (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ))‖
        ≤ ∑ j : Fin N, ‖δ • WithLp.toLp p (Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, δ * 1 := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
          exact mul_le_mul_of_nonneg_left (hsingle_le j) hδ_pos.le
      _ = (N : ℝ) * δ := by simp
      _ ≤ (ε_nn : ℝ) := by
          dsimp [δ]
          rw [← mul_div_assoc, mul_comm (N : ℝ) (ε_nn : ℝ), mul_div_assoc,
            mul_le_iff_le_one_right (NNReal.coe_pos.2 hε_pos), div_le_one (by positivity)]
          linarith
  have hnorm_le : ‖WithLp.toLp p (fun n ↦ g₁ n (a n))‖ ≤
      ‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ + (ε_nn : ℝ) := by
    have h1 : ‖WithLp.toLp p (fun n ↦ g₁ n (a n))‖ ≤
        ‖WithLp.toLp p (fun n ↦ |g₂ n (b n)| + δ)‖ :=
      piLp_norm_mono p fun n ↦ (hb n).trans (le_abs_self _)
    have h2 : WithLp.toLp p (fun n ↦ |g₂ n (b n)| + δ) =
        WithLp.toLp p (fun n ↦ |g₂ n (b n)|) + WithLp.toLp p (fun _ ↦ δ) := rfl
    have h3 : ‖WithLp.toLp p (fun n ↦ |g₂ n (b n)|)‖ ≤
        ‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ :=
      piLp_norm_mono p fun n ↦ by simp
    calc ‖WithLp.toLp p (fun n ↦ g₁ n (a n))‖
        ≤ ‖WithLp.toLp p (fun n ↦ |g₂ n (b n)|) + WithLp.toLp p (fun _ ↦ δ)‖ := by rwa [← h2]
      _ ≤ ‖WithLp.toLp p (fun n ↦ |g₂ n (b n)|)‖ + ‖WithLp.toLp p (fun _ ↦ δ)‖ :=
          norm_add_le _ _
      _ ≤ ‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ + (ε_nn : ℝ) := add_le_add h3 hconst_le
  calc ‖WithLp.toLp p (fun n ↦ g₁ n (a n))‖ₑ
      = ENNReal.ofReal ‖WithLp.toLp p (fun n ↦ g₁ n (a n))‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ + (ε_nn : ℝ)) :=
        ENNReal.ofReal_le_ofReal hnorm_le
    _ = ‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ₑ + (ε_nn : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (NNReal.coe_nonneg _), ofReal_norm,
          ENNReal.ofReal_coe_nnreal]
    _ ≤ (⨆ b' : (n : Fin N) → β n, ‖WithLp.toLp p (fun n ↦ g₂ n (b' n))‖ₑ) + ε_nn :=
        add_le_add_left (le_iSup (fun b' : (n : Fin N) → β n ↦
          ‖WithLp.toLp p (fun n ↦ g₂ n (b' n))‖ₑ) b) _

/-- Componentwise $\ell_p$-optimal affine recovery for independent multiobject model sets
$\boldsymbol{\mathcal{K}}^{\mathrm{ind}}$ ($p \in [1, \infty]$): assembling optimal scalar affine
recovery maps $\Delta_n$ coordinatewise produces an optimal recovery map on
$\boldsymbol{\mathcal{K}}^{\mathrm{ind}}$. -/
theorem propIndep (p : ℝ≥0∞) [Fact (1 ≤ p)] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {M N : ℕ} {K : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n))
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ))
    (Δ : Fin N → ((Fin M → ℝ) →ᵃ[ℝ] ℝ))
    (hopt : ∀ n, IsOptimalRecovery (K n) (singleObsMap lam) (γ n) (Δ n)) :
    IsOptimalRecovery (indepModelSet K) (multiObsMap lam) (multiQoI p γ)
      (indepComponentAffineMap p Δ) := by
  by_cases hempty : ∃ n : Fin N, K n = ∅
  · rcases hempty with ⟨n₀, hn₀⟩
    have hind_empty : indepModelSet K = ∅ := by
      ext f
      simp only [mem_indepModelSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hf
      have := hf n₀
      rw [hn₀] at this
      exact this
    intro Δ'
    simp [hind_empty]
  push Not at hempty
  have hne : ∀ n : Fin N, (K n).Nonempty := fun n ↦ hempty n
  let α : Fin N → Type _ := fun n ↦ {f : F // f ∈ K n}
  let β : Fin N → Type _ :=
    fun n ↦ {h : F // h ∈ (LinearMap.ker (singleObsMap lam) : Set F) ∩ symModelSet (K n)}
  have _ : ∀ n, Nonempty (β n) := fun n ↦
    ⟨⟨0, (singleObsMap lam).map_zero, zero_mem_symModelSet (hne n)⟩⟩
  let g₁ : (n : Fin N) → α n → ℝ := fun n f ↦ γ n f.1 - Δ n (singleObsMap lam f.1)
  let g₂ : (n : Fin N) → β n → ℝ := fun n h ↦ γ n h.1
  have hcoord_le : ∀ n : Fin N, (⨆ a : α n, ‖g₁ n a‖ₑ) ≤ ⨆ b : β n, ‖g₂ n b‖ₑ := fun n ↦ by
    obtain ⟨Δ₀, -, hΔ₀_eq⟩ := propApp_scalar_affine (hK n) (singleObsMap lam) (γ n)
    have h1 : (⨆ a : α n, ‖g₁ n a‖ₑ) = gwce (K n) (singleObsMap lam) (γ n) (Δ n) := by
      rw [gwce_def, iSup_subtype']
    have h2 : (⨆ b : β n, ‖g₂ n b‖ₑ) = infoLowerBound (K n) (singleObsMap lam) (γ n) := by
      rw [infoLowerBound_def, iSup_subtype']
    rw [h1, h2, ← hΔ₀_eq]
    exact hopt n Δ₀
  have hmain := iSup_piLp_enorm_le_of_coord_le p g₁ g₂ hcoord_le
  have hlhs : gwce (indepModelSet K) (multiObsMap lam) (multiQoI p γ)
      (indepComponentAffineMap p Δ) ≤
      ⨆ a : (n : Fin N) → α n, ‖WithLp.toLp p (fun n ↦ g₁ n (a n))‖ₑ := by
    rw [gwce_le_iff]
    intro f hf
    let a : (n : Fin N) → α n := fun n ↦ ⟨f n, hf n⟩
    have heq : multiQoI p γ f - indepComponentAffineMap p Δ (multiObsMap lam f) =
        WithLp.toLp p (fun n ↦ g₁ n (a n)) := by
      ext n
      rfl
    rw [heq]
    exact le_iSup (fun a' : (n : Fin N) → α n ↦ ‖WithLp.toLp p (fun n ↦ g₁ n (a' n))‖ₑ) a
  have hrhs : (⨆ b : (n : Fin N) → β n, ‖WithLp.toLp p (fun n ↦ g₂ n (b n))‖ₑ) ≤
      infoLowerBound (indepModelSet K) (multiObsMap lam) (multiQoI p γ) := by
    refine iSup_le fun b ↦ ?_
    let h : Fin N → F := fun n ↦ (b n).1
    have hh_ker : h ∈ LinearMap.ker (multiObsMap lam) := by
      rw [LinearMap.mem_ker]
      ext m n
      have hbn : singleObsMap lam (h n) = 0 := (b n).2.1
      exact congrFun hbn m
    have hh_sym : h ∈ symModelSet (indepModelSet K) := by
      choose f₁ hf₁ f₂ hf₂ hdiff using fun n : Fin N ↦ mem_symModelSet_iff.1 (b n).2.2
      refine mem_symModelSet_iff.2 ⟨f₁, hf₁, f₂, hf₂, ?_⟩
      ext n
      exact hdiff n
    have heq : WithLp.toLp p (fun n ↦ g₂ n (b n)) = multiQoI p γ h := rfl
    rw [heq, infoLowerBound_def]
    exact le_iSup₂ (f := fun z _ ↦ ‖multiQoI p γ z‖ₑ) h ⟨hh_ker, hh_sym⟩
  exact isOptimalRecovery_of_gwce_le_iInf
    ((hlhs.trans (hmain.trans hrhs)).trans
      (infoLowerBound_le_iInf_gwce (indepModelSet K) (multiObsMap lam) (multiQoI p γ)))

/-- Existence of a componentwise affine $\ell_p$-optimal recovery map on any independent model set
$\boldsymbol{\mathcal{K}}^{\mathrm{ind}}$ with convex components. -/
theorem exists_affine_optimal_indep (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    {M N : ℕ} {K : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n))
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) :
    ∃ Δ : Fin N → ((Fin M → ℝ) →ᵃ[ℝ] ℝ),
      IsOptimalRecovery (indepModelSet K) (multiObsMap lam) (multiQoI p γ)
        (indepComponentAffineMap p Δ) := by
  choose Δ hΔ _ using fun n : Fin N ↦ propApp_scalar_affine (hK n) (singleObsMap lam) (γ n)
  exact ⟨Δ, propIndep p hK lam γ Δ hΔ⟩

/-- Existence of a componentwise **linear** $\ell_p$-optimal recovery map on any independent model
set $\boldsymbol{\mathcal{K}}^{\mathrm{ind}}$ whose components are convex and symmetric about the
origin. -/
theorem exists_linear_optimal_indep (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    {M N : ℕ} {K : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n))
    (hsym : ∀ (n : Fin N) (f : F), f ∈ K n → -f ∈ K n)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) :
    ∃ Δ : Fin N → ((Fin M → ℝ) →ₗ[ℝ] ℝ),
      IsOptimalRecovery (indepModelSet K) (multiObsMap lam) (multiQoI p γ)
        (indepComponentLinearMap p Δ) := by
  choose Δ hΔ _ using fun n : Fin N ↦
    propApp_scalar_linear (hK n) (hsym n) (singleObsMap lam) (γ n)
  refine ⟨Δ, ?_⟩
  have hopt := propIndep p hK lam γ (fun n ↦ (Δ n).toAffineMap) hΔ
  have heq : (indepComponentAffineMap p (fun n ↦ (Δ n).toAffineMap) :
      Matrix (Fin M) (Fin N) ℝ → PiLp p (fun _ : Fin N ↦ ℝ)) = indepComponentLinearMap p Δ := rfl
  rwa [heq] at hopt

/-- Coordinatewise decomposition of the $\ell_\infty$ worst-case error: for any model set
$S \subseteq F^N$ and any recovery map $\Delta : \mathbb{R}^{M \times N} \to \ell_\infty^N$,
`gwce S (multiObsMap lam) (multiQoI ⊤ γ) Δ` equals the supremum over $n \in \{1, \ldots, N\}$ of
the scalar worst-case errors of its coordinate maps. -/
theorem gwce_infty_eq_iSup_comp {F : Type*} [AddCommGroup F] [Module ℝ F] {M N : ℕ}
    (S : Set (Fin N → F)) (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ))
    (Δ : Matrix (Fin M) (Fin N) ℝ → PiLp ⊤ (fun _ : Fin N ↦ ℝ)) :
    gwce S (multiObsMap lam) (multiQoI ⊤ γ) Δ =
      ⨆ n : Fin N, gwce S (multiObsMap lam) (compQoI γ n) (fun y ↦ Δ y n) := by
  have hnorm_sup : ∀ f : Fin N → F,
      ‖multiQoI ⊤ γ f - Δ (multiObsMap lam f)‖ₑ =
        ⨆ n : Fin N, ‖compQoI γ n f - Δ (multiObsMap lam f) n‖ₑ := fun f ↦ by
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · have h0 : multiQoI ⊤ γ f - Δ (multiObsMap lam f) = 0 := Subsingleton.elim _ _
      simp [h0]
    · have hnorm_le_iff : ∀ n : Fin N,
          ‖compQoI γ n f - Δ (multiObsMap lam f) n‖ₑ ≤
            ‖multiQoI ⊤ γ f - Δ (multiObsMap lam f)‖ₑ := fun n ↦
        PiLp.eNorm_apply_le (multiQoI ⊤ γ f - Δ (multiObsMap lam f)) n
      refine le_antisymm ?_ (iSup_le hnorm_le_iff)
      have h_sup_mem : ∃ n₀ : Fin N,
          ‖multiQoI ⊤ γ f - Δ (multiObsMap lam f)‖ =
            ‖compQoI γ n₀ f - Δ (multiObsMap lam f) n₀‖ := by
        have h1 : ‖multiQoI ⊤ γ f - Δ (multiObsMap lam f)‖ =
            ↑(Finset.univ.sup fun b : Fin N ↦
              ‖(multiQoI ⊤ γ f - Δ (multiObsMap lam f)) b‖₊) := by
          change ‖WithLp.toLp ⊤ (fun b : Fin N ↦
            (multiQoI ⊤ γ f - Δ (multiObsMap lam f)) b)‖ = _
          rw [PiLp.norm_toLp, Pi.norm_def]
        obtain ⟨n₀, -, hn₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun b : Fin N ↦ ‖(multiQoI ⊤ γ f - Δ (multiObsMap lam f)) b‖₊)
        refine ⟨n₀, ?_⟩
        rw [h1, hn₀, coe_nnNorm]
        rfl
      obtain ⟨n₀, hn₀⟩ := h_sup_mem
      rw [← ofReal_norm, hn₀, ofReal_norm]
      exact le_iSup (fun m ↦ ‖compQoI γ m f - Δ (multiObsMap lam f) m‖ₑ) n₀
  simp only [gwce_def, hnorm_sup]
  rw [iSup_comm]
  refine iSup_congr fun n ↦ ?_
  rw [iSup_comm]

/-- Canonical flattening equivalence `Matrix (Fin M) (Fin N) ℝ ≃ₗ[ℝ] (Fin (M * N) → ℝ)`. -/
private def matrixFlattenLinearEquiv (M N : ℕ) :
    Matrix (Fin M) (Fin N) ℝ ≃ₗ[ℝ] (Fin (M * N) → ℝ) :=
  let e_pair : Matrix (Fin M) (Fin N) ℝ ≃ₗ[ℝ] (Fin M × Fin N → ℝ) :=
    { toFun := fun y p ↦ y p.1 p.2
      invFun := fun g i j ↦ g (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  e_pair.trans (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finProdFinEquiv)

/-- Any convex multiobject model set $S \subseteq F^N$ admits an $\ell_\infty$-optimal affine
recovery map `affineRecoveryMap ⊤ c d`. -/
theorem exists_affine_optimal_linfty_of_convex {F : Type*} [AddCommGroup F] [Module ℝ F]
    {M N : ℕ} {S : Set (Fin N → F)} (hS : Convex ℝ S)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) :
    ∃ (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d : Fin N → ℝ),
      IsOptimalRecovery S (multiObsMap lam) (multiQoI ⊤ γ) (affineRecoveryMap ⊤ c d) := by
  let e_MN := matrixFlattenLinearEquiv M N
  have hex_j : ∀ j : Fin N,
      ∃ (c_j : Matrix (Fin M) (Fin N) ℝ) (d_j : ℝ),
        IsOptimalRecovery S (multiObsMap lam) (compQoI γ j) (compAffineRecoveryMap c_j d_j) := by
    intro j
    obtain ⟨Δ_flat, hΔ_opt, -⟩ :=
      propApp_scalar_affine hS (e_MN.toLinearMap.comp (multiObsMap lam)) (compQoI γ j)
    let Δ_mat : Matrix (Fin M) (Fin N) ℝ →ᵃ[ℝ] ℝ := Δ_flat.comp e_MN.toAffineEquiv.toAffineMap
    obtain ⟨c_j, d_j, hcd⟩ := exists_eq_compAffineRecoveryMap Δ_mat
    refine ⟨c_j, d_j, fun Δ' ↦ ?_⟩
    rw [← hcd]
    have hlhs : gwce S (multiObsMap lam) (compQoI γ j) Δ_mat =
        gwce S (e_MN.toLinearMap.comp (multiObsMap lam)) (compQoI γ j) Δ_flat := rfl
    have hrhs : gwce S (multiObsMap lam) (compQoI γ j) Δ' =
        gwce S (e_MN.toLinearMap.comp (multiObsMap lam)) (compQoI γ j) (Δ' ∘ e_MN.symm) := by
      simp [gwce_def]
    rw [hlhs, hrhs]
    exact hΔ_opt (Δ' ∘ e_MN.symm)
  choose c d hcd using hex_j
  refine ⟨c, d, fun Δ ↦ ?_⟩
  rw [gwce_infty_eq_iSup_comp, gwce_infty_eq_iSup_comp]
  exact iSup_mono fun j ↦ hcd j (fun y ↦ Δ y j)

/-- Existence of an $\ell_\infty$-optimal affine recovery map on the linearly dependent multiobject
model set $\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$ whenever $\mathcal{K}_1, \ldots, \mathcal{K}_N$
are convex. -/
theorem propDep {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) :
    ∃ (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d : Fin N → ℝ),
      IsOptimalRecovery (depModelSet K A b) (multiObsMap lam) (multiQoI ⊤ γ)
        (affineRecoveryMap ⊤ c d) :=
  exists_affine_optimal_linfty_of_convex (convex_depModelSet hK A b) lam γ

/-! ### 5. Parting Thoughts: $\ell_p$ Near-Optimality and Deterministic Observation Noise -/

/-- Any $\ell_\infty$-optimal recovery map over $S \subseteq F^N$ is $\ell_1$-near-optimal with
factor $N$. -/
theorem isNearOptimalRecovery_l1_of_isOptimalRecovery_linfty
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N : ℕ}
    {S : Set (Fin N → F)} {lam : Fin M → (F →ₗ[ℝ] ℝ)} {γ : Fin N → (F →ₗ[ℝ] ℝ)}
    {Δ₀ : Matrix (Fin M) (Fin N) ℝ → PiLp ⊤ (fun _ : Fin N ↦ ℝ)}
    (hopt : IsOptimalRecovery S (multiObsMap lam) (multiQoI ⊤ γ) Δ₀) :
    IsNearOptimalRecovery S (multiObsMap lam) (multiQoI 1 γ) (N : ℝ≥0∞)
      (fun y ↦ WithLp.toLp 1 (WithLp.ofLp (Δ₀ y))) := by
  intro Δ
  have hl1_le_N_linf : ∀ z : Fin N → ℝ,
      ‖WithLp.toLp 1 z‖ₑ ≤ (N : ℝ≥0∞) * ‖WithLp.toLp ⊤ z‖ₑ := fun z ↦ by
    have hreal : ‖WithLp.toLp 1 z‖ ≤ (N : ℝ) * ‖WithLp.toLp ⊤ z‖ := by
      rw [PiLp.norm_eq_of_L1]
      calc ∑ i : Fin N, ‖(WithLp.toLp 1 z) i‖
          ≤ ∑ _ : Fin N, ‖WithLp.toLp ⊤ z‖ :=
            Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le (WithLp.toLp ⊤ z) i
        _ = (N : ℝ) * ‖WithLp.toLp ⊤ z‖ := by simp
    calc ‖WithLp.toLp 1 z‖ₑ = ENNReal.ofReal ‖WithLp.toLp 1 z‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ((N : ℝ) * ‖WithLp.toLp ⊤ z‖) := ENNReal.ofReal_le_ofReal hreal
      _ = (N : ℝ≥0∞) * ‖WithLp.toLp ⊤ z‖ₑ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, ofReal_norm]
  have hlinf_le_l1 : ∀ z : Fin N → ℝ,
      ‖WithLp.toLp ⊤ z‖ₑ ≤ ‖WithLp.toLp 1 z‖ₑ := fun z ↦ by
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · have h0 : WithLp.toLp ⊤ z = 0 := Subsingleton.elim _ _
      simp [h0]
    · have hreal : ‖WithLp.toLp ⊤ z‖ ≤ ‖WithLp.toLp 1 z‖ := by
        rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_of_L1]
        refine ciSup_le fun i ↦ ?_
        exact Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hreal
  have hstep1 : gwce S (multiObsMap lam) (multiQoI 1 γ)
      (fun y ↦ WithLp.toLp 1 (WithLp.ofLp (Δ₀ y))) ≤
      (N : ℝ≥0∞) * gwce S (multiObsMap lam) (multiQoI ⊤ γ) Δ₀ := by
    rw [gwce_le_iff]
    intro f hf
    have heq : multiQoI 1 γ f - WithLp.toLp 1 (WithLp.ofLp (Δ₀ (multiObsMap lam f))) =
        WithLp.toLp 1 (fun n ↦ γ n (f n) - Δ₀ (multiObsMap lam f) n) := rfl
    have heq' : multiQoI ⊤ γ f - Δ₀ (multiObsMap lam f) =
        WithLp.toLp ⊤ (fun n ↦ γ n (f n) - Δ₀ (multiObsMap lam f) n) := rfl
    rw [heq]
    refine (hl1_le_N_linf (fun n ↦ γ n (f n) - Δ₀ (multiObsMap lam f) n)).trans ?_
    rw [← heq']
    exact mul_le_mul_right (le_gwce_of_mem hf) _
  have hstep2 : gwce S (multiObsMap lam) (multiQoI ⊤ γ)
      (fun y ↦ WithLp.toLp ⊤ (WithLp.ofLp (Δ y))) ≤
      gwce S (multiObsMap lam) (multiQoI 1 γ) Δ := by
    rw [gwce_le_iff]
    intro f hf
    have heq : multiQoI ⊤ γ f - WithLp.toLp ⊤ (WithLp.ofLp (Δ (multiObsMap lam f))) =
        WithLp.toLp ⊤ (fun n ↦ γ n (f n) - Δ (multiObsMap lam f) n) := rfl
    have heq' : multiQoI 1 γ f - Δ (multiObsMap lam f) =
        WithLp.toLp 1 (fun n ↦ γ n (f n) - Δ (multiObsMap lam f) n) := rfl
    rw [heq]
    refine (hlinf_le_l1 (fun n ↦ γ n (f n) - Δ (multiObsMap lam f) n)).trans ?_
    rw [← heq']
    exact le_gwce_of_mem hf
  exact hstep1.trans (mul_le_mul_right
    ((hopt (fun y ↦ WithLp.toLp ⊤ (WithLp.ofLp (Δ y)))).trans hstep2) _)

/-- Near-optimal affine recovery on $\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$ in $\ell_p^N$ for
arbitrary $p \in [1, \infty]$ with factor
$2 \min\{\sqrt{N}, 1 + \sqrt{M N}\} \le 2 \sqrt{N}$. -/
theorem exists_affine_nearOptimal_dep_lp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} (hK : ∀ n, Convex ℝ (K n))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) :
    ∃ (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d : Fin N → ℝ),
      IsNearOptimalRecovery (depModelSet K A b) (multiObsMap lam) (multiQoI p γ)
        (2 * min (ENNReal.ofReal √(N : ℝ)) (1 + ENNReal.ofReal √((M * N : ℕ) : ℝ)))
        (affineRecoveryMap p c d) := by
  let Z := PiLp p (fun _ : Fin N ↦ ℝ)
  let e_MN := matrixFlattenLinearEquiv M N
  obtain ⟨Δ_flat, hΔ_near⟩ := propApp_finiteDimensional_affine
    (convex_depModelSet hK A b) (e_MN.toLinearMap.comp (multiObsMap lam)) (multiQoI p γ)
  let Δ_mat : Matrix (Fin M) (Fin N) ℝ →ᵃ[ℝ] Z := Δ_flat.comp e_MN.toAffineEquiv.toAffineMap
  have hex_coord : ∀ j : Fin N,
      ∃ (c_j : Matrix (Fin M) (Fin N) ℝ) (d_j : ℝ),
        ∀ y : Matrix (Fin M) (Fin N) ℝ, Δ_mat y j = compAffineRecoveryMap c_j d_j y := fun j ↦ by
    let proj_j : Z →ᵃ[ℝ] ℝ := (PiLp.projₗ (𝕜 := ℝ) p (fun _ : Fin N ↦ ℝ) j).toAffineMap
    obtain ⟨c_j, d_j, hcd⟩ := exists_eq_compAffineRecoveryMap (proj_j.comp Δ_mat)
    exact ⟨c_j, d_j, fun y ↦ congrFun (congrArg DFunLike.coe hcd) y⟩
  choose c d hcd using hex_coord
  have hΔ_eq : Δ_mat = affineRecoveryMap p c d := by
    ext y j
    exact hcd j y
  have hdim_Z : Module.finrank ℝ Z = N := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv p ℝ (Fin N → ℝ)), Module.finrank_fin_fun]
  have hfac_le : propAppFactor Z (M * N) ≤
      min (ENNReal.ofReal √(N : ℝ)) (1 + ENNReal.ofReal √((M * N : ℕ) : ℝ)) := by
    refine min_le_min ?_ le_rfl
    simpa [hdim_Z] using NormedSpace.projectionConstant_le_sqrt_finrank (𝕜 := ℝ) Z
  refine ⟨c, d, fun Δ' ↦ ?_⟩
  have hlhs : gwce (depModelSet K A b) (multiObsMap lam) (multiQoI p γ) (affineRecoveryMap p c d) =
      gwce (depModelSet K A b) (e_MN.toLinearMap.comp (multiObsMap lam)) (multiQoI p γ) Δ_flat := by
    rw [← hΔ_eq]
    rfl
  have hrhs : gwce (depModelSet K A b) (multiObsMap lam) (multiQoI p γ) Δ' =
      gwce (depModelSet K A b) (e_MN.toLinearMap.comp (multiObsMap lam)) (multiQoI p γ)
        (Δ' ∘ e_MN.symm) := by
    simp [gwce_def]
  rw [hlhs, hrhs]
  exact (hΔ_near (Δ' ∘ e_MN.symm)).trans
    (mul_le_mul_left (mul_le_mul_right hfac_le 2) _)

/-- Global worst-case error under deterministic bounded observation noise
$y_{m, n} = \lambda_m(f_n) + e_{n, m}$ with $\mathbf{f} \in \boldsymbol{\mathcal{K}}^{\mathrm{dep}}$
and $e_n \in \mathcal{E}_n \subseteq \mathbb{R}^M$. -/
noncomputable def noisyGwce (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    (K : Fin N → Set F) (E_err : Fin N → Set (Fin M → ℝ))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ))
    (Δ : Matrix (Fin M) (Fin N) ℝ → PiLp p (fun _ : Fin N ↦ ℝ)) : ℝ≥0∞ :=
  ⨆ f ∈ depModelSet K A b, ⨆ e ∈ indepModelSet E_err,
    ‖multiQoI p γ f - Δ (fun m n ↦ lam m (f n) + e n m)‖ₑ

/-- Defining formula for `noisyGwce`. -/
theorem noisyGwce_def (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    (K : Fin N → Set F) (E_err : Fin N → Set (Fin M → ℝ))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ))
    (Δ : Matrix (Fin M) (Fin N) ℝ → PiLp p (fun _ : Fin N ↦ ℝ)) :
    noisyGwce p K E_err A b lam γ Δ =
      ⨆ f ∈ depModelSet K A b, ⨆ e ∈ indepModelSet E_err,
        ‖multiQoI p γ f - Δ (fun m n ↦ lam m (f n) + e n m)‖ₑ :=
  rfl

/-- Compound model set $\widetilde{\boldsymbol{\mathcal{K}}} \subseteq (F \times \mathbb{R}^M)^N$
consisting of pairs $[(f_1, e_1); \ldots; (f_N, e_N)]$ with $(f_n, e_n) \in \mathcal{K}_n \times
\mathcal{E}_n$ and $A \mathbf{f} = \mathbf{b}$. -/
def compoundNoisyModelSet {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    (K : Fin N → Set F) (E_err : Fin N → Set (Fin M → ℝ))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) :
    Set (Fin N → F × (Fin M → ℝ)) :=
  {g | (∀ n, g n ∈ K n ×ˢ E_err n) ∧ ∀ ℓ, ∑ n, A ℓ n • (g n).1 = b ℓ}

/-- Compound noisy observation functionals $\widetilde{\lambda}_m(f, e) = \lambda_m(f) + e_m$ on
$F \times \mathbb{R}^M$. -/
def compoundNoisyObs {F : Type*} [AddCommGroup F] [Module ℝ F] {M : ℕ}
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (m : Fin M) : (F × (Fin M → ℝ)) →ₗ[ℝ] ℝ where
  toFun q := lam m q.1 + q.2 m
  map_add' q₁ q₂ := by simp [(lam m).map_add]; ring
  map_smul' r q := by simp [(lam m).map_smul]; ring

/-- Compound quantity-of-interest functionals $\widetilde{\gamma}_n(f, e) = \gamma_n(f)$ on
$F \times \mathbb{R}^M$. -/
def compoundNoisyQoI {F : Type*} [AddCommGroup F] [Module ℝ F] {M N : ℕ}
    (γ : Fin N → (F →ₗ[ℝ] ℝ)) (n : Fin N) : (F × (Fin M → ℝ)) →ₗ[ℝ] ℝ :=
  (γ n).comp (LinearMap.fst ℝ F (Fin M → ℝ))

/-- `compoundNoisyModelSet` is convex whenever all model sets `K n` and uncertainty sets `E_err n`
are convex. -/
theorem convex_compoundNoisyModelSet {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} {E_err : Fin N → Set (Fin M → ℝ)}
    (hK : ∀ n, Convex ℝ (K n)) (hE : ∀ n, Convex ℝ (E_err n))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F) :
    Convex ℝ (compoundNoisyModelSet K E_err A b) := by
  intro g₁ hg₁ g₂ hg₂ u v hu hv huv
  refine ⟨fun n ↦ (hK n).prod (hE n) (hg₁.1 n) (hg₂.1 n) hu hv huv, fun ℓ ↦ ?_⟩
  calc ∑ n, A ℓ n • ((u • g₁ + v • g₂) n).1
      = u • (∑ n, A ℓ n • (g₁ n).1) + v • (∑ n, A ℓ n • (g₂ n).1) := by
        simp_rw [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_add,
          Finset.sum_add_distrib, Finset.smul_sum, smul_comm (A ℓ _)]
    _ = u • b ℓ + v • b ℓ := by rw [hg₁.2 ℓ, hg₂.2 ℓ]
    _ = b ℓ := by rw [← add_smul, huv, one_smul]

/-- Exact reduction of deterministic noisy observations to noiseless optimal recovery over the
compound model set `compoundNoisyModelSet`. -/
theorem noisyGwce_eq_gwce (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    (K : Fin N → Set F) (E_err : Fin N → Set (Fin M → ℝ))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ))
    (Δ : Matrix (Fin M) (Fin N) ℝ → PiLp p (fun _ : Fin N ↦ ℝ)) :
    noisyGwce p K E_err A b lam γ Δ =
      gwce (compoundNoisyModelSet K E_err A b)
        (multiObsMap (compoundNoisyObs lam)) (multiQoI p (compoundNoisyQoI γ)) Δ := by
  refine le_antisymm ?_ ?_
  · rw [noisyGwce_def]
    refine iSup₂_le fun f hf ↦ iSup₂_le fun e he ↦ ?_
    let g : Fin N → F × (Fin M → ℝ) := fun n ↦ (f n, e n)
    have hg : g ∈ compoundNoisyModelSet K E_err A b := ⟨fun n ↦ ⟨hf.1 n, he n⟩, hf.2⟩
    have hpt : ‖multiQoI p γ f - Δ (fun m n ↦ lam m (f n) + e n m)‖ₑ =
        ‖multiQoI p (compoundNoisyQoI γ) g -
          Δ (multiObsMap (compoundNoisyObs lam) g)‖ₑ := rfl
    rw [hpt]
    exact le_gwce_of_mem (Z := PiLp p (fun _ : Fin N ↦ ℝ)) hg
  · rw [gwce_le_iff]
    intro g hg
    let f : Fin N → F := fun n ↦ (g n).1
    let e : Fin N → Fin M → ℝ := fun n ↦ (g n).2
    have hf : f ∈ depModelSet K A b := ⟨fun n ↦ (hg.1 n).1, hg.2⟩
    have he : e ∈ indepModelSet E_err := fun n ↦ (hg.1 n).2
    rw [noisyGwce_def]
    let d_pt : PiLp p (fun _ : Fin N ↦ ℝ) :=
      multiQoI p γ f - Δ (fun m n ↦ lam m (f n) + e n m)
    have hpt : ‖multiQoI p (compoundNoisyQoI γ) g -
        Δ (multiObsMap (compoundNoisyObs lam) g)‖ₑ = ‖d_pt‖ₑ := rfl
    rw [hpt]
    have h1 : ‖d_pt‖ₑ ≤
        ⨆ e' ∈ indepModelSet E_err,
          ‖(multiQoI p γ f - Δ (fun m n ↦ lam m (f n) + e' n m) :
            PiLp p (fun _ : Fin N ↦ ℝ))‖ₑ :=
      le_iSup₂ (f := fun (e' : Fin N → Fin M → ℝ) _ ↦
        ‖(multiQoI p γ f - Δ (fun m n ↦ lam m (f n) + e' n m) :
          PiLp p (fun _ : Fin N ↦ ℝ))‖ₑ) e he
    have h2 : (⨆ e' ∈ indepModelSet E_err,
          ‖(multiQoI p γ f - Δ (fun m n ↦ lam m (f n) + e' n m) :
            PiLp p (fun _ : Fin N ↦ ℝ))‖ₑ) ≤
        ⨆ f' ∈ depModelSet K A b, ⨆ e' ∈ indepModelSet E_err,
          ‖(multiQoI p γ f' - Δ (fun m n ↦ lam m (f' n) + e' n m) :
            PiLp p (fun _ : Fin N ↦ ℝ))‖ₑ :=
      le_iSup₂ (f := fun (f' : Fin N → F) _ ↦ ⨆ e' ∈ indepModelSet E_err,
        ‖(multiQoI p γ f' - Δ (fun m n ↦ lam m (f' n) + e' n m) :
          PiLp p (fun _ : Fin N ↦ ℝ))‖ₑ) f hf
    exact h1.trans h2

/-- Existence of an $\ell_\infty$-optimal affine recovery map under deterministic bounded
observation noise whenever the model sets $\mathcal{K}_n$ and uncertainty sets $\mathcal{E}_n$ are
convex. -/
theorem exists_affine_optimal_noisy_linfty {F : Type*} [AddCommGroup F] [Module ℝ F] {M N L : ℕ}
    {K : Fin N → Set F} {E_err : Fin N → Set (Fin M → ℝ)}
    (hK : ∀ n, Convex ℝ (K n)) (hE : ∀ n, Convex ℝ (E_err n))
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → F)
    (lam : Fin M → (F →ₗ[ℝ] ℝ)) (γ : Fin N → (F →ₗ[ℝ] ℝ)) :
    ∃ (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d : Fin N → ℝ),
      ∀ Δ : Matrix (Fin M) (Fin N) ℝ → PiLp ⊤ (fun _ : Fin N ↦ ℝ),
        noisyGwce ⊤ K E_err A b lam γ (affineRecoveryMap ⊤ c d) ≤
          noisyGwce ⊤ K E_err A b lam γ Δ := by
  obtain ⟨c, d, hopt⟩ := exists_affine_optimal_linfty_of_convex
    (convex_compoundNoisyModelSet hK hE A b) (compoundNoisyObs lam) (compoundNoisyQoI γ)
  refine ⟨c, d, fun Δ ↦ ?_⟩
  rw [noisyGwce_eq_gwce, noisyGwce_eq_gwce]
  exact hopt Δ

end Papers.arxiv_2412_09894

