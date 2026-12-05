module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Hu, Samuel Q. Van Fleet, Andy T. S.
   Wan, "Fully Discrete Energy-Dissipative and Conservative Discrete Gradient Particle Methods
   for a Class of Continuity Equations", arXiv:2407.00533, https://arxiv.org/abs/2407.00533,
   DOI: https://doi.org/10.1137/24m1674054. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockLaplacian
public import PaperLib.NumericalAnalysis.TimeIntegration.DissipativeGradient
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2407_00533.AnalyticalExamples
public import Papers.arxiv_2407_00533.ParticleCompatibility

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Semi-Discrete and Fully Discrete Gradient Particle Schemes

Formalizes the dissipative ODE framework, discrete gradient integrators, and structure-preserving
aggregation-diffusion and Landau particle schemes on `ParticleState N d` under standard Lean axioms:
isometric reindexing and transported Itoh-Abe discrete gradient, general semi-discrete and fully
discrete dissipation/conservation theorems, unconditional AVF discrete gradient properties for
`E_A^ε` and `E_L^ε`, aggregation-diffusion and Landau block operators, exact invariants (mass,
momentum, kinetic energy), particlewise equivalences, and the `discreteDissipationRate` bridge.

## Main declarations

* `ParticleState`, `particleStateFinEquiv`, `particleItohAbeDiscreteGradient`
* `semiDiscrete_energy_antitone`, `semiDiscrete_invariant_eq`, `fullyDiscrete_energy_le`,
  `fullyDiscrete_invariant_eq`
* `isDiscreteGrad_avgVectorField_aggDiffRegEnergy_log`,
  `isDiscreteGrad_avgVectorField_aggDiffRegEnergy_power`,
  `isDiscreteGrad_avgVectorField_landauRegEnergy`
* `aggDiffOperator`, `particleMass`, `aggDiffODE_dissipates_energy`,
  `aggDiffDisc_dissipates_energy`, `aggDiffDisc_aggDiffRegEnergy_log_avgVectorField`,
  `aggDiffDisc_aggDiffRegEnergy_power_avgVectorField`, `aggDiffDisc_aggDiffRegEnergy_gonzalez`,
  `aggDiffDisc_aggDiffRegEnergy_itohAbe`
* `landauBlockMatrix`, `landauOperator`, `particleMomentumComp`, `particleKineticEnergy`,
  `landauODE_dissipates_energy`, `landauODE_conserves_momentum_and_kineticEnergy`,
  `landauDisc_dissipates_energy_and_conserves_invariants`,
  `landauDisc_landauRegEnergy_avgVectorField`, `landauDisc_landauRegEnergy_gonzalez`,
  `landauDisc_landauRegEnergy_itohAbe`, `energy_sub_landauDisc_eq_dt_mul_discreteDissipationRate`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.00533`), Section 3
(`\label{sec:ODEform}`, lines 396–532): `\eqref{eq: dispODE}`,
`\eqref{eq: discDispODE}`, the aggregation-diffusion lemmas
(`\eqref{eq: aggDiffODE}`, `\eqref{eq: discAggDiff}`, lines 440–462), the Landau lemmas
(`\eqref{eq: landauODE}`, `\eqref{eq: Amatrix}`, `\eqref{eq: discLandau}`, lines 464–532), and
Section 4 particlewise schemes `\eqref{eq:discaggdiff1}`–`\eqref{eq:AVF DG}` (lines 563–577).

## Formalization Notes

Line 515 of `main.tex` writes `$E_A^\varepsilon(\bm X)$` in the
statement of the discrete Landau scheme (`\eqref{eq: discLandau}`) where `$E_L^\varepsilon(\bm X)$`
is intended by the proof (lines 518–532). Here the discrete Landau lemmas establish dissipation of
`landauStateEnergy` (`E_L^ε`) and conservation of mass, momentum, and kinetic energy; see
`README.md#formalization-notes` and `Papers.arxiv_2407_00533.ErrataCounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00533

open MeasureTheory Filter Topology Set Matrix NumericalAnalysis InformationTheory TauCeti
open scoped InnerProductSpace

/-- Canonical concatenated particle state space `ℝ^{N × d}` with Euclidean `ℓ²` inner product. -/
abbrev ParticleState (N d : ℕ) := EuclideanSpace ℝ (Fin N × Fin d)

local notation "ℝ^(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "ℝ^(" N "," d ")" => ParticleState N d

variable {N d : ℕ}

/-- Regularized aggregation-diffusion particle energy `E_A^ε(X)` on `ParticleState N d`. -/
noncomputable abbrev aggDiffStateEnergy (Htilde : ℝ → ℝ) (V W : ℝ^(d) → ℝ) (ε : ℝ)
    (w : Fin N → ℝ) (X : ℝ^(N,d)) : ℝ := aggDiffRegEnergy_particle Htilde V W ε w (stateBlock X)
/-- Regularized Landau particle energy `E_L^ε(X)` on `ParticleState N d`. -/
noncomputable abbrev landauStateEnergy (ε : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) : ℝ :=
  landauRegEnergy_particle ε w (stateBlock X)

/-! ### 1. Canonical Particle State Carrier and Itoh-Abe Bridge -/

/-- Canonical linear isometric equivalence `ParticleState N d ≃ₗᵢ[ℝ] ℝ^{N * d}`. -/
def particleStateFinEquiv (N d : ℕ) : ℝ^(N,d) ≃ₗᵢ[ℝ] ℝ^(N * d) where
  toFun X := WithLp.toLp 2 fun k ↦ X (finProdFinEquiv.symm k)
  invFun Y := WithLp.toLp 2 fun p ↦ Y (finProdFinEquiv p)
  left_inv X := by ext p; exact congrArg X (finProdFinEquiv.symm_apply_apply p)
  right_inv Y := by ext k; exact congrArg Y (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' X := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt <| Equiv.sum_comp finProdFinEquiv.symm fun p ↦ ‖X p‖ ^ 2
/-- Coordinate evaluation of `particleStateFinEquiv`. -/
@[simp, grind =] theorem particleStateFinEquiv_apply (X : ℝ^(N,d)) (k : Fin (N * d)) :
    particleStateFinEquiv N d X k = X (finProdFinEquiv.symm k) := rfl
/-- Coordinate evaluation of `(particleStateFinEquiv N d).symm`. -/
@[simp, grind =] theorem particleStateFinEquiv_symm_apply (Y : ℝ^(N * d)) (p : Fin N × Fin d) :
    (particleStateFinEquiv N d).symm Y p = Y (finProdFinEquiv p) := rfl
/-- Transported Itoh-Abe coordinate discrete gradient on `ParticleState N d`. -/
noncomputable def particleItohAbeDiscreteGradient (E : ℝ^(N,d) → ℝ) (Y X : ℝ^(N,d)) : ℝ^(N,d) :=
  (particleStateFinEquiv N d).symm <| itohAbeDiscreteGradient (E ∘ (particleStateFinEquiv N d).symm)
    (particleStateFinEquiv N d Y) (particleStateFinEquiv N d X)
/-- Definitional expansion of `particleItohAbeDiscreteGradient`. -/
theorem particleItohAbeDiscreteGradient_def (E : ℝ^(N,d) → ℝ) (Y X : ℝ^(N,d)) :
    particleItohAbeDiscreteGradient E Y X = (particleStateFinEquiv N d).symm
      (itohAbeDiscreteGradient (E ∘ (particleStateFinEquiv N d).symm)
        (particleStateFinEquiv N d Y) (particleStateFinEquiv N d X)) := rfl
/-- `particleItohAbeDiscreteGradient E` is unconditionally a discrete gradient of `E`. -/
theorem isDiscreteGrad_particleItohAbeDiscreteGradient (E : ℝ^(N,d) → ℝ) :
    IsDiscreteGrad E (particleItohAbeDiscreteGradient E) := fun Y X ↦ by
  let e := particleStateFinEquiv N d
  rw [particleItohAbeDiscreteGradient_def, ← e.inner_map_map, e.apply_symm_apply, map_sub]
  simpa [e, Function.comp_apply] using
    isDiscreteGrad_itohAbeDiscreteGradient (E ∘ e.symm) (e Y) (e X)
/-- `particleItohAbeDiscreteGradient E` is unconditionally consistent with `gradient E`. -/
theorem isConsistentDiscreteGrad_particleItohAbeDiscreteGradient (E : ℝ^(N,d) → ℝ) :
    IsConsistentDiscreteGrad E (particleItohAbeDiscreteGradient E) := fun X ↦ by
  let e := particleStateFinEquiv N d
  rw [particleItohAbeDiscreteGradient_def, isConsistentDiscreteGrad_itohAbeDiscreteGradient _ (e X),
    gradient_comp_linearIsometryEquiv_right e.symm E (e X), LinearIsometryEquiv.symm_symm,
    e.symm_apply_apply, e.symm_apply_apply]
/-- On diagonal quadratic-affine functionals, `particleItohAbeDiscreteGradient` is the midpoint
gradient. -/
theorem particleItohAbeDiscreteGradient_diag_quadratic_affine (a b : Fin N × Fin d → ℝ) (c : ℝ)
    (Y X : ℝ^(N,d)) : particleItohAbeDiscreteGradient
        (fun Z : ℝ^(N,d) ↦ (∑ p, ((1 / 2 : ℝ) * a p * Z p ^ 2 + b p * Z p)) + c) Y X =
      gradient (fun Z : ℝ^(N,d) ↦ (∑ p, ((1 / 2 : ℝ) * a p * Z p ^ 2 + b p * Z p)) + c)
        ((1 / 2 : ℝ) • (X + Y)) := by
  let e := particleStateFinEquiv N d
  let E : ℝ^(N,d) → ℝ := fun Z ↦ (∑ p, ((1 / 2 : ℝ) * a p * Z p ^ 2 + b p * Z p)) + c
  have hcomp : E ∘ e.symm = fun u : ℝ^(N * d) ↦ (∑ k, ((1 / 2 : ℝ) *
      a (finProdFinEquiv.symm k) * u k ^ 2 + b (finProdFinEquiv.symm k) * u k)) + c := funext
    fun u ↦ congrArg (· + c) <| (Equiv.sum_comp finProdFinEquiv.symm fun p : Fin N × Fin d ↦
      (1 / 2 : ℝ) * a p * (e.symm u) p ^ 2 + b p * (e.symm u) p).symm.trans <| Finset.sum_congr rfl
      fun k _ ↦ by simp only [e, particleStateFinEquiv_symm_apply, Equiv.apply_symm_apply]
  change e.symm (itohAbeDiscreteGradient (E ∘ e.symm) (e Y) (e X)) = _
  rw [hcomp, itohAbeDiscreteGradient_diag_quadratic_affine, ← hcomp, ← map_add, ← map_smul,
    gradient_comp_linearIsometryEquiv_right e.symm E, LinearIsometryEquiv.symm_symm,
    e.symm_apply_apply, e.symm_apply_apply]
/-- Blockwise evaluation of `avgVectorField` matches the componentwise line-integral formula. -/
theorem stateBlock_avgVectorField {E : ℝ^(N,d) → ℝ} {Y X : ℝ^(N,d)}
    (hint : IntervalIntegrable (fun s : ℝ ↦ gradient E (X + s • (Y - X))) volume 0 1) (p : Fin N) :
    stateBlock (avgVectorField E Y X) p =
      ∫ s in (0 : ℝ)..1, stateBlock (gradient E (X + s • (Y - X))) p := by
  rw [avgVectorField_def]; exact ((blockProj p).intervalIntegral_comp_comm hint).symm

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, mul_comm]
private lemma sum_blockEmbed_eq (f : Fin N → ℝ^(d)) :
    ∑ p : Fin N, blockEmbed p (f p) = packParticles f := by
  ext ⟨q, i⟩
  have h := map_sum (EuclideanSpace.proj (q, i) : ℝ^(N,d) →L[ℝ] ℝ)
    (fun p ↦ blockEmbed p (f p)) .univ
  simp only [PiLp.proj_apply] at h; rw [h, Finset.sum_eq_single q]
  · change (if q = q then f q i else 0) = f q i; simp
  · intro p _ hpq; change (if q = p then f p i else 0) = 0; simp [Ne.symm hpq]
  · exact fun hq ↦ (hq (Finset.mem_univ q)).elim
private lemma hasDerivAt_iff_stateBlock {X : ℝ → ℝ^(N,d)} {v : ℝ^(N,d)} {t : ℝ} :
    HasDerivAt X v t ↔ ∀ p : Fin N, HasDerivAt (fun s ↦ stateBlock (X s) p) (stateBlock v p) t := by
  refine ⟨fun hX p ↦ (blockProj p).hasFDerivAt.comp_hasDerivAt t hX, fun hp ↦ ?_⟩
  have hre (Z : ℝ^(N,d)) : Z = ∑ p, blockEmbed p (stateBlock Z p) := by
    rw [sum_blockEmbed_eq, packParticles_stateBlock]
  rw [show X = fun s ↦ ∑ p, blockEmbed p (stateBlock (X s) p) from funext fun s ↦ hre (X s), hre v]
  exact HasDerivAt.fun_sum fun p _ ↦ (blockEmbed p).hasFDerivAt.comp_hasDerivAt t (hp p)
private lemma div_sub_eq_iff_stateBlock {Δt : ℝ} {X₀ X₁ v : ℝ^(N,d)} :
    Δt⁻¹ • (X₁ - X₀) = v ↔
      ∀ p : Fin N, Δt⁻¹ • (stateBlock X₁ p - stateBlock X₀ p) = stateBlock v p :=
  ⟨fun h p ↦ by rw [← h]; ext a; rfl, fun hp ↦ by ext ⟨p, a⟩; exact congrArg (· a) (hp p)⟩

/-! ### 2. General Semi-Discrete and Fully Discrete Dissipative-Conservative Theorems -/

section SemiDiscreteGeneral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : ℝ → H} {E I : H → ℝ} {B : H → H →L[ℝ] H} {a b : ℝ}
/-- Along `X'(t) = B(X(t)) ∇E(X(t))` with negative semi-definite `B`, `E ∘ X` is antitone. -/
theorem semiDiscrete_energy_antitone (hcont : ContinuousOn (E ∘ X) (Icc a b))
    (hX : ∀ t ∈ Ioo a b, HasDerivAt X (B (X t) (gradient E (X t))) t)
    (hE : ∀ t ∈ Ioo a b, DifferentiableAt ℝ E (X t))
    (hB : ∀ t ∈ Ioo a b, ∀ u : H, ⟪u, B (X t) u⟫_ℝ ≤ 0) : AntitoneOn (E ∘ X) (Icc a b) :=
  antitoneOn_of_dissipativeFlow hcont hX hE hB
/-- Endpoint dissipation `E(X(b)) ≤ E(X(a))` along `X'(t) = B(X(t)) ∇E(X(t))`. -/
theorem semiDiscrete_energy_le (hab : a ≤ b) (hcont : ContinuousOn (E ∘ X) (Icc a b))
    (hX : ∀ t ∈ Ioo a b, HasDerivAt X (B (X t) (gradient E (X t))) t)
    (hE : ∀ t ∈ Ioo a b, DifferentiableAt ℝ E (X t))
    (hB : ∀ t ∈ Ioo a b, ∀ u : H, ⟪u, B (X t) u⟫_ℝ ≤ 0) : E (X b) ≤ E (X a) :=
  energy_le_of_dissipativeFlow hab hcont hX hE hB
/-- Invariant conservation `I(X(t)) = I(X(a))` along `X'(t) = B(X(t)) ∇E(X(t))`. -/
theorem semiDiscrete_invariant_eq (hcont : ContinuousOn (I ∘ X) (Icc a b))
    (hX : ∀ t ∈ Ioo a b, HasDerivAt X (B (X t) (gradient E (X t))) t)
    (hI : ∀ t ∈ Ioo a b, DifferentiableAt ℝ I (X t))
    (horth : ∀ t ∈ Ioo a b, ⟪gradient I (X t), B (X t) (gradient E (X t))⟫_ℝ = 0) :
    ∀ t ∈ Icc a b, I (X t) = I (X a) := invariant_eq_of_conservativeFlow hcont hX hI horth
/-- Average vector field specialization of single-step discrete energy dissipation for `C¹` `E`. -/
theorem fullyDiscrete_avgVectorField_energy_le {Btilde : H → H → H →L[ℝ] H} {Δt : ℝ} {X₀ X₁ : H}
    (hΔt : 0 < Δt) (hE : ContDiff ℝ 1 E)
    (hstep : Δt⁻¹ • (X₁ - X₀) = Btilde X₁ X₀ (avgVectorField E X₁ X₀))
    (hB : ∀ u : H, ⟪u, Btilde X₁ X₀ u⟫_ℝ ≤ 0) : E X₁ ≤ E X₀ :=
  discrete_energy_le_of_div hΔt (isDiscreteGrad_avgVectorField hE) hstep hB
end SemiDiscreteGeneral

section FullyDiscreteGeneral
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E I : H → ℝ} {Btilde : H → H → H →L[ℝ] H} {g gI : H → H → H} {Δt : ℝ} {X₀ X₁ : H}
/-- Exact single-step energy difference identity for `Δt⁻¹ • (X₁ - X₀) = Btilde X₁ X₀ (g X₁ X₀)`. -/
theorem fullyDiscrete_energy_sub_eq (hΔt : Δt ≠ 0) (hg : IsDiscreteGrad E g)
    (hstep : Δt⁻¹ • (X₁ - X₀) = Btilde X₁ X₀ (g X₁ X₀)) :
    E X₁ - E X₀ = Δt * ⟪g X₁ X₀, Btilde X₁ X₀ (g X₁ X₀)⟫_ℝ :=
  energy_sub_of_isDiscreteGradStep hg ((isDiscreteGradStep_iff_div hΔt).mpr hstep)
/-- Single-step discrete energy dissipation `E X₁ ≤ E X₀` for negative semi-definite `Btilde`. -/
theorem fullyDiscrete_energy_le (hΔt : 0 < Δt) (hg : IsDiscreteGrad E g)
    (hstep : Δt⁻¹ • (X₁ - X₀) = Btilde X₁ X₀ (g X₁ X₀))
    (hB : ∀ u : H, ⟪u, Btilde X₁ X₀ u⟫_ℝ ≤ 0) : E X₁ ≤ E X₀ :=
  discrete_energy_le_of_div hΔt hg hstep hB
/-- Single-step discrete invariant conservation `I X₁ = I X₀` under orthogonality. -/
theorem fullyDiscrete_invariant_eq (hΔt : Δt ≠ 0) (hgI : IsDiscreteGrad I gI)
    (hstep : Δt⁻¹ • (X₁ - X₀) = Btilde X₁ X₀ (g X₁ X₀))
    (horth : ⟪gI X₁ X₀, Btilde X₁ X₀ (g X₁ X₀)⟫_ℝ = 0) : I X₁ = I X₀ :=
  discrete_conserved_eq_of_div hΔt hgI hstep horth
/-- Multi-step discrete energy dissipation `E (X K) ≤ E (X 0)` across `K` steps. -/
theorem fullyDiscrete_energy_iterate_le (hΔt : 0 < Δt) (hg : IsDiscreteGrad E g) (X : ℕ → H)
    (K : ℕ) (hstep : ∀ n < K, Δt⁻¹ • (X (n + 1) - X n) =
      Btilde (X (n + 1)) (X n) (g (X (n + 1)) (X n)))
    (hB : ∀ n < K, ∀ u : H, ⟪u, Btilde (X (n + 1)) (X n) u⟫_ℝ ≤ 0) : E (X K) ≤ E (X 0) :=
  discrete_energy_iterate_le hΔt.le hg X K
    (fun n hn ↦ (isDiscreteGradStep_iff_div hΔt.ne').mpr (hstep n hn)) hB
/-- Multi-step discrete invariant conservation `I (X K) = I (X 0)` across `K` steps. -/
theorem fullyDiscrete_invariant_iterate_eq (hΔt : Δt ≠ 0) (hgI : IsDiscreteGrad I gI) (X : ℕ → H)
    (K : ℕ) (hstep : ∀ n < K, Δt⁻¹ • (X (n + 1) - X n) =
      Btilde (X (n + 1)) (X n) (g (X (n + 1)) (X n)))
    (horth : ∀ n < K,
      ⟪gI (X (n + 1)) (X n), Btilde (X (n + 1)) (X n) (g (X (n + 1)) (X n))⟫_ℝ = 0) :
    I (X K) = I (X 0) := discrete_conserved_iterate_eq hgI X K
  (fun n hn ↦ (isDiscreteGradStep_iff_div hΔt).mpr (hstep n hn)) horth
end FullyDiscreteGeneral

/-! ### 3. Unconditional Average Vector Field Discrete Gradient for Regularized Energies -/

section RegularizedEnergyAVF
variable {V W : ℝ^(d) → ℝ} {ε : ℝ} {w : Fin N → ℝ}
private lemma blobDensity_le_const' (hε : 0 < ε) (hw : ∀ q, 0 ≤ w q) (Y : Fin N → ℝ^(d))
    (x : ℝ^(d)) : blobDensity ε w Y x ≤ (∑ q, w q) * (2 * Real.pi * ε) ^ (-(d : ℝ) / 2) := by
  rw [blobDensity_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (hw q)
  change isotropicGaussianPDF ε _ ≤ _; rw [isotropicGaussianPDF_of_pos hε]
  simpa [finrank_euclideanSpace_fin, show 4 * Real.pi * (ε / 2) = 2 * Real.pi * ε by ring] using
    heatKernel_le (half_pos hε) (x - Y q)
private lemma continuous_heps_aux (hε : 0 < ε) (hw : ∀ q, 0 < w q) (p : Fin N) {φ : ℝ → ℝ} (k : ℕ)
    (hφ_cont : ∀ y > 0, ContinuousAt φ y)
    (hφ_bound : ∀ R : ℝ, 0 ≤ R → ∃ A : ℝ, 0 ≤ A ∧ ∀ Y : Fin N → ℝ^(d), (∀ q, ‖Y q‖ ≤ R) →
      ∀ x : ℝ^(d), |φ (blobDensity ε w Y x)| ≤ A * (1 + ‖x‖) ^ k) :
    Continuous fun Y : ℝ^(N,d) ↦ ∫ x : ℝ^(d), φ (blobDensity ε w (stateBlock Y) x) •
      gradient (gaussianMollifier ε) (stateBlock Y p - x) := by
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ (hw q).le; have hpos : ∃ q₀ : Fin N, 0 < w q₀ := ⟨p, hw p⟩
  have hG := (contDiff_gaussianMollifier (d := d) ε (k := 1)).continuous
  have hgradG := (contDiff_gaussianMollifier (d := d) ε (k := 1)).continuous_gradient one_ne_zero
  rw [continuous_iff_continuousAt]; intro Y₀
  let R : ℝ := ‖Y₀‖ + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨A, hA, hAb⟩ := hφ_bound R hR
  let Cg : ℝ := ε⁻¹ * (R + 1) * 2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * ε))
  have hCg : 0 ≤ Cg := by positivity
  obtain ⟨C_k, -, hCk⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ^(d)) hε (k + 1)
  refine continuousAt_of_dominated
    (bound := fun x : ℝ^(d) ↦ (A * Cg) * ((1 + ‖x‖) ^ (k + 1) * heatKernel ε x))
    (Eventually.of_forall fun Y ↦ Continuous.aestronglyMeasurable <|
      (continuous_iff_continuousAt.mpr fun x ↦ (hφ_cont _ (blobDensity_pos hε hw0 hpos _ x)).comp
        (contDiff_blobDensity ε w (stateBlock Y) (k := 1)).continuous.continuousAt).smul
        (hgradG.comp (continuous_const.sub continuous_id))) ?_
    (((integrable_heatKernel (by positivity : 0 < 2 * ε)).const_mul (A * Cg * C_k)).mono'
      ((continuous_const.mul (((continuous_const.add continuous_norm).pow (k + 1)).mul
        (contDiff_heatKernel ε (k := 1)).continuous))).aestronglyMeasurable <|
      Eventually.of_forall fun x ↦ by
        have := (heatKernel_pos hε x).le; rw [Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hCk x) (mul_nonneg hA hCg)).trans_eq (by ring))
    (Eventually.of_forall fun x ↦
      ((hφ_cont _ (blobDensity_pos hε hw0 hpos (stateBlock Y₀) x)).comp
        (f := fun Y : ℝ^(N,d) ↦ blobDensity ε w (stateBlock Y) x)
        (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
          (hG.comp (continuous_const.sub (blockProj q).continuous))).continuousAt).smul
        ((hgradG.comp ((blockProj p).continuous.sub continuous_const)).continuousAt))
  filter_upwards [Metric.ball_mem_nhds Y₀ zero_lt_one] with Y hY
  have hball (q : Fin N) : ‖stateBlock Y q‖ ≤ R := by
    have h1 : ‖Y - Y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hY
    have h2 := norm_add_le (Y - Y₀) Y₀; rw [sub_add_cancel] at h2
    have hsq : ‖stateBlock Y q‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun r ↦ ∑ i : Fin d, ‖Y (r, i)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
    nlinarith [norm_nonneg (stateBlock Y q), norm_nonneg Y]
  refine Eventually.of_forall fun x ↦ ?_; have hhk := (heatKernel_pos hε x).le
  have hgauss : gaussianMollifier ε (x - stateBlock Y p) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * ε)) * heatKernel ε x := by
    have h1 := heatKernel_add_le (half_pos hε) x (-stateBlock Y p)
    rw [finrank_euclideanSpace_fin, norm_neg, show 4 * (ε / 2) = 2 * ε by ring,
      show 2 * (ε / 2) = ε by ring, ← sub_eq_add_neg] at h1
    change isotropicGaussianPDF ε _ ≤ _; rw [isotropicGaussianPDF_of_pos hε]
    have : ‖stateBlock Y p‖ ^ 2 ≤ R ^ 2 := by nlinarith [hball p, norm_nonneg (stateBlock Y p)]
    exact h1.trans (by gcongr)
  have h2 : ‖gradient (gaussianMollifier ε) (stateBlock Y p - x)‖ ≤
      Cg * ((1 + ‖x‖) * heatKernel ε x) := by
    rw [gradient_gaussianMollifier hε, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (isotropicGaussianPDF_nonneg ε _)),
      ← neg_sub x _, isotropicGaussianPDF_neg, norm_neg]
    have hsub : ‖x - stateBlock Y p‖ ≤ (R + 1) * (1 + ‖x‖) := by
      nlinarith [norm_sub_le x (stateBlock Y p), hball p, norm_nonneg x]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hgauss (inv_nonneg.mpr hε.le))
      hsub (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [Cg]; ring)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (hAb (stateBlock Y) hball x) h2 (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_succ]; ring)
private lemma isDiscreteGrad_avgVectorField_aggDiff_aux {Htilde : ℝ → ℝ}
    {hε_fn : (Fin N → ℝ^(d)) → ℝ^(d) → ℝ^(d)} (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hgrad : Nonempty (Fin N) → ∀ Y : ℝ^(N,d), HasGradientAt (aggDiffStateEnergy Htilde V W ε w)
      (packParticles fun p ↦ w p • aggDiffVarGrad_particle (hε_fn (stateBlock Y)) V W w
        (stateBlock Y) (stateBlock Y p)) Y)
    (hcont_h : ∀ p : Fin N, Continuous fun Y : ℝ^(N,d) ↦ hε_fn (stateBlock Y) (stateBlock Y p)) :
    IsDiscreteGrad (aggDiffStateEnergy Htilde V W ε w)
      (avgVectorField (aggDiffStateEnergy Htilde V W ε w)) := by
  by_cases hN : Nonempty (Fin N)
  · have hcont : Continuous (gradient (aggDiffStateEnergy Htilde V W ε w)) := by
      rw [show gradient (aggDiffStateEnergy Htilde V W ε w) = fun Y ↦ ∑ p : Fin N, blockEmbed p
          (w p • (hε_fn (stateBlock Y) (stateBlock Y p) + gradient V (stateBlock Y p) +
            ∑ q : Fin N, w q • gradient W (stateBlock Y p - stateBlock Y q))) from
          funext fun Y ↦ by rw [(hgrad hN Y).gradient, sum_blockEmbed_eq]; rfl]
      refine continuous_finsetSum _ fun p _ ↦ (blockEmbed p).continuous.comp ?_
      exact (((hcont_h p).add ((hV.continuous_gradient one_ne_zero).comp
        (blockProj p).continuous)).add (continuous_finsetSum _ fun q _ ↦
          ((hW.continuous_gradient one_ne_zero).comp
            ((blockProj p).continuous.sub (blockProj q).continuous)).const_smul (w q))).const_smul
        (w p)
    exact isDiscreteGrad_avgVectorField_of_differentiableOn
      (fun _ _ _ _ ↦ (hgrad hN _).differentiableAt)
      (fun _ _ ↦ (hcont.comp (by fun_prop)).continuousOn)
  · have : IsEmpty (Fin N) := not_nonempty_iff.mp hN
    have hconst (Y : ℝ^(N,d)) : aggDiffStateEnergy Htilde V W ε w Y =
        (∫ x : ℝ^(d), Htilde 0) + 0 + (1 / 2 : ℝ) * 0 := by
      change (∫ x : ℝ^(d), Htilde (blobDensity ε w (stateBlock Y) x)) + _ + _ = _
      simp [blobDensity_def]
    rw [show aggDiffStateEnergy Htilde V W ε w =
      fun _ ↦ (∫ x : ℝ^(d), Htilde 0) + 0 + (1 / 2 : ℝ) * 0 from funext hconst]
    exact isDiscreteGrad_avgVectorField contDiff_const
/-- Unconditional average vector field discrete gradient property for logarithmic `E_A^ε`. -/
theorem isDiscreteGrad_avgVectorField_aggDiffRegEnergy_log (hε : 0 < ε) (hw : ∀ p, 0 < w p)
    (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) (hW_even : ∀ z, W (-z) = W z) :
    IsDiscreteGrad (aggDiffStateEnergy (fun y ↦ y * Real.log y) V W ε w)
      (avgVectorField (aggDiffStateEnergy (fun y ↦ y * Real.log y) V W ε w)) := by
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ (hw q).le
  refine isDiscreteGrad_avgVectorField_aggDiff_aux hV hW (fun ⟨q₀⟩ Y ↦ packParticles_stateBlock Y ▸
      hasGradientAt_aggDiffRegEnergy_log hε hw0 (hV.differentiable one_ne_zero)
        (hW.differentiable one_ne_zero) hW_even ⟨q₀, hw q₀⟩ (stateBlock Y))
    fun p ↦ continuous_heps_aux hε hw p 2 (fun y hy ↦ Real.continuousAt_log hy.ne') fun R _ ↦ ?_
  have hwp := hw p; let c : ℝ := (2 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hc : 0 < c := by positivity
  let M : ℝ := (∑ q : Fin N, w q) * c; let L₀ : ℝ := Real.log (w p * c) - R ^ 2 / ε
  refine ⟨max (|Real.log M|) (|L₀| + ε⁻¹), (abs_nonneg _).trans (le_max_left _ _), fun Y hY x ↦ ?_⟩
  have hlower : w p * c * Real.exp (-(‖x‖ ^ 2 + R ^ 2) / ε) ≤ blobDensity ε w Y x := by
    have hnorm : ‖x - Y p‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + R ^ 2) := by
      nlinarith [norm_sub_le x (Y p), hY p, norm_nonneg (x - Y p), norm_nonneg x,
        sq_nonneg (‖x‖ - R)]
    have hexp : -(‖x‖ ^ 2 + R ^ 2) / ε ≤ -‖x - Y p‖ ^ 2 / (2 * ε) := by
      rw [div_le_div_iff₀ hε (by positivity)]; nlinarith
    refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ w q * gaussianMollifier ε (x - Y q))
      (fun q _ ↦ mul_nonneg (hw0 q) (isotropicGaussianPDF_nonneg ε _)) (Finset.mem_univ p))
    rw [gaussianMollifier_apply hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hc.le) hwp.le
  have hlog_hi : Real.log (blobDensity ε w Y x) ≤ Real.log M :=
    Real.log_le_log (blobDensity_pos hε hw0 ⟨p, hwp⟩ Y x) (blobDensity_le_const' hε hw0 Y x)
  have hlog_lo : L₀ - ε⁻¹ * ‖x‖ ^ 2 ≤ Real.log (blobDensity ε w Y x) := by
    have h := Real.log_le_log (by positivity) hlower
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
    exact (le_of_eq (by dsimp [L₀]; field_simp [hε.ne']; ring)).trans h
  have h1 : 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  rw [abs_le]; refine ⟨?_, hlog_hi.trans ((le_abs_self _).trans <|
    (le_max_left _ _).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (le_max_left _ _)) h1))⟩
  have hle := mul_le_mul_of_nonneg_right (le_max_right (|Real.log M|) (|L₀| + ε⁻¹))
    (sq_nonneg (1 + ‖x‖))
  nlinarith [neg_abs_le L₀, abs_nonneg L₀, inv_nonneg.mpr hε.le, norm_nonneg x]
/-- Unconditional average vector field discrete gradient property for power-law `E_A^ε`. -/
theorem isDiscreteGrad_avgVectorField_aggDiffRegEnergy_power {m : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hw : ∀ p, 0 < w p) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) (hW_even : ∀ z, W (-z) = W z) :
    IsDiscreteGrad (aggDiffStateEnergy (fun y ↦ y ^ m / (m - 1)) V W ε w)
      (avgVectorField (aggDiffStateEnergy (fun y ↦ y ^ m / (m - 1)) V W ε w)) := by
  have hw0 : ∀ q, 0 ≤ w q := fun q ↦ (hw q).le
  refine isDiscreteGrad_avgVectorField_aggDiff_aux hV hW (fun ⟨q₀⟩ Y ↦ packParticles_stateBlock Y ▸
      hasGradientAt_aggDiffRegEnergy_power hε hw0 (hV.differentiable one_ne_zero)
        (hW.differentiable one_ne_zero) hW_even hm ⟨q₀, hw q₀⟩ (stateBlock Y))
    fun p ↦ (continuous_heps_aux hε hw p 0 (fun y hy ↦ Real.continuousAt_rpow_const y (m - 1)
      (Or.inl hy.ne')) fun _ _ ↦ ⟨((∑ q, w q) * (2 * Real.pi * ε) ^ (-(d : ℝ) / 2)) ^ (m - 1),
      Real.rpow_nonneg (mul_nonneg (Finset.sum_nonneg fun q _ ↦ hw0 q) (by positivity)) _,
      fun Y _ x ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg (blobDensity_nonneg ε hw0 Y x) _), pow_zero, mul_one]
        exact Real.rpow_le_rpow (blobDensity_nonneg ε hw0 Y x) (blobDensity_le_const' hε hw0 Y x)
          (sub_pos.mpr hm).le⟩).const_smul (m / (m - 1))
/-- Unconditional average vector field discrete gradient property for `E_L^ε`. -/
theorem isDiscreteGrad_avgVectorField_landauRegEnergy (hε : 0 < ε) (hw : ∀ p, 0 < w p) :
    IsDiscreteGrad (landauStateEnergy (d := d) ε w)
      (avgVectorField (landauStateEnergy (d := d) ε w)) := by
  have hEq (Y : ℝ^(N,d)) : landauStateEnergy ε w Y =
      aggDiffStateEnergy (fun y ↦ y * Real.log y) (fun _ ↦ 0) (fun _ ↦ 0) ε w Y := by
    change (∫ x : ℝ^(d), _) = (∫ x : ℝ^(d), _) + ∑ _ : Fin N, _ * (0 : ℝ) +
      (1 / 2 : ℝ) * ∑ _ : Fin N, ∑ _ : Fin N, _ * _ * (0 : ℝ); simp
  rw [show landauStateEnergy (d := d) ε w = _ from funext hEq]
  exact isDiscreteGrad_avgVectorField_aggDiffRegEnergy_log hε hw contDiff_const contDiff_const
    fun _ ↦ rfl
end RegularizedEnergyAVF

/-! ### 4. Aggregation-Diffusion Particle Schemes -/

/-- Block-diagonal particle weight matrix `W = diag(w_1, ..., w_N) ⊗ I_d`. -/
def particleWeightMatrix (w : Fin N → ℝ) : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.blockDiagScalar (Fin d) w
/-- Definitional expansion of `particleWeightMatrix`. -/
theorem particleWeightMatrix_def (w : Fin N → ℝ) :
    particleWeightMatrix (d := d) w = Matrix.blockDiagScalar (Fin d) w := rfl
/-- Explicit inverse `W⁻¹ = blockDiagScalar (Fin d) w⁻¹` for nonzero particle weights. -/
theorem particleWeightMatrix_inv {w : Fin N → ℝ} (hw : ∀ p, w p ≠ 0) :
    (particleWeightMatrix (d := d) w)⁻¹ = Matrix.blockDiagScalar (Fin d) w⁻¹ :=
  Matrix.inv_blockDiagScalar hw
/-- Blockwise action of `particleWeightMatrix w` on `ParticleState N d`. -/
theorem stateBlock_particleWeightMatrix_toEuclideanLin (w : Fin N → ℝ) (X : ℝ^(N,d)) (p : Fin N) :
    stateBlock ((particleWeightMatrix w).toEuclideanLin X) p = w p • stateBlock X p := by
  ext a; simp [particleWeightMatrix_def, Matrix.toLpLin_apply]
private lemma particleWeightMatrix_inv_transpose (w : Fin N → ℝ) :
    ((particleWeightMatrix (d := d) w)⁻¹)ᵀ = (particleWeightMatrix w)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, particleWeightMatrix_def, (Matrix.isSymm_blockDiagScalar w).eq]
/-- Continuous linear operator `B_A = -W⁻¹` for the aggregation-diffusion particle system. -/
noncomputable def aggDiffOperator (w : Fin N → ℝ) : ℝ^(N,d) →L[ℝ] ℝ^(N,d) :=
  -(Matrix.toEuclideanLin (particleWeightMatrix w)⁻¹).toContinuousLinearMap
/-- Definitional expansion of `aggDiffOperator`. -/
theorem aggDiffOperator_def (w : Fin N → ℝ) : aggDiffOperator (d := d) w =
    -(Matrix.toEuclideanLin (particleWeightMatrix w)⁻¹).toContinuousLinearMap := rfl
/-- Blockwise evaluation of `aggDiffOperator w` for nonzero particle weights. -/
theorem stateBlock_aggDiffOperator {w : Fin N → ℝ} (hw : ∀ p, w p ≠ 0) (u : ℝ^(N,d)) (p : Fin N) :
    stateBlock (aggDiffOperator w u) p = -(w p)⁻¹ • stateBlock u p := by
  ext a; simp [aggDiffOperator_def, particleWeightMatrix_inv hw, Matrix.toLpLin_apply]
/-- Symmetry of `aggDiffOperator w` on `ParticleState N d`. -/
theorem aggDiffOperator_isSymmetric (w : Fin N → ℝ) :
    ((aggDiffOperator (d := d) w : ℝ^(N,d) →ₗ[ℝ] ℝ^(N,d))).IsSymmetric := by
  intro u v; change ⟪-(particleWeightMatrix w)⁻¹.toEuclideanLin u, v⟫_ℝ =
    ⟪u, -(particleWeightMatrix w)⁻¹.toEuclideanLin v⟫_ℝ
  rw [inner_neg_left, inner_neg_right, Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (particleWeightMatrix_inv_transpose w)) u v]
/-- Negative semidefiniteness of `aggDiffOperator w` for strictly positive particle weights. -/
theorem aggDiffOperator_neg_semiDef {w : Fin N → ℝ} (hw : ∀ p, 0 < w p) (u : ℝ^(N,d)) :
    ⟪u, aggDiffOperator w u⟫_ℝ ≤ 0 := by
  have hpsd : (particleWeightMatrix (d := d) w)⁻¹.PosSemidef := by
    rw [particleWeightMatrix_inv fun p ↦ (hw p).ne', Matrix.posSemidef_blockDiagScalar_iff]
    exact Or.inr fun p ↦ inv_nonneg.mpr (hw p).le
  change ⟪u, -(particleWeightMatrix w)⁻¹.toEuclideanLin u⟫_ℝ ≤ 0; rw [inner_neg_right, neg_nonpos]
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr hpsd).re_inner_nonneg_right u
/-- Total particle mass `m(X) = ∑_p w_p` on `ParticleState N d`. -/
def particleMass (w : Fin N → ℝ) (_ : ℝ^(N,d)) : ℝ := ∑ p : Fin N, w p
/-- Definitional expansion of `particleMass`. -/
theorem particleMass_def (w : Fin N → ℝ) (X : ℝ^(N,d)) : particleMass w X = ∑ p : Fin N, w p := rfl
/-- Matrix-bilinear expression `m(X) = (1 / d) * (1 ⬝ᵥ (W *ᵥ 1))` for `0 < d`. -/
theorem particleMass_eq_blockSum {d : ℕ} (hd : 0 < d) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    (1 / (d : ℝ)) * ((1 : Fin N × Fin d → ℝ) ⬝ᵥ (particleWeightMatrix w *ᵥ 1)) = particleMass w X :=
  by
  have hdot : (1 : Fin N × Fin d → ℝ) ⬝ᵥ (particleWeightMatrix w *ᵥ 1) = (d : ℝ) * ∑ p, w p := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
      simp [particleWeightMatrix_def, Finset.sum_const, nsmul_eq_mul]
  rw [hdot, particleMass_def, one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne')]
/-- The gradient of `particleMass w` vanishes identically. -/
@[simp] theorem gradient_particleMass (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    gradient (particleMass (d := d) w) X = 0 := gradient_fun_const X _
/-- Zero is a discrete gradient of `particleMass w`. -/
theorem isDiscreteGrad_particleMass_zero (w : Fin N → ℝ) :
    IsDiscreteGrad (particleMass (d := d) w) (fun _ _ ↦ 0) := isDiscreteGrad_const _

section AggDiffSchemes
variable {w : Fin N → ℝ} {E : ℝ^(N,d) → ℝ} {g : ℝ^(N,d) → ℝ^(N,d) → ℝ^(N,d)} {Δt : ℝ}
  {X₀ X₁ : ℝ^(N,d)} {V W : ℝ^(d) → ℝ} {ε : ℝ}
/-- Componentwise equivalence between the matrix aggregation-diffusion ODE and particlewise form. -/
theorem aggDiffODE_iff_particlewise (hw : ∀ p, w p ≠ 0) (E : ℝ^(N,d) → ℝ) (X : ℝ → ℝ^(N,d))
    (t : ℝ) : HasDerivAt X (aggDiffOperator w (gradient E (X t))) t ↔ ∀ p : Fin N,
      HasDerivAt (fun s ↦ stateBlock (X s) p) (-(w p)⁻¹ • stateBlock (gradient E (X t)) p) t :=
  hasDerivAt_iff_stateBlock.trans <| forall_congr' fun p ↦ by rw [stateBlock_aggDiffOperator hw]
/-- Connection between `aggDiffOperator w (∇ E_A^ε)` and `aggDiffParticleVelocity` (logarithmic). -/
theorem stateBlock_aggDiffOperator_grad_log (hε : 0 < ε) (hw : ∀ q, 0 < w q)
    (hV : Differentiable ℝ V) (hW : Differentiable ℝ W) (hW_even : ∀ z, W (-z) = W z)
    (X : ℝ^(N,d)) (p : Fin N) : stateBlock (aggDiffOperator w
      (gradient (aggDiffStateEnergy (fun y ↦ y * Real.log y) V W ε w) X)) p =
      aggDiffParticleVelocity (aggDiffVarGrad_particle (hepsLog ε w (stateBlock X)) V W w
        (stateBlock X)) (stateBlock X p) := by
  have hgrad := packParticles_stateBlock X ▸ hasGradientAt_aggDiffRegEnergy_log hε
    (fun q ↦ (hw q).le) hV hW hW_even ⟨p, hw p⟩ (stateBlock X)
  rw [stateBlock_aggDiffOperator (fun q ↦ (hw q).ne'),
    stateBlock_gradient_eq_particleBlockGradient hgrad.differentiableAt p, neg_smul,
    ← aggDiffParticleVelocity_eq_neg_inv_weight_grad_log hε (fun q ↦ (hw q).le) hV hW hW_even
      (hw p).ne']
/-- Connection between `aggDiffOperator w (∇ E_A^ε)` and `aggDiffParticleVelocity` (power-law). -/
theorem stateBlock_aggDiffOperator_grad_power {m : ℝ} (hm : 1 < m) (hε : 0 < ε) (hw : ∀ q, 0 < w q)
    (hV : Differentiable ℝ V) (hW : Differentiable ℝ W) (hW_even : ∀ z, W (-z) = W z)
    (X : ℝ^(N,d)) (p : Fin N) : stateBlock (aggDiffOperator w
      (gradient (aggDiffStateEnergy (fun y ↦ y ^ m / (m - 1)) V W ε w) X)) p =
      aggDiffParticleVelocity (aggDiffVarGrad_particle (hepsPower m ε w (stateBlock X)) V W w
        (stateBlock X)) (stateBlock X p) := by
  have hgrad := packParticles_stateBlock X ▸ hasGradientAt_aggDiffRegEnergy_power hε
    (fun q ↦ (hw q).le) hV hW hW_even hm ⟨p, hw p⟩ (stateBlock X)
  rw [stateBlock_aggDiffOperator (fun q ↦ (hw q).ne'),
    stateBlock_gradient_eq_particleBlockGradient hgrad.differentiableAt p, neg_smul,
    ← aggDiffParticleVelocity_eq_neg_inv_weight_grad_power hε (fun q ↦ (hw q).le) hV hW hW_even
      hm (hw p).ne']
/-- Componentwise equivalence between discrete aggregation-diffusion and its particlewise form. -/
theorem aggDiffDisc_iff_particlewise (hw : ∀ p, w p ≠ 0) (g : ℝ^(N,d) → ℝ^(N,d) → ℝ^(N,d))
    (Δt : ℝ) (X₀ X₁ : ℝ^(N,d)) : Δt⁻¹ • (X₁ - X₀) = aggDiffOperator w (g X₁ X₀) ↔
      ∀ p : Fin N, Δt⁻¹ • (stateBlock X₁ p - stateBlock X₀ p) = -(w p)⁻¹ • stateBlock (g X₁ X₀) p :=
  div_sub_eq_iff_stateBlock.trans <| forall_congr' fun p ↦ by rw [stateBlock_aggDiffOperator hw]
/-- Semi-discrete energy dissipation and mass conservation for `X'(t) = -W⁻¹ ∇E(X(t))`. -/
theorem aggDiffODE_dissipates_energy (hw : ∀ p, 0 < w p) {X : ℝ → ℝ^(N,d)} {a b : ℝ}
    (hcont : ContinuousOn (E ∘ X) (Icc a b))
    (hX : ∀ t ∈ Ioo a b, HasDerivAt X (aggDiffOperator w (gradient E (X t))) t)
    (hE : ∀ t ∈ Ioo a b, DifferentiableAt ℝ E (X t)) :
    AntitoneOn (E ∘ X) (Icc a b) ∧ ∀ t ∈ Icc a b, particleMass w (X t) = particleMass w (X a) :=
  ⟨semiDiscrete_energy_antitone (B := fun _ ↦ aggDiffOperator w) hcont hX hE
      fun _ _ u ↦ aggDiffOperator_neg_semiDef hw u, fun _ _ ↦ rfl⟩
/-- Single-step energy dissipation and mass conservation for discrete aggregation-diffusion. -/
theorem aggDiffDisc_dissipates_energy (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt) (hg : IsDiscreteGrad E g)
    (hstep : Δt⁻¹ • (X₁ - X₀) = aggDiffOperator w (g X₁ X₀)) :
    E X₁ ≤ E X₀ ∧ particleMass w X₁ = particleMass w X₀ :=
  ⟨fullyDiscrete_energy_le (Btilde := fun _ _ ↦ aggDiffOperator w) hΔt hg hstep
      (aggDiffOperator_neg_semiDef hw),
    fullyDiscrete_invariant_eq (Btilde := fun _ _ ↦ aggDiffOperator w) hΔt.ne'
      (isDiscreteGrad_particleMass_zero w) hstep (by simp)⟩
/-- Multi-step energy dissipation and mass conservation for discrete aggregation-diffusion. -/
theorem aggDiffDisc_iterate_dissipates_energy (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt)
    (hg : IsDiscreteGrad E g) (X : ℕ → ℝ^(N,d)) (K : ℕ)
    (hstep : ∀ n < K, Δt⁻¹ • (X (n + 1) - X n) = aggDiffOperator w (g (X (n + 1)) (X n))) :
    E (X K) ≤ E (X 0) ∧ particleMass w (X K) = particleMass w (X 0) :=
  ⟨fullyDiscrete_energy_iterate_le (Btilde := fun _ _ ↦ aggDiffOperator w) hΔt hg X K hstep
      fun _ _ u ↦ aggDiffOperator_neg_semiDef hw u,
    fullyDiscrete_invariant_iterate_eq (Btilde := fun _ _ ↦ aggDiffOperator w) hΔt.ne'
      (isDiscreteGrad_particleMass_zero w) X K hstep fun _ _ ↦ by simp⟩
/-- Fully discrete aggregation-diffusion dissipation for logarithmic `E_A^ε` using AVF. -/
theorem aggDiffDisc_aggDiffRegEnergy_log_avgVectorField (hε : 0 < ε) (hw : ∀ p, 0 < w p)
    (hΔt : 0 < Δt) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) (hW_even : ∀ z, W (-z) = W z)
    (hstep : Δt⁻¹ • (X₁ - X₀) = aggDiffOperator w
      (avgVectorField (aggDiffStateEnergy (fun y ↦ y * Real.log y) V W ε w) X₁ X₀)) :
    aggDiffStateEnergy (fun y ↦ y * Real.log y) V W ε w X₁ ≤
        aggDiffStateEnergy (fun y ↦ y * Real.log y) V W ε w X₀ ∧
      particleMass w X₁ = particleMass w X₀ := aggDiffDisc_dissipates_energy hw hΔt
  (isDiscreteGrad_avgVectorField_aggDiffRegEnergy_log hε hw hV hW hW_even) hstep
/-- Fully discrete aggregation-diffusion dissipation for power-law `E_A^ε` using AVF. -/
theorem aggDiffDisc_aggDiffRegEnergy_power_avgVectorField {m : ℝ} (hm : 1 < m) (hε : 0 < ε)
    (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hW_even : ∀ z, W (-z) = W z) (hstep : Δt⁻¹ • (X₁ - X₀) = aggDiffOperator w
      (avgVectorField (aggDiffStateEnergy (fun y ↦ y ^ m / (m - 1)) V W ε w) X₁ X₀)) :
    aggDiffStateEnergy (fun y ↦ y ^ m / (m - 1)) V W ε w X₁ ≤
        aggDiffStateEnergy (fun y ↦ y ^ m / (m - 1)) V W ε w X₀ ∧
      particleMass w X₁ = particleMass w X₀ := aggDiffDisc_dissipates_energy hw hΔt
  (isDiscreteGrad_avgVectorField_aggDiffRegEnergy_power hm hε hw hV hW hW_even) hstep
/-- Fully discrete aggregation-diffusion dissipation for `E_A^ε` using Gonzalez midpoint DG. -/
theorem aggDiffDisc_aggDiffRegEnergy_gonzalez (Htilde : ℝ → ℝ) (V W : ℝ^(d) → ℝ) (ε : ℝ)
    (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt) (hstep : Δt⁻¹ • (X₁ - X₀) = aggDiffOperator w
      (gonzalezDiscreteGradient (aggDiffStateEnergy Htilde V W ε w) X₁ X₀)) :
    aggDiffStateEnergy Htilde V W ε w X₁ ≤ aggDiffStateEnergy Htilde V W ε w X₀ ∧
      particleMass w X₁ = particleMass w X₀ :=
  aggDiffDisc_dissipates_energy hw hΔt (isDiscreteGrad_gonzalezDiscreteGradient _) hstep
/-- Fully discrete aggregation-diffusion dissipation for `E_A^ε` using Itoh-Abe coordinate DG. -/
theorem aggDiffDisc_aggDiffRegEnergy_itohAbe (Htilde : ℝ → ℝ) (V W : ℝ^(d) → ℝ) (ε : ℝ)
    (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt) (hstep : Δt⁻¹ • (X₁ - X₀) = aggDiffOperator w
      (particleItohAbeDiscreteGradient (aggDiffStateEnergy Htilde V W ε w) X₁ X₀)) :
    aggDiffStateEnergy Htilde V W ε w X₁ ≤ aggDiffStateEnergy Htilde V W ε w X₀ ∧
      particleMass w X₁ = particleMass w X₀ :=
  aggDiffDisc_dissipates_energy hw hΔt (isDiscreteGrad_particleItohAbeDiscreteGradient _) hstep
end AggDiffSchemes

/-! ### 5. Landau Particle Schemes and Exact Conserved Quantities -/

/-- Block-weighted Laplacian matrix `𝒜(X)` for the Landau particle scheme. -/
noncomputable def landauBlockMatrix (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ := Matrix.blockWeightedLaplacian <|
  Matrix.of fun i j ↦ (w i * w j) • landauKernelMatrix C γ (stateBlock X i - stateBlock X j)
/-- Definitional expansion of `landauBlockMatrix`. -/
theorem landauBlockMatrix_def (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    landauBlockMatrix C γ w X = Matrix.blockWeightedLaplacian (Matrix.of fun i j ↦
      (w i * w j) • landauKernelMatrix C γ (stateBlock X i - stateBlock X j)) := rfl
private lemma landauEdgeKernel_swap (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) (i j : Fin N)
    (_ : i ≠ j) : (Matrix.of fun p q ↦ (w p * w q) •
      landauKernelMatrix C γ (stateBlock X p - stateBlock X q)) j i = (Matrix.of fun p q ↦
      (w p * w q) • landauKernelMatrix C γ (stateBlock X p - stateBlock X q)) i j := by
  simp only [Matrix.of_apply, mul_comm (w j) (w i)]
  rw [← neg_sub (stateBlock X i) (stateBlock X j), landauKernelMatrix_neg]
/-- Diagonal `d × d` block entries `[𝒜(X)]_{ii} = w_i ∑_{k ≠ i} w_k A(x_i - x_k)`. -/
theorem landauBlockMatrix_diag_eq (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) (i : Fin N)
    (a b : Fin d) : landauBlockMatrix C γ w X (i, a) (i, b) = w i * ∑ k ∈ Finset.univ.erase i,
      w k * landauKernelMatrix C γ (stateBlock X i - stateBlock X k) a b := by
  rw [landauBlockMatrix_def, Matrix.blockWeightedLaplacian_apply_diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]
/-- Off-diagonal `d × d` block entries `[𝒜(X)]_{ij} = -w_i w_j A(x_i - x_j)` (`i ≠ j`). -/
theorem landauBlockMatrix_offdiag_eq (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) {i j : Fin N}
    (hij : i ≠ j) (a b : Fin d) : landauBlockMatrix C γ w X (i, a) (j, b) =
      -(w i * w j * landauKernelMatrix C γ (stateBlock X i - stateBlock X j) a b) := by
  rw [landauBlockMatrix_def, Matrix.blockWeightedLaplacian_apply_offDiag _ hij]; simp
/-- Symmetry of `landauBlockMatrix C γ w X`. -/
theorem landauBlockMatrix_isSymm (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    (landauBlockMatrix C γ w X).IsSymm := Matrix.isSymm_blockWeightedLaplacian
  (landauEdgeKernel_swap C γ w X) fun i j _ ↦ by
    simpa only [Matrix.of_apply] using (landauKernelMatrix_isSymm C γ _).smul (w i * w j)
/-- Ordered Dirichlet quadratic-form identity for `landauBlockMatrix C γ w X`. -/
theorem landauBlockMatrix_dirichlet_eq (C γ : ℝ) (w : Fin N → ℝ) (X Y : ℝ^(N,d)) :
    ⟪Y, (landauBlockMatrix C γ w X).toEuclideanLin Y⟫_ℝ =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), (w i * w j) *
        ⟪stateBlock Y i - stateBlock Y j, (landauKernelMatrix C γ
          (stateBlock X i - stateBlock X j)).toEuclideanLin (stateBlock Y i - stateBlock Y j)⟫_ℝ :=
  by
  rw [inner_toEuclideanLin_eq_dotProduct, ← star_trivial Y.ofLp, landauBlockMatrix_def,
    Matrix.star_dotProduct_blockWeightedLaplacian_mulVec_eq_sum_lt (landauEdgeKernel_swap C γ w X)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_toEuclideanLin_eq_dotProduct, Matrix.of_apply, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]; rfl
/-- Positive semidefiniteness of `landauBlockMatrix C γ w X` for `0 ≤ C` and nonnegative weights. -/
theorem landauBlockMatrix_posSemidef {C : ℝ} (hC : 0 ≤ C) (γ : ℝ) {w : Fin N → ℝ}
    (hw : ∀ p, 0 ≤ w p) (X : ℝ^(N,d)) : (landauBlockMatrix C γ w X).PosSemidef :=
  Matrix.posSemidef_blockWeightedLaplacian (landauEdgeKernel_swap C γ w X) fun i j _ ↦ by
    simpa only [Matrix.of_apply] using
      (landauKernelMatrix_posSemidef hC γ _).smul (mul_nonneg (hw i) (hw j))
/-- Continuous linear operator `B_L(X) = -W⁻¹ 𝒜(X) W⁻¹` for the Landau particle scheme. -/
noncomputable def landauOperator (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) : ℝ^(N,d) →L[ℝ] ℝ^(N,d) :=
  -(Matrix.toEuclideanLin ((particleWeightMatrix w)⁻¹ * landauBlockMatrix C γ w X *
    (particleWeightMatrix w)⁻¹)).toContinuousLinearMap
/-- Definitional expansion of `landauOperator`. -/
theorem landauOperator_def (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    landauOperator C γ w X = -(Matrix.toEuclideanLin ((particleWeightMatrix w)⁻¹ *
      landauBlockMatrix C γ w X * (particleWeightMatrix w)⁻¹)).toContinuousLinearMap := rfl
/-- Blockwise evaluation of `landauOperator C γ w X u` for nonzero particle weights. -/
theorem stateBlock_landauOperator (C γ : ℝ) {w : Fin N → ℝ} (hw : ∀ p, w p ≠ 0) (X u : ℝ^(N,d))
    (p : Fin N) : stateBlock (landauOperator C γ w X u) p = -∑ q : Fin N, w q •
      (landauKernelMatrix C γ (stateBlock X p - stateBlock X q)).toEuclideanLin
        ((w p)⁻¹ • stateBlock u p - (w q)⁻¹ • stateBlock u q) := by
  ext a; let f : Fin N → ℝ^(d) := fun q ↦ w q • (landauKernelMatrix C γ
    (stateBlock X p - stateBlock X q)).toEuclideanLin
    ((w p)⁻¹ • stateBlock u p - (w q)⁻¹ • stateBlock u q)
  have hsum := map_sum (EuclideanSpace.proj a : ℝ^(d) →L[ℝ] ℝ) f Finset.univ
  simp only [PiLp.proj_apply] at hsum
  change -(((particleWeightMatrix w)⁻¹ * landauBlockMatrix C γ w X *
      (particleWeightMatrix w)⁻¹) *ᵥ u.ofLp) (p, a) = -WithLp.ofLp (∑ q : Fin N, f q) a
  rw [hsum, particleWeightMatrix_inv hw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.blockDiagScalar_mulVec_apply, landauBlockMatrix_def,
    Matrix.blockWeightedLaplacian_mulVec_apply, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [f, Pi.inv_apply, Matrix.of_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    PiLp.smul_apply]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hw p), one_mul]
  congr 1; rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; congr 1
  ext b; simp [Matrix.blockDiagScalar_mulVec_apply]
/-- Connection between `landauOperator` applied to `∇ E_L^ε` and `landauParticleVelocity`. -/
theorem stateBlock_landauOperator_grad_landauRegEnergy (C γ : ℝ) {ε : ℝ} {w : Fin N → ℝ}
    (hε : 0 < ε) (hw : ∀ q, 0 < w q) (X : ℝ^(N,d)) (p : Fin N) :
    stateBlock (landauOperator C γ w X (gradient (landauStateEnergy ε w) X)) p =
      landauParticleVelocity C γ w (stateBlock X) (landauVarGrad_particle ε w (stateBlock X))
        (stateBlock X p) := by
  have hgrad := packParticles_stateBlock X ▸
    hasGradientAt_landauRegEnergy hε (fun q ↦ (hw q).le) ⟨p, hw p⟩ (stateBlock X)
  rw [stateBlock_landauOperator C γ (fun q ↦ (hw q).ne'), landauParticleVelocity_eq_blockGrad C γ
    hε hw]
  simp_rw [stateBlock_gradient_eq_particleBlockGradient hgrad.differentiableAt]
/-- Symmetry of `landauOperator C γ w X` on `ParticleState N d`. -/
theorem landauOperator_isSymmetric (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    ((landauOperator C γ w X : ℝ^(N,d) →ₗ[ℝ] ℝ^(N,d))).IsSymmetric := by
  let M := (particleWeightMatrix w)⁻¹ * landauBlockMatrix C γ w X * (particleWeightMatrix w)⁻¹
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    change Mᵀ = M; simp only [M, Matrix.transpose_mul, particleWeightMatrix_inv_transpose,
      (landauBlockMatrix_isSymm C γ w X).eq, Matrix.mul_assoc]
  intro u v; change ⟪-M.toEuclideanLin u, v⟫_ℝ = ⟪u, -M.toEuclideanLin v⟫_ℝ
  rw [inner_neg_left, inner_neg_right, Matrix.isSymmetric_toEuclideanLin_iff.mpr hH u v]
/-- Negative semidefiniteness of `landauOperator C γ w X` for `0 ≤ C` and positive weights. -/
theorem landauOperator_neg_semiDef {C : ℝ} (hC : 0 ≤ C) (γ : ℝ) {w : Fin N → ℝ}
    (hw : ∀ p, 0 < w p) (X u : ℝ^(N,d)) : ⟪u, landauOperator C γ w X u⟫_ℝ ≤ 0 := by
  simpa only [landauOperator_def, particleWeightMatrix_def, landauBlockMatrix_def, map_neg,
    LinearMap.neg_apply, neg_apply, LinearMap.coe_toContinuousLinearMap'] using
    Matrix.inner_toEuclideanLin_neg_inv_blockDiagScalar_conj_nonpos (landauEdgeKernel_swap C γ w X)
      (fun i j _ ↦ by simpa only [Matrix.of_apply] using
        (landauKernelMatrix_posSemidef hC γ _).smul (mul_nonneg (hw i).le (hw j).le))
      (fun p ↦ (hw p).ne') u

/-- Constant-across-particles coordinate basis vector `𝟏_N ⊗ e_a` in `ParticleState N d`. -/
abbrev blockAxisVector (N : ℕ) (a : Fin d) : ℝ^(N,d) :=
  WithLp.toLp 2 fun q : Fin N × Fin d ↦ if q.2 = a then (1 : ℝ) else 0
/-- `a`-th coordinate of total particle momentum `P_a(X) = ∑_p w_p x_{p,a}`. -/
def particleMomentumComp (w : Fin N → ℝ) (a : Fin d) (X : ℝ^(N,d)) : ℝ := ∑ p, w p * X (p, a)
/-- Matrix form `P_a(X) = ((𝟏_Nᵀ ⊗ I_d) *ᵥ (W *ᵥ X))_a` via `Matrix.blockRowOnes`. -/
theorem particleMomentumComp_eq_blockRowOnes (w : Fin N → ℝ) (a : Fin d) (X : ℝ^(N,d)) :
    particleMomentumComp w a X =
      (Matrix.blockRowOnes (Fin N) (Fin d) ℝ *ᵥ (particleWeightMatrix w *ᵥ X.ofLp)) a := by
  rw [Matrix.blockRowOnes_mulVec_apply]
  exact Finset.sum_congr rfl fun p _ ↦ (Matrix.blockDiagScalar_mulVec_apply w X.ofLp (p, a)).symm
/-- Total particle kinetic energy `K(X) = (1 / 2) ∑_p w_p ‖x_p‖²`. -/
noncomputable def particleKineticEnergy (w : Fin N → ℝ) (X : ℝ^(N,d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : Fin N, w p * ‖stateBlock X p‖ ^ 2
/-- Quadratic-form expression `K(X) = (1 / 2) ⟪X, W X⟫_ℝ` for `particleKineticEnergy`. -/
theorem particleKineticEnergy_eq_half_inner (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    particleKineticEnergy w X = (1 / 2 : ℝ) * ⟪X, (particleWeightMatrix w).toEuclideanLin X⟫_ℝ := by
  rw [particleKineticEnergy, inner_toEuclideanLin_eq_dotProduct, dotProduct, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [particleWeightMatrix_def]; ring

private lemma particleMomentumComp_eq_inner (w : Fin N → ℝ) (a : Fin d) :
    particleMomentumComp w a =
      fun X : ℝ^(N,d) ↦ ⟪(particleWeightMatrix w).toEuclideanLin (blockAxisVector N a), X⟫_ℝ + 0 :=
  funext fun X ↦ by
    rw [add_zero, real_inner_comm, inner_toEuclideanLin_eq_dotProduct, dotProduct,
      Fintype.sum_prod_type, particleMomentumComp]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [particleWeightMatrix_def, mul_comm]
    · intro b _ hba; simp [particleWeightMatrix_def, hba]
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
private lemma particleKineticEnergy_eq_quad (w : Fin N → ℝ) :
    particleKineticEnergy (d := d) w = fun Z : ℝ^(N,d) ↦ (1 / 2 : ℝ) *
      ⟪Z, (particleWeightMatrix w).toEuclideanLin.toContinuousLinearMap Z⟫_ℝ +
        ⟪(0 : ℝ^(N,d)), Z⟫_ℝ + 0 :=
  funext fun Z ↦ by simpa using particleKineticEnergy_eq_half_inner w Z
private lemma particleWeightMatrix_isSymmetric (w : Fin N → ℝ) :
    (((particleWeightMatrix (d := d) w).toEuclideanLin.toContinuousLinearMap :
      ℝ^(N,d) →ₗ[ℝ] ℝ^(N,d))).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_blockDiagScalar w)

/-- Exact gradient of `particleMomentumComp w a`: `∇ P_a(X) = W (1_N ⊗ e_a)`. -/
theorem gradient_particleMomentumComp (w : Fin N → ℝ) (a : Fin d) (X : ℝ^(N,d)) :
    gradient (particleMomentumComp w a) X =
      (particleWeightMatrix w).toEuclideanLin (blockAxisVector N a) := by
  rw [particleMomentumComp_eq_inner]; exact gradient_inner_add_const _ 0 X
/-- Exact average vector field discrete gradient of `particleMomentumComp w a`. -/
theorem avgVectorField_particleMomentumComp (w : Fin N → ℝ) (a : Fin d) (X₁ X₀ : ℝ^(N,d)) :
    avgVectorField (particleMomentumComp w a) X₁ X₀ =
      (particleWeightMatrix w).toEuclideanLin (blockAxisVector N a) := by
  rw [particleMomentumComp_eq_inner]; exact avgVectorField_affine _ 0 X₁ X₀
/-- Exact Gonzalez midpoint discrete gradient of `particleMomentumComp w a`. -/
theorem gonzalezDiscreteGradient_particleMomentumComp (w : Fin N → ℝ) (a : Fin d)
    (X₁ X₀ : ℝ^(N,d)) : gonzalezDiscreteGradient (particleMomentumComp w a) X₁ X₀ =
      (particleWeightMatrix w).toEuclideanLin (blockAxisVector N a) := by
  have hE : particleMomentumComp w a = fun Z : ℝ^(N,d) ↦ (1 / 2 : ℝ) *
      ⟪Z, (0 : ℝ^(N,d) →L[ℝ] _) Z⟫_ℝ +
        ⟪(particleWeightMatrix w).toEuclideanLin (blockAxisVector N a), Z⟫_ℝ + 0 := by
    rw [particleMomentumComp_eq_inner]; ext Z; simp
  rw [hE, gonzalezDiscreteGradient_quadratic_affine (M := 0) (fun _ _ ↦ by simp) _ 0,
    gradient_quadratic_affine (M := 0) (fun _ _ ↦ by simp) _ 0]; simp
/-- Exact Itoh-Abe coordinate discrete gradient of `particleMomentumComp w a`. -/
theorem particleItohAbeDiscreteGradient_particleMomentumComp (w : Fin N → ℝ) (a : Fin d)
    (X₁ X₀ : ℝ^(N,d)) : particleItohAbeDiscreteGradient (particleMomentumComp w a) X₁ X₀ =
      (particleWeightMatrix w).toEuclideanLin (blockAxisVector N a) := by
  have hE : particleMomentumComp w a = fun Z : ℝ^(N,d) ↦ (∑ q : Fin N × Fin d,
      ((1 / 2 : ℝ) * (0 : ℝ) * Z q ^ 2 + (if q.2 = a then w q.1 else 0) * Z q)) + 0 := by
    ext Z; rw [add_zero, Fintype.sum_prod_type, particleMomentumComp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single a]; · simp
    · intro b _ hba; simp [hba]
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
  rw [hE, particleItohAbeDiscreteGradient_diag_quadratic_affine, ← hE,
    gradient_particleMomentumComp]
/-- Exact gradient of `particleKineticEnergy w`: `∇ K(X) = W X`. -/
theorem gradient_particleKineticEnergy (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    gradient (particleKineticEnergy w) X = (particleWeightMatrix w).toEuclideanLin X := by
  rw [particleKineticEnergy_eq_quad,
    gradient_quadratic_affine (particleWeightMatrix_isSymmetric w) 0 0]; simp
/-- Exact average vector field discrete gradient of `particleKineticEnergy w`. -/
theorem avgVectorField_particleKineticEnergy (w : Fin N → ℝ) (X₁ X₀ : ℝ^(N,d)) :
    avgVectorField (particleKineticEnergy w) X₁ X₀ =
      (particleWeightMatrix w).toEuclideanLin ((1 / 2 : ℝ) • (X₀ + X₁)) := by
  rw [show particleKineticEnergy (d := d) w = fun Z : ℝ^(N,d) ↦ (1 / 2 : ℝ) *
      ⟪Z, (particleWeightMatrix w).toEuclideanLin.toContinuousLinearMap Z⟫_ℝ from
      funext (particleKineticEnergy_eq_half_inner w),
    avgVectorField_quadratic (particleWeightMatrix_isSymmetric w)]; rfl
/-- Exact Gonzalez midpoint discrete gradient of `particleKineticEnergy w`. -/
theorem gonzalezDiscreteGradient_particleKineticEnergy (w : Fin N → ℝ) (X₁ X₀ : ℝ^(N,d)) :
    gonzalezDiscreteGradient (particleKineticEnergy w) X₁ X₀ =
      (particleWeightMatrix w).toEuclideanLin ((1 / 2 : ℝ) • (X₀ + X₁)) := by
  rw [particleKineticEnergy_eq_quad,
    gonzalezDiscreteGradient_quadratic_affine (particleWeightMatrix_isSymmetric w) 0 0,
    ← particleKineticEnergy_eq_quad, gradient_particleKineticEnergy]
/-- Exact Itoh-Abe coordinate discrete gradient of `particleKineticEnergy w`. -/
theorem particleItohAbeDiscreteGradient_particleKineticEnergy (w : Fin N → ℝ) (X₁ X₀ : ℝ^(N,d)) :
    particleItohAbeDiscreteGradient (particleKineticEnergy w) X₁ X₀ =
      (particleWeightMatrix w).toEuclideanLin ((1 / 2 : ℝ) • (X₀ + X₁)) := by
  have hE : particleKineticEnergy w = fun Z : ℝ^(N,d) ↦
      (∑ q : Fin N × Fin d, ((1 / 2 : ℝ) * w q.1 * Z q ^ 2 + (0 : ℝ) * Z q)) + 0 := by
    ext Z; rw [add_zero, Fintype.sum_prod_type, particleKineticEnergy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp; ring
  rw [hE, particleItohAbeDiscreteGradient_diag_quadratic_affine, ← hE,
    gradient_particleKineticEnergy]

/-- Zero blockwise column sums of `landauBlockMatrix`: `(𝟏_Nᵀ ⊗ I_d) 𝒜(X) = 0`. -/
theorem blockRowOnes_mul_landauBlockMatrix (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    Matrix.blockRowOnes (Fin N) (Fin d) ℝ * landauBlockMatrix C γ w X = 0 :=
  Matrix.blockRowOnes_mul_blockWeightedLaplacian (landauEdgeKernel_swap C γ w X)
/-- Radial left-kernel membership `Xᵀ 𝒜(X) = 0` via `vecMul_landauKernelMatrix_self`. -/
theorem vecMul_landauBlockMatrix_self (C γ : ℝ) (w : Fin N → ℝ) (X : ℝ^(N,d)) :
    X.ofLp ᵥ* landauBlockMatrix C γ w X = 0 := by
  refine Matrix.vecMul_blockWeightedLaplacian_eq_zero_of_vecMul_sub_eq_zero
    (landauEdgeKernel_swap C γ w X) fun i j _ ↦ ?_
  change (stateBlock X i - stateBlock X j).ofLp ᵥ*
    ((w i * w j) • landauKernelMatrix C γ (stateBlock X i - stateBlock X j)) = 0
  rw [Matrix.vecMul_smul, vecMul_landauKernelMatrix_self, smul_zero]
private lemma inner_weight_landauOperator_eq_zero (C γ : ℝ) {w : Fin N → ℝ} (hw : ∀ p, w p ≠ 0)
    (Xbar v u : ℝ^(N,d)) (hv : v.ofLp ᵥ* landauBlockMatrix C γ w Xbar = 0) :
    ⟪(particleWeightMatrix w).toEuclideanLin v, landauOperator C γ w Xbar u⟫_ℝ = 0 := by
  change ⟪_, -((particleWeightMatrix w)⁻¹ * landauBlockMatrix C γ w Xbar *
    (particleWeightMatrix w)⁻¹).toEuclideanLin u⟫_ℝ = 0
  rw [inner_neg_right, inner_toEuclideanLin_eq_dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    particleWeightMatrix_def, Matrix.dotProduct_blockDiagScalar_mulVec_inv_conj_eq_zero
      (fun p ↦ Ne.isUnit (hw p)) (landauBlockMatrix C γ w Xbar) hv u.ofLp, neg_zero]
/-- Momentum orthogonality `⟪∇ P_a(X), B_L(Xbar) u⟫_ℝ = 0` for nonzero particle weights. -/
theorem inner_grad_particleMomentumComp_landauOperator_eq_zero (C γ : ℝ) {w : Fin N → ℝ}
    (hw : ∀ p, w p ≠ 0) (a : Fin d) (X Xbar u : ℝ^(N,d)) :
    ⟪gradient (particleMomentumComp w a) X, landauOperator C γ w Xbar u⟫_ℝ = 0 := by
  rw [gradient_particleMomentumComp]
  exact inner_weight_landauOperator_eq_zero C γ hw Xbar _ u <|
    Matrix.vecMul_blockWeightedLaplacian_const_block (landauEdgeKernel_swap C γ w Xbar)
      fun b : Fin d ↦ if b = a then (1 : ℝ) else 0
/-- Kinetic-energy orthogonality `⟪∇ K(X), B_L(X) u⟫_ℝ = 0` for nonzero particle weights. -/
theorem inner_grad_particleKineticEnergy_landauOperator_eq_zero (C γ : ℝ) {w : Fin N → ℝ}
    (hw : ∀ p, w p ≠ 0) (X u : ℝ^(N,d)) :
    ⟪gradient (particleKineticEnergy w) X, landauOperator C γ w X u⟫_ℝ = 0 := by
  rw [gradient_particleKineticEnergy]
  exact inner_weight_landauOperator_eq_zero C γ hw X X u (vecMul_landauBlockMatrix_self C γ w X)

section LandauSchemes
variable {w : Fin N → ℝ} {E : ℝ^(N,d) → ℝ} {g : ℝ^(N,d) → ℝ^(N,d) → ℝ^(N,d)} {Δt : ℝ}
  {X₀ X₁ : ℝ^(N,d)}
/-- Componentwise equivalence between `X' = B_L(X) ∇E(X)` and the particlewise Landau ODE. -/
theorem landauODE_iff_particlewise (C γ : ℝ) (hw : ∀ p, w p ≠ 0) (E : ℝ^(N,d) → ℝ)
    (X : ℝ → ℝ^(N,d)) (t : ℝ) : HasDerivAt X (landauOperator C γ w (X t) (gradient E (X t))) t ↔
      ∀ p : Fin N, HasDerivAt (fun s ↦ stateBlock (X s) p) (-∑ q : Fin N, w q •
        (landauKernelMatrix C γ (stateBlock (X t) p - stateBlock (X t) q)).toEuclideanLin
          ((w p)⁻¹ • stateBlock (gradient E (X t)) p -
            (w q)⁻¹ • stateBlock (gradient E (X t)) q)) t :=
  hasDerivAt_iff_stateBlock.trans <| forall_congr' fun p ↦ by rw [stateBlock_landauOperator C γ hw]
/-- Semi-discrete energy dissipation for the Landau particle ODE `X'(t) = B_L(X(t)) ∇E(X(t))`. -/
theorem landauODE_dissipates_energy {C : ℝ} (hC : 0 ≤ C) (γ : ℝ) (hw : ∀ p, 0 < w p)
    {X : ℝ → ℝ^(N,d)} {a b : ℝ} (hcont : ContinuousOn (E ∘ X) (Icc a b))
    (hX : ∀ t ∈ Ioo a b, HasDerivAt X (landauOperator C γ w (X t) (gradient E (X t))) t)
    (hE : ∀ t ∈ Ioo a b, DifferentiableAt ℝ E (X t)) : AntitoneOn (E ∘ X) (Icc a b) :=
  semiDiscrete_energy_antitone (B := fun Z ↦ landauOperator C γ w Z) hcont hX hE
    fun t _ u ↦ landauOperator_neg_semiDef hC γ hw (X t) u
/-- Semi-discrete conservation of mass, momentum, and kinetic energy for the Landau ODE. -/
theorem landauODE_conserves_momentum_and_kineticEnergy (C γ : ℝ) (hw : ∀ p, w p ≠ 0)
    {X : ℝ → ℝ^(N,d)} {a b : ℝ} (hcontX : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ioo a b, HasDerivAt X (landauOperator C γ w (X t) (gradient E (X t))) t) :
    ∀ t ∈ Icc a b, particleMass w (X t) = particleMass w (X a) ∧
      (∀ k : Fin d, particleMomentumComp w k (X t) = particleMomentumComp w k (X a)) ∧
      particleKineticEnergy w (X t) = particleKineticEnergy w (X a) := by
  have hmom (k : Fin d) : Differentiable ℝ (particleMomentumComp w k) := by
    rw [particleMomentumComp_eq_inner]; exact ((innerSL ℝ _).differentiable).add_const 0
  have hkin : Differentiable ℝ (particleKineticEnergy (d := d) w) := by
    rw [show particleKineticEnergy (d := d) w = _ from
      funext (particleKineticEnergy_eq_half_inner w)]
    exact (differentiable_id.inner ℝ
      (particleWeightMatrix w).toEuclideanLin.toContinuousLinearMap.differentiable).const_mul _
  exact fun t ht ↦ ⟨rfl, fun k ↦ semiDiscrete_invariant_eq (B := fun Z ↦ landauOperator C γ w Z)
      ((hmom k).continuous.comp_continuousOn hcontX) hX (fun s _ ↦ hmom k (X s)) (fun s _ ↦
        inner_grad_particleMomentumComp_landauOperator_eq_zero C γ hw k (X s) (X s) _) t ht,
    semiDiscrete_invariant_eq (B := fun Z ↦ landauOperator C γ w Z)
      (hkin.continuous.comp_continuousOn hcontX) hX (fun s _ ↦ hkin (X s))
      (fun s _ ↦ inner_grad_particleKineticEnergy_landauOperator_eq_zero C γ hw (X s) _) t ht⟩
/-- Simultaneous semi-discrete dissipation of `E_L^ε` and invariant conservation for Landau ODE. -/
theorem landauODE_dissipates_landauRegEnergy_and_conserves_invariants {C ε : ℝ} (hC : 0 ≤ C) (γ : ℝ)
    (hε : 0 < ε) (hw : ∀ p, 0 < w p) {X : ℝ → ℝ^(N,d)} {a b : ℝ} (hcontX : ContinuousOn X (Icc a b))
    (hX : ∀ t ∈ Ioo a b,
      HasDerivAt X (landauOperator C γ w (X t) (gradient (landauStateEnergy ε w) (X t))) t) :
    AntitoneOn (landauStateEnergy ε w ∘ X) (Icc a b) ∧
      ∀ t ∈ Icc a b, particleMass w (X t) = particleMass w (X a) ∧
        (∀ k : Fin d, particleMomentumComp w k (X t) = particleMomentumComp w k (X a)) ∧
        particleKineticEnergy w (X t) = particleKineticEnergy w (X a) := by
  have hdiffE : Differentiable ℝ (landauStateEnergy (d := d) ε w) := fun Y ↦ by
    by_cases hN : Nonempty (Fin N)
    · obtain ⟨q₀⟩ := hN; exact (packParticles_stateBlock Y ▸ hasGradientAt_landauRegEnergy
        hε (fun q ↦ (hw q).le) ⟨q₀, hw q₀⟩ (stateBlock Y)).differentiableAt
    · have : IsEmpty (Fin N) := not_nonempty_iff.mp hN
      rw [show landauStateEnergy (d := d) ε w = fun _ ↦ ∫ _ : ℝ^(d), (0 : ℝ) * Real.log 0 from
        funext fun Z ↦ by
          change (∫ x : ℝ^(d), blobDensity ε w (stateBlock Z) x *
            Real.log (blobDensity ε w (stateBlock Z) x)) = _; simp [blobDensity_def]]
      exact differentiableAt_const _
  exact ⟨landauODE_dissipates_energy hC γ hw (hdiffE.continuous.comp_continuousOn hcontX) hX
      fun t _ ↦ hdiffE (X t),
    landauODE_conserves_momentum_and_kineticEnergy C γ (fun p ↦ (hw p).ne') hcontX hX⟩

private noncomputable abbrev landauMidOp (C γ : ℝ) (w : Fin N → ℝ) (Y X : ℝ^(N,d)) :
    ℝ^(N,d) →L[ℝ] ℝ^(N,d) := landauOperator C γ w ((1 / 2 : ℝ) • (X + Y))
/-- Single-step fully discrete Landau dissipation and mass, momentum, kinetic energy conservation
for any discrete gradient `g` of `E` (in particular `E = E_L^ε`). -/
theorem landauDisc_dissipates_energy_and_conserves_invariants {C : ℝ} (hC : 0 ≤ C) (γ : ℝ)
    (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt) (hg : IsDiscreteGrad E g)
    (hstep : Δt⁻¹ • (X₁ - X₀) = landauOperator C γ w ((1 / 2 : ℝ) • (X₀ + X₁)) (g X₁ X₀)) :
    E X₁ ≤ E X₀ ∧ particleMass w X₁ = particleMass w X₀ ∧
      (∀ a : Fin d, particleMomentumComp w a X₁ = particleMomentumComp w a X₀) ∧
      particleKineticEnergy w X₁ = particleKineticEnergy w X₀ := by
  have hw0 : ∀ p, w p ≠ 0 := fun p ↦ (hw p).ne'
  exact ⟨fullyDiscrete_energy_le (Btilde := landauMidOp C γ w) hΔt hg hstep
      (landauOperator_neg_semiDef hC γ hw _),
    fullyDiscrete_invariant_eq (Btilde := landauMidOp C γ w) hΔt.ne'
      (isDiscreteGrad_particleMass_zero w) hstep (by simp),
    fun a ↦ fullyDiscrete_invariant_eq (Btilde := landauMidOp C γ w) hΔt.ne'
      (isDiscreteGrad_gonzalezDiscreteGradient _) hstep <| by
        rw [gonzalezDiscreteGradient_particleMomentumComp, ← gradient_particleMomentumComp w a X₀]
        exact inner_grad_particleMomentumComp_landauOperator_eq_zero C γ hw0 a X₀ _ _,
    fullyDiscrete_invariant_eq (Btilde := landauMidOp C γ w) hΔt.ne'
      (isDiscreteGrad_gonzalezDiscreteGradient _) hstep <| by
        rw [gonzalezDiscreteGradient_particleKineticEnergy,
          ← gradient_particleKineticEnergy w ((1 / 2 : ℝ) • (X₀ + X₁))]
        exact inner_grad_particleKineticEnergy_landauOperator_eq_zero C γ hw0 _ _⟩
/-- Multi-step fully discrete Landau dissipation and simultaneous conservation across `K` steps. -/
theorem landauDisc_iterate_dissipates_energy_and_conserves_invariants {C : ℝ} (hC : 0 ≤ C) (γ : ℝ)
    (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt) (hg : IsDiscreteGrad E g) (X : ℕ → ℝ^(N,d)) (K : ℕ)
    (hstep : ∀ n < K, Δt⁻¹ • (X (n + 1) - X n) =
      landauOperator C γ w ((1 / 2 : ℝ) • (X n + X (n + 1))) (g (X (n + 1)) (X n))) :
    E (X K) ≤ E (X 0) ∧ particleMass w (X K) = particleMass w (X 0) ∧
      (∀ a : Fin d, particleMomentumComp w a (X K) = particleMomentumComp w a (X 0)) ∧
      particleKineticEnergy w (X K) = particleKineticEnergy w (X 0) := by
  induction K with
  | zero => exact ⟨le_rfl, rfl, fun _ ↦ rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hE, hm, hP, hK⟩ := ih fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn)
    obtain ⟨hE1, hm1, hP1, hK1⟩ := landauDisc_dissipates_energy_and_conserves_invariants hC γ hw
      hΔt hg (hstep k (Nat.lt_succ_self k))
    exact ⟨hE1.trans hE, hm1.trans hm, fun a ↦ (hP1 a).trans (hP a), hK1.trans hK⟩
/-- Fully discrete Landau scheme for `E_L^ε` with the average vector field discrete gradient. -/
theorem landauDisc_landauRegEnergy_avgVectorField {C ε : ℝ} (hC : 0 ≤ C) (γ : ℝ) (hε : 0 < ε)
    (hw : ∀ p, 0 < w p) (hΔt : 0 < Δt) (hstep : Δt⁻¹ • (X₁ - X₀) =
      landauOperator C γ w ((1 / 2 : ℝ) • (X₀ + X₁))
        (avgVectorField (landauStateEnergy ε w) X₁ X₀)) :
    landauStateEnergy ε w X₁ ≤ landauStateEnergy ε w X₀ ∧ particleMass w X₁ = particleMass w X₀ ∧
      (∀ a : Fin d, particleMomentumComp w a X₁ = particleMomentumComp w a X₀) ∧
      particleKineticEnergy w X₁ = particleKineticEnergy w X₀ :=
  landauDisc_dissipates_energy_and_conserves_invariants hC γ hw hΔt
    (isDiscreteGrad_avgVectorField_landauRegEnergy hε hw) hstep
/-- Fully discrete Landau scheme for `E_L^ε` with the Gonzalez midpoint discrete gradient. -/
theorem landauDisc_landauRegEnergy_gonzalez {C : ℝ} (hC : 0 ≤ C) (γ ε : ℝ) (hw : ∀ p, 0 < w p)
    (hΔt : 0 < Δt) (hstep : Δt⁻¹ • (X₁ - X₀) = landauOperator C γ w ((1 / 2 : ℝ) • (X₀ + X₁))
      (gonzalezDiscreteGradient (landauStateEnergy ε w) X₁ X₀)) :
    landauStateEnergy ε w X₁ ≤ landauStateEnergy ε w X₀ ∧ particleMass w X₁ = particleMass w X₀ ∧
      (∀ a : Fin d, particleMomentumComp w a X₁ = particleMomentumComp w a X₀) ∧
      particleKineticEnergy w X₁ = particleKineticEnergy w X₀ :=
  landauDisc_dissipates_energy_and_conserves_invariants hC γ hw hΔt
    (isDiscreteGrad_gonzalezDiscreteGradient _) hstep
/-- Fully discrete Landau scheme for `E_L^ε` with the Itoh-Abe coordinate discrete gradient. -/
theorem landauDisc_landauRegEnergy_itohAbe {C : ℝ} (hC : 0 ≤ C) (γ ε : ℝ) (hw : ∀ p, 0 < w p)
    (hΔt : 0 < Δt) (hstep : Δt⁻¹ • (X₁ - X₀) = landauOperator C γ w ((1 / 2 : ℝ) • (X₀ + X₁))
      (particleItohAbeDiscreteGradient (landauStateEnergy ε w) X₁ X₀)) :
    landauStateEnergy ε w X₁ ≤ landauStateEnergy ε w X₀ ∧ particleMass w X₁ = particleMass w X₀ ∧
      (∀ a : Fin d, particleMomentumComp w a X₁ = particleMomentumComp w a X₀) ∧
      particleKineticEnergy w X₁ = particleKineticEnergy w X₀ :=
  landauDisc_dissipates_energy_and_conserves_invariants hC γ hw hΔt
    (isDiscreteGrad_particleItohAbeDiscreteGradient _) hstep
/-- Componentwise equivalence between the matrix discrete Landau scheme and particlewise form. -/
theorem landauDisc_iff_particlewise (C γ : ℝ) (hw : ∀ p, w p ≠ 0)
    (g : ℝ^(N,d) → ℝ^(N,d) → ℝ^(N,d)) (Δt : ℝ) (X₀ X₁ : ℝ^(N,d)) :
    Δt⁻¹ • (X₁ - X₀) = landauOperator C γ w ((1 / 2 : ℝ) • (X₀ + X₁)) (g X₁ X₀) ↔
      ∀ p : Fin N, Δt⁻¹ • (stateBlock X₁ p - stateBlock X₀ p) = -∑ q : Fin N, w q •
        (landauKernelMatrix C γ (stateBlock ((1 / 2 : ℝ) • (X₀ + X₁)) p -
          stateBlock ((1 / 2 : ℝ) • (X₀ + X₁)) q)).toEuclideanLin
          ((w p)⁻¹ • stateBlock (g X₁ X₀) p - (w q)⁻¹ • stateBlock (g X₁ X₀) q) :=
  div_sub_eq_iff_stateBlock.trans <| forall_congr' fun p ↦ by rw [stateBlock_landauOperator C γ hw]
/-- Quadratic form of `landauOperator` coincides with `discreteDissipationRate`. -/
theorem inner_landauOperator_eq_discreteDissipationRate (C γ : ℝ) (hw : ∀ p, w p ≠ 0)
    (Xbar u : ℝ^(N,d)) : ⟪u, landauOperator C γ w Xbar u⟫_ℝ =
      discreteDissipationRate C γ w (stateBlock Xbar) (stateBlock u) := by
  let y : Fin N × Fin d → ℝ := Matrix.blockDiagScalar (Fin d) w⁻¹ *ᵥ u.ofLp
  have hquad : ⟪u, landauOperator C γ w Xbar u⟫_ℝ =
      -(y ⬝ᵥ (landauBlockMatrix C γ w Xbar *ᵥ y)) := by
    change ⟪u, -((particleWeightMatrix w)⁻¹ * landauBlockMatrix C γ w Xbar *
      (particleWeightMatrix w)⁻¹).toEuclideanLin u⟫_ℝ = _
    rw [inner_neg_right, inner_toEuclideanLin_eq_dotProduct, particleWeightMatrix_inv hw,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.blockDiagScalar_transpose]
  rw [hquad, ← star_trivial y, landauBlockMatrix_def,
    Matrix.star_dotProduct_blockWeightedLaplacian_mulVec_eq_half_sum
      (landauEdgeKernel_swap C γ w Xbar), show -((2 : ℝ)⁻¹ * _) = -(1 / 2 : ℝ) * _ by ring]
  change -(1 / 2 : ℝ) * _ = -(1 / 2 : ℝ) * _
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.of_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    inner_toEuclideanLin_eq_dotProduct]; congr 1
  have hdiff : (fun a : Fin d ↦ y (p, a) - y (q, a)) =
      ((w p)⁻¹ • stateBlock u p - (w q)⁻¹ • stateBlock u q).ofLp := by
    ext a; simp [y, Matrix.blockDiagScalar_mulVec_apply]
  simp only [star_trivial, hdiff]
/-- Single-step Landau energy change equals `Δt * discreteDissipationRate` at the midpoint. -/
theorem energy_sub_landauDisc_eq_dt_mul_discreteDissipationRate (C γ : ℝ) (hw : ∀ p, w p ≠ 0)
    (hΔt : Δt ≠ 0) (hg : IsDiscreteGrad E g)
    (hstep : Δt⁻¹ • (X₁ - X₀) = landauOperator C γ w ((1 / 2 : ℝ) • (X₀ + X₁)) (g X₁ X₀)) :
    E X₁ - E X₀ = Δt * discreteDissipationRate C γ w (stateBlock ((1 / 2 : ℝ) • (X₀ + X₁)))
      (stateBlock (g X₁ X₀)) := by
  rw [fullyDiscrete_energy_sub_eq (Btilde := landauMidOp C γ w) hΔt hg hstep,
    inner_landauOperator_eq_discreteDissipationRate C γ hw]
end LandauSchemes

end Papers.arxiv_2407_00533
