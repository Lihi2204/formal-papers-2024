module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil,
   "Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
   space", arXiv:2408.02491 (v1), https://arxiv.org/abs/2408.02491v1, DOI:
   https://doi.org/10.1016/j.physleta.2024.129782. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02491.DysonMetrics
public import PaperLib.LinearAlgebra.Basis.DysonDynamics.Nonstationary
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stationary and Non-Stationary Quasi-Hermitian Schrödinger Evolution

Formalization of Section 2.3 of Miloslav Znojil, *Non-Hermitian-Hamiltonian-induced unitarity
and optional physical inner products in Hilbert space*, `arXiv:2408.02491v1`, built on
`PaperLib.LinearAlgebra.DysonDynamics.Stationary` and
`PaperLib.LinearAlgebra.DysonDynamics.Nonstationary`.

## Main declarations

* `clm_stationary_schrodinger_iff_avatar`, `clm_stationary_schrodinger_interval_iff`,
  `inner_clmEquiv_eq_dysonDoubleBra`, `hasDerivAt_dysonDoubleBra_eq_zero_of_intertwine`,
  `hasDerivAt_dysonDoubleBra_eq_zero_of_isSelfAdjoint_avatar`,
  `dysonDoubleBra_eq_of_schrodinger`, `dysonDoubleBra_eqOn_of_convex_schrodinger`:
  stationary Dyson-avatar correspondence and conservation of `ContinuousLinearMap.dysonDoubleBra`.
* `hasDerivAt_dotProduct_mulVec_eq_zero`, `dotProduct_mulVec_eq_of_schrodinger`:
  finite-dimensional matrix conservation law for stationary Schrödinger evolution.
* `coriolisForce`, `schrodingerGenerator`, `nip_evolution_equivalence`,
  `schrodingerGenerator_metric_intertwine`, `hasDerivAt_dotProduct_dysonMetric_eq_zero`,
  `hasDerivAt_dotProduct_dysonMetric_eq_zero_of_isQuasiHermitianWith`,
  `dotProduct_dysonMetric_eq_of_nip_schrodinger`: matrix quantum Coriolis force $\Sigma(t)$,
  generator $G(t) = H(t) - \Sigma(t)$, NIP equivalence, and inner-product conservation.
* `clm_nip_evolution_equivalence`, `clm_dysonGenerator_metric_intertwining`,
  `hasDerivAt_dysonDoubleBra_dysonMetric_eq_zero`, `dysonDoubleBra_dysonGenerator_const`:
  bounded Hilbert-space NIP theorems delegating to `ContinuousLinearMap.dysonCoriolis`,
  `ContinuousLinearMap.dysonGenerator`, `ContinuousLinearMap.nonstationary_schrodinger_ket_iff`,
  `ContinuousLinearMap.dysonGenerator_metric_intertwining`, and
  `ContinuousLinearMap.dysonDoubleBra_dysonGenerator_const`.
* `witnessOmega`, `witnessOmegaDeriv`, `witnessH`, `witness_coriolis_and_generator_spectrum`:
  $2 \times 2$ witness showing $\Sigma(t)$ and $G(t)$ need not have real or conjugate-symmetric
  spectra.

## Source correspondence

* `13arev.tex` (`arXiv:2408.02491v1`), Section 2.3:
  * Eq. `msrek`: `clm_stationary_schrodinger_iff_avatar`,
    `clm_stationary_schrodinger_interval_iff`, `inner_clmEquiv_eq_dysonDoubleBra`,
    `hasDerivAt_dysonDoubleBra_eq_zero_of_intertwine`,
    `hasDerivAt_dysonDoubleBra_eq_zero_of_isSelfAdjoint_avatar`,
    `dysonDoubleBra_eq_of_schrodinger`, `dysonDoubleBra_eqOn_of_convex_schrodinger`,
    `hasDerivAt_dotProduct_mulVec_eq_zero`, `dotProduct_mulVec_eq_of_schrodinger`.
  * Eq. `nipmsrek`: `coriolisForce`, `schrodingerGenerator`, `nip_evolution_equivalence`,
    `schrodingerGenerator_metric_intertwine`, `hasDerivAt_dotProduct_dysonMetric_eq_zero`,
    `dotProduct_dysonMetric_eq_of_nip_schrodinger`, `clm_nip_evolution_equivalence`,
    `clm_dysonGenerator_metric_intertwining`, `hasDerivAt_dysonDoubleBra_dysonMetric_eq_zero`,
    `dysonDoubleBra_dysonGenerator_const`.
  * Spectrum remark (Section 2.3): `witness_coriolis_and_generator_spectrum`.
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: Stationary Dyson Schrödinger Evolution -/

section StationaryHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Stationary Dyson-avatar equivalence: under $\varphi(t) = \Omega \psi(t)$,
$\mathrm{i}\psi' = H\psi$ is equivalent to $\mathrm{i}\varphi' = (\Omega H \Omega^{-1}) \varphi$.
-/
theorem clm_stationary_schrodinger_iff_avatar (Ω : E ≃L[ℂ] E) (H : E →L[ℂ] E) (ψ₀ ψ' : E) :
    Complex.I • ψ' = H ψ₀ ↔
      Complex.I • Ω ψ' = ((Ω : E →L[ℂ] E) ∘L H ∘L (Ω.symm : E →L[ℂ] E)) (Ω ψ₀) := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨fun h ↦ by rw [← map_smul, h], fun h ↦ Ω.injective (by rwa [map_smul])⟩

/-- Stationary Dyson Schrödinger equivalence on an open set $I \subseteq \mathbb{R}$, delegating
to `ContinuousLinearMap.stationary_schrodinger_ket_iff`. -/
theorem clm_stationary_schrodinger_interval_iff (Ω : E ≃L[ℂ] E) (h : E →L[ℂ] E)
    {I : Set ℝ} (hI : IsOpen I) {ψSP : ℝ → E} (hψ : DifferentiableOn ℝ ψSP I) :
    (∀ t ∈ I, Complex.I • deriv ψSP t = h (ψSP t)) ↔
      (∀ t ∈ I, Complex.I • deriv (fun s ↦ Ω.symm (ψSP s)) t =
        ContinuousLinearMap.dysonPullDown Ω h (Ω.symm (ψSP t))) :=
  ContinuousLinearMap.stationary_schrodinger_ket_iff Ω h hI hψ

variable [CompleteSpace E]

/-- Physical Dyson double-bra pairing coincides with the standard inner product on Dyson-mapped
vectors $\varphi_j = \Omega \psi_j$ for $\Theta = \Omega^* \Omega$. -/
theorem inner_clmEquiv_eq_dysonDoubleBra (Ω : E ≃L[ℂ] E) (u v : E) :
    inner ℂ (Ω u) (Ω v) =
      ContinuousLinearMap.dysonDoubleBra (ContinuousLinearMap.dysonMetric Ω) u v := by
  rw [ContinuousLinearMap.dysonDoubleBra_apply, ContinuousLinearMap.inner_dysonMetric]

/-- Under $\mathrm{i}\partial_t \psi_j = H \psi_j$ with $H^* \Theta = \Theta H$, the derivative
of the physical inner product $\langle \psi_1(t), \Theta \psi_2(t) \rangle$ vanishes. -/
theorem hasDerivAt_dysonDoubleBra_eq_zero_of_intertwine {H Θ : E →L[ℂ] E}
    (hint : ContinuousLinearMap.adjoint H ∘L Θ = Θ ∘L H)
    {ψ₁ ψ₂ : ℝ → E} {ψ₁' ψ₂' : E} {t : ℝ}
    (h₁ : HasDerivAt ψ₁ ψ₁' t) (h₂ : HasDerivAt ψ₂ ψ₂' t)
    (heq₁ : Complex.I • ψ₁' = H (ψ₁ t)) (heq₂ : Complex.I • ψ₂' = H (ψ₂ t)) :
    HasDerivAt (fun s ↦ ContinuousLinearMap.dysonDoubleBra Θ (ψ₁ s) (ψ₂ s)) 0 t := by
  have hinner := h₁.inner ℂ ((Θ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h₂)
  have hψ₁' : ψ₁' = (-Complex.I) • H (ψ₁ t) := by
    simpa [smul_smul] using congrArg (fun v : E ↦ (-Complex.I) • v) heq₁
  have hψ₂' : ψ₂' = (-Complex.I) • H (ψ₂ t) := by
    simpa [smul_smul] using congrArg (fun v : E ↦ (-Complex.I) • v) heq₂
  have hzero : inner ℂ (ψ₁ t) (Θ ψ₂') + inner ℂ ψ₁' (Θ (ψ₂ t)) = 0 := by
    rw [hψ₁', hψ₂', map_smul, inner_smul_right, inner_smul_left, map_neg, Complex.conj_I]
    have hadj : inner ℂ (H (ψ₁ t)) (Θ (ψ₂ t)) = inner ℂ (ψ₁ t) (Θ (H (ψ₂ t))) := by
      rw [← ContinuousLinearMap.adjoint_inner_right H,
        ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint H), hint,
        ContinuousLinearMap.comp_apply]
    rw [hadj]; ring
  have hfun : (fun s ↦ ContinuousLinearMap.dysonDoubleBra Θ (ψ₁ s) (ψ₂ s)) =
      fun s ↦ inner ℂ (ψ₁ s) (((Θ.restrictScalars ℝ) ∘ ψ₂) s) :=
    funext fun s ↦ ContinuousLinearMap.dysonDoubleBra_apply Θ (ψ₁ s) (ψ₂ s)
  rw [hfun]
  exact hzero ▸ hinner

/-- Stationary physical inner-product conservation when the Dyson avatar $\Omega H \Omega^{-1}$
is self-adjoint and $\Theta = \Omega^* \Omega$. -/
theorem hasDerivAt_dysonDoubleBra_eq_zero_of_isSelfAdjoint_avatar (Ω : E ≃L[ℂ] E)
    {H : E →L[ℂ] E} (hsa : IsSelfAdjoint ((Ω : E →L[ℂ] E) ∘L H ∘L (Ω.symm : E →L[ℂ] E)))
    {ψ₁ ψ₂ : ℝ → E} {ψ₁' ψ₂' : E} {t : ℝ}
    (h₁ : HasDerivAt ψ₁ ψ₁' t) (h₂ : HasDerivAt ψ₂ ψ₂' t)
    (heq₁ : Complex.I • ψ₁' = H (ψ₁ t)) (heq₂ : Complex.I • ψ₂' = H (ψ₂ t)) :
    HasDerivAt
      (fun s ↦ ContinuousLinearMap.dysonDoubleBra
        (ContinuousLinearMap.dysonMetric Ω) (ψ₁ s) (ψ₂ s)) 0 t := by
  have hint : ContinuousLinearMap.adjoint H ∘L ContinuousLinearMap.dysonMetric Ω =
      ContinuousLinearMap.dysonMetric Ω ∘L H := by
    rw [ContinuousLinearMap.dysonMetric_def, ← InnerProductSpace.dysonMetric_def]
    exact (isSelfAdjoint_dysonAvatar_clm_iff Ω H).mp hsa
  exact hasDerivAt_dysonDoubleBra_eq_zero_of_intertwine hint h₁ h₂ heq₁ heq₂

/-- Global unitarity under stationary quasi-Hermitian evolution: if $\psi_1, \psi_2$ solve
$\mathrm{i}\partial_t \psi_j = H \psi_j$ on $\mathbb{R}$ and $H^* \Theta = \Theta H$, then
$\langle \psi_1(t), \Theta \psi_2(t) \rangle$ is constant in time. -/
theorem dysonDoubleBra_eq_of_schrodinger {H Θ : E →L[ℂ] E}
    (hint : ContinuousLinearMap.adjoint H ∘L Θ = Θ ∘L H) {ψ₁ ψ₂ ψ₁' ψ₂' : ℝ → E}
    (h₁ : ∀ s, HasDerivAt ψ₁ (ψ₁' s) s) (h₂ : ∀ s, HasDerivAt ψ₂ (ψ₂' s) s)
    (heq₁ : ∀ s, Complex.I • ψ₁' s = H (ψ₁ s))
    (heq₂ : ∀ s, Complex.I • ψ₂' s = H (ψ₂ s)) (t₁ t₂ : ℝ) :
    ContinuousLinearMap.dysonDoubleBra Θ (ψ₁ t₁) (ψ₂ t₁) =
      ContinuousLinearMap.dysonDoubleBra Θ (ψ₁ t₂) (ψ₂ t₂) :=
  ContinuousLinearMap.dysonDoubleBra_stationary_const hint isOpen_univ isPreconnected_univ
    (fun s _ ↦ (h₁ s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (h₂ s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ by rw [(h₁ s).deriv, heq₁ s]) (fun s _ ↦ by rw [(h₂ s).deriv, heq₂ s])
    (Set.mem_univ t₁) (Set.mem_univ t₂)

/-- Local unitarity on a convex interval: if $\psi_1, \psi_2$ solve the stationary
quasi-Hermitian Schrödinger equation on $s \subseteq \mathbb{R}$, then
$\langle \psi_1(t), \Theta \psi_2(t) \rangle$ is constant on $s$. -/
theorem dysonDoubleBra_eqOn_of_convex_schrodinger {H Θ : E →L[ℂ] E}
    (hint : ContinuousLinearMap.adjoint H ∘L Θ = Θ ∘L H)
    {s : Set ℝ} (hs : Convex ℝ s) {ψ₁ ψ₂ ψ₁' ψ₂' : ℝ → E}
    (h₁ : ∀ t ∈ s, HasDerivAt ψ₁ (ψ₁' t) t) (h₂ : ∀ t ∈ s, HasDerivAt ψ₂ (ψ₂' t) t)
    (heq₁ : ∀ t ∈ s, Complex.I • ψ₁' t = H (ψ₁ t))
    (heq₂ : ∀ t ∈ s, Complex.I • ψ₂' t = H (ψ₂ t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ContinuousLinearMap.dysonDoubleBra Θ (ψ₁ t₁) (ψ₂ t₁) =
      ContinuousLinearMap.dysonDoubleBra Θ (ψ₁ t₂) (ψ₂ t₂) := by
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f' := fun _ ↦ (0 : ℂ))
    (fun t ht ↦ (hasDerivAt_dysonDoubleBra_eq_zero_of_intertwine hint (h₁ t ht) (h₂ t ht)
      (heq₁ t ht) (heq₂ t ht)).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₁ ht₂
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

end StationaryHilbert

section StationaryMatrix
variable {n : Type*} [Fintype n]

/-- Finite-dimensional matrix conservation law for stationary Schrödinger evolution: if
$H^* \Theta = \Theta H$ and $\mathrm{i}\partial_t \psi_j = H \psi_j$, then
$\psi_1(t)^* \Theta \psi_2(t)$ has zero time derivative. -/
theorem hasDerivAt_dotProduct_mulVec_eq_zero {H Θ : Matrix n n ℂ}
    (hint : Hᴴ * Θ = Θ * H) {ψ₁ ψ₂ : ℝ → (n → ℂ)} {ψ₁' ψ₂' : n → ℂ} {t : ℝ}
    (h₁ : HasDerivAt ψ₁ ψ₁' t) (h₂ : HasDerivAt ψ₂ ψ₂' t)
    (heq₁ : Complex.I • ψ₁' = H *ᵥ ψ₁ t) (heq₂ : Complex.I • ψ₂' = H *ᵥ ψ₂ t) :
    HasDerivAt (fun s ↦ star (ψ₁ s) ⬝ᵥ (Θ *ᵥ ψ₂ s)) 0 t := by
  have hc₁ : ∀ i : n, HasDerivAt (fun s ↦ star (ψ₁ s i)) (star (ψ₁' i)) t := fun i ↦
    ((hasDerivAt_pi.mp h₁) i).star
  have hc₂ : ∀ i : n, HasDerivAt (fun s ↦ (Θ *ᵥ ψ₂ s) i) ((Θ *ᵥ ψ₂') i) t := fun i ↦ by
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp h₂) j).const_mul (Θ i j)
  have hsum : HasDerivAt (fun s ↦ ∑ i : n, star (ψ₁ s i) * (Θ *ᵥ ψ₂ s) i)
      (∑ i : n, (star (ψ₁' i) * (Θ *ᵥ ψ₂ t) i + star (ψ₁ t i) * (Θ *ᵥ ψ₂') i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hc₁ i).mul (hc₂ i)
  have hψ₁' : ψ₁' = (-Complex.I) • (H *ᵥ ψ₁ t) := by
    simpa [smul_smul] using congrArg (fun v : n → ℂ ↦ (-Complex.I) • v) heq₁
  have hψ₂' : ψ₂' = (-Complex.I) • (H *ᵥ ψ₂ t) := by
    simpa [smul_smul] using congrArg (fun v : n → ℂ ↦ (-Complex.I) • v) heq₂
  have hzero : ∑ i : n, (star (ψ₁' i) * (Θ *ᵥ ψ₂ t) i +
      star (ψ₁ t i) * (Θ *ᵥ ψ₂') i) = 0 := by
    have hsep : ∑ i : n, (star (ψ₁' i) * (Θ *ᵥ ψ₂ t) i + star (ψ₁ t i) * (Θ *ᵥ ψ₂') i) =
        star ψ₁' ⬝ᵥ (Θ *ᵥ ψ₂ t) + star (ψ₁ t) ⬝ᵥ (Θ *ᵥ ψ₂') := by
      simp [dotProduct, Finset.sum_add_distrib]
    rw [hsep, hψ₁', hψ₂', star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have hstar : star (-Complex.I) = Complex.I := by simp
    have hinter : star (H *ᵥ ψ₁ t) ⬝ᵥ (Θ *ᵥ ψ₂ t) = star (ψ₁ t) ⬝ᵥ (Θ *ᵥ (H *ᵥ ψ₂ t)) := by
      calc star (H *ᵥ ψ₁ t) ⬝ᵥ (Θ *ᵥ ψ₂ t)
          = (star (ψ₁ t) ᵥ* Hᴴ) ⬝ᵥ (Θ *ᵥ ψ₂ t) := by rw [Matrix.star_mulVec]
        _ = star (ψ₁ t) ⬝ᵥ (Hᴴ *ᵥ (Θ *ᵥ ψ₂ t)) :=
            (Matrix.dotProduct_mulVec (star (ψ₁ t)) Hᴴ (Θ *ᵥ ψ₂ t)).symm
        _ = star (ψ₁ t) ⬝ᵥ ((Hᴴ * Θ) *ᵥ ψ₂ t) := by rw [mulVec_mulVec]
        _ = star (ψ₁ t) ⬝ᵥ ((Θ * H) *ᵥ ψ₂ t) := by rw [hint]
        _ = star (ψ₁ t) ⬝ᵥ (Θ *ᵥ (H *ᵥ ψ₂ t)) := by rw [← mulVec_mulVec]
    rw [hstar, hinter]; ring
  rw [← hzero]
  simpa only [dotProduct, Pi.star_apply] using hsum

/-- Global matrix conservation of the amended inner product under stationary Schrödinger
evolution on $\mathbb{R}$. -/
theorem dotProduct_mulVec_eq_of_schrodinger {H Θ : Matrix n n ℂ} (hint : Hᴴ * Θ = Θ * H)
    {ψ₁ ψ₂ ψ₁' ψ₂' : ℝ → (n → ℂ)}
    (h₁ : ∀ s, HasDerivAt ψ₁ (ψ₁' s) s) (h₂ : ∀ s, HasDerivAt ψ₂ (ψ₂' s) s)
    (heq₁ : ∀ s, Complex.I • ψ₁' s = H *ᵥ ψ₁ s)
    (heq₂ : ∀ s, Complex.I • ψ₂' s = H *ᵥ ψ₂ s) (t₁ t₂ : ℝ) :
    star (ψ₁ t₁) ⬝ᵥ (Θ *ᵥ ψ₂ t₁) = star (ψ₁ t₂) ⬝ᵥ (Θ *ᵥ ψ₂ t₂) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ star (ψ₁ u) ⬝ᵥ (Θ *ᵥ ψ₂ u)) 0 s :=
    fun s ↦ hasDerivAt_dotProduct_mulVec_eq_zero hint (h₁ s) (h₂ s) (heq₁ s) (heq₂ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t₁ t₂

end StationaryMatrix

/-! ### Part 2: Non-Stationary Matrix NIP Evolution and Quantum Coriolis Force -/

section MatrixNIPDefs
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The quantum Coriolis force $\Sigma(t) = \mathrm{i} \Omega^{-1}(t) \partial_t \Omega(t)$
generated by a Dyson map $\Omega(t)$ with derivative $\Omega'$. On `EuclideanSpace ℂ n`,
`Matrix.isQuasiHermitianWith_iff_toEuclideanLin` bridges matrix quasi-Hermiticity to
`PaperLib.LinearAlgebra.DysonDynamics.Nonstationary`. -/
noncomputable def coriolisForce (Ω Ω' : Matrix n n ℂ) : Matrix n n ℂ :=
  Complex.I • (Ω⁻¹ * Ω')

/-- Definitional expansion of `coriolisForce`. -/
theorem coriolisForce_def (Ω Ω' : Matrix n n ℂ) :
    coriolisForce Ω Ω' = Complex.I • (Ω⁻¹ * Ω') := by rfl

/-- Entrywise evaluation of `coriolisForce`. -/
@[simp, grind =]
theorem coriolisForce_apply (Ω Ω' : Matrix n n ℂ) (i j : n) :
    coriolisForce Ω Ω' i j = Complex.I * ∑ k : n, Ω⁻¹ i k * Ω' k j := by
  rw [coriolisForce_def, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

/-- The non-stationary Schrödinger evolution generator $G(t) = H(t) - \Sigma(t)$ in the
non-Hermitian interaction picture (NIP). -/
noncomputable def schrodingerGenerator (H Ω Ω' : Matrix n n ℂ) : Matrix n n ℂ :=
  H - coriolisForce Ω Ω'

/-- Definitional expansion of `schrodingerGenerator`. -/
theorem schrodingerGenerator_def (H Ω Ω' : Matrix n n ℂ) :
    schrodingerGenerator H Ω Ω' = H - coriolisForce Ω Ω' := by rfl

/-- Entrywise evaluation of `schrodingerGenerator`. -/
@[simp, grind =]
theorem schrodingerGenerator_apply (H Ω Ω' : Matrix n n ℂ) (i j : n) :
    schrodingerGenerator H Ω Ω' i j = H i j - coriolisForce Ω Ω' i j := by rfl

end MatrixNIPDefs

section MatrixNIP
variable {n : Type*} [Fintype n]

/-- Product rule for $\varphi(s) = \Omega(s) \psi(s)$ given entrywise derivative $\Omega'$ of
$\Omega$ and coordinatewise derivative $\psi'$ of $\psi$ at $t$. -/
theorem hasDerivAt_mulVec_dyson {Ω : ℝ → Matrix n n ℂ} {Ω' : Matrix n n ℂ}
    {ψ : ℝ → (n → ℂ)} {ψ' : n → ℂ} {t : ℝ}
    (hΩ : ∀ i j : n, HasDerivAt (fun s ↦ Ω s i j) (Ω' i j) t)
    (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ Ω s *ᵥ ψ s) (Ω' *ᵥ ψ t + Ω t *ᵥ ψ') t := by
  rw [hasDerivAt_pi]
  intro i
  have hψi := hasDerivAt_pi.mp hψ
  have hsum : HasDerivAt (fun s ↦ ∑ j : n, Ω s i j * ψ s j)
      (∑ j : n, (Ω' i j * ψ t j + Ω t i j * ψ' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hΩ i j).mul (hψi j)
  have hval : (∑ j : n, (Ω' i j * ψ t j + Ω t i j * ψ' j)) =
      (Ω' *ᵥ ψ t + Ω t *ᵥ ψ') i := by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rwa [hval] at hsum

/-- Entrywise derivative of the time-dependent Dyson metric $\Theta(s) = \Omega(s)^* \Omega(s)$:
$\partial_t \Theta = (\partial_t \Omega)^* \Omega + \Omega^* (\partial_t \Omega)$. -/
theorem hasDerivAt_dysonMetric {Ω : ℝ → Matrix n n ℂ} {Ω' : Matrix n n ℂ} {t : ℝ}
    (hΩ : ∀ i j : n, HasDerivAt (fun s ↦ Ω s i j) (Ω' i j) t) (i j : n) :
    HasDerivAt (fun s ↦ dysonMetric (Ω s) i j) ((Ω'ᴴ * Ω t + (Ω t)ᴴ * Ω') i j) t := by
  have hfun : (fun s ↦ dysonMetric (Ω s) i j) =
      fun s ↦ ∑ k : n, star (Ω s k i) * Ω s k j :=
    funext fun s ↦ dysonMetric_apply (Ω s) i j
  rw [hfun]
  have hsum : HasDerivAt (fun s ↦ ∑ k : n, star (Ω s k i) * Ω s k j)
      (∑ k : n, (star (Ω' k i) * Ω t k j + star (Ω t k i) * Ω' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hΩ k i).star.mul (hΩ k j)
  have hval : (∑ k : n, (star (Ω' k i) * Ω t k j + star (Ω t k i) * Ω' k j)) =
      (Ω'ᴴ * Ω t + (Ω t)ᴴ * Ω') i j := by
    simp [Matrix.mul_apply, conjTranspose_apply, Finset.sum_add_distrib]
  rwa [hval] at hsum

variable [DecidableEq n]

/-- Algebraic NIP equivalence at time $t$: $\mathrm{i} (\Omega' \psi + \Omega \psi') =
\mathfrak{h} (\Omega \psi)$ is equivalent to $\mathrm{i} \psi' = G \psi = (H - \Sigma)\psi$. -/
theorem nip_schrodinger_iff_dysonAvatar {H Ω Ω' : Matrix n n ℂ} (hΩ : IsUnit Ω)
    (ψ₀ ψ' : n → ℂ) :
    Complex.I • (Ω' *ᵥ ψ₀ + Ω *ᵥ ψ') = dysonAvatar Ω H *ᵥ (Ω *ᵥ ψ₀) ↔
      Complex.I • ψ' = schrodingerGenerator H Ω Ω' *ᵥ ψ₀ := by
  have hdet : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ
  have hlinv : Ω⁻¹ * Ω = 1 := nonsing_inv_mul Ω hdet
  have hrinv : Ω * Ω⁻¹ = 1 := mul_nonsing_inv Ω hdet
  have hav : dysonAvatar Ω H *ᵥ (Ω *ᵥ ψ₀) = Ω *ᵥ (H *ᵥ ψ₀) := by
    rw [dysonAvatar_def, mulVec_mulVec, Matrix.mul_assoc (Ω * H) Ω⁻¹ Ω, hlinv,
      Matrix.mul_one, ← mulVec_mulVec]
  rw [hav]
  constructor
  · intro h
    have hmul := congrArg (Ω⁻¹ *ᵥ ·) h
    simp only [mulVec_smul, mulVec_add, mulVec_mulVec, hlinv, one_mulVec] at hmul
    rw [← Matrix.mul_assoc Ω⁻¹ Ω H, hlinv, Matrix.one_mul, smul_add] at hmul
    have hsub : Complex.I • ψ' = H *ᵥ ψ₀ - Complex.I • ((Ω⁻¹ * Ω') *ᵥ ψ₀) := by
      rw [← hmul]; abel
    rw [hsub, schrodingerGenerator_def, sub_mulVec, coriolisForce_def, smul_mulVec]
  · intro h
    rw [schrodingerGenerator_def, sub_mulVec, coriolisForce_def, smul_mulVec] at h
    have hadd : Complex.I • ψ' + Complex.I • ((Ω⁻¹ * Ω') *ᵥ ψ₀) = H *ᵥ ψ₀ := by
      rw [h]; abel
    have hmul := congrArg (Ω *ᵥ ·) hadd
    simp only [mulVec_add, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc Ω Ω⁻¹ Ω', hrinv,
      Matrix.one_mul] at hmul
    rw [add_comm, ← mulVec_mulVec] at hmul
    simpa only [smul_add] using hmul

/-- Non-stationary interaction picture (NIP) evolution theorem: for
$\varphi(s) = \Omega(s)\psi(s)$ with $\Omega$ differentiable and invertible at $t$, $\varphi$
has derivative $\Omega'\psi(t) + \Omega(t)\psi'$ and solves
$\mathrm{i}\varphi' = \mathfrak{h}(t)\varphi(t)$ iff $\mathrm{i}\psi' = G(t)\psi(t)$. -/
theorem nip_evolution_equivalence {H : Matrix n n ℂ} {Ω : ℝ → Matrix n n ℂ}
    {Ω' : Matrix n n ℂ} {ψ : ℝ → (n → ℂ)} {ψ' : n → ℂ} {t : ℝ}
    (hΩ : ∀ i j : n, HasDerivAt (fun s ↦ Ω s i j) (Ω' i j) t) (hΩu : IsUnit (Ω t))
    (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ Ω s *ᵥ ψ s) (Ω' *ᵥ ψ t + Ω t *ᵥ ψ') t ∧
      (Complex.I • (Ω' *ᵥ ψ t + Ω t *ᵥ ψ') = dysonAvatar (Ω t) H *ᵥ (Ω t *ᵥ ψ t) ↔
        Complex.I • ψ' = schrodingerGenerator H (Ω t) Ω' *ᵥ ψ t) :=
  ⟨hasDerivAt_mulVec_dyson hΩ hψ, nip_schrodinger_iff_dysonAvatar hΩu (ψ t) ψ'⟩

/-- Algebraic metric-derivative intertwining law for $G = H - \Sigma$ with
$\Theta = \Omega^* \Omega$: if $H^* \Theta = \Theta H$, then
$\mathrm{i}(G^* \Theta - \Theta G) = -(\Omega'^* \Omega + \Omega^* \Omega')$. -/
theorem schrodingerGenerator_metric_intertwine {H Ω Ω' : Matrix n n ℂ} (hΩ : IsUnit Ω)
    (hint : Hᴴ * dysonMetric Ω = dysonMetric Ω * H) :
    Complex.I • ((schrodingerGenerator H Ω Ω')ᴴ * dysonMetric Ω -
        dysonMetric Ω * schrodingerGenerator H Ω Ω') =
      -(Ω'ᴴ * Ω + Ωᴴ * Ω') := by
  have hdet : IsUnit Ω.det := (isUnit_iff_isUnit_det Ω).mp hΩ
  have hmul : Ω * Ω⁻¹ = 1 := mul_nonsing_inv Ω hdet
  have hmulH : Ωᴴ⁻¹ * Ωᴴ = 1 := by
    rw [← conjTranspose_nonsing_inv, ← conjTranspose_mul, mul_nonsing_inv Ω hdet,
      conjTranspose_one]
  have hΘCor : dysonMetric Ω * coriolisForce Ω Ω' = Complex.I • (Ωᴴ * Ω') := by
    rw [dysonMetric_def, coriolisForce_def, Matrix.mul_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Ω Ω⁻¹ Ω', hmul, Matrix.one_mul]
  have hCorΘ : (coriolisForce Ω Ω')ᴴ * dysonMetric Ω = -(Complex.I • (Ω'ᴴ * Ω)) := by
    rw [coriolisForce_def, conjTranspose_smul, RCLike.star_def, Complex.conj_I,
      conjTranspose_mul, conjTranspose_nonsing_inv, dysonMetric_def, smul_mul, neg_smul]
    apply congrArg (fun M : Matrix n n ℂ ↦ -(Complex.I • M))
    calc (Ω'ᴴ * Ωᴴ⁻¹) * (Ωᴴ * Ω) = Ω'ᴴ * ((Ωᴴ⁻¹ * Ωᴴ) * Ω) := by simp only [Matrix.mul_assoc]
      _ = Ω'ᴴ * Ω := by rw [hmulH, Matrix.one_mul]
  rw [schrodingerGenerator_def, conjTranspose_sub, sub_mul, mul_sub, hint, hΘCor, hCorΘ]
  have hdiff : (dysonMetric Ω * H - -(Complex.I • (Ω'ᴴ * Ω))) -
      (dysonMetric Ω * H - Complex.I • (Ωᴴ * Ω')) = Complex.I • (Ω'ᴴ * Ω + Ωᴴ * Ω') := by
    rw [smul_add]; abel
  rw [hdiff, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Unitary conservation of the time-dependent physical inner product under
$\mathrm{i}\partial_t \psi_j = G(t)\psi_j$: if $H^* \Theta(t) = \Theta(t) H$, then
$\partial_t \langle \psi_1(t), \Theta(t) \psi_2(t) \rangle = 0$. -/
theorem hasDerivAt_dotProduct_dysonMetric_eq_zero {H : Matrix n n ℂ} {Ω : ℝ → Matrix n n ℂ}
    {Ω' : Matrix n n ℂ} {ψ₁ ψ₂ : ℝ → (n → ℂ)} {ψ₁' ψ₂' : n → ℂ} {t : ℝ}
    (hΩ : ∀ i j : n, HasDerivAt (fun s ↦ Ω s i j) (Ω' i j) t) (hΩu : IsUnit (Ω t))
    (hint : Hᴴ * dysonMetric (Ω t) = dysonMetric (Ω t) * H)
    (hψ₁ : HasDerivAt ψ₁ ψ₁' t) (hψ₂ : HasDerivAt ψ₂ ψ₂' t)
    (heq₁ : Complex.I • ψ₁' = schrodingerGenerator H (Ω t) Ω' *ᵥ ψ₁ t)
    (heq₂ : Complex.I • ψ₂' = schrodingerGenerator H (Ω t) Ω' *ᵥ ψ₂ t) :
    HasDerivAt (fun s ↦ star (ψ₁ s) ⬝ᵥ (dysonMetric (Ω s) *ᵥ ψ₂ s)) 0 t := by
  let φ₁ : ℝ → (n → ℂ) := fun s ↦ Ω s *ᵥ ψ₁ s
  let φ₂ : ℝ → (n → ℂ) := fun s ↦ Ω s *ᵥ ψ₂ s
  have hherm := (isHermitian_dysonAvatar_iff_conjTranspose_mul_eq hΩu).mpr hint
  have hint1 : (dysonAvatar (Ω t) H)ᴴ * 1 = 1 * dysonAvatar (Ω t) H := by
    rw [hherm.eq, Matrix.mul_one, Matrix.one_mul]
  have hderiv := hasDerivAt_dotProduct_mulVec_eq_zero hint1
    (hasDerivAt_mulVec_dyson hΩ hψ₁) (hasDerivAt_mulVec_dyson hΩ hψ₂)
    ((nip_schrodinger_iff_dysonAvatar hΩu (ψ₁ t) ψ₁').mpr heq₁)
    ((nip_schrodinger_iff_dysonAvatar hΩu (ψ₂ t) ψ₂').mpr heq₂)
  have hfun : (fun s ↦ star (ψ₁ s) ⬝ᵥ (dysonMetric (Ω s) *ᵥ ψ₂ s)) =
      fun s ↦ star (φ₁ s) ⬝ᵥ ((1 : Matrix n n ℂ) *ᵥ φ₂ s) := by
    funext s
    rw [one_mulVec, dysonMetric_def, ← mulVec_mulVec, dotProduct_mulVec, ← Matrix.star_mulVec]
  rwa [hfun]

/-- Non-stationary conservation law restated in terms of `IsQuasiHermitianWith`. -/
theorem hasDerivAt_dotProduct_dysonMetric_eq_zero_of_isQuasiHermitianWith {H : Matrix n n ℂ}
    {Ω : ℝ → Matrix n n ℂ} {Ω' : Matrix n n ℂ} {ψ₁ ψ₂ : ℝ → (n → ℂ)} {ψ₁' ψ₂' : n → ℂ}
    {t : ℝ} (hΩ : ∀ i j : n, HasDerivAt (fun s ↦ Ω s i j) (Ω' i j) t) (hΩu : IsUnit (Ω t))
    (hqh : H.IsQuasiHermitianWith (dysonMetric (Ω t)))
    (hψ₁ : HasDerivAt ψ₁ ψ₁' t) (hψ₂ : HasDerivAt ψ₂ ψ₂' t)
    (heq₁ : Complex.I • ψ₁' = schrodingerGenerator H (Ω t) Ω' *ᵥ ψ₁ t)
    (heq₂ : Complex.I • ψ₂' = schrodingerGenerator H (Ω t) Ω' *ᵥ ψ₂ t) :
    HasDerivAt (fun s ↦ star (ψ₁ s) ⬝ᵥ (dysonMetric (Ω s) *ᵥ ψ₂ s)) 0 t :=
  hasDerivAt_dotProduct_dysonMetric_eq_zero hΩ hΩu hqh.conjTranspose_mul_eq hψ₁ hψ₂ heq₁ heq₂

/-- Global non-stationary unitarity on $\mathbb{R}$ for time-dependent Hamiltonians $H(s)$
and Dyson maps $\Omega(s)$: $\langle \psi_1(t), \Theta(t) \psi_2(t) \rangle$ is constant. -/
theorem dotProduct_dysonMetric_eq_of_nip_schrodinger {H Ω Ω' : ℝ → Matrix n n ℂ}
    {ψ₁ ψ₂ ψ₁' ψ₂' : ℝ → (n → ℂ)}
    (hΩ : ∀ s i j, HasDerivAt (fun u ↦ Ω u i j) (Ω' s i j) s) (hΩu : ∀ s, IsUnit (Ω s))
    (hint : ∀ s, (H s)ᴴ * dysonMetric (Ω s) = dysonMetric (Ω s) * H s)
    (hψ₁ : ∀ s, HasDerivAt ψ₁ (ψ₁' s) s) (hψ₂ : ∀ s, HasDerivAt ψ₂ (ψ₂' s) s)
    (heq₁ : ∀ s, Complex.I • ψ₁' s = schrodingerGenerator (H s) (Ω s) (Ω' s) *ᵥ ψ₁ s)
    (heq₂ : ∀ s, Complex.I • ψ₂' s = schrodingerGenerator (H s) (Ω s) (Ω' s) *ᵥ ψ₂ s)
    (t₁ t₂ : ℝ) :
    star (ψ₁ t₁) ⬝ᵥ (dysonMetric (Ω t₁) *ᵥ ψ₂ t₁) =
      star (ψ₁ t₂) ⬝ᵥ (dysonMetric (Ω t₂) *ᵥ ψ₂ t₂) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ star (ψ₁ u) ⬝ᵥ (dysonMetric (Ω u) *ᵥ ψ₂ u)) 0 s :=
    fun s ↦ hasDerivAt_dotProduct_dysonMetric_eq_zero (hΩ s) (hΩu s) (hint s)
      (hψ₁ s) (hψ₂ s) (heq₁ s) (heq₂ s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t₁ t₂

end MatrixNIP

/-! ### Part 3: Bounded Hilbert-Space NIP Evolution -/

section HilbertNIP
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Bounded-operator non-stationary interaction picture (NIP) equivalence: on open
$I \subseteq \mathbb{R}$, $|\psi^{(SP)}\rangle$ solves $\mathrm{i}\partial_t
|\psi^{(SP)}(t)\rangle = \mathfrak{h}(t)|\psi^{(SP)}(t)\rangle$ iff
$|\psi(t)\rangle = \Omega^{-1}(t)|\psi^{(SP)}(t)\rangle$ solves $\mathrm{i}\partial_t
|\psi(t)\rangle = G(t)|\psi(t)\rangle$ with $G(t)$ = `ContinuousLinearMap.dysonGenerator`. -/
theorem clm_nip_evolution_equivalence {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (E ≃L[ℂ] F)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : E →L[ℂ] F)) I)
    (h : ℝ → (F →L[ℂ] F)) {ψSP : ℝ → F} (hψ : DifferentiableOn ℝ ψSP I) :
    (∀ t ∈ I, Complex.I • deriv ψSP t = h t (ψSP t)) ↔
      (∀ t ∈ I, Complex.I • deriv (fun s ↦ (Ω s).symm (ψSP s)) t =
        ContinuousLinearMap.dysonGenerator Ω h t ((Ω t).symm (ψSP t))) :=
  ContinuousLinearMap.nonstationary_schrodinger_ket_iff hI hΩ h hψ

/-- Bounded-operator metric-derivative intertwining law for the evolution generator
$G(t) = H(t) - \Sigma(t)$ with $\Theta(t) = \Omega^*(t)\Omega(t)$: when $\mathfrak{h}(t)$ is
self-adjoint, $G^*(t)\Theta(t) - \Theta(t)G(t) = \mathrm{i}\dot{\Theta}(t)$. -/
theorem clm_dysonGenerator_metric_intertwining {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (E ≃L[ℂ] F)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : E →L[ℂ] F)) I)
    {h : ℝ → (F →L[ℂ] F)} {t : ℝ} (ht : t ∈ I) (hh : IsSelfAdjoint (h t)) :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.dysonGenerator Ω h t) ∘L
        ContinuousLinearMap.dysonMetric (Ω t) -
      ContinuousLinearMap.dysonMetric (Ω t) ∘L ContinuousLinearMap.dysonGenerator Ω h t =
      Complex.I • deriv (fun s ↦ ContinuousLinearMap.dysonMetric (Ω s)) t :=
  ContinuousLinearMap.dysonGenerator_metric_intertwining hI hΩ ht hh

/-- Pointwise derivative conservation of the time-dependent physical inner product under bounded
Hilbert-space NIP evolution on open $I \subseteq \mathbb{R}$. -/
theorem hasDerivAt_dysonDoubleBra_dysonMetric_eq_zero {I : Set ℝ} (hI : IsOpen I)
    {Ω : ℝ → (E ≃L[ℂ] F)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : E →L[ℂ] F)) I)
    {h : ℝ → (F →L[ℂ] F)} (hh : ∀ s ∈ I, IsSelfAdjoint (h s))
    {φ ψ : ℝ → E} (hφ : DifferentiableOn ℝ φ I) (hψ : DifferentiableOn ℝ ψ I)
    (hφ_eq : ∀ s ∈ I, Complex.I • deriv φ s = ContinuousLinearMap.dysonGenerator Ω h s (φ s))
    (hψ_eq : ∀ s ∈ I, Complex.I • deriv ψ s = ContinuousLinearMap.dysonGenerator Ω h s (ψ s))
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦
      ContinuousLinearMap.dysonDoubleBra (ContinuousLinearMap.dysonMetric (Ω s)) (φ s) (ψ s))
      0 t := by
  have hderiv : deriv (fun s ↦ ContinuousLinearMap.dysonDoubleBra
      (ContinuousLinearMap.dysonMetric (Ω s)) (φ s) (ψ s)) t = 0 :=
    ContinuousLinearMap.dysonDoubleBra_nonstationary_deriv_eq_zero hI
      (ContinuousLinearMap.differentiableOn_dysonMetric hΩ)
      (fun s hs ↦ ContinuousLinearMap.dysonGenerator_metric_intertwining hI hΩ hs (hh s hs))
      hφ hψ hφ_eq hψ_eq ht
  let rest := (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hΘt := (ContinuousLinearMap.differentiableOn_dysonMetric hΩ t ht).differentiableAt
    (hI.mem_nhds ht)
  have hdiff : DifferentiableAt ℝ (fun s ↦ ContinuousLinearMap.dysonDoubleBra
      (ContinuousLinearMap.dysonMetric (Ω s)) (φ s) (ψ s)) t := by
    have hfun : (fun s ↦ ContinuousLinearMap.dysonDoubleBra
          (ContinuousLinearMap.dysonMetric (Ω s)) (φ s) (ψ s)) =
        fun s ↦ inner ℂ (φ s) (((rest ∘ fun s ↦ ContinuousLinearMap.dysonMetric (Ω s)) s)
          (ψ s)) :=
      funext fun s ↦ ContinuousLinearMap.dysonDoubleBra_apply _ _ _
    rw [hfun]
    exact ((hφ t ht).differentiableAt (hI.mem_nhds ht)).inner ℂ
      ((rest.differentiableAt.comp t hΘt).clm_apply
        ((hψ t ht).differentiableAt (hI.mem_nhds ht)))
  exact hderiv ▸ hdiff.hasDerivAt

/-- Non-stationary physical inner-product conservation on a connected open set
$I \subseteq \mathbb{R}$ for solutions $|\phi^{(SP)}\rangle, |\psi^{(SP)}\rangle$ to the
self-adjoint reference Schrödinger equation. -/
theorem dysonDoubleBra_dysonGenerator_const {I : Set ℝ} (hI : IsOpen I)
    (hIconn : IsPreconnected I)
    {Ω : ℝ → (E ≃L[ℂ] F)} (hΩ : DifferentiableOn ℝ (fun s ↦ (Ω s : E →L[ℂ] F)) I)
    {h : ℝ → (F →L[ℂ] F)} (hh : ∀ t ∈ I, IsSelfAdjoint (h t))
    {φSP ψSP : ℝ → F} (hφ : DifferentiableOn ℝ φSP I) (hψ : DifferentiableOn ℝ ψSP I)
    (hφ_eq : ∀ t ∈ I, Complex.I • deriv φSP t = h t (φSP t))
    (hψ_eq : ∀ t ∈ I, Complex.I • deriv ψSP t = h t (ψSP t))
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    ContinuousLinearMap.dysonDoubleBra (ContinuousLinearMap.dysonMetric (Ω t))
        ((Ω t).symm (φSP t)) ((Ω t).symm (ψSP t)) =
      ContinuousLinearMap.dysonDoubleBra (ContinuousLinearMap.dysonMetric (Ω t₀))
        ((Ω t₀).symm (φSP t₀)) ((Ω t₀).symm (ψSP t₀)) ∧
      ContinuousLinearMap.dysonDoubleBra (ContinuousLinearMap.dysonMetric (Ω t))
          ((Ω t).symm (φSP t)) ((Ω t).symm (ψSP t)) =
        inner ℂ (φSP t) (ψSP t) :=
  ContinuousLinearMap.dysonDoubleBra_dysonGenerator_const hI hIconn hΩ hh hφ hψ hφ_eq hψ_eq ht
    ht₀

end HilbertNIP

/-! ### Part 4: Non-Real and Non-Conjugate-Symmetric Spectrum Witness -/

section SpectrumWitness

/-- Explicit $2 \times 2$ time-dependent Dyson map $\Omega(s) = \mathrm{diag}(e^s, 1)$. -/
noncomputable def witnessOmega (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (Real.exp s : ℂ) else if i = 1 ∧ j = 1 then 1 else 0

/-- Definitional expansion of `witnessOmega`. -/
theorem witnessOmega_def (s : ℝ) : witnessOmega s = Matrix.of (fun i j ↦
    if i = 0 ∧ j = 0 then (Real.exp s : ℂ) else if i = 1 ∧ j = 1 then 1 else 0) := by rfl

/-- Entrywise evaluation of `witnessOmega`. -/
@[simp, grind =]
theorem witnessOmega_apply (s : ℝ) (i j : Fin 2) : witnessOmega s i j =
    if i = 0 ∧ j = 0 then (Real.exp s : ℂ) else if i = 1 ∧ j = 1 then 1 else 0 := by rfl

/-- Derivative $\Omega'(0) = \mathrm{diag}(1, 0)$ of `witnessOmega` at $s = 0$. -/
def witnessOmegaDeriv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional expansion of `witnessOmegaDeriv`. -/
theorem witnessOmegaDeriv_def :
    witnessOmegaDeriv = Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0) := by rfl

/-- Entrywise evaluation of `witnessOmegaDeriv`. -/
@[simp, grind =]
theorem witnessOmegaDeriv_apply (i j : Fin 2) :
    witnessOmegaDeriv i j = if i = 0 ∧ j = 0 then (1 : ℂ) else 0 := by rfl

/-- Explicit $2 \times 2$ Hamiltonian $H = \mathrm{diag}(1, 3)$ for the spectrum witness. -/
def witnessH : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 3 else 0

/-- Definitional expansion of `witnessH`. -/
theorem witnessH_def : witnessH = Matrix.of (fun i j ↦
    if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then 3 else 0) := by rfl

/-- Entrywise evaluation of `witnessH`. -/
@[simp, grind =]
theorem witnessH_apply (i j : Fin 2) : witnessH i j =
    if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then 3 else 0 := by rfl

/-- `witnessOmega s` is invertible for every $s \in \mathbb{R}$. -/
theorem isUnit_witnessOmega (s : ℝ) : IsUnit (witnessOmega s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [witnessOmega_apply]

/-- At $s = 0$, `witnessOmega 0 = 1`. -/
theorem witnessOmega_zero : witnessOmega 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessOmega_apply]

/-- `witnessOmega` has entrywise derivative `witnessOmegaDeriv` at $t = 0$. -/
theorem hasDerivAt_witnessOmega_zero (i j : Fin 2) :
    HasDerivAt (fun s ↦ witnessOmega s i j) (witnessOmegaDeriv i j) 0 := by
  fin_cases i <;> fin_cases j
  · simpa [witnessOmega_apply, witnessOmegaDeriv_apply] using (Real.hasDerivAt_exp 0).ofReal_comp
  all_goals simpa [witnessOmega_apply, witnessOmegaDeriv_apply] using hasDerivAt_const 0 _

/-- `witnessH` is Hermitian and quasi-Hermitian with respect to `dysonMetric (witnessOmega 0)`. -/
theorem isQuasiHermitianWith_witnessH :
    witnessH.IsQuasiHermitianWith (dysonMetric (witnessOmega 0)) := by
  have hΘ : dysonMetric (witnessOmega 0) = 1 := by
    rw [witnessOmega_zero, dysonMetric_def, conjTranspose_one, Matrix.mul_one]
  have hherm : witnessH.IsHermitian := by
    rw [IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [witnessH_apply]
  rw [hΘ]; exact hherm.isQuasiHermitianWith_one

/-- Evaluation of `coriolisForce (witnessOmega 0) witnessOmegaDeriv` as
$\mathrm{diag}(\mathrm{i}, 0)$. -/
theorem coriolisForce_witness_eq :
    coriolisForce (witnessOmega 0) witnessOmegaDeriv =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then Complex.I else 0) := by
  rw [witnessOmega_zero]; ext i j
  fin_cases i <;> fin_cases j <;> simp [coriolisForce_apply, witnessOmegaDeriv_apply]

/-- Evaluation of `schrodingerGenerator witnessH (witnessOmega 0) witnessOmegaDeriv` as
$\mathrm{diag}(1 - \mathrm{i}, 3)$. -/
theorem schrodingerGenerator_witness_eq :
    schrodingerGenerator witnessH (witnessOmega 0) witnessOmegaDeriv =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 1 - Complex.I else 3) := by
  rw [schrodingerGenerator_def, coriolisForce_witness_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessH_apply]

private lemma hasEigenvalue_diag_two_fst (a b : ℂ) :
    Module.End.HasEigenvalue
      (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then a else b)).mulVecLin a := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := fun i : Fin 2 ↦ if i = 0 then 1 else 0) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]; ext i; fin_cases i <;> simp [mulVec_diagonal]
  · intro h0; have h := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0; simp at h

private lemma not_hasEigenvalue_diag_two (a b μ : ℂ) (ha : a ≠ μ) (hb : b ≠ μ) :
    ¬ Module.End.HasEigenvalue
      (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then a else b)).mulVecLin μ := by
  intro h
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
  apply hv.2
  have hmv := Module.End.mem_eigenspace_iff.mp hv.1
  ext i; fin_cases i
  · have hi := congrArg (fun w : Fin 2 → ℂ ↦ w 0) hmv
    simp [mulVec_diagonal] at hi; simpa using hi.resolve_left ha
  · have hi := congrArg (fun w : Fin 2 → ℂ ↦ w 1) hmv
    simp [mulVec_diagonal] at hi; simpa using hi.resolve_left hb

private lemma not_isRoot_charpoly_diag_two (a b μ : ℂ) (ha : μ ≠ a) (hb : μ ≠ b) :
    ¬ (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then a else b)).charpoly.IsRoot μ := by
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_two, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)

/-- Non-real and non-conjugate-symmetric spectrum witness for $\Sigma(0)$ and $G(0)$: both
$\Sigma(0) = \mathrm{diag}(\mathrm{i}, 0)$ and $G(0) = \mathrm{diag}(1 - \mathrm{i}, 3)$ admit
non-real eigenvalues whose complex conjugates are neither eigenvalues nor characteristic roots. -/
theorem witness_coriolis_and_generator_spectrum :
    let cor := coriolisForce (witnessOmega 0) witnessOmegaDeriv
    let gen := schrodingerGenerator witnessH (witnessOmega 0) witnessOmegaDeriv
    (∀ s, IsUnit (witnessOmega s)) ∧
      (∀ i j, HasDerivAt (fun s ↦ witnessOmega s i j) (witnessOmegaDeriv i j) 0) ∧
      witnessH.IsQuasiHermitianWith (dysonMetric (witnessOmega 0)) ∧
      (cor.charpoly.IsRoot Complex.I ∧ Module.End.HasEigenvalue cor.mulVecLin Complex.I ∧
        Complex.I.im ≠ 0 ∧ ¬ cor.charpoly.IsRoot (star Complex.I) ∧
        ¬ Module.End.HasEigenvalue cor.mulVecLin (star Complex.I)) ∧
      (gen.charpoly.IsRoot (1 - Complex.I) ∧
        Module.End.HasEigenvalue gen.mulVecLin (1 - Complex.I) ∧ (1 - Complex.I).im ≠ 0 ∧
        ¬ gen.charpoly.IsRoot (star (1 - Complex.I)) ∧
        ¬ Module.End.HasEigenvalue gen.mulVecLin (star (1 - Complex.I))) := by
  dsimp only
  refine ⟨isUnit_witnessOmega, hasDerivAt_witnessOmega_zero,
    isQuasiHermitianWith_witnessH, ?_, ?_⟩
  · rw [coriolisForce_witness_eq]
    refine ⟨by simp [Matrix.charpoly_diagonal, Fin.prod_univ_two],
      hasEigenvalue_diag_two_fst Complex.I 0, by simp,
      not_isRoot_charpoly_diag_two Complex.I 0 (star Complex.I)
        (by norm_num [RCLike.star_def, Complex.ext_iff])
        (by norm_num [RCLike.star_def, Complex.ext_iff]),
      not_hasEigenvalue_diag_two Complex.I 0 (star Complex.I)
        (by norm_num [RCLike.star_def, Complex.ext_iff])
        (by norm_num [RCLike.star_def, Complex.ext_iff])⟩
  · rw [schrodingerGenerator_witness_eq]
    refine ⟨by simp [Matrix.charpoly_diagonal, Fin.prod_univ_two],
      hasEigenvalue_diag_two_fst (1 - Complex.I) 3, by simp,
      not_isRoot_charpoly_diag_two (1 - Complex.I) 3 (star (1 - Complex.I))
        (by norm_num [RCLike.star_def, Complex.ext_iff])
        (by norm_num [RCLike.star_def, Complex.ext_iff]),
      not_hasEigenvalue_diag_two (1 - Complex.I) 3 (star (1 - Complex.I))
        (by norm_num [RCLike.star_def, Complex.ext_iff])
        (by norm_num [RCLike.star_def, Complex.ext_iff])⟩

end SpectrumWitness

end Papers.arxiv_2408_02491
