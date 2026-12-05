module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.PhaseGeometry
public import Papers.arxiv_2410_08653.SimplyActuated
public import Papers.arxiv_2410_08653.SimplyActuatedLemma

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Virtual Nonholonomic Constraints and Vector Relative Degree Two

Formalizes local mechanical Hamiltonian trajectories (`IsMechHamiltonianCurveOn`), Definition 1
(`defn:vnhc`: `vnhcManifold`, `IsVNHC`, `isClosed_vnhcManifold`), MIMO vector relative degree
`{2, ..., 2}` (`HasVectorRelativeDegreeTwoOn`, `IsRegularVNHC`), and decoupling matrix definitions
from Section 3.2 of Moran-MacDonald, Maggiore, and Wang (`arXiv:2410.08653v1`). All proofs use
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Kronecker Manifold Matrix Matrix.Norms.Elementwise Topology

local instance instVCTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem unactProjMatrix_mulVec_mechForceGrad {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ) :
    unactProjMatrix S.hk *ᵥ mechForceGrad S q p =
      (1 / 2 : ℝ) • (matM S q p *ᵥ p) + unactPotentialGrad S q := by
  obtain ⟨qLift, rfl⟩ := configCover_surjective isAngle q
  rw [mechForceGrad_configCover, vecGrad_mechHamiltonianLift_fst, unactPotentialGrad_configCover,
    Matrix.mulVec_add]
  congr 1
  ext i
  rw [unactProjMatrix_mulVec_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [matM_configCover_kronecker]
  congr 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.replicateRow_apply, matGrad_apply, unactInvInertiaGrad_apply]
  have hL : ∑ x : Fin n, ∑ r : Fin n,
      (if unactIdx S.hk i = x then (1 : ℝ) else 0) * p r *
        fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c) qLift (Pi.single x 1) =
      ∑ r : Fin n, p r * fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c) qLift
        (Pi.single (unactIdx S.hk i) 1) := by
    rw [Finset.sum_eq_single (unactIdx S.hk i)]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ x : Fin (n - k), ∑ r : Fin n,
      (if i = x then (1 : ℝ) else 0) * p r *
        fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c) qLift
          (Pi.single (unactIdx S.hk x) 1) =
      ∑ r : Fin n, p r * fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c) qLift
        (Pi.single (unactIdx S.hk i) 1) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hL.trans hR.symm

/-- Local-in-time trajectory condition for a forced mechanical system `(q, p)` with input `τ` on
a time domain `J : Set ℝ`: near every `t₀ ∈ J`, `q` admits a differentiable local lift `qLift`
solving Hamilton's equations `q̇ = ∇_p H`, `ṗ = -∇_q H + B τ`. -/
def IsMechHamiltonianCurveOn {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (J : Set ℝ)
    (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) : Prop :=
  ∀ t₀ ∈ J, ∃ qLift : ℝ → (Fin n → ℝ),
    (∀ᶠ t in 𝓝 t₀, configCover isAngle (qLift t) = q t) ∧
    HasDerivAt qLift (vecGrad (fun p' ↦ mechHamiltonianLift S (qLift t₀, p')) (p t₀)) t₀ ∧
    HasDerivAt p
      (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p t₀)) (qLift t₀) + S.B *ᵥ τ t₀) t₀

/-- Definitional expansion of `IsMechHamiltonianCurveOn`. -/
theorem isMechHamiltonianCurveOn_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (J : Set ℝ)
    (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) :
    IsMechHamiltonianCurveOn S J q p τ ↔
      ∀ t₀ ∈ J, ∃ qLift : ℝ → (Fin n → ℝ),
        (∀ᶠ t in 𝓝 t₀, configCover isAngle (qLift t) = q t) ∧
        HasDerivAt qLift (vecGrad (fun p' ↦ mechHamiltonianLift S (qLift t₀, p')) (p t₀)) t₀ ∧
        HasDerivAt p
          (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p t₀)) (qLift t₀) + S.B *ᵥ τ t₀) t₀ := by
  rfl

theorem isMechHamiltonianCurveOn_univ_iff {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) :
    IsMechHamiltonianCurveOn S univ q p τ ↔ IsMechHamiltonianCurve S q p τ := by
  simp [isMechHamiltonianCurveOn_def, isMechHamiltonianCurve_def]

theorem IsMechHamiltonianCurve.isMechHamiltonianCurveOn {n k : ℕ} {isAngle : Fin n → Bool}
    {S : MechanicalLagrangian n k isAngle} {q : ℝ → ConfigSpace isAngle}
    {p : ℝ → (Fin n → ℝ)} {τ : ℝ → (Fin k → ℝ)}
    (h : IsMechHamiltonianCurve S q p τ) (J : Set ℝ) :
    IsMechHamiltonianCurveOn S J q p τ := fun t₀ _ ↦
  (isMechHamiltonianCurve_def S q p τ).mp h t₀

/-- Equivalence between `IsMechHamiltonianCurveOn` and the expanded Kronecker-product mechanical
dynamics on `J`. -/
theorem isMechHamiltonianCurveOn_iff_fullDynamics {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (J : Set ℝ)
    (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) :
    IsMechHamiltonianCurveOn S J q p τ ↔
      ∀ t₀ ∈ J, ∃ qLift : ℝ → (Fin n → ℝ),
        (∀ᶠ t in 𝓝 t₀, configCover isAngle (qLift t) = q t) ∧
        HasDerivAt qLift ((S.D (q t₀))⁻¹ *ᵥ p t₀) t₀ ∧
        HasDerivAt p
          (-(1 / 2 : ℝ) • (fun i ↦
            ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (p t₀)) *
              matGrad (fun q' ↦ (S.D (configCover isAngle q'))⁻¹) (qLift t₀)) *ᵥ
                p t₀) (i, 0)) -
            vecGrad (S.P ∘ configCover isAngle) (qLift t₀) + S.B *ᵥ τ t₀) t₀ := by
  rw [isMechHamiltonianCurveOn_def]
  refine forall₂_congr fun t₀ _ ↦ exists_congr fun qLift ↦ and_congr_right fun hcov ↦ ?_
  have hqt₀ : configCover isAngle (qLift t₀) = q t₀ := hcov.self_of_nhds
  have hp' : -vecGrad (fun q' ↦ mechHamiltonianLift S (q', p t₀)) (qLift t₀) + S.B *ᵥ τ t₀ =
      -(1 / 2 : ℝ) • (fun i ↦
        ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (p t₀)) *
          matGrad (fun q' ↦ (S.D (configCover isAngle q'))⁻¹) (qLift t₀)) *ᵥ p t₀) (i, 0)) -
        vecGrad (S.P ∘ configCover isAngle) (qLift t₀) + S.B *ᵥ τ t₀ := by
    rw [vecGrad_mechHamiltonianLift_fst]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [vecGrad_mechHamiltonianLift_snd, hqt₀, hp']

/-- Drift time derivative `dh_q D⁻¹(q) p + dh_p (-∇_q H(q, p)) ∈ ℝ^k` of a constraint map `h`. -/
noncomputable def vnhcDriftDeriv {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Fin k → ℝ :=
  dh_q h z *ᵥ ((S.D z.1)⁻¹ *ᵥ z.2) + dh_p h z *ᵥ (-mechForceGrad S z.1 z.2)

theorem vnhcDriftDeriv_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : vnhcDriftDeriv S h z =
      dh_q h z *ᵥ ((S.D z.1)⁻¹ *ᵥ z.2) + dh_p h z *ᵥ (-mechForceGrad S z.1 z.2) := by rfl

@[simp]
theorem vnhcDriftDeriv_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : vnhcDriftDeriv S h z =
      dh_q h z *ᵥ ((S.D z.1)⁻¹ *ᵥ z.2) + dh_p h z *ᵥ (-mechForceGrad S z.1 z.2) := by rfl

/-- Lift-independence of `vnhcDriftDeriv`: for any `qLift` covering `q`, `vnhcDriftDeriv S h (q, p)`
equals `dh_q (q, p) (D⁻¹(q) p) + dh_p (q, p) (-∇_q H_lift(qLift, p))`. -/
theorem vnhcDriftDeriv_eq_of_cover {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    {q : ConfigSpace isAngle} {qLift : Fin n → ℝ} (hq : configCover isAngle qLift = q)
    (p : Fin n → ℝ) :
    vnhcDriftDeriv S h (q, p) =
      dh_q h (q, p) *ᵥ ((S.D q)⁻¹ *ᵥ p) +
        dh_p h (q, p) *ᵥ (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p)) qLift) := by
  subst hq; rw [vnhcDriftDeriv_apply, mechForceGrad_configCover]

theorem vnhcDriftDeriv_phaseCover_eq_mfderiv {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (zLift : (Fin n → ℝ) × (Fin n → ℝ)) :
    vnhcDriftDeriv S h (phaseCover isAngle zLift) =
      (mfderiv (phaseModel isAngle) (configModel errAngle) h (phaseCover isAngle zLift)
        (simplyActuatedDrift S zLift) : Fin k → ℝ) := by
  rw [simplyActuatedDrift_apply, mfderiv_constraint_eq_dh_q_add_dh_p, phaseCover_apply,
    vnhcDriftDeriv_eq_of_cover S h rfl zLift.2]

/-- Constraint manifold `Γ = {(q, p) | h(q, p) = 0 ∧ vnhcDriftDeriv S h (q, p) = 0}`
(`defn:vnhc`, eq. (9)). -/
def vnhcManifold {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) :
    Set (ConfigSpace isAngle × (Fin n → ℝ)) :=
  {z | h z = 0 ∧ vnhcDriftDeriv S h z = 0}

theorem vnhcManifold_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) :
    vnhcManifold S h = {z | h z = 0 ∧ vnhcDriftDeriv S h z = 0} := by rfl

@[simp]
theorem mem_vnhcManifold_iff {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    {S : MechanicalLagrangian n k isAngle}
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    {z : ConfigSpace isAngle × (Fin n → ℝ)} :
    z ∈ vnhcManifold S h ↔ h z = 0 ∧ vnhcDriftDeriv S h z = 0 := by rfl

/-- **Definition 1 (`defn:vnhc`)**: A virtual nonholonomic constraint (VNHC) of order `k` is a
relation `h(q, p) = 0` where `h` is `C^2`, `rank [dh_q, dh_p] = k` on `h ⁻¹' {0}`, and there
exists a continuous state-feedback controller `τ(q, p)` admitting local closed-loop trajectories
from every point of `Γ = vnhcManifold S h` and rendering `Γ` invariant along every connected local
closed-loop trajectory initialized on `Γ`. -/
def IsVNHC {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) : Prop :=
  ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h ∧
  (∀ z, h z = 0 → (Matrix.fromCols (dh_q h z) (dh_p h z)).rank = k) ∧
  ∃ τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ),
    Continuous τ ∧
    (∀ z₀ ∈ vnhcManifold S h, ∃ δ > 0, ∃ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
      (q 0, p 0) = z₀ ∧
      IsMechHamiltonianCurveOn S (Ioo (-δ) δ) q p (fun t ↦ τ (q t, p t))) ∧
    ∀ (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J →
      ∀ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
        IsMechHamiltonianCurveOn S J q p (fun t ↦ τ (q t, p t)) →
        (q 0, p 0) ∈ vnhcManifold S h →
        ∀ t ∈ J, (q t, p t) ∈ vnhcManifold S h

theorem isVNHC_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) :
    IsVNHC S h ↔
      ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h ∧
      (∀ z, h z = 0 → (Matrix.fromCols (dh_q h z) (dh_p h z)).rank = k) ∧
      ∃ τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ),
        Continuous τ ∧
        (∀ z₀ ∈ vnhcManifold S h, ∃ δ > 0,
          ∃ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
            (q 0, p 0) = z₀ ∧
            IsMechHamiltonianCurveOn S (Ioo (-δ) δ) q p (fun t ↦ τ (q t, p t))) ∧
        ∀ (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J →
          ∀ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
            IsMechHamiltonianCurveOn S J q p (fun t ↦ τ (q t, p t)) →
            (q 0, p 0) ∈ vnhcManifold S h →
            ∀ t ∈ J, (q t, p t) ∈ vnhcManifold S h := by rfl

theorem isVNHC_iff {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) :
    IsVNHC S h ↔
      ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h ∧
      (∀ z, h z = 0 → (Matrix.fromCols (dh_q h z) (dh_p h z)).rank = k) ∧
      ∃ τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ),
        Continuous τ ∧
        (∀ z₀ ∈ vnhcManifold S h, ∃ δ > 0,
          ∃ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
            (q 0, p 0) = z₀ ∧
            IsMechHamiltonianCurveOn S (Ioo (-δ) δ) q p (fun t ↦ τ (q t, p t))) ∧
        ∀ (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J →
          ∀ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
            IsMechHamiltonianCurveOn S J q p (fun t ↦ τ (q t, p t)) →
            (q 0, p 0) ∈ vnhcManifold S h →
            ∀ t ∈ J, (q t, p t) ∈ vnhcManifold S h := by rfl

theorem isVNHC_global_invariant {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    {S : MechanicalLagrangian n k isAngle}
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hv : IsVNHC S h) :
    ∃ τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ),
      Continuous τ ∧
      ∀ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
        IsMechHamiltonianCurve S q p (fun t ↦ τ (q t, p t)) →
        (q 0, p 0) ∈ vnhcManifold S h →
        ∀ t : ℝ, (q t, p t) ∈ vnhcManifold S h := by
  obtain ⟨-, -, τ, hτ, -, hinv⟩ := hv
  exact ⟨τ, hτ, fun q p hc h0 t ↦
    hinv univ isOpen_univ isPreconnected_univ (mem_univ 0) q p
      (hc.isMechHamiltonianCurveOn univ) h0 t (mem_univ t)⟩

/-- Regularity of `vnhcDriftDeriv S h`: when `h` is `C^{m+1}` (`m ≤ ∞`), `vnhcDriftDeriv S h` is
`C^m` (in particular `C^1` when `h` is `C^2`, and continuous when `h` is `C^1`). -/
theorem contMDiff_vnhcDriftDeriv {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle} {m : ℕ∞ω} (hm : m ≤ ∞)
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) (m + 1) h) :
    ContMDiff (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) m (vnhcDriftDeriv S h) := by
  rw [← (isLocalDiffeomorph_phaseCover isAngle).contMDiff_comp_iff
    (phaseCover_surjective isAngle) hm, contMDiff_iff_contDiff]
  have hm1 : (1 : ℕ∞ω) ≤ m + 1 := le_add_self
  have hh_comp : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (configModel errAngle) (m + 1)
      (h ∘ phaseCover isAngle) := hh.comp (contMDiff_phaseCover isAngle)
  rw [contDiff_iff_contDiffAt]
  intro z₀
  obtain ⟨V, htilde, hV_open, hz₀V, hcd, -, -, hmf_eq⟩ :=
    exists_localChartLift_configSpace hm1 hh_comp z₀
  have hlie_cd : ContDiffOn ℝ m (fun z ↦ fderiv ℝ htilde z (simplyActuatedDrift S z)) V :=
    (hcd.fderiv_of_isOpen hV_open le_rfl).clm_apply
      ((contDiff_simplyActuatedDrift S).contDiffOn.of_le hm)
  refine (hlie_cd.contDiffAt (hV_open.mem_nhds hz₀V)).congr_of_eventuallyEq ?_
  filter_upwards [hV_open.mem_nhds hz₀V] with z hz
  change vnhcDriftDeriv S h (phaseCover isAngle z) = fderiv ℝ htilde z (simplyActuatedDrift S z)
  have h1 := mfderiv_comp_phaseCover_apply h z (simplyActuatedDrift S z)
    ((hh (phaseCover isAngle z)).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hm1))
  have h2 := DFunLike.congr_fun (hmf_eq z hz) (simplyActuatedDrift S z)
  exact (vnhcDriftDeriv_phaseCover_eq_mfderiv S h z).trans (h1.trans h2)

/-- Every `C^1` constraint map `h` has a closed constraint manifold `Γ = vnhcManifold S h`. -/
theorem isClosed_vnhcManifold {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 1 h) :
    IsClosed (vnhcManifold S h) := by
  have hh0 : ContMDiff (phaseModel isAngle) (configModel errAngle) ((0 : ℕ∞ω) + 1) h := by
    simpa using hh
  have hc1 : Continuous h := hh.continuous
  have hc2 : Continuous (vnhcDriftDeriv S h) :=
    (contMDiff_vnhcDriftDeriv S (by simp) hh0).continuous
  exact (isClosed_singleton.preimage hc1).inter (isClosed_singleton.preimage hc2)

/-! ### 3. Vector Relative Degree `{2, ..., 2}`, Theorem 2, Controller, and Submanifold Geometry -/

lemma prod_zero_mulVec_eq_sum {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (c : Fin k → ℝ) :
    ((0 : Fin n → ℝ), B *ᵥ c) = ∑ j : Fin k, c j • ((0 : Fin n → ℝ), B *ᵥ Pi.single j 1) := by
  have hc : c = ∑ j : Fin k, c j • Pi.single j 1 := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hc, Matrix.mulVec_sum]
  ext r <;> simp [Prod.fst_sum, Prod.snd_sum, Matrix.mulVec_smul]

/-- Decoupling matrix `[L_{G_j} L_{F_0} h_i(z)]_{i,j} ∈ ℝ^{k × k}` computed directly from the
Lie derivatives along `G_j(z) = (0, B col_j)`. -/
noncomputable def lieDecouplingMatrix {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) z
      (0, S.B *ᵥ Pi.single j 1) i

theorem lieDecouplingMatrix_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    lieDecouplingMatrix S h z = Matrix.of fun i j ↦
      mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) z
        (0, S.B *ᵥ Pi.single j 1) i := by rfl

@[simp]
theorem lieDecouplingMatrix_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (i j : Fin k) :
    lieDecouplingMatrix S h z i j =
      mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) z
        (0, S.B *ᵥ Pi.single j 1) i := by rfl

/-- MIMO vector relative degree `{2, ..., 2}` on `Z` (Isidori [30, §5.1]): `h` is `C^2` and
`L_{G_j} h = 0` on an open neighborhood `U ⊇ Z`, and `[L_{G_j} L_{F_0} h_i(z)]` is invertible at
every `z ∈ Z`. -/
def HasVectorRelativeDegreeTwoOn {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (Z : Set (ConfigSpace isAngle × (Fin n → ℝ))) : Prop :=
  ∃ U, IsOpen U ∧ Z ⊆ U ∧
    ContMDiffOn (phaseModel isAngle) (configModel errAngle) 2 h U ∧
    (∀ z ∈ U, ∀ j : Fin k,
      mfderiv (phaseModel isAngle) (configModel errAngle) h z (0, S.B *ᵥ Pi.single j 1) = 0) ∧
    ∀ z ∈ Z, IsUnit (lieDecouplingMatrix S h z)

theorem hasVectorRelativeDegreeTwoOn_def {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (Z : Set (ConfigSpace isAngle × (Fin n → ℝ))) :
    HasVectorRelativeDegreeTwoOn S h Z ↔
      ∃ U, IsOpen U ∧ Z ⊆ U ∧
        ContMDiffOn (phaseModel isAngle) (configModel errAngle) 2 h U ∧
        (∀ z ∈ U, ∀ j : Fin k,
          mfderiv (phaseModel isAngle) (configModel errAngle) h z (0, S.B *ᵥ Pi.single j 1) = 0) ∧
        ∀ z ∈ Z, IsUnit (lieDecouplingMatrix S h z) := by rfl

/-- **Definition 2 (`main.tex:504-506`)**: A VNHC `h(q, p) = 0` is *regular* if `IsVNHC S h`
holds and the system has vector relative degree `{2, ..., 2}` on `vnhcManifold S h`. -/
def IsRegularVNHC {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) : Prop :=
  IsVNHC S h ∧ HasVectorRelativeDegreeTwoOn S h (vnhcManifold S h)

theorem isRegularVNHC_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) :
    IsRegularVNHC S h ↔ IsVNHC S h ∧ HasVectorRelativeDegreeTwoOn S h (vnhcManifold S h) := by rfl

theorem isRegularVNHC_iff {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) :
    IsRegularVNHC S h ↔ IsVNHC S h ∧ HasVectorRelativeDegreeTwoOn S h (vnhcManifold S h) := by rfl

/-- Decoupling matrix `H(q, p) = (𝒜(q, p_u) - dh_{p_u} ℳ(q, p)) [0; I_k]`
(`eqn:decoupling-matrix`). -/
noncomputable def decouplingMatrix {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Matrix (Fin k) (Fin k) ℝ :=
  (matA S (dh_q h z) z.1 - dh_pu S.hk h z * matM S z.1 z.2) * simplyActuatedInputMatrix S.hk

theorem decouplingMatrix_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    decouplingMatrix S h z =
      (matA S (dh_q h z) z.1 - dh_pu S.hk h z * matM S z.1 z.2) *
        simplyActuatedInputMatrix S.hk := by rfl

@[simp]
theorem decouplingMatrix_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    decouplingMatrix S h z =
      (matA S (dh_q h z) z.1 - dh_pu S.hk h z * matM S z.1 z.2) *
        simplyActuatedInputMatrix S.hk := by rfl

lemma dh_pa_eq_zero_iff_mfderiv_input_eq_zero {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    dh_pa S.hk h z = 0 ↔
      ∀ j : Fin k, mfderiv (phaseModel isAngle) (configModel errAngle) h z
        (0, S.B *ᵥ Pi.single j 1) = 0 := by
  have hcol : ∀ j : Fin k, S.B *ᵥ Pi.single j 1 = Pi.single (actIdx S.hk j) (1 : ℝ) := fun j ↦ by
    ext r
    rw [hB, Matrix.mulVec_single_one, Matrix.col_apply, simplyActuatedInputMatrix_eq_ite,
      Pi.single_apply, eq_comm]
  constructor
  · intro hpa j
    funext i
    have hij := congrFun (congrFun hpa i) j
    rw [dh_pa_apply, dh_p_apply] at hij
    change mfderiv (phaseModel isAngle) (configModel errAngle) h z (0, S.B *ᵥ Pi.single j 1) i = 0
    rw [hcol j]
    exact hij
  · intro hmf
    ext i j
    have hij := congrFun (hmf j) i
    rw [dh_pa_apply, dh_p_apply]
    change mfderiv (phaseModel isAngle) (configModel errAngle) h z
      (0, Pi.single (actIdx S.hk j) 1) i = 0
    rw [← hcol j]
    exact hij

/-- When `dh_{p_a} = 0` at `(q, p)`, `vnhcDriftDeriv S h (q, p)` simplifies to
`𝒜(q, p_u) p - dh_{p_u} ((1/2) ℳ(q, p) p + ∇_{q_u} V(q))` (`main.tex:535-536`). -/
theorem vnhcDriftDeriv_eq_of_dh_pa_zero {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    {z : ConfigSpace isAngle × (Fin n → ℝ)} (hpa : dh_pa S.hk h z = 0) :
    vnhcDriftDeriv S h z =
      matA S (dh_q h z) z.1 *ᵥ z.2 -
        dh_pu S.hk h z *ᵥ ((1 / 2 : ℝ) • (matM S z.1 z.2 *ᵥ z.2) + unactPotentialGrad S z.1) := by
  rw [vnhcDriftDeriv_apply, dh_p_mulVec_split S.hk h z (-mechForceGrad S z.1 z.2),
    hpa, Matrix.zero_mulVec, add_zero, matA_apply, Matrix.mulVec_mulVec, Matrix.mulVec_neg,
    unactProjMatrix_mulVec_mechForceGrad, sub_eq_add_neg, ← Matrix.mulVec_neg]

lemma isOpen_phaseCover_preimage {n : ℕ} {isAngle : Fin n → Bool}
    {U : Set (ConfigSpace isAngle × (Fin n → ℝ))} (hU : IsOpen U) :
    IsOpen (phaseCover isAngle ⁻¹' U) :=
  hU.preimage (contMDiff_phaseCover isAngle (m := 0)).continuous

lemma contMDiff_dh_q_and_dh_pu {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (hk : k ≤ n)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle} {m : ℕ∞ω} (hm : m ≤ ∞)
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) (m + 1) h) :
    (∀ i r, ContMDiff (phaseModel isAngle) 𝓘(ℝ) m (fun z ↦ dh_q h z i r)) ∧
    (∀ i l, ContMDiff (phaseModel isAngle) 𝓘(ℝ) m (fun z ↦ dh_pu hk h z i l)) := by
  have hm1 : (1 : ℕ∞ω) ≤ m + 1 := le_add_self
  have hh_comp : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (configModel errAngle) (m + 1)
      (h ∘ phaseCover isAngle) := hh.comp (contMDiff_phaseCover isAngle)
  have he : ∀ v : (Fin n → ℝ) × (Fin n → ℝ), ∀ i : Fin k,
      ContMDiff (phaseModel isAngle) 𝓘(ℝ) m
        (fun z ↦ mfderiv (phaseModel isAngle) (configModel errAngle) h z v i) := fun v i ↦ by
    rw [← (isLocalDiffeomorph_phaseCover isAngle).contMDiff_comp_iff
      (phaseCover_surjective isAngle) hm, contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
    intro z₀
    obtain ⟨V, htilde, hV_open, hz₀V, hcd, -, -, hmf_eq⟩ :=
      exists_localChartLift_configSpace hm1 hh_comp z₀
    have hfd_cd : ContDiffOn ℝ m (fun z ↦ fderiv ℝ htilde z v i) V :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff.comp_contDiffOn
        ((hcd.fderiv_of_isOpen hV_open le_rfl).clm_apply contDiffOn_const)
    refine (hfd_cd.contDiffAt (hV_open.mem_nhds hz₀V)).congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hz₀V] with z hz
    change mfderiv (phaseModel isAngle) (configModel errAngle) h (phaseCover isAngle z) v i =
      fderiv ℝ htilde z v i
    have h1 := mfderiv_comp_phaseCover_apply h z v
      ((hh (phaseCover isAngle z)).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hm1))
    have h2 := DFunLike.congr_fun (hmf_eq z hz) v
    exact congrFun (h1.trans h2) i
  refine ⟨fun i r ↦ ?_, fun i l ↦ ?_⟩
  · have hq_eq : (fun z ↦ dh_q h z i r) =
        fun z ↦ mfderiv (phaseModel isAngle) (configModel errAngle) h z (Pi.single r 1, 0) i :=
      funext fun z ↦ dh_q_apply h z i r
    rw [hq_eq]
    exact he (Pi.single r 1, 0) i
  · have hpu_eq : (fun z ↦ dh_pu hk h z i l) =
        fun z ↦ mfderiv (phaseModel isAngle) (configModel errAngle) h z
          (0, Pi.single (unactIdx hk l) 1) i :=
      funext fun z ↦ (dh_pu_apply hk h z i l).trans (dh_p_apply h z i (unactIdx hk l))
    rw [hpu_eq]
    exact he (0, Pi.single (unactIdx hk l) 1) i

end Papers.arxiv_2410_08653
