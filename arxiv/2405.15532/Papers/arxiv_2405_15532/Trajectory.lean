module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2405_15532.Model

/-!
# Canonical Reaction-Diffusion PDE Operators, Trajectories, and `L²` Stability Predicates

This module formalizes the abstract parabolic operator formulation `(2.3)`–`(2.4)` and
`(820)`–`(831)` on canonical `TauCeti.Wkp`, `TauCeti.W1p`, `Lp`, and `BochnerW1p` carriers,
together with global `[0, ∞)` strong trajectories and Lyapunov / local asymptotic stability in
`(L²(𝒰))^m` for `arXiv:2405.15532v1`.

## Main declarations

- `Papers.«arxiv-2405.15532».SpatialL2`: scalar compartment state space `L²(𝒰)`.
- `Papers.«arxiv-2405.15532».IsInNeumannDomain`, `neumannDiffusionOp`: homogeneous Neumann
  domain `𝒟_ℬ ⊂ (H²(𝒰))^m` and operator `ℬ(υ) = (-d Δ υ_i)_{i < m}`.
- `Papers.«arxiv-2405.15532».IsStrongReactionDiffusionSolution`,
  `IsGlobalStrongReactionDiffusionSolution`, `IsStrongSCHRSolution`,
  `IsGlobalStrongSCHRSolution`: finite-horizon `[0, b]` and global `[0, ∞)` strong solution
  predicates.
- `Papers.«arxiv-2405.15532».l2EquilibriumDist`, `h2EquilibriumDist`, `IsLyapunovStableL2`,
  `IsLocallyAsymptoticallyStableL2`, `IsGloballyAsymptoticallyStableL2`,
  `IsEndemicGloballyAsymptoticallyStableL2`: Euclidean `(L²(𝒰))^m` and `(H²(𝒰))^m` equilibrium
  distances and local/global nonlinear PDE stability predicates around spatially homogeneous
  equilibria.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 2 (`\label{E2.1}`–`\label{E2.4}`), Section 3 (`\label{S3}`),
  Section 5 (`\label{S5}`), Section 6 (`\label{S6}`), Section 7.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti TauCeti.PDE PaperLib.PDE
open scoped ENNReal Topology

/-- Canonical scalar `L²(𝒰)` space `Lp ℝ 2 (volume.restrict (𝒰 : Set _))`. -/
abbrev SpatialL2 (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) : Type :=
  Lp ℝ 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))

/-- Homogeneous Neumann domain membership `υ ∈ 𝒟_ℬ ⊂ (H²(𝒰))^m` (`∂_ν υ_i = 0` on `∂𝒰`). -/
def IsInNeumannDomain (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (m : ℕ)
    (υ : Fin m → Wkp volume 𝒰 2 2) : Prop :=
  ∀ i : Fin m, IsNeumannCompatibleW2p 𝒰 2 (υ i)

@[simp]
theorem isInNeumannDomain_iff {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {υ : Fin m → Wkp volume 𝒰 2 2} :
    IsInNeumannDomain 𝒰 m υ ↔ ∀ i : Fin m, IsNeumannCompatibleW2p 𝒰 2 (υ i) := by
  exact Iff.rfl

/-- Vector negative-diffusion operator `ℬ(υ) = (-d Δ υ_i)_{i < m}` in `(L²(𝒰))^m`. -/
noncomputable def neumannDiffusionOp (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (d : ℝ)
    (υ : Fin m → Wkp volume 𝒰 2 2) : Fin m → SpatialL2 𝒰 :=
  fun i ↦ -(d • wkpWeakLaplacian (υ i))

theorem neumannDiffusionOp_def (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (d : ℝ)
    (υ : Fin m → Wkp volume 𝒰 2 2) :
    neumannDiffusionOp 𝒰 m d υ = fun i ↦ -(d • wkpWeakLaplacian (υ i)) := by rfl

@[simp]
theorem neumannDiffusionOp_apply (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (d : ℝ)
    (υ : Fin m → Wkp volume 𝒰 2 2) (i : Fin m) :
    neumannDiffusionOp 𝒰 m d υ i = -(d • wkpWeakLaplacian (υ i)) := by rfl

/-- Strong homogeneous Neumann reaction-diffusion system solution on `Ω_b = [0, b] × 𝒰` for
`∂_t ψ + ℬ ψ = F(ψ)` with initial state `u₀ ∈ (H¹(𝒰))^m`, spatial regularity
`U_sp ∈ (L²(0, b; H²_N(𝒰)))^m`, time-derivative regularity `U_tm ∈ (W^{1,2}(0, b; L²(𝒰)))^m`,
continuous `H¹(𝒰)` trajectory `u ∈ C([0, b]; (H¹(𝒰))^m)`, and spacetime cylinder classes
`u_cyl, v_dt ∈ (L²(Ω_b))^m`. -/
def IsStrongReactionDiffusionSolution
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (b : ℝ) (m : ℕ) (d : ℝ)
    (F : (Fin m → ℝ) → Fin m → ℝ)
    (u₀ : Fin m → W1p volume 𝒰 2)
    (U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
    (U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰))
    (u : Fin m → ℝ → W1p volume 𝒰 2)
    (u_cyl v_dt : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)) : Prop :=
  (∀ i : Fin m, ContinuousOn (u i) (Icc 0 b) ∧ u i 0 = u₀ i) ∧
  (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b), Wkp.firstOrder 1 (U_sp i t) = u i t) ∧
  (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
    (bochnerW1pValue (U_tm i) : ℝ → SpatialL2 𝒰) t = W1p.value (u i t)) ∧
  (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
    (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (u_cyl i : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x, t)) ∧
  (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
    (((bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t : SpatialL2 𝒰) :
      EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (v_dt i : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x, t)) ∧
  (∀ i : Fin m, bochnerW1pHasTraceZero (U_tm i) (W1p.value (u₀ i))) ∧
  (∀ i : Fin m, ∀ t ∈ Icc 0 b,
    W1p.value (u i t) = W1p.value (u₀ i) +
      ∫ s in (0 : ℝ)..t, (bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) s) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b), IsInNeumannDomain 𝒰 m (fun i ↦ U_sp i t)) ∧
  ∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
    ((((bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t +
        neumannDiffusionOp 𝒰 m d (fun j ↦ U_sp j t) i) : SpatialL2 𝒰) :
      EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ F (fun j ↦ (W1p.value (u j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i

theorem isStrongReactionDiffusionSolution_iff
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b : ℝ} {m : ℕ} {d : ℝ}
    {F : (Fin m → ℝ) → Fin m → ℝ}
    {u₀ : Fin m → W1p volume 𝒰 2}
    {U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)}
    {u : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)} :
    IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u u_cyl v_dt ↔
      (∀ i : Fin m, ContinuousOn (u i) (Icc 0 b) ∧ u i 0 = u₀ i) ∧
      (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b), Wkp.firstOrder 1 (U_sp i t) = u i t) ∧
      (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
        (bochnerW1pValue (U_tm i) : ℝ → SpatialL2 𝒰) t = W1p.value (u i t)) ∧
      (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ (u_cyl i : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x, t)) ∧
      (∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
        (((bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t : SpatialL2 𝒰) :
          EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ (v_dt i : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x, t)) ∧
      (∀ i : Fin m, bochnerW1pHasTraceZero (U_tm i) (W1p.value (u₀ i))) ∧
      (∀ i : Fin m, ∀ t ∈ Icc 0 b,
        W1p.value (u i t) = W1p.value (u₀ i) +
          ∫ s in (0 : ℝ)..t, (bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b), IsInNeumannDomain 𝒰 m (fun i ↦ U_sp i t)) ∧
      ∀ i : Fin m, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
        ((((bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) t +
            neumannDiffusionOp 𝒰 m d (fun j ↦ U_sp j t) i) : SpatialL2 𝒰) :
          EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ F (fun j ↦ (W1p.value (u j t) : EuclideanSpace ℝ (Fin 2) → ℝ) x) i := by
  exact Iff.rfl

/-- Strong solution predicate for the 4-compartment SCHR PDE system on `[0, b] × 𝒰` with
initial datum `ψ₀ ∈ (H²(𝒰))^4`. -/
def IsStrongSCHRSolution (r : EpidemicRates)
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (b : ℝ)
    (ψ₀ : Fin 4 → Wkp volume 𝒰 2 2)
    (U_sp : Fin 4 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
    (U_tm : Fin 4 → BochnerW1p b 2 (SpatialL2 𝒰))
    (u : Fin 4 → ℝ → W1p volume 𝒰 2)
    (u_cyl v_dt : Fin 4 → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)) : Prop :=
  IsStrongReactionDiffusionSolution 𝒰 b 4 r.d (schrReaction r)
    (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) U_sp U_tm u u_cyl v_dt

@[simp]
theorem isStrongSCHRSolution_iff {r : EpidemicRates}
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b : ℝ}
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2}
    {U_sp : Fin 4 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm : Fin 4 → BochnerW1p b 2 (SpatialL2 𝒰)}
    {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin 4 → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)} :
    IsStrongSCHRSolution r 𝒰 b ψ₀ U_sp U_tm u u_cyl v_dt ↔
      IsStrongReactionDiffusionSolution 𝒰 b 4 r.d (schrReaction r)
        (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) U_sp U_tm u u_cyl v_dt := by
  exact Iff.rfl

/-- Global-in-time strong trajectory on `[0, ∞)` restricting on every horizon `b > 0` to a
strong reaction-diffusion solution on `[0, b] × 𝒰`. -/
def IsGlobalStrongReactionDiffusionSolution
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (d : ℝ)
    (F : (Fin m → ℝ) → Fin m → ℝ)
    (u₀ : Fin m → W1p volume 𝒰 2)
    (u : Fin m → ℝ → W1p volume 𝒰 2) : Prop :=
  ∀ b : ℝ, 0 < b →
    ∃ (U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
      (U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰))
      (u_cyl v_dt : Fin m → Lp ℝ 2
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
      IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u u_cyl v_dt

theorem isGlobalStrongReactionDiffusionSolution_iff
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {m : ℕ} {d : ℝ}
    {F : (Fin m → ℝ) → Fin m → ℝ}
    {u₀ : Fin m → W1p volume 𝒰 2}
    {u : Fin m → ℝ → W1p volume 𝒰 2} :
    IsGlobalStrongReactionDiffusionSolution 𝒰 m d F u₀ u ↔
      ∀ b : ℝ, 0 < b →
        ∃ (U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
          (U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰))
          (u_cyl v_dt : Fin m → Lp ℝ 2
            (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
          IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u u_cyl v_dt := by
  exact Iff.rfl

/-- Global-in-time strong trajectory on `[0, ∞)` for the 4-compartment SCHR PDE system. -/
def IsGlobalStrongSCHRSolution (r : EpidemicRates)
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (ψ₀ : Fin 4 → Wkp volume 𝒰 2 2)
    (u : Fin 4 → ℝ → W1p volume 𝒰 2) : Prop :=
  IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
    (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u

@[simp]
theorem isGlobalStrongSCHRSolution_iff {r : EpidemicRates}
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2}
    {u : Fin 4 → ℝ → W1p volume 𝒰 2} :
    IsGlobalStrongSCHRSolution r 𝒰 ψ₀ u ↔
      IsGlobalStrongReactionDiffusionSolution 𝒰 4 r.d (schrReaction r)
        (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u := by
  exact Iff.rfl

/-- Euclidean `(L²(𝒰))^m` distance from a state `w` to a spatially homogeneous equilibrium
`eqPt : Fin m → ℝ` on a bounded planar domain `𝒰`. -/
noncomputable def l2EquilibriumDist
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (w : Fin m → SpatialL2 𝒰) (eqPt : Fin m → ℝ) : ℝ :=
  let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded hBdd
  Real.sqrt (∑ i : Fin m,
    ‖w i - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (eqPt i)‖ ^ 2)

theorem l2EquilibriumDist_def
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (w : Fin m → SpatialL2 𝒰) (eqPt : Fin m → ℝ) :
    let _ : IsFiniteMeasure (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict_of_isBounded hBdd
    l2EquilibriumDist 𝒰 hBdd m w eqPt = Real.sqrt (∑ i : Fin m,
      ‖w i - Lp.const 2 (volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (eqPt i)‖ ^ 2) := by
  rfl

theorem l2EquilibriumDist_nonneg
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (w : Fin m → SpatialL2 𝒰) (eqPt : Fin m → ℝ) :
    0 ≤ l2EquilibriumDist 𝒰 hBdd m w eqPt :=
  Real.sqrt_nonneg _

/-- Euclidean `(H²(𝒰))^m` distance from an initial datum `ψ₀ ∈ (H²(𝒰))^m` to a spatially
homogeneous equilibrium `eqPt : Fin m → ℝ` on a bounded planar domain `𝒰`. -/
noncomputable def h2EquilibriumDist
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (eqPt : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ‖ψ₀ i - wkpConst hBdd 2 (eqPt i)‖ ^ 2)

theorem h2EquilibriumDist_def
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (eqPt : Fin m → ℝ) :
    h2EquilibriumDist 𝒰 hBdd m ψ₀ eqPt =
      Real.sqrt (∑ i : Fin m, ‖ψ₀ i - wkpConst hBdd 2 (eqPt i)‖ ^ 2) := by
  rfl

theorem h2EquilibriumDist_nonneg
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (eqPt : Fin m → ℝ) :
    0 ≤ h2EquilibriumDist 𝒰 hBdd m ψ₀ eqPt :=
  Real.sqrt_nonneg _

/-- Lyapunov stability in `(L²(𝒰))^m` of a spatially homogeneous equilibrium `eqPt` with respect
to `(H²(𝒰))^m` initial perturbations over non-negative strong trajectories. -/
def IsLyapunovStableL2
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (d : ℝ) (F : (Fin m → ℝ) → Fin m → ℝ) (eqPt : Fin m → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
        (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
        h2EquilibriumDist 𝒰 hBdd m ψ₀ eqPt < δ →
        IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
        ∀ t : ℝ, 0 ≤ t → l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt < ε

theorem isLyapunovStableL2_iff
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))}
    {m : ℕ} {d : ℝ} {F : (Fin m → ℝ) → Fin m → ℝ} {eqPt : Fin m → ℝ} :
    IsLyapunovStableL2 𝒰 hBdd m d F eqPt ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
            (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
              (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
            h2EquilibriumDist 𝒰 hBdd m ψ₀ eqPt < δ →
            IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
            ∀ t : ℝ, 0 ≤ t → l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt < ε := by
  exact Iff.rfl

/-- Local asymptotic stability in `(L²(𝒰))^m` of a spatially homogeneous equilibrium `eqPt`
(Lyapunov stability together with convergence in `(L²(𝒰))^m` as `t → ∞` for `(H²(𝒰))^m`-close
non-negative initial data). -/
def IsLocallyAsymptoticallyStableL2
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (d : ℝ) (F : (Fin m → ℝ) → Fin m → ℝ) (eqPt : Fin m → ℝ) : Prop :=
  IsLyapunovStableL2 𝒰 hBdd m d F eqPt ∧
  ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
      (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
      h2EquilibriumDist 𝒰 hBdd m ψ₀ eqPt < δ₀ →
      IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
      Tendsto (fun t ↦ l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt) atTop (𝓝 0)

theorem isLocallyAsymptoticallyStableL2_iff
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))}
    {m : ℕ} {d : ℝ} {F : (Fin m → ℝ) → Fin m → ℝ} {eqPt : Fin m → ℝ} :
    IsLocallyAsymptoticallyStableL2 𝒰 hBdd m d F eqPt ↔
      IsLyapunovStableL2 𝒰 hBdd m d F eqPt ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
          (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
          h2EquilibriumDist 𝒰 hBdd m ψ₀ eqPt < δ₀ →
          IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
          Tendsto (fun t ↦ l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt)
            atTop (𝓝 0) := by
  exact Iff.rfl

/-- Global asymptotic stability in `(L²(𝒰))^m` of a spatially homogeneous equilibrium `eqPt` over
all non-negative `H²(𝒰)` initial data (Lyapunov stability together with convergence in `(L²(𝒰))^m`
as `t → ∞` from arbitrary non-negative initial data). -/
def IsGloballyAsymptoticallyStableL2
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (d : ℝ) (F : (Fin m → ℝ) → Fin m → ℝ) (eqPt : Fin m → ℝ) : Prop :=
  IsLyapunovStableL2 𝒰 hBdd m d F eqPt ∧
  ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
    (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
    IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
    Tendsto (fun t ↦ l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt) atTop (𝓝 0)

theorem isGloballyAsymptoticallyStableL2_iff
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))}
    {m : ℕ} {d : ℝ} {F : (Fin m → ℝ) → Fin m → ℝ} {eqPt : Fin m → ℝ} :
    IsGloballyAsymptoticallyStableL2 𝒰 hBdd m d F eqPt ↔
      IsLyapunovStableL2 𝒰 hBdd m d F eqPt ∧
      ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
        (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
        IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
        Tendsto (fun t ↦ l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt)
          atTop (𝓝 0) := by
  exact Iff.rfl

/-- Global asymptotic stability in `(L²(𝒰))^m` of an endemic equilibrium `eqPt` over all
non-negative `H²(𝒰)` initial data whose active infectious compartment `idx` is uniformly bounded
away from zero (`c₀ ≤ ψ₀ idx` a.e. for some `c₀ > 0`), avoiding the invariant drug-free boundary. -/
def IsEndemicGloballyAsymptoticallyStableL2
    (𝒰 : Opens (EuclideanSpace ℝ (Fin 2)))
    (hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (m : ℕ) (d : ℝ) (F : (Fin m → ℝ) → Fin m → ℝ) (idx : Fin m) (eqPt : Fin m → ℝ) : Prop :=
  IsLyapunovStableL2 𝒰 hBdd m d F eqPt ∧
  ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
    (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
    (∃ c₀ : ℝ, 0 < c₀ ∧ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ idx) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
    IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
    Tendsto (fun t ↦ l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt) atTop (𝓝 0)

theorem isEndemicGloballyAsymptoticallyStableL2_iff
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {hBdd : Bornology.IsBounded (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))}
    {m : ℕ} {d : ℝ} {F : (Fin m → ℝ) → Fin m → ℝ} {idx : Fin m} {eqPt : Fin m → ℝ} :
    IsEndemicGloballyAsymptoticallyStableL2 𝒰 hBdd m d F idx eqPt ↔
      IsLyapunovStableL2 𝒰 hBdd m d F eqPt ∧
      ∀ (ψ₀ : Fin m → Wkp volume 𝒰 2 2) (u : Fin m → ℝ → W1p volume 𝒰 2),
        (∀ i, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
        (∃ c₀ : ℝ, 0 < c₀ ∧ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
          ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (Wkp.value 2 (ψ₀ idx) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
        IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u →
        Tendsto (fun t ↦ l2EquilibriumDist 𝒰 hBdd m (fun i ↦ W1p.value (u i t)) eqPt)
          atTop (𝓝 0) := by
  exact Iff.rfl

end Papers.arxiv_2405_15532
