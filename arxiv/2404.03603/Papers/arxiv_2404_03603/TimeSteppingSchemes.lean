module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-eddine Toutlini, Abdelaziz Beljadid, and
   Azzeddine Soulaïmani, "A semi-implicit second-order temporal scheme for solving the pressure
   head-based form of Richards' and advection-dispersion equations", arXiv:2404.03603 (v3),
   https://arxiv.org/abs/2404.03603. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03603.GoverningEquations
public import Papers.arxiv_2404_03603.TruncationError

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Fully Discrete Temporal Schemes, `SILF2` Well-Posedness, and Modified Picard Linearization

Formalization of the uniform time partition, the four second-order temporal discretizations
(`BDF2`, `SBDF2`, `CN2`, and stabilized semi-implicit Leapfrog `SILF2`), the `BDF1` startup step,
the $(\delta, \mu)$ weight correspondence, the coercivity and unique linear solvability of `SILF2`
across unsaturated and saturated zones, the modified Picard linearization with quadratic Taylor
error bound, the $L^2(\Omega)$ stopping criterion, and one-way flow-to-solute coupling from
Toutlini, Beljadid, and Soulaïmani (`arXiv:2404.03603v3`).

## Main declarations

- **Temporal grid & spatial weak operators**: `timeGridPoint`, `timeGridPoint_zero`,
  `timeGridPoint_last`, `timeGridPoint_succ`, `richardsSpatialOp`, `adeSpatialOp`.
- **Fully discrete weak-form schemes**: `bdf2RichardsResidual`, `bdf2ADEResidual`,
  `sbdf2RichardsResidual`, `sbdf2ADEResidual`, `cn2RichardsResidual`, `cn2ADEResidual`,
  `silf2RichardsResidual`, `silf2ADEResidual`, `bdf1RichardsResidual`, `bdf1ADEResidual`,
  `bdf2_matches_deltaMu`, `sbdf2_matches_deltaMu`, `cn2_matches_deltaMu`.
- **`SILF2` linear decomposition & Lax–Milgram well-posedness**: `silf2RichardsBilin`,
  `silf2RichardsLoad`, `silf2RichardsResidual_eq_sub`, `silf2RichardsBilin_self_ge`,
  `existsUnique_silf2RichardsStep`.
- **Modified Picard linearization & one-way coupling**: `modifiedPicardSaturation`,
  `abs_sub_modifiedPicardSaturation_le`, `modifiedPicardBDF2RichardsResidual`,
  `modifiedPicardInit`, `l2IntegralSqOn`, `modifiedPicardStoppingCriterion`,
  `oneWayCoupledStep`.

## Source correspondence

- `Docts/timediscrete.tex` (lines 1–2, Eqs. (3.10)–(3.12), Eq. (3.14), Remark 3.1, Eq. (3.15)):
  `timeGridPoint`, `bdf2RichardsResidual`, `bdf2ADEResidual`, `sbdf2RichardsResidual`,
  `sbdf2ADEResidual`, `cn2RichardsResidual`, `cn2ADEResidual`, `silf2RichardsResidual`,
  `silf2ADEResidual`, `bdf1RichardsResidual`, `bdf1ADEResidual`, `silf2RichardsBilin_self_ge`,
  `existsUnique_silf2RichardsStep`.
- `Docts/linearisation.tex` (Eq. (3.16), line 56, lines 58–65, Eq. (3.18), Remark 3.4):
  `modifiedPicardSaturation`, `abs_sub_modifiedPicardSaturation_le`,
  `modifiedPicardBDF2RichardsResidual`, `modifiedPicardInit`, `l2IntegralSqOn`,
  `modifiedPicardStoppingCriterion`, `oneWayCoupledStep`.
-/

public section

namespace Papers.arxiv_2404_03603

open MeasureTheory
open scoped Matrix

/-! ### Part 1: Uniform Temporal Mesh and Spatial Weak Operators -/

section TemporalGrid

/-- Uniform temporal mesh node $t_n = n \Delta t$ with step size $\Delta t = T / N$. -/
noncomputable def timeGridPoint (T : ℝ) (N n : ℕ) : ℝ := (n : ℝ) * (T / (N : ℝ))

/-- Definitional unfolding of `timeGridPoint`. -/
lemma timeGridPoint_def (T : ℝ) (N n : ℕ) :
    timeGridPoint T N n = (n : ℝ) * (T / (N : ℝ)) := by rfl

/-- Initial time node $t_0 = 0$. -/
@[simp, grind =]
lemma timeGridPoint_zero (T : ℝ) (N : ℕ) : timeGridPoint T N 0 = 0 := by
  simp [timeGridPoint]

/-- Final time node $t_N = T$ whenever $N \ne 0$. -/
lemma timeGridPoint_last (T : ℝ) {N : ℕ} (hN : N ≠ 0) : timeGridPoint T N N = T := by
  rw [timeGridPoint_def]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  exact mul_div_cancel₀ T hN'

/-- One-step recurrence $t_{n+1} = t_n + \Delta t$. -/
lemma timeGridPoint_succ (T : ℝ) (N n : ℕ) :
    timeGridPoint T N (n + 1) = timeGridPoint T N n + T / (N : ℝ) := by
  rw [timeGridPoint_def, timeGridPoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Spatial flux-and-boundary weak operator for Richards' equation:
$\int_\Omega K(\mathbf{x}, \Psi)\nabla(\Psi + z)\cdot\nabla v\,d\mathbf{x} +
\int_\Gamma q_w v\,d\Gamma$. -/
noncomputable def richardsSpatialOp {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψ qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, ∑ i : Fin d,
    (K x (ψ x) * (spatialGrad ψ x i + (EuclideanSpace.single zIdx 1) i)) *
      spatialGrad v x i ∂μ) +
    ∫ x in Γ, qw x * v x ∂μΓ

/-- Definitional unfolding of `richardsSpatialOp`. -/
lemma richardsSpatialOp_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψ qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    richardsSpatialOp μ μΓ Ω Γ K zIdx ψ qw v =
      (∫ x in Ω, ∑ i : Fin d,
        (K x (ψ x) * (spatialGrad ψ x i + (EuclideanSpace.single zIdx 1) i)) *
          spatialGrad v x i ∂μ) +
        ∫ x in Γ, qw x * v x ∂μΓ := by rfl

/-- Spatial flux-and-boundary weak operator for the advection-dispersion equation:
$\int_\Omega [\theta \mathbf{D} \nabla c - c \mathbf{q}]\cdot\nabla v\,d\mathbf{x} +
\int_\Gamma q_c v\,d\Gamma$. -/
noncomputable def adeSpatialOp {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c qc v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, ∑ i : Fin d,
    (θ x * matMulVecEuclidean (D x) (spatialGrad c x) i - c x * q x i) *
      spatialGrad v x i ∂μ) +
    ∫ x in Γ, qc x * v x ∂μΓ

/-- Definitional unfolding of `adeSpatialOp`. -/
lemma adeSpatialOp_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c qc v : EuclideanSpace ℝ (Fin d) → ℝ) :
    adeSpatialOp μ μΓ Ω Γ θ D q c qc v =
      (∫ x in Ω, ∑ i : Fin d,
        (θ x * matMulVecEuclidean (D x) (spatialGrad c x) i - c x * q x i) *
          spatialGrad v x i ∂μ) +
        ∫ x in Γ, qc x * v x ∂μΓ := by rfl

end TemporalGrid

/-! ### Part 2: Fully Discrete Weak-Form Temporal Schemes -/

section DiscreteSchemes

/-- `BDF2` ($\delta = 1, \mu = 0$) discrete weak residual for Richards' equation. -/
noncomputable def bdf2RichardsResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (Snp1 Sn Snm1 ψnp1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, φh x * ((3 * Snp1 x - 4 * Sn x + Snm1 x) / (2 * dt)) * v x ∂μ) +
    richardsSpatialOp μ μΓ Ω Γ K zIdx ψnp1 qw v

/-- Definitional unfolding of `bdf2RichardsResidual`. -/
lemma bdf2RichardsResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (Snp1 Sn Snm1 ψnp1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    bdf2RichardsResidual μ μΓ Ω Γ dt φh K zIdx Snp1 Sn Snm1 ψnp1 qw v =
      (∫ x in Ω, φh x * ((3 * Snp1 x - 4 * Sn x + Snm1 x) / (2 * dt)) * v x ∂μ) +
        richardsSpatialOp μ μΓ Ω Γ K zIdx ψnp1 qw v := by rfl

/-- `BDF2` ($\delta = 1, \mu = 0$) discrete weak residual for the advection-dispersion equation. -/
noncomputable def bdf2ADEResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θnp1 θn θnm1 cnp1 cn cnm1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dnp1 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qnp1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω,
    ((3 * (θnp1 x * cnp1 x) - 4 * (θn x * cn x) + θnm1 x * cnm1 x) / (2 * dt)) * v x ∂μ) +
    adeSpatialOp μ μΓ Ω Γ θnp1 Dnp1 qnp1 cnp1 qc v

/-- Definitional unfolding of `bdf2ADEResidual`. -/
lemma bdf2ADEResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θnp1 θn θnm1 cnp1 cn cnm1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dnp1 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qnp1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) :
    bdf2ADEResidual μ μΓ Ω Γ dt θnp1 θn θnm1 cnp1 cn cnm1 Dnp1 qnp1 qc v =
      (∫ x in Ω,
        ((3 * (θnp1 x * cnp1 x) - 4 * (θn x * cn x) + θnm1 x * cnm1 x) / (2 * dt)) * v x ∂μ) +
        adeSpatialOp μ μΓ Ω Γ θnp1 Dnp1 qnp1 cnp1 qc v := by rfl

/-- `SBDF2` ($\delta = 1, \mu = 1$) discrete weak residual for Richards' equation. -/
noncomputable def sbdf2RichardsResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (Snp1 Sn Snm1 ψnp1 ψn ψnm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, φh x * ((3 * Snp1 x - 4 * Sn x + Snm1 x) / (2 * dt)) * v x ∂μ) +
    2 * richardsSpatialOp μ μΓ Ω Γ K zIdx ψnp1 (fun _ ↦ 0) v -
    2 * richardsSpatialOp μ μΓ Ω Γ K zIdx ψn (fun _ ↦ 0) v +
    richardsSpatialOp μ μΓ Ω Γ K zIdx ψnm1 (fun _ ↦ 0) v +
    ∫ x in Γ, qw x * v x ∂μΓ

/-- Definitional unfolding of `sbdf2RichardsResidual`. -/
lemma sbdf2RichardsResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (Snp1 Sn Snm1 ψnp1 ψn ψnm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    sbdf2RichardsResidual μ μΓ Ω Γ dt φh K zIdx Snp1 Sn Snm1 ψnp1 ψn ψnm1 qw v =
      (∫ x in Ω, φh x * ((3 * Snp1 x - 4 * Sn x + Snm1 x) / (2 * dt)) * v x ∂μ) +
        2 * richardsSpatialOp μ μΓ Ω Γ K zIdx ψnp1 (fun _ ↦ 0) v -
        2 * richardsSpatialOp μ μΓ Ω Γ K zIdx ψn (fun _ ↦ 0) v +
        richardsSpatialOp μ μΓ Ω Γ K zIdx ψnm1 (fun _ ↦ 0) v +
        ∫ x in Γ, qw x * v x ∂μΓ := by rfl

/-- `SBDF2` ($\delta = 1, \mu = 1$) discrete weak residual for the advection-dispersion
equation. -/
noncomputable def sbdf2ADEResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θnp1 θn θnm1 cnp1 cn cnm1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dnp1 Dn Dnm1 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qnp1 qn qnm1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω,
    ((3 * (θnp1 x * cnp1 x) - 4 * (θn x * cn x) + θnm1 x * cnm1 x) / (2 * dt)) * v x ∂μ) +
    2 * adeSpatialOp μ μΓ Ω Γ θnp1 Dnp1 qnp1 cnp1 (fun _ ↦ 0) v -
    2 * adeSpatialOp μ μΓ Ω Γ θn Dn qn cn (fun _ ↦ 0) v +
    adeSpatialOp μ μΓ Ω Γ θnm1 Dnm1 qnm1 cnm1 (fun _ ↦ 0) v +
    ∫ x in Γ, qc x * v x ∂μΓ

/-- Definitional unfolding of `sbdf2ADEResidual`. -/
lemma sbdf2ADEResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θnp1 θn θnm1 cnp1 cn cnm1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dnp1 Dn Dnm1 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qnp1 qn qnm1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) :
    sbdf2ADEResidual μ μΓ Ω Γ dt θnp1 θn θnm1 cnp1 cn cnm1 Dnp1 Dn Dnm1 qnp1 qn qnm1 qc v =
      (∫ x in Ω,
        ((3 * (θnp1 x * cnp1 x) - 4 * (θn x * cn x) + θnm1 x * cnm1 x) / (2 * dt)) * v x ∂μ) +
        2 * adeSpatialOp μ μΓ Ω Γ θnp1 Dnp1 qnp1 cnp1 (fun _ ↦ 0) v -
        2 * adeSpatialOp μ μΓ Ω Γ θn Dn qn cn (fun _ ↦ 0) v +
        adeSpatialOp μ μΓ Ω Γ θnm1 Dnm1 qnm1 cnm1 (fun _ ↦ 0) v +
        ∫ x in Γ, qc x * v x ∂μΓ := by rfl

/-- `CN2` ($\delta = 1 / 2, \mu = 0$) discrete weak residual for Richards' equation. -/
noncomputable def cn2RichardsResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (Snp1 Sn ψnp1 ψn qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, φh x * ((Snp1 x - Sn x) / dt) * v x ∂μ) +
    (1 / 2) * richardsSpatialOp μ μΓ Ω Γ K zIdx ψnp1 (fun _ ↦ 0) v +
    (1 / 2) * richardsSpatialOp μ μΓ Ω Γ K zIdx ψn (fun _ ↦ 0) v +
    ∫ x in Γ, qw x * v x ∂μΓ

/-- Definitional unfolding of `cn2RichardsResidual`. -/
lemma cn2RichardsResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (Snp1 Sn ψnp1 ψn qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    cn2RichardsResidual μ μΓ Ω Γ dt φh K zIdx Snp1 Sn ψnp1 ψn qw v =
      (∫ x in Ω, φh x * ((Snp1 x - Sn x) / dt) * v x ∂μ) +
        (1 / 2) * richardsSpatialOp μ μΓ Ω Γ K zIdx ψnp1 (fun _ ↦ 0) v +
        (1 / 2) * richardsSpatialOp μ μΓ Ω Γ K zIdx ψn (fun _ ↦ 0) v +
        ∫ x in Γ, qw x * v x ∂μΓ := by rfl

/-- `CN2` ($\delta = 1 / 2, \mu = 0$) discrete weak residual for the advection-dispersion
equation. -/
noncomputable def cn2ADEResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θnp1 θn cnp1 cn : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dnp1 Dn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qnp1 qn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, ((θnp1 x * cnp1 x - θn x * cn x) / dt) * v x ∂μ) +
    (1 / 2) * adeSpatialOp μ μΓ Ω Γ θnp1 Dnp1 qnp1 cnp1 (fun _ ↦ 0) v +
    (1 / 2) * adeSpatialOp μ μΓ Ω Γ θn Dn qn cn (fun _ ↦ 0) v +
    ∫ x in Γ, qc x * v x ∂μΓ

/-- Definitional unfolding of `cn2ADEResidual`. -/
lemma cn2ADEResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θnp1 θn cnp1 cn : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dnp1 Dn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qnp1 qn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) :
    cn2ADEResidual μ μΓ Ω Γ dt θnp1 θn cnp1 cn Dnp1 Dn qnp1 qn qc v =
      (∫ x in Ω, ((θnp1 x * cnp1 x - θn x * cn x) / dt) * v x ∂μ) +
        (1 / 2) * adeSpatialOp μ μΓ Ω Γ θnp1 Dnp1 qnp1 cnp1 (fun _ ↦ 0) v +
        (1 / 2) * adeSpatialOp μ μΓ Ω Γ θn Dn qn cn (fun _ ↦ 0) v +
        ∫ x in Γ, qc x * v x ∂μΓ := by rfl

/-- `SILF2` ($\nu$-stabilized semi-implicit Leapfrog) discrete weak residual for the pressure-head
Richards equation. -/
noncomputable def silf2RichardsResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψnp1 ψn ψnm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, φh x * dSnh x * ((ψnp1 x - ψnm1 x) / (2 * dt)) * v x ∂μ) +
    (∫ x in Ω, ∑ i : Fin d,
      (K x (ψn x) *
        (spatialGrad (fun y ↦ ψn y + ν * (ψnp1 y - 2 * ψn y + ψnm1 y)) x i +
          (EuclideanSpace.single zIdx 1) i)) *
        spatialGrad v x i ∂μ) +
    ∫ x in Γ, qw x * v x ∂μΓ

/-- `SILF2` ($\nu$-stabilized semi-implicit Leapfrog) discrete weak residual for the
advection-dispersion equation. -/
noncomputable def silf2ADEResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (θnp1 θn θnm1 cnp1 cn cnm1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, ((θnp1 x * cnp1 x - θnm1 x * cnm1 x) / (2 * dt)) * v x ∂μ) +
    (∫ x in Ω, ∑ i : Fin d,
      (θn x * matMulVecEuclidean (Dn x)
          (spatialGrad (fun y ↦ cn y + ν * (cnp1 y - 2 * cn y + cnm1 y)) x) i -
        qn x i * (cn x + ν * (cnp1 x - 2 * cn x + cnm1 x))) *
        spatialGrad v x i ∂μ) +
    ∫ x in Γ, qc x * v x ∂μΓ

/-- Definitional unfolding of `silf2ADEResidual`. -/
lemma silf2ADEResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (θnp1 θn θnm1 cnp1 cn cnm1 : EuclideanSpace ℝ (Fin d) → ℝ)
    (Dn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (qn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) :
    silf2ADEResidual μ μΓ Ω Γ dt ν θnp1 θn θnm1 cnp1 cn cnm1 Dn qn qc v =
      (∫ x in Ω, ((θnp1 x * cnp1 x - θnm1 x * cnm1 x) / (2 * dt)) * v x ∂μ) +
        (∫ x in Ω, ∑ i : Fin d,
          (θn x * matMulVecEuclidean (Dn x)
              (spatialGrad (fun y ↦ cn y + ν * (cnp1 y - 2 * cn y + cnm1 y)) x) i -
            qn x i * (cn x + ν * (cnp1 x - 2 * cn x + cnm1 x))) *
            spatialGrad v x i ∂μ) +
        ∫ x in Γ, qc x * v x ∂μΓ := by rfl

/-- `BDF1` (Backward Euler) first-step startup weak residual for Richards' equation. -/
noncomputable def bdf1RichardsResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (S1 S0 ψ1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, φh x * ((S1 x - S0 x) / dt) * v x ∂μ) +
    richardsSpatialOp μ μΓ Ω Γ K zIdx ψ1 qw v

/-- Definitional unfolding of `bdf1RichardsResidual`. -/
lemma bdf1RichardsResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (S1 S0 ψ1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    bdf1RichardsResidual μ μΓ Ω Γ dt φh K zIdx S1 S0 ψ1 qw v =
      (∫ x in Ω, φh x * ((S1 x - S0 x) / dt) * v x ∂μ) +
        richardsSpatialOp μ μΓ Ω Γ K zIdx ψ1 qw v := by rfl

/-- `BDF1` (Backward Euler) first-step startup weak residual for the advection-dispersion
equation. -/
noncomputable def bdf1ADEResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θ1 θ0 c1 c0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (D1 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, ((θ1 x * c1 x - θ0 x * c0 x) / dt) * v x ∂μ) +
    adeSpatialOp μ μΓ Ω Γ θ1 D1 q1 c1 qc v

/-- Definitional unfolding of `bdf1ADEResidual`. -/
lemma bdf1ADEResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (θ1 θ0 c1 c0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (D1 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (qc v : EuclideanSpace ℝ (Fin d) → ℝ) :
    bdf1ADEResidual μ μΓ Ω Γ dt θ1 θ0 c1 c0 D1 q1 qc v =
      (∫ x in Ω, ((θ1 x * c1 x - θ0 x * c0 x) / dt) * v x ∂μ) +
        adeSpatialOp μ μΓ Ω Γ θ1 D1 q1 c1 qc v := by rfl

/-- The temporal difference and spatial weights of `BDF2` match `deltaMuMultistep 1 0`. -/
theorem bdf2_matches_deltaMu (Snp1 Sn Snm1 Fnp1 Fn Fnm1 dt : ℝ) :
    ((deltaMuMultistep 1 0).alpha 2 * Snp1 + (deltaMuMultistep 1 0).alpha 1 * Sn +
        (deltaMuMultistep 1 0).alpha 0 * Snm1) / dt =
      (3 * Snp1 - 4 * Sn + Snm1) / (2 * dt) ∧
      (deltaMuMultistep 1 0).beta 2 * Fnp1 + (deltaMuMultistep 1 0).beta 1 * Fn +
        (deltaMuMultistep 1 0).beta 0 * Fnm1 = Fnp1 := by
  simp only [deltaMuMultistep_alpha_zero, deltaMuMultistep_alpha_one, deltaMuMultistep_alpha_two,
    deltaMuMultistep_beta_zero, deltaMuMultistep_beta_one, deltaMuMultistep_beta_two]
  constructor <;> ring

/-- The temporal difference and spatial weights of `SBDF2` match `deltaMuMultistep 1 1`. -/
theorem sbdf2_matches_deltaMu (Snp1 Sn Snm1 Fnp1 Fn Fnm1 dt : ℝ) :
    ((deltaMuMultistep 1 1).alpha 2 * Snp1 + (deltaMuMultistep 1 1).alpha 1 * Sn +
        (deltaMuMultistep 1 1).alpha 0 * Snm1) / dt =
      (3 * Snp1 - 4 * Sn + Snm1) / (2 * dt) ∧
      (deltaMuMultistep 1 1).beta 2 * Fnp1 + (deltaMuMultistep 1 1).beta 1 * Fn +
        (deltaMuMultistep 1 1).beta 0 * Fnm1 = 2 * Fnp1 - 2 * Fn + Fnm1 := by
  simp only [deltaMuMultistep_alpha_zero, deltaMuMultistep_alpha_one, deltaMuMultistep_alpha_two,
    deltaMuMultistep_beta_zero, deltaMuMultistep_beta_one, deltaMuMultistep_beta_two]
  constructor <;> ring

/-- The temporal difference and spatial weights of `CN2` match `deltaMuMultistep (1 / 2) 0`. -/
theorem cn2_matches_deltaMu (Snp1 Sn Snm1 Fnp1 Fn Fnm1 dt : ℝ) :
    ((deltaMuMultistep (1 / 2) 0).alpha 2 * Snp1 + (deltaMuMultistep (1 / 2) 0).alpha 1 * Sn +
        (deltaMuMultistep (1 / 2) 0).alpha 0 * Snm1) / dt =
      (Snp1 - Sn) / dt ∧
      (deltaMuMultistep (1 / 2) 0).beta 2 * Fnp1 + (deltaMuMultistep (1 / 2) 0).beta 1 * Fn +
        (deltaMuMultistep (1 / 2) 0).beta 0 * Fnm1 = (1 / 2) * Fnp1 + (1 / 2) * Fn := by
  simp only [deltaMuMultistep_alpha_zero, deltaMuMultistep_alpha_one, deltaMuMultistep_alpha_two,
    deltaMuMultistep_beta_zero, deltaMuMultistep_beta_one, deltaMuMultistep_beta_two]
  constructor <;> ring

end DiscreteSchemes

/-! ### Part 3: Coercivity and Linear Well-Posedness of `SILF2` -/

section SILF2WellPosedness

/-- Symmetric linear bilinear form governing the unknown $\Psi_h^{n+1}$ at each `SILF2` step:
$a_{\mathrm{SILF2}}(u, v) = \frac{1}{2\Delta t}\int_\Omega \phi_h \dot{S}_h^n u v\,d\mathbf{x} +
\nu \int_\Omega K(\Psi_h^n)\nabla u \cdot \nabla v\,d\mathbf{x}$. -/
noncomputable def silf2RichardsBilin {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ψn u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / (2 * dt)) * (∫ x in Ω, φh x * dSnh x * u x * v x ∂μ) +
    ν * ∫ x in Ω, ∑ i : Fin d, K x (ψn x) * spatialGrad u x i * spatialGrad v x i ∂μ

/-- Definitional unfolding of `silf2RichardsBilin`. -/
lemma silf2RichardsBilin_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ψn u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    silf2RichardsBilin μ Ω dt ν φh dSnh K ψn u v =
      (1 / (2 * dt)) * (∫ x in Ω, φh x * dSnh x * u x * v x ∂μ) +
        ν * ∫ x in Ω, ∑ i : Fin d, K x (ψn x) * spatialGrad u x i * spatialGrad v x i ∂μ := by
  rfl

/-- Known right-hand side functional at each `SILF2` step assembling the $t_{n-1}$ mass term,
explicit gravity and previous-level stiffness terms, and boundary flux $q_w$. -/
noncomputable def silf2RichardsLoad {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψn ψnm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / (2 * dt)) * (∫ x in Ω, φh x * dSnh x * ψnm1 x * v x ∂μ) -
    (∫ x in Ω, ∑ i : Fin d,
      (K x (ψn x) *
        (spatialGrad (fun y ↦ ψn y + ν * (-2 * ψn y + ψnm1 y)) x i +
          (EuclideanSpace.single zIdx 1) i)) *
        spatialGrad v x i ∂μ) -
    ∫ x in Γ, qw x * v x ∂μΓ

/-- Definitional unfolding of `silf2RichardsLoad`. -/
lemma silf2RichardsLoad_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψn ψnm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    silf2RichardsLoad μ μΓ Ω Γ dt ν φh dSnh K zIdx ψn ψnm1 qw v =
      (1 / (2 * dt)) * (∫ x in Ω, φh x * dSnh x * ψnm1 x * v x ∂μ) -
        (∫ x in Ω, ∑ i : Fin d,
          (K x (ψn x) *
            (spatialGrad (fun y ↦ ψn y + ν * (-2 * ψn y + ψnm1 y)) x i +
              (EuclideanSpace.single zIdx 1) i)) *
            spatialGrad v x i ∂μ) -
        ∫ x in Γ, qw x * v x ∂μΓ := by rfl

/-- Exact linear decomposition `silf2RichardsResidual = silf2RichardsBilin - silf2RichardsLoad`
for smooth trial functions. -/
theorem silf2RichardsResidual_eq_sub {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψnp1 ψn ψnm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψnp1 : ∀ x, DifferentiableAt ℝ ψnp1 x)
    (hψn : ∀ x, DifferentiableAt ℝ ψn x)
    (hψnm1 : ∀ x, DifferentiableAt ℝ ψnm1 x)
    (hInt1 : IntegrableOn (fun x ↦ φh x * dSnh x * ψnp1 x * v x) Ω μ)
    (hInt2 : IntegrableOn (fun x ↦ φh x * dSnh x * ψnm1 x * v x) Ω μ)
    (hInt3 : IntegrableOn (fun x ↦ ∑ i : Fin d,
      K x (ψn x) * spatialGrad ψnp1 x i * spatialGrad v x i) Ω μ)
    (hInt4 : IntegrableOn (fun x ↦ ∑ i : Fin d,
      (K x (ψn x) *
        (spatialGrad (fun y ↦ ψn y + ν * (-2 * ψn y + ψnm1 y)) x i +
          (EuclideanSpace.single zIdx 1) i)) *
        spatialGrad v x i) Ω μ) :
    silf2RichardsResidual μ μΓ Ω Γ dt ν φh dSnh K zIdx ψnp1 ψn ψnm1 qw v =
      silf2RichardsBilin μ Ω dt ν φh dSnh K ψn ψnp1 v -
        silf2RichardsLoad μ μΓ Ω Γ dt ν φh dSnh K zIdx ψn ψnm1 qw v := by
  have hmass_eq :
      (fun x ↦ φh x * dSnh x * ((ψnp1 x - ψnm1 x) / (2 * dt)) * v x) =
      fun x ↦ (1 / (2 * dt)) * (φh x * dSnh x * ψnp1 x * v x) -
        (1 / (2 * dt)) * (φh x * dSnh x * ψnm1 x * v x) := by
    ext x; ring
  have hmass :
      (∫ x in Ω, φh x * dSnh x * ((ψnp1 x - ψnm1 x) / (2 * dt)) * v x ∂μ) =
      (1 / (2 * dt)) * (∫ x in Ω, φh x * dSnh x * ψnp1 x * v x ∂μ) -
        (1 / (2 * dt)) * (∫ x in Ω, φh x * dSnh x * ψnm1 x * v x ∂μ) := by
    rw [hmass_eq, integral_sub (hInt1.const_mul _) (hInt2.const_mul _),
      integral_const_mul, integral_const_mul]
  have hstiff_eq :
      (fun x ↦ ∑ i : Fin d,
        (K x (ψn x) *
          (spatialGrad (fun y ↦ ψn y + ν * (ψnp1 y - 2 * ψn y + ψnm1 y)) x i +
            (EuclideanSpace.single zIdx 1) i)) *
          spatialGrad v x i) =
      fun x ↦
        ν * (∑ i : Fin d, K x (ψn x) * spatialGrad ψnp1 x i * spatialGrad v x i) +
        (∑ i : Fin d,
          (K x (ψn x) *
            (spatialGrad (fun y ↦ ψn y + ν * (-2 * ψn y + ψnm1 y)) x i +
              (EuclideanSpace.single zIdx 1) i)) *
            spatialGrad v x i) := by
    ext x
    have hfun : (fun y ↦ ψn y + ν * (ψnp1 y - 2 * ψn y + ψnm1 y)) =
        fun y ↦ ν * ψnp1 y + (ψn y + ν * (-2 * ψn y + ψnm1 y)) := by
      ext y; ring
    have hd_a : DifferentiableAt ℝ (fun y ↦ ν * ψnp1 y) x :=
      (hψnp1 x).const_mul ν
    have hd_b : DifferentiableAt ℝ (fun y ↦ ψn y + ν * (-2 * ψn y + ψnm1 y)) x :=
      (hψn x).add (((hψn x).const_mul (-2)).add (hψnm1 x) |>.const_mul ν)
    have hgrad_a : spatialGrad (fun y ↦ ν * ψnp1 y) x = ν • spatialGrad ψnp1 x := by
      ext i
      have hda : HasDerivAt (fun r : ℝ ↦ ν * r) ν (ψnp1 x) := by
        simpa using (hasDerivAt_id (ψnp1 x)).const_mul ν
      have hc := congr_fun (congr_arg WithLp.ofLp (spatialGrad_comp hda (hψnp1 x))) i
      simpa using hc
    rw [hfun, spatialGrad_add hd_a hd_b, hgrad_a, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hstiff :
      (∫ x in Ω, ∑ i : Fin d,
        (K x (ψn x) *
          (spatialGrad (fun y ↦ ψn y + ν * (ψnp1 y - 2 * ψn y + ψnm1 y)) x i +
            (EuclideanSpace.single zIdx 1) i)) *
          spatialGrad v x i ∂μ) =
      ν * (∫ x in Ω, ∑ i : Fin d, K x (ψn x) * spatialGrad ψnp1 x i * spatialGrad v x i ∂μ) +
        (∫ x in Ω, ∑ i : Fin d,
          (K x (ψn x) *
            (spatialGrad (fun y ↦ ψn y + ν * (-2 * ψn y + ψnm1 y)) x i +
              (EuclideanSpace.single zIdx 1) i)) *
            spatialGrad v x i ∂μ) := by
    rw [hstiff_eq, integral_add (hInt3.const_mul ν) hInt4, integral_const_mul]
  rw [silf2RichardsResidual, silf2RichardsBilin, silf2RichardsLoad, hmass, hstiff]; ring

/-- Diagonal coercivity of `silf2RichardsBilin` across both unsaturated ($\dot{S}_h^n > 0$) and
saturated ($S = 1, \dot{S}_h^n = 0$) regimes: for $\Delta t > 0$, $\nu > 0$, $\phi_h \ge 0$,
$\dot{S}_h^n \ge 0$, $K(\Psi_h^n) \ge K_{\min} > 0$, and a Poincaré bound
$\int_\Omega v^2\,d\mathbf{x} \le C_P \int_\Omega |\nabla v|^2\,d\mathbf{x}$ ($C_P \ge 0$),
$a_{\mathrm{SILF2}}(v, v) \ge \frac{\nu K_{\min}}{1 + C_P} \int_\Omega (v^2 + |\nabla v|^2)\,
d\mathbf{x}$. -/
theorem silf2RichardsBilin_self_ge {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {dt ν Kmin CP : ℝ} (hdt : 0 < dt) (hν : 0 < ν) (hKmin : 0 < Kmin) (hCP : 0 ≤ CP)
    {φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψn v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ x ∈ Ω, 0 ≤ φh x)
    (hdS : ∀ x ∈ Ω, 0 ≤ dSnh x)
    (hK : ∀ x ∈ Ω, Kmin ≤ K x (ψn x))
    (hIntGrad : IntegrableOn (fun x ↦ ∑ i : Fin d, spatialGrad v x i ^ 2) Ω μ)
    (hIntStiff : IntegrableOn
      (fun x ↦ ∑ i : Fin d, K x (ψn x) * spatialGrad v x i * spatialGrad v x i) Ω μ)
    (hPoincare : (∫ x in Ω, v x ^ 2 ∂μ) ≤ CP * ∫ x in Ω, ∑ i : Fin d, spatialGrad v x i ^ 2 ∂μ) :
    (ν * Kmin / (1 + CP)) *
        ((∫ x in Ω, v x ^ 2 ∂μ) + ∫ x in Ω, ∑ i : Fin d, spatialGrad v x i ^ 2 ∂μ) ≤
      silf2RichardsBilin μ Ω dt ν φh dSnh K ψn v v := by
  have hmass_nn : 0 ≤ (1 / (2 * dt)) * (∫ x in Ω, φh x * dSnh x * v x * v x ∂μ) := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg hΩ fun x hx ↦ ?_)
    have hsq : 0 ≤ v x * v x := mul_self_nonneg (v x)
    have hmul : 0 ≤ φh x * dSnh x * (v x * v x) :=
      mul_nonneg (mul_nonneg (hφ x hx) (hdS x hx)) hsq
    linarith [show φh x * dSnh x * v x * v x = φh x * dSnh x * (v x * v x) by ring]
  have hstiff_ge : Kmin * (∫ x in Ω, ∑ i : Fin d, spatialGrad v x i ^ 2 ∂μ) ≤
      ∫ x in Ω, ∑ i : Fin d, K x (ψn x) * spatialGrad v x i * spatialGrad v x i ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hIntGrad.const_mul Kmin) hIntStiff hΩ fun x hx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : 0 ≤ spatialGrad v x i ^ 2 := sq_nonneg _
    have hle := mul_le_mul_of_nonneg_right (hK x hx) hsq
    linarith [show K x (ψn x) * spatialGrad v x i ^ 2 =
      K x (ψn x) * spatialGrad v x i * spatialGrad v x i by ring]
  have h1CP : 0 < 1 + CP := by linarith
  have hH1_le :
      (∫ x in Ω, v x ^ 2 ∂μ) + (∫ x in Ω, ∑ i : Fin d, spatialGrad v x i ^ 2 ∂μ) ≤
        (1 + CP) * ∫ x in Ω, ∑ i : Fin d, spatialGrad v x i ^ 2 ∂μ := by
    linarith
  have hdiv :
      (ν * Kmin / (1 + CP)) *
          ((∫ x in Ω, v x ^ 2 ∂μ) + ∫ x in Ω, ∑ i : Fin d, spatialGrad v x i ^ 2 ∂μ) ≤
        ν * (Kmin * ∫ x in Ω, ∑ i : Fin d, spatialGrad v x i ^ 2 ∂μ) := by
    have hmul := mul_le_mul_of_nonneg_left hH1_le (by positivity : 0 ≤ ν * Kmin / (1 + CP))
    refine hmul.trans_eq ?_
    field_simp [h1CP.ne']
  rw [silf2RichardsBilin]
  nlinarith [mul_le_mul_of_nonneg_left hstiff_ge hν.le]

/-- Unique solvability of the linear `SILF2` elliptic step at each time level $n \ge 1$ on any
Hilbert finite element space $V$ equipped with a linear inclusion into $H^1_0(\Omega)$ whose
inner-product norm squared equals the $H^1(\Omega)$ Sobolev energy, covering both unsaturated
($\dot{S}_h^n > 0$) and saturated ($S = 1, \dot{S}_h^n = 0$) regimes via Lax–Milgram. -/
theorem existsUnique_silf2RichardsStep {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ V)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {dt ν Kmin CP : ℝ} (hdt : 0 < dt) (hν : 0 < ν) (hKmin : 0 < Kmin) (hCP : 0 ≤ CP)
    {φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ψn : EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ u v : V, B u v = silf2RichardsBilin μ Ω dt ν φh dSnh K ψn (ι u) (ι v))
    (hNorm : ∀ v : V,
      ‖v‖ ^ 2 = (∫ x in Ω, ι v x ^ 2 ∂μ) +
        ∫ x in Ω, ∑ i : Fin d, spatialGrad (ι v) x i ^ 2 ∂μ)
    (hφ : ∀ x ∈ Ω, 0 ≤ φh x)
    (hdS : ∀ x ∈ Ω, 0 ≤ dSnh x)
    (hK : ∀ x ∈ Ω, Kmin ≤ K x (ψn x))
    (hIntGrad : ∀ v : V, IntegrableOn (fun x ↦ ∑ i : Fin d, spatialGrad (ι v) x i ^ 2) Ω μ)
    (hIntStiff : ∀ v : V, IntegrableOn
      (fun x ↦ ∑ i : Fin d, K x (ψn x) * spatialGrad (ι v) x i * spatialGrad (ι v) x i) Ω μ)
    (hPoincare : ∀ v : V,
      (∫ x in Ω, ι v x ^ 2 ∂μ) ≤ CP * ∫ x in Ω, ∑ i : Fin d, spatialGrad (ι v) x i ^ 2 ∂μ) :
    ∃! u : V, ∀ v : V, B u v = ℓ v := by
  have hCoerc : IsCoercive B := by
    refine ⟨ν * Kmin / (1 + CP), by positivity, fun v ↦ ?_⟩
    rw [hB v v, mul_assoc, ← sq, hNorm v]
    exact silf2RichardsBilin_self_ge hΩ hdt hν hKmin hCP hφ hdS hK (hIntGrad v) (hIntStiff v)
      (hPoincare v)
  exact hCoerc.existsUnique_forall_eq ℓ

end SILF2WellPosedness

/-! ### Part 4: Modified Picard Linearization and One-Way Coupling -/

section ModifiedPicard

/-- First-order Taylor saturation linearization
$S_{\mathrm{MP}}^{n+1, m+1} = S(\Psi^{n+1, m}) + \dot{S}(\Psi^{n+1, m})(\Psi^{n+1, m+1} -
\Psi^{n+1, m})$ used in the modified Picard method. -/
def modifiedPicardSaturation (S dS ψm ψmp1 : ℝ) : ℝ :=
  S + dS * (ψmp1 - ψm)

/-- Definitional unfolding of `modifiedPicardSaturation`. -/
lemma modifiedPicardSaturation_def (S dS ψm ψmp1 : ℝ) :
    modifiedPicardSaturation S dS ψm ψmp1 = S + dS * (ψmp1 - ψm) := by rfl

/-- Quadratic Taylor remainder bound $|S(\Psi^{n+1, m+1}) - (S(\Psi^{n+1, m}) +
\dot{S}(\Psi^{n+1, m})(\Psi^{n+1, m+1} - \Psi^{n+1, m}))| \le \frac{1}{2} M_2 |\Psi^{n+1, m+1} -
\Psi^{n+1, m}|^2$ for any retention law $S$ that is $C^2$ on $[\Psi^{n+1, m}, \Psi^{n+1, m+1}]$ and
differentiable at $\Psi^{n+1, m}$. -/
theorem abs_sub_modifiedPicardSaturation_le {S : ℝ → ℝ} {ψm ψmp1 M₂ : ℝ}
    (hS : ContDiffOn ℝ (2 : ℕ) S (Set.uIcc ψm ψmp1))
    (hdS : DifferentiableAt ℝ S ψm)
    (hM₂ : ∀ ξ ∈ Set.uIcc ψm ψmp1, |iteratedDeriv 2 S ξ| ≤ M₂) :
    |S ψmp1 - modifiedPicardSaturation (S ψm) (deriv S ψm) ψm ψmp1| ≤
      (1 / 2) * M₂ * |ψmp1 - ψm| ^ 2 := by
  rcases eq_or_ne ψm ψmp1 with rfl | hne
  · simp [modifiedPicardSaturation]
  · obtain ⟨ξ, hξ, hlag⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hS
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hlag
    have hd1 : derivWithin S (Set.uIcc ψm ψmp1) ψm = deriv S ψm :=
      hdS.derivWithin (uniqueDiffOn_uIcc hne ψm Set.left_mem_uIcc)
    simp only [Nat.factorial, Nat.cast_one, pow_zero, pow_one, smul_eq_mul,
      iteratedDerivWithin_zero, iteratedDerivWithin_one, hd1] at hlag
    have hdiff : S ψmp1 - modifiedPicardSaturation (S ψm) (deriv S ψm) ψm ψmp1 =
        iteratedDeriv 2 S ξ * (ψmp1 - ψm) ^ 2 / 2 := by
      rw [modifiedPicardSaturation_def]; linear_combination hlag
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_pow]
    have hξ_mem : ξ ∈ Set.uIcc ψm ψmp1 := Set.Ioo_subset_Icc_self hξ
    have h1 := mul_le_mul_of_nonneg_right (hM₂ ξ hξ_mem) (sq_nonneg |ψmp1 - ψm|)
    linarith

/-- Modified Picard linearized `BDF2` weak residual at iteration $m + 1$ with frozen
conductivity $K(\mathbf{x}, \Psi_h^{n+1, m})$ and linearized saturation
$S(\Psi_h^{n+1, m}) + \dot{S}(\Psi_h^{n+1, m})(\Psi_h^{n+1, m+1} - \Psi_h^{n+1, m})$. -/
noncomputable def modifiedPicardBDF2RichardsResidual {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (S dS : ℝ → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψmp1 ψm Sn Snm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, φh x *
    ((3 * modifiedPicardSaturation (S (ψm x)) (dS (ψm x)) (ψm x) (ψmp1 x) -
      4 * Sn x + Snm1 x) / (2 * dt)) * v x ∂μ) +
    (∫ x in Ω, ∑ i : Fin d,
      (K x (ψm x) * (spatialGrad ψmp1 x i + (EuclideanSpace.single zIdx 1) i)) *
        spatialGrad v x i ∂μ) +
    ∫ x in Γ, qw x * v x ∂μΓ

/-- Definitional unfolding of `modifiedPicardBDF2RichardsResidual`. -/
lemma modifiedPicardBDF2RichardsResidual_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (φh : EuclideanSpace ℝ (Fin d) → ℝ)
    (S dS : ℝ → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (ψmp1 ψm Sn Snm1 qw v : EuclideanSpace ℝ (Fin d) → ℝ) :
    modifiedPicardBDF2RichardsResidual μ μΓ Ω Γ dt φh S dS K zIdx ψmp1 ψm Sn Snm1 qw v =
      (∫ x in Ω, φh x *
        ((3 * modifiedPicardSaturation (S (ψm x)) (dS (ψm x)) (ψm x) (ψmp1 x) -
          4 * Sn x + Snm1 x) / (2 * dt)) * v x ∂μ) +
        (∫ x in Ω, ∑ i : Fin d,
          (K x (ψm x) * (spatialGrad ψmp1 x i + (EuclideanSpace.single zIdx 1) i)) *
            spatialGrad v x i ∂μ) +
        ∫ x in Γ, qw x * v x ∂μΓ := by rfl

/-- Modified Picard initial guess $\Psi^{n+1, 0} = \Psi^n$ from the previous time level. -/
def modifiedPicardInit {α : Type*} (ψn : α → ℝ) : α → ℝ := ψn

/-- Definitional unfolding of `modifiedPicardInit`. -/
lemma modifiedPicardInit_def {α : Type*} (ψn : α → ℝ) : modifiedPicardInit ψn = ψn := by rfl

/-- Squared $L^2(\Omega)$ integral $\int_\Omega |u(\mathbf{x})|^2\,d\mathbf{x}$. -/
noncomputable def l2IntegralSqOn {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, |u x| ^ 2 ∂μ

/-- Definitional unfolding of `l2IntegralSqOn`. -/
lemma l2IntegralSqOn_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2IntegralSqOn μ Ω u = ∫ x in Ω, |u x| ^ 2 ∂μ := by rfl

/-- Modified Picard stopping criterion $\|\Psi^{n+1, m+1} - \Psi^{n+1, m}\|_{L^2(\Omega)} \le
\epsilon$ ($0 < \epsilon$) for $\Psi^{n+1, m+1} - \Psi^{n+1, m} \in L^2(\Omega)$, expressed as
$\int_\Omega |\Psi^{n+1, m+1} - \Psi^{n+1, m}|^2\,d\mathbf{x} \le \epsilon^2$. -/
def modifiedPicardStoppingCriterion {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψmp1 ψm : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ MemLp (fun x ↦ ψmp1 x - ψm x) 2 (μ.restrict Ω) ∧
    l2IntegralSqOn μ Ω (fun x ↦ ψmp1 x - ψm x) ≤ ε ^ 2

/-- Definitional unfolding of `modifiedPicardStoppingCriterion`. -/
lemma modifiedPicardStoppingCriterion_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψmp1 ψm : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) :
    modifiedPicardStoppingCriterion μ Ω ψmp1 ψm ε =
      (0 < ε ∧ MemLp (fun x ↦ ψmp1 x - ψm x) 2 (μ.restrict Ω) ∧
        l2IntegralSqOn μ Ω (fun x ↦ ψmp1 x - ψm x) ≤ ε ^ 2) := by rfl

/-- Sequential one-way coupling condition at time step $n + 1$ ($\Delta t > 0$): first the
Richards equation determines $(\Psi_h^{n+1}, \theta_h^{n+1}, \mathbf{q}_h^{n+1})$, and then the
linear advection-dispersion equation determines $c_h^{n+1}$ using the computed water content and
Darcy flux, with all volume and boundary residual integrands integrable. -/
def oneWayCoupledStep {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (θLaw : ℝ → ℝ)
    (DLaw : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ψnp1 ψn ψnm1 cnp1 cn cnm1 qw qc : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < dt ∧
  let θnp1 := fun x ↦ θLaw (ψnp1 x)
  let θn := fun x ↦ θLaw (ψn x)
  let θnm1 := fun x ↦ θLaw (ψnm1 x)
  let Dn := fun x ↦ DLaw (θn x) (darcyFlux (fun y ↦ K y (ψn y)) zIdx ψn x)
  let qn := darcyFlux (fun y ↦ K y (ψn y)) zIdx ψn
  ∀ vh ∈ Vh,
    IntegrableOn (fun x ↦ φh x * dSnh x * ((ψnp1 x - ψnm1 x) / (2 * dt)) * vh x) Ω μ ∧
      IntegrableOn (fun x ↦ ∑ i : Fin d,
        (K x (ψn x) *
          (spatialGrad (fun y ↦ ψn y + ν * (ψnp1 y - 2 * ψn y + ψnm1 y)) x i +
            (EuclideanSpace.single zIdx 1) i)) *
          spatialGrad vh x i) Ω μ ∧
      IntegrableOn (fun x ↦ qw x * vh x) Γ μΓ ∧
      IntegrableOn (fun x ↦ ((θnp1 x * cnp1 x - θnm1 x * cnm1 x) / (2 * dt)) * vh x) Ω μ ∧
      IntegrableOn (fun x ↦ ∑ i : Fin d,
        (θn x * matMulVecEuclidean (Dn x)
            (spatialGrad (fun y ↦ cn y + ν * (cnp1 y - 2 * cn y + cnm1 y)) x) i -
          qn x i * (cn x + ν * (cnp1 x - 2 * cn x + cnm1 x))) *
          spatialGrad vh x i) Ω μ ∧
      IntegrableOn (fun x ↦ qc x * vh x) Γ μΓ ∧
      silf2RichardsResidual μ μΓ Ω Γ dt ν φh dSnh K zIdx ψnp1 ψn ψnm1 qw vh = 0 ∧
        silf2ADEResidual μ μΓ Ω Γ dt ν θnp1 θn θnm1 cnp1 cn cnm1 Dn qn qc vh = 0

/-- Definitional unfolding of `oneWayCoupledStep`. -/
lemma oneWayCoupledStep_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ μΓ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω Γ : Set (EuclideanSpace ℝ (Fin d)))
    (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (dt ν : ℝ) (φh dSnh : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (zIdx : Fin d)
    (θLaw : ℝ → ℝ)
    (DLaw : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ψnp1 ψn ψnm1 cnp1 cn cnm1 qw qc : EuclideanSpace ℝ (Fin d) → ℝ) :
    oneWayCoupledStep μ μΓ Ω Γ Vh dt ν φh dSnh K zIdx θLaw DLaw ψnp1 ψn ψnm1 cnp1 cn cnm1 qw qc =
      (0 < dt ∧
       let θnp1 := fun x ↦ θLaw (ψnp1 x)
       let θn := fun x ↦ θLaw (ψn x)
       let θnm1 := fun x ↦ θLaw (ψnm1 x)
       let Dn := fun x ↦ DLaw (θn x) (darcyFlux (fun y ↦ K y (ψn y)) zIdx ψn x)
       let qn := darcyFlux (fun y ↦ K y (ψn y)) zIdx ψn
       ∀ vh ∈ Vh,
         IntegrableOn (fun x ↦ φh x * dSnh x * ((ψnp1 x - ψnm1 x) / (2 * dt)) * vh x) Ω μ ∧
           IntegrableOn (fun x ↦ ∑ i : Fin d,
             (K x (ψn x) *
               (spatialGrad (fun y ↦ ψn y + ν * (ψnp1 y - 2 * ψn y + ψnm1 y)) x i +
                 (EuclideanSpace.single zIdx 1) i)) *
               spatialGrad vh x i) Ω μ ∧
           IntegrableOn (fun x ↦ qw x * vh x) Γ μΓ ∧
           IntegrableOn (fun x ↦ ((θnp1 x * cnp1 x - θnm1 x * cnm1 x) / (2 * dt)) * vh x) Ω μ ∧
           IntegrableOn (fun x ↦ ∑ i : Fin d,
             (θn x * matMulVecEuclidean (Dn x)
                 (spatialGrad (fun y ↦ cn y + ν * (cnp1 y - 2 * cn y + cnm1 y)) x) i -
               qn x i * (cn x + ν * (cnp1 x - 2 * cn x + cnm1 x))) *
               spatialGrad vh x i) Ω μ ∧
           IntegrableOn (fun x ↦ qc x * vh x) Γ μΓ ∧
           silf2RichardsResidual μ μΓ Ω Γ dt ν φh dSnh K zIdx ψnp1 ψn ψnm1 qw vh = 0 ∧
             silf2ADEResidual μ μΓ Ω Γ dt ν θnp1 θn θnm1 cnp1 cn cnm1 Dn qn qc vh = 0) := by rfl

end ModifiedPicard

end Papers.arxiv_2404_03603
