module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v1,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Collocation.IteratedProjection
public import Papers.arxiv_2406_12343.NonGaussAndDirichletWitness
public import Papers.arxiv_2406_12343.ZeroDegreeSuperconvergence

/-!
# Superconvergence Theorems for Collocation and Modified Collocation Methods

This module formalizes the main convergence theorems of Section 3 (`\label{t4}` and `\label{t5}`,
lines 762--848) of Rakshit, Shukla, and Rane (`arXiv:2406.12343v1`) for second-kind Fredholm
integral equations $\phi - K \phi = f$ on $[0, 1]$ with a Green's function type kernel
$(\kappa_1, \kappa_2)$ and piecewise polynomial interpolatory projection $P_n$ at $2r + 1$
symmetric collocation points:

1. **Nyström invertibility lift (`Eq: 2`)**:
   `Papers.arxiv_2406_12343.isUnit_one_sub_greenFredholmLpEndCLM`,
   lifting invertibility of $I - K$ from $C([0, 1], \mathbb{R})$ to $L^\infty([0, 1])$ whenever
   $1$ is not an eigenvalue of $K$.
2. **Collocation, Sloan iterated, Kulkarni modified, and iterated modified approximants
   (`Eq: 18`--`Eq: 21`)**: `Papers.arxiv_2406_12343.greenCollocationApprox`,
   `Papers.arxiv_2406_12343.greenSloanIteratedApprox`,
   `Papers.arxiv_2406_12343.greenSloanIteratedContinuous`,
   `Papers.arxiv_2406_12343.greenKulkarniModifiedApprox`,
   `Papers.arxiv_2406_12343.greenIteratedKulkarniApprox`, and
   `Papers.arxiv_2406_12343.greenIteratedKulkarniContinuous`, with eventual unique solvability
   and defining-equation characterizations.
3. **Theorem 4**: for $\phi \in C^{2r+2}([0, 1])$,
   $\lVert \phi - \phi_n^C \rVert_\infty = O(h^{2r+1})$ and
   $\lVert \phi - \phi_n^S \rVert_\infty = O(h^{2r+2})$.
4. **Theorem 5**: for $\phi \in C^{2r+2}([0, 1])$,
   $\lVert \phi - \phi_n^M \rVert_\infty = O(h^{2r+2})$ ($r \ge 1$) or $O(h^3)$ ($r = 0$), and
   $\lVert \phi - \tilde{\phi}_n^M \rVert_\infty = O(h^{2r+3})$ ($r \ge 1$) or $O(h^4)$ ($r = 0$).
5. **Non-vacuity joint-hypothesis witness**: `Papers.arxiv_2406_12343.dirichletWitness_theorem4`
   and `Papers.arxiv_2406_12343.dirichletWitness_theorem5` instantiating Theorems 4 and 5 on the
   genuinely non-$C^1$ Dirichlet Sturm--Liouville Green's kernel for every $r \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2406_12343.isUnit_one_sub_greenFredholmLpEndCLM`.
* `Papers.arxiv_2406_12343.greenCollocationApprox`,
  `Papers.arxiv_2406_12343.greenSloanIteratedApprox`,
  `Papers.arxiv_2406_12343.greenSloanIteratedContinuous`,
  `Papers.arxiv_2406_12343.greenKulkarniModifiedApprox`,
  `Papers.arxiv_2406_12343.greenIteratedKulkarniApprox`,
  `Papers.arxiv_2406_12343.greenIteratedKulkarniContinuous`.
* `Papers.arxiv_2406_12343.isBigO_norm_sub_greenCollocationApprox`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenSloanIteratedApprox`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenSloanIteratedContinuous`.
* `Papers.arxiv_2406_12343.isBigO_norm_sub_greenKulkarniModifiedApprox_cases`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenKulkarniModifiedApprox`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenKulkarniModifiedApprox_zero`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenIteratedKulkarniApprox_cases`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenIteratedKulkarniApprox_of_one_le`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenIteratedKulkarniApprox_zero`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenIteratedKulkarniContinuous_cases`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenIteratedKulkarniContinuous_of_one_le`,
  `Papers.arxiv_2406_12343.isBigO_norm_sub_greenIteratedKulkarniContinuous_zero`.
* `Papers.arxiv_2406_12343.dirichletWitness_theorem4`,
  `Papers.arxiv_2406_12343.dirichletWitness_theorem5`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v1`), Section 3:
  - `\label{Eq: 18}`--`\label{Eq: 21}` (lines 583--607): collocation, Sloan iterated, Kulkarni
    modified, and iterated modified projection equations.
  - `\label{t4}` (lines 762--783): convergence rates $O(h^{2r+1})$ for $\phi_n^C$ and
    $O(h^{2r+2})$ for $\phi_n^S$.
  - `\label{t5}` (lines 787--848): convergence rates $O(h^{2r+2})$ ($r \ge 1$) / $O(h^3)$
    ($r = 0$) for $\phi_n^M$ and $O(h^{2r+3})$ ($r \ge 1$) / $O(h^4)$ ($r = 0$) for
    $\tilde{\phi}_n^M$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2406_12343

private abbrev LpIcc01 : Type := Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))

/-! ### 1. Nyström invertibility lift from `C([0, 1], ℝ)` to `L^∞([0, 1])` (`Eq: 2`) -/

/-- Nyström invertibility lift of `I - K` from `C([0, 1], ℝ)` to `L^∞([0, 1])` (`Eq: 2`) when
`1` is not an eigenvalue of `greenFredholmCLM κ₁ κ₂ hκ`. -/
theorem isUnit_one_sub_greenFredholmLpEndCLM (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1) :
    IsUnit (ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
      greenFredholmLpEndCLM κ₁ κ₂ hκ) := by
  have hC : IsUnit (ContinuousLinearMap.id ℝ (C(Set.Icc (0 : ℝ) 1, ℝ)) -
      (greenFredholmFromLpCLM κ₁ κ₂ hκ).comp continuousToLpInftyIcc.toContinuousLinearMap) := by
    rw [← greenFredholmCLM_def]
    exact isUnit_one_sub_greenFredholmCLM κ₁ κ₂ hκ heig
  rw [greenFredholmLpEndCLM_def]
  exact (IntegralEquation.isUnit_id_sub_comp_of_isUnit_id_sub_comp_swap
    continuousToLpInftyIcc.toContinuousLinearMap (greenFredholmFromLpCLM κ₁ κ₂ hκ)).mp hC

private lemma continuousToLpInftyIcc_sub_greenFredholmLpEndCLM
    {κ₁ κ₂ : ℝ × ℝ → ℝ} {hκ : IsGreenKernel 0 κ₁ κ₂}
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ φ = f) :
    continuousToLpInftyIcc φ -
      greenFredholmLpEndCLM κ₁ κ₂ hκ (continuousToLpInftyIcc φ) =
      continuousToLpInftyIcc f := by
  have hK : greenFredholmLpEndCLM κ₁ κ₂ hκ (continuousToLpInftyIcc φ) =
      continuousToLpInftyIcc (greenFredholmCLM κ₁ κ₂ hκ φ) := by
    rw [greenFredholmLpEndCLM_apply, greenFredholmCLM_def, ContinuousLinearMap.comp_apply]
    rfl
  rw [hK, ← map_sub, hsol]

private lemma tendsto_norm_sub_piecewiseInterpProj_comp {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α) (r : ℕ) :
    Tendsto (fun n ↦ ‖(ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
      (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge)‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_sub_piecewiseInterpProj_comp_greenFredholmLpEndCLM (r := r) hκ hα)

private lemma exists_norm_piecewiseInterpProj_le (r : ℕ) :
    ∃ Λ ≥ (0 : ℝ), ∀ᶠ n in atTop, ‖piecewiseInterpProj n r‖ ≤ Λ :=
  ⟨refLebesgueConst r, refLebesgueConst_nonneg r,
    Eventually.of_forall fun n ↦ norm_piecewiseInterpProj_le n r⟩

/-! ### 2. Collocation, Sloan iterated, and Kulkarni modified approximants (`Eq: 18`--`Eq: 21`) -/

/-- Piecewise-polynomial collocation approximant `φ_n^C` in `L^∞([0, 1])` (`Eq: 18`). -/
def greenCollocationApprox (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  IntegralEquation.collocationApprox (fun m ↦ piecewiseInterpProj m r)
    (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n

/-- Definitional formula for `Papers.arxiv_2406_12343.greenCollocationApprox`. -/
theorem greenCollocationApprox_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    greenCollocationApprox κ₁ κ₂ hκ r f n =
      IntegralEquation.collocationApprox (fun m ↦ piecewiseInterpProj m r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n := by
  rfl

/-- Sloan's iterated collocation approximant `φ_n^S = K φ_n^C + f` in `L^∞([0, 1])` (`Eq: 19`). -/
def greenSloanIteratedApprox (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  IntegralEquation.sloanIteratedApprox (fun m ↦ piecewiseInterpProj m r)
    (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n

/-- Definitional formula for `Papers.arxiv_2406_12343.greenSloanIteratedApprox`. -/
theorem greenSloanIteratedApprox_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    greenSloanIteratedApprox κ₁ κ₂ hκ r f n =
      IntegralEquation.sloanIteratedApprox (fun m ↦ piecewiseInterpProj m r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n := by
  rfl

/-- Continuous lift `φ_n^S = K φ_n^C + f` of Sloan's iterated collocation approximant to
`C([0, 1], ℝ)` (`Eq: 19`). -/
def greenSloanIteratedContinuous (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  greenFredholmFromLpCLM κ₁ κ₂ hκ (greenCollocationApprox κ₁ κ₂ hκ r f n) + f

/-- Definitional formula for `Papers.arxiv_2406_12343.greenSloanIteratedContinuous`. -/
theorem greenSloanIteratedContinuous_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    greenSloanIteratedContinuous κ₁ κ₂ hκ r f n =
      greenFredholmFromLpCLM κ₁ κ₂ hκ (greenCollocationApprox κ₁ κ₂ hκ r f n) + f := by
  rfl

/-- Embedding `greenSloanIteratedContinuous` into `L^∞([0, 1])` recovers
`greenSloanIteratedApprox`. -/
@[simp, grind =]
theorem continuousToLpInftyIcc_greenSloanIteratedContinuous
    (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    continuousToLpInftyIcc (greenSloanIteratedContinuous κ₁ κ₂ hκ r f n) =
      greenSloanIteratedApprox κ₁ κ₂ hκ r f n := by
  rw [greenSloanIteratedContinuous_def, map_add, ← greenFredholmLpEndCLM_apply,
    greenSloanIteratedApprox_def, IntegralEquation.sloanIteratedApprox_def,
    greenCollocationApprox_def]

/-- Kulkarni's modified collocation approximant `φ_n^M` in `L^∞([0, 1])` (`Eq: 20`). -/
def greenKulkarniModifiedApprox (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  IntegralEquation.kulkarniModifiedApprox (fun m ↦ piecewiseInterpProj m r)
    (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n

/-- Definitional formula for `Papers.arxiv_2406_12343.greenKulkarniModifiedApprox`. -/
theorem greenKulkarniModifiedApprox_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    greenKulkarniModifiedApprox κ₁ κ₂ hκ r f n =
      IntegralEquation.kulkarniModifiedApprox (fun m ↦ piecewiseInterpProj m r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n := by
  rfl

/-- Kulkarni's iterated modified collocation approximant `φ̃_n^M = K φ_n^M + f` in `L^∞([0, 1])`
(`Eq: 21`). -/
def greenIteratedKulkarniApprox (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  IntegralEquation.iteratedKulkarniApprox (fun m ↦ piecewiseInterpProj m r)
    (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n

/-- Definitional formula for `Papers.arxiv_2406_12343.greenIteratedKulkarniApprox`. -/
theorem greenIteratedKulkarniApprox_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    greenIteratedKulkarniApprox κ₁ κ₂ hκ r f n =
      IntegralEquation.iteratedKulkarniApprox (fun m ↦ piecewiseInterpProj m r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ) (continuousToLpInftyIcc f) n := by
  rfl

/-- Continuous lift `φ̃_n^M = K φ_n^M + f` of Kulkarni's iterated modified collocation approximant
to `C([0, 1], ℝ)` (`Eq: 21`). -/
def greenIteratedKulkarniContinuous (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  greenFredholmFromLpCLM κ₁ κ₂ hκ (greenKulkarniModifiedApprox κ₁ κ₂ hκ r f n) + f

/-- Definitional formula for `Papers.arxiv_2406_12343.greenIteratedKulkarniContinuous`. -/
theorem greenIteratedKulkarniContinuous_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (r : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    greenIteratedKulkarniContinuous κ₁ κ₂ hκ r f n =
      greenFredholmFromLpCLM κ₁ κ₂ hκ (greenKulkarniModifiedApprox κ₁ κ₂ hκ r f n) + f := by
  rfl

/-- Embedding `greenIteratedKulkarniContinuous` into `L^∞([0, 1])` recovers
`greenIteratedKulkarniApprox`. -/
@[simp, grind =]
theorem continuousToLpInftyIcc_greenIteratedKulkarniContinuous
    (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) (r : ℕ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (n : ℕ) :
    continuousToLpInftyIcc (greenIteratedKulkarniContinuous κ₁ κ₂ hκ r f n) =
      greenIteratedKulkarniApprox κ₁ κ₂ hκ r f n := by
  rw [greenIteratedKulkarniContinuous_def, map_add, ← greenFredholmLpEndCLM_apply,
    greenIteratedKulkarniApprox_def, IntegralEquation.iteratedKulkarniApprox_def,
    greenKulkarniModifiedApprox_def]

/-- Eventual unique solvability of the collocation equation `u - P_n K u = P_n f` (`Eq: 18`). -/
theorem eventually_existsUnique_greenCollocation {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    (r : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ᶠ n in atTop, ∃! u : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      u - piecewiseInterpProj n r (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge u) =
        piecewiseInterpProj n r (continuousToLpInftyIcc f) :=
  IntegralEquation.eventually_existsUnique_collocation (continuousToLpInftyIcc f)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ hα r)

/-- Eventually `greenCollocationApprox` satisfies `φ_n^C - P_n K φ_n^C = P_n f` (`Eq: 18`). -/
theorem eventually_greenCollocationApprox_spec {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    (r : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ᶠ n in atTop,
      greenCollocationApprox κ₁ κ₂ hκ.of_ge r f n -
        piecewiseInterpProj n r
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge (greenCollocationApprox κ₁ κ₂ hκ.of_ge r f n)) =
        piecewiseInterpProj n r (continuousToLpInftyIcc f) :=
  IntegralEquation.eventually_collocationApprox_spec (continuousToLpInftyIcc f)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ hα r)

/-- Eventual unique solvability of Kulkarni's modified collocation equation `u - K_n^M u = f`
(`Eq: 20`). -/
theorem eventually_existsUnique_greenKulkarniModified {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    (r : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ᶠ n in atTop, ∃! u : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      u - IntegralEquation.kulkarniModifiedOp (piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge) u = continuousToLpInftyIcc f :=
  IntegralEquation.eventually_existsUnique_kulkarniModified (continuousToLpInftyIcc f)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ hα r) (exists_norm_piecewiseInterpProj_le r)

/-- Eventually `greenKulkarniModifiedApprox` satisfies `φ_n^M - K_n^M φ_n^M = f` (`Eq: 20`). -/
theorem eventually_greenKulkarniModifiedApprox_spec {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    (r : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∀ᶠ n in atTop,
      greenKulkarniModifiedApprox κ₁ κ₂ hκ.of_ge r f n -
        IntegralEquation.kulkarniModifiedOp (piecewiseInterpProj n r)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge)
          (greenKulkarniModifiedApprox κ₁ κ₂ hκ.of_ge r f n) =
        continuousToLpInftyIcc f :=
  IntegralEquation.eventually_kulkarniModifiedApprox_spec (continuousToLpInftyIcc f)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ hα r) (exists_norm_piecewiseInterpProj_le r)

/-! ### 3. Theorem 4: Collocation and Sloan iterated convergence rates -/

/-- **Theorem 4 (`\label{t4}`, part 1):** for a Green's function type kernel with `2 ≤ α`,
non-eigenvalue `1` of `K`, and exact solution `φ ∈ C^{2r+2}([0, 1])` of `φ - K φ = f`, the
piecewise-polynomial collocation approximants satisfy `‖φ - φ_n^C‖_∞ = O(h^{2r+1})`. -/
theorem isBigO_norm_sub_greenCollocationApprox {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenCollocationApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 1) := by
  obtain ⟨C, hC, hbound⟩ := IntegralEquation.exists_eventually_norm_sub_collocationApprox_le
    (P := fun m ↦ piecewiseInterpProj m r)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ (by omega) r)
    (continuousToLpInftyIcc_sub_greenFredholmLpEndCLM hsol)
  have hφ_odd : ContDiffOn ℝ (2 * r + 1) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1) :=
    hφ.of_le (by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * r + 2))
  let M : ℝ := ((2 * r + 1).factorial : ℝ)⁻¹ *
    derivSupNormIcc (2 * r + 1) (Set.IccExtend zero_le_one φ)
  have hM : 0 ≤ M :=
    mul_nonneg (by positivity) (derivSupNormIcc_nonneg _ _)
  refine IsBigO.of_bound (C * M) ?_
  filter_upwards [eventually_ge_atTop 1, hbound] with n hn hnb
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (meshStep_nonneg n) _)]
  have hproj := norm_sub_piecewiseInterpProj_le_of_contDiffOn (r := r) hn hφ_odd
    (coeFn_continuousToLpInftyIcc φ)
  rw [← derivSupNormIcc_def (2 * r + 1) (Set.IccExtend zero_le_one φ)] at hproj
  change ‖continuousToLpInftyIcc φ - greenCollocationApprox κ₁ κ₂ hκ.of_ge r f n‖ ≤
    C * ‖continuousToLpInftyIcc φ - piecewiseInterpProj n r (continuousToLpInftyIcc φ)‖ at hnb
  calc ‖continuousToLpInftyIcc φ - greenCollocationApprox κ₁ κ₂ hκ.of_ge r f n‖
      ≤ C * ‖continuousToLpInftyIcc φ - piecewiseInterpProj n r (continuousToLpInftyIcc φ)‖ := hnb
    _ ≤ C * (M * (meshStep n) ^ (2 * r + 1)) :=
        mul_le_mul_of_nonneg_left hproj hC.le
    _ = C * M * (meshStep n) ^ (2 * r + 1) := by ring

/-- **Theorem 4 (`\label{t4}`, part 2, `L^∞` form):** Sloan's iterated collocation approximants
satisfy `‖φ - φ_n^S‖_∞ = O(h^{2r+2})`. -/
theorem isBigO_norm_sub_greenSloanIteratedApprox {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenSloanIteratedApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) := by
  obtain ⟨C, _, hbound⟩ := IntegralEquation.exists_eventually_norm_sub_sloanIteratedApprox_le
    (P := fun m ↦ piecewiseInterpProj m r)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ (by omega) r)
    (exists_norm_piecewiseInterpProj_le r) (continuousToLpInftyIcc_sub_greenFredholmLpEndCLM hsol)
  have h1 : (fun n ↦ ‖continuousToLpInftyIcc φ -
        greenSloanIteratedApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
        (continuousToLpInftyIcc φ - piecewiseInterpProj n r (continuousToLpInftyIcc φ))‖ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hbound] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    change ‖continuousToLpInftyIcc φ - greenSloanIteratedApprox κ₁ κ₂ hκ.of_ge r f n‖ ≤
      C * ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
        (continuousToLpInftyIcc φ - piecewiseInterpProj n r (continuousToLpInftyIcc φ))‖ at hn
    rwa [greenFredholmLpEndCLM_apply, norm_continuousToLpInftyIcc] at hn
  exact h1.trans (isBigO_norm_greenFredholmFromLpCLM_sub_piecewiseInterpProj hκ (by omega) hφ)

/-- **Theorem 4 (`\label{t4}`, part 2, `C([0, 1], ℝ)` uniform-norm form):** the continuous lifts
`greenSloanIteratedContinuous` satisfy `‖φ - φ_n^S‖_∞ = O(h^{2r+2})`. -/
theorem isBigO_norm_sub_greenSloanIteratedContinuous {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖φ - greenSloanIteratedContinuous κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) := by
  have heq : (fun n ↦ ‖φ - greenSloanIteratedContinuous κ₁ κ₂ hκ.of_ge r f n‖) =
      fun n ↦ ‖continuousToLpInftyIcc φ - greenSloanIteratedApprox κ₁ κ₂ hκ.of_ge r f n‖ := by
    ext n
    rw [← norm_continuousToLpInftyIcc, map_sub,
      continuousToLpInftyIcc_greenSloanIteratedContinuous]
  rw [heq]
  exact isBigO_norm_sub_greenSloanIteratedApprox hκ hα heig hsol hφ

/-! ### 4. Theorem 5: Kulkarni modified and iterated modified convergence rates -/

/-- **Theorem 5 (`\label{t5}`, part 1, general `O(h^{2r+2})`):** for `1 ≤ α`, any `r : ℕ`,
non-eigenvalue `1` of `K`, and exact solution `φ ∈ C^{2r+2}([0, 1])`, Kulkarni's modified
collocation approximants satisfy `‖φ - φ_n^M‖_∞ = O(h^{2r+2})`. -/
theorem isBigO_norm_sub_greenKulkarniModifiedApprox {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 1 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenKulkarniModifiedApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) := by
  obtain ⟨C, _, hbound⟩ := IntegralEquation.exists_eventually_norm_sub_kulkarniModifiedApprox_le
    (P := fun m ↦ piecewiseInterpProj m r)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ hα r)
    (exists_norm_piecewiseInterpProj_le r) (continuousToLpInftyIcc_sub_greenFredholmLpEndCLM hsol)
  have h1 : (fun n ↦ ‖continuousToLpInftyIcc φ -
        greenKulkarniModifiedApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n r)
            (continuousToLpInftyIcc φ)))‖ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hbound] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact hn
  exact h1.trans (isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow hκ hα hφ)

/-- **Theorem 5 (`\label{t5}`, part 1, `r = 0`):** for `2 ≤ α`, non-eigenvalue `1` of `K`, and
exact solution `φ ∈ C^2([0, 1])`, Kulkarni's midpoint modified collocation approximants satisfy
`‖φ - φ_n^M‖_∞ = O(h^3)`. -/
theorem isBigO_norm_sub_greenKulkarniModifiedApprox_zero {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenKulkarniModifiedApprox κ₁ κ₂ hκ.of_ge 0 f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 3 := by
  obtain ⟨C, _, hbound⟩ := IntegralEquation.exists_eventually_norm_sub_kulkarniModifiedApprox_le
    (P := fun m ↦ piecewiseInterpProj m 0)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ (by omega) 0)
    (exists_norm_piecewiseInterpProj_le 0) (continuousToLpInftyIcc_sub_greenFredholmLpEndCLM hsol)
  have h1 : (fun n ↦ ‖continuousToLpInftyIcc φ -
        greenKulkarniModifiedApprox κ₁ κ₂ hκ.of_ge 0 f n‖) =O[atTop]
      fun n ↦ ‖(ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
          piecewiseInterpProj n 0)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n 0)
            (continuousToLpInftyIcc φ)))‖ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hbound] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact hn
  exact h1.trans (isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero hκ hα hφ)

/-- **Theorem 5 (`\label{t5}`, part 1, unified cases):** for `2 ≤ α` and `φ ∈ C^{2r+2}([0, 1])`,
`‖φ - φ_n^M‖_∞ = O(h^{if r = 0 then 3 else 2 * r + 2})`. -/
theorem isBigO_norm_sub_greenKulkarniModifiedApprox_cases {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenKulkarniModifiedApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ if r = 0 then (meshStep n) ^ 3 else (meshStep n) ^ (2 * r + 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using isBigO_norm_sub_greenKulkarniModifiedApprox_zero hκ hα heig hsol
      (by simpa using hφ)
  · simpa [hr.ne'] using
      isBigO_norm_sub_greenKulkarniModifiedApprox hκ (by omega) heig hsol hφ

/-- **Theorem 5 (`\label{t5}`, part 2, `1 ≤ r`, `L^∞` form):** for `2 ≤ α`, `1 ≤ r`,
non-eigenvalue `1` of `K`, and exact solution `φ ∈ C^{2r+2}([0, 1])`, Kulkarni's iterated modified
collocation approximants satisfy `‖φ - φ̃_n^M‖_∞ = O(h^{2r+3})`. -/
theorem isBigO_norm_sub_greenIteratedKulkarniApprox_of_one_le {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hr : 1 ≤ r)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 3) := by
  obtain ⟨C, _, hbound⟩ := IntegralEquation.exists_eventually_norm_sub_iteratedKulkarniApprox_le
    (P := fun m ↦ piecewiseInterpProj m r)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ (by omega) r)
    (exists_norm_piecewiseInterpProj_le r) (continuousToLpInftyIcc_sub_greenFredholmLpEndCLM hsol)
  have hφ_odd : ContDiffOn ℝ (2 * r + 1) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1) :=
    hφ.of_le (by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * r + 2))
  have ha : (fun n ↦ ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
              (continuousToLpInftyIcc φ))))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 3) := by
    have heq : (fun n ↦ ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
                (continuousToLpInftyIcc φ))))‖) =
        fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
                (continuousToLpInftyIcc φ))))‖ := by
      ext n
      rw [greenFredholmLpEndCLM_apply, norm_continuousToLpInftyIcc]
    rw [heq]
    exact isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj hκ hα hr hφ_odd
  have hq : (fun n ↦ ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)))‖) =O[atTop]
      meshStep :=
    isBigO_norm_greenFredholmLpEndCLM_comp_iterated_sub_piecewiseInterpProj hκ (by omega)
  have hb : (fun n ↦ ‖(ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
            (continuousToLpInftyIcc φ)))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 2) :=
    isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_pow hκ (by omega) hφ
  have hqb : (fun n ↦ ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)))‖ *
      ‖(ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
            (continuousToLpInftyIcc φ)))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 3) := by
    have hpow : (fun n ↦ meshStep n * (meshStep n) ^ (2 * r + 2)) =
        fun n ↦ (meshStep n) ^ (2 * r + 3) := by
      ext n
      rw [show 2 * r + 3 = (2 * r + 2) + 1 by omega, pow_succ]
      ring
    simpa only [hpow] using hq.mul hb
  have h1 : (fun n ↦ ‖continuousToLpInftyIcc φ -
        greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦
        ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
                (continuousToLpInftyIcc φ))))‖ +
        ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r).comp
            ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
              (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)))‖ *
          ‖(ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n r)
                (continuousToLpInftyIcc φ)))‖ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hbound] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hn
  exact h1.trans (ha.add hqb)

/-- **Theorem 5 (`\label{t5}`, part 2, `r = 0`, `L^∞` form):** for `3 ≤ α`, non-eigenvalue `1`
of `K`, and exact solution `φ ∈ C^2([0, 1])`, Kulkarni's midpoint iterated modified collocation
approximants satisfy `‖φ - φ̃_n^M‖_∞ = O(h^4)`. -/
theorem isBigO_norm_sub_greenIteratedKulkarniApprox_zero {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge 0 f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 4 := by
  obtain ⟨C, _, hbound⟩ := IntegralEquation.exists_eventually_norm_sub_iteratedKulkarniApprox_le
    (P := fun m ↦ piecewiseInterpProj m 0)
    (isUnit_one_sub_greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge heig)
    (tendsto_norm_sub_piecewiseInterpProj_comp hκ (by omega) 0)
    (exists_norm_piecewiseInterpProj_le 0) (continuousToLpInftyIcc_sub_greenFredholmLpEndCLM hsol)
  have ha : (fun n ↦ ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
          (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
            ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
              (continuousToLpInftyIcc φ))))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 4 := by
    have heq : (fun n ↦ ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
                (continuousToLpInftyIcc φ))))‖) =
        fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
                (continuousToLpInftyIcc φ))))‖ := by
      ext n
      rw [greenFredholmLpEndCLM_apply, norm_continuousToLpInftyIcc]
    rw [heq]
    exact isBigO_norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero hκ hα hφ
  have hq : (fun n ↦ ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)))‖) =O[atTop]
      meshStep :=
    isBigO_norm_greenFredholmLpEndCLM_comp_iterated_sub_piecewiseInterpProj hκ (by omega)
  have hb : (fun n ↦ ‖(ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
            (continuousToLpInftyIcc φ)))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 3 :=
    isBigO_norm_sub_piecewiseInterpProj_greenFredholmLpEndCLM_sub_zero hκ (by omega) hφ
  have hqb : (fun n ↦ ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0).comp
          ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
            (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)))‖ *
      ‖(ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
        (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
            (continuousToLpInftyIcc φ)))‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 4 := by
    have hpow : (fun n ↦ meshStep n * (meshStep n) ^ 3) = fun n ↦ (meshStep n) ^ 4 := by
      ext n
      ring
    simpa only [hpow] using hq.mul hb
  have h1 : (fun n ↦ ‖continuousToLpInftyIcc φ -
        greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge 0 f n‖) =O[atTop]
      fun n ↦
        ‖greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
                (continuousToLpInftyIcc φ))))‖ +
        ‖(greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
          ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0).comp
            ((greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge).comp
              (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)))‖ *
          ‖(ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
                (continuousToLpInftyIcc φ)))‖ := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hbound] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hn
  exact h1.trans (ha.add hqb)

/-- **Theorem 5 (`\label{t5}`, part 2, unified cases, `L^∞` form):** for `3 ≤ α` and
`φ ∈ C^{2r+2}([0, 1])`, `‖φ - φ̃_n^M‖_∞ = O(h^{if r = 0 then 4 else 2 * r + 3})`. -/
theorem isBigO_norm_sub_greenIteratedKulkarniApprox_cases {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖continuousToLpInftyIcc φ -
      greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ if r = 0 then (meshStep n) ^ 4 else (meshStep n) ^ (2 * r + 3) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using isBigO_norm_sub_greenIteratedKulkarniApprox_zero hκ hα heig hsol
      (by simpa using hφ)
  · simpa [hr.ne'] using
      isBigO_norm_sub_greenIteratedKulkarniApprox_of_one_le hκ (by omega) hr heig hsol hφ

/-- **Theorem 5 (`\label{t5}`, part 2, `1 ≤ r`, `C([0, 1], ℝ)` uniform-norm form):** for
`2 ≤ α` and `1 ≤ r`, `‖φ - φ̃_n^M‖_∞ = O(h^{2r+3})` on `C([0, 1], ℝ)`. -/
theorem isBigO_norm_sub_greenIteratedKulkarniContinuous_of_one_le {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 2 ≤ α) (hr : 1 ≤ r)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖φ - greenIteratedKulkarniContinuous κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ (2 * r + 3) := by
  have heq : (fun n ↦ ‖φ - greenIteratedKulkarniContinuous κ₁ κ₂ hκ.of_ge r f n‖) =
      fun n ↦ ‖continuousToLpInftyIcc φ - greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge r f n‖ := by
    ext n
    rw [← norm_continuousToLpInftyIcc, map_sub,
      continuousToLpInftyIcc_greenIteratedKulkarniContinuous]
  rw [heq]
  exact isBigO_norm_sub_greenIteratedKulkarniApprox_of_one_le hκ hα hr heig hsol hφ

/-- **Theorem 5 (`\label{t5}`, part 2, `r = 0`, `C([0, 1], ℝ)` uniform-norm form):** for
`3 ≤ α` and `r = 0`, `‖φ - φ̃_n^M‖_∞ = O(h^4)` on `C([0, 1], ℝ)`. -/
theorem isBigO_norm_sub_greenIteratedKulkarniContinuous_zero {α : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖φ - greenIteratedKulkarniContinuous κ₁ κ₂ hκ.of_ge 0 f n‖) =O[atTop]
      fun n ↦ (meshStep n) ^ 4 := by
  have heq : (fun n ↦ ‖φ - greenIteratedKulkarniContinuous κ₁ κ₂ hκ.of_ge 0 f n‖) =
      fun n ↦ ‖continuousToLpInftyIcc φ - greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge 0 f n‖ := by
    ext n
    rw [← norm_continuousToLpInftyIcc, map_sub,
      continuousToLpInftyIcc_greenIteratedKulkarniContinuous]
  rw [heq]
  exact isBigO_norm_sub_greenIteratedKulkarniApprox_zero hκ hα heig hsol hφ

/-- **Theorem 5 (`\label{t5}`, part 2, unified cases, `C([0, 1], ℝ)` uniform-norm form):** for
`3 ≤ α` and `φ ∈ C^{2r+2}([0, 1])`,
`‖φ - φ̃_n^M‖_∞ = O(h^{if r = 0 then 4 else 2 * r + 3})` on `C([0, 1], ℝ)`. -/
theorem isBigO_norm_sub_greenIteratedKulkarniContinuous_cases {α r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreenKernel α κ₁ κ₂) (hα : 3 ≤ α)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    {φ f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hsol : φ - greenFredholmCLM κ₁ κ₂ hκ.of_ge φ = f)
    (hφ : ContDiffOn ℝ (2 * r + 2) (Set.IccExtend zero_le_one φ) (Set.Icc (0 : ℝ) 1)) :
    (fun n ↦ ‖φ - greenIteratedKulkarniContinuous κ₁ κ₂ hκ.of_ge r f n‖) =O[atTop]
      fun n ↦ if r = 0 then (meshStep n) ^ 4 else (meshStep n) ^ (2 * r + 3) := by
  have heq : (fun n ↦ ‖φ - greenIteratedKulkarniContinuous κ₁ κ₂ hκ.of_ge r f n‖) =
      fun n ↦ ‖continuousToLpInftyIcc φ - greenIteratedKulkarniApprox κ₁ κ₂ hκ.of_ge r f n‖ := by
    ext n
    rw [← norm_continuousToLpInftyIcc, map_sub,
      continuousToLpInftyIcc_greenIteratedKulkarniContinuous]
  rw [heq]
  exact isBigO_norm_sub_greenIteratedKulkarniApprox_cases hκ hα heig hsol hφ

/-! ### 5. Joint-hypothesis instantiation on the non-smooth Dirichlet Green's kernel -/

/-- Joint-hypothesis non-vacuity instantiation of **Theorem 4** on the non-$C^1$
1D Dirichlet Sturm--Liouville Green's kernel `(dirichletGreenLower, dirichletGreenUpper)` and
non-zero smooth witness `(dirichletWitnessSol, dirichletWitnessRhs)` for every `r : ℕ`. -/
theorem dirichletWitness_theorem4 (r : ℕ) :
    ¬ ContDiffOn ℝ 1 (greenGlue dirichletGreenLower dirichletGreenUpper)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      dirichletWitnessSol ≠ 0 ∧
      dirichletWitnessRhs ≠ 0 ∧
      (fun n ↦ ‖continuousToLpInftyIcc dirichletWitnessSol -
        greenCollocationApprox dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0) r dirichletWitnessRhs n‖) =O[atTop]
        (fun n ↦ (meshStep n) ^ (2 * r + 1)) ∧
      (fun n ↦ ‖continuousToLpInftyIcc dirichletWitnessSol -
        greenSloanIteratedApprox dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0) r dirichletWitnessRhs n‖) =O[atTop]
        (fun n ↦ (meshStep n) ^ (2 * r + 2)) ∧
      (fun n ↦ ‖dirichletWitnessSol -
        greenSloanIteratedContinuous dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0) r dirichletWitnessRhs n‖) =O[atTop]
        (fun n ↦ (meshStep n) ^ (2 * r + 2)) :=
  ⟨not_contDiffOn_one_dirichletGreenGlue,
    dirichletWitnessSol_ne_zero,
    dirichletWitnessRhs_ne_zero,
    isBigO_norm_sub_greenCollocationApprox (isGreenKernel_dirichletGreen 2) le_rfl
      not_hasEigenvalue_one_dirichletGreen dirichletWitnessSol_sub_greenFredholmCLM
      (contDiffOn_iccExtend_dirichletWitnessSol (2 * r + 2)),
    isBigO_norm_sub_greenSloanIteratedApprox (isGreenKernel_dirichletGreen 2) le_rfl
      not_hasEigenvalue_one_dirichletGreen dirichletWitnessSol_sub_greenFredholmCLM
      (contDiffOn_iccExtend_dirichletWitnessSol (2 * r + 2)),
    isBigO_norm_sub_greenSloanIteratedContinuous (isGreenKernel_dirichletGreen 2) le_rfl
      not_hasEigenvalue_one_dirichletGreen dirichletWitnessSol_sub_greenFredholmCLM
      (contDiffOn_iccExtend_dirichletWitnessSol (2 * r + 2))⟩

/-- Joint-hypothesis non-vacuity instantiation of **Theorem 5** on the non-$C^1$
1D Dirichlet Sturm--Liouville Green's kernel `(dirichletGreenLower, dirichletGreenUpper)` and
non-zero smooth witness `(dirichletWitnessSol, dirichletWitnessRhs)` for every `r : ℕ`. -/
theorem dirichletWitness_theorem5 (r : ℕ) :
    ¬ ContDiffOn ℝ 1 (greenGlue dirichletGreenLower dirichletGreenUpper)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      dirichletWitnessSol ≠ 0 ∧
      dirichletWitnessRhs ≠ 0 ∧
      (fun n ↦ ‖continuousToLpInftyIcc dirichletWitnessSol -
        greenKulkarniModifiedApprox dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0) r dirichletWitnessRhs n‖) =O[atTop]
        (fun n ↦ if r = 0 then (meshStep n) ^ 3 else (meshStep n) ^ (2 * r + 2)) ∧
      (fun n ↦ ‖continuousToLpInftyIcc dirichletWitnessSol -
        greenIteratedKulkarniApprox dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0) r dirichletWitnessRhs n‖) =O[atTop]
        (fun n ↦ if r = 0 then (meshStep n) ^ 4 else (meshStep n) ^ (2 * r + 3)) ∧
      (fun n ↦ ‖dirichletWitnessSol -
        greenIteratedKulkarniContinuous dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0) r dirichletWitnessRhs n‖) =O[atTop]
        (fun n ↦ if r = 0 then (meshStep n) ^ 4 else (meshStep n) ^ (2 * r + 3)) :=
  ⟨not_contDiffOn_one_dirichletGreenGlue,
    dirichletWitnessSol_ne_zero,
    dirichletWitnessRhs_ne_zero,
    isBigO_norm_sub_greenKulkarniModifiedApprox_cases (isGreenKernel_dirichletGreen 3) (by omega)
      not_hasEigenvalue_one_dirichletGreen dirichletWitnessSol_sub_greenFredholmCLM
      (contDiffOn_iccExtend_dirichletWitnessSol (2 * r + 2)),
    isBigO_norm_sub_greenIteratedKulkarniApprox_cases (isGreenKernel_dirichletGreen 3) le_rfl
      not_hasEigenvalue_one_dirichletGreen dirichletWitnessSol_sub_greenFredholmCLM
      (contDiffOn_iccExtend_dirichletWitnessSol (2 * r + 2)),
    isBigO_norm_sub_greenIteratedKulkarniContinuous_cases (isGreenKernel_dirichletGreen 3) le_rfl
      not_hasEigenvalue_one_dirichletGreen dirichletWitnessSol_sub_greenFredholmCLM
      (contDiffOn_iccExtend_dirichletWitnessSol (2 * r + 2))⟩

end Papers.arxiv_2406_12343
