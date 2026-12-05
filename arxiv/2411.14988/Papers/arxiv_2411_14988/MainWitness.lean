module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. De, U. C. De, "$\eta$-Ricci Solitons on
   Kenmotsu 3-Manifolds", arXiv:2411.14988, https://arxiv.org/abs/2411.14988. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.SemiSymmetricConnection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_14988.CodazziCyclicRicci
public import Papers.arxiv_2411_14988.HyperbolicLocalIsometry
public import Papers.arxiv_2411_14988.KenmotsuExample
public import Papers.arxiv_2411_14988.KenmotsuExampleCurvature
public import Papers.arxiv_2411_14988.PhiRicciSymmetric
public import Papers.arxiv_2411_14988.Preliminaries
public import Papers.arxiv_2411_14988.PseudosymmetricCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

/-!
# Joint Non-Vacuity Witnesses and Main-Theorem Instantiation

This module verifies under standard Lean axioms that the explicit Kenmotsu 3-manifold
`(KenmotsuExampleManifold, exampleStructure)` from Section 7 of `arXiv:2411.14988` simultaneously
satisfies every hypothesis of Proposition 2.1 and Theorems 3.1, 4.1, 5.1, and 6.1 with proper
$\eta$-Ricci soliton data `(exampleStructure.ξ, 1, 1)`. It also gathers the compiling
counterexamples witnessing the three documented source discrepancies.

## Main declarations

- `Papers.arxiv_2411_14988.example_isCodazziRicciTensor`: Section 7 manifold has Codazzi-type
  Ricci tensor.
- `Papers.arxiv_2411_14988.example_isCyclicParallelRicciTensor`: Section 7 manifold has cyclic
  parallel Ricci tensor.
- `Papers.arxiv_2411_14988.example_isPhiRicciSymmetric`: Section 7 manifold is $\phi$-Ricci
  symmetric.
- `Papers.arxiv_2411_14988.example_satisfiesRicciTachibana13`: Section 7 manifold satisfies
  the type-`(1, 3)` curvature condition `R · R = Q(S, R)`.
- `Papers.arxiv_2411_14988.example_isLocallyIsometricToHyperbolicSpace`: Section 7 manifold is
  locally isometric to hyperbolic 3-space `H³(-1)`.
- `Papers.arxiv_2411_14988.example_joint_main_hypotheses`: joint satisfiability of all
  hypotheses of Proposition 2.1 and Theorems 3.1, 4.1, 5.1, and 6.1 on
  `(KenmotsuExampleManifold, exampleStructure, exampleStructure.ξ, 1, 1)`.
- `Papers.arxiv_2411_14988.example_satisfies_main_theorems`: direct instantiation of
  Proposition 2.1, Theorems 3.1 (both `ξ` and general-`V`), 4.1 (both `ξ` and general-`V`), 5.1,
  and 6.1 on `(KenmotsuExampleManifold, exampleStructure, exampleStructure.ξ, 1, 1)`.
- `Papers.arxiv_2411_14988.errata_witnesses`: combined witness of all three source discrepancy
  disproofs (`Nil` for `(6.6)` vs. `(0, 4)`, `∇_{e₂} e₂ ≠ e₃`, and `(λ, μ) ≠ (-1, 3)`).

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Joint instantiation of Proposition 2.1 (line 141), Theorem 3.1 (line 188), Theorem 4.1
    (line 209), Theorem 5.1 (line 233), and Theorem 6.1 (line 294) on the Section 7 manifold
    (lines 295–373): `example_joint_main_hypotheses`, `example_satisfies_main_theorems`.
  - Source discrepancy witnesses (lines 246, 350, 372): `errata_witnesses`, collecting (1)
    `TauCeti.Nil` satisfying `SatisfiesDeszczRicciTachibana04` while refuting
    `SatisfiesRicciTachibana13` (line 246 vs. `(6.6)`); (2) `∇_{e₂} e₂ ≠ e₃` (line 350); and
    (3) `(λ, μ) = (-1, 3)` not defining an $\eta$-Ricci soliton on `KenmotsuExampleManifold`
    (line 372), while instantiating all main theorems on the repaired soliton `(1, 1)`.
-/

public section

open Bundle CovariantDerivative Manifold TauCeti.Manifold
open scoped InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2411_14988

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- The explicit hyperbolic Kenmotsu 3-manifold `KenmotsuExampleManifold` has Codazzi-type Ricci
tensor. -/
theorem example_isCodazziRicciTensor : IsCodazziRicciTensor I3 KenmotsuExampleManifold :=
  isCodazziRicciTensor_of_isEinsteinWith_ne_zero (by simp) (by norm_num) example_isEinsteinWith

/-- The explicit hyperbolic Kenmotsu 3-manifold `KenmotsuExampleManifold` has cyclic parallel
Ricci tensor. -/
theorem example_isCyclicParallelRicciTensor :
    IsCyclicParallelRicciTensor I3 KenmotsuExampleManifold :=
  isCyclicParallelRicciTensor_of_isEinsteinWith_ne_zero (by simp) (by norm_num)
    example_isEinsteinWith

/-- The explicit hyperbolic Kenmotsu 3-manifold `(KenmotsuExampleManifold, exampleStructure)` is
$\phi$-Ricci symmetric. -/
theorem example_isPhiRicciSymmetric : IsPhiRicciSymmetric exampleStructure :=
  isPhiRicciSymmetric_of_isEinsteinWith exampleStructure example_isEinsteinWith

/-- The explicit hyperbolic Kenmotsu 3-manifold `KenmotsuExampleManifold` satisfies the
type-`(1, 3)` curvature condition `R · R = Q(S, R)`. -/
theorem example_satisfiesRicciTachibana13 : SatisfiesRicciTachibana13 I3 KenmotsuExampleManifold :=
  satisfiesRicciTachibana13_of_isEinsteinWith_neg_two_three finrank_euclideanSpace_fin
    example_isEinsteinWith

/-- The explicit hyperbolic Kenmotsu 3-manifold `KenmotsuExampleManifold` is locally isometric to
hyperbolic 3-space `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`. -/
theorem example_isLocallyIsometricToHyperbolicSpace :
    IsLocallyIsometricToHyperbolicSpace I3 KenmotsuExampleManifold :=
  isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature finrank_euclideanSpace_fin
    example_hasConstantSectionalCurvature

/-- Joint non-vacuity witness: `(KenmotsuExampleManifold, exampleStructure)` with proper
$\eta$-Ricci soliton data `(exampleStructure.ξ, 1, 1)` simultaneously satisfies the Kenmotsu,
dimension-`3`, proper $\eta$-Ricci soliton, Codazzi-Ricci, cyclic-parallel-Ricci,
$\phi$-Ricci-symmetric, and type-`(1, 3)` Tachibana curvature hypotheses. -/
theorem example_joint_main_hypotheses :
    IsKenmotsuStructure exampleStructure ∧
      Module.finrank ℝ R3 = 3 ∧
      IsProperEtaRicciSoliton exampleStructure exampleStructure.ξ 1 1 ∧
      IsEtaRicciSoliton I3 (fun x u ↦ exampleStructure.η x u) exampleStructure.ξ 1 1 ∧
      IsCodazziRicciTensor I3 KenmotsuExampleManifold ∧
      IsCyclicParallelRicciTensor I3 KenmotsuExampleManifold ∧
      IsPhiRicciSymmetric exampleStructure ∧
      SatisfiesRicciTachibana13 I3 KenmotsuExampleManifold :=
  ⟨isKenmotsuStructure_exampleStructure,
    finrank_euclideanSpace_fin,
    example_isProperEtaRicciSoliton_one_one,
    (isProperEtaRicciSoliton_iff exampleStructure exampleStructure.ξ 1 1).mp
      example_isProperEtaRicciSoliton_one_one |>.1,
    example_isCodazziRicciTensor,
    example_isCyclicParallelRicciTensor,
    example_isPhiRicciSymmetric,
    example_satisfiesRicciTachibana13⟩

/-- Direct instantiation of the Kenmotsu $\eta$-Ricci soliton, curvature, Einstein, scalar
curvature, sectional curvature, hyperbolic local isometry, and Lie-derivative conclusions on
`(KenmotsuExampleManifold, exampleStructure, exampleStructure.ξ, 1, 1)`. -/
theorem example_satisfies_main_theorems :
    ((1 : ℝ) + 1 = 2) ∧
      (∀ (p : KenmotsuExampleManifold) (u v w : TangentSpace I3 p),
        (leviCivitaConnection I3 KenmotsuExampleManifold).curvatureTensor p u v w =
          -(inner ℝ v w • u - inner ℝ u w • v)) ∧
      (∀ p : KenmotsuExampleManifold,
        (leviCivitaConnection I3 KenmotsuExampleManifold).scalarCurvature p = -6) ∧
      ((leviCivitaConnection I3 KenmotsuExampleManifold).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I3) (-1)) ∧
      ((leviCivitaConnection I3 KenmotsuExampleManifold).IsEinsteinWith (-2) ∧
        (leviCivitaConnection I3 KenmotsuExampleManifold).IsEinstein) ∧
      IsLocallyIsometricToHyperbolicSpace I3 KenmotsuExampleManifold ∧
      (∀ (p : KenmotsuExampleManifold) (u v : TangentSpace I3 p),
        lieDerivMetric I3 exampleStructure.ξ p u v =
          2 * (inner ℝ u v - exampleStructure.η p u * exampleStructure.η p v)) := by
  obtain ⟨hK, hdim, hprop, hsol, hCod, hCyc, hΦ, hRT⟩ := example_joint_main_hypotheses
  have h21 := proposition_2_1_lam_add_mu hK hdim hsol
  have h31 := theorem_3_1 hK hdim hsol hCod
  have h31g := theorem_3_1_general_V hK hdim exampleStructure.ξ hprop hCod
  have h41 := theorem_4_1 hK hdim hsol hCyc
  have h41g := theorem_4_1_general_V hK hdim exampleStructure.ξ hprop hCyc
  have h51 := theorem_5_1 hK hdim hsol hΦ
  have h61 := theorem_6_1 hK hdim hsol hRT
  exact ⟨h21, h31.2.2.2.2.1, h41g.2.2.1, h51.2.2.2.2.2.1, h61.2.2,
    h41.2.2.2.2.2.2, h31g.1⟩

/-- Combined witness of the three source-discrepancy checks: (1) `TauCeti.Nil` satisfies Deszcz's
3-dimensional type-`(0, 4)` identity while failing the type-`(1, 3)` Tachibana identity; (2) on
`KenmotsuExampleManifold`, `∇_{e₂} e₂ ≠ e₃`; and (3) `(λ, μ) = (-1, 3)` fails to define an
$\eta$-Ricci soliton `(g, ξ, λ, μ)` on `KenmotsuExampleManifold`. -/
theorem errata_witnesses (p : KenmotsuExampleManifold) :
    (SatisfiesDeszczRicciTachibana04 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil ∧
        ¬ SatisfiesRicciTachibana13 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil) ∧
      (leviCivitaConnection I3 KenmotsuExampleManifold e2 p (e2 p) ≠ e3 p) ∧
      (¬ IsEtaRicciSoliton I3 (fun x u ↦ exampleStructure.η x u) exampleStructure.ξ (-1) 3) :=
  ⟨⟨nil_satisfiesDeszczRicciTachibana04, nil_not_satisfiesRicciTachibana13⟩,
    covDeriv_e2_e2_ne_e3 p,
    example_not_isEtaRicciSoliton_neg_one_three⟩

end Papers.arxiv_2411_14988
